import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2577002 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548666662936) (lf 90119) (lf 90119)) (lf 56628003266567) (lf 1053954476615417994) (lf 132507057856721)) (node (node (lf 918828891648401546) (lf 123157516910646) (lf 918828891648401546) (lf 918828891648401546)) (lf 1433647) (lf 6241820755) (lf 139104597278908)) (node (node (lf 17044108140551) (lf 15704342629) (lf 17044108140551) (lf 17044108140551)) (lf 11363716799950764785684) (lf 123709890978005) (lf 3473719)) (node (lf 12684845197) (lf 21475328048) (lf 128108608643239) (lf 3375473))) (node (node (node (lf 2617368583) (lf 133051511095326) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 8707854109071898132620) (lf 16443662547)) (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 96768768655502) (lf 119311441748119) (lf 3482023)) (node (node (lf 118208171532435) (lf 138554572243056) (lf 118208171532435) (lf 118208171532435)) (lf 170427993702422) (lf 9298167940976811344076) (lf 3178821)) (node (lf 17044242358287) (lf 1679555) (lf 59930565173323) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 1876003) (lf 110511187370119) (lf 110511187370119)) (lf 90067113590792198824411146) (lf 7583965201) (lf 112434676543674628493180980)) (node (node (lf 114910844559501) (lf 16107044931) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 119311441666201) (lf 3490079)) (node (lf 972878684850667668) (lf 32439015923739) (lf 123709823844560) (lf 3342675)) (node (lf 53328528793617) (lf 1035937878814244998) (lf 62129722712141) (lf 86871082516496))) (node (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 1728595) (lf 25233883240)) (node (node (lf 10403111059) (lf 14630559834) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 121510733439131) (lf 3408175)) (node (lf 12550627475) (lf 4094124085) (lf 827491) (lf 3359079)) (node (lf 1384611) (lf 15638143177) (lf 139104396091565) (lf 133050571571216)))) (node (node (node (node (lf 1335431) (lf 100066161770526) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 6241755211) (lf 132506990739632)) (node (node (lf 25840603766799) (lf 128655075131446) (lf 25840603766799) (lf 25840603766799)) (lf 25841409253391) (lf 7852499029) (lf 3129438)) (node (node (lf 10256524826167014998022) (lf 16241279077) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16443154611) (lf 139103053766869) (lf 3440955)) (node (lf 14832607381) (lf 1597507) (lf 1908841) (lf 3539313))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 5033746447) (lf 16309313715)) (node (node (lf 96217938911367) (lf 1753155) (lf 96217938911367) (lf 96217938911367)) (lf 3288719401) (lf 1777753) (lf 3293449)) (node (lf 7896026202252887867526) (lf 12416639143) (lf 778331) (lf 3293509)) (node (lf 10551960966121102950414) (lf 1745101) (lf 1630362445917470762) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 15436374118) (lf 110512261243017) (lf 110512261243017)) (lf 129204361732267) (lf 53331750363153) (lf 1135041812513980596)) (node (node (lf 936845489248256136) (lf 16912449603) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030800529) (lf 977398781112287384) (lf 3227941)) (node (lf 1269787) (lf 1414162721943142426) (lf 15101264080) (lf 3490139)) (node (lf 6509830161) (lf 7047028807) (lf 59930564993069) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 11677769774) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 12470404363979179180050) (lf 68727329366109)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 120960977617050) (lf 3522863)) (node (lf 14698373275) (lf 8389107765) (lf 1876195) (lf 3211625)) (node (lf 1482921) (lf 1663051) (lf 8855504637150434525356) (lf 95667712540696)))) (node (node (node (node (lf 1597579) (lf 14362591262) (lf 1597579) (lf 1597579)) (lf 100617059360903) (lf 7315628109) (lf 1990771)) (node (node (lf 2080497675) (lf 12482797626) (lf 2080497675) (lf 2080497675)) (lf 1360112928808026126) (lf 14295916693) (lf 3227907)) (node (node (lf 118207768879251) (lf 128658296356966) (lf 118207768879251) (lf 118207768879251)) (lf 12685058197) (lf 16980353243) (lf 3350935)) (node (lf 120958896783508) (lf 811075) (lf 7584161865) (lf 3539315))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 1504253957554880526) (lf 2007157)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 6510288969) (lf 3162391)) (node (lf 84122774184073) (lf 828762948696850582) (lf 53332555800657) (lf 3293511)) (node (lf 10671571094) (lf 1630279) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 1812045835) (lf 16107462768) (lf 1812045835) (lf 1812045835)) (lf 129205167055019) (lf 132505178579089) (lf 1990871)) (node (node (lf 3422740499) (lf 1753189) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 51133398278171) (lf 3162407)) (node (lf 50029859659787) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 417827) (lf 5973286921) (lf 110016824868412175078228012) (lf 14362476560))) (node (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 133605361361107) (lf 1711436585663037500)) (node (node (lf 10268876947) (lf 15369764960) (lf 10268876947) (lf 10268876947)) (lf 133603213631667) (lf 1810525) (lf 3162419)) (node (lf 120407194820747) (lf 139100906021045) (lf 1892455) (lf 3391851)) (node (lf 1876149) (lf 6107521035) (lf 62129722695761) (lf 14362542104)))) (node (node (node (node (lf 1105927) (lf 15369224222) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 14832771277) (lf 1666395641519816786)) (node (node (lf 3154239495) (lf 123157785346106) (lf 3154239495) (lf 3154239495)) (lf 792729753094504590) (lf 16443482325) (lf 3326211)) (node (node (lf 100615582834823) (lf 131957099724906) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 15101305037) (lf 3473729)) (node (lf 1302559) (lf 1859779) (lf 132506789404841) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 14630469667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747488267) (lf 6510223433) (lf 68727329415221)) (node (node (lf 79724190736521) (lf 15435874371) (lf 79724190736521) (lf 79724190736521)) (lf 7583703057) (lf 123709622509781) (lf 3293467)) (node (lf 119307280490633) (lf 1531963) (lf 12986944728738600517664) (lf 3490127)) (node (lf 18144022437905) (lf 127008023060679) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 2885902347) (lf 16912769148) (lf 2885902347) (lf 2885902347)) (lf 8633859947400709554314) (lf 132506252353681) (lf 1761463)) (node (node (lf 5570453523) (lf 16107880560) (lf 5570453523) (lf 5570453523)) (lf 63225878454323) (lf 12765570287955625000986) (lf 3244331)) (node (lf 10671579283) (lf 103366643761306) (lf 8634112179769926238370) (lf 3539297)) (node (lf 1466531) (lf 13490512009) (lf 132507057873069) (lf 15369109520))) (node (node (node (lf 112711552835723) (lf 12214362166) (lf 112711552835723) (lf 112711552835723)) (lf 12684992653) (lf 8929188018558074372242) (lf 139104664395965)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 68725718605909) (lf 3391797)) (node (lf 8043618172539877081226) (lf 16980091061) (lf 1612345848116297798) (lf 3244397)) (node (lf 56628003282983) (lf 120410282221707) (lf 1657386792527921232) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603487262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540137479) (lf 8634058123378647646346) (lf 132507057856689)) (node (node (lf 1171471) (lf 12214640694) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 7852433491) (lf 139104060407996)) (node (node (lf 30238650343447) (lf 15705350250) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 123709890977997) (lf 3522871)) (node (lf 14832328845) (lf 21475328032) (lf 15638257831) (lf 3441009))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 5436432455) (lf 16443662515)) (node (node (lf 96216999387271) (lf 131953878499386) (lf 96216999387271) (lf 96216999387271)) (lf 96218677297294) (lf 14430134471) (lf 3514795)) (node (node (lf 100615985488007) (lf 138554706460786) (lf 100615985488007) (lf 100615985488007)) (lf 170427993604118) (lf 6510338139) (lf 3195205)) (node (lf 52228882882575) (lf 1679561) (lf 59930565173291) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 1335397) (lf 92919001391241) (lf 92919001391241)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 139104664576213)) (node (node (lf 792713258540826760) (lf 16107724912) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849705) (lf 123709622493337) (lf 3522847)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 123709823844560) (lf 3211609)) (node (lf 6509830175) (lf 1646665) (lf 62129722712109) (lf 9663963152))) (node (node (node (lf 11476770955) (lf 14362722350) (lf 11476770955) (lf 11476770955)) (lf 3020251149) (lf 63228026200147) (lf 25233883224)) (node (node (lf 12013723795) (lf 15369715802) (lf 12013723795) (lf 12013723795)) (lf 63225878437907) (lf 121510733373595) (lf 3440943)) (node (lf 14698111123) (lf 4094124077) (lf 860261) (lf 3424615)) (node (lf 1417379) (lf 14564270217) (lf 132507057627309) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 102265185058846) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 7315497035) (lf 132506990543024)) (node (node (lf 2080514063) (lf 131953610063926) (lf 2080514063) (lf 2080514063)) (lf 1360113478899417126) (lf 14564368595) (lf 3162371)) (node (node (lf 10256632912558071889926) (lf 16242221170) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12685090997) (lf 14832853205) (lf 3506491)) (node (lf 14832607373) (lf 581699) (lf 7584161895) (lf 3359091))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 1504253957957566534) (lf 16309182643)) (node (node (lf 711647915559436422) (lf 1753283) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288719377) (lf 6510288981) (lf 3326217)) (node (lf 7896026205551422750854) (lf 100617327796375) (lf 6376087583) (lf 3342661)) (node (lf 87421577519247) (lf 1876173) (lf 1630362445917274154) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 15704342563) (lf 900812294115631238) (lf 900812294115631238)) (lf 102815948431499) (lf 62128917192721) (lf 1103514964915290292)) (node (node (lf 936845489248239752) (lf 16913031292) (lf 936845489248239752) (lf 936845489248239752)) (lf 797232803100295312) (lf 1794139) (lf 3260709)) (node (lf 32437673615379) (lf 103916399648939) (lf 123709823844560) (lf 3244381)) (node (lf 1335331) (lf 5973352521) (lf 68727060930637) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 15369355310) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 12470512450370236071954) (lf 68727329366077)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 102816485367955) (lf 120960977551514) (lf 3211569)) (node (lf 102815008776339) (lf 8389107757) (lf 1908965) (lf 3309929)) (node (lf 1876137) (lf 6107537483) (lf 9298226494919463764140) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 119857371365406) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 14027432139) (lf 64329148555347)) (node (node (lf 3154239499) (lf 13087752250) (lf 3154239499) (lf 3154239499)) (lf 97318524510375) (lf 14832836821) (lf 3260675)) (node (node (lf 87421443301511) (lf 131956831289446) (lf 87421443301511) (lf 87421443301511)) (lf 16443220149) (lf 139103322218709) (lf 3375425)) (node (lf 120958896783500) (lf 1630403) (lf 7584161833) (lf 3342709))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 32438747504683) (lf 1712209) (lf 8389566579)) (node (node (lf 44532435656719) (lf 1876035) (lf 44532435656719) (lf 44532435656719)) (lf 7583703085) (lf 53332287234073) (lf 3211543)) (node (lf 101715094462613) (lf 101717107974297) (lf 53332555800609) (lf 3244363)) (node (lf 10671571086) (lf 6912811079) (lf 129758144512202) (lf 3383707))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 129204361715851) (lf 132506252353737) (lf 1990839)) (node (node (lf 5570224147) (lf 1876182) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 51133398212635) (lf 3211559)) (node (lf 50031738740763) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 811043) (lf 14027399367) (lf 110016824881924623227781164) (lf 119856431841296))) (node (node (node (lf 7453250302387237781643) (lf 133052584837166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 120410953375891) (lf 1711436585662906428)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 133603213598867) (lf 53332555817045) (lf 3277107)) (node (lf 120409073901723) (lf 12685107373) (lf 57731273482311) (lf 3441003)) (node (lf 1026919682631073954) (lf 7181262859) (lf 62129722695729) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 15906513101) (lf 1666395641519816754)) (node (node (lf 3154370575) (lf 12483076154) (lf 3154370575) (lf 3154370575)) (lf 96768768688294) (lf 14832803989) (lf 3350935)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 30239992635415) (lf 16980386013) (lf 3506497)) (node (lf 18144022454295) (lf 696397) (lf 132506789159081) (lf 3424633))) (node (node (node (lf 9740205152083657170950) (lf 14631067738) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827831894059) (lf 7583965257) (lf 8389566549)) (node (node (lf 114908697059469) (lf 15436636262) (lf 114908697059469) (lf 114908697059469)) (lf 91882494582086001678942224) (lf 119311441764505) (lf 3359007)) (node (lf 119309428007061) (lf 33539064487979) (lf 12986944728738600452128) (lf 3162451)) (node (lf 2214846489) (lf 118210990497927) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 5033385995) (lf 100067235512366) (lf 5033385995) (lf 5033385995)) (lf 8633913990596238000266) (lf 1080987069898653896) (lf 133056343752886)) (node (node (lf 10134659219) (lf 16242098290) (lf 10134659219) (lf 10134659219)) (lf 63225475784723) (lf 12765570287955624935450) (lf 3260715)) (node (lf 10671579275) (lf 846779546229620890) (lf 8929260084949279064226) (lf 3162467)) (node (lf 1859747) (lf 14564335817) (lf 139104127639757) (lf 126453501706256))) (node (node (node (lf 11611021453) (lf 13087719478) (lf 11611021453) (lf 11611021453)) (lf 15906349229) (lf 8929206032956583854226) (lf 139104127525053)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 68725987057749) (lf 3359031)) (node (lf 10403094669) (lf 16980091053) (lf 1612345848116297766) (lf 3309933)) (node (lf 56628540153895) (lf 129206375243915) (lf 1657386792527921200) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (lf 88858040197222780681601030) (lf 1053962173196812426) (lf 132507057660081)) (node (node (lf 17043571204107) (lf 15369420854) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 6241853525) (lf 1139544861982818492)) (node (node (lf 30238650327059) (lf 16107044965) (lf 30238650327059) (lf 30238650327059)) (lf 12685058227) (lf 139103322218715) (lf 3359035)) (node (lf 14832607387) (lf 175925887369248) (lf 15504007335) (lf 3457393))) (node (node (node (lf 2617434119) (lf 11677319203) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 5436432399) (lf 134706483585203)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 14430134423) (lf 3547567)) (node (lf 118208171532423) (lf 1396146124410372118) (lf 794719) (lf 3227973)) (node (lf 10551960966121102983190) (lf 1745097) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 1876131) (lf 110511187435657) (lf 110511187435657)) (lf 90068884532266470469812234) (lf 53331750395921) (lf 139104664576181)) (node (node (lf 936828446616682632) (lf 16241279043) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849681) (lf 123709622395033) (lf 3178789)) (node (lf 972878684850667656) (lf 1414163272303001626) (lf 15101296856) (lf 3359067)) (node (lf 2214797329) (lf 5436416071) (lf 68726792478797) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 119858445107246) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 63227623530515) (lf 25233784920)) (node (node (lf 14161207443) (lf 126458467762266) (lf 14161207443) (lf 14161207443)) (lf 92484965266054652776169490) (lf 120960977617098) (lf 3457327)) (node (lf 12550627467) (lf 8389107771) (lf 893029) (lf 3457383)) (node (lf 1482915) (lf 15638012041) (lf 139104127393965) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 6241787981) (lf 132506722107568)) (node (node (lf 3154255887) (lf 133053121708086) (lf 3154255887) (lf 3154255887)) (lf 1360113478899417102) (lf 14832804051) (lf 3187075)) (node (node (lf 87421443301523) (lf 16912449637) (lf 87421443301523) (lf 87421443301523)) (lf 12416622741) (lf 139103053766861) (lf 3522875)) (node (lf 103364428988556) (lf 614467) (lf 7047274569) (lf 3391859))) (node (node (node (lf 13355786375) (lf 12482723875) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 1504253957957566478) (lf 133605898215603)) (node (node (lf 783705509597364358) (lf 14630469699) (lf 783705509597364358) (lf 783705509597364358)) (lf 7583703087) (lf 53332287332377) (lf 3375377)) (node (lf 1253401) (lf 12282388647) (lf 778271) (lf 3162439)) (node (lf 87421510402190) (lf 1876181) (lf 1630361895557480490) (lf 3473789))) (node (node (node (lf 900812294652559497) (lf 15704809578) (lf 900812294652559497) (lf 900812294652559497)) (lf 129205167038635) (lf 132506252353741) (lf 1135041811574325428)) (node (node (lf 1204243) (lf 14631485530) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 52233044189267) (lf 3309861)) (node (lf 50029859659795) (lf 103916399648923) (lf 1859683) (lf 3318163)) (node (lf 319523) (lf 7047094345) (lf 68727060930605) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 126455514972206) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 120410953392339) (lf 68726792364093)) (node (node (lf 7748434236364146507923) (lf 138553095848026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 990912328639266970) (lf 3244337)) (node (lf 120407194820755) (lf 11658900734477227950124) (lf 1941733) (lf 3342697)) (node (lf 1482925) (lf 7181279307) (lf 9298240007367613317292) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 123155906297886) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 14832738507) (lf 64329148555315)) (node (node (lf 25840603750407) (lf 14362820666) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510351) (lf 16443449557) (lf 3285391)) (node (node (lf 100615985504407) (lf 133056342933606) (lf 100615985504407) (lf 100615985504407)) (lf 16443154581) (lf 15101305045) (lf 3408193)) (node (lf 990895282450497676) (lf 1663171) (lf 108807456308923179341512744) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1753123) (lf 11208417415) (lf 11208417415)) (lf 58827026571307) (lf 6510223437) (lf 7852679253)) (node (node (lf 82209907429036952849072140) (lf 1597541) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288670225) (lf 6510288921) (lf 3293463)) (node (lf 119307280507029) (lf 101717107875993) (lf 53332287299617) (lf 3359055)) (node (lf 10671538318) (lf 6912794631) (lf 129758144512170) (lf 3408255))) (node (node (node (lf 2885804043) (lf 16241680498) (lf 2885804043) (lf 2885804043)) (lf 129205167022219) (lf 123709085524113) (lf 1892567)) (node (node (lf 3422773267) (lf 15436791910) (lf 3422773267) (lf 3422773267)) (lf 63225610018867) (lf 50033349713947) (lf 3309863)) (node (lf 50031738707979) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 1368227) (lf 14564270279) (lf 139104396091627) (lf 123154966773776))) (node (node (node (lf 9731940491) (lf 138550143057966) (lf 9731940491) (lf 9731940491)) (lf 12685025453) (lf 133605361344659) (lf 1711436585126035516)) (node (node (lf 12147957909) (lf 128657893703776) (lf 12147957909) (lf 12147957909)) (lf 8929043885775664726162) (lf 53332555817037) (lf 3309875)) (node (lf 120409073868947) (lf 139100906021037) (lf 57731273482279) (lf 3457387)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 62129722499121) (lf 123155503644696)))) (node (node (node (node (lf 4764803079) (lf 128653464518686) (lf 4764803079) (lf 4764803079)) (lf 11879653543) (lf 14027432077) (lf 1666395641519685682)) (node (node (lf 87420906365067) (lf 15369453626) (lf 87420906365067) (lf 87420906365067)) (lf 792729753094504590) (lf 16443416725) (lf 3416479)) (node (node (lf 118209782161559) (lf 138554169589866) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 16980353237) (lf 3522881)) (node (lf 18144022454287) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 58827026554891) (lf 7584096337) (lf 8389566517)) (node (node (lf 114908697059465) (lf 15704342595) (lf 114908697059465) (lf 114908697059465)) (lf 97318524526737) (lf 123709622509769) (lf 3408159)) (node (lf 828746454143238280) (lf 33539064487963) (lf 12986944728738332016672) (lf 3277139)) (node (lf 53328528793625) (lf 1035945575462789314) (lf 1941613) (lf 3539327))) (node (node (node (lf 5033517067) (lf 102266258800686) (lf 5033517067) (lf 5033517067)) (lf 8633913991695749628042) (lf 1008921229187940496) (lf 7852597337)) (node (node (lf 10403094675) (lf 16913186940) (lf 10403094675) (lf 10403094675)) (lf 32439284424723) (lf 12765570287405265141786) (lf 3309867)) (node (lf 12550660251) (lf 102816283967642) (lf 8929278099347788546210) (lf 3309923)) (node (lf 368681) (lf 15638077641) (lf 139104127639725) (lf 128652524994576))) (node (node (node (lf 13758505101) (lf 14362787894) (lf 13758505101) (lf 13758505101)) (lf 15906218125) (lf 1744981) (lf 139104597410012)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 68725987057741) (lf 3408183)) (node (lf 12684845205) (lf 1135011022429913260) (lf 1612345848116068390) (lf 3342701)) (node (lf 30239724199943) (lf 129207314768011) (lf 1657386792527724592) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 95668115193886) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 5436448843) (lf 132506990739664)) (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 7852466261) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 16108003440) (lf 30238650327047) (lf 30238650327047)) (lf 12148170901) (lf 15101305051) (lf 3391803)) (node (lf 14832279693) (lf 21475229728) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 5436399631) (lf 16309313747)) (node (node (lf 96217938911371) (lf 138550948364346) (lf 96217938911371) (lf 96217938911371)) (lf 3288719405) (lf 972895731106496662) (lf 3383707)) (node (lf 118209782210711) (lf 12416639155) (lf 6510338079) (lf 3260741)) (node (lf 10551960966121102983182) (lf 1876169) (lf 1630362445917470794) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 15435874339) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 62128917192777) (lf 139104664330421)) (node (node (lf 936845489248256140) (lf 16241942642) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833297) (lf 1008925627905638600) (lf 3195173)) (node (lf 972878684850651272) (lf 1414163272302936090) (lf 15101296848) (lf 3391835)) (node (lf 6509830169) (lf 5973286983) (lf 68726792478765) (lf 95667175669776))) (node (node (node (lf 10403045515) (lf 123156980039726) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 63228026183699) (lf 2072701)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (lf 92487031319405306755432466) (lf 990912328639266970) (lf 3506479)) (node (lf 14698111115) (lf 68723570860085) (lf 958565) (lf 3178857)) (node (lf 1417385) (lf 8560262142083443769480) (lf 9298240007368016167116) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 25840603750411) (lf 138550679928886) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 16443416787) (lf 3195139)) (node (node (lf 100615582834835) (lf 16913309820) (lf 100615582834835) (lf 100615582834835)) (lf 16443187381) (lf 14832853197) (lf 3277117)) (node (lf 120956615032972) (lf 680003) (lf 7047274537) (lf 3424627))) (node (node (node (lf 10134610055) (lf 12483584058) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1504253957957533710) (lf 1099011914909499570)) (node (node (lf 783713206178758790) (lf 14631329882) (lf 783713206178758790) (lf 783713206178758790)) (lf 62125695688721) (lf 5973385241) (lf 3457297)) (node (lf 48930482233367) (lf 12282388631) (lf 1843297) (lf 3211591)) (node (lf 87421510402190) (lf 1026937276964864194) (lf 130307900137643) (lf 3539325))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 123709085556881) (lf 1990887)) (node (node (lf 1812127763) (lf 15034138720) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 51133398278219) (lf 3326245)) (node (lf 32437673615371) (lf 103916399583387) (lf 63229100089443) (lf 3375457)) (node (lf 352291) (lf 7047159881) (lf 110016382146554406048989228) (lf 13087408144))) (node (node (node (lf 13624369291) (lf 128654538260526) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 118211795902611) (lf 1711436585663037532)) (node (node (lf 46732801122323) (lf 15033213024) (lf 46732801122323) (lf 46732801122323)) (lf 102816619585683) (lf 120410617757850) (lf 3309873)) (node (lf 102815008776331) (lf 12685107381) (lf 2007269) (lf 3359083)) (node (lf 1876141) (lf 7181393995) (lf 1974385) (lf 13087473688)))) (node (node (node (node (lf 873787397950750854) (lf 10604027934) (lf 873787397950750854) (lf 873787397950750854)) (lf 1384489) (lf 15906480331) (lf 64329148424243)) (node (node (lf 2080497671) (lf 119859250413626) (lf 2080497671) (lf 2080497671)) (lf 96218744414351) (lf 14564368533) (lf 3293443)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 9002857885867424759956) (lf 139103322218701) (lf 3440961)) (node (lf 120958896734348) (lf 1728707) (lf 132506789404873) (lf 3375481))) (node (node (node (lf 13355901063) (lf 1753251) (lf 13355901063) (lf 13355901063)) (lf 58827831877675) (lf 7583965261) (lf 7852679221)) (node (node (lf 82209907429036952849072136) (lf 1876163) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7583703081) (lf 12691792317210304249880) (lf 3244315)) (node (lf 119309428007063) (lf 101717040857256) (lf 12986944728738600517712) (lf 3457359)) (node (lf 87421510402190) (lf 12027736542807803314182) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 5033287691) (lf 16912449571) (lf 5033287691) (lf 5033287691)) (lf 6862972516324592599178) (lf 132505178546321) (lf 1892535)) (node (node (lf 5570256915) (lf 15705227370) (lf 5570256915) (lf 5570256915)) (lf 32439150206995) (lf 12765570287955625001034) (lf 3162411)) (node (lf 10404369013426299748362) (lf 103366643826842) (lf 133606435250403) (lf 3514795)) (node (lf 1400995) (lf 15638012103) (lf 132507057873101) (lf 9664503824))) (node (node (node (lf 13758472331) (lf 102266795671606) (lf 13758472331) (lf 13758472331)) (lf 15906250925) (lf 8043744303020015894674) (lf 139104664527069)) (node (node (lf 14295441557) (lf 131956428636256) (lf 14295441557) (lf 14295441557)) (lf 8929061900174174208146) (lf 68725987057755) (lf 3326259)) (node (lf 120409073868939) (lf 16980091067) (lf 56631493189671) (lf 3178861)) (node (lf 30239724216359) (lf 129207314784459) (lf 62129454063665) (lf 15369175064)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 15906611405) (lf 1666395090623021106)) (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688270) (lf 14564384979) (lf 3449251)) (node (node (lf 100615985488019) (lf 133057014022256) (lf 100615985488019) (lf 100615985488019)) (lf 170427993702438) (lf 16980353229) (lf 3547567)) (node (lf 18144022421519) (lf 1646787) (lf 1925227) (lf 3473785))) (node (node (node (lf 92919001325703) (lf 15033720928) (lf 92919001325703) (lf 92919001325703)) (lf 58827831861259) (lf 6510223377) (lf 7852433461)) (node (node (lf 114908697043081) (lf 15705071722) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849709) (lf 123709622509721) (lf 3440927)) (node (lf 972861642219094152) (lf 33539064422427) (lf 123709890961617) (lf 3293523)) (node (lf 2214846481) (lf 963880284776317062) (lf 68727060930667) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 1080978823225868432) (lf 206715971502168)) (node (node (lf 14161191059) (lf 123159932829786) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 121510733439179) (lf 3359023)) (node (lf 14698143899) (lf 1548349) (lf 1876069) (lf 3342691)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 13758734477) (lf 119858981978166) (lf 13758734477) (lf 13758734477)) (lf 8707709976289488486540) (lf 5973385299) (lf 139104597409980)) (node (node (lf 30238247673875) (lf 15436914790) (lf 30238247673875) (lf 30238247673875)) (lf 7852236853) (lf 12839492372788973043788) (lf 3424567)) (node (lf 14832328853) (lf 4094042145) (lf 1612345298024710182) (lf 3285391)) (node (lf 56628540203047) (lf 981896882577490058) (lf 1657386792259289136) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24963ea82af10cd 0x249e15c82ad0f8d 0x24a621e85250855 0x24ae0e681d30af5) (w 0x1d82496c3db075d 0x1ecc35d47618f66 0x1b8a497c7130d77 0x162c47949318f3a)) (q (w 0x24d63d987129267 0x24de47b84b50ff9 0x1c7249cc1530349 0x24ee1c3871d8d4a) (w 0x1b041c386a30e35 0x24fe3ce879a927b 0xe1c33089418e2e 0x1e6c3ce87829287))) (q (q (w 0x251615c83868f07 0xeba4a3c1531131 0x1ecc36f49498982 0x1e6c3ce87529297) (w 0x14f23cdc6630a7a 0x197a4a6c1c30a4e 0x1aec3a7494f8b16 0x1a224a9c1a912a3)) (q (w 0x1d3a4aac6a70f62 0x1ecc3d849578f66 0x1a244adc74f12b3 0x1c124afc53d12bb) (w 0x1a843b247058f66 0x1e5a4b1c57f12c3 0x2596344895992b2 0x1b7a4b3c7970cc1)))) (q (q (q (w 0x104c49646df926a 0x25ae3d9878092d3 0x1a242ff896d8f62 0x1b0e35286c292df) (w 0x174439287950ef1 0x94415145d1873a 0x25ce0ff828a92e3 0x1a224bac2ad070d)) (q (w 0x1b0435187bb8f76 0x1a2435287bc92ef 0xe541cc85b292f3 0x233c29188cc92f7) (w 0x25fe0a981a692fb 0x1f524c0c23b0519 0xe1a4c1c1c3037e 0xbcc00b49858e26))) (q (q (w 0x1e8c378498783b2 0x262609381b68de3 0x1b7c4c5c3650701 0x263e156898d8516) (w 0x264614f806b0b71 0x264e13782730cfd 0x181a4cac7050e25 0x122c4b449978baa)) (q (w 0x13ac27485450a8e 0x266e2ea85b29333 0x26761c2892f0351 0x6d24cfc4c50a91) (w 0x45c0d849a1822e 0x269640388631347 0x6c408a811710f9 0x22ac41b8016934f))))) (q (q (q (q (w 0x4fa4d5c0a71353 0x5a4d6c4bf022e 0x21644658875014e 0x26c619a813c935f) (w 0x1c6c3aac7570ea9 0x26d63c387369367 0x1ce24dbc4530a91 0x1b9e37387398eae)) (q (w 0x14ea4dcc69f0dfd 0x1eac38a49bb92a2 0x59c00b49bd8f52 0x1ecc3a249bf82c6) (w 0x1c2a4e0c74f0e8b 0x1eac38349c38d46 0x270e4e18748938b 0x224c41789bf112d))) (q (q (w 0x22bc41d8016937f 0x5a40b08165138f 0x232c00b49bf937e 0x22c400b49c990b2) (w 0x20bc00b49cb907e 0x5640ad89cd9126 0xe7434d872a939f 0x1edc34449d18d9e)) (q (w 0x25e64bc87028f6f 0x274e28b8513075d 0xa6a4a4c4bb1291 0x14a446649d58426) (w 0x276635086e493af 0x233a4edc719051e 0x14b440849dd8a4a 0x2116422801693bf)))) (q (q (q (w 0x5c400b49e1875e 0x20dc466816d13c7 0x13924f2c5291156 0x238a4f3c395072e) (w 0x1bea4f4c8f10a46 0x250433149eb8f66 0x15b42b7867c93db 0x27c64dc86be93df)) (q (w 0x20ae43d882b002d 0x1a2437287870f71 0x1ba24f9c28f0dcb 0x14341d746e98d4a) (w 0x27de3d587a893eb 0x1bca351c6a30d81 0x1a5636582e70d2a 0x1b06469883703e5))) (q (q (w 0x19fa41bc7210739 0x7ca4fcc56d0ade 0x1b3a42cc90f10b2 0x6ca34dc1df0d36) (w 0x4340d846cf814e 0xa6a4fec16b13f7 0x29c0db49ff84a2 0x5a501c16f1403)) (q (w 0x16e2502c16f02d6 0x271437e4a0784a2 0x16d2505c3451413 0x5b40d84a0d8aae) (w 0x28463d98734941f 0x1bfa509c7ab0e8d 0x165c4e949319262 0x204429588cc942b)))))) (q (q (q (q (q (w 0xe1449a87b0942f 0x162c2be49358d12 0x24f649e81a89433 0x286e4138861002d) (w 0x208450ec54f1039 0x28862a788f4943f 0x1672511c24f053d 0x2896305860907ba)) (q (w 0x131a513c9770351 0x1832514c3a7075a 0x1e12515c3db07c2 0x1ecc3b74a2d8d42) (w 0x1992517c7970edf 0xe1a518c5f90f06 0x168c3384a338556 0xec423084a6946b))) (q (q (w 0x28e62968814946f 0x1c243c7c79d0f1d 0x106c13985ea8e13 0x219c30686090536) (w 0x24cc0fa81ff11ee 0x1bf4330831f0b12 0x1e34353869d0f2e 0x153c478861b0f16)) (q (w 0x23ec31988f511e6 0x28f629488de9477 0x1a40614a3f82e6 0x1ecc3c54a4180c6) (w 0x182420d85ea8f17 0x1ece0f5822b0c1a 0x290e0f381ed066d 0x13a427784150801)))) (q (q (q (w 0x291e03481b2948b 0x29261c98397094d 0x1bf24dec9bd0705 0x13ba525c78d0f56) (w 0xe541cb8a4d82be 0x294611583e6949f 0x5a529c7970cc9 0x247a52ac1250242)) (q (w 0x15b42f54a578c16 0x1954328891494b3 0x235432788da94b7 0x162c5184a5d94b6) (w 0x4944f14a318b7e 0x278e0da81b301c2 0x297e181830b06ad 0x19bc530c9f70f31))) (q (q (w 0x24c418f4a638cc2 0x299616f823b0522 0xd74034826f04b1 0x20fc51f8a6786ae) (w 0x29a63d1868a947f 0x29ae0ef80030d8a 0x1982536c235047a 0x28fc51c4a6f8b12)) (q (w 0x20c47c8a651132 0x198a51fc2d10502 0x149451f4a658c6a 0x29c629288f4947f) (w 0x12d43314a3f947e 0x29d632889dc94e7 0x15c451d4a3f947e 0x28ec53a88f89477))))) (q (q (q (q (w 0x1a7c371828f054a 0x20c51f831f0dfe 0x1eac3c64a3b8a4a 0x28fe2928a388f1b) (w 0x272c0b684731489 0x277405380a911be 0x149445888670a52 0x28ec53aca3f148b)) (q (w 0x186c52583209477 0x28ec0ff8a749497 0x23cc32a89dc9477 0x237251dc5251476) (w 0x29de52e8a758c66 0x277253cc23b0521 0x28ec29288810cb2 0x29ee31988229477))) (q (q (w 0x21f453ec65311b5 0x1964328888c94ff 0x1b7c1c24a7f94fe 0x1a2c0014a81851a) (w 0x57c0d9468b8d1a 0x2a0e319861c8d1b 0xa8c150826d04b5 0x2a1e1af8382950b)) (q (w 0x2a260ea81d70545 0x26541a34a85950a 0x2a2e29288f8932b 0x278a546c5251101) (w 0x293c2928a8f907e 0x28f251dc9dd1476 0x28ee51d8a3d8a4a 0x28e2548c4a90cc5)))) (q (q (q (w 0xd2251dc5251476 0x7fc1484a9385be 0x1a96352870c952b 0x21fa386c0fb036d) (w 0x23aa54bc97d0cb2 0x15fa4bec97d0ca2 0x15a42ad4a9983fe 0xd7444c4a9b83b6)) (q (w 0x16ea54ec2d105be 0xd1a54fc06d00de 0x57c51e4aa18462 0x220251cc5251472) (w 0x194447c8659153a 0x20fc52a81b0953b 0x28e429688151547 0x16ea552c5251162))) (q (q (w 0x2a94553c06900d6 0x28ec32a86511536 0x2a964ee85251162 0x2a940db84a513b9) (w 0x28fc51e8a3909de 0xff452a89dc9553 0x2a9451f81b71552 0x22c441f8a3d1472)) (q (w 0x16d251cca3b0a4a 0x8c447b8a3b8baa 0x1b8c1478291124a 0x7fc18f86ff0d3e) (w 0x1cd2492ca3910ce 0x1a8438c473592d6 0xff42928aa292d7 0x2a8e51e89dd072a))))))) (q (q (q (q (q (q (w 0x20c05080a91249 0xe5432a88f31536 0xb7c037816d1396 0x28fc55181731132) (w 0x194447c86591102 0x18c433e492593ba 0x20fc49289e29547 0x249651f839513ba)) (q (w 0x1e12552c251053d 0x28f23c2c38712d6 0xd7c3404925924a 0x175433e496b8c62) (w 0x249629289249553 0x5b412b80a9002d 0x1a452a81b102e6 0x16cc0eb85dd13c6))) (q (q (w 0x194432a8a9b0b76 0x2ab616f861e9557 0x2abe32986570ab5 0x22c2284c50913e9) (w 0x2aac4ee49f58a4a 0x249451c8a3f13ea 0x3940d84925947a 0x7b432589929557)) (q (w 0x2ace24a864a9563 0x544a48111094d 0x2a8e2de8aa2956b 0x2ac412c4ab78c32) (w 0x2aee1b882f49573 0x13a255eca6706b2 0x28241a14abf82ea 0x1dd63c387749413)))) (q (q (q (w 0x2b061398277053d 0x2b0e1378275053d 0xa7a560cac10d06 0xd410a4ac5843a) (w 0x2b1e14f82a3043a 0x20ee41f85231075 0x20fe542806d0545 0x1a0c33e83130c95)) (q (w 0x100c1d48415082e 0x19444928a3913d2 0x27a65478a3e8807 0x27a2547c2df0689) (w 0x100e03784030a4a 0x2a324f4c523152d 0x2aec1ae4a978cb2 0x16f411d867f1132))) (q (q (w 0x1a743b885a70b5a 0xc8452586fd0c62 0x23e454e88670a9e 0x2b1c29288f511e6) (w 0x249451c801700e2 0xfa432886550cb2 0x6dc092812101f6 0x2a762018a97147e)) (q (w 0x1bf43b8c7ab0ee1 0x7fc11d83230b5a 0xd742a78a1b105e 0x213442488551512) (w 0x2a7400781d703b2 0x3ec0908125152e 0x24941f48403036e 0x100e3288655147e))))) (q (q (q (q (w 0x1bf60db84a509dd 0x278a54bc5251395 0x5c40b68a970012 0x28fc2018a3d0dfa) (w 0x123c23c440393ea 0x278e2de86828dfb 0xd0a201c40313b9 0x7d42c349f58d4a)) (q (w 0x2aee29288f2953b 0x149444c8a050361 0x48400a8013000e 0x2af2502c9dd147e) (w 0x226255ec6510cb2 0x5cc1ae4ac98a4a 0x76441d882f1597 0x5cc55e482f947e))) (q (q (w 0x249451c8a3d1592 0x20be4178403147e 0x20ee4ee8281140a 0x249453882310476) (w 0x29c62de8606940b 0x2af6479852311c9 0x6c24f4c9e91101 0x277451f8ac98242)) (q (w 0x23e4291897c959b 0x1b8434e87071526 0x5b455e89e9152a 0x20c51f8acd0292) (w 0x194432a86590806 0x20ee41d8a0513ba 0x2ac44bec4990d05 0x7bc137899304e6)))) (q (q (q (w 0x34009883b04b2 0x277432889251472 0x7b417a483b8502 0x97412c817314ce) (w 0x194432c81d700d2 0xe541cb84ee9327 0x1b8454a8aba93d3 0x2a2c54987070d3a)) (q (w 0x28e60a481b08d3b 0x20c54b81250d3a 0x196454686510caa 0x100c51e8993105e) (w 0x1a761408925147e 0x13bc417c4a50361 0x100c51f806700d6 0x281441d8a3d0d3a))) (q (q (w 0x1e8c39d469d93ba 0x11a441dc7210e77 0x1a745224993873a 0x100e2018a3f124a) (w 0x1a7643882ab0fbd 0x1a72492c281055a 0x16fc2fe469d924e 0x1d8e3ce8762924f)) (q (w 0xeba3cec503075d 0x7b416749dd8926 0x15ec2d185fa859f 0x89c2ce45a38516) (w 0xeba502c6070c16 0x12f41d74a3d892a 0x24c41454a3f8972 0x291651f84a69263)))))) (q (q (q (q (q (w 0x169a533c5010f39 0x27ac3c04a8b956e 0x1b8c3b285a2951b 0x1a9c34f86a10f02) (w 0xc8c37d86ff0e02 0x168e15781ff0b16 0x16aa34fc6310cc1 0x276414646a18eea)) (q (w 0x1fbc3f380168d4f 0x1bfe29489c68df7 0x1c823b2c52911c5 0x1c861ce800314d2) (w 0x1f9e16982dd14d5 0x193633c83130c99 0xeba0f0c1e1002d 0xf741d7467988a6))) (q (q (w 0x2a5e04e81b294d3 0x1fca558c52910fd 0x10642a24ab78a52 0xea42648abb8a92) (w 0xbc41ae4abd8746 0x27464e881de959b 0x2b3e2a383db0a89 0x125433e4ad18a0a)) (q (w 0x2b560ff88d495a7 0xeba2acc5690ab1 0x13aa023c1eb008e 0x1a0256bc50d07ee) (w 0x1a0443a4ad98a0a 0x1a5634a81de95b7 0x2b76277841509d1 0x151a56fc7ab0d79)))) (q (q (q (w 0x25643314ae1889e 0x2b8e31989598d12 0x1ed2572c95d0a71 0x2b9e34484d71426) (w 0x156e32886550ab5 0xfae1f583f10e41 0x13a4272806f0801 0xc844f881a887e3)) (q (w 0xc24312864a93e3 0x27b64f6838295d3 0x187a2f5c41f0bd5 0x169a1a0c5ad0682) (w 0x2b7c3a34aeb8b7e 0x1d1e0a984db1272 0x2b7e26284c3075d 0xa94576c5890c19))) (q (q (w 0x19e2577c3870cca 0x9dc2f54679889a 0x16da578c60d0c0e 0xf6c4b483af0836) (w 0xc2418983548b6f 0x25464a8853c95e7 0xa8a57ac4f709b5 0x270429c4ac5958a)) (q (w 0x176c2d949c189b2 0x2be621e853a95ef 0x6b257dc9790641 0x1ee43444afd813a) (w 0x10c439b87870f73 0x2bfe4bb81a48e6f 0x289a580c35f06b1 0x25440d24b038116))))) (q (q (q (q (w 0x2c1621e85f892a3 0x14f2583c07500e5 0x1ed43444b098872 0x13dc1bb88749617) (w 0x2b9256dc4f715b6 0x13c456d4b0d89ee 0x1ea43d587b495b7 0x1ed633787a98d12)) (q (w 0x65a395c72b0739 0x1e9c3384b0f84fa 0x1ec44ab85369623 0xd2435287bc8f63) (w 0x14542a249578d12 0x1e0e3c185f89627 0x162c529c95514a5 0x1c0e38f8702962b))) (q (q (w 0x218a38fc06b0365 0x71c5724b178ca2 0x2c6e3d58b0a9633 0x151258ec4330a8d) (w 0x25944a74b1f8952 0x107c20d854092cb 0x25b64b686889643 0xe72591c58b0af1)) (q (w 0x2c6c38347258e4a 0x16e258dc3470e0f 0xd22592c23107d2 0x140c2724b2782a6) (w 0x3ec0da4b2987ee 0x2cb60a984da9657 0x1a22394c7290739 0x9a42e84b2f8a56)))) (q (q (q (w 0x1ec63d886889663 0x6d40ac80a1002d 0x201c3e3815b14aa 0x209c0e181c9134a) (w 0x20ec1ce482790c2 0x1d263ab87489077 0xffa3abc17709dd 0x29562da85b300e2)) (q (w 0x21d2599c7070689 0x256c29d4b358cfa 0x14ea4adc4f7165e 0x124c2a44b2f92ba) (w 0x22c0d34b378a8e 0x2a6e1cc8a9a9673 0xbda2acc1db0ab1 0xe5c23b42f783b2))) (q (q (w 0x192e2b7864a88ef 0xef22aec1db0ab9 0xe4c1df43bd8726 0xbd60ec82f4877f) (w 0x95a23dc39708f5 0x75c12d425783ae 0x9660eb825884b7 0x11e21ffc39507fd)) (q (w 0x75410a4479872e 0xe4e1c983c0842b 0x9721e0c56f0c91 0x15b42f4425d83ae) (w 0x10061ca84008bd3 0x25a2202c3950809 0x15b42f64649872a 0x179e2b685e68bdb)))))))) (q (q (q (q (q (q (q (w 0x1bf22cec56b0b39 0x15bc55946fd872e 0x2abe0ed8aae92d3 0x1932559c56f15d1) (w 0x76c2ad464d8932 0x90e0e782428ab7 0x19022cac5630b29 0xe2c1db46418ace)) (q (w 0xfd61c683f4876f 0xb9a122c1cf0489 0x74417242e783a2 0x8160e6820485cb) (w 0x173a2e9c5650ba5 0xe3c23445cf8aca 0x11ae1c7846a88d3 0x822120c1cf0481))) (q (q (w 0x7341034209839a 0x154e0e98552840f 0x15522a8c1d30aa1 0x14ac49c455583a6) (w 0x2ba62918af49273 0x29b2544ca89158d 0xe341f54a6d839e 0x2b1e2918b0c87d7)) (q (w 0x27024a8c52712a1 0x75c55c45238a46 0x256e293895a9383 0xa34bc6970005) (w 0x1a3c00146998d32 0x1a4634880028d1f 0x77a001c6930005 0x1b1c0ef46938d8a)))) (q (q (q (w 0x1b1e36481de8d8b 0x77a364c6cb03bd 0x1be418041df8d9a 0x1b2e391839c8603) (w 0x1a221cec7270739 0x1eac18046898f7a 0x1abe3c386ae8603 0x1cb2366c7a30eb5)) (q (w 0x1e8c35846f98f46 0x1b463d186d08d63 0x1a3a36bc7a30dad 0x1e94362468f8f4a) (w 0x1b2e3d286ca8d8b 0x1b1a348c7950d21 0x1e5439246c78f2a 0x1b6e3bf86da8e47))) (q (q (w 0x1b22001c77f0005 0x1dfc1ce46c98efe 0x1aa63a686a8873b 0x1ae235ac74d0d69) (w 0x1d3439846b98e9a 0x1c9e3a6873e8e4b 0x1ca234bc74d0d2d 0x1c4435547298e9a)) (q (w 0x1bde38886f68d57 0x5a34cc7110d31 0x79400b41d583aa 0x76e0ed801683cb) (w 0x5a0e5c1cb002d 0x76400b41d783ae 0x78e0f1801683b3 0x5a388c843002d))))) (q (q (q (q (w 0x212400b472d900a 0x1cfe42a80168e63 0x5a3a6c851002d 0x1f1400b475b909a) (w 0x2600481f2802f 0x7ca007c00f03e5 0x20cc0f940138026 0x154e1c8855283e7)) (q (w 0x15522a8c3910aa1 0x15842a945558722 0x15462b085508aa7 0x21122aac5610aa9) (w 0xe642ac477f916e 0x15762b4855c8f0f 0x2aca3cac399155d 0x15bc32647a3891e))) (q (q (w 0x156e1cc855a8c9b 0x72a0edc39903b5 0x22d438841cb9062 0x7ce45b81f28e23) (w 0x1cc2396c80f0e59 0x231c39f47319176 0x1d36461874c8e7f 0x5a3adc8bf0eb5)) (q (w 0x14ac3a340178f9e 0x79c2ce860c8e8f 0x259a3d2ca5904ee 0x240ec47ab92aa) (w 0x14a443247bd801e 0x20161f784dc8f8b 0x2742419c3ef15cd 0x4a2421c58d0b1e)))) (q (q (q (w 0x1b412c4845805e 0xd5c13782589093 0x34074884d86ba 0x21564aa871290a3) (w 0x1bd24b3c96d0bf9 0x5240d94aaf8d2e 0x183413b8a589567 0x9ec2f44ab98c0e)) (q (w 0x2bd60ae835695cf 0x63a586c36b0d35 0x2cee0ad81b300be 0x17f24b6c96d0bf1) (w 0x3e259ec441145a 0x63c0c980db0622 0x146457043118362 0x2cfe42a838695c3))) (q (q (w 0x3c00980091435 0x2d0e22085fc9683 0x259a5a2c0830369 0x118427449678b7e) (w 0x104c2724b478292 0x2d2e1da842e9693 0x136426d846707d5 0x14541d743eb8a52)) (q (w 0x2d3e430886b169b 0xe0a5a8c71d0705 0x16843374b5390aa 0x16864fb84d70c32) (w 0x17b25aac5bd0b65 0x2d3c2a24b5784e6 0x2d6601881d4969f 0xebc5a784b910c5)))))) (q (q (q (q (q (w 0x2d4a5a7c86110d6 0x1ca43bd4b5b86be 0x2d7e1358b5d8b9e 0x16525b0c65510d9) (w 0x15023b4c6c50ed2 0x2840da4b6388be 0x253c5178aea96cb 0x13aa517c6330a9e)) (q (w 0x46c50d4b6782e6 0x172c4e84ab5956a 0x5242754b698b9a 0xfa42724b6b87d2) (w 0x2dbe1a7825696db 0x2cd25b8c5d90c11 0x1a0a59ac6310c66 0xc4c3254b738626))) (q (q (w 0x2dde55d8b4e96eb 0x2de60a482d106ad 0x2dee0d88135031d 0x2b8c4394b7d82ba) (w 0x18cc254895896ff 0x2e0e58b88731703 0x2dd633e8b750d05 0x21d428b85470836)) (q (w 0x2d3c1d48b171706 0x20c2164b7796ee 0x2e1620a85b29707 0x2e1e2d382650ba5) (w 0x21ac5a04b898b5a 0x2e2e58b88729683 0x13c45c6cb3512b1 0xede01183b6971f)))) (q (q (q (w 0x24a621e842d1252 0x21741af825f068d 0x18dc56d868103be 0x13c441288690c62) (w 0x2b6c267861895b7 0x24a41f784d30aa2 0x1b2c394872f0eba 0x17f42c585930b22)) (q (w 0x13d442f88690bf2 0x1a24352843d09e6 0x1eec39c87b70f1e 0x2e32267c9550f02) (w 0x24a627884cf0b7a 0x25623d8c43d0f61 0x1c8c3bc8b890c26 0x1dc41f7883308c6))) (q (q (w 0x153c2d34adb9616 0x17544378b8d87de 0x2e3c4368b918b7a 0x24a443888630caa) (w 0x24a64338b0b0ee2 0x175430385890cc9 0x10e421a8adb10de 0x24fc3aa85370866)) (q (w 0x217c43487b70f76 0x24a43d8887110ea 0x21d443288671716 0x13c454386829253) (w 0x10ac2a783b6971f 0x21bc1f785a7085a 0x16f426788710baa 0x1c743b88739171e))))) (q (q (q (q (w 0x1cbc3448b0b0f76 0x13d429985310d96 0x12ac258885f10d2 0x147428f83ae899f) (w 0x2e3e15283868e5f 0x2e4e29d84330c16 0x10f45cac8270a75 0x20c5a583ea972f)) (q (w 0x201c4d289a10292 0x2e445c981c30a6a 0x19544368b9710e2 0x284c3b887390eaa) (w 0x1a2458587bb0e3a 0x12ac258882510d2 0x219426784b50fd2 0xfae43a8b8b10c6))) (q (q (w 0x24a2267c65110e5 0x1df21f5c86707d6 0xde433f45358d36 0x16245a0865f0c62) (w 0x182c30382c9058e 0x14dc219843f0f8e 0x1eec3db8755127e 0x124c56947c790ea)) (q (w 0xb241638b40900f 0x2b4e4038b749253 0x14dc21c843515b5 0x2d060e3838295b7) (w 0x15425a5c5930cc1 0xbec30d86610b16 0x1ca43ae8b4b03be 0x19bc33985cd0b96)))) (q (q (q (w 0x24fc4fb84b10956 0x1edc58587b10f1e 0x16fc33745cb8c66 0x13dc31985cb0b9b) (w 0x1fa22e5cb0b13ee 0x14bc1f54b4b904e 0x20942e583eb8996 0x2e5a2e5c86910be)) (q (w 0x12d43f487bb0eaa 0x77a3d8c7b110c6 0x209c4314b918432 0x2e4a413c4b50fd2) (w 0x9ac2e74b938baa 0x18cc5cbc66f0ce6 0x1c8c3bc8b9310ea 0x21a4413853b086a))) (q (q (w 0x1a2438e887110be 0x12ac2588b0b13ee 0x1de42e7482790de 0x10b40ce89a48b9f) (w 0x26960a483ef0a76 0x1954436854f1711 0x181a5c4cb0b0ee2 0x18cc33785bd14de)) (q (w 0x1edc49f88711712 0x1de41f78b0b13ee 0x269421984350e46 0x1fa441383ef09b6) (w 0x218c25884ab096a 0x1ce42e5885f10d2 0x209e3dd87550e92 0x1f1e43a85d50f8d))))))) (q (q (q (q (q (q (w 0x197c337858914e1 0x1edc49f87c70c66 0x14dc2198b0b13ee 0x2b6a3e3c7bb0eaa) (w 0x209c3e3886f15c6 0x217c43487bb0eaa 0x2d2a2e5c5cb10e2 0x13dc1f547c7838e)) (q (w 0x181a1f5cb8b0b96 0x18221ebc3d707a6 0x10aa1eec60b07ba 0x16ca1dbc42d076e) (w 0x24a422e45cb8aae 0xe941d486070c12 0xc4c32f858916ea 0xc4e341867d0c62))) (q (q (w 0x13fa22ec4170801 0x11a227fc7230e96 0x1d2e30d861901b2 0x10bc215805707e9) (w 0x218c3288b7e87eb 0x18d41f684fe904f 0x21b42a786190b4e 0x11b41d783c30caa)) (q (w 0x177c43783f108c2 0x218418985bd0baa 0x14bc42f886910d6 0x24fc3c7886309e2) (w 0x21d458587710f6e 0x18441f58865104e 0x162c39283b68627 0x13fc20482b303be)))) (q (q (q (w 0x17e42fe85930b22 0x256431b8b350b7a 0x13c4412885f10d2 0x10f43dc8a2d0e72) (w 0xc4c4388a650f76 0xfac41387b7127e 0x1982189c863099e 0x2d842a783f50ae6)) (q (w 0x21a439187330a62 0x13f425884ab10be 0x24fc39c874b0c66 0x1cec3db87bb0f1e) (w 0x21a427e8633106e 0xfd625584b110be 0x2cc2267cb6110c5 0x162c2fc85ff0822))) (q (q (w 0xff45b784e88ae7 0x16cc2da848f04de 0x17545548b750d06 0x21a42cf857310e2) (w 0x2a6c43a84f110be 0x2a1c34045918ae2 0x1cec3a585938c62 0x153c42f8869106e)) (q (w 0x104420485a68e4b 0x1a2438e87248e67 0x1ccc43787b70f1e 0x133c2c8886f0a9e) (w 0x2c2c3dc8771145a 0x13c430883f510ea 0x12c41f5886510c6 0xc4c29885330956))))) (q (q (q (q (w 0xc4e431865110e6 0x218c18987c715c9 0x1ca43bd8b9687eb 0x133c21a8b94899f) (w 0x12c442f88690b3e 0x17bc25a87e90956 0x20ec3a544cf8c66 0x133c437854f0b8a)) (q (w 0x1e3c4fb87550cde 0x21b43db8b0b0f76 0x21a443986330caa 0x194425584b110be) (w 0xfd41f588630626 0xd3c1378256899f 0x129a2c8c4e90d06 0x164428483d7156a))) (q (q (w 0x2dd21ebc86b10c2 0xff41eb846d09be 0x2a6c2d985b507ee 0x169a1ebc5d50caa) (w 0x137e34983ed0b92 0x16b42e480550481 0x10d41f6842d0b4e 0xb7c39e86db073a)) (q (w 0x217c434861b0e96 0xfb626f8836873b 0x286c170804f0d15 0x3ec088811b15f6) (w 0x2dd226fc82510be 0x169c1ae85bd09c2 0x217402783f31382 0xb4417082df0d16)))) (q (q (q (w 0x129c230846d0c3e 0xed40fd83ed09be 0x18dc2bc857b0762 0x196442d839d0cba) (w 0x1ce432a886d0a9e 0x1eec3b1878f0ee2 0xf5c43787b71616 0x217c434886b10e6)) (q (w 0x12ac25884a9104a 0xfd425a87e910c6 0x133c43a83eb10ca 0x1ec2027c8630ca2) (w 0x13e02788710626 0x6c2189c6330b99 0xdd412c439d82e6 0x18941ab43d786ba))) (q (q (w 0x5a41ab43eb8d02 0xfd618282f487db 0x137e1ae84cf86b2 0x265a2c8c9bb0349) (w 0x181a2e4c3db07c2 0x5941ac45cd87c2 0x11e236dc2550c4b 0x2ca4392c4eb01d2)) (q (w 0x1ec61d4850307ee 0x151a3e3cadf0a89 0xd9449a47e98cf2 0x209e0758850904b) (w 0x18ec5b482b70701 0x20ee33a86730c7a 0x16ec2d9824d0bd9 0x1fa425c854490a3)))))) (q (q (q (q (q (w 0x219c5c0854490bb 0x21a643a8873009e 0x21ae02788670a0e 0x218c5bb84bd136d) (w 0x2952436c04f10ce 0x16f428c86551536 0x27dc189866f10de 0x13c443688711616)) (q (w 0x21cc319886b10d2 0x219c431887510c2 0x21864318651009e 0x21a61d185971571) (w 0x2d3c20d83a916e9 0x218428d8acf0a8e 0x2dd2027c04f10ce 0x100427548618bbe))) (q (q (w 0x11e400680e910cf 0x2c5c027486b87e2 0x21b62c98958809f 0x21be287850b075d) (w 0x16cc2dd841f16ad 0x1b1c36c824290e3 0x24a604181b290eb 0x13ac23083e91515)) (q (w 0x106449649a589d2 0x1c9427249bb8926 0x27061b283828e4b 0xe1250dc16309d1) (w 0xfdc57b4a5586ca 0xd6407382f487ef 0x1b5c1204a6586aa 0x1e3c30c4a718d26)))) (q (q (q (w 0x19242a34a8b8f6e 0x10c0a24ab58e4a 0x2bde3c787b695b7 0x1a024dec9bd0ce5) (w 0x105c2724b1784f6 0xbc41ab4b31883e 0x2d2e2f0867e966b 0x2d3e2aa86cd0d25)) (q (w 0x95a5abc5d7075d 0x8644e84b6184e6 0xaec36286ea96d3 0x18e416a861a8dd7) (w 0x1e8e3d186848c73 0x19ca079c0f301d9 0xadc34d4b6f8c66 0x7ec2bd4b778566))) (q (q (w 0x10544ee4b7f8b1e 0x2e0620b8606882b 0x2e2634980d50d15 0x17542e48807075d) (w 0x1e9620b87a48b93 0x2812403cb811571 0xbcc1ae47a58f4a 0x2e2e1a684e89703)) (q (w 0x15e25c9c6f305c9 0xea44304b95879a 0x2e5e20d83ae90c3 0x1a0433e841b15cd) (w 0x2e661d485e895cf 0x14f433285f7070d 0x25543aa893f0e26 0x6ba5cdc7bb0f6e))))) (q (q (q (q (w 0x18cc4f64b9d82b2 0x2e8608f81b0973f 0x1caa5d1c9c3068d 0x15125d2c2e50dee) (w 0x19143404ba793a6 0x2eae28285469753 0x2b25d6c1591055 0x9441ae4baf8502)) (q (w 0x155e2ab85ba9763 0xa7a42ac8551315 0xfbc26d4bb38462 0x2eb60ad8bac976b) (w 0x2b925dbc25506b9 0x53c34c4bb9896a 0xda41c14bbb8296 0xa9c1548692977b))) (q (q (w 0xd944ca8a54977f 0x5340a886969783 0x2d3628c8b4c9787 0xe0a5e2c40f0ba5) (w 0xaa40ef4bc786c2 0xc141ae4bc9854e 0x20aa5e6c3591797 0x2f3e4428013001e)) (q (w 0xd625e8c6330c31 0x245e74bd382d2 0x2f5605182a0979f 0xa7a5ebc16309d9) (w 0x9441ac4bd9858a 0x2f76182868097b7 0xa6a3cec4930f39 0xb141504bdf84b6)))) (q (q (q (w 0x2f8e0ae81b297c3 0x196a5f2c3ef0b59 0x13225f3c5590c5e 0x105c1ff4be9959e) (w 0x2f3a5f5c5bb0b6a 0xbcc1ab4bcf910a 0x64c06e819697db 0x2fc6111821497df)) (q (w 0xd525f9c20f0535 0x202073c35901ce 0x2fd60c7819104f2 0x13a25fbc64f1119) (w 0xb7c30d4bf98a12 0x2ff62de85a897f7 0x17f25ffc30905e9 0xbc0ec4c018b7a))) (q (q (w 0xafc5124c0381c6 0xa0c2d44c0583ce 0x25843ba85fb0af6 0x2bac47d4c07945a) (w 0x1eb660387ac9813 0x762549c2311525 0x4845074c0781c6 0x302e1528298941f)) (q (w 0xa8a606c24f09bd 0x6d2607c1d703aa 0x107c2f64c11824a 0x16ec5b085b29827) (w 0x1fc409086fa96c3 0x305e0ff8730982b 0x7e610081f914d5 0x187260cc54f0c31))))))))) (q (q (q (q (q (q (q (q (w 0x1c141a247098e12 0x30763c6861c9837 0xc7a60fc6e90515 0xc2433f4c2185be) (w 0x1b7e36f828a9847 0x29ae1c8856114d5 0x309638989eb063d 0x2952613c27b0bd9)) (q (w 0x14442754c298556 0x26a2616c15f1857 0xd5a617c123023e 0x123427543d787ae) (w 0x4a2618c75708f2 0x19c2619c005001a 0x123423c4a6194c2 0xebc2388bf8986b))) (q (q (w 0x30e60fa828a986f 0xd0a576c43315d9 0x23b261dc2d306ce 0x2d5a61ec8eb0c66) (w 0x186a5abc60b1456 0x105c2dd4c3f8a9e 0x26c3e04c418b6a 0x11042ff4c43811a)) (q (w 0x1b963728290988b 0x27ca623c09b144d 0x11043ea49f383fe 0x312e0ae81b09893) (w 0x260a626c5d90b69 0x10f42164c4f8196 0x16d4613835898a3 0x27d43444c279882)))) (q (q (q (w 0x1a5c36e49f586ca 0x2439f4c538482 0xa6a62ac90b001e 0x7cc007800903ae) (w 0x7cc007800903aa 0x316605481b498af 0x5b44fd4c5b8226 0xa6c0338b5898bb)) (q (w 0x317e0738b59853e 0xd6262bc01318ad 0x31861238c5f98be 0x318e270848d08f5) (w 0x2064004800f0e59 0x192a632c8190026 0x319e341867f0932 0x2962530ca610cc1))) (q (q (w 0x31a6304860d0836 0x13ba635c1150361 0xc2c1aa4c6d81d6 0x89410f829a98df) (w 0x31ce1ba8a6498e3 0x100223bc48d08ed 0x192a56ec4ef15ba 0x10409f497d92fa)) (q (w 0x2c5e58b867c98eb 0x2a1615182491509 0x16d263bc5e11809 0x6da2eec2490bba) (w 0x2b0c1ac4c798152 0xc0c6374ac3848e 0xf064be83c08607 0x22640b7816b1395))))) (q (q (q (q (w 0x7bc2ec8a2492fb 0x31ee25a87f298df 0x182263ec6790c19 0xfbc2154c7f8baa) (w 0x20fe41f81b29903 0x2a22641c3ef0859 0x5645644c8580da 0x3226036825a990f)) (q (w 0x5a564c16b1591 0x322e05480a5014e 0x2b7263cc12518f1 0x31e40eb8c8d88e6) (w 0x944127817313d2 0x323e21f853c98f3 0xd62648c17306b1 0x5bc0d98c9380d2))) (q (q (w 0x6cc6018356992b 0x325e2a788869807 0x17a2601cc951805 0x7641ae4c95883e) (w 0x326e1288bea9933 0x2b725f3c64f17cd 0x1562555c00d1556 0x39c31782510c9e)) (q (w 0x156600a8bed01d2 0x325633f8c950d01 0x13c458f4c9d861e 0x32862708476993f) (w 0x1cb25eac20d17a9 0xa62651c0a3013e 0x3296160820d0146 0xeba612cc250701)))) (q (q (q (w 0xa82653c44f08aa 0x3132654c02f006a 0x59c2754cab8492 0xea657c3fd195b) (w 0x77a00dc3d10036 0x2dc131801b0d52 0x1a412d401b816a 0x87c0f38c710542)) (q (w 0x162c2fd4263844a 0x3192658c2ad0d53 0x4fa659c2c70592 0xddc5e94cb5808a) (w 0xe7c33c8868996f 0x7401d4869874a 0x2dc29e842f07a2 0x2dcc554401d887e))) (q (q (w 0x1cbc341403b8baa 0xf46041829e816f 0x2dce29784031631 0x150265cc433165d) (w 0x10cc4af4cbb8cf2 0x32fe2ea867e997b 0x33065858a131769 0x24ea661c457075d)) (q (w 0x5a42744cc5854a 0x25b62df896c998f 0x1c141468053068d 0x16a2664c23b1296) (w 0x13dc4094ccb8476 0x333e0378178999b 0x1ee2668c1c7167d 0x1fc24b1c54f12c6)))))) (q (q (q (q (q (w 0x117a669c7eb0cb2 0x9ec5124cd5814a 0x12d43f84cd783de 0x12d43f24cd9919e) (w 0xe941d4845e99b7 0xe4a66fc54119bb 0x19644d44ce1874a 0x3396034829a99c7)) (q (w 0x339e11880830531 0xea428985e90d0d 0x33ae1ef804a99d3 0x2642676c6591021) (w 0x3394150499184a6 0xe8c56f89b699cb 0x89c11182a099df 0x33ce0538a2299e3))) (q (q (w 0xd5c1ac824f180d 0x1f040e4881499eb 0x278c2fe49839306 0x10f44454cf789e2) (w 0x33ee11885b899f3 0x152267ec5071331 0x33ec1464cff947e 0x340607a814699f7)) (q (w 0xeba681c09b0351 0x44c4154d058c8e 0xe642ae4d07821a 0x1e562b487948abb) (w 0x318a2adc5690ab5 0x15b42f54c6381d2 0x30be0938c2e8bd7 0x341a20ac3950829)))) (q (q (q (w 0x14ac5964d07822a 0x1ef600987bc965b 0x31da684c11316c9 0x14b459c4c7783de) (w 0x14ae295897e9673 0xfc24bfc1d314d5 0x73c6294a6b93ce 0x31be0f38c6e98a7)) (q (w 0x7e20b6c16d1555 0x158c42141f9839a 0x21ae4f3886a9087 0xffa00ec5250039) (w 0x2aae2d985b500e2 0x31423dec1f30f79 0x149457c4c518a4a 0x1566179855895f3))) (q (q (w 0x3032602c1ef1809 0x14a44194c0d801a 0x342e13985e89067 0x15ea5fbcbf7110d) (w 0xa41024d0d8a9e 0x344621f87e29a1f 0xa6c672827304b5 0x29661d18a589a27)) (q (w 0x2aaa68ac75f0aa9 0x345e2b483ab0ada 0x34662b5856d0c11 0x9ec13789d51809) (w 0x84c1058a2493ab 0x296652c859c9a37 0x2d6268ec1591741 0x162c48b4d1f80da))))) (q (q (q (q (w 0x348e0ad81b29a43 0x196446c4d25814e 0x34a632c88ce9a4f 0xe941d4848d16c5) (w 0x16cc038825696c7 0x6d2696c5b51a57 0x31042f64d2f814a 0x162c48a4d318b6a)) (q (w 0x34d62c589109a67 0x236a607c013181d 0x3841ab4d3794ea 0x34ee2f086829a73) (w 0xf062f083c11695 0x198269ec5050d05 0x146451f47838f06 0x242c319890e9a7f))) (q (q (w 0x27243198c54921f 0x243c004800f0026 0x350612885b4921f 0x7526a1c2e90f79) (w 0x11043f041d58026 0x2484319891e9a8b 0x35261308a709a8f 0x1e1a364c6c90e1d)) (q (w 0x1982387c62f0c9e 0x31b41ab4d4b8b16 0x94462f4c6d82ea 0xe541d088509a9b) (w 0x5a427548518732 0x35461fe87569a9f 0xd741ac83731a85 0xdbc17483529aa7)))) (q (q (q (w 0x355e17883549aab 0x32726acc6571535 0x2e643254c9d83da 0x35525cccc9518ce) (w 0x16f42fd4d5582ca 0x35763c6861a9ab7 0x357e69882770b69 0x13ba52cca5918d1)) (q (w 0x1ea45b74d6187d2 0x358e0ba8b588f53 0x18cc2c587ad0ce1 0xb7c19047ad8b7e) (w 0x359e1b883569acb 0x13ba6b4c5490805 0x49460a81710e3e 0x1fc43f787f7148a))) (q (q (w 0x1c7c270882e8e3f 0xebc1e9852d0fca 0x100c3fb85030a02 0x35a43f88ab70fde) (w 0x2adc28187f1147e 0x13863f787f70806 0xe0238fc1251829 0x4c37d482f93b6)) (q (w 0x1fdc00487f7001e 0x1184384834893b7 0x1c2627584e50292 0x4c00780090eb5) (w 0x240eb4a459206 0x153c4724ab78026 0x35ae1f788de982b 0x1fc26b6c451075d))))))) (q (q (q (q (q (q (w 0x8ec4444d6f8206 0x2ee43ff4d7190ee 0x272a5dcc40311f2 0x35ce00780130012) (w 0xa7a4bcc9791841 0x96e002803104b6 0x2012640c5291901 0x35bc43e48058a52)) (q (w 0x320e64188889aeb 0x35ca6bbc00f002d 0x243984d7391e2 0x23fe47f800f0026) (w 0x10b262ac01318a9 0x1a22373c28d0dce 0x26c4a94c1f983e 0x540bc495395f2))) (q (q (w 0x1e146584d798022 0x1b7c1c04d7b855a 0x356e1528d5a8dbf 0xe0a6bec09b1029) (w 0xb741924d7f8376 0x1641214d81819e 0x75a6c1c343068a 0x14826c2c1110236)) (q (w 0x14860c8818d00fa 0x19846c3c3cf0b29 0x22449e4d898cc6 0x15d46104d8b8556) (w 0x1a243cb87030cc2 0x2f40254d8d92aa 0x7fc48840bd87be 0x363e14789811112)))) (q (q (q (w 0x2b7a166c2250599 0x12fc46985191156 0x1fe40dd881a9b23 0x365624a84c89b27) (w 0x136a6cbc44112cd 0x8341504ba39746 0x22604488109b33 0x9a4319863d169d)) (q (w 0xe0a5a7c6730cea 0x1c744fb8b4f0a66 0x1ca2299c6891616 0xda45864b4f89f6) (w 0x366e0ad89a8961b 0x366c0d94d9d98b6 0x367e1288cb69b37 0x574601cc030361))) (q (q (w 0x110c2b9853a9b43 0x368e25584b10e56 0x20426d2c27b18bd 0x12a42a14da79b42) (w 0x36a65bb87928a87 0x198425582ff0c82 0x1caa6d5c3830cca 0x16ea6d6c4fd09f6)) (q (w 0x12c45844daf87fa 0x2d3e27e8b4e9613 0x2f8a6d8c2ad10c5 0xbac1ab4db3814a) (w 0x360c0ee82069b6b 0x359416f8c21004a 0x81a0eec70513d6 0x5844d44d83804a))))) (q (q (q (q (w 0x198433585fa9b6f 0x36ee0ac89fa9b73 0x36f646d8d3717f5 0x133626684811325) (w 0x15ea4c9c0a50365 0x343e2c58b231a1e 0x81a6dfc0a513bd 0x1742103c6930da2)) (q (w 0x94c14f45d18822 0x370e3cb8daa9b83 0x16a2511c09f1445 0x8441504dc58eea) (w 0x37260ad8a969b8f 0x13ba6e5c0a91351 0x16c623a862f0b62 0x173a6e6c14f0d15))) (q (q (w 0xafc36045cf8d8e 0x277c4aa4dcf8586 0x149c0e18b529ba3 0x3756203872a9ba7) (w 0x18326ebc07b0d81 0x1b740ee4dd988b2 0x77602c86970daa 0x151436ac515194d)) (q (w 0x2b7c6eec5491bb7 0x37863e88ddf95c2 0x35fc1c187f1037e 0x233c4ef89550e26) (w 0xd9445588d31ba6 0x66c1c14de39022 0x25545998afb0e26 0x379e6f188949bcb)))) (q (q (q (w 0x70c0df8de1119d 0x6ec3f888ab11a6 0x33c01281dc9bc3 0x359461083450686) (w 0xe0c38989eb0e0a 0x141c27441dd85be 0x29c4d489e508ea 0x1c4c4aa84030152)) (q (w 0x52455049e58706 0x2a860da81b31512 0x25544eb870513ca 0x379c1b283830e26) (w 0xae462249e5912a 0x7146dd87f0988b 0x2a405387d11352 0xa946544de9814a))) (q (q (w 0x1c4c12989a91316 0x6cc3828a8901c2 0x27946f48aa1036a 0x2a866f3889506ca) (w 0xd46f5c06d1351 0x6cc070883f1512 0x2a844f28de9036a 0x4345ce483f9bce)) (q (w 0x20fe327883e93cb 0x27dc1a18a351b79 0x1c4c38a87050f16 0x20d445481dd0706) (w 0x29dc46d82df06ca 0x282c6b241dd8cce 0x6d40d980fb0292 0xd9414081dd1bd2)))))) (q (q (q (q (q (w 0x196c2b888db05be 0x379c44a887d107e 0x20fe4eb895483bb 0x38414f8ca91bd5) (w 0x7146ce87f09417 0x37a40da81b301c2 0xd1c0418bb2946b 0x20c1504a77834e)) (q (w 0x25dc3838a769543 0x100c66c895e8e0f 0x275c57d4977919e 0x29de0da868d01f6) (w 0x2e762018cd915c9 0xa725d9c1070d15 0xdec360429d8462 0x166463f4d9d86f2))) (q (q (w 0x1a0c1ee872e9bcf 0x2cfa6f6c5e11bd7 0x162c52e4def854a 0x146c4674df18cc2) (w 0x16f432e867d129a 0x18c422085fd0bfe 0x24fc51687551be2 0xe0c38b87190e36)) (q (w 0xb0c16088d90fa2 0x1844408835f1b3a 0x285c6f74df1854a 0x19143408def8a22) (w 0x237415f82c30d82 0x2cf43e84df383ba 0x1b041c382c10e32 0x1a0c32285bd04ee)))) (q (q (q (w 0x23646f782a50d02 0x77446e8df11be6 0xe0c6e88712967b 0x4aa6f7c35f1ba3) (w 0x96c0a2814701e2 0x344c1318a2b0092 0x177c2ea83af0d82 0x1a0434186430c8a)) (q (w 0x22ac0ee88dd1bda 0x32e4306404991a6 0x344c12d864f17e2 0x285c1ee88cf0baa) (w 0x13c4288872f0a36 0x22ac4698ded0092 0x2d62024c1dd11ba 0x9cc13e819317de))) (q (q (w 0x184452e4cb99156 0x1e7c5168b049bdb 0x16f46f6858b0cc2 0x23643418631119e) (w 0x1e7e0ee88dd0d02 0x152c2c584330f05 0x234c2ed8adf1bda 0x25623c1c5bd1156)) (q (w 0x1e0c2f4841b0a86 0x18c465c879f13be 0x237434088d90d06 0x1c4c6e1454383ba) (w 0x37b459f89550b16 0x144428d8a17119e 0x37bc02488d90a86 0x237441a88d1167a))))) (q (q (q (q (w 0x1f42024c61103ba 0xf7428445439672 0x1e7e0188bf08f07 0x162c3308aa30bf5) (w 0x2a8e66c89588bf7 0x2bea59ec4f11739 0x37444ef8aff067a 0x1244088d7510fa)) (q (w 0x1140644049912a 0x36745d486c0973b 0x2fc636886929753 0x35940128219040d) (w 0xd841b182df063e 0x236c16f8de49973 0x225443e89df1022 0x2cfc6c68cb89b3b))) (q (q (w 0x1a24381883511a2 0xb7c585878d0c36 0x18c4140887d11b6 0x77446e835f0d02) (w 0x1244ef8d9d112a 0xb7c02488da9973 0x1c82024c87d112a 0x15c6c6c47f080e)) (q (w 0x14e429d8105020e 0x24e42958b2d09b2 0x1c2c35187490eaa 0xf0c4678153068a) (w 0x1444397851b119a 0x234c46888a913be 0x13c440888ab106a 0x100c2828a168e17)))) (q (q (q (w 0x1c2e385887c942f 0x41408380551b19 0x2cb426c85390a76 0x1d540d281a70692) (w 0x1c6c35d87050e8a 0x2cb26c6c1530e26 0x15402b83491386 0x69c08281070d16)) (q (w 0x2e724e1c153034a 0xadc3e888d908ae 0x270c0418693056a 0x20d446888a9034e) (w 0x90a4e1c2a502a6 0x101c39486dd07de 0x14e429d805d08fe 0x1d3c1a48b2d09b2))) (q (q (w 0x1af435d89c51426 0x54c6c683871386 0x146c46683c3119e 0xd8c1b085110e5e) (w 0x234c46888a90e16 0xa0443e88ab106a 0x90e50b84f11022 0x14e41b1847f16d1)) (q (w 0xe1c20384d9063a 0x26e43a78d7f178e 0x1aec6c685911426 0x24e43a386bd0d7e) (w 0x23341e188cf02a6 0x22a4288872f0a36 0x22ac41a88d311a2 0x90c3f88d7509e2)))))))) (q (q (q (q (q (q (q (w 0x22540248cb9142e 0x20440ee88dd10fa 0xaf41608ba88093 0x20446f080488487) (w 0x316c03589a88093 0xc766168c5d0d1a 0xc7446685290d11 0x2d440ee88dd0092)) (q (w 0x1c2e2018954863b 0x162c3878aa911b1 0x132433286430916 0x2b3c32784a911aa) (w 0x1c5c49f870b0a8a 0x236c18e83830e26 0x21f444a82d105be 0x26aa18ec1dd11ba))) (q (q (w 0x1c2e0d881b3021a 0xc8407d8a390689 0x27ac382887d112a 0x12418e83830e26) (w 0x1c4c5598c1a863b 0x90c46d82df0702 0x28d43e880a5054a 0x279462d8d9a8487)) (q (w 0x24e650581b28e1f 0x26ae3e880a51a5e 0x12418e8243146a 0x225443e81dd11ba) (w 0x29c0ac89a88487 0xc7662d870f0e16 0x100c551470b8092 0x1c3c5f485448e1f)))) (q (q (q (w 0x237434086310c86 0x24e40da470f83ba 0x6d40ac8dca9273 0x5544ab49c38362) (w 0x56406d819093cb 0x2a405389a91386 0x236c16f8a7701b7 0x12443e870b0e1e)) (q (w 0x90e44a824306be 0x304385c497032d 0x1c3e2a28547194e 0x1a024bcc97911b5) (w 0x151c20149c3892a 0x151c2618ca69417 0xb7c5994a178a8a 0x233c0e38b3c9473))) (q (q (w 0x90c18e87f10a36 0x1260ee88dd0092 0x7761158c7f04c5 0x90e44a8de311b9) (w 0xa442bf823b0aa9 0x1ac4084801f004e 0xb4c16e8bbf0d9a 0x7fc18f83231842)) (q (w 0x36f42998ae284c7 0x23442cf864f11b6 0x1e3c4678365106a 0x100c46e88550f6e) (w 0xb7c52e453391aa 0x235c11d89f514ef 0x2d0413182a90a66 0x1d8c1b288cf0e3a))))) (q (q (q (q (w 0x1a2437487030f6e 0x215446888350332 0x218c121840311ba 0x90e44a887d0092) (w 0x1c0c16e8d811665 0x15545bf45338d12 0x1a2c34b86930eba 0xc8c11c8233003e)) (q (w 0x252c4f587610516 0x1c4c16f82d305ba 0xd944c58c25105e 0x2d5c2a4455583fe) (w 0x23643e88459166e 0x234c15282ad0556 0x8e434c482f9156 0xd0c0fe80cf0ebe))) (q (q (w 0x30846b28a8f0aa2 0x22a446d8dbd05be 0x193c46a4a8f906a 0x1c143c58a8f1547) (w 0x15544c5871313d6 0x234441a8243105e 0x23741b2859f1152 0x225443e804910c6)) (q (w 0x19d42e288428aab 0x1e9c169863b0cca 0x25544fa89590f2e 0x107c1d7463b86ca) (w 0x2ace3058a2b151f 0x183c065827d0bd5 0x275c3ce83e107c6 0x152427884a90c76)))) (q (q (q (w 0x1f4422c8b370fd2 0x263415282ab054e 0x22a40ff898f11b2 0x2374455883511a6) (w 0x332a13ec8d70476 0x1a4c3ae85c70aa6 0xb7c16e868b0d2e 0x1dbc66483431876)) (q (w 0x1c4c0fe81f70e0a 0x8ec1b2898b131a 0x2cdc54787e88c1f 0x1f4443484590c16) (w 0xa9415682ab11b2 0x235c13e88d50c1e 0x234c46888a90aaa 0x218c43e88ab106a))) (q (q (w 0x225402488dd0486 0x9f6504831e8487 0x235a2aac1f7063d 0x52c6e6460f8476) (w 0x2eca31dc6930297 0x34545bf479d820a 0xb7616e87e70d32 0x6c4434c15f13ad)) (q (w 0x2d041318380931b 0x1c7437487030ec6 0x30da4c7c6890f6e 0x17540af83dd15ae) (w 0xe0415282ad11b2 0x263a504c8ab11a6 0x100c41a88d11ba6 0x23624c7c87d119e)))))) (q (q (q (q (q (w 0x263c44a4a8f98fe 0x28324c7c04910c6 0x8c411d88d70baa 0x1ad4084801f0522) (w 0xa9c16988d903be 0xc7c19182ad0552 0x1ba43818b410702 0x1a246e985330e3a)) (q (w 0x21f444a883511a2 0x100c121804910c6 0x21f444a8979119e 0x16b446b45338806) (w 0x1b3446685531412 0x1f9c5df815500b6 0xa0c1a1834705a6 0x1c744088381054e))) (q (q (w 0x1a246e989c50ee2 0x234445486111616 0x100c1218895106a 0x21f40fb81fd119e) (w 0xe02169c04910c6 0x271438e83430506 0x236c16f8b0b0d12 0x21f444a853305a6)) (q (w 0x2354201804910c6 0x14ce0e1881085a7 0x1902169c98f05a5 0x12d45398b190912) (w 0x1a6c047879304c6 0xa2c00f82a90fce 0xc8c610833b0522 0x1c0c49f8763063e)))) (q (q (q (w 0x7fc34487b70dd2 0x2a8c131c36106c6 0x199c20188cf05a6 0x21f402488630486) (w 0x22a44688835112a 0x1a5c11c89e492f3 0x187c31a80d308d2 0x1c9c585878d0c36)) (q (w 0x25d45e285aa931f 0x4b40e3805b12ee 0x52c06781090d2e 0x263c2a8823b12ae) (w 0x1a6c35a86cd0efa 0x15540fe81df0d26 0x1dc438e87031842 0xb7c585868915f6))) (q (q (w 0x22a4131897911b6 0x218c43e883511a2 0x100c12186670092 0xb4c1b08363119e) (w 0x2a3418f4263912a 0xc7a169c1ff1962 0x14444f149319262 0x55402d88cd0b56)) (q (w 0x16242c58a8e82ab 0x9c147857d054a 0x18dc30d4977803e 0x25e63ae81df0aa2) (w 0x25604a808f0d2d 0x182a4c7c6430d01 0x1f4422c89e38baa 0xa9415682ab11b2))))) (q (q (q (q (w 0xb744bb832293cb 0x8cc4a589eb0ec2 0xe0436f87130472 0x234445488d713ca) (w 0x274a16ec1ff106a 0x15242a380c907c6 0x25de45588d30106 0x66c07d81b11021)) (q (w 0xd1c19183830292 0x252c4e289b90e26 0x25dc54a86e10dc6 0xaac46c87d108b2) (w 0x8ec36f82a5055a 0x183a16ec1ff05ba 0x9f6612827d13ca 0x7fc13e82df05b9))) (q (q (w 0xd1e3f488d885bb 0x183e45588d3055a 0x24fc3c085fb068d 0x183c14586e31296) (w 0xcec46d86810c86 0x7fc45588d305be 0xd1e16e851b06be 0x16f42ea82d311b1)) (q (w 0x11642a342d38d06 0xaac46c87d10bf7 0x8ec145860f855a 0x1c044ec82d311ae) (w 0xd7c28d8347063e 0x29dc169c1ff05ba 0x124431824304c6 0x297216ec89510fa)))) (q (q (q (w 0x8e4119869712f2 0xc841a28343019e 0x1c4c4f587050f16 0x22a446b89e50702) (w 0x7f4169883511a2 0x151a119c27d03ee 0x1f4422c860d142a 0xa9415682ab11b2)) (q (w 0xd0c38287130702 0x234c16e82330476 0x98c16988d51156 0x21f402488630486) (w 0x2c7c3314233912a 0x4bc067810884fb 0xa341a486630346 0x1a943cb8a4b070e))) (q (q (w 0x1e2c57b871d0dd2 0x193c46d861b0f22 0x1a4c35a86cd0aa2 0x24c40fe81f703be) (w 0x18c446a883511a2 0x28b458e85fc825f 0x1f1c3f841a38e02 0x7f40ef869701fe)) (q (w 0x68c18f85550642 0x176c46c812f0472 0x1a0c34085bd0baa 0x234445488d713ca) (w 0xb4c455883511a6 0x183c498412f8a36 0x33c0aa86968347 0x2c2c57d89570ee2))))))) (q (q (q (q (q (q (w 0x9f20aac8351152 0x18c46658773127e 0x154c34186810b7a 0x24fc6c442398c22) (w 0x1c241f485ab0ee6 0x2b6434186310b7a 0x1a0a13ec51b13ae 0x35d440843478a36)) (q (w 0x125c58785e88693 0x151420d8adf0992 0x17bc1a38547159e 0x234c11c88db04fa) (w 0x7dc2cf82d31156 0x21f428d823b0346 0x1a6c366876d02aa 0x7f40fb81df0d26))) (q (q (w 0xb74097823b0346 0xd7c1b183610a36 0x225441a88d10466 0x90c024886310fa) (w 0x124c559404984c6 0x233428d8998825f 0x22ac469814902a6 0x68e329804882ab)) (q (w 0x269c0ad815919c5 0x2d043e887f11a12 0x255442a87130556 0xd9446784030632) (w 0x2e7a119c049112a 0x233c3f88cd9038e 0x374c18e88108473 0x90e44a88cf06ca)))) (q (q (q (w 0x8e4121823310c5 0x68c46d8dd31022 0x225446e8365119e 0x9b413b85b88467) (w 0x90e2288cc28473 0x1b02131c23b0685 0x275213ec2c9058e 0xcd436083c1057e)) (q (w 0x308c19842d38666 0x1d1c5d180fb06be 0xa4c360803b09e2 0x8c42ea80490586) (w 0x19fa16ec89502a6 0xb0c0ee45538616 0x154e187855283bb 0x1c4c66c8cbd15dd))) (q (q (w 0x100c46789550f2e 0x69c013814a8aab 0x163c04186930352 0x8dc4b1857b053e) (w 0x344c2d481f50462 0x7a417c8a250b7a 0x2c2c3b886890d86 0x183e2a787b70ec6)) (q (w 0xec35ac5111199 0x33c216ecdcf05ba 0x31fc51284331706 0x16cc1f482dd13c6) (w 0x31dc46985d51476 0x2f7a16ec7bb0e72 0x1b8610586df99ca 0x235c5c7860f0d82))))) (q (q (q (q (w 0x155438982d305ba 0x29fc46a8c7712aa 0x204432b86530f2a 0x20d446988d11152) (w 0x1242018319112a 0xc742aa42d391b2 0xb4e46c823305a6 0x1c4c3cb8dab070d)) (q (w 0xd8434d8da28aab 0x183e33282b70566 0x343a371c10f1351 0xadc159836117e2) (w 0x1d8c1c383830a9e 0x25543db87130aaa 0x20d446888d50b16 0x155644a80490632))) (q (q (w 0x1d3c2c5860f1ba5 0x22a44aa87970f02 0x183e2cf883511a2 0xa9415c89ab1021) (w 0x195c46a8b3f0c1e 0x199c4678403112a 0x1552307c04910c6 0x195c33388cf0806)) (q (w 0x8cc024860f11ae 0x28ea169c86305a6 0x7b40d18a9b1a56 0xb4c11985d50502) (w 0x95c13783c08aab 0x2a6c51d85b300e2 0xb4c14085550346 0x12432b82330baa)))) (q (q (q (w 0xab42018b3e8aab 0x1556169855511b2 0x1902307c6570091 0x19063308665090e) (w 0x1c8a29ac5350ba5 0x1de42bc847d0766 0x174c2c48451075e 0x182430583dd0fa2)) (q (w 0x2cfc15282ab054e 0x332c2d685bd0816 0x17bc0d188db0a9e 0x22ac46988d11152) (w 0x1dc446a823b0cce 0x100c3db87631616 0xab44c24701912a 0x100c4aa870111b2))) (q (q (w 0x8cc2aa860f11ae 0x1df42e9423385a6 0x332c2d6869b0816 0x15562c5896e85a7) (w 0x19c4d4470191aa 0x34744d381b51a12 0x16b2384c1150632 0x1d1e2a78b0b0ee2)) (q (w 0x20443f887090fa1 0x8cc0e181c70392 0x2d4a119c8cf0092 0x1c2644a88dd06ca) (w 0xcc4512822b0c11 0xb440db8297052a 0x2f041a18c2f0292 0x16d4118825313be)))))) (q (q (q (q (q (w 0x2a6c44a836511a6 0x18223b9c0490ca6 0x16f43b982a514de 0x1c144fb893f0ce2) (w 0xd9438987150e2e 0x22541b28383112a 0x2dbc64f894e8e0b 0x1c5438b89f7127e)) (q (w 0x1c1446c83830ee7 0x8cc32988db1a6e 0x12444a88dd06ca 0x197a382c8d50e12) (w 0x133432fc579078e 0xb6439985c71086 0x2dbc338848101b2 0x27dc49f8c19187e))) (q (q (w 0x1c5c3b0876f0f16 0x13362a787130e2a 0x194c46d8d370706 0xd9441a88d11152) (w 0x1c24024889511ba 0x218c38288d711aa 0x31ba382c0490cae 0x1d8669685b504da)) (q (w 0x1ebc38e882f14a9 0x8cc3b085bd0ce2 0x2a6c140889506ca 0xab43b98a548ec3) (w 0x8cc46a876111b2 0x1c1444a88dd06ca 0x195c0d18d3711b6 0x2acc2a447618092)))) (q (q (q (w 0x1dce22c8547166e 0x236415287918fa2 0x13343d68a551852 0x234c46888a90a9e) (w 0x13361b288ab106a 0x235c266865711a9 0x68c46d8d370ec2 0x8cc46e87050e12)) (q (w 0x14aa0d1c049112a 0x352c46c44cd8136 0x1a0c34085d50c62 0xa94383835f0a36) (w 0x20fc3898797070e 0x68c119865711aa 0x12444a88cd02a6 0x8c41f787468e0b))) (q (q (w 0x20c1c382a5053e 0x23543dd86a30a56 0x12432988db112a 0x235c4aa87130cae) (w 0x1c1646680490e0a 0x16cc4c8844d07fd 0x26aa384c5d50c16 0x1c243a3c8d90572)) (q (w 0x25543898387054a 0x1e5411987051022 0x2892384c0490346 0x234c2ea82dd03ba) (w 0x5560aa870683bb 0x5541af869f15b1 0x23540ee88d90b16 0x8cc0d189550f2e))))) (q (q (q (q (w 0x15120aac2a5112a 0x55440887470b92 0x25543898387054a 0x1e54384850507ee) (w 0x8cc45588d30cae 0x24e20aac0490346 0xe0c1af851b01b6 0x1c4c06dc387054a)) (q (w 0x8cc382881112aa 0x2b0464441dd8346 0x69c1528083053e 0x52406d8811070e) (w 0x1a8c3b8878d134a 0x153c38987bb1616 0x141432b88d512aa 0x236c0aa88d703ba))) (q (q (w 0x68c11980490ca6 0x5562cd83ae81b7 0xab4155879111b1 0x25543898387054a) (w 0x218c11988ab11a6 0x7764eb80db81b6 0x7742828ad30a89 0x68c11980490ca6)) (q (w 0x21ac245854485bb 0x22ac2ea85df07e2 0x194c119850505ba 0x68e02481a303ba) (w 0xae43e88dbf1271 0x1e1435441dd854a 0x68c46c89df03ba 0x36c024865711aa)))) (q (q (q (w 0x235206dc2dd0b7a 0x68c46c86571af6 0xb742de80db10c6 0x7143f840db8092) (w 0x1fa43e884c30347 0x22ac46985fb0a8a 0xd943d48a7c83bb 0xb762788049112a)) (q (w 0x237406d823303ba 0x1a7e1998d0087ef 0x8cc1fb851b03b9 0x56c61741dd81b6) (w 0x20446f481b50366 0x183c38043f79bc2 0x236411985470866 0xfdc43182ad03ba))) (q (q (w 0x77446c80db0092 0xb7646e82dd03bb 0x267a11cc06b0471 0x146c0ee43f788aa) (w 0x269a0eec23305ba 0xb766f0881110d2 0x2632307c15f0361 0x132424b8b3b185e)) (q (w 0xc64567854505ba 0x275a16ecde11022 0x1240ee82dd0a0e 0xb9a06dc0db0466) (w 0x91c63441dd955e 0xb7612786248467 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,203543699398976242476939802418115188018589915515330574),(14,479173073410974450646344410554907928698894),(29,1139543212648267957),(35,7822338328240803946633),(36,14362820790),(39,11677712430),(68,963857184830136335),(74,122406174417886809864421391),(91,9335115476166841483452),(94,941344690694856838),(109,1753274),(115,103366643761299),(121,64383048328715367900954771),(151,72846193342493847952310448),(165,117570471193471488694116358),(170,72846377841457033391915177),(182,128657558593683),(209,117657944989713),(229,80273610948643),(234,564559297457987292910505246854),(235,873792345753075846),(236,873796743799586950),(237,124804368777350),(238,2312358120432819174024336059219974),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(252,2089335797133173826439968242941962),(258,10846928735012546469894),(259,2069053383298060412922936460328966),(260,10847144912192706764806),(266,1035927981128999046),(281,623994626214584604382704558251),(284,1058443230822129803),(288,10994520702001000833034),(289,8892357580805304238225),(290,10994736881380184383498),(299,837765199746654346),(300,1053937981860438154),(301,70729023428980979902242951),(302,1053944579064422538),(305,11585037196439035723823),(318,1085485170021507217),(334,792729752825872427),(358,1080965627274182828),(359,1080963428250878096),(361,33067857343278268256500813882572209388418291269666),(366,103366643802251),(370,11289668611578937106450),(371,11289920815357093109778),(378,1089971177462849682),(379,1089973376486105234),(384,15385107008019447037972),(385,102816753819818),(392,8117522242974715674764),(393,14020088509202183315548),(398,117659489525913),(416,7505387856700126030729720984199195),(419,139104060448956),(420,963870386419859479),(457,126457260597382),(462,120409073901718),(475,100957333674376439123230792),(478,126458200129735),(479,117661167575174),(480,9335142504910625865901),(488,96768768688143),(491,76473192009122789901680778),(494,132506990485680),(501,76473524199153047258488986),(502,120409141239986),(504,8634067138824709439682),(506,1089975025887764626),(507,123708548259985),(511,119860459298954),(512,128656552321162),(513,1835103),(514,128657491845258),(522,1026942225639629000),(558,130307833028746),(564,1522266157712302098),(565,1522279351851835410),(571,995415378779332754),(572,1089988771796639890),(573,1089990970819895442),(614,10551947470166701637663),(615,73146911988722182323912850),(623,8929066404872709161106),(624,121506236194840),(639,307039356319764441765379637314),(644,9335079443522806939842),(656,623989487689465360405738193041),(657,29319845736440270149648410),(661,10551947470165694996494),(665,117658348167201),(666,2515296122368525333366585419956258),(673,10552501459649105747994),(680,194620672491619),(681,139104060121269),(682,508963389050585136),(683,1094503917571096746),(684,9003105586046356021395),(685,1859799),(686,16242262243),(697,500916249433730844048614312445708524388418),(712,240188780772685932243049463830),(713,1441290983744380960),(714,13282160193960348811304),(718,128108541313192),(720,567652471836953652352421959925243681923154),(721,34156102471246049372717073),(728,604188190085763263703031169171),(731,581900735574752482063663251626),(740,76473450479740094625972418),(741,1094504467595583690),(742,1085497267132694729),(743,2271899778577775211286597128749090),(744,2515288693821595332952751874785324),(745,13429788193594314162220),(750,1139539913509036205),(755,1135039063399416012),(756,1080994218401956012),(757,1135037413930541228),(758,1135039063399170220),(765,132506252443793),(775,14698143894),(796,13651153627726985224245),(797,16616688732437931716369072554770653190),(800,13873626950668336824372),(804,1026940026280878283),(805,134706416484532),(806,16443482301),(815,113652235435006656753975369),(828,8892357587952331268290),(836,3539038),(837,14351864145614343323654),(838,14698143886),(839,14499438098204019736582),(840,14647012050793696149510),(841,14315123789751604543522),(842,2312442300355490579888528234397714),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,131953073455153),(847,972878136973926536),(848,1914089222441615402),(849,3514655),(850,3547451),(851,1914056233065988110),(852,1657386792527913008),(853,3350793),(855,3481873),(856,3186967),(858,139103053725786),(860,3318043),(861,3383583),(864,117659825176744),(865,3547423),(866,14499591230488700059682),(867,14647165183078376472610),(868,11695686131284848214050),(869,14499591248083033849922),(870,3187043),(871,96217939001483),(872,3186983),(874,8412728729037776109713),(875,3186987),(877,129205234262155),(879,8633913992795529773222),(880,70729023460506727251017897),(881,7896030706402270986374),(882,423364206314962958),(883,28412708573288342992797710),(884,3547439),(885,2271877479334687806636249575604240),(888,3186995),(891,3350835),(892,3187015),(893,684627416971264024),(894,1103514963975757970),(895,981864992377716831),(897,3547447),(901,990911229328851084),(902,87421510336535),(903,68917073743765615523799185),(904,80273610948709),(910,3547457),(911,7932816107608877383704),(912,2028448957264014187361744988487686),(913,14647165200672710262850),(914,8929215044004330766538),(915,3318099),(916,14942313105852063088706),(917,15052993570294320398402),(918,711649014735487006),(919,1139536064882999490),(920,1035908187906162790),(921,1630361895557636173),(922,3023183),(923,51682013134862),(924,3514703),(925,3187027),(927,1089951383434608754),(930,3383643),(932,3514715),(933,111838108835827811588194388),(934,1080944184179867760),(938,3514721),(939,986403780672577675),(941,1053922586415644778),(945,3449191),(946,15369715807),(948,2271889873848535090615370251567138),(951,3383659),(952,3416427),(953,8892357587951123038353),(954,3481963),(959,125903880405126),(961,626470506366924345523415040176),(963,15705358563),(965,3383667),(966,3416435),(967,3449203),(970,1859767),(973,4280081525947423653920),(974,117570471175457090184601610),(975,1049465169229701263),(977,9335115471769533120691),(978,623994626214575619725585899720),(980,563013181648896060),(981,7785480286),(984,8929282601297611768013),(985,76171219020309195453202601),(986,563013732344250460),(987,3440734),(988,3473502),(989,3506270),(990,1026919683100868776),(994,119858445148206),(1011,16616688732438838669006218255830958086),(1012,8892357587952868163778),(1026,1558304301049856026),(1027,9298244509318241714379),(1042,563001634427633696),(1043,1053958323832209555),(1045,819735405792378934),(1049,58830046847058),(1051,14315123807345938333762),(1053,63144820480375838162978865977171083298),(1057,259998541189180248672323338274),(1058,7896026202252887867535),(1060,1053937981860438171),(1062,8633918497494601515146),(1064,1135039063264878779),(1068,1135006073687965820),(1070,8892357587952868188354),(1072,1139543762806735053),(1075,8634067138824306376842),(1077,73148646153823890047664332),(1078,11807055738832425779232),(1079,1026942225773822146),(1080,9298240006267967611082),(1082,2150183021712667094620374800023562),(1151,1035926881885814886),(1159,9298248983227028275317),(1170,131951059410991),(1171,13577366650333239574576),(1172,10671570959),(1173,196819561537571),(1174,8412692695292954902722),(1175,2629919),(1177,1035951067181686880),(1178,51681073430560),(1179,1080987066072694873),(1181,29058531360),(1182,3468204076233776087054),(1183,3449209),(1184,3088705),(1185,63778654126112),(1186,175929444007953),(1187,8264979067335235330075),(1188,8412692696941886718105),(1189,3383599),(1190,1585320401054597151),(1192,29319698112917294823981078),(1193,279803768798023839748473479190),(1194,3383390),(1195,423370803921633306),(1196,7785398360),(1197,4612122917624390877215),(1198,2891870),(1199,436900846807679008),(1200,3481959),(1201,4243233078744483151910),(1202,522479686094930008),(1203,4612194984015461744688),(1204,134706416525492),(1205,139102985822269),(1206,4612194984016132948048),(1208,1058448728514674830),(1209,11142297321521979711530),(1210,175929444130848),(1213,15839617219),(1214,8264857502583775559738),(1215,29922832695026112912244742),(1216,11142315338119512449038),(1217,123155906691105),(1218,27649245216),(1219,8965991420966902775942),(1220,968374535870169230),(1221,175930249535536),(1223,1139544311153205436),(1224,1062978716488294539),(1225,96217939001489),(1226,1445688469694529562),(1227,1139543212648366288),(1228,8412728728488691384474),(1229,1139543212648317130),(1230,28411970586423007132172302),(1231,123709018415257),(1232,118208171548814),(1233,118208171557017),(1235,87421510426678),(1236,117657543196806),(1238,8302003194510626160776),(1239,76168193357941247314985006),(1240,6752269523437428572296),(1241,2892097),(1242,3481935),(1243,132506252411081),(1244,3449143),(1245,1026942225639678146),(1246,563013731270230048),(1247,85221144477754),(1248,175930249535520),(1249,1139531666568159420),(1251,981864992377716826),(1252,1134987379708313724),(1253,1008886590141939808),(1254,837749804301860922),(1255,837756952268292154),(1256,2028448957264014187371642338213922),(1257,9335079445721964413122),(1259,14631485535),(1260,3481903),(1261,810742502202212376),(1262,8412710712439907877058),(1263,14362591327),(1264,64080595611984007657504902),(1265,1139543212648169648),(1267,14765744323),(1268,14698438810),(1269,3383607),(1270,63777580482592),(1271,16980418780),(1272,28411786127989469291397134),(1273,3800452647788931833870),(1274,563001634427650090),(1275,3416445),(1276,16980418748),(1277,87421510426771),(1278,102815008759955),(1279,1058448728581857446),(1280,788217356300238987),(1281,842269348257251467),(1282,8892393619499203035336),(1283,1062978718233223343),(1285,14765654111),(1287,120410952949907),(1288,3383631),(1289,3416411),(1291,8412728728487013326993),(1292,1612350795918393382),(1293,120960977617043),(1294,8633787858466026315806),(1295,8929278060856559296542),(1296,8634085096041432768608),(1297,842269899086766219),(1298,8892393619499202773160),(1299,423355959239426062),(1300,125909115543766),(1301,132505715417264),(1302,3481969),(1303,37783175123059703584325706),(1304,4612194984016065790032),(1305,175925014822929),(1306,963866538195296273),(1307,972895727079022663),(1308,4243174508307478405146),(1309,1139543212648317098),(1310,9039931536143424225474),(1311,8412728726839155589314),(1312,792727552393306248),(1313,12416630957),(1314,1053941280395296874),(1315,94018915745931),(1316,118761685803158),(1318,120410617757855),(1319,14698438815),(1320,65289669010057027776749704),(1321,6980091992),(1323,8929287095548503801968),(1324,623994626325274099663716581544),(1325,14429339750),(1326,933990),(1327,102816753819802),(1328,563013732344332348),(1329,563013732344332380),(1330,8929070911221921120426),(1331,8412728729038447247554),(1332,8597209675625951494338),(1333,1053963273782313164),(1334,2170465435547780508135207559380998),(1336,2028384577127457100133599765872650),(1337,206715971444761),(1338,138552827355251),(1340,11142315338119445266446),(1341,1134993975368638494),(1343,933942),(1344,2213825487468602064910),(1345,1666400589322010674),(1346,6862977020473640075402),(1347,21476384800),(1348,8486322025257252348046),(1349,522480785271013458),(1352,25234710644),(1353,11585325457051757240346),(1355,87421510361227),(1356,13208332681418425950255),(1357,16242229475),(1358,1044962122311188519),(1359,129207784136843),(1360,96768768655375),(1362,1058448728581857422),(1363,129207784038539),(1364,1139544862318485724),(1365,1062978719844090060),(1366,13651108582383788974135),(1367,11326598117525976858630),(1368,119858982019126),(1370,599231896087867832412541731028),(1371,68915929865476964667949194),(1372,9298244509318241714380),(1373,15101264077),(1374,123709421101208),(1375,990912328639144083),(1377,842269349196808334),(1378,96218677321870),(1379,563003285842886688),(1380,118210050646163),(1381,986391134678106271),(1382,1094477526070542490),(1383,15101296841),(1384,139103322202313),(1385,1139543762471190745),(1386,1035945565730758695),(1388,1139544861244612796),(1389,7969822195092963901585),(1390,1053962723422060682),(1391,8412728726838417309849),(1392,15101173905),(1393,68727195025496),(1394,436900847076180000),(1395,9335151511563212128465),(1396,12765709902292852490266),(1397,13356005721448725102666),(1398,132502963167313),(1400,76171219020335037466517712),(1401,134702725243050),(1402,103366643826847),(1404,1585329197751697440),(1405,51680737902614),(1406,716157013214765195),(1407,423355959239458838),(1408,102815746965565),(1409,423355959239426065),(1410,1657386792527921249),(1411,7453250302387439124619),(1412,1585320401457192992),(1413,3407966),(1414,15089999657227509891106),(1416,1855551773738893372),(1417,15101264085),(1418,62129319952472),(1419,139104597278893),(1421,423371354281426970),(1423,15101296729),(1424,130307229155533),(1425,1612350795918622790),(1426,129758143275051),(1427,11584965138294637936671),(1428,1058469622188753101),(1429,10671472663),(1430,12765561280205473407007),(1431,436900847076114464),(1432,130306826453197),(1433,423371354281492506),(1434,1094478076094898330),(1435,15101239504),(1436,1288047087694594065),(1437,120956950577291),(1439,6308626464),(1441,1657386792527462417),(1442,10671538191),(1443,120960976576539),(1444,990912328639324365),(1445,1139544862318100653),(1446,1026944424931295426),(1447,122408351372412926619615298),(1449,6308724768),(1450,129207784521837),(1452,7158129430352400441490),(1453,12684345376),(1454,2271899778577775247328590166507564),(1455,2271899778577775247328590166507581),(1456,8670987639222433071242),(1457,8855450584058294853776),(1458,87421241925767),(1459,990912328102273183),(1461,120960976511003),(1462,120960977616971),(1463,1711436585595797564),(1464,1085496718383251629),(1465,53332488683545),(1466,1139543762471190740),(1467,15089945614031377539106),(1468,103366642786331),(1469,8117544760972852535436),(1470,8117544776366350868620),(1471,1612345298024587305),(1472,1094477525197996179),(1474,1062978719844114637),(1475,7383693401798483610300883088785451),(1476,16616688715106468934918845048620662790),(1477,8117553796212002873523),(1478,13355960682703672369243),(1479,21476286496),(1480,122105197364106410166902818),(1481,14757656497436332810258),(1482,13208332681419164295238),(1483,8744783628215627874498),(1484,76473487395749536770457772),(1485,508960090515767328),(1488,100615985512595),(1490,16617053857906804222975521130776256530),(1491,9335079445721628868802),(1493,139103322202320),(1494,819742553758810166),(1495,648596970684858415),(1496,1058448728716075162),(1498,12765628835850359627802),(1499,1058448728715903115),(1500,8929233021562488848416),(1501,123615100291544634567647238),(1502,175930249486368),(1503,14315123789751940145186),(1505,122407096840658888262115334),(1506,13429788193594314203180),(1507,175925820301344),(1508,14905419600110645796898),(1509,851283146058317978),(1510,102816485294234),(1511,819754099772031030),(1512,1666400589322141778),(1513,120409141239978),(1514,792729753027223687),(1515,990912328639266963),(1516,1085463728873414798),(1517,1058449279075868826),(1518,1139544860908757171),(1520,1085463728604979342),(1521,12550660238),(1522,1630361895557619754),(1523,604188190048847275151204991154),(1525,1058470171877130378),(1526,1094478076094660755),(1527,120958896726156),(1528,10884029392041627942946),(1529,1040428282691272873),(1530,8117486211428514922634),(1531,100063209373750),(1532,76472970792326687394119834),(1533,13651113095330338922551),(1534,1630433364417462314),(1535,1103514961828012178),(1536,1657454962584191024),(1537,873801694353547418),(1538,1085497268004839597),(1539,873796744135131270),(1540,896344759033901351275193958474),(1541,788223404419432497),(1542,8929066404873044705419),(1543,4624869764775942602002249773301894),(1544,118208171458695),(1545,1135039063399309484),(1546,8486484121854260568154),(1547,69518621698681120282239015),(1548,13651113095330943262802),(1550,1878064824006098994),(1551,423364756406353958),(1552,1396179110363324454),(1555,76171182131347188388020378),(1557,139102919409818),(1558,139102919409823),(1560,599229175598864247485581377675),(1561,963870386017198219),(1562,1089992620221554834),(1564,1360178899908419626),(1566,1135040161635016794),(1567,13651113095330943262770),(1568,129207784546474),(1569,86871082655759),(1570,202317723664401),(1571,423364205643816982),(1572,1008885488952279121),(1573,12550660246),(1574,1085496717980573866),(1575,67707520536664406315245599),(1576,1504264404458881038),(1577,163425616307353245215308726278),(1578,8929251051358054056050),(1579,8412526042313250930856),(1580,96217938968711),(1581,96217938993287),(1583,7158183480145401471146),(1584,7158183480145401471149),(1585,133055739748507),(1586,810742502202261534),(1587,1139543762470928564),(1588,9298244509318241452204),(1589,100615985512601),(1590,986399381686542483),(1592,101716571013289),(1593,76473487157030168680571050),(1594,7969898747490334834823),(1595,1139543212312354989),(1596,8080642281020750913695),(1597,981868288160776281),(1598,72846340947976033335263408),(1599,1139543212648366256),(1600,1504261105521393734),(1601,827014675118119710667733123086),(1602,69519950030899164897984651),(1603,14429708435),(1605,788217355763310608),(1606,8634062633022300250250),(1607,12986944728738331623441),(1608,986391685037899935),(1609,846779544618786955),(1610,9335151511563211866284),(1611,8486321992267675230262),(1612,58639802099289691192901766),(1613,8670987648018593210506),(1614,9335133493863080468661),(1616,995413179554291858),(1617,6457072074813548388382),(1618,788223404620783751),(1619,8412728724089973784721),(1620,96768768532615),(1621,1085496717980590253),(1622,120960977551499),(1623,129207382007947),(1625,8892141388778314014750),(1626,7969898747490334834833),(1627,139102919286954),(1629,72846193360509896266252482),(1631,1139544862318485692),(1632,481936843349909530),(1634,29059588128),(1635,120960977617083),(1638,8043492053604476100638),(1639,8043694749126906568850),(1640,53332622573593),(1641,10200989720),(1642,72543260834744847966658703),(1643,8892366575357960495272),(1644,123159664853081),(1645,711652310518538270),(1646,131955691233424),(1647,8855450586257519452304),(1648,126458133012614),(1649,100615112966278),(1651,792729752825061391),(1652,626471413208890032881357258924),(1653,941344690761965702),(1654,12282216478),(1655,8892357587951592947865),(1656,128104850071694),(1657,842269899086880907),(1658,58639839069350577686372486),(1659,111230510303786039700488240),(1660,1080963972637270070),(1661,91282607302564259926761486),(1662,1026944424797028506),(1663,8412728725739174199490),(1664,972878686729740424),(1665,10551960974367507341334),(1666,76473598022154291630325941),(1667,716156463526002742),(1668,87421443252359),(1669,1080994218401956011),(1670,13208386729564038815782),(1672,1134986279256858705),(1675,15772459226),(1676,16175112368),(1677,72846488521905530851418279),(1678,12282224787),(1679,7158129430351393734795),(1680,1135033558256984169),(1681,10671472779),(1682,11745353867),(1683,16107626608),(1684,15033884768),(1686,8707921672960638042284),(1687,96217938968721),(1688,9298240006267967209642),(1689,1089997561312190569),(1690,1053968764226060393),(1691,138554707198069),(1692,846779546229465235),(1693,1139543211641372845),(1694,1139540463198101692),(1695,8412728729038313152706),(1696,1062978719843836079),(1697,8412557571359201657000),(1698,1089950282312196177),(1699,1135040163111411824),(1700,2028392006581302911773276692037642),(1701,206715971575911),(1702,8670843516337842946223),(1703,120960977551547),(1704,1058466323049701515),(1705,8412557571358597644442),(1706,842273747780321419),(1707,1094478076094898346),(1708,16242204855),(1709,1657454966879428712),(1710,1878064824006230066),(1711,9298240006267967250602),(1712,120410617364555),(1713,66195846802871445708161179),(1714,1396179110363324438),(1715,1139513522210095258),(1716,14497218655),(1717,1008926170479853643),(1718,72846193301957052722593937),(1719,963853886832238615),(1720,8633913996085943459883),(1721,1008905284121591904),(1722,963870386016215063),(1723,564555065922452710034360025104),(1724,981891933634019483),(1726,1008893184392421391),(1729,10847144907794660253719),(1730,7932973744041330139274),(1731,13282160193960348950568),(1733,3468199572634148716561),(1735,747786514375139103323181146126),(1736,123709890961561),(1737,1035914785915191329),(1738,1103501220080320664),(1739,4612194984015461482513),(1740,792729753027199111),(1743,1139539913039372463),(1744,106665245892767),(1746,71636012991137276994363562),(1747,963876985503178782),(1748,13761780040724289822754),(1750,123315045737123898500644930),(1751,1058470171944239243),(1752,117659422040113),(1753,102816082550929),(1754,846779546430816403),(1755,963873134997487750),(1756,113652604410425475460472880),(1757,10671562899),(1760,1058442681200525451),(1762,1914089222441812010),(1763,824255500577259655),(1764,10671497355),(1767,1085485170021507247),(1769,6510051359),(1770,123314123327853821684154434),(1771,963869287579263117),(1772,1085495068646047889),(1773,8412728726288997040273),(1774,1026944424595701905),(1775,1026944423118971025),(1776,14361567263),(1779,9335137998015349260457),(1781,76473450484243692709707952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577002,get4 s2577002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189634886b702ad 0x7d414382a1009d 0x772348c2a50106 0x19ba0eec1d101aa) (w 0xad41c346b7881e 0xdb6364836c8e03 0x25c31246c985f6 0x10f43ef47058122)) (q (w 0x1c4c5194707887e 0x1f41d7470992aa 0x1d8604d88088e8f 0x1e16160820b0541) (w 0x1e460f9800f156d 0x1cbc1d785df0d05 0x1ebe4858c548f5b 0x2a023e3c08d0fc1))) (q (q (w 0x1172417c2ab011a 0x1f4a22ec0710b5e 0x208a41fc7e309ee 0x26cc4ba4855999a) (w 0x1dda498caf910d3 0x36140a149398d16 0x25be0a98afe929f 0x2d7a4bbc37b1a75)) (q (w 0x25e63378673081e 0x36da4c6c24b06b1 0x10cc06249a582ca 0x271603d81929357) (w 0x27560078d431acd 0x241a4f2cb0d1b59 0x4c6bb4a099a32 0x54c43b4a0d8012)))) (q (q (q (w 0x292e03e818e942b 0x333a4e2c37b1389 0x63a52ac42117de 0x642537c50b01ee) (w 0x25253bc0f506f2 0xcd456d4a7d81aa 0x2a3e359810a951b 0x272a54ac2ad167d)) (q (w 0x64a551c16502c2 0x43c3964a5594aa 0x124c24d813e821f 0x2ade05081ac9567) (w 0x26ec0c74ac18226 0x2b6e1b786c095af 0x1d32577c15b15f9 0x2bde00780090026))) (q (q (w 0x213c48288c113a1 0x247427b88e695fb 0xdf413c818e961f 0x2c7613b80c29633) (w 0x2c9a59ec4f109d9 0x9b43c84b278476 0x7fc686426d844e 0xe541fe81e09683)) (q (w 0x2d5e0e387fc96a3 0x2d7e0e181c70fc9 0x4c0078009138d 0x2bde4838af696d3) (w 0x1efa5b4c8e316d1 0x14e429d843f096a 0x28363ec8a0c9707 0x1fb25cec4b51001))))) (q (q (q (q (w 0x13dc6884b9f896a 0x241a5d1c53d0a72 0x13dc5ce4ba9887a 0x24da5d9cba31706) (w 0x14bc29c853b087a 0x237469b8672926f 0x2f7e2ea8d2c9783 0x2ecc41f8c7b191d)) (q (w 0x10f448f483f9706 0x2484571891e9707 0x111c256872a9767 0xd7c0c84be98886) (w 0x308e12a85ba9837 0x3c0f9800903a9 0x17942478a6a83ab 0x309634086830c96))) (q (q (w 0x207a614c30905ed 0x310c1464c2f887a 0x24646a38c3e986f 0x112c4934c3b923e) (w 0x2740b881b29887 0x1cc458a874c98ab 0x31be0ad81b098bb 0x1c7a05ec02b0179)) (q (w 0xc2c64e471f822e 0x32260718d3898f7 0x2c22647c39f19dd 0x34645124b098a4a) (w 0xf060f683c0944b 0x29c25b1c48b16c5 0x73c6a44a71839e 0x2d762b28b5c993b)))) (q (q (q (w 0x17422e7c5650b9d 0x6fc6c545d18aca 0x14d62b28534993f 0x254a293c5270b21) (w 0x7443f345258a4a 0x1f9e2968c468b23 0x6a39bc5290e6d 0xe9c647401b839e)) (q (w 0x2ed62948bb492a7 0x10b2097cd19025d 0x1ac6184c47887e 0x48c08f81d6991f) (w 0x30ee61d8912823f 0x11e424683a910cd 0x47c64c486795ba 0x6c45d0802f191e))) (q (q (w 0x32660b989e90366 0x1cc2658c2730f21 0x21846824cb98a9e 0x14260f885090d02) (w 0x323a65ec5bf11e9 0x1e342d04c8f801a 0x337c32545a19426 0x330e2828ad912d2)) (q (w 0xd4a664cdc91395 0x2cdc2644ccb85a2 0x2b8c6904b378a92 0x1c2c2a24ccd94a6) (w 0x2b7c2a4470b8a2a 0x14042818ca7199f 0x130c3f44503942e 0x9ec6984cdf8a8a)))))) (q (q (q (q (q (w 0x33be10589fe99cb 0x317a687c2ef03b1 0x2e4a428c25110a2 0x33346994b938006) (w 0x29645124ccd94a6 0x33366668bb294b3 0x210a66bccd714b1 0x153c48e4d1185f6)) (q (w 0x345602e8a709a27 0x34ae411808b0fc5 0x205203cc0790841 0x91c3c844cd899a) (w 0x34c604f8dc09a5b 0x14f269cc16b1741 0x724645486990d2 0x5bc0e386fa9a77))) (q (q (w 0x34e45af8d3b0366 0x71c3f64d3996be 0x45469d81b49a93 0x162c3d54d7793fa) (w 0x349c32c88d51a6e 0x196406d4d7b8ca6 0xd641ba89d49aff 0x35de6bb8d389b03)) (q (w 0x27566c0824b13a9 0x1a12434c43d10d1 0x21a40274d818b7a 0x21a425a8cd290d3) (w 0xddc6d048698632 0x71c5af87ef19a7 0x2e62434cd7b10d2 0xd5c12a824b05d2)))) (q (q (q (w 0x24d41af8d8986b2 0x35ec329804f055a 0x3636603835c9b17 0xd641ab82ef03ad) (w 0x1b8e08e86e29b37 0x1c4c198894b1871 0x8c43c88385066a 0x359c469835f06ea)) (q (w 0xbbc32c8d9b06ba 0x362c3718ce3002a 0x21a402782ad1af6 0x1b8e0b08ce2866b) (w 0xcd619a8c3982ca 0x92c17482f11731 0xd641ab8d9b04aa 0x35ec635880f06ee))) (q (q (w 0x92e19a81c310d2 0x1cb2087c115021d 0x92c0b2815d02c2 0x374a125c3350386) (w 0xddc6c442f186be 0x366a19acd7b0ca6 0x1d3400a886986ee 0xcd61258d7b066a)) (q (w 0xcd40b281610e99 0x3c409e424b8496 0x6441bc8012866b 0x10c022872f138a) (w 0x43c0d84d8981e2 0x35fa087c6fb0e5a 0x2d6c1ac424b8496 0x36a43204d8b849e))))) (q (q (q (q (w 0x362e6c58d7e9b3b 0x92a6d1c2531b5d 0x5946bf4d8b9b16 0x366a6c5cd8b1b53) (w 0x19644558dab950e 0x362c6bf89550e26 0x36bc6c586e29b5f 0x70c08746e39afe)) (q (w 0x34e4096837705ba 0x362e28884e89a73 0x206a69ccd391afd 0x71c0874daf8386) (w 0x344348d7e821f 0x92c6bd8d39002a 0x35dc6bf4d398dc6 0x1cb2125c24b0dc6))) (q (q (w 0x35ee0b08d778386 0x34e46d4824b1afe 0x114062424b8dc6 0x34e605389888dc7) (w 0x192c031849d0329 0x1a041ac83570612 0x2b945d184f106ee 0x33646e489550e9e)) (q (w 0x18e297865318d6 0x2b146aa82bf16d1 0x65612780a719e6 0x1f4c0ca870910c9) (w 0x20441258dc900c6 0x13d439540638cb2 0x7440e9861e832b 0x21961188bfc8c97)))) (q (q (q (w 0x153c1bb83590d06 0x235446d88d711ba 0x1d5429c8ac709e2 0x2e8e58587710f76) (w 0x186c233840f1749 0x34dc1b485a10f6a 0x1e3c5858bc111ba 0x22a44aa87a70f6e)) (q (w 0x319a2d0c8db11a2 0xddc1ac81e910ca 0x16844ad486593aa 0x153c43288dd09ee) (w 0x235446988db11ae 0x1dc45d184ab0962 0x194c19c83191616 0x237427b8bc090cb))) (q (q (w 0x28ec1af89550f4e 0x92c43282550db6 0x23343298a9b00c6 0x219604f8bd880c7) (w 0x2372031c65900c5 0x1684597495b958e 0x236c46b84f70a9e 0x12ac25888dd11aa)) (q (w 0x21a22d0c31912b6 0x196419c85a11156 0x232c6d545a180c6 0x256e4aa8713158e) (w 0x34dc27b8979165d 0x12c446e88a911a2 0x25543d3895b0956 0x16cc1ca886892b7))))))) (q (q (q (q (q (q (w 0x16842cf895b0baa 0x196454d824b0bde 0x2332031c65300c6 0x36c03185a18cb2) (w 0x9bc1e040638cb2 0xa6a434cbdf1476 0x30124adc2c30416 0x1c4c43649798bb2)) (q (w 0x34618486d92aa 0x32446cd807180e2 0x1c41ac49d593d2 0x18c5ad89e91b36) (w 0x7641eb40638cb2 0x19ee33d878280e3 0xcec1c147839a32 0x18e0318d7e958f))) (q (q (w 0x50a184c30917b9 0x18a1ecc3d507b2 0x11c1f340638ca6 0x30e403140478b36) (w 0x33143ac40639afe 0x7240e387be96b7 0x43c08a8a971747 0x14cc0cc8ba10362)) (q (w 0x35fa087c65900c6 0x35ea299c10f02ba 0x14cc32c80db02ca 0x2f92031c063021e) (w 0x70c40c410f8a9e 0x31c0228d6c8a67 0x1d404f8a4114de 0x2e96162801110ca)))) (q (q (q (w 0x275464880691311 0x14a429688129313 0x194c64c80da93ab 0x2f7618583309783) (w 0x20625e0cbc113bd 0x14b440d4bdf8a5a 0x3016296881e97fb 0xa8415182251a59)) (q (w 0x275c32c8bc09863 0x30e629488e49783 0x1f4a648c52911d1 0x14a461e4c998a52) (w 0x2f0632c8bc0987b 0x208a662c52d0e59 0xbbc1eb4d2d8a5a 0x7b413d8c249aab))) (q (q (w 0xfc42368b750bd2 0x287a13dc4030a0a 0x1e043b78aeb0a5a 0x20723b7c5bf0bf2) (w 0x14b44104c258a5a 0x1e2c2308c188a5b 0x17e41f4878109ca 0x16fc2c586330ede)) (q (w 0x1c923b7c52d184a 0x201a20bc3a9082e 0x181a3d2c7a50ad6 0xd72403c56b0ada) (w 0x14a444b432f865e 0x35ee29488ec9adb 0x33126d4c473157d 0x1392662c011002a))))) (q (q (q (q (w 0x2b4a6d5ca6b07fa 0x15146dbca3f0836 0x33160058cc49b7b 0x306423087a509c9) (w 0x18cc33187970f16 0x12f425488611a5a 0x15045ef8cc5147e 0x14b461289df0806)) (q (w 0x2d241f847a597fa 0x2dd4590827a9693 0x2db4517427b8806 0x1e94254849f180a) (w 0x2ff429684030a82 0x14b661289df0caa 0x1dbc23686791809 0x100c29684331692))) (q (q (w 0x19545fe8cc517be 0x127c598452d93be 0x1dbe2018a3f15a6 0x2d24236867904f5) (w 0x14b4696876f0a82 0x277c6628bdf0806 0x28fc24f8b2884f7 0x2f7c662827b0a8a)) (q (w 0x19444ea840313be 0x141c201427b93be 0x9ee4ea827b0a5b 0x2c00880150dfd) (w 0x1e960b98c028edf 0x239a4eac12516c9 0x1dbc69f49df8a52 0x100c505852d0eca)))) (q (q (q (w 0x28be16a831e9417 0x34ba505ca0b1ad1 0x318c0d84ad3822e 0x22ac53385469653) (w 0x100c50588d313ae 0x2d960b980489663 0x1bfc1dd8125094d 0x12f41d2827b08f6)) (q (w 0x23aa5b6c40313ae 0x12f42a445298a52 0x2f7e2018b3113ae 0x13ba5fec3bb094d) (w 0x30161fe8aa70c4e 0x5b42d8c5b11701 0x30cc0178129180e 0x300c0d981b10c9a))) (q (q (w 0x12413d8bc102e6 0x2b3c4cf839f1782 0x282c5ef84031662 0x1e963d2827a9807) (w 0x27dc339835f0092 0x236c3198a910f32 0x35a456784f11806 0x2cc41cf8bc10806)) (q (w 0x2b4450588dd17be 0x1e665ef8b310806 0x5a505c2b91685 0x31144454a91838a) (w 0x2cc6367827a95a3 0x26b40a082290179 0x14fc13d81171342 0x129a4d6c7990806)))))) (q (q (q (q (q (w 0x9ec09281b50066 0x1dbc3b28b4c9687 0x2ca42534bdf8806 0x1e64201853f04f6) (w 0x29c6428b309653 0x1f12598c27b1782 0x4845b68b310b46 0x324464c8b2901f6)) (q (w 0x2f7c229845507a6 0x9ec32886551872 0x2f0455889df13ae 0x15122d1c7990806) (w 0x12a45184b31897e 0x100c42e85451922 0x1d944eb87990866 0x100a518cd7b0ede))) (q (q (w 0x49437f4b319662 0x2db64eb827b0242 0x195461c8dbd1461 0x275c3cc84030ca2) (w 0x168c3b7876513be 0x277e2a284028b47 0x28c62d18a4f04f5 0x14b42a2849f1691)) (q (w 0x168c3cc84031462 0x14b629685a29463 0x2d2648388c3075d 0x234c5b2cb651331) (w 0x9ec5e084031156 0x14b62968a310b46 0x32622d1c65113ad 0x30f44de81c50daa)))) (q (q (q (w 0x1e6420183650b46 0x1dbc3b28d7b09e2 0x100c27085071ada 0x16dc0a48a9289c3) (w 0x186c07d854d0362 0x1c0c352878b1aca 0x12e433187a10f2e 0x30f416f89df0952)) (q (w 0x9ec20185a30a52 0x275c270852d0f32 0x2f04558876f0eca 0x57c4cc45299ada) (w 0x14a44f3827b0806 0x37c07c45b789c2 0xdf40af819109d2 0x16dc0f881ef075a))) (q (q (w 0x37e270852904f6 0x30cc09489870b61 0x6cc326802f0ca2 0x27a45e087a50362) (w 0x3e6296827b02e6 0x234c238864913bd 0x3e432884e909d6 0x1e6413d85a302e6)) (q (w 0x2a9c0d940f981be 0x2d0c37f8471953e 0x162c6488679091a 0x30e455585bd14c6) (w 0x106456486550ab6 0x1e6420184f10a7e 0x1d944eb852d04f6 0x2db45a244e18ede))))) (q (q (q (q (w 0x95437482af051a 0x324464c87c50462 0x106c50385b90f42 0x19243318679194e) (w 0x100c25484b9147e 0x275c296827b0f32 0x277c61e876f0eca 0x37c6bd8c3d09c2)) (q (w 0x9540eb44e181f2 0x14b45e083f506ba 0x329c12880ac8a53 0x48407188d306ba) (w 0x6cc0178529001a 0x100c28087a50362 0x9ec0b989e90f32 0x12840d845b18a5a))) (q (q (w 0x5cc27484030a8a 0x234c4cc44a184f6 0x5cc4f485b10942 0x9ec20180f909c2) (w 0x126c4d640df81be 0x100c3cc867910ba 0x2aec1ff887081f3 0x6c4033855b1662)) (q (w 0x100c25f852d036a 0x1dbc07c827b022e 0x3e606f89d70eca 0x26b2250cb3101bd) (w 0x9ec08b81b102fe 0x6ca250c0df0942 0x14b413d8171180a 0x16c625080da89c3)))) (q (q (q (w 0x44c29484e11351 0x5cc3d289fd0362 0x3e425088ab0b62 0x2aaa06fc27b01be) (w 0x36f43cc40f98baa 0x2db20b9c0df0806 0x156c1e98b2908e2 0x100c2d1817313a6)) (q (w 0x14b406f879904f6 0x11c63b7876513ae 0x9ec5e0865116c9 0x11c428289ef13ce) (w 0x5ca250c40301be 0x37c28289ef13ce 0x2d9423884a10806 0x27bc4f3827b1782))) (q (q (w 0x100c06f84710a0a 0x2d4a0b9c95501bf 0x70c47a427b81be 0x11c60e487d28807) (w 0x204a250c1c90fb9 0x100c40e44e18386 0x14a606f88248807 0x301a296c1c70ff5)) (q (w 0x26dc5a645a3824a 0x128625088f48b63 0x2e8c3fa81c50fa9 0x37c0ff86e48b6f) (w 0x138627088de8dab 0x1b9606f8cc111e9 0x1d6a37fc1fb0645 0x37c59747659b92)))))))) (q (q (q (q (q (q (q (w 0x1e6665e88f68edf 0x5a3d2c1c90fb5 0xfbc57547c5811a 0x133626688de8ff7) (w 0x312296c52d11e9 0x44409f4825813a 0x17541ee495581e2 0x26b615683809333)) (q (w 0x274a4dec09f1aed 0x37c49a49d7897a 0x277e04d86d4926b 0x28c63ed81ff0f91) (w 0xd5c17682470f79 0x75c5ac4a6386b2 0x3662549c16502c2 0x5744d14ab18586))) (q (q (w 0x2cbe25f85489653 0x76a598c23106b5 0x23ea5a1c16502c2 0x93c0eb47998f32) (w 0xa941af8c5e968b 0x6141aa4b538706 0x244c0ff888a96cb 0x1ede06f87b696db)) (q (w 0xe1a59fc0df167d 0x257449b4b5396a6 0x22040e18808926f 0x24de06f893692bb) (w 0x1b659a806d1aad 0x6a20d2c0df0349 0x37c29e41a981be 0x14e606f85388a7b)))) (q (q (q (w 0x136a0d3c0df034d 0x37c26c44db81be 0x135e06f84d689b3 0x14da29dc0df0a75) (w 0x37c26e453781be 0x10b606f842c89bb 0x10aa217c0df085d 0x37c218442b81be)) (q (w 0x267606f899c8863 0x24f2513c0df144d 0x37c4f8493d81be 0x2b9606f8ae493e3) (w 0x2bea571c0df15c5 0x37c4ac4afb81be 0x1eae06f87aa92b3 0x2c2a344c0df0d11))) (q (q (w 0x37c3dd4b0b81be 0x1ee606f87b88f77 0x255a1dbc0df076d 0x37c57f495781be) (w 0x13e06f804e95ff 0x27d24afc0df12bd 0x37c4b649f581be 0x258e06f896292db)) (q (w 0x1e6a545c0df1515 0x37c668479b81be 0x259606f8964966b 0x1b9a5d1c0df1905) (w 0x37c3da46e781be 0x1ea606f87a88f6b 0x365a599c0df1665 0x37c4b34bc181be))))) (q (q (q (q (w 0x2f7e06f8c1e92cf 0x1a424f9c0df13e5 0x37c58d469181be 0x300e06f8c9e9637) (w 0x2a52581c0df1605 0x37c51c4a9581be 0x2c5606f8b149473 0x2eca602c0df1999)) (q (w 0x37c6234bb381be 0x307e06f8c5c9833 0x294a41fc0df107d 0x37c0314a5381be) (w 0x1c2606f870880c7 0x2e6a125c0df0495 0x37c2aa4b9b81be 0x25be06f896e8aab))) (q (q (w 0x21b2612c0df1a05 0x30c402740df81be 0x30c614f804e90db 0x30e61cc85690cf1) (w 0x30f614f80310429 0x311622686011555 0x1e7e14d879f053d 0x1f42623c3ef11ad)) (q (w 0x91c36040898112 0x320e04581a898bb 0x63a642c24704fd 0x12cc3954c9180ea) (w 0x26cc29e44ad895a 0x327e09785489933 0x24f203cc5e300f1 0x13d429d4cbd8136)))) (q (q (q (w 0x3f434c4cc1886a 0x33360b48d52998b 0x1c82668c43d0a79 0x10b2681c48101ae) (w 0x2c341c14d2d8812 0x16434c4d539b5a 0xa3c14680cf004a 0x1aec4a58c25034e)) (q (w 0x32645194d578136 0x6c40ac873e9933 0x35b65778d091ad3 0x35ee050809d0e7d) (w 0x1f826cbc2430189 0x71c3ff81c91ada 0x365a6ccc1c31042 0x1b8a6cbc13101ee))) (q (q (w 0x1b8e28e872f0486 0x4340898dc90e7d 0x1ffc3f08d991b7b 0x70c0e381c91042) (w 0x44c086873e9b33 0x63c4dd81469b7f 0x4fc4dd80ca9b83 0x62e0c580ca9b87)) (q (w 0x65a6e5c1830189 0x1b0c34440c18182 0x10b4592828c9b9b 0x2c963f082af0f8e) (w 0x37462a2817f027d 0x1e9a5dbc16f176d 0x16e26f1c67502e6 0x146c47c4de58836)))))) (q (q (q (q (q (w 0x1e9c41d4de99b32 0xd9434481730e3a 0x246c1688bb69077 0x36fc446896715f6) (w 0x5740d88c6b01f6 0x2314484883b114a 0x208449184f110a6 0xae46f483c3037e)) (q (w 0x242c5a68953123e 0x10cc6cc88f9118e 0x231c4858b4d133e 0x37a63f08d9911f2) (w 0xe026b6cdbd1ad9 0x377a6dec6890e3a 0x366447c88c71216 0x1c4a6f4cde91bdb))) (q (q (w 0x3468f4def82e6 0x63c09c80ca9a3f 0x10745bd413980fa 0x37b43f081bf1042) (w 0x1514463890b15be 0x151c6cc88f91bd2 0x2dee6f48d9911f2 0x26d44c08b251235)) (q (w 0x247c3e387b913b2 0x10cc56f844d0836 0x231c48585470a8a 0x22946f48d9911f2) (w 0x316c43982ab02ba 0x2dec0ac815b0e7e 0x37b43f081bf1042 0xa641188b1a8f8f)))) (q (q (q (w 0x22940a4873f006a 0x34bc6d9899301c2 0x1f840dd8821014a 0xa943e387ff038a) (w 0x1dcc48f429986fe 0xa9414c8873055a 0x366447c88c71216 0x1f1c3ff81c50fc2)) (q (w 0x38c598828c8533 0x2f8c62580831af6 0x262c1af88a502ba 0x1ee438989d90702) (w 0x20840e287e102e6 0x1dce3e387ff0376 0xe042fe835f1b01 0x12540b987130f02))) (q (q (w 0x151448f8433194e 0x248c28d85fb0a8e 0x23e4463890b0ee6 0x1ffc0e287e11b32) (w 0xde438747738f8e 0x26544c5470f8a36 0x1ebc387892306ca 0xa8c54282c10462)) (q (w 0x52439f80351952 0x36cc4c980e1114a 0x1dcc02780a51a5e 0x1f84463890b0532) (w 0x1ffc0dd8821038a 0xa666cc88f90f8e 0xf8c14c80751049 0x1f846ee8b4d0a7e))))) (q (q (q (q (w 0x1ffc0dd8821038a 0x231c6cc88f90f8e 0x56c0c7470f9216 0x329c24b829900ea) (w 0x1f846ee870f0a8e 0x1ffc0dd81c51042 0x242c6cc88f90f8e 0x9445624299918e)) (q (w 0x1dce36181a88e1f 0xe4a3e3c23b12ad 0x86458648258caa 0x2b724cac3870706) (w 0xa8a592c17501ca 0xcac6a1829b0472 0x2b140074239849e 0x10b2598c24f1586))) (q (q (w 0x309a39ac9270e6a 0x302a2ecc5b50bb2 0xc2c340492783ea 0x9d413c80ca96f7) (w 0x24e649c85d284f3 0x302e0078009181d 0xa6a181c30314c9 0xb7c4514c0f987a)) (q (w 0x30f6151804e984f 0x24e26bdc7770ba5 0x2f9a49cc23f046e 0x21aa5f3c62f0f2a) (w 0x145c4304d818a0a 0x366628d85448a2f 0x2ed26f4c971009d 0x26dc5d34ded89e2)))) (q (q (q (w 0x4400a8016974f 0x1504219842c9be3 0x227c4f988769be7 0x26cc29d4d8f9b1e) (w 0x17544bd80b69367 0x16cc2098aaa9beb 0x318615f8c609bef 0x1ee26fcc25116a5)) (q (w 0xe8c5554a2d945a 0x37f61af89349bf7 0x10b26ffc2b9167d 0x30745854c47988e) (w 0x16162c28a9a983b 0x1ee239ac3ef0e69 0x380e2168e01936a 0x218c67d894b1309))) (q (q (w 0x1e242fe85bd140e 0xfa406d84411276 0x23523c4c3ef11ae 0x9544f983f50aae) (w 0x269c08989a9176e 0x218c6d08c6b0362 0x1fc451a815d13fa 0x1e240df81c51022)) (q (w 0x22ac1f483ef11ae 0x1104701455781b6 0x19843b68d868f13 0x34dc3b6cb0d15c6) (w 0x236c41a88d111ba 0x234c4558b4c9297 0x69a503c3a5134f 0x1b0267dc8110112))))))) (q (q (q (q (q (q (w 0xa6c5f9858116e2 0x369a2c0c2511b9e 0x3225b8c8ab1bc2 0x36d26c3c0a3007a) (w 0x17ea6d3c9a9134a 0x233c701c459193e 0x26a2702c8ab038e 0x381e6848dc913fa)) (q (w 0x381c6f0cde11021 0x381670287f101b6 0x381413e836f16e1 0xd7c6de4b7181b6) (w 0xab44d48c891c0b 0x2a5c62588630142 0x2dc446c8db317c6 0x1a843dc4b7181b6))) (q (q (w 0x292e28c8a4a8d43 0x37825b8cb711bc1 0x2dc606d8b7102ba 0x2dc43e881c9119d) (w 0x38260ae80da9bc3 0x2042705c1130362 0x2dc43e88e0b037e 0x68e5b887d10346)) (q (w 0x337a66eccdd0621 0x2cea705c953169a 0x1e2259dcd91026a 0x141c46685578aae) (w 0x382c46c8b3b0a8a 0x26a404188630556 0x27f45f18a350362 0x6fc3f88811134a)))) (q (q (q (w 0x37840d180db038a 0x234c4558b710fa2 0x23415785568347 0x218c2a28507119a) (w 0x23646ef87d1063a 0xabe45588d31c16 0x151c20e8b7d01b5 0x22ac1578adf1b22)) (q (w 0x31ac02442af91a6 0x1c7458083848aaf 0x13dc46e47898556 0x64c5b38377119a) (w 0x1e243ac4a3589e2 0x10fc51a81a30a76 0x26a402f806900d6 0x6c40d987d10226))) (q (q (w 0x218c2ab89fd1c0e 0x382415788cf063a 0xfc08c89b0855f 0x155e0d1827a863b) (w 0x13dc29c478986be 0x68c07d8afe9363 0x27f60a482af1022 0x382c3e8894511b1)) (q (w 0x12a44d888cf1bbe 0x1c4c0d188d31156 0x2c346ea49458e9e 0xe0c25584b10a76) (w 0x233c4d884f715d2 0x1c4c3a789451ba2 0x234435e86bb1426 0x5240d188a9106a))))) (q (q (q (q (w 0xfc10b8169119a 0x28d64fe80db134a 0xdac34980910f39 0x20d44688383177a) (w 0x21f46f781a31152 0x20440d381a5042e 0xabc51a81a30292 0x1cbc4e184c6946b)) (q (w 0x150c40849c387aa 0x5ec09f45438346 0x150c6ef80c31386 0x22ac0d380830072) (w 0x52440881a311a6 0x269401f82af0f12 0x373410f822501b6 0x270e51a88dd13fa))) (q (q (w 0x2c0646c827d0195 0x2cee35f893f0cc5 0x20440d18083034e 0x18c40a284a90292) (w 0x270c09e817f0d02 0x23744d2803f13fa 0x36c1578789146a 0x12a43cb866296e3)) (q (w 0x2df435d854296fb 0x1a0431881450292 0x27f44e1813d02fe 0xabc3c489a5007e) (w 0x150e06d8a3511ba 0x150c06283db172d 0x5ec0bf868316e2 0x270c09e814501ee)))) (q (q (q (w 0xfc4fe8a3511ba 0x1e244d288d31156 0x2c74360403f81b6 0xcda2a1c0f502f6) (w 0x24b406549c3861e 0x5ec36082770bca 0x9de46988ab01ea 0x4f407d8b3b0349)) (q (w 0x18c424a89c304ee 0x9de25481490346 0x60c29c8b5b0195 0x9dc34084f11376) (w 0xf40d188d31156 0x9de25488cf134a 0x11ac10c8617063d 0xdac39e8693070e))) (q (q (w 0x19d4001879d0906 0x41402b866f177a 0x69426d871d13ee 0x1d143ac8751034e) (w 0x26c429186bb13d6 0x9dc46e84f7128a 0x22a441a88d10952 0x23340a488110346)) (q (w 0xabc3c4801902d2 0x36c4d2803f10fa 0x234c4558ddf119e 0x150c09f42778b7a) (w 0x69c0d2808301f6 0x13a291c1490346 0xe1c15282a91b0e 0xf2c203872b161a)))))) (q (q (q (q (q (w 0x26c429d847f0866 0x13dc26d84d90cea 0x1796017813e89b3 0xf406580c902f6) (w 0x19be6d888d88c2f 0x3dc2a182430146 0x150e01e88d31156 0x51c0cb830f1bad)) (q (w 0x14ec27886810a86 0x68c15286170866 0x136446e8387007a 0x284c4fb87130e9e) (w 0x9dc29186bd0d76 0x22a441a88d10b7a 0x23340a488110346 0xfc157878902d2))) (q (q (w 0x233c06d89a5007a 0x9de46988ab1bbe 0x69c29d80831355 0x1c4c38d86bb0eaa) (w 0x1a0c46e84f7070e 0x5240d1817b02fe 0x269401e8169119a 0xe1c49781a489b3)) (q (w 0x68c26c813f01f6 0x13664d2803d0292 0x1c6c46e87551361 0x68c4e183870cfe) (w 0x60c34145238952 0x10cc4a280c511ba 0xbc0d289510d76 0x52440881a301f6)))) (q (q (q (w 0xabc3c48169119a 0x233c06d89a5007a 0x9dc46988ab1bbe 0x24ec3ac45438952) (w 0x5fc34188dd1362 0x12a42918543027a 0x233440881a309b2 0xfc157878902d2)) (q (w 0x233c06d89a5007a 0x9dc46988ab1bbe 0x3214121866e89b3 0x3d40bd86c10196) (w 0xf446988ab01ee 0x1992291c2a5134a 0x1e741b586930436 0x24fc02b8383177a))) (q (q (w 0x69c0d28ae90e3a 0x1aec3a287590ea6 0x19fc46e89451362 0x12a42a1813d1386) (w 0x68c454883511a2 0x5a446681491022 0x233c4d2803d10fa 0x148c46988ab1bbe)) (q (w 0x1e2401f827709b2 0x23722a1c0db055e 0x149c0c184f70d06 0x3ec01784330186) (w 0x148c2a1813f0c2e 0x68c13b84d9054a 0x5a446681491022 0xf401f82af0f12))))) (q (q (q (q (w 0x377c46780db134a 0x236201fc8d31156 0xdcc56d4183952a 0x234c4558dde84ef) (w 0x148e05d8ad689b3 0x12ac31986b70e55 0x14e429d82e70962 0x1a4c34d84f10de2)) (q (w 0xbec133819106da 0x1c4c3a7838306be 0x1af435d80cd13ee 0x6a44f8893d0256) (w 0x234409f80fb005e 0x21f40d188a9106a 0x204402482170672 0x90c0c145438106))) (q (q (w 0x89406588630c2f 0x7840a28075013e 0x68c46988ab0256 0xfc2a180f101ee) (w 0x19be26c88cf0086 0x185c06583e70e8d 0x218c0a282250456 0x19bc051802f0066)) (q (w 0x234c455854301ee 0x10c26c88cf0346 0x355c3954543807e 0xe1c33187130912) (w 0x14f429c8439086a 0x234449d87590f42 0x233c0d188a9106a 0x183230bc4a909b2)))) (q (q (q (w 0x3dc263466f8b32 0xf8611583e1027a 0x114603e84510195 0x131e29180f70485) (w 0x199407d87730f41 0x131c306858907c2 0x13640d188d31156 0x12a4041803f0086)) (q (w 0x2e6a1f0c8110a86 0x131e26c88cf0346 0xf8446c85430952 0x1996078818e87c3) (w 0xa94160861710c5 0xf86408854307c2 0xe0a2a1c1a312e9 0x234c45589bb1836))) (q (q (w 0x309443646178346 0x51c09f821f01f6 0x1d6438e86c30c2e 0x10cc121894d01ee) (w 0x131c46c827d0192 0x233c0d188d31156 0x12402181e909b2 0x9f61f08811007e)) (q (w 0x8402982fb1711 0x1c0c0d483210646 0x14ec29387590d86 0xd7c133819109e2) (w 0x652263c3870706 0x14c06a86250d32 0xc84191853b0042 0x27ac3aa81a9034a))))))))) (q (q (q (q (q (q (q (q (w 0x131c389871b0d76 0x32425884ab0866 0x51c09f822501f6 0x68c454883511a2) (w 0x1364467833910fa 0xfc0248043042e 0x9f425483e11022 0xebc1e98038832b)) (q (w 0x30c03a807d03c2 0x10c0998225043e 0x29a210fc0f101ee 0x149e061822f00fa) (w 0x150c38986bb1849 0xd429382c110c6 0x87c0a280fb0256 0x234c455824311b2))) (q (q (w 0xf8440880430346 0x3c407b827d0952 0xdc1f3421f832a 0x5140f083af0a4f) (w 0x894113807500fa 0x3c410f80c9018a 0x9f4254819501ee 0x10c46988ab07c2)) (q (w 0x12a45724195855e 0x64468084f1043f 0x12413b81a314be 0xd5c53182f501ea) (w 0x9dc26c88cf11a6 0xf40038049032a 0xf861528b3e84fb 0x317213ec03f04f9)))) (q (q (q (w 0x9f416e83591b4e 0x1240ca8277007e 0x3c44c689a884fb 0x65413b807b031a) (w 0x32216ec03f0092 0x12a44dd853916b6 0x1d46d3454389e2 0xfc36080f5031a)) (q (w 0xb74024819504ee 0xe1c15484c685bb 0x131e29d87590e3a 0x10cc06482a51979) (w 0x22a441a88d1098e 0xabc408887d0346 0xf427880fb10c6 0x9f401f819105ba))) (q (q (w 0x233c024819504ee 0x149446c44c789b2 0x1ec0c98d9709e2 0x3ec26380f50d82) (w 0x233c0d188d31156 0x65413b82af1022 0x9f401f88630092 0x24c446c44c789b2)) (q (w 0x64c06284f10486 0x3dc07a86c100f6 0x14960d188d31156 0x14940c88543027d) (w 0x22ac16e803d098e 0x9dc46781a311a6 0xfc4318049032a 0x252a13ec4d904fa))))) (q (q (q (q (w 0xb9c15d861103fe 0x1bc437686670886 0x1a4c363836d0e52 0xc8c133821903be) (w 0x12ac1c383830642 0xbe429c853b0962 0x634278807b0d82 0x26e4389874f0322)) (q (w 0x1aec06680f1127e 0x6a44d2812b0d7e 0x20d446880fb005e 0x21f405881a31152) (w 0x204426c88cf0672 0x1240ca8277055e 0x4fa16ec27d0106 0x63427880b9043e))) (q (q (w 0x136446781a30322 0x9f4024819504ee 0x10f458040b985ba 0x90c46c42dd8866) (w 0x24ec15282ad0196 0x218c16e853b0eb2 0x234c455803d0146 0x324c4d442dd8346)) (q (w 0x1ec0c984f105ba 0x3dc07880f50d82 0x9dc13e803f0172 0x12426c88cf032a) (w 0x2e601983be807f 0x1ee20cac09b034d 0x5cc588427d8eea 0x9ea1dfc5bf05bb)))) (q (q (q (w 0x2fa429d444386be 0x218c0d18a94898f 0x14960d18b3e89b3 0x14ea2a1c0eb05e9) (w 0xfdc4e946178896 0x34434a43f7942e 0x1a5617d86948ceb 0x1ade07d8c4b0691)) (q (w 0x1c0c3e88323007e 0x68c59f86890572 0x2a1a35ec04910fa 0x2dca35fc7130346) (w 0x12cc29e44c7898e 0x2940d644b3888e 0x2bec07d834902ba 0xacc0d6c36d05f6))) (q (q (w 0x1fc459a8383056e 0x68c41a88d1007e 0x12426c833910fa 0x185a363c6670e26) (w 0x1f4415c844b19ee 0x1e043a781a30d8e 0xae4621444b8d7e 0x131c2598d528c2f)) (q (w 0x1fc459a8995056e 0x237430b87d1007e 0x22a441a88d10896 0x1d3c38986bd0346) (w 0x14c0ab444b8f02 0x2bfc01080d51786 0x20441a481a90642 0xda40ef8db30d72)))))) (q (q (q (q (q (w 0x22a441a88d10706 0x12419c887d0346 0x1eec35186bd09b2 0xacc15b86890e06) (w 0x1c4c0d1803f070e 0xae45e0415791ba 0x55e46e81570fa2 0xfda259c1a31bfd)) (q (w 0xacc0d688d31156 0x1f4459f8383056e 0x233c0ab86670966 0x68c41a88d10896) (w 0x1364024833910fa 0x18c46a541578e26 0x55e0b98156835b 0x7d412883e10535))) (q (q (w 0x13640ab88d70d7a 0x19fa0abc0490346 0x28ea225c37115e6 0x165c63e44b384a2) (w 0x32ea263c9d30a26 0x37c34084a90c8e 0x1c4c1c1835f098e 0x86c3b444c782e6)) (q (w 0x1ca45c8831e89b3 0x1dbc2d484350c2a 0x1a0433f84f10b7a 0x294c33084ab0c62) (w 0x131c4678b0909b2 0x22ac41a88d105f2 0xa9446c88d31152 0x1c0c3cb874f0ae2)))) (q (q (q (w 0xd7c3dc87750d12 0x5cc389838304ce 0xf4c05c44c78346 0x83c33782a10b0e) (w 0x131c36040b98b32 0x2d4c11882470172 0x68c45581730e26 0x12cc46b88db10fa)) (q (w 0xa94024815711b2 0x16f46f540b98a4a 0x2d4c1af82310b52 0x1ee438987750706) (w 0x2e446a854f02e6 0x68c4558525054a 0x12cc46b88db11a6 0x2e6024815711b2))) (q (q (w 0x180c62f835f14c1 0x236445580490b12 0x2afa107c5bd02ae 0xffc5d880e909c6) (w 0xc455383051352 0x181455289ff18be 0x16d462085bb1156 0x5a464d44b384a2)) (q (w 0x19c41af8bdb153e 0xa941c3871513ee 0x9442da85bd0346 0x12cc30644c78092) (w 0x131c5f986c1041e 0x12465582510b6a 0x31a2107c15711b2 0xf82259c6091b4a))))) (q (q (q (q (w 0x25045a944c78346 0x131c25985890cc2 0x236402481a31156 0x149646e820f02ae) (w 0x31a42c3c5890f55 0x149412384c70c2f 0x23640248d37041e 0x2e605c88dd02ae)) (q (w 0x12412882470c2d 0x196a107c15711b2 0x9dc62f40b98172 0x16040f488ab098e) (w 0x9440ab88d91536 0x2e602480b90aba 0x1d9c13bc6f9076d 0x198c33083cf0b2a))) (q (q (w 0x281c61c43b787d2 0x2aa4278853b119e 0x24fc3aa83b70c62 0x1c4c38b871b1422) (w 0x265c1528433070a 0x85c2cc8de706be 0x112c63986c114ca 0x16e454d85710346)) (q (w 0x23642ae85d50092 0xb2c4cc43b782ae 0x250a225c0b70486 0x182c30382a50b12) (w 0x68c455844b0a4b 0x1a0c24c863111a6 0x55c46c85d50cfe 0x7a42ea8c668897)))) (q (q (q (w 0xd7c41744998aba 0x68c16487d10932 0x1b041b8844a8933 0x12646f3444b8092) (w 0x236405c88630896 0x9341188a9b02ae 0xede2ae8049076e 0x189224cc14919f5)) (q (w 0x2d429d84d100a2 0x41c0828cfb0c32 0x1aec3c586af0eaa 0x1c4c38c871b1806) (w 0xaac51988110112 0x336401f87d1055e 0x22a441a88cf0f36 0x236c02483390346))) (q (q (w 0x21f42a680b910c6 0x1f42028c3b71a6e 0x68c22c80898e12 0x55c46c843300a2) (w 0x1832028c0b910c6 0x34dc0288587098e 0x1461db815711b2 0x236422c803f19b1)) (q (w 0x1164467895f02ae 0x10cc0d1815711b2 0x13ac5b38498816b 0x2a7446a42af8346) (w 0x311411886d50522 0x23341f788d70b76 0x23422989a7055e 0x72157c3e90fa2))))))) (q (q (q (q (q (q (w 0x1aac1558701166a 0x121420483c70e56 0xabc467876f12be 0x234216842f0762) (w 0x1b0c39c80b50fa2 0x1c4c356874f0dd2 0x1240b986890f76 0x21f40d188a911a2)) (q (w 0x2e4431815711b2 0x112a00ec43300a2 0x278c4cb824d044e 0x55c46c80491476) (w 0x1eaa028c0b900a2 0x183205ac5891a6e 0x68c05ac0b507c2 0x55c46c801d00a2))) (q (q (w 0x20cc30985a680a3 0x1a0446684f107de 0x1eac1b886470a12 0x19bc2cb86c1075e) (w 0x177c2f08b4111aa 0x183430585890b7a 0x21f44558049098e 0x236c0ab88d911a6)) (q (w 0x1dd44b088d7003a 0x2e443180510f72 0x55c46c81a3016a 0x52426d401d803a) (w 0x298c6508be680a3 0x2d62ac81e905da 0x1ad405cc3ef0d41 0x2d46e78c5f0462)))) (q (q (q (w 0x19fc2de85d511ae 0x2d646988ab0d02 0x23340b483eb09d9 0x177c33b84010172) (w 0x235c12782310b7a 0x19146e78c5f04a2 0x19146e78deb1156 0x7446988ab016a)) (q (w 0x1e240ab88d90092 0x233c4d98a32816b 0x10cc12186790fa2 0x22ac341852509e2) (w 0x1832157c8d30346 0xe1c3e882a50486 0x166c6f783b79466 0xddc15785df075e))) (q (q (w 0x68c45586310c86 0x740ab88d911a6 0xfae05a88630092 0x234c0d188ab076d) (w 0x22ac1d7859b1bde 0x19fc340841f11a6 0x19bc56a43b790c6 0x1c0c21982a5063e)) (q (w 0xb44344876f167e 0x144c24688cf17ce 0x13c40d188ab076e 0x218c33f85d50d02) (w 0x55c46c801d0886 0x1b041f581a310fa 0x21241aa43b7816a 0xbb41b8844b1ace))))) (q (q (q (q (w 0x12400e83b703d2 0xabc43140b5816a 0x2d2c63086310c86 0x22ac05a83750bc2) (w 0x12400e815711b2 0x9443278a58816b 0x68c01f8088855f 0x289c53e8afa807f)) (q (w 0x2ef41c38bc915fe 0x8431e81dc86eb 0xc84191866100a6 0x27ac49f81a50352) (w 0xdd438987170d76 0x22a441a88d11aea 0x184419c887d0346 0x12405a88dd003a))) (q (q (w 0x2bd402440538b12 0x3ec62543758f12 0x20441ba82d115f6 0xfc024887d00a6) (w 0x31841578c5e80a7 0x744558053009e 0x1240ab88d9016a 0xfcc3ce40538f12)) (q (w 0x2a43e888111606 0x26a434985ab0146 0x15641b5866b0eea 0x18c431e85570f72) (w 0x33c4118820f11ae 0x234462f824f04a2 0x68c45488ab106a 0x2d446e801d10fa)))) (q (q (q (w 0x14c10b87890092 0xfc35b8322841f 0x1a24381887d03fe 0x83c431803f8092) (w 0x55c46c859911aa 0x14e0d183e100a6 0x2972107c4f70edd 0xfe00e8611007e)) (q (w 0xd72119c2330965 0x8344c389a902c2 0xa6c3278d31181e 0x2d4029823304a2) (w 0x236426388ab003a 0x12401f886302ae 0x2d640b580aa855f 0x2a9a1bac29f1a3e))) (q (q (w 0xdd45d889870c52 0xa6c14f8031055e 0x2d4029823304a2 0x55c46c88ab003a) (w 0x12401f8863098e 0x10ec21b872a803b 0x30343278a88807f 0x2b1410a4049849e)) (q (w 0x2f9443f40538546 0x14a20abc54f016b 0x48400e42338572 0x1b3c0d880a91056) (w 0x49400e42af8366 0xabc5d680a9036a 0xdd65d681b0855f 0x30421dbcd070361)))))) (q (q (q (q (q (w 0xd946f143eb8152 0x123631987b48897 0xd7224cc45314cd 0x31ec5cc44b3865a) (w 0x9f613e85ac898f 0x13b647481531145 0x133e5db8255099d 0x18841ab864d09d1)) (q (w 0x18cc30d45098c46 0x155e11889f48a4b 0x255a2acc65511e5 0xab4145455d85be) (w 0xe442d388bc8517 0xd843494581871a 0x2bec0d0879d068a 0xd1634486a50b22))) (q (q (w 0x161e10c8ac7063d 0x340ba882715b9 0x10602081428b2f 0x265a2cccb1308b5) (w 0x151a113c9e3044e 0xf8c4ee45e18a36 0x632309c13d0282 0x26c218461782c2)) (q (w 0x4be4dd812e8c43 0xa6c311c2bf0f79 0x30da31ec2e912b6 0x6ec40a464d924a) (w 0x23ca327cb5f0fea 0x104c6f246639442 0x19be51685fe8827 0x11ea350cc3f11cd)))) (q (q (q (w 0xfec2dc46ab891e 0x1ad642a88148d5f 0x1ade4c181651921 0x23da299c53311e1) (w 0x2c2a35cc7071892 0x208440d8a1f1aba 0x1af66e6852a8d77 0x1f2235fc441085d)) (q (w 0x1b8462b46c78116 0x19646ca86808dc3 0x1be61a78d628ddb 0x31f2383c1ed18e5) (w 0x28ac65d415582aa 0x28fc65d4715875e 0x1c1c2f447178a0a 0x36dc55a47199a16))) (q (q (w 0x12562a28bab092a 0xfb239ec56d1961 0x93462643ed86ee 0x143628688608e8b) (w 0x2c9220bc41f082d 0x346aa4747801a 0x1d4e4f48cfc8ea3 0x2bc2097cd19025d)) (q (w 0x201c5024759900e 0x2de4fc80b68ed3 0x21d23b9c1f31815 0x158c26c4789839e) (w 0x179e38c85e689b3 0x11a38cc16f1311 0xe3c6814047874a 0x1e6e0b78b308f17))))) (q (q (q (q (w 0x133a2ccc3a50b31 0x73c49c44cf801a 0x5de0bb8c8e8f43 0x1e6a023c457008d) (w 0xea42cc4457814e 0x14fe29f8db68b33 0x17623cdc1671749 0x142431745d984a2)) (q (w 0x1c6c3aa8cd08a13 0xa9c26c462f92ea 0x1ed61528aa08e37 0x1c5a413c10505cd) (w 0x9cc512471788da 0x194c32c841684e7 0x17241f844178bd2 0x27bc3f4844d0916))) (q (q (w 0x23321f8cbab13ce 0x22c632444d988e 0x18146fb45e9941a 0x20be700844c8c0b) (w 0x1ef241acd491131 0x17b455548498612 0x182c13686068bdb 0x9b662085d71bee)) (q (w 0x175e47d8a731001 0x1860bc8061032d 0x201242acb190321 0x19c0bc480582a6) (w 0x21b6035840490c7 0x21d6003800d0155 0x23560e0843f0edd 0x24b647b89330cc1)))) (q (q (q (w 0x652136c26d01f1 0xcd20cac7bb0d46 0x25244aa43358222 0x24c608880ec925f) (w 0x1362030c0610321 0xb0c31144d99086 0x13ac61a84ee8c47 0x16cc39e85ba9273)) (q (w 0x24f63088d588e7b 0x228a4a0c0830861 0x1a7449a4943887a 0x14f421c8dac8d3b) (w 0x5a467e453d8a72 0x252e27887a8928b 0x256230bc0f10c2d 0x3ec57d494d8952))) (q (q (w 0x33fc51f8dda92a3 0x2b3c51e497595c2 0x724c4c51b1b32 0xfbc21649958caa) (w 0x26962df85f8932f 0xc360a2830d027d 0x1f224d3c23b1635 0x285443f49ab837e)) (q (w 0x2c5c4b485449363 0x26ce329851b03da 0x16ea4eec30f16f5 0x27ae1288399072a) (w 0x103c2d349f19bf2 0x14744c7440f880e 0x22842a7889e931f 0x27e664b888893ef)))))))) (q (q (q (q (q (q (q (w 0x9124fecb4d0a8d 0x261c5d846dd8dba 0x17545c280f893ff 0x1641da8720940b) (w 0xf14233846317ca 0x153c5da8431081e 0x26d41f789971066 0x1eec3a487b90eea)) (q (w 0x10bc1e38536878b 0x1dbc4da8755033a 0x10be21c87b90f76 0x14de3ef81bf103d) (w 0x382a390c9ab1011 0x6fc3df87cf0fb2 0x16fc48b49ab8376 0x2846245813e940f))) (q (q (w 0x23dc47a86631811 0x21264f78848942b 0x19bc2aa8daf1265 0x70c47b4a17855a) (w 0x285e50b8a1f903e 0x1f5213cc27906f9 0x194c17b4a218e12 0x9fc20f819285ef)) (q (w 0x1244508407f80fe 0xbde17b833084ff 0xa6a248ccd913d9 0x27b61088247057e) (w 0xb3a508c4230b55 0x12a457142cf83d2 0x16d2516c545144b 0x14141f84a3599ca)))) (q (q (q (w 0x115c1278bca87e3 0xae43ee445799ea 0x74c5f2884a947b 0x9cc3cf41d3839e) (w 0x694043814a84e7 0x1ec67440878352 0x2b8465389890e16 0x18ea4c4c51b0a8e)) (q (w 0x357c428463b978e 0x6c2428c251146a 0x12d43ff4a35823e 0x254c5338cde94c3) (w 0x71c317887292a7 0x10d426c462f896a 0xbfc1338489079a 0x2cfc4ac8a5312be))) (q (q (w 0x2314429827b1772 0x1ffc25a81c70a5e 0x353a1e6c7ff0c5e 0x10e439544d98a22) (w 0x12b4572895f09e6 0x18be3dd87551982 0x32624acc2a9167d 0x151a531c1c7096a)) (q (w 0x23e44638a65993e 0x247c1528459079a 0x28cc54a8b3f0fc2 0x21cc344871d0532) (w 0x1f821e6c3cd11f2 0x231c4858a331bbe 0x5cc38983cd10e6 0x34c26e4a698532))))) (q (q (q (q (w 0x2a544394a7d95fe 0x53453e4a898532 0x236a53ec7bb0e92 0x231c48581391292) (w 0x524344893b054a 0x1a8c439809b034e 0x13c44af8433079a 0x1eec3aa88f90a72)) (q (w 0x64209cca690532 0x11c3d74a9d8886 0x32c1d7803300f6 0x242c01e84510192) (w 0x178c2104aa1918e 0x11402183af0f5e 0x1d406380cb00d6 0x3dc07a8aa10e7e))) (q (q (w 0x13c409c8a9d01e2 0x242c4af85390866 0x2a2448f88f9118e 0x1a2449d82a50eaa) (w 0x21cc04d81a70292 0x1eec3518a690532 0x62403c4139879a 0x10c1d787af00fe)) (q (w 0x32c034806b008a 0x2a8439f8075018e 0x3c407b80f50486 0x1caa03cc8c71216) (w 0x10d4586852108fa 0x1dbc217892306be 0x13c4437872f04f6 0x12a403c8cb5153a)))) (q (q (q (w 0xf34463890b0272 0x3ec544891f11f2 0x24ec15482a50fce 0x24244298689118a) (w 0x21cc04d81a70292 0x1eec3518a690532 0xa64384887280f3 0x1e603c87e100ff)) (q (w 0xf3209ccdbf1ad1 0x1f8403c88211ada 0xf84654407980fe 0x366425480de80ff) (w 0x214c6ce43cd8a36 0x10be1b083871212 0x22946a68d5b1a81 0x1e4463858b085e))) (q (q (w 0x349409c442f86be 0x115a09cc07918b6 0x11f603c88c71216 0x33bc04182a51339) (w 0x137c1af82390e1e 0x3ec4858bdb1762 0x8e603c824f001a 0x25c2290c66d1269)) (q (w 0x2ec229cc035005e 0x231c39f8c0701c2 0x20822f1c0790a72 0x231c48584570472) (w 0x8e62f180790a72 0x19c54f858512e1 0xa6403c85e30472 0x3ec14c8afe8473)))))) (q (q (q (q (q (w 0x115e0b788210292 0x33cc3f08c831041 0x223229cc0791446 0x3ec168832b064a) (w 0x37f41a9458583ea 0x289c04182a30b0a 0x14e4152847d1042 0x1eec34486a30e06)) (q (w 0x115c03c824f01f6 0x231c6c643538532 0x115e1a9873f01c2 0x265c2198d4514ad) (w 0x1eec05c87390b7a 0x8c407089931236 0x1cfc11c874711d6 0x1e414a808306a6))) (q (q (w 0x20c513882108ae 0x6ca23ec0fb0532 0x85c15d453981c2 0x1ebc2df85c7126a) (w 0x1bbc1bb836f1246 0x2c0c0d280971786 0xa044628853144e 0x1eec351835f00f2)) (q (w 0x208423e85388577 0x1d1c47580b90576 0x8e448d80fb0532 0x33d422b82470462) (w 0xd4c39f80e100f2 0x1fc03c4239918e 0x9ea03fc2990472 0x244557423986ca)))) (q (q (q (w 0x1a4418f82fb05ce 0x2bfc0d38107020a 0x1c0c36188c510a6 0x19ec55442bb8d12) (w 0xd4e1b28b1a85cf 0x2da22bc9991be9 0x331425640b787ba 0x16f40d6867c88fb)) (q (w 0x1edc49f8d330bf2 0x1dbc27881730f02 0x29720d6c9150532 0x6b60d684ad8ae2) (w 0x248c4b684ad1a65 0x22920d6c91b035a 0x99c6a681df06ce 0x86c2f9867106be))) (q (q (w 0x1e4463890910a6 0xa6429085fc86cf 0x148649181730f02 0x1e9c290865d06cd) (w 0x2d3c0d6895f02e6 0x242414c876f118a 0xa6413d43679246 0x1e041b385f90cda)) (q (w 0x248c14c876f02e6 0xd9e14c895f0962 0x2424462857314b9 0x199c2cf81730f02) (w 0x257c3b784850962 0x6b60d683670532 0x231c6fc89c11149 0x1c4c1b3c29900f2))))) (q (q (q (q (w 0x253c51d452182e6 0x2dd42ad822b093a 0x19542ce822d1322 0x17544cc8aa914c2) (w 0x236c290892318fe 0x257c2548079118e 0x247c14c876f09e2 0x25ac330422b835a)) (q (w 0x8b614c85890706 0x15d42048d11063d 0xc7a24ec5a90b56 0x317c0fa88a50676) (w 0x198424e82310536 0xd7c13386810c62 0x23144298b3f0706 0x24fc14c8079118e))) (q (q (w 0x5cc38987b71372 0x16f427887b90eea 0x1edc49f822d0c12 0x121427881730e26) (w 0x247c115891b0ede 0x29fc14c895f035a 0x9ea0d6c8db14b6 0x209c18f422b961a)) (q (w 0x8ac37f81fb1382 0xa644848853177a 0x5cc38987b71372 0x12b448a8659111a) (w 0x36b409c86f51042 0x12c446d87ff169e 0x23140d68923096a 0xa643b7895f1212)))) (q (q (q (w 0x2cfa09cc29907c2 0x195c03141ad8532 0xc40318c0e845b 0x8c45084297852e) (w 0x24542be8297053e 0x1dd403c82230b06 0x162430585bd0f72 0x1d8c21e891f0c1a)) (q (w 0xa5e09c84330f6e 0x16ac211857d14b9 0x1e414b829b0462 0x182c2de87b90eea) (w 0x18342c489e31236 0x1edc3b1843d123e 0x6b415281390866 0x12ac17f89d0852f))) (q (q (w 0x294c33082670796 0x1c4c3db893f0706 0x16ac203848582e6 0x7d410c829b0462) (w 0x16f448d8589052e 0x247c30589e30c1a 0x24244628853087a 0x1ee43ba829900f2)) (q (w 0x6b415281390866 0x27041f78624852f 0x214c1b381071236 0x101e02d8299118a) (w 0x289c203822d1119 0x208421880cd034e 0x27c05180a50e7e 0x5cc389829900f2))))))) (q (q (q (w 0x1eec35187b9136a 0x101e04182971246 0x2d3c39484ab15c9 0xac4224844503be) (w 0x5cc3898bbd0e02 0x84410980628563 0x20845bc82ba8427 0x22941af80fb1896)) (q (w 0xc7c4e083830646 0xa840fa8213111a 0xa943db89b9080e 0x1f840b9871300f2) (w 0x6b414b89230562 0x231448482990272 0x15462942bb90a6 0x19ac5bc85ab034e))) (q (q (w 0xc7c1918107020a 0x86c10c88210cc2 0x99c03f86eb1896 0x27041c188a506be) (w 0x231442983671236 0x24fc03c82811212 0x1ee43ba87b71372 0xa645de87bb0d46)) (q (w 0x8b203fc1730e26 0x223410982a10146 0x1f8415d842300fe 0x231442985ef0562) (w 0x4e414c80791212 0xa5c49181ad054a 0x3fc1391706 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,24846642993039092099235815724867576661325478240270),(14,1753270),(29,1139543212648267957),(31,15053052125886106181698),(32,65289410679054060817121415),(35,596752388456989396940082192529),(36,56523997470041351514079371),(39,1425454),(40,1558330689396105290),(41,8486322025257252274310),(48,66498963705999737104793746),(49,126456119214177),(54,1094478076094898315),(56,5132029044302060292531397067882630),(60,16241770610),(63,16241279073),(67,7890565457472423925014783756255249),(68,117657408233504),(74,122406174417886809864421391),(90,109415830275254040306040874),(91,9335137998562622144688),(92,59380809293866),(94,114910240563337),(96,8117508748120295637137),(109,1753274),(111,139102985584672),(115,103366643761299),(121,64383048328715367900954771),(124,9335137998015014060236),(135,13355960682153648021546),(143,7158160953350030549130),(151,1085489020795371696),(165,117570471193471488694116358),(170,596756016009261034817843495081),(171,896334481614917131935196561450),(182,128657558593683),(185,413),(187,8929210537654111821963),(193,131955757015072),(197,8154397733217776050312),(202,25840670990362),(209,1753121),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(229,80273610948643),(233,199027308847139),(234,1026919682631073959),(235,873792345753075846),(236,873796743799586950),(237,124804368777350),(238,282270278373146871828672757766),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(252,2089335797133173826439968242941962),(258,10846928735012546469894),(259,2069053383298060412922936460328966),(260,10847144912192706764806),(263,563003285842821152),(265,100617059360865),(266,1035927981128999046),(271,119303521927200),(275,1139543212648169641),(277,15089999657226100555808),(278,12282019937),(281,563012079787966481),(284,8389091360),(288,10994520702001000833034),(289,8892357580805304238225),(290,10994736881380184383498),(293,1080990366688133217),(299,837765199746654346),(300,1053937981860438154),(301,70729023428980979902242951),(302,1053944579064422538),(305,11585037196439035723823),(310,76473450479740095230066868),(313,596757527350867870458148397224),(315,14353071147702035234888),(316,76170001332538897415151752),(317,491552),(318,58830449360938),(319,959382729375531144),(325,1360149213027319846),(332,16241279009),(334,792729752825872427),(343,100067303481398),(358,1080965627274182828),(359,131953543487632),(361,33067857343278268256500813882572209388418291269666),(366,68727262249020),(370,11289668611578937106450),(371,5132053817309495511269981197672624),(376,12684369951),(378,1089971177462849682),(379,56221839838157080735432850),(384,15385107008019447037972),(385,8929070911222122463402),(388,139102986346675),(390,972877035583225992),(392,8117522242974715674764),(393,14020088509202183315548),(398,824251650810216583),(407,842273747041992855),(410,968375085223272584),(416,7505387856700126030729720984199195),(418,136123914096138964260731154650329780404230),(419,139104060448956),(420,963870386419859479),(425,68723436503066),(435,1441284937437126770),(438,307039355139028688265558687778),(442,819742553423265846),(457,126457260597382),(462,120409073901718),(475,716157013416034358),(478,126458200129735),(479,563013732679901244),(480,1139543762806472877),(482,2332742054721878788405403396096014),(486,16980385824),(488,96768768688143),(491,76473192009122789901680778),(492,7416487435122425118868),(494,132506990485680),(496,1450016),(501,118209245339783),(502,139102919286962),(504,1139543211977171161),(506,1089975025887764626),(507,9335079445720152088721),(511,119860459298954),(512,128656552321162),(513,1053965468711075873),(514,128657491845258),(519,1630361895557537869),(521,129206643695786),(522,1026942225639629000),(523,8855504637149830373548),(533,183623811153990),(534,183623811153934),(535,4193041046141893528447779091317867689724583968),(536,183623408467982),(545,1548320),(549,68726725247035),(550,12323479003411914555406),(552,1085480221950484616),(555,9335137998015148032176),(558,15906463915),(564,1522266157712302098),(565,1522279351851835410),(568,981863890114265121),(571,995415378779332754),(572,1089988771796639890),(573,1089990970819895442),(574,136129065463146919049809389030130734678022),(578,17281992426349122688205219799968792608),(582,68727195140188),(584,8265105198912805240864),(586,626471715514104891236194934978),(588,72846193360510446223368386),(592,1053965467771551777),(598,1892466),(601,842273747042099354),(611,76473487395749536770498732),(614,708169410360627974135089586208),(615,73148682898672905106964619),(619,1558296054712647754),(620,139102919409851),(621,1558296054712582170),(622,1558295504352788506),(623,8929066404872709161106),(624,1008926173902356513),(630,8855419042361449373723),(639,307039356319764441765379637314),(641,8412728727937257513105),(644,73450582456313818746601626),(646,1139543762806726861),(651,1139543762806776013),(657,564566249851460304797359546511),(658,1666400589322141746),(659,70125667467947568205463687),(660,68723436552224),(661,10551947470165694996494),(662,1053965468308422689),(665,125909115060257),(666,307042983687456028022492430370),(667,1080950781652107297),(669,1585320401323032608),(670,1010265462141132823407404531744),(671,626470808303217831003182211266),(673,1089987120515678387),(680,194620672491619),(681,139104060121269),(682,62129319837744),(683,94016633266226),(684,123159731552352),(685,1859799),(686,517946396431958042),(697,500916249433730844048614312445708524388418),(704,199027308986435),(707,792375319070627035314632597536),(712,2028404386284037923462673126735878),(713,1441290983744380960),(714,13282160193960348811304),(715,1053962721878720659),(716,131955892592849),(718,128108541313192),(720,14631231578),(721,7932973748439779303562),(728,8892357587952935305410),(731,123155504037921),(740,76473450479740094625972418),(741,1094504467595583690),(742,1085497267132694729),(743,277331515939561726010775109666),(744,307042076882487431396084695084),(745,13429788193594314162220),(747,13873086573691184054388),(748,76170997623352613364146330),(750,1139539913509036205),(752,16980386000),(754,7969682571958972121223),(755,73148867591322213893497014),(756,6641602578040927420431),(757,1135037413930541228),(758,76171182131347190468673708),(765,132506252443793),(770,8892389113699881328817),(775,14698143894),(777,564567458592812495182448738452),(779,846779544551710860),(784,1504242962169978911),(785,8892357563211104788655),(791,123314123386406113793802265),(796,13651153627726985224245),(797,435578046347533668746836626380672779640838),(798,596756014607177867081553363110),(800,13873626950668336824372),(804,1026940026280878283),(805,203417369329699),(806,11142914371302220750890),(807,123155906756641),(815,113652235435006656753975369),(817,8634112177563386011744),(818,990876590685708428),(823,62129386946608),(826,2312442300355490579888528234397719),(828,8892357587952331268290),(836,432),(837,14351864145614343323654),(838,14698143886),(839,14499438098204019736582),(841,14315123789751604543522),(842,2312442301262406305528384630046738),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,1080959577744703520),(847,972878136973926536),(848,916146359274931756155043266610),(849,3514655),(850,3547451),(851,1914056233065988110),(852,1657386792527913008),(853,1103514964244193426),(855,1062978718434410635),(856,3186967),(858,9298167939323516395550),(859,67707963308071667656384545),(860,131956428898385),(861,73148646198826344638726174),(862,409860003831472142),(863,1504264402646474766),(864,117659825176744),(865,3547423),(866,14499591230488700059682),(867,819734300642762767),(868,307039355139028687715802873890),(869,14499591248083033849922),(870,3187043),(871,96217939001483),(872,3186983),(874,463901001343385614),(875,3186987),(877,129205234262155),(878,14905446625006609326090),(879,8633913992795529773222),(880,579424854020289055635369484460),(881,5132046385739734223248048614654092),(882,8634085085595334041626),(883,2951812344557387202574),(884,3547439),(885,2271877479334687806636249575604240),(886,76472675635408810423017624),(888,3186995),(891,3350835),(892,66195846811884692344004763),(893,684627416971264024),(894,1103514963975757970),(895,1396172513025007638),(896,175924612169745),(897,3547447),(898,222849156487367542845105913871),(899,9335142475223409205418),(900,3154378769),(901,123709353853068),(902,87421510336535),(903,1058448728514699406),(904,80273610948709),(906,596756016009297068013580206256),(907,5132046385739881909824718265483458),(908,599229174639565999459586367622),(909,277330306866150144393750110242),(910,3547457),(911,968361341193633816),(912,819742003264143393),(913,14647165200672710262850),(914,8929215044004330766538),(915,3318099),(916,14942313105852063088706),(917,15052993570294320398402),(918,711649014735487006),(919,1139536064882999490),(920,1035908187906162790),(921,1630361895557636173),(922,37783101309053013345042446),(923,50032745693198),(924,3514703),(925,3187027),(926,1058470170803470504),(930,1085496717980688557),(931,1053962721878532243),(932,3514715),(933,111838108835827811588194388),(934,1080944184179867760),(936,76473192009125538680750227),(937,125359426855066),(938,3514721),(939,986403780672577675),(940,9298244509318241820880),(941,1053922586415644778),(944,819741997224288271),(945,3449191),(946,8633792379110902775914),(948,1085497268005109960),(950,62476251390328352349334164257563279394),(951,53332488618016),(952,3416427),(953,8412526041763293757582),(954,3481963),(959,125903880405126),(961,76473450416684750496833712),(962,824254950418817166),(963,15705358563),(964,262473513392659557448776220682),(965,2028471242300489109506482273075206),(966,3416435),(967,3449203),(968,1026919682631098536),(970,1859767),(972,9298240005718076661856),(973,72846193333463555261997195),(974,117570471175457090184601610),(975,8597218666330316988586),(976,20605305834445075151186452002658992134),(977,9335115471769533120691),(978,1035907085978312737),(980,68727195009084),(981,950376),(982,76473450448206100000424124),(984,8929282601297611768013),(985,76171219020309195453202601),(986,96218407903247),(987,420),(988,424),(989,428),(990,1026919683100868776),(994,5387097863744825712655),(995,481917599077490714),(1011,25840670990358),(1012,8892357587952868163778),(1021,13356005721448725102683),(1026,12765628834200420835359),(1027,16175112400),(1042,118210923389062),(1045,819735405792378934),(1047,1053962173934075918),(1049,58830046847058),(1050,1008908581313396769),(1051,14315123807345938333762),(1053,309519165665512367493443182626),(1055,106394770266968808303108128),(1057,259998541189180248672323338274),(1058,7896026202252887867535),(1060,1139531664017686696),(1062,8633918497494601515146),(1064,9298240006267967332527),(1066,9298149907334297763988),(1068,1135006073687965820),(1070,8892357587952868188354),(1072,1139543762806735053),(1073,8043618172539877081231),(1074,1085463728873414795),(1075,73148646149317537614151818),(1076,76473487400253688703828142),(1077,73148646153823890047664332),(1078,128657491845263),(1079,1026942225773822146),(1080,9298240006267967611082),(1082,86871284777103),(1130,53332488216593),(1151,1035926881885814886),(1159,9298248983227028275317),(1170,131951059410991),(1171,788223402808057895),(1172,10671570959),(1173,196819561537571),(1174,13873032533799022264416),(1175,68916704736826544945782920),(1176,64987511238522682488291475),(1177,1035951067181686880),(1178,4026925088),(1179,1080947479962943520),(1180,8929210537655118545042),(1181,29058531360),(1182,15235211379),(1183,3449209),(1184,183628039012422),(1185,1080966171660525626),(1186,1026944424797028539),(1187,8264979067335235330075),(1188,8412692696941886718105),(1189,121504424419388),(1190,1777780),(1192,10133889074),(1193,8892357587952800907417),(1194,972895727280873608),(1195,32438948806682),(1196,3154452512),(1197,1085468127255675049),(1198,1008906382692761633),(1199,53332220182560),(1200,3481959),(1201,517972787932479526),(1202,63779258556504),(1203,563012083009585200),(1204,134706416525492),(1207,409860003831472150),(1208,1058448728514674830),(1209,11142297321521979711530),(1210,1026944424528593041),(1211,139104395952301),(1212,1085496718249025709),(1213,15839617219),(1214,8264857502583775559738),(1215,29922832695026112912244742),(1216,11142315338119512449038),(1217,123155906691105),(1218,27649245216),(1219,8965991420966902775942),(1220,626470204061682467768628641937),(1221,175930249535536),(1222,846779545893945483),(1223,139104530112700),(1225,96217939001489),(1226,1892534),(1227,1504261105521393678),(1228,1139543212648112304),(1229,1139543212648317130),(1231,123709018415257),(1232,118208171548814),(1233,118208171557017),(1234,13577366650333239771216),(1235,481918149437284378),(1236,117657543196806),(1237,1085491214918361119),(1238,175929444237359),(1239,76168193357941247314985006),(1240,8043618185727237677083),(1241,139103321907373),(1242,3481935),(1243,132506252411081),(1244,3449143),(1245,1026942225639678146),(1246,433326771706860244160326934561),(1247,85221144477754),(1248,175930249535520),(1249,134702591033512),(1250,1139531663614886033),(1251,981864992377716826),(1252,1134987379708313724),(1253,1008886590141939808),(1254,837749804301860922),(1255,837756952268292154),(1257,9335079445721964413122),(1258,118208171483271),(1259,76472970819354333613318338),(1260,3481903),(1261,810742502202212376),(1262,139102986379445),(1263,463901001343385631),(1264,64080595611984007657504902),(1266,2535548817784198423396314847182882),(1267,14765744323),(1268,14698438810),(1269,129205704024239),(1270,8892172917275381571719),(1271,16980418780),(1272,1441281085925613600),(1273,463901001410535438),(1274,68723436568618),(1275,8634112156672665083962),(1276,8634112154473641828406),(1277,87421510426771),(1278,1026944424058880194),(1279,601709890642776143012215996550),(1280,788217356300238987),(1281,842269348257251467),(1282,9335137998015014084826),(1283,9298194903193631940710),(1284,15369371760),(1285,202317723697169),(1286,810742502202146832),(1287,120410952949907),(1289,3416411),(1290,7342856270845887814182767992504394),(1291,72544035688044840194793505),(1292,1612350795918393382),(1293,120960977617043),(1294,8633787858466026315806),(1295,1080987066475348001),(1296,1008885487811026976),(1297,842269899086766219),(1298,14563647603),(1299,17594266599438),(1300,125909115543766),(1301,132505715417264),(1302,123709823098995),(1303,1396179110094872614),(1304,8486322008206566809616),(1305,175925014822929),(1306,7158160953350030573706),(1307,972895727079022663),(1308,517946946456313882),(1309,1139543212648317098),(1310,1053921485226065969),(1311,8412728726839155589314),(1312,792727552393306248),(1313,12416630957),(1314,1053941280395296874),(1315,94018915745931),(1316,118761685803158),(1317,1013422626436186257),(1318,120410617757855),(1319,14698438815),(1320,65289669010057027776749704),(1321,852056),(1322,4787193425973211725245750300622988),(1324,76171219020333934464827560),(1327,102816753819802),(1329,436893147474370577),(1330,1085491219214647472),(1331,8412728729038447247554),(1333,1053963273782313164),(1334,2170465435547780508135207559380998),(1335,986405426718515340),(1336,247605539200129040543652315146),(1337,206715971444761),(1338,138552827355251),(1339,1139531664151756953),(1340,11142315338119445266446),(1341,1134993975368638494),(1342,409868250168680467),(1343,933942),(1344,2213825487468602064910),(1345,1666400589322010674),(1346,6862977020473640075402),(1347,21476384800),(1349,63779392733266),(1350,7969817691493336531089),(1351,14462490561363849658374),(1352,5387097863744825597977),(1353,7158178970498392875142),(1354,7583686688),(1355,87421510361227),(1356,13208332681418425950255),(1357,16242229475),(1359,129207784136843),(1361,1008909131271159904),(1363,129207784038539),(1364,1139544862318485724),(1365,1062978719844090060),(1366,13651108582383788974135),(1368,1085463728806281351),(1369,995412625906122888),(1371,716157013214765191),(1372,9298244509318241714380),(1373,15101264077),(1374,123709421101208),(1376,716157013416091783),(1377,842269349196808334),(1380,118210050646163),(1381,986391134678106271),(1382,1094477526070542490),(1383,15101296841),(1384,13577884602223336800273),(1385,968370137823649937),(1388,1139544861244612796),(1390,1053962723422060682),(1391,8412728726838417309849),(1393,8389550168),(1394,53332488683552),(1395,9335151511563212128465),(1397,13356005721448725102666),(1398,132502963167313),(1399,87421241925771),(1403,1080962878159519856),(1404,1585329197751697440),(1405,3691397142),(1406,594245071879327059109264850984),(1407,17594266632214),(1409,17594266599441),(1410,1657386792527921249),(1411,7453250302387439124619),(1412,193520556646432),(1413,416),(1415,9298212975316300472413),(1418,7584145496),(1421,32989308600346),(1423,15101296729),(1424,130307229155533),(1425,1612350795918622790),(1427,94904624852840169098043423),(1428,118210050646169),(1429,10671472663),(1430,12765561280205473407007),(1431,123709488234649),(1433,32989308665882),(1434,6509953049),(1435,1013427577862815896),(1436,1288047087694594065),(1438,986403780672307293),(1439,393248),(1440,108203104088588605979025455),(1441,124807120380038),(1442,7158178969948368552070),(1443,120960976576539),(1444,1080980472493310064),(1446,1026944424931295426),(1447,122408351372412926619615298),(1448,8670956114573656211590),(1449,11806790008317905551392),(1450,129207784521837),(1451,1080947480969617441),(1452,7158129430352400441490),(1454,277331515939597768003812868140),(1455,86871619936289),(1456,8670987639222433071242),(1457,1080987619922960528),(1458,995398333932847259),(1460,981883686357368922),(1461,120960976511003),(1462,8855473083357954695207),(1463,1711436585595797564),(1466,1139543762471190740),(1467,15089945614031377539106),(1471,1612345298024587305),(1472,1094477525197996179),(1475,7383693401798483610300883088785451),(1477,8117553796212002873523),(1478,13355960682703672369243),(1479,21476286496),(1481,1338782651207984607975840436797446),(1482,13208332681419164295238),(1484,76473487395749536770457772),(1485,62128917250080),(1486,1134990677303369817),(1487,837753100084912186),(1488,100615985512595),(1489,100953939833753197487767566),(1491,9335137994166656237762),(1492,131956764057681),(1493,139103322202320),(1494,819742553758810166),(1495,648596970684858415),(1496,1058448728716075162),(1497,1135040163111370840),(1498,1558304301117038618),(1501,123615100291544634567647238),(1502,175930249486368),(1503,14315123789751940145186),(1505,122407096840658888262115334),(1506,13429788193594314203180),(1508,14905419600110645796898),(1510,102816485294234),(1511,819754099772031030),(1512,1666400589322141778),(1513,120409141239978),(1514,792729753027223687),(1515,990912328639266963),(1516,1085463728873414798),(1517,1058449279075868826),(1518,6973693518111768363158),(1519,26391433527334),(1520,1085463728604979342),(1521,12550660238),(1522,1630361895557619754),(1525,1058470171877130378),(1526,1094478076094660755),(1527,120958896726156),(1528,10884029392041627942946),(1530,8117486211428514922634),(1531,100063209373750),(1532,76472970792326687394119834),(1533,13651113095330338922551),(1534,7969961829224621981831),(1535,1103514961828012178),(1536,1657454962584191024),(1538,1135040163112337496),(1539,873796744135131270),(1542,8929066404873044705419),(1543,8486322025807343861928),(1545,1135039063399309484),(1546,8486484121854260568154),(1547,69518621698681120282239015),(1548,1504255606821888014),(1550,63779392602162),(1551,8855473063568490938456),(1552,1396179110363324454),(1553,1058470170803527819),(1555,8855274888140710928435),(1556,1103514962096447634),(1557,139102919409818),(1558,139102919409823),(1559,1080950778497736734),(1560,96768432914478),(1561,963870386017198219),(1565,916151800327122249307646722098),(1566,93469629595694),(1568,129207784546474),(1573,12550660246),(1575,67707520536664406315245599),(1576,1504264404458881038),(1577,163425616307353245215308726278),(1578,120407194738827),(1580,96217938968711),(1581,96217938993287),(1583,7158183480145401471146),(1585,133055739748507),(1586,810742502202261534),(1587,1139543762470928564),(1588,9298244509318241452204),(1589,100615985512601),(1590,986399381686542483),(1591,10671538315),(1592,101716571013289),(1594,7969898747490334834823),(1595,1139543212312354989),(1596,8080642281020750913695),(1600,1504261105521393734),(1601,1288047087694561297),(1603,14429708435),(1604,103366643605651),(1605,788217355763310608),(1606,8634062633022300250250),(1610,9335151511563211866284),(1613,8670987648018593210506),(1614,247606446115881703097323814922),(1617,6457072074813548388382),(1618,788223404620783751),(1619,8412728724089973784721),(1620,96768768532615),(1622,120960977551499),(1623,129207382007947),(1625,8892141388778314014750),(1626,7969898747490334834833),(1627,139102919286954),(1628,69518621698681124309262435),(1629,72846193360509896266252482),(1631,1139544862318485692),(1632,1585320401255899168),(1633,626470808745939689869910900880),(1635,120960977617083),(1636,8264857497636711743584),(1637,846779545692618803),(1638,8412701688746569187496),(1639,8412728721890614984857),(1641,139101241565343),(1642,72543260834744847966658703),(1643,76171219020333935337275560),(1644,123159664853081),(1645,711652310518538270),(1646,594277717488516516380130017420),(1648,126458133012614),(1649,100615112966278),(1651,792729752825061391),(1653,941344690761965702),(1654,12282216478),(1660,1080963972637270070),(1663,8412728725739174199490),(1664,972878686729740424),(1666,76473598022154291630325941),(1667,716156463526002742),(1668,87421443252359),(1670,13208386729564038815782),(1671,7158178974346951868550),(1673,9298212923639857995875),(1674,247610677356250354299502420008),(1675,15772459226),(1676,16175112368),(1677,72846488521905530851418279),(1678,12282224787),(1680,1135033558256984169),(1681,10671472779),(1682,11745353867),(1683,16107626608),(1684,15033884768),(1685,1134993977180651535),(1686,1504253408201777166),(1687,96217938968721),(1689,1089997561312190569),(1690,1053968764226060393),(1692,7932924206644854997131),(1693,6457076578413041164321),(1694,1139540463198101692),(1695,8412728729038313152706),(1696,1062978719843836079),(1697,8412557571359201657000),(1699,1135040163111411824),(1701,206715971575911),(1704,1058466323049701515),(1712,120410617364555),(1713,66195846802871445708161179),(1714,1396179110363324438),(1717,1008926170479853643),(1719,963853886832238615),(1720,8633913996085943459883),(1721,1008905284121591904),(1723,5829828728713110102049),(1724,981891933634019483),(1725,14315231909132372639788),(1726,1008893184392421391),(1727,1523895),(1728,626470808524578760987141374156),(1729,10847144907794660253719),(1730,7932973744041330139274),(1731,7674638264415126954119),(1732,626466575808150792026341908617),(1733,139102919475354),(1735,747786514375157185341655736334),(1737,1035914785915191329),(1740,16980386008),(1741,58639839069354975732777094),(1743,1139539913039372463),(1744,106665245892767),(1745,1058470171944280203),(1748,990912328974688403),(1749,990912328639283339),(1751,1035914782559707169),(1754,846779546430816403),(1756,113652604410425475460472880),(1757,10671562899),(1758,491568),(1760,4624906907208693492381986403221640),(1761,37887480772766443021092091777892057224),(1762,1914089222441812010),(1763,824255500577259655),(1764,10671497355),(1765,8154397714523997978760),(1768,8302007695911230292104),(1769,6510051359),(1772,1085495068646047889),(1774,1026944424595701905),(1775,1026944423118971025),(1780,1058448727910498350),(1782,1558366974286454810),(1783,321),(1784,107212048482320),(1785,12323438472114914017294),(1789,1062978719844090057),(1790,12683968544),(1791,7583563793),(1792,335),(1793,1085491218274975889),(1794,1548336),(1797,1085492869622939801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bea097c12f0b61 0x4e657f827b067a 0x23e4463890b1699 0x23e42a281ad80fe) (w 0x34cc4d2429780fe 0x236a158c433095a 0xac448f82bb90ba 0x231c48582971376)) (q (w 0x1e0448d807f11f2 0x242c15d429782e6 0xac603f88f9118e 0x12a42568d3314a5) (w 0x274c2a282b1123e 0x231c48582971246 0x151a14bc07f11f2 0xa5c03f88f9035a))) (q (q (w 0x242c4ba88da835b 0xa5e03f88f9118e 0xa6414b8dff0fc1 0x247c33c85e0852f) (w 0x23e40d683a5052e 0xac648588c700fe 0x2cfc152827314b1 0x19e41588ab90b36)) (q (w 0x231c4858297123e 0x1fc47c829900f2 0xe941d18319095a 0x10bc13d4079835a) (w 0x1c4c3c0879706ce 0x2a6c48a829902e6 0x248a03fc079095a 0xa941af836708ae)))) (q (q (q (w 0x5cc59f827b0e26 0x247c03c82991216 0x180c3cf407980fe 0x1e603c8a7e80ff) (w 0x6b61d185df0ed1 0xd02139c5070a89 0x144423084eb07d2 0x119430f42979b16)) (q (w 0x1de4345872305b6 0x17cc2e985350eee 0x15c01182690436 0x34341488bdf0792) (w 0x1ee44b086890dd2 0x9f42058b0b0f1a 0x18cc1df42998a9e 0x274c29f85468563))) (q (q (w 0x12a44b286331002 0x1ff43fb87ef097a 0x19543fc865100f2 0x19540d68a3e8577) (w 0x1fbc25c82bb0cf2 0x194403c41ad8fee 0xb6e4a686330577 0x16c20d6c1ad1002)) (q (w 0x15140d687ef0fee 0x3804640433d835a 0x18cc6cc88008683 0x6b43db893f1a96) (w 0x19543fc865100f2 0x1fea19ec33d0ffa 0x134460e43678a9e 0x18cc16f87a91472))))) (q (q (q (q (w 0x13cc27a8836877f 0x372464386fa8793 0x1fd45af840793aa 0x3072211c7f10b6e) (w 0x10be16f855d168e 0x11165d389d710b9 0x29b21f8c3f1174d 0xcf2224c2e105aa)) (q (w 0x12761a484658206 0x50c1ec802d0095 0x1944181402d894e 0xc0e28284e88287) (w 0x2d21ecc6510039 0x1e205ac88913f2 0x14144f343d987b2 0x11962328d6e8a43))) (q (q (w 0x8fe11f83f30b59 0x2a2a29cc1710d9d 0x1dd42d388330cd2 0xd022bec3ef0f72) (w 0x1b641da8723172a 0xfbc13e824118a6 0x1e2120c7b70ec6 0x262c40545839702)) (q (w 0x6ec3df45859046 0x6fc3f2459b8f82 0x24622cdc59b038a 0x194c00e45d39a6a) (w 0x18963198a8a8bc7 0x2bea328c09f160d 0x157416f81490e1a 0x19ae04d880e8cd3)))) (q (q (q (w 0x1e2329c65300f1 0x191403c42ed85da 0x19b64c380788c8b 0x1e2316c62d00f1) (w 0x18a403c46278c4e 0xbd630882f48c53 0x1e223dc61108f5 0x184423c46438c86)) (q (w 0x11d623a807888f3 0x196a315c62b00f1 0xbcc03c465b8c22 0x19ee30886fc85e7) (w 0x25a233ec6111535 0x18445ba46918c22 0x172e2e580788d9f 0x1c9236cc61110d5))) (q (q (w 0x18443d846ef8c22 0x1bee30888608deb 0x318a37ec6111819 0x2fb403c470d8c22) (w 0xf0630883c08e4b 0x243a39fc6111a8d 0x1844633479f8c22 0x1ec63088b988f5f)) (q (w 0x2eca3dfc6111809 0x184466147e18c22 0x1fc63088c3a8fcb 0x21a20bbc61102ed) (w 0x184428647f58c22 0x14fe308853e8a1b 0x1e238cc6110e31 0x18441fa406d80da)))))) (q (q (q (q (q (w 0x145e308851687eb 0x219a3fdcacd00f1 0x18446c047ff8c22 0x209e3088bfe9043) (w 0x179a267c611099d 0x184426f45e78c22 0x1256308849489bf 0x1e235dc6110d75)) (q (w 0x184435545098a12 0x1c1e30887068d57 0x1e2429c6111271 0x27fc03c4861931e) (w 0x21a63088c2890cf 0x131a2a1c6110a85 0x178c03c44c78c22 0x1d6c11d89cc80f3))) (q (q (w 0x6d404180670522 0x79c3d945e38362 0x1c945a283588c23 0x1ece6b58a148e4b) (w 0x195415d8cb904f9 0xfbc26f886b8462 0x21ce1f5831902ba 0x21cc4e38c7909bd)) (q (w 0xaec18c815d07d6 0x27ac26f886690e7 0xfac439875b04a2 0xfae564831902ba) (w 0x20aa439c6330cc1 0x1964157488d8cb2 0x29c02443eb87d6 0x5741f58d391406)))) (q (q (q (w 0xb0415e800e8093 0x29c129805287d7 0x56c5004053800a 0x229616f8afa84a7) (w 0x1a0c34085df1a09 0x153c6e248c583e2 0x30542d448c78f72 0x236e3dc87750172)) (q (w 0xb6413182ff1839 0x64a131c6890d4a 0x34320bccbef02f2 0x2d0443b48eb8b16) (w 0x108a47cc8a1113e 0x27544e54909838e 0x243e4ea8cc89217 0x24564518b9b1131))) (q (q (w 0x246e4458b9b1101 0xdd23e3c2df0f8d 0x122c37743759a0e 0x2a402744e589ca) (w 0x146c29f85468ddf 0x223c442887b003a 0x12fc00e453f944a 0xebc20e8310923f)) (q (w 0x30cc2918bf49247 0x248c1d484b9092e 0x2b3c2a381b30362 0x16ca24bc15f0a0e) (w 0x87c44049398ab6 0x22040e184f10a7e 0x220210fc8090a7e 0x253e3f581c70a36))))) (q (q (q (q (w 0x22022aac55517ed 0x20aa4b2c51b0392 0x25a65778cb501e2 0x25a44b5cdc91a0d) (w 0x25a643d88850e5e 0x2b04089817f1969 0x221443d872f12d2 0x2b040508dca92d3)) (q (w 0x31403a8d0692db 0x2741db4987835e 0x26ec4b68bad130e 0x21ec397804512d2) (w 0x2c5444343b7910a 0x1f241db895c92d3 0xede4a7851b12ca 0x21ec44283f712b9))) (q (q (w 0x2eb4332882a929f 0x6cc05d809d0142 0x25966848bac8177 0x8944e140bb8176) (w 0x604683813d0d02 0x3144c3807502f6 0xdd205dc0bb0192 0x2ee05d809d0142)) (q (w 0x2eb44e28a77179d 0x253c05d803d0086 0x12b44b440bb876e 0x17ec254853f1116) (w 0xedc0e388811b32 0x155205dc0bb0fd6 0x10cc29f888b0572 0x1fac2a38d991c16)))) (q (q (q (w 0x22140e481c51102 0x2ec3e483b710f6 0x6062e588868177 0xdd61d4849b0c25) (w 0xede4ae89650365 0x126e43d88851bbe 0x155604e80a11055 0x2b7a2e5c02f1055)) (q (w 0x20ac070895d1496 0x51c43d88851a0e 0x184e24d813d005e 0x4ac0c7821f0575) (w 0x3404e807500ce 0x51c09e802f0c26 0x377c4ae413d8936 0x155443d8885028f))) (q (q (w 0x4f624d813d01e2 0x30c06282430599 0x148c1858278843f 0x312c0ac81af031a) (w 0x51c0d7c13b026e 0x4f405d887b110a 0x8941858bce84f3 0x290c0658197059b)) (q (w 0x21ec4428ca70a32 0x9d4060449b8752 0x30c062821f1376 0x126c4ae8d2f0aaa) (w 0x21ec44283a904f2 0x30609e813b026e 0x25740d785550369 0x21ec44280c115be))))))) (q (q (q (q (q (q (w 0x30609e81370176 0x3b20d7cd091055 0x56442a8191060a 0x2ec249848b035e) (w 0x3b609b8c4b0276 0x222c0768a2b075d 0x1c4c1c089ad054a 0x216c43b836502e6)) (q (w 0x2b7c4ae8d2f1896 0x2214060807d00ea 0x4dc05d888f10f6 0x2b0441540c1827a) (w 0x341c09f80f102f6 0x22140a380750182 0x172c06140ed90f6 0x2f3c1be822502ca))) (q (q (w 0x63c0cb80e10616 0x4de05d85151486 0x3b409b896b12b9 0x32a09bc13d0266) (w 0x329c0c68a43059a 0x341c415895d01c2 0x4dc099887b110a 0x252a070c13d01da)) (q (w 0x6340c782bb06be 0x3404e80670256 0x2ec447802f01c2 0x19e09e80ed0266) (w 0x34940c68275043d 0x25746838113175a 0x19c06180c5194e 0x21ec4428133026e)))) (q (q (q (w 0x2572033c0ed027a 0x22140628ca7036a 0x4fc07b80ed10f6 0x32a070c0c100ce) (w 0x25746538337044a 0x21ec44280e10aaa 0x3dc18680ed027a 0x304033813f01e2)) (q (w 0x15545d689fa80cf 0x377c033803d12ba 0x377a033c87b110a 0xeda060c88510f6) (w 0x602033c0c100ce 0x259c33788890b16 0x192421982b90836 0x222c29f8adf0986))) (q (q (w 0x220470585450a8e 0x223c43d88850392 0x19c3e480c18176 0x21dc1af86da81c3) (w 0x5cc389898b0702 0x216c04687351112 0x4fc2198d071a4a 0x267c1ef887f0572)) (q (w 0x2d34283888b098a 0x1c840e488811c16 0x2ec447887b110a 0x38607080670f92) (w 0x341c0d8817f0181 0x30607080670f92 0x5cc2de87811415 0x2224034806b0b72))))) (q (q (q (q (w 0x141c219887f0e6a 0x382c2a285491116 0x22140e482ab1102 0x23405d888f10f6) (w 0x349442d80670f92 0x6cc07081b1026a 0x19c39080c102b6 0x3061e8804e80cf)) (q (w 0x1faa070c5b10a89 0x3b64408067038e 0x1f24099c97510f9 0x1fac43d8885038a) (w 0x4ca033c0ed00ce 0x1322076c88510f6 0x4ce29f83a90576 0x2b3c0998a3f0039))) (q (q (w 0x72099c87b110a 0x4cc43d88851a7e 0x2f8c41d88768267 0x21e441488830106) (w 0x366444783c309e2 0x2d3428a86791116 0x1524442887b0a8a 0x195433e8870826b)) (q (w 0x10b41f4801d0576 0x10cc3dd87391746 0x19e46cc850710fe 0x221443d85450a2a) (w 0x4ca09ac1350a92 0x2b42099c135123e 0x222c0b9858b0f02 0x4d407687c8826b)))) (q (q (q (w 0x21ec44280e1110e 0x19541a440e18a7e 0x3b43e48c831c16 0x2024033887b110a) (w 0x4cc3dd86a301c2 0x187c17e8b92826b 0x2f0c3ae85510c32 0x33c0a8802709aa)) (q (w 0x1afc35e8997085a 0x1f243638c831672 0x1a8c03388791052 0x1edc3c787bb0e72) (w 0x222c07687c90882 0x4cc404887f026a 0x1502070c0e10ae2 0x4d607085070a7e))) (q (q (w 0x1b1c59c8b6b0859 0x4cc40480670f92 0x3b439c86a30a0e 0x4d421980e10f76) (w 0x3b600e82bb01c3 0xddc2f0841b0d05 0x4d64b087b88267 0xaea09bc3190039)) (q (w 0x4de09b837b0782 0x4ee0f38247181d 0xc7a09ec3b514d9 0x7fc2a78b7f0892) (w 0xe2c1da8b410ac6 0x153c0ff8be50afe 0x1edc3b186890e06 0x258a0a3c7b90eea)))))) (q (q (q (q (q (w 0x7fc5f28b7f027a 0x360c18f413d8a9e 0x35dc458417b8642 0x24ba0bfc00b0022) (w 0x1140d18181802a 0x260c00a85330e5e 0x32a0cbc51f0c9e 0x36ba0d7c2c700f6)) (q (w 0x4ac19183b903fe 0xf9c34480370e06 0xde2a980fb0c06 0x1d409f811b1395) (w 0x2a8c43141e7830e 0x3d4186818d0236 0x1b8c1648d7306f2 0x6bc28881e7189e))) (q (q (w 0x90c0e1864f008a 0x65c0bf83af1306 0x149a0f3c51d0a3e 0x34042a9812b0c06) (w 0xb246b9869f061a 0x4ae02281af032e 0x1d409f802f1395 0x4ac62780c9030e)) (q (w 0x70c327804503ce 0x5fc1d789830486 0x4ae28e851f032e 0x4ac0d7c4c10345) (w 0x65c327817f075e 0x193a095c51f0a3a 0x203c28f83af035e 0x2ba0d7c12b0a3a)))) (q (q (q (w 0x61c03a8ca30bca 0x2ea057c0cb0192 0x1a7c1868d01006e 0x2bc1628cb3009e) (w 0x193c1218045035e 0xebc40a81971306 0x147428f812b101e 0x195439840378a66)) (q (w 0x2ee4a88aee815f 0xb7c05d8c871215 0x196403340bb838e 0x334c41a80bb0257) (w 0x108c2db81c71162 0x2ee28d81a30c9e 0x29c0548d3b1395 0x6be033891a832f))) (q (q (w 0x272a0f3c78f0f6d 0xa8210fc0170392 0x2f46e8427587c2 0x26ac0248818817b) (w 0xb2c1b28b3f113a 0x116415281ef03d6 0x352c48387691a32 0x1e7c3d487b7127e)) (q (w 0x234c32a82bb11fe 0x7ac42c856d074e 0x9e627881f103de 0x7c413c8a2d10b1) (w 0x2c52163c1ef03d6 0xb1c25688ff163e 0x9e40f881ef03d6 0x1edc49f8d4a858f))))) (q (q (q (q (w 0xb36024804e8597 0x10bc4b985e9113a 0x2aac1f48231085a 0xeac2b4873d0b6a) (w 0x196444282bb0ada 0x7ac0f7865511fe 0x26d434486e903e2 0xb342f442fd8f72)) (q (w 0x22744718997027a 0x36416a82df14d6 0x153c545861b08c2 0x1dc44da82fd1206) (w 0x2c2c3dc87630f1e 0x221447f879f0f6e 0x234c32c86550576 0x346422c8433054a))) (q (q (w 0x9e416389070c0e 0xeac0f781eb03e2 0x22cc2b6856b0abe 0x4f428d89ee827b) (w 0x20c60c87d8827b 0x2cb440c81b31326 0x284c09e88f107de 0x240c3dc89b51616)) (q (w 0x22740c288e31a2e 0x15bc33f851109e2 0x282213cc9ef0ada 0x20c4c082a5055a) (w 0x269c0a988190366 0x1a243748279009e 0x14444718d171206 0x19fc1af889d030a)))) (q (q (q (w 0x6164f7856d0ade 0x15b42b783770cfd 0x16fc4634185830a 0x4f45d488f084f3) (w 0x1b02163c433100e 0x7bc0f581f10caa 0x7ac15d86c085fb 0x19821a4c1ef03e2)) (q (w 0x1cac1bdc22b0b1e 0x13ec27e893f0962 0x1e7c3b787b712be 0x157c17e88ff0692) (w 0x4f447888b31082 0x7c40f5818510b2 0x502163c2c703de 0x1dfc19b80f1021a))) (q (q (w 0x28346e48d0900c6 0x14cc0e381c90fee 0x7bc0f581f11452 0xbf4163813d11e2) (w 0x321c68489e085fb 0x72408b8a0d15de 0x7ac1d381f10a66 0x22dc1d683ab03de)) (q (w 0x29cc3fb813d11e2 0x4f447887b7127e 0x7c40c282bb0f3e 0xb1c17e81eb03de) (w 0x6162788686827b 0x279a0f5c507198d 0x35dc4e541ef8a0e 0x194037818e83e3)))))))) (q (q (q (q (q (q (q (w 0x1be11d86d480cb 0x25d2163c47b0575 0x29d433042fd827a 0xdf609e83ae8693) (w 0x25221c0c13d13a5 0x4f451f43a7827a 0xeb609e86788757 0x4a1d7c13d15bd)) (q (w 0x4f40074013827a 0x2609e8008801f 0x21721dbc13d0b91 0x4f43f443c1827a) (w 0xf9e09e886e87a3 0x1ef220dc13d0e5d 0x4f45fc442f827a 0x124e09e8ca68893))) (q (q (w 0x105224dc13d1975 0x4f46a14415827a 0x131609e8d1a8987 0x1e42264c13d1bbd) (w 0x4f43cd44d5827a 0x147e09e8a668a3b 0x2d32291c13d1a7d 0x4f41214527827a)) (q (w 0x14ce09e8dc28487 0x370229fc13d0ee5 0x4f46ee4553827a 0x157e09e8ba68aab) (w 0x382a2b4c13d1999 0x4f467f456b827a 0x15be09e87528adb 0x12621fbc13d07ed)))) (q (q (q (w 0x4f40aa4499827a 0x16c609e86e082ab 0x18f20eac13d03a9 0x4f424a45b9827a) (w 0x172609e8716892b 0x25122e5c13d0f59 0x4f431145e5827a 0x9b609e826c8bd3)) (q (w 0x27f222bc13d08ad 0x4f44a94603827a 0x184e09e89888c0f 0x1112173c13d05cd) (w 0x4f42814445827a 0x188e09e87148a07 0x4ba1f8c13d07e1 0x4f4667412f827a))) (q (q (w 0xfae09e83ea8c7b 0x248a324c13d1b11 0x4f424b4679827a 0xdd609e8374892f) (w 0x63209ec13d0301 0x149c1e8418181ea 0xf461d083a90746 0x1892308c61114b1)) (q (w 0xa7a35fc38f0722 0x9f439c82311282 0xe441c6838b0f76 0x10ac0598b3e853f) (w 0xe2c3dd87390862 0xa9416287cd071a 0x2cac19140b3853e 0x20340418289053f))))) (q (q (q (q (w 0x1ce438186210862 0xe2c3dd868904fa 0x2cc0278391071a 0xa941af84568167) (w 0x2ab2144c3870706 0x79e0f3838f0722 0x10aa360c6551151 0xaec45446c79c02)) (q (w 0x20320f3c1e70dc3 0x36f40df835f1b42 0xa9416287cd167e 0x9446a0807f0c1a) (w 0xc641c481e71122 0x1fe36086e10cfa 0x10cc1c6838b0d8d 0x4d42bf407f80fe))) (q (q (w 0xe2c03f885f03fe 0x1fe36088b90722 0x1fe03f80b31179 0x2ce282862b09d1) (w 0xe2c2568b231171 0x22b21c4c1350722 0x1a0427884d70a22 0x2a2c3dd86310e92)) (q (w 0x38141c78391071a 0x230415686bf1192 0x23021c7c85f00fe 0xe261c7807f0712) (w 0x16020f3c1e71121 0x7d404185f112e2 0x15e42bf84310856 0x1ee43b189b50eea)))) (q (q (q (w 0xe441c6838b0f6e 0x1fc46088b90712 0x21e203fc6c103ce 0x1fe454807f0cb2) (w 0x6a20f3c6db1b35 0x1c7436183870f6a 0x151c2b5845e8713 0x146c56783f70266)) (q (w 0xe2e33b85408267 0xe360488151034d 0x182a1c7c36f1b69 0xe8417e43918486) (w 0xae40df8b3e89af 0x15e451b861e89d3 0x17c65ee83548b03 0x272235fc125156d))) (q (q (w 0xbd2090c1250242 0x2f3429f46c18612 0x1b1e128870f1586 0x1a0a2adc55b1475) (w 0xbf42cd44e389c6 0x3ca370c64f0db7 0x6ec3f740f388de 0x540bf46e3901e)) (q (w 0xa9c17d869a8e1f 0x18bc57d827b12b2 0x1c5603f81c7166a 0x6e447d82fd0fc5) (w 0x6f64658823037a 0x1c5e49089c11145 0x1fc04c80930d15 0xcec1aa88a28e43)))))) (q (q (q (q (q (w 0x2efc39082910462 0x2cfc16880d105f6 0x222c5b68323063e 0x26e454a8905109e) (w 0xd7c3dc89d90f6e 0x163432f433b84f6 0xee502803a8b1b 0xf2232fc45d0d9d)) (q (w 0x1a8c21c838d0f3a 0x1fc3dd895f15ca 0xf241e383408873 0x9b21a0c07f0a62) (w 0x8a40a0403b8076 0x50607884bf12aa 0x2462114c9f1009d 0x195c125426d8a9e))) (q (q (w 0x1cbe64388d88a63 0x132239ac2fd11b1 0x12fc46c473d802a 0xe8c1ef856c8ea7) (w 0x4444aa81410096 0x1c39e875311b2 0x1194581404b802a 0x1f7c0dc8d271116)) (q (w 0x1cbc40f804b0ffa 0x2f92025c0150e6a 0x29b20dcc3ef170e 0x1fc001473580fe) (w 0x1a5e03f86968007 0x15ca34cc07f0d31 0x1fc27f457380fe 0x1c8e03f872289ff)))) (q (q (q (w 0x20da394c07f0e51 0x1fc395473d80fe 0x1b2e03f86ca8e57 0x1a3a345c07f0d15) (w 0x1fc5e1468f80fe 0x1d7603f8bba8ea7 0x7e23b9c07f18a5 0x1fc42141f980fe)) (q (w 0x1e4603f8b5c8eff 0x2523cdc07f169d 0x1fc3ce409580fe 0x164603f85908f3b) (w 0x17420a5c07f0295 0x1fc0ee45d180fe 0x1c1603f870483bb 0x1e823cfc07f1075))) (q (q (w 0x1fc1a247a180fe 0xfe03f803e868b 0xf1229ec07f0a79 0x1fc31743c580fe) (w 0x18ee03f863a8c5f 0x21a3d6c07f1725 0x1fc242408780fe 0xa6603f8298890b)) (q (w 0x2792120c07f0481 0x1fc1e447b580fe 0x1fe03f847c8793 0x1dfa23ec2d115f5) (w 0x2ca440f47bd86d6 0x1f3647b8b570386 0x24221f8c52107e1 0xb1c23b47d98a5e))))) (q (q (q (q (w 0x11de29085c8858f 0x1b224ec1990939 0x96c36f406d8e32 0x17262ee85d884b7) (w 0xcfe1c2833f0519 0x176648e89c11141 0x2aea192c2e10649 0x70c47d45dd897e)) (q (w 0x177440047199046 0x23ea2eec719037a 0xe9c41181c30aaa 0x232c2ee81bd1002) (w 0x255423d84a68fd3 0x149c28a83df07a6 0x23ec2a2863d0a0e 0xe9c3f487e30382))) (q (q (w 0xaec2ee81bd1002 0x1dca0dec8231196 0xfbc5f285a704ca 0xaac046828c8383) (w 0x4d609a8d0c8a2b 0x26ba2eec1490329 0x200231ec04f0152 0x364c0dd858b1b72)) (q (w 0x1c4c1c38dbd0b0a 0x1fa60b987970f02 0xa941568dc7009d 0x28c5f047e98fd2) (w 0x143ca8c9a8fdf 0x201e28d88488fef 0x11e23fbc7f71afd 0x17c4004447996c6)))) (q (q (q (w 0x8444f6895b0b72 0x26cc49e88508b73 0xb3c3298c710012 0xa6c051802f0b72) (w 0x17c61088d7f04a2 0x11e42828b8b0fc9 0xcc433e865910a2 0x16e416785f10cae)) (q (w 0x35fc12886530536 0x1c01780a30fee 0x89429f44798422 0x236217bc2a105ee) (w 0x196432b85b98fd2 0xccc185830f15b2 0x2a1417b82cf1a5e 0x8441508007000a))) (q (q (w 0x140c56c85b88617 0x19643298869060a 0x2c18586570662 0x2a1417b82cf1a5e) (w 0xa840038971000a 0x2af2185c21108f2 0xe8c1de8039007a 0xbdc167830f8bda)) (q (w 0xa840038005150a 0x25c432c87950cae 0x201c185821108f2 0x2a1417b81e90662) (w 0x11e44b88007000a 0x2ec59f45b98422 0x1e54329830f13ba 0x195c2dc83330cb2))))))) (q (q (q (q (q (q (w 0xa8415282cf0616 0x25c40028a8505ee 0xb3e003821108f2 0x2cdc1f183d50071) (w 0x19f4302830b8a92 0x194c32c82a10cae 0x15ac1088479059e 0x1da2187c2cf0016)) (q (w 0x150427285af0b9a 0xe4303804c87ab 0x2c1ea8453077a 0x195c3f781e90546) (w 0x2a1417b830f0cb2 0x11e44b88007000a 0x13616786530422 0xebc19883070081))) (q (q (w 0xc2c108800b0666 0x1bd402684990a3e 0xb3c3298659061e 0x2a14005800705ee) (w 0x84423c800512e2 0x84423c82748083 0x54c2b787f2809b 0x20041b28b1b0292)) (q (w 0x1c4c2c281bb0fda 0xa8c118804d02e6 0x46409182a1054a 0x84423c89710082) (w 0x14fc1bc86ec809b 0x2ec6cc8785159e 0x145428b3f0b36 0xa940918119009a)))) (q (q (q (w 0x11e44b880410542 0xc02020c6530422 0xd8431f80ef05ae 0x1b4c34786cb0d8a) (w 0x316c3a6404d840a 0x36c3fe89a302b6 0x1a2c40f80cd01fe 0x228c1b086930f3a)) (q (w 0x1ff205dc84f120a 0x70c0dd88f70992 0x33640f88c30a6e 0x1a4a077c18107d5) (w 0x70c40f40ff8d16 0x60605189bc8233 0x35da0e1c1c31015 0x2d7c0638d8700ea))) (q (q (w 0x90c29789830302 0x606297898302fe 0x1572102c3531391 0x18cc3d542758292) (w 0x9765b0825c8547 0x26a2167c65501b5 0xa6446342d78caa 0x20c5f1866a8533)) (q (w 0x8c4415804f0daa 0xe5412e82d70e62 0x272a12ec1db03ae 0x338c12e42f780c6) (w 0xc0615d89a884bb 0x1bb2085c62f0215 0x232c28d8d9914ee 0x1e141b288b103e6))))) (q (q (q (q (w 0x1a3c34c86b30216 0x2c6c171887b06be 0x54c4b7855d12ae 0x94412489cd1af2) (w 0x1ee43ba810f117e 0xe7c38881cb0462 0xb5c398825d03ae 0x1f3c1808199138e)) (q (w 0x25c04881d70116 0x19a4415410b8106 0x22fc12889cd19c6 0xc043dc8775021e) (w 0x1cc4118810b101e 0x9744e3808305ae 0x1574180410b83ae 0x24a40a4815d139e))) (q (q (w 0xb8e67182311056 0xdb2183c1f50645 0x162c1358db90b22 0x36f419181fb0d52) (w 0x1d340f982f915f6 0x2f8415282bd0582 0x72c41583070542 0x5cc3cb87810e22)) (q (w 0x9ae39887b71372 0x9bc3ad8ded02f1 0x974124824704e2 0x146c0304249938e) (w 0x2c6c1b2835f1196 0x43c3ad4061939a 0x3d4030865313d6 0x1e14371824903e6)))) (q (q (q (w 0x1ee43a4877504d6 0x1cc4118817f0f76 0x75c12e89c705ae 0x2440cf819d0f9e) (w 0xb8c396808b012e 0x18604181d70216 0xce426589bf13d1 0x812085c1d700c2)) (q (w 0x27a44f381490a22 0x273411881d700c2 0x293c0eb40618216 0x67628889e68217) (w 0x69a0cfc149034d 0x1a8c4f481491aee 0x272c39680610f76 0x42e0eb810b03de))) (q (q (w 0x1d6c1f7886b1351 0x271c12e81d713d6 0x35dc29541ef8216 0x88410a41f38e5a) (w 0x26a415086590192 0x17f43e78c8b054a 0x116c2de843d1416 0x76c4cd897b0e9a)) (q (w 0x14bc1d08395073e 0x13dc5aa844a840b 0x22fc0f982051392 0x1e043ba8301021e) (w 0x1eec0b987b90d46 0x76c11881ef139a 0x18416b8731072a 0x75c12e810b138e)))))) (q (q (q (q (q (w 0x1c7c0e289c083e7 0x264c0d887cf1352 0x2c6c0a48153101e 0x8160b9871306ca) (w 0x1f3c2548459183d 0x14ac0df85450a8e 0x27343dd86a30e5a 0x266c66a8668842b)) (q (w 0x26a445f82bb111a 0x8542f08433132e 0x76c10288cb0a36 0x1ce41d08395073e) (w 0x22c40f789cd0f76 0x18408589c703e6 0x8c40eb82d704ba 0x42e613888a80c3))) (q (q (w 0x23120f7c5750c35 0x37a0f9c3790836 0x10243b740df89e2 0x1eec39c8435085a) (w 0xb9417d8382840b 0x25c1da8430842b 0xf1c34583c88493 0x134c215842d0046)) (q (w 0x2a3a12ec38d029a 0x12ac39e426b8d1e 0x1a8c1c6879d0872 0x864375426f8f76) (w 0x2cfc18f836106c6 0xf418642718706 0xb140c042d78236 0xb8e643890e8303)))) (q (q (q (w 0x272a180c9f30ab1 0xce4564897d152e 0x27a42d1430793aa 0xc3626f82ba8617) (w 0xc3e25c85230621 0xaec188c0fb1149 0xd4e4498a490667 0x6ac0198a25094d)) (q (w 0x31d20d5c281015a 0x37421cfc4c10236 0x9fc23d43af897e 0x1f8c0e488fa84ff) (w 0x1c002827f0356 0x28462d804f024a 0x183c0d882bb0056 0xc0403341ab824a))) (q (q (w 0x20c3ea82ab0cb2 0x19543d24301809e 0x19c04189f3077b 0xef40a384a0878f) (w 0x4dc12b855b0576 0x13c00283c7124a 0xc0432c806708e2 0xebc3078b290356)) (q (w 0x6c401580a118b6 0x6ae09281b5024a 0x129c2a2870d0361 0x107c49c4257824a) (w 0x2c1d584bd082a 0x8c420985468603 0xc041e08925051a 0xeac04186890dd2))))) (q (q (q (q (w 0x363a180c5b70016 0x2a402780830cb2 0x147c1e08925073a 0x1ba425e81250016) (w 0x2a402783010d12 0x2842db803304ae 0x1f6a1cec6550356 0x19c3e987dd028e)) (q (w 0xc041ce8659038a 0x16dc027833d04ae 0x6ac05080a90066 0xaec09281b50caa) (w 0xeac26b859a8067 0x241dd8a508153 0x2c03e807b06fa 0x89432c83368013))) (q (q (w 0xf416b81450196 0x15244c141478236 0x193a0a3c033028e 0xcc0a381ab8a92) (w 0x6ae01981aa828f 0x152c2938187073d 0x3dc00441878016 0xf416b8145027e)) (q (w 0x6ac08d81871306 0x23ca004c033028e 0x70c44c41479b5e 0x51c4f98066830f) (w 0xa9402786550cb2 0x31406580830146 0xe9c4c1803d00fa 0x24019800b097e)))) (q (q (q (w 0x2400580a88357 0x2601981ab0c9e 0x260c25f85270a89 0xf7c019800b0b36) (w 0xbf432740a98012 0xcc00580a9007a 0xcc00586da807b 0x149c1638bfc8153)) (q (w 0x1c07b85450a0e 0x12fc08d813f0016 0x13a054c03d0152 0xcdc1128bd5142e) (w 0x51416b84330cb2 0x4fc07b82430caa 0x260c327803d0236 0x2400580330152))) (q (q (w 0x46e32a8146807b 0x90c06684a9162a 0x2c09fc9830976 0x2a4327803d0012) (w 0xd7c15840098066 0x32bc0b384030326 0x2f5a019c98300ea 0x32b40f8403d88e6)) (q (w 0x229201ec009007a 0xd9416f8b330336 0x46a054c187102a 0x20c15281ab93e6) (w 0x60406280cb009e 0x7c403a817f0486 0x260c32780450012 0x20c2ab80728303))))))))) (q (q (q (q (q (q (q (q (w 0x260c03a82ad0356 0xd0c1af80ee80e7 0x13c32882311482 0x1a940c0811900e6) (w 0x61c16f80a90d12 0x11400481f100ea 0x142c09589830c9e 0xf415d817f07ce)) (q (w 0x1ce00481f102ce 0x3c41f383a71969 0x1cc00a80a98222 0x260c327803d0a1e) (w 0x58c6c581bc807b 0x1ce327811108e6 0x7c40b38c2b0e31 0xf6004803d00e6))) (q (q (w 0x30c11284a50289 0xe9c1be800f008a 0x36ac07a80f7138a 0x1940b3806b07f2) (w 0x1c640f8851100ea 0x260c327800900e6 0x332032c03d072a 0x10cc12182a512ce)) (q (w 0xdf402280c50186 0x1ac1fc8a6f0806 0x260c327807507fa 0x143c0544073872a) (w 0x64418288548153 0x3c423989310152 0x193c004807303e2 0x1ce33383951306)))) (q (q (q (w 0x1cc0b3816303e1 0xf6004803d00ca 0xcf4032c4bf04e5 0x1ce004872d0376) (w 0x4436d80650079 0x166a032c03d00e6 0x141c17e8545097e 0xf601e8065002a)) (q (w 0x139c1ca84970a89 0x6c408b81270a0e 0x19e4301406582be 0x1ce4d18507159e) (w 0x1ca054c1170c1d 0x1941cb846d02be 0x71c38f860e80cb 0x19450780091396))) (q (q (w 0x31542db4073807a 0xf403280730152 0x19608b87d8807b 0x19545f58c170bc5) (w 0x76c01e86890dd2 0x34bc027800900c2 0x2bbc32c8067190e 0x87a032c2e300ca)) (q (w 0x45c6378009190e 0x1f2a032c0650b6e 0x1ea415d4073838a 0x13c40e287e306ca) (w 0x1dc187407380e6 0x6b454884bf02b6 0x1464643854b097e 0xefa03bc56d0012))))) (q (q (q (q (w 0x232c44682bb06ca 0x1dc0088893115e 0x1de0048c870bc2 0x1c7c054c4bf1491) (w 0x443e781c5067a 0x268c05e89a08187 0x71419e871f097e 0x30c004801703c2)) (q (w 0xf0466e40bd990e 0xc3c6cc80731346 0x348c4d1805f067a 0x30c03b80bd02b6) (w 0x151a02fc065007a 0x2722039c0150a46 0xaec0398ae30bc2 0x1ce00485490952))) (q (q (w 0x155432c835300cd 0x5458a80ae80ef 0x12a425c83ab1692 0x1164227845500ee) (w 0x17c032800900e6 0xbf202fc05f1b92 0xd1c0de40658022 0xd7c452836501f6)) (q (w 0x1de44982fc80e7 0x10cc1bf8c0100e5 0x203c17e407380ee 0x1cc51c88a50336) (w 0x17c03b81730f02 0x1de025874c80e7 0x116432c806700e6 0x19603282bb0012)))) (q (q (q (w 0x4444aa814119d5 0x5a039c4bf0012 0x117a05ec72d037e 0x129a077c4bf1576) (w 0xf4c1ef82bb04fe 0x1f2c19984bf01de 0x442b5803d037e 0x166c0048073017a)) (q (w 0x208a077c05f00ca 0x13c428d83c30f3e 0x202c55d854508be 0x12fc07788171006) (w 0x2f4008856b0a6e 0x1942cd800900e6 0x11ea032c12b00be 0xea420c841d0cca))) (q (q (w 0x2554074864881df 0xf4c0048824822f 0x3bc074847a8233 0x19409f864e81df) (w 0x27c5f0412b80be 0xc7c0fa81ff009e 0x1a243818655028e 0x196403382bb05be)) (q (w 0xc44253409f9306 0xf415d859908f6 0x7c404f865900ce 0x464387812b0012) (w 0x27e02f8065030e 0xaec23780ef06f9 0x4444aa84a7008a 0xf408c812b013e)))))) (q (q (q (q (q (w 0x19438789830c9e 0x1b8c36d406580be 0x3be02f864f013f 0x4660778065165d) (w 0x46431982cb028d 0x37ec3b4412b80be 0x18cc1b28670827f 0x4ac09f80cc8283)) (q (w 0x5042de867d00ca 0xf40b987a70e32 0x33608c805f030e 0x118c16c877f0cc1) (w 0x17142e3857d0c36 0x1dc420181d30a9e 0x3343198b0b0f1a 0x1e5c38c87a70282))) (q (q (w 0xf4270814702e6 0x33602f8119030e 0x18dc31a869b0e55 0x19c16f8b7f0c36) (w 0x170c59183b30cb2 0x162c495854f0b82 0x4ae2b287b70ec6 0x36141c98117094d)) (q (w 0x16d41fd83a303e2 0x260c00485b31556 0x4ac2d341178e1e 0x1d0a095c54f07de) (w 0x198424384b70d96 0x23bc21b843b162a 0x45c2de8b050bf2 0x4b42c5812b0806)))) (q (q (q (w 0x1e5c3c084e10cfa 0x2c2c3c6877102e6 0x4640c380cd028e 0x287c01e805f01de) (w 0x1da208bc11900be 0x169c2de86cf074a 0x3e4201854f07de 0x138433e80370df6)) (q (w 0x3e60a38b0b0ee2 0x21b420283eb018d 0x13c52a842106f2 0x43c2d3823b0b7a) (w 0x61c201854f07de 0x31e4c1807d09c2 0x106c06385db0d9d 0x45c25d84c1074e))) (q (q (w 0x2c2c3b880cd01f2 0xf408c870f028e 0xf6077806500be 0xfac04189f3009d) (w 0x4c406580c5054a 0xaea02fc07501ea 0x13a01ec655007a 0xb14027406590ca)) (q (w 0x32c1128144818f 0xdbc0c640cb8086 0x5944c640cd81ea 0x1ec1b9861703e2) (w 0x260c327803d0012 0x3be1ac803c80f7 0x1c6207ac2c908a1 0x3e601e837705b6))))) (q (q (q (q (w 0x100c35785bd05b9 0x1f3415d86330562 0x3c327804301ea 0x3d601e898300f6) (w 0x1c6208bc11d1519 0x252c35b40f581ea 0x32c02f81468233 0xdf403383d30772)) (q (w 0x1c6408b811901ee 0xd7c1bb80f901ea 0xaec03d800f01de 0x193c0b280cd1306) (w 0x24b202fc70f007a 0x1ea4270865509ee 0x1f3415d86330066 0x11c0b98797007a))) (q (q (w 0x3dc0c4837d00be 0x1c6407c80f50232 0x260c077835f06ee 0x33400782bb0e1e) (w 0x1ec01e864f02ca 0x2f7c0ff811a8067 0x193c1ed811700ce 0x259c38c40479306)) (q (w 0xdf420c819306ee 0x154c3e680f7008e 0xa9416482250866 0x29040278403018a) (w 0x8c4127825500d2 0x33400780430066 0x260c327803d02ca 0x14ca007c07b0e1e)))) (q (q (q (w 0x4c0218335044a 0x44407880cd031e 0x2400781f102c2 0x1c3c4c1864f007a) (w 0xbac079400f80f6 0x32d4021837d0026 0x4f40b0811101e2 0x1d403e81f1074e)) (q (w 0x260c387807b001e 0x3e01e80090c9e 0xce25f80bf0a91 0x1a7c68080610285) (w 0x2403e8033027a 0xf41b7800f097e 0x19c23e83548067 0x794524865901f6))) (q (q (w 0xdbc019861700c2 0x3c25f803d0012 0xbd45b284de8067 0xdd4249404780c2) (w 0xcdc02380150222 0x196415d85450a92 0x3c25f803d0012 0x2acc249405f8066)) (q (w 0x152402380150222 0xf400482bb0a8a 0x17c08b80430066 0x1522019c00f097e) (w 0x12fc01980bd00e6 0x3c04f800f0012 0x8c4326804e8067 0x1a2426f86fd0dd2))))))) (q (q (q (q (q (q (w 0x5942b582fd0cb2 0x3c01e86e10576 0x3e019800d0022 0x36f457d835f1995) (w 0x6c4093806701f6 0x2494034800f007a 0x13c0b78a970366 0xce01e800f0092)) (q (w 0x78c0e289a113b5 0x5c05681e503c2 0x3c56480490186 0x2ba00bc009007a) (w 0x12402782ad13e6 0x2f8c041888d0e9a 0x3c01e80091592 0x2b8c09040098066))) (q (q (w 0x146c15d84a91896 0x5c22c85fb0a92 0x26004803d001e 0x6c403481270619) (w 0x2b24004816f0366 0xb8a004c03d001e 0x2ca421185b7038e 0x2601e800f0012)) (q (w 0x13c007c715138d 0x2b240e587110092 0xce1858aca802f 0x2ca420380fb002d) (w 0x57401986591056 0x312c0928ac900c2 0x1c7a00bc3071b92 0x6d434680fb001e)))) (q (q (q (w 0x3e64381cb0e22 0x1d6c51d89c11391 0x1c4c156823b0e9a 0x240b989f30daa) (w 0xce398806103b6 0x27340198083001d 0x20ac0278655190e 0x19644ea8c871b92)) (q (w 0x1c0c4938322801f 0x6d43448b3501f6 0x3c56980a5080e 0xb8c6e4882b00c2) (w 0x5c32c89d5190e 0x6c40868764801f 0x56c0ac875a802f 0x14b42508d09002e))) (q (q (w 0x195446b40178806 0x10f42b98af88067 0x9ba01ec4b10956 0x5cc3a7896f1982) (w 0xce01989108087 0x294a023c0970eb9 0x2472024c95f15da 0x13c431886330d02)) (q (w 0x30842ba855080bf 0x1d7c27a836d0e96 0x77c34d87270e52 0x186c2ba803280e7) (w 0x1ed403982d5063e 0x212c02f86610436 0x1e340b987971202 0x12c434487031616))))) (q (q (q (q (w 0x17e133835f0956 0x16242fb860d1231 0x1ce21982a50cc2 0xc7c30a857b0065) (w 0x1edc3b186890e06 0x10d424240338cba 0x1cc32e80330432 0xe1c13d805f0ede)) (q (w 0x1e5c38989011096 0x8c4b1403382e6 0x16c13e40218042 0xafc027405f80b2) (w 0x1d6123804e80e7 0x2b9203dcac3009d 0x2d4c027407d81be 0x2b6363804e813f))) (q (q (w 0xe3a057c94711bd 0x1842dd40bd82c2 0x207a05fc015072a 0xafc09d40c39736) (w 0x32e5cd8912818b 0xa42066c44712bd 0x32fa06fc1cf039a 0x24d2077c64506f2)) (q (w 0x2fc40bd40f1854a 0x3d611c882281e7 0x3de3b7842509b5 0x226c43b8b0904dd) (w 0x3e63dd87551982 0x1ddc2b081b91201 0x22644e088fa8223 0x46600481a2822f)))) (q (q (q (w 0x1a2a07cc0f91131 0x222439e83ef14fa 0x1eec351838d1106 0x10c3ce81108237) (w 0x3dc2798b090236 0xe340e987551982 0x1a8c0d3809715fe 0xbf406d40438f76)) (q (w 0xedc2af40f78f96 0x4462ea851712f6 0x229a08dc2bb01b5 0x1e74349411d95c6) (w 0x49e15c89848243 0x4ae21a84fd0a75 0xdf4173848f0891 0x4b628684571332))) (q (q (w 0xd8c1b082b701e5 0xb7c54a8383167e 0x82402c82908263 0x24404b83448277) (w 0x2cfc51382b3056e 0x4fe2ea86ce827b 0x2264451843d0edd 0x158c2b28b048283)) (q (w 0x13ec13487908287 0x1cac255853c828b 0x6a20acc12b1612 0xa2c427415b820e) (w 0x11c57f4163839a 0x52c5df4047944e 0x59e0d3833f01be 0xfc424a8ae71755)))))) (q (q (q (q (q (w 0x237a0bdc5050a42 0x1a2c3bb417f8dca 0x18c0dc8a7d0032 0x27dc66083ef071a) (w 0x20b444c88a110ee 0x1a8c0b9874f112e 0x25c3d041818f76 0x1af45f28a7d0b4e)) (q (w 0x22044d880428313 0x1dc40c08d7f10fe 0xec3dd8b0b0e92 0x17bc33382cf0cfa) (w 0x21dc32c88948303 0x362c0a48b1a831b 0x2aa4341848f06be 0x8c40c68511027e))) (q (q (w 0xb3c33e85d51476 0x14031413f8302 0x6540a484eb0802 0x16c41af80f0831f) (w 0xe9424781f30d02 0x29ac4bb86590db2 0x8040b341918a22 0x23cc6be826314f2)) (q (w 0x13c0c788f511de 0x144453584610322 0x5cc3898199033a 0x1a2437487bb0d46) (w 0x604286813f031a 0xbc43404167859e 0x29ac23086190c62 0x59c44089f90a22)))) (q (q (q (w 0x143409f87b70f1e 0xa2209fc2cf0302 0x97c36441679bde 0xe0c0878b7f15f6) (w 0x227c4fb80f9167e 0x225c44d882d1142 0x1d8c0b987130632 0xb3c58587710f6e)) (q (w 0x1d240a9804281f3 0x81427f40438f76 0x2c2431a808b11aa 0x238447286a104e2) (w 0x1c4c18c80431072 0x1e3c4dc81730e9e 0x1ba0c0c2df0f6e 0x60447288e70136))) (q (q (w 0x9c2021c3190086 0x20f447784cd1672 0x3e416f8043015e 0x1eec35181730e26) (w 0x2c2c3b887b71372 0x186a021c2cf0332 0x99c1b6863705f6 0x27dc59f838316fe)) (q (w 0x199c44d882d113e 0x1e3c3b181730e26 0x164c30e406f8f6e 0x5cc3898a6b08c2) (w 0xb7c28887b70f1e 0x59c021850d00de 0x17bc33382cf027e 0x2cb4208818880df))))) (q (q (q (q (w 0xa74027413f8b4e 0x1af4593855d0106 0x1a2435282df02a6 0x6060a4829682a7) (w 0x13cc59f82690ba1 0x22640a08b051612 0x5cc3c0874f1146 0x228c44f88970b16)) (q (w 0x167c0378667059e 0x6bc01e888a8313 0x36c32c88871106 0x1e043a7806f0cce) (w 0x1a4a01ec2cf02e6 0x636276814b0286 0x6340d38ce70ab9 0x7d40e680250432))) (q (q (w 0xa9409c836106c6 0x13c59f8383063e 0xf418c82df0676 0x5cc3c0871300de) (w 0x1edc4dc87bb0d46 0x161c3c4403d859e 0x157459f863704be 0x36c32c8881125a)) (q (w 0x2bc47784cd071a 0x1bc0cc803d11be 0x1a8c0b987970e26 0xb3c3db89b90f76) (w 0x6260c4859f007b 0x1e0425584b10ae5 0x5cc0a08b9b031b 0x199c451843d1136)))) (q (q (q (w 0xb3c44f806f0b3e 0x2ce40a780ba831f 0x9c41b1810703f6 0x13c1c181391842) (w 0x196419d888b0216 0x213c482891301b6 0x1eec35181730e26 0x42e16787b71372)) (q (w 0xadc0838361040d 0x4f41c1831f0566 0x211c44382df167e 0x26e40b9871311fa) (w 0x12ac2b9413d8f6e 0x10f45cd8af91612 0x35fc09e814f8286 0x167c333810b152a))) (q (q (w 0x5cc3c0874f00de 0x17e2085c2cf031e 0x1a145bb85bd007e 0x18c431b863506be) (w 0x24b459f83830a22 0x23cc2c588ef107a 0x1c4c03788f70312 0x42c0b987970f02)) (q (w 0x3e443b410b859e 0x222a07cc10b0cce 0x42c03786670086 0x1343ce80468087) (w 0x1ccc1da873d0e56 0xacc15b823f0af2 0x12ac2c5854f039a 0x2be409e88eb167e)))))))) (q (q (q (q (q (q (w 0xf402181431736 0x35fc19d8b0901f2 0x1d8c0b987810e9e 0x1bc58587710f6e) (w 0x118c39e403d859e 0xecc3998a7d0d16 0x5fc6b5823f100a 0x23d446f87bb0e92)) (q (w 0x23ac01488ef107a 0x226447988f71646 0xf433180af11ea 0x2c2c3b887b70ec6) (w 0xf6167806f0216 0x2c2439984ab09fd 0x22844fb8141122a 0x10e0b9874f1136))) (q (q (w 0x8fc08383630175 0x153c09c827b16fe 0x1d8c48989191116 0x13c58587710f6e) (w 0x132023c2cf0676 0x1ccc15982b70052 0x2be43378b23047e 0x27e44758b09087a)) (q (w 0x5cc3a788891106 0x1d8c2c5892b0ee2 0x153c2c040298f6e 0x36c07d84a90066) (w 0xa416f83211736 0x10c023813d0b16 0x26e43338d7f0676 0x1dc43db878f0ec6)))) (q (q (q (w 0xb3c037810b1616 0x221a014c03d0996 0x244c47e88470262 0x1edc4dc81730e26) (w 0x16b4152829c8087 0x109c214804f0bfe 0x20c0b98781152a 0x23ac49981a703ea)) (q (w 0x23cc47b81811646 0xa433188f51132 0x1d8c3c78771007a 0x1eec3db8b0b0d46) (w 0xa6167806f0216 0x227c319837b02b1 0x1d3c44d882d114e 0xb3c01481730f2e))) (q (q (w 0x11e32c88dc807b 0x14a433981450ce1 0x11c319812b06ca 0x1d3c2f7859f1612) (w 0x2ce2026c1730f4e 0x7fc37586930296 0xd841b182030432 0x215c16f8383063e)) (q (w 0x270448b888f121a 0x17bc01e804d167e 0x1eec35181730e26 0xb3c01487b71372) (w 0xa40b98713022e 0x1362c582a2807b 0x1be45188a7113e 0x5cc3a78781029d))))) (q (q (q (q (w 0x2be2cf89171242 0x2bc07cc3651ba5 0xf401482cf00de 0x23dc02688fa80df) (w 0xb3c01e806f11e6 0x1bdc0ac403d8052 0x1dfc207876e809b 0x19841b587b50956)) (q (w 0xb941c18b7f023a 0x163430d80d9009a 0x1d8c3c78771177a 0x2c2c38e87550f2e) (w 0x1eec54581730f6e 0x227c4fb86890c66 0x226c41688a1114e 0x54c3a08468809b))) (q (q (w 0x7d408284830d36 0x187c30d836106c6 0x30845bf82a515f6 0x223c59f82df0706) (w 0x1c0c3b1878f008e 0x1a242a787b70e3a 0x245c4868857123a 0xb3c014803d009a)) (q (w 0xa401e804d01f2 0x12a4253403d859e 0x2e6c1a480fb08c2 0x223c16f8afb0c3e) (w 0x348459183b1008e 0x245c48e89210a9e 0x1e3c3b181730f2e 0x8e447d404d8f6e)))) (q (q (q (w 0xa401e806f9132 0x8dc13485a88053 0x2be0888028807b 0x18ec34b8085034d) (w 0x1bac043810101fa 0x1552042c1df0d26 0x294c043c7e30952 0x3e6465858f056a)) (q (w 0x1c2407ece030fc5 0x2cfc15280f9010a 0xd841b1856b1002 0x215c48688a70bde) (w 0x1a8c0b987131196 0x3592080c27b0f76 0x40448b410b88ca 0xa416780af0203))) (q (q (w 0x446449856a815f 0x163c4638d150b4d 0x7d42628d0d0b7a 0xa04450889b0dbe) (w 0x2bea08bc5b105f2 0x2dfc232836d05f6 0x1d8c63b811710ee 0x227c416889b0f6e)) (q (w 0x2cfc13382a513ee 0x11dc53541118222 0x3da08bc50d0a0a 0x224c088804f0e12) (w 0x1dc4057802904f6 0x20207bc2cf1616 0xe84290817908b2 0x15ac28d85e10022)))))) (q (q (q (q (w 0x16746ec87da8223 0x188c04283a5056a 0x23f442388bb0ff2 0x21614082a50bde) (w 0x146c31183a51189 0xfbc09f412b8bbe 0x148445f89c70a9e 0x2140958011002a)) (q (w 0x1b7c0f484c50bbe 0x146c07685b104b6 0x5cc38985ef0216 0x26e43dd87490d46) (w 0x31dc59f82a50f6e 0x2160cc8c770222 0x1f5c2a7823b05a5 0x17ec3ee87db0f86))) (q (q (w 0x13c15582a90a36 0xd841b18b3f010a 0x2bc2f7802906be 0x3dc1678b0b0ee2) (w 0xa4167810104f6 0x2be1e68028810b 0x232c3df84e9010d 0x2bc16780291242)) (q (w 0x34b42464085810a 0x1f2c21985bd0116 0x1dfc2aa860d0c12 0xa9425484af0b12) (w 0x2cfc571866106d6 0x1e5c01487ed04f6 0x2ef431987bb0e72 0x224c04281730e26)))) (q (q (q (w 0x15ac167889f105a 0x1c4c4e080291126 0x228a014c08502e6 0x8e4319889f0596) (w 0xa604282cf0052 0x2f1425587290ef5 0x1dbc572840f0796 0x21e2798722810b)) (q (w 0xc7a057c2a1009d 0xa408d40f783f6 0x1a6c3c986408053 0x1fe41fb87da8203) (w 0x1a643a0410b91e6 0x12a458a411188d6 0x28e051804e8237 0x29f426e84f90221))) (q (w 0x1d2404883ef176a 0x1eec35181a7003e 0x1a54190401f95fe 0x3dc34941118dfe) (w 0x444083879d03ba 0x7bc151029a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,1761313),(7,123159732019345),(9,98967590600851),(11,128657893703713),(13,24846642993039092099235815724867576661325478240270),(14,1753270),(15,309519468155217163690040352794),(16,517972787932028935),(20,12482510879),(22,4381532852081048213366829793575056),(25,70726403676027652705542176),(27,9335137991967364071457),(29,1139543212648317146),(30,13355924648405873598509),(31,1837530777085706321),(32,1058469619772547207),(33,72544035498870017821728800),(35,16912932988),(36,1085464273729814560),(37,131956496031856),(38,5111761502069724437605954240340000),(39,1425454),(40,1558330689396105290),(41,8671005642625087955083),(47,58830448975883),(48,94018043199622),(49,126456119214177),(50,1085460978416574510),(51,12214255649),(54,66195625441946408410243206),(55,1135030263882711072),(56,5132029044302060292531397067882630),(57,132503030833198),(58,102815948431406),(59,1080987614889164912),(60,1753202),(61,842268248410013742),(62,139094731194400),(63,16617317561419300461217300369379508230),(66,492749472607353340171003205864823172988960),(67,119989577382466984753070152),(68,117657408233504),(74,14942074387581001416719),(79,11806790008317568991264),(81,79724190687278),(84,1013428126745829526),(86,1058448727105191982),(87,96768164479022),(89,9335065931621728469106),(90,896339319089546933522122850346),(91,9335137998562622144688),(92,59380809293866),(93,326701980344701921864874975172573725278214),(94,12550840467),(95,1058470170333364358),(96,96768432128015),(97,8855148777453929103390),(98,8892366574258851537069),(99,132503030603822),(101,8855473039376483287072),(102,508960090112991264),(109,1753274),(111,166029410197518),(112,123707272880182),(115,103366643761299),(118,15100985398),(119,1139543212647948402),(120,11878760480),(121,51509653890049695051188111275354030114),(122,1134993971475644446),(123,28317865505975512652939739713689745756922346463259),(124,9298172391242405912617),(126,76171218979781746608799760),(127,247603725516224686323537100806),(128,7626493054560994085885157524701218),(133,76473044466653610939449360),(135,13355960682153648021546),(139,76473450475234845865468019),(140,33),(141,14563549287),(142,1135009368396988474),(143,7158160953350030549130),(144,2028377149487147582856308617043978),(147,226506978885649),(150,626470506329990310133056618611),(151,1085491220087062704),(153,1139534413803511961),(154,517972787999858726),(155,139104395567159),(157,50184320121860138040179832348880232454),(161,202317723639905),(163,1035951070201561121),(167,911230258961467465012020518944),(170,72846082621489861283414185),(171,896334481614917131935196561450),(172,15054128499942016950304),(173,10551785325735635435527),(177,1360219032015683619),(179,139104396075040),(182,128657558593683),(185,413),(187,8080637777418975797363),(189,1139539363686473843),(193,131955757015072),(194,1139544861982556253),(195,1008908581716049953),(197,8154397733217776050312),(198,68457757081520509474874055343389483088),(202,25840670990362),(203,8264929562377642434593),(207,1288114707726852110),(210,1288047087694594070),(211,1288047087694594062),(215,1080987068085764150),(220,901329760961728956335557140556),(224,7342497225312351914061631659786246),(233,199027308847139),(234,98967590600871),(235,873792345753075846),(236,873796743799586950),(239,14905419600110310195234),(240,873791246241448070),(243,71031550085839609885048966),(245,123709756686523),(247,111829918476949987696984103),(252,255045873156951779398740230154),(258,53331481591822),(260,10847144912192706764806),(263,563003285842821152),(265,100617059360865),(266,96725355237781912846336018),(275,1139543212648169641),(276,1441281085924556832),(277,15089999657226100555808),(278,12282019937),(281,563012079787966481),(284,8389091360),(287,1630361895557357579),(288,1193230081073897613502191509241534831472558090),(289,1085484072456175761),(290,10994736881380184383498),(292,1504258905356886023),(293,1080990366688133217),(297,96217938968715),(300,1053937981860438154),(302,3724613747799689189566023328769605180508594203),(309,16321753051493542756696070),(310,8855491060922825105507),(314,698121168120897578),(315,14353071147702035234888),(316,4612203994514123972650),(317,491552),(318,58830449360938),(324,1441290985154633760),(332,20605366676720917908702815054700265506),(335,1396203305189171238),(343,100067303481398),(344,563013182924087356),(349,1761394),(358,118210050646062),(359,1892538),(370,11289668611578937106450),(374,102816485367922),(377,102816350888050),(378,819754100241612915),(379,8486511180838037700742),(382,123709488119953),(385,1139534415481421978),(388,139102986346675),(392,83020845899831),(393,14020088509202183315548),(398,824251650810216583),(402,11437499269896189689875),(407,842273747041992855),(413,1080990366620311584),(416,117269752556264099083411545),(435,109412398879118454434881627),(438,307039355139028688265558687778),(448,1139534415615557826),(452,15975668589028874379286),(453,9335156013512968044752),(454,1288079523354763275),(456,8892393609601316421777),(469,1013429227600052418),(470,1085491219483205826),(480,1085491220020125890),(482,284758551601791844287768707086),(484,14315123814493904920648),(486,16980385824),(488,16175079629),(491,76473192009122789901680778),(492,1491058),(494,132506990485680),(496,1450016),(502,139102919286962),(506,851280397144834163),(507,1139534413803233425),(511,119860459298954),(512,128656552321162),(519,1630361895557537869),(523,8855504637149830373548),(534,183623811153934),(535,98968060395688),(536,183623408467982),(545,1548320),(546,1139543211977138370),(549,68726725247035),(550,12323479003411914555406),(555,1139543212648005808),(558,15906463915),(562,1013393482733314071),(564,1522266157712302098),(570,120410684416114),(573,981901281160478835),(582,68727195140188),(584,8265105198912805240864),(589,8892344074404938547394),(590,8301854571868054609943),(598,1892466),(601,842273747042099354),(609,842273747646120104),(611,76473413581726355199197299),(615,71031291804385585078034547),(618,98967590625448),(620,139102919409851),(622,1558295504352788506),(623,6899902032168378056819),(624,1008926173902356513),(625,9335115471219240435867),(639,37480390175752495332687944),(641,1013430325701976209),(644,68312389427989571186147442),(646,1139543211574403187),(650,166029410254865),(651,1139543211977056371),(654,8892317028063934292107),(655,1013431426891710658),(657,1013431426757615810),(658,1666400589322141746),(659,123709890822338),(660,68723436552224),(664,131953677353057),(666,307042983687456028022492430370),(668,120408268595339),(671,810744151738220686),(673,950359589014364275),(680,194620672491619),(686,517946396431958042),(692,986391135013650600),(693,132506252230809),(695,15101288602),(704,61484056442545548688442607980019204146),(705,842266599142613106),(710,13873563895874768879689),(714,13282160193960348811304),(715,1053962721878720659),(717,86871620321313),(720,14631231578),(731,123155504037921),(740,8670987630975357657242),(741,9335137985368885313724),(743,277331515939561726010775109666),(745,1080992568865276009),(747,13873086573691184054388),(748,11807051242935553966112),(750,85215305531423),(754,123709756555451),(755,72544293987523164351414387),(756,1085466478256726191),(757,1135037413930541228),(765,132506252443793),(776,76171219020333935068840108),(777,76473413581746696768422033),(784,1504242962169978911),(785,72846082657523057020125360),(786,68727195058258),(787,15235440754),(788,15235178610),(789,14161436786),(790,124808731189362),(791,15052993577442152284185),(796,13651153627726985224245),(798,9297875165764312334382),(801,139104664330354),(805,203417369329699),(807,123155906756641),(809,1499250),(813,126458199982195),(815,9335043409776911671411),(817,8634112177563386011744),(822,7158178972145177116786),(826,2312442300355490579888528234397719),(829,1103499570611110003),(830,15436898419),(836,432),(837,1751918947952836614),(840,134704738500723),(841,14315123789751604543522),(843,1823976541990764550),(844,1841990940500246534),(845,15089887040847405711394),(846,1080959577744703520),(848,916146359274931756155043266610),(849,3514655),(851,1914056233065988110),(853,1103501769634365555),(856,3186967),(858,9298167939323516395550),(860,131956428898385),(861,70730646661362233630933022),(863,968361341395017863),(864,9335043393282626437235),(865,3547423),(870,3187043),(872,3186983),(874,463901001343385614),(875,3186987),(878,14905446625006609326090),(879,8633913992795529773222),(883,2951812344557387202574),(884,3547439),(885,2271877479334687806636249575604240),(887,87420772081710),(888,3186995),(892,66195846811884692344004763),(894,6899902034917157068915),(896,175924612169745),(897,3547447),(898,27202970916781138311790607),(899,9334894774494520754291),(900,3154378769),(901,123709353853068),(907,11807051246234088898592),(908,1135030262003892257),(909,277330306866150144393750110242),(910,3547457),(912,1751926095852224527),(914,58639839069350577686233202),(915,3318099),(916,1824012830304206920),(917,1837523629186318408),(918,711649014735487006),(919,131952066846832),(921,1630361895557636173),(922,264949393471234821048244518918),(923,50032745693198),(924,3514703),(925,3187027),(927,1135039055345377392),(930,1085496717980688557),(931,1053962721878532243),(932,3514715),(934,1080944184179867760),(936,76473192009125538680750227),(937,14942272545964605792262),(938,3514721),(939,986403780672577675),(940,9298244509318241820880),(944,819741997224288271),(945,3449191),(950,62476251390328352349334164257563279394),(951,53332488618016),(952,3416427),(953,17531121683048928624328710),(954,3481963),(959,31738103172507353634668578),(961,76473450416684750496833712),(963,15705358563),(965,2028471242300489109506482273075206),(967,3449203),(970,1859767),(972,9298240005718076661856),(973,14942425704640249831496),(974,14351814606019314769930),(977,9335115471769533120691),(980,68727195009084),(982,143617366974359995321851920390),(983,1139540460714754163),(984,76473413581726354863652979),(985,60152678570769512973785292020720164960),(986,309515236545922659105659748386),(987,420),(988,424),(989,428),(990,309516747924517576079019769890),(994,5387097863744825712655),(995,4243233054552609906714),(1008,1135039055211135064),(1011,25840670990358),(1015,1085463728604979335),(1016,916151800253308249208303517746),(1018,76473450479738993033724019),(1021,842273747041992818),(1023,70730241085215083955568755),(1040,626468390340871114055342456947),(1043,1103481976277581939),(1047,1053962173934075918),(1049,58830046847058),(1050,1008908581313396769),(1055,106394770266968808303108128),(1058,7896026202252887867535),(1062,8633918497494601515146),(1064,9298240006267967332527),(1065,8080637785666051260531),(1068,1135006073687965820),(1072,139102516641906),(1075,581890458266250536891381235826),(1081,206716575572072),(1082,86871284777103),(1094,968354193495605302),(1123,517973337956999210),(1133,8486484121854327742506),(1141,13208386732862775025702),(1148,7261682063565781206096727329161263),(1151,1035926881885814886),(1170,131951059410991),(1174,13873032533799022264416),(1177,1035951067181686880),(1178,4026925088),(1179,1080947479962943520),(1181,29058531360),(1185,1080966171660525626),(1190,1777780),(1192,10133889074),(1197,1085468127255675049),(1199,53332220182560),(1200,3481959),(1201,517972787932479526),(1209,11142297321521979711530),(1212,1085496718249025709),(1215,29922832695026112912244742),(1217,123155906691105),(1225,96217939001489),(1226,1892534),(1227,1504261105521393678),(1229,1139543212648317130),(1233,118208171557017),(1236,117657543196806),(1241,139103321907373),(1243,132506252411081),(1244,3449143),(1248,175930249535520),(1252,1134987379708313724),(1255,837756952268292154),(1258,118208171483271),(1260,3481903),(1263,463901001343385631),(1269,129205704024239),(1273,463901001410535438),(1274,68723436568618),(1275,8634112156672665083962),(1276,8634112154473641828406),(1283,9298194903193631940710),(1290,7342856270845887814182767992504394),(1292,1612350795918393382),(1293,120960977617043),(1294,8633787858466026315806),(1296,1008885487811026976),(1297,842269899086766219),(1299,17594266599438),(1303,1396179110094872614),(1304,8486322008206566809616),(1305,175925014822929),(1306,7158160953350030573706),(1309,1139543212648317098),(1310,1053921485226065969),(1314,1053941280395296874),(1315,94018915745931),(1318,120410617757855),(1321,852056),(1324,76171219020333934464827560),(1327,102816753819802),(1329,436893147474370577),(1330,1085491219214647472),(1333,1053963273782313164),(1336,247605539200129040543652315146),(1341,1134993975368638494),(1342,409868250168680467),(1344,2213825487468602064910),(1345,1666400589322010674),(1347,21476384800),(1349,63779392733266),(1353,7158178970498392875142),(1354,7583686688),(1355,87421510361227),(1356,13208332681418425950255),(1359,129207784136843),(1363,129207784038539),(1364,1139544862318485724),(1368,1085463728806281351),(1371,716157013214765191),(1385,968370137823649937),(1388,1139544861244612796),(1390,1053962723422060682),(1393,8389550168),(1394,53332488683552),(1397,13356005721448725102666),(1403,1080962878159519856),(1404,1585329197751697440),(1405,3691397142),(1406,594245071879327059109264850984),(1407,17594266632214),(1412,193520556646432),(1413,416),(1415,9298212975316300472413),(1418,7584145496),(1424,130307229155533),(1436,1288047087694594065),(1438,986403780672307293),(1439,393248),(1440,108203104088588605979025455),(1441,124807120380038),(1442,7158178969948368552070),(1448,8670956114573656211590),(1452,7158129430352400441490),(1460,981883686357368922),(1463,1711436585595797564),(1471,1612345298024587305),(1478,13355960682703672369243),(1479,21476286496),(1485,62128917250080),(1486,1134990677303369817),(1487,837753100084912186),(1488,100615985512595),(1495,648596970684858415),(1496,1058448728716075162),(1498,1558304301117038618),(1502,175930249486368),(1503,14315123789751940145186),(1506,13429788193594314203180),(1508,14905419600110645796898),(1510,102816485294234),(1512,1666400589322141778),(1513,120409141239978),(1514,792729753027223687),(1516,1085463728873414798),(1517,1058449279075868826),(1519,26391433527334),(1521,12550660238),(1533,13651113095330338922551),(1539,873796744135131270),(1545,1135039063399309484),(1548,1504255606821888014),(1550,63779392602162),(1552,1396179110363324454),(1553,1058470170803527819),(1558,139102919409823),(1559,1080950778497736734),(1560,96768432914478),(1561,963870386017198219),(1566,93469629595694),(1568,129207784546474),(1573,12550660246),(1576,1504264404458881038),(1580,96217938968711),(1581,96217938993287),(1583,7158183480145401471146),(1586,810742502202261534),(1588,9298244509318241452204),(1589,100615985512601),(1590,986399381686542483),(1595,1139543212312354989),(1603,14429708435),(1604,103366643605651),(1606,8634062633022300250250),(1610,9335151511563211866284),(1613,8670987648018593210506),(1614,247606446115881703097323814922),(1618,788223404620783751),(1620,96768768532615),(1625,8892141388778314014750),(1627,139102919286954),(1632,1585320401255899168),(1643,76171219020333935337275560),(1644,123159664853081),(1645,711652310518538270),(1648,126458133012614),(1654,12282216478),(1660,1080963972637270070),(1670,13208386729564038815782),(1671,7158178974346951868550),(1673,9298212923639857995875),(1678,12282224787),(1680,1135033558256984169),(1682,11745353867),(1683,16107626608),(1684,15033884768),(1685,1134993977180651535),(1687,96217938968721),(1694,1139540463198101692),(1696,1062978719843836079),(1701,206715971575911),(1704,1058466323049701515),(1712,120410617364555),(1713,66195846802871445708161179),(1714,1396179110363324438),(1717,1008926170479853643),(1720,8633913996085943459883),(1725,14315231909132372639788),(1727,1523895),(1733,139102919475354),(1740,16980386008),(1743,1139539913039372463),(1745,1058470171944280203),(1748,990912328974688403),(1757,10671562899),(1769,6510051359),(1780,1058448727910498350),(1784,107212048482320),(1785,12323438472114914017294),(1790,12683968544),(1793,1085491218274975889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef404a8bc9167d 0x1c12088c1730e26 0x4ae57d8a2701aa 0x1dba098c6431551) (w 0x4e60b98b9b031a 0x3662014c1190051 0x194c033411b8236 0x4f615b838680cf)) (q (w 0x2bfa09fc09702b5 0x8e448e412b8256 0x5164fa89168283 0x11a20a5c4611679) (w 0x53630f861b0906 0x80c51380231431 0x8e3db8763020e 0x9aa066c4b10199))) (q (q (w 0x1a5c36e407f80fe 0x1b544f9805904be 0x54e08281070342 0x2440d3805b18a1) (w 0x2c00880be82b7 0x2b4c35c40bf8732 0x6c20bcc9370ede 0xff4429417f84ea)) (q (w 0x1dba0b8c00d02e2 0xd020c0cc2f0d6a 0x83c43f418984ee 0x11846b0827c831b) (w 0x63e3db878f0c3e 0x18cc61081ef0cc1 0x3ec2c0419185be 0x1c0c50e82df1aca)))) (q (q (q (w 0x1edc3c787630d12 0x287453d8bfa8327 0x149a0ccc80b1036 0x66e1e08523136e) (w 0x13a0cec20b009d 0x84402741a184a2 0x6a6106804e8347 0x13a0d5c29b009d)) (q (w 0xa0412c41ad8586 0x6f6127804e8377 0x13a053c0a7009d 0xa5402740a5814a) (w 0x70e160804e837f 0x13a0e2c2bd009d 0x1bf402741c78526 0x76e14083d68397))) (q (q (w 0x13a0eecc5b009d 0x317c02741e398ee 0x7be652804e83cb 0x13a0f8cb59009d) (w 0x2f6402741f39936 0x81e654804e83f7 0x13a105cd2f009d 0x358c027420d9b3e)) (q (w 0x87e14087f48423 0x1c2112c95b009d 0x368c02740718502 0x91e4bc804e846f) (w 0x13a127c51d009d 0xa0442642519526 0x9664c9804e84af 0x13a12dc53f009d))))) (q (q (q (q (w 0x2ec4027426397b6 0x9be2e4804e84d3 0x13a138c2810ea1 0x35040274273855e) (w 0x9de140859684eb 0x13a13fcad3009d 0x1be4027428b9562 0xa56511804e8527)) (q (w 0x13a140c2810d39 0x2f5402742978bd2 0xa76433804e8537 0x13a150cd25009d) (w 0x27ac02742a390a2 0x84e109804e855f 0x13a15ecb45009d 0x1c9402740c5818a))) (q (q (w 0x14e029804e857f 0x13a129c253009d 0x1b7c0274197832e 0xb0e1c4804e8583) (w 0x13a05dc0bb009d 0x316402742c58fde 0x106020804e858f 0x13a0bcc179009d)) (q (w 0x21140d9404f8a72 0x4e2165c0090362 0x207c61782d38232 0x206c40a88170b3e) (w 0x260a16bc6670052 0x524144812d018e 0xec0b9855d0e26 0x19f410f85b50462)))) (q (q (q (w 0x1754014880f1016 0x32cc1c842d985ae 0x1754407898301de 0x1c4c14480370262) (w 0xa416b82d902e6 0xd9408c827a806f 0xa440580371046 0x7d415280ae806f)) (q (w 0x1a243818c21167e 0x228c4a182d281df 0x4c644d8899113e 0xae42b381390fa9) (w 0x75c35c872f1a96 0x3bc0d586ef014a 0x10c02982a5017e 0x167c18c833b167e))) (q (q (w 0x7d40b987970cce 0xb7c3448703063e 0xdc2cf81310232 0x240b341318cce) (w 0x4c609883190cb6 0x2e7c54a827f0f95 0x2c5408c801d024e 0x228c44f889902e6)) (q (w 0xd8408041398632 0x9ec3cb82b70566 0xf62080c173167e 0x4c609882898632) (w 0xade3e5800f1129 0x1d3c0ac822b056a 0x226c4538b3f02e6 0x321c46e42d3905a)))))) (q (q (q (q (q (w 0xf6416bc0ef0c7a 0xc6401b813105a6 0xdc09882d30472 0x1f8c007801c8473) (w 0x1c2413d836505b3 0xdc18c82d30472 0x464098806f0262 0x59c08d881e806f)) (q (w 0x202c01b80f51036 0x15ac2cd406f8052 0x1be08c806e8237 0x273a098c3cd006d) (w 0x1f2c1058259040e 0x40405280ee82cf 0x215c4868d210fc6 0xa9415c81671382))) (q (q (w 0x1c4c0988717167e 0x1c2a077c06f02e6 0x4bc31180b10102 0xf4444981670103) (w 0x3e404086ea8163 0x215c48688cb122e 0xf4405889c106c2 0x9ec152835f04ce)) (q (w 0x3bc2f78247167e 0x1bc01b831900a6 0x14e0b987130262 0x380c3e5406f952a) (w 0x232c07e40819126 0x2cfc15280811382 0x14c03787170e12 0x4c401b81730e26)))) (q (q (q (w 0x31c09740378232 0x158430d40538bf6 0x273c12c406f8ace 0x20d40e481dd0f96) (w 0x4340cb40b19132 0x9640d881b30b6e 0x30e061881481df 0xc6400e8655006d)) (q (w 0x8640e680f2806f 0x2cfc610836306c2 0x1bc344870304f6 0x3ce16f87b70f1e) (w 0x3e64d181dd139d 0xa840ee8dbb1391 0x3ce2b880f281fb 0xc64080c19b0039))) (q (q (w 0x4c608c8a94821b 0x2cfc38482a50101 0x2c605881868103 0x74254858b0325) (w 0x206c40580c3103e 0x46401b83190052 0x244209cc1390187 0x1d3c47a8919029e)) (q (w 0x720a7c1730f02 0xd8407f416782f2 0x73410180d30566 0x30846b28b3f04f6) (w 0xb7c03786890e06 0x1c4c09e87b70f1e 0x187c0bcc23f02e6 0x1dc416f87b70f1e))))) (q (q (q (q (w 0xc64021854f1616 0x2c2401e8afc830f 0x61c59f8b7f0c6e 0x5cc3a781670e66) (w 0x120c58587710ec6 0x10c2a7861b0c3e 0xb7c3db878f0632 0x59c0bc88f682cf)) (q (w 0x53c021854f0c3e 0x1dc43db878f0632 0xdc33382df1616 0x52a0b3c1390186) (w 0x10a0a5c61f07d2 0x1e5c18c804d0322 0x1e3c344870302e6 0x4e40b380370f6e))) (q (q (w 0x28540a5844a809b 0x1343cc88fb0cc6 0x1dc43db878f02be 0xb7c06180371616) (w 0x1eca0a5c1670272 0x59c0a58141009a 0xdc58587710272 0x4e618881b4809b)) (q (w 0x11320a5c16d032e 0x4e404180a50d72 0x52c00487bb0e72 0xdc061804d0162) (w 0x13401b817a809b 0x9ec1b48c9c814b 0x229c13c8aeb00ba 0x2284451813d014a)))) (q (q (q (w 0x1c4c44d889f13ee 0xdc585877102e6 0x2c6136891280bb 0x10a061c02914f5) (w 0x186a09cc3190a9e 0x1e3c0a081390186 0x17416f80370f6e 0x8cc3ed40c3814a)) (q (w 0x13c56e4139922e 0x4e42a7861f08c2 0x30c0af82590282 0x2943db878f05be) (w 0x29438b805d006e 0x1a1a027c1730e26 0x10b427885f51bfa 0x90402f8055176a))) (q (q (w 0x186c24184670c62 0x1eec3a487390c3e 0x16f408787b70f1e 0xfbc2d385c10b86) (w 0xfa02ecb0b0ee2 0x2ed426e842d0902 0x29c434d805f00aa 0x169c2e1805d05aa)) (q (w 0x1d2439c810f07de 0x20b458587710f76 0x22844fb889f1136 0x228c09e804f112e) (w 0xfe01b81730e26 0x225c01f8367114d 0x1dc444f88a11146 0xfe02780371616))))))) (q (q (q (q (q (q (w 0x9ec51e835f0c25 0x22fc0b98713070e 0x13401f8187006e 0x359410180ba809b) (w 0x2dfc1c1831f047e 0x246459f80b1007a 0x5cc389804d1226 0x1edc3b186890e06)) (q (w 0xb7c01b8b0b0ee2 0x61c0a0403d807e 0x1c5c01f8037007a 0x4640b98713007a) (w 0x23e42c588a2807b 0x1edc3b18319113e 0x308201fc03d006e 0xfc021804d83fe))) (q (q (w 0xf434487030632 0x1340a2403d8232 0xf201fc2df0476 0x73c0b1403d859e) (w 0xf601e82888087 0x13620684890efd 0x13e44a80f9173d 0xf459f82a50092)) (q (w 0x17644c80291016 0x82c3e582b506d9 0xc7c19182d501f6 0xa9413382c103ea) (w 0x46459f827b0e06 0xf409b86670d12 0x202c01b889b105a 0x1ac408440a58052)))) (q (q (q (w 0xa413d83630d26 0x1a24381831f004a 0xb0205dc2df15f6 0xc7c59f81f5054a) (w 0x1a243818137006e 0x46401e80a505be 0x12d405d40a58512 0x1f1c6b280cf0092)) (q (w 0x1a2438188171006 0xa94405827b06c2 0xf440e8b3f0552 0x12605280370052) (w 0x11436a80830191 0x172c121881b19b6 0x12443084ad00fa 0x2cfc3e0835f054a))) (q (q (w 0x8ec4078a3304f6 0x20740b987131016 0xdc014803d014a 0x11601488150232) (w 0x1f04024c51b0bf5 0x1a2437480450a2a 0xdc405881d0476 0x116052803d0052)) (q (w 0x227c1b681ff145d 0x5fa05dc82d1136 0x359461080fb0506 0x9ec02286670176) (w 0xaa415386890e06 0xc644ca80a5167e 0x25ca022c1190512 0x2262052c235054e))))) (q (q (q (q (w 0x13e022811d009e 0x13c13d836505ad 0x1edc3c780290332 0xada027c037008a) (w 0x664027803f1466 0x5cc38980290bb2 0x1edc3c786890e06 0xfe08c8037008a)) (q (w 0x12a4152812f0a89 0xf4022811d167e 0x402027c03f1126 0xc6413d83651196) (w 0x13c05dc045007a 0xc6432d403f807e 0x43201fc03f0012 0x13e02e803d1126))) (q (q (w 0xc8c1b482a90ce9 0x1c4c1c18b3f063e 0x294344870302e6 0x227c453804f03fe) (w 0xfc416889b1142 0xdc02286890dd2 0x11401480f4807f 0x2b92052c03f00bb)) (q (w 0x175c529895f009a 0xd8c1b080fd173a 0x215c47d89170706 0x1140b987970e26) (w 0x1c4c4e080a5007e 0x432026c03f02e6 0xf402680451196 0xfc0b987131382)))) (q (q (q (w 0x1b54041829e809b 0x1a24381891703fe 0x1c4c2ec823b014a 0xfc01b804502e6) (w 0x5cc38989c1009a 0x202a01bc119007e 0x12b201fc02900ba 0xde01b804f01e6)) (q (w 0x2cfc154822b02b1 0x20b444d88a71132 0xdc02281730e9e 0x270451982d8809b) (w 0x1140b987130632 0xfe01f8037009a 0xfc01b80810079 0xde08c803f0176))) (q (q (w 0x202201ec6910715 0xa601b80291afe 0x12d43e4827f0fd5 0x21f40b981af024e) (w 0x35fc01480371116 0x1160c6888e807f 0x2202026c03704e5 0xfc06d80370cb2)) (q (w 0x196401b888b152a 0xdc070403f81b6 0x3b2027cd7f007e 0x194a01fc03f006e) (w 0xb1a01fc03f009e 0x46401f404f8246 0x17610982c4807f 0xd945b7879b1791)))))) (q (q (q (q (q (w 0x18a040c529177a 0x18cc248405d80ba 0xa46bf804c814b 0xfa4616887e8177) (w 0x22246b885ad021e 0x204447821f13f2 0x1d3c3d387751612 0x221c0b987b90e26)) (q (w 0x21dc41488831102 0x20633e803f006e 0x202061c6590ffd 0x20601480bb1afe) (w 0x20205dc7291791 0x66c06d4081859e 0xfe08c8081007e 0x257a026c04d0051))) (q (q (w 0xd841478a630036 0xaac380843f0a2a 0x220c3e48383011a 0x1ba40b986ad0e26) (w 0x3c06d401b8d12 0xdc44088770036 0xdc076804d0052 0x6c01f86528037)) (q (w 0x6e01f803700ce 0xdc00d8d7f10f5 0x1cb2014c3390037 0xde00d84df033e) (w 0x68433e8cb70545 0x83400d403f8036 0x6840b4835c809b 0x18a415140678036)))) (q (q (q (w 0x6c01f8067009a 0x1364138c94807f 0xfb428883090f61 0x1e8a033c01b06ee) (w 0xfb42888d8b08ba 0x6c0b4837709b2 0x1d401f80668103 0x32dc00d40678036)) (q (w 0x21ca033c067011b 0x5cc3cb891d0ba6 0x4ac18d818e8193 0x208c48b854f11d6) (w 0x1ee44b084cb111e 0x4f43da40db8052 0x9e418982b111fa 0x1e9c38980cd01b6))) (q (q (w 0x1cfc54540db82e6 0x118432580db0162 0x1edc3c7816915ba 0x231a06dc01b0192) (w 0x36a070c8f30f32 0x6f406480e10232 0x2f4a06dc01b0462 0x5cc389838306be)) (q (w 0x19c08c801b01b6 0x150c56e4067807e 0x6c5e6835d0396 0x3b613c882281b7) (w 0x23d2079c54f122d 0xba400d40e181c2 0x3e6175801a81eb 0x6a07ec2ed0035))))) (q (q (q (q (w 0xdbc00d410186e2 0x436126801a8213 0x6a08ec2550035 0x19b400d41278342) (w 0x4be0ba801a8257 0x6a09cc1690035 0xd4400d414182de 0x52e1a6801a828b)) (q (w 0x6a0acc1650035 0x5ac00d415d82ba 0x5860b0801a82bf 0x6a0b1c3550035) (w 0xd6c00d416586b2 0x5a61ab801a82cf 0x6a0b5c3770035 0xa4122416d86ba))) (q (q (w 0x5d601482e482df 0x6a03ac0750035 0xbcc00d4179837a 0x5fe177801a82f7) (w 0x6a0c3c34b0035 0xd3c00d418d86e6 0x64e52f801a8323 0x6a0cbcbe30035)) (q (w 0x39c00d41998b06 0x67e3ab801a81cf 0x6a0d0c1cb0035 0xa43b941af83b6) (w 0x6f60f2801a836b 0x6a0e4c1f30035 0x1ec00d41cb9bd2 0x76e261801a80f7)))) (q (q (q (w 0x6a0eecd510035 0x84400d41e598da 0x80e014836c83e7 0x6a0bbc1770035) (w 0x2d0c00d407180e2 0x82e128801a840f 0x6a04fc09f0035 0x308c00d420d84ae)) (q (w 0x8663fd801a8423 0x6a10fc2630035 0x9bc00d422b84d2 0x8e63a3801a8467) (w 0x6a11dc32f0035 0x9c400d423f8ad2 0x91613a801a8483 0x6a123c2770035))) (q (q (w 0x12cc00d424d9912 0x956267801a84a3 0x6a12bc5e70035 0xa4c00d42599b52) (w 0x9a626f801a84c7 0x6a136c7450035 0x1c1c00d426f8a12 0x9d614a801a84e3)) (q (w 0x6a114c2290035 0xa7400d42778bca 0xa2601487ac84ff 0x6a149c2a30035) (w 0xabc00d4295979a 0x1b6036801a853b 0x6a14fc2bd0035 0xafc00d40c5818a)))))))) (q (q (q (q (q (q (q (w 0x7ae0f5801a8543 0x6a151c2cd0035 0x343c00d42af9896 0x4ce099801a8563) (w 0x6a05ec0bd0035 0x79c00d40ad815a 0x70601481c08037 0x54a0f3c0290429)) (q (w 0xa407b41538052 0x97c13089348053 0x34c4fc861e81ef 0x6d210ac10501a2) (w 0x11d413740f781ee 0xa6a095c29f0256 0x19c1ec426f8386 0x1c4c543816480cf))) (q (q (w 0x5e4061429b82e6 0xcc215ac24b000e 0x4e415a42b7898e 0x19c01f8d290ca6) (w 0x20c0d38cec856b 0x52461e86890d86 0x1400381a30186 0xad43298d290496)) (q (w 0xfe08c803f00ce 0x10040d6878309d5 0x49c080850d09aa 0x2f44447406782f2) (w 0x110c0b442b593f2 0x245a15ec1390573 0x187c04086331a26 0x11843db8c1d0f1e)))) (q (q (q (w 0xb440bc812715ba 0xaf61ec82bd028a 0x5b41af80f104c5 0x142c12140f182c6) (w 0x286c0d582210316 0x21d407582970026 0x2b410f8269052a 0xfc06280f10272)) (q (w 0x4e40b6418b857a 0x7743138210843f 0x7c40d4827f16a2 0x5ec14b842f0356) (w 0x3140c5821f01fa 0x7ca0c5c2bd007e 0x62c15e80db07c2 0x1ac315819e8317))) (q (q (w 0x6ac61881a903c2 0x3f40bd8297085e 0x31415e818b01e2 0x8fa078c119007e) (w 0x1ffa07ec127044a 0x5e4033840103ca 0x9440d540678a1a 0x3f40f1865900ce)) (q (w 0x18440ce833080cf 0x5fc11c817b94b2 0x1d40bc86590ffe 0x23ea0c5c06701fa) (w 0x84c16886630a4a 0x19c0c5816d0356 0x62e07e87b70f1e 0x6b40ed8dfd02d1))))) (q (q (q (q (w 0x194c0c582a500e6 0x1184312871880e7 0x31c2a78add00ce 0x193c4c18147049e) (w 0x3f43298073002e 0xfe09c80f1007e 0x1ec2033c35f02c5 0x5a403a829f01f2)) (q (w 0x68433e81c90886 0x1c0264073807e 0x110c0b4807500e6 0xfc0d0867d0392) (w 0x51c08784e080e7 0x1dd41188073002e 0x68433e81c90f72 0x5ac0b24017807e))) (q (q (w 0x103c3de4017802e 0x83c16a86610956 0x1fc43f080b11242 0x244c474888b0e7e) (w 0x1dd40b98797109e 0xe0c3db878f0f72 0x1ce344871d0192 0x2c64438279111d)) (q (w 0x16fc27f810f122d 0x33446d84ab0822 0x1fc40378b9b15f2 0x1ee43ba81730e9e) (w 0x80a063c7b70f1e 0x7442df85c3027a 0xe0c03980c705f6 0x236c2b286890e3a)))) (q (q (q (w 0x38408c80738192 0x19f400b82930462 0x46414d4017807e 0xaec03c4017802e) (w 0x25fa00bc01700f3 0xe3453e813d05fe 0x23cc440827b0046 0x31e34486c30e3a)) (q (w 0x221a022ccf90089 0x18c40c240e182ae 0x17cc2fa86610ede 0x3c62de81730f2e) (w 0x3f6489810f11d1 0x236c07e80f1167d 0x6440398667029e 0x1dd400b8231024e))) (q (q (w 0x722078c03f0f72 0x1340b1413d953e 0x3c4138844301ce 0xfc00b867d027a) (w 0x97c130838481cf 0x41c02a8215036a 0x1140398aff034e 0x1e3c09e80e70302)) (q (w 0x1a243db871d0d86 0x5c0a4803f0cfa 0x702022c11900f2 0xe3449682b3018e) (w 0x1b0c3cb8775070e 0x1ee40118a7d0e3a 0x23d46b5868902e6 0x237c47988f71102)))))) (q (q (q (q (q (w 0x20c0fa81ca8047 0x1b0c4b081a70af6 0x4f42a686890f72 0x24cc47981490046) (w 0x11440a811911ee 0x72200bc03f002e 0x972011c13d0342 0x10f45cd8af903a6)) (q (w 0x5cc3a786890d86 0x1ee43ba87bb0e72 0x1160b987810286 0x8a2011c67d0045) (w 0x9fa02ac6890e3a 0x7ec0e480a3040e 0x8c02a898300ca 0x15600b803f024e))) (q (q (w 0x18cc17f88570405 0x162410b86610ace 0x1f2032cc6914b2 0x2dc2de88db0066) (w 0x374c04f835f0462 0x6f2019c6890e3a 0x2224070823102d6 0x1ee43ba80170066)) (q (w 0xce1f08055007e 0x9943bc80870109 0xfbc66085a70372 0x204c50e810f1612) (w 0xcc40b881b103a 0x5cc3dc874f0eea 0x15400b85ef007e 0x192019c3d90cce)))) (q (q (q (w 0x2cfc1c182a504ce 0x1e5c344871d018a 0x154019801702e6 0xa400f403387b2) (w 0x16f405b88fb06d2 0x99c0da810f0172 0x2cfc09f838d054a 0x29f436187030eea)) (q (w 0x35ac34487b906be 0x20f446f88f504f6 0x220440a88f311de 0x15400b803f0066) (w 0x2a9c05640178232 0xfc33e81c9027a 0x3da00fc0170ca6 0xfbc087815b14fa))) (q (q (w 0x1eec39c86890d86 0x6469387b90eea 0x10f40c440298496 0xa406583ef15f2) (w 0x1eec39c874f019a 0x5cc3c08d270286 0x53c67680298b42 0x2c3c57c40338cce)) (q (w 0x1d3c01981810052 0xa608c8d2702e6 0x1cac1e484631065 0x2c2453e86990d16) (w 0xfbc0e98cc1071a 0x1b0c46888d7119a 0x1dd40b9874f0d12 0x6432c88110f72))))) (q (q (q (q (w 0xa402e898300c6 0xa600f8017007e 0x70404b83b50e6d 0x35ac08c8a7d071a) (w 0x23cc46f88f50cc6 0x1b0c3ba8029102a 0xfc00f86890f72 0x70200bc0170ca6)) (q (w 0x7e1f7854f0492 0xa600b82a30cb5 0x6dc4a882d10571 0x2a1c15040338dde) (w 0x5cc38980290066 0x5c139815d002e 0x5c0ae801701de 0x48c37781b68053))) (q (q (w 0xbda01fc0630067 0xfc0a0815f009e 0xa400b82a3119e 0x49c646829e802f) (w 0x304c0e181548053 0x4c05583030a02 0x914119847304b2 0x9a414a80ad1882)) (q (w 0x196c0d0802901b6 0x13aa014c67d002e 0x3ca01fc5050cbe 0x5a4168818f1506) (w 0x8c4064838306be 0x11b401f81730e26 0x1edc3c78461002e 0x9a409387ff15ba)))) (q (q (q (w 0x15601480070342 0xf940df81c70071 0x147c2f5875907ba 0x128c02a83ad0936) (w 0xfc03a84a5093e 0x49c3ff8add08da 0xa400382690342 0x189c11b4029802e)) (q (w 0x18b40f5403983ba 0xc40d582970526 0xa54059803904fe 0x5c09380ad0456) (w 0xe60bc812a8063 0x30c461e821d04b5 0x5b201fc29500f6 0xc43c380390c56))) (q (q (w 0x1ac01f40558052 0x5b40ec805509de 0xc43c380390332 0x18ac15c40398052) (w 0xc401c800515ba 0x61c3d840298052 0x2a1c0b4403181f2 0xc601882b88073)) (q (w 0xa5c2538ce102a9 0x3e40758c0709aa 0x145c32d83ab0572 0x5c011829f0062) (w 0x132018c17900ea 0xb0a01fc2b907ea 0x129c40e80fb006a 0x16f41dd847b11b6))))))) (q (q (q (q (q (q (w 0x1b0433f83810a26 0xeac15c83f5104e 0x1c01f85170cb6 0xa401186890062) (w 0xc603a8231002e 0xd640d80ed1039 0x2394476827911cd 0x1360878a06807f)) (q (w 0x12c01f80c911b6 0x1ee43ba80310462 0xa7c01480170046 0x296411180ae8097) (w 0x14c43a405598d2 0x12c5c7801700aa 0x1c4c0188075053e 0x12e014802302e6))) (q (q (w 0x3f201fc03f11d1 0xfc06488db009a 0x8c3dc87750462 0x20740878812807f) (w 0xbd401c404d9036 0x2cfc1528a5903d2 0x1c4c0258007007e 0x8c03a803102e6)) (q (w 0x8e1ec829b0052 0xa644480b11115 0x2c82018c035103d 0x1a0c3188257129a) (w 0x1f6a01ac505192a 0x34ac3ef87dd04f2 0x2ce423285030073 0x1eec35181a715fe)))) (q (q (q (w 0xa601a80290062 0x69c04183e100a9 0x3fa01ac7bb0d46 0x171c06c82d507e6) (w 0x2a2c30d827d16fe 0x208c53d8a1d118e 0x205c40d8809103a 0x196c08b80351006)) (q (w 0x4bc14f80190052 0x1d41188149002e 0x1ee44b080230322 0xa609387b70f1e) (w 0xb201fc0e90d55 0xfdc18a803f03d2 0x12fc64a84c70f62 0x2ce417e8038805b))) (q (q (w 0x1a8c00e81a7005a 0x2d423280fb0f76 0x1dd4026814915fe 0x111401a402d8f72) (w 0xa4026801d005a 0x1d40c887b90eea 0x52400b8231024e 0x110c0b140238046)) (q (w 0x1c4c011809e8053 0x5ac0b1402382e6 0x7401182ba805b 0x2432d40238232) (w 0xe6029811a806b 0x4cc0b586130b35 0x12e1188164807f 0x8e01182a30039))))) (q (q (q (q (w 0x291457b836710b1 0x2a9a029cb6911fe 0x8ac10c82b10cfa 0x8c00b8041015a) (w 0x17609c8041824e 0x17409e867d0ca5 0x8a020c0410046 0x9dc00b405d8cb2)) (q (w 0x5a408c844280cb 0x22c220882e80d7 0xac413787d080e7 0x2044039806b03b6) (w 0x10403a817900ba 0x1ae03280231a4e 0x1e60e181c503b5 0x9d40d581a30561))) (q (q (w 0x5b403987d100f2 0x19403586591022 0x1960118d270082 0x1ae4d981db02d9) (w 0x8bc34086010079 0x554145802b0a26 0xac4193832d016e 0x3d414b818703b6)) (q (w 0x194c01c85170572 0x1d4011801700ca 0x64c198402b82f2 0x6fc0e381ad04b6) (w 0x1ffc072817f02f6 0x8c329805d15ba 0x296201ec17900ea 0x17603a819d038e)))) (q (q (q (w 0x182c2de88db11ad 0x1964041882f0866 0xae407a829700aa 0x8c403a802b007a) (w 0x5c03286530072 0x335a015c0410046 0x5941af8935054a 0x104015822500d6)) (q (w 0x8c00b80650072 0x8c20b8d3c8057 0xac0c880750082 0xfc57f403d802e) (w 0x82a01fc14901f6 0xfc15b81a3038e 0x8c43dc8775009a 0x1d40208023028a))) (q (q (w 0xf400b802b0322 0x2ba01ec0230ca6 0x69c041803f971e 0x19609c802a80ab) (w 0x58414f81a3007d 0x1c7408c81a70106 0xc43dd86890d46 0x8c01582310292)) (q (w 0x8c329803d0082 0x2b6433d8a6a8063 0x10400b812f0a0a 0x188a01ec02b0322) (w 0x37418b86470cee 0xca40ea829f016e 0xfc0ce81a3038e 0x1dd402681a70106)))))) (q (q (q (q (q (w 0x1a243dc86a30e3a 0x10428b803d0f76 0x51403a82310292 0x196432980390322) (w 0x8c01580170062 0x1eec3518054807b 0x17440886890e3a 0xc401c8659007a)) (q (w 0x5240118041002e 0x52c3d840318056 0xc4015802d01ea 0x5c01189b30082) (w 0x69a016c0230ca6 0x24d41528ced0182 0x52403387bb0d46 0xf601180310056))) (q (q (w 0x7840f7831d0b35 0x5f4084818d00a6 0x5640b080410046 0x19401e81630056) (w 0x1ee43ba802d0062 0x69c0418c3c807b 0x1aea01fc7bb0d46 0xcb401f404d94f6)) (q (w 0x13401580310292 0x104016803d05a2 0x8c32981190046 0xb401c8028805b) (w 0x7c200bc0170062 0x5c07a817f052e 0xac0118031005a 0x5e408f82ae802f)))) (q (q (q (w 0x5b4014c0170046 0x29c1958c3c8057 0xa401582b104a6 0xa600b80230066) (w 0x5040af804f1351 0x5c15180230052 0x5c32b8995002f 0x69a011c33b002f)) (q (w 0x8a014ca2702a6 0xb440b3402b8232 0x175422187ae805b 0x165433040318056) (w 0x25fc25887670c6e 0x42c02d807d0f3a 0x85408185a90b56 0x1ebc51381a70b7a))) (q (q (w 0xd7c15382870506 0x28cc1c18b3f1222 0x7340ff81fd03ee 0x1e5c38987bb0d46) (w 0x1e3c3dc877502e6 0x1cd2019c0170f6e 0x41c15481350ac6 0x289c4f98029042a)) (q (w 0x28bc3c787bb0d46 0xe60e787b71372 0xe401ec285167d 0x254148403993be) (w 0xb845e481070e6a 0xc7c59f82170646 0x211c47e891111fe 0x4dc0198a2f0072))))) (q (q (q (q (w 0x26e43dc89d90bde 0x1eba019c0170f6e 0x1c4c46385bd150e 0xa0c49d403f82e6) (w 0x1bcc0f3861a8083 0xe39a80030c6e 0xa145138215004e 0x1edc3c781730e26)) (q (w 0x15fc444823d1052 0x220c020857b0b1e 0x1ee44b089f90d12 0x222401f8b3f110e) (w 0xce00b8033110e 0xc7c1af82310059 0x207413d81ff007e 0x26e4019881b1012))) (q (q (w 0x5c01580310f6e 0x102c3458d7a805b 0xa44463827d0402 0x5a018c7b913b2) (w 0x26c014403393be 0x167c00b8033039e 0xa2019c7bb0d46 0x27643dd86a301be)) (q (w 0xfe04d80298f72 0x18cc1c182170ed9 0x211c47e891711fe 0x5cc38987970066) (w 0xac136802d0bde 0x1c8436a40338cfa 0xb4417081670462 0x26e4349831f0083)))) (q (q (q (w 0x1edc153835f06d2 0x7fc59f827b042e 0x205c40d882318ca 0xb400b80331006) (w 0xce33e802b04da 0x7e42bb805b0c41 0x1640b7404d9106 0x5d430d804d0522)) (q (w 0xa9c5df86d70de2 0x289c0d3893b019e 0x1a2444188290b3e 0x27643dd87390d46) (w 0x1d843db878f0f72 0x5cc3898bbd009b 0x221c404888f0c66 0xce01680170066))) (q (q (w 0x1a5c5bf856303bd 0x8f411a854f1682 0x1b540148215020e 0x25844ec8a2701be) (w 0x7fc517878f0f72 0x5c04d87b71372 0x1cec3a984688053 0xf3c2ca87670ed6)) (q (w 0x2b8c3308c1d08fe 0x5cc3cb81f70636 0x1982027c1070c66 0xa3c14887350436) (w 0x854083804f145e 0x1eec3518a27034e 0x1ee44ec81730f2e 0x211c3db878f1372))))))))) (q (q (q (q (q (q (q (w 0x26c319891111fa 0x17bc00b8029122e 0x171c02b80fe8053 0x1b54463827d0042) (w 0x841da87348043 0x2a6430d8a2f05c2 0x208c50e81ff16fe 0x205c40d8a7b103a)) (q (w 0x1ee44b080291006 0x5c3db878f1372 0x19c4208878a8043 0x36414482fb0f52) (w 0x80401389628053 0x289c0d3805f0052 0x186c3d387bb0d46 0x25842c687b70f1e))) (q (q (w 0xa60b987970f72 0x27e431988890ec2 0x221c40482b5111e 0x1e3c01088291106) (w 0xac00b80330f6e 0x167c01f402b805a 0xae01a802a805b 0x2f7a019c2310529)) (q (w 0x1a9c3dc403583fe 0xc6c3a9814c807f 0xa1c51381a7020a 0x1eec351872703fa) (w 0xc92027c7b70f1e 0xa4404780950f3a 0x1edc4ec89b9009e 0x2efc36685510f72)))) (q (q (q (w 0xbe400b8b3f1792 0x23f4423859f0056 0xce01580331036 0x2efa016c017005a) (w 0x2cfc18f81090082 0xbe40168803102e 0x1edc4dc81ff0056 0x132016c0170066)) (q (w 0x18cc00b880905f2 0xb4443802b111e 0xa943b0828c8067 0x40451d84570462) (w 0xb43dc89d90066 0x8c015867d002e 0x8f40fb8120805b 0xfc1478a27046a))) (q (q (w 0xce04d87b913b2 0x8601680210045 0x23f442382f90065 0xa9c10183828047) (w 0x8433380230552 0x211c47e881b1222 0x5cc389802b05f2 0xc7a011c017005a)) (q (w 0xd4118816705a2 0x4040ff87b71372 0xb8401387348067 0x258c18f83230532) (w 0xe44018817103a 0x8433380330552 0xac17c802303fe 0x5c01687b71372))))) (q (q (q (q (w 0x8d410a81f88043 0xfc1478a27047a 0x1edc3c787b913b2 0xad431980288047) (w 0x1edc3c7888f0ec2 0x202444388831052 0x8a019c88913f2 0x221c44182f90ec2)) (q (w 0x15fa011c8891012 0x17c34b81f9004e 0x1a8c51381a7042a 0x1e3c3dc89610f76) (w 0xa642bf40358f6e 0x2f2401a8287050a 0xcc3338023054e 0x221c40489f91112))) (q (q (w 0x258401088291106 0xbe400b802d0f72 0x2022010c1190056 0x17740104023832a) (w 0x65400b402b802e 0x4e41ff402d8292 0x1b541188c410b76 0x206c33e8021153e)) (q (w 0x1a5a019c02b002e 0x2cfc5e4831f05c2 0x28bc01980930132 0x206c0ff87b71372) (w 0x5c0158803102e 0x840a480170046 0x266c0c884e28067 0xd601d8a3b0baa)))) (q (q (q (w 0x2dfc30d82e10e69 0x1e3c31c86d50c66 0xe63dc89610f6e 0x26e401c80270645) (w 0x7fc4b187b7102e 0x10a401e85ac8083 0x208c50e87750082 0x7fc40e89630f72)) (q (w 0x5c019802b1036 0x10614c89628057 0x1a5a01ec1ff007a 0xc7c19182e1004e) (w 0x28bc01e828f1792 0x8f434487030dd2 0x20740ff89630082 0xb440d8803102e))) (q (q (w 0x5c010802b0cce 0x840a480230066 0x5a010c995002e 0x1cd41484023952a) (w 0xb6040808c8057 0x9aa019c6570041 0x33c0a886990c5e 0x10632c8020807b)) (q (w 0x1060208183002d 0x2a2a026cced0041 0x82401540298052 0xae1548bbf0da2) (w 0x2efc34b86d10275 0x13e06f82a91792 0x1d54584871b0cc1 0x2ef40b987970f76)))))) (q (q (q (q (q (w 0x14e31986890e3a 0x188414885a50c35 0x1bc4013802502ea 0xa42013cbbf0056) (w 0x4012802b82de 0x33c5df804f0dae 0x1ce40134001854e 0x37c3db878f0f76)) (q (w 0x9604d86890dd2 0x44406b80d51505 0x1edc3c78aff144e 0x3440698c1c804f) (w 0x89c0ed8168809f 0x1b9c540843306be 0x4b41f48231054a 0x5c4cd8a3b006a))) (q (q (w 0x2ea01ac03b04da 0x11a02ac6370c6a 0x5c33e809b006a 0xd601980410042) (w 0x2392023c0050185 0x24ec02a803d0d42 0x640d782d100de 0x18c1028b09000a)) (q (w 0x1e3c3dd87550632 0x26c06f87e70f6e 0x6540a486890dd2 0x5ac025810e8033) (w 0x6447a88f311be 0x5245858771005a 0xfa46f94019832a 0x141441088530916)))) (q (q (q (w 0xb628b81170606 0xf638480490fb5 0x153c1e284d11515 0x26c06f88d7119a) (w 0x12634486e9002e 0x2f1446b8b8d1199 0x12431b869b0efa 0x1dc449d82a70552)) (q (w 0x1ba404d80df1616 0x234400b81950d12 0xb401e8659089a 0x1eec39c82410032) (w 0x17bc0ca81490136 0xed40014019802e 0x17c018828312c6 0x24ec2a782a70552))) (q (q (w 0x6448b890d123a 0x1f9c0ca80df019e 0x1c742f783190136 0x1edc3c786890dd2) (w 0x1040108035002e 0x2ef400040038066 0x37c38e88fd1276 0x173c24640018dd2)) (q (w 0x2a0c234839b0902 0x2efc39386f102ea 0x24ec15382a91792 0x1c745de86e901be) (w 0x6432c88d08033 0x26c3db878f0632 0x1f9c0ca80cf0d12 0x7e436b802a805b))))) (q (q (q (q (w 0x37c49d82a7177e 0xed4144402b8dd2 0x158c2b0806f0af2 0x2ef4016838d0056) (w 0x65406f80cf0002 0x17bc18c809b0fce 0x1ba438e87bb0d46 0x1edc3c787630d12)) (q (w 0x62000c59f002e 0x1a8c0d3802b02a2 0x2ef43db878f0f76 0x9c02786890e3a) (w 0x2444012893a8033 0x654067868911fa 0x153c01440258fce 0x1a2437480df0032))) (q (q (w 0x80414440198c66 0x24040378d0d00be 0x9400c85630ac2 0x37c0678633177a) (w 0x1c7404d87e7032a 0x1e3c3b186890dd2 0xcc00180010f6e 0x17bc0108319002e)) (q (w 0x15ba000c04d0082 0x46400040038272 0x660eb82688003 0x6cc0d8802f175d) (w 0x6cc04e80708043 0x321c4ea815d002e 0x7b40dd40258002 0x9e106826905ea)))) (q (q (q (w 0x2482014c0a10365 0x14c12a8925004a 0x2a5447b874d167e 0x10c000833b0ae2) (w 0x60c00b86890dd2 0x2a543974025802e 0x960008017004a 0x28cc3ef86bf11b1)) (q (w 0x943448a950e3a 0x40ae8001002e 0x8c29888f6804b 0xd7c0254023804a) (w 0x24940418281007e 0x8c09181b7156e 0x8e0128001002e 0x8a012c65705ed))) (q (q (w 0x8e08c800102ba 0xae00082550031 0x41348a470031 0x64643801c8033) (w 0xaac51840198002 0xfc37482910caa 0x1afc0db80830d12 0x9a41188017024a)) (q (w 0x6400e8001000e 0x92016c6590033 0x30643e840259742 0xfa404187bb0e72) (w 0x48c55b8853036e 0xb40b88025000e 0x20fa003c0190002 0x8b400c402d98d6))))))) (q (q (q (q (q (q (w 0xce3ca803a8063 0x2adc3dd8755005a 0x400380310246 0x5c2003c0190046) (w 0x9600080250cb2 0x940918ab71441 0x640008007002e 0x336435f801a804b)) (q (w 0x1c24571835f0faa 0xcc47d8c6b04f6 0x400b8007004a 0x1b2003c0190046) (w 0x5c12380710886 0x91c00c80470002 0x23ea00dc017000e 0xd7c08a822d014a))) (q (q (w 0x1ffc0bb806d036e 0x6c02382470cb2 0x640008017048e 0x18c467401b800e) (w 0x1f42011c6570cb2 0x1ce422688cf087e 0x6dc04186590f76 0x40118123156e)) (q (w 0x1e00c80070036 0x1a00cc4430499 0x1e08c800102ba 0x6e013806904d1) (w 0x2a5c1588a3502d9 0x75c0b640238002 0x6401540258562 0x8ea00cc001055e)))) (q (q (q (w 0x3474012802d823a 0x6600082af0032 0x1c2454a82fd0fbd 0x9600b80070336) (w 0x94094801b036d 0x9600b80190002 0x340d880e30419 0x6401280170002)) (q (w 0x75c22181668033 0x222012c0190562 0x6432c8025152e 0x645d080170002) (w 0x8400b40198002 0x400c8029000a 0x44c015801a800b 0x31ac0d98dbb0362))) (q (q (w 0x1400cc0170002 0x1dc156803e800b 0xb2405e80128043 0x434010845914ca) (w 0x8c0b682cb0462 0x301c00c8083002e 0x6cc0178007152e 0x83400080050362)) (q (w 0xbc00b8a97180e 0x1e00081b10366 0x5c5d7802d04a9 0x1c0d881b3005e) (w 0x8ec61940138002 0xbc5d780690012 0x40d980070362 0x6a002c005002e))))) (q (q (q (q (w 0x2ebc006800518d6 0x6c40d9802f002e 0x57400980070002 0x7415d80018002) (w 0x2c000c0010ca6 0x1e1cb8000800b 0x2004c0110001 0xe54000400b802a)) (q (w 0x464188000801b 0x182009c8b50001 0x5600480050016 0x34003813909dd) (w 0x432a88aa802f 0x6e05f80008033 0x1d3200ec083032d 0x2c00280090262))) (q (q (w 0x5c4cb88ae8043 0x8e00088b1087a 0x29f41a0879d00fd 0x1dbc6608045034a) (w 0x22bc1f781191736 0x8c0488097002e 0x1eec35187390eaa 0x203c3a688b1087a)) (q (w 0x44010829d117e 0x1400480010026 0x2a424e40178016 0x4644558a2701f6) (w 0xaea011c0010632 0x4644558a7d003e 0x1dc43dd8739101e 0xa7445f83ef1616)))) (q (q (q (w 0x22bc01180910002 0xe000880f0006 0xc43d86591155 0x6445d8021002e) (w 0xa8c45540038002 0x40018021002f 0x660fd8df08007 0x6c15d8659004d)) (q (w 0x46445581950292 0x203c000800b0012 0xdc15d401f8002 0x4643dd86a30cb2) (w 0x2400a800b1156 0x62010c001000a 0x400180830116 0x7c0108015000a))) (q (q (w 0x22aa00ac001101e 0x1ce460c8df1001e 0x293445783ef0f76 0x22c400d88bf002a) (w 0x340038001000a 0x14d2007c015003a 0x163c01c85a7081e 0x17bc686854f145e)) (q (w 0x1edc3b186890e06 0xed44cb8b0b0ee2 0x293445783ef0862 0x8d40ff87bb0e72) (w 0x223432a88bb0daa 0xc00d88bf002a 0x2400080130022 0x3400380050016)))))) (q (q (w 0x4600088ab0576 0x17ec0d984f100a1 0x3c00880830f8a 0x22bc1f787bb0e92) (w 0x6c45f8015149a 0x2c00280090006 0x5c00680070002 0x1002a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  intro h28 h31 h32 h39 h43 h55 h59 h60 h61 h78 h80 h95 h96 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577002 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3939,(R u1 Z8 1),(R u1 Z8 1)⟩,Z936,(R Z1901 u103 103),Z2897⟩,⟨⟨(R Z296 u66 66),Z4041,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1129,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z517,Z4143,Z517,Z517⟩,(R Z1311 u28 28),Z2356,Z3577⟩,⟨(R u78 Z705 78),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2624,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3978,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),Z1955,(R u123 Z2941 123)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,(R (R Z1180 u95 95) u119 119),Z2200,Z3335⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2376,Z3632⟩,⟨Z735,(R u98 Z1731 98),Z2706,Z3864⟩⟩,⟨⟨⟨Z176,Z4002,Z176,Z176⟩,Z1044,(R u39 Z2021 39),Z2990⟩,⟨⟨Z395,Z4095,Z395,Z395⟩,Z1214,Z2258,Z3465⟩,⟨(R Z614 u80 80),Z1464,(R (R Z2482 u111 111) u128 128),Z3706⟩,⟨Z786,(R Z1795 u103 103),Z2756,Z3897⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4021,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2064,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,Z2309,Z3538⟩,⟨(R u78 Z650 78),(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),Z2794,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z308,Z4045,Z308,Z308⟩,Z1141,(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z534 u43 43),Z4147,(R Z534 u43 43),(R Z534 u43 43)⟩,(R u82 Z1323 82),Z2361,Z3593⟩,⟨(R u78 Z716 78),Z1659,Z2647,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),(R u39 Z1971 39),(R u123 Z2953 123)⟩,⟨⟨Z343,(R Z4081 u43 43),Z343,Z343⟩,(R u32 Z1187 32),Z2223,Z3357⟩,⟨Z562,(R u123 Z1376 123),(R u63 (R u39 Z2396 39) 63),Z3639⟩,⟨(R Z749 u31 31),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,Z1053,Z2029,(R Z3013 u124 124)⟩,⟨⟨(R Z404 u80 80),Z4101,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1227,(R Z2273 u124 124),Z3491⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3739⟩,⟨(R u32 Z797 32),(R u34 Z1802 34),Z2763,Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4026,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R Z2086 u43 43),Z3194⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨(R u78 Z654 78),(R u32 Z1513 32),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R u82 Z907 82),Z1852,Z2802,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3970 u43 43),(R u65 Z30 65),(R u65 Z30 65)⟩,Z960,(R u34 Z1922 34),Z2912⟩,⟨⟨(R u39 Z315 39),Z4051,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3321⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R u82 Z1331 82),(R u78 Z2365 78),Z3613⟩,⟨(R (R u78 Z720 78) u80 80),(R u34 (R u1 Z1669 1) 34),(R u60 Z2664 60),Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,(R (R u39 Z1984 39) u55 55),Z2965⟩,⟨⟨Z353,Z4086,Z353,Z353⟩,(R u32 Z1196 32),(R u60 Z2240 60),Z3422⟩,⟨Z593,(R Z1388 u95 95),Z2446,Z3649⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1746,Z2745,Z3880⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4010,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1064,Z2053,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z420 1),(R Z4116 u43 43),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2283,Z3498⟩,⟨Z633,Z1490,Z2511,Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),Z2778,(R Z3907 u43 43)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z2096,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u78 Z486 78),Z4134,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1274,Z2329,Z3553⟩,⟨Z659,Z1533,Z2594,Z3803⟩,⟨(R u82 Z914 82),(R u39 Z1867 39),Z2871,(R Z3929 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3974,Z88,Z88⟩,(R u18 Z971 18),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u39 Z319 39),Z4056,(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3327⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1341,(R u78 Z2370 78),Z3617⟩,⟨Z724,(R u98 (R u65 Z1695 65) 98),Z2680,Z3859⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,Z1037,(R u39 Z2016 39),Z2972⟩,⟨⟨Z380,Z4091,Z380,Z380⟩,(R u32 Z1202 32),Z2250,Z3447⟩,⟨Z606,Z1447,(R Z2458 u64 64),Z3686⟩,⟨Z782,Z1780,(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4016,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1072,Z2057,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u1 Z426 1),(R Z4120 u43 43),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1242,(R Z2299 u61 61),Z3521⟩,⟨(R u78 Z645 78),(R (R Z1497 u95 95) u125 125),Z2537,Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z2783,Z3911⟩⟩,⟨⟨⟨Z283,Z4036,Z283,Z283⟩,(R u82 Z1119 82),Z2114,Z3222⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,Z2335,Z3564⟩,⟨Z670,(R u78 Z1545 78),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z924,Z1887,(R (R Z2880 u55 55) u64 64),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3961,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z937,Z1903,Z2898⟩,⟨⟨Z300,Z4042,Z300,Z300⟩,Z1130,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z518,Z4144,Z518,Z518⟩,(R u82 Z1316 82),Z2357,Z3579⟩,⟨(R u78 Z706 78),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u123 Z2629 123),Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3980,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R u39 Z1959 39),(R u123 Z2942 123)⟩,⟨⟨Z332,Z4061,Z332,Z332⟩,(R (R Z1181 u95 95) u119 119),(R u123 Z2210 123),Z3337⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2385 63),Z3633⟩,⟨Z742,(R u98 Z1735 98),Z2707,Z3866⟩⟩,⟨⟨⟨Z184,Z4003,Z184,Z184⟩,Z1046,Z2025,Z2997⟩,⟨⟨(R Z400 u80 80),Z4096,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1215,Z2262,Z3467⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R (R Z2483 u80 80) u111 111),Z3726⟩,⟨(R u32 Z787 32),Z1799,Z2757,Z3898⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4023 u43 43),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1082 18),Z2070,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1254,Z2311,Z3539⟩,⟨(R u78 Z651 78),(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),Z2795,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3965,(R u65 Z27 65),(R u65 Z27 65)⟩,Z948,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u39 Z309 39),Z4046,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3317⟩,⟨⟨(R Z536 u43 43),Z4148,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1325 82),(R u78 Z2362 78),Z3595⟩,⟨(R u78 Z717 78),(R u34 (R u1 Z1663 1) 34),(R u60 Z2652 60),Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),(R (R u39 Z1979 39) u55 55),(R u123 Z2954 123)⟩,⟨⟨(R Z348 u103 103),(R Z4082 u43 43),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u32 Z1190 32),(R u60 Z2235 60),Z3359⟩,⟨Z564,Z1381,(R u63 Z2398 63),Z3641⟩,⟨Z761,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4007,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1057,Z2031,(R Z3015 u124 124)⟩,⟨⟨(R Z405 u80 80),Z4102,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1229 u96 96),Z2276,Z3493⟩,⟨Z630,Z1478,(R (R Z2487 u80 80) u128 128),Z3745⟩,⟨Z830,(R u34 Z1810 34),Z2767,Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4027,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),(R Z2088 u43 43),Z3195⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1267,(R (R Z2326 u111 111) u125 125),Z3546⟩,⟨Z656,(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨(R u82 Z909 82),(R u39 Z1854 39),Z2804,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u98 Z1932 98),Z2920⟩,⟨⟨(R u39 Z316 39),Z4052,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1156,(R u98 Z2154 98),Z3323⟩,⟨⟨Z543,Z4154,Z543,Z543⟩,(R u82 Z1332 82),Z2367,Z3614⟩,⟨(R (R u78 Z721 78) u80 80),(R u98 (R u65 Z1689 65) 98),(R u60 Z2665 60),Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,Z2011,(R u60 Z2966 60)⟩,⟨⟨Z362,Z4088,Z362,Z362⟩,(R u32 Z1197 32),Z2241,Z3424⟩,⟨Z594,Z1423,Z2448,Z3665⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u39 Z1752 39),(R (R Z2747 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1065,Z2054,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z421 1),(R Z4117 u43 43),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,Z2285,Z3500⟩,⟨Z634,(R Z1494 u95 95),Z2512,Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z2779,Z3908⟩⟩,⟨⟨⟨Z244,Z4031,Z244,Z244⟩,(R u82 Z1109 82),Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z489,Z4135,Z489,Z489⟩,Z1280,Z2330,Z3559⟩,⟨Z660,(R u78 Z1534 78),Z2597,Z3805⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1868 39),Z2872,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3975,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u39 Z320 39),Z4057,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3328⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,Z1355,(R u78 Z2371 78),Z3618⟩,⟨Z725,(R u34 Z1723 34),Z2692,Z3860⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3998,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1038,(R u39 Z2017 39),(R u60 Z2977 60)⟩,⟨⟨Z383,Z4092,Z383,Z383⟩,Z1205,Z2253,Z3460⟩,⟨Z607,Z1452,(R Z2459 u64 64),Z3697⟩,⟨(R u32 Z783 32),Z1781,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4017,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1074,(R Z2058 u103 103),(R (R u123 Z3068 123) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4121 u43 43),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1245,(R Z2300 u61 61),Z3522⟩,⟨(R u78 Z646 78),(R Z1498 u125 125),Z2538,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z2787,Z3912⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4037,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u82 Z1120 82),Z2115,Z3223⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u18 Z1293 18),Z2341,Z3572⟩,⟨(R u78 Z702 78),(R u78 Z1546 78),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z926,Z1888,(R (R Z2881 u55 55) u64 64),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3962,(R u65 Z24 65),(R u65 Z24 65)⟩,Z938,(R Z1904 u103 103),Z2901⟩,⟨⟨Z302,Z4043,Z302,Z302⟩,Z1132,(R u34 Z2128 34),(R Z3228 u125 125)⟩,⟨⟨Z524,Z4145,Z524,Z524⟩,(R u82 Z1319 82),Z2358,Z3589⟩,⟨(R u78 Z707 78),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u123 Z2635 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),(R u39 Z1962 39),Z2948⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,Z1182,(R u123 Z2212 123),Z3339⟩,⟨Z556,(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2390 39) 63),Z3635⟩,⟨(R Z747 u31 31),(R u98 Z1736 98),Z2719,Z3868⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,Z1048,Z2026,Z2998⟩,⟨⟨(R Z401 u80 80),Z4097,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1218,Z2267,Z3488⟩,⟨(R Z616 u80 80),(R (R Z1470 u31 31) u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3733⟩,⟨(R u32 Z794 32),(R u34 Z1800 34),Z2761,Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4024,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),Z2074,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1256,(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨(R u78 Z652 78),(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),Z2799,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4047,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3318⟩,⟨⟨Z539,Z4151,Z539,Z539⟩,(R u82 Z1328 82),Z2363,Z3596⟩,⟨(R (R u78 Z718 78) u80 80),(R u34 (R u1 Z1666 1) 34),(R u60 Z2655 60),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R (R u39 Z1982 39) u55 55),Z2958⟩,⟨⟨(R Z349 u103 103),Z4083,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u32 Z1191 32),Z2236,Z3392⟩,⟨Z565,(R u123 Z1382 123),(R u63 (R u39 Z2402 39) 63),Z3642⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4008,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1058,Z2051,(R Z3017 u124 124)⟩,⟨⟨Z406,(R Z4114 u43 43),Z406,Z406⟩,(R Z1230 u96 96),Z2277,Z3495⟩,⟨Z631,Z1479,Z2488,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2768,Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2091,Z3197⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,Z1268,(R Z2327 u125 125),Z3547⟩,⟨Z657,(R Z1525 u14 14),(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨(R u82 Z910 82),(R u39 Z1855 39),Z2805,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,(R u98 Z1936 98),Z2921⟩,⟨⟨Z317,(R Z4054 u43 43),Z317,Z317⟩,Z1158,(R u98 Z2157 98),Z3324⟩,⟨⟨Z544,Z4155,Z544,Z544⟩,(R u82 Z1334 82),(R u78 Z2368 78),Z3615⟩,⟨(R u78 Z722 78),(R u98 (R u65 Z1692 65) 98),Z2670,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3995 u43 43),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R u39 Z2013 39),(R u60 Z2968 60)⟩,⟨⟨Z377,Z4089,Z377,Z377⟩,(R u32 Z1199 32),(R u60 Z2242 60),Z3428⟩,⟨Z595,Z1428,Z2453,Z3680⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u39 Z1765 39),(R (R Z2748 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4012,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1069,Z2055,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z423 1),(R Z4118 u43 43),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1239,Z2294,Z3505⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),Z2513,Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),Z2781,Z3909⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4033,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u82 Z1113 82),Z2109,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u78 Z497 78),Z4136,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1285,Z2331,Z3560⟩,⟨Z663,Z1535,Z2598,Z3806⟩,⟨Z917,Z1877,Z2875,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z997 82),(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z328,Z4058,Z328,Z328⟩,(R Z1178 u119 119),(R u98 Z2163 98),Z3331⟩,⟨⟨Z548,Z4161,Z548,Z548⟩,(R (R Z1362 u28 28) u31 31),(R u78 Z2374 78),Z3619⟩,⟨Z726,(R u34 (R Z1729 u2 2) 34),(R Z2697 u124 124),Z3861⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,Z1039,(R u39 Z2019 39),(R u60 Z2978 60)⟩,⟨⟨Z386,Z4093,Z386,Z386⟩,Z1211,Z2254,Z3462⟩,⟨(R Z612 u80 80),Z1453,(R Z2460 u64 64),Z3703⟩,⟨Z784,(R Z1793 u103 103),Z2753,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4018,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1075,(R Z2059 u103 103),(R u60 Z3085 60)⟩,⟨⟨(R u65 Z437 65),(R Z4123 u43 43),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1247,(R Z2302 u61 61),Z3524⟩,⟨(R u78 Z647 78),(R (R Z1499 u95 95) u125 125),Z2539,Z3773⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),Z2788,Z3913⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4039 u43 43),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u82 Z1121 82),Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u18 Z1297 18),Z2343,Z3574⟩,⟨(R u78 Z703 78),(R Z1548 u96 96),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z934,Z1898,(R (R Z2883 u55 55) u64 64),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3963,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z305,Z4044,Z305,Z305⟩,Z1135,(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,(R u82 Z1322 82),(R u78 Z2359 78),Z3591⟩,⟨(R u78 Z715 78),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2643 u119 119),Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u39 Z1965 39),(R u123 Z2952 123)⟩,⟨⟨Z340,Z4064,Z340,Z340⟩,(R u32 Z1184 32),(R Z2218 u111 111),Z3341⟩,⟨Z557,(R u123 Z1371 123),(R u63 Z2392 63),Z3637⟩,⟨(R Z748 u31 31),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z186,Z4005,Z186,Z186⟩,Z1051,Z2028,Z3010⟩,⟨⟨(R Z403 u80 80),Z4098,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1224,(R Z2270 u124 124),Z3489⟩,⟨(R Z617 u80 80),(R (R Z1471 u31 31) u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3735⟩,⟨(R u32 Z796 32),(R u34 Z1801 34),Z2762,Z3900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4025,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),Z2083,Z3177⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1260,(R Z2324 u111 111),Z3542⟩,⟨(R u78 Z653 78),Z1507,(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨(R u82 Z906 82),Z1850,Z2800,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3968,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z314,Z4049,Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3319⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,(R u82 Z1329 82),(R u78 Z2364 78),Z3602⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 (R u1 Z1668 1) 34),(R u60 Z2656 60),Z3837⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,(R (R u39 Z1983 39) u55 55),(R Z2963 u125 125)⟩,⟨⟨(R Z352 u103 103),Z4084,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1192,(R u60 Z2239 60),Z3395⟩,⟨Z572,(R u123 Z1383 123),Z2435,Z3644⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 (R Z1745 u66 66) 98),Z2736,Z3879⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,Z1063,Z2052,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z417 1),(R Z4115 u43 43),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1234 u96 96),Z2281,Z3496⟩,⟨Z632,Z1481,Z2499,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z2776,Z3905⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4029,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2094,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z469,Z4133,Z469,Z469⟩,Z1273,(R (R Z2328 u111 111) u125 125),Z3550⟩,⟨Z658,(R u78 Z1532 78),(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨(R u82 Z912 82),(R u39 Z1866 39),Z2859,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3973,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z970,(R u98 Z1937 98),Z2922⟩,⟨⟨(R u39 Z318 39),Z4055,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1167,(R u98 Z2158 98),Z3325⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,Z1337,Z2369,Z3616⟩,⟨(R (R u78 Z723 78) u80 80),(R u98 (R u65 Z1694 65) 98),Z2679,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u43 43),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1032,(R u39 Z2014 39),(R u60 Z2969 60)⟩,⟨⟨Z378,Z4090,Z378,Z378⟩,(R u32 Z1200 32),(R Z2245 u43 43),Z3445⟩,⟨Z601,(R (R Z1442 u96 96) u124 124),(R Z2456 u64 64),Z3684⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1770 u43 43),(R Z2749 u119 119),Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4015,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,Z2056,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z424 1),(R Z4119 u43 43),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1241,(R Z2297 u61 61),Z3517⟩,⟨(R Z643 u14 14),(R (R Z1496 u95 95) u125 125),Z2525,Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2782,Z3910⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4034,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u82 Z1115 82),Z2112,Z3220⟩,⟨⟨(R u78 Z498 78),Z4137,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1286,Z2332,Z3561⟩,⟨Z664,(R u78 Z1536 78),Z2610,Z3810⟩,⟨Z922,Z1886,Z2878,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z329,Z4059,Z329,Z329⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2199 123),Z3333⟩,⟨⟨Z550,Z4162,Z550,Z550⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u78 Z2375 78),Z3620⟩,⟨Z729,(R u98 Z1730 98),Z2700,Z3862⟩⟩,⟨⟨⟨Z175,Z4000,Z175,Z175⟩,Z1043,(R u39 Z2020 39),(R u60 Z2981 60)⟩,⟨⟨Z392,Z4094,Z392,Z392⟩,Z1212,Z2256,Z3463⟩,⟨(R Z613 u80 80),Z1455,Z2472,Z3704⟩,⟨(R u32 Z785 32),(R Z1794 u103 103),Z2755,Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),(R Z2060 u103 103),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,Z2307,Z3536⟩,⟨(R u78 Z648 78),Z1500,Z2541,Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),Z2793,Z3914⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4040,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1126,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z515,Z4142,Z515,Z515⟩,(R u18 Z1306 18),(R Z2354 u14 14),Z3575⟩,⟨(R u78 Z704 78),(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z935,(R Z1900 u103 103),(R (R Z2884 u55 55) u64 64),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
