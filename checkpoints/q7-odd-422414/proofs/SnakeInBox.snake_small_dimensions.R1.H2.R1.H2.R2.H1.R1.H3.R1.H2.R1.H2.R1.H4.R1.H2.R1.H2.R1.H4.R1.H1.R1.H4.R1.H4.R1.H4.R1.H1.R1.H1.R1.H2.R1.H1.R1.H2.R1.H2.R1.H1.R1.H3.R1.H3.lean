import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704342558) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 5436448843) (lf 203417436708914)) (node (node (lf 2080514063) (lf 126458870415456) (lf 2080514063) (lf 2080514063)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3473695)) (node (lf 30238650327059) (lf 12685090997) (lf 136903761928345) (lf 3440975)) (node (lf 103914386186389) (lf 103915929829532) (lf 15101304993) (lf 3416479))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 15906480269) (lf 136905641320629)) (node (lf 26940249612303) (lf 792729753094504590) (lf 16443482325) (lf 3326247)) (node (lf 963853893275631750) (lf 101717107957911) (lf 120960977617050) (lf 3539291)) (node (lf 18144022421519) (lf 5839069255) (lf 15638257863) (lf 102264245534736))) (node (node (node (lf 110512261243017) (lf 133053121708086) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 794705) (lf 16712016057)) (node (lf 1543675923) (lf 97318323159184) (lf 118761685926086) (lf 3424567)) (node (lf 7969822190145161576584) (lf 8120639541) (lf 105180088500219139439820828) (lf 3211625)) (node (lf 6509830175) (lf 5973286983) (lf 136355080093864) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 16241279043) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 63228026216531) (lf 3285391)) (node (lf 14161436819) (lf 133603213615283) (lf 66526963769369) (lf 3547567)) (node (lf 120407060603027) (lf 172627285393450) (lf 6510338079) (lf 3391859)) (node (lf 417827) (lf 6107537483) (lf 892973) (lf 123155772080156)))) (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 7315529805) (lf 16443662515)) (node (node (lf 3154239499) (lf 15435874405) (lf 3154239499) (lf 3154239499)) (lf 26941189316623) (lf 5973385299) (lf 3244321)) (node (lf 47830836371463) (lf 16443220149) (lf 51133398278171) (lf 3162451)) (node (lf 121508719763613) (lf 21475229728) (lf 16309379303) (lf 3383707))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 5436432399) (lf 136355885252788)) (node (lf 97316511015049) (lf 1450033) (lf 1761367) (lf 3326251)) (node (lf 84122774184073) (lf 101167352135846) (lf 1810525) (lf 3375457)) (node (lf 10551960966121102950414) (lf 5839052807) (lf 127558852591782) (lf 9664503824))) (node (node (node (lf 1006739467) (lf 119859250413626) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 6510223433) (lf 208914994790492)) (node (lf 3422773267) (lf 63225878454323) (lf 1777753) (lf 3211577)) (node (lf 50029859676187) (lf 66524279021593) (lf 121510733455517) (lf 3391851)) (node (lf 6509830173) (lf 7047159881) (lf 199018853261386) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 14362124374) (lf 13624500363) (lf 13624500363)) (lf 3288703019) (lf 102157552558725185994768402) (lf 3449251)) (node (lf 117108257235091) (lf 133603213598867) (lf 136903762043093) (lf 3260741)) (node (lf 120409073868947) (lf 103916399648939) (lf 778327) (lf 3342709)) (node (lf 1482925) (lf 7181262859) (lf 15906472108) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 15033172003) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 14832738507) (lf 8121131123)) (node (node (lf 3154370575) (lf 133056342933606) (lf 3154370575) (lf 3154370575)) (lf 1360113478899384334) (lf 7852499029) (lf 3195173)) (node (lf 100615582834835) (lf 31339772796967) (lf 12765570287955625000986) (lf 3424599)) (node (lf 6936696433977169445004) (lf 680003) (lf 860261) (lf 3506559))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 1504253957957566478) (lf 66527500640313)) (node (lf 114910844559501) (lf 3288719377) (lf 47834326425623) (lf 3457327)) (node (lf 119307280507017) (lf 100617260679318) (lf 6241869909) (lf 3514795)) (node (lf 18144022470673) (lf 118210990497927) (lf 7047274537) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 123159329734856) (lf 3129438)) (node (lf 10403094675) (lf 63225878437907) (lf 66526963769431) (lf 3522875)) (node (lf 50029859659795) (lf 101717107875993) (lf 1008927827197329612) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 13490512009) (lf 15906726091) (lf 10469228572))) (node (node (node (lf 112709673787531) (lf 136353804124246) (lf 112709673787531) (lf 112709673787531)) (lf 12684992683) (lf 133605092925651) (lf 3383707)) (node (lf 954862087250813074) (lf 1482805) (lf 123709622509721) (lf 3342663)) (node (lf 981886983818403986) (lf 103366643826858) (lf 53332555800609) (lf 3424633)) (node (lf 56628540153895) (lf 120410282221707) (lf 7047094321) (lf 12214255646)))) (node (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 15906513101) (lf 8121131093)) (node (node (lf 95667176464522) (lf 136355683172466) (lf 95667176464522) (lf 95667176464522)) (lf 97318524477583) (lf 16443416787) (lf 3326245)) (node (lf 118209782161559) (lf 1396146674501828630) (lf 121510733439131) (lf 3359067)) (node (lf 8117414157133615890572) (lf 1745097) (lf 196819561537606) (lf 9663922192))) (node (node (node (lf 110510650499207) (lf 123157516910646) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123400) (lf 6510223437) (lf 1693419987324829752)) (node (lf 7674638256168252850316) (lf 401425) (lf 12617996332616565440534) (lf 3277107)) (node (lf 6789122479188201341064) (lf 3825655833) (lf 6510321741) (lf 3457383)) (node (lf 2214846489) (lf 126457260597382) (lf 108807751456828358694338600) (lf 95667712540696))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 1728595) (lf 3187075)) (node (lf 12013723795) (lf 102816619602099) (lf 66526963769429) (lf 3440961)) (node (lf 85231410240267290920763402) (lf 136901614182553) (lf 1008927826794610844) (lf 3482023)) (node (lf 123705863905425) (lf 15638143177) (lf 893035) (lf 102265050841116))) (node (node (node (lf 774704907479523466) (lf 128657491050586) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906250925) (lf 133605361377491) (lf 3375389)) (node (lf 17044108140551) (lf 12416622771) (lf 123709622493337) (lf 3293515)) (node (lf 10478164982626875818004) (lf 102816283967642) (lf 12986944728738600452128) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 119860459298954) (lf 202317119488048) (lf 14630469662))))) (node (node (node (node (node (lf 548871) (lf 16241279006) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 6241755211) (lf 1666395641519685682)) (node (node (lf 3154255887) (lf 128657893703776) (lf 3154255887) (lf 3154255887)) (lf 1433647) (lf 1089988771796639890) (lf 3490079)) (node (lf 47830836371475) (lf 12416622741) (lf 9150593986187708924056) (lf 3457359)) (node (lf 121506572230805) (lf 3825606689) (lf 15101272273) (lf 3506557))) (node (node (node (lf 11208302727) (lf 119858445107246) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 8707854109071898132620) (lf 134706483601589)) (node (lf 79724190736521) (lf 96768768688270) (lf 14832803989) (lf 3162411)) (node (lf 963870385950048390) (lf 101717107859607) (lf 120960977551514) (lf 3244381)) (node (lf 17044242358287) (lf 6912811079) (lf 15638257831) (lf 117657408552976))) (node (node (node (lf 900812294115631238) (lf 136351656640566) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 6510223377) (lf 136904835801273)) (node (lf 1812127763) (lf 1466419) (lf 118761685926038) (lf 3473719)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 123709890978005) (lf 3309929)) (node (lf 18143888220177) (lf 7047028807) (lf 128108541313192) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (lf 1053937981860438154) (lf 50033618214931) (lf 3293443)) (node (lf 7748434236364146507923) (lf 102816619585683) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 102814874558603) (lf 172627285393434) (lf 6376087639) (lf 3424627)) (node (lf 10773348927599370633250) (lf 7181279307) (lf 130307900154029) (lf 10469810204)))) (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 5436448781) (lf 16309182643)) (node (node (lf 25840603750407) (lf 15704342629) (lf 25840603750407) (lf 25840603750407)) (lf 25841409253391) (lf 6241820755) (lf 3293473)) (node (lf 47832447049751) (lf 16443154581) (lf 51133398212635) (lf 3277139)) (node (lf 121506572181645) (lf 175925618933792) (lf 1917158) (lf 3408255))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 5436399631) (lf 2039929)) (node (lf 114908697059465) (lf 3288719405) (lf 48934106587207) (lf 3359023)) (node (lf 101715094462613) (lf 101167352135830) (lf 53332555817045) (lf 3408225)) (node (lf 10551960965571011592206) (lf 6912794631) (lf 1908841) (lf 126453501706256))) (node (node (node (lf 1812062219) (lf 123157785346106) (lf 1812062219) (lf 1812062219)) (lf 90067113590792198824411146) (lf 6510223377) (lf 25502318700)) (node (lf 5570256915) (lf 32439284424723) (lf 53332287348821) (lf 3359035)) (node (lf 50029725442067) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3441003)) (node (lf 2214797329) (lf 14027399367) (lf 199018853261354) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 126458199326806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 102158438002440724053245970) (lf 3482023)) (node (lf 117108525670547) (lf 837769598330101906) (lf 119311441764505) (lf 3293509)) (node (lf 120409073868939) (lf 103916399583387) (lf 6376054815) (lf 3252619)) (node (lf 12081004712) (lf 58829979607051) (lf 7315726417) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 819750800968704134) (lf 15906480331) (lf 66528306159669)) (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 1360112928808026126) (lf 7852433429) (lf 3227941)) (node (lf 118207768879251) (lf 31339772796951) (lf 12765570287955624935450) (lf 3490135)) (node (lf 8117288054694580748428) (lf 630857) (lf 893029) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 12214362166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 1504253957957533710) (lf 1693419988130267224)) (node (lf 114910844559497) (lf 3288702993) (lf 12617996333166656897094) (lf 3506479)) (node (lf 119307280490633) (lf 1515577) (lf 6241869901) (lf 3539297)) (node (lf 2214846493) (lf 127007083520135) (lf 66527500755017) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 114912656949392) (lf 2040033)) (node (lf 12013707411) (lf 92484965266054652776169490) (lf 53332287348761) (lf 3350935)) (node (lf 32437673615371) (lf 136901614297257) (lf 1008927827197329564) (lf 3375473)) (node (lf 88521223381137) (lf 14564335817) (lf 15772246187) (lf 10469269532))) (node (node (node (lf 95118293082253) (lf 123159932829786) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 118211795902611) (lf 3211543)) (node (lf 954862087519248530) (lf 3825639475) (lf 136903762043081) (lf 3162443)) (node (lf 981886983818403978) (lf 103366643826842) (lf 53332555735073) (lf 3449251)) (node (lf 30239724199943) (lf 129206375243915) (lf 202317388120144) (lf 12482723870)))) (node (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 14027432077) (lf 8121131061)) (node (lf 95667176464518) (lf 96218744414351) (lf 14295916693) (lf 3162407)) (node (lf 118209782145171) (lf 1396146674501730326) (lf 121510733373595) (lf 3391835)) (node (lf 18144022454295) (lf 1745101) (lf 196819561537574) (lf 9663963152))) (node (node (node (lf 110511187370119) (lf 12214640694) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 663629) (lf 16712114393)) (node (lf 7674638256168252850312) (lf 97318524526737) (lf 119311441748119) (lf 3309875)) (node (lf 7969714099905612644488) (lf 8120639543) (lf 6510321693) (lf 3506535)) (node (lf 53328528793625) (lf 126458200121478) (lf 136904835915977) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 50033618231379) (lf 3195139)) (node (lf 14161207443) (lf 100617462112403) (lf 53332287332377) (lf 3473729)) (node (lf 85232590831888008332066826) (lf 1116994424628740264) (lf 6510338139) (lf 3506545)) (node (lf 123156108116120) (lf 15638012041) (lf 7315742765) (lf 10469531676))) (node (node (node (lf 918828892453707914) (lf 133055537627226) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992653) (lf 120410953375891) (lf 3490077)) (node (lf 30238650343447) (lf 12685058227) (lf 136903762026649) (lf 3342667)) (node (lf 10478164982626875817996) (lf 103916399665309) (lf 12986944728738332016672) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 128656552321162) (lf 1990771) (lf 15033171998))))) (node (node (node (node (node (lf 155659) (lf 16643981342) (lf 155659) (lf 155659)) (lf 100616656707719) (lf 7315497035) (lf 203417369329714)) (node (node (lf 25840603750411) (lf 133055940280416) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 1089990970819895442) (lf 3522847)) (node (lf 47832446984211) (lf 16443187381) (lf 1794139) (lf 3490127)) (node (lf 103914386186381) (lf 21475295280) (lf 15101272225) (lf 3539325))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 5436432455) (lf 136355885498548)) (node (lf 114908697059469) (lf 96768768655502) (lf 16443416725) (lf 3244331)) (node (lf 1253401) (lf 100617327796375) (lf 990912328639266970) (lf 3293533)) (node (lf 10551960966121102983190) (lf 56630687899719) (lf 128108608413863) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 663569) (lf 1121530463204868280)) (node (lf 3422740499) (lf 32439284441139) (lf 118761685827734) (lf 3506487)) (node (lf 1269787) (lf 8120639529) (lf 123709890977997) (lf 3342697)) (node (lf 2214830105) (lf 5973352521) (lf 136355079848104) (lf 123155503644696))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 1053944578930204810) (lf 63227757748243) (lf 3326211)) (node (lf 86321931657363) (lf 133603213631667) (lf 103972048137830297449857048) (lf 3195205)) (node (lf 120407060603019) (lf 172627285327898) (lf 778331) (lf 3539315)) (node (lf 1417385) (lf 7181393995) (lf 15906717900) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 7315628109) (lf 134156727763122)) (node (node (lf 2080497671) (lf 16241279077) (lf 2080497671) (lf 2080497671)) (lf 1360113478899417126) (lf 6241853525) (lf 3326241)) (node (lf 47832446984199) (lf 9002857885867424759956) (lf 50033349713947) (lf 3342675)) (node (lf 121508719730837) (lf 581699) (lf 1982694) (lf 3441023))) (node (node (node (lf 11208417415) (lf 133052584837166) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 5033746447) (lf 66528306077785)) (node (lf 97317584773263) (lf 3288719401) (lf 48934106587159) (lf 3408175)) (node (lf 119307280507029) (lf 828762948696850582) (lf 53332555817037) (lf 3440993)) (node (lf 1318945) (lf 98531217821732469624815622) (lf 8121032807) (lf 128652524994576))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 90068884478223274941366282) (lf 123709085556881) (lf 25502318684)) (node (lf 5570453523) (lf 63225878470707) (lf 66526426882133) (lf 3391803)) (node (lf 50031738724379) (lf 101717107974297) (lf 123709890928797) (lf 3457387)) (node (lf 6509830169) (lf 14564270279) (lf 1630362445917274154) (lf 133051108442136))) (node (node (node (lf 86321394720907) (lf 128657222615126) (lf 86321394720907) (lf 86321394720907)) (lf 7315267629) (lf 102158438020455122562727954) (lf 3514795)) (node (lf 99516339658901) (lf 1089971177462849682) (lf 123709622509769) (lf 3342661)) (node (lf 837755303000948874) (lf 102816351084699) (lf 778271) (lf 3375481)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 7315726385) (lf 286750)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 1035923583082487942) (lf 13758980237) (lf 7852679253)) (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 97318524510375) (lf 14564368595) (lf 3260709)) (node (lf 100615582834823) (lf 31339772698647) (lf 12765570287405265141786) (lf 3211609)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 958565) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 1504253957554880526) (lf 1693419988130267192)) (node (lf 6493974569610265067656) (lf 401453) (lf 12617996333166656897046) (lf 3522863)) (node (lf 119309428007061) (lf 3825655861) (lf 6241869853) (lf 3359079)) (node (lf 53328528793629) (lf 127008023044231) (lf 8121032777) (lf 10200793112))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 129204361732267) (lf 123159329734800) (lf 2031840)) (node (lf 14161191059) (lf 92487031301390908245950482) (lf 66526426882121) (lf 3375425)) (node (lf 50029859659787) (lf 136901614297241) (lf 1008927827197264028) (lf 3408241)) (node (lf 123705863938201) (lf 15638077641) (lf 129758144315562) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 14630559834) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 133605361361107) (lf 3244315)) (node (lf 1237015) (lf 7852171315) (lf 119311441666201) (lf 3195211)) (node (lf 981886983751221386) (lf 103366643761306) (lf 12986944728738600517712) (lf 3506553)) (node (lf 56628540203047) (lf 129207314768011) (lf 202317388120112) (lf 548894)))) (node (node (node (node (lf 4765048839) (lf 102266258800686) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 15906611405) (lf 112434528969722038816768052)) (node (lf 95667109314694) (lf 792729753094504590) (lf 14832836821) (lf 3211559)) (node (lf 118209782145159) (lf 1396146124410372118) (lf 120410684874907) (lf 3473755)) (node (lf 18144022454287) (lf 14228750536) (lf 1612345848116068390) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 6510223433) (lf 16712114361)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 119311441649815) (lf 3326259)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 6241820701) (lf 3539303)) (node (lf 2214846481) (lf 1646665) (lf 136904835915945) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 15435874371) (lf 13624254603) (lf 13624254603)) (lf 129205167055019) (lf 63227757764691) (lf 3227907)) (node (lf 12013756563) (lf 133602945179827) (lf 66526963769417) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 1116994424494424216) (lf 6510338135) (lf 3539313)) (node (lf 319523) (lf 8560262142083443769480) (lf 7315742765) (lf 117658213859356))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 133605092909203) (lf 3359007)) (node (lf 47830836387863) (lf 12148170901) (lf 123709622395033) (lf 3359055)) (node (lf 103914654638235) (lf 103916399599773) (lf 15101305049) (lf 3375485)) (node (lf 88859811120682653817520134) (lf 128657491845258) (lf 64329148424243) (lf 827422))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677319203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 6241787981) (lf 16443662547)) (node (node (lf 2080497675) (lf 136354475212896) (lf 2080497675) (lf 2080497675)) (lf 26941189349391) (lf 1744981) (lf 3178785)) (node (lf 30238650327047) (lf 12685058197) (lf 51133398278219) (lf 3539279)) (node (lf 121508719730843) (lf 21475295264) (lf 1013430876934635680) (lf 3359103))) (node (node (node (lf 10134610055) (lf 11677769774) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 6376005707) (lf 134706416484532)) (node (lf 88520417992841) (lf 96218677297294) (lf 9003002018649834406036) (lf 3309867)) (node (lf 48930482233367) (lf 828762948696850582) (lf 120410617757850) (lf 3318163)) (node (lf 10551960966121102983182) (lf 6912925767) (lf 15503777959) (lf 123154966773776))) (node (node (node (lf 1138699) (lf 117660227125306) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 6510223437) (lf 7852630109)) (node (lf 5570224147) (lf 63225610018867) (lf 118211594469526) (lf 3522871)) (node (lf 32437673631771) (lf 8120639513) (lf 123709890977949) (lf 3359083)) (node (lf 2214830097) (lf 7047094345) (lf 1925227) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 123159664394326) (lf 13624369291) (lf 13624369291)) (lf 1417261) (lf 63228026183699) (lf 3350935)) (node (lf 99516071190675) (lf 133602945163411) (lf 123709622509781) (lf 3227973)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 6376087583) (lf 3309941)) (node (lf 1482921) (lf 6107521035) (lf 15906717868) (lf 128653330300956)))) (node (node (node (node (lf 9799024774) (lf 14630469667) (lf 9799024774) (lf 9799024774)) (lf 127005338427527) (lf 14027432139) (lf 2007157)) (node (node (lf 3154239495) (lf 16643981413) (lf 3154239495) (lf 3154239495)) (lf 1360113478899417102) (lf 7852466261) (lf 3178789)) (node (lf 84023517546404981246148614) (lf 1499191) (lf 12765570287955625001034) (lf 3359063)) (node (lf 121508719730829) (lf 614467) (lf 1982698) (lf 3473791))) (node (node (node (lf 13355901063) (lf 136351119769646) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 1504253957957566534) (lf 66528306077753)) (node (lf 114908697043081) (lf 401455) (lf 48934106488855) (lf 3440943)) (node (lf 101715094462601) (lf 101167352037526) (lf 6510321755) (lf 3490145)) (node (lf 18144022470681) (lf 127008023060679) (lf 7047274569) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 123709085524113) (lf 25502253148)) (node (lf 10134659219) (lf 63225610002451) (lf 53332287348809) (lf 3506491)) (node (lf 32437673615379) (lf 136901614297269) (lf 123709890863261) (lf 3539307)) (node (lf 6509830161) (lf 15638012103) (lf 199018785882154) (lf 136349643374616))) (node (node (node (lf 95117487743115) (lf 133055269191766) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 120410953392339) (lf 3547567)) (node (lf 117108525703317) (lf 1089973376486105234) (lf 136904298930391) (lf 3162439)) (node (lf 981870491076804746) (lf 846779546229620890) (lf 1843297) (lf 3408249)) (node (lf 30239724216359) (lf 129207314784459) (lf 7315529777) (lf 11677319198)))) (node (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 1035927981128999046) (lf 14832771277) (lf 7852679221)) (node (node (lf 79174434898054) (lf 136355146301546) (lf 79174434898054) (lf 79174434898054)) (lf 97318524510351) (lf 14832804051) (lf 3309861)) (node (lf 118207768879239) (lf 1396146674501828646) (lf 121510733439179) (lf 3342681)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1892455) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 119858981978166) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 1712209) (lf 1693419988130136120)) (node (lf 7674566190327676371080) (lf 401449) (lf 12617996333166656798742) (lf 3162419)) (node (lf 119309428007049) (lf 3825655849) (lf 6510321749) (lf 3424615)) (node (lf 18144022437905) (lf 117661167575174) (lf 8121032745) (lf 10200834072))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 123159329702032) (lf 3162371)) (node (lf 10403111059) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3408193)) (node (lf 50031738740763) (lf 136901614280857) (lf 995415378645057692) (lf 3457393)) (node (lf 123705863938193) (lf 14027399305) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 112711552868493) (lf 126458467762266) (lf 112711552868493) (lf 112711552868493)) (lf 11879686285) (lf 120410819158163) (lf 3277083)) (node (lf 17044108140563) (lf 7852204085) (lf 136903762043033) (lf 3244363)) (node (lf 1286173) (lf 846779546229620890) (lf 12986944728738600517664) (lf 3539321)) (node (lf 56628540137479) (lf 128657491853515) (lf 202317387923504) (lf 14362001438)))) (node (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 14832738445) (lf 136905641320661)) (node (lf 1187857) (lf 96768768688294) (lf 16443449557) (lf 3309863)) (node (lf 819738705199775878) (lf 101717107957927) (lf 120960977617098) (lf 3490139)) (node (lf 52229017165851) (lf 1630279) (lf 196819494158374) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 663625) (lf 16712016089)) (node (lf 1204243) (lf 97318457409704) (lf 118211661586583) (lf 3359031)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 6241755165) (lf 3178857)) (node (lf 53328528793617) (lf 5436416071) (lf 136904835670185) (lf 10201096216))) (node (node (node (lf 10403045515) (lf 15704342595) (lf 10403045515) (lf 10403045515)) (lf 129204361715851) (lf 63228026200147) (lf 3260675)) (node (lf 14161240211) (lf 102816485367955) (lf 53332287234073) (lf 3522881)) (node (lf 102814874558611) (lf 1531963) (lf 794719) (lf 3359091)) (node (lf 352291) (lf 1663051) (lf 893005) (lf 119857237147676))) (node (node (node (lf 1140973575) (lf 15033213024) (lf 1140973575) (lf 1140973575)) (lf 15906218125) (lf 133605361344659) (lf 3408159)) (node (lf 47832447000599) (lf 16443154611) (lf 136904298930329) (lf 3408207)) (node (lf 121506840682651) (lf 103916332548268) (lf 15101305041) (lf 3391869)) (node (lf 100617059377319) (lf 1679437) (lf 203417436708946) (lf 15435874334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7244dc4790981 0x10ba44ec2b9055e 0x166244fc4410abe 0x7742cd48a1871a) (w 0x22961e9839c9147 0x1cd2453c89d0bf1 0x1e2433e48a98f12 0x694455c6d50cfb)) (q (w 0x22be3b986ae915b 0xe22458c7890da9 0x55c0d248b39156 0x1b7e33786de916b) (w 0x1a0c1c5866d0db9 0x22e63b98770916f 0x55c42546d98db2 0x22f627a839c9177))) (q (q (w 0x1cb245fc7890d55 0x15ea396c7710ee6 0x18ca3b8c1c10ac2 0x55c42748c18b5a) (w 0x19f439448c390ee 0x19c43c38650918b 0x23263c48728918f 0x1ca4465c7890f0d)) (q (w 0x15ec467c651119b 0x234e454876c91a3 0x1ce2365c7890d95 0x235e2cf88d58cd6) (w 0x194446cc8cb0ed9 0x23763b6863491b7 0xcaa46fc8b10d55 0x1e243a948e18666)))) (q (q (q (w 0x2396211839c91c7 0x239e08882e70655 0x23a617385a70661 0xa9a475c66f0d09) (w 0xb9419548ed84ba 0x23c645f875291df 0xe2a479c2e506e1 0x1e4432848f5855e)) (q (w 0x1944337879291ef 0x9743f948f98d0a 0x3d419548fb8fde 0x167c0f6833091fb) (w 0x240608b84c491ff 0x229a481c157034d 0x91414748a78b5a 0x7040de87a6920b))) (q (q (w 0x18c631885f8920f 0x3a484c20f0b51 0x1de435b490b85d2 0x78c16a868f0d6f) (w 0x243e19d8316921b 0x192a488c3050c51 0x8c02249138c36 0xf2c1e984c4922b)) (q (w 0x24664718734922f 0x246e15180630ba9 0x247633886d5070d 0xbe417546ab8d56) (w 0x247e36586d485d7 0x1dac373492186c2 0x1c8e2a083950e46 0x1cba491c6710ef9))))) (q (q (q (q (w 0x249e36e89258e62 0x1d6438149298af2 0x1c1639887049257 0x19a436046b38d66) (w 0x24be4628578925b 0x24c63bf87810dad 0x24ce0b08165001d 0x1b3238cc7890e31)) (q (w 0x24de33f89358f02 0x3a49cc9331091 0x24e449dc15f02c6 0x24f638c877c9273) (w 0xe5449fc6670dd9 0x1e3432849418d32 0x22f627588bc9287 0xa444a2c66b0d61))) (q (q (w 0x340b849478db6 0x15a43fb417182e6 0x1e2435f41738ada 0x252e36c86369293) (w 0xd8a4a4c9490da9 0x19b4362494d8586 0x253e3b987108d8b 0xc724a8c7890e1d)) (q (w 0x1e3a362c6830d8a 0x194435889538eb2 0x19bc35a46b18522 0x255612982a28d6b) (w 0x255e41a833b10e1 0x210a4acc20d0661 0x256e41c883509a2 0x1a0a4aec7810efd)))) (q (q (q (w 0xcec443466d8cda 0x1dec34846839072 0x1ae2364c1e30d92 0x198634a82d70cc2) (w 0x1a6234ac6e30729 0xa9a333c1e30cce 0x37418f800f00be 0x1a66128837506e2)) (q (w 0x257e1b9806506e1 0x130a4b0c9270711 0x97414f496388f6 0x259e12e85d492cb) (w 0x15e24a3c9470711 0x1e2437e49698aba 0x10cc4b6c72912d7 0x25c63c0871a92df))) (q (q (w 0x1a024b9c7370b39 0x19a44b949759256 0x22be45786c092e7 0xc1c251818d01e5) (w 0x25e62b687ee92ef 0xa9a4bdc20d0b51 0x118443b497d841a 0x22c43c3497f9122)) (q (w 0x16724c0c6510712 0x15b440249838b5a 0x22de45b81a8930b 0xd2e44786c90695) (w 0x64a364c2fd01e5 0x52443949878a96 0x96c15149898fc2 0x263623984c29317)))))) (q (q (q (q (q (w 0x51c3f2498f89d6 0x1e424c8c84f0ffe 0x23e40d449938e62 0x444171832a932b) (w 0x26663358756932f 0x17542c7499b8bf2 0x1344417499d80ce 0x14d4439499f9042)) (q (w 0x9f42ea49a18fc2 0x10642f449a384e2 0x269e3c48746934b 0x1fea4d4c4590a4d) (w 0x1dcc3b149ab8ada 0x16c03080b48ec7 0x26be3c4875e935b 0x22c43a349b18daa))) (q (q (w 0x7940f4835a8e8f 0x26ce49883869163 0x1d7a4dac9a70ef9 0x8d41ee49239246) (w 0xbe41808372936f 0x1dbe4ae876e9373 0x26ee1c3891f06c5 0x195a457c8af0525)) (q (w 0x1c34789bd8ef2 0x8fc12389bf83c6 0x270e30888049383 0x26aa3b0c7810ec1) (w 0x7b42cf49ab8abe 0x271e0c08138938b 0xe224e4c33b112d 0xc9a4e5c28f11be)))) (q (q (q (w 0x195c00349cd8586 0x25743aa46578cb2 0x1d5630886028cb3 0x1ab2132c26f04c9) (w 0x125c2ac49cf8f02 0xce419d87ce93a3 0x275619d881a93a7 0x167a337c66f0da1)) (q (w 0x1b2c3be49d783ea 0x1b0e33586c293b3 0x17e437ec8e30df9 0x19ae33586da91c7) (w 0x1d5a4edc23b054d 0x252418c466b8cd6 0x16ac1ee4949870e 0x277e0b4852093bb))) (q (q (w 0xa8a3a6c7590e99 0xa8a4f0c27104ea 0x1b0c39c49e3844a 0x279616683628d87) (w 0xd824f3c7810e91 0x23c414749e98cde 0x1d264e7874891e3 0xb0c33486c1062d)) (q (w 0x1b063bc87088cd3 0x8e2379c7790de5 0x193a384c3d1079e 0x8ec1bc49cf8bb2) (w 0x27b64a8875293d7 0x17da4f7c4790a4d 0x1dcc39b49f18bb2 0x27d62a2839c93e7))))) (q (q (q (q (w 0x27de0168031098d 0x130a4fcc49d0739 0x104429049fb879a 0x27fe0f482c093fb) (w 0x280627384ed0739 0x17fa501c1e506b9 0x27d23afc6710ebe 0x135c31b4a058a86)) (q (w 0x1674361831a940f 0x1b0e3a685cc8b3b 0x282619582270429 0x1df43274a0b8662) (w 0x1b8a338c671141b 0x1b8e1ca8007137a 0xb2e16282cb137d 0xde24dec2e50661))) (q (q (w 0x25040f14a0f85ca 0x284630d86191283 0x208a509c5691041 0x209250ac8210ac6) (w 0xf341db4a178abe 0x286e4b085769433 0x154e2a9839b0aa9 0x130a2aac7310eb5)) (q (w 0x22f44804a1d88f2 0x16241d388289203 0x27ee4fd84c6943f 0x2272330c66103c5) (w 0x149a510c2a90546 0x3f40d249fd93fa 0x169c2c64a238ad6 0x289e16d832a944b)))) (q (q (q (w 0x18da514c7810cfd 0x1844515c65111b2 0x28be4678576945b 0x143c518c9710f15) (w 0x156c2978a338ca2 0xf841f386e2946b 0xf541e585a8946f 0x147c03383fa9473)) (q (w 0x252c1c34a3b8a42 0x12fc25e84a69297 0x28f62ec85c8897f 0x28fe01283d10089) (w 0x1b8a514ca290e35 0x7e2520c46308b6 0x290e2cf85990b62 0x291627e84f90739))) (q (q (w 0x291e1f281490a25 0x80c007825303d5 0x23142bd4253841e 0x20422181a7118b) (w 0x292e0a381a49493 0x29363ca81b10f65 0x2f405c801f0089 0x278e4f182a6949f)) (q (w 0x29463dc83470c71 0x17d22aac5550e5d 0xbdc1c34a53856e 0x17ca52bc64b14ab) (w 0x17da52cc5af0892 0x16dc5294a5b8882 0x29762b78a1694a7 0x297452fc4410af1))))))) (q (q (q (q (q (q (w 0xb0c3064a5d8e52 0x692531c60f14c3 0x11042f948c5918a 0x299e036806a94cb) (w 0x28ba534c261141d 0x264c3894a6b8a5e 0x29b625b89938ca2 0x15da537c8f91169)) (q (w 0x1e2c3284a718e56 0x29d629d8a2e94e7 0x29de1028351065d 0x19443bf87810f15) (w 0xe5253cc6490eff 0x1db446046ed8dda 0x29ee32887870f12 0x1ce632889530e71))) (q (q (w 0x1ee24a9c5ad0b32 0x234c31c4a7d8232 0x234e41485ad0b32 0x1ee42b281cd14d5) (w 0x29fe50084eb104a 0x2a061cd84c10992 0x14bc32888cb14b9 0x1e1a465c7ef0382)) (q (w 0x14bc338c6510ce2 0x15d2541c5650bae 0x194429787871192 0x2092464c4410aca) (w 0x2a1e5418a858ca6 0x2a262f989190b31 0x29b2545c7310e25 0x14d43ea4a6d8216)))) (q (q (q (w 0x2a3e3c78650951b 0x254c4144a918eb2 0x254e2b289529527 0x7642c385291419) (w 0x17cc21b84450f3a 0x166439a87890ea6 0x254a39ac4c90b5a 0x2a1c4a9c82f074e)) (q (w 0x208c1dc8a811042 0x19bc3c94a819052 0x13021b3c65106ce 0x27643274a878772) (w 0x3c0b5881d06c6 0x18340a282c301ba 0x149c28f85290942 0x29ca4ecc5d71502))) (q (q (w 0x1dfc3254a818f02 0x27662e889d8952b 0x1b1a54bc6df070d 0xc643c986c78dc2) (w 0x3fc19e8a998ca2 0x130401784c29537 0x2a741cd8a7e953b 0x191253fca9d0992)) (q (w 0x2a0c4124a9f86aa 0xe9c5494aa19046 0x2a963298aa3905e 0x29fc4108a151542) (w 0x29fe41489d91046 0x275432888d90c69 0x1cc43c1864e9543 0x7242bb8aa78e5e))))) (q (q (q (q (w 0x20942ae87d50bae 0xc6408587ee9553 0xccc1aa86bf1036 0x170c52e86450f12) (w 0x1f542f481e50392 0x267c26987b90586 0x2a7430688211552 0x150c24e84a1104a)) (q (w 0xe6c28f85290a92 0x17462e88a7f13b2 0x1afe2f985550ae9 0x17424ecc6c70639) (w 0x2a7454345d18b12 0xaa405c879c94bb 0x28603e80a1035a 0x13241d384c31041))) (q (q (w 0x1db439b86390b32 0x1e3407a87890ee6 0x27543288a990f0e 0x1fba53fc5ad1036) (w 0x1b84368836302ae 0xb9440e86510f26 0xb0c329882f14fe 0x2a0c41285651052)) (q (w 0x16b43078aa094ff 0xcac0168214950f 0x79c54382158652 0x194c41789110c52) (w 0x20a42b28a7f0c1a 0x244654188250ba2 0x104c488851f1045 0x16242e8839d083a)))) (q (q (q (w 0x24462eb86708ba3 0x15e453fc1c10fdd 0x1d5e54887569507 0x27b42594a878be6) (w 0x27b622083a70be6 0x27b2550c55b1195 0x27b6417899f0b5a 0x2092554c3a70965)) (q (w 0x2842194aa19542 0x1d4c380857b0bee 0x1c443c487730e52 0x11042ae84b30e1e) (w 0x1c3e30385d08143 0x1fbc555c10b0349 0x15c43c986e10d0a 0x157440d89110ca2))) (q (q (w 0x28420e8523028a 0x10642108413074e 0x209423c88211052 0x11d41ce85d708b2) (w 0x2a7c2e88aa11046 0x134c3dc84c90e1e 0x11640508a890b56 0x10642108441074e)) (q (w 0x208423a839d104a 0x1744550882308f2 0x15744f685d71052 0x2a8441184791042) (w 0x174422c85d7104a 0x1a1632980a19052 0xd1c387c8db0c71 0x236e26484f10f72)))))) (q (q (q (q (q (w 0xd1c488c1d90f71 0x17d431c89ed913a 0x2a3254fc7530eda 0x17d444e8a0d03ae) (w 0x19443c387890ea6 0x208c2b288db0b0e 0x236e41485ad08f2 0x1c4c398873b0b31)) (q (w 0x1c4e1d385ad0966 0x7643ce84451511 0x132426b85870f72 0x208450983a70e26) (w 0x175c20e841911b6 0x16b405085d108b2 0x1c4e4148685105e 0x236e2598951153d))) (q (q (w 0x236c26b87350f71 0x20842d68587074e 0x125c23a8471142a 0x20bc389839d092a) (w 0x116441480a10d0a 0x2a22050c5d70ba2 0x20840508437074e 0x16b4389839d08e2)) (q (w 0x1a1441785d10bae 0x16b42cc40a19052 0x1a16116832e8ba3 0xe52389c0db0655) (w 0x2a0436646e78dce 0x28239ac3650d9b 0x233c2ba40a18b12 0x297426488c891b7)))) (q (q (q (w 0x15bc50b86509193 0x15d439787310f22 0x285c52e84410992 0x208c1f7851f0a52) (w 0x1e461ce856f1192 0x1e4441284ef14b9 0x28dc08284b88f23 0xf9c2cf81f71482)) (q (w 0x15d444f84cf0996 0x1ca438887370e06 0x1e3c3c487730eb2 0xe9c2ae87870f1a) (w 0x207c388c6510882 0xe741ff8827100e 0x20842ae881b1052 0xd405b48c98a5e))) (q (q (w 0x25a40da87ee9503 0x19443c387890e52 0x14a42a587d50882 0x232441183ef0a3e) (w 0x2a14410839d0aba 0x151428f48c98f22 0x2a26411896987de 0x1a7c52180150b3d)) (q (w 0x132c1ca86eb0e4e 0x1c0c2ba8433099e 0x1dcc3ac87290e6e 0x1e1c3c6878f0f12) (w 0x15744138807103e 0x170a521c441074e 0x290c3284a8d8456 0x1574187882907fe))))) (q (q (q (q (w 0x194254fc52f1042 0x14a452188210aba 0x2a7c41183ef0a3e 0x1e44410839d07fe) (w 0x1e46464830f1052 0x2a12464c2dd0c19 0x1c4440d47918f22 0x1c464138807103e)) (q (w 0xe52521c1570a25 0x1c9c1d186eb8dd6 0x87c0f186970b32 0x18e42fc86190c36) (w 0x1dd439d875b1182 0x15d42f0872f0e62 0x1afe22085ad0d7e 0x208c397c3ef0a3d))) (q (q (w 0x132435f85290a5e 0x207c4128a1714ba 0xffc4148827100e 0x1cee3c8882f073a) (w 0x19423adc3470f71 0x236431c47758ace 0x234a46cc33d0eea 0x1a82469c82f068e)) (q (w 0xd240fc8395127e 0x230431c859b0c32 0x1e243b9876d0e6e 0x23643ba87870f1a) (w 0x209c403881f0fde 0xe8c1d5882f0b5a 0x1ee4544882911a6 0x1cec52e84c909e2)))) (q (q (q (w 0xd263c8839d07fe 0x20843c889531051 0x267c35f46a18692 0x14a42a288251426) (w 0x1a8441183ef0a3e 0x209c403881f0692 0x20bc1ce83ff1052 0x7141c343498f22)) (q (w 0x1cb431946a1868e 0x1cb64b7857a8d7f 0x1c7a39dc4e914b9 0xf84388471f8e62) (w 0x207417283a7113e 0x2842ea823b06c2 0x1b44412852f0586 0x1d6438187930dc2))) (q (q (w 0x20a441086510f1e 0x2832368c505142a 0x15e425585990bd6 0x1e1c3c48729145e) (w 0x19443c687730e6e 0x1b441ef850f14fe 0x19443c587810e36 0x141450a88250a5e)) (q (w 0x1cec32988291042 0x17ae1a4861f0c1a 0x2072368c16b0a4d 0x8ec0a2836d06ce) (w 0x1b8616185d50a4e 0xe9c44f8a910e05 0x187c30686e107be 0x209439d88210aba)))))))) (q (q (q (q (q (q (q (w 0x2842f588230ca6 0xc62050c3491052 0x3bc25345eb8216 0x1c462738a5c8dc3) (w 0x20a238dca171426 0x1cde05088211546 0x29f239dc6cd06c5 0xe1a3b9c9d5068e)) (q (w 0x24743c346d98db2 0xd1c0e687818ca2 0xe6c52e88bd0f72 0x1c4441280a1105e) (w 0xd2438d83490e6e 0x1dd446685788143 0x28c428843498a5e 0xe9c217471b8ca2))) (q (q (w 0x1dd61d3889e8e6f 0x69a050c5890141 0xe7c21947878102 0x3d43ac84c50e06) (w 0x1c0e32889950f1e 0x20ba3acc3390715 0x20a23c4c6531526 0x1e2e50a8821154a)) (q (w 0x1b223c6c2291229 0x77c12646c981a6 0xeb61c683ac849b 0x93a1f6c38f07d9) (w 0x16442dc424f83be 0x18762ca861c8b73 0xb5216bc1e105ad 0x78416942d583c2)))) (q (q (q (w 0x7e60ee81f885a7 0x11a2236c39108d9 0xe4423544698722 0x92e0ef824a88d7) (w 0x7ea0fec1dd03f9 0x44c4c741fb83ba 0x1e462b388b48f1f 0x243240ec11514ed)) (q (w 0x20641a548b583c2 0x23360ef89c08697 0x2922469c38f146d 0x156c53548d98ada) (w 0x24561c88a40921b 0xd22462c5611189 0x198c00343498ac2 0x199633280068cc7))) (q (q (w 0x1a32dc65b000d 0x197c003465d8cba 0x197e34781e2800f 0x78a347c69103c5) (w 0x1a5c0f146918d26 0x1a4e372839483c7 0x19421cac6e90729 0x1cc433d46518f26)) (q (w 0x1a5e3bc86ee8cf7 0x1a8a34dc7790d35 0x1dec37a46a38ef2 0x196e3bd865a8dcb) (w 0x1a4a347c77b0d1d 0x1dac32e46938ef6 0x1a463b586908cbb 0x1a373c76b0dcd))))) (q (q (q (q (w 0x1d441ca40078ea2 0x1a2e393868a872b 0x1c92374c7270df1 0x1c9c33146ef8e4e) (w 0x1bae39386ea8cc7 0x1aa2346c6d30d19 0x1b4c35e46a98da6 0x199636986648d7b)) (q (w 0x2672369c56b1555 0x6fc46c46f580ca 0x1be62b58a6c837f 0xe7423884750f15) (w 0x133437547258142 0x1134453472789aa 0x52c4694731886e 0x153c28785110faa))) (q (q (w 0x52e40388270a52 0x52c2c381ad070d 0x1dcc31c8635091e 0xe7c1d183ab098a) (w 0x25c42d684591526 0x22e432886df14e6 0x2a3c4cc87311286 0x29420a5c8290aca)) (q (w 0x22e40a584c909e2 0x159441485ad1286 0x1c940508653105e 0x10d20a5c8230f16) (w 0x24ac28a84b90346 0x250c5478971129e 0x284c3c4472594e6 0x52c23c8821143e)))) (q (q (q (w 0x1cda0a5c5890142 0xc84175473187ca 0x1cde2b2882285d7 0x29ca3a8c3e50a29) (w 0xf94519476b92e2 0x1dee1a3838a8ef3 0x1e2600580db1415 0xde41b9827104c5)) (q (w 0x1e4e00680df0f17 0x193246cc8c70da9 0x24fe463891d8efa 0x17da4a9c6df0711) (w 0x19ac2fb496f8eae 0x267633186ba931f 0x10d44e0c975034d 0x28f43a68a8e941b))) (q (q (w 0x28ec4114a159056 0x285e509856508e2 0x193c4dac9b51479 0x14a42a1882307ca) (w 0xf9450a4a318bb2 0x28ec51bc8231467 0x52c415839d1462 0x20ac23a8a369483)) (q (w 0x28de1ce8a410296 0x6a408481030cc9 0x292644e83889483 0x28dc4158a31142d) (w 0x1b8a50bc39d0296 0xe22518c3a90742 0x14d45234a378cd6 0x2946108832e948f)))))) (q (q (q (q (q (w 0xe2a4c7c98f0711 0xf9451e4a6b91b2 0x29de53989e714db 0x28ce0a58a331055) (w 0x21c046843f1229 0x29fe332870c94fb 0x16a2542c4590c19 0xe7c2d58a8983da)) (q (w 0x2a4e47c81a49523 0x10c254fc4450bed 0x270604084451382 0x19c2550c2411281) (w 0xb0c47046718bb2 0x25be2ec896e91c3 0x20ac21b844d113a 0x1bb2551ca170296))) (q (q (w 0xad42f98667087e 0xd141a0853d0c5e 0xe1c327864b0712 0x201c40f88270faa) (w 0x28443254aa58bb2 0x10942fb82b7056a 0x116425983a10b92 0x201c40f88270a3e)) (q (w 0x2852508c5d9105e 0x20845088aab87be 0x1d4c539895d13ce 0x20ac47b8a8b118e) (w 0x6b40ea8aa49423 0x132426b85870f72 0x257436a87531422 0xffc4108a73118e)))) (q (q (q (w 0x285c51988230a8a 0x52c4158aa3105e 0xe1c0dc87ee9423 0x2aac28f4aa3868e) (w 0x15140a58a1108f2 0x52e50b8a331046 0x52a508c40f0a3d 0xed4263414b8ca6)) (q (w 0x52e4bc814a942f 0x234a519c95d0c99 0x1594288851308ce 0x2aae1cf842e954b) (w 0x1844556c529127d 0x1cdc0a5882d105e 0x2abe329839d0a86 0x2ac653987610bfd))) (q (q (w 0x52c416861108c2 0x1d7c36a4ab3905e 0x141c55584c0956b 0x1c142ff864d08b2) (w 0x29cc47b877d0ec2 0x52c4168611118e 0x20845578587086e 0xe1a555c82f1566)) (q (w 0x17fc22c84c30ee6 0x231c53986d50ec2 0x208455581ad0c22 0x52c416882f1566) (w 0x2aae07a84c48ee7 0x23f2559c029001d 0x3f43f748fd8586 0x18dc3b68951096a))))) (q (q (q (q (w 0x132441783470c22 0x208423084f90f72 0x20b41ce877309ce 0xe8446947738296) (w 0x1d0a55bc3a912a3 0x23645514ab98dd6 0x2af606b800e9577 0x3a55fc4c3153a)) (q (w 0xcac06b8ac1822a 0xb0c516833313aa 0x1ee42ff86010956 0xf7c0338abb085e) (w 0x1d8c308851f0a42 0x20bc47b87051286 0x2b0e22c85fe93ab 0x18444a1876313aa))) (q (q (w 0x52c4168437105e 0x1dcc4118aaf0b0e 0x35c033800e93ab 0x130c54e851f0a42) (w 0x2602563c46f158b 0x231c36a838713da 0x20844ea81ad105e 0x208c557839d158e)) (q (w 0x2aec3dc47738ee6 0x20bc1ce877309f2 0x1cdc5638a128ee7 0x1cdc2738a128e6f) (w 0x1cde557839d0ee6 0x1dce2f085df1281 0x1cda4a0c5d90be5 0x51429149d58ca6)))) (q (q (q (w 0x116426149ed87be 0xe2c33585f89427 0x52429a8510955f 0x1e2607087889577) (w 0x75444e877b0f71 0x3c23bdc1d7035a 0x2b1e0cc819701a2 0x15d2564c02b098d)) (q (w 0x110446d4acb924a 0x2b3636f870691b7 0x16dc2fc821f0c69 0x2b462ec8648959f) (w 0x1302569c4411505 0x227c287839f08b2 0x130406d848495ab 0x233c5414ad7898a))) (q (q (w 0x2b6608c84c49507 0x2b6e2038403085d 0x10bc02780130cc9 0x31c2364add8866) (w 0x1c3256fc4b3096e 0x12dc063846d15ba 0x10f41d08ae18966 0x2b961fa852295c7)) (q (w 0xef41ca4ae782ca 0x2b7c22c870b0142 0x20b440f88270966 0xe5618982d28143) (w 0x192a385c2c30c01 0x180417981e30bc2 0x2b3c31985b50dd6 0x22e43b18611145a))))))) (q (q (q (q (q (q (w 0x2664539895d1286 0x191c3194adf951e 0x16244164ae98be6 0x201c40f882715be) (w 0x244c0f14aeb9052 0x17642fb85cb04d2 0x201c4138aeb1056 0x2664539895d13ce)) (q (w 0x16d437585ad151e 0x14e429b8ae90b6e 0x250c45c881f104e 0x267c2208a8f1332) (w 0x334234499f905e 0x131a574c6010bfe 0x13c1f64aeb822e 0x2da576c433085e))) (q (q (w 0x74c45e8aef882a 0x131c07b80250f72 0x1f404380f50cca 0x15cc37681a7034a) (w 0x207c4138437087a 0x1f5429b8539100e 0x1ee2578c0110a76 0x10bc0dd839f15d6)) (q (w 0x6fc3ce8af10af6 0x5843f7800f157e 0x14841ef814500ce 0x1f5429484790a3e) (w 0x110456f41bb8a76 0x14e429b81bb105a 0x20bc403881f104e 0x23ac4cf88cb1046)))) (q (q (q (w 0x23dc49287050ca2 0x2afe08e8a16837f 0x1b044a1876315d1 0x209c29c86110d2a) (w 0x136426e84a9103e 0x2bae1cf84c48d83 0x2bc620684030b91 0x6fc46586c1133d)) (q (w 0x11e456246c1905e 0x2b14360882c958b 0x14a44cf81bf0992 0x1d120dfc8cb1046) (w 0x17c05b46c18cce 0x267e1d784c08e8b 0x180457480cd14fd 0x6fc5414ae98bfe))) (q (q (w 0x5944f741bf8882 0x2b960b58ae49507 0x131a579c3090c51 0xed42624af581ea) (w 0x2be617d82ec95ef 0x131257dc37906ea 0xec41ce4afd8762 0x24be49781a495ff)) (q (w 0x984580c16306e9 0x2c1636a838a9607 0x2c1e29180df0905 0xe6c2a283ef12d2) (w 0x35c06e832a9613 0x20bc3088ab09617 0x2c36410882308c2 0x148430681451299))))) (q (q (q (q (w 0xadc1a28384961f 0x2c4e2f686349623 0x1e4a58ac10911a5 0x176454a479381c2) (w 0x20b43088b179056 0x2c645848b0c9633 0x2094417882d13aa 0x1d6c5164b0d837e)) (q (w 0x2c6626484fd0eb7 0x2b7c1ef84ab085d 0x17fc22c845d0a3e 0x113c44e85f70bbe) (w 0x201c40f8827086e 0x1d8c41081bf104a 0x266447b87051286 0x2b7e4178611151e))) (q (q (w 0x6b40ec889d1301 0x135c1a38a2c9637 0x2c6456f8586963b 0x208458e87b91636) (w 0x2b7e0df8825105e 0x2b7c58cc5290c99 0x20b43088a7312ba 0x17fa56fcb0d105e)) (q (w 0x2b7c4118b0d88c2 0x2084417882d0c22 0x1f5256fc9430ec6 0x71c52446a18d42) (w 0x2442524c79d0faa 0x20aa350ca490d42 0x2a8c3dc49118bb2 0x2442524c14b09fa)))) (q (q (q (w 0x227441485f70b12 0x52c21b844f114e 0x20bc5248586914f 0x6fc41286510dbe) (w 0x292615b83849223 0x186c30c8b110ee5 0x14a4551c64f0c9a 0x20bc403881f104e)) (q (w 0x29cc4ae86510dbe 0x2b7c58dc14b077a 0x1a8258ec1bf104a 0x2c7448886a18ef6) (w 0x20944178adf114e 0x266432886df037e 0x177c2f9477b951e 0x2b0c4b449118876))) (q (q (w 0x250c3b1861115bf 0xf2c56184c0963b 0x2c7439b8a010b0e 0x250c36f87630d42) (w 0x6fc412877b0ca2 0x1cde417882d0c22 0x1d6e26484f10eb5 0x20b43088737162d)) (q (w 0x20b43088aad105e 0x141c5524737905e 0x17fc03f845f0a1a 0x17e4219842f0b6a) (w 0x2b5c3ce889d073e 0x201c413839b089a 0x1e7621b8823105a 0x2a961cc83cb15ad)))))) (q (q (q (q (q (w 0x161c552879d13a9 0x25c438289990d42 0x2a3c3ad86df0ec6 0x19444a18a7311ee) (w 0x18440df88250ef6 0x1cde39b882f105a 0x1d6e1cc83af15ad 0x20b43088aad0e6d)) (q (w 0x1d5c4534737905e 0x161c46c86a08f3b 0x52c276882f0f3a 0x6fc412877b0e6e) (w 0x1b7c4ae8aa28d43 0x1a823bdc65114e6 0x6fc41287371636 0x1a861ef8522837f))) (q (q (w 0xca239bc3fb0a45 0x15241ce479d85ca 0x1a94126482f8a96 0x233c2bc48a78d22) (w 0x2bb43798694919f 0x275655c85b891b3 0x8841e485370a72 0x17cc2fb85790af6)) (q (w 0x2a3c47b8999124a 0x14ec5538578954b 0xcbc17c82ee954f 0x40c25c4aad8662) (w 0x13a41ce4ab988ca 0x12ac2ff4ac389e6 0x191c34a86f315da 0x1dc42bc84cb099e)))) (q (q (q (w 0x1d8c49589250bbe 0x250c54788f7154a 0x2ba2379c1c10882 0x2342bc85370c8e) (w 0x1c0c3b18925010e 0x18ac4a188f7154a 0x2bda381c4410b2e 0x209c3814ae9823a)) (q (w 0x1fbc4168807103e 0x1c0e4108825037e 0x198c0f182b50711 0xcfc07b80f9010e) (w 0xe1c0d281a70686 0x148c36f88eb028a 0x1dc41f787b90e66 0x1c0c2648ac309ee))) (q (q (w 0x11040e086f31042 0x18ac403881f104e 0x171c3f78825105a 0x1bce0df85971046) (w 0x1c0e29b84cb0ae9 0x2c5e28084fb0739 0x1bb42d882b50ccd 0x296452b85f30bee)) (q (w 0x295e403881f104e 0x2292379c6f30b19 0x15e2452c49d082e 0x2c6e47b89250382) (w 0x1bcc29488250882 0x2c1c28f46f38fde 0x209c0e08aa4960f 0x2a962cb862b103e))))) (q (q (q (q (w 0xf24110c22113a9 0x148258ec5f30bee 0x17645524b1f82c2 0x2a9641581bf0882) (w 0x92c30b82c90c01 0x201c41386a90cce 0x14dc30a86489643 0x9a42d88b210dda)) (q (w 0x29642e585f30bee 0x11042ec83e907c6 0x1d4c40f8827142a 0x250c3b188c70efa) (w 0x20a44158a7313ce 0x1fbc412882d154a 0x37417643e38de6 0x193a1f4c37106ea))) (q (q (w 0x199437d45b18bde 0x10cc5768087011a 0x92a324c3a71572 0xf8a379c65f0d46) (w 0x209446581bf0ca6 0x1fbe171833087c7 0xd9250ac3090c4d 0xf40a04aa5849a)) (q (w 0x28de51b85f89643 0xf8e1f18653037d 0x236a554c4611551 0x264c5544b238a5e) (w 0x2aa64d9864c9327 0x2b52592c4bb0655 0x147a56ac96b0e32 0x2942593c41d0826)))) (q (q (q (w 0x105c1ce4a51822a 0x2cae17283729653 0x2c8e2648b231049 0x19b438281bb11b5) (w 0x209446388f70e52 0xf8c59188230992 0x2cb622089408377 0x1c14545853715c1)) (q (w 0x11041d388f711b6 0x17ec403881f165f 0x20a459184c9104a 0x6ec41083e30b12) (w 0x1884170860c9053 0x14e457182209663 0x2cbc46d87030bee 0x1ca422085d9165a))) (q (q (w 0x2a2c38288c70ea6 0x20a4415822191ee 0x209c59181bb1042 0x17ec3158807103e) (w 0x132441281bf07c6 0x20a646588248377 0x231c3948ad31049 0x1bdc26786e69197)) (q (w 0x171c50f8aed0142 0x2862fd881f104e 0x88458e857114ad 0x1104050882b0bb2) (w 0x18ac403881f104e 0x1df43a986d50bf6 0x23dc5458705118e 0x208441285390a6e))))))))) (q (q (q (q (q (q (q (q (w 0x6fc4658529158a 0x6ec1f188291046 0x6ee03980b48143 0x28210ac2e50429) (w 0x1912050c1bf0ca6 0x88630781bf8666 0x38a1f1c82f0a45 0x184432640e981d2)) (q (w 0xad415b8666900f 0x209608581a8903f 0x1872413c2f31169 0x27e23b3c6eb0ece) (w 0x46c26148298822 0x11f4261482b88fa 0x287e17483789197 0x2522169c6b905a5))) (q (q (w 0x11fc58f4a57859a 0x2b4e24a8484958b 0x84a35fc6bf0af5 0x15542fc4213844a) (w 0x2c7623084b495c7 0x252a591c4610965 0x242c1b9494b8c22 0x2cce1618328965f)) (q (w 0x172a59ac1ed0b35 0x8c42e24b378476 0x18643b94b3987b2 0x36c0074b3b8c36) (w 0x83c2c54b3d805a 0x1fc259fc25d054a 0x8ec1474b418382 0x2d1627884c49687)))) (q (q (q (w 0x1cb25a3c3471085 0x130c26384c9073e 0x9741bc472d8abe 0x2d2e29785789693) (w 0x24a629789290711 0x144a5a6c5d90b99 0x16dc3b94b4f87ca 0x177c2fb4b518b6a)) (q (w 0x2d56130837896a7 0x19925abc66b13e1 0xe1a5acc14f02a6 0xbdc3264b5b8682) (w 0xab432f4b5d870e 0x55433142ab8556 0x15341ce42ad82a2 0xcfc1c34b5f8a9e))) (q (q (w 0xdd417d837896c3 0xa414c821296c7 0x2d9604a82a48427 0xdd2292c1610a49) (w 0x12542404b6784ba 0x2dae2fd8a2496d3 0xa9a4fac49d13e9 0x147a132c2a504ca)) (q (w 0xfea5b6c52301be 0xde44fe852704ba 0xf942e74b6f81b6 0x2dce4b6843096e3) (w 0x28fa5bac2e906e5 0x2dde05b80b9045e 0x3460cb80d10331 0xdc25bcc203053d))))) (q (q (q (q (w 0x69a5bdc37501ba 0x1f125bec1490ace 0x2dfe19c868309ee 0x18025c0c1ed0521) (w 0x2cf42624b83859a 0x12742904b858982 0x2e2635a828e970f 0x23c64f8824511e1)) (q (w 0x2e1e4fe8b870739 0x9d45c5c2fb0701 0x2e3e56984c4971b 0x2ca25c8c0d9001d) (w 0x2ca62938523092e 0xee22eec5dd0c95 0x131c2618b93879a 0x2bea5cbc47b172b))) (q (q (w 0x2d5c1c44b9984b6 0x8341974b578572 0x2e760e687c29737 0x17a25bfcb7f1071) (w 0x1d242e64b9f883a 0x2e861ec85a88e93 0xe725d1c39f0b3d 0x1a8c32f4ba5875e)) (q (w 0x2ea63b08602974f 0x1d625d5c2cd062d 0x237c1464759855e 0x170e2e1864491bf) (w 0x131c261802b1725 0x2bae2648aea9727 0x131c26183af170d 0x120c24b8522970f)))) (q (q (q (w 0x7b45994bad8da2 0x1ad4337828d06c2 0x1dbe3b7864a975f 0x22025d8c4970905) (w 0x10744e84bb383ea 0x2ed62ea85230a4e 0xd825dbc0db0c19 0x184443d4bb9858a)) (q (w 0x20c04887989777 0x2efe4bc80a0977b 0x17e25e0c3a70865 0x2444ca4bc3888a) (w 0x2ece5d98838978b 0x15ea5e3c4450f4d 0x12d25b9c44116e6 0x15142914bc98216))) (q (q (w 0x14ec2bb4bcb87de 0x2f3e07d88b6979b 0x1c025e8c4410861 0x27a4328497392e6) (w 0x92c33186a693d3 0x2f4e02f80968497 0xa8c14f805f1565 0x2f561ba8b7b1567)) (q (w 0x1ffa34cc2750d31 0x125c2424bd7874e 0x4541984bd98a32 0xf442d44bdb8416) (w 0xc041b84bdd87b6 0x2f8606f860c97bf 0x2f8e1168227053d 0xfea5f2c4970901)))))) (q (q (q (q (q (w 0x4ea5f3c52713fa 0x954132403b8076 0x27841ba4be9854e 0xbe45ef4beb84a2) (w 0x2fb610582a697bf 0x2fbe43e84e10f85 0x10ba5f8c2f90661 0xf942184bf387ca)) (q (w 0x2fde23e8b9497eb 0xcc25fcc2270549 0x26bc3014bfb8416 0x14bc29d87de8c07) (w 0x2ec20d807a97fb 0x18c4f74bff816a 0xf9c1f089149803 0x2a163078a849807))) (q (q (w 0x30161cb83990aad 0xdca4d0cbfd1341 0x5a42938c0781c2 0x2f865f08b749813) (w 0x47a605c5d91001 0x2d92606c4c3153a 0x3c0f58c0f8402 0x3a608c25104b6)) (q (w 0x305604a8c138126 0xa72608cc110546 0x80615e8201012a 0x305e226844f0739) (w 0x3066013802d0549 0x115a60dc1650a45 0x17d222ac455072e 0x307615784578b5a)))) (q (q (q (w 0xe5260fc03f0275 0x5ca1cac2f3018a 0x1c142184c21898e 0x308e2b283e511ee) (w 0x172a612c06702d9 0x1fe2613ca7313ce 0x59c2904c2987ca 0x2b5c00583b89857)) (q (w 0x17645434c2d890a 0x30be1ec85c4950f 0x172a321c643046a 0x14bc3fc4c31848a) (w 0x30d632989aa9867 0x29aa61bc06702e9 0x2a3a61cc1cd0672 0xf542e248d791ae))) (q (q (w 0x30f627087b49877 0x30fe1cc839b08a5 0x192a620c7530be5 0x310e2ff89239246) (w 0xbba622c061053d 0x311e197832901b2 0x10a624c3b90989 0x97c48d4c4b87ae)) (q (w 0x311662282a49237 0xa92626c5891005 0x7aa115c2310456 0x2682627c58b0406) (w 0x2752628c5290a42 0x27562c8838d0742 0x1a6c349800303f9 0x8742dc873f0e82))))) (q (q (q (q (w 0x73c3fd40038b22 0x1ea10ec9070f32 0x3b40a1473f80ba 0x241e04881a88e83) (w 0x314e58b83570e81 0x28524fac4ed13e9 0x37c5ec4a158942 0x290e2b38a4297b3)) (q (w 0x2c725e4c56b1791 0x4745fd4b1d8ac6 0x1cc62b2873097f7 0x1e1a55dc5671575) (w 0x159452347878ada 0x15762ae8702948f 0x2ae2381c5671205 0x15ac41249038ad6))) (q (q (w 0x1d9e2ca8766904b 0x92a4c9c5651325 0xe9c4ea424b83be 0x27062b689c093ab) (w 0x24a23b9c5930ee5 0x16445a849298ab6 0x2cee2c98b3a9573 0x1c922b5c56b1481)) (q (w 0x15b432447258ada 0x264004809a8c93 0x26e2b18b228133 0x297a2b1c55f17a1) (w 0xba45f04a418abe 0x2c8e2af8b7294bf 0x236a5a8c00d1731 0x15943bc48db8abe)))) (q (q (q (w 0x2b260138ac88ef3 0x5b25b9c20b1559 0x16a25ccc0090016 0x14a42904bd1805e) (w 0x7e600e81f897c3 0x315603e81ed0549 0xcaa62bc40f07f1 0x25744e74c5985f6)) (q (w 0x1945594c5b8e56 0x317e1d3898298bb 0x16e2630c60b0b19 0xe7c2d446c18d82) (w 0x319616e858e98c7 0x319e44885ad1131 0x163c634c60b0a4d 0x31b6308886e98d7))) (q (q (w 0x47a637c0d702dd 0x35c1b94c7181ae 0x31d608c832a98e7 0x31de3ce82070b15) (w 0x28024f5c14513d5 0xb640f54c798a9e 0x31f624c862698f7 0x31fe3f5853510f9)) (q (w 0x126624d84990619 0x277a640c6111085 0x18d2603c169180e 0x9745ea4c838b5a) (w 0x321e107858c990b 0x2902644c4791539 0x3e43324c5b98b6 0x32360b385229917))))))) (q (q (q (q (q (q (w 0x1b42647c60d1005 0x19644f84c9187ea 0xdf463d4659939e 0xa9a649c37906ea) (w 0x57c1b74c95812a 0x1e74016832a86df 0x207c3764c9785ca 0x326e32987fa9933)) (q (w 0x3a64ec095001d 0xf344fc4c9f80be 0x16a24fcc4c3098e 0xcba650c58b076a) (w 0x189a651c029004e 0x2782313c2e505b2 0x32961b8837900be 0x1ed264fc027193d))) (q (q (w 0x17642e54ca78232 0x32ae08d832a9953 0x2f82656c20d0651 0x81c63d4be188b2) (w 0x201a657c32b065e 0x2a143264cb18efe 0x1c7c3be8a858a22 0x1594659c8f7118e)) (q (w 0x32de0b48ab2996b 0x2b8265cc3a70b3d 0x16244004ae1874e 0x18ca65ec8031977) (w 0x32fe3b98ab909aa 0x1802660c2cd0631 0x2f8c0f549239246 0xd4c0f54bdf97be)))) (q (q (q (w 0xb344914cc3869e 0x23dc38284349247 0x19403489ee998b 0x33263c9860c998f) (w 0x332e1a881ff065d 0xca2666c25116f5 0x51c3ef42db85b6 0x9143a48904999f)) (q (w 0x33461f288728e93 0xa7a667c157199d 0x3ec3e04cd38476 0x7d42ce47c18216) (w 0x5340ab87d08b3b 0x2fce2b28bf299ab 0x211a3a8c5650ea1 0x335e3de87f301fa))) (q (q (w 0x1f043dd80fd1069 0x2fd65fa883e99b3 0x1ace14786b30861 0x224a66dc3df0b99) (w 0x148266ec84303ea 0x337e23c89fd13f2 0xf661e783d91135 0xf4e1e583d31135)) (q (w 0x10d2506c56d1419 0xc6a670c3a70122 0x42c3624ce38216 0x984630837899cb) (w 0x1832630c6d102d6 0x2443fd4ce78c7a 0x33ae157838899d3 0x33b619c81b9070d))))) (q (q (q (q (w 0xd841b180510499 0x2ede5c88bb699df 0x47a210c4210bd1 0x340048357069e) (w 0x187435e876899e3 0xafa35ec2f505aa 0x17646184cf3845a 0x2dc11782be99eb)) (q (w 0x6e43ff4cf78172 0xcec5354cf98f92 0x33ee172860c94d7 0x38467ec0d90985) (w 0x280e0f48a0299ff 0x2e2680c44512dd 0x231a681c27f04f2 0x1b1c4874d059356))) (q (q (w 0x34260e087f69a0f 0x5cc4634d0b90ce 0x67e0cf87f69a1b 0x2a1a687c38706c6) (w 0x207c3b44d1182e6 0x3456026824e9a27 0x233a3c4c7890901 0x16c6463877d0b62)) (q (w 0x1b541c48573139d 0x231c3a989f10efa 0x345e32988671356 0x346629c85370dd9) (w 0x344e17b8d130c39 0x34561468d150521 0xe1c17986cd19dd 0xabc15a881f1a12)))) (q (q (q (w 0x21a432989ab10ce 0x311a366c6a9101a 0x194c6824d1b8bf6 0x2a1c1e488d09a0b) (w 0xbdc40f8d190892 0x34244e7864b070e 0x34144d588670efa 0x203443488570ca6)) (q (w 0x219c68483890bb2 0x540fe44498ca6 0xdca0fec28d051e 0x172a68ec15f05be) (w 0x1b541c44d1f93b6 0x329612d8ca49a43 0x27c25dcc23b1771 0x231c4cc8a3d084e))) (q (q (w 0xe1436a86db134e 0x348e317864a884f 0x57c1b94d258bea 0x176469184269a4f) (w 0x1b5422444278bea 0x1a6c0fe44499a0a 0x31b45c141fd8cbe 0xd143b94b8390de)) (q (w 0xf045764d058682 0x34a623f89de9a47 0x21bc24581731561 0x17e41e286329a57) (w 0x199c6958ab90dda 0x201c325840d0bc2 0x215c2c4886f18da 0x2302695c80d10d2)))))) (q (q (q (q (q (w 0x2a8c59d8773091a 0x16b42fc85f5087e 0x2c441a08d2b10d6 0x21a442b865310e2) (w 0x1df43b68753101a 0x342c68686d5070a 0x21b468686d50712 0x1ce639c859a9a17)) (q (w 0x1df43a985d9084d 0x342c68b88711a1a 0x110469188d0884f 0x14dc36686ed0df6) (w 0x24ac36f852f0a72 0x215c54786510b62 0x219c68489ab10d2 0x16c2366c4270ca6))) (q (q (w 0xde407089df0a52 0x11041a48865196e 0xa4049800f0fee 0x211c12e829f0546) (w 0x26ac4338d090d9a 0xabc41082a90ca6 0x21b421382b90f46 0x26bc2f688dc8b63)) (q (w 0x20d44ab8b831246 0x1b364388c6d10de 0x16b42e881f90b35 0x23540b98a8e83f3) (w 0xd0432f869b03f2 0x2db40ab8864906b 0x32c4337852906ca 0x3c3fb81730ca2)))) (q (q (q (w 0x21bc11d85d3012a 0x162414f8c45054a 0x186c3474867841a 0x22e40fc86350d3a) (w 0x16b4547894311aa 0x3240028aa48d1f 0x1b7c3378d0f116a 0x1a9434d81f90e7a)) (q (w 0x21c434786910cbe 0xad415782b70b62 0x7e6434880d084e 0x67c0f68cd306c9) (w 0x19bc45483870b36 0x18d43bb876d0dbe 0x21a434781f90c36 0xadc15a82a9101a))) (q (q (w 0x16b421382af1042 0x17ec41a85b110e2 0xc3c433886b0b1a 0xad4154880d10d2) (w 0x1e8c1578821056e 0x21c443684270572 0x17ca0cfc8470b62 0x2a8c37681f9880e)) (q (w 0x18641e0881f1676 0x174431a86390c36 0x235436f895d1172 0x194453989431332) (w 0x5cc2d682b7151e 0x21b4366858910d6 0x21c4423819f12ae 0x21a440684270b62))))) (q (q (q (q (w 0x2c4c325419f90ae 0x29cc4a1895d1172 0x8342c4895718da 0x1a3e43882af1042) (w 0x1a3c43585ad0e71 0x97414f81ed02e6 0xabc41082a9033e 0x16c4438886d084e)) (q (w 0x16c612f82a2833f 0x3442224c449033d 0x124437685b5087e 0x193c3258403103e) (w 0x1d344ae8a3d1226 0x21a442b8a8f14e6 0x17644388427101a 0x67e0b98449033e))) (q (q (w 0x2552213c0931315 0x199468c44498126 0x199437883ac8d1f 0x136426e87728d9b) (w 0x1ce61fa8c6089b3 0x8343bbc3331665 0x328c10582a48f47 0x20860a98656901b)) (q (w 0x309a41ac44111a1 0xae45e148678bb2 0x21b615482a290d7 0x23764ae89711509) (w 0xa72491c07d0549 0x255618e807d03da 0x195a4abc44b1695 0x8ec150498b820e)))) (q (q (q (w 0x54c04686568543 0xf143714a85829e 0x12424980c10026 0x15dc2bc864d0816) (w 0x5ec0bc81a7034a 0x19ec33689250efa 0x14ec1b186cf0d96 0x24ba024c561028e)) (q (w 0x3062b081570a5e 0x1e1a0bdc1ed053d 0x23ac3c3440b91f2 0x260233dc5790e66) (w 0x53c41048f9855e 0x262a552c65f1043 0x13742ba498b8202 0x2c4e12289e889bb))) (q (q (w 0x184e0f186130c01 0x1fda599c23d0519 0x55c46e4b4b99b2 0x2e0e0ab894d0a5e) (w 0x309e349871509c5 0x318613782790ba9 0x209a636c24506c1 0x334e1b283610192)) (q (w 0xfb41d1843d085d 0x33ba684c6fb0dda 0x30645c84cef8592 0x8345cd8329188a) (w 0x1e4447e83629a17 0xe2436a867d0d96 0xfc09f4d0d82ae 0x34460f6832c9a1f)))))))) (q (q (q (q (q (q (q (w 0x345e53989e70b9d 0x348e17d83010651 0x1c0a695c3a30b31 0x18443f44d2d8122) (w 0x34c619d87d69a5f 0x7aa16bc99d05ad 0x2c024cec37b06fa 0x9c41c04b0184b6)) (q (w 0x572699c37306f2 0x12e20aec65d0cea 0x28269ac38d0722 0x1f40f68289054a) (w 0x32416b42898552 0x2e2432842d783c2 0x34e6297864c9a6f 0x275a2f1c5e30ba9))) (q (q (w 0xcd432f49d7874e 0x21c046815c9a77 0x325612e8c949a7b 0x16a269fc2590bc5) (w 0x12843134d418b7a 0x351604089949a87 0xa8a49fc52f127d 0x35261288d478576)) (q (w 0x1eea6a5c0910fe1 0x318a4e9c9d3168e 0x3fc3da4b4783da 0xa9207fc4a919b2) (w 0x1442631c2bd03fe 0x1ac26a6c71f095a 0x353454946b183ea 0x12d26a6ca2f11ee)))) (q (q (q (w 0x28bc5498a8b0a12 0xcec3cf450991ee 0xabc52d4d4f8f62 0x35461fa85d494b7) (w 0x354e52d85551481 0x2b8e2208ae31481 0x23d26aac52f0f49 0x3532493ca41124e)) (q (w 0xb0c39d4d4d82ae 0x35661038c469aaf 0x356e0f68333065d 0x1e026aec2910716) (w 0x357e40287f10676 0x3586432810b106d 0xdd26b1c1510dc5 0x2c0ba4d6584ae))) (q (q (w 0x55c4184d678012 0x35ae03a81929ad3 0x30de21180d1186d 0x15246b6c0ef0325) (w 0x35c607681389adf 0x2c826b9c229065d 0x19cc0874b2186a2 0xd3416e8c74821f)) (q (w 0x35d6076813c8ce7 0xc726bbc15f001d 0x1b405b48af915e 0x30762eb8c1c9af3) (w 0x1cea61bcc37032d 0x19d40ac4d7b859a 0x19d606581598cba 0x35f60e481cf0f2d))))) (q (q (q (q (w 0x3a6bfc3a70ba1 0x8440074d818222 0x10f426e4d838b16 0x36161bd81ea89bb) (w 0x50a698cd310fd5 0x3bc09e4d8781de 0x11843024d8989f6 0x1f405c4d8b859a)) (q (w 0x363e29788789b1b 0x36461bf827b0325 0xd446b9cd730281 0x36562df839c9b27) (w 0x14526cbc45d0dc5 0x7aa1f5c15507d6 0x5244e04d9984de 0xb409d49c187ca))) (q (q (w 0x367604887f29b37 0x367e0e081cd0f69 0x142626980fd0a11 0x368643e815710a9) (w 0x311a6d1ccbb0ffd 0x128c0784da59a46 0x26f26d3c191032e 0x35c2934da9804e)) (q (w 0x131c0188b949b57 0x11043964dad865e 0x36c62d384c69b5f 0x36ce08d811d001d) (w 0x69a591c0911645 0x19b435a829300a2 0x36d604288f70ca2 0x1c3a6acc1e71ab1)))) (q (q (q (w 0xbfc1774db78b5a 0x231c3238c409b73 0x11042d68a7b11b6 0xbc25e8a189883) (w 0x1f640a48848897b 0x289e0888a269b77 0x130c09e849b0d91 0x2f0a6dec11918ea)) (q (w 0xa3a158c2b10eae 0x11940ae4757977a 0x37064a28b809b7f 0x1f726e1c44b0f2d) (w 0x340a6e2c7b309a6 0x17962f385e50832 0x35ce0a08d730085 0x1126e3c4791591))) (q (q (w 0xf5e05a80b907ae 0x347213fc27f0841 0xaec224442186f6 0x3fe18780fe8893) (w 0xfaa5e0c5691781 0x36463943eb8ace 0x31ce2b48ce08acf 0x255a5dbc00b176d)) (q (w 0xc0462c49578ab6 0x1b062c886c098b3 0x3322379c1df0de5 0x6c44e04cc985d2) (w 0x15862b0892e8363 0xb2a024c1b50091 0x15b45e241b583c2 0x24be2b28cc48597)))))) (q (q (q (q (q (w 0x2e0a205c56d0815 0x35c64f49c18ab6 0x13762af84dc9707 0x24fa5a7c565169d) (w 0x157c684455b8ab6 0x15a62b48ae08abf 0x1cda49fc0631759 0x2f9c24184970736)) (q (w 0x2e3a570c93f0e6f 0x98a5c7cac90056 0x17644414bc584de 0x6de0db8796993f) (w 0x6da526ca4d0f69 0x21da0d7ca4d035e 0x6de25b8b1d074e 0x215a662c4451781))) (q (q (w 0x7fc4b248579a6a 0x3386171800e92cb 0x211e42384d11095 0x192a169c00705a5) (w 0x14d46974d099a5e 0x192c5dd864f0c96 0x347630c86ec9777 0xd92555c39f1555)) (q (w 0x9541514d358476 0x25a45008a5c9b93 0x1dcc3254dcb88f2 0x373e23c851e9b9b) (w 0x1d226e8c14706c5 0x1ad4482474987ca 0x267e4cf839c9ba7 0x29343e881c30f31)))) (q (q (q (w 0x211c42a41af835e 0x335466787f88387 0x29361718caa908f 0x32aa6eac25103d5) (w 0x2acc6004dd785ce 0x16c2600ccc70546 0x7b462f45b18126 0x376608d896298bf)) (q (w 0x162a146c2af0519 0x28244de4ddb94d2 0x46c5054a0985ca 0x3845564a0b85c6) (w 0x15bc32a4ddd8662 0xde411d89ca9bbf 0x378e67083729bc3 0xe226f2c1630fa1))) (q (q (w 0x74c09c48df91be 0x130c0cf4de781ca 0x18326f4c4c909a2 0x74c0c84deb88e2) (w 0x7240e087d09bdb 0x37c60e087fe9bdf 0x31226f9cd771bdd 0x31262428399092a)) (q (w 0x3a6fac1e10c09 0x31245ca4a0b9416 0x37de3bc88009893 0x1c4a6fcc0911209) (w 0x376c007471381c2 0x37ee13488b49bb7 0x29726fec5290a3d 0x2d3c4004dff893a))))) (q (q (q (q (w 0x37bc0b18df29c03 0x365e2328d969be7 0x337a4e0c9351381 0x23841b14e038236) (w 0x1b3e36e86cf070e 0x15962b2856d0ff1 0x2a74262846f15fd 0x1ffa470c9ab1402)) (q (w 0x8b46ea4aff8ada 0x1312702c2a5054e 0x15b43da4e078062 0x15b44a588029c13) (w 0x382e23c858e9297 0x2afe0b9858b157e 0x26ac23c896911c1 0x47455f858d1c1b))) (q (q (w 0x32bc1774e0f82e6 0x190c0f381e5065a 0xed42d484ed0b8a 0x3834707821115d2) (w 0x26ac0b9811d157e 0xcb62b28c350016 0x1d52321c00b171d 0x96c1bc49b19362)) (q (w 0x7a42f485d4957f 0x331c3068c350c52 0x3c1fa851f0a86 0x25a4500832d1056) (w 0x5cc23c89ab0b16 0x2bfc60e85d4971f 0x32be1538bbe983b 0x17444548753183a)))) (q (q (q (w 0xc941908645130a 0x331c1cf8b8f0c12 0x2bfc1ec89ef00be 0xfd428f8543073a) (w 0x226c196882b001e 0x162c4b48a010986 0x2e3e0b984791356 0x1cf460ec6df0709)) (q (w 0x16b41a38aae9c1b 0x2e3e5c785649c1f 0x2eb6006816b1759 0x147a5cbc11b172d) (w 0x15b44004e1187e2 0x38562b688029c27 0x4ea5c7cb8f0b19 0x104c5834e178936))) (q (q (w 0x5ac29144138736 0xd1c4a54e1987e2 0x386e15782909297 0x3864007847b13bd) (w 0x387e2b687f29c3b 0x382c708ce111475 0x5cc2c28dd9001e 0x6ba710c9ab065a)) (q (w 0x8344a582bf149e 0xcc44748a03040e 0x3740b08c210656 0x384420a800f0236) (w 0x382470585210a3e 0x132427884ed1402 0x5cc5c78e210b0e 0x5864d5832d130a))))))) (q (q (q (q (q (q (w 0x1d94474c2af12a5 0x25f430885ff12f2 0x11e402f80651c2a 0xfd428f852308b2) (w 0x6b42c28dd9001e 0x26ac0b98b8f065a 0x252c05b81ae8b0b 0x59402f80590f1a)) (q (w 0x12ec23c800f1bba 0xfbc5e5896916da 0x13b45008e091c3a 0x16142c384c909e2) (w 0x26140b989ab02c2 0xabc2fa4161865a 0x17fc4d7891c835f 0x130470a84590c22))) (q (q (w 0x28041ce83af1136 0x58429485450a86 0x5cc5c789ab130a 0x5862b289ab0ca6) (w 0x147a2c2c56d0f31 0x310a48eca3b07ea 0x116403285d50bae 0x163c1fa851f0a46)) (q (w 0x26146ec8611001e 0xcb44d586530b06 0x38542b2817302c2 0x3c5008dd89297) (w 0x148428f8067081e 0x5844d5894b08f2 0x15fc196856502e6 0x1fc20b0c1611356)))) (q (q (q (w 0x18da196c1610ada 0x13c4704833d0ede 0x132419681731356 0x26143088e130bb2) (w 0x6b44d9864a8adb 0xcec308856d0b0e 0xcb44d58653130a 0x15b670a8e130bb2)) (q (w 0x25a43b684590c05 0x26ac2648a010c6e 0x26bc22c87548c07 0xe1c07a86d50986) (w 0x180c2c381ad14ae 0xcec30889ab059a 0x1db422c875e8c07 0x1324500863712d2))) (q (q (w 0x1d7e4c281731356 0x5cc54e89df001d 0x25e455a87588edf 0xb40138e0911da) (w 0x11ec0078af7022e 0x161c0d6876f08b2 0x194c4c2833b0ebe 0x2b9419681731356)) (q (w 0x1dbe12e8bbe8ebf 0x180c70f875f0b19 0x194c4c286110ada 0xcb470a81731356) (w 0x180e5088a3a8adb 0x27c43afcc1d0eb9 0x194c4c2833b0572 0x180c2378c170b0a))))) (q (q (q (q (w 0xcb40b989ab1c26 0x2af2301c56d086e 0x130c4b48521123a 0x252e0b989ab153a) (w 0xcec16689b10709 0x2ef45c487649363 0x259c11d89790bfe 0x385420784190baa)) (q (w 0x2bfc0e58e0e8ecb 0x2cf408b85a91c12 0xe7447083d50796 0x387c572800f0eca) (w 0x305c2c282b91362 0x184422c847b08de 0x194c2c189851296 0xcb470a81731356))) (q (q (w 0x15b6301856d086e 0x148426180d71819 0xaa414f416182c2 0x15b62b685648b0b) (w 0xc6400780f5142d 0x183c30682c301ba 0x1d2c36388b90c6e 0x382419e84c90e9e)) (q (w 0x28f419689ab09e2 0x148428f806707be 0x3a301c56d08f2 0x32240b084c30226) (w 0x384c4c2858b0c06 0x11e4290851f00ce 0x2d2a0b0c1730ada 0x30d40b040ff81fe)))) (q (q (q (w 0x25a4500894a82c3 0x5842b689ab08f2 0x201a0b0c56502e6 0x11642ff89af0efa) (w 0x151450085290982 0x15b60b089ab0c22 0x1632301cb49177d 0x194c4c2856d075e)) (q (w 0x150c2a28e15073a 0x18d22b6c9ab02c2 0x1b1c3b6831914c6 0x16b42cc873d1152) (w 0x2bfc32989850676 0xe7444d839f075e 0x3d42a1832d1402 0x5844d5854513f2))) (q (q (w 0x15940b9856d08f2 0xe6c23a8a3a82c3 0xcb64e9838682e7 0x2dc05d827700f5) (w 0x151615c8a9e80f7 0x21422b2cba51135 0xf2c260456d939e 0x50418180f28e7b)) (q (w 0x584463474b8276 0x22a620883f68ecb 0x1444470c9cf10f1 0x252e0b0895d12e2) (w 0x13124bcc1611abd 0x1e5a4c2c02b004e 0x1fe24d5c1bd0366 0x55c28849af9bee)))))) (q (q (q (q (q (w 0x24435849b182c2 0x277e0e088829367 0x1fec521893d139d 0x24f6439888319a2) (w 0x280e07a8a131295 0x2002508c1c10ff1 0x5843b549df93be 0x6cc3ef476b969e)) (q (w 0x6e43d94a138ff2 0x298e0b08670942f 0x1e0a54fc1cd0f95 0x58451747839596) (w 0x11043c189ce956b 0x15bc55a89df02c2 0x5846ab8cb28f07 0x33b407d88ac9597))) (q (q (w 0x253446e48ad82c2 0x2b960b08980929b 0x2bfe1cb83990aa1 0x2b2a5a5ca29169d) (w 0xaa45724b8982ae 0x2f2e5088872971f 0x1b5436b86cb1299 0x584221867a929b)) (q (w 0x307615c87ac8cf7 0x30862948a631001 0x238261ac5291712 0x14a461a877f8efe) (w 0x5345654c4382c2 0x14a466a8aca829b 0x2d7c1de87729967 0x1742676c85d1026)))) (q (q (q (w 0x228c4508aa30746 0x14a45888ced0b5a 0x186c30c85890b26 0x1b7c294864f0c9a) (w 0x27cc539895d0ca2 0x32cc62181611286 0x2b2c0ab88049143 0x2532450c5291142)) (q (w 0x137459d494d82c2 0x55c3fd87f50fda 0x2b2c327864d1622 0x29cc4ae86510dbe) (w 0x13760b088f7124a 0x58453989c11009 0x14a445084dd110e 0x1ba41d18aec89bb))) (q (q (w 0x186c2c481e310ee 0x19341c9843f0bc2 0x1c145888aa30c9e 0x29cc47b86df12ba) (w 0x21642e385290ca2 0x21f40b0880f10ea 0x30d21c9c4dd1886 0xf2469544dd8b12)) (q (w 0xd8417a87670dd3 0x156c24785d50476 0xf7c1f0841d11b6 0x15443ff87f50ff6) (w 0x116424b89b10a1e 0x29740b0862b0a52 0x27cc61a865315fe 0x29cc4a1866f12e2))))) (q (q (q (q (w 0xe4c2fd84dd0ca2 0x26d44e744dd82c2 0x36417548a187ca 0x26d61aa8c7485d7) (w 0x233a1c9c6530725 0x26145404acb82c2 0x14a45088aca986b 0x13741c988730882)) (q (w 0x13760b08ad48727 0xe4a50bc1b3142d 0x1e0c49e4ad58afa 0x27040e08a708f07) (w 0x327a49ec887100a 0x29cc4ae864f11b6 0x16243c14a7182c2 0x2b541c984c90a52))) (q (q (w 0x21cc5088a2e8f07 0x2e265c487fa9887 0x37c249ec1611279 0x24f45c4890d1882) (w 0x310c264852902c2 0x2b541c984c90a52 0x29c23c1c1610f06 0xe4c56a84c90a52)) (q (w 0x20346eb800e921b 0xccc15780a11236 0x20e41c483870552 0x55c0dc88ad129a) (w 0x14a443987fb0f8a 0x13dc24e8551083a 0x367c517493d82c2 0x1e0c27b890d127a)))) (q (q (q (w 0xe4c56a84c90a52 0xec4480439382c2 0x240654f88828f07 0x137652084dd0e51) (w 0x37bc3f081b30ff5 0x394089813a921b 0x253608e8afc927b 0x233a517c2af0709)) (q (w 0x1ffa538c1610882 0x33541b14a9f8ba2 0x2bf64e9838a95ab 0x15b43be89a714d9) (w 0x274c3c0456d90a2 0x2446f0478182c2 0x237432781451816 0xabc1c486d712ba))) (q (q (w 0x7143e84b8982c2 0x1f9a0e2ca170f6a 0x25c428881490ef2 0x285e0b089af14e6) (w 0x8346528d230701 0x2e240a54c4192be 0x2ba4172800f1882 0x15b460287811056)) (q (w 0x154c2be85290726 0x154a574c1c50b16 0x280c5494b898b02 0x1f9a501c16114e6) (w 0x25e450181490ce2 0x1312501c52902c2 0xb9408c83310b4e 0x280e2a984f11406)))))))))) (q (q (q (q (q (w 0x280c52e8459142d 0x15b457484f1180a 0x280e29485530726 0x5840d986711001) (w 0x285e4f38a3c8ce3 0x5843388a770fcd 0x2ba62d383b88ce3 0x19c629486711405)) (q (w 0xaa43d08d8d034d 0x19444c0840b11d6 0x5843ec87f30292 0x280e0d987f29303) (w 0x155c20b841f1302 0x1c424c0c3930fb2 0x2e244c04711892e 0x154c33885890e22))) (q (q (w 0x381c5044981980a 0xabc69b4a09937a 0x3c4c28cf7177a 0x175469f823b04c2) (w 0x107c20b8a5d08fa 0x26044b38b890296 0x1c442ab841d0822 0x19c460285530b12)) (q (w 0x19c62a9857d02c2 0x1dfa4c0c1b30ff1 0x584338877f8a52 0x52c4c088f89713) (w 0x155c20e841112ce 0x1f7c5c485890e22 0x30141c986711092 0x29da0a5c1610aa6)))) (q (q (q (w 0x2aec400455782c2 0x58428783e50fce 0x1c464988cea8ce3 0x52e2a986530295) (w 0x30324c0c2e11ba9 0x306457b4a7799fa 0x2cbe5808b2e9713 0x2d3c025807f0ce9)) (q (w 0x25ac38c84310a1e 0xf9422185790e52 0x7043f9407f82c2 0x1fb403f87988ceb) (w 0xdca03fc8010fea 0x2d924c0c3751302 0x2d2c3d64b65841e 0x19ee0b0867b034e))) (q (q (w 0x2d2e108811d1379 0x23cc59580651aed 0x19d633a884a9883 0x220441c89b30ff5) (w 0x41c0ae49b382c2 0x36d416581a70202 0x19b43fc8a110122 0x21640bb81f511ee)) (q (w 0x267a080c161101e 0x21662a6854f18f2 0x2054445877b112d 0x2d7c1de877910be) (w 0x21640b084590a52 0x2c046bb8b2e90b3 0x52c42c8654933f 0x2cbe450888290b3))))) (q (q (q (w 0x1f43078e050c89 0x23ac4ae81a91a72 0x200452087330e56 0x13760b084dd07ca) (w 0x367c1ac803d0285 0x7ac59784dd043a 0x16840c6837d0312 0x130407a899f0b4e)) (q (w 0x14a459884c3153a 0xc340f544dd8ca6 0x60c12886410b7a 0xdcc1b883b51212) (w 0x60e303860b133e 0x94c2de8ca1001d 0xdf41bc81eb04b6 0x182c0c1818706f6))) (w 0x15b426e818388fa 0x2538a52 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,14794586003383372562438),(29,65289410570967669760229511),(36,247617326743437667335059791901),(61,515044717463179285298995609736),(63,4746440403305650805146601868476444),(76,11678122127),(77,12618090910408166268998),(80,11677712430),(96,29319808793396580555415574),(104,8117414157133615882380),(116,64383048328715367900954771),(127,963870386016411671),(128,539789311267311851881063964719),(135,118477903405421912725274630),(165,1094496220117393564),(166,1094425293093298205),(172,1338782645162543749576811622776838),(174,1825580289944514897476308764278790),(176,95),(184,119859250954395),(185,1094503367077224661),(189,96768768688167),(193,41377150573764955906113997931451637917),(207,1753174),(215,202317388120111),(216,481935189988319249),(218,2028404386284037923462673126735878),(219,846820508149126330986011484182),(221,53199119357155448965939336),(223,1121530463204868153),(225,9150593984536695742522),(226,10470228001),(241,14905419600110310195234),(252,1657384043480326221),(253,10847144907794660253702),(254,411078048925814595148352666896638757109794),(256,788223404620783751),(265,100067437764751),(266,73450729886136926427529384),(270,15033565217),(272,1121523865060548665),(277,128104850071694),(293,163425616307353245215308726278),(294,10994736874783114616842),(295,10994736881380184383498),(297,338961617500282518782922782550399468134458),(306,8633913992245169733770),(319,1941645),(324,51680335159311),(326,166029410254886),(336,792729752825872427),(341,14315123789751940145186),(342,122407096840658888262115334),(344,57180913262609),(357,25840670990358),(361,1338782651207984607975840436797446),(362,11289920813158069854226),(363,282270278373146871828672757766),(365,828762948898177171),(373,102266997989527),(406,1441288232415461408),(420,436899197002973215),(421,614054529363309102598229131288),(435,423370803921633306),(439,6936818042713054355603),(457,1094496220117393467),(458,1378133375638200343),(470,12027736550504451858438),(489,1094495120404390089),(491,435805674616520401644369838214),(492,1094502817254269129),(497,986399382491603098),(500,8929070911221921120426),(501,12765628834200420605963),(502,12175328519691929477130),(517,17594266632209),(521,8929291605748087439565),(528,102816485187731),(531,842269899086766219),(548,96218878451851),(554,15034097808),(555,1657391190574424112),(564,12470404365078758055954),(565,12470512451469814947858),(566,12470512453668838203410),(588,7859263338288086687922),(606,14564253847),(607,73752592532275843088703636),(620,299614436314715732124461498402),(644,29319919523416011876589593),(658,8117553796212875042963),(674,24696946705),(681,123160135155868),(682,3023201),(683,876635),(685,7785422939),(686,1585320400987529296),(687,555396320233986056471815510634630354583562),(688,29319845686869884500394006),(689,183624952004622),(690,73450766923757856256327884),(691,103366643605651),(692,465561775529117575924051373723523234676770),(693,8296213655892576140887563882840074),(694,1053944573560840250),(706,96218677297201),(718,31435871654542306642878486),(728,1058442681200550027),(732,13282196222757367775272),(737,75264635318065311360942248),(744,196820702388294),(750,208914994782253),(753,1058458625931321514),(754,1067481765285863566),(757,11437373169657520209951),(769,1058448728715903022),(777,8195009592078595277545054084071458),(782,13724918087124272185396),(787,1103498469489172659),(792,13577348622738778431536),(801,8929206034601757237383),(804,3813882065300745560858799776979027927192846367),(808,3539038),(811,14351864145614343323654),(812,58830046756912),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,1896113853172211750),(821,3023169),(822,3514655),(823,3547451),(824,12766200827087896141906),(825,1094492919233421465),(826,123157785034785),(829,4746440403305650805132308150173710),(830,3383583),(833,1117015865104793657),(834,824256049930616982),(837,3318049),(838,3350817),(839,2028481148842970340611066358218758),(840,14647165183078376472610),(841,14499591248083033849922),(842,14315123807345938333762),(843,3187015),(844,56524108186547236784939142),(845,3186983),(848,120960977158219),(849,3186987),(852,3350827),(853,20334444576),(856,3800452647788931833870),(857,28412708573288342992797710),(858,3547439),(859,3186995),(862,36272091640008663909163026),(863,299616552193190518950048956448),(864,297137347494716228791800496162),(865,1914089222441615402),(866,1292563332980850710),(867,3547447),(868,116560246309013),(869,3383611),(870,2069018727022511956627962493747206),(871,15791237168294516752410),(872,986403780672577675),(873,10551929453568162258970),(876,25300500512),(879,3547457),(880,73752592536779443454320793),(881,2028448957264014187361744988487686),(882,3219787),(883,14647165200672710262850),(884,196819494314057),(885,14942313105852063088706),(886,15052993570294320398402),(887,3318109),(889,247605539200129040543652315146),(890,133056745922699),(892,396364600662482975),(894,3023183),(897,10551947470165694996494),(898,3514703),(900,7416487435123968778406),(901,203421664575603),(903,544992735825428536),(904,25568862240),(905,116010826260627),(908,3383643),(909,423388948615282714),(911,3514715),(913,2028478672963555933725056765018140),(914,3357699279667662995487),(915,122408203798455938494070850),(918,64987511112390551940628494),(919,1058466873409683661),(920,12322906983029065572432),(922,51681006272538),(923,73148646149317537614151818),(924,1058472370967634059),(925,51681006338074),(926,972895731106586825),(927,918845935957803149),(928,65288783476248604570755208),(930,62870046276201970373058696),(931,2974017),(932,32644945142686766466457614),(933,534854175943384603354314457224),(934,3481963),(936,1558304301049856026),(938,1666398390298755122),(939,1360166255524700202),(940,1441182120482701337),(941,8929264583050610270409),(943,24763629616),(944,3416435),(945,3449203),(946,413),(947,297140974714950986839901093940),(949,58830046847002),(951,129205167022126),(952,1585320401054597151),(953,32946327961798488759795746),(954,1504258906900848714),(955,100616454479923),(956,58830046847058),(957,36573695815546221785268258),(959,1053963823470067802),(960,136351656902688),(961,968386083560824967),(963,1288047087694594065),(964,69521278372144197561409710),(965,8633918497494601515146),(966,109962371203209),(967,118211795427475),(968,10551947470165694996502),(969,1053958323832209555),(974,1094477526137757862),(977,1040432130981044275),(992,963853886832238615),(1015,842273746773524627),(1027,208915330392156),(1030,828762948562706567),(1038,100616656593031),(1039,1842027226665984034),(1040,117570471193471488694116358),(1042,10551929453568162258958),(1043,282280554205729115229634494482),(1044,121510599155912),(1045,1094493471136735379),(1047,121510733349021),(1050,53332622901280),(1059,119857236893723),(1067,1540348726613663766),(1068,614091710363206884592988119131),(1075,7181418538),(1077,24696913937),(1078,96218677100593),(1101,1094495120471548102),(1102,11678122033),(1103,183624952004678),(1104,7181402203),(1105,196819561537571),(1106,14832836817),(1107,2150183021712667094620374800023562),(1108,128657693294795),(1109,2629919),(1110,247715573772009497),(1111,16624574905800796888285198),(1112,136351858475181),(1113,19260637216),(1114,282280554095039643588122443794),(1115,28411823012470417455759374),(1116,3449209),(1117,8264979067335235330075),(1118,119311441690777),(1119,3383599),(1120,1693419988130259032),(1121,8486484160886587252763),(1122,29319698112917294823981078),(1123,3383390),(1124,1099011913835536565),(1125,1094493471136465043),(1126,2170465435547780508135207559380998),(1127,436900847076114464),(1128,436900846807679008),(1129,247615514018863101733507317766),(1130,3481959),(1131,56631157637158),(1132,454634856505791657618867499522093308493890),(1133,6510313560),(1134,126039482614137331198418970),(1135,216198623455920160),(1136,1711496515891724378),(1137,184175177629744),(1138,71334740879533037279838348),(1139,1094475876802961555),(1140,29058523168),(1141,3547423),(1142,1058448728514674830),(1143,1094477526137757846),(1144,3947963552182848315406),(1145,1094478076094898346),(1146,175925618925600),(1147,3506270),(1148,6308618272),(1149,1058439924568932382),(1150,101167351095319),(1151,13208693013374449803334),(1152,1053965468308422689),(1153,12618090908207934595091),(1154,11142315338119512449038),(1155,10551960974367507341334),(1156,1044962120431952007),(1157,1094477525801844870),(1158,15033663521),(1159,1396182408629731366),(1160,24696913997),(1161,208915330334773),(1162,2028466291749516060052333485178886),(1163,118211527385238),(1164,3023207),(1165,1062978716488294539),(1166,990912328639283339),(1167,2629947),(1168,176475576090666),(1169,96768768655375),(1170,3514721),(1171,436899745148297248),(1172,436899197003104288),(1173,3481935),(1174,3449143),(1175,50032745693198),(1176,3121473),(1177,120407060603014),(1178,3416379),(1179,2580767),(1180,707150362641645626),(1181,102814874558598),(1182,65289927079803932852248712),(1183,599229175598796675348692066443),(1184,202317321011280),(1185,3440734),(1186,3481903),(1187,216198623187435534),(1188,252231819058216982),(1189,15385638519639512858650),(1190,972895730502393991),(1191,3449175),(1192,2028466291749552949036331521163270),(1193,29058531360),(1194,767576023550124882096065527823),(1195,1585320401255530513),(1196,1040432131183337622),(1197,9150593984536427307062),(1198,3416445),(1199,103366643826827),(1200,23689822240),(1201,986407080079573139),(1202,8670811988390934077609),(1203,1062978718233223343),(1204,1058469622188753101),(1205,3383631),(1206,2892111),(1207,58830180974640),(1208,3416411),(1209,1508763056686546982),(1210,2744607),(1211,121508719665298),(1212,136351655919646),(1213,1044962120432017583),(1214,1040432130981970062),(1215,8929260079443331440723),(1216,8965964399368870363290),(1217,1612355193964904486),(1218,118761685377159),(1219,66196252509633430609363084),(1220,8265123215508995563547),(1221,117570471175457090184601610),(1222,972895731307430035),(1223,59378997002272),(1224,1035930179346415643),(1225,517970588104065111),(1226,423355959239426062),(1227,842274297670213779),(1228,3481969),(1229,233653200879664),(1230,103916399558813),(1231,8965964399368870273158),(1232,123159933321309),(1233,129206173802669),(1234,15906513068),(1235,3383659),(1236,120410080493651),(1237,85771570913311),(1238,6494024117452704669832),(1239,1053962165746810910),(1240,12765561280206010277919),(1241,8486511180284925706287),(1242,1121514516997619865),(1243,65289669010057027776749704),(1244,102816753819802),(1245,265743167696142362),(1246,1094477526070509718),(1247,2028404384168011861222355525255174),(1248,15385678985515638415391),(1249,136347294523422),(1250,196823789396038),(1251,467996951341241270804879163528),(1252,1117021357562339383),(1253,216198623455870990),(1254,828762947891413043),(1255,25502244956),(1256,1008927826727501980),(1257,136351656902713),(1258,36271648796553706417479720),(1259,1612345297286389807),(1260,1950088878576943126),(1261,96218408665131),(1262,7969930299079226622057),(1263,128657893703713),(1264,103915594293390),(1265,96218677321870),(1266,1414193508872806426),(1267,3416427),(1268,51681006338090),(1269,102816282927131),(1270,120960976511003),(1271,1094495120404332698),(1272,202317320814640),(1273,3449191),(1274,1013431426891849943),(1275,118211594215559),(1276,995413729243398294),(1277,118211594494102),(1278,120410617782426),(1279,99517681959056),(1280,123709622509772),(1281,102258473967645),(1282,123709890977992),(1283,13872496542762007986201),(1284,601708380297284471357550477462),(1285,69521167570066619963097222),(1286,2730433392477196206094),(1287,1094477526070542490),(1288,119853277724705),(1289,119857237147681),(1290,134706416558269),(1291,27985272906),(1292,119311374540934),(1293,3579091739248066691104),(1294,1094495120471548054),(1295,1094477525197996179),(1296,93468153200689),(1297,10551929440923711389721),(1298,16241975463),(1299,828762948898070675),(1300,2842911),(1301,544999332895195192),(1302,544998783139381304),(1303,21475295279),(1304,2028456387322249135360833805762570),(1305,27985346652),(1306,53332421525578),(1307,57179973746720),(1308,127007620407462),(1309,1053963273782313164),(1310,24294285386),(1311,109412682498185),(1312,193520556802080),(1313,12765561280205473407007),(1314,123709622419609),(1315,1558304301049438237),(1316,21475295273),(1317,86441664356061815668711446),(1318,968376736571383955),(1319,515043509127709532471063355532),(1320,1040432681274515591),(1321,202318260568105),(1322,175929712615456),(1323,4243016880121228558358),(1324,1657384043413250121),(1325,202317388062767),(1326,1035946675981140168),(1327,1099011912359174291),(1328,134156727762995),(1329,876636),(1330,202317388120161),(1331,61057026490673648194666635),(1332,8966176068551893532811),(1333,544987235649716256),(1334,24294285403),(1335,3468397745861227175958),(1336,6510313504),(1337,3407966),(1338,436900846807285789),(1339,7969961829223347151000),(1340,63778922938460),(1341,544999333499224152),(1342,2028466291749516082572530645458959),(1343,12507189738243388162054),(1344,62870046267194771252543623),(1345,8966104026352293486731),(1346,117570471193471488694116367),(1347,58830852178000),(1348,127558852591655),(1349,3514711),(1350,128108541313191),(1351,3473502),(1352,127000640020519),(1353,423355959239458838),(1354,7785513054),(1355,29058596896),(1356,423369154989801494),(1357,4464535452035131523097),(1358,118761685926023),(1359,1612415118556577822),(1360,145657470096019569166547312004427082432546),(1361,940931148387020655640126701602),(1362,16616688732437931716369072554770653190),(1363,3984933620767533563933),(1364,63777848885280),(1365,118761684787223),(1366,8929061901822569136274),(1367,468418345470132256),(1368,63779392700498),(1369,792729753094414482),(1370,53332488683552),(1371,247615514129584100224161562642),(1372,36574027906474746008993826),(1373,1558295504352436253),(1374,85222285721734),(1375,842270998598467723),(1376,824242854582960266),(1377,136903762043084),(1378,1094495670428213395),(1379,544757697290793403921059741836),(1380,118211594018951),(1381,53332488618016),(1382,2744641),(1383,13873608934620693921833),(1384,208914994782300),(1385,1089990971155439762),(1386,1414216051008692274),(1387,8929206035155875692742),(1388,972895730301067417),(1389,1504253958830006342),(1390,8296332500252484392701897606357010),(1391,111834309297498168589451379),(1392,599233709255209286277610487951),(1393,468427693734887456),(1394,393248),(1395,1058466873409249419),(1396,109964518809734),(1397,118207567044679),(1398,827043686533885362014318592070),(1399,62871706699349633019265160),(1400,199018786037837),(1401,136355885252797),(1402,118211594469399),(1403,1040450275608019079),(1404,1089975025887764626),(1405,8929066404872709161106),(1406,11807033199947459985440),(1407,123160135155913),(1408,846779546028187787),(1409,1058449279075721355),(1410,226503153811488),(1411,8929215044004330766538),(1412,8929282601297611768013),(1413,101167351947411),(1414,1666395641519759447),(1415,94909679945352030904270907),(1416,21475827753),(1417,481936841134981167),(1418,16617195862012337758510131421869432850),(1419,136903761952921),(1420,25503178868),(1421,436900847076114463),(1422,12618090910408166268950),(1423,990912328638898323),(1424,65288746528717261354746001),(1425,3579064707751946223647),(1426,8006855317920656318642),(1427,130306826453197),(1428,986403230916870298),(1429,1094478076094898330),(1430,202317321011297),(1431,1053965464550211675),(1432,1121529911972421813),(1433,11142099159290017587238),(1434,196823789404263),(1435,199023081128043),(1436,136355079987377),(1437,36574323072387726801436706),(1438,116009685147786),(1439,6899875013320533721223),(1440,100062068129825),(1441,1360181098931675150),(1442,1013428126947156118),(1443,127558851551271),(1444,1058448728716075162),(1445,8966158069546815512711),(1446,199018785882154),(1447,1558304301117038618),(1448,8929066404873044705419),(1449,202315508850736),(1450,1058448728715903115),(1451,58829241057297),(1452,123615100291544634567647238),(1453,175929981050912),(1454,1711543786435682336),(1455,123709890822301),(1456,175925417476121),(1457,102816485294234),(1458,1040428282691068039),(1459,1058449279075868826),(1460,981904030141407378),(1461,13356032115),(1462,120960977551507),(1463,542274261056892649167654117514),(1464,199018786021418),(1465,73146875099735434166681735),(1466,1094478076094660755),(1467,62871485144761566481203340),(1468,1040428282691272873),(1469,103366643761299),(1470,10551947455322220896270),(1471,8265118744350733107257),(1472,1360178899908419598),(1473,10403111055),(1474,972895730300936330),(1475,8523382168583801094294),(1476,8523368657782637453447),(1477,103915862720668),(1478,103915862761628),(1479,1450016),(1480,98416425255046),(1481,1035946125889290383),(1482,1035946125889290374),(1483,8486488680434569994374),(1484,102265051635847),(1485,1040432681274695830),(1486,981868288160776225),(1487,15906611372),(1488,1040450824424702118),(1489,196825936879654),(1490,1040449725651321031),(1491,11031603344631304355874),(1492,1878064824006098994),(1493,11437499272096421175334),(1494,8929210537655118815371),(1495,130873009199293903900368938),(1496,1089992620221554834),(1497,8486511180284925698087),(1498,71032657030103866371440794),(1499,1099011909875818634),(1500,1414224295198384181),(1501,14020615486986320289900),(1502,9664061455),(1503,1425454),(1504,1504258906229702670),(1505,202317119225873),(1506,1053939631262097546),(1507,123154966773841),(1508,12617969311018801094687),(1509,123159932780577),(1510,12986944728738331623453),(1511,232749654376484134973912326158),(1512,1044962118284271751),(1513,85221816000646),(1514,846779546095444138),(1515,126449676247070),(1516,133055739748507),(1517,824256600088977543),(1518,127007083249801),(1519,842274846889312426),(1520,120406858768467),(1521,101716571013289),(1522,995415378779332754),(1523,1053962723422060682),(1524,6862977020473640075402),(1525,842269349196808334),(1526,824254950485901447),(1527,9150566928848098377817),(1528,833266548525547670),(1529,1504261105521393734),(1530,827014675118119710667733123086),(1531,8966153565944704819334),(1532,833262699832221838),(1533,968374537145409671),(1534,119857237205085),(1535,435806883542358030672054009992),(1536,73450324183863695800156299),(1537,247615514129579596624601300998),(1538,121510666248348),(1539,990912327162749075),(1540,986399381686542483),(1541,15704367134),(1542,7969961829223346929810),(1543,792729753027223687),(1544,6899893028269067485329),(1545,788210208870621318),(1546,96217066512527),(1547,123709286916241),(1548,96768768532615),(1549,990912328102027403),(1550,128652524994609),(1551,65289410570967669760229521),(1552,15705284638),(1553,58829979648014),(1554,914332989407846546),(1555,2434136767347830231678982132613144),(1556,119853948690462),(1557,990912328639144093),(1558,599232500292505206097327055048),(1559,136355079987368),(1560,1630362445917151279),(1561,119853277749278),(1562,534855084408654759800486330503),(1563,39216688545572550453213186462837874828),(1564,436900844592824345),(1565,136355079921832),(1566,684613670324084766),(1567,14295900304),(1568,8965964399369407144070),(1570,96768768655499),(1571,8929061902373466046630),(1572,73148498570861897797746822),(1573,941344690761965702),(1574,129208119345182),(1575,1053941280596656295),(1576,1008921775722152029),(1577,75263159357832243644145800),(1578,96768767614991),(1579,119860794843274),(1580,103916131229846),(1581,58830382399520),(1582,792729752087707787),(1583,1612380483940573271),(1584,129206173704365),(1585,824254950418817166),(1586,128655142854835),(1587,1117025763930816617),(1588,1094495119531729050),(1589,1053962722885394586),(1590,1414189110826254383),(1591,981870491076845706),(1592,819740354534367366),(1593,12322888959833321889823),(1594,968375087236792473),(1595,8966171564952333508777),(1596,1013431426757615773),(1597,842273747646120104),(1598,134706416476340),(1599,1117012564825276509),(1600,1116992770998689846),(1601,1693419988130259000),(1602,1058449279075877039),(1603,133052652380295),(1604,1094495120471548039),(1605,1012654900665982928595003260938),(1606,990912328102273181),(1607,1098993769745629214),(1608,1058466323049701515),(1609,6899906535768945041562),(1610,8670811983992216232071),(1611,1094477526137757831),(1612,247613398103517356856889974818),(1613,16710893598),(1614,788210208870621322),(1615,128657893728352),(1617,101167351849095),(1619,968374535332282392),(1620,24294285354),(1621,968375087236792467),(1622,1040432681274720431),(1623,93469629595694),(1624,66528171769948),(1626,1094472572160663578),(1627,8080516174183870578843),(1628,196819494297638),(1629,133606165790750),(1630,127001244287006),(1631,62476170260688123431504759353724174370),(1632,11437499272096421175318),(1633,136901614297260),(1634,1504258906229186574),(1635,1094495120404078731),(1636,9003105611335123452051),(1637,824254950418882710),(1638,846779546028318867),(1639,981870484633411611),(1640,1008926170479853643),(1641,6368958896100904042723409526079528),(1642,85768014356507),(1643,963872585039691799),(1644,963870386016215063),(1645,1630414672786972714),(1646,9150620988537844391975),(1647,1094495120403939478),(1648,842273747645841542),(1649,11437373169657520111647),(1650,10588822941716789379103),(1651,1121529911972405426),(1652,123151745146895),(1653,21475221536),(1655,777516413888008653463013933100),(1656,1121498024188764299),(1657,101716705263788),(1658,199018785759279),(1659,62870562861605474578579596),(1660,126454038577185),(1661,1099011913835569335),(1663,118761685672083),(1664,58830180712465),(1665,8744693534779314937998),(1666,36574027811892556764487714),(1667,1950125162796302374),(1668,14020615452899110912028),(1669,1040432681274704047),(1670,55617339620463924637597727),(1671,65289410679054060817121425),(1672,828762948696719399),(1673,297140974715023048830978760738),(1674,747805852612901954708832616486),(1675,58830180925482),(1676,15052993577442286829634),(1677,6863017558368784269427),(1678,123314898239734150616121410),(1679,13356230930569500655723),(1680,27649245216),(1681,103916131229862),(1682,14021182887209833275440),(1683,846779546229514387),(1684,1094495670428459155),(1686,10551947470166701637663),(1687,1089956879851757596),(1688,1116992773615460380),(1689,842272098311438490),(1690,172634801659930),(1692,208914994700379),(1693,117269494108169190139822114),(1694,1825580289944514910987658006249487),(1695,1058458625931436205),(1696,1121523314097201318),(1697,1103503417291497651),(1698,423355959239426065),(1699,788225053955334286),(1700,842269349196734606),(1701,100059182391311),(1702,240188780772735502077399400479),(1703,1116992772810154000),(1704,1062978719373934731),(1705,486442092244361248),(1706,981863890114289680),(1708,8929264565456276480169),(1709,100615380738087),(1710,792372905794208177751364730894),(1712,8043744286519219970071),(1713,136128068440738034159215693611858126782470),(1714,846779545893945483),(1715,119859250946183),(1716,6863008500583537827867),(1717,66498483964537087903039633),(1718,66498779112442267255906444),(1719,66196547657538609962229900),(1720,55617266144289887205113992),(1721,4381495706021814894946548746158214),(1722,65288783476248604570755222),(1724,62870046285209169762017416),(1725,517965638153986074),(1726,85771571437601),(1727,196820702388311),(1728,824242854582894726),(1729,1053942929327014026),(1730,851283145454321821),(1731,65289853400915678606860424),(1732,75263491412736369298186390),(1733,13651108578535833821239),(1735,1053962166686457949),(1736,544750745893543643508466991252),(1737,7969817691493806317718),(1738,1121524414548639913),(1739,19109680895795185690677187267669344262),(1740,98967926169768),(1741,65288156192370657376403591),(1742,102258474082319),(1743,10201341985),(1744,9150566947541339070491),(1745,133597777149982),(1746,8929075414271926919334),(1747,465519862336850895076083253388),(1748,8965959893569615552647),(1749,986403780672282771),(1750,8486470663287348846742),(1751,7933045790086736904206),(1752,1040449725516800150),(1753,118209782145162),(1755,544992186069614648),(1756,1103514962096447634),(1757,8043618171433854951451),(1758,65289927187904618030137497),(1759,156544844363359427010355186348799643697158),(1760,1914121654074990606),(1761,702640713217220636),(1762,7895909108658951888924),(1763,1094495120403849351),(1764,1058442681200779406),(1765,73450914547254989904601288),(1766,940869491805035133013149941794),(1767,1094495670428688586),(1768,1414162721943052317),(1769,15975362285431414972430),(1773,73450729886136374725329030),(1774,8929174493463661822102),(1775,2031713),(1776,56523849801454888566390798),(1777,6936818045460759527558),(1778,842258351797813276),(1779,55616380669045303061651592),(1780,945838393240854617),(1781,1099011914171326642),(1782,56825306493165181198278796),(1783,10469777441),(1784,126450683093025),(1785,842258351462817825),(1786,203417369329699),(1788,11142315338119512449055),(1789,2312442299146564760276648040136722),(1790,120410617757789),(1791,8486497687635838517448),(1792,12766200791903456444442),(1793,8966104026351018393747),(1798,24092540976),(1803,65289853522512868277403784),(1804,990912328303599755),(1805,166029410222094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36ba26ec3b51211 0x47c6cf806b00fa 0x3c1b48187165e 0x183417484dd133e) (w 0x2b0c31d863f083e 0x15b40c1825309ee 0x1e72129c5290ca6 0x94c67d820d0c7a)) (q (w 0x60e294856d0306 0x3502129c67b00fd 0xe4c0c1456d8406 0x60e0a588591152) (w 0x28415784410cb1 0x181e0b088511096 0xdc41ba81631215 0x19141ac8c0c8c7b))) (q (q (w 0x159c131895f0c12 0x19ee2618b3103d6 0x95c4858d27001d 0x2a74620863d0cf6) (w 0x60c30384c10b42 0x14a41c9814b0ca6 0x1d1c47a463d90b2 0x19ee4418b7f14da)) (q (w 0x2dc441f87590f95 0x1ccc39486df134e 0x8ec0d6867b0aee 0x3c0b183751b4e) (w 0x2dd23a3c1610992 0x10ca3a3c74702be 0x2823acc1610882 0x194c2948c410e8e)))) (q (q (q (w 0x2b0c20f84f71662 0x94c33d474782c2 0x5fc05b821d177a 0x94e0bb8529028a) (w 0x241c454ca6d1001 0x1ccc39488eb134e 0x369c0d6867b0aee 0x3d401080a104a6)) (q (w 0xed45a58ac9098e 0x229420f87470016 0x18f426484f71586 0x194c0c186071662) (w 0x14a41c9814b10b2 0x24ec1b9425382c2 0x69c03f87fa8c7b 0x1c8410e8bbd11d6))) (q (q (w 0x5140bf8511016e 0xdcc0b081770a52 0x28457b89850042 0x24042bb407f82c2) (w 0x15da0bfc1611106 0xf942e48c9f1b3e 0x1c643a6872902fe 0x5840a285110e3a)) (q (w 0x1fc26484f706e6 0x154420b841f0c7a 0x94c22c84970c16 0x216432981830c0e) (w 0x1fe29483930296 0x303453b800d0f15 0xabc5de89ca82ff 0x105c11d806119ee))))) (q (q (q (q (w 0x182c007855106f2 0x181c0bf847d092e 0x2cbc6cf80a10726 0x37820bfc1610a52) (w 0xf4157821d177a 0xd6432281430c12 0x181c2de80a102fe 0x5fe0b085290726)) (q (w 0xb9466182070651 0x14a41c9860702fe 0x15dc474873282ff 0x13dc59781611b3e) (w 0x63c0c3817f0992 0x7ac0508189031a 0x181c03f837d06f6 0x14a41c9814b0ca6))) (q (q (w 0x5fe0b0818310b2 0x5fc1da82090b51 0xdec1be81eb0b7a 0xe4c294860700fe) (w 0x60c0a588590ca6 0x5fe38889ce80ff 0x2f3a0c1c2af15c5 0x1fec3e282af0122)) (q (w 0x6e40b0883916fe 0x1dfa0c4c7fb0f8a 0x1fe2c5807f02c2 0x3a104c0951501) (w 0x11041a4425384b6 0x61c12983788c0f 0x18f61728bfb1882 0x298a33dc95d0c9d)))) (q (q (q (w 0x202c3bd47118a52 0x58442a8845109a 0x52c2948b5f077a 0x2c6c3f9471d8726) (w 0x1c74390c84b0882 0x1c760b083930a52 0x2a723a3c4971bfd 0x9744cf83710c16)) (q (w 0x29dc02081428ef7 0x7ac5ef863d0c16 0x6341be8a1f06f2 0x16043bd818706f6) (w 0x15342a78a01073a 0x10603f825d0296 0x63620e841112cd 0x6342c0c7470aa1))) (q (q (w 0x1fc0208aff0b12 0x24470d40418e3a 0x1dee4028cdd0c7b 0x1b543bfc33b0709) (w 0x21160b082af118e 0x20cc404883b1545 0x2d7c1de8529108a 0x1b54539895d0142)) (q (w 0x5840a58041118e 0x2a3c4a280a10ef6 0x58403f80410b12 0x253449d8dda8083) (w 0x162463c8b5f1056 0x1c7403f814b0082 0x1aae35582928e3b 0x7aa38ec71d0ca9)))))) (q (q (q (q (q (w 0x26f428182050ce6 0x9845058db31412 0x10742088d3f0baa 0x162457f87470aa2) (w 0x128467d420580fe 0x27ac2884503892e 0x29cc35a8971051e 0x1c72339c1610ca2)) (q (w 0x14a4390477b8ca6 0x1c860b0877b0726 0x233c5de81ad19ed 0x11040b080a10ce6) (w 0x3c4c282af1366 0x297422c847d0c16 0x19ce0b082610142 0x13dc0c48d9f14e1))) (q (q (w 0x58405085290ce6 0x1c840c68d3f0baa 0x107c20e84170e3a 0x16243a385510822) (w 0x2863bd8aff00fe 0x9846618db311dd 0x10442ea87211a7e 0x1c743a38551083a)) (q (w 0x1fc3bd858915fe 0x24435540a18142 0x8ec0fa87f91422 0x10440c685d51046) (w 0x21dc3a38551083a 0x10457f858910e6 0xe4c424807f0676 0x194c050887d106e)))) (q (q (q (w 0x63408088228083 0x21cc43b85811092 0x52c0208aff0b12 0x28441b839300fe) (w 0x24e4534800e8083 0x31e45af882b129a 0x1a9468a41019092 0x1e7434886b503da)) (q (w 0xd0c19f87330bc2 0x249c5208d530666 0x26d43e18b9d055e 0x21d42e38529040a) (w 0x208c43982e5101e 0x52c0808551031a 0xe4c42480410a06 0x22da020c0a100fe))) (q (q (w 0x1fe0b080810572 0x2863e881c70f31 0x40644381c11009 0x1c6a0a5cb411071) (w 0x30a4400418982c2 0x2cac03288f2840b 0x2864d580a08687 0x10452e87471859)) (q (w 0x2d7c63c875a8727 0x2fec08d800e883f 0xb0c4dd45518662 0x8345cd83310666) (w 0x6960b081a48b03 0x12ca0d4c1610351 0x5842bd44b382c2 0x15de0b085768af7))))) (q (q (q (q (w 0x6aa0d3c161034d 0x58428941ab82c2 0x14460b085108a27 0x15e2287c1610a1d) (w 0x5842ba457982c2 0x12de0b084b68aeb 0x12d225cc1610971 0x58428a44b582c2)) (q (w 0x10c60b084308a2b 0x10ba219c1610865 0x58421a442f82c2 0x19ce0b08994886b) (w 0x286a348c161116d 0x58451646a582c2 0x1c6e0b08a4a8d57 0x2a6a38ec1611531))) (q (q (w 0x584515472182c2 0x1dee0b08a948e8f 0x250a328c1610ca1 0x584539482382c2) (w 0x22de0b088f690b3 0x2bb2463c161151d 0x58456e48cf82c2 0xd9e0b0836691eb)) (q (w 0x2b6a47bc1611525 0x584553490182c2 0x23660b088d8924f 0x27a2468c16111a1) (w 0x584543494382c2 0x235e0b088d692bf 0x1afa4cac1611561 0x58461c46bf82c2)))) (q (q (q (w 0x26ce0b08a7a9357 0x1aca4dac16117e9 0x58453c46b382c2 0x272e0b08cb09377) (w 0x29aa39dc1610e75 0x58468049e982c2 0x219e0b0886693d7 0x25ba504c1611625)) (q (w 0x58447c496f82c2 0x23760b088dc91f3 0x3532505c1611a2d 0x5843584a1182c2) (w 0xa260b082888d63 0x351239ac1610e69 0x5842844a1b82c2 0x28ae0b08d7a8a13))) (q (q (w 0xac2516c1611b6d 0x5840db42b182c2 0x292e0b08bcc836f 0x29d2387c1610e1d) (w 0x58442b4a6b82c2 0x20d60b0883490af 0x241a537c16114dd 0x9c153416182c2)) (q (w 0x241e1718325001e 0xe4a539c02717d9 0xa8c5df4a75940a 0x29ee54584b694f3) (w 0x3fe66c80ff0fe1 0x2efa540c4590971 0xa410b4a87854a 0x2a4e04081a8951f))))))) (q (q (q (q (q (q (w 0x2a4a321c0270c85 0x2aac2194a9591d6 0x2a6e03681929533 0x1bb220fc547083d) (w 0x10ca26dc4db09be 0x342c5df44df873e 0x33ac1c383330552 0x9542c74aa78712)) (q (w 0x2632555c2bb053e 0x244219498d8236 0x130c17f8c7c9563 0x14a44e742ff8656) (w 0x2b764ba856295b7 0x1992571c147034d 0x59c6494aed81ee 0x2400681209627))) (q (q (w 0x2cbe220857a9637 0x2d0633e87290af5 0x19925a5c1610882 0xa3c061801900a2) (w 0x22fc0b081a70522 0x15e25cec0910cfa 0x88c3604bcd92da 0x1b7c35a8d5c979f)) (q (w 0xbfe17f864497db 0x198c0f183350709 0x7bc0f9823d0486 0x1b7c35a8291051e) (w 0x30b60e0880297eb 0x134445b89250ae9 0x310e04881aa9873 0x22da650c8a50285)))) (q (q (q (w 0x32c60d58ca58cda 0x32ce09d88a50179 0x78a661c18f0179 0x10642ea468b8d16) (w 0x1b7c3be8aa299b3 0x200a66ec6510eca 0x22623d7c7af037a 0x2d7c32983bd19ba)) (q (w 0x223440181b30fd2 0x30b4442881710c2 0x1d9436a4ced8a52 0x379a680c38519fb) (w 0x2dc031800f0222 0x66413a8cf69a2f 0x4c409980a91736 0x6cc4014d179a2e))) (q (q (w 0x294468b8d278fd2 0x210419981ad0b0e 0x33b432988990676 0x2cea68bcc2d110a) (w 0x1d4c2fc85f5087e 0x205c43089b30eca 0x16b42648d01068a 0x2242695c6531132)) (q (w 0x108c6808d2b1a2e 0x33b40d68587148a 0x349a68bcc2d110a 0x291468b8d2780ea) (w 0x22140d68ced0b0e 0x349c5224d17985a 0x1cea693cc2d110a 0x27f4429887b02ae))))) (q (q (q (q (w 0x265c40182c301ba 0xcec420832b0e26 0x4c409b800f1a02 0x2e405e801f00c6) (w 0x226468b8d270846 0x6b42c38a450ca6 0x214e616888519da 0xcec0d588ab0709)) (q (w 0xc0419588410216 0x5140af80dd06fe 0x394068819304fa 0x1d4c63385f49a2f) (w 0x2f459c87650b52 0x319e01a80290056 0x39468b80d70325 0x226403e8c67001e))) (q (q (w 0x2102633c27f0bae 0x289c36f877f8efe 0xd40f5800f0ca2 0x2dc681803d026e) (w 0x200c0d987e918ce 0x13c443786531132 0x33b42c3885304fe 0x319e6168885035a)) (q (w 0x64a68bc95d10b1 0x4c609681310e8a 0x8c411285a90b19 0x4cc13e81eb017a) (w 0x64c0cb8a1901da 0x1d16004827f00be 0xbec36f832b0efd 0x4cc0f581990ca2)))) (q (q (q (w 0x2dc681803d026e 0x6cc3f481310e8a 0x214c13f8c671006 0x22640d6858709e2) (w 0x30b44428ced0ca6 0x1d163b287528263 0x35b23bfc5d70bee 0x200c0d987e900da)) (q (w 0x10dc3bf86f5035a 0x22146768131182e 0x9c007477f985a 0x16a411a8c3a90a7) (w 0x3c016802f0b1a 0x30ee0a1813b01ae 0x4f425383010c49 0x3c0cc80d701be))) (q (q (w 0x3bc61d8035015e 0xde40488b429877 0x22fc06d8af9105a 0x129c1a8822711da) (w 0x18940f5837f0daa 0x4ec1998301070a 0x9ec05280af0286 0x189607781950326)) (q (w 0x17a413f827d0331 0x225461d8624917f 0x200c0d9896f0fd2 0x10dc2c18c170efe) (w 0x33b432981ad0262 0x3172098cc2d110a 0x30ec3f44625801a 0x160c60b88030366)))))) (q (q (q (q (q (w 0x2efc3128653035a 0x221409882a9055e 0x338a3bfcced185a 0x210432881ed0d8e) (w 0x28642e28b9b0b52 0x1d405e803d026e 0x35c40181b30fd2 0x28b44488b65001e)) (q (w 0x13c452284fd10de 0x18943bf85870992 0xaa43298899035a 0x33b41578bbf0706) (w 0x1dfe0988c2d110a 0x21be0c981330179 0x161c522889180ea 0x7ac0528bf89687))) (q (q (w 0x2bc03981430602 0x305c0778193032a 0x6cc3f48b430b06 0xabc5df877f1006) (w 0x22140d681310552 0x4c63d78ced185a 0x4c43e681b91005 0x1dfe12e89e28263)) (q (w 0x11042bd896d0865 0x1a9615786a48f5f 0x1cda3e6c9710a29 0x2f9a4b6c2e306da) (w 0x29ca4f1c16901b6 0x33824b6c8ed12da 0x29ce197832b0416 0x10c25a1c00d16dd)))) (q (q (q (w 0x2d242c546fd8dfa 0x2fe63088a0696df 0xcaa616c4610311 0x10dc2174c3b869a) (w 0x319e230851498bb 0x69a676c291177d 0xd92681c70711d6 0x2a543834d2784d6)) (q (w 0x10c44ba87868e0f 0x340e6818430952b 0x2c12695c9e7166d 0x11842884b058eca) (w 0x24de49b83649a6f 0x15e269fc4610971 0x6e44564d418a52 0xe961d28598915b))) (q (q (w 0x231c58289990c61 0x53629a814c8c63 0x351a46ec53511b9 0x12c421a4d4584aa) (w 0x2c126a3c7050356 0x2ea442c4d4d855e 0x14541f58d629753 0xe844b885330a62)) (q (w 0x1c9442c87790752 0x16544ca43eb87ca 0x173e0ef85ce9aa7 0x1c946a9838d07d5) (w 0x21644f385cf08c2 0x10b425c43eb87ca 0x321a2e7c5150356 0x1942643cc9505c2))))) (q (q (q (q (w 0xd405d4a97952e 0x1b0c4634d53812a 0x355e2a78d6a8d87 0x6926aec52f0aed) (w 0x3940c94d5f9156 0x2cc406f800e9ac7 0x79c0f482be9aef 0x363604881a69af7)) (q (w 0x25ba6d3c5d90ef5 0x137c2d44daf8882 0xa8c547829e9b6b 0x36de07082ec951f) (w 0x22da6eac44b0af1 0xf943614dd78e0a 0x376e68b864e9bb3 0x1340098241137d))) (q (q (w 0x19b447b81a706ca 0x26fe42c8935116e 0x378626584cf0dd9 0x1cc254ac0811529) (w 0x10ec37647319bae 0x14ec5654df7887e 0x29ee53d88b69bff 0x272c4214e05874e)) (q (w 0x382630889ba9c0f 0x1a464e980ff0d21 0x309628f8c250a41 0xb02705c1b3070d) (w 0x383e62282a70126 0x241a6afcd5f070d 0x241e19282a700be 0x161a708c1b315c9)))) (q (q (q (w 0x35843fc4e13948a 0x215270ac09b096e 0x290c3ec4e1b8676 0x1faa521c7d10fbe) (w 0x27643284e1d8366 0x387e308860093b3 0xd9a710c23b1285 0x12242364367859a)) (q (w 0x1872711c4b70972 0x1df46ed864b0922 0x19ac52d461d8eca 0x38960d183628cd7) (w 0x23dc38e88211a75 0x194433781b51c4a 0x1bf637e85f69c4b 0x1312577c40f15dd))) (q (q (w 0x1e4c5f344df89be 0x33aa713c00d02d2 0x74c60f466b8cd6 0x38a605f8664983f) (w 0x1632715c4410ac1 0x38b612e82bd16f2 0x7aa717c15f0321 0x1672718c351069a)) (q (w 0x24421a459d8b5a 0x38d60488bbe9c67 0x38de15482af150d 0x274629189d10a4d) (w 0x311271cc1bd1435 0xc94049821d171e 0xabc3ab4e3b8ca6 0x1f140dc87fa8eaf)))))))) (q (q (q (q (q (q (q (w 0x36fc25a4e3d9b3e 0x19cc47b894f010a 0x21cc2698a6b1046 0x36fe3e187f910ca) (w 0x24c61c489311a71 0x200269cc2cb0ff5 0x134c41a4b2d965a 0x2f8425a44d38f6a)) (q (w 0x2f86411894f156a 0x134a71fc2af13e1 0x3d40cf8d9f0596 0x3906670811d022a) (w 0x1fec0dc80f51a71 0x390467081150f8a 0x34e44b68bbe9a73 0xc84651832505ca))) (q (q (w 0x363a4b6cce1023a 0x110452085f70bb2 0x249446389991b3e 0xfac4414d39916e) (w 0x34e43fd888510e6 0x67c476880d0552 0x1f140dc88f89a73 0x19946f04d8f8ff6)) (q (w 0x5446ae87c70f6e 0x203c6df45098a12 0x111c284487b90f6 0x249447b887b0692) (w 0x367c3398085116e 0x134c411894f10ae 0x34e45df8d8f1b3e 0xc9407a835f033e)))) (q (q (q (w 0x4541908ca30022 0x3384172896d023a 0x302c2fa40858ca6 0x111e1d38d3e8693) (w 0x336220ac4150e7d 0x2c5c09044d3881e 0x25fc25a45099586 0x327c0d7473f9c0a)) (q (w 0x2a2c39f819e90af 0xfcc2ea473f916e 0x30cc0c187fa90f7 0x1fea0c1c2cb0ff6) (w 0x25d4719496d9866 0xabc498497582c2 0x3d416587fb0ff2 0xe6c48e86530c1e))) (q (q (w 0x21416c8c7d0c4e 0x23da498c2e51a86 0x58c54d497f81ea 0x2c5e0d6890d043a) (w 0xc9412d8e3b054d 0x16ac0c14c7d810a 0xe6c28486450307 0x8e40f54cd981ea)) (q (w 0x3c40c980a7015a 0x12f42d4873f0232 0x33640c186450992 0x2645df80f50a46) (w 0x1fea056c37506fa 0x1324352c2cb0d4a 0x3d40c1c1830c8a 0x19146ca8c9299b3))))) (q (q (q (q (w 0x1b445d685490976 0x2b42948cd90a96 0x17c0318bbf0012 0x76c52740ad80ae) (w 0x2eb41cb84170232 0x60a0edc55313a2 0x7940ed85231342 0x24c40568b8d1716)) (q (w 0x3d416c82e305ca 0x2efc32983250642 0x31f404c805700c6 0x266042805f06ea) (w 0x3bc09686270c89 0x13a432240ad8642 0x2b409080f1094a 0x2419082d905c6))) (q (q (w 0x16f42c640ad810a 0xb9458b80ad1926 0x264486808500be 0xe4c09040ad8ca6) (w 0x16f411b83e30286 0x25dc31f8c930b7e 0x24fc39f418386ea 0x46471e41db80be)) (q (w 0x132425e85a903b6 0x2b450a81830c8a 0xdd404c81ad121a 0xb8c172806300be) (w 0x24192832101ea 0x1aa04cc653010a 0x243458b818f1052 0x1484165896c815b)))) (q (q (q (w 0xdd405686a50a52 0x243435240ad8992 0x2b40b581631342 0x12ec27984e901e2) (w 0x132432980f50232 0x60e0b5873e815b 0x1cfc29088290da1 0x13ec28084830306)) (q (w 0x12f42d480ad0242 0x2efc00480f50992 0x24c42528b16815b 0x194c0428d430c4e) (w 0x2d2090cc7d177e 0x324c03682370462 0x6b4486821d02c6 0x60c47c8bbe8307))) (q (q (w 0x11045e341838ca6 0x26463e818283b7 0x2b43224183810a 0xb8c17280990306) (w 0x214192832105b2 0x87204cc12118fa 0x163a056c1ad016a 0x214172809904c2)) (q (w 0x5ac0b189a0810b 0x2403783d68133 0x60e65287028243 0x10ca190c52f1421) (w 0x2043cf4325888a 0x7b415788de87af 0x26e40f544a58476 0xf7c51e44f3844e)))))) (q (q (q (q (q (w 0x27c42c28bbe89f7 0x2a1447b45499c7e 0xf0c2f945538ce6 0x253c41145bf877e) (w 0x1a960a281928c4f 0x1cfe47b88fd0e75 0xcba2d2c5a51519 0x11642594829810a)) (q (w 0xc401789bc9263 0x25de0148da8927f 0x13ce507827109e5 0x2caa2b3c567001d) (w 0xb94195833109e6 0x28461b58cb689e7 0x15da542c2831c4d 0x20a41944a8d89a2))) (q (q (w 0x24c61d389309053 0x31f660b846f1475 0x1ec22b3c3430acd 0x36c42c54cd98102) (w 0x345db4ce188f2 0x34e608a8d80976f 0x2e5a513c34d144d 0x75c6ab4b978016)) (q (w 0x104e20e84129a87 0x278a3c1c3970f05 0x79409049e3801a 0x229e0ef88a68243) (w 0x2242483c36d120d 0x12a470a489183a6 0x36061c88d969aaf 0x377a6c7c25d0545)))) (q (q (q (w 0x6f403f4d958c56 0x30060068c0080ff 0x3222450c52f1141 0x22cc0d34d9789e2) (w 0x36a611a85a89167 0x6a255fc16b157d 0xcec3f84add95ba 0x1a8635084309b63)) (q (w 0x248a6dfc28919c5 0xf7c62e49238552 0x3856307874698bb 0x1f40488dc9177d) (w 0x1ffc5eb89829b93 0x200a713c7f7100a 0x11843aa4e3b9396 0x21da720c7f9100a))) (q (q (w 0x219643287a5198a 0x33121e7c3cf0b49 0x25cc5e045a59bae 0x1c142184973874e) (w 0xfde20783f69c87 0x2a5a175c2eb0c19 0x28a40d34e458672 0x11642884a298a22)) (q (w 0x6b40ca81c48a23 0x392619d871c9c8f 0x5d40b880590331 0x36466c8819480b3) (w 0x392e3de834710a9 0x1d42726c33d0e8d 0x954547475182ae 0x1a1611286849c9f))))) (q (q (q (q (w 0x5d2472c3dd11c9 0x18c1fe4e5180be 0x2c00680969ca7 0x395e65281a69cab) (w 0x376272cc96d1595 0x396e4398883193e 0x24323a8c9710ea1 0x18c272ec1ad032e)) (q (w 0x36c44024e5f8572 0x386e70d88309cc3 0x398e3ff8c831009 0x2a52732ccd50e69) (w 0x2a563fd87a7178e 0x2f1e45b866d1b19 0x21cc44183e51529 0x363624f8628952b))) (q (q (w 0xe1a733c335103d 0x39ae43e8e698676 0x1e62736c2bb0b61 0x2d040d34e6f8572) (w 0x39c60898de69683 0xf4739c8bd1279 0x2b926cfc1ad1b3e 0x44c0714e758572)) (q (w 0x16602c81949cef 0x149a73cc3a70965 0x25625d8c5231762 0x17ec2c686050586) (w 0x20f408587fe9cf7 0x39fe22c84b49cfb 0x35f43f081c70f4d 0x2a0e1fa8a82838f)))) (q (q (q (w 0xfd42618abd0a41 0x2af66e78479153a 0x10bc201838f11b1 0x383e12f8e0e9afb) (w 0x246622b89190ba1 0x3462740c89d15c9 0x10f62bb857b087a 0x193c5ae826d0cbd)) (q (w 0x3a0e1c48387043e 0x2cbc51b83c91a31 0xabc2208b9d1482 0x33ac36e89250daa) (w 0x3a1613488a6973b 0x3a1e1b1836100a2 0x1645a8005114d 0x3a263da83471009))) (q (q (w 0x23ca745c33318ea 0x7aa131c34304c6 0x4e2746c2bb057a 0x364069836917c6) (w 0x3a4611d8a0a9d1f 0x3a424d7c461135d 0xf46f389e31852 0x57c5a4880106f2)) (q (w 0x1952614ce8d1822 0x30447478c2906b2 0x6b4746890d007a 0x30244d787f886b3) (w 0x1d46cf83fb0fee 0x3940ca81910a52 0x37cc4cf800f1006 0x24343fd80950126))))))) (q (q (q (q (q (q (w 0x6524d7cc85035a 0x57c07282271942 0xf405d8c11054a 0x24341ac89af1d1a) (w 0x323a1acc1ad1d1a 0x36c6d3860f1386 0x350c4008a450276 0x3a3c0af80e51692)) (q (w 0x304401e81e50702 0x336c60449af9d1a 0x376442c87f913ce 0x2f544008c0b0476) (w 0x304432989af190a 0xd6674681ad06b2 0x34c70485291c8d 0x57c4cf83731006))) (q (q (w 0x194c60581c5100a 0xd6460889af8016 0xd6471e8e8d190a 0x2d2433488229853) (w 0x1fc449d81ed0672 0x23ec4b28095053e 0x19a61af82831b1e 0x19a41bd837d189d)) (q (w 0x1ed44ce837b1d1a 0x200460585ca92cb 0x21644f3829f0476 0x32862068722989f) (w 0x201266dcdd90ff1 0x25946274d9f8ca6 0xdec4ce8e8d0cd2 0x30a2334c7b5038a)))) (q (q (q (w 0x49c516496583ce 0x82c3f8833d0636 0x208c49682a503da 0x3c04a8653100a) (w 0x2c043ff87b5135e 0x38f2093ce3d0cd2 0x2d94213800f135e 0x163a093c669024e)) (q (w 0x49e0938e8d05c2 0x163c4c0816719b5 0x49c1b8823b1816 0x49e33489651002) (w 0xce418b86c70ca1 0xb6464a87f103da 0x57c1b8800f0586 0x32145b38b031d1a))) (q (q (w 0xd7c141812711f6 0x49e0e286690f6a 0x231c5c988d51c4d 0xc8c1068d3301be) (w 0xc7e0f688b1063e 0x1fe429a88dd1c75 0xb0c699814502d2 0x2164411892d062e)) (q (w 0xc7c4cb87f11cc2 0x352414f880503da 0x9443e886531822 0xc7e093890d03d6) (w 0x1de44e58459191d 0xf7c36143238a6a 0x8ec53185290a46 0xc8c3fc8a1106f2))))) (q (q (q (q (w 0x194c40288011816 0x14d43068e3a867b 0x284455987f901be 0xa0c19e88fb1692) (w 0xc24329880506be 0x24343e8831f05f6 0x1dc03783fa863f 0x301c007433d882a)) (q (w 0xfc0498e53140a 0x32146a980bd0172 0x113421383fa882b 0xcf6642833d082a) (w 0xfee32989c31b4d 0x200450281731006 0x298a20acc17089e 0x10543fc86698a6a))) (q (q (w 0x200220acc851002 0x19a664287f90cd2 0x19a46048427001d 0xc7c19e84151aa6) (w 0x6b4093890d0fa2 0x49c0f38358863f 0xdc46958858867b 0x192c4e1880305c2)) (q (w 0x200460586531a2e 0x180432989c286b3 0xb8440188590ec2 0xd6447d83710586) (w 0xd66746835f0506 0x348c20ace611a01 0xa5615482950ca6 0x2542c5820f054d)))) (q (q (q (w 0x1fe40b58169001e 0x200432988050646 0xc2417d829506f2 0x9fc10442959d1a) (w 0x1ce44b3800f182e 0x1fe428e80df08ea 0x200c2c48cb50c1a 0x8265a481451396)) (q (w 0x325401a802d0271 0x1fe40b58169001e 0x194c40282090a6a 0xc2418082951692) (w 0x3a341ac82fb060e 0x49c3e8890d063e 0x3a104c33d035a 0x2dec7468371190e))) (q (q (w 0xa0c47d8c851606 0x15cc3fd429586be 0xe0c27f896f139e 0x4e407a83191cc2) (w 0xd44ae892d0e82 0x1fc400788591046 0xb0c16c82df05f2 0x200218fc0ed035a)) (q (w 0x8ec0b387f91bb2 0x302c18f837106e6 0x267458082951002 0x49e0938209067a) (w 0xa046668c9d0bc9 0x3a340f5825100e6 0xa540d68b01024e 0x49e104833d133a)))))) (q (q (q (q (q (w 0x6ea140c0e51c5d 0x1c4465d41bb806a 0xc7e4e58804852b 0xc8e40185290ca6) (w 0x5343f94295852a 0x14a4307864c867b 0x1021acc7650efa 0x19a619184ff940a)) (q (w 0x7d4361c9831b3d 0x33ec28187888e23 0xa0c38887f1067a 0x2d7c3e88a050ff2) (w 0x231c46a82950ffe 0xe7219ec32306b2 0x5343f9818d0a06 0xf9c7148c1486b3))) (q (q (w 0x10cc21a87991bee 0xe7403e84870b4a 0x1fb43fa818d11da 0x1540da418d8ffa) (w 0x2b543278d270a26 0x6343f98cd51cca 0x1b0c0f681f103ee 0xcf45df83590fe2)) (q (w 0x1fd433487f717ae 0x28143fc85290ffa 0x1c7c3828b5f0fa2 0x1df414a87ff116e) (w 0x2354328866f0eca 0x6366108323118e 0x7c62d688e31781 0x1f5c3cf81b1107d)))) (q (q (q (w 0xa561f284308363 0xc8e0a083030275 0xf7219ecccf1b75 0x19b46a343598776) (w 0x140e12287348777 0x19a6043808d1229 0x108a361c2c30e75 0x6f4205471180c6)) (q (w 0xa545e08da28817 0x238e0de879e8f13 0x20da47dc1bd0f49 0x2f5c69f49659ad2) (w 0xeda401c7f91006 0x36a43ce49af927e 0x26cc3f24a11840e 0x23043ff4ad58fd6))) (q (q (w 0x22e456a81b3100a 0x1d342e44b019046 0xea47114c07918e 0x20145eb8a9e9813) (w 0x34c40d98e60953f 0x1d7e3af85f69823 0x216445b83bb0f99 0x17da1ddc09107ca)) (q (w 0x135c3da47cd855e 0xd5452844d7900a 0x30a641a88869843 0x2fda627c9ef0081) (w 0xd1c3d94bf78016 0xaac599865e990f 0x1722599c335066e 0x1e52204c4010812))))) (q (q (q (q (w 0x1e6410e81b9148a 0xb9c06b8958991f 0x11c427584c2993b 0x335626888d09977) (w 0x336e49285291ba9 0x275a695c7050869 0x189c25c4d3f93e6 0x35266eb8bc09a8f)) (q (w 0x231a6a9c90b1691 0xeac3714d6991aa 0x119c22f8b7100a2 0x2d3c21a8409077e) (w 0x24ac1f282950ef2 0x22dc38f88c70e9a 0x73e0e78e808757 0x2c7a22fc8e30fe1))) (q (q (w 0x2b2a233c477105e 0xd46cd48e38a5e 0x367e18381969b37 0x368e006806d01e2) (w 0x4ea6d4c7450bf1 0x19044144dbb892a 0x223458688688c83 0x1fe2434c59510ea)) (q (w 0x270c73148fb91f6 0xcc411a8c7a961b 0x6e44024dd5865e 0x22ac3c84de78f9e) (w 0x2c5b94e29870e 0x35c61a68d7096e7 0xc7a6ddc49b1b75 0x13c40d68dbd06aa)))) (q (q (q (w 0x1f4429a890d038a 0x2ac63828ab0863f 0x11245df8e2f916e 0x9418f800f03d6) (w 0x32ec6dd8a130262 0x11341ce878f08de 0x2d141cf8437089e 0xd3426180a11642)) (q (w 0x13c40d681191b7a 0x62218fc1c5121a 0x12140708d33067a 0x116424b852917b2) (w 0x284c2618dbd069a 0xc7c2c38119140a 0x24340d681c509e2 0xc7c2c38a050082))) (q (q (w 0x24340d681c509e2 0xebc5cb874a97b3 0x125c5ec83d1180a 0x2d1427885870986) (w 0x24340d6831f0232 0x17041ac4bd9838a 0xcc403d809d041a 0x1d2c364800b001a)) (q (w 0xfc3298b210276 0x6b41cb839909fa 0x2f6405081c5121a 0x1184464813080f7) (w 0x175445b871f0ce2 0x125c2948a1304fe 0x7ac2c384a10a86 0x16c02e8a45073a))))))))) (q (q (q (q (q (q (q (q (w 0x2f640cf807100de 0xfc01e80b9121a 0x2840e281ad0176 0x1f6436180e280b7) (w 0x125c2518171067a 0xe745bd85870a86 0x1dc13d8273148a 0x4440d98a2703d6)) (q (w 0xf401f805b001e 0x24340d680b90176 0x174202dc0a1038a 0xe9c037c8c711aa) (w 0x17144bd87e502e3 0x2840e281ad1642 0x239c6978b0084e7 0x25ec03b80bd026e))) (q (q (w 0x2840d685c503d6 0x243432981c5144e 0x9cc5228ccb0992 0x194c03d8e1d076e) (w 0x4444868bd9033e 0x16c006809d038a 0x2f6c007405b8366 0x16a03bca2705ba)) (q (w 0xaec6e48973086e 0x162c0f681eb0b5a 0x256419883510fca 0x2f6c007811111ce) (w 0x67c3298e1d0142 0x71403b890d17b2 0x82c5f481ea80b7 0xb940078095103a)))) (q (q (q (w 0x71403b805b05ce 0x35a44c1405b8142 0xca43f281ed074e 0x7ac1a682dd195a) (w 0x16c049844918c6 0x67c70e80a1038a 0x16e486865317b2 0x32b41948c5f0fc9)) (q (w 0x192c5888cbe80ef 0x1dc161875508ba 0x318c0f582f1069a 0x1f6c3e980930892) (w 0x4de682864a80f7 0x1f92139cd2f0c01 0xccc0888c8312b2 0xb0c5ed8077001e))) (q (q (w 0x1b7c45c807b04e6 0x208c3b0895d11aa 0x34bc42c88c70ca2 0x2f640cf805b0262) (w 0x194c70e80a1038a 0x2bc4391405b921a 0x16243f38ad114da 0x320c26a84cd0fca)) (q (w 0x22e43ed87e30e8e 0x207c1c240779046 0x135431689110dda 0x186430684591792) (w 0x253c03b860f0c36 0x1944411895d0dbe 0x1f6c3e987e310b2 0x21644f385eb0586))))) (q (q (q (q (w 0x194436388c71332 0x1ee5178bbe80ef 0x37bc03b87d700b6 0x194c70e86510dbe) (w 0xfd46344077921a 0x3c3f38145199e 0xb0c08a8a090e76 0x1e74194832f0fb2)) (q (w 0x2efc048829103da 0xe0c60888e700b6 0x231c4a280770666 0x1de4868653038a) (w 0x1124139ce750f2d 0x2efc0ff8a7318f6 0x194c042890d11f2 0x243425240859052))) (q (q (w 0x194c1bc825b177e 0x38aa13dc0851052 0x5146f98de50132 0x3d432987e104f6) (w 0x20a4042832b005a 0x24346e28ab484f7 0x265c52680d718a2 0xb413d800f167a)) (q (w 0x1f8441480850656 0x29c43f040858ca6 0x3144486827b8ca6 0xbc658587130ca6) (w 0x3a1a6c6531219 0xaa45df820b0c4a 0x1b541a6838919d6 0xcbc16183630d96)))) (q (q (q (w 0xbc404287d90656 0x18945df4359828a 0xe2467582a90943 0x19f40d287d08947) (w 0xbc400784a30daa 0x24341ac80f5028a 0xd6604286531732 0x24a43f38bb50fbd)) (q (w 0x1e5c6e182b916ae 0x2efa252c6530fc2 0x12940498543973a 0x1f4c3f1806300c2) (w 0x129632987e10fb6 0x5fc686886d177d 0x27443f387df1342 0x1ac13f80710baa))) (q (q (w 0x194c48687d1094a 0x1c604287d906b2 0x32b455382c31241 0x194c486825f0b16) (w 0x150c11d80850fb2 0x1f6c3e987e300e2 0x194c3f0890d0fa2 0x1f4c3f18b9c80e3)) (q (w 0x194c3f0890d0fb6 0x2e3c151417f8fa2 0x1c4034817f177e 0x194c48687d1094a) (w 0x336c291407186b2 0x1f9c3ef86dd07ea 0xae45ab8d0d0712 0x1f6403887971b86)))))) (q (q (q (q (q (w 0x1f841ac890d010a 0x2032038c7d10ca6 0x3c5ce8bbf171e 0xbc448687d100e2) (w 0x1f843ed87d30fc6 0xf0434740718ca6 0x227c0468b2f010e 0x14a45b683df0ac6)) (q (w 0x1f843ed87d30fc6 0x2162042c0bf0ca6 0xcf451587e91382 0x1f5c32987e10fbe) (w 0x28720bfc35f00e2 0x21213fc11309ee 0x19f4538892b0e52 0x9fc3ee86d30d02))) (q (q (w 0x194c3f088ad0f66 0x2160bf80710fae 0x2140a28c5114e1 0x5fc32987e108fe) (w 0xcd42a9865e810b 0x1f6c3e987e314ae 0x9fe03887d70fd2 0x1ecc0cf84f712c5)) (q (w 0x9fc07a80fb0216 0xadc03887d7010a 0x6d2042c17f056a 0x8ec39a894302a6) (w 0x3c00880950546 0xad45df8797010a 0xaa415782b9056e 0x1f5c3ed87e315ca)))) (q (q (q (w 0x194c48687d100e2 0x2d2450587e68023 0xde411d88f9177e 0x31445b680e107be) (w 0x24343f0852917fa 0x24343f08acb0ca6 0x21600887d90ca6 0x5fe5a48b8b16cd)) (q (w 0x194c3f084410109 0x194c30387e0810b 0x243404281690fbe 0x443ec86530fa2) (w 0xce40e68a96810b 0x194c3f084f70f66 0x2efa0e6c0710fae 0xaa4157827f9832))) (q (q (w 0x45c3d98339160a 0x1c43eb84c5121a 0xa8e3298085001e 0x3cc0f3830b0b85) (w 0x26ac3d940f38936 0x9471b80f3027e 0xa8c018802f0762 0x7344c280710fae)) (q (w 0x194c3f08085001e 0x3cc1da82a281e7 0x3ce042800f039a 0x1f6464a81c704e5) (w 0x1f9c0e781c7841e 0x1f843cb82b912de 0x2440858672839b 0x73e03887d70fa2))))) (q (q (q (q (w 0x25471b896f0fcd 0x73c5df820f038e 0x1f8422081cd121a 0x44042800f0ca6) (w 0x351a008c0f30fba 0xe9c22c87d10216 0x3cc3ee80710fae 0x20d2008c0110fca)) (q (w 0x194c3f0890d0992 0x51436987d081e7 0x22dc565866d18a2 0x1f8448680710fae) (w 0x2a743ee80110ca6 0x44042800f01e6 0x4632987e10882 0x9ea038c90d1595))) (q (q (w 0xabc53c4085869a 0x1f9c4b780f38552 0x18c0428bfd07ea 0x1f84220801100d2) (w 0x243425140858ca6 0x1f842948bfd0a46 0x21432886df0ca6 0x1f8422080710022)) (q (w 0xccc54b40118ca6 0x461a6801100e3 0x285a042cbb71195 0x390a0e3c85907be) (w 0x29142c388b7086e 0x1f440e28091039b 0x16c3e841cf835a 0x441c283891a62)))) (q (q (q (w 0x2b9213dccfd04e7 0x3cc13d8bbf039e 0xfcc031806907be 0x195429481c70fce) (w 0xfd452141c78022 0x25c44ae89cf0fce 0x73e0e383df10b2 0x73c5078d311a01)) (q (w 0x71c4e580f30fd2 0x1fac033806900c6 0x41c0da41c78022 0x1f440f6890f0636) (w 0x1e5c2138c450fb2 0xae415b82b5177e 0x1b1c1c282a9055e 0x1f5c69886510dbe))) (q (q (w 0x443f587db0fc6 0x10942e641cf808e 0x260c11d85d90be6 0x1f9407987e70b5a) (w 0x7b410680930b62 0xaa415c8c450f2e 0x1d943a980110fd6 0x231c46a885913ce)) (q (w 0x73c32886df04e6 0x175c03b8d0884e7 0x1f9c5ec85d50fba 0x2ebc11d82450fa2) (w 0x1b7c3be83850666 0xabc328876511f2 0x443f58273177e 0x32fa13dc1c7039e))))))) (q (q (q (q (q (q (w 0x2eec4e587df0a62 0x1dc3f48bad1a5e 0xd143e88bd90fba 0x1db43be83850682) (w 0x19443b288f90dbe 0x1fac3ed87d3055e 0x1f640e381cf0022 0x9cc5df407784f6)) (q (w 0x79c4ff407780ee 0x73e1d38918838f 0x9ce157863111a1 0x171213dcd31152d) (w 0x10ca11bc3db046e 0xcbc69842a39bae 0x2092178c0110666 0x23ac363838b1b7e))) (q (q (w 0x6d4125430b8dbe 0x243c18d87d1020e 0x3c3eb8d31017e 0x1f5415a820f041a) (w 0x152471f896f03da 0x443f587db0fc6 0x3a0dac23b00ee 0x321c6988a5111ce)) (q (w 0x1dc00887eb0666 0x186c1e28c988637 0x17c43bd870f0c32 0x1f8c0da84091a02) (w 0x443f587db0fa6 0x208c49687650ea6 0x1d342e58a3d00aa 0xc6c52985d9118e)))) (q (q (q (w 0x17642c587650ea6 0x15600887eb0b8e 0x17d42f9881f1bed 0x16b43ed87d30fc6) (w 0x1dca0dac0110fd6 0xf0430d81b51492 0x1f4c5168c83091e 0x1b5400887eb0fb6)) (q (w 0x6d63b2876d0ea6 0x34c417888e71581 0x7b40da8333190e 0x208c4f985d10b36) (w 0x1f9c2c487e50b5a 0x1dc00887eb00aa 0x6d61548b0480ab 0xc6e0898117001d))) (q (q (w 0xbc41acce371609 0xbc64c284c50062 0x4740168d3106b1 0xbc64c2801105e2) (w 0x9ec67f80711955 0x4403b82f1001e 0x1f4c5888dcc80e3 0x443f58d2f0fb6)) (q (w 0x1b543be8b5b00aa 0x1f7426684d50eca 0x443f584c900e2 0xbc62228e5e80e3) (w 0x2652038c1c500e1 0x1dc18d84c308b2 0x1543f48d2f0992 0x1c603880110fd6))))) (q (q (q (q (w 0x35469989b90279 0x39c699435981be 0x192a071c35901c6 0xd661c280e78bda) (w 0x133409b83db8c6a 0x1df403887dd09aa 0x34bc3b286d50eda 0x1fac02a87db0fa6)) (q (w 0x1aac3f540718022 0x1c402a87e90022 0x265c5608a72884b 0x4545b944a380ee) (w 0x2e6c6978ad4894b 0x128c252800f0222 0x10941998c871a62 0x15403b80110fd6))) (q (q (w 0x23e43ea442580e2 0x37044634425884a 0x289c4cb8091188e 0x294402d800f0faa) (w 0x1dc1998d310706 0x34bc56a81c50fa2 0x15403880110fd6 0x443f586ab084a)) (q (w 0x4603880550fd2 0x297202ac2f30c25 0x16e1cc84e908e2 0x1912038c73d14b9) (w 0x11e4612407785d6 0x234c30a899485d7 0x1f414c8db4884b 0x77c5b888148533)))) (q (q (q (w 0x13a63b588828947 0x150e40f87690c39 0xe1c39d819b0631 0x1b1c36f8335058a) (w 0xf1c55045498ca2 0x17d419b840710ce 0x231c4cc838512de 0x369c24886510dbe)) (q (w 0x12da2a9c5d91bb6 0x11a433184330026 0x181451e85070196 0x206437683c30792) (w 0x2a2c382888f10c6 0x1d84463874d116e 0x376c6d3849110b2 0x1c3442a82490bb2))) (q (q (w 0x231c3a685f115e2 0x17642a1881f1bb6 0xadc40c82b503c6 0x37dc4af4249911e) (w 0x150c16689e50492 0x20642a98867103e 0x1944337888f10c6 0x17646ed8da70922)) (q (w 0x2012124c855112e 0x92642a82490a92 0x17b42f784d90d7d 0x136619d8a9688d3) (w 0x1526298845b0ef1 0x20b22e0cb611549 0x4c43288953055e 0x172e0c581428b87)))))) (q (q (q (q (q (w 0x54447b80c70a29 0x64a063c8b70e3e 0x4ec60f80a3105e 0x21ba2e6c1d301ca) (w 0x2f3421845f183a6 0x149c29083df0a52 0x1ca46a0851e8c0f 0x69c681867d07be)) (q (w 0xe22303c607028a 0x9c47646138552 0x17646ec461d805a 0x19c60988ae48c63) (w 0xccc19d8d0b1081 0x170c5728a970552 0x1afe2208dfe8d1f 0xc3607683570619))) (q (q (w 0x173a361c3550655 0x10ca231c4630206 0x173e41a8441095e 0x238a39ec2f912b1) (w 0x2bb426d47698262 0x369c17b8a968f2f 0xf2468c87d3903e 0x257c4308acb11a2)) (q (w 0x22543b2875313e2 0x1f5640b888d0262 0x39c3168a550ecd 0x1d943be86d50ce2) (w 0x218429c88d1091a 0x1632316c1311596 0xccc19a88411a16 0x207c2e18131152e)))) (q (q (q (w 0x346431685f90b87 0x1d4c4468861102e 0x18b60988acb0eca 0x17e42e186fb119d) (w 0x14e431683c10792 0x1d943a9888d102e 0x2b2c46888c71256 0x1da43ea85c70262)) (q (w 0x1fba2e1c131171e 0x11042e1462d841a 0x8c411285a88b87 0x1da61078c948ce3) (w 0x4c4329868f1131 0x26722e1c5c3110a 0x9d45ef468f96f2 0x1f6e3868e228fab))) (q (q (w 0x2a5a2e1c5c30b19 0x1f541b847dd8c5e 0x1f56106829f195a 0xa665e185ab0531) (w 0x148a3efc1570355 0x1f8651e83df15b6 0x1f3c2e186111365 0x23bc25d8cfa8fc7)) (q (w 0xb0c592860c8977 0x12ec3de815706c6 0x183c19989d30f6a 0x19444d98a2d0cde) (w 0x13243f18dcb0f86 0x13bc3e787c909da 0x2ae437580548977 0x193432585310bc2))))) (q (q (q (q (w 0x18443e387bf0f6e 0x208c3b187650efa 0x1f0a02ac5b50446 0x1d8c319805515be) (w 0x1aac3b288230eda 0xffc26485c30c22 0x162427787cf1402 0x11e458744bb8976)) (q (w 0x1aac098860f0fc7 0x19bc36f83870e8e 0x155c3e541318ca2 0x9945df47e58976) (w 0x1fa63088da68fcf 0x170c6e783df180d 0x17643f287c30fd2 0x1f2c27787cf0afa))) (q (q (w 0xb0c65644bb8976 0x1fbe6eb8bf28fcb 0xae440bc1bd15c9 0x2034655800e905b) (w 0xccc4e9891b0586 0x2a5c5df82a91d0e 0x1f1c5ad88f915ca 0x21063e78b110f96)) (q (w 0x218631a83830bf1 0x16d41ac80550e45 0x10dc60b848710c2 0x21040d681b30b0e) (w 0x14a432585d70bbe 0x1b543b6877d126a 0x21644e589990f2a 0x1844463882d0eca)))) (q (q (q (w 0x170c32987cf0fd2 0x12ec2b787c70f7e 0xca202ac7bd0f6a 0x166c26081ed0c16) (w 0x1f242e885ad073e 0x274c19987cb0b12 0x210646388d50f9e 0x3c5c485d10f91)) (q (w 0x183c59d80850782 0x1edc2f686350c72 0x305a042c2a90f7e 0x3a1c2c382c31bd6) (w 0x192c48985290c1e 0x2efc2d880851bb6 0x21041c282a9055e 0x235402a87c70f96))) (q (q (w 0x21644ae8935118e 0x1b7c58887650eda 0x194c3e787bd0ca2 0x1ed40de8795035a) (w 0x298439d40858976 0x1f0c60b815708e2 0x183c29487e30b0e 0x25740428da7139e)) (q (w 0x6b402a8859126a 0x12ec3da81bd0f2a 0x3d453740858f7a 0x18e66448af70f86) (w 0x17d42ec85890f95 0x1b6c62289990552 0x20ac553820d001e 0x1f0a3f1c5ab0f02)))))))) (q (q (q (q (q (q (w 0x28f453683df1b9e 0x1b542c489a70f96 0x1540428781154e 0xebc27f48418ca6) (w 0x18e43f1878112f6 0x1ed43de8055010a 0x13fe42086530976 0x5843e180f51439)) (q (w 0xe2436a867d1a5a 0x1ed427f87b9055e 0x12ec02a80850f7a 0x369c40f8d1c89ff) (w 0x25044888b5b087e 0x194c3e785ad15ca 0x2143e387bf0f6e 0x1d4c36a84ff0f92))) (q (q (w 0x229c1b246398eca 0x2c4449a82b5010e 0x2164572818316b6 0x2143e387cf11f2) (w 0x1f0c0ab87650daa 0x15431c87cb157a 0x194c3de87b50976 0x2a8c2498d1286cb)) (q (w 0xe1c326814702f2 0xef42a387b30712 0xd942948a750082 0x1d9436a86790efa) (w 0x1542fd808509fe 0x1f1c3df87b70f7a 0x354a02ac7b50976 0xaa412e8c91196e)))) (q (q (q (w 0x33ac1c487cb177e 0x19f44ae86d5139e 0x3d40e281a50cfe 0x322423c8a1d0a8e) (w 0x14a402a87b50976 0x194c3e740858082 0x5e62e185291396 0x151c0204085810a)) (q (w 0xb9455f800e86cb 0x2d0a249cc891056 0x2efc2498c0d14ee 0xe7c07a83df12ea) (w 0x226c23c8a1d13de 0x1ecc0e281490f86 0x12ec0a280550f6a 0x216042817906ca))) (q (q (w 0x16a20bcc4851819 0x16b41cf87c9170a 0x109c4af87ef0b56 0x25bc15482af177e) (w 0x1542268c7d0f86 0x194c3e784bb010a 0x2fec00743658b8e 0x20ac1728493884e)) (q (w 0xaa415785c3177e 0x6b44c787810fd2 0x1542ec83650b0e 0x194c3e784bb010a) (w 0x13144158a2486cb 0x2546d9829f001e 0x2efc6c7825d0b62 0x13fe57282a9055e))))) (q (q (q (q (w 0x12ec02a81ad0f02 0x18e61b287cb0ca6 0x17e455c834106b1 0x1b7c3a9877d0bee) (w 0x1edc30886510eca 0x162403843598f7e 0x121c1ac85c308e2 0x2ba45c243598f9e)) (q (w 0x9742d88095053e 0xaa41578bbf1b1e 0x161c60b844f06b2 0x12ec1b287cb0c72) (w 0xd66329808500aa 0x192c4cc87dd0be9 0xd961c48d170db6 0xaa41578493177d))) (q (q (w 0x170c41582e506ca 0x13fc3e585d90fd2 0x10dc2c381ad0f02 0x12ec042805506b2) (w 0x1e5202ac6530f9e 0x1563da8055105a 0x2160408a991525 0x144a1acc5890b85)) (q (w 0x1a521b2c42f0ae6 0x2dda249c52b0a5a 0xa141b044ff80ea 0x33d2142c2cd1756) (w 0x152295c8c70e9a 0x18e607f852d81f6 0xf6602083d91409 0x67a33cc0910fbd)))) (q (q (q (w 0x7421a4781898a 0x14b629687c0803b 0x7aa3d9c0811989 0x1a663428b9b0d32) (w 0x1a044cc892b0531 0x111434c80f50352 0xaa403e800905b2 0x201404987b1037a)) (q (w 0xaa440b87b08533 0x2014153829f0126 0x2a5c1598d3a85b3 0x223c431898b15ca) (w 0x6f410c80471032 0xacc3628a928567 0x20141bc82c3037a 0x109c3d881ed1086))) (q (q (w 0x283c0048217044a 0x308c43e42b385b2 0x6e44a442d9912e 0x20143e780fb13a6) (w 0x255433946999086 0x30a2362c6510d8e 0xc42628b450992 0x3d408588710b0a)) (q (w 0x201457282a90d8a 0xde416186991086 0x8040f54585941e 0x38740de837d0f62) (w 0x20141ba8b630b0a 0x16341bc82b31216 0xdf463f864c8403 0xace5b1837503d6)))))) (q (q (q (q (q (w 0x10c41ff83bf0dd5 0xf7c1fc8615086a 0x16244d1891b0b86 0xeb22c2c27d04ea) (w 0x10d425883bf0036 0x225c16c83e50ef2 0x197c0f186970b0a 0xc5c15982f7066e)) (q (w 0x1c14363877d063a 0x218c45b86510eca 0x99c2cb8819111e 0x1f41bc82c310fa) (w 0x7b41be8c7f17d6 0x9d414f820d1086 0x2fac0f542b386ea 0x161612e8b630efe))) (q (q (w 0x38744388ce51049 0x210c6db8805170e 0x7b4014820d1722 0xacc031829f0b12) (w 0x7ac4d1827506fa 0xb0c5b183750402 0x161403e825d06f2 0x18745cd8af88567)) (q (w 0xdd41bc80971caa 0xaf42c48be30b0a 0x974159820116f2 0x1a5c14c8b508d2f) (w 0x16141598b790b12 0xa6612e820106f2 0x2acc15481bd1165 0x51403e88051caa)))) (q (q (q (w 0xace3d8825d0532 0x22dc3368e1d034d 0xacc04a800f02be 0x201402f814500fa) (w 0x111416c42b38532 0xccc19388428d2f 0x1732193c387104a 0x379c0808d43148a)) (q (w 0x1b5433683271c3a 0xde43b288b70536 0x11ec07080d510e2 0x5a472a8be713c6) (w 0xacc402807d001a 0x1ec40de8804864f 0x25c03186d08b9b 0xacc2c78dc708f2))) (q (q (w 0x3a0a34cc327182a 0x51457046c58a52 0x201445b866d0f0e 0x30542e687b10566) (w 0x395a3dcc699064e 0x13cc42147bf828a 0x1efc50d80f50216 0x173434c88710f72)) (q (w 0x1f41938c150f62 0x1f434b4327900a 0x170a2e6c3270566 0x1a3c5ea4697943e) (w 0x17646ec823b0402 0x1a3e4028e1d02be 0x387416f837b06dd 0xa5c15d82bd03d6))))) (q (q (q (w 0x225a1b7cc15100a 0xacc193887d0d1e 0x17343d8836f182a 0x1a3e5fb85c286df) (w 0x21c41d685970756 0x223c43187790962 0x10d400d80f51032 0xeae1f288c71256)) (q (w 0xeac20385310d29 0x55432b86650de2 0x10d40d383bf0036 0x22dc339892b0cda) (w 0x223c43182d9118e 0x225c43e83e51032 0x1ec460a836f017e 0xacc03e83270b9a))) (q (q (w 0x39bc58242b3900a 0x50a193ce6105b3 0x8d611b85c5046a 0x10fc2fc83830e1d) (w 0xdbe3b287530b6a 0xd041a287731a49 0x6cc00843ab870a 0x2f5c31384b2875b)) (w 0xeb42c4896908b2 0x13c40cf8a450992 0x2e6c1c5121a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,18943649122957368540276134029824450600),(3,14794586003383372562438),(8,1277980),(14,1504242960089333767),(29,65289410570967669760229511),(32,133605495619799),(36,247617326743437667335059791901),(42,123709487775768),(44,544759510679549847462585991314),(45,1121529913314828501),(55,8121016390),(56,1035946675981140177),(59,616567893005278442977163165847),(61,21476261944),(63,30788406132753),(66,827030392408698227363630276625),(76,1008909131271200861),(77,12618090910408166268998),(80,10470162465),(86,8264934056631018258465),(96,29319808793396580555415574),(99,409868250168680467),(104,8117414157133615882380),(113,4381463517766556177396218415202451),(115,208914994765873),(116,64383048328715367900954771),(121,11409670193),(127,117659959230487),(128,136354475212833),(135,118477903405421912725274630),(144,53199119357152700186869899),(147,842269347316768798),(152,66499000721049335636647992),(155,940871004142955318512032620578),(165,123157516566561),(166,133596770164765),(172,1338782645162543749576811622776838),(174,1825580289944514897476308764278790),(176,1288055334098952214),(184,8121016407),(185,1094503367077224661),(188,599228873441254880664056168594),(189,96768768688167),(191,8670811983992618975386),(193,409860003831472142),(196,50583642456090),(198,123709890822174),(207,1753174),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(215,202317388120111),(216,70728875764939349811445791),(218,11878727712),(219,103371644061172647422779414),(221,435807185773817442327222927495),(223,1121530463204868153),(225,9150593984536695742522),(226,10470228001),(227,12148154512),(230,68010194839537618461999118),(231,544994935452655664),(237,15033565265),(241,14905419600110310195234),(248,4464575984433455562766),(252,1657384043480326221),(253,10847144907794660253702),(254,411078048925814595148352666896638757109794),(256,74961887160650264221007992),(258,128657490796574),(260,6899870499273800163358),(265,100067437764751),(266,73450729886136926427529384),(270,15033565217),(272,1121523865060548665),(277,128104850071694),(282,74961997971732838896312468),(283,16644907145),(292,1117021362931564599),(293,163425616307353245215308726278),(294,10994736874783114616842),(295,10994736881380184383498),(297,842269349062525062),(305,73450877464594764998754476),(306,8633913992245169733770),(313,544988886594871328),(317,1116992773615255580),(319,96767157788718),(320,56826413324833400894414988),(322,777520040665255826518918438959),(324,3288653839),(326,166029410254886),(330,1504261105521393678),(332,9150643509288452178040),(336,792729752825872427),(337,5369282574),(341,14315123789751940145186),(342,122407096840658888262115334),(344,6979706897),(345,1116995523670302840),(357,25840670990358),(361,1338782651207984607975840436797446),(362,11289920813158069854226),(363,282270278373146871828672757766),(364,79168595558430),(365,828762948898177171),(373,73450361095387682943762578),(376,66526426431505),(383,616567288136468207895427080342),(389,15975272211790069760031),(390,75264635128894884081279129),(397,118207768879242),(399,968388831131959329),(400,3579078225698459222047),(401,7969808679346279465096),(402,183623139598350),(403,1116992772809949214),(406,1441288232415461408),(414,981886983817388059),(417,1094478076094898315),(420,1657453312712507422),(421,614054529363309102598229131288),(422,16711385121),(428,15772475506),(434,856755456070499190318653775898),(435,517946396431958042),(439,66526359658529),(457,8486497689285307326664),(458,1378133375638200343),(466,1612345848116207689),(469,7708226869975078860560408479399970),(470,10469253151),(477,3948013107171844939802),(487,15637995687),(489,1094495120404390089),(491,819734300642762767),(492,1094502817656971479),(493,14021219025409132101688),(497,986399382491603098),(500,8929070911221921120426),(501,517972787127312415),(502,12175328519691929477130),(507,128657491894475),(509,123702776520734),(516,199018785939533),(517,2080587793),(521,1090001416650145997),(522,136351656050718),(527,8929264586899236511901),(528,102816485187731),(530,2332724719933887174879372567003142),(531,842269899086766219),(535,183623811153990),(536,183623811153934),(537,183623811121166),(538,183623408467982),(542,123323420558933362301485088),(547,12618090917005437362198),(548,96218878451851),(554,15034097808),(555,1657391190574424112),(559,100065222246433),(561,856757880895007686583421976595),(563,986405429805555859),(564,20106926465661123621982246204388687904),(565,12470512451469814947858),(566,12470512453668838203410),(585,117269494288334069109948482),(588,7859263338288086687922),(592,96767426256942),(593,199027308847139),(594,8929061901823173140615),(601,1540279456911474758),(602,1540279456911474710),(603,1540279456911376406),(604,1540278906820018198),(605,1013429227599626264),(606,14564253847),(607,73752592532275843088703636),(617,129206643695786),(619,1116976276444995614),(620,8120623136),(621,123314123386405014953541657),(622,1044962121572802695),(623,12323397936965059477518),(628,8634085085595334041626),(633,1094477526070411414),(637,24295071851),(639,515045021133498247701884706958),(641,58827831894042),(644,9187455941986816770182),(647,1558296054712647754),(648,1558361475721682970),(649,1558296054712582170),(650,1558295504352788506),(658,8117553796212875042963),(661,7181131823),(662,1013393482733314071),(673,36271980932531419846418466),(674,24696946705),(676,58829979705429),(680,7932924208295196278922),(681,264949393987797704905515728930),(682,3023201),(683,876635),(685,7785422939),(686,1585320400987529296),(687,555396320233986056471815510634630354583562),(688,29319845686869884500394006),(689,183624952004622),(690,73450766923757856256327884),(691,8965964399369407094918),(692,465561775529117575924051373723523234676770),(693,8296213655892576140887563882840074),(694,1121523314097250473),(698,1585320401323098192),(699,1585320401323098144),(700,1585320401323032608),(701,1585320401054597152),(704,69822218379288214656778266),(706,1058448728514576526),(718,36573806387904480635379734),(722,56630687440910),(728,1058442681200550027),(732,13282196222757367775272),(735,202317387866183),(736,3568255355678995814374085643310471410817900550),(737,1982578),(741,547234786147519752868272906376),(742,8966176086146361294881),(743,12322861938232738897934),(744,196820702388294),(750,208914994782253),(753,1058458625931321514),(754,1067481765285863566),(757,11437373169657520209951),(760,4462667441651053929332178511077516),(769,1058448728715903022),(771,66196436693305051794628622),(777,21476286496),(782,1058448728514551943),(786,96768768565387),(787,343),(790,8523238035801190350995),(792,7181393962),(796,8301854571868054609943),(798,166029410222111),(800,1121524412870746278),(801,1089990971020664967),(804,3813882065300745560858799776979027927192846367),(808,432),(811,14351864145614343323654),(812,58830046756912),(813,14499438098204019736582),(814,14647012050793696149510),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,2028466291749516060052333485350927),(821,59380137844768),(822,3514655),(823,3547451),(824,127006882013353),(825,17594266599438),(826,123157785034785),(828,10551947470166701629462),(829,27985281116),(830,3383583),(833,1117015865104793657),(834,100617193595030),(837,10662668463157113323554),(838,3350817),(839,1035946121862733938),(840,614082943732197415374876303374),(841,14499591248083033849922),(842,14315123807345938333762),(843,842266599142613106),(845,3186983),(848,12323415953562860650510),(849,3186987),(850,8117288054694178029595),(852,3350827),(853,66528171720760),(856,463901001410535438),(857,2951812344557387202574),(858,3547439),(859,3186995),(862,36272091640008663909163026),(863,6509821981),(864,297137347494716228791800496162),(865,1121496924475826326),(866,117279825469388432710320160),(867,3547447),(868,116560246309013),(869,3383611),(870,2069018727022511956627962493747206),(871,15791237168294516752410),(872,986403780672577675),(873,10551929453568162258970),(876,25300500512),(879,3547457),(880,73752592536779443454320793),(881,2028448957264014187361744988487686),(882,3219787),(883,14647165200672710262850),(884,196819494314057),(885,14942313105852063088706),(886,15052993570294320398402),(887,3318109),(889,247605539200129040543652315146),(890,133056745922699),(892,396364600662482975),(894,486432745187573774),(897,10551947470165694996494),(898,3514703),(899,1508723469435715601),(900,7416487435123968778406),(901,203421664575603),(903,66527433523256),(904,71334740861516985543000203),(905,116010826260627),(908,3383643),(909,10551803340134145040406),(910,30790016974870),(911,3514715),(912,544983387359035417),(913,2028478672963555933725056765018140),(914,3357699279667662995487),(915,122408203798455938494070850),(918,64987511112390551940628494),(919,1058466873409683661),(920,481941791085092944),(922,3959767066),(923,73148646149317537614151818),(924,1058472370967634059),(925,3959832602),(926,8523229028602338467990),(927,6789226010294664552474),(928,65288783476248604570755208),(930,369),(931,66528238829624),(932,32644945142686766466457614),(933,534854175943384603354314457224),(934,3481963),(936,15385066492667177164831),(938,1666398390298755122),(939,166035919855658),(940,183624951971854),(941,8929264583050610270409),(943,59378997067824),(944,3416435),(945,3449203),(946,413),(947,297140974714950986839901093940),(948,8671010148973494280327),(949,58830046847002),(951,129205167022126),(952,1585320401054597151),(954,1504258906900848714),(955,100616454479923),(956,58830046847058),(957,950380),(959,1058448728514699406),(960,118760544583766),(961,118210990121095),(963,1288047087694594065),(964,100954271465316759145529358),(965,8633918497494601515146),(966,109962371203209),(967,118211795427475),(968,10551947470165694996502),(969,1053958323832209555),(971,136129065463146919049809389030130734678022),(974,1094477526137757862),(977,1040432130981044275),(983,436897547064442894),(985,1504258906229301265),(998,202317387923503),(1001,15089918592433411866656),(1002,8523238035801391882410),(1005,1010262439420710375717817466898),(1008,1711566884703518827),(1010,1040432681274695731),(1011,8633913987295756763182),(1012,8121114731),(1015,58829979648070),(1025,103372086837130236761718806),(1027,208915330392156),(1030,828762948562706567),(1038,100616656593031),(1039,1842027226665984034),(1040,117570471193471488694116358),(1041,420),(1042,10551929453568162258958),(1043,282280554205729115229634494482),(1044,1121499123901980838),(1046,253969),(1047,121510733349021),(1050,6510280736),(1058,8120623151),(1059,119857236893723),(1065,83022926962826),(1067,13577857603715317104687),(1068,416),(1072,113652604392412726218588193),(1074,100953792421997818657062926),(1075,876586),(1076,1666464917665529957),(1077,24696913937),(1085,1062978718434410635),(1096,4462667441652123926058495919726737),(1101,1094495120471548102),(1102,11678122033),(1103,183624952004678),(1104,7181443163),(1105,196819561537571),(1106,14832836817),(1107,262473513392659557448776220682),(1108,199027308847134),(1109,2629919),(1111,16624574905800796888285198),(1112,136351858475181),(1113,216190376380416014),(1114,282280554095039643588122443794),(1115,428),(1116,3449209),(1117,8264979067335235330075),(1118,119311441690777),(1119,8744747595017273712788),(1120,1693419988130259032),(1121,8486484160886587252763),(1122,29319698112917294823981078),(1123,424),(1126,2170465435547780508135207559380998),(1127,100957481266341228285886534),(1128,53332220182560),(1129,247615514018863101733507317766),(1130,3481959),(1131,6912786470),(1132,55497419007053436558229601451265015874),(1133,6510313560),(1134,15385679030045859094554),(1135,216198623455920160),(1136,1711496515891724378),(1137,53332421509152),(1138,39216931939441972540383522010923368584),(1139,1094475876802961555),(1140,29058523168),(1141,3547423),(1142,1058448728514674830),(1144,3947963552182848315406),(1145,1094478076094898346),(1146,1012735900393173226457181380626),(1147,17594266632214),(1148,385056),(1149,119856431841313),(1150,101167351095319),(1151,13208693013374449803334),(1152,183624683593798),(1153,12618090908207934595091),(1154,11142315338119512449038),(1155,6899906540717217112215),(1156,1044962120431952007),(1157,1094477525801844870),(1158,15033663521),(1160,24696913997),(1162,2028466291749516060052333485178886),(1163,118211527385238),(1165,1062978716488294539),(1166,990912328639283339),(1167,2629947),(1169,96218407903247),(1170,3514721),(1171,486442091438931997),(1173,3481935),(1174,3449143),(1175,50032745693198),(1176,1540347077950373975),(1177,120407060603014),(1178,3416379),(1179,157783878352922),(1180,707150362641645626),(1181,102814874558598),(1182,65289927079803932852248712),(1183,1094484123408851079),(1184,202317321011280),(1185,3959832618),(1186,3481903),(1187,216198623187435534),(1189,15385638519639512858650),(1190,972895730502393991),(1191,3449175),(1192,2028466291749552949036331521163270),(1195,1585320401255530513),(1196,1040432131183337622),(1197,9150593984536427307062),(1198,3416445),(1199,7181500496),(1200,23689822240),(1202,8043618185727237677083),(1203,1062978718233223343),(1204,1058469622188753101),(1205,3383631),(1206,123159932805150),(1207,7181303856),(1208,3416411),(1210,2730433400723600564246),(1211,1094477526070321287),(1212,136351655919646),(1213,1044962120432017583),(1214,1040432130981970062),(1215,83015275634714),(1216,8965964399368870363290),(1217,1612355193964904486),(1218,118761685377159),(1219,66196252509633430609363084),(1220,8265123215508995563547),(1221,117570471175457090184601610),(1222,972895731307700371),(1223,59378997002272),(1224,1035930179346415643),(1225,517970588104065111),(1226,7785570386),(1228,3481969),(1229,233653200879664),(1230,103916399558813),(1231,8965964399368870273158),(1232,123159933321309),(1234,15906513068),(1235,3383659),(1236,120410080493651),(1238,6494024117452704669832),(1239,8966081500107618345143),(1240,12765561280206010277919),(1241,66528238952536),(1242,100953939833753197487767566),(1243,65289669010057027776749704),(1244,102816753819802),(1245,7785513052),(1246,1094477526070509718),(1247,145657469730894100293893100078064612884498),(1249,136347294523422),(1250,196823789396038),(1251,467996951341241270804879163528),(1252,1117021357562339383),(1253,8121114716),(1254,828762947891413043),(1255,25502244956),(1257,136351656902713),(1258,36271648796553706417479720),(1259,1612345297286389807),(1260,30239925518358),(1261,96218408665131),(1262,7969930299079226622057),(1263,128657893703713),(1264,103915594293390),(1265,1053962721878532243),(1266,1414193508872806426),(1267,3416427),(1268,66524144861216),(1269,7181041681),(1270,120960976511003),(1271,1094495120404332698),(1272,202317320814640),(1273,3449191),(1274,1013431426891849943),(1275,118211594215559),(1276,995413729243398294),(1277,118211594494102),(1278,120410617782426),(1280,123709622509772),(1281,102258473967645),(1282,123709890977992),(1283,13872496542762007986201),(1284,58827831918639),(1285,7181254698),(1286,2730433392477196206094),(1287,1094477526070542490),(1288,8966158060200966676649),(1289,119857237147681),(1290,134706416558269),(1292,119311374540934),(1293,17594266599441),(1294,1094495120471548054),(1296,93468153200689),(1297,10551929440923711389721),(1299,100617461899411),(1300,27808651527870649867649038),(1301,63225878470682),(1302,66527366414392),(1303,21475295279),(1304,2028456387322249135360833805762570),(1305,27985346652),(1306,53332421525578),(1307,57179973746720),(1308,127007620407462),(1309,1053963273782313164),(1310,24294285386),(1311,109412682498185),(1312,193520556802080),(1314,123709622419609),(1315,1558304301049438237),(1317,1585320401054203933),(1319,515043509127709532471063355532),(1324,1657384043413250121),(1325,202317388062767),(1326,1035946675981140168),(1327,1099011912359174291),(1329,876636),(1330,202317388120161),(1331,61057026490673648194666635),(1332,8966176068551893532811),(1333,53332219789341),(1334,24294285403),(1335,409860003831472150),(1336,6510313504),(1340,96768432914478),(1341,48384350666774),(1342,2028466291749516082572530645458959),(1343,12507189738243388162054),(1344,1540347076876484630),(1345,8966176086146227085451),(1346,1053962721878499375),(1347,96768164479022),(1348,127558852591655),(1349,3514711),(1350,12987052816778924843040),(1351,8486322025807343861928),(1352,127000640020519),(1353,1288047087694561297),(1354,70730425570664718646116378),(1355,458784),(1356,12323397936960361390094),(1357,66496823744058005491163275),(1358,118761685926023),(1359,1612425021476233246),(1361,940931148387020655640126701602),(1362,16616688732437931716369072554770653190),(1363,175937364090912),(1364,63777848885280),(1365,1089967328702283921),(1366,8929061901822569136274),(1367,468418345470132256),(1368,1932088225305059359),(1369,792729753094414482),(1370,53332488683552),(1371,247615514129584100224161562642),(1373,1558295504352436253),(1374,8966176086696251818199),(1377,136903762043084),(1378,1094495670428213395),(1379,544757697290793403921059741836),(1380,118211594018951),(1381,53332488618016),(1382,2744641),(1383,13873608934620693921833),(1385,1089990971155439762),(1387,8929206035155875692742),(1388,972895730301067417),(1390,3579001634266345029646),(1393,10551803340134145040398),(1394,393248),(1395,1058466873409249419),(1397,118207567044679),(1399,7564079388915934544008),(1400,199018786037837),(1401,136355885252797),(1402,118211594469399),(1403,1040450275608019079),(1405,8929066404872709161106),(1406,11807033199947459985440),(1407,123160135155913),(1409,1058449279075721355),(1410,3758489632),(1411,8929215044004330766538),(1412,8929282601297611768013),(1414,13873068562588725870622),(1415,94909679945352030904270907),(1416,21475827753),(1417,8080516178031825715357),(1418,16617195862012337758510131421869432850),(1419,8265132239754171080737),(1420,25503178868),(1421,117657945956491),(1422,12618090910408166268950),(1423,990912328638898323),(1424,65288746528717261354746001),(1425,3579064707751946223647),(1427,130306826453197),(1428,986403230916870298),(1429,1094478076094898330),(1430,1657453312712908830),(1431,193520556769312),(1432,1121529911972421813),(1433,7870322672225898957079418149060642),(1434,196823789404263),(1435,199023081128043),(1436,136355079987377),(1437,36574323072387726801436706),(1439,6899875013320533721223),(1440,29319698112917294823981070),(1442,1013428126947156118),(1443,127558851551271),(1445,3579064692907532607510),(1446,199018785882154),(1447,1558304301117038618),(1448,8929066404873044705419),(1449,202315508850736),(1450,1058448728715903115),(1452,123615100291544634567647238),(1453,175929981050912),(1454,1711543786435682336),(1455,123709890822301),(1457,102816485294234),(1458,1040428282691068039),(1459,1058449279075868826),(1460,981904030141407378),(1461,13356032115),(1462,120960977551507),(1463,1035930730579222682),(1464,199018786021418),(1465,8929061901823173116039),(1466,1094478076094660755),(1467,62871485144761566481203340),(1468,1040428282691272873),(1470,10551947455322220896270),(1471,8265118744350733107257),(1472,1360178899908419598),(1473,10403111055),(1476,8523368657782637453447),(1477,103915862720668),(1478,103915862761628),(1479,1450016),(1480,98416425255046),(1481,1035946125889290383),(1482,1035946125889290374),(1483,1035948325248360595),(1484,102265051635847),(1485,1040432681274695830),(1487,15906611372),(1488,1040450824424702118),(1489,196825936879654),(1490,1040449725651321031),(1491,11031603344631304355874),(1492,63779392602162),(1493,11437499272096421175334),(1496,8929210537655118545042),(1497,8486511180284925698087),(1499,134156727279763),(1500,1414224295198384181),(1502,9664061455),(1503,1425454),(1504,1504258906229702670),(1506,1053939631262097546),(1507,25840670990362),(1508,12617969311018801094687),(1509,123159932780577),(1511,297137347494716231541116469282),(1512,1044962118284271751),(1513,85221816000646),(1514,846779546095444138),(1515,126449676247070),(1517,824256600088977543),(1518,127007083249801),(1519,842274846889312426),(1520,66194370657973198062354454),(1521,101716571013289),(1522,995415378779332754),(1523,1053962723422060682),(1524,6862977020473640075402),(1525,842269349196808334),(1526,130872972157180921396854798),(1527,9150566928848098377817),(1528,833266548525547670),(1529,1504261105521393734),(1530,71946493676244855658828510660783128590),(1532,13872496542212252172313),(1533,968374537145409671),(1535,435806883542358030672054009992),(1536,8966104026350548803723),(1537,247615514129579596624601300998),(1539,7248633930),(1540,846853145309220564798737104903),(1541,15704367134),(1542,7969961829223346929810),(1543,792729753027223687),(1545,788210208870621318),(1546,96217066512527),(1547,123709286916241),(1548,96768768532615),(1549,990912328102027403),(1550,128652524994609),(1551,65289410557456870878118033),(1552,1121523313090437255),(1553,58829979648014),(1554,8117553796211801292946),(1555,2434136767347830231678982132613144),(1557,990912328639144093),(1558,517964540790104090),(1559,136355079987368),(1560,1630362445917151279),(1561,119853277749278),(1562,534855084408654759800486330503),(1563,39216688545572550453213186462837874828),(1564,544988887400505424),(1565,824258249557745814),(1566,684613670324084766),(1567,14295900304),(1568,8965964399369407144070),(1569,1288055334031802390),(1570,96768768655499),(1572,73148498570861897797746822),(1573,941344690761965702),(1574,129208119345182),(1575,1094496219915960474),(1577,75263159357832243644145800),(1578,96768767614991),(1579,119860794843274),(1580,103916131229846),(1581,58830382399520),(1582,183632469254214),(1584,129206173704365),(1585,824254950418817166),(1586,128655142854835),(1587,12765664862997775466522),(1589,1053962722885394586),(1590,1414189110826254383),(1591,981870491076845706),(1592,819740354534367366),(1593,12322888959833321889823),(1594,968375087236792473),(1595,8966171564952333508777),(1596,1013431426757615773),(1597,842273747646120104),(1600,1116992770998689846),(1601,1693419988130259000),(1602,1058449279075877039),(1604,1094495120471548039),(1605,1012654900665982928595003260938),(1606,990912328102273181),(1607,977393278989377552),(1608,1058466323049701515),(1609,6899906535768945041562),(1611,1094477526137757831),(1613,16710893598),(1614,8966158051953823932563),(1615,128657893728352),(1616,2211030263823540322784191168659484),(1617,101167351849095),(1618,287),(1619,968374535332282392),(1620,24294285354),(1621,968375087236792467),(1622,1040432681274720431),(1623,93469629595694),(1624,17044175241230),(1625,4482848325663525781442146834940040),(1626,1094472572160663578),(1627,8080516174183870578843),(1628,196819494297638),(1629,1094492921246458006),(1630,127001244287006),(1631,62476170260688123431504759353724174370),(1632,11437499272096421175318),(1633,547232368480420023590592848008),(1635,1094495120404078731),(1636,9003105611335123452051),(1638,846779546028318867),(1640,1008926170479853643),(1641,6368958896100904042723409526079528),(1642,544988887064903712),(1643,963872585039691799),(1644,1116971880478400527),(1646,4464562476382815797282),(1647,1094495120403939478),(1648,8966171582546599796886),(1649,11437373169657520111647),(1650,10588822941716789379103),(1651,1121529911972405426),(1652,123151745146895),(1653,21475221536),(1654,1360182748199043086),(1655,777516413888008653463013933100),(1656,1121498024188764299),(1657,101716705263788),(1658,199018785759279),(1659,62870562861605474578579596),(1660,126454038577185),(1662,321),(1663,118761685672083),(1664,458800),(1667,1950125162796302374),(1669,1040432681274704047),(1670,55617339620463924637597727),(1671,65289410679054060817121425),(1672,828762948696719399),(1673,297140974715023048830978760738),(1674,747805852612901954708832616486),(1676,15052993577442286829634),(1677,6863017558368784269427),(1679,13356230930569500655723),(1680,27649245216),(1681,103916131229862),(1682,14021182887209833275440),(1683,1414190210337841178),(1684,1094495670428459155),(1685,235850210787342),(1686,10551947470166701637663),(1688,1116992773615460380),(1690,172634801659930),(1691,12765664863547799822362),(1692,100615582834826),(1693,117269494108169190139822114),(1694,1825580289944514910987658006249487),(1695,1896072073810731055),(1697,8301958157414907936913),(1698,1058442131310518414),(1699,47834259308566),(1700,56630687957006),(1701,100059182391311),(1702,3758481440),(1703,1116992772810154000),(1704,1062978719373934731),(1705,73450914353572713774268550),(1706,981863890114289680),(1707,103371201177185291808202822),(1708,8929264565456276480169),(1709,100615380738087),(1710,1585320401255989280),(1711,252219173399379990),(1712,8043744286519219970071),(1713,66496823744058005826723980),(1714,846779545893945483),(1715,119859250946183),(1716,359),(1717,66498483964537087903039633),(1718,66498779112442267255906444),(1719,66196547657538609962229900),(1720,55315034689386229911437448),(1721,4381495706021814894946548746158214),(1722,65288783476248604570755222),(1723,75264598230903135491145862),(1724,62870046285209169762017416),(1725,12148154542),(1726,6774587281134563412350251209130054),(1727,196820702388311),(1728,2332724718724998253256490438705158),(1729,1053942929327014026),(1730,851283145454321821),(1731,65289853400915678606860424),(1732,75263491412736369298186390),(1733,13651108578535833821239),(1734,136355885293748),(1735,1058448728581857422),(1736,66497783078335928956305556),(1737,7969817691493806317718),(1738,991329),(1739,8966131050149953347719),(1740,98967926169768),(1741,65288156192370657376477319),(1742,102258474082319),(1743,66497598520821549844570252),(1744,9150566947541339070491),(1745,4462655047742850250367179798225035),(1746,8929075414271926919334),(1747,950379),(1748,6979977264),(1749,986403780672282771),(1750,8486470663287348846742),(1751,7181443120),(1752,100063678767134),(1753,118209782145162),(1754,12323470003356264169486),(1755,1089987120515678387),(1756,1103514962096447634),(1760,1914121654074990606),(1763,1094495120403849351),(1767,1094495670428688586),(1768,1414162721943052317),(1769,15975362285431414972430),(1770,8597025012095827361942),(1771,335),(1772,59380809293866),(1773,884828),(1774,8929174493463661822102),(1775,2031713),(1776,123314123386405015691821122),(1777,6936818045460759527558),(1779,136349643374625),(1780,945838393240854617),(1782,56825306493165181198278796),(1784,126450683093025),(1785,842258351462817825),(1786,203417369329699),(1787,1837523629186359362),(1788,11142315338119512449055),(1789,2312442299146564760276648040136722),(1790,120410617757789),(1792,12766200791903456444442),(1793,8966104026351018393747),(1794,56630755123222),(1795,1116992770864283702),(1796,66528171884636),(1797,175925618794525),(1798,24092540976),(1799,8670757939147554734219),(1800,3221479453),(1801,8302025739450220544153),(1802,134698295296056),(1803,65289853522512868277403784),(1804,990912328303599755),(1805,1116994974383554617),(1806,1116978477548183583),(1807,203417772253234),(1808,11476099122),(1809,846853145309220564801958363154),(1810,1115127104275570395223909618900013957127421958),(1811,13208985775941825642526),(1812,3357573164581626568726),(1813,3579082699059637731350),(1814,8929282580403937681553),(1815,43985163116575),(1816,101717107900569),(1817,1504242962169978911),(1818,11677196303),(1819,11141234737),(1820,2080555025),(1822,15033630753),(1823,202317320814639),(1824,111834788881261705122168862),(1826,3691249689),(1828,66524144877590),(1829,1116994972370288697),(1830,544999332492271641),(1831,71032878224385271357874344),(1832,981886983751221391),(1834,9866182799),(1836,8265123183072328810526),(1837,1053965472737525802),(1838,8265132240304329556001),(1840,136351656124446),(1841,13873068562588792979486),(1843,15089887043596923052066),(1844,175929981067296),(1845,11807033219734508593184),(1846,1058442131310518411),(1847,9664077854),(1848,64986551913254707258335368),(1849,64987289796530653948436616),(1850,262161),(1851,64987511238522682488291475),(1852,1540287703315832914),(1853,13651414869494211698770),(1854,1035927976699158551),(1855,1540347076943732758),(1858,262473513392673069347169959946),(1859,6368939089060275454118814315561000),(1860,136349642858526),(1861,9150553435097082044446),(1862,98967926202513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a66376881f0755 0x16d438783830691 0x1b543a9877d0d32 0x369c3b286190c36) (w 0x29141ff85cd1002 0x1fd43fe81c50992 0xeb41a688050fda 0x16d42f94349921a)) (q (w 0x14fc2c38699086e 0x1d4c3be89cf0a52 0x1d9430c861b0daa 0x1ff44008c0b1b4e) (w 0xdba2e6c7ed0fea 0x2af41b7c19f09aa 0x2182378c3bd140a 0x161c34c84370c36))) (q (q (w 0x2a8c294853f0a7a 0x1b543a9877d0de2 0x6b441187651172 0x16b43f687f50ffa) (w 0xd242e685890ffe 0xeb41a68805035a 0x36a21a4c011121a 0x2efc2da82af087e)) (q (w 0x1b543be82091546 0x14d40a687650fe6 0x1fb440283491426 0x441d687fd0fea) (w 0x30220a6c0a1069a 0x36bc42840018002 0x305c0338d6c8413 0xd2622683f900ba)))) (q (q (q (w 0x10c229fc1bd0f55 0x9d45634589977a 0x6e43ca427784ee 0x6f43da45cd8f32) (w 0x22ba0e5c5cd0396 0x17360ef81e103ba 0x1184378c6111329 0x1e560ab83628ee7)) (q (w 0x233c48084051375 0x13c04686650df6 0x22dc382842f0866 0x5541f38514809f) (w 0x118e0a88462880b 0x10c22e8c5d1109d 0xcd474347b9956e 0x299a3dfc21f059a))) (q (q (w 0xa2c4ec47c18126 0x2012145c367059a 0x11e42e147dd987a 0xbbe2fd82ee88f3) (w 0x170a16ec2dd0b85 0x18842e142e185c2 0x188e31185c28c43 0x170a306c60d0b85)) (q (w 0x17ec2c747df9216 0x182630485c28b1f 0xbb2305c60b0b85 0x17ec24242ed8bf6) (w 0x11c623885c2890b 0x120a23ac4750b85 0x11fc2e144838bf6 0x11f623e85c288ff))))) (q (q (q (q (w 0x170a172c2e50b85 0xba42e1461f8c3e 0xb9e17385c285d3 0x170a37ac5fb0de9) (w 0x17ec2c647e393de 0x1fd653485c28b1b 0x2b5a40bc9bd0b85 0x17ec3ad482b8bf6)) (q (w 0x210644d85c28eb7 0x2c1a436cb0f0b85 0x8542e1486f8bf6 0x21c62fd8b08842b) (w 0x2ab2442cac50b85 0x17ec5a8488d8bf6 0x22662fd8a14912b 0x170a44dcb750b85))) (q (q (w 0x32242e148ad94be 0x232664b85c2915f 0x170a465c8f30b85 0x31dc2e1479d8f3a) (w 0x23ce59885c291df 0x170a485ccc70b85 0x28742e1490f996a 0xf4e1e985c29227)) (q (w 0x170a48cccdf0b85 0x2edc2e149219992 0x252669485c29253 0x3692473c8e70b85) (w 0x17ec6ac49538bf6 0x104e2fd841292ab 0x3772321c5fb0c85 0x17ec62449638bf6)))) (q (q (q (w 0x265e60085c292e7 0x170a4d1ce030b85 0x267c2e140418082 0x5ce0b985c2933f) (w 0x170a4d5cdcf0b85 0x31042e143438686 0x26064c085c29377 0x170a2b2c5650b85)) (q (w 0x17ec39b49bd941e 0xbfe2fd82fe8e6f 0x170a1f4c5fb07d1 0x17ec55549c199ce) (w 0x27be6bb85c293a3 0x170a4ffc5fb1c59 0x23742e14a0f9656 0x13ce27985c291bb))) (q (q (w 0x2bea2b3c5670b85 0x17ec5694a158bf6 0x287667085c2942f 0x170a4bbc9770b85) (w 0x17ec5d8493f927e 0x284650885c2943f 0x170a512cabd0b85 0x98c2e14a43989e)) (q (w 0x1e263c485c284c7 0x200a524ca830b85 0x26bc2e148038bf6 0xbae17585c2935f) (w 0x2dca434c5fb10d1 0x1dc2e14a4d8bf6 0x29466cb85c280ef 0x170a252c5fb0949)))))) (q (q (q (q (q (w 0x32ec2e14a539aa6 0x295e64e85c294ab 0x36da52fc5fb1b71 0x16c2e14a618bf6) (w 0x299e6e385c280b7 0x5e220fc5fb083d 0xf642e141798bf6 0x5360a685c287b3)) (q (w 0x343a2e1c89d19d9 0x94c1ba45018a02 0x14d43b545fb9136 0x226e26486448ed7) (w 0x1c7244ec66f1a69 0x5d40cb4a69859a 0x20d44254a7381a2 0x29de41a883894eb))) (q (q (w 0x6aa541ce150c19 0x132455a4aa1811a 0x147c24a886e9547 0x20e40e48a6a9557) (w 0x29ae32987d70992 0x18cc3f880e71c21 0x1df453588431902 0x13243eb87650eda)) (q (w 0x1844258899481cf 0x21c46d3883e94d7 0x272a556c19f1aae 0x2c7425a845d0e46) (w 0xffc55683c314d6 0x20ec2788a45033e 0x15bc07381771066 0x1db431988b71516)))) (q (q (q (w 0x39e26486110eca 0x18444038ca10c95 0x1aac07389d287ff 0x210a073c4c90c56) (w 0x2c72073c0e70ca6 0x1fa441f4a6b8c4e 0x2ade09980b6955b 0x14a40738aa31071)) (q (w 0x1fc407388390382 0x192c13686669547 0xd143178ae51a32 0x20cc404883b0682) (w 0x2ad43b2877d1086 0xf1c26480e71072 0x2ad43088632956b 0x1db436a8843070e))) (q (q (w 0x7043b884c90eca 0x20e426487650e52 0x1fc23b8c7f101ce 0x161a55ac7d70366) (w 0x1d40a58a450b96 0x2ad40d680b70b97 0x305c2c18d869573 0x6b455c8abd8296)) (q (w 0x2af455a4ab9956a 0x350c5224abd835a 0x2ad400780d70296 0x6b409c80270286) (w 0x2a8c5214abf9572 0x18c02f81230326 0x9c55f800d00da 0x2ad40d681430272))))) (q (q (q (q (w 0x272c52141439572 0x161c551c8430a52 0x18c02f814b0ca6 0x9c0968123001e) (w 0x50c0728abd035a 0x20f2096cab9156a 0x67c2d485d7039e 0x210c59c8423076e)) (q (w 0x291427e84f10afa 0xaa4109814b0ca6 0x240368063017a 0x50455c8ab5157a) (w 0x2f20e7c1ad025a 0x2af455a81ad0b96 0x16a40b8883c8427 0x194c59c8843033e))) (q (q (w 0x84c0a584f10296 0x73c00780290056 0x50c072812d0282 0x4b655a81ad1572) (w 0x50e06f80dd0c19 0x5c6116830103d5 0x153c45880bd0332 0x2ad40d68653182e)) (q (w 0x4b409a814b0736 0x73e522814a826b 0x1d40e74135826a 0x161a09acab5026a) (w 0x3bc0c581cf982e 0x202441d8cdc8427 0x161c29488431066 0x1d41ce8c17077a)))) (q (q (q (w 0xe122a7c1ad156a 0x1d9411386d51c6e 0x1b840ca830903d6 0xccc55a80db01ae) (w 0x7c22bec1ad0276 0x67c40d883d1a96 0x45c60c8e370b52 0x15f4007802f005a)) (q (w 0x161c21b80a50162 0x153c1cc854d046a 0x194c42182130276 0x6b403680730296) (w 0xbe09a812d156a 0x8b40b188530169 0x35c18081eb06fe 0x153445881930332))) (q (q (w 0x29655a81ad0ca6 0x52a058c27506fd 0x4b4095802f014a 0x22c40b880bc814b) (w 0x35c3298c171bda 0x2ad40d6800f0296 0x4b401780a50256 0x7c62948e0682e3)) (q (w 0x48c0c986531545 0x34031805f0296 0x2ad40d6802702e2 0x4ae096802f0256) (w 0x4ac05b8c170295 0x29601781ad014a 0x305c1ad822d0179 0xbc096814b0ca6))))))) (q (q (q (q (q (q (w 0x29409d80ef0646 0xbe55a8135035a 0x17c5798143001d 0x1dc42f884f90332) (w 0x194c5af85870266 0x2ac05480a30296 0xd401f8ab5035a 0xc041ad40a3805e)) (q (w 0x352c478883e814b 0x19c40d80f30baa 0x35c007862500ca 0x160c22688bf027a) (w 0x2ad40d680b9086e 0x3c0b28b688153 0xc2417d860d01be 0x161c0f5877109e2))) (q (q (w 0x29405480b304ea 0xd40c0899d1062 0x6b432980a3007a 0x2ad4017803f16be) (w 0x3bc09981ce8147 0x384a054c03f16be 0xfc5af8075015e 0x66405181928157)) (q (w 0x6b45af80a90156 0x52c017803f156a 0xf9437e402f88be 0x84c09d40a38bb2) (w 0x1fc2057c075148a 0xbe01787bb0372 0x4ae3bf899d16cd 0x2bf2096c02f152d)))) (q (q (q (w 0x111415c89b5159a 0xb4a09ac02f06b2 0x14342ff860505ea 0x10c406181550036) (w 0x2a4c3c383250306 0x20cc404879f07ae 0x22dc382866d005e 0x1d520a1c8230ec6)) (q (w 0x55400d850d05a6 0x69c21984310186 0x20cc40486730306 0x1c143368837005e) (w 0x52e4118763116e 0x259c11d87351061 0x20fc6a285e90baa 0x1e020b8c3df07ca))) (q (q (w 0x5c42178c67073e 0x5c603e80f50346 0x78c41f82b512dd 0x20c40a282ad0256) (w 0x206c0b88a6f11ee 0x52c03e8d4b011a 0x210c6408acf16b6 0x10dc0a18653089a)) (q (w 0xbc41988091076 0x1b5441b80e70fe2 0x1c143b2876d0ea6 0x272a095c8b70e3e) (w 0x7c42c3414b8a52 0x5c607381d70ca6 0x50e3cf84450285 0x20dc0a1812b02e1))))) (q (q (q (q (w 0xbc4355412b8fe2 0x194c4e9879f1086 0xbc2c381d503ae 0x50e095854701ce) (w 0xf5c3c389ed0861 0x151c3f8802f0f3e 0x3a0b8c7050cda 0x7c6237891d153a)) (q (w 0xaa440d8b65001d 0x163c2fb87cd15ce 0x2d6c0f8819f197e 0x121c2338c81159e) (w 0x305c227844d1086 0x1d4c3b681710ca6 0x20243b288b70daa 0x1634073802f1066))) (q (q (w 0x50c21b812b0a8e 0x19f44b580848257 0x5c62a380408287 0x3ca0f8c2b51169) (w 0x84e57287350476 0xbc0ab870300fa 0x2802156c8310fe2 0x75c263858309fe)) (q (w 0x3d403e88af14a2 0x6940d3800f0f3e 0x14840a281650f0e 0x1fc4017819f08f2) (w 0xbc60958547110a 0xd141a082b51549 0x2340968ae50426 0x20cc404883b00fa)))) (q (q (q (w 0x210c41887f1005e 0xad432f42138ca6 0x4b457283450682 0x6a40d381091042) (w 0xab441b82f10426 0xbc41988091076 0x194c42188310fe2 0xd6441e4213994a)) (q (w 0x10c407f8706855b 0x323461583df08f2 0x20f409a883685e3 0x2abc0b885ad05e2) (w 0x4ac01789d30d22 0xae432988430426 0x4d622287f10102 0x13c40a1c1431a41))) (q (q (w 0x111415c87f1005e 0x35241564135826a 0x1fc4040812b033e 0x4d44f5883f088a) (w 0x83c68f41358572 0x37dc2f94171812a 0x369c3e986190c5e 0x20fc2ec8ae5152e)) (q (w 0x20cc404883b06b2 0x20f43298843005e 0xab609587650ea6 0xbc6328802f11d1) (w 0x162a192c02f0711 0xc9619282a91b1e 0x69c3ef814516dd 0xc9403e8093012a)))))) (q (q (q (q (q (w 0x19b436a82f11036 0xab42cb88b70eca 0x4ac10987f1005e 0x1fca09ac1350f3e) (w 0x18d2109cce31756 0x2e82156c33b0db2 0xa2c65842f1879a 0xbc29d8e2a8517)) (q (w 0xbc19643258fe2 0xbc0d2867d0daa 0x45c192883909de 0x162c1da84c701ea) (w 0x14840a289ab07de 0x1fc461587d7115e 0xd6451d432588f2 0x19f43948a4a865b))) (q (q (w 0x162c30e881b02c2 0x132401780f5065a 0x11e43f88c2b0fae 0x22bc1928a011072) (w 0x206c6a58a0c865b 0x131c1cf8a3b11da 0xbc3f88325065a 0x14840a289ab07be)) (q (w 0xc9623c89f714ce 0x22f442189d30261 0xed42c583ef1586 0x13244d58479098e) (w 0x4c61928831115e 0x3d401788f70fe1 0x11e429081450262 0x352c132881a8263)))) (q (q (q (w 0xfbc50e8a0d00fa 0xe7c1e6849f073a 0x1fc426389130c1a 0x3c4a480d701ba) (w 0xf7c0a280670262 0x11e401789ab0a42 0x14a40178a708263 0x4c44fa8839064b)) (q (w 0x175c33d867e865b 0x1fc43eb85d50e36 0x3244524890b1062 0xbc28d80d7001e) (w 0x3d445781310a52 0xf3623c832d1226 0x19fa192c3250261 0x294c418871b1466))) (q (q (w 0x4d43eb89751036 0x1fc430783251072 0xf7c1fa8b910c1a 0x11e401783cd0fc6) (w 0xe7c45781310a52 0xcb448980f51082 0x23ac38d87f0864b 0x14a4017864d0f0a)) (q (w 0x20bc3eb891301ea 0xcb4420858b075e 0x1243f843cd8262 0xf34307860d0586) (w 0x20cc404883b1062 0x20e441787d708f2 0x21042c583af140a 0x1261928131065a))))) (q (q (q (q (w 0x18c4ba82a71035 0x3c368890b07be 0x169c02489e30fe2 0x11e401783250b16) (w 0x3d4420839f115e 0x20d2024c32d1226 0x39c41c84c9005e 0x1174248899481cf)) (q (w 0xc961e383a48263 0x65417e80d305d9 0xbc53b432d86e6 0xf3607a8bec874b) (w 0x21f222fc769001d 0x9ac127448787ca 0x127e199873e849f 0x161a27cc5471855))) (q (q (w 0x47452644ff886e 0x14ee31384b48a37 0x17602e80670325 0x1fea033c1d31535) (w 0x20043cc895f0896 0x1e9c6aa857883a7 0x6b402e890c8a9f 0x27c42aa895680bb)) (q (w 0x1214020444b8896 0x15f61cd854b0aab 0x160e1cd83ef10dd 0x2f9a2e5c0ed0321) (w 0x29fc23645f188fe 0x38146a384890196 0x23dc025808d074e 0x1a0c2f540cb8ce6)))) (q (q (q (w 0x2b942488d1288db 0x17ce6d38a63152e 0x872313c7b90865 0xe44378462f824e) (w 0x19ee19d8d008723 0x217a348cdd7113d 0xd64463874d147a 0x1bc43146d1871e)) (q (w 0x1b4442e838d0ca6 0xe3c1c6869080df 0x1be037838d90b6 0x6a21c7cb031bc5) (w 0x1b7c475838b1246 0x194c1c888628717 0x18a2037c38d00de 0x69a1c6c1e70b7a))) (q (q (w 0x322a1c8c08702aa 0x260207bc06f01ee 0x14c36646299b0a 0x2d04061801b0786) (w 0x2445918b4b0f5e 0xafa00dc06f0882 0x34021e1ca4f04ea 0x25dc05e89d30552)) (q (w 0x58c0078643003e 0xdfc67b815f02ce 0xa0c1e181e703ca 0x75c2778075072e) (w 0x79c6bd8a4e8787 0xa0c0eb83c3158e 0xf0e03a839b072e 0x8cc05a81cb152d)))))))) (q (q (q (q (q (q (q (w 0x7ac1998351045a 0xdf449d89771192 0x232c0be818506f6 0xae40de8b0482fb) (w 0x1f415488b2830b 0x83412e88ed053e 0x1a462a3858689df 0x5b20e7c46f039d)) (q (w 0x3a20b6c52316da 0x79472740e988e6 0x1b4649b81a48d9b 0x11e451289691401) (w 0xed430584c68db3 0x23c04486568dc3 0xf0431946f180de 0x1b8a2d9c5b30b32))) (q (q (w 0x143c28a804b1202 0x135426688d3125e 0x204a025c06f08c2 0x2a5a371c1dd1972) (w 0x1bc518449f893e 0xb6e16d8d1a8dfb 0x1b4c03e81450b09 0x8cc09e4707904a)) (q (w 0x39427881d5127a 0xdf412c83e88467 0x1dfc4ff8e548e7f 0xe1c10f8cd28ee3) (w 0x1e0636f866f0712 0x1e1653d842b11a1 0x2ba3c3c11313f1 0x11dc1ce40ab8156)))) (q (q (q (w 0x2be41785210b06 0xa1223bc6c31bbd 0x249436745838706 0x22dc38286268f5f) (w 0x22ac41247b9886e 0x15fc66147bb9cd2 0x10c1e88b449037 0x44c021c93d0466)) (q (w 0x44417386c29067 0x20f608984c28d87 0x2332429c47d1ced 0x1bc393485b80de) (w 0x1976037865c8e4f 0x198a003c06f000d 0x1bc332466380de 0x15ae037856a8ccb))) (q (q (w 0x1baa373c06f0dcd 0x1bc34a46eb80de 0x1bb603786ec8d2b 0x195a349c06f0d25) (w 0x1bc32d465780de 0x217603788f48cb7 0x19223b3c06f0ecd 0x1bc46c464980de)) (q (w 0x1c8e037872290bf 0x2d62431c06f1675 0x1bc12548ab80de 0x22c60378cbe8497) (w 0x34622b4c06f0ad1 0x1bc2af48b380de 0x232e037898a8abf 0x572410c06f1041))))) (q (q (q (q (w 0x1bc16b415d80de 0x23360378d3c85af 0x136a0acc06f02b1 0x1bc66e44db80de) (w 0x23660378bf491a7 0x3892474c06f137d 0x1bc61348f180de 0x242e0378de091eb)) (q (w 0x10f248ec06f1bed 0x1bc2a9443d80de 0x4de03781368aa7 0x11a22e0c06f0b81) (w 0x1bc169446980de 0x124e037849285a7 0xeaa34cc06f0d31 0x1bc3cb43ab80de))) (q (q (w 0x13e037804e8f2f 0x32a1ffc06f07fd 0x5f44de406f80de 0x51433e81a68197) (w 0xaa4152417d8daa 0x15545f24923977e 0x9de0f482768aab 0x223239fc1e90e7d)) (q (w 0xfec40049378422 0x51c39a43fb921a 0xe1c15c8d4e9293 0x255e32886df15ca) (w 0x25a641f8e69112d 0x2bba4c5c4790a41 0x2bac4c149b5806a 0x9ac12549bf945a)))) (q (q (q (w 0x92e1f28b710b92 0xcaa4f1cd690b35 0x159e17288c90ace 0xc62464c9011215) (w 0xc6619d86370bfa 0x209a31bc1ad15c9 0x1e543cc482784d2 0x1c1443284450f42)) (q (w 0x27b642c8935116e 0x2f043c481850f55 0x1c140cf89ed10ca 0x39bc1c24185916e) (w 0x1eae6528c428f13 0xfe2401c8030fed 0x194c63085c5072e 0x16342d486851baa))) (q (q (w 0x2412e8977053e 0xfe6013802b0416 0x2196005893706b1 0x27b601383f91499) (w 0x2a5c0e58b450309 0x328c19883330586 0x82c1fc886513da 0x254013802b00fa)) (q (w 0x1e8466b807e830b 0xd745f1823b1286 0x6d414f407f8666 0x1fc16c41b584aa) (w 0x82c0da81eb103a 0x73203fc2c30666 0xa7c63083df07de 0x20742a381eb04aa)))))) (q (q (q (q (q (w 0x1fc0d681cb0142 0x194c651833105ba 0x9c03e820b14ce 0x2c4468185012a) (w 0xb6203fc0270416 0xdd42c6814509de 0x7ac58982750142 0x71c4bb833317c6)) (q (w 0x97414f8095030a 0x1fe651820b00fe 0xa94197822d03d5 0x82c0048be917e2) (w 0x82c03f88ed065e 0x1fc5c782a4830b 0x1ddc4a141b58416 0x1b540dc87bd070a))) (q (q (w 0x3a241c241cd8eca 0x194c3b286d5039a 0xaa4153823b036a 0x23b40c28115054a) (w 0x23fa03fc20b00fe 0x2714153418585ce 0x61400741b584be 0x1441b141cd836a)) (q (w 0xc4c47b425586c2 0x14a4616425d8e76 0xfe6220860686bb 0x48a277c1230281) (w 0x3b43a0813909e2 0xe9c69588b68247 0x1dde12f8d508c0f 0x2efa40ec63f1671)))) (q (q (q (w 0xf2447a48659736 0x27b61e48bce938b 0x39a239ec73d1735 0xb4a48fc9e5123e) (w 0xe443398a6f011a 0x1e5a169c8b70cda 0x25ec5df40f981f2 0xf0432b84928f2f)) (q (w 0x142c2178431002e 0x43a00bc39102a2 0x1c0c3c8808d0cb6 0x14bc704410f8722) (w 0x142e5e38bbe8927 0xc8a381c2bb0439 0x7aa4f2c117006a 0x2b40c9803d01da))) (q (q (w 0x1b404981ad0c4a 0x39324fcc90d043a 0x16ac6da49ff8c22 0x287645b8da90e0a) (w 0xbe618282f90c19 0x2152182c64306b1 0x14d400849ff93fe 0x2ecc4ec4a319396)) (q (w 0xa2c6ce8cb093b3 0x22dc558896c8517 0xe7c0498bbf1396 0x285c32184c7001e) (w 0x2f421b840f1652 0x13d445e8075016a 0x26c4439440f807a 0x26c62ba87fb1096))))) (q (q (q (q (w 0x130a519c8cb1961 0x28ca3a5c74b1c2e 0x7bc0f9865f1042 0xa3c1488243047a) (w 0xea519c6510d6a 0xf8a01dc4f5022e 0x2ef415143e387e2 0x28ee1f98c608547)) (q (w 0x220c4258dd30ca1 0x131450b84c6947b 0x10b62168514942f 0x2ee05d841b0169) (w 0x1b640e583c30fcd 0x22bc00484f11402 0x30ac4c589f714ce 0x22f23f3c479029a))) (q (q (w 0x1f9c71e821d136a 0x299c45781ad1356 0x20bc27a8e3c8fcf 0x53445787e718f2) (w 0x24343c1882e8fcf 0x45c5a249b59c7a 0x151c50281c50762 0xf0c4c349b5936a)) (q (w 0x2546bd8bbf01e2 0x139c00580b7017a 0x7140e58a0100ea 0x6b44da858709e2) (w 0x1d46cf8d42930f 0xbc1b389fe93ef 0x28fc01084c712c6 0x8ec4fb814502ce)))) (q (q (q (w 0x9dc15f81eb054e 0xdc3c6801f149e 0x7140e58075130e 0x12ec27384ed1402) (w 0x194c2c384c909e2 0x12ee4da87e7035a 0xac01485a90b19 0x22f403a80b70fce)) (q (w 0x38f401a81ad121a 0x13dc59c84bb043a 0x243445e8075017a 0x87471e8035035a) (w 0x9d40f547e78976 0x2f40cb822d130f 0x7ac1d889b6936b 0x26de03a8073073a))) (q (q (w 0x26dc4ffc985016d 0x279409d814101de 0x87408b80350fce 0x6b425d8e3d121a) (w 0x1f9e0d68c348977 0x8742c3878316bd 0x27fa3f3c1ad0fce 0x72c2c38b5f0072)) (q (w 0x1f9e0d687e71c7a 0xe41ee817907b1 0x15345af894d0762 0x6b471e81cb0b0e) (w 0xea01cc4bb0016 0xee2c38b5f0316 0x50409d80ef136d 0xec10e803513ca))))))) (q (q (q (q (q (q (w 0x6b43f38039022e 0x45c01a874a8073 0x6b401c81c50142 0x37c444040398016) (w 0xaa403e86b10077 0x5e610e8095177e 0x25dc19781751369 0x2ce42d48179005e)) (q (w 0xa427b81170012 0x35ec25d86430056 0x2f40058ac90afa 0x6b401a80b7012a) (w 0x87448688bd00ea 0x350a0bac03909e2 0x2efc6bd83c301e2 0x2c05b80bd012a))) (q (q (w 0x72c03a8c7909ce 0x6b471e80391402 0x108a078c175038a 0x23b41fe81798bca) (w 0xafc0f589f71ace 0x1e3400f8a4f04ee 0x31e403a80f1006e 0x72c27384ed1402)) (q (w 0xe40ba8e3d038a 0xde00481ad0976 0x940e58b450439 0x139c26240398042) (w 0xe401a8e3d182e 0x8601b80250042 0x11c44ca81b91385 0x305c2738a9d08b2)))) (q (q (q (w 0xdc0e580550ca6 0xe61518bbe804b 0xa94153822d1b31 0xe7c018803901e3) (w 0x50421b8b45130a 0x4ec0778c170646 0x840d684f1022e 0x13c43a58025006e)) (q (w 0x2c0d68025022e 0x25bc4ef40258042 0x8b46798d990bc6 0xc405d80f10552) (w 0x2614262839d15de 0x50409d80ef0f06 0xdc21b81ad13ca 0x45c10e890d0042))) (q (q (w 0x1952010c0251c7a 0x38f4010803189ee 0x11ec2924021804a 0x9460d800e804b) (w 0x2efa012c90d0042 0x1f0417b83831466 0x66c11d864d14d2 0x1cec4a1877d033a)) (q (w 0x21fc3fd82cd0eca 0x87433a890d1022 0x17e41cf89dc806f 0x2f403e82a90866) (w 0x2a2401d4039816e 0x194435a86b10522 0x1f4710806a8177 0x243403682af0176))))) (q (q (q (q (w 0x8ec1b040bb843a 0xf2c05d8bbf0f82 0x19bc220803907aa 0x22dc32887530e0a) (w 0x6b416680370eca 0x84007806d0cea 0x87471e803f121a 0x377c51e8bbe806f)) (q (w 0x1f404982a90baa 0x2dc05e826f04f2 0x50448b81eb06aa 0xbc08c8d711642) (w 0x22f429481ad006e 0x20bc01f806d0a96 0x94521821d1c7a 0x2434010800f02ca))) (q (q (w 0x20bc45e8c1e806f 0x152c01b811301ca 0x8744868e3d004a 0x65c07680b0804b) (w 0x130201bc06d00ce 0x2d41e580370a2e 0x22f41ce803f016e 0x1b403183f11ade)) (q (w 0x8744868e3d035a 0x20bc01f8e728073 0xbec6c840bb8a96 0x11ec73b80bb032a) (w 0x6b401c800f01ca 0x8744868e3d0042 0x8448680251266 0xe6010800e804b)))) (q (q (q (w 0x2b9c0b2858f1315 0xe601280390a8e 0xfd429481cf0a3d 0x6cc40283fb1396) (w 0x5340d686530022 0x2ee0e284f10142 0x940108039001e 0x714278883c8073)) (q (w 0x151c58f411788f6 0x9401c847b022e 0x2e41178044804b 0x272c0204039816e) (w 0x45e1578d00808b 0x51451581b90fe5 0x3034238849b0326 0x71400681ad005e))) (q (q (w 0x126c45f86f482eb 0x62e0e281ad08e2 0x2efc0dc8e89022d 0x62c52e897d032b) (w 0x2c4090418b80ca 0x65c0c9830706fe 0x71403681ad0316 0x48404981948243)) (q (w 0x1534329806d02ea 0x305c22781c500aa 0x308a090c44d1402 0x51428189391b3a) (w 0x5d4717880082eb 0xe7c1dc897d177e 0x5d60108119098a 0x4f409d803d0149)))))) (q (q (q (q (q (w 0x28ac14587f2814b 0x1fcc28188008317 0x11c4260839f1c5e 0xc04091418b8316) (w 0x1124312837f0166 0x15340778067001a 0x62c5df4123982e 0xbc05280f50246)) (q (w 0x17c03285d502ea 0x16403388bf028a 0x153432980ef0692 0x10dc0128021035a) (w 0x280460b800d089e 0x28aa052c121089a 0x280c3ec4121908e 0x53418f802f0242))) (q (q (w 0x29601280a50243 0x152090c0250241 0x1fcc0dc8c170f1e 0x2eaa091c021001e) (w 0x2efc154838302f6 0x2efa0bac7cd0bee 0xe0c1578bab02f6 0x1754124417b8552)) (q (w 0x5ec1c2833b0ca6 0xd8411d81750bae 0x1b543a986c70cde 0x10dc16687650ca2) (w 0x263400741238246 0x11340108c171402 0x35c3118d9082eb 0x2e44007860d01d6)))) (q (q (q (w 0x305c50084710986 0x9401081ad0082 0x3ae0528121089a 0x3ac0ba8123005d) (w 0x29601280a518ae 0x44c49e82331895 0x3ae2788021035a 0x12143f783590f59)) (q (w 0x2d14261839f0772 0x30fc27884370042 0x8ec5104121922e 0x32c439a8d0100fa) (w 0x48407a86531a9e 0x23ec0de87a102ae 0x72c05080eb004a 0x1e22091c30f014a))) (q (q (w 0x48c3298e6119fa 0x39ba091c30f014a 0x2fcc3af86ff0ea2 0x6f43d641758bb2) (w 0x6f43f9417b997a 0xccc0bd81750f42 0x116424283591ae6 0x1314261839f0772)) (q (w 0x48c0178119122e 0x23ec27880eb187e 0x6b405281cb0142 0x29621b80250042) (w 0x105c20d8d630909 0xc471e40eb8736 0x48e20c84508063 0xdc03081290159))))) (q (q (q (q (w 0x114420b84d300ce 0x1b471e81ad0dea 0x3c1ac821d121a 0x841dc81230226) (w 0x2b60528e3d0796 0xe6c07580df0909 0x2b4261835908a2 0xee44868e3d035a)) (q (w 0x9401883cb0042 0x1fbc4ef40ad814a 0x945e58437015a 0xc2056c39f014a) (w 0x11c42604031814a 0x48e3528a2a81d7 0x3ac0d684c1092e 0x33c43a0417581de))) (q (q (w 0x277a059ce8d0166 0xa741f2821706b2 0x64c0a280650a2a 0x2cc05a803d0252) (w 0x1b471e81ad0126 0x2712059c21d121a 0x36a44d885df091e 0x25b452d855b055e)) (q (w 0x2efc33c87fd0ff6 0x1c7c32a862b0166 0x22dc39487530cda 0x2f2c21b84a90eca) (w 0x3c71e8ad9024a 0x131407a86750042 0x13042aa882b08b2 0x9405680a50062)))) (q (q (q (w 0x84007806d02ea 0xbc33a821d121a 0x38f4056803115b2 0x44c26240b3814a) (w 0x38f405680310166 0x368c0c94031814a 0x2b60078e51014b 0x344059caf31251)) (q (w 0x1d401c80ad0d1e 0x161c27384ed1402 0xc401280210082 0x38f40e581c5035a) (w 0x184432540ad8b1a 0x34633386ec816b 0x2f405b8e51006d 0x1f43588bbe82eb))) (q (q (w 0x2f405b82a91d1a 0x62e03680ed0252 0x10432a84f10b0d 0x940d680ad0b1a) (w 0x37c6b540ad8062 0x3943c784c3073a 0x394405c41958226 0x1b402c80670162)) (q (w 0x4640c5802e839f 0x1b40ba418b835a 0x64c0c584c482eb 0x13dc01d8e510772) (w 0x3c0ba803f00da 0x38f4012890d0042 0xc40568653043a 0x35ec0e7418b835a))))))))) (q (q (q (q (q (q (q (q (w 0x131410b8129054e 0xdc03283b915b2 0xf401f818b0172 0x38f427b802502ea) (w 0x2434010800f00da 0xc40568653043a 0x2bfc1c9418b835a 0x38f427b80250316)) (q (w 0xee20c5c0ad0ca6 0x44c07284c5183e 0x243410e84f70316 0x8405686531c7a) (w 0x1de42ea89de815b 0x64418081eb04e2 0x4f401e845901be 0x44c0d6893d0986))) (q (q (w 0x62e0128bcb01ca 0x13dc10bc9cb0201 0x107420880410316 0x945af839d00ea) (w 0x307a0c5c5290f1e 0x175c603423389ea 0x277c1fe83e50846 0x9be5e5800d06b2)) (q (w 0x175c42c895d0169 0x1c7c1b28ce8816b 0x9c645b892f0e0a 0x256413bca2b005d) (w 0x108c1ef8271177e 0x131c1cf826f016a 0x37433a8bcb0202 0x13c427b814501be)))) (q (q (q (w 0x62c03a81950326 0x940d68233073a 0x2b43c781130062 0x13c4021418b81ca) (w 0x840d6818b043a 0x6cc0c640438226 0x13c43ad80110b0e 0x6b4021890d029a)) (q (w 0x10e0568031004a 0x1d6c20f83ad0319 0x940d685870082 0x22320c5c0ad0062) (w 0x2b641aa82ff079e 0x28ac0c6c02f0232 0x14a40218675042e 0x55c0c580250082))) (q (q (w 0x62c01286751796 0xf7c1e0889e832b 0x1c1430a85d511ea 0x236c11d85d70bbe) (w 0x250c6ed88b70ab6 0x277c0c689cb059a 0x1fec4e581011142 0x19d409281950ffa)) (q (w 0x10429480431796 0x6360c584a9004a 0x4f402c8301039d 0x464261848501de) (w 0x24340188025035a 0x10c0c5800f043a 0x5d20cac18d0042 0x121426181298252))))) (q (q (q (q (w 0x3c01881ad01de 0x87448680210086 0x48c012818d0316 0x19d40d68195005e) (w 0x84021800f00da 0x6340c5821d121a 0x3ae25f80ea8247 0x4f407581790739)) (q (w 0x9d40f583090602 0x2e41ac803d007e 0x17402c8e51016e 0x9401881ad0326) (w 0x10c007806d015a 0x62c10e890d0042 0x4a2075c123031a 0x3c0128031035a))) (q (q (w 0x63410e80210086 0x48e0c5890d01d6 0xf405e822d0281 0x9f438880b88253) (w 0xe7409481eb0162 0x6b409184c5075e 0x3c03680ad0062 0x63410e80210086)) (q (w 0x243407580ef01da 0x9e461b41238316 0xf401f81eb073a 0x397472880b70172) (w 0x3ac07680ef0246 0x874007806d031a 0x840d6818b121a 0x3ae0218031004a)))) (q (q (q (w 0x39740cc8e51156d 0x48e10e890d035a 0xc409185290089 0x1b427b8101004a) (w 0x24340108043001e 0x11607584f1043a 0x2242091c529100d 0x21644ae8123006e)) (q (w 0xde10e890d035a 0x277c2eb82a90e91 0x1041ac84231122 0x24c7288bbf006e) (w 0x2b4018807d00c6 0xe740128bcb0cea 0x13dc08084eb09ea 0x84021800f00da))) (q (q (w 0x3ac278821d121a 0x1742f384228247 0x2434036804106b2 0x1742114129843a) (w 0x17610e890d00da 0x2d402e8187006d 0x2e409982750252 0x1b40228123016e)) (q (w 0x874007839d0202 0x13ac27a84f7121a 0x6b402180eb09e2 0x2b401880250042) (w 0x10e02f80a4806f 0xff4211827d0bcd 0x29cc1a386ab06b2 0x31e403a80390086)))))) (q (q (q (q (q (w 0x379c26484e709da 0x154329818b1402 0xdc71e81c50396 0x6b40128031015a) (w 0x18c6bc40258042 0x20bc007803f07a6 0x262c3f189fd0f0e 0x840d6816708f2)) (q (w 0x9410e890d1c7a 0xde02081968063 0x940d6816300da 0x57c07288528073) (w 0x94010800f0fbe 0x2d52021c90d1c7a 0x94486804302c6 0x1b1c1c18316808b))) (q (q (w 0xec0fa86b10ca2 0x1ac1ac8bbf00fa 0x874486806d0f82 0x276422c8a3480bb) (w 0xf2c07a83590982 0x1dfc05b8bbf122e 0xfcc03188bd073a 0x114161805d07be)) (q (w 0xdf41bd81eb007a 0x2f2c71e81ad0072 0x98410e806d0062 0x10c0b187f5005e) (w 0x2c5a01cc025121a 0x38f401c80ef0082 0x243402180250062 0x23941d7803a8073)))) (q (q (q (w 0x8c445e839d0d62 0x6b405e84230552 0x1f045df80cb005e 0xf458b80ef00fa) (w 0x39741be837b03d6 0x58c018806b0082 0x94486804300da 0x28a022c21d1c7a)) (q (w 0x179c0228437055e 0x2efc01c89df1796 0x39741be807d0f82 0x58c018806b0082) (w 0x9410e804300da 0xdec0c84045921a 0x25b432c405d81da 0x10dc1f286b30122))) (q (q (w 0xf44d680b70552 0x96c0308bbf03d6 0xc45e5823b04ae 0x1b402e803913be) (w 0x24340218163043a 0x1ae0d680251c7a 0x28e01e83f7016d 0x28c0f5837d006d)) (q (w 0x174035804500c6 0x10c0b1806d0072 0x38f401281ad0062 0x3592018c21d121a) (w 0xdf4140800f02c6 0x9401081ad00e6 0xde10e890d1c7a 0x6b408c8685081d))))) (q (q (q (q (w 0x13dc080890d043a 0x1aaa01cc0311c7a 0x175c264849316fe 0x277c1f1887b1796) (w 0x22f408080390fd2 0x3401884f509ee 0x38f401b81eb02c6 0xc201cc90d004a)) (q (w 0x24340b1800d142a 0x4645904031804a 0x87401b81eb0062 0x17401c81ad1c7a) (w 0x9471e890d02c6 0x10dc4b74031835a 0x26b44ef80b70552 0xf4018826100c2))) (q (q (w 0x6b40b1805d03d6 0x8744868e3d004a 0x8b46594031806e 0x64c0f5803d1ce2) (w 0x57c08980e500ba 0x840d68031001e 0x8744868e3d004a 0xb7c0744031806e)) (q (w 0x307c01e839d03d6 0x39cc0af811301ca 0x1b403a800f117a 0x243410e80370062) (w 0x9401081ad1c7a 0x38c01f8b5e8063 0x38406a85870276 0x1e3c2618c1701be)))) (q (q (q (w 0x13c401281ad0226 0xde0188021001e 0xdc0508833001d 0xc401081ad09e2) (w 0x305c0a58586806f 0xe6261847d08e6 0x2ddc40d82970139 0x161c5af818f07a2)) (q (w 0x36c26083790042 0x57c67f83730072 0x6b43298de7004a 0xdc0e281cb0062) (w 0x1b543b683da807b 0x183c42c876512ba 0xf42bf8c17094e 0x33c08d80db13a6))) (q (q (w 0x6b43298de70072 0xe601880370396 0x184426483470e8d 0x10846c680d50c1a) (w 0xe45008d4301a6 0x84007802502be 0x7143298de700aa 0xde01b81cb0062)) (q (w 0x161c0c9849b182d 0x151c2a685548073 0x3bc60b40398072 0x285201ec0670b0e) (w 0xfc05b804100c2 0x46401e857f16be 0x1b401c84f90986 0x3401281ad02c6))))))) (q (q (q (q (q (q (w 0xe601884f1006e 0x8ec12d8757177d 0x353c0de8e60807b 0xb0c01e8378807f) (w 0xf6328871d0d6a 0x3d4021c02f007e 0x941e5891715b2 0x72c2788653006e)) (q (w 0xae409040458062 0xfc01e8d0101ea 0x72c329800d005e 0x1141ce8e1911f6) (w 0x94018857f187e 0x4646c9403d806e 0x65c1be81eb007a 0x1141ce841b00ba))) (q (q (w 0x58c0d6857f187e 0x72c2788037004a 0x464021403d8062 0x10420f897301ea) (w 0x13c401e86910b0e 0x3401081ad0396 0x940b180310ca6 0x45c5df4021806e)) (q (w 0x379c0dc8347024e 0x94010803900aa 0x284a010c0310ca6 0x6cc40280bb1462) (w 0x194c010814d0022 0xd82010c031006e 0x197c599823d0622 0xcdc19a88d90de2)))) (q (q (q (w 0xfb2012c6b50706 0x15ea018c65d0dee 0x22cc48584b7077e 0x5145f040378a72) (w 0xf604688aa8073 0x10e02880531415 0x2172022c2cd0639 0x2efa02ec103095e)) (q (w 0x2fac5df406184a2 0x1ae2b68bbe80cf 0x28e407806f10ed 0x19ca052cb1d10f9) (w 0x1c1c5df40ad8f0a 0x2de2c28bbe816b 0x2ee314837d1301 0x12d205ec3251805))) (q (q (w 0x22e4496894f0632 0x3814056888081ab 0x1ffc4c987f881b7 0x198c34f40e18fee) (w 0x22ec43940e383f6 0x3ae1ab8d7481d3 0x2964a780d50149 0x1922022c10b0089)) (q (w 0x290422083a71202 0x1744648a4081ab 0x1fe441687a48227 0x2b943df83868243) (w 0x216449a87650daa 0x161a094c8f90247 0x351c264819b06ba 0x22dc54581ad0136))))) (q (q (q (q (w 0x4d43eb409b88c2 0x5d64ad83a48267 0x220a0bcc0f11735 0x204443f81878be6) (w 0x63615d86cc8317 0x342a0c7c96d14c5 0x150c2a9419586aa 0x201454987b0832f)) (q (w 0x71645b8cd50cda 0x12bc4028cd90865 0x7144688cd50e0a 0x1bc44941c5916e) (w 0x36e06d84d11032 0x338a02ec05d1215 0x1cf40bc41cf8706 0x10a42894179841a))) (q (q (w 0x1f40bc42179596 0x19b447b81a701ea 0x14bc10b422d916e 0x85e45b866d034e) (w 0x3a12042c4c90109 0x3d42c042319076 0x5e472a888c8467 0x95e4b18de884a3)) (q (w 0x24d471487a30f29 0x55c11987910cfe 0x212c0e18d5c8467 0x9be19088388387) (w 0x1c145df80170459 0x22dc1398acb0cda 0x21544258441106a 0x9c6424884d1016)))) (q (q (q (w 0x8ce0ab82330a15 0x8b65e3822d177d 0x67c08c820d04ad 0x9cc66a8bef177e) (w 0x21f44398441106a 0x238a12bc2710466 0x9ce42582718882 0x210a13cc8cb0cbd)) (q (w 0x85a13ec1571456 0x9cc0ab88b70e3e 0x20e448f8886842f 0x95c1398157042e) (w 0x21f426c8836842f 0x180210bc257042e 0x8b40a8830f05a6 0x2efc3858958845b))) (q (q (w 0x2d6c11680f511f2 0x216436f87610c22 0x8cc40588550ca2 0x8ce70d8a96845b) (w 0x9f4515812b1461 0x85c116823302ae 0x194436f8aa6842f 0x8b47348836845b)) (q (w 0x95e43e86510dbe 0x174c4be4217842e 0xa4407a8d1084fb 0x32b45df8ce91886) (w 0xccc1c1873b0586 0x194447586b50382 0x3d437e8d468503 0x840cf8e7b0262)))))) (q (q (q (q (q (w 0x2044140807b0517 0x194436f81c110fe 0x145420283e104ee 0x2a2c38f876108c6) (w 0x22dc42c8c2d11d6 0x2f2c07484610ca2 0x840e0819f0cea 0x1dcc42a407b842e)) (q (w 0xa0621b809a84ef 0xa2c37e8bbf1c5e 0x23ac23184050a62 0x22dc38f8a8b0ca2) (w 0x118442c87611bea 0x21a42018021033e 0x30b438f87610a2a 0x55c23088b710b2))) (q (q (w 0x840cf807b04ee 0x1f94300407b842e 0xa2e10689d11c62 0x346c4a982fd00b1) (w 0x2e0214bc2db0652 0x28bc19982970122 0x14a41458bbf055e 0x1ad43b086111396)) (q (w 0x1f0c32888590dbe 0x1ec43e8a1311f6 0x1ee10b81b9035a 0x67c13b81571455) (w 0xcec53442778042 0x9dc424887d0517 0x67c03d802f0216 0x1aea03dc2170042)))) (q (q (q (w 0x2a5a10bc2d50cc6 0x39a441842778d06 0x1b7c5368968852f 0x95c42c89e70ca2) (w 0x95e03d8359045a 0xa762c885930be9 0x1ec1ac855710a1 0x25f40888c128547)) (q (w 0xb0c11d895917b6 0x5ec3e587950e6a 0x194433781570372 0x2c6c69185ca857f) (w 0x5e4746806500da 0x834152826512fa 0xd642ab82be80cb 0x5e612b807b0546))) (q (q (w 0xa4407a8d5b0709 0xabc132c0911886 0x1ad44758179177e 0xa8c0ab86510dbe) (w 0xb9c088895882f3 0x1940b88093001e 0x2efc1578df8854b 0x176435a89e7054a)) (q (w 0xd6443c865110b2 0x5e442488fb0f86 0x1ec0a68021035a 0xd620bcc2570372) (w 0xaa4150407b80f6 0x194436f83850e6a 0x7b471a807d02ae 0x32c4124833b19c6))))) (q (q (q (q (w 0xbc08582a302ae 0x8432886c7033e 0xa8612b817900f6 0xaa414f823b10cd) (w 0x7b42958385177e 0x212443e833b19c6 0x1b7c36382a110f2 0x5e4017807b0ca2)) (q (w 0x1ee12b8021033e 0x15e20bcc20d04a1 0x10f2128c4390a72 0x94419f866709b6) (w 0x1a9a150c34b04af 0x212151c24d0cc6 0x22dc46888eb0e0a 0x2b9c00740858ca2))) (q (q (w 0x130c1d7847b105e 0x2efa152c4c515ee 0x9f603e809104fa 0xafe44781291085) (w 0x1ca445582511215 0x2b43b288f7011a 0x23447842d38ce6 0x19cc15a82b7010e)) (q (w 0xd0415542df95ca 0x2b9454b81091042 0x2152155c2cb178e 0x8b411942bf857e) (w 0x13140a3897e85cf 0x151c4fa83af0022 0x2b8a17bc07b140a 0x19b417dc8a7010e)))) (q (q (q (w 0x1cd415a82b70682 0x20ec572812d116e 0x440a3891f178e 0xbf623d800e825b) (w 0x2d1427883b50986 0xcec53480f50a5a 0x171c096812b15ce 0xb9c17b807b0caa)) (q (w 0x171c11682bf0caa 0x4ac085828a85ef 0xbdc0cf8233025a 0x19542e3822d057e) (w 0x133437e412b86b2 0x148422c8d47096a 0x310c0a28153029e 0x4b645b8a8b0cda))) (q (q (w 0x4b40a2843b0d41 0x22dc382866d1886 0x21bc13e85c2825b 0x28e461f897b03da) (w 0x251422983d50796 0x6b464788c70b0e 0x6cc0088547037a 0x1ec095802110e2)) (q (w 0x45449b427d8caa 0x113c60b8467001e 0x1ef4145ca450b0e 0xb2445842bf8a8e) (w 0x1db430886010262 0x4c641187630eca 0x1b543be8b110c96 0x1edc30889cb0eca)))))))) (q (q (q (q (q (q (w 0x840dc819f1bce 0x2b9c14542f78256 0x9f415f82f70a8e 0x151c57381b9035a) (w 0x8443881b30022 0x9f632a807b0256 0xbc01f8a690f41 0x2184548804e8517)) (q (w 0x24b430884370426 0xb3c2c387530eda 0x1c7452287651046 0x202c42a8e1b0f7a) (w 0x6e40d685c70a0a 0x67c017810b10e2 0x442a3827d0042 0x4ac03d81b30caa))) (q (q (w 0xbde4e98a68857f 0xd46cd8bd10275 0x3bc2338235001e 0x29142c3844f182e) (w 0xafc17b854715ce 0x9f4017810b0516 0x440de819f035a 0x4ac01088710366)) (q (w 0x3be1ac865500f6 0x2992042c4430109 0x250a095c5910b26 0xb6c007413b83c2) (w 0x9747054235841a 0x9f63b286d5028e 0x6a2145cc1500c9 0x28bc0fd42bf820e)))) (q (q (q (w 0x197c386869b0002 0x340415a82b7103e 0x22dc54587650daa 0xe601c88f68003) (w 0x23da17bc1dd0519 0x18f201ec673007a 0x163a17fc6510d6a 0x1bbc0f1430781de)) (q (w 0x124430d85410482 0x369c531886715e2 0x1e843cd87a91622 0x1414145817b0f62) (w 0x5340bb8021035a 0x21644f387650daa 0xabc6928d0082f7 0x1d4c42a88510bb2))) (q (q (w 0x225a120c7650efa 0x66c096428b99ea 0x67c482888b04ca 0x19b43b286d50042) (w 0x77432886b5116e 0xabc0a6854705fe 0x21644f3828b0122 0x22140bd8bbf0482)) (q (w 0x5342a381bd0ade 0x8b432a807b060e 0x314474412d81de 0x1c6c41d880905e6) (w 0x87c0a3827d1ba2 0x19b454b8ae51a62 0x5ee328866f116e 0x5ec09a84d90491))))) (q (q (q (q (w 0x1d9436a896905ce 0x996096865501de 0x148a145c98b033d 0xb9e47b814509f6) (w 0xf8a124c33b0491 0x291427e800f1272 0x305c5df869102e2 0x1e843de82410bb2)) (q (w 0x9060d6850510a2 0x840cf87a90001 0x18341c685c48003 0x2f241cf84590b52) (w 0x1a4426482f10df2 0x9041628001182e 0x7841618ce303da 0x1c74545892d13ce))) (q (q (w 0x5cc45b882310b2 0x221408585050b2e 0x151c12481b9037a 0x67c0178307029a) (w 0x195413281ad0042 0x6077812d00f6 0x26fa03dc4e910e5 0x258c38981ed0666)) (q (w 0x4b628d8b9512e6 0x55c41088750cbd 0x6f663a819e82e7 0x3a1c45887c50586) (w 0x12341998341068e 0x20e43b6866f056e 0x194457289cb152e 0x16b43bd82ad0eca)))) (q (q (q (w 0x220447c86111366 0x212c408887f110e 0x90600085c71bbe 0x1f4c2ec8a591165) (w 0x20644498897139e 0x1d943be8753111e 0x1fa440a846884cb 0x9943088b5b0c96)) (q (w 0x1df45728387043e 0x90400087650daa 0x2bc424580d084cb 0x2d6c2d985dd043e) (w 0x27cc4f38a971396 0x265436a876d0efa 0x1d94411885915ca 0x21fc44388810c22))) (q (q (w 0x90413288831022 0xbec4a440d18002 0xa8a120c8b70cda 0x9a4026801305a2) (w 0x2b8c6e881df050e 0x22dc33689490e36 0x19ca132c6510cde 0x288c07e85c1011a)) (q (w 0x3a1c1618cab033e 0x215440c888f067e 0x194433787650daa 0x171c54b8333043e) (w 0x1fc15485b1001e 0x14a43524287977e 0xb245ae80ab0e76 0x1f3c1a5811101ca)))))) (q (q (q (q (w 0x1fc2d8800f050e 0x48c008884303ae 0x2efc44785c704ca 0x1b5441687b111f2) (w 0x87c15487650efa 0x215457282b5152e 0x16bc2df85988157 0x1f4c57886150dda)) (q (w 0x225c2ec8a631b4e 0x266446a874d0156 0x22dc4638ae50cda 0x2ae44788191126) (w 0x260c3aa81ed1399 0x2b64261839f08b2 0x78c393819f0232 0x392c1a285df0bc2))) (q (q (w 0x1dec5ad83331c36 0x1db44f987630c6a 0x208c2d684c90daa 0x202c42789b30eca) (w 0x67a143c611109a 0x15446081e30e4e 0x6f2151c7b70f92 0x3a1c31982c30e4e)) (q (w 0x204c47c85ed03c6 0x6f2156c26d0b26 0x228c24682c31162 0x23e42d688c11d0e) (w 0x9940088135055a 0x19bc41189f30eda 0xcec199821f0ca2 0x10342c98a970682)))) (q (w 0x1d943be864b1396 0x176457280ab0c22 0x164c206826d0546 0x87c1a083470c96) (w 0x2a5c4e5876d0efa 0xa1c308876515ca 0x2ae00080d10156 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,297137347494770285183347638311),(2,18943649122957368540276134029824450600),(3,1805962143481282566),(8,1277980),(11,3724613747799689189566023328769605180508594203),(13,2129905577471137752037679933161503),(14,1504242960089333767),(16,1761313),(18,71950834196079959861523595557928706066),(23,12214255649),(24,262470491963684835303855570950),(27,8276094731444385803449840840212502),(28,66192267688615845080326166),(29,126458870415393),(30,15089702383366273490966),(31,1116992772810154017),(32,121510666362994),(33,7180869643),(34,93695994163116321102151711),(36,986406528108871734),(37,3858483556694910338239653052797115670122872838),(39,287234128969202271172824391698),(42,123709487775768),(44,544759510679549847462585991314),(45,1121522765482598514),(46,55497297305167872291720336900775731223),(48,102815948431406),(50,38884604643221791435355675125649383566),(51,842268248410013742),(53,1121523314097201198),(55,282281462117727544507394940950),(56,1035946675981140177),(59,616567892599378012461369319538),(61,8634085152665811779610),(63,1058469619772547207),(66,968327248346341393),(76,1008909131271200861),(77,557135886064202096774431907871),(80,10470162465),(81,569518308734706944346763288598),(82,1042420474522404676952757035030),(84,68007981018575742270840969),(85,1116994969887047711),(86,3579064714897765163030),(87,581898015048859899945064489075),(88,103916332548273),(89,9150539927594923614322),(90,708172733762614003680923615263),(91,1058448727105191982),(93,6899870505871676227698),(94,59485042147179675564078632437765390342),(96,29319808793396580555415574),(99,409868250168680467),(101,842273747042017394),(106,3925396716716939080327383695711194061585252383),(109,41210733378172827508998628919793147926),(112,8486484176280622923806),(113,252553672137058329290067755014),(115,119309226369078),(116,8265123232001669980187),(117,75263602079690012673384598),(119,1117021915707818015),(120,833264898855452814),(121,11409670193),(123,15089589791725851959306),(124,2028481147634191950832189986496522),(127,117659959230487),(128,136354475212833),(135,47521746761528195163645904610094415890),(137,3925385788800913608120100188958981182145683479),(139,458799),(144,14630912090),(145,34760528474056617219178528),(147,842269347316768798),(148,4243228573493239406624),(149,24696889441),(150,487322569157760360045658196857623145242727),(152,299616250146185037781104132130),(153,123707272380444),(154,123707273224246),(155,114852417497919350404227106),(157,3959767075),(161,65289926719456031157772305),(165,14832050291),(166,10469916705),(172,143611321533501596293037899782),(174,222846737750257574251306500102),(176,1288055334098952214),(182,8117553791813754781834),(184,109416309859095652567187563),(185,4421711386238358975924283461820422),(186,1117015867252981814),(188,69822329095795203936223347),(189,74960116133570208810139679),(190,1445740694684819470),(191,8670811983992618975386),(193,409860003831472142),(194,108205613039461054693564486),(195,579423642659188430916410425376),(196,50583642456090),(197,8634085098790950010912),(198,8671005642625088069777),(199,123159932919838),(202,9187518980838405824665),(203,2434171435412102700795510737240098),(207,1753174),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(215,202317388120111),(216,70728875764939349811445791),(218,108207531613431964069847110),(219,103371644061172647422779414),(221,435807185773817442327222927495),(223,1121530463204868153),(225,871584749322829038140640411680),(226,9150233632238432026656),(227,12148154512),(229,10201727009),(230,59487719630770793872715121125952905286),(231,93694961001327506592374815),(233,1053965467771535390),(237,15033565265),(241,14905419600110310195234),(248,282280554095039643588457988114),(252,1657384043480326221),(253,10847144907794660253702),(254,411078048925814595148352666896638757109794),(256,74961887160650264221007992),(258,128657490796574),(260,1053944573896114224),(265,93698613726890970654892070),(266,69520134538887693346340978),(267,282266651374322586110553833478),(270,15033565217),(272,1121523865060548665),(277,128104850071694),(278,15503646752),(280,3691661007475349764659511394893834),(281,1116994974383554592),(282,571984519989683841333472575603),(283,16644907145),(288,17614299331203142851646336048474349597),(292,1117021362931048503),(293,896300930565858665840890691590),(294,10994736874783114616842),(295,10994750418568285085706),(296,193520556679200),(297,842269349062525062),(298,172627285393419),(299,7139655797811799317943948771852313),(302,2176972536115204710426),(305,70729097265501268822294642),(311,554652147082342095804193570847),(312,6510305312),(313,1008908577219756064),(315,1117015865104793632),(316,2028377149487147582856308617043978),(317,1116992773615255580),(318,265742616732360733),(319,96767157788718),(320,557107777653434323411017146399),(322,777520040665255826518918438959),(324,3288653839),(325,990912324880449622),(326,166029410254886),(330,1504261105521393678),(331,11806753976768482721824),(332,9150643509288452178040),(334,24696889392),(336,3925268734989823661777742150972037697817034784),(338,71032915284528597906464918),(341,299611715862551599299237773343),(344,6979706897),(345,1116995523670302840),(351,10551785325735635435527),(357,25840670990358),(361,247617327518200909634633719830),(362,11289920813158069854226),(363,34456525915544701768908806),(364,79168595558430),(365,6863017558367844589683),(366,100617462112370),(367,30225322453883100445532182),(368,102816485367922),(370,102816619585650),(371,109415904228863516927582230),(372,102816350888050),(373,66499000721085074328666226),(374,819754100241612915),(375,837768498751094899),(376,127008157278374),(379,166029410254883),(380,115461137539186),(382,986406530055225478),(386,8671010166018608849031),(389,15975272211790069760031),(390,75264635128894884081279129),(397,118207768879242),(400,3579078225698459222047),(403,1116992772809949214),(406,544750443698991235197847158899),(414,981886983817388059),(417,846779546564911218),(422,16711385121),(428,15772475506),(435,517946396431958042),(439,117655864942625),(453,130872677081337733121826838),(455,71031328720404924974973062),(456,1288079523354763275),(458,1378133375638200343),(466,123157516845110),(469,940945662838754743720752840738),(470,10469253151),(477,3948013107171844939802),(486,130872971697813208642543630),(491,819734300642762767),(493,14021219025409132101688),(500,6936818044912748806259),(501,517972787127312415),(502,12175328519691929477130),(508,8080619713534993096718),(511,7707615265637448918256859648426012),(514,1558295504352436235),(516,199018785939533),(517,2080587793),(521,1067473522573025395),(522,136351656050718),(530,2332724719933887174879372567003142),(531,842269899086766219),(534,12765556771657842114575),(535,183623811153990),(536,183623811153934),(537,183623811121166),(538,183623408467982),(547,12618090917005437362198),(549,3948040130968699535377),(554,15034097808),(555,1657391190574424112),(559,71032915140390865211629706),(561,104584702257691367991140371),(565,12470512451469814947858),(566,6288161063098064325695458599387167),(568,118211795902578),(570,120410819158130),(571,824256598612557921),(572,120410953375858),(574,118211661160562),(575,120410684416114),(577,963886882650996851),(578,981901281160478835),(579,1117012562409250891),(588,7859263338288086687922),(591,824191169549557786),(592,96767426256942),(593,199027308847139),(594,6863013050369298194547),(601,1540279456911474758),(602,1540279456911474710),(603,1540279456911376406),(604,1540278906820018198),(606,14564253847),(619,1116976276444995614),(622,1044962121572802695),(623,12323397936965059477518),(631,4381530368342877992106098234032262),(633,842273745968218226),(636,1013430326775996573),(639,1013430876934242385),(640,75263048690874751508447377),(644,9187455941986816770182),(647,1558296054712647754),(648,1558361475721682970),(649,1558296054712582170),(650,1558295504352788506),(669,48384350765078),(671,1035907085977788447),(673,36271980932531419846418466),(674,24696946705),(676,58829979705429),(679,106393737249296278226206736),(680,7932924208295196278922),(681,32342455289248690408390690),(685,7785422939),(686,1585320400987529296),(687,67797402372312751034157166825516400650),(688,29319845686869884500394006),(689,183624952004622),(690,69823546729544850863652978),(691,846779546632380530),(692,56831271426894235342291427456484769826),(693,1012721393541430119660534218762),(698,1585320401323098192),(699,1585320401323098144),(700,1585320401323032608),(702,8154429270511741804690),(705,777520040665255825968759955489),(708,1504281445748260911),(710,1884275),(711,1917043),(718,36573806387904480635379734),(722,56630687440910),(732,13282196222757367775272),(742,247723820377620494),(743,12322861938232738897934),(744,13208904686953036300346),(757,11437373169657520209951),(760,8634062599486725767282),(761,4427732046878395875360),(765,6936818041062712983666),(769,1058448728715903022),(771,56630687907854),(772,16443138162),(773,14161436786),(774,134154512908402),(777,21476286496),(782,1058448728514551943),(783,136905641074802),(784,136905640812658),(787,6774572423133787505701352387002382),(790,8523238035801190350995),(791,1008909132612509726),(792,7181393962),(795,1318960),(796,8301854571868054609943),(800,1121524412870746278),(808,432),(811,1751918947952836614),(813,1769933346462318598),(815,14315123789751604543522),(816,2312442300355490579888528234397714),(817,1823976541990764550),(818,1841990940500246534),(819,15089887040847405711394),(820,2028466291749516060052333485350927),(821,59380137844768),(822,3514655),(823,3547451),(824,127006882013353),(825,17594266599438),(826,123157785034785),(829,8120623152),(830,3383583),(833,1117015865104793657),(834,100617193595030),(837,10662668463157113323554),(838,3350817),(839,1035946121862733938),(840,8302021240248908120221),(841,1769969634775760968),(842,1747451636638908488),(843,842266599142613106),(844,63145794518835846616060725316647551010),(849,3186987),(852,3350827),(853,66528171720760),(856,463901001410535438),(858,3547439),(859,3186995),(862,36272091640008663909163026),(863,6509821981),(864,297137347494716228791800496162),(865,1121496922798055538),(866,117279825469388432710320160),(867,3547447),(868,116560246309013),(869,3383611),(870,8671005642625155195053),(871,15791237168294516752410),(872,2176904969476343283734),(873,10551929453568162258970),(876,8670983145520625279090),(879,3547457),(880,8523364134390055624818),(881,196828017123363),(882,3219787),(883,1787984033285242952),(884,196819494314057),(885,1824012830304206920),(886,1837523629186318408),(888,1751926095852224527),(889,247605539200129040543652315146),(890,129752775090291),(892,396364600662482975),(894,247614305093047990154204168202),(897,1008903635055517729),(898,3514703),(900,7416487435123968778406),(903,66527433523256),(908,3383643),(910,30790016974870),(911,3514715),(912,544983387359035417),(913,247617025508246573941046968348),(914,3357699279667662995487),(915,14942407690241203429452),(918,64987511112390551940628494),(919,1058466873409683661),(920,481941791085092944),(922,3959767066),(923,70730241085215083955568755),(924,1058472370967634059),(925,3959832602),(926,1040432131384664214),(927,8670811987840976789619),(930,369),(931,66528238829624),(934,3481963),(938,1666398390298755122),(940,183624951971854),(944,3416435),(945,3449203),(946,413),(947,36272091640008665385730100),(948,8671010148973494280327),(949,58829979230234),(951,129205167022126),(952,8670811983992417575027),(953,66528171745367),(954,1504258906900848714),(955,1062978719373975691),(957,950380),(960,1072090532096612891803812970528),(965,8633918497494601515146),(968,10551947470165694996502),(969,1053958323832209555),(970,1414180314733232159),(971,1044962120432017454),(974,842274297670320242),(981,25840603840534),(983,13024225557238084010010),(985,1504258906229301265),(988,517489162924478601401691422734),(989,4464503909244010225678),(998,202317387923503),(1001,15089918592433411866656),(1002,8523238035801391882410),(1005,1010262439420710375717817466898),(1006,1116976276981882910),(1007,842271545871089778),(1008,1711566884703518827),(1009,986406529451376754),(1025,103371644061227075059826710),(1030,828762948562706567),(1035,842273746773524594),(1038,15638143153),(1039,1842027226665984034),(1040,14351832620417824284678),(1041,420),(1042,10551929453568162258958),(1043,2312442300053332911963914759372818),(1044,1121499123901980838),(1045,8043753311868605218931),(1047,121510733349021),(1050,6510280736),(1056,986407080079966322),(1058,8120623151),(1067,13577857603715317104687),(1068,416),(1069,264949393471234821048244518918),(1070,123624987840963526472687634),(1071,6774587281134452704862011895906374),(1073,4464639046922329718818),(1074,1040432681274490926),(1075,876586),(1076,1666451723256750181),(1077,24696913937),(1078,94909679841768689114169403),(1090,990912325082046578),(1094,6863013045421294633075),(1098,6899902034917157068915),(1100,134705007009907),(1101,1121530463204606041),(1102,238055743512602),(1103,183624952004678),(1105,196819561537571),(1106,14832836817),(1107,262473513392659557448776220682),(1108,199027308847134),(1109,15089702383366206349318),(1110,1098981675721973874),(1111,986407080079450226),(1113,1837523630058872904),(1114,282280554095039643588122443794),(1115,428),(1120,1693419988130259032),(1121,8486484160886587252763),(1122,29319698112917294823981078),(1123,424),(1126,222846737750271085600548470799),(1127,100957481266341228285886534),(1128,53332220182560),(1129,544990536667824162),(1130,3481959),(1131,6912786470),(1133,6510313560),(1134,15385386260885707923482),(1135,216198623455920160),(1136,1711496515891724378),(1137,53332421509152),(1139,828762947018973298),(1141,3547423),(1142,1058448728514674830),(1143,8633918500793740501106),(1144,136122750940485778154724214206602305159174),(1145,1121511768487010418),(1146,297135835857889432578000748568),(1147,17594266632214),(1148,385056),(1150,101167351095319),(1151,13208693013374449803334),(1152,183624683593798),(1153,12618090908207934595091),(1155,6899906540717217112215),(1156,1044962120431952007),(1157,15052993577442018517068),(1158,15033663521),(1159,801703412009492506),(1160,24696913997),(1161,986407080079573106),(1162,2028466291749516060052333485178886),(1164,986406526230118514),(1165,1062978716488294539),(1166,224307083640913),(1168,9003065053099081228402),(1169,91268994965550),(1170,3514721),(1171,486442091438931997),(1173,3481935),(1174,3449143),(1176,1540347077950373975),(1177,120407060603014),(1178,3416379),(1180,707150362641645626),(1181,102814874558598),(1183,896319142465953906),(1184,202317321011280),(1185,3959832618),(1186,3481903),(1187,216198623187435534),(1188,32438411845661),(1189,15385638519639512858650),(1191,3449175),(1192,2028466291749552949036331521163270),(1193,6973707030560253460595),(1194,8523233532751855820915),(1195,136351656837152),(1197,9150593984536427307062),(1198,3416445),(1199,7181500496),(1200,23689822240),(1202,8043618185727237677083),(1203,1062978718233223343),(1204,11807033228536776048672),(1205,3383631),(1206,123159932805150),(1207,7181303856),(1208,3416411),(1210,2730433400723600564246),(1211,842273745229897842),(1212,136351655919646),(1216,6936818041063652671602),(1217,1612355193964904486),(1218,118761685377159),(1219,103915929870504),(1220,8265123215508995563547),(1223,59378997002272),(1224,1035930179346415643),(1225,517970588104065111),(1227,8080642274973436698738),(1228,3481969),(1229,233653200879664),(1230,103916399558813),(1231,6936818041062914310258),(1232,123159933321309),(1233,8080642278820318175346),(1234,15906513068),(1235,3383659),(1236,120410080493651),(1237,990912328974811250),(1238,6494024117452704669832),(1239,7896107292887120011378),(1241,66528238952536),(1244,102816753819802),(1245,6936818045460960821362),(1246,842273747041992818),(1248,1121511768352768114),(1249,136347294523422),(1251,467996951341241270804879163528),(1252,1117021357562339383),(1255,25502244956),(1256,788225053686898803),(1257,136351656902713),(1258,36271648796553706417479720),(1259,1612345297286389807),(1261,96218408665131),(1263,128657893703713),(1264,103915594293390),(1265,6980165670),(1267,3416427),(1268,66524144861216),(1269,7181041681),(1270,297137347494792792734781767714),(1271,75262532168530987465097330),(1272,202317320814640),(1273,3449191),(1276,554663635013971306208237281313),(1277,118211594494102),(1278,120410617782426),(1283,13872496542762007986201),(1284,58827831918639),(1286,2730433392477196206094),(1287,846779546565034098),(1288,8523287577596651708530),(1289,119857237147681),(1290,6899902032168378056819),(1291,8043748798918967836787),(1292,119311374540934),(1293,17594266599441),(1294,1040422778756792334),(1295,8080637785666051260531),(1298,8670960626972531286130),(1299,100617461899411),(1300,27808651527870649867649038),(1301,63225878470682),(1302,66527366414392),(1303,21475295279),(1306,53332421525578),(1307,57179973746720),(1309,1058458624253599883),(1312,193520556802080),(1313,995413728706117746),(1315,1558304301049438237),(1316,8670956121169920614514),(1321,71031291772857637833588850),(1322,968391028141899890),(1323,8523220017003292156018),(1324,1657384043413250121),(1325,202317388062767),(1327,1103484175300837491),(1328,950359589014364275),(1329,876636),(1331,986406525491798130),(1333,517963990832963606),(1336,6510313504),(1338,1008908577018429472),(1340,96768432914478),(1341,48384350666774),(1342,2028466291749516082572530645458959),(1344,1540347076876484630),(1345,7748434218219788238904),(1346,1053962721878499375),(1347,96768164479022),(1349,3514711),(1350,12987052816778924843040),(1351,8486322025807343861928),(1352,127000640020519),(1353,1288047087694561297),(1354,70730425570664718646116378),(1355,458784),(1356,12323397936960361390094),(1358,118761685926023),(1359,1612425021476233246),(1360,1288046537603203079),(1363,175937364090912),(1364,63777848885280),(1365,8117553800061971415155),(1366,1053942376483938358),(1367,468418345470132256),(1369,792729753094414482),(1373,1558295504352436253),(1377,136903762043084),(1380,118211594018951),(1381,53332488618016),(1388,972895730301067417),(1390,3579001634266345029646),(1394,393248),(1395,1058466873409249419),(1399,7564079388915934544008),(1400,199018786037837),(1402,118211594469399),(1403,1040450275608019079),(1410,3758489632),(1414,13873068562588725870622),(1416,21475827753),(1417,8080516178031825715357),(1418,16617195862012337758510131421869432850),(1420,25503178868),(1421,117657945956491),(1427,130306826453197),(1430,1657453312712908830),(1431,193520556769312),(1434,196823789404263),(1435,199023081128043),(1439,6899875013320533721223),(1443,127558851551271),(1446,199018785882154),(1447,1558304301117038618),(1449,202315508850736),(1453,175929981050912),(1457,102816485294234),(1458,1040428282691068039),(1459,1058449279075868826),(1461,13356032115),(1464,199018786021418),(1468,1040428282691272873),(1470,10551947455322220896270),(1471,8265118744350733107257),(1473,10403111055),(1476,8523368657782637453447),(1477,103915862720668),(1478,103915862761628),(1479,1450016),(1480,98416425255046),(1481,1035946125889290383),(1482,1035946125889290374),(1483,1035948325248360595),(1484,102265051635847),(1487,15906611372),(1489,196825936879654),(1490,1040449725651321031),(1491,11031603344631304355874),(1492,63779392602162),(1497,8486511180284925698087),(1500,1414224295198384181),(1502,9664061455),(1503,1425454),(1504,1504258906229702670),(1506,1053939631262097546),(1507,25840670990362),(1509,123159932780577),(1513,85221816000646),(1514,846779546095444138),(1515,126449676247070),(1517,824256600088977543),(1518,127007083249801),(1519,842274846889312426),(1520,66194370657973198062354454),(1521,101716571013289),(1523,1053962723422060682),(1529,1504261105521393734),(1532,13872496542212252172313),(1533,968374537145409671),(1535,435806883542358030672054009992),(1541,15704367134),(1543,792729753027223687),(1546,96217066512527),(1547,123709286916241),(1550,128652524994609),(1552,1121523313090437255),(1554,8117553796211801292946),(1558,517964540790104090),(1559,136355079987368),(1560,1630362445917151279),(1561,119853277749278),(1564,544988887400505424),(1565,824258249557745814),(1569,1288055334031802390),(1570,96768768655499),(1574,129208119345182),(1577,75263159357832243644145800),(1578,96768767614991),(1580,103916131229846),(1581,58830382399520),(1582,183632469254214),(1585,824254950418817166),(1586,128655142854835),(1589,1053962722885394586),(1590,1414189110826254383),(1591,981870491076845706),(1592,819740354534367366),(1593,12322888959833321889823),(1597,842273747646120104),(1601,1693419988130259000),(1602,1058449279075877039),(1606,990912328102273181),(1609,6899906535768945041562),(1613,16710893598),(1615,128657893728352),(1617,101167351849095),(1618,287),(1619,968374535332282392),(1620,24294285354),(1622,1040432681274720431),(1623,93469629595694),(1624,17044175241230),(1627,8080516174183870578843),(1628,196819494297638),(1632,11437499272096421175318),(1638,846779546028318867),(1640,1008926170479853643),(1642,544988887064903712),(1649,11437373169657520111647),(1650,10588822941716789379103),(1652,123151745146895),(1653,21475221536),(1655,777516413888008653463013933100),(1658,199018785759279),(1659,62870562861605474578579596),(1660,126454038577185),(1664,458800),(1667,1950125162796302374),(1670,55617339620463924637597727),(1674,747805852612901954708832616486),(1677,6863017558368784269427),(1682,14021182887209833275440),(1683,1414190210337841178),(1686,10551947470166701637663),(1688,1116992773615460380),(1691,12765664863547799822362),(1692,100615582834826),(1693,117269494108169190139822114),(1695,1896072073810731055),(1698,1058442131310518414),(1699,47834259308566),(1702,3758481440),(1703,1116992772810154000),(1706,981863890114289680),(1711,252219173399379990),(1712,8043744286519219970071),(1726,6774587281134563412350251209130054),(1727,196820702388311),(1728,2332724718724998253256490438705158),(1729,1053942929327014026),(1732,75263491412736369298186390),(1733,13651108578535833821239),(1735,1058448728581857422),(1736,66497783078335928956305556),(1738,991329),(1742,102258474082319),(1744,9150566947541339070491),(1747,950379),(1748,6979977264),(1749,986403780672282771),(1750,8486470663287348846742),(1751,7181443120),(1752,100063678767134),(1753,118209782145162),(1760,1914121654074990606),(1768,1414162721943052317),(1772,59380809293866),(1773,884828),(1775,2031713),(1779,136349643374625),(1782,56825306493165181198278796),(1785,842258351462817825),(1789,2312442299146564760276648040136722),(1790,120410617757789),(1792,12766200791903456444442),(1794,56630755123222),(1798,24092540976),(1799,8670757939147554734219),(1805,1116994974383554617),(1806,1116978477548183583),(1807,203417772253234),(1809,846853145309220564801958363154),(1811,13208985775941825642526),(1812,3357573164581626568726),(1817,1504242962169978911),(1819,11141234737),(1820,2080555025),(1822,15033630753),(1823,202317320814639),(1824,111834788881261705122168862),(1826,3691249689),(1828,66524144877590),(1829,1116994972370288697),(1834,9866182799),(1836,8265123183072328810526),(1837,1053965472737525802),(1840,136351656124446),(1841,13873068562588792979486),(1843,15089887043596923052066),(1844,175929981067296),(1845,11807033219734508593184),(1846,1058442131310518411),(1847,9664077854),(1850,262161),(1852,1540287703315832914),(1854,1035927976699158551),(1855,1540347076943732758),(1859,6368939089060275454118814315561000),(1860,136349642858526),(1861,9150553435097082044446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2902068c14b0a41 0x1ba0a5c441002e 0x1ba0dec8430216 0x3c2132c6070346) (w 0x82c5fd832f05ba 0xa1e5df826d823a 0x21c15b82b511e1 0xb7461d42a395ca)) (q (w 0x73422c842c855b 0x1c7c03e826d172a 0xb2641189f3116e 0xbee23586650e19) (w 0x36b426483331459 0x221a17fc4791226 0x299c13643079bbe 0x13242948a248613))) (q (q (w 0x12188cb2f1482 0x33ac17982b5056e 0x24d436a87950712 0x1e44368867f0cfa) (w 0x1b3a002c1571c52 0x75c02c43198cda 0x34343f583010606 0x7ac22c80f31576)) (q (w 0x318c5ca871f04be 0x1fc6a286cf001e 0x69c696807d177e 0x1407a868f0632) (w 0xc3c183840b0f62 0x55c44785c70002 0x2ac020885510fa 0x210c12e8a96800b)))) (q (q (q (w 0x21f40ab800500b3 0x40c413400590aa 0x1cd439d8a97043e 0x140cf8ae511ee) (w 0x21f40ab8059061e 0x16055888f10aa 0x27cc57282890b35 0x2cd415341d79046)) (q (w 0x1a3c007825f0126 0x1e840eb81a901ea 0x16b45df886b00fe 0x27cc6ca80e911f2) (w 0x22dc41187530cda 0x4820ebc84f0eca 0x13c40ea8587182e 0x1f0c074811914aa))) (q (q (w 0x55c54b83471b2a 0x75e19e804103ae 0x3d45df82c9034d 0x22dc47b8bc70cda) (w 0x2efa144c84f1092 0x127c14442c9812a 0x4055800503ae 0x9ce139884883af)) (q (w 0x1d9436a8e6912c9 0x1d9436a82968513 0x1cd41a28230852f 0xa5c57283871cd2) (w 0x2d6c2e38bc7010e 0xa240d387650daa 0x75c45b866d000a 0x213c1d385d083af))))) (q (q (q (q (w 0x8c60cf882313e6 0xaac08482171d0d 0x21dc43a806f068a 0x54c0a78ae5070e) (w 0x171c371823102ae 0x208c4f9819f0156 0x1b545ad86510cde 0x1400081d70eca)) (q (w 0x1fc0e64217861e 0x27cc5e383a7177e 0x1f447b80f51046 0x73645b866d034e) (w 0x1ca442788490386 0x85c24f819f0eca 0x70e00081d70156 0x17ac0aa81f705ad))) (q (q (w 0x20c470d86d319c6 0x2ac000884f1092 0x1cd40818dfa842f 0x259441d88f70e76) (w 0x2b941c38e69068a 0x24b45ad81c3042e 0x22dc41186d50cda 0x140eb819f0eca)) (q (w 0xadc37940058156 0x176422b8dd9056a 0x2144427884d11f2 0x1d9436a8b5b0ea6) (w 0x70e424815510aa 0x31c28a853105f5 0x1c7c04383e5169e 0x22dc33681a70026)))) (q (q (q (w 0x212442881c311ee 0x2ac00280011016 0x2a409041c38952 0x13c40ea813d0282) (w 0x365407440a9867a 0xd1c3e181190152 0x55c43e8a970666 0x2472054c1c3093e)) (q (w 0x181c04681218cca 0x213439883e50a92 0x21240a881551016 0xe442a48120827b) (w 0x424405884d0e62 0x214409e88f70206 0x19b40cf884f1092 0xad40b94121916e))) (q (q (w 0x2b9410f806f0212 0xe1c5ad880f10ee 0x21f40ab87650daa 0x67c090849f02ae) (w 0x1405580010152 0x25940ab8e6a8153 0x31408788368243 0x23dc39d825d03c2)) (q (w 0xe1c4e981250242 0x22dc33684a90386 0x43e05487650daa 0x4f642a8b5b042d) (w 0x1b4c41b813504dd 0x67c09e817b0242 0x19b44968969021e 0x1d9445b88230daa)))))) (q (q (q (q (q (w 0x2a5a002c0050152 0x2a648c81191c96 0x42429186570d89 0x1bc1ef80530186) (w 0x1df436a850504ca 0x2a40cf81450eca 0x21340558005028a 0x2a6000884f1016)) (q (w 0x131c1dc8d9d050d 0x30e03e847913f6 0x21546ca81cd1095 0x3d4061819f109e) (w 0x23dc45b866d034e 0x186440f891c8187 0x16b43bd845712be 0x2a406188510bb2))) (q (q (w 0x1d9436a875316b6 0x202c42680050156 0x2a6000884f10aa 0x10d420080530061) (w 0xfd42c540319782 0x24643f1811d001e 0xc2029c1451346 0x36c1d381a30212)) (q (w 0x224c40c88b70e0a 0x53c28285c7110e 0x30e029819f0b16 0x151c29183df04c9) (w 0x206444987eb0186 0x14c0cf81450a0a 0x36c44040c3828e 0x208c4f986e300de)))) (q (q (q (w 0x78c6ca887e81b7 0x1ae416a894304d2 0x36c08480070cc6 0x2b9410f830f0dc6) (w 0x2a5c1a0882313e6 0x67c0a781530a0a 0x3a1a06dc0530186 0x1bc0b0888903e2)) (q (w 0x22dc3368a97043e 0x27cc37186510cde 0x164c325410f9046 0x23f474341218b2a) (w 0x19bc10f830f021e 0x43e54b83330ca2 0x1bc4c8854705cd 0x208c4f986e30a0a))) (q (q (w 0x197c13381ea827b 0xcac41081ff05ba 0x4f407a8109065e 0x1b8c1558bbf021e) (w 0x2b9410f814f0a0a 0x21644f3882313e6 0x48454b83410666 0x30c06d87650efa)) (q (w 0x2ac0008053033e 0xa82029c0a9000a 0xe24179821f04d2 0x24d436a872906c6) (w 0x357c368867f0cfa 0x30e40c888f034a 0xf7c5df80911419 0x20bc1cf89ab04da))))) (q (q (q (q (w 0x27ec5c984c71732 0x30c07a8919172a 0x1b62061c479061e 0x18342c5860f1632) (w 0x24d44ae83630586 0x3d46d640db88f2 0x19fc1c381a50666 0x30c44380db0dae)) (q (w 0x48445a40c388f2 0xd0406280db84d2 0x1cec39a821f0efa 0x2b943b28a9711ee) (w 0x36a061c30f0186 0x87c3be810305e6 0x2a5c47b873b0e6a 0x30c0cf8ae50eca))) (q (q (w 0x418780a900a6 0x2332029c0050156 0x2a638e86730192 0x2462061c0530465) (w 0x34c40a28a490636 0x12413e825d0b16 0x6f444940db952e 0x36c0cf85051032)) (q (w 0x14c0618a9713a6 0x43e05580050002 0x116445983bf0965 0x14a40d185210ad6) (w 0x256c5468cd517c2 0x39a4404813504ee 0x51c0a9827b021e 0x19b439486d5028a)))) (q (q (q (w 0x1df409088b71516 0x274c06d819f0eca 0x1402980c3152e 0x37ea002c0010156) (w 0x1cd447b8341018a 0x1402c825d0e76 0x2a5c10f877d0242 0x14c0618ae50eca)) (q (w 0x7fc0f540058156 0x14e195832f05ba 0x118c22381090095 0x1c143368993074e) (w 0xec45b871f1516 0x21fc40881010002 0x14010819f0382 0x21f202cc0051796))) (q (q (w 0xffa055c893088e 0x135426688c3088e 0x67c0cd81b70156 0x1d943be81c10366) (w 0x1d8c43488b71516 0x1ee2055c0211046 0x264c04d848d0342 0xe9c616844708c6)) (q (w 0x67c40c889310fa 0x22dc38f8a8b0cda 0x84411876310d2 0x67c3b988768137) (w 0x164055809b0042 0x4da061c001000a 0x320c26a80c5899a 0x1b8c06186111366))))))) (q (q (q (q (q (q (w 0x1d943be876d033e 0x26c010882313e6 0x400280590156 0x381426a891480b3) (w 0x181c0d0808d010e 0x26e010819f0a2a 0x39e46a384d51629 0x14cc298809b0a0e)) (q (w 0x1c7c3368a8b08c6 0x840cf83a7116e 0x245400a89828137 0x12b426a84ab0356) (w 0x191c1c18456802b 0xdba055c8c1145a 0x186c1ed40c38042 0x191c2fa40db8682))) (q (q (w 0x16d438786330706 0x14c406d869909aa 0x1e54161890f0a66 0x1d4c3b6877d0cde) (w 0x230c3b286510daa 0x224c444881310ee 0x4010819f109e 0x10ba087c00500b2)) (q (w 0xe9c28a860714fa 0x175c35e864a826f 0x225c6a385d50216 0x4dc1ef83e50a0e) (w 0x1d943be8463074e 0x1c7c54587050cda 0x14cc40c888f116e 0xb0c11d890f0a62)))) (q (q (q (w 0x21546d087950e6a 0x19bc0878059033e 0x16600280210ca2 0xe9c303850d0971) (w 0x43c0cf819b033a 0x1401088b71516 0x42405e8bc0826f 0x1c143718e050342)) (q (w 0x67c41189f3116e 0x24441f380150042 0x1d943a98021033e 0x27cc2d688a30cda) (w 0x1c7c28981891046 0x43c02c8137116e 0x4dc04d8001000a 0x43c02c85ad1146))) (q (q (w 0x484002882313e6 0x2aa00ac7650efa 0x24444698723091a 0x1d943b687530186) (w 0x203c43a80598b5a 0x7040d9801510fa 0x16200ac10f000a 0x19943ed409b8366)) (q (w 0x2a8425c8087019a 0x2ae545866d0356 0x21fc408809b0075 0x5428281010382) (w 0x148204dc001000a 0x67c0a2819b1502 0x369c02740bd8042 0x199422e85fd123a))))) (q (q (q (q (w 0x6ac55084b9010e 0x22dc54589030cda 0xf7c5558690809f 0x6845e08607086e) (w 0xe9c05e873b009e 0x224c42a8e1d0a8e 0x67c0d6888f1032 0x2a2c38280150a0a)) (q (w 0x40028021116e 0x23fc017404f8136 0xb0c05580f50216 0x13c1d380bd0e76) (w 0x67c40c889310aa 0x27cc45b8a8b0a0a 0x151c00080211046 0x26c00281b30022))) (q (q (w 0x42c6404f802a 0x31606289b2817b 0x12d460b84c90d21 0x66c290845908ea) (w 0x840cf81ad028a 0x349c45340cd8a8e 0x3cc1c28d2513e2 0x2ac03e80870856)) (q (w 0x19b43a981ab1886 0x2c44328866f116e 0x1b543b6877d01b6 0x1cd411d873b0eca) (w 0xccc15a83848157 0x42c081832b116a 0xb0c05580f51cfa 0x2c4406d80cd0e76)))) (q (q (q (w 0x213c44488130a7e 0x1db436a8505033e 0x22dc54587650efa 0x6cc00880010042) (w 0x5405e804f000a 0x317428f404f8136 0x12e426484590d22 0x24c2055c547096e)) (q (w 0xf7c348851f0992 0x6845e08607086e 0x67c0d683a70156 0x22dc54587050042) (w 0x6cc008804f0a8e 0x1600a80050136 0x1c34380894f1c45 0x6740a788ab0062))) (q (q (w 0x840cf83a70336 0x60c00982a2802b 0x21fc439883905be 0x4aa009c84b1022) (w 0x2340d4404f8e8a 0x26e0a988ab01ee 0x1442055c8e31091 0x39c39484c30e32)) (q (w 0x28ac0cf857901ea 0x55c190852f0182 0x41c19a8172817b 0xb7c54b82b7056a) (w 0x203c41b8a2b15ca 0x1104055804f017a 0x233a027c22d0026 0x1a4c1e083c91282)))))) (q (q (q (q (q (w 0x23415f40bd8dca 0xd642f988788183 0x21d440780050c56 0x61a07bc04f04e2) (w 0x3dc408887f06b2 0x13e002862b009e 0xc207bc0f50f5d 0x46c34740318e0a)) (q (w 0x46e1de83b8821f 0x157c1e0885d0079 0x54c0a7825709c6 0x127c15b82b50e2a) (w 0x2b941c38251017a 0x123443a880f0c56 0x22dc38288d11596 0x1b542e380d50b8e))) (q (q (w 0x1c143b287530e52 0xf640788b71516 0x369c1c385ab0441 0x132401e887912be) (w 0x11043b288d10daa 0x13c138884910ee 0x2a640d4403d800a 0x1ca44b5873311d6)) (q (w 0x203448d800e817b 0x193c15483330bae 0x1b7c4ae8389070e 0x35652087330e56) (w 0x97c04980f3146d 0x14c3228db30b56 0x4de0f48621069e 0x1bdc21983a30dcd)))) (q (q (q (w 0x2b7434083ed1256 0x318c0f5413d8352 0x4dc09e807d1a8a 0x171c43a8e390f4a) (w 0x11dc07c87c2826f 0x1cb405e860b165e 0x203c09b80f50346 0x157a07cc15310ea)) (q (w 0x1ca4475896b0136 0x13dc59787c30e66 0x203c0a980f90992 0x36ca04dc5c710ea) (w 0x69409b8319008e 0x217c5fd811a808f 0x130c1cf87050c16 0x11c07a84c50d9e))) (q (q (w 0x14e42e3887510ee 0x11e08780d50a6e 0x132459780f71189 0x110443b809b008e) (w 0x43c06a85370a72 0x4240d18030808f 0x22dc24f83a70206 0x171c023819f0146)) (q (w 0x203c47c8bbf1092 0x18ac2f9403190ee 0x21e44078875008f 0xf413880050062) (w 0x127c4254031809e 0x2aa018c03101d2 0xa8c26f403d8882 0x132438280f51ac2))))) (q (q (q (q (w 0x234445b82df020e 0x203c43a8441106e 0x4c018803d04e2 0xabc51b40138062) (w 0xb4c0d1849e8063 0x208c4f986e31112 0x26e116858c809f 0x22dc38285cf0ce5)) (q (w 0x8b4188858a8157 0x1d9439480130136 0x40c42e890a81ab 0x44c41a40f79202) (w 0x213c22083a700de 0x1c143b28729109a 0x208c4f986e3116e 0xe9c07b806e81f3))) (q (q (w 0x20d4520812b009e 0x1b8c07c80ab0882 0x1c144f980d5033e 0x22dc41187290ea6) (w 0x26c11685050eca 0xe7c420404f8026 0x3d408e850912ea 0x149c48c89fd07be)) (q (w 0xbd46e840ab88f2 0x10fc21d87670e46 0x311400740d58922 0x2efa07bc20d16ca) (w 0x27c415480f71c7e 0x1e9c436847f01aa 0x192c2a285290c1e 0x1b2c4ae8999139e)))) (q (q (q (w 0x2a9c36a86d70db6 0x18ac1ac8883193e 0x35643f884b0a0a 0x30942ac8a3b173d) (w 0x3c52489970eee 0x43c2c584790612 0x5f4675405b80b6 0x16c5df8ce90156)) (q (w 0x61a02dc0d5021e 0x14c105800f1cda 0x1e9c1aa8185065e 0x3f45df87b30f8a) (w 0x23e438289f301ea 0xe9c45b882300de 0x354440805b033e 0x13c408887f0136))) (q (q (w 0x4c28280050c56 0x14e05488f6809f 0xb4a02dc88b0245 0x1d943be810b0242) (w 0x26e15c814280df 0x1be02281dd00dd 0x97c2e98dab001d 0x130403e8b6b054e)) (q (w 0x163c1fc84c3153a 0x1ddc73685e88153 0xe742dd84dd001e 0x1ccc0a3889c8157) (w 0x107452087d70baa 0x1b4206ac5290afa 0x3d4016809513b6 0xb60a282a51266)))))))) (q (q (q (q (q (q (q (w 0x5b449385d70eed 0x354291802d0fae 0x11ec23780ab07de 0x110404d879f0152) (w 0xb62c7883101ce 0x29041e485370005 0x2f400d89470bbe 0x24401882af0cd6)) (q (w 0xb45df40038952 0x202407384410006 0x13c2cb80130c56 0x2d9417e4003800a) (w 0x14a41548ae70152 0x29045728bbf0fb2 0x23e43d086bf0992 0x163c3b2872914ea))) (q (q (w 0x6fc54b401b810a 0xc626085a1005b 0x2b0c2bb83ef1bf9 0x183c22c80310992) (w 0x1ca416686010c0a 0x163c41187630eca 0xc00280130036 0x77c43388148007)) (q (w 0xb4c128805c8037 0x20c440483a50882 0x1c143b287291076 0x399c4854031916e) (w 0x1afc1288ae500a6 0x1d94394884d1016 0x24b403780538216 0x17608580ad1046)))) (q (q (q (w 0x1414001819f0062 0x23d2001c04f0026 0x1632037c48d1c8a 0x14a417540038006) (w 0x51449c80d70ac2 0x1dc30f856513fa 0x22bc42080f50b42 0x1de23c85051226)) (q (w 0x27f407d81451189 0x132427b8ac30f7a 0x12423c844100ee 0x6c09582a280ef) (w 0x1d4c33680c107f2 0xd6423c8765116e 0x13c009804900ee 0x67a03bc0050006))) (q (q (w 0x77c09d40318062 0x234029812b0546 0x1d943a9810b0ce6 0x67c018810b0072) (w 0x13c009850500ee 0xc602480308073 0x14e10d81dd01c5 0x130c262846f1749)) (q (w 0x53c029831c80ef 0xe72029c2cd1982 0x42c3d54085877a 0x19cc62a831c811b) (w 0xa2a04ac823125a 0x52c294884901f2 0x202c42688351482 0x1c1433687650e52))))) (q (q (q (q (w 0x28d204dc145116e 0x4ac6be40a988c2 0x132c2208a41074e 0x110472c40ab899e) (w 0xc44055819e815b 0x2f647188368157 0x2efa06ac1ff177d 0x83c5df40e38416)) (q (w 0x3de4848bbe81cf 0x2efa07cc29f177d 0x8345df40fd84b6 0x41e14d8bbe8207) (w 0x2efa04ec2830139 0x80c5df40938126 0x46e15e8bbe8227 0x2efa08ec2bb177d))) (q (q (w 0xa0c3c9413793c2 0x4f614182148277 0x2efa0a1c967177d 0x22545df414b967e) (w 0x54e5bc8bbe829f 0x2efa0abcbd5177d 0x2f8c5df41619566 0x5ce5ed8bbe82db)) (q (w 0x2efa0bdc8ed177d 0x8ac5df417d988a 0x61648d8bbe8307 0x33da0c3cccd177d) (w 0x2f7c5df41ab8506 0x6f61418920836f 0x2efa0dfccb7177d 0x267c5df41c3884e)))) (q (q (q (w 0x7764c08bbe83af 0x2efa0f8c2830f15 0x2e245df41ff96ca 0x82e26e8bbe8407) (w 0x2efa106c551177d 0x27445df420f96ce 0x85e6428bbe842b 0x2efa110ca8f177d)) (q (w 0xa0c5e2422b920e 0x8ce6c78bbe8463 0x2efa12bccad177d 0xa0c1314127824e) (w 0x97660a8bbe84b7 0x2efa12fce0f177d 0x12945df4263981e 0x9b65298bbe84cb))) (q (q (w 0x2efa137ca57177d 0x18745df417f82fe 0x9ee3b48bbe84ef 0x2efa13ec62d177d) (w 0x1f545df42838532 0x8061008bbe850f 0x2efa144c2b3177d 0x5c45df425384a6)) (q (w 0xa2e22f8bbe82e3 0x2efa14bc5fb177d 0xe2c5df42998c5e 0x2ee05d8bbe8537) (w 0x2efa14fc6cd177d 0x3c45df42a18ee2 0xa8e3818bbe81e3 0x2efa0dac1b5177d)))))) (q (q (q (q (q (w 0x1fc5df42a58e7a 0xa9e4fc8bbe80ff 0x2efa0cac195177d 0x2545df417982f2) (w 0x4b60968bbe812b 0x2efa11ac235177d 0x1945df418d831a 0xaae010819e80cb)) (q (w 0x67a159cd8b06b1 0x144bc42bb9a6e 0x7e434c42bd861e 0x234c73180db10c6) (w 0x257436a876d056e 0x340426684d51332 0x28b446388590eca 0x1ffc3fe87ed0b5a))) (q (q (w 0xaac1878e6103f3 0x32ba15fc005057a 0x12b43aa42d383da 0xafc002880485ab) (w 0xb5e2ca8600857f 0xb7642580030fe5 0x1d8c091c2d70245 0xb9e16685c71046)) (q (w 0x1812175c8f905ba 0x197c32b82f588ca 0x1b4c188819e85f7 0x19b4492809b007a) (w 0x163442587f3116e 0x1df409082de807b 0x3a1c18981e10eca 0x87c328866f066a)))) (q (q (q (w 0x48436a838715ca 0x67a04dc7650efa 0x207c5388311006e 0x784189809b0ff6) (w 0x48410f83351d0e 0x1b542e38ae5070e 0x19bc3b2877d0e52 0xde45b8a8b0ca2)) (q (w 0x4c04dc0ad0ff5 0x23e401e858d006e 0x217a01bc2bf0ca6 0x15c42678ddb0bbe) (w 0xe9c220855d0ad2 0x1cbc042403d8556 0x19342ef85290e46 0x1414307861f0c96))) (q (q (w 0x7dc00a40858242 0x1834161873b063a 0x351c22c8489010a 0xf43fd810b0df2) (w 0x1ca42e385050242 0x194436387650efa 0x5dc45b8a8b0e0a 0x1b8c01d83a7029a)) (q (w 0x56155882313e6 0x133c2ea8bb90ecd 0x15741ef83e10bae 0x156c3ba8ddb11b6) (w 0xaac0e08c330882 0x194433787650e52 0x139201ec8b70e0a 0x19942cc87170b5e))))) (q (q (q (q (w 0x32c4550845b010e 0x3a423186f91a8e 0x2f2c01e87fb0216 0x4941d386e3002a) (w 0x18ac01d86751c7a 0x23ac01b82ab0b1a 0x22dc38f8a8b0ca2 0x194c15f882313e6)) (q (w 0x3ec14d4015857e 0x1c33b40378672 0x954082810d02b6 0x1944337871d0e76) (w 0x1fcc3fe8128800f 0xf600a80ef0b8e 0x7ec34e82550cb5 0x43408285b70426))) (q (q (w 0x1c7438789350d8e 0x21616688590ca2 0x1c74042876105a9 0xc3c6d882ab10b2) (w 0x20143f982cd0fda 0x540778597010b 0x1344355403d807a 0x20146d88116810f)) (q (w 0xe1207dc30f01d3 0x1b7c363866f050a 0x5407780fa820b 0x7cc18e403d807a) (w 0x8f417d40fb821a 0x45e0828650821b 0x31320adc22703d5 0xf600a80ef007a)))) (q (q (q (w 0x1763f9805d1095 0x171c02e82cd0245 0xb72077c8230ec6 0x5144d441238042) (w 0x1d8c16683670c0a 0x174c09181f79046 0x168426041238476 0xccc30784590c8a)) (q (w 0xb3466086010c0a 0x208c3b186510d8e 0x1dc07a802105ba 0x1de00a803d1586) (w 0x7da02ec67500b9 0xc720fbc23b0ba6 0x158c258807d05a6 0x7402941fb913e))) (q (q (w 0x42c5158255033a 0xf7c0fd87fb008a 0x181407781f70baa 0x542cb805d059a) (w 0x194433786c70a0a 0x208c3b188b70e0a 0x1fb42ef8d80803b 0x24404483a10f9a)) (q (w 0x14e2b1889f0882 0x14c40880250209 0x175423283df11f2 0x7dc07d860505ae) (w 0x1d4c282805d059a 0x194433786c70eca 0x208c3b188b70e0a 0x1dc00ec19f003a))))))) (q (q (q (q (q (q (w 0x19d416e40538bd2 0x1754091801c80bb 0xb7200ec05307de 0x208c3b18605059a) (w 0x104c593802108b2 0x212200ec053003a 0x9ca029c84b0152 0x2f2a03bc01d05ce)) (q (w 0x208c3b182ab0566 0x17400e80a9802a 0x2a402e407780ee 0x1d8c16b81288153) (w 0x432077c2cd1046 0xcdc1b0825503be 0x3ec16b8117066a 0x208c363866f0ec6))) (q (q (w 0x41616682ab0ca2 0x3be2e380ef04e5 0x1d0c68a81ef0b71 0x133c48586eb0d52) (w 0x15d46d483e10bc2 0xabc2978a5b0aba 0x212c424844100a6 0x841558869020a)) (q (w 0x1d4c35a876301de 0x1d9432888230e52 0x542cb85c700ee 0x7600e803d0c56) (w 0x1bec37683c1119d 0xcd419b88a680a7 0x250c39d800700a2 0xaac2e387ed0ffa)))) (q (q (q (w 0x1de0e081c90a0a 0xb5c1b081df05f5 0xcd419b80fb04aa 0x45c363866f0ec6) (w 0xaac03b86511046 0x86c69d4077859a 0x1fec35180450bd6 0xb3415585c7049a)) (q (w 0x92022c87f1022 0x1d8c0228a2f05ea 0x14436a86c70cde 0x1d9432888230e76) (w 0x1dc408887f1286 0x741338675059a 0xbaa00ec2eb0556 0x10ca00ec01d0152))) (q (q (w 0x72012c2911522 0x541ac803d0ca6 0x7615a89ec802b 0x398201ec0051385) (w 0x11654b830f0002 0x17203bc6530009 0x1763f980050ca6 0x9e2054c3c91165)) (q (w 0x154c16f82b504aa 0x19bc2c680391022 0x1d8c16682d70ca2 0x7459740399046) (w 0x1fec3f68ae5165a 0x1ca42c685970072 0xcec00a87650ea6 0x5402d8337066a))))) (q (q (q (q (w 0x114329805d152e 0x1dc3f9401d8b1a 0x14140c740398cea 0x154c1c185eb000e) (w 0x1b1c1558da70c2e 0x208c3b182d70ca2 0x250c0ef890d02ee 0xe400a89df059a)) (q (w 0x40424045803a 0x194c00e858d0b2e 0x77c17b4001808a 0x11647c8000803b) (w 0x212a02dc6530491 0x5400082af0412 0x194c70d8d0080bb 0x418782af00ba))) (q (q (w 0x11450489de80bb 0x1741668001002a 0x1b5402d8384810b 0x160c04280150eca) (w 0x1b1c337804500ba 0x1fca000c0010ca2 0x21344058047000a 0xe400a88510002)) (q (w 0x11644282048073 0x11e03e825d0ac6 0x14e42f7805311a1 0x207c2f985370a5e) (w 0x18ac00d8a710a86 0x48445b870515ca 0x2a5c19a87650efa 0x62c32a80150002)))) (q (q (q (w 0x195431580150002 0x150c162800680b7 0x15cc297896f0706 0x70400d85d914c6) (w 0x1d943be81210392 0x1fea003c9df0556 0x65c19a82c50bd6 0x1c408887f193e)) (q (w 0xaac4ef86510d8e 0x401c86550c56 0x194c000c05b002a 0x1ff42f94007857a) (w 0x1c3a00dc8010fda 0x2bc439386ed0b6a 0x369c40f81e30922 0x2c4406d89cf056a))) (q (q (w 0x20043f687fd070a 0xc3c0028e61100a 0x1b5442c895d13ce 0x1c15587650eda) (w 0x60008653002a 0x902003c23b0f01 0x2a5c13482b705e6 0x51c4a48ae50e76)) (q (w 0x4e0188012802b 0x43f880031071 0x199c3548cee8007 0x14e415b82b500a6) (w 0x238c4958935091a 0x21644688acb15ca 0x1ff43fd8441118e 0x171c16e804f0fda)))))) (q (q (q (q (q (w 0x8540f540318006 0xe60818179054a 0x43f880131071 0x24ac39480aa8027) (w 0x231c3b288351332 0x31343ff85050b8e 0x4c02787fb015a 0x2d1c21940318062)) (q (w 0x23e401840538522 0x257c3e980a88063 0x11043fe87ed106a 0x20046058c5b131e) (w 0xc402787fb0882 0x13c00940038006 0x2fcc3fc404f8006 0x329c56c8913073e))) (q (q (w 0x1c1426484e10fba 0x201422088b7106a 0x4c4028cd5033e 0x110401888010006) (w 0x6a009c04f0ff6 0xc402780130c56 0x43f840038006 0x2e5c4464013800a)) (q (w 0x35fc4f1819f03da 0x143ff88050b5a 0xc600988c711aa 0xe9c02582d11c81) (w 0x67c71380e10032 0xc43fc812d1006 0x1d844b887fd0fda 0x231c46a892b10b2)))) (q (q (q (w 0x201400988b71516 0x6600287f30ffe 0x67c65383471619 0x1d943b688051afe) (w 0x231c46a80050ffe 0xc32980190026 0x403b87f08027 0x4647448a968033)) (q (w 0x67a018c80505fe 0x231c46a8031153e 0x4c0018019000a 0x1ffa00cc0030ca6) (w 0xc00c803180ee 0x1f5c3b580148033 0x1fc409a883712ca 0xc00088311076))) (q (q (w 0x1c07940158032 0x43c12e8ae5056a 0x19443fe87f30002 0x3a2426b8a2c800f) (w 0x239c12e4019900a 0x7e457283331c6e 0x67c71381ed0032 0x23544358799000e)) (q (w 0x201446385ad1332 0x194c00a8013000a 0x23e400180310006 0x411687f0800f) (w 0xc3298007000a 0x1e45487f88007 0x4e0028ddf0ff5 0x1b541c185310755))))) (q (q (q (q (w 0x7e4469899912ba 0x231c42c87650186 0xaac0a6817700b2 0x1ffc3fe87ed100a) (w 0x2c3200ac56f000a 0x1db43be803d018a 0x201415587650186 0x143ff87ed0006)) (q (w 0x4e0018013002a 0x34e411a83510071 0x56000802f04ca 0x54153811b04bd) (w 0x40178103042a 0xc662680031c7a 0x296c6d485b70261 0x1d4c2948031055e))) (q (q (w 0x1fcc62687651872 0xaac3fd84410fda 0x163c02340318006 0x401781ad00ca) (w 0x14a401088c71256 0x1422088051872 0x340201cc0030556 0x176c2db81fd0682)) (q (w 0xabc52d82451b52 0x231c4cc89450072 0x2434220803113be 0xc40280010ff6) (w 0x143fe87ed0fe6 0x281a018c0130b2e 0x5f400a87b5007a 0x201415582a90706)))) (q (q (q (w 0x40178103000a 0x17fc22e83aa802b 0x1fb41558015007a 0x1d4c36a88050186) (w 0x1d8c3b2877d0eda 0x140098c4d1046 0x178434540158006 0xd1c692853d03a2)) (q (w 0x234c58880db0756 0x1df400a82af070a 0x30c36a87530eda 0x1fb400188050eca) (w 0x15bc04f80050ffa 0x14a402240318062 0x97460589cf0b92 0x6b42c7814d00ca))) (q (q (w 0x1d344008001005e 0x8442c895d118e 0x349201cc0050006 0xe415783851816) (w 0x1d944cc895d0daa 0x201401888c710b2 0x2872018c013000a 0x545de88c71b82)) (q (w 0x1e642228e6f0026 0x2002009c0050062 0x39bc3cc801313d6 0x6d2002c0050062) (w 0x226c70240138126 0xb6c2d580f514be 0x7b42cc832f0652 0xe9c71e835511ae))))))))) (q (q (q (q (q (q (q (q (w 0xaac01d88c711aa 0x4001802f000a 0x454071832e802b 0x1b0c009800e8063) (w 0x162c71e83550062 0xaac1d388c711aa 0xc000802f0076 0x1fea009c005002a)) (q (w 0x2f2a00acc730eea 0x1cec0a2850d0a4e 0x3d41618d4708b2 0x38f41aa832f0652) (w 0xe61ef82ab074e 0xe201eccb90555 0x4c00a803d03da 0xec463892b11aa))) (q (q (w 0xc01782ab0cea 0x1432980050002 0x14329821c8027 0x97c63240158006) (w 0x46c088800f03d6 0x219412b80310546 0x540098103032a 0xc0178e3d06aa)) (q (w 0x2f2a018c0050002 0x1b40c8846102ca 0x3c07682c30c0a 0x254c68d832905b6) (w 0xaac1aa890d035a 0x40178e3d1842 0x229402f81aa8073 0x3b407581910332)))) (q (q (q (w 0xcac17781e918b2 0xc0178355035a 0xf603680050002 0x351c53d84cf1b01) (w 0x36a42ef822313aa 0x23c2208a5b0aba 0xa741c2829119d2 0x3c01e80f5055e)) (q (w 0x1ca436a890d0c56 0x38f461087650ea6 0x90c0ef8001005e 0x1d8c01c81ed051a) (w 0x251400a80131046 0xc400282ab118e 0x2e201cc0030cea 0x37b46c884170162))) (q (q (w 0x7ac06e839d00e6 0x2746c4832b0a02 0x3408880e5144e 0xc448681ad0072) (w 0x5400989551842 0xc0178e3d06aa 0x4c1ac80050002 0x19bc636400d802a)) (q (w 0x19d44ef8c310e9e 0xc41aa83290586 0x38f400689df0bb2 0xc0028001005e) (w 0x1ab44f38cf48003 0x91400081ed051a 0xc433a800d13be 0x600286530006))))) (q (q (q (q (w 0x2e3c07c400386be 0x1dbc05b826d0052 0x6fa002c0010e72 0x16343b78005171e) (w 0xb2413640058002 0x53410e8167016e 0x42c68739000a 0x361708000800b)) (q (w 0x2009c37b0001 0x984000401584b2 0xe63b780008063 0x201ec7df0001) (w 0x5a4000404582d6 0x12e0b38000808f 0x2027c36d0001 0x57c000405982c6))) (q (q (w 0x1761b8800080b7 0x2032c3750001 0xdcc000406d86ee 0x1de1bc800080e7) (w 0x2042c2e50001 0x3f4000406180c2 0x27e1748000813b 0x2054c2e30001)) (q (w 0xdf400040ab86d2 0x2e61b580008163 0x2062c0031271 0x4ec00040dd902e) (w 0x38e09e800081c3 0x2072c1430001 0x1a5c00040eb8296 0x3be0a7800081db)))) (q (q (q (w 0x207dc1570001 0xc1ca40fd915a 0x4360bd8000820b 0x2033c0670001) (w 0x31ec000410f9372 0x45e64980008223 0x208cc79d0001 0x23cc000412391de)) (q (w 0x4b639c80008253 0x2098c1870001 0x6f4000413b836e 0x50e0df8000827b) (w 0x5720a3c1c30001 0xc0ac414b8006 0x55e49d8000829f 0x20acc99d0001))) (q (q (w 0x75c000415d9be6 0x58e1a1800082bf 0x20b2c9bb0001 0x7c4000416783ba) (w 0x5ae646800082d3 0x20bcc9bd0001 0x83c000417b87d2 0x61e301800082fb)) (q (w 0x20c5cb130001 0x85c000418f93de 0x65650780008323 0x20cbca850001) (w 0x8cc00041998456 0x6ae4148000833b 0x20dac4f30001 0xc33041b7942a)))))) (q (q (q (q (q (w 0x26604c8000837b 0x20dfc9770001 0x49c00041c3927e 0x75e5088000824f) (w 0x20eec25b0001 0x9b400041df935e 0x5fe0bf800083c7 0x20f8c6410001)) (q (w 0x9ec00041f784ee 0x7ee13e800083f3 0x20fec2830001 0x8040004205850e) (w 0x8265b180008403 0x2107c2890001 0xcb4000421384a6 0x86e001824e842f))) (q (q (w 0x210fc28b0001 0x13e40004223852e 0x8ae14c8000844f 0x205dc0bb0001) (w 0x2dc00040cb8196 0x8b61c78000816f 0x205ac0b50001 0xa8400042338e7e)) (q (w 0xe001824a846b 0x1e7a000c5670001 0x2d3444b423d9cea 0x90e08d82628483) (w 0x162a122c04b0021 0x69c16c4005800a 0x1944475807d0592 0xd4c06a81aa8493)))) (q (q (q (w 0x92e0f3838081ab 0x225a05ec4410179 0x396a120c241090e 0x8f2126c23b0072) (w 0x5a127c6730216 0x110441a8a410946 0x1d94394865111d6 0x231c3a688b70e0a)) (q (w 0x1d943a9812b002f 0x31bc0fb815684a7 0x2904374806e84ab 0x2354394887704a2) (w 0x1d943a9812b118e 0x1d943948b2f04e2 0x1405e862b0952 0x329405a42578caa))) (q (q (w 0x1405e8257033e 0x51403e80b684af 0x1ba0d4c1a50352 0x290412885d914b2) (w 0x18ac43b8879106a 0x1d4c09584a90e52 0x28a037c2710eca 0x67c369810b04a6)) (q (w 0x2f432888eb00de 0x142c680ad04ae 0x8ac0e0806f8caa 0x2e8c262406f80de) (w 0x67c07a8b7f062a 0x235405a81a9070e 0x194446386df11d6 0x1bc44087fb1072))))) (q (q (q (q (w 0x30406380028147 0x23ac3a68cd10722 0x28c4418651118e 0x1bc43987fb1072) (w 0x46c07c4003800a 0x167c09481ed03d6 0x231c6a388d508b2 0x8740c683a70b1a)) (q (w 0x42c44086550072 0x20e43fd80030556 0x10ec33440a380de 0x38143038725078a) (w 0x220c66883a70e62 0xc155810b0146 0x220443f881110e6 0x1403788390ff6))) (q (q (w 0x7ac1a781aa8007 0x1be06a8061020e 0xe24051c07d01e5 0x23ac46e87f9034e) (w 0x2904399872b0dbe 0x32c00881451342 0x162c0428039030e 0x2b6001858d000a)) (q (w 0x19fc1c480a316f9 0x440a288dd0dae 0x21401c81870196 0x2b43fd88730b16) (w 0x16001858d000a 0x24340b981570175 0x163404280051c7a 0xe001865501aa)))) (q (q (q (w 0x89a002cdb11619 0x3e413a817f0c16 0x5f409681e30052 0xc01c80b7030e) (w 0x32bc11281ea8147 0x19e104806714f2 0x162a056c24f064d 0x6c2051c58d0146)) (q (w 0x19cc4128d61026a 0x3060cf88b70cda 0x3762063c0390b15 0x3ce40087f91816) (w 0x41e09f81d50d91 0x20946b081490265 0x19b40cf8673034e 0x25457a812b916e))) (q (q (w 0x17a41cb83b912f2 0xa409a81e3030a 0xb0c14f80f91716 0x182c05b807d00ca) (w 0xc06380770146 0x1c42c340298b1a 0x2e4c08f84f103aa 0x25e2038c0411592)) (q (w 0x4d4038819f0f76 0x1f43058029171a 0x8040518003016e 0x31c032807701da) (w 0x291c3eb40298b1a 0x1c641b8135107e 0x1b5400180959cd2 0x25e445b871f0eca))))))) (q (q (q (q (q (q (w 0x31c10080a30052 0x28e55688428053 0x3e2002c0051009 0xe02063c22f0452) (w 0x1b4c1eb411f838e 0x36c4706412d834e 0x1a3a099c805153e 0xe4250816104aa)) (q (w 0x88402d824a827f 0xe414f819102c2 0x432014c029171e 0x2ffa011c01f0046) (w 0xb2407f81d9006a 0x5ce0cf812d034a 0x5fe4028db1070d 0x5ce0bf861302e5))) (q (q (w 0x1c2014c0290b15 0x22dc38f866d0da6 0x12c0a64071833e 0xb0c724802e82ff) (w 0x49c2d28798830b 0x1f40c2810b1cfa 0xaac0fe80b7030e 0x72a0c2c029005e)) (q (w 0x271c02e418d8236 0x338c161833313a6 0x1f408681ed063a 0xe43288cb10d8e) (w 0x6320d4c10b028a 0x2c409d81eb0272 0x6060d680130302 0xbc15581ad0351)))) (q (q (q (w 0x8c0fb82ab0266 0x16c0b082a902ae 0xe42c68185029a 0x90c0f540298052) (w 0x162a099c0610426 0xa600186530052 0xe4014858d02f1 0x11c022800e830b)) (q (w 0xa4001807f031b 0x73443b41a9830a 0x216446a88dd153e 0x6c60cf8085118e) (w 0x440d88b8f027d 0x16340ab8653029a 0xa4001807f0352 0xe2c58185028a))) (q (q (w 0xa608d811d0221 0x19b40d3807d195d 0xfc6804111916e 0x4fe5438e370236) (w 0x616572807d1245 0x1e920d4c1870b1d 0x7fa0d8cc1d0c62 0x73657289570552)) (q (w 0x84c2f880950481 0x1c7c36f874d039a 0x8ec45b8651118e 0x19540018187013a) (w 0x6c204ac1a912f2 0x6f20d8c7ad0fc2 0x32a40f0888b01b6 0x49c09985eb017e))))) (q (q (q (q (w 0x340415a82b90362 0x8ec09f820f0676 0x1b1c36f802f0556 0x1d943be876d0ca2) (w 0x8640c388c70e9a 0x53400981eb0226 0x254001806100e6 0x163a039c0770352)) (q (w 0x11b441c40958072 0x4e609c81ca81b7 0x1b841da867104fd 0x714341830a827f) (w 0x67c193865102ea 0x286c6a7417583b6 0x1b1c1eb81a30bd6 0x3cc03886510182))) (q (q (w 0x1c72060c19f02ea 0xbc079803f0216 0x2f9c09f819f0182 0x27c0b381330c16) (w 0x2ac04a803d001a 0xc11d8039013a 0x25e201fc0730586 0x131c32a80d10256)) (q (w 0x7ac13a80f90b4e 0x5f405b807d03fa 0x6dc06c820914c2 0x27e0018073007e) (w 0x27c055c11b02a5 0x3bc0db800b012e 0x27e01f8003016e 0x19c1078e690145)))) (q (q (q (w 0x27c32886df007e 0x2c41d68126813f 0x19c0db81eb1caa 0x27c01f80650412) (w 0x34c06c81388147 0x5b406382ed0236 0x6b405181e702a6 0xfc0398003013e)) (q (w 0x1944683823c813f 0x7b410780730586 0x39c0078067028e 0x9d4076800301f2) (w 0x28e04f803f00ca 0x19545c589e90269 0x28c0f581530552 0x83c0328073001a))) (q (q (w 0xc01f809f00ce 0xac50c84ee8147 0x31c08d86710396 0x2c40f5815302da) (w 0x28c0d68021029a 0x3b4006806500ce 0xc039803f013e 0x1f5c0a4876a807f)) (q (w 0x1ce3f8883f106e 0x270c3e885351551 0x30ba04fce610ff2 0x22bc533820b0306) (w 0x69c03e80328147 0x22dc47b866d01ea 0x11c05182128067 0xcc07940a38006)))))) (q (q (q (q (q (w 0x39c10583b5046e 0x1ca019c0390476 0x1540798651006e 0x131c2d3865509e2) (w 0x57c06b80df0986 0x51405180330426 0xe401f80b90476 0x1952019c0950006)) (q (w 0x12c023821302e6 0x19b40a2809d00c2 0xcc32886df116e 0x1c432a4037807e) (w 0x514019803701e6 0xce01c803f0476 0x21e43d285d902e1 0x2dc44e48384806f))) (q (q (w 0x3ac1548081006e 0xc05c823b02be 0x231c3a686510dbe 0xaac0858cb100fa) (w 0x8ec07981450072 0x53401f817f005e 0xce01c80950066 0x47a01bc18d007d)) (q (w 0x71c0bd405584ea 0x50c01b81f900aa 0xcc01f80030096 0x35c06f84c6806f) (w 0x131c2788c7080ab 0x17a41cd84851056 0x5840b782750dea 0x19540888b6b00aa)))) (q (q (q (w 0xcc0ab809f028a 0x4aa040c037007e 0x2e3c0ce40a380fa 0x27c04086550146) (w 0x20601f8157006e 0x2060408b8f0321 0x1f418280ad033d 0x2040fc80e7195e)) (q (w 0x163c0198003006e 0x71c0c0817a806f 0x58410f82550046 0x12c02d805902ae) (w 0x63450940238006 0x7e40938e1d0ee6 0xfc00180230142 0x163c01b82ab0066))) (q (q (w 0x25e402a80708047 0x3e40b086550b4e 0xc01183590066 0x6345c7803f028a) (w 0x274c1244037807e 0x164083814080b3 0x9d41cc805d0caa 0x7ac1ad881d0b8a)) (q (w 0x7c0e386710b52 0x32bc16480270056 0xdc00580e702c2 0xc019803f028a) (w 0xd6c40e8140806f 0x72c0e386710b52 0xb24013802b003e 0x55c0b080e7195e))))) (q (q (q (q (w 0xdc0d6814d00b6 0xcc0118003007e 0x2e7c31b8586803f 0x18c0728655134a) (w 0x19c46518b91097a 0x9d40f5813b0d0a 0xa40e382a900ca 0x43401c820501f2)) (q (w 0xc00f81030b1e 0x16a42d58aae8047 0xac199821d03b6 0x6645e9832f00fe) (w 0x81415480290046 0x163c01c810d01f2 0x8e001801f0206 0x77c00783990165))) (q (q (w 0x7ac07881d7037e 0x46406e8195021e 0x40c042820d00c2 0x5fc5824027813a) (w 0xbe42e283990902 0x3c471b81d70b52 0x9bc00781bf0386 0xccc04e820d004e)) (q (w 0x8c0428119040a 0x7e001801f0206 0x22dc12687050eb1 0x2684538824c8047) (w 0x168c24e802c804f 0x7ac0ac82150ab2 0x27f444c80970156 0x19c3298a610a42)))) (q (q (q (w 0x82403b80ef00ca 0xa604a8003003e 0x20043fc844b0f31 0x2d2016ce6f0ff6) (w 0x524514403399ca 0xce019883708c2 0x8cc0db823503d5 0x26a01bc0950b1e)) (q (w 0x2dac263819f0066 0x2e344d080f903da 0x2e44329801100fa 0x5f407782c314c2) (w 0x25400f8187016e 0x2622014c0370052 0x69c4708121002e 0x19b40f5813700fa))) (q (q (w 0x26843b2877d116e 0xa42c740178136 0x3802014c0950412 0xce3fc87d10a6a) (w 0x4345b58055142d 0x19b407a81a700fa 0xde0a288b711ee 0xdc4b882bb1ac1)) (q (w 0x51404d885911ee 0x1ea01bc6531342 0x51432989a114e2 0xa40c68157006e) (w 0x9d40bd4029803e 0xac03582c1038e 0x39c65780f90592 0x8cc05581ea806f)))))))) (q (q (q (q (q (w 0x163c329890d043a 0x7c04a80370052 0x55c1a640398006 0x7c04a80370052) (w 0xe404a82090006 0x6c0c2824e8053 0x64a00dc19f0c56 0x1d411c8a87014e)) (q (w 0x24942a740378236 0x38dc1c486dd1c72 0xdc72a802d03b6 0x130c1ce80f5019e) (w 0x18344e0863b0c3e 0x194c521847d075e 0x7c2de811300d6 0x1f401140378006))) (q (q (w 0x6a011c653150e 0x1840f580230236 0xe042f883fd006e 0xd641098223007a) (w 0xe7c089809d0052 0x7c03081eb00d6 0x2a4c6aa40238006 0x2f4565866d0216)) (q (w 0x76c0168e5b116e 0x90c1da801a805b 0x7ac03581130046 0xa41ac801f00c2) (w 0x290c211401b8006 0x18243228a191586 0x179c03585bd02da 0x18c03280b102b2)))) (q (q (q (w 0x194c049845500ae 0xc0338077007a 0x79463580168047 0xf403180230702) (w 0x1dc1ac801f0ca6 0xc00d806700ca 0x1ac4c340378052 0xdc073802b01f2)) (q (w 0x7c00d806500ce 0x46c384401b8006 0x130c0cf83b7005a 0x3f402389c10c76) (w 0x194c10980d701be 0x13c05c823b06b2 0xc089801f00d6 0x2e3c075402d8052))) (q (q (w 0x7ac035802d0056 0x6c001801f00c2 0x17c0898cae805b 0xe0402e803d03d6) (w 0x25842bc40378006 0x3c0228099152a 0x47413a81db0262 0x3ea01cc1450552)) (q (w 0x79401c8143002e 0x7c3298157006e 0xb400d800306b2 0x266c34040178052) (w 0xdc09681d2806f 0x16ac31f8985033e 0xac16480f703b6 0x39c0b08caf0552))))) (q (q (q (q (w 0x51401680170016 0xd6400f86530036 0x8a00bc0030052 0x4cc657401b966e) (w 0xc00580e70592 0x2c0ab801a8017 0x277c2ec88c70e9a 0x194c00b814d043a)) (q (w 0xc0148359003e 0x3c23f80268017 0x82404e81290ca6 0x7c00581e70176) (w 0x93c0cf40178052 0x39bc07b863f130a 0x3ac0ff807d0056 0x82400b8ae50552))) (q (q (w 0x5e00f800b0006 0xaa44a586d70711 0x63c0c684a10132 0x4a40a284590ca6) (w 0x269c0d280068037 0x17e43ae875311d6 0x1d421180f5086e 0x16ec31f839d15ee)) (q (w 0x82c23880410b56 0xaa400483fd003e 0xc2a003c00303fe 0x3cc32880bd0666) (w 0x67c2408e5b0932 0x18fc0e382028047 0x8ec011820b000e 0x194c009804b00ba)))) (w 0x5140f485e7001a 0xd6400b801b01be 0xc00f800b0252 0x78052)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,103366442541170),(1,1884206),(2,13873068562593222647838),(3,100066094596128),(5,12215287854),(6,12148170866),(8,1277980),(9,12685058205),(10,15772000427),(11,100065893269536),(12,1116976277384519710),(13,616564868402986319006514135072),(14,20267261987),(15,2031662),(16,1761313),(18,827035228664883612133678768142),(20,12214755374),(23,12214255649),(24,15771984011),(25,12766200861177051070490),(29,126458870415393),(33,7180869643),(34,14698111115),(36,986406528108871734),(37,14698127515),(41,827035228702344553834146553870),(54,103366039781530),(55,1121496924005982254),(57,1053962171787214902),(59,11946770586),(66,12282388594),(67,544998783340699704),(70,391843407305367578),(82,1042420474522404676952757035030),(84,12282388627),(87,581898015048859899945064489075),(88,12684992669),(97,8120770593),(98,86322065752154),(101,100616723734642),(102,6937141223661031260738377006440475),(106,136901479964718),(109,767597786022712930382746370079),(110,100616455241842),(112,128657021624367),(113,8486331036854419079215),(115,127004801294382),(116,136351656042526),(120,833264898251276334),(121,128657490526238),(124,96768433111086),(127,117659959230487),(128,136354475212833),(129,127005875298350),(130,168229104672791),(139,824252201572737178),(140,101167352037490),(145,1053943480156758130),(148,136903292002418),(154,123707273224246),(158,1099006961804787759),(165,27202085446041802861789190),(166,10469916705),(167,10276976397484404739489798),(171,10537361542),(172,12684951709),(173,101716906573991),(174,85221144535073),(177,103366375071858),(178,846777345796784242),(180,1053940179675463727),(181,120960977551517),(188,100616723710066),(190,129205233991726),(195,129204562903086),(196,50583642456090),(197,986388935117963421),(202,103366375194738),(203,128657558495279),(213,136901547188390),(215,202317388120111),(218,100615649935474),(219,819748601005752435),(221,435807185773817442327222927495),(229,10201727009),(231,93694961001327506592374815),(238,8633923003842873409583),(248,136904835522726),(253,1040432129304059950),(255,1040428280677720110),(267,66497856874319423049252979),(269,1342132619454013450),(270,15033565217),(275,123709756686493),(278,8670816491989286207622),(280,1053939631060500527),(290,14698111004),(320,557107777653434323411017146399),(326,166029410254886),(330,1504261105521393678),(334,24696889392),(341,704545),(342,824258247879999602),(344,6979706897),(357,25840670990358),(374,819754100241612915),(376,127008157278374),(378,1666395089884561427),(390,75264635128894884081279129),(428,15772475506),(469,940945662838754743720752840738),(470,10469253151),(477,3948013107171844939802),(486,130872971697813208642543630),(501,517972787127312415),(514,1558295504352436235),(516,199018785939533),(522,136351656050718),(530,2332724719933887174879372567003142),(536,183623811153934),(538,183623408467982),(554,15034097808),(561,104584702257691367991140371),(570,120410819158130),(577,963886882650996851),(602,1540279456911474710),(619,1116976276444995614),(639,1013430876934242385),(647,1558296054712647754),(650,1558295504352788506),(669,48384350765078),(676,58829979705429),(686,1585320400987529296),(708,1504281445748260911),(710,1884275),(711,1917043),(718,36573806387904480635379734),(742,247723820377620494),(774,134154512908402),(784,136905640812658),(787,6774572423133787505701352387002382),(796,8301854571868054609943),(808,432),(817,1823976541990764550),(822,3514655),(829,8120623152),(838,3350817),(840,8302021240248908120221),(842,1747451636638908488),(853,66528171720760),(856,463901001410535438),(858,3547439),(859,3186995),(864,297137347494716228791800496162),(879,3547457),(883,1787984033285242952),(888,1751926095852224527),(894,247614305093047990154204168202),(898,3514703),(910,30790016974870),(911,3514715),(912,544983387359035417),(923,70730241085215083955568755),(931,66528238829624),(945,3449203),(946,413),(953,66528171745367),(971,1044962120432017454),(998,202317387923503),(1041,420),(1058,8120623151),(1067,13577857603715317104687),(1068,416),(1069,264949393471234821048244518918),(1076,1666451723256750181),(1077,24696913937),(1103,183624952004678),(1115,428),(1123,424),(1131,6912786470),(1135,216198623455920160),(1148,385056),(1158,15033663521),(1166,224307083640913),(1170,3514721),(1173,3481935),(1174,3449143),(1186,3481903),(1191,3449175),(1192,2028466291749552949036331521163270),(1198,3416445),(1206,123159932805150),(1207,7181303856),(1208,3416411),(1238,6494024117452704669832),(1249,136347294523422),(1252,1117021357562339383),(1257,136351656902713),(1258,36271648796553706417479720),(1259,1612345297286389807),(1263,128657893703713),(1267,3416427),(1273,3449191),(1295,8080637785666051260531),(1303,21475295279),(1325,202317388062767),(1328,950359589014364275),(1333,517963990832963606),(1345,7748434218219788238904),(1349,3514711),(1355,458784),(1394,393248),(1399,7564079388915934544008),(1421,117657945956491),(1449,202315508850736),(1473,10403111055),(1478,103915862761628),(1491,11031603344631304355874),(1492,63779392602162),(1497,8486511180284925698087),(1507,25840670990362),(1509,123159932780577),(1515,126449676247070),(1518,127007083249801),(1532,13872496542212252172313),(1547,123709286916241),(1552,1121523313090437255),(1558,517964540790104090),(1569,1288055334031802390),(1574,129208119345182),(1577,75263159357832243644145800),(1613,16710893598),(1624,17044175241230),(1640,1008926170479853643),(1649,11437373169657520111647),(1652,123151745146895),(1660,126454038577185),(1692,100615582834826),(1695,1896072073810731055),(1699,47834259308566),(1702,3758481440),(1729,1053942929327014026),(1748,6979977264),(1751,7181443120),(1779,136349643374625),(1798,24092540976),(1807,203417772253234),(1811,13208985775941825642526),(1817,1504242962169978911),(1822,15033630753),(1823,202317320814639),(1826,3691249689),(1837,1053965472737525802),(1840,136351656124446),(1855,1540347076943732758),(1860,136349642858526),(1861,9150553435097082044446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xecc5ee82f107b9 0x1e4211839d0b76 0x2b9415481ff08aa 0x5bc23a851d0a32) (w 0x6c00480e7000e 0x4a4329801701be 0x7c00581e90bce 0x1e001802906b2)) (q (w 0x53471e80130619 0x2c0068621000e 0x1e00f80290ca6 0x61c0be81171719) (w 0x5e406a80f90b1e 0x6ac1a780f100de 0x1c001801f0206 0xac0f887968013))) (q (q (w 0x17c5c181fb001e 0x6ac1a780f10012 0xc0038103003e 0x1ac2003c8f90007) (w 0x224a004c2af0122 0xabc01780090cf6 0x1d943b68007000a 0x2e9c10d40058006)) (q (w 0xcd418b400984d6 0x8ec03b400b858e 0xc3298bb2801b 0xa34161800c802f) (w 0x42c0e08017063a 0x231c4a2802f0556 0x360018823125a 0x1f3432785731935)))) (q (q (q (w 0xa4419b804d0012 0x28bc157800b051a 0x1fb43fe87ff03ea 0x257401785c7001a) (w 0x1d943a986d510b2 0x208c49688c7128a 0x194c4ef40098006 0xb3c045885b001b)) (q (w 0xa3418e8291066e 0xa7400b8ce30016 0xc08582af0382 0x1d943a9802f0556) (w 0x208c49688c7128a 0x7d45eb88d68017 0xc004800b0ffe 0x14003802f0556))) (q (q (w 0x231c4a2828e800b 0x2e49681ce8013 0x175200bcbc70005 0x6aa00dc3f50062) (w 0xb2a00fc353040e 0xabc0488651079a 0x164c0d740238006 0xb3c17a40278b22)) (q (w 0xa4402881f30296 0x42c6748c430012 0x194435a88b70cda 0x194c15588230ec6) (w 0x141432886b5003a 0x1c15781b30382 0x86c2fa40298006 0x198c2d486a70b56))))) (q (q (q (q (w 0x351c0f681f3073e 0x118c004829102aa 0x2f2c6748c4308c2 0x1c7c545866d0216) (w 0x1d4c32886b5116e 0x7432982ab0eca 0xabc01486510d6a 0xc003802f0382)) (q (w 0x174c03b40298b8e 0x5ac10b801314c2 0x12c32a82270a8e 0x6cc01481ad0022) (w 0x211443e4013800e 0x14a427f402b8006 0xea4212850f0862 0x11842318d470782))) (q (q (w 0x19b40d680910056 0x22dc38f8a8b0e0a 0x9c32886b5003a 0x132400187650ea6) (w 0xaac0858823014a 0xa4009802b8caa 0x6da009c007005e 0x12c004823b032e)) (q (w 0xabc329890d19d2 0xc00380130382 0x1cdc03481b68053 0x89c2a380e102d6) (w 0xa4008804b0caa 0x6cc00980210006 0xfac5e54029800e 0x1c155800d0ca6)))) (q (q (q (w 0xbc00980290056 0x101c287400d800e 0xea437e89510c4e 0xbc04682aa8027) (w 0x3400281450006 0x7c32a4005800e 0xabc004823b0316 0x360e0890d19d2)) (q (w 0x1a4421b80910861 0x11640d684b50992 0x151c0b583df044e 0xaac45b8a8b0e0a) (w 0x120c05480768053 0x161c24a858f0ba6 0x840d68431086e 0x1c1401481a107be))) (q (q (w 0x89c2a3816b116e 0x6cc122800d0022 0x360018005000e 0x7b432a83550355) (w 0x38f467482af0522 0x460e086510d6a 0xc00380050ca6 0xae1d680068053)) (q (w 0xaac6f387730f85 0xb0c70f402d8372 0xcc201cc077006f 0xe40628115006e) (w 0x24148823b03da 0x194435a887d055e 0x143a01bc8230ec6 0xea40098425091a)))))) (q (q (q (q (q (w 0x1c145358d470782 0x4e23088b70e3e 0x14c41d082810c4d 0x42428a8189084a) (w 0x118c20280130336 0x19b4016803708c2 0x22dc38f8a8b0e0a 0x21a432886b5003a)) (q (w 0x8415588230ec6 0x3400880290056 0x24400380050006 0x1b2002c58d0006) (w 0x1a52006c0150162 0x2fc05786f1077a 0x8640f540118096 0x227c17689d5001a))) (q (q (w 0xd41ef8aef18a6 0x1f4008800f143e 0x840d6862b00a6 0x1ff43f680070556) (w 0x16ac0258003000a 0x20147308086801b 0x175c2ef801b001a 0x1ad43a9855d14b6)) (q (w 0x36a44008705124a 0x36bc45b86510eca 0x243410e87fb0556 0x1415780071c7a) (w 0x25b4616400d8006 0x1fb430282cf029e 0x1d8c00287f908c2 0x23c00382ab1046)))) (q (q (q (w 0x194435a80530112 0x36a42d588b70e0a 0xbc220800d055e 0x1c3fd81c90006) (w 0x25bc400400d800a 0x30840ac815d045a 0x38f448687fb003e 0x3432a8003055e)) (q (w 0x143fd8441000e 0x3e329800d8b1a 0x270c326853d0755 0x1b7c15787ed0fa2) (w 0x1d943be87530ca2 0x4600288050006 0x20143da8e8917f1 0x1b9c48e8b528027))) (q (q (w 0x12d200dc68d0d12 0x11743558ba9020a 0x1a1c35b801b099a 0x1d943a988b71516) (w 0x1114012886a8037 0x49400d81d10106 0x440bb89c30026 0x1ff400788050186)) (q (w 0x1c14157800d0ade 0x1d4c32886b5116e 0xc00287650eda 0x742007c0070556) (w 0x440bb89c30036 0x16b406181250562 0x1ff432988050032 0xc157800d0ade))))) (q (q (q (q (w 0x3c3ff80070556 0xabc0044005800a 0x3e1658002801b 0x1a008c00506b1) (w 0x194c4e940139c7a 0x167200dc013152e 0x274c6f38cf9074e 0xaac01780ff0ca6)) (q (w 0x44009801b0042 0x8ec46f401b8006 0x7b41c082af0196 0x46400081e703ca) (w 0x38f454b833301c6 0x6c0088003000a 0x2a5c3298e888003 0x7600d80010046))) (q (q (w 0x8ec00180910019 0x33e400c80050196 0x74155814d0ca6 0x1400d80110002) (w 0x3e07f800e8003 0x1ca00cc6390595 0x1400c8049026a 0x3c00980030002)) (q (w 0x10d420486fc801f 0x15241f2829502aa 0x279c06480cd0f86 0x32c438e87051516) (w 0x1f1c3e588b710b2 0x2444e985cd0372 0xbc0e580ff0ca6 0x3c01082ab029a)))) (q (q (q (w 0x4c0018001000a 0x1fc472287b4801f 0x2a2c73f8a828033 0x135c39088b70586) (w 0xaac07f86531bce 0x1fc419c80190042 0x14009800f0f6a 0x194c7458d4c801f)) (q (w 0x21400180210046 0x66009800f000a 0xc0da8b1b02d1 0x1f0a00dc005010a) (w 0x6cc12287cb0776 0xc00b82ab0372 0x3c00c801b028a 0x194c00940178002))) (q (q (w 0x55c02280328027 0x3d406e82111b06 0x4f422c858b096a 0x183c545871f0c1a) (w 0x3a2426b8747116e 0x5c3fb8013100a 0x21400c801b028a 0x140018001001e)) (q (w 0x3e4eb80028003 0x4e71382af1c19 0x33a41488d3f0d5d 0xbc15780030556) (w 0x4401d81c11766 0xaaa008c003000e 0xbc41189f3001e 0x4462687ff000e))))))) (q (q (q (q (q (w 0x34e40004011800a 0xcac156815a802f 0xc400a801701ba 0x400280850196) (w 0x543298010802b 0x460028007029a 0xd6400188451125 0x53400a802f0022)) (q (w 0x1ac200cc007000a 0xaac04888230016 0xbc001801903ea 0x1c002814d002a) (w 0x39840fa80128017 0x440058c4d0ffe 0x840a68015005e 0x2e0028003000e))) (q (q (w 0x1c72007c00f0075 0x1b040a583350192 0x8fc12381f303de 0x33a462180090522) (w 0x25140e088110216 0xaac45b866d118e 0x215c1578e3f078e 0x1d4c31581770b2e)) (q (w 0x140a681c10eca 0x1c017800b13be 0x27cc00785050006 0x1c155802f1046) (w 0x38cc12386fc801f 0x396c2a484630876 0x204443f89df19a2 0x208c4a7885912e2)))) (q (q (q (w 0x22dc33688c71256 0x1d4c71f8bcb0556 0xc0e089df0eca 0x1c00780118016) (w 0x1fec2208e3e801f 0x277c00787650ea6 0x3e00180070016 0x310c06480430295)) (q (w 0x204406d8ce303e6 0x277c28281c10676 0x404002814d02ee 0x208c496810b001e) (w 0x2c00188b70cda 0x4400382ab005e 0xc00780e9000e 0x4bc4d68016801f))) (q (q (w 0x7b415480dd0232 0x1400182930012 0x231c4a2823b0002 0x141a881228013) (w 0x8c40dd40118002 0xc0b181dd02ca 0x600280cb0002 0x4e0058011001d)) (q (w 0x2403e81590001 0x87400780cb0026 0x1400381ad029a 0x2632980018016) (w 0x1a4421b8c170b11 0x231c29d892b0992 0x5ac22c847507be 0x6b41558547044e))))) (q (q (q (w 0x40028007029a 0x7cc42d400f8006 0xa444e48337066a 0x5441578a2f051e) (w 0x9c46389450daa 0xc65887650ea6 0xbc08580090016 0x28ba009c0070556)) (q (w 0x1b54009887d0676 0x42c004800f0eca 0xc003802f0556 0x1052004c0030122) (w 0xc00482af0ca6 0x5640ca40018002 0x3400140098096 0x1c0a680cb0476))) (q (w 0x400280030122 0x8ec00480f28007 0x1c0a680cb0022 0xc0058001000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h39 h55 h56 h59 h61 h62 h79 h95 h96 h113 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3976 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z949,(R u34 Z1906 34),(R (R (R Z2934 u49 49) u59 59) u61 61)⟩,⟨⟨(R u39 Z309 39),Z4135,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1126,(R Z2112 u97 97),Z3464⟩,⟨Z524,(R u82 Z1325 82),Z2269,Z3683⟩,⟨Z703,(R (R Z1552 u96 96) u126 126),(R u128 Z2477 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z2995⟩,⟨Z361,(R Z1178 u119 119),(R u98 Z2160 98),Z3506⟩,⟨(R Z560 u79 79),Z1370,(R (R Z2325 u111 111) u125 125),Z3741⟩,⟨Z729,(R u39 Z1751 39),(R u113 Z2623 113),Z3902⟩⟩,⟨⟨⟨Z187,Z4047,Z187,Z187⟩,Z1032,(R u56 (R u39 Z2019 39) 56),(R u128 Z3115 128)⟩,⟨(R u1 Z408 1),(R (R Z1234 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z616,(R u32 Z1407 32),Z2351,Z3794⟩,⟨(R u32 Z787 32),(R u34 Z1801 34),(R (R Z2695 u114 114) u120 120),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,Z2076,Z3324⟩,⟨(R u65 Z452 65),Z1268,Z2242,Z3620⟩,⟨Z651,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 Z2392 63),Z3835⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1854 39),(R u62 (R u56 Z2768 56) 62),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,(R u34 Z1917 34),(R u113 Z2947 113)⟩,⟨⟨(R u39 Z316 39),Z4141,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1135,(R u34 Z2119 34),Z3471⟩,⟨Z530,(R u82 Z1332 82),Z2283,Z3697⟩,⟨Z713,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u113 Z2525 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u39 Z1962 39),(R (R Z3017 u114 114) u126 126)⟩,⟨Z385,Z1182,Z2170,Z3525⟩,⟨Z593,(R (R Z1389 u95 95) u123 123),Z2329,Z3758⟩,⟨(R Z749 u31 31),(R u39 Z1764 39),(R (R Z2645 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4055,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,(R u56 Z2028 56),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z423 1),Z1242,Z2223,Z3582⟩,⟨Z622,Z1414,Z2362,Z3803⟩,⟨(R u32 Z793 32),(R u34 Z1813 34),(R (R (R Z2721 u49 49) u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4116,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1077 18),Z2086,Z3333⟩,⟨Z489,Z1280,Z2252,Z3637⟩,⟨Z663,Z1478,(R u63 (R u39 Z2399 39) 63),Z3849⟩,⟨(R u82 Z910 82),(R u39 Z1868 39),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z3999,Z88,Z88⟩,Z963,(R u98 Z1936 98),(R u62 Z2966 62)⟩,⟨⟨(R u39 Z320 39),Z4155,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3489⟩,⟨Z541,Z1343,(R Z2299 u61 61),Z3719⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R (R u39 Z1982 39) u55 55),Z3091⟩,⟨Z395,(R u56 Z1192 56),Z2185,Z3540⟩,⟨Z600,(R (R Z1393 u95 95) u123 123),(R u62 Z2335 62),Z3763⟩,⟨Z779,Z1781,(R u56 Z2654 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,(R (R Z2058 u103 103) u120 120),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z437 65),Z1254,Z2229,Z3596⟩,⟨Z631,Z1428,(R Z2376 u126 126),Z3823⟩,⟨Z799,(R u98 Z1829 98),(R u113 Z2732 113),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z277,Z4122,Z277,Z277⟩,(R u82 Z1107 82),Z2093,Z3341⟩,⟨(R Z509 u66 66),Z1288,Z2256,Z3651⟩,⟨(R Z667 u79 79),(R (R Z1495 u95 95) u125 125),Z2448,Z3860⟩,⟨Z926,Z1887,(R u56 Z2878 56),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1943 98),(R u62 Z2977 62)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4165,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1161,(R u98 Z2151 98),Z3496⟩,⟨Z548,(R (R Z1364 u31 31) u59 59),Z2309,Z3733⟩,⟨Z723,(R u98 Z1736 98),(R (R (R Z2615 u49 49) u55 55) u59 59),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,Z1021,(R u39 Z2013 39),(R (R Z3096 u59 59) u64 64)⟩,⟨Z403,(R u56 (R u32 Z1202 32) 56),(R Z2196 u59 59),Z3559⟩,⟨Z612,(R u32 Z1400 32),(R u62 Z2343 62),Z3789⟩,⟨(R u32 Z783 32),(R (R Z1795 u97 97) u103 103),Z2671,Z3922⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2064,Z3318⟩,⟨(R u65 Z446 65),Z1262,Z2235,Z3616⟩,⟨Z639,Z1440,(R Z2381 u126 126),Z3830⟩,⟨Z821,(R u98 Z1839 98),(R u62 (R u56 Z2755 56) 62),Z3945⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4128,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1115 82),Z2102,Z3451⟩,⟨Z517,(R u82 Z1316 82),Z2262,Z3668⟩,⟨(R Z694 u30 30),(R (R Z1499 u95 95) u125 125),(R Z2459 u64 64),Z3866⟩,⟨Z938,(R (R Z1900 u97 97) u103 103),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3978 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z950,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u39 Z310 39),Z4136,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1129,(R Z2114 u97 97),Z3465⟩,⟨Z525,(R u82 Z1328 82),Z2275,Z3684⟩,⟨Z704,(R u32 Z1623 32),(R u128 Z2478 128),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1955,Z3001⟩,⟨Z380,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3517⟩,⟨(R Z564 u79 79),Z1375,(R (R Z2326 u111 111) u125 125),Z3745⟩,⟨Z735,(R u39 Z1752 39),(R u113 Z2624 113),Z3907⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4048,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u39 Z2020 39),Z3117⟩,⟨(R u1 Z417 1),Z1235,(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z617,(R u32 Z1411 32),Z2356,Z3799⟩,⟨Z788,(R u34 Z1802 34),(R (R Z2696 u114 114) u120 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1072 u81 81),Z2077,Z3325⟩,⟨Z455,Z1273,Z2247,Z3632⟩,⟨Z652,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u63 Z2394 63),Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1855 39),Z2789,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u34 Z1918 34),(R u113 Z2958 113)⟩,⟨⟨Z317,Z4143,Z317,Z317⟩,Z1141,(R u34 Z2122 34),Z3473⟩,⟨Z531,(R u82 Z1334 82),Z2285,Z3703⟩,⟨Z715,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u113 (R (R Z2537 u81 81) u97 97) 113) u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u39 Z1965 39),Z3071⟩,⟨Z386,(R u32 Z1184 32),Z2172,Z3536⟩,⟨Z594,(R (R Z1390 u95 95) u123 123),Z2330,Z3759⟩,⟨(R Z750 u31 31),(R u39 Z1765 39),Z2647,Z3912⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1044,(R u56 Z2031 56),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨(R u1 Z424 1),Z1247,Z2224,Z3589⟩,⟨Z625,Z1418,Z2364,Z3805⟩,⟨(R u32 Z794 32),(R u98 Z1826 98),(R (R (R Z2722 u49 49) u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨Z244,Z4118,Z244,Z244⟩,(R u18 Z1083 18),Z2088,Z3335⟩,⟨Z492,(R Z1282 u81 81),Z2253,Z3639⟩,⟨Z664,Z1481,(R u63 Z2401 63),Z3854⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1872,(R u56 Z2871 56),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z964 u81 81),(R u98 Z1937 98),Z2969⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3491⟩,⟨Z542,Z1344,(R Z2300 u61 61),Z3722⟩,⟨Z719,(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3886⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,(R u82 Z1010 82),(R (R u39 Z1983 39) u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨Z398,(R u32 Z1196 32),(R Z2191 u59 59),Z3542⟩,⟨Z606,Z1394,(R u62 Z2337 62),Z3764⟩,⟨(R u32 Z780 32),Z1782,Z2655,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R (R Z2060 u103 103) u120 120),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u65 Z440 65),Z1256,Z2230,Z3613⟩,⟨Z632,Z1429,(R Z2378 u126 126),Z3826⟩,⟨Z814,(R u98 Z1836 98),(R u113 Z2745 113),Z3941⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R u82 Z1108 82),Z2094,Z3424⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),Z2257,Z3661⟩,⟨(R Z668 u79 79),(R (R Z1496 u95 95) u125 125),Z2450,Z3861⟩,⟨Z934,Z1888,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u98 Z1944 98),(R u62 Z2978 62)⟩,⟨(R (R Z351 u79 79) u103 103),Z1167,(R u98 Z2152 98),Z3498⟩,⟨Z554,(R (R Z1366 u31 31) u59 59),Z2311,Z3735⟩,⟨Z725,(R u98 Z1739 98),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3898⟩⟩,⟨⟨⟨Z176,Z4042,Z176,Z176⟩,Z1023,(R u56 (R u39 Z2014 39) 56),(R u128 Z3109 128)⟩,⟨Z404,Z1211,Z2200,Z3560⟩,⟨Z613,(R u32 Z1401 32),(R u62 Z2345 62),Z3791⟩,⟨Z784,(R (R Z1798 u97 97) u103 103),Z2681,Z3923⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4085,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,Z2065,Z3319⟩,⟨(R u65 Z447 65),Z1264,Z2236,Z3617⟩,⟨Z640,(R Z1442 u96 96),(R u63 Z2385 63),Z3831⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1841 98),(R u56 Z2757 56),Z3947⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1119 82),Z2103,Z3456⟩,⟨Z518,(R u82 Z1319 82),Z2265,Z3670⟩,⟨(R Z695 u30 30),Z1532,(R Z2460 u64 64),Z3868⟩,⟨Z940,(R (R Z1901 u97 97) u103 103),Z2912,(R Z3972 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3979 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,Z951,(R u34 Z1911 34),(R (R (R Z2938 u49 49) u59 59) u61 61)⟩,⟨⟨Z314,Z4138,Z314,Z314⟩,Z1130,(R Z2115 u97 97),Z3467⟩,⟨Z528,(R u82 Z1329 82),Z2276,Z3686⟩,⟨Z705,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u128 Z2480 128),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u39 Z1959 39),(R (R Z3013 u114 114) u126 126)⟩,⟨Z383,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3521⟩,⟨Z565,Z1381,(R Z2327 u125 125),Z3747⟩,⟨(R Z747 u31 31),Z1754,Z2630,Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R u56 (R u39 Z2021 39) 56),(R Z3121 u123 123)⟩,⟨(R u1 Z420 1),Z1236,(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z618,(R u32 Z1412 32),Z2357,Z3800⟩,⟨(R u32 Z789 32),(R u34 Z1810 34),(R (R Z2699 u114 114) u120 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1074 u81 81),Z2080,Z3327⟩,⟨Z486,Z1274,Z2249,Z3633⟩,⟨Z653,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u63 (R u39 Z2396 39) 63),Z3841⟩,⟨(R u82 Z906 82),(R u39 Z1866 39),(R (R (R Z2800 u114 114) u120 120) u126 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u39 Z318 39),Z4147,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3475⟩,⟨Z532,Z1337,Z2294,Z3706⟩,⟨Z716,(R u34 (R u1 Z1663 1) 34),(R (R u113 (R (R Z2538 u81 81) u97 97) 113) u114 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4031,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u39 Z1971 39),Z3085⟩,⟨Z387,(R u32 Z1187 32),Z2174,Z3538⟩,⟨Z595,(R Z1391 u123 123),Z2331,Z3760⟩,⟨Z777,Z1770,(R u56 Z2652 56),Z3913⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1046,Z2052,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨(R u1 Z426 1),Z1248,Z2226,Z3591⟩,⟨Z628,Z1423,Z2368,Z3806⟩,⟨(R u32 Z796 32),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨Z275,Z4119,Z275,Z275⟩,(R u18 Z1089 18),Z2089,Z3337⟩,⟨Z497,(R Z1285 u81 81),Z2254,Z3641⟩,⟨(R Z665 u79 79),Z1490,(R u63 (R u39 Z2402 39) 63),Z3858⟩,⟨Z917,Z1877,(R u56 Z2872 56),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z966 u81 81),(R u98 Z1938 98),(R u62 Z2971 62)⟩,⟨⟨Z332,Z4159,Z332,Z332⟩,Z1156,(R u98 Z2145 98),Z3493⟩,⟨Z546,Z1349,(R Z2302 u61 61),Z3726⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3895⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R u82 Z1011 82),(R (R u39 Z1984 39) u55 55),(R (R Z3093 u59 59) u64 64)⟩,⟨Z400,(R u56 (R u32 Z1197 32) 56),(R Z2193 u59 59),Z3543⟩,⟨Z607,(R u32 Z1395 32),(R u62 Z2339 62),Z3784⟩,⟨Z781,Z1792,(R u56 Z2664 56),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1053,(R (R Z2061 u103 103) u120 120),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨(R u65 Z441 65),Z1259,Z2231,Z3614⟩,⟨Z633,Z1430,(R Z2379 u126 126),Z3827⟩,⟨Z816,(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3943⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u82 Z1113 82),Z2096,Z3445⟩,⟨Z512,(R u18 Z1297 18),Z2258,Z3663⟩,⟨(R Z670 u79 79),(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3863⟩,⟨Z935,Z1898,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4018,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),(R u98 Z1948 98),Z2989⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1176 u95 95),(R u98 Z2154 98),Z3500⟩,⟨Z558,(R (R Z1367 u31 31) u59 59),Z2320,Z3738⟩,⟨Z726,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,Z1025,(R u39 Z2016 39),(R u128 Z3110 128)⟩,⟨Z405,Z1214,Z2205,Z3561⟩,⟨Z614,Z1404,(R u62 Z2348 62),Z3792⟩,⟨(R u32 Z785 32),Z1799,Z2682,Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4091,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1064,Z2067,Z3321⟩,⟨(R u65 Z449 65),Z1265,Z2240,Z3618⟩,⟨Z643,(R Z1446 u96 96),(R u63 Z2388 63),Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,(R u62 Z2762 62),Z3950⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,(R u82 Z1120 82),Z2106,Z3460⟩,⟨Z519,(R u82 Z1322 82),Z2267,Z3680⟩,⟨Z700,Z1534,(R u128 Z2473 128),Z3873⟩,⟨Z941,(R (R Z1904 u97 97) u103 103),Z2922,(R Z3973 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3981,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u34 Z1916 34),(R u113 Z2946 113)⟩,⟨⟨(R u39 Z315 39),Z4139,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1132,Z2117,Z3469⟩,⟨Z529,(R u82 Z1331 82),Z2281,Z3688⟩,⟨Z707,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z2483 u111 111),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u39 Z1960 39),(R (R Z3016 u114 114) u126 126)⟩,⟨Z384,(R (R Z1181 u95 95) u119 119),Z2166,Z3524⟩,⟨Z572,(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨(R Z748 u31 31),(R u39 Z1763 39),(R u113 Z2636 113),Z3909⟩⟩,⟨⟨⟨Z194,Z4054,Z194,Z194⟩,Z1039,(R u56 Z2025 56),(R u62 Z3194 62)⟩,⟨(R u1 Z421 1),Z1239,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z621,(R u32 Z1413 32),Z2359,Z3801⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),Z2700,Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4115,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1076,Z2083,Z3328⟩,⟨Z488,Z1277,Z2250,Z3635⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3848⟩,⟨(R u82 Z907 82),(R u39 Z1867 39),(R (R (R Z2801 u114 114) u120 120) u126 126),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3997,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z962,(R u98 Z1932 98),Z2965⟩,⟨⟨(R u39 Z319 39),Z4149,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2131 34),Z3488⟩,⟨Z536,Z1341,(R Z2297 u61 61),Z3716⟩,⟨Z717,(R u34 (R u1 Z1666 1) 34),(R (R u113 (R (R Z2539 u81 81) u97 97) 113) u114 114),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R (R u39 Z1979 39) u55 55),Z3086⟩,⟨Z392,(R u56 (R u32 Z1191 32) 56),Z2179,Z3539⟩,⟨Z599,(R (R Z1392 u95 95) u123 123),(R u62 Z2332 62),Z3762⟩,⟨Z778,Z1780,(R u56 Z2653 56),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,Z2055,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨(R u65 Z434 65),Z1251,Z2228,Z3595⟩,⟨Z630,Z1424,Z2370,Z3809⟩,⟨(R u32 Z797 32),(R u98 Z1828 98),(R (R (R Z2726 u49 49) u55 55) u61 61),Z3938⟩⟩,⟨⟨⟨Z276,Z4121,Z276,Z276⟩,(R u82 Z1103 82),Z2091,Z3339⟩,⟨Z498,(R Z1286 u81 81),Z2255,Z3642⟩,⟨(R Z666 u79 79),(R Z1494 u95 95),Z2435,Z3859⟩,⟨Z922,Z1886,(R u56 Z2875 56),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z967 u81 81),(R u98 Z1942 98),(R u62 Z2972 62)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4160,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1158,(R u98 Z2148 98),Z3495⟩,⟨Z547,(R (R Z1363 u31 31) u59 59),Z2307,Z3732⟩,⟨Z721,(R u98 Z1735 98),Z2594,Z3896⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R u82 Z1012 82),Z2011,(R (R Z3094 u59 59) u64 64)⟩,⟨Z401,(R u56 (R u32 Z1200 32) 56),(R Z2195 u59 59),Z3553⟩,⟨Z611,(R u32 Z1399 32),(R u62 Z2341 62),Z3787⟩,⟨Z782,(R (R Z1794 u97 97) u103 103),(R u56 Z2665 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4081,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,(R (R Z2062 u103 103) u120 120),Z3317⟩,⟨(R u65 Z443 65),Z1260,Z2233,Z3615⟩,⟨Z634,Z1436,(R Z2380 u126 126),Z3829⟩,⟨Z818,(R u98 Z1838 98),Z2753,Z3944⟩⟩,⟨⟨⟨Z289,Z4127,Z289,Z289⟩,(R u82 Z1114 82),Z2097,Z3446⟩,⟨Z513,(R u18 Z1303 18),Z2259,Z3665⟩,⟨Z671,(R Z1498 u125 125),(R Z2458 u64 64),Z3864⟩,⟨Z937,(R (R Z1899 u97 97) u103 103),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R u98 Z1949 98),Z2994⟩,⟨Z353,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3505⟩,⟨(R Z559 u79 79),Z1369,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z728,Z1746,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3901⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,Z1027,(R u56 (R u39 Z2017 39) 56),(R u128 Z3114 128)⟩,⟨Z406,(R (R Z1230 u96 96) u120 120),Z2211,Z3572⟩,⟨Z615,(R u32 Z1406 32),(R u62 Z2349 62),Z3793⟩,⟨Z786,(R u34 Z1800 34),Z2693,Z3926⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4093,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1065,Z2070,Z3323⟩,⟨(R u65 Z450 65),Z1267,Z2241,Z3619⟩,⟨Z650,Z1447,(R u63 (R u39 Z2390 39) 63),Z3833⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u62 (R u56 Z2767 56) 62),Z3951⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4133,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1121 82),Z2109,Z3462⟩,⟨Z522,(R u82 Z1323 82),Z2268,Z3682⟩,⟨Z701,(R (R Z1548 u96 96) u126 126),(R u128 Z2475 128),Z3874⟩,⟨Z948,Z1905,(R (R (R Z2933 u49 49) u59 59) u61 61),(R Z3975 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
