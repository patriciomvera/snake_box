import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8120639513) (lf 827491) (lf 113259361976336)) (node (lf 47832447000599) (lf 1679555) (lf 1925327) (lf 12483674170)) (node (lf 10773348927599370633250) (lf 113813078204559) (lf 14020102025498824900668) (lf 133054732320846)) (node (lf 11745452175) (lf 66526963769431) (lf 3162443) (lf 11745452175))) (node (node (lf 11208351879) (lf 1414163272303001642) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 14429642887) (lf 98530627489893313900199942) (lf 1666395641519816754) (lf 13087719478)) (node (lf 100616656707719) (lf 63228026216531) (lf 8658034801) (lf 131956025983066)) (node (lf 63225878470707) (lf 1794139) (lf 3318163) (lf 63225878470707))) (node (node (lf 13624270987) (lf 4094124077) (lf 1925227) (lf 119857237147676)) (node (lf 102814874558603) (lf 15638143177) (lf 68727597867061) (lf 128655343566906)) (node (lf 15637815465) (lf 5973385299) (lf 3178789) (lf 16108003440)) (node (lf 4094107701) (lf 1810525) (lf 3457393) (lf 4094107701))) (node (node (lf 13892706439) (lf 1135011022027194524) (lf 68726792478797) (lf 14630469667)) (node (lf 1269903) (lf 129207314768011) (lf 66528305946681) (lf 15705071722)) (node (lf 8633913990596238000266) (lf 48934106587159) (lf 3440955) (lf 138554572243056)) (node (lf 101717107957927) (lf 139103053652125) (lf 3375485) (lf 101717107957927)))) (node (node (node (lf 1597575) (lf 136901614297257) (lf 1876195) (lf 126453501706256)) (node (lf 100615582834835) (lf 1876169) (lf 1695919) (lf 14362722390)) (node (lf 1482921) (lf 6510207049) (lf 139104664395965) (lf 14362083414)) (node (lf 7583703085) (lf 53332287332377) (lf 3162451) (lf 7583703085))) (node (node (lf 13356032135) (lf 103916399648939) (lf 66527500755017) (lf 126454038577176)) (node (lf 1253401) (lf 127008023109831) (lf 133605898215603) (lf 12214599734)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 1056865) (lf 1876064)) (node (lf 133602945179827) (lf 12765570287955625001034) (lf 3539297) (lf 133602945179827))) (node (node (lf 95117487743115) (lf 68723570860061) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 12550627467) (lf 50033081294923) (lf 139104933028083) (lf 138550948364346)) (node (lf 8560118009301034123400) (lf 5973385237) (lf 3326245) (lf 16912449637)) (node (lf 12416622771) (lf 53332555816989) (lf 3506547) (lf 12416622771))) (node (node (lf 792713258540826760) (lf 175930450870320) (lf 68727060930605) (lf 15435874339)) (node (lf 1286289) (lf 761933) (lf 13872528070710125068344) (lf 16241942642)) (node (lf 4094042157) (lf 12617996332616565440534) (lf 3350935) (lf 4094042157)) (node (lf 101167352135846) (lf 1135028616763637916) (lf 3383707) (lf 101167352135846)))) (node (node (node (lf 1335443) (lf 833265998702641304) (lf 1612345848116297798) (lf 138548129792016)) (node (lf 14429659287) (lf 1026937276964864194) (lf 7584194609) (lf 1876142)) (node (lf 1026919682631073954) (lf 7583948817) (lf 139104597278908) (lf 131955757547606)) (node (lf 97318524526737) (lf 103972048137830297449857048) (lf 3424599) (lf 97318524526737))) (node (node (lf 900812294652502150) (lf 846779546229620890) (lf 136905372803303) (lf 136349643374616)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 133605831098546) (lf 136351656640566)) (node (lf 3288670247) (lf 133605361377491) (lf 3326211) (lf 16241279072)) (node (lf 133602945163411) (lf 121510733439179) (lf 3309929) (lf 133602945163411))) (node (node (lf 9731956871) (lf 8389107741) (lf 15906726059) (lf 1425443)) (node (lf 120409073868939) (lf 50033081278475) (lf 139104933028053) (lf 14362894422)) (node (lf 10994736873683535806474) (lf 16443416787) (lf 3162419) (lf 136354877866086)) (node (lf 16443187381) (lf 68725987057741) (lf 3342709) (lf 16443187381))) (node (node (lf 5570453523) (lf 680003) (lf 139104127639725) (lf 16107044899)) (node (lf 319523) (lf 14832738507) (lf 136905641107641) (lf 117661569302606)) (node (lf 12684992683) (lf 118761685926086) (lf 3547567) (lf 12684992683)) (node (lf 1515577) (lf 6376087639) (lf 3506559) (lf 1515577)))) (node (node (node (lf 2617368583) (lf 1531963) (lf 15638257891) (lf 100065759117336)) (node (lf 12282159251) (lf 56630687948871) (lf 1990771) (lf 16241770610)) (node (lf 10846928731713944436742) (lf 1728595) (lf 8658067577) (lf 14630559834)) (node (lf 1080961229026328744) (lf 119311441666201) (lf 3391835) (lf 1080961229026328744))) (node (node (lf 2885902347) (lf 846779546229620890) (lf 136905372803241) (lf 102265050841116)) (node (lf 10537361547) (lf 860233) (lf 66528306159669) (lf 12483035194)) (node (lf 7046897705) (lf 8929206034056162730178) (lf 3547567) (lf 15436914790)) (node (lf 8929061900174174208146) (lf 990912328639266970) (lf 3457387) (lf 8929061900174174208146))) (node (node (lf 13892722831) (lf 139100906021021) (lf 1941613) (lf 1597603)) (node (lf 14832345243) (lf 120410416455883) (lf 9298262528114529304756) (lf 1876163)) (node (lf 102816082649227) (lf 16443482325) (lf 3473719) (lf 136355146301546)) (node (lf 30239992635415) (lf 139103053766869) (lf 3449251) (lf 30239992635415))) (node (node (lf 12013756563) (lf 1728707) (lf 1974503) (lf 16643981347)) (node (lf 1368227) (lf 1695823) (lf 1121530463204868280) (lf 15369617486)) (node (lf 15906349229) (lf 118211594469526) (lf 3260741) (lf 15906349229)) (node (lf 8120639543) (lf 12987084341976450695256) (lf 10939924496) (lf 8120639543))))) (node (node (node (node (lf 1138823) (lf 101717107974297) (lf 860261) (lf 119856431841296)) (node (lf 47832446984211) (lf 1745091) (lf 1925295) (lf 1425475)) (node (lf 1384611) (lf 113813011087502) (lf 14020102025498824769596) (lf 136353267253326)) (node (lf 11745419407) (lf 53332287348761) (lf 3244363) (lf 11745419407))) (node (node (lf 13355835527) (lf 1414163272303001626) (lf 1908841) (lf 119856968712216)) (node (lf 14429905047) (lf 118211393167559) (lf 1666395641519685682) (lf 113261912113206)) (node (lf 127005875314855) (lf 50033618214931) (lf 8658034785) (lf 136354072559706)) (node (lf 63225610002451) (lf 51133398278219) (lf 3375457) (lf 63225610002451))) (node (node (lf 11476885643) (lf 4094124061) (lf 59930565173323) (lf 10469769244)) (node (lf 120409073885339) (lf 14564270217) (lf 112434528969722038816768052) (lf 131953878499386)) (node (lf 12416524425) (lf 6241820755) (lf 3227941) (lf 16242221170)) (node (lf 3825639445) (lf 53332555817045) (lf 3482023) (lf 3825639445))) (node (node (lf 13892968591) (lf 4094107697) (lf 68726792478765) (lf 14631067738)) (node (lf 1237135) (lf 8634004080183119200394) (lf 66527500640313) (lf 16107044931)) (node (lf 1417261) (lf 12617996333166656897094) (lf 3473723) (lf 136355683172466)) (node (lf 101717107957911) (lf 1135028616763703500) (lf 3391869) (lf 101717107957911)))) (node (node (node (lf 1204363) (lf 136901614297241) (lf 1908965) (lf 131951059927056)) (node (lf 118207768879251) (lf 1745101) (lf 1080992568866095278) (lf 14631157850)) (node (lf 1876137) (lf 7583948873) (lf 139104127525053) (lf 15369683030)) (node (lf 3288670225) (lf 66526963769417) (lf 3277139) (lf 3288670225))) (node (node (lf 7305658333200028598407) (lf 103916399648923) (lf 66527500754985) (lf 128653061865496)) (node (lf 12416393367) (lf 118211393151111) (lf 134156727894226) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 120410953392339) (lf 3162371) (lf 15435874400)) (node (lf 133603213615283) (lf 12765570287955625000986) (lf 3424615) (lf 133603213615283))) (node (node (lf 95118293049483) (lf 8389107765) (lf 1630361895557480490) (lf 131951865233436)) (node (lf 14698111115) (lf 58829174317131) (lf 136905641320629) (lf 13825065027)) (node (lf 1400875) (lf 7852499029) (lf 3162407) (lf 128658296356966)) (node (lf 12685058227) (lf 68725718605853) (lf 3539315) (lf 12685058227))) (node (node (lf 5570207763) (lf 175930450837552) (lf 110016824881924623227781164) (lf 15436374118)) (node (lf 1253521) (lf 893005) (lf 13872528070709319761976) (lf 16643981379)) (node (lf 3288702989) (lf 119311441748119) (lf 3375425) (lf 3288702989)) (node (lf 101167352135830) (lf 6510338139) (lf 3408255) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 1116994424628740248) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 100615582834823) (lf 1630279) (lf 7584161841) (lf 15436464230)) (node (lf 1368103) (lf 7584096333) (lf 139104060407996) (lf 136353804124246)) (node (lf 97318524493969) (lf 136903762043093) (lf 3490135) (lf 97318524493969))) (node (node (lf 1138699) (lf 103366643826858) (lf 136904835915977) (lf 138548666662936)) (node (lf 50031738707987) (lf 1646665) (lf 2007157) (lf 13087752250)) (node (lf 3825541159) (lf 120410953375891) (lf 3350935) (lf 16643981408)) (node (lf 133603213598867) (lf 121510733439131) (lf 3342697) (lf 133603213598867))) (node (node (lf 96216999387271) (lf 139100906021045) (lf 130307900334251) (lf 1425571)) (node (lf 8043618171440365453450) (lf 58829174300683) (lf 139104933028021) (lf 14630469699)) (node (lf 102816082665643) (lf 14832836821) (lf 3359031) (lf 138553901154406)) (node (lf 16443220149) (lf 53332555702301) (lf 3252619) (lf 16443220149))) (node (node (lf 10403111059) (lf 811075) (lf 139104396091597) (lf 16107462768)) (node (lf 352291) (lf 15906480331) (lf 136905574121688) (lf 119860592590926)) (node (lf 15906218155) (lf 118761685926038) (lf 3178821) (lf 15906218155)) (node (lf 3825655861) (lf 6376087631) (lf 3539327) (lf 3825655861)))) (node (node (node (lf 2617434119) (lf 33539064487979) (lf 128108608643271) (lf 102264782405656)) (node (lf 14429642899) (lf 47834057990151) (lf 64329148555315) (lf 16644423800)) (node (lf 10847144904496058220550) (lf 50033618231379) (lf 8658067569) (lf 15369715802)) (node (lf 1466419) (lf 136903762043033) (lf 3490139) (lf 1466419))) (node (node (lf 5033385995) (lf 102816283967642) (lf 136904835670185) (lf 13087506460)) (node (lf 12550643867) (lf 7047159881) (lf 68727329415253) (lf 12483076154)) (node (lf 12416524455) (lf 8043744303020015894674) (lf 3383707) (lf 15704342629)) (node (lf 1482805) (lf 120960977617050) (lf 3342701) (lf 1482805))) (node (node (lf 11745222795) (lf 139100905971869) (lf 68727060930667) (lf 13825064995)) (node (lf 14832607389) (lf 120410282221707) (lf 9298276040562678857908) (lf 15435874371)) (node (lf 129205167055019) (lf 16443416725) (lf 3522871) (lf 138554169589866)) (node (lf 1396146674501828646) (lf 139103053766861) (lf 3539321) (lf 1396146674501828646))) (node (node (lf 14161240211) (lf 1859779) (lf 1974479) (lf 16644333688)) (node (lf 1400995) (lf 5302214727) (lf 136904768684216) (lf 126457662455886)) (node (lf 11879702699) (lf 1777753) (lf 3293509) (lf 11879702699)) (node (lf 3825639449) (lf 63229100089443) (lf 11678122000) (lf 3825639449))))) (node (node (node (node (lf 1204359) (lf 136901614297269) (lf 893029) (lf 9664462864)) (node (lf 47832446984199) (lf 1679561) (lf 1892559) (lf 1597614)) (node (lf 1482915) (lf 6510207053) (lf 14020102025498287898684) (lf 138552290541646)) (node (lf 792729753094504590) (lf 66526426882073) (lf 3457359) (lf 792729753094504590))) (node (node (lf 11208417415) (lf 1414163272302936090) (lf 66528037642343) (lf 10201333784)) (node (lf 118209782145159) (lf 127008023060679) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 100617059360903) (lf 63228026183699) (lf 1056889) (lf 138553095848026)) (node (lf 92487031301390908245950482) (lf 51133398278171) (lf 3490145) (lf 92487031301390908245950482))) (node (node (lf 13624369291) (lf 8389107771) (lf 1630362445917470794) (lf 10469810204)) (node (lf 12550627475) (lf 15638012041) (lf 112434676543674628493180980) (lf 133053390143546)) (node (lf 15637881001) (lf 7852433491) (lf 3260709) (lf 16643981413)) (node (lf 7852204085) (lf 53332555817037) (lf 3391859) (lf 7852204085))) (node (node (lf 3288473615) (lf 1441222253529727024) (lf 59930564993069) (lf 786467)) (node (lf 10335993998) (lf 630859) (lf 13872528070710125199448) (lf 16107724912)) (node (lf 3288703019) (lf 12617996333166656897046) (lf 3506491) (lf 138554706460786)) (node (lf 100617327796375) (lf 995415378645057692) (lf 3416479) (lf 100617327796375)))) (node (node (node (lf 1335435) (lf 136901614280857) (lf 1941733) (lf 133050571571216)) (node (lf 10268893319) (lf 1876173) (lf 1974385) (lf 1425504)) (node (lf 1482925) (lf 7584096335) (lf 139104597410012) (lf 126458199326806)) (node (lf 7583703081) (lf 53332287234073) (lf 3342675) (lf 7583703081))) (node (node (lf 92918464454791) (lf 103916399583387) (lf 108807456308923179341512744) (lf 131951596797976)) (node (lf 14564139161) (lf 127008023044231) (lf 134156727894194) (lf 128655075131446)) (node (lf 8486322021408760414342) (lf 133605092925651) (lf 3187075) (lf 15704342624)) (node (lf 102816619585683) (lf 12765570287955624935450) (lf 3457383) (lf 102816619585683))) (node (node (lf 9731956875) (lf 4094009373) (lf 15906726115) (lf 136349911810076)) (node (lf 14698373275) (lf 58829979623499) (lf 139104664576213) (lf 13826023502)) (node (lf 58827831877675) (lf 14564368595) (lf 3211559) (lf 131956831289446)) (node (lf 16443154611) (lf 68725987057749) (lf 3277173) (lf 16443154611))) (node (node (lf 5570224147) (lf 581699) (lf 139104396091627) (lf 15704342563)) (node (lf 10537345169) (lf 630797) (lf 136905641238745) (lf 16644595832)) (node (lf 7315267629) (lf 119311441649815) (lf 3506497) (lf 7315267629)) (node (lf 101167352037526) (lf 6510338135) (lf 3441023) (lf 101167352037526)))) (node (node (node (lf 873787397950750854) (lf 1116994424628641944) (lf 1612345848116068390) (lf 10939990040)) (node (lf 118207768879239) (lf 56630151028807) (lf 13577380161132188991536) (lf 15704899690)) (node (lf 56628540153895) (lf 7584096329) (lf 1056863) (lf 138552827412566)) (node (lf 132503030833297) (lf 119311441764505) (lf 3178841) (lf 132503030833297))) (node (node (lf 1812062219) (lf 103366643826842) (lf 136904835915945) (lf 10940022812)) (node (lf 50031738707979) (lf 7047028807) (lf 68727597867123) (lf 113262180548666)) (node (lf 3825606697) (lf 133605092909203) (lf 3449251) (lf 16912449632)) (node (lf 6863008549520194945170) (lf 120410684874907) (lf 3391851) (lf 6863008549520194945170))) (node (node (lf 113809185431687) (lf 103916399599773) (lf 129207851638955) (lf 12215148598)) (node (lf 10478164998020038606868) (lf 99739700883462732043010058) (lf 9298276040563618513076) (lf 14631329882)) (node (lf 102815948431499) (lf 16443449557) (lf 3408183) (lf 131957099724906)) (node (lf 1499191) (lf 68725987057693) (lf 3375481) (lf 1499191))) (node (node (lf 12013723795) (lf 1630403) (lf 8855504637150434525356) (lf 16241279011)) (node (lf 417827) (lf 15906611405) (lf 136905574121656) (lf 13825212494)) (node (lf 12685025453) (lf 972895731106496662) (lf 3195205) (lf 12685025453)) (node (lf 3825655849) (lf 6376054863) (lf 85771570872336) (lf 3825655849)))) (node (node (node (lf 4765048839) (lf 33539064422427) (lf 15638257863) (lf 13087473688)) (node (lf 118209782145171) (lf 56630151012359) (lf 63228563054643) (lf 16912859260)) (node (lf 100617059377319) (lf 63227757764691) (lf 8658067553) (lf 126458467762266)) (node (lf 32439284441139) (lf 977398781112287384) (lf 3539291) (lf 32439284441139))) (node (node (lf 5033517067) (lf 1548349) (lf 9150666052579048063176) (lf 113260167282716)) (node (lf 14698127515) (lf 14564270279) (lf 68727329415221) (lf 15369453626)) (node (lf 15637749927) (lf 8929188018558074372242) (lf 3375389) (lf 15705350250)) (node (lf 3825639475) (lf 120960977551514) (lf 3285391) (lf 3825639475))) (node (node (lf 13892706443) (lf 139100905906333) (lf 62129722712141) (lf 13825761358)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 2039929) (lf 15436636262)) (node (lf 129205167022219) (lf 1761367) (lf 3359035) (lf 133057014022256)) (node (lf 1396146674501828630) (lf 139103053766813) (lf 3187075) (lf 1396146674501828630))) (node (node (lf 14161436819) (lf 11953940565911115726914) (lf 1974447) (lf 16912449571)) (node (lf 1466531) (lf 6375989323) (lf 2072701) (lf 128656685744206)) (node (lf 96218744414351) (lf 53332287348821) (lf 3342661) (lf 96218744414351)) (node (lf 8120639541) (lf 8634112179769926238370) (lf 102264245534736) (lf 8120639541))))) (node (node (node (node (lf 1335431) (lf 101717107875993) (lf 958565) (lf 9664503824)) (node (lf 10268893331) (lf 1745097) (lf 1892527) (lf 13825851470)) (node (lf 1417385) (lf 7583948877) (lf 139104664527069) (lf 119861129461846)) (node (lf 1450033) (lf 66526963769429) (lf 3490127) (lf 1450033))) (node (node (lf 13355901063) (lf 1414162721943142426) (lf 62129454243881) (lf 10201374744)) (node (lf 7896026202252887867526) (lf 118210990497927) (lf 134706483585203) (lf 119858981978166)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 1056881) (lf 827488)) (node (lf 102816619602099) (lf 51133398212635) (lf 3514795) (lf 102816619602099))) (node (node (lf 13624500363) (lf 68723570860085) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 14698111123) (lf 1663051) (lf 112434676557187076642734132) (lf 136351925076026)) (node (lf 15637749897) (lf 7852466261) (lf 3309861) (lf 16644874360)) (node (lf 7852236853) (lf 68725987057755) (lf 3424627) (lf 7852236853))) (node (node (lf 3288473613) (lf 175930450870328) (lf 68727060930637) (lf 1335392)) (node (lf 1286297) (lf 6241755211) (lf 13872528070710125199416) (lf 16241279043)) (node (lf 4094009387) (lf 12617996333166656798742) (lf 3522875) (lf 138555109113976)) (node (lf 828762948696850582) (lf 1135028616763703452) (lf 3359103) (lf 828762948696850582)))) (node (node (node (lf 1597579) (lf 136901614182553) (lf 2007269) (lf 136349106503696)) (node (lf 12282175639) (lf 1876181) (lf 7584194665) (lf 1425509)) (node (lf 1876149) (lf 6510206993) (lf 139104597409980) (lf 128657222615126)) (node (lf 7583703057) (lf 66526963769369) (lf 3359063) (lf 7583703057))) (node (node (lf 110510650499207) (lf 102816351084699) (lf 108807751488355205353373736) (lf 133051108442136)) (node (lf 1269787) (lf 7896134315035445444742) (lf 134156727763122) (lf 131953610063926)) (node (lf 1384489) (lf 133605361361107) (lf 3293443) (lf 16107044960)) (node (lf 133603213631667) (lf 12765570287405265141786) (lf 3211625) (lf 133603213631667))) (node (node (lf 113809185431691) (lf 8389107757) (lf 15906726091) (lf 138548935098396)) (node (lf 120409073868947) (lf 58829979639883) (lf 139104664576181) (lf 14362001475)) (node (lf 58827831861259) (lf 14832804051) (lf 3244331) (lf 133056342933606)) (node (lf 12685090997) (lf 53332555767837) (lf 3309941) (lf 12685090997))) (node (node (lf 3422773267) (lf 614467) (lf 139104127639757) (lf 15704809578)) (node (lf 10470228112) (lf 7315628109) (lf 136905641238713) (lf 16912449603)) (node (lf 7315365933) (lf 118211661586583) (lf 3522881) (lf 7315365933)) (node (lf 100617260679318) (lf 6510338127) (lf 3473791) (lf 100617260679318)))) (node (node (node (lf 1543626759) (lf 1116994424494424216) (lf 1612345298024710182) (lf 11678187544)) (node (lf 118209782161559) (lf 56630687899719) (lf 132506990739632) (lf 16107552880)) (node (lf 56628540137479) (lf 7584096273) (lf 25636634718) (lf 14630518874)) (node (lf 132503030800529) (lf 136903762043081) (lf 3359067) (lf 132503030800529))) (node (node (lf 2885804043) (lf 103366643761306) (lf 136905372803273) (lf 11678220316)) (node (lf 10537361555) (lf 729161) (lf 66528306159701) (lf 119859250413626)) (node (lf 7046832169) (lf 133605361344659) (lf 3482023) (lf 15435874405)) (node (lf 8929043885775664726162) (lf 120960977617098) (lf 3441003) (lf 8929043885775664726162))) (node (node (lf 11745239183) (lf 139100906021037) (lf 1062978719843958954) (lf 12482723875)) (node (lf 10478164998020038606860) (lf 99740291179273090748661770) (lf 9150688575524852891828) (lf 1597536)) (node (lf 129205167038635) (lf 14564368533) (lf 3424567) (lf 133056611369066)) (node (lf 31339772796967) (lf 105181121517887267174711324) (lf 3424633) (lf 31339772796967))) (node (node (lf 14161207443) (lf 1663171) (lf 1974507) (lf 16241680498)) (node (lf 811043) (lf 14832738445) (lf 136905573990584) (lf 13825253454)) (node (lf 15906250925) (lf 118761685827734) (lf 3227973) (lf 15906250925)) (node (lf 3825655833) (lf 6510321753) (lf 9663963152) (lf 3825655833)))) (node (node (node (lf 10134610055) (lf 32439015923739) (lf 15504007367) (lf 113259898847256)) (node (lf 12282159239) (lf 56630687883271) (lf 1666395641519816786) (lf 102266795671606)) (node (lf 96218610196615) (lf 63228026200147) (lf 1056893) (lf 128657491050586)) (node (lf 63225610018867) (lf 1117012018828214424) (lf 3244381) (lf 63225610018867))) (node (node (lf 11476787339) (lf 4094124085) (lf 8855486620552901755048) (lf 117658213859356)) (node (lf 102814874558611) (lf 15638012103) (lf 68727597867093) (lf 126456320278586)) (node (lf 12416589993) (lf 8929206032956583854226) (lf 3391773) (lf 16107044965)) (node (lf 7852171315) (lf 120410617757850) (lf 3375473) (lf 7852171315))) (node (node (lf 11745222791) (lf 851282596235411612) (lf 62129722712109) (lf 14362632278)) (node (lf 1269911) (lf 120410416439435) (lf 66528306077785) (lf 15704342595)) (node (lf 8633859947400709554314) (lf 48934106587207) (lf 3391803) (lf 136355548954736)) (node (lf 1396146674501730326) (lf 139103053717661) (lf 3219847) (lf 1396146674501730326))) (node (node (lf 1237015) (lf 1646787) (lf 1925351) (lf 12215238710)) (node (lf 1859747) (lf 12322848423038629232654) (lf 14020102025498824900700) (lf 131955220676686)) (node (lf 11745452199) (lf 53332287348809) (lf 3211591) (lf 11745452199)) (node (lf 8120639529) (lf 8929278099347788546210) (lf 13087408144) (lf 8120639529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea3b4c33106e1 0xc34381476b831e 0x1dbe3af87330edb 0x1dc613682730821) (w 0x1dce07880f70825 0x1cca3bac18f0c1d 0x18a23bbc72b084a 0x17a42b54779871e)) (q (w 0x1cbc1c7862c8ef7 0x14e42b7477d8ebe 0x1d443bc872a8adf 0x175e2ec85d68ef3) (w 0x13923bfc3990521 0x179c28b4781884a 0x17a42f3453b8a76 0x1e1628b85a30f07))) (q (q (w 0x18222aec5e90ab9 0x151a3c3c74d062e 0x1e26080857b0b42 0x14dc2d6478b84fa) (w 0x7aa3c7c4170f1b 0x1e0c2ea47918276 0x1e043c9c5170f07 0xb7616e83b68f2b)) (q (w 0x192a3cbc1f103d5 0x145a3ccc7210792 0x90c325479b8be2 0x1e7e04a83768f3b) (w 0x1e8607e81b30029 0x6942a085dd0aa1 0x28c07241a58202 0x1e8e12282648aa3)))) (q (q (q (w 0x6d23d2c1d109b5 0x5cc28747a78392 0x15742b547a982e2 0x1b4432f80148abb) (w 0x16962d385a48cbf 0x170c2c247ab8ada 0x161e2d385868b0b 0x165a29ac5350aad)) (q (w 0x165e2d185578bd2 0x1ae22afc5e50abd 0x147c39a47ad8a52 0x1ec629487168f5f) (w 0x198e36a86630029 0x5236ac5570bc1 0x145a333c6670dae 0xb641de45ed8bda))) (q (q (w 0xe543bf47b387b6 0xfbc1fa8708872b 0x1a241f6868c87eb 0x31c06580148eff) (w 0x9dc13c83b68f6b 0x154e2f485528f6f 0x1eee0ef87b98ad6 0x163a2c8c5d90b21)) (q (w 0x195400a458f8bd2 0x170c2f746558d42 0x1ef61ed82908d43 0x1aa435283810d61) (w 0x1efe2f285e28d4b 0x1aa43e0c1f90e65 0x1f1603180e48f87 0x143a3e3c57304f9))))) (q (q (q (q (w 0x15223e4c40d081e 0x1e22299c1010a66 0x13da2a4c27d0386 0x103c25647898992) (w 0x1f3601f823a8f97 0x7ba3e7c0cd01c9 0x198a3e8c0f901fa 0x1f4e06680c9018a)) (q (w 0x3243eac05b01c9 0x9d413c83788faf 0x1f6e26484ac8fb3 0x1cca2ccc5e50b31) (w 0xeda3eec5290a4a 0x90c32747df85be 0x1dec2f347e1848a 0x1a723bdc51704d2))) (q (q (w 0x10523f1c63704a2 0x1a1400a47e5884a 0x1f4400a47e78ca6 0x197400a47d18fb2) (w 0xfec396465d8d9a 0x102420784aa8fd3 0x4ae07c812a8fd7 0x13d22f8c5a70be1)) (q (w 0x7aa3f6c40b081e 0x1fc604487ef835a 0x1a6a2e0c5370b81 0x1c5a3f9c6890702) (w 0x1fd632187350796 0x84e10a81090425 0x13aa10ac5d90b8d 0x26c00a45c78baa)))) (q (q (q (w 0x73c11a47f78142 0x157411147f98392 0x1c5a3fdc2670abb 0x14aa3fec6f507e6) (w 0x17942e247ff8bba 0x14b429580008b8b 0x14b606386668a57 0x20060fb81f90c61)) (q (w 0x200e39883ef0e01 0x201635483ef0d45 0x201e39983ef0e05 0x202638283ef0e69) (w 0x1bca405c0cd0775 0x1ff63fe83eb07de 0x159a406c1a1044d 0x12d428145398a72))) (q (q (w 0x14de29b85588acf 0x15660d0823b0d71 0xfb4378480f8336 0xc5c37f48118dea) (w 0x171e21285c69027 0x143240ac42509d5 0x90c3fd48178966 0x8f428847fb8a2a)) (q (w 0x7e437648198966 0xf661ec87bc9037 0xfbc36647bd876e 0xfd4408481d8dae) (w 0x99c3dc81dc87eb 0x127c22c88168f73 0x205e1d982369023 0x16e240fc2a307b1)))))) (q (q (q (q (q (w 0x14dc2d645b98b86 0x14340e984d68a6f 0x17942da45c38a26 0x199c1f7865c8b6b) (w 0x208e1a8833c9043 0x144a412c5390441 0x9e41df482786b2 0xfbc37d482984ee)) (q (w 0x7e4403482b8e56 0x16262ee8588905b 0x17742c0482f8ae6 0xb5613e82d50ae6) (w 0x18603080630fcd 0x14122c0c5151029 0x94072481588b6 0x20ce19883be9063))) (q (q (w 0x4aa2d5c5d90b55 0xa41bc45d98f22 0xd4c1484791804a 0x20de0148376906b) (w 0xa4241cc0c701c9 0xde2161c3550586 0x66c0f7483b8556 0x20fe0838216907b)) (q (w 0x1362420c2f10775 0x210e27984fb03a2 0x1112422c36f0605 0x14dc0ef48119022) (w 0x72410841df882a 0x13dc0a2843e8a6f 0x16e4224484789e6 0x212e02c83029093)))) (q (q (q (w 0x7ba426c13b0255 0x185400a484f8bb2 0x1ffc2b946158c3a 0xff22b9c27d0002) (w 0x136a30ec4870906 0x523ffc50903a6 0x6bc0f741038206 0x214e0d7823a90a3)) (q (w 0x98242ac3550a19 0xff242bc50903a6 0xfbc39643fd8812 0xfbc34648598dfa) (w 0xaf4157485b8d0e 0xf9c14583e8855f 0xfa61ca879e87cf 0x13ca2aec55d04d1))) (q (q (w 0x13da3cfc43b072e 0x1a720a2c4f3028a 0x21041df485d8a22 0x217e0d784b09083) (w 0x13a2430c5290e5d 0x12d4274c5170f06 0x218e3c283f88f07 0xea4432c5990bd5)) (q (w 0x14741e388678a2e 0xb442b9486987d6 0x11417142c98592 0x99a168c3bb076e) (w 0x135a435c51f04a2 0x1292436c1cd094e 0x8ea437c44b043e 0x115606683bf08aa))))) (q (q (q (q (w 0x15ca438c45b0889 0x8ca18dc3230636 0x1e2a191c1cd03a6 0xeb20cfc31d033e) (w 0x8042754873878e 0x21de18b85fa90eb 0x404213818d0929 0x9f42bd85a10a8e)) (q (w 0x14141a381c7049e 0x109e2df85e109fe 0x1a3243cc1af0959 0x66c257487b861a) (w 0xc3434b487d8966 0x15f4184827c90ff 0x220e1c783f89103 0x17c628b85f10b25))) (q (q (w 0x218a442c5eb0a2d 0x96431b488787aa 0x22261e383c90d3a 0x221242ec3c710ba) (w 0x13fc445c5e30bca 0x223e1e38862911b 0x17aa42ec3c110b9 0x9f22f1c5e30bca)) (q (w 0x1a842d6457d8afa 0x1a5c21284110a2e 0x164e2d385928b5b 0x178e28b85e30a09) (w 0x17ca2f5c15d0f41 0xc3434346a18a72 0x156e2b8855a9123 0x15c628b81dd0be6)))) (q (q (q (w 0x1ed634286530f69 0x9e1b8802706e5 0xdc2448c4811121 0xdec449c0270562) (w 0x22464488696912b 0x179c2f485d510e9 0x12cc42345e78a2e 0x21d621284108bd3)) (q (w 0x13ca2bbc57704f9 0x132428648978862 0x1a1432987f69133 0x1fde448868c8ca7) (w 0x1a5a09ec13d087d 0x1042448c68710f6 0x25c1cf489b891e 0x9f244ec37106f2))) (q (q (w 0x73426d457b8af6 0x145a44fc4ab0962 0x11dc3fb45ef8bde 0xdcc04586168fef) (w 0x9f2045c37b071e 0x169c2cd482f905e 0x169e06883be8b37 0x1a5a350c6a10a2d)) (q (w 0x11dc34b48a18f2a 0x16b434948a3861a 0x228645086928b5b 0x1a72350c6a10445) (w 0x22961e083c70a1a 0x219628b88650755 0x89434048a78162 0x22ae2f883629153))))))) (q (q (q (q (q (q (w 0x6e21fec0ff07f9 0x9e419d41b981fa 0x135e20784d68677 0xffa26cc40f09b1) (w 0x3f40db43ff81fe 0xcfe13c833e836f 0x57a0b0c0fb02c1 0x9e419c415f81f6)) (q (w 0xcf613c833c8673 0xac2096c0f90259 0x103c26a42b184ea 0x6d607e81b489ab) (w 0x136a3d2c40f0f49 0x103423a44db881e 0xb8e13b82e288eb 0x10fa21ec40b0879))) (q (q (w 0x3f43d3443f8816 0x17602e80608f4f 0x208a030c40f0585 0x3fc30e42c384f2) (w 0xabe13a82ae8c3b 0x1ffa411c40f10d9 0x149c43047ff86b2 0x546079815090c3)) (q (w 0x10b23c0c5210f01 0x101c262442d8806 0xb5e13782d6898b 0x131a217c403085d) (w 0x101c26144c7880e 0x46607881188987 0xca2235c40508d5 0x9c4193432984e2)))) (q (q (q (w 0x46e078811a864f 0x21ca150c26d0541 0x3d40d2486d87d6 0xb2613782c8834b) (w 0xc6a439c3eb111d 0x9c40cf431b84e2 0x109e28f8426833f 0x2297c52f0001)) (q (w 0x150408040018a62 0x15062a181008a63 0x4022a1c5450201 0x15d413e41018a8e) (w 0x9f62bc827c8a8b 0x14fa28bc5f30a2d 0x17742a5453f8bca 0x15162ef85448a8f))) (q (q (w 0x15da2a0c5d30a81 0x16f42a1454b8ba6 0x9f62de827c8a87 0x15ea297c5a10a5d) (w 0x15a400045758b42 0x3e607c80148003 0x52082c1050029 0x3ec00a40ff81fe)) (q (w 0x3f607e801481f7 0x522b4c66b0029 0x19cc00a45778cee 0x15ee31a80148af3) (w 0x522d0c67b0029 0x17e400a45bd8cde 0x1e0038110802b 0x442006c00d0221))))) (q (q (q (q (w 0x196408840118022 0x174e13d83fc8223 0x18721ffc40907fd 0xd4441145dd8812) (w 0x179620787fe8bbf 0x44207fc27b01fd 0x1b742b441118db2 0x15de37485768ad3)) (q (w 0x15ea2bcc6e50af1 0x1bb42d0457b8c76 0x16f637085bc8b43 0x1e8a00ac5ff0029) (w 0x147443945f38a3e 0x3d607a819e8bf3 0x139a0cfc1e30f4d 0x175424a850104c6))) (q (q (w 0x221429d85c10f7e 0x1c07e42638bde 0x90c13345ff801a 0x18d62cc88848c3b) (w 0x12b231dc2cf10cd 0x1e2a32cc33b00fa 0x61c134466b856e 0x19be2728423092e)) (q (w 0x19ce214842b0f15 0x8ec11a817102bd 0x15aa33bc00b00f6 0x44c0f6467b8a76) (w 0x12b41a884b08db3 0x1b8624286868dbb 0x1a5c43885b90bdd 0x5e423a46e98d2a)))) (q (q (q (w 0x2ec11a47a38a22 0x208e12785328fff 0x2c428286d50759 0xcea1e5c2490796) (w 0x19ec13546d580ee 0x1636000858c90cf 0x3400880070fcd 0x223e18c84ae90e7)) (q (w 0x7fc0d248ad8336 0x22c60a6878a915f 0x1a5434b845b0bc5 0x6c404c81ea8bc7) (w 0x1e5e0cd87969167 0x18da45ac45b0d2d 0xc641dd48b7817a 0x22ee19a83789173))) (q (q (w 0x140a156c2ad06f1 0x11dc34a48bd8f7e 0x19ee33d8266917f 0x16c245ec8bd1109) (w 0x1143f345b18aea 0x9c1db83bb00e6 0x90c33d404586e6 0x11a4233878a9183)) (q (w 0x23163d1850c9187 0x231e0f884b309ed 0xde2464c1d309ad 0x232428948cb8046) (w 0x1a4443948c98a1a 0xf04444851290e7 0x139409c842c9113 0xfec222442d89d2)))))) (q (q (q (q (q (w 0x11642368695059e 0x233e0488372919b 0x23461ef83e10521 0x18ec469c319119d) (w 0x21561a9885491ab 0x13fa437c86f075d 0xc641b848d788b6 0xdc403b833e91b3)) (q (w 0x3ac2fd48db86ee 0x1a6c1c78617061e 0x237e1fb88dd90c6 0x2334470c4790d25) (w 0xd4444948cd8d3a 0x170c286828710aa 0x1a4434288cd08f2 0x215634e849905f2))) (q (q (w 0xc841b1829911c1 0x164c2da88550d12 0xf1c1e0879b110a 0x237c186869711ba) (w 0x2336048837690ab 0xe3c30b88d5117d 0x1a6c3f9887f06f6 0x23560c3826a917f)) (q (w 0xbfa45fc8bf10c5 0x5e14d8367002e 0x131214dc3f7117d 0x12aa46ec4eb038a) (w 0x11e443f48df865a 0x237e26688de91c7 0x99a46ec8dd09c9 0x15bc27484c5038e)))) (q (q (q (w 0x3b430b48e58a2e 0xc3c2fd88e50402 0xa44159827d0b9a 0x11b423983fd11be) (w 0x1a0c34786910d0a 0x18dc1e183c50d32 0xace1e3869d0792 0x229411e84b30cdd)) (q (w 0x15bc2eb82b30a26 0x21fc47185170bda 0xf1c34e83c10d36 0xace14d8855117e) (w 0x19be18688e10d2d 0x116423684490d29 0x222411e88a890ab 0xc6c01b88550a26))) (q (q (w 0xe9400b82ff0612 0x16d42c383630746 0x22143cd85390b22 0x19bc14c85170bda) (w 0xacc344830d0d2e 0xf141e086510d1e 0xa6c45f83c70d3a 0xa6e26784ac806f)) (q (w 0x1a14236847305a1 0xc2413e42b385f2 0x40213ec6830d1e 0x10a40e08575049e) (w 0x1e0c27285010272 0x9f42c58329096a 0x1164159869d07a2 0x1a2c32886830d1e))))) (q (q (q (q (w 0x22143df85d70782 0xd9c03683430632 0xa642f6859106c6 0xa2c23b82d08567) (w 0x105a18dc6851192 0xfec0fc80170232 0x11dc1db8695058e 0x1fcc1b183190d36)) (q (w 0x15142a686890532 0x1e0c27281390852 0x126418d869d096a 0xba413e858b0652) (w 0xc641a1806d0566 0x175c2c3836306ce 0x17b43cd85910b56 0xbe4341868f0532))) (q (q (w 0xf0401b868b0d36 0x40200bc7f30d12 0x9ac0dd824d03fe 0x61c0cb887304d2) (w 0xca208cc6510d1e 0x6ee1b1836700da 0x9362f685d70859 0xc6c28683511191)) (q (w 0x15142d7824c84fb 0x5e00b88e0849b 0x462159c82f0375 0x2f41dd4119832a) (w 0x152c2cf83d68637 0xd0e18c84aa8653 0xc9a00bc01710fd 0xc9e250849f00e2)))) (q (q (q (w 0x93c280816d04d1 0x194434781fd0202 0x139421584290aea 0x1a0c3478783096a) (w 0x17b42eb85170ade 0xf341e888850f7e 0xf04198831a849f 0x93218dc3d50c6e)) (q (w 0x1a3c184830d049e 0x12d41e683d10d06 0x1a2c34d831b0d32 0xaa126c017006e) (w 0x28402882a7005e 0x17ec20b81130f6a 0xb1c1de830f05f6 0x11e434983fb088a))) (q (q (w 0x1a54168832b0522 0x9f422c846d08e6 0xf0417c86910d0a 0x16d42f685ab002e) (w 0x1a2c126869d110a 0xae43f8499006e 0xb442398119092d 0x173c46e842308ee)) (q (w 0x1a3c34283290aea 0x1a7434583c10d06 0xbc1e788b6805f 0xc1418786970bf6) (w 0x1a6c17c8309061a 0x1a6419883c10776 0x175c126802b0d16 0x5c28b85ed0ade)))))))) (q (q (q (q (q (q (q (w 0x2941564017806e 0xbbc17384448057 0x5e1fb8016805f 0x218a022c3310089) (w 0xa941b84017802e 0x99c3d583f88233 0xc9c038858c849b 0x137c08b849f0942)) (q (w 0x19fc20884170066 0x9c04b82930fce 0x1a0c045837306e2 0xe1c1c0837b0ca2) (w 0x1112038c38f0c2e 0x15f429882cb08ca 0x45401980010a56 0x25433f87e70346))) (q (q (w 0xa4c14e8377012e 0x137c25c84110826 0xc64199849f094a 0x1944341868f00e2) (w 0x1a2c1c3838b06f6 0x1a4c1fd838f0c2e 0x16ac10a85b508f2 0x11dc34a85ed110a)) (q (w 0x1a6c00b87f30d32 0xcc44674033806e 0x1a2c3f9837b0066 0x5c1c78617006e) (w 0x12d446b40178d36 0x5e00b887e8067 0x8dc01bc1cb036d 0x66c0ee40718476)))) (q (q (q (w 0x25606082368117 0x15ac13541a382ba 0x9f603c81ea849f 0xab60c681ff0be5) (w 0xd8a165c2450ef5 0xc641b142e78532 0xbee03e867685df 0x230c0ff818d04c9)) (q (w 0x141428184c1097e 0x5e00b868c84cb 0x7a2193c2e30779 0x95c4394329835e) (w 0x13a440c82668657 0xf5e451868c874b 0x5462a0854f02a1 0x140a214c2a706ed))) (q (q (w 0x1a743f1886b118e 0x145c2b788850f7e 0x218c1bd80e90c6e 0x11960748636885b) (w 0x10b418785fb07aa 0xc3c2fd869d002e 0x1432236c68d085b 0xc6425982d108e6)) (q (w 0x2042267c4a50942 0xeec1de8319058e 0x7ac0f8861c8a97 0x1a040d0867f013e) (w 0x18dc2a580cd0f6a 0x15bc267819b01d2 0x221428b82150b6a 0x11e434983fb0bda))))) (q (q (q (q (w 0xc3418786970bf6 0x133e34a82f90d0a 0x7bc0f681c90371 0x1a2c26786988a97) (w 0x133e1eb868d08da 0x125a2a6c37b09ed 0x13ec28381f111aa 0x7c4135450789e6)) (q (w 0x1a5c21b85068a9f 0xf04431830d06f6 0xf6428b856f002e 0x1a4434284cf085a) (w 0xa42216c68b0d1a 0x21ca1c9c3970726 0x91413344cf839e 0x162e12282688a0f))) (q (q (w 0x1636269820509e9 0x127a2cfc47310fd 0xfec2d7c5ed042a 0x19de0d681ee8cdf) (w 0x17ea3d5c1d309b1 0x82427d47e381d2 0x19fa40cc4351023 0x82410786170102)) (q (w 0xe42308572841f 0x112c222829d052a 0x10c434983fb0822 0x16ac2da886d10fe) (w 0x221418f83250b36 0x1a3c31d879b0bda 0x1a6400b86510d06 0x10b41e38695059e)))) (q (q (q (w 0x10c443f431f8846 0x1a5c23c889288c3 0xa1c25984ff08b6 0x1784344884309e6) (w 0x18ec29d83190642 0x5c17c86910d0a 0x10b41e386950d32 0xf5c346869d063e)) (q (w 0x96c12e887285f3 0x1a34230801684b7 0x53c192800084bb 0x22242be868110de) (w 0x1a0c34783c50786 0x111422c844b0ca2 0x446c863a8003 0xa6414e82950d12))) (q (q (w 0x1a4c1fd84110526 0x16ac10a85b504ba 0x1e6c2f688850b36 0xf5c34a82cf0d32) (w 0x108c17c868d085a 0x128410d826684bb 0x13cc27d84b303e2 0x112c22c88890d02)) (q (w 0x238c34983fb088a 0x22142b582150b6a 0xb3c34c853b0bda 0x1a3421683d70d2a) (w 0xbe612e801705f2 0x1a0218fc8e30d19 0x12840cd821f0476 0x2bc0a584f30966)))))) (q (q (q (q (q (w 0x8542da83ad0896 0x1e6c2f688850b36 0xbe418f869307f6 0xb3c34c801704ba) (w 0x87e21683d70d2a 0x1a3410f837b0bf1 0xc84173425d885a 0xdec2fc868c85cf)) (q (w 0x168c1fc868c85f3 0x15ce1bd83258a76 0xa54000421f843e 0xa761fd82cf053a) (w 0x105c18480190001 0x1a7410f829d05fe 0x1a5416783fb04ba 0x16ac10a85b507ae))) (q (q (w 0x17b444285870b36 0x1a3418f86930f36 0xb9a00cc699085a 0x167c452421f8be2) (w 0xbd417983b684bb 0xb9e1ed8898853b 0xbce198829d0725 0x218a1edc1af0469)) (q (w 0x1a2c1bd868d0636 0x12aa18dc01905f2 0x1a4c1fe829905de 0x132c0d584ae85df) (w 0xc941e682b2885b 0x238414c8309060a 0x1e6c2c9830d0d2e 0x1a7417c831b0d12)))) (q (q (q (w 0x6424c86830d1e 0x18ea159c37b0d1a 0xff4255831904ba 0x1a443428393063e) (w 0xacc00b84c90d1a 0x9761eb86950032 0x974344831f05dd 0xdec342879b0b26)) (q (w 0x6415980170992 0xbcc173425d87ae 0x22b41b242e78726 0x15ac2a9858f03ba) (w 0x83c104867f04ce 0x13d40f881cf10e6 0x144411e817908c2 0x1a342b983c11132))) (q (q (w 0xb9c34484c906f6 0x64159825d0d16 0x83e3428691002e 0xa6425583191155) (w 0x1a24107869307fa 0xf5c12e868b05ce 0x1a141bd82b30992 0x83e00b80190d22)) (q (w 0xf9212ec24b04cd 0x132444c850f04b2 0xbbe0e7832a8567 0x1a541fe83430c75) (w 0x21ec34b84310d0a 0x6410784c909e6 0x2262179c01708da 0xcbc1ec829108e6))))) (q (q (q (q (w 0xbe4179868a85f3 0x10dc23b83fd0956 0x1a1443d86970862 0x11b426484f30d22) (w 0xbce00b8019041e 0x22642888179099d 0x51427b82f30782 0x64107846d0992)) (q (w 0x19642554017802e 0x83e05884648033 0xb52179c37b10c5 0x13fc22384bb007a) (w 0x5c2408686807b 0x12f4098878a85ab 0xc5417281670976 0x104c22384ff092a))) (q (q (w 0x178c1fd845b0dd2 0x11ec34a86930d2e 0x16ac2da8481090a 0x17b444285bf0bc2) (w 0x1944341868f0a76 0x108c34c80170d0e 0x22d434a41678d3a 0x178427f848108f6)) (q (w 0x1a7400b86870a76 0x59e0b384f30966 0xbe614384d1108d 0x7c418dc49304d5) (w 0xa4c208842309f6 0x1a5c1fd82f911b6 0x121423d86950d26 0x17b42b585ab0902)))) (q (q (q (w 0x5c34386910a76 0x59e0b386990742 0x13e02a804f0fcd 0x1562b981670d19) (w 0x14ac211829f0821 0x1294259806f09e6 0x131a0b3c3fb093e 0x6fe24f84a5037e)) (q (w 0x1a4c16681670f8d 0xec24084850d2a 0x16ac10a83a90756 0x17b41bf837d0b36) (w 0x1a0c34788630f36 0xc8400b86870ca2 0x1a3402a86890d32 0x5c370403b8ae6))) (q (q (w 0x1ba422d803c80ab 0x178400b86830d1e 0x1a5444285b50a76 0xb7c329403d8d2e) (w 0xddc199804f0606 0x1a1c208829306e2 0x17b42d58689002e 0xdc440f83b682cf)) (q (w 0x12cc163849f0632 0x108c24784f3088a 0x17ec01e869d02ce 0x1a5c1898315062e) (w 0x221410a85b508f6 0x120434a83fb0bda 0x1a1c34886850d12 0x59e34c868b002e))))))) (q (q (q (q (q (q (w 0x124414fc23d04d1 0xb3622c856b0a1e 0x1ba418a82e50079 0x1a5c34a869307f6) (w 0xc0c02c8876807b 0x16614980170d0e 0x3d2166c53b0599 0x66c0f4867f022a)) (q (w 0x12cc277849f0942 0x111422e845f059a 0xa5c0898059058e 0x1a3c21184110826) (w 0x17b410a85ab07f6 0x3d634c88850b6a 0x7c429d856b0635 0x17b42d580590822))) (q (q (w 0x226c1af886280b3 0x127c02c82c7088a 0x3d427984fb0966 0x11ec34b803d0d3a) (w 0x17b410a85ab07f6 0x120434a88850b6a 0x5c343869302ce 0x1a3401d80550d32)) (q (w 0x1fcc431403b8ae6 0x16b414988cc807b 0xdec34c869307f6 0x218c23d838f0c2e) (w 0x16634d80170d0e 0x117c24a8165088d 0x104c2ba81330202 0xc4c25b84b909d6)))) (q (q (q (w 0x1a5c4508425062a 0xfec32886830d1e 0x16ac29d85d50b7e 0x1a4c44285b50bda) (w 0x1a5402c803c81eb 0x1662a2857e807b 0x1a3416a80550079 0xa1c1f2403b8076)) (q (w 0x6240c68532807b 0x10ac08a841282cf 0x6960de81a4852f 0xb362ba85cf0985) (w 0xb641d887a31131 0xd1c16642f98992 0x141427f8313038e 0x2741b9431f862a))) (q (q (w 0x178418f432b866a 0x1fdc34a845b0a76 0x1a34341868f0d3a 0xc9434b803b0932) (w 0xbe41d4868a863f 0x17ec0278303058e 0x1a1c3cd859b062e 0x1f418c8697002e)) (q (w 0xff415f84ab095a 0x13cc16a8055108e 0x1a1434d831f0992 0xdec01d868d0d22) (w 0xc4c21342f9864a 0x1fdc34a845b0a76 0x1944341868f0d3a 0xc9402a86930716))))) (q (q (q (q (w 0xc7e17c86970d1a 0xb1c181836f01c9 0xeac1d4804f015e 0x17ec4678319066a) (w 0x1e6c2cd8697062e 0x13743f9838f0c2e 0x13e00b868706f6 0x1a143b4881f0089)) (q (w 0x13c345432f8d22 0x13743f9831f065e 0x1a1c192837b05f2 0xee01d868d002e) (w 0xea027c33506e5 0xee00b868708f6 0x13ca17cc79309d5 0x15d42e7431f8866))) (q (q (w 0xcbe18b8696864b 0x1f8a0a7c14f0895 0xec1ea8637065e 0x1a1c23d868d0d3a) (w 0xd3419f432f802e 0x104c00e841086bf 0xe8c2228001091e 0x13f41fd80f5037e)) (q (w 0x16d43cd859b0d26 0x17b42d588850b8a 0x1a5c18a85750b9e 0xf141e186830d1e) (w 0x1a52000c03b0d1a 0x11ec197800105aa 0x1a1c345869900aa 0xfdc3464001802e)))) (q (q (q (w 0x41d0c03b06ff 0xebc107876a8003 0x1e6c2b5859b04d2 0x164c2e4420f8a76) (w 0x124414f851284d3 0xedc163844508b2 0xa7e1fd83c10632 0x127c1a58325037d)) (q (w 0xbc07a8315053e 0x22142b585b50b8a 0x1a5434b83fb0a76 0x1a0c347848108f6) (w 0xcbc27e803b0d1a 0x1a4c00b86870002 0xec1bf869900aa 0x1324450869a8003))) (q (q (w 0x7f429940f58966 0x157c1d38222837f 0xc640cd8885041e 0x12ac256823d0d02) (w 0x41e0851110ba 0xff4346803b065e 0x3d2107c6970d0a 0xa7e000832f0742)) (q (w 0x83a1bfc28b08e9 0x1204242847b053e 0x83e34580170d0e 0x175c2b5831b09d5) (w 0xde214fc5ed0a76 0x1e415187e70142 0xff446f84b1073e 0xb7416c8395090a)))))) (q (q (q (q (q (w 0xb9c1db87df0776 0x1a4434280450662 0xcbc000803b0782 0x11600b8687041e) (w 0x834177817904bd 0x13dc30b851104b6 0xe0c2648899028a 0x96e344837b0fe6)) (q (w 0x2bc11586a10d01 0x5e40cd84750f66 0x143428884ad047a 0x11ec07a80170d0e) (w 0x15412d82d507fa 0xcbc000820f008a 0x1a3400b86870d0a 0xd92000c03b0782))) (q (q (w 0xe5446640178642 0x1163d082348077 0x179a02ac53b0b8d 0x14a434640f5884a) (w 0x14e411240018002 0x96e1aa84d8841f 0x6e2151c1d309e9 0xb560f481ed0132)) (q (w 0xb6626084bf1185 0xeaa16ec3130af9 0x1dc07c42ef8162 0x284072431b804a) (w 0xe8622a84b0865f 0x1a8a1d1c159046d 0x234c1d543a7861a 0xbb41a4854887af)))) (q (q (q (w 0x35c06a813502d6 0x1abc18686a882d7 0xde418083be85db 0x80435843018666) (w 0xfde04886188693 0xfda1fec15b0475 0xfde35886a5071e 0x9321d3c3a70d5d)) (q (w 0x972126c38f0402 0xbac235425d83fa 0x8fc0fd8266884f 0x8dc0e5823a83f7) (w 0xd541a684aa8857 0x115612c82368863 0x1b5222cc34d0675 0x165c1d4445d869a))) (q (q (w 0x31432a445f87f2 0xc9446e44618192 0x11960d98234864b 0x11ae0d584cb0959) (w 0x7dc3e1839b0c49 0x12de2a0858288db 0xc6e1b8831b06ed 0x1cd225dc3530775)) (q (w 0x12ec14844bf90e2 0x132e04d88388977 0x133e28a81f70f71 0x5d4130c1cb04c1) (w 0x150612184ce89df 0x3f22a2c1e50475 0x7340da454980ea 0x99a2b9c4b10956))))) (q (q (q (q (w 0x145412181f70f76 0xdcc15e82b08aff 0x163e199858386f2 0x16c02f80e31042) (w 0x12241fa87fd090e 0x1f043bb81de8b2f 0x44c096813b09f6 0x167e188860483bf)) (q (w 0x66c25885590e61 0x15ac2a9855983ba 0x6140c381f704d6 0xafc1df804703be) (w 0xa4c158836f06da 0x20ac36b85dd0a2a 0x1fc23e872f090e 0x28c40280910c4a))) (q (q (w 0x132c41080cb01ca 0x12241fa85970ffa 0x15540fb81dc83bf 0x203c1b6c4a50b8a) (w 0x2014048862500fe 0xfd42cb80e50146 0x20ac241885907f6 0xdb21b7c489090e)) (q (w 0xdbc0ac86b90342 0xdc4401831907f6 0x2164243882b0ed2 0x244312807f0906) (w 0x32c07280a3100a 0x165c3fe84cb1042 0x77e0ef848907ea 0x16042ed855b0ab1)))) (q (q (q (w 0x11c1c988070f82 0xdec1b583bf1082 0x1fc051880503be 0x1ca441080cb01ca) (w 0x121c41586d70bba 0x165c265847d0e5e 0x77e24483f50ffa 0x1cc41b7c3310961)) (q (w 0x12c22a9c19b0342 0x155619884ab039a 0xde428882a707b1 0x129425083190966) (w 0x6d4258455987f6 0x21c22aac3310aaa 0x88c2b185b905fa 0x134c12f42fd8492))) (q (q (w 0x170c286851302ea 0xf64171828b053a 0xa9c17e88090f7a 0x1ca43c88379030a) (w 0xc23e872f0dea 0x154c05e8643015e 0x155440183fb0d72 0x28407280cd03aa)) (q (w 0xfd42cb84cb03be 0x216436b85dd0ffa 0x1224243882b0906 0x14e4121822284bf) (w 0xbf618c84a50b96 0x155440183fb04be 0x1b5c2ee81d50aa6 0x120c42c84871056))))))))) (q (q (q (q (q (q (q (q (w 0x33435c80af0996 0x28407280bd0c86 0x1ff42cb83f503be 0x7c43fd425f8912) (w 0x4940f781ed0336 0x1ae4057825f100a 0x39405e8643019a 0x165c1fa81df0142)) (q (w 0xe7a12fc4890ffa 0x13c415383d9815a 0x12ac1bc837306aa 0x7bc0f681b90662) (w 0x116c40445818142 0x16e410a84470ab2 0xfec2acc5630ac2 0x15542a98803044e))) (q (q (w 0x4340b88581100a 0x97c0a5817f02c2 0x39405780cd0d72 0x132c0ef80030142) (w 0x20ac39788590b2e 0x11f424187fd07ea 0x1b5c24485dd090e 0x156440641df8e52)) (q (w 0x200c0b883fb0342 0x20ac37f885902c2 0x121c23e84830aaa 0x75440e86f90bba) (w 0x1ad405780050006 0x1bc405080e5019a 0xfbc3fe805f07da 0x1e42113c14b03be)))) (q (q (q (w 0x1ad212fc1a105fa 0x2f431e80cd0486 0xfb437880a101ca 0x77c1f787fd00be) (w 0x97c0c281870aba 0x216440183fb0342 0x120c11385551056 0x1ad431e85dd090e)) (q (w 0x39405780cd017a 0x1454002805f0142 0x77c1f683ef0de2 0x89e0ea881d0ffa) (w 0x12cc420839309ed 0x12840f8882d0632 0x14d410a81dd094a 0x18f212fc81d0ffa))) (q (q (w 0x21c438283dd0a82 0x1bfc1df83bb058e 0x16dc048861f08fa 0x32c072807f04be) (w 0x89c2cb84cb0cba 0x120c42c83fb0ffa 0xfb437884871056 0x97e0ef83ef0df2)) (q (w 0x187c12f831906d9 0x32c072807f0122 0x89c2cb84cb0cba 0x120c42c83fb0ffa) (w 0xfb437884871056 0x1c212fc1df07de 0x68412f42fd82b2 0x197406582fd0d6a))))) (q (q (q (q (w 0xfbc37885970996 0x7543fe81df07da 0x12ea12fc803044e 0xe84171436d857a) (w 0xe8606688410f42 0x5d406d88570955 0x5640c282370bba 0x20cc1dd83a10082)) (q (w 0x15521d0c331019a 0xdca1fac00b0bba 0x208404d837906da 0x75437c884107ea) (w 0x89c12f83a10662 0xfbc37887fd103a 0x208212fc1df07da 0xdb63fe80cb018e))) (q (q (w 0x1bc407c81830995 0x1ff40ef83ed07de 0x89c1b6825f103a 0x180423e88128743) (w 0x3a42bf863c87eb 0x24430f86b507ea 0x39403f83ed0de2 0x97c08983a100b6)) (q (w 0x77c1f7822706da 0x66c11e84ce84bf 0x97c0ac823b046e 0x39403f80910c3e) (w 0x89c1b683a100b6 0x77c1f683ef0de2 0x7b40e48580844f 0x3341b6812503de)))) (q (q (q (w 0x17742cb84cb01ca 0x2014051881d0ffa 0xfb41f786f1044e 0x49c0f641df83be) (w 0x77e24481de844f 0x14b212fc46d0d51 0x26c30a436d8196 0xfac34543a18c42)) (q (w 0xfbe0ef87b507db 0x1a321fac1df07d9 0xfbe1f7846d83be 0xf921f6c3ed08d9) (w 0x12ee288850f05ea 0xc0a267c4ad0456 0xaac41d83f5076a 0xaae23680df07de))) (q (q (w 0x16613680590541 0xaac16f8845077d 0x2843f381df07da 0x76a150c1df0136) (w 0xa8407243038342 0x77c1f642a18556 0xb0415f83768557 0xfb60ef885a876b)) (q (w 0x73c10842a18542 0x1eaa1f7c4f7028a 0x177c28743f58a12 0x11b611b823508a2) (w 0x10f228ac4b509cd 0xc0402e443d876a 0xfb407180e10556 0x77c3bf405d8542)))))) (q (q (q (q (q (w 0x1dc072405d80ba 0x132425540e1818e 0x27c04c865e83bf 0xcf41a783bc8543) (w 0x2c05342ab8b4e 0xa8407243018006 0x7a404f854887db 0x91c110452d83da)) (q (w 0x44c41e419d833a 0x15061fd84a0848f 0x6d22a9c4c910f1 0xbc40e584570452) (w 0xbc6237850d0a1e 0x143c1d8822908ad 0x142c40b43b18a1a 0x144411583bc88af))) (q (q (w 0xec4227845108ae 0xb0400c84f50f4e 0xbc413c82910726 0x132425684ab00fa) (w 0xec415940198862 0x64087840d036a 0x12ac03e82f10862 0x143a00cc4c9095a)) (q (w 0x102c2ff847104ae 0x51427987a70392 0x9e403e801909ee 0x6626484ad0956) (w 0x8ae397830f0c15 0x190a178c05d0001 0xc3437c43b184a2 0x11461868708889f)))) (q (q (q (w 0x1d32176c2ed0d45 0x149c3b04457861a 0x142e048821088df 0x145a2acc0cd046d) (w 0x8ea2aec245104a 0x121c0964561819a 0x24c0f7412d830a 0x1b743d24093824a)) (q (w 0x2b44674563895a 0x16060e782328aff 0xb8a2cbc34f0675 0x18e1df884100c6) (w 0x11d22d3c82709ad 0x143c0af82f508fa 0x57a2d6c7a90a22 0x144c0b9847508fa))) (q (q (w 0x5ce2d6828b06b2 0x392289c05f0309 0x7242c045ad80be 0x4fc09d81848b03) (w 0x13562d384d48b6f 0x193a2d3c30f1025 0xc6a2e1c3c70792 0x3ec0f78029015a)) (q (w 0x1f6402180c5045e 0xcc406940ad811e 0x24c0dc80e70afe 0x12b2049c203000a) (w 0xc3439041b98bba 0x184a2bfc6f30407 0x188a2e3c64d071e 0x160a2e4c723071e))))) (q (q (q (q (w 0x13c425545cb8912 0x121c2e545db86e6 0x177e19a85828b97 0x17c02b805b0029) (w 0x179e186860a8bc7 0xb8e1df884105c5 0x132a2f8c0a10b59 0x17c407d833300c6)) (q (w 0x56c0ac80cd1052 0xcce05187d080c7 0x8ea265c12503dd 0xc3c30145fb80fa) (w 0xf5439246038de6 0x1d5a2e1c5c30c82 0x12d43064613896a 0x11e42e9460d8c22))) (q (q (w 0x5ec2c0463788ee 0xbd617a84748b03 0x1cba23ac4b3111d 0x18022cfc6f50b3e) (w 0x167c2d3c5a70bce 0x170e2e187f48b3f 0xbd628782f50a21 0x64c08f80530309)) (q (w 0x13dc160813c8bcf 0x4f427d460189ea 0x180426c8355050e 0x704174866a827b) (w 0x140427f8169026a 0x12520e0c51b092a 0x14a443144ff884a 0xeb2328c05d0c9f)))) (q (q (q (w 0x30c1dd4653859e 0x236c00282b08187 0x14a43d74659867e 0xfec3c785ee8cd7) (w 0x1a0607c852c8cff 0x1a161c083850c49 0x1a1431883830e65 0x1c241c786208c63)) (q (w 0x1bc2342c6310e26 0x197a347c61f0706 0xafc44946918fa2 0x60c0f6469786e2) (w 0x1a762e984b08307 0x129216bc4b705ad 0x9a6190801704d2 0x154406480c50d21))) (q (q (w 0x2643f744b78146 0xffe13d83fe8d4b 0x11722eec27b0bb9 0xd641fa445d86d6) (w 0xa8605182a087eb 0x17fa2c5c51f0b15 0x14642b345ff8022 0x1b5628d88148acf)) (q (w 0x132a00bc3f1002d 0x146412e44cb814a 0xfb62a883ec84bb 0xfa2370c52904cd) (w 0x1edc16843e98012 0x1ba63f5889e85a3 0x87a166c4070599 0x1fb4300421f87e6))))))) (q (q (q (q (q (q (w 0x1c9629087948c03 0x9323b4c5190f05 0x101416c424d8a46 0x19ce201867285b3) (w 0x17fa131c51904c5 0x148401945ff8222 0xbf600582fc8067 0xb2a31dc3f30c75)) (q (w 0x147c2ae42cb8a3e 0x24e00180928abb 0x12b23b5c2430ef5 0x232a26dc6dd09b6) (w 0x4942a5477f803e 0x1e3e1e083ba8f07 0x18423c9c3fb0825 0x18f2308c705061e))) (q (q (w 0xee2187c5f5061e 0xac41bb43b98632 0x1e5600f81ec8beb 0x7b43d1c1270c01) (w 0x1ea604c80fa8f4b 0x1d9a3d5c05f0af1 0x3e23d7c753084a 0x1d8a296c52d024a)) (q (w 0x16823b1c74f084a 0x1d1c003800d0022 0x9f604c827c8e8f 0x2432f82a10fb1) (w 0x1ed6167844a8f67 0x79a018c2c50061 0x1cc11a41e7823a 0x1ede04b81ea858b)))) (q (q (q (w 0x8ca2b1c1af0ac5 0x3fa3dcc18503c2 0x1024003800d0022 0x1eee0d385fe8813) (w 0x13623dec01101f1 0x12d43ae47c186a2 0x121c2e947df8ec2 0x1f9e21284e68fc7)) (q (w 0x8ca3f7c3310955 0x940f547f3835e 0x7aa3fac1af0652 0x9601281210f76) (w 0x143a3fbc1670af9 0xaf441a44d589aa 0x1fee1b983790fb2 0x135a183c3070af9))) (q (q (w 0xdfe17a84d506fe 0x1362010c0210f29 0x135226bc1af034e 0xefa0bbc37f02ee) (w 0x2740f543bf858e 0x136618c878e89ab 0x159e28c888b0acd 0x17841d584750a05)) (q (w 0x11d63cd853b0b36 0x96e27a825b09f5 0x10223c7c1a103b9 0x8d23cac2050412) (w 0x84427b47fd84a6 0xd7405083a09007 0xbee17d84ae8743 0x2016008800701f5))))) (q (q (q (q (w 0x1972033c06701ad 0x1be4008800d000e 0x201e26484f481af 0x1c5a2d8c5b1085d) (w 0x218a404c6f5059e 0x1ae430d8523071e 0xf24331480d80ba 0xeea2bdc57b0cce)) (q (w 0x203e19888410ff6 0xa6a409c51b0bdd 0x55c3f9429b8356 0x205604c852c82af) (w 0x13ca2a6c4b30a99 0x66240bc40f0816 0x14943af413f827e 0x7e443341998a4e))) (q (q (w 0x9e414186e8903b 0x6bc25746e984f6 0x2086086883e903f 0x15d2412c56f0dc1) (w 0x8043704827879a 0x208e12588229057 0x15f2416c1670ba1 0x130a417c3d1079a)) (q (w 0x209a419c1c5105a 0x6c08d482787a2 0x46e22886f08037 0x111a16ec16705b9) (w 0x114622d88130b72 0x14ea107c20f0a2d 0x20e62f0883580ba 0x1b7419d483b8a02)))) (q (q (q (w 0x46c38846dd8962 0xbba08dc47d0912 0xd14263483d8792 0x151e2a38530898f) (w 0x15bc41fc05d0a2d 0x1324288484184ce 0x210e0d086a08a23 0x104c20b82b5085d)) (q (w 0x46e08d8688856b 0x10be25084c70949 0xb2a0dac07d0369 0x1bc0d244c780ba) (w 0x4f2037c2250442 0x143a0d2c601039a 0x12920e8c1d1039e 0x109c223422587f6))) (q (q (w 0x22432f421b8436 0x144416088d0884f 0x13da287c789100e 0x1634269843f0582) (w 0x13ac1a384c48b1b 0x174421744c589ce 0xb5608e82d48c03 0x21163b383c70e45)) (q (w 0xda204ac1590129 0x9aa42ac26d04e2 0xc343aa418b8316 0x128a42cc6fd10af) (w 0xd6426b454d8a9a 0xd4c160839c90b7 0x22f2160c4f709ea 0xc34382485d878e)))))) (q (q (q (q (q (w 0x1862435c76110cf 0x20121a4c8010692 0x17fa30cc111001a 0x15f20cac195032e) (w 0x1b7a0cbc3d3079e 0x9c613886d30c76 0x18f21e7c19b0d41 0x13921e9c6f30162)) (q (w 0x99a402c4070806 0xeb20cbc197037e 0xf14442859905ca 0x343dd87fc837f) (w 0x21be411882e90db 0xac20e6c1cd0bfd 0x95c0ab48718006 0x21ce184882e82af))) (q (q (w 0x1922166c2b90599 0xc343614877859e 0x7e41c084ea90f7 0x116c37f487f8a52) (w 0x7e438148898dfa 0x21ec35a488b8d46 0x1c0088578911f 0x14a43b5489b801a)) (q (w 0x1cfc371878a8ed7 0x2d4297478b8ce2 0x95c2ff40b38166 0x1d543f387588a5f) (w 0xdec1ba47e78e96 0x226e3a0889a86eb 0x1c0a44fc2990e99 0xc34450c61f071e)))) (q (q (q (w 0xe3c36348a38efa 0x18cc1c78766914b 0x2296452861a9153 0xf5631e83d50e09) (w 0x1e14451c8a307f1 0x22ae1c186288f0b 0x1412456c0bb046d 0x1f6a444c7051112)) (q (w 0x115c37d48b58bfe 0x10c421d839c88af 0xc92218c8070f12 0xc5417485d70696) (w 0x218c2f684250e4a 0xde40148582864b 0x124034443b83da 0x27405280fe916f))) (q (q (w 0x1d843b4875c917b 0x1db63b6875e917f 0x1e0245fc8bf0ebd 0x183c3c3860b0c1a) (w 0x44400387bc8c1b 0xf2431e4111801a 0x1174255460f8de6 0xe7a3dec4c90f12)) (q (w 0xaf61b98379057a 0x1d743aa87df0a81 0x184e22d86128a83 0x2232461c30d0df9) (w 0x34c1f6488d88b6 0xcc409580030042 0xd74051843b03da 0xe0c38840219166))))) (q (q (q (q (w 0x12d4392412b8c5a 0x22ce40686c687db 0xe82018c1470061 0x3c3d941478122) (w 0x12de1ae84b68743 0xb123d9c3eb1079 0x148427f42c580ea 0xbee0d982fa89ff)) (q (w 0x4f2290c51d10b9 0x1fb40d2413d8fda 0x9962938264834b 0x194a1d0c0130741) (w 0xfc413443f387e6 0xfc6292881c84d3 0xaaa1f5c3eb0a41 0x27c3d440418082))) (q (q (w 0x1d7c2a0874c8a43 0x150618b860c8a4f 0xcf41a7828b064d 0x175c2a0428b85c6) (w 0x150622d872c864f 0x1eba2ebc3fb04d1 0x30a306c2f90ed2 0xa6438e40c38632)) (q (w 0x1b3a329c367002e 0x6b407e46cf90aa 0xbe430687628ed3 0x183623e800085f3) (w 0x1ad217cc2f9117d 0x1c523d4c30d0912 0x1d4a38ac7350702 0x7402c481d864a)))) (q (q (q (w 0xa0c44e401d8826 0x1224381405984ea 0x171e2e38642907b 0xb5242ac4830001) (w 0x46414842d58212 0x1c441c0872e8233 0xc3441e42918ebe 0xa4c08987e490bb)) (q (w 0x12941238416913b 0xdcc1bb83190526 0x105e05883f2848f 0x16226ac1ad09a9) (w 0x17b202cc27f04f2 0xfec123427f864e 0x1afc1f686c4848f 0x1452193c6c90d86))) (q (q (w 0x1df42ea862f084a 0x14ec1c787791152 0xd5415e43ed85f2 0xcac0d8809d095e) (w 0x15c2d34355866a 0x1e0228ac0e50f8a 0x18cc314862f096a 0x14ec10085d50c5a)) (q (w 0x18ce342862f87da 0x136c194817f0645 0x6bc2ee81b90ac6 0x176442843238dd2) (w 0xc8c0004329835e 0xb7c24544db8c66 0x914415456385c2 0x1ad4382861f0bb3)))))))) (q (q (q (q (q (q (q (w 0x15ac319c30d0912 0x1b1600084db0a76 0x1d8436185d90c59 0x14ec2b586c50bb3) (w 0x116c0e044db89b6 0x1dc43b986270c56 0xe1c3bc88a90efa 0x16ac27184e1071e)) (q (w 0xfb431785bf0bc2 0x70642a853b0bda 0x6bc19180a3109d 0x188a0e0c4db0382) (w 0x176207ac71d01ea 0x429d856b0c66 0x1f5c2bc41c18382 0x3ac13f43ed8d4a))) (q (q (w 0x1fc4426867684ff 0x9fe13f81c089b7 0xef226dc08909b5 0x1c841e080c10ac6) (w 0x221c2fc88630c96 0x136c13f85790ec2 0x30c2d740c18382 0xfec1e0864b0e42)) (q (w 0x1d5443188870bf2 0x1f7c3ae84830e9a 0x306060827f0ec2 0x13fa061c0970d21) (w 0x19d4373874f0fee 0x101c25a86130626 0x98a1dec38b070e 0x1c3c212826388b6)))) (q (q (q (w 0x98c3ab44b58e1a 0x20bc01942638ec6 0x7c413587e702ce 0x9cc200819b0f6e) (w 0x98c24f84a301ee 0x12d404b83730632 0xe041bd825d077a 0x17542df856b0716)) (q (w 0x22142e2853b0bc2 0x1d6c04b82468067 0xcc3a987650e2a 0x22142e2837b0906) (w 0x19ba123c5ed0b56 0x25c1b987550632 0x1f7c3ae82910906 0xdec00082470e9a))) (q (q (w 0xca2060c1c10182 0x7040608323011e 0x19cc0b6877a8183 0xf441e684e50a02) (w 0x159c2ea85e103fa 0x1b8c338853b05f2 0x9143ae87df0e9a 0x304193827f0ec2)) (q (w 0xce2418032848f 0x98e0f7807d0a95 0x16ac3f280330ea5 0x44c1bb82930bda) (w 0x25c1bd837304c6 0x91c0e083810236 0x1d52019c0010182 0x1d343ae867f0906))))) (q (q (q (q (w 0xa4c13181130066 0x46c04b837306ee 0x4123837b0702 0x20ba019c0c10382) (w 0x3cc24485330d96 0x974133880500de 0x14e418a818d0312 0x218c165856b0baa)) (q (w 0x75429d8517061a 0x1be3d482450932 0x1bc37787491039 0x30401984990002) (w 0x122407685a680df 0x1d8400088870c96 0x169a037c1c100de 0x59c2a740ed81d6))) (q (q (w 0x1004089857d03da 0x1dcc20887e50626 0x91e12e84250ee2 0x1d2c12283c70da9) (w 0x16ac12386bf0e3a 0x14ec2f6856b0bc2 0xddc149838b070e 0xe0408d809706f6)) (q (w 0x91c2448866848f 0xdcc19880010906 0xdec1c0811b012e 0x704060803300de) (w 0x14142218410848f 0xfac2f085ab09be 0x1d54434853b0bda 0x9141e380010906)))) (q (q (q (w 0x1d843a686c30e42 0xc641988293048e 0x46c04b837306ee 0xcc037837b0702) (w 0x21b2019c1c10182 0x3ba037c23704ae 0x55443640c180ae 0x1154077406f80de)) (q (w 0xfe072804d007e 0x8dc11a81ad01f5 0x70604b842682ab 0x91e06480c50af1) (w 0xdec1c083730235 0x31c15087d084bb 0x1cc0e0861484ff 0x31c05b87988597))) (q (q (w 0x1bea17cc25d10c6 0x5c19283238912 0x17542c988050d9e 0xc9e29d879b061a) (w 0xf0407a88b906c9 0x1e6c43183270b26 0x23c342811b09fa 0x16c072855100fe)) (q (w 0x218a07ac0010066 0xc9e244830d0c1e 0x14cc3bd816f09fd 0x7f41a5857d02ce) (w 0x1dcc02a872503fe 0x16ac2df84250ee2 0x14ec2ea88050bda 0x7f641684c482df)))))) (q (q (q (q (q (w 0x139c133826b038e 0x152c0f6849903e2 0x1f9443a81130802 0x17542d584250ee6) (w 0x71e29d85ed0ad6 0x71c3bc80eb0f0d 0x46c05183770526 0x32c193837b0702)) (q (w 0x71e00580c90172 0x218c189831502dd 0xcc27e81c682df 0x12ba07ac0f50002) (w 0x7c40f341c7865a 0x8f412b82670022 0x6b40aa81c10ffa 0x197c36886210e16))) (q (q (w 0x7c426a86808023 0x1640aa823d04ce 0x5bc1c0838f0022 0x65a008c53b0ad6) (w 0x218c2b58189062a 0x1eda0cbc53b0ef6 0xe043bc870d040e 0x1864323812f032e)) (q (w 0x1ff411e825904ae 0x4c0d681550476 0x1b6c39b87390ad2 0x98a008c0110cd2) (w 0xcac12e8377113a 0x30c30a412f813a 0xe3c08d812f0187 0x16ac0b7837b0702)))) (q (q (q (w 0xc34191412f8bda 0xcc008812f825e 0x85a008c0f50002 0x1a0408181050152) (w 0xce1ae80590186 0xe041c782cb0d21 0x3d4062856902de 0x407a812f0022)) (q (w 0x1661ee83ba8023 0xd9c14c84890dfd 0x164c03f87110522 0x16c3cd80e50aa2) (w 0x26428a40a98e9a 0x4400080a90af2 0x1dac29e80668153 0x3ac30582430a76))) (q (q (w 0x1e64121824d0c5a 0x2e406586c30c96 0xbe2033c0af0192 0x19c2bc807300f6) (w 0x1a6c033c0110152 0x19c42e875e80e7 0x6f43fb406780e6 0x6fc35083150682)) (q (w 0x2c43d9826710c6 0x15ac12183c90ed6 0x1ce3cd859b0a76 0x3ba054c05b0aa1) (w 0xd6c06e40b9811e 0xa1c1a685f48187 0xc8411240f5867e 0x3d607a8582820b))))) (q (q (q (q (w 0x62a097c0e70c55 0x4bc324416f83fe 0x62e3068066825f 0x65e29d856b0749) (w 0x554023800b0555 0x552023c8290ab2 0xb8415541558746 0x32c13f41bd8016)) (q (w 0x6fe019865e8197 0x12c2065c35d0195 0x88a03cc07900f6 0x15b42b282670f2e) (w 0x79e0ac823a8383 0x12c20e3c4cd038d 0x85a0ffc1b1066a 0x34415542078b6e))) (q (q (w 0xb6c1db42258016 0x9e413a8370849b 0x9fe04e858e84bb 0xffc07f88bd1175) (w 0x93612682d08527 0x12dc0d780c90f99 0xb2e16f82248557 0x12b2027c09b009d)) (q (w 0xb4627b81450a6e 0x43c08582110fd9 0x9e400985728217 0x18d41f9410f84f6) (w 0x8c00f837685b7 0x146428d875e803f 0xddc00f82b08047 0x1cd200fc0a30aa2)))) (q (q (q (w 0x3a42cf42b18c22 0xb86186876085bf 0x1b5217cc86b0e69 0x178422483f3043a) (w 0x1e6c29d85b90b36 0x17422d851b1026 0xc3435c421d859e 0x1741e784748647)) (q (w 0xa1414383e2864f 0xd0602e860c8657 0x17437a82db0e59 0xd6e21c881085b7) (w 0x19221c3c2451111 0x46210ec64b043a 0x121c00041198fd6 0x1d6418482648717))) (q (q (w 0x1014396866d0eaa 0x17621c7c0230a0a 0xc64397875f119e 0x14141c7863b08b6) (w 0x1efc1c38271048a 0x86428b88850ade 0x9c61e0805d0046 0x9c41c7c57f0e2d)) (q (w 0x2c419342718682 0x215c39642498492 0x1cbc07385d88747 0x196c16b43a58432) (w 0x19a418482d885af 0x45c3f243b78e56 0xc2414a80b30d52 0x10943b982d90202))))))) (q (q (q (q (q (q (w 0xea413782d7076e 0x2bc00f88930632 0x11a42608405016a 0xe94156805d08ce) (w 0x15bc19385050a06 0x22143df85990a2e 0x91402e85ed0b56 0xcac23f876f0046)) (q (w 0x11041a083c107ce 0xc2c13240b384e2 0x145c442856f0f7e 0x198438c86d30782) (w 0x8c02e82450de6 0x2cc1a087230e42 0xe1c16f821c8167 0xf0444282490f7e))) (q (q (w 0x2d623f805d0682 0x22143df85e90a05 0xf8c146824500ba 0xcac1e08893069e) (w 0x2ce1a080b3016a 0x2ca05ac817108d 0x106c25540b38a3e 0xe3a10ec37109e6)) (q (w 0xd0417c83410166 0x9262a0872e8167 0x22143df85050c9e 0x80c38b426580ba) (w 0xa361a1863a84e3 0xdec1e0824504c9 0x996059866b0682 0x99414ac05d10a9)))) (q (q (q (w 0xdec1e0864e84cb 0x17405982650e6a 0x18ec17786488167 0x28c2b9426580ba) (w 0x992156c04f06e6 0x99602e88850b32 0x18f430f82011181 0xfa216bc05d0e06)) (q (w 0x21c41bb42d9854e 0x7e00f80a301a6 0x1cb43ac88830c55 0x1743cd863b0b4a) (w 0x1c5c2e4886281a7 0x228432742f980ba 0xf0437a80e7064f 0xf04069432b80ba))) (q (q (w 0x1c5c2e4864e81a7 0x1f741e080d300ba 0x1bfa069c32b01ce 0x196c379863d00e6) (w 0x1f7437a86f70d96 0x105c321432b80ba 0x1694451872d0687 0x174442879b0b32)) (q (w 0xc6413243718fba 0xcac3ee8371119e 0x18f2132c32b04e2 0xcae37a86f30f66) (w 0x9961a083c104c9 0x2344152803b064d 0xf841e086f50df2 0x18ec1d1432780ba))))) (q (q (q (q (w 0x46418c87dd0782 0x46619383e107be 0x2344152803b05f1 0x1f741e081190e36) (w 0x2cc13283e10682 0xa9607388a28233 0xab418c80d304c9 0x34e10c81190ba6)) (q (w 0x1741e983d705ad 0x1ac0fc88ae8233 0x35417782670386 0x14fc2cc856f02ca) (w 0x145c350820f0ef6 0x190c0588243110a 0x12641e087270e66 0x11dc0cc406b80ba))) (q (q (w 0x7f2035c0d300d6 0x8fc23b872f0eee 0x1c9c27e826704d6 0x189206ac7330cca) (w 0x175406a820101ce 0x11fc28b853b0ade 0x1ccc3ee80d30932 0x1c5c035805d0166)) (q (w 0xc3423b864a80d7 0x22142cc811905de 0x1f741e088930632 0xa1401e40d580ba) (w 0x1bcc23b8202807b 0x34c23f803d01aa 0x11dc15240d580d6 0x1f741e0879b0b4a)))) (q (q (q (w 0x35403580d300ba 0x34e052842880d7 0x35602e88a70c85 0x466051841d06ed) (w 0x12ec1bb81cf0a15 0x1e9c3ed81c70836 0x51427987890232 0x12b208cc04f0992)) (q (w 0x4642e9801f0f4e 0x7e3c484c9009e 0x2cc0358219007a 0x12b419a819e809f) (w 0x10cc1da85d30d2e 0x1e2410c804f11a2 0x1ac26484f3102e 0x11340e8404f8166))) (q (q (w 0x46605180190422 0x132401e84770169 0xec08c419f88fe 0xf8446882bf076a) (w 0x205c3c4804f033e 0x1ac26484f3028a 0xd0c37a403b8166 0xf0444285990e5a)) (q (w 0x174431404f80ba 0xdec1e0804f00d7 0x13e01d83410332 0xc64392887d0d41) (w 0x35439580b10486 0x66439986430e5e 0x13c23f806b00ba 0xd040cc837b0782)))))) (q (q (q (q (w 0x494008404f8076 0x1a9c04b822703da 0x15bc13381f103f2 0x90c1fc85a90002) (w 0x1c8c38b86410e42 0xf0401e839f009e 0x66401d835306f6 0x1aa2008c05d0682)) (q (w 0x1fc051819b0ae2 0xc6425987fb095e 0x1ca41e0863b09d2 0x80402e872d0dea) (w 0x1caa027c7330c4a 0x804027847f00aa 0x1ccc39783950c4a 0x66401d837b0e52))) (q (q (w 0x2cc00883e10682 0x664179401180ba 0xec1e0801100ba 0x461a0838f0682) (w 0x88c0cd87e30fb5 0xfcc2ce85390002 0x1bd439686430162 0x11f4010404f80ba)) (q (w 0x14a41fc40218872 0x21dc195409780ba 0x12ac18c82ef0752 0x155c00084870ba6) (w 0x13c1bd80970b46 0x13241a984bb047a 0xf04059803b0022 0x1741fc404f80ba)))) (q (q (q (w 0x174c3de87a481ab 0x86423c80208233 0x7dc35381f1100e 0xfe42d4856f0dc2) (w 0x1c5c1e0837b0f62 0x13241a984bb047a 0x441cd86230166 0x462010c05d0076)) (q (w 0x1a9c0108001090e 0x15bc37081f103ee 0xf043d883f90b52 0xd4c25d823d06f6) (w 0xe6c31180b30992 0xec008804f0e2e 0x20942ce402180ba 0x7c4167823d0752))) (q (w 0x1fb439e87c90632 0x1ca438d86f90fd6 0x2cc1e0802111a2 0x17401d8011072e) (w 0x8c05d10aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(3,1026919682631073927),(6,1026919682631073931),(8,73450397984372232077983803),(10,657604719695413264),(11,12618090910408166268950),(12,9335174031210683580598),(13,1324114368224616471),(14,487301631484064890391735115939970007236679),(15,344407132474563486051647835527851061756060),(17,136355549028477),(18,68915671629080378624761991),(19,118761685926023),(21,1040449725516931207),(23,1630361895557636173),(24,128103306305670),(25,9150553435094935224454),(27,1089975025887764626),(30,121510666248348),(31,9334894759099948515467),(32,599229175598796675348692066443),(34,73449401725068866288173190),(35,599229175598801197092744413318),(42,38690090848697360352739384),(44,1139531116342124698),(46,95),(48,1103501219409182857),(49,986406528444915883),(51,614090803521052000414520320094),(53,70375254491224),(55,76472970648196653763477643),(56,8929066404872709161106),(57,21269940092461194381818278452522139677),(60,133605830647955),(69,1396214294534086678),(73,532370438769445160685260710023),(74,846779546028187787),(75,193520556802136),(84,968374536943911051),(86,64986662719836433367130265),(90,9187577558973267247304),(92,100615784161424),(96,96217737658511),(97,74054823978158554413744268),(101,986406528176316550),(105,972895730502393991),(106,1585337444088905816),(107,927840490828922958),(112,120410684416142),(118,131955221012577),(122,599232500292500697545736077446),(124,873790146729820294),(125,873792345753075846),(126,873796743799586950),(127,124804368777350),(128,14905419600110310195234),(129,873791246241448070),(130,111829881547431942942285874),(133,136904567079064),(135,133603750527158),(136,1026919682631073959),(141,1753174),(149,8855401009271242760281),(150,55012618834602977764950150),(151,128649974218776),(158,623997044361407791257462669479),(159,1080965627274182828),(162,136905573990569),(163,118207634554904),(167,13355924648406880313355),(168,262473513392650549699564290058),(170,58639839069354977142194310),(171,9335147005211651268781),(175,1053937981860438154),(176,1053944578930204810),(179,15089945614031377539106),(181,3166841946426044125748030028604974470801891354),(183,1441222257623244817),(185,9335106460720444039306),(187,626472622208523650349258932401),(193,828762948495392911),(197,74961887142613322904117342),(202,8892357563211104788625),(203,76472675234545006568734776),(206,11585118260682304167978),(209,1058449279075721355),(210,623997044361407791257462661287),(218,950361788171845811),(219,1089971177462849682),(220,1099011912761753775),(221,6937420966373282454330931436748870),(222,73148683042805687247913099),(223,9150409299565357350998),(224,129361814882706616266219546),(230,1103507265045233832),(239,1139547611231699154),(243,842270998598467723),(253,1441222253462593561),(255,1094498968694874259),(259,74960226922158432969752718),(265,136351858475160),(266,3449203),(269,60487216347533177735584826015986638892),(270,75264635376620353927962834),(271,38689869442725882091987023),(274,8929210537655118815371),(277,131951059927119),(291,1080966725309087856),(292,1080992561818869856),(294,8634067138824709456011),(295,226507985715248),(301,9298280542513306992820),(302,14497276099),(303,977399328853983289),(304,1135011021960085660),(305,8929174493463661822102),(308,34760233285634986286137366),(312,131956025802831),(318,101167351947411),(319,69521315270132644193656966),(325,599233709255209296722970951818),(326,604188189753312003772203622479),(328,1117024663345430617),(329,70730536237648054674604166),(330,235),(331,13208413748962376736809),(333,1139544311555645621),(334,130306826453197),(335,4722911480553272967224),(336,100615448510550),(337,1121523863249158325),(341,8966085996559346000006),(343,977398780709625990),(344,138552290705532),(345,626472924476854018960980017339),(346,891425031574052344718489354278),(350,9150553451042148909206),(352,9187577548526832779416),(353,1103514963975757970),(354,103366643605651),(356,2028466290842674116885172300431366),(357,8929210537655454359691),(358,297140974715045566830390820916),(360,75264635376617605148623000),(362,8929061902373466005673),(364,8412683683695116361863),(365,70729761082527710091894810),(366,2292159902540046336915620455915554),(367,16107815069),(368,1135039055814991951),(369,8634062630277010899082),(371,626472924476817990714052501698),(374,131955221250102),(376,174),(378,9335151511563211866284),(381,9003105611335123452051),(382,8929066404873044705419),(384,963870386017198219),(385,11437499272096421175334),(387,123314603015258981706301506),(391,927827294809759772),(397,7969961822627082592394),(399,1121530463137759433),(401,102262165332026),(402,174245177351909006016041879820547788570690),(404,73450729886136376067539078),(407,118207835914375),(409,968374534997622918),(412,1089990970954121427),(413,981902380739747986),(414,1089988771796639890),(415,1089990970819895442),(416,241),(420,136351656902713),(426,9150679553479170785427),(429,1121528812863414441),(431,1089990971155439762),(438,120406926213216),(439,1094498968963571890),(442,968389381894357081),(447,626472622208523650349258932396),(453,1892446),(457,9187505488733838868674),(464,13087727702),(467,1080977172481187894),(472,85770296361021),(474,128107534688406),(476,990912328102002771),(479,120410617364555),(485,316950432973840415854866948125),(490,9298086840441269624910),(492,1117012018828214457),(493,1094478076094898330),(499,138553297944732),(502,594267742928275589939755794544),(503,9187577545776375971992),(504,66526762164272),(505,12765628834750780792858),(506,134706416558269),(507,9150404798711757217846),(510,1058448728716075162),(511,16242262243),(516,124806650757288),(533,102816485294234),(534,1121529911972421813),(535,921139219441970303187357696050),(536,626472924476808980763803721880),(541,69521167673662056447795350),(542,9150666052579047956630),(543,1080992019110232232),(551,125907906732129),(552,4612194984015730294826),(555,1080990368231374945),(556,981904030141407378),(558,119861331779735),(559,316941969976585272188461531210),(560,842273196279382070),(562,1094478076094660755),(565,1121529913046163637),(566,76473708734147778764562586),(567,138554572284028),(605,9335151499467107565724),(607,109417084343102678267330634),(609,13724918087124272185396),(610,7627107077052457967525339045756980),(611,8389091376),(613,968374537145409671),(615,5132053817913626334644123978662043),(619,9298262511619103187123),(620,120406858768467),(628,4722911482202540408888),(631,1135011021960126620),(643,1441222257891827768),(647,626472924476817976968210743453),(648,1139547611231649980),(649,792729753094504583),(651,28992077918),(656,873798944500670602),(659,7505115550093248009750285254524978),(661,14351864145614343323654),(662,7158165463547801387146),(663,76472970657206052846985384),(664,14315123789751604543522),(665,15089887040847405711394),(666,3449143),(668,3547451),(673,14794739135668052885538),(674,6899906535768877908119),(675,10884029392041627942946),(676,873796744135131270),(677,8929061901822569136274),(678,111834825621627465345155122),(680,118209782169742),(681,9335174031210079281335),(682,73450582456316567458594962),(685,3547447),(686,563001634427650090),(687,3416379),(688,120409074057386),(689,8855473103705027756171),(692,1035908187906162790),(695,3547457),(696,4722789852024635015190),(698,14942313105852063088706),(699,1089951383434608754),(700,1080944184179867760),(701,8043483057952845250653),(702,15052993570294320398402),(703,1080983771161567322),(704,842274847292006575),(705,8486470663288824971398),(706,3481935),(707,3514703),(708,3187027),(709,175930249535536),(710,626472924366146514227314466984),(712,3449175),(713,3514711),(715,995415378779332754),(716,3416411),(717,3514715),(719,16107815056),(720,1116972981198831736),(723,131955220938849),(725,3449191),(726,96217603424391),(727,4722888963654916227154),(728,2434166482744992868098160277864488),(730,3416427),(731,833262149740863630),(732,3481963),(734,1053922586415644778),(736,3481969),(737,138553096110173),(738,3416435),(739,1116978479696125980),(741,968389380350853254),(745,15705358563),(747,284758551601751309691830812694),(749,75264598406562216347639958),(750,1859759),(751,73450730012249808406995078),(753,96217066496016),(754,136355885326525),(755,788223404620783751),(757,73450914385104509913620614),(758,28186771550),(759,28455207006),(760,118209245298823),(761,1441220604195176496),(764,68725987041368),(765,950362337122140307),(767,1026919683100868776),(768,1010270902270517682980094640178),(769,981897978128900186),(780,1026919682631098536),(782,1441222253462618141),(792,136349643120727),(795,1974499),(797,4722848418613416312911),(808,6510313560),(809,6937153602757642903437406078885910),(810,819735405792378934),(812,4908912642396202648349303235002568),(814,927821796849270862),(815,963850593868234838),(817,981864992377716826),(819,80273610948704),(825,2454431560583041301546289728946210),(827,842273746773524627),(829,70375052902456),(831,38689869460746878073749542),(834,136353804386393),(839,7896134288640320413774),(840,6752183951195412414550),(843,70428415467721786926940354),(846,1094503367748239538),(848,4722789854223926706202),(850,102816686727315),(874,14020088508102268911676),(876,101167351906343),(878,8966135553199758000274),(931,1116991675178483832),(948,7158178974346951868550),(949,436900844861259805),(950,1117024662808625249),(951,136355549659256),(954,1116971880479072305),(955,1117019159009239136),(957,70375052902448),(959,118211594018951),(961,73146875099735434166681735),(962,614090802635468669987398074460),(964,1139547611231617208),(965,594245071879327059109264850984),(966,3481959),(967,11437499272096421175318),(968,118211594215559),(969,13208386729564038815782),(970,1121521114201645228),(971,100615380738099),(972,8855419025868775497821),(973,28723642462),(974,1080949679992578107),(975,1121530462063894697),(976,8965991420966902775942),(977,75264635363083714307678375),(978,75264635363083714307678358),(981,8855225365589321138288),(982,12483305530),(983,9298276032309361516649),(986,13355924648408021327914),(988,465521978879489530049099808910),(989,8412557571359201657000),(990,76473745663672971553079447),(991,3416445),(992,1135041812513841332),(993,136351656443961),(994,113811198787734),(995,14315123807345938333762),(996,16980418748),(997,133606032556210),(999,120409073827982),(1001,102814740168794),(1002,96217603424395),(1003,102816082477195),(1004,14430003350),(1005,1139547611231699122),(1006,2031745),(1008,138548934582331),(1012,1053905541636317280),(1014,16711983288),(1015,1099011914909573335),(1017,1094478076094898346),(1018,1094477526137757831),(1020,102816753819802),(1021,8412710711340798935190),(1023,103366643826845),(1024,136349642858551),(1025,75264635254996223537774744),(1027,1139547611231748280),(1028,981897975645864011),(1029,120960977617083),(1030,837753101695549498),(1031,8966144560948835467414),(1033,233104854622302),(1034,7158165463547801428106),(1035,16711983320),(1036,1121523315305275561),(1037,136352528539703),(1039,1099011913835569335),(1040,136351858401432),(1041,15089999657227509891106),(1042,238050777464888),(1043,122408351372412926619615298),(1044,14698438810),(1045,1441218407722090521),(1048,91819556847751),(1049,2434178864865948503441732438204450),(1050,3383424),(1051,972895728220422279),(1052,3121280),(1053,576529479565672508),(1054,136351186878542),(1055,3539072),(1056,8590426168),(1057,38689869402176441069002778),(1058,9298276025712023183453),(1060,1914089222441615402),(1061,113813011087505),(1064,1094477526070509718),(1065,1094477526070542490),(1066,1925214),(1067,1080992560543703119),(1068,1080992567254663265),(1069,9298262516566905512115),(1071,1094498968359362743),(1072,1966209),(1073,576514084926357592),(1074,4722789871818260496410),(1075,1135020364117450849),(1079,2535548817784198423396314847182882),(1081,123315045737123898500702274),(1084,1099011914909311159),(1085,1080966171660509242),(1087,13872496536165609562167),(1088,123314123386402266375880770),(1090,27918336094),(1093,1117005969499996217),(1094,38690238436166247341867100),(1095,1080977172749623354),(1096,16107815086),(1097,69521204589670402503540930),(1098,69521167673662057521627225),(1099,1121530463808970968),(1100,1139547611231781084),(1101,1080962878159519856),(1103,8855473044873370263623),(1104,9150512885652569923662),(1106,9150422813660022513722),(1109,8486186877131357364311),(1110,103366643761309),(1112,145657470096019569166547312004427082432546),(1113,1116994972370567226),(1114,626472924476817994559859818664),(1115,6494033116405420875912),(1121,1053955570086527073),(1122,9335151511563212128460),(1128,9335079443521531822237),(1129,118761685459027),(1135,1139544311555875029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86140828307c5 0x86400883a1021d 0x1743bd401186ba 0x1741a4867a8077) (w 0x214441b8328809f 0x28c15586908167 0x254022410f86ba 0x1bd44508650808b)) (q (w 0x18ec1bd88d28233 0x1ad436088b310c6 0x21420ccc05d0d72 0x1cb2094c129014a) (w 0xc8c361419f8c76 0x3ec11941c38d6a 0x25402287a1017e 0x2561248734808b))) (q (q (w 0x6bc3ca812303d1 0xd0416f83e6817f 0x71e05d832e8247 0x11ba0e8c0bb0be1) (w 0x56407d41fd8a3e 0x83e23b887a8407 0xd4c44942118d72 0xd6440f4227869e)) (q (w 0x83c35a4249869e 0x3ec06d82c4841f 0x71e05d81c701ca 0xd6421681451005) (w 0x1eb40cc4265869e 0x174c14641998782 0x7dc41242818d82 0x12ec30d85a9047a)))) (q (q (q (w 0xdec1a9839b07f2 0xa0e02e86b90782 0x1a7c141889710f5 0xa0e26487ad0d72) (w 0xf844688393063d 0x66426482810506 0x1af409183c10f5a 0x83c00886b50d6e)) (q (w 0x17b20ccc0110d72 0x1fc045420f80ba 0x145c3fd84b10ab6 0x1741e0863b0632) (w 0xa0602e83f08117 0x3b637a80ed0231 0x2252141c05d0715 0x17431d88630632))) (q (q (w 0xc6444a8054850b 0x1cac3e1872f033e 0x15602e87dd0e66 0x1f7402a828510ad) (w 0xd04076803d04e2 0x17442a83c10506 0x1c5c045872c80ab 0x1a1c16c80448117)) (q (w 0x1e1404540ed8232 0x174c3ee83c11002 0x114000408b80ba 0xd04076808b05b2) (w 0x1f2446883e10782 0x48c02a819904b2 0x1fea000c05d0506 0x18ec18c886307ee))))) (q (q (q (q (w 0x1a9c35186a90d5a 0x1f741f083c10002 0x1540cc82590f92 0x71a000c05d0246) (w 0x68c2f5846d0efe 0x96405d8237046a 0x48c02a81990002 0x11602e87848003)) (q (w 0x39202ac05d10c9 0xe6c22e808b8182 0x237c25584cf016a 0x66423e84870ba6) (w 0x48c000803d0992 0x40c02880ee8183 0x95c072803f0bfe 0x133c16884bb08ba))) (q (q (w 0x89c3ed846b0956 0xf426484790c6e 0x48c00081990216 0x4661a9826481db) (w 0x134028c0510205 0x201c09f814300d2 0x142081c4190812 0x17fc22e80e5007e)) (q (w 0x40c3ed84ab099e 0x94c08580ef07de 0x122c26484bb04ae 0x132406082fb01da) (w 0x66408c83e505ee 0x12ea01fc1230002 0x174c11387db0a5e 0x48c00084c90332)))) (q (q (q (w 0x102445a4051807a 0xd3c25d82570183 0x5141068051043a 0xfc1cd88170f12) (w 0x48c00084c90332 0xed201fc05d10aa 0x143c2e982d10156 0x1f241c984f30866)) (q (w 0x8e2028c4c904b2 0x114c20481ab01b2 0x1e7c028801908e2 0x1f2446884c907c2) (w 0xf841ef82b304b2 0x48c0cc8001007e 0x149423c82848003 0xf0443d86b50d8e))) (q (q (w 0x1adc01e86b90d6a 0x62a00cc0110d82 0xfe02e80d308f2 0x149401f83991019) (w 0x1ae443d86b90d8e 0x1af435a801911a2 0x409180110782 0x1fd405688208033)) (q (w 0x1fcc021803302be 0x7fc43c85e507b6 0x1fca019c47d0c6e 0x43a01fc3db0086) (w 0x10e00080190252 0x132c2f2803f037d 0x10c2e9848b10f2 0x6401981af06ba)))))) (q (q (q (q (q (w 0x107c2c140198002 0xcd404481ff0526 0x64002800b06aa 0x1ad410880198002) (w 0xf640f540338022 0x120c0d780a30166 0x64124803d08fe 0xf6a00cc0010066)) (q (w 0xcc00c82590176 0x7a00cc1230002 0x12ac18c845f06f6 0xf0401e82830ba6) (w 0x1adc36082cf0992 0x643d686b90d6a 0x7e02e80110246 0xed42e981e30fb5))) (q (q (w 0xe4c3c484f30866 0x400f83e111a2 0x1af409180190992 0x7e02e88550022) (w 0x94c12b80bf0811 0x154c09480ff007e 0xce264881f066a 0x1e543c4845d03d5)) (q (w 0x207c01985d302ae 0xce2648553035e 0x7a01ec4830ba5 0x48c00080190066) (w 0x13a403f83748003 0x206c292805d0ae2 0x4c42f865504ea 0x12c40cd8009001e)))) (q (q (q (w 0x9ec13c84ab0966 0x8425584c90dda 0x413d82790d66 0x1741b140018022) (w 0x6602e83ac8023 0xd9a00fc05d0755 0x1741b4402180ba 0xfe02e83648067)) (q (w 0xbfa021c05d075d 0x1742b8405180ba 0x2b602e84e88113 0x1e6a059c05d1109) (w 0x1742f740bf80ba 0x36602e81ba81a7 0x1572076c05d0795 0x17433f410380ba))) (q (q (w 0x46602e85ae821f 0x204a091c05d0d41 0x174228412980ba 0x50e02e876a827f) (w 0xc920abc05d1085 0x174446415f80ba 0x67e02e86528333 0x19a0c5c05d0315)) (q (w 0x17414f406780ba 0x1ce02e80728347 0x8202ec05d032d 0xe342be41978b26) (w 0xabc21041ab8712 0x6120ddc4351032 0x6fe0ac80d10a8a 0x14120e3c3b5087d))))) (q (q (q (q (w 0x149402e41ff9072 0x33c03b82e280bb 0x4940d680f8819f 0xb8a106c1ed03d6) (w 0x41c09642118906 0x1e22083c26109de 0x152096c7bd05ce 0xd04430421d8642)) (q (w 0x134432c8338844f 0xd601a852a8473 0x5600780130029 0x1ba124c835049d) (w 0xc8400f424f8192 0x9861908032803f 0x89c35c861d0c85 0x1404f854a84cb))) (q (q (w 0x9ee2c9803284e3 0x34a142c2270075 0xf1c06a428d9092 0xa7e0e782a28527) (w 0x20ea151c5b901a5 0x6da152c45b0a36 0xf2400c41b780fa 0x1ed424e80428033)) (q (w 0x134c17a42ab859e 0x75c15a42ad821a 0xa36167828c83af 0xc1a157c227107d) (w 0x2c400c42b38616 0x90e12182848033 0x65e14c8197017d 0x19a0ffc24503fd)))) (q (q (q (w 0x91c0aa42b5890e 0x226a15fc1250dca 0x47415f825304ae 0x226c0e783ec84a7) (w 0x91a15fc125023a 0x69429342c5824a 0x99c0f881eb0336 0x83c41f82150ade)) (q (w 0xb144298483047a 0x49c15f8171044e 0x7841f641a584a6 0x69409281530462) (w 0x8c40be80e483c3 0x4743a081e10f76 0x6960928247034a 0x6942db86770f55))) (q (q (w 0x85429341e18fae 0x8320bbc177041e 0x782106c7d70dca 0x1d043dd837f0452) (w 0x854293820d034e 0x120c2438227041e 0x7860cd81a510a2 0x54c12b81770a25)) (q (w 0x83c10a852703c2 0x69442884870906 0x6b42bc81a70336 0x144a0bbc2270fae) (w 0x7c41138249030e 0x5dc104889b02a6 0x6b42bc81a7041a 0x6940f781a50fae))))))) (q (q (q (q (q (q (w 0x15e412381e682ef 0x78c0bb8099013e 0xad439741a582ee 0x7860bb8227013e) (w 0x6940bb86e51029 0x4f40e987a283cf 0x79408e823100de 0x7840d281770e82)) (q (w 0x121c001824710a6 0x1c82037c1e702b2 0xb0c1fa8269049a 0x50427d84f506f6) (w 0xfec11b81751136 0x66c0d387550912 0x1bc0f48483030a 0x214c243875d0e9a))) (q (q (w 0x28c123805b0e22 0x7840d2817700fe 0x79c0ac800b0006 0x4f6151844a80df) (w 0x2ca0bbc1f90d8d 0x111436f41a5844e 0x130a0e9c26f04e6 0x9140ff85010696)) (q (w 0x22b20f0c8350bc2 0x9643ff41e784b2 0x8c612b8232841b 0x198c190854d002d) (w 0x83c2e285911052 0x78c03f819b0166 0x6bc0d6857701fa 0x2ce06f82270542)))) (q (q (q (w 0xb0206fc7e90e55 0xd3427b424d90b6 0xfa129c7c1067a 0x83c2c8806b09b2) (w 0x96614c8260807f 0x125a059c09f0165 0x1860a4806108e6 0x30e42d80c309ad)) (q (w 0xe74126835701b9 0x23c05182550096 0x17fc21b80b30192 0x1fb40d7825b0872) (w 0x1a206ec1a703c6 0x69c07180ef032a 0xc0478031011e 0x69c3f6825b0166))) (q (q (w 0x1a606e81af03c6 0x1a5434985d70d15 0x3ba071c6990d12 0x23c06e80690092) (w 0x96c21c85ff0166 0x6bc0f181a70fda 0x95402580c28093 0x65402688b68097)) (q (w 0x17fc001808f0062 0x13dc02580b9034e 0x96c21c85ff0092 0x78c3f681a7035e) (w 0xa12018c0b30192 0x38a024c237047a 0x8a40ae8479008e 0xdec03081870092))))) (q (q (q (q (w 0x93c21c835b09ea 0x11f405180c90062 0x1fc0d7819b0fda 0x3c00181e503c6) (w 0x122407140318166 0x28c0cd81af00fe 0x12e11380be8093 0x1a32026c12b0e5d)) (q (w 0x12430b86890706 0x1214244808f0146 0x3ba024c0311122 0x5040c9825b03ce) (w 0x554030c1750bfe 0x1240ac805b030a 0x7940f181a7035e 0x324047800f0006))) (q (q (w 0xe7427c40498166 0xa24207828f0816 0x23c05181e30092 0x1a60cf86f28093) (w 0x202a024c2950091 0x6ec1278253049a 0x69c0d687ed0ac6 0xc400181e503c6)) (q (w 0x3240de83ff011e 0x6bc05182cb044a 0x6fa018c0b30092 0x1043f6803100c2) (w 0x32402480470452 0x6b40d780a3011e 0x2cc00181e3034e 0x1061a8833e8063)))) (q (q (q (w 0x11e026830d0d1d 0x12609d87f90c31 0x7b2010c0810041 0x2741bc40618062) (w 0x1f2a04ec2a9066a 0x214c0b880490812 0xf6c0e7813b035e 0x1260d781eb03de)) (q (w 0x352059c5dd05e1 0x1840f440b98702 0x17c04f80e480c3 0x182061c0cd017f) (w 0x9fa06ec1210412 0x147c28340e3800a 0x48628e829281df 0x62a095c25d0635))) (q (q (w 0x2c067413b8a46 0x506292816e819f 0x1a5a0aec47d0569 0x3cc0a8416f84ba) (w 0x5c628d819882a3 0x8e20c9c5290345 0x137409d419589da 0x66628f81fe8277)) (q (w 0x6520cfc2050b19 0x14a403941958992 0x23604685ac80e7 0xbc20d1c4350ba5) (w 0x428641a78912 0x6ee207840d0e86 0x1bd439680950519 0x17fa0dec1fd0e2e)))))) (q (q (q (q (q (w 0x1f6c288889902f2 0x5de0bb869e837f 0x79635781f90ebd 0x5e628881791131) (w 0x1c120f3c1f901dd 0x94436441e9878e 0x1bca0f5c7e10c72 0xa6400841e983d2)) (q (w 0x7f644f86fe83df 0x54206ac87301a9 0x88c110803902ca 0x54615b816a8073) (w 0x10520b2c07f0111 0x27434e416b8db2 0x92204ec1b1066a 0x89c31d41b1844e))) (q (q (w 0x876113821c83ff 0x1e34069c22701a5 0x88e2cc81a48443 0x512112c1870361) (w 0x8a606081458992 0x177a00ec01d0821 0xf243014239800a 0x1112124c06b061e)) (q (w 0x104a126c2e505d6 0x302099c1390266 0x1e240a28817039e 0x12fa060c1790a22) (w 0x516397872d01be 0x1220bcc0050f05 0x217c36e807b00ee 0x12440cc4049835e)))) (q (q (q (w 0x22ac39541af898e 0x93e23e872e839f 0x126c0f0c5d103c1 0x674223810302ce) (w 0x14e409485b908b6 0x94612282a5107e 0x12520f0c16703c1 0x40c128849b059a)) (q (w 0x16e42e0819d088e 0xd2c41f85390252 0x6641748245054a 0xae4458410388b6) (w 0x12540fa82e90206 0x15bc09485c10be6 0x914152834b107e 0x20f2081c45b0332))) (q (q (w 0x40c0b382f10566 0x8c3a286eb0cf2 0x914152834b091a 0x1b1c3ac845b0332) (w 0x40c0f980ee8207 0x1234011883f0ade 0x11f43ae40238d8e 0x1ac1e188808207)) (q (w 0x16c2035c3050356 0x4a609c82bb09c6 0x1cc209cc4890d31 0x820cec701061a) (w 0x4e40ce4021870a 0x13a081c6990206 0x1fbc000404f844e 0x40a09cc4890bba))))) (q (q (q (q (w 0x204357419d86de 0x103c0e641ab8c5a 0x9462588102839b 0xc0407585a70e65) (w 0x2441a4808884a7 0x214c358848904a6 0x1fc23e823b0336 0x1d7a129c2270fae)) (q (w 0x61423e80530eea 0x89c08f803b030e 0x5d441881848077 0xec3a3405380be) (w 0x8f412987a100a6 0x1bb411d842b046e 0xec05f80368077 0x1c4a01bc237000a))) (q (q (w 0x1bb42a481050b96 0x1d4401b85a100fa 0x83c10a803b0206 0x1c8a029c2270336) (w 0x1f43ac805305c6 0x120c24480370b42 0xbf40ae873280a7 0x89c01d8053006e)) (q (w 0x15c07240378476 0x14e11c81028077 0x4d40d081f30071 0x2fe11381648073) (w 0x40a09ac3310205 0x12b4081415d8352 0x5d63d0810282cb 0x9aa0d4c4a90205)))) (q (q (q (w 0x126419f4239844e 0x956264810284a7 0x40a12dc22709d5 0xcdc081425d865a) (w 0x9a6253810284c3 0x40a135c2270a01 0x89c13341b38366 0x226113808884cf)) (q (w 0x20d2137c8510205 0x89c056427f844e 0x83e113820e815b 0x40a076c22701d9) (w 0x89c10f428985ce 0x7ee11381fa843f 0x152a146c5550205 0x11ac081428f8932))) (q (q (w 0xa8624c82fc8527 0x40a151c4cf0205 0x89c08742a98bb6 0xace2328102821f) (w 0x40a08cc2270231 0x6e408142b58fb6 0xae640381028373 0x40a091c2270245)) (q (w 0xa6c08142bb901e 0xafe3c481028537 0x1312161c6dd0205 0x89c0ab42c5844e) (w 0x57e113815e82af 0xb52165c4310205 0x89c03342cd8932 0x70611381c080cf)))))))) (q (q (q (q (q (q (q (w 0x3d2131c49904c5 0x89c0c540f58932 0x1e603c81028317 0x152000c0010205) (w 0x12641384055844e 0xa2e24c828a84e3 0x40a0efc1df0205 0x89c30e412d825a)) (q (w 0x65e113819685a3 0x2e209ec2270279 0x89c01f40b9844e 0x1c624c8070807f) (w 0x10216ac49906bd 0x89c12440418932 0x11611380448493 0x40a114c2290205))) (q (q (w 0x89c42041bf837e 0x35611380d485af 0xb6a04ec09d0205 0x89c03542d9844e) (w 0x5e624c817880d7 0x6da060c0c10205 0x89c0f041b78932 0x126024810283c3)) (q (w 0x1b0a081c1390205 0x2640c141398f3a 0x60e02f805b0cce 0x314132827f0ad5) (w 0x181404c80e501d2 0x7c412781b1031e 0x89c13e80e4844f 0x63c12742278132)))) (q (q (q (w 0x60c0f886050362 0x10a0c1c22700ae 0x1cb440482238446 0x89e06680af0e2e) (w 0x6ec13482310221 0x12242ee829b0546 0x1942088c25d02fe 0x74411381110b86)) (q (w 0xdec08f84830912 0x143c882d50632 0xa409585f1019a 0x11f42cf40298006) (w 0x8bc10341118912 0x47e0f684cb0392 0x8bc095c2250309 0xaf4129829a82ff))) (q (q (w 0xc3e48173000e 0x1140de4173800a 0x5ce0a581730b86 0x8b40b9802d0291) (w 0xd24095817b02a6 0x74421e811f0426 0x1224243847d0bba 0xa42f880cd0906)) (q (w 0x17c050811101d6 0x13b40ca8372823f 0x52427880268257 0xbd415a812b0082) (w 0xc6402a4027800a 0x19441bd857f06e6 0x120c23e85c3037a 0xa9c01340558912))))) (q (q (q (q (w 0x1040038379005a 0x15417a82b5055a 0x52c0bd8153045a 0x11f42ee80af000a) (w 0x9e24484870906 0x6440e3829f000d 0x9c0c282330bce 0x11f42f880cd03a2)) (q (w 0x17c0858029090e 0x28408880eb023e 0x1c2c084f4804f 0x179c0c881c7039a) (w 0x42c013822f030a 0xa4243847d0be2 0x17c050811101d6 0x7c40bf4007823e))) (q (q (w 0xa400381ed0996 0x1e02f80a10be2 0x9e1598203046d 0x88a014c8090289) (w 0xb3c05782510632 0x120c2de87d30cba 0x1c07e80ff0912 0xb5a016c0c50192)) (q (w 0x51c230804183ee 0x33424480f50146 0x314064823d005a 0x3f41198487000e) (w 0x32400380c50406 0x172c0208146805b 0xb413c8233047a 0x314064833308c2)))) (q (q (q (w 0x7dc0444055800e 0x172c050c07f028e 0xb413c80550336 0x314064833308c2) (w 0x16e41554055800e 0x12c06980890b36 0x94403f814703ee 0x1540a5822f0fb2)) (q (w 0x16f43e9865d015e 0x9e407f84890906 0x3241998461005a 0x15a2016c007018a) (w 0x52c09e83fb090e 0x75401682cf00e2 0x15600384890cba 0x154331806300e1))) (q (q (w 0x1560ea802d000e 0x66c07e80a10fb1 0x94413c80fa80c7 0xb402a80630476) (w 0x16f202ac00701fe 0x15600380550906 0x18e0c085fb0b95 0xb402a809b01ca)) (q (w 0xccc32a4055800e 0x39400380628113 0xb5a031c02d0136 0x18c044409b847a) (w 0x40a02ac00700aa 0x202c06d81070a12 0xa8402d8007026a 0x56411b823b0152)))))) (q (q (q (q (q (w 0x442031c02d00aa 0x8ec02d810701d2 0x1540548159046e 0x13a003c007005a) (w 0x177400685b7025a 0x24400784890376 0x8f4031842b0542 0x95c05487d700b6)) (q (w 0x1540ac8237000e 0x1f5407c4007805a 0x167a006c5f10fb2 0x59c300402d81d6) (w 0x156084819e809f 0x83a031c31505b9 0x10ba00bc0170b22 0x14cc2e685b303ae))) (q (q (w 0x2260f981f50a86 0x76a048c7c304c9 0xaea00dc1dd0036 0xa340ce807900ea) (w 0xc741a5811880eb 0x28606482a080f3 0x1cca054c68f0de9 0x7e413340db908a)) (q (w 0x3ee13d804a81f3 0x3f636a87bf0349 0x3fe0fc83810325 0x113a052c0a502f1) (w 0x1d0439482f10912 0xd4405a41038682 0x1dc22e833b050e 0xc6403f80fa816b)))) (q (q (q (w 0x42e08182888213 0x1862012c1030049 0x40c11441118206 0x4ae08181be823f) (w 0x20ca03ac10300e9 0x3f416b82850696 0x9403040fd854a 0x162a012c10d040a)) (q (w 0xe612280ef0072 0x74a081c47d0d05 0x16e4208848f0906 0x9b410780d30b56) (w 0x1b8c36d868304e6 0x40e34184870206 0x9601280dd0221 0x15fc0f483c705c1))) (q (q (w 0x68c15c40dd8ca2 0x40c031410d8596 0x1d7c0f386c280c7 0x1cba096c7610d5e) (w 0x2d40ef41478f32 0x1440328238816b 0x15bc0698585059e 0xd42ca4065855e)) (q (w 0xb241c880510086 0x73c38640358206 0x14609c82d68087 0x8420a4c7c505e1) (w 0xbc403e800b018e 0x4c2a4814882cf 0x59c06380050016 0x56e0ad82f08293))))) (q (q (q (q (w 0xce08781d90065 0x2c17883fd05c5 0x8aa0b3c0c7034e 0x69c2cf417381d2) (w 0x5e401d82f082f3 0x524063816700ee 0x59e0d3802c8293 0x264178803b0b3d)) (q (w 0x192a01dc1a7018e 0x1abc0fb82d105be 0x15ac0b3862d0076 0x52436181a704fe) (w 0x50c29e81508077 0xbc43e2802c8287 0xec0a34149810e 0x1420a3c149016e))) (q (q (w 0x4e4328827f0286 0x1b0c32581470e5e 0x5240578247016e 0x40c39f8671000a) (w 0x25e3cc8096816f 0x48a04ec4810139 0x4e405882d10f2e 0x9fc2b582190c96)) (q (w 0x48e0fb82d08163 0x25e397804d012d 0x4e60d381730dfd 0x1c8409c80990161) (w 0x15ac09140b18076 0x192c05b862d04fe 0x2c605886af0272 0x1b0c091c00705e1)))) (q (q (q (w 0x8343cc41398162 0x50e2fc86510ec2 0x1b0c01d8721035a 0x4e4026872f0162) (w 0x5d40a14147816e 0x1340a381ab002e 0x1439781390e22 0xec390800b0026)) (q (w 0x2e05886c3016e 0x1f1a01dc1030ae9 0x40c29540b18206 0x4e60818672816f) (w 0x57a0a1c103104d 0x40c03941478206 0x35608180d480e7 0x4a2035c10300d5))) (q (q (w 0x40c43741298206 0x4a620181288207 0xaa003c0070125 0x1e4a015c5d30352) (w 0x56417840938442 0x26404e80528293 0x266169814e80a7 0x9043c682150111)) (q (w 0x34c10781b107f6 0x1d5414084c7050a 0x14c204ec6710e7e 0x7f401040b7816e) (w 0xf0402e414f8c5a 0x50e0a1810080bb 0x1d9a0a8c1eb02ad 0x31c1dd40238046))))))) (q (q (q (q (q (q (w 0x54e0a982f0818f 0x992021c2990085 0x914020415783e2 0x1a9c10f86aa82bf) (w 0x17432841738d46 0x5e61ee864280bb 0xc2406c85890161 0x19442c882e9079a)) (q (w 0x5c03440b1841e 0x5cc10780810b22 0x1a607f8720802f 0x16840ac80d1006d) (w 0x9fc2b5803881a3 0x3f201cc1a50abe 0x1cd439680d9848a 0x56633287270e5e))) (q (q (w 0x5ce18680b90e05 0xb4200dc5470035 0x64c35c417b8402 0x6a0bbc6c702ee) (w 0x6e120823f031a 0x5ce05c81730ebd 0x8a00dc01b01f1 0x1c5a0bfc1e503f2)) (q (w 0x7e400d418585b2 0x19a435581a10502 0x9fc2b5874d0e6e 0x111a00dc20f0a6a) (w 0x10ba0c8c14d08c6 0x14cc2dd85d10436 0x83c10a823f0482 0x5340b684468327)))) (q (q (q (w 0x4dc0988092829b 0xfec16b81b10326 0x14cc2e882c48127 0x101c202826a8263) (w 0x7d40c68238826f 0x4741b581ec82db 0x30409581df0412 0x65610482cc8327)) (q (w 0x13ca01ec03d03bd 0x954085816f82de 0x534044410b826a 0x1d6a044c3fb0126) (w 0x27201cc73b0072 0xa7428640898112 0x12942598319118a 0x4fc33e40938942))) (q (q (w 0x3ce07980f70cda 0x11207bc1210afd 0x3ac2fe402d805a 0xe0407b82e0808b) (w 0x36e0b981e901b6 0xf141e183150039 0x1bfc38183fb084a 0x16ac37d86f70de6)) (q (w 0x17e4058401d841e 0xad40da81de8163 0xc641df813c81ef 0x4861078215094a) (w 0xbc2049c1a10125 0x494178411d823a 0x17e02f82f0824b 0xbc2093c12705e1))))) (q (q (q (q (w 0x15c178405b80b6 0x4f60c082f080af 0xbc209fc17d05e1 0x1c178417d8542) (w 0x6062db82f0800f 0xbc20cec1b905e1 0x178c178419f8996 0x6a629682f08347)) (q (w 0xbc20d5c7a505e1 0x55417841ad8f72 0x6d63eb82f082ab 0xbc2045c08b05e1) (w 0x1bc1784107820e 0x30e06182f080df 0xbc2046c08d05e1 0xdc17841b98be2))) (q (q (w 0x6ee10182f0806f 0xbc2006c00d05e1 0x60c1784027804e 0x28605082f08307) (w 0xbc2068c0d105e1 0x64c1784195832a 0xf601e82f08327 0x167a052c0a505e1)) (q (w 0x11445241bf80ae 0x8fc0984045862e 0xb5c2ea818d0312 0x4c60fc827f0502) (w 0x63620384010941 0x14ca0e3c49103c1 0x7ec1818241022a 0x15ac03581f70082)))) (q (q (q (w 0x634157855b04fe 0x1060d0820f042a 0x50a034c0690e45 0x6bc25e8191062a) (w 0x4560d381c280d7 0x24a0a1c8590e59 0x1d42049c20f042a 0xb4048401b8036)) (q (w 0xfec04983c107ba 0x15ac0ea81430036 0xa5408a81a704fe 0xd840e2878e8123) (w 0x5bc2e7811b085e 0x93415b837b0076 0xd1425983c10ca2 0x129425080930632))) (q (q (w 0x6942da82af0ab6 0x83c10a81a1031a 0x115a0c8c4dd09fa 0x13a0c8c19107f6) (w 0x5e4132824303e6 0x1cbc06f809307ba 0x13740a181910cca 0x63413f856b0122)) (q (w 0xa5410782150342 0x13e08a81a709fa 0x1b40c4823f016d 0x6c416b80f1022e) (w 0xabc2ad83030f1e 0x83c10a81a1031a 0x1b613f856b02da 0x1db200ec30d0039)))))) (q (q (q (q (q (w 0x1e2a00ec01d01fe 0xa5c25c8309029a 0x743af809d0dfe 0x16d42d5802d005e) (w 0x12842528345034a 0x8540ea801b07f6 0x1b200ec1a1041e 0x1f0c39786f50132)) (q (w 0x6c1fd84a5003a 0x83c10a81d50286 0x6e0d081a50b6a 0x1c7c0208073025d) (w 0x19b43aa86fd0e96 0x8540d0818d0e5a 0xb7c31e401d841e 0x63432d86f300e6))) (q (q (w 0x684186820f042a 0x19c4044874c805f 0x6340d285b50b56 0x10610782150342) (w 0x12cc036825f02dd 0x128404c811b0632 0x1c5c06f8105094a 0x104017872b0dea)) (q (w 0x13c00d84dd003a 0x8540ea84fd034e 0xa540d285b5041e 0x54200dc1150342) (w 0xee200ec0af017a 0xbe25282c70782 0x1284186806b0e09 0x6340d285b507f6)))) (q (q (q (w 0x5b410782150342 0x3cc22b827f0ad6 0xadc06a40418072 0x7d429983450f16) (w 0xc1425284a103e6 0x1bfc1fd80ef029a 0x19c43a68761013a 0x9fc2d1856b0082)) (q (w 0x8540c681a50b6a 0x6840d38039041e 0x10608a82950036 0x37c0a2802f0331) (w 0x7402080950e6a 0x6942da820f042a 0x6c08a81a1052a 0xe40208028803b))) (q (q (w 0x45400d801d034e 0xa0c14a81a50b6a 0x1ae402281768037 0x3dc0e582ac803b) (w 0x6c14a81d5056a 0x1b0c00e80298166 0xd1c261402f83aa 0x40a01cc1710ca2)) (q (w 0x208c2e88039062a 0x7426e80fd0496 0x5b435d86570d72 0x6c0ea827f0ad6) (w 0x1b04361802f0d92 0x1094098401d852a 0x63c30486070bee 0x19140a3402f8502))))) (q (q (q (q (w 0x3a432386430b8e 0x7e4168802f01d6 0x69c3b7827f0ad6 0xbe00d801d09fa) (w 0x182c18481410f15 0x1c8437f83c50786 0x1d40d3802d01d2 0x14439785d30036)) (q (w 0xa040b481d503ca 0x15ac3af80f9047e 0xbc00e829504fe 0xba41a58138805b) (w 0xa4405c887f015a 0x5a411f802d0236 0x1d7c0f2828101f2 0xbc338874d0e5e))) (q (q (w 0x168c2b5801d03aa 0xa4141827f0baa 0x1d243d781308053 0x6c0bf802301de) (w 0x9fc2b5812d01e6 0xa400e829503aa 0x69c43340238506 0x71a016c0290ec2)) (q (w 0x4dc26384dd01e6 0xbe122827f0bc2 0x7cc01781670c59 0xa400d815f05ae) (w 0xb41228023052a 0x7400d8159003a 0x8c26e82950052 0xe0402e401b8682)))) (q (q (q (w 0x8e2cd81c0803b 0x302014c261018d 0xbb2016c4590b2e 0xa3a017c1a70036) (w 0x19c0028125013e 0xe9a017c02f0506 0xf5201cc1a70036 0x167c38281af01d2)) (q (w 0x1060d3830d111e 0x28c07180cb0019 0x1ec0df8550801b 0x160c131800d01ea) (w 0xe405180a5034e 0x4cc08040458506 0x1e4031803b0362 0x2a430f865103f6))) (q (q (w 0x15406b816301d6 0x167c18a83130082 0x196c37b86fb07f6 0xa0c0ca86b50dfa) (w 0x16ac13f856b0072 0xa54022811b041e 0xbe186802f034e 0xa3c093800d01e9)) (q (w 0x360d380a50146 0x1fc047804d032d 0x43c089828f0077 0x1d340fe82950eaa) (w 0x3408d81a70dfe 0xa0c01c802f0016 0x1aa40c1800c805f 0x80412d400d8036))))))))) (q (q (q (q (q (q (q (w 0x181407586310c4a 0x11639983110eee 0x9fc2ea86f50506 0x69c397800d0236) (w 0x55c27d404f805e 0x124c263405180b2 0xc641b680510e6a 0x65c07d871706f6)) (q (w 0xa3c138807f04b2 0x43c20881130846 0x1ae4395829901be 0x9fc2b581a70dea) (w 0x83c2d5804b0b26 0xa0c396801b0d52 0x46c0278183052a 0xbc354872f001a))) (q (q (w 0x20ac316400d8036 0x167c07480eb0f3a 0x1b0c3af827f0ad6 0x5840c0402f834e) (w 0x5740038821042e 0x6e414a819f0352 0x14c033800300be 0x1e141835d0742)) (q (w 0xd741d0810b0081 0x69c0068039000e 0x1542e98192809f 0x40208051852a) (w 0xe40d38007009e 0xac0cf4007801a 0x10ec2c182a9052a 0xa0c003402b826a)))) (q (q (q (w 0x69c00e876c800f 0x7ac05e80da809f 0x9fc16b804f0b46 0x17c0d480e503e2) (w 0xc0028009013e 0x1c08d81a700ce 0x22a027c2830072 0x82409583dd0766)) (q (w 0x14e12a81ab0416 0x78c08682c10255 0x1f40168053011e 0x15401e85d302ca) (w 0x10401ec29504aa 0x340038039009e 0xbe01780078506 0x192c05780230031))) (q (q (w 0x167c02b80e90aa2 0x1441678761048a 0x28c01580010e42 0x4a40b540198dfe) (w 0xdf407783050416 0x2c43c6856f009a 0xec06982af0ec2 0x6408d803d03fa)) (q (w 0x1bfc361873f0e9a 0xbc006801b0d5e 0x1c14a8755034e 0x5ec31240078506) (w 0x181407480eb0c86 0x1ccc157856f0622 0x660d386f50d72 0x1cd406c82950e59))))) (q (q (q (q (w 0x199439386b9007a 0x1aa4006801909ba 0x8e003872f0036 0x202407682df0c85) (w 0x1cd414a872d012a 0x6000871700a2 0x8c00080a30055 0x69c39786b90032)) (q (w 0x3400d80070d52 0x199a000c3410506 0x96431440078276 0x1892006c61f0c46) (w 0xb40ef401981d6 0x5f40db82e28037 0x8e000842b0476 0x2015c15b0001))) (q (q (w 0x334000402d82ea 0xe60648000805f 0x201dc0bb0001 0x8dc000403d818a) (w 0x13611a80008083 0x2027c1530001 0x6cc00040518292 0x15612b800080a7)) (q (w 0x202cc7d30001 0x1f3c000405d84de 0x1ae149800080c7 0x2036c1ad0001) (w 0x6d4000407382aa 0x1ee352800080eb 0x203ec0cf0001 0x30c000406f80de)))) (q (q (q (w 0x18603080008113 0x2018c0310001 0x124000407180e2 0xde01b80008093) (w 0x2045c5610001 0x9c000408f8376 0x2460918000804f 0x2049c0a10001)) (q (w 0x9400040958ed2 0x2662a28000804b 0x182000c0d10001 0xb5a04ec209023a) (w 0x1c2d040a18f86 0x52c01581bc800f 0x44410280608057 0x27604e804f027e))) (q (q (w 0x28e0278025011d 0xa2c052c13d01c1 0xbc0d382e30046 0x2a604882950126) (w 0x1bfa056c3c90439 0x3fc0348457043e 0xd043b682ed0702 0xca034c0910236)) (q (w 0x1bd414c81050642 0x1aa439587170e5a 0x83c2c8821500d2 0x2a414a811b034e) (w 0x222c00e40698122 0x234000401d8e06 0xbc04883810d0a 0x4407f81fc8003)))))) (q (q (q (q (q (w 0xeec00083190ede 0xbb40b983c10052 0xbc048811b0682 0x83c13f85910b46) (w 0x1892000c069034e 0x8f40108027011a 0x46c10780a10b22 0x1ccc35480690122)) (q (w 0x1cac37a82990023 0x24408d81a70002 0x26c0264001805e 0x3941a480bf0336) (w 0x2a014c05f011a 0x23c00e830d0682 0x69c048811b0052 0x1361a082ec803b))) (q (q (w 0x9c01b823d01f1 0x15ac0348029003a 0x760d3804d04fe 0xd0407580ff029d) (w 0x12c2c983810492 0xde1e483f28053 0x1c8c3ac87030c9a 0x74057803b0052)) (q (w 0x46c025859b009a 0xa540d380010122 0x18140108018803b 0xa6402580650b26) (w 0x1ccc39686f50f86 0x74354872b0e2e 0x69c00080910236 0xd0406d4019852a)))) (q (q (q (w 0x6413f85a30236 0x604881a70002 0xa641d8803b0021 0x1cac37a80a10e6a) (w 0x46c0d380190002 0x175402240018122 0x1bd413f80910e12 0x69c1a0806f00ce)) (q (w 0x392008c0010112 0x660c5809f00be 0x1c1c37880370c7d 0x2b431e401d8e1e) (w 0xd0403740218de6 0x166c00e8021061a 0x49402e82950096 0xe401e8007013e))) (q (q (w 0x24400c80af0076 0x137c08c4007834e 0x1e34190821f0822 0x1cb4069804907f6) (w 0x1cac14c87170ba6 0x1ccc37a82950e12 0x24400881a7000e 0x29417140018002)) (q (w 0xbc0118093011e 0x41a003c1a7052a 0x22c07380ab057e 0xfc04780a706f6) (w 0x46c031807f00fa 0x4601780270122 0xb4130808f0115 0x1c008805b05c6))))) (q (q (q (q (w 0x69c14a802f0002 0xfc021868e800f 0xc6403f811b01f6 0x17c04682e300c6) (w 0x69c14a80070006 0xca003c02f0122 0x52c09082e30632 0xbc01180df0126)) (q (w 0x1bd414c872d0d52 0x12c2c9872b0236 0xdec0f740118122 0x77c02a8319023e) (w 0x3f439a401980d6 0x9c397823d0032 0x12c2c980110682 0xbc08d800109ba))) (q (q (w 0x1bd433287270e56 0x69c14a872d0ba6 0x18a008c0070122 0xc02f82e30212) (w 0xa5437a82990022 0xbc003872b034e 0x5a001c0910236 0xd042cf40078706)) (q (w 0x460d380e500ae 0x34043808f00e1 0x46c003801100fe 0x69c048804b0b26) (w 0xa9446140118006 0x594158800b0966 0xb402b82b50586 0xd04048807501ca)))) (q (q (q (w 0x41a005c027047a 0xb0c016805b01ce 0x5e0488087011e 0x29c029807704a1) (w 0x9c00580b5002e 0x24400080110682 0xc0d382950ba6 0x1e003800c8017)) (q (w 0xd0400d804701b9 0x234072807f000e 0x2c2c9800500be 0x69c14a85d30096) (w 0xc048811b0002 0x1642bd801e800b 0xf401c803b015e 0x3ac1868096800f))) (q (q (w 0xd0413f85a30b3e 0x69c01d80af0042 0x24408d8003000a 0x167c07580468017) (w 0xd0400d85c30ca2 0x414a85d30016 0xf401d80030122 0x6a002c1a7000a)) (q (w 0xd2005c2950ba6 0x20404182b700f2 0x7fc2c3859b010a 0x1cb402580df01f6) (w 0x1aa414a8321043e 0xa6438b86650e4e 0x672006c72b0dea 0x3412a800b00a6))))))) (q (q (q (q (w 0x46c0018005034e 0x2e00084dd0122 0x104396823d01f9 0x1cbc3328727052a) (w 0x46c00683410056 0x69c00084dd0122 0xc002800b0e6a 0x170c14a8184801b)) (q (w 0x2c00680af0076 0xe0018005034e 0x14404e852100c5 0xc403a8094800b) (w 0x1604480050116 0x68c051809901c9 0x7c40c7807b00c2 0xd0403782d7050a))) (q (q (w 0x1cc02780248017 0x4005823d0082 0x1ec0d4400b8006 0x17c003865e801b) (w 0x166c11e818700da 0x24402582d70362 0x1e0f8803d0072 0x28c00380b30091)) (q (w 0x2c01c803d001a 0x400180050122 0xe00480018506 0x2002c2750001) (w 0x4c0004007801e 0x2e13b80008013 0x1b342bc830d0dad 0x1c00080030012)))) (q (w 0x1442580078682 0x11ec37240058016 0x1b5c0028015062e 0x18001000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h32 h40 h55 h59 h61 h79 h80 h95 h111 h112 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨Z522,(R u98 Z1731 98),(R u127 (R u119 Z2846 119) 127),(R Z4018 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1997,(R Z3199 u61 61),Z4111⟩,⟨(R u119 Z1171 119),Z2229,Z3661,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),Z3929⟩,⟨(R u79 Z556 79),Z1768,(R (R Z2934 u59 59) u61 61),Z4037⟩,⟨Z951,Z2076,(R u63 Z3269 63),Z4129⟩,⟨Z1248,Z2276,Z3756,Z1248⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1502 32),Z2700,Z3951⟩,⟨Z652,(R u98 Z1839 98),Z2978,Z4060⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3488,Z4146⟩,⟨(R u18 Z1299 18),Z2329,Z3829,(R u18 Z1299 18)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1552 u96 96),Z2761,Z3997⟩,⟨(R u80 (R u79 Z752 79) 80),Z1898,Z3087,Z4094⟩,⟨Z1074,Z2174,Z3593,Z4164⟩,⟨Z1369,Z2375,Z3873,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1429,(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨Z541,(R u98 Z1737 98),(R u127 (R u119 Z2852 119) 127),(R Z4023 u23 23)⟩,⟨(R u82 Z907 82),(R u40 Z2016 40),Z3222,(R Z4115 u112 112)⟩,⟨(R u32 Z1197 32),Z2236,Z3697,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1478,Z2655,Z3934⟩,⟨Z565,Z1789,Z2958,(R Z4041 u112 112)⟩,⟨Z963,Z2089,(R u63 (R u32 Z3274 32) 63),(R Z4134 u112 112)⟩,⟨Z1265,(R Z2297 u61 61),Z3764,Z1265⟩⟩,⟨⟨Z276,Z1510,(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨(R u79 Z658 79),Z1854,Z2992,Z4064⟩,⟨Z1021,(R u34 Z2132 34),Z3496,Z4151⟩,⟨(R u82 Z1316 82),Z2333,Z3840,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z402 u104 104),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2768,Z4005⟩,⟨(R u80 (R u79 Z805 79) 80),(R u40 (R u34 Z1916 34) 40),(R Z3094 u59 59),Z4098⟩,⟨(R u18 Z1087 18),(R Z2196 u59 59),Z3613,(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2379 u112 112),Z3881,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1441 u96 96),(R (R Z2615 u55 55) u59 59),Z3917⟩,⟨(R u79 Z545 79),(R u98 (R Z1745 u66 66) 98),(R u40 Z2875 40),(R Z4027 u23 23)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 Z2021 40),(R (R Z3226 u125 125) u128 128),Z4120⟩,⟨Z1211,Z2249,Z3719,Z1211⟩⟩,⟨⟨(R Z191 u66 66),(R Z1494 u95 95),Z2678,Z3938⟩,⟨Z628,Z1795,(R (R Z2964 u123 123) u125 125),Z4048⟩,⟨(R u18 Z971 18),Z2102,Z3327,(R Z4138 u112 112)⟩,⟨Z1277,Z2307,Z3799,Z1277⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1516 32),(R u119 Z2730 119),(R Z3981 u23 23)⟩,⟨Z664,Z1867,Z3003,Z4082⟩,⟨(R Z1046 u23 23),(R u98 Z2151 98),Z3553,Z4156⟩,⟨(R u82 Z1329 82),Z2343,Z3849,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),Z2788,Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3113,Z4103⟩,⟨(R u82 Z1107 82),(R (R Z2217 u111 111) u123 123),Z3620,(R u82 Z1107 82)⟩,⟨Z1394,(R u63 Z2394 63),Z3885,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1447,(R u119 Z2621 119),Z3923⟩,⟨(R u79 Z550 79),Z1763,Z2912,(R Z4031 u23 23)⟩,⟨(R Z938 u23 23),Z2064,(R u63 Z3265 63),Z4125⟩,⟨(R Z1230 u96 96),Z2258,Z3735,(R Z1230 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1498 u125 125),Z2691,Z3945⟩,⟨(R u79 Z646 79),(R u40 (R u34 Z1811 34) 40),Z2969,(R Z4056 u112 112)⟩,⟨(R u18 Z985 18),Z2111,Z3339,Z4142⟩,⟨Z1286,(R Z2324 u111 111),Z3806,Z1286⟩⟩,⟨⟨(R u79 Z335 79),Z1536,Z2753,Z3992⟩,⟨(R u80 Z701 80),Z1880,Z3016,Z4090⟩,⟨Z1063,(R u98 Z2160 98),Z3577,Z4160⟩,⟨Z1355,Z2361,Z3861,Z1355⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R u65 Z1694 65) 98),(R u127 (R u119 Z2837 119) 127),Z4013⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,(R Z3121 u123 123),Z4107⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3637,(R u82 Z1120 82)⟩,⟨(R u32 Z1401 32),(R Z2458 u16 16),Z3899,(R u32 Z1401 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1423,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z528,(R u98 Z1732 98),(R u127 (R u119 Z2847 119) 127),(R Z4020 u23 23)⟩,⟨(R u82 Z901 82),(R (R Z2006 u104 104) u111 111),(R Z3200 u61 61),Z4112⟩,⟨(R u119 Z1174 119),Z2230,Z3665,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1470 u31 31) u61 61),Z2647,Z3930⟩,⟨(R u79 Z557 79),Z1777,(R (R Z2935 u59 59) u61 61),Z4038⟩,⟨Z952,Z2077,(R u63 Z3270 63),Z4131⟩,⟨Z1251,Z2281,Z3758,Z1251⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1503 32),Z2706,(R Z3952 u112 112)⟩,⟨Z654,(R u98 Z1840 98),Z2989,Z4061⟩,⟨(R u82 Z1010 82),(R u34 Z2122 34),Z3491,Z4148⟩,⟨(R u18 Z1302 18),Z2330,Z3830,(R u18 Z1302 18)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1617 32),Z2762,Z3998⟩,⟨(R u80 (R u79 Z755 79) 80),Z1901,Z3091,Z4095⟩,⟨Z1076,(R Z2191 u59 59),Z3594,Z4165⟩,⟨Z1370,(R Z2376 u112 112),Z3874,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1430,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z542,(R u98 Z1739 98),(R u119 Z2855 119),(R Z4024 u23 23)⟩,⟨(R u82 Z909 82),(R u40 Z2017 40),Z3223,Z4117⟩,⟨(R u32 Z1199 32),Z2240,Z3703,(R u32 Z1199 32)⟩⟩,⟨⟨Z139,Z1479,Z2656,Z3935⟩,⟨(R u80 Z597 80),Z1790,(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨Z966,Z2091,Z3317,(R Z4135 u112 112)⟩,⟨Z1268,(R Z2299 u61 61),Z3787,Z1268⟩⟩,⟨⟨Z281,(R u32 Z1513 32),(R (R Z2726 u55 55) u61 61),Z3957⟩,⟨(R u79 Z659 79),Z1855,Z2995,Z4079⟩,⟨Z1023,(R u34 Z2134 34),Z3498,Z4153⟩,⟨(R u82 Z1319 82),Z2339,Z3841,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z415 1),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2779,Z4006⟩,⟨(R u80 (R u79 Z808 79) 80),(R u40 (R u34 Z1917 34) 40),(R Z3096 u59 59),Z4099⟩,⟨(R u18 Z1088 18),Z2200,Z3614,(R u18 Z1088 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),Z3882,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1443 u96 96),(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z546,Z1746,(R u40 Z2878 40),(R Z4028 u23 23)⟩,⟨Z917,(R u40 Z2025 40),(R (R Z3227 u125 125) u128 128),Z4122⟩,⟨Z1214,Z2252,Z3722,Z1214⟩⟩,⟨⟨Z194,(R (R Z1495 u95 95) u125 125),Z2681,Z3939⟩,⟨Z637,Z1799,Z2965,Z4052⟩,⟨(R u18 Z972 18),Z2103,Z3328,(R Z4139 u112 112)⟩,⟨Z1280,Z2309,Z3800,Z1280⟩⟩,⟨⟨Z332,Z1533,Z2733,(R Z3982 u23 23)⟩,⟨Z669,Z1868,Z3004,Z4083⟩,⟨Z1051,(R u98 Z2154 98),Z3572,Z4157⟩,⟨(R u82 Z1332 82),Z2344,Z3854,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),Z2793,Z4010⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4104⟩,⟨(R u82 Z1109 82),(R (R Z2219 u111 111) u123 123),Z3632,(R u82 Z1109 82)⟩,⟨(R u32 Z1395 32),(R u63 Z2396 63),Z3886,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1452,Z2623,Z3924⟩,⟨(R u79 Z551 79),Z1764,Z2921,(R Z4032 u23 23)⟩,⟨(R Z940 u23 23),Z2065,(R u63 Z3266 63),Z4126⟩,⟨Z1235,Z2259,Z3739,Z1235⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),Z2693,Z3948⟩,⟨(R u79 Z647 79),(R u34 Z1813 34),Z2971,Z4057⟩,⟨(R u82 Z998 82),Z2112,Z3341,Z4143⟩,⟨Z1288,(R (R Z2325 u111 111) u125 125),Z3817,Z1288⟩⟩,⟨⟨(R u79 Z340 79),Z1545,Z2755,Z3993⟩,⟨(R u80 Z713 80),Z1887,Z3017,Z4091⟩,⟨Z1064,(R u98 Z2163 98),Z3579,Z4161⟩,⟨(R (R Z1363 u31 31) u59 59),Z2363,Z3864,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R u65 Z1695 65) 98),(R u127 (R u119 Z2840 119) 127),Z4014⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z1959 40),(R (R Z3122 u123 123) u128 128),Z4108⟩,⟨(R u119 Z1159 119),Z2223,Z3639,(R u119 Z1159 119)⟩,⟨(R u32 Z1406 32),Z2499,(R Z3900 u23 23),(R u32 Z1406 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1424,(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨Z532,(R u98 Z1735 98),(R u127 (R u119 Z2849 119) 127),(R Z4021 u23 23)⟩,⟨(R u82 Z903 82),(R u40 Z2013 40),(R Z3201 u61 61),Z4113⟩,⟨(R Z1176 u95 95),Z2233,Z3684,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1471 u31 31) u61 61),Z2652,(R Z3931 u112 112)⟩,⟨Z558,Z1780,(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨Z960,Z2083,(R u63 (R u32 Z3271 32) 63),Z4132⟩,⟨Z1259,Z2283,Z3762,Z1259⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1504 32),(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨(R u79 Z656 79),(R u98 Z1841 98),Z2990,Z4062⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3493,Z4149⟩,⟨(R u18 Z1303 18),Z2331,Z3835,(R u18 Z1303 18)⟩⟩,⟨⟨(R u40 Z363 40),(R u32 (R Z1628 u31 31) 32),Z2763,(R Z3999 u112 112)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u40 (R u34 Z1906 34) 40),(R Z3092 u59 59),Z4096⟩,⟨(R u18 Z1077 18),(R Z2193 u59 59),Z3595,Z4166⟩,⟨Z1381,(R Z2377 u112 112),Z3875,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1436,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u79 Z543 79),(R u98 Z1740 98),Z2859,(R (R Z4025 u23 23) u112 112)⟩,⟨(R u82 Z910 82),(R u40 Z2019 40),(R (R Z3224 u125 125) u128 128),Z4118⟩,⟨(R u32 Z1200 32),Z2241,Z3706,(R u32 Z1200 32)⟩⟩,⟨⟨Z173,Z1481,Z2670,Z3936⟩,⟨(R u80 Z610 80),Z1792,(R (R Z2960 u123 123) u125 125),Z4045⟩,⟨Z967,Z2093,Z3318,(R Z4136 u112 112)⟩,⟨Z1273,(R Z2300 u61 61),Z3789,Z1273⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1514 32),(R u119 Z2727 119),Z3959⟩,⟨(R u79 Z660 79),Z1860,Z2997,Z4080⟩,⟨Z1032,(R u98 Z2145 98),Z3500,Z4154⟩,⟨(R u82 Z1323 82),Z2341,Z3847,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),Z2781,Z4007⟩,⟨(R u80 Z814 80),(R u40 (R u34 Z1918 34) 40),Z3111,Z4100⟩,⟨(R u18 Z1089 18),Z2205,Z3618,(R u18 Z1089 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2388 63),Z3883,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1445 u96 96),(R (R Z2619 u55 55) u59 59),Z3921⟩,⟨Z547,Z1752,(R Z2881 u55 55),(R Z4029 u23 23)⟩,⟨Z926,(R u40 Z2028 40),(R u63 Z3235 63),Z4123⟩,⟨Z1224,Z2253,Z3725,Z1224⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1496 u95 95) u125 125),Z2682,Z3942⟩,⟨Z638,(R u34 Z1802 34),Z2966,Z4053⟩,⟨(R u18 Z981 18),Z2106,Z3333,(R Z4140 u112 112)⟩,⟨Z1282,Z2320,Z3803,Z1282⟩⟩,⟨⟨Z333,Z1534,Z2745,Z3984⟩,⟨(R Z694 u16 16),Z1874,Z3013,Z4084⟩,⟨Z1057,(R u98 Z2157 98),Z3574,Z4158⟩,⟨Z1341,Z2345,Z3858,Z1341⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1689 65) 98),Z2802,Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),(R Z4105 u112 112)⟩,⟨(R u82 Z1113 82),(R Z2220 u123 123),Z3633,(R u82 Z1113 82)⟩,⟨(R u32 Z1399 32),(R u63 Z2399 63),Z3896,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1455,(R u119 Z2626 119),Z3927⟩,⟨Z554,Z1765,Z2932,(R Z4033 u23 23)⟩,⟨Z948,Z2067,(R u63 Z3267 63),Z4127⟩,⟨Z1236,(R Z2271 u112 112),Z3741,Z1236⟩⟩,⟨⟨(R u1 Z213 1),Z1500,Z2694,Z3949⟩,⟨(R u79 Z648 79),(R u98 Z1827 98),Z2972,Z4058⟩,⟨(R u82 Z1000 82),Z2114,Z3451,Z4144⟩,⟨(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3823,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z341 79),Z1546,Z2756,Z3994⟩,⟨Z722,Z1892,Z3071,Z4092⟩,⟨Z1069,Z2170,Z3589,Z4162⟩,⟨(R (R Z1364 u31 31) u59 59),Z2365,Z3866,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2841 119) 127),Z4015⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z1960 40),Z3177,Z4109⟩,⟨Z1167,Z2224,Z3641,Z1167⟩,⟨(R u32 Z1407 32),Z2537,Z3902,(R u32 Z1407 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1428,(R u34 (R u18 Z2561 18) 34),Z3910⟩,⟨(R u79 Z539 79),(R u98 Z1736 98),(R u127 (R u119 Z2850 119) 127),(R Z4022 u23 23)⟩,⟨(R u82 Z906 82),(R u40 Z2014 40),Z3220,Z4114⟩,⟨Z1182,Z2235,Z3686,Z1182⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1473 u31 31) u61 61),Z2654,Z3932⟩,⟨Z562,Z1781,Z2948,Z4040⟩,⟨Z961,Z2086,(R u63 (R u32 Z3273 32) 63),(R Z4133 u112 112)⟩,⟨Z1262,Z2285,Z3763,Z1262⟩⟩,⟨⟨(R u65 Z239 65),Z1507,(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨(R u79 Z657 79),Z1852,Z2991,Z4063⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3495,Z4150⟩,⟨(R u18 Z1306 18),Z2332,Z3837,(R u18 Z1306 18)⟩⟩,⟨⟨(R u40 Z369 40),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2767,(R Z4000 u112 112)⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1910 34),(R Z3093 u59 59),Z4097⟩,⟨(R u18 Z1081 18),(R Z2195 u59 59),Z3596,Z4167⟩,⟨(R Z1388 u95 95),(R Z2378 u112 112),Z3880,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1440,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u79 Z544 79),(R u98 Z1742 98),(R u40 Z2871 40),(R Z4026 u23 23)⟩,⟨(R u82 Z914 82),(R u40 Z2020 40),(R (R Z3225 u125 125) u128 128),Z4119⟩,⟨(R u32 Z1202 32),Z2242,Z3716,(R u32 Z1202 32)⟩⟩,⟨⟨Z174,Z1490,Z2673,Z3937⟩,⟨Z618,Z1794,(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨Z970,Z2096,Z3325,(R Z4137 u112 112)⟩,⟨Z1274,(R Z2302 u61 61),Z3794,Z1274⟩⟩,⟨⟨Z330,(R u32 Z1515 32),(R u119 Z2729 119),Z3960⟩,⟨Z663,Z1866,Z2998,Z4081⟩,⟨Z1043,(R u98 Z2148 98),Z3521,Z4155⟩,⟨(R u82 Z1325 82),Z2342,Z3848,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),Z2787,Z4008⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u34 Z1922 34),Z3112,Z4101⟩,⟨(R u18 Z1094 18),Z2211,Z3619,(R u18 Z1094 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),Z3884,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1446 u96 96),(R (R Z2620 u55 55) u59 59),(R Z3922 u23 23)⟩,⟨Z548,Z1754,(R (R Z2911 u104 104) u128 128),(R Z4030 u23 23)⟩,⟨Z937,(R u40 Z2031 40),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4124 u112 112)⟩,⟨Z1227,Z2257,Z3733,Z1227⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1497 u95 95) u125 125),Z2690,(R Z3943 u23 23)⟩,⟨(R u79 Z645 79),(R u40 (R u34 Z1810 34) 40),Z2968,Z4055⟩,⟨(R u18 Z983 18),Z2109,Z3335,Z4141⟩,⟨Z1285,(R (R Z2323 u111 111) u125 125),Z3805,Z1285⟩⟩,⟨⟨(R u79 Z334 79),Z1535,(R Z2751 u125 125),Z3985⟩,⟨(R Z695 u16 16),Z1875,Z3015,(R Z4086 u112 112)⟩,⟨Z1058,(R u98 Z2158 98),Z3575,Z4159⟩,⟨Z1343,Z2354,Z3860,Z1343⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u65 Z1692 65) 98),(R u127 (R u119 Z2834 119) 127),Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4106⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3635,(R u82 Z1115 82)⟩,⟨(R u32 Z1400 32),(R u40 Z2446 40),Z3898,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1464,(R u119 Z2632 119),Z3928⟩,⟨(R u79 Z555 79),Z1766,(R (R Z2933 u59 59) u61 61),Z4034⟩,⟨Z949,Z2070,(R u63 (R u32 Z3268 32) 63),Z4128⟩,⟨Z1239,(R Z2275 u112 112),Z3745,Z1239⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1501 32),Z2696,Z3950⟩,⟨Z650,(R u98 Z1828 98),Z2977,Z4059⟩,⟨(R u82 Z1007 82),Z2115,Z3452,Z4145⟩,⟨(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3826,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1547 u96 96),Z2757,Z3996⟩,⟨(R u80 (R u79 Z751 79) 80),Z1893,Z3085,Z4093⟩,⟨Z1072,Z2172,Z3591,Z4163⟩,⟨(R (R Z1366 u31 31) u59 59),Z2374,Z3868,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z512,(R u98 Z1730 98),(R u127 (R u119 Z2843 119) 127),(R Z4017 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),(R Z3198 u61 61),Z4110⟩,⟨(R u119 Z1168 119),Z2228,Z3644,(R u119 Z1168 119)⟩,⟨(R u32 Z1412 32),Z2539,Z3905,(R u32 Z1412 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
