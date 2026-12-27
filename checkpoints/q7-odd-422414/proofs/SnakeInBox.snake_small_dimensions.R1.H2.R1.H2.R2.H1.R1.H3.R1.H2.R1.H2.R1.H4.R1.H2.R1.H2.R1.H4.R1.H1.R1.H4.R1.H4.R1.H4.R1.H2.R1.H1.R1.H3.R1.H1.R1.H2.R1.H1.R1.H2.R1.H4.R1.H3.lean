import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 132506990739632) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 1876149) (lf 3359091) (lf 1876149) (lf 1876149)) (node (lf 101717040758936) (lf 1523894) (lf 101717040758936) (lf 101717040758936)) (lf 118211594469526)) (node (node (lf 47830433718279) (lf 208914994790460) (lf 47830433718279) (lf 47830433718279)) (node (lf 128654538801323) (lf 83572547584016) (lf 128654538801323) (lf 128654538801323)) (node (lf 11953940565911115726914) (lf 16107651184) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 1810525)) (node (node (lf 12550660251) (lf 3375425) (lf 12550660251) (lf 12550660251)) (node (lf 132503030849709) (lf 133051108442136) (lf 132503030849709) (lf 132503030849709)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (lf 893029)) (node (node (lf 6509830169) (lf 3539291) (lf 6509830169) (lf 6509830169)) (node (lf 12416622741) (lf 15436333158) (lf 12416622741) (lf 12416622741)) (lf 63228026216531) (lf 1049465172316979368))) (node (node (node (lf 113261375783055) (lf 1666395090623021106) (lf 113261375783055) (lf 113261375783055)) (node (lf 127005875314855) (lf 3252619) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816351084699) (lf 15033876576) (lf 102816351084699) (lf 102816351084699)) (lf 5973401625)) (node (node (lf 118208171548823) (lf 1966304) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992683) (lf 12214992912) (lf 12684992683) (lf 12684992683)) (node (lf 56630687948871) (lf 123159127523406) (lf 56630687948871) (lf 56630687948871)) (lf 6510321693)) (node (node (lf 1286173) (lf 3293509) (lf 1286173) (lf 1286173)) (node (lf 168228769128482) (lf 117658213859356) (lf 168228769128482) (lf 168228769128482)) (node (lf 7315496973) (lf 133055940280416) (lf 7315496973) (lf 7315496973)) (lf 2007269)) (node (node (lf 123705863954589) (lf 3440993) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107859607) (lf 1425443) (lf 101717107859607) (lf 101717107859607)) (lf 7852433429) (lf 129758144512170))) (node (node (node (lf 1466519) (lf 133605831098546) (lf 1466519) (lf 1466519)) (node (lf 15637749927) (lf 3449251) (lf 15637749927) (lf 15637749927)) (node (lf 103366643761306) (lf 1523779) (lf 103366643761306) (lf 103366643761306)) (lf 1558296054712647754)) (node (node (lf 118209782210711) (lf 3514795) (lf 118209782210711) (lf 118209782210711)) (node (lf 96218744414351) (lf 133050571571216) (lf 96218744414351) (lf 96218744414351)) (node (lf 126457663258823) (lf 123159664394326) (lf 126457663258823) (lf 126457663258823)) (lf 123709823844512)) (node (node (lf 87971601793174) (lf 3359063) (lf 87971601793174) (lf 87971601793174)) (node (lf 133603213631667) (lf 1523870) (lf 133603213631667) (lf 133603213631667)) (node (lf 13893189774) (lf 131957099724906) (lf 13893189774) (lf 13893189774)) (lf 128108608413863)) (node (node (lf 123705863905425) (lf 3359079) (lf 123705863905425) (lf 123705863905425)) (node (lf 101167352037526) (lf 1523886) (lf 101167352037526) (lf 101167352037526)) (lf 16443482325) (lf 7584194637))) (node (node (node (lf 1728691) (lf 134705476960436) (lf 1728691) (lf 1728691)) (node (lf 102816082665643) (lf 3416479) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399599773) (lf 15033909344) (lf 103916399599773) (lf 103916399599773)) (lf 120960977617098)) (node (node (lf 155033018785802) (lf 3522845) (lf 155033018785802) (lf 155033018785802)) (node (lf 96218677297294) (lf 12483493912) (lf 96218677297294) (lf 96218677297294)) (node (lf 15638012103) (lf 131955757547606) (lf 15638012103) (lf 15638012103)) (lf 128658297356515)) (node (node (lf 1318945) (lf 3359067) (lf 1318945) (lf 1318945)) (node (lf 7852171285) (lf 14631026778) (lf 7852171285) (lf 7852171285)) (lf 6510206993) (lf 1908841)) (node (node (lf 1417385) (lf 3391851) (lf 1417385) (lf 1417385)) (node (lf 466969) (lf 15033811040) (lf 466969) (lf 466969)) (lf 1540279456911376406) (lf 1080994217999302828)))) (node (node (node (node (lf 1171471) (lf 1990771) (lf 1171471) (lf 1171471)) (node (lf 125356406571176) (lf 3391859) (lf 125356406571176) (lf 125356406571176)) (node (lf 101716906541208) (lf 13825917006) (lf 101716906541208) (lf 101716906541208)) (lf 1777753)) (node (node (lf 10671562903) (lf 208914994659388) (lf 10671562903) (lf 10671562903)) (node (lf 128655344107691) (lf 85771570872336) (lf 128655344107691) (lf 128655344107691)) (node (lf 1745097) (lf 16241868914) (lf 1745097) (lf 1745097)) (lf 6510321755)) (node (node (lf 14698143899) (lf 3440961) (lf 14698143899) (lf 14698143899)) (node (lf 97318524493969) (lf 10604478492) (lf 97318524493969) (lf 97318524493969)) (node (lf 129207314800843) (lf 15369764960) (lf 129207314800843) (lf 129207314800843)) (lf 1876195)) (node (node (lf 6509830161) (lf 3318163) (lf 6509830161) (lf 6509830161)) (node (lf 16443187381) (lf 15704768618) (lf 16443187381) (lf 16443187381)) (lf 133605361377491) (lf 1080992018976014504))) (node (node (node (lf 1187857) (lf 134156727894194) (lf 1187857) (lf 1187857)) (node (lf 127005875364007) (lf 3375481) (lf 127005875364007) (lf 127005875364007)) (node (lf 846779546229620890) (lf 1876150) (lf 846779546229620890) (lf 846779546229620890)) (lf 6510288921)) (node (node (lf 12282224791) (lf 3227907) (lf 12282224791) (lf 12282224791)) (node (lf 12685025453) (lf 12483428368) (lf 12685025453) (lf 12685025453)) (node (lf 47834057990151) (lf 131955220676686) (lf 47834057990151) (lf 47834057990151)) (lf 123709890977949)) (node (node (lf 85837127663781805736280084) (lf 3342661) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816619602099) (lf 131951865233436) (lf 102816619602099) (lf 102816619602099)) (node (lf 15906480331) (lf 16108003440) (lf 15906480331) (lf 15906480331)) (lf 1612345848116297766)) (node (node (lf 88521357598865) (lf 3490145) (lf 88521357598865) (lf 88521357598865)) (node (lf 828762948696850582) (lf 1523747) (lf 828762948696850582) (lf 828762948696850582)) (lf 16443416787) (lf 129207784521898))) (node (node (node (lf 1728663) (lf 2007157) (lf 1728663) (lf 1728663)) (node (lf 12416589993) (lf 3506553) (lf 12416589993) (lf 12416589993)) (node (lf 102816283967642) (lf 13825949774) (lf 102816283967642) (lf 102816283967642)) (lf 1558296054712647706)) (node (node (lf 119309428072601) (lf 3547567) (lf 119309428072601) (lf 119309428072601)) (node (lf 96768768688294) (lf 10604445720) (lf 96768768688294) (lf 96768768688294)) (node (lf 126458200129735) (lf 15369683030) (lf 126458200129735) (lf 126458200129735)) (lf 1859683)) (node (node (lf 87971601793166) (lf 3408215) (lf 87971601793166) (lf 87971601793166)) (node (lf 16308953267) (lf 1294403) (lf 16308953267) (lf 16308953267)) (node (lf 13893157006) (lf 133057014022256) (lf 13893157006) (lf 13893157006)) (lf 127558852821158)) (node (node (lf 1008894837687255184) (lf 3408231) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 100617260679318) (lf 1425475) (lf 100617260679318) (lf 100617260679318)) (lf 48934106587207) (lf 7584194605))) (node (node (node (lf 945853788618670228) (lf 206715971502136) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 129204361732267) (lf 3441021) (lf 129204361732267) (lf 129204361732267)) (node (lf 103915929829532) (lf 1876154) (lf 103915929829532) (lf 103915929829532)) (lf 120960977617050)) (node (node (lf 10671595675) (lf 3309861) (lf 10671595675) (lf 10671595675)) (node (lf 1450033) (lf 117657945423896) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 133055269191766) (lf 1663051) (lf 1663051)) (lf 133056343867619)) (node (node (lf 2214830105) (lf 3391835) (lf 2214830105) (lf 2214830105)) (node (lf 12416622771) (lf 15033679968) (lf 12416622771) (lf 12416622771)) (lf 7583948817) (lf 7584161895)) (node (node (lf 1482921) (lf 3457387) (lf 1482921) (lf 1482921)) (node (lf 101717107974297) (lf 1876142) (lf 101717107974297) (lf 101717107974297)) (lf 1540278906820018198) (lf 1974385)))) (node (node (node (node (lf 96217938927759) (lf 1666395641519816786) (lf 96217938927759) (lf 96217938927759)) (node (lf 1368103) (lf 3473779) (lf 1368103) (lf 1368103)) (node (lf 103916399648939) (lf 14362787926) (lf 103916399648939) (lf 103916399648939)) (lf 6510288983)) (node (node (lf 12282175639) (lf 208914457788476) (lf 12282175639) (lf 12282175639)) (node (lf 7315234829) (lf 10604380176) (lf 7315234829) (lf 7315234829)) (node (lf 1876173) (lf 15435874371) (lf 1876173) (lf 1876173)) (lf 53332555816989)) (node (node (lf 120409073901723) (lf 3522881) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030849681) (lf 12215091228) (lf 132503030849681) (lf 132503030849681)) (node (lf 119860593524939) (lf 126458870415456) (lf 119860593524939) (lf 119860593524939)) (lf 1908965)) (node (node (lf 88521357631641) (lf 3375457) (lf 88521357631641) (lf 88521357631641)) (node (lf 16443220149) (lf 16107421808) (lf 16443220149) (lf 16443220149)) (lf 14698602707) (lf 1925227))) (node (node (node (lf 1466517) (lf 134156727763122) (lf 1466517) (lf 1466517)) (node (lf 126455515512999) (lf 3408249) (lf 126455515512999) (lf 126455515512999)) (node (lf 103366643826858) (lf 16107618416) (lf 103366643826858) (lf 103366643826858)) (lf 5973286937)) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 15906250925) (lf 9664225296) (lf 15906250925) (lf 15906250925)) (node (lf 127008023109831) (lf 133054732320846) (lf 127008023109831) (lf 127008023109831)) (lf 1843297)) (node (node (lf 85837127663781805736280076) (lf 3408207) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12282405043) (lf 1425566) (lf 12282405043) (lf 12282405043)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (lf 1612345848116068390)) (node (node (lf 123705863954585) (lf 3514795) (lf 123705863954585) (lf 123705863954585)) (node (lf 101167352135846) (lf 15435874339) (lf 101167352135846) (lf 101167352135846)) (lf 16443449557) (lf 1941613))) (node (node (node (lf 1466523) (lf 958579) (lf 1466523) (lf 1466523)) (node (lf 15637881001) (lf 3375485) (lf 15637881001) (lf 15637881001)) (node (lf 1548349) (lf 14362820694) (lf 1548349) (lf 1548349)) (lf 1558296054712582170)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 96768768688270) (lf 11678187544) (lf 96768768688270) (lf 96768768688270)) (node (lf 1646665) (lf 126458199326806) (lf 1646665) (lf 1646665)) (lf 63229100089443)) (node (node (lf 87971601760398) (lf 3424599) (lf 87971601760398) (lf 87971601760398)) (node (lf 16308986035) (lf 13825720398) (lf 16308986035) (lf 16308986035)) (lf 113813011087502) (lf 127558852591782)) (node (node (lf 417827) (lf 3457383) (lf 417827) (lf 417827)) (node (lf 1515577) (lf 14362722390) (lf 1515577) (lf 1515577)) (lf 1540279456911474758) (lf 110016382146554406048989228))) (node (node (node (lf 954862087519273109) (lf 206715971371064) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 129205167038635) (lf 3506557) (lf 129205167038635) (lf 129205167038635)) (node (lf 499769) (lf 15436562534) (lf 499769) (lf 499769)) (lf 120960977551514)) (node (node (lf 102815008792731) (lf 3326259) (lf 102815008792731) (lf 102815008792731)) (node (lf 7583703057) (lf 123155503644696) (lf 7583703057) (lf 7583703057)) (node (lf 58829979623499) (lf 123159932829786) (lf 58829979623499) (lf 58829979623499)) (lf 133056612303075)) (node (node (lf 2214830097) (lf 3473755) (lf 2214830097) (lf 2214830097)) (node (lf 12685058227) (lf 1294437) (lf 12685058227) (lf 12685058227)) (lf 7584096273) (lf 7047274569)) (node (node (lf 1876137) (lf 3309933) (lf 1876137) (lf 1876137)) (node (lf 101717107875993) (lf 16107552880) (lf 101717107875993) (lf 101717107875993)) (lf 118761685926038) (lf 16175177905)))) (node (node (node (node (lf 113811198828687) (lf 1666395641519816754) (lf 113811198828687) (lf 113811198828687)) (node (lf 100617059377319) (lf 3506547) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399583387) (lf 14631223386) (lf 103916399583387) (lf 103916399583387)) (lf 53332287348761)) (node (node (lf 100615985504407) (lf 1974497) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686315) (lf 9663963152) (lf 11879686315) (lf 11879686315)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (lf 6241869853)) (node (node (lf 14698373275) (lf 3547567) (lf 14698373275) (lf 14698373275)) (node (lf 1466419) (lf 12483526684) (lf 1466419) (lf 1466419)) (node (lf 128656686547147) (lf 128657893703776) (lf 128656686547147) (lf 128656686547147)) (lf 1941733)) (node (node (lf 88521357631633) (lf 3408225) (lf 88521357631633) (lf 88521357631633)) (node (lf 101717107957927) (lf 16241639538) (lf 101717107957927) (lf 101717107957927)) (lf 16309248211) (lf 1630361895557480490))) (node (node (node (lf 1269911) (lf 1099011914909499570) (lf 1269911) (lf 1269911)) (node (lf 12416524455) (lf 3424633) (lf 12416524455) (lf 12416524455)) (node (lf 103366643826842) (lf 16241836146) (lf 103366643826842) (lf 103366643826842)) (lf 1794139)) (node (node (lf 14429905047) (lf 3482023) (lf 14429905047) (lf 14429905047)) (node (lf 15906349229) (lf 119856431841296) (lf 15906349229) (lf 15906349229)) (node (lf 117661570236615) (lf 119861129461846) (lf 117661570236615) (lf 117661570236615)) (lf 1585320401323098144)) (node (node (lf 88521357582479) (lf 3440975) (lf 88521357582479) (lf 88521357582479)) (node (lf 12550856883) (lf 1491102) (lf 12550856883) (lf 12550856883)) (node (lf 1504245711217672206) (lf 133056342933606) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 1612345298024710182)) (node (node (lf 123705863954577) (lf 3539297) (lf 123705863954577) (lf 123705863954577)) (node (lf 101167352135830) (lf 1491118) (lf 101167352135830) (lf 101167352135830)) (lf 14564368533) (lf 7584194667))) (node (node (node (lf 1728667) (lf 7852679253) (lf 1728667) (lf 1728667)) (node (lf 1400875) (lf 3391869) (lf 1400875) (lf 1400875)) (node (lf 499741) (lf 14631256154) (lf 499741) (lf 499741)) (lf 121510733439179)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 96768768655502) (lf 12215058456) (lf 96768768655502) (lf 96768768655502)) (node (lf 14564270279) (lf 128657222615126) (lf 14564270279) (lf 14564270279)) (lf 133606435250403)) (node (node (lf 87421510402190) (lf 3490135) (lf 87421510402190) (lf 87421510402190)) (node (lf 1482805) (lf 14362591318) (lf 1482805) (lf 1482805)) (lf 7584096335) (lf 127008761233574)) (node (node (lf 10773348927599370633250) (lf 3359083) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 466985) (lf 14631157850) (lf 466985) (lf 466985)) (lf 1540279456911474710) (lf 132507057873069))) (node (node (node (lf 1237015) (lf 206715166064696) (lf 1237015) (lf 1237015)) (node (lf 129205167055019) (lf 3383707) (lf 129205167055019) (lf 129205167055019)) (node (lf 1441184869865881632) (lf 15704997994) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 120410617757850)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (node (lf 97318524526737) (lf 126454038577176) (lf 97318524526737) (lf 97318524526737)) (node (lf 58829979639883) (lf 15369715802) (lf 58829979639883) (lf 58829979639883)) (lf 860261)) (node (node (lf 6509830173) (lf 3490139) (lf 6509830173) (lf 6509830173)) (node (lf 12685090997) (lf 1876126) (lf 12685090997) (lf 12685090997)) (lf 1728595) (lf 7047274537)) (node (node (lf 1876141) (lf 3482023) (lf 1876141) (lf 1876141)) (node (lf 101717040857240) (lf 16241770610) (lf 101717040857240) (lf 101717040857240)) (lf 118761685827734) (lf 16175145137)))))
set_option maxRecDepth 65536 in
private def p1871527 : Prog := (q (q (q (q (q (q (q (q (w 0x912138c29f04e1 0xa4414742338466 0xd561488268848b 0x9c41454357851e) (w 0x924131823a86b3 0x9d203bc12100ee 0x8c4149422f845e 0x8ee06880ee8463)) (q (w 0x9d606a8041021d 0x152149c0430335 0xc402b435b80de 0x4e40e881e086bb) (w 0xd7e071821883a3 0x99a1b0c08b03a5 0xc0a1b1c2970532 0xa52181c2ef000e))) (q (q (w 0x9b41354235846a 0x96614f825886cb 0x8c410e436784ca 0xa4614882548463) (w 0xa2c128c29f04a1 0x95a0bcc21d02f2 0xa4412742318462 0xa4604580f2849f)) (q (w 0xda618481850609 0x43214bc299052d 0x44604c8111002a 0xdae020802300a1) (w 0x5f21b6c1c90415 0x1c02b436f82ca 0xdce145821c86e3 0x94c12dc29904b5)))) (q (q (q (w 0x22c0ea42538326 0xb9c0da82e283ab 0xdde06780ee86eb 0xa7c13b4025804a) (w 0x40403d80fe84ef 0x3fe14f828080f7 0xa6a080c2350501 0x8b61478223045a)) (q (w 0x8d606d80df021d 0xa0a140c2970519 0x29c05142838532 0x29e0e181ba8147) (w 0x9ea0ddc357043d 0xa6413c427b84fe 0x9fe109821c84f3 0x6c070816f0039))) (q (q (w 0x23404780ee8037 0x3860038150803b 0x8720a8c21506e5 0x74079416f8312) (w 0x862147c015051b 0x344079429981ca 0xa7e06881128537 0x8420dcc1c30371)) (q (w 0x51c0cc437381a2 0xde6022810e8333 0x6ba096c12d0301 0x1521bdc19306ce) (w 0x344105437d80d6 0xe06016805686ff 0x95612a8355035d 0x4821aac18b035d))))) (q (q (q (q (w 0xc4166424b8496 0x9b412b438385de 0x9b414e822484af 0x142135c1af04d6) (w 0xbc077438580da 0xe26072810e870f 0x97a090c2490241 0xac028424984da)) (q (w 0x742136c06904bf 0x7241af41d1838a 0x8660e4821886bf 0x7e20f1c1c503c5) (w 0x7140f041f9838e 0xa660b8829883c3 0x7d203ac0750191 0x8ac00040c98382))) (q (q (w 0x7d612382388003 0x482000c2890001 0x8fc11e412184c6 0x6f60e181bc8457) (w 0xa62048c09103a1 0xe0c14641c98392 0x8e612d824c83a3 0x7760ee81df00ed)) (q (w 0x44c08780a90141 0x53a0efc0170143 0x5ac108423d849e 0xac077416b8416) (w 0x642123c0d3047f 0xa5c13942398472 0x8b6116821c849f 0x96e10a81a7022e)))) (q (q (q (w 0x326064812104f9 0x1de0f981f100ed 0x20a090c0690599 0xa40be41f185f6) (w 0x98e1b181ae83e7 0x4e60eb813903a5 0x5d213ec01501dd 0x640ef42898252)) (q (w 0xa3608a822283bf 0x66400b81470339 0x66606880ec828f 0x65214cc0cf01e5) (w 0xa221c1c1af06ce 0xdc028428982c2 0xe36068810e8717 0x5d21b1c3630445))) (q (q (w 0x854111438f84a2 0xd5e1ab81ae8723 0x3ba146c2130519 0x84c1064393804e) (w 0x8341af80ee872b 0xa34106439781a2 0x5840bb428d821e 0xe660b0817482ef)) (q (w 0x9aa115c22b0495 0x854116424b8352 0xe6e0c382f484d7 0xc24113815b0619) (w 0x834187439d82b2 0xaa41ce8302873f 0xaa21cec2ef000a 0xbbc181800502b2)))))) (q (q (q (q (q (w 0x45408783008743 0xa601482b68747 0xa21d2c09f0225 0xa60d683690316) (w 0xe7a1b4c0410601 0x4410e8213042a 0x15c18281890026 0x3e408f8243048a)) (q (w 0xc3405e806d056e 0x16403782a9044e 0x14c03482c5022e 0x15c016839d06d2) (w 0xc1a121c39d06d2 0xc240d081a30526 0xda402b80130486 0xa341804293873a))) (q (q (w 0xda41d1428d86d2 0x9ac146830e858b 0x6bc133829701f2 0xa415b8293058a) (w 0x15c01180130022 0xe741b4805300b2 0x20a014c2430612 0x58412940538616)) (q (w 0x3e410e42438732 0x2dc05180b884a7 0xa3610a83628147 0x642149c00702a5) (w 0xa2215bc1af06ce 0x51211ec129047a 0x5160f581e90296 0x76c10f83590399)))) (q (q (q (w 0xa2c129428981f2 0x4dc098425381fe 0x3c2098c18102fa 0xac02b41378116) (w 0x142183c007058b 0x93c111430b805a 0x8340d98213039e 0x9e4139424f8422)) (q (w 0x86a13cc1cf03ce 0x3b2186c3910502 0xd66078830f8022 0x832140c2810441) (w 0x10402b43638026 0x7a40a581ea86cf 0x7ae0ad82aa8297 0xc821cec1a9035d))) (q (q (w 0x6141bd439f82b6 0xe9e0ac82aa8747 0xeae00283a98626 0xeb616f81110105) (w 0x8340b681710361 0x854186416d872e 0x8a40ed816d05ce 0xb8416882cf05ca)) (q (w 0x6140be82d682db 0xe5417341b18306 0x8b60d3825b045a 0x9c40c981730399) (w 0x2f408f824104b2 0x76c02c8071054a 0xb5c11382e502da 0x60c0d8817d05b6))))) (q (q (q (q (w 0x5c16c81a7045a 0xb840898037008e 0x21404580e901ce 0x46405482c30166) (w 0x3d41d68083022a 0xb4407e80fb059a 0x442038c2df059e 0x1c404181118156)) (q (w 0xb3c07e80fb059a 0x20a038c2df05a2 0xa0410d416d85be 0xd7a0b9c1ef03b6) (w 0xd9a0d8c20b02d6 0xcc02a41db8046 0xd5c10e403383e6 0x236003808c83e7))) (q (q (w 0x86e08980a9021d 0xc0a116c019033d 0x4e4097424182b2 0x3cc00a825e825f) (w 0xa9606f810c8503 0xb0e049808f0165 0xc4a16dc1610745 0x1c155831902b2)) (q (w 0x14402b806b00da 0x28a181c2f100e2 0xc0a05cc0b90136 0x77a186c0f3019e) (w 0x7c204ec113013a 0x3f407d82f10436 0x76a0efc30d01ce 0xe3a0edc1130162)))) (q (q (q (w 0xe9c18c421b8252 0x56418c435780d6 0x77c0ed8302871f 0x76e038830d01ce) (w 0x76c03883a100ad 0x77c1c2830883bf 0x1c4011807103b6 0x36e06d82a48047)) (q (w 0x76e011836900e1 0xc620efc0410751 0x1b402a42a58082 0xc840ae82aa8607) (w 0x2fc18182a50082 0x9c01180b50182 0x77a0aec07103b6 0xe7a0efc007000a))) (q (q (w 0xc361558313044e 0xa9400380050082 0x1c4011815d03be 0xce013803282bb) (w 0x5740efc04105e1 0x20a0aec0710046 0xe1602083698636 0x3f407d802302ba)) (q (w 0x83a0aec07103b6 0x9a4191824504fe 0x22c0d782db0372 0x2e40c281a500be) (w 0xdc07a8303054a 0xbc404d8315004e 0x76c07d80fd070a 0xec1638017002a))))))) (q (q (q (q (q (q (w 0x1c40ae8043062e 0x2c407940b98046 0x9c17880150172 0x574038802303b6) (w 0x2e601180710082 0x5c07980b10065 0x2e402082f1002a 0x8c0ed802702ba)) (q (w 0x23c081402380e2 0x96c12783228067 0x22c18e8117034e 0x3d417882c7062e) (w 0x3cc04280430076 0x49c0be8183002a 0x1c601880170302 0x26098808b0011))) (q (q (w 0xc62046c12d0119 0x1c1898159061a 0x1c41ae80050556 0xc2a038c30105e2) (w 0x2c408940b98082 0x3f606780f301f7 0xaa200dc01b02f9 0xb402b800501fa)) (q (w 0x1ea07ec0710082 0xb4011801b019e 0x46c087412d80e2 0x4b400c8099046a) (w 0x4b6038804100e2 0x2c414c82410611 0x1a401e8381009e 0x2e403880fd025a)))) (q (q (q (w 0x2414c404f80e2 0x1c07e800b00f6 0xb4038804100ae 0x64089400b8046) (w 0x1c402780410016 0x23403380088017 0xa6400d8057011e 0xc402080b9019e)) (q (w 0x27411a81f08013 0xa6404782ef019e 0xbbc00480310082 0x2601180710016) (w 0xaba005c239029d 0x854196401b82b2 0x13e10a82b0805b 0xb3a038c25502ed))) (q (q (w 0x27c0a2407b8052 0x2760e582e0811b 0x66a05cc13f0329 0x8c01a40fd807e) (w 0x4b60c482b8806b 0x5160c281890579 0x576198818b0575 0x5720c0c02b0501)) (q (w 0x4041104145828a 0x5760dc82108203 0x1da0c5c02b06ed 0x6fc0ee40778382) (w 0x5ac10c820a837f 0x72e113832082d7 0x4c20edc2150461 0x6600480ef0032))))) (q (q (q (q (w 0x97a06ec0dd01dd 0x34c07941318076 0x4e40f141dd8056 0x9f412f413983a6) (w 0x9c02841e38056 0x6960d283828433 0xb82110c00506b5 0x8c6093812903aa)) (q (w 0x52e0f4814b03f1 0x9f2097c12f03ad 0x75e01583710056 0x3ba0fcc2150675) (w 0x84c10742398012 0x2dc04881528483 0x54e06881b08123 0x20a0d8c1c30105))) (q (q (w 0x8b408742458196 0x3c0894047808e 0x3c085422d81de 0x2cc05580cf0532) (w 0x49c0bc40ab8132 0x5b404a81d50312 0x84411a82130372 0x4c00782d7041a)) (q (w 0x34414d801f005e 0xb3404c809f059e 0x8c15980f505a2 0x3cc00782348217) (w 0x26416f816d048a 0x5e616682d1059e 0x9aa0eac2150439 0x43c08a819b0342)))) (q (q (q (w 0x6240ed817705b2 0x4c007801f05ae 0x3d40678299005e 0xb3c17380230566) (w 0xb620edc10b05a2 0xb4409d813f008e 0x75607a81d4808f 0x81403a82170455)) (q (w 0x55416a40758412 0x49c09d804702ab 0x9c413b81cf03ce 0x5b406f81d50516) (w 0x76c04280870162 0x27c1718099012e 0x11e16782cd05a2 0xb3c023836105c1))) (q (q (w 0xb4404f8203037a 0x9c404e4047859a 0x5e414580850116 0xb3c0ec8095043e) (w 0x82a04ec0f5059a 0x22c0b681b901c6 0xb3c068810b010e 0xb441668099013e)) (q (w 0xdd404e80468217 0x27c167808b05c2 0x11e10182cd05a2 0x9cc09e828300e9) (w 0x5940e7827905b2 0x5fc0be812702be 0xdd40238183031a 0x3a40b682e101ae)))))) (q (q (q (q (q (w 0xb4c04280870116 0xb8c04c809705ba 0xacc16682d1013e 0x76c16782030046) (w 0x8c409d8154808f 0x9dc0e781e7024e 0x2740ea828b04e2 0x2c417083750312)) (q (w 0xb3c0ed80850116 0xb4404f82e3012e 0x80c01182b3059a 0x40a023c04705ae) (w 0x2aa03ac02301be 0xb4404c810d01ce 0x3ca04cc075059a 0x11c173409d801e))) (q (q (w 0x27c0dc8153008f 0x272055c2cd05a2 0x43408780ab0116 0x5da04ec2cd05a2) (w 0x91404e40ab8312 0xb4416f80750132 0x2cc085804680eb 0x1d41668093011e)) (q (w 0x33c1164047859e 0x1d6167804705a2 0x24e0a580ad03d1 0xb44084800f01dd) (w 0x26603a82cf008e 0x27609d819f05b1 0xb3c056c0cf021d 0x79a04cc09905a2)))) (q (q (q (w 0x94413b80ab013a 0x6240a88075012e 0xb3404f82e301f2 0xb4404c810705ce) (w 0xacc04f837500ea 0x3bc00f8013004a 0xb341678047020a 0x7e168809900ea)) (q (w 0x7c170808b01d9 0x264082838705ae 0x1d416682cf008e 0x4c0ae401f85a2) (w 0x3440cc80ef0116 0xb44166809f003e 0x7e03a82cf008e 0x3bc07880890489))) (q (q (w 0x11e14681ae804b 0x81a03ac031026d 0xb0c0d840998202 0xc3c012409d81b6) (w 0x9604481d3012a 0x892055c38906fd 0x24206bc1ef022e 0x4fc19e4091800e)) (q (w 0x2ec10040ed8652 0x7a40fe80928177 0x4600883628127 0x40a078c0d10419) (w 0x62c04380db0046 0x27c049c0930166 0x7c182831505ea 0xdca06dc3370366))))) (q (q (q (q (w 0xb5a009c23b0026 0x3940b5410186d6 0xc141bf80d104ea 0xcec072c315003e) (w 0x36e0d980db036a 0x4a081c30f026d 0x40415d401382a6 0x92080c05900c2)) (q (w 0xbd4045813900f2 0xcd40d98333060a 0x960fd831501b6 0x22c0ff8091025d) (w 0xc1400f82f506c2 0x36c19a80250672 0x25408140258366 0x1e61b0808b0272))) (q (q (w 0x3d407c83930575 0xe92048c305003e 0x7c18a80d10082 0xa6204ac2f5060a) (w 0x7c04580db8056 0x40e17a8315060a 0x25408180a70125 0xc1400f8315013e)) (q (w 0xac14d409385ea 0x3940dc808b012b 0xbd4182801f062a 0x40e011839281cb) (w 0x81c0d780c7028a 0xa5414e80ff06ca 0x44a082c1ad0722 0x79c04b8107819e)))) (q (q (q (w 0x4ec102828504f6 0xfc07e819d02be 0x68c0d4832f0592 0xcec0fc81050342) (w 0xc1400f802501ca 0xc540808093066e 0x31c0488172807f 0x7e403c8099066a)) (q (w 0x3940f7833b037a 0xfc19882270672 0xc1417a8093066e 0x2c41b34025804a) (w 0xb2401e80ac807f 0x45418a801f022e 0x15a012c305004a 0x2a408d4079806e))) (q (q (w 0x88a048c10f0226 0x2fc05a40938346 0x30c04380b6812f 0x411b80388133) (w 0x17c03182a28003 0x17e1a580828073 0x18e15c81870629 0x8e205ac04304bd)) (q (w 0x32c05540bf8062 0x6601880188157 0x322018c0df01b9 0x56401640c38382) (w 0x8f2016c1f3009e 0x13e194833d01da 0xb1a064c12d0629 0xc62065c317034e)))))))) (q (q (q (q (q (q (q (w 0x2fa06ec315030a 0x240f140e5819e 0xbe017836e81db 0x3e408e83910581) (w 0x2ae055816a81fb 0x406068801d0535 0x742082c06704bd 0x141be4109819e)) (q (w 0x68c13180928217 0x4360d682288127 0x76067801d0531 0x514093c0230315) (w 0x92096c0e5035a 0x4de0c1818502fa 0x86209cc09f020d 0xac00e406580ca))) (q (q (w 0x49c039413d859a 0xac0288057000a 0xb2093c1ad003e 0xdc414b800501fa) (w 0x6bc015826700ae 0x49c03281a3003e 0x4f400f812d003e 0x3f6072801e805b)) (q (w 0x44c04f81b90155 0x61404940ab81a2 0x42400880250426 0x43c08a80ab0202) (w 0x6a008c02d01a2 0xac1938057000a 0x4400f82f7060e 0x7ca00dc2f10023)))) (q (q (q (w 0x68c049802d823a 0x802049c323042a 0x15a055c0c103ee 0x7c183802b0756) (w 0xca008c0110036 0x62c07982350046 0x6e00f802b019e 0x60c0c2802f0049)) (q (w 0x8540168046805f 0x81412982b8805b 0x66c163815f00ca 0x6d401681a10352) (w 0xc8c18f801f042a 0x4141d34033863a 0x67416381430626 0x7c01681a10352))) (q (q (w 0x4400d80330646 0xc4a00dc011005e 0x6bc07082650436 0x57c18e81a1032e) (w 0x6c0b3819a805b 0x724078402f8022 0xce068810f02ce 0x4400d802f05e2)) (q (w 0x8340b8835e808f 0x30600f80d3048e 0x58c06e802d0049 0xcc0d6801f0182) (w 0x6c01780470022 0x6e020801e8023 0x24c18b402d8022 0x5c09b402d805a))))) (q (q (q (q (w 0xb6008802d001e 0x440168043003d 0x5400b8210805b 0xb400881b9005f) (w 0x3c00e82f08067 0x78405540478022 0xd7c04381230362 0x3bc079820d01c6)) (q (w 0x540078017005e 0xcc0868011008e 0x18415a4011805a 0x1641668051004e) (w 0xb602c825e802f 0xa3a00bc0170021 0x5e16680170056 0xb6008802d003d))) (q (q (w 0xec02a80050071 0xb400f8059001e 0xb1a007c0170022 0xc62008c2b900b6) (w 0x31405b401782ae 0xbe06a80a0805b 0xce01e806700a1 0x41a01cc1ab0235)) (q (w 0x11e02280ad0152 0x5ba02dc13f0015 0x26c04b4093842a 0x26e0dd839c812f) (w 0x91402f80df01dd 0xb9202fc0870696 0x58402d40878082 0xcac1a08129034e)))) (q (q (q (w 0xdc419c8003008e 0xd4400f80e500ae 0xa7c1a980a703d2 0x2a408c82cb010e) (w 0x22c1a6805f015e 0x6e14c801b015a 0x6e00d802b05c9 0x11e15a839b05f1)) (q (w 0x20a02dc09f03d1 0x7a02fc08f046a 0xac177408783be 0x3c04482988143) (w 0x2a4090808305f2 0x33c01881130122 0xbc40508051015a 0x7c04382ef05f6))) (q (q (w 0x72c113801a8063 0x65412c829501ae 0x4ec0158371006e 0x1041b8408381c2) (w 0x21c0218316810f 0x20c043c02b06e2 0x1dc07b811e8107 0x4cc09a80c3017a)) (q (w 0xc4400a80bf0522 0x3640b4836705d6 0x88c11280a50292 0x7d414a804d0096) (w 0x65413082590466 0x1c0158371006e 0x38409d8293022e 0x176041808700ba)))))) (q (q (q (q (q (w 0x174155802b06cd 0xc400f807b000e 0x1740d3808680bb 0x176018801f00f6) (w 0x1ec03bc02b003d 0x1a41b382c68107 0x1c02e808300aa 0xdc202ec031003e)) (q (w 0x8c0eb40878076 0x1c02a808700e6 0xc400f807b0106 0x2fc031405d80ba) (w 0xb1c18b8015034a 0xdc1b38043054a 0xdc402a80590276 0x42c11080e1000e))) (q (q (w 0xac003805500ce 0x1ec018801f00ba 0x7c0208312800f 0x5600f8057000e) (w 0x1c18980fb0061 0x5402080cf01e6 0x1ec00f80070626 0x1e00f807b0056)) (q (w 0x2a402f81b106d9 0x37c04780d1053e 0x34407780f3071a 0xc60ac8006802b) (w 0xae2005c00b000d 0x45c163403781f2 0x82406382908087 0x15610181b3014e)))) (q (q (q (w 0x242004c009003d 0x7740de405d846a 0x272033c01f0116 0xd6404f80b30222) (w 0x22c03381b70646 0x104017406780f6 0x19c17882ff036e 0x4c17f402f803e)) (q (w 0x534097401385e2 0x1ce0458067800e 0x4bc004c00900e9 0xbc00980758116) (w 0x1c0a6801f00f6 0x1c0a680748027 0x39c020805c805f 0xbc178806700bb))) (q (q (w 0xbc178818b003e 0xbc17880e5003e 0x17400f4067803e 0xa2c049405d85e2) (w 0x31c104807581fe 0x8c15a805d01e6 0x5840d9818b01ea 0x19c17880fd05ea)) (q (w 0x7c0158013003e 0x58403a805480bb 0x8c07a80250572 0xac14c801f0056) (w 0x174045800906b2 0xa4009801f00ce 0x6f40174013803e 0xf409c809500bb))))) (q (q (q (q (w 0x77402e40678116 0x6dc039405d8116 0x4ac010817a80e7 0x6440c981410002) (w 0x15414382570492 0xc8c01781610056 0xd6401182b900e6 0xbac188802500ba)) (q (w 0x1c045800900ce 0x50400040098092 0x1c415b837b0042 0xbe4023800182c2) (w 0x14417f805900d2 0xbcc0248007002a 0xf403282b505d2 0x3f401582f505e2))) (q (q (w 0x4c00f800905e2 0xf4136400980f6 0x602010c2f105f2 0x22c033831900d2) (w 0x1ec00481a30042 0x7a004c01f0026 0xb1400f40138076 0x1a409840138026)) (q (w 0xaac01883190043 0xc0400f8013000a 0xd240a2804e8027 0xbe00183470662) (w 0xab4000c1870001 0xc415882a1054e 0x12401281a3000e 0x164019806501ca)))) (q (q (q (w 0x4c01e801500a2 0x1a4046802f003e 0x5402b8051014e 0x240728007029a) (w 0x4c01e8065031e 0xae00f802b003e 0xd3a017c03f0225 0x68c0308001002a)) (q (w 0xcd4003834500ee 0x8400482ed064a 0x3940158065057e 0x124009803d00f6) (w 0x15a000c009003e 0x24411a80eb0162 0x10400f80cf0226 0xa403b801f0002))) (q (q (w 0x1dc1804013803e 0x52405281be802b 0x894111816901b2 0xa54025804d039a) (w 0x97412c81f5045e 0x1c09480b904c2 0x21400c802500f2 0xc740a6801f0146)) (q (w 0x794003831105d6 0x88c06982408043 0x57c0b082970646 0x4a40a7800b049a) (w 0x840018019004a 0xc740a6801f002a 0x63c06582c70602 0x16400080130086))))))) (q (q (q (q (q (w 0x7940dc8007027e 0x1bc00b40038012 0x7aa005c15b0556 0x2c003401580de) (w 0x83a005c013003e 0x73c191815f0366 0x944138839902ea 0x33409481af04ca)) (q (w 0x21400c802500c6 0x1ac04c831906d2 0x140378097005a 0x16418e8007029a) (w 0x4c00581ca8033 0x84c00c82ab071e 0xc04004801f000e 0xc7c0c780010196))) (q (q (w 0x4c00583210006 0x6603683568007 0x32c1aa82270631 0xa741b280190572) (w 0x2c19080030446 0x32c00f800700b2 0x40098043031e 0x76405d83208007)) (q (w 0xdc04d8157023e 0x92c13781ed0466 0x32c1638063035e 0xc0768043031e) (w 0x440038301003e 0x772005c0130002 0x89c1908289010a 0x32401b826b0646)))) (q (q (q (w 0x4021818f0196 0xc07680250252 0x1c004831d0602 0x4c00583190572) (w 0x8c123400b803e 0x3408140118602 0x941218183006a 0xc8c00f802701da)) (q (w 0x2c01380110716 0xc07680250252 0x4c18e83010196 0x7c003818f0002) (w 0x7417740018012 0x1dc177400385e2 0x400480030002 0xe045800e8003))) (q (q (w 0xc5a004c00105ed 0xe4056400b8002 0x419f400d828e 0xd8400783428003) (w 0x32007c1c3038a 0x1c0a68125008a 0xc6c0e381c300b6 0x1f402981f1001e)) (q (w 0x400f807f0102 0x6c190400180be 0x2d400f400d85fa 0xb2005c00b0602) (w 0x56415580050006 0xbc400f8301000e 0x7a001c2270632 0xc0068007002a))))) (q (q (w 0x3400b83010016 0xe18080070006 0x1600f823f019e 0x1e00f80410005) (w 0x2e00180db003d 0x7a006c1130005 0x2c07480e7005e 0x3e0038003000a)) (w 0x241bc80a90001 0x2c073800f001a 0xc00f8005000e 0xf6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871527 : (runProg 5 (evenMask 217) (s1871527,get4 s1871527 0) p1871527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h95 h96 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z2908 u104 104) u119 119),(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u82 Z914 82),Z3833,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z4034 u27 27) u29 29),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z521,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z521,Z521⟩,⟨(R (R Z1072 u69 69) u81 81),Z3895,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4061 u29 29),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,Z2329⟩,⟨⟨(R u73 Z656 73),Z3614,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨Z1212,Z3937,Z1212,Z1212⟩,⟨Z1867,Z4129,Z1867,Z1867⟩,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R u32 Z796 32),Z3741,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u82 Z1328 82),(R Z3975 u15 15),(R u82 Z1328 82),(R u82 Z1328 82)⟩,Z2076,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z2938 u59 59) u61 61),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z952,Z3854,Z952,Z952⟩,⟨Z1490,(R Z4041 u27 27),Z1490,Z1490⟩,(R u60 Z2233 60)⟩,⟨⟨Z545,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),Z545,Z545⟩,⟨(R u82 Z1107 82),(R Z3901 u27 27),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1763,Z4105,Z1763,Z1763⟩,(R u62 Z2345 62)⟩,⟨⟨Z671,Z3639,Z671,Z671⟩,⟨(R (R (R Z1256 u9 9) u27 27) u29 29),Z3950,(R (R (R Z1256 u9 9) u27 27) u29 29),(R (R (R Z1256 u9 9) u27 27) u29 29)⟩,⟨(R u34 Z1924 34),Z4138,(R u34 Z1924 34),(R u34 Z1924 34)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z807,Z3760,Z807,Z807⟩,⟨Z1375,(R Z3981 u23 23),Z1375,Z1375⟩,(R u34 Z2137 34),(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z2964 u123 123) u125 125),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u82 Z1000 82),Z3861,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4051 u29 29),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z557,Z3337,Z557,Z557⟩,⟨Z1167,Z3915,Z1167,Z1167⟩,⟨(R (R Z1795 u67 67) u97 97),Z4115,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,(R (R Z2483 u104 104) u111 111)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3716,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨Z1274,(R (R Z3965 u15 15) u29 29),Z1274,Z1274⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),Z4158,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩,Z2630⟩,⟨⟨Z821,Z3784,Z821,Z821⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z4018 u23 23) u29 29),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u98 Z2160 98),(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z3017 u124 124) u126 126),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨Z1051,Z3875,Z1051,Z1051⟩,⟨Z1534,(R Z4056 u29 29),Z1534,Z1534⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z3458,(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z3924 u29 29),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1828 98),Z4120,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z777,Z3733,Z777,Z777⟩,⟨(R u18 Z1308 18),(R Z3971 u15 15),(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u40 Z2020 40),Z2647⟩,⟨⟨(R u82 Z906 82),Z3803,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z4025 u23 23),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R (R Z2195 u47 47) u59 59),(R Z2805 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z300,Z2912,Z300,Z300⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3835,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4038 u27 27),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2223⟩,⟨⟨(R u73 Z539 73),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3896,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u98 Z1736 98),(R Z4062 u29 29),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u62 Z2332 62)⟩,⟨⟨(R u73 Z657 73),Z3616,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1214,(R Z3940 u15 15),Z1214,Z1214⟩,⟨Z1892,Z4134,Z1892,Z1892⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u32 Z797 32),Z3756,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u82 Z1329 82),(R Z3976 u15 15),(R u82 Z1329 82),(R u82 Z1329 82)⟩,Z2102,(R Z2699 u124 124)⟩⟩,⟨⟨⟨Z353,(R (R Z2960 u123 123) u125 125),Z353,Z353⟩,⟨Z961,Z3858,Z961,Z961⟩,⟨(R Z1494 u95 95),(R Z4043 u27 27),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u60 Z2242 60)⟩,⟨⟨(R u73 Z550 73),Z3321,(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u82 Z1113 82),(R Z3902 u29 29),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1764,Z4110,Z1764,Z1764⟩,Z2359⟩,⟨⟨Z694,Z3641,Z694,Z694⟩,⟨Z1262,Z3957,Z1262,Z1262⟩,⟨(R u98 Z1937 98),Z4146,(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z808,Z3762,Z808,Z808⟩,⟨(R Z1388 u95 95),(R Z3985 u29 29),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u98 Z2151 98),(R (R Z2752 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),Z2965,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u82 Z1007 82),Z3863,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4053 u29 29),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z610,Z3339,Z610,Z610⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3919 u15 15),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1796 u67 67) u97 97),Z4117,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,Z2488⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3718,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u73 Z1277 73),(R Z3967 u15 15),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨(R (R (R Z2009 u104 104) u111 111) u119 119),Z4162,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119)⟩,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z829 u96 96),Z3786,(R Z829 u96 96),(R Z829 u96 96)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z4020 u23 23),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2172,(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R u73 Z455 73),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u73 Z455 73),(R u73 Z455 73)⟩,⟨Z1053,Z3876,Z1053,Z1053⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z4058 u29 29),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u73 Z645 73),Z3495,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1182,Z3929,Z1182,Z1182⟩,⟨Z1852,Z4121,Z1852,Z1852⟩,(R (R Z2538 u81 81) u97 97)⟩,⟨⟨(R u32 Z789 32),Z3735,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u82 Z1316 82),(R Z3972 u15 15),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u40 Z2021 40),(R u60 Z2652 60)⟩,⟨⟨(R u82 Z907 82),Z3806,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1423,(R Z4027 u23 23),Z1423,Z1423⟩,(R (R Z2196 u47 47) u59 59),Z2859⟩⟩⟩,⟨⟨⟨⟨Z334,(R (R Z2933 u59 59) u61 61),Z334,Z334⟩,⟨Z917,Z3839,Z917,Z917⟩,⟨Z1478,(R Z4039 u27 27),Z1478,Z1478⟩,(R u60 Z2229 60)⟩,⟨⟨(R u73 Z541 73),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R u18 Z1095 18),(R Z3897 u15 15),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u98 Z1740 98),Z4091,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2333⟩,⟨⟨Z660,Z3619,Z660,Z660⟩,⟨Z1218,(R Z3944 u27 27),Z1218,Z1218⟩,⟨(R (R Z1900 u69 69) u97 97),Z4135,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z804,Z3758,Z804,Z804⟩,⟨(R u82 Z1332 82),(R Z3977 u15 15),(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R u73 Z2103 73),Z2700⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z2961 u123 123) u125 125),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,⟨(R (R Z966 u67 67) u81 81),Z3859,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4046 u27 27),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u60 Z2243 60)⟩,⟨⟨(R u73 Z551 73),Z3333,(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R u82 Z1115 82),Z3904,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1789,Z4111,Z1789,Z1789⟩,Z2435⟩,⟨⟨Z695,Z3682,Z695,Z695⟩,⟨(R u73 Z1264 73),(R (R Z3963 u15 15) u23 23),(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨Z1958,Z4154,Z1958,Z1958⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z810,Z3763,Z810,Z810⟩,⟨(R (R Z1389 u95 95) u123 123),Z4005,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u98 Z2157 98),Z2753⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),(R u62 (R u60 Z2966 60) 62),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u82 Z1011 82),Z3873,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1500,(R Z4054 u29 29),Z1500,Z1500⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z614,Z3341,Z614,Z614⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3922 u23 23),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1799,Z4118,Z1799,Z1799⟩,Z2499⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3719,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u73 Z1280 73),(R Z3969 u15 15),(R u73 Z1280 73),(R u73 Z1280 73)⟩,(R (R Z2010 u111 111) u119 119),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3789,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1394,(R Z4023 u23 23),Z1394,Z1394⟩,(R (R Z2191 u47 47) u59 59),Z2776⟩⟩,⟨⟨⟨(R Z511 u66 66),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1058,Z3878,Z1058,Z1058⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z4059 u29 29),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z647,Z3561,Z647,Z647⟩,⟨(R u32 Z1202 32),Z3931,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1860,Z4124,Z1860,Z1860⟩,(R (R Z2539 u81 81) u97 97)⟩,⟨⟨(R u32 Z791 32),Z3738,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u82 Z1319 82),(R Z3973 u15 15),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u40 Z2031 40),(R u60 Z2655 60)⟩,⟨⟨(R u82 Z909 82),Z3816,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1428,(R Z4030 u23 23),Z1428,Z1428⟩,(R (R Z2219 u111 111) u123 123),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨⟨Z346,(R (R Z2934 u59 59) u61 61),Z346,Z346⟩,⟨Z948,Z3840,Z948,Z948⟩,⟨Z1481,(R Z4040 u27 27),Z1481,Z1481⟩,Z2230⟩,⟨⟨Z544,(R u128 (R u127 Z3298 127) 128),Z544,Z544⟩,⟨(R u82 Z1103 82),Z3898,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1746,Z4104,Z1746,Z1746⟩,(R u62 Z2339 62)⟩,⟨⟨(R u73 Z663 73),Z3620,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1235,(R Z3945 u29 29),Z1235,Z1235⟩,⟨(R (R Z1901 u69 69) u97 97),Z4136,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z805,Z3759,Z805,Z805⟩,⟨Z1369,(R Z3978 u15 15),Z1369,Z1369⟩,(R u73 Z2109 73),(R (R Z2726 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R Z2962 u123 123),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u82 Z998 82),Z3860,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4047 u27 27),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2276⟩,⟨⟨(R u73 Z554 73),Z3335,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨(R u82 Z1120 82),Z3908,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1794 u67 67) u97 97),Z4114,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z755,Z3683,Z755,Z755⟩,⟨(R u73 Z1273 73),(R (R Z3964 u15 15) u27 27),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨(R (R Z1984 u47 47) u55 55),Z4155,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z812,Z3764,Z812,Z812⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z4017 u23 23) u27 27),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u98 Z2158 98),(R u62 Z2755 62)⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R u60 Z2968 60),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨Z1023,Z3874,Z1023,Z1023⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z4055 u29 29),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2307⟩,⟨⟨Z618,Z3445,Z618,Z618⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3923 u27 27),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1827 98),Z4119,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2525⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3722,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1288,(R Z3970 u15 15),Z1288,Z1288⟩,(R u40 Z2019 40),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3801,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z4024 u23 23),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,(R (R Z2193 u47 47) u59 59),Z2783⟩⟩,⟨⟨⟨Z512,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z512,Z512⟩,⟨Z1064,Z3881,Z1064,Z1064⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z4060 u29 29),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z654,Z3613,Z654,Z654⟩,⟨Z1211,Z3934,Z1211,Z1211⟩,⟨Z1866,Z4126,Z1866,Z1866⟩,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u32 Z793 32),Z3739,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u82 Z1325 82),(R Z3974 u15 15),(R u82 Z1325 82),(R u82 Z1325 82)⟩,Z2064,(R u60 Z2656 60)⟩,⟨⟨(R u82 Z912 82),Z3830,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z4031 u23 23),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R (R Z2221 u111 111) u123 123),(R u128 Z2903 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871527 ok1871527)
