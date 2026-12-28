import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2576365 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16108003440) (lf 90119) (lf 90119)) (lf 8929061901273753084066) (lf 139103322218715) (lf 3178821)) (node (lf 10182981059645553156114) (lf 12416589985) (lf 127008828350631) (lf 3482023)) (node (lf 990879889489035404) (lf 630859) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 58827026554891) (lf 12617996333166656897046) (lf 3260675) (lf 123157785346106))) (node (node (lf 4765048839) (lf 31339772796967) (lf 6510338139) (lf 3195219)) (node (lf 5838659591) (lf 1745091) (lf 1630362445917470794) (lf 3539321)) (node (lf 811043) (lf 113813011087502) (lf 8389566517) (lf 14631067738)) (node (lf 1417261) (lf 6510288921) (lf 3424537) (lf 15435874371))) (node (node (lf 10403045515) (lf 3825541145) (lf 15101264032) (lf 3244381)) (node (lf 1269787) (lf 113812943986823) (lf 62129722712109) (lf 85772107743256)) (node (lf 1368103) (lf 102157552558725185994768402) (lf 7852597337) (lf 11677491246)) (node (lf 97318524510375) (lf 12765570287955625001034) (lf 3211559) (lf 131955220676686))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 1908965) (lf 3539303)) (node (lf 120407060603019) (lf 58829979607051) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 335911) (lf 6241820693) (lf 139104597410012) (lf 113261912113206)) (node (lf 1466419) (lf 53332555817037) (lf 3359031) (lf 128657491050586)))) (node (node (node (node (lf 1335431) (lf 16913309820) (lf 1335431) (lf 1335431)) (lf 4094074931) (lf 139103053766861) (lf 3293509)) (node (lf 954862087519248530) (lf 12349472928) (lf 7047274537) (lf 3424627)) (node (lf 157236471218198) (lf 14832738507) (lf 16443662547) (lf 138548935098396)) (node (lf 129204361732267) (lf 14564384979) (lf 3416479) (lf 128655343566906))) (node (node (lf 11208417415) (lf 1396146674501828646) (lf 6376087631) (lf 3359063)) (node (lf 118207768879239) (lf 1745101) (lf 130307900334283) (lf 3391869)) (node (lf 1859747) (lf 7584096335) (lf 139104664330421) (lf 15435874339)) (node (lf 11879686315) (lf 123709622509721) (lf 3359007) (lf 16107044931))) (node (node (lf 13624369291) (lf 12416639129) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 6107144219) (lf 127007486173319) (lf 68727060930605) (lf 100065759117336)) (node (lf 56628540203047) (lf 133605361361107) (lf 1693423836420833336) (lf 119858445107246)) (node (lf 96768768688294) (lf 121510733439179) (lf 3162411) (lf 123159664394326))) (node (node (lf 12013707411) (lf 12550815898) (lf 57731273482279) (lf 3359083)) (node (lf 837755303000948874) (lf 129206509478091) (lf 7584194665) (lf 10940022812)) (node (lf 12416524455) (lf 16443416787) (lf 1056863) (lf 12214640694)) (node (lf 32439284424723) (lf 51133398294557) (lf 3506487) (lf 15033213024)))) (node (node (node (node (lf 1597579) (lf 138553901154406) (lf 1597579) (lf 1597579)) (lf 7852204085) (lf 123709890928797) (lf 3293511)) (node (lf 1677910023) (lf 811075) (lf 132506789404841) (lf 3309941)) (node (lf 10805813401) (lf 1695823) (lf 16309313715) (lf 12215148598)) (node (lf 129205167055019) (lf 972895731106496662) (lf 3547567) (lf 13826023502))) (node (node (lf 335897) (lf 12416639155) (lf 778319) (lf 3490135)) (node (lf 963870385950048390) (lf 1630279) (lf 129758144512202) (lf 3539325)) (node (lf 1482915) (lf 925773) (lf 1990887) (lf 16107044899)) (node (lf 15906250925) (lf 1008925627905638600) (lf 3490079) (lf 16912449603))) (node (node (lf 113811198697611) (lf 1531963) (lf 8929260084949279064226) (lf 3162467)) (node (lf 6107127827) (lf 14564270279) (lf 132507057873101) (lf 113259898847256)) (node (lf 100617059377319) (lf 8043744303020015894674) (lf 70926889361469) (lf 126455514972206)) (node (lf 11879702701) (lf 120960977617098) (lf 3408175) (lf 128657222615126))) (node (node (lf 14161207443) (lf 33539064504349) (lf 1612345848116068390) (lf 3506539)) (node (lf 1286173) (lf 129207314800843) (lf 132506990739632) (lf 10469531676)) (node (lf 15637881001) (lf 14832803989) (lf 8658067553) (lf 131953610063926)) (node (lf 92487031319405306755432466) (lf 53332555767837) (lf 3391803) (lf 131956428636256)))) (node (node (node (node (lf 1105927) (lf 133057014022256) (lf 1105927) (lf 1105927)) (lf 12416622741) (lf 139103053652125) (lf 3440975)) (node (lf 47832447000599) (lf 1859779) (lf 1080992018976014504) (lf 3424633)) (node (lf 123156108116120) (lf 13893189830) (lf 8389566579) (lf 13825761358)) (node (lf 8633913991695816810658) (lf 53332287348761) (lf 3178773) (lf 15033172035))) (node (node (lf 5033385995) (lf 3825655861) (lf 123709890961569) (lf 3440987)) (node (lf 828750302635278484) (lf 12027736546106338197510) (lf 129207784521898) (lf 3441023)) (node (lf 1482925) (lf 63227757764691) (lf 1892535) (lf 16912449571)) (node (lf 166029410254886) (lf 1794139) (lf 3260709) (lf 123159127523406))) (node (node (lf 1812111379) (lf 32439015923739) (lf 860261) (lf 3408231)) (node (lf 50031738707979) (lf 1663051) (lf 130307900154029) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 7852433491) (lf 14020102025498824900668) (lf 138550143057966)) (node (lf 16174686383) (lf 990912328639266970) (lf 3522863) (lf 123159932829786))) (node (node (lf 7748434236364146507923) (lf 68723570860061) (lf 15638257831) (lf 3285391)) (node (lf 720662262378037388) (lf 8043708269824413548682) (lf 1990771) (lf 119857237147676)) (node (lf 58827026571307) (lf 48934106587207) (lf 3162371) (lf 13087752250)) (node (lf 102816619585683) (lf 68725718491165) (lf 3522875) (lf 15436914790))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279077) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8929043885775664726162) (lf 123709890977949) (lf 3195205)) (node (lf 86321931657363) (lf 1507504) (lf 1044962122311188646) (lf 3539313)) (node (lf 6375563287) (lf 7315497035) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 90067113590792198824411146) (lf 12617996333166656798742) (lf 3293443) (lf 12483076154))) (node (node (lf 10134610055) (lf 31339772796951) (lf 6510338135) (lf 3277139)) (node (lf 5838921751) (lf 1679561) (lf 1630362445917470762) (lf 3187075)) (node (lf 1368227) (lf 6510207053) (lf 112434676543674628493180980) (lf 15033172003)) (node (lf 4094009387) (lf 123709622509781) (lf 3490073) (lf 15436636262))) (node (node (lf 11476787339) (lf 11511025036863824265240) (lf 1859683) (lf 3318163)) (node (lf 1946378259) (lf 127007083520135) (lf 68726792478797) (lf 10200834072)) (node (lf 30239724216359) (lf 102158438002440724053245970) (lf 8657903705) (lf 13087653934)) (node (lf 97318524510351) (lf 12765570287955625000986) (lf 3260711) (lf 133054732320846))) (node (node (lf 3422773267) (lf 102816351084699) (lf 1941733) (lf 3178857)) (node (lf 120409073885339) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 133051108442136)) (node (lf 7046766631) (lf 7852433429) (lf 16980541676) (lf 117659958689846)) (node (lf 32439284441139) (lf 68725987057755) (lf 3408183) (lf 131956025983066)))) (node (node (node (node (lf 1597575) (lf 128658296356966) (lf 1597575) (lf 1597575)) (lf 3557187605) (lf 121510733389981) (lf 3342661)) (node (lf 954862087519273109) (lf 581699) (lf 7584161833) (lf 3473779)) (node (lf 19193905178) (lf 15906480331) (lf 16443662515) (lf 11677319203)) (node (lf 102815948431499) (lf 14564384967) (lf 3449251) (lf 131953878499386))) (node (node (lf 13355901063) (lf 1396146674501828630) (lf 778331) (lf 3408215)) (node (lf 963853893275631750) (lf 1876173) (lf 130307900334251) (lf 3416479)) (node (lf 434221) (lf 794703) (lf 1135041812513980628) (lf 15436374118)) (node (lf 11611234445) (lf 119311441666201) (lf 3408159) (lf 16107724912))) (node (node (lf 13624500363) (lf 12416622745) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 50029725442059) (lf 7896134315035445444742) (lf 110016382146554406048989228) (lf 102264782405656)) (node (lf 56628540137479) (lf 133605361377491) (lf 1693417238545760312) (lf 123156980039726)) (node (lf 96768768688270) (lf 121510733439131) (lf 3244331) (lf 14362124374))) (node (node (lf 14161191059) (lf 12550750362) (lf 57731273252903) (lf 3391851)) (node (lf 981870491076804746) (lf 113813212455051) (lf 1657395039200706664) (lf 95667980976156)) (node (lf 15637749927) (lf 14832836821) (lf 25636634718) (lf 15369420854)) (node (lf 63225878470707) (lf 51133398229021) (lf 3522871) (lf 15369764960)))) (node (node (node (node (lf 1335443) (lf 131957099724906) (lf 1335443) (lf 1335443)) (lf 12416622771) (lf 139103322218701) (lf 3342663)) (node (lf 3691192343) (lf 1630403) (lf 132506789159081) (lf 3252619)) (node (lf 123705863938201) (lf 5302214727) (lf 16309182643) (lf 12482723875)) (node (lf 129204361715851) (lf 1777753) (lf 3383707) (lf 14362001475))) (node (node (lf 145138219417606) (lf 12416639143) (lf 1843297) (lf 3539287)) (node (lf 1253401) (lf 56630687948871) (lf 129758144512170) (lf 3359103)) (node (lf 1417385) (lf 925793) (lf 1990871) (lf 16107462768)) (node (lf 1062946280693907596) (lf 1008925627905638552) (lf 3522847) (lf 16913031292))) (node (node (lf 113811198697607) (lf 33539064487979) (lf 8929278099347788546210) (lf 3309923)) (node (lf 3959644171) (lf 15638012103) (lf 132507057873069) (lf 117657945423896)) (node (lf 96218610196615) (lf 8929188018558074372242) (lf 68727329366109) (lf 128654538260526)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3440943) (lf 131955757547606))) (node (node (lf 12013756563) (lf 68723570860085) (lf 1612345298024710182) (lf 3539307)) (node (lf 1279072873654468628) (lf 120410416439435) (lf 16175169712) (lf 13087506460)) (node (lf 1400875) (lf 16443416725) (lf 1056881) (lf 133053121708086)) (node (lf 102816619602099) (lf 68725987057741) (lf 3440955) (lf 133055940280416)))) (node (node (node (node (lf 319495) (lf 138554572243056) (lf 319495) (lf 319495)) (lf 16443187381) (lf 8265136760400524181660) (lf 3457359)) (node (lf 3691175955) (lf 1459221260487196738) (lf 1925227) (lf 3449251)) (node (lf 319523) (lf 113813011087502) (lf 7852679253) (lf 14362001443)) (node (lf 8633859947400709554314) (lf 5973401625) (lf 3277077) (lf 15033983072))) (node (node (lf 5033517067) (lf 3825655849) (lf 15101296856) (lf 3473755)) (node (lf 972865490711134356) (lf 12027736550504384708614) (lf 1941613) (lf 3473791)) (node (lf 1876141) (lf 63228026216531) (lf 1761463) (lf 16912769148)) (node (lf 20267261994) (lf 51133398278219) (lf 3309861) (lf 15369617486))) (node (node (lf 3422724115) (lf 1414163272303001642) (lf 893029) (lf 3424615)) (node (lf 102814874558611) (lf 58829979623499) (lf 139104396091597) (lf 15369175064)) (node (lf 8486285992611741450374) (lf 5704933397) (lf 14020102025498824769596) (lf 102266795671606)) (node (lf 16174686381) (lf 120410617757850) (lf 3162419) (lf 14630559834))) (node (node (lf 1220629) (lf 68723570810909) (lf 128108608413863) (lf 3375473)) (node (lf 990879889489084564) (lf 8634004080183119200394) (lf 64329148555315) (lf 123155772080156)) (node (lf 58827831877675) (lf 48934106587159) (lf 3187075) (lf 113262180548666)) (node (lf 133603213631667) (lf 105181121517887267174711324) (lf 3326269) (lf 15704342629))))) (node (node (node (node (node (lf 1138823) (lf 16242221170) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 139103053766869) (lf 3227973)) (node (lf 117108525703317) (lf 1507488) (lf 1908841) (lf 3359091)) (node (lf 19193348118) (lf 761933) (lf 1666395090623021106) (lf 131951865233436)) (node (lf 90068884532266470469812234) (lf 12617996332616565440534) (lf 3326211) (lf 15369453626))) (node (node (lf 11208351879) (lf 31339772698647) (lf 794719) (lf 3293523)) (node (lf 118207768879251) (lf 1745097) (lf 1630362445917274154) (lf 3219847)) (node (lf 1400995) (lf 7583948877) (lf 139104664576213) (lf 15033720928)) (node (lf 7315234859) (lf 119311441764505) (lf 3391773) (lf 15704342595))) (node (node (lf 13624270987) (lf 12416639157) (lf 63229100089443) (lf 3375457)) (node (lf 1946378251) (lf 127008023109831) (lf 68726792478765) (lf 10939990040)) (node (lf 56628540153895) (lf 102158438020455122562727954) (lf 1693423836420964440) (lf 113261375242286)) (node (lf 97318524477583) (lf 12765570287955624935450) (lf 3309863) (lf 138552290541646))) (node (node (lf 5570453523) (lf 102816283967642) (lf 2007269) (lf 3211625)) (node (lf 120409073868947) (lf 99740291179273090748661770) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 7046897705) (lf 14564368595) (lf 16980541660) (lf 119858981978166)) (node (lf 63225610018867) (lf 53332555816989) (lf 3424567) (lf 133055537627226)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 7852171315) (lf 139103053766813) (lf 3162439)) (node (lf 1237015) (lf 614467) (lf 13282160193960349040680) (lf 3506547)) (node (lf 19193905174) (lf 15906611405) (lf 134706483585203) (lf 11678277678)) (node (lf 129205167038635) (lf 14430134471) (lf 3482023) (lf 133053390143546))) (node (node (lf 13356032135) (lf 1396146674501730326) (lf 6376054863) (lf 3424599)) (node (lf 963870386017198226) (lf 1876181) (lf 130307900137643) (lf 3441021)) (node (lf 10773348927599370633250) (lf 925775) (lf 1135041812513980596) (lf 15704342563)) (node (lf 15906218155) (lf 123709622493337) (lf 3440927) (lf 16241279043))) (node (node (lf 94568470126730) (lf 12416524441) (lf 133606435250403) (lf 3514795)) (node (lf 50031738724379) (lf 8486430125394151096454) (lf 110016824881924623227781164) (lf 10201096216)) (node (lf 88858040197222780681601030) (lf 120410953375891) (lf 1693423835615526968) (lf 11677769774)) (node (lf 96768768655502) (lf 121510733373595) (lf 3309867) (lf 15369683030))) (node (node (lf 10403111059) (lf 102816283967642) (lf 1612345848116297798) (lf 3441003)) (node (lf 981886983818403986) (lf 129207314784459) (lf 132507057856689) (lf 100066027552796)) (node (lf 12416589993) (lf 16443449557) (lf 1056893) (lf 126456051843126)) (node (lf 63225610002451) (lf 68725718605853) (lf 3211577) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 133056611369066) (lf 1597587) (lf 1597587)) (lf 12148170901) (lf 123709890863261) (lf 3162443)) (node (lf 5838675991) (lf 1663171) (lf 1080992019110461608) (lf 3375481)) (node (lf 15100813469) (lf 1504253957890457670) (lf 1099011914909499570) (lf 12483584058)) (node (lf 129205167022219) (lf 5973401685) (lf 3326217) (lf 14362894422))) (node (node (lf 1138699) (lf 828762948696850582) (lf 6510321753) (lf 3359067)) (node (lf 3825410071) (lf 47834057990151) (lf 1062978719843958954) (lf 3383707)) (node (lf 1482921) (lf 1728595) (lf 1990839) (lf 16241279011)) (node (lf 1433647) (lf 977398781112287384) (lf 3178789) (lf 117661569302606))) (node (node (lf 95667109314694) (lf 33539064487963) (lf 1876069) (lf 3342691)) (node (lf 6107127819) (lf 15638143177) (lf 139104127639757) (lf 119856968712216)) (node (lf 127005338443943) (lf 8929206032956583854226) (lf 68727329235005) (lf 131953073193006)) (node (lf 11879702697) (lf 120960977617050) (lf 3457327) (lf 133055269191766))) (node (node (lf 14161240211) (lf 33539064438813) (lf 15638257891) (lf 3309933)) (node (lf 1279072875734867994) (lf 129206509461643) (lf 16175136944) (lf 113260167282716)) (node (lf 32438747504683) (lf 9003002018649834406036) (lf 1056865) (lf 138550679928886)) (node (lf 102816485367955) (lf 68725987057693) (lf 3473723) (lf 138553498501216)))) (node (node (node (node (lf 581639) (lf 138554706460786) (lf 581639) (lf 581639)) (lf 1098979476296319124) (lf 9298154428528259072156) (lf 3490127)) (node (lf 5838659603) (lf 1646787) (lf 59930565173323) (lf 3473785)) (node (lf 352291) (lf 13893189774) (lf 7852679221) (lf 14362632278)) (node (lf 8633913990596238000266) (lf 6510288981) (lf 3293461) (lf 1876035))) (node (node (lf 1197998185629564939) (lf 3825655833) (lf 123709823844512) (lf 3490139)) (node (lf 972878684850667668) (lf 118211393167559) (lf 68727060930667) (lf 3506559)) (node (lf 1876149) (lf 50033618214931) (lf 133056343752886) (lf 100067235512366)) (node (lf 20267261990) (lf 51133398212635) (lf 3326245) (lf 126457662455886))) (node (node (lf 1812127763) (lf 1414163272303001626) (lf 958565) (lf 3457383)) (node (lf 120407060603027) (lf 58829979639883) (lf 139104396091565) (lf 126454038577176)) (node (lf 8486322021408760414342) (lf 7852466261) (lf 14020102025498287898684) (lf 12214362166)) (node (lf 16174686377) (lf 1810525) (lf 3277107) (lf 15369715802))) (node (node (lf 29139004497941) (lf 68723570745373) (lf 15504007367) (lf 3441009)) (node (lf 990879889489084556) (lf 8634058123378647646346) (lf 64329148424243) (lf 10469810204)) (node (lf 32438747488267) (lf 48934106488855) (lf 3195139) (lf 117660227125306)) (node (lf 133603213598867) (lf 123709890978005) (lf 3350935) (lf 15705350250))))) (node (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 3825639475) (lf 121510733455517) (lf 3260741)) (node (lf 954862087250813074) (lf 1441952) (lf 7584161895) (lf 3391859)) (node (lf 157236471218198) (lf 893005) (lf 16443662563) (lf 133051376877596)) (node (lf 102816082665643) (lf 119311441748167) (lf 3350935) (lf 126456320278586))) (node (node (lf 13355835527) (lf 30239992635415) (lf 6376087639) (lf 3342675)) (node (lf 100615582834823) (lf 1876169) (lf 1630361895557480490) (lf 3375485)) (node (lf 1466531) (lf 647245) (lf 139104664576181) (lf 1876003)) (node (lf 7315365933) (lf 123709622509769) (lf 3490077) (lf 15705071722))) (node (node (lf 11476885643) (lf 12416639145) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 3959660571) (lf 118211393151111) (lf 68727060930637) (lf 95667712540696)) (node (lf 30239724199943) (lf 120410953392339) (lf 1693423836420964408) (lf 117659421818926)) (node (lf 96218744414351) (lf 12765570287405265141786) (lf 3326247) (lf 119861129461846))) (node (node (lf 10403094675) (lf 12550815914) (lf 1892455) (lf 3309929)) (node (lf 120409073868939) (lf 120410416455883) (lf 1974385) (lf 10469269532)) (node (lf 11879653543) (lf 14832804051) (lf 16980476124) (lf 123157516910646)) (node (lf 63225878454323) (lf 68725718605909) (lf 3473719) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 133056342933606) (lf 1335435) (lf 1335435)) (lf 4094107701) (lf 139103322218709) (lf 3211591)) (node (lf 1677910035) (lf 680003) (lf 132506789404873) (lf 3539315)) (node (lf 157236471218198) (lf 1062970472097464460) (lf 16309313747) (lf 12214255651)) (node (lf 102816082649227) (lf 14430134423) (lf 3514795) (lf 138550948364346))) (node (node (lf 204807) (lf 1396146124410372118) (lf 778327) (lf 3473751)) (node (lf 963870386017198214) (lf 1026937276964864194) (lf 129207851638955) (lf 3473789)) (node (lf 1384611) (lf 7584096333) (lf 1103514964915290292) (lf 15704809578)) (node (lf 11879686285) (lf 123709622395033) (lf 3473695) (lf 16241942642))) (node (node (lf 112161729912970) (lf 833265998702641304) (lf 8634112179769926238370) (lf 3539297)) (node (lf 3959644179) (lf 8486466154191170060422) (lf 139104396091627) (lf 13087473688)) (node (lf 88859811084653856798556166) (lf 133605361344659) (lf 2072701) (lf 15369355310)) (node (lf 96218677297294) (lf 120410684874907) (lf 3359023) (lf 126458199326806))) (node (node (lf 12013723795) (lf 102816283967642) (lf 1612345848116297766) (lf 3457387)) (node (lf 981886983818403978) (lf 120410282221707) (lf 16175169768) (lf 102265050841116)) (node (lf 15637815465) (lf 16443482325) (lf 8658067569) (lf 128655075131446)) (node (lf 92484965266054652776169490) (lf 68725987057749) (lf 3359035) (lf 128657893703776)))) (node (node (node (node (lf 873787397950750854) (lf 138554169589866) (lf 873787397950750854) (lf 873787397950750854)) (lf 16443154611) (lf 139103322218653) (lf 3342667)) (node (lf 47830433718279) (lf 1728707) (lf 1049465172316979368) (lf 3408249)) (node (lf 15100813465) (lf 113813078204559) (lf 2007157) (lf 1597603)) (node (lf 6862972516324592599178) (lf 6510288983) (lf 3391755) (lf 14631329882))) (node (node (lf 2885902347) (lf 1515577) (lf 12987084341976450695256) (lf 3391835)) (node (lf 10330573028832560988180) (lf 12027664488512300269574) (lf 129758144315562) (lf 3408255)) (node (lf 1876137) (lf 50033618231379) (lf 1892567) (lf 16241680498)) (node (lf 166029410254886) (lf 1008925627905540248) (lf 3195173) (lf 119860592590926))) (node (node (lf 113259295359110) (lf 33539064422427) (lf 827491) (lf 3359079)) (node (lf 6107389979) (lf 127557845983430) (lf 139104127639725) (lf 123155503644696)) (node (lf 100617059360903) (lf 6241820755) (lf 14020102025498824900700) (lf 133052584837166)) (node (lf 132503030849705) (lf 120960977551514) (lf 3506479) (lf 138552827412566))) (node (node (lf 14161436819) (lf 68723570860077) (lf 15638257863) (lf 3342701)) (node (lf 121506840682651) (lf 129207314768011) (lf 132506990739632) (lf 117658213859356)) (node (lf 25841543503883) (lf 1761367) (lf 8657969249) (lf 12482797626)) (node (lf 133603213615283) (lf 68725718556701) (lf 3506491) (lf 15435874405)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 9298167940976408625308) (lf 3162451)) (node (lf 3691175943) (lf 1679555) (lf 59930565173291) (lf 3506553)) (node (lf 417827) (lf 13893157006) (lf 8389566549) (lf 14630469667)) (node (lf 8633913991695749628042) (lf 5973385241) (lf 3375385) (lf 1876163))) (node (node (lf 10403029131) (lf 3825639449) (lf 15101296800) (lf 3539291)) (node (lf 972878685320454292) (lf 127007486189767) (lf 62129722712141) (lf 3539327)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 8658002025) (lf 102266258800686)) (node (lf 166029410254886) (lf 50033349713947) (lf 3162407) (lf 128656685744206))) (node (node (lf 3422740499) (lf 1414163272302936090) (lf 1876195) (lf 3506535)) (node (lf 102814874558603) (lf 50033081278475) (lf 139104127393965) (lf 128653061865496)) (node (lf 3825541159) (lf 7852499029) (lf 139104664527069) (lf 13087719478)) (node (lf 1080961229026328744) (lf 53332555817045) (lf 3309875) (lf 126458467762266))) (node (node (lf 46731190542357) (lf 11658617006051033448476) (lf 15504007335) (lf 3457393)) (node (lf 990878240020267148) (lf 1679437) (lf 1666395641519816786) (lf 15369207836)) (node (lf 58827831894059) (lf 12617996333166656897094) (lf 3227907) (lf 119859250413626)) (node (lf 6863008549520194945170) (lf 123709890977997) (lf 3547567) (lf 16107044965))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207e08d812108dd 0x16a2410c6b50cad 0x1a6c2e948238d6a 0x209e021831c904b) (w 0x152414c4870fd9 0x304134482b8086 0x20be34d8698905b 0x19f634c869b0cf9)) (q (w 0xaba418c0d70f01 0x1ad42e743ab8756 0x43441186949067 0x20de34d8648906b) (w 0x121c2a248398d32 0x1f7c06b87869077 0x20fe4118644907b 0x21062c986b30ad5))) (q (q (w 0x1aca421c6b50d29 0x15ac32288458d6a 0x2126199880c908f 0x11cc425c58d0cb9) (w 0x21164228694909b 0x214641d884f8ad6 0x1782429c6950a8d 0xbc41e845e19086)) (q (w 0x21560c882669087 0x215e14a82990961 0xc6242cc2b10631 0xb1c18c485b858a) (w 0x217e35a867a90bb 0xf5c430c0410639 0x16442d9486385e6 0x219e0c881ce90cb)))) (q (q (q (w 0x9aa434c1490371 0x20cc33d486b82e6 0x21be012831e90db 0x15aa438c1fb04cd) (w 0x164435f48738d7a 0x16ba43ac5b30ad6 0xc7a43bc5d50d02 0xccc3c548798562)) (q (w 0x5240de487b8f02 0x21fe06b810a90fb 0x2206212842b0fb1 0x5a441c17f0375) (w 0x176a442c12703fa 0x217c32b45db8d46 0x153433e84ea8caf 0x15b425e8487110f))) (q (q (w 0x222e049810c9113 0x158a0ffc21303fd 0x133c277488d835a 0x224608b843e911f) (w 0x4fa449c4cf0961 0xebc22048958496 0x1e5438e8016912f 0x226e2c986a69133)) (q (w 0x186a325c64d0c95 0x774144489d8d02 0x1876326861c913f 0x5a450c58b0bc9) (w 0x18d2451c0dd01c2 0x229632286358d6a 0x16ac453c6ab0be1 0x1e5c39080169153))))) (q (q (q (q (w 0x22ae31a86a68e43 0x22b639d87b3002d 0x22be392879b002d 0x1c563bc8715002d) (w 0x16f414d85870c15 0x22ce35c856a9163 0xabc45ac413087d 0x22de22083af075a)) (q (w 0x22e6209840f055d 0x22ee2b381b1050d 0xf5a44ac24d1129 0xeaa45ec40905ce) (w 0x100421f43a5874a 0x22fe2c685d48757 0x173e2c985cf0379 0x3b6077800d01d9))) (q (q (w 0x1ed2077c42f0fad 0x5407448c1885e 0x10c446048c38022 0xa5414b83d09183) (w 0x231e2f0822c918b 0x17a2464c7670a92 0x16c411688cb8b1e 0x118c2328560919b)) (q (w 0x234634d862c919f 0x23561c188d38b5a 0x1a5446bc6b50c51 0x16a642f85a891b3) (w 0x2c246dc8a10b59 0x1c4400b48dd80da 0x1a0435d47118ebe 0x17562b585d511bf)))) (q (q (q (w 0x16442ec48e1837a 0xa1a471c1bd0bb3 0x102415748e583a2 0x1d9c1cb876291cf) (w 0x23ae35586a891d3 0x4fa476c58f0b61 0x202439d875903a2 0x23c646a810691df)) (q (w 0x16c40de858f0bad 0x23bc0ea87588b1f 0x1f3438e813e91df 0x23ce300829a8e3b) (w 0x23d6092812704cd 0x23de23184650ac5 0x4fa47ac8f5112a 0x23d439dc8090e76))) (q (q (w 0x16f247cc24b049a 0x99a2c3c12d0b0e 0x23ee14185bd8352 0x23f63a5818f115d) (w 0xa0a47fc1910391 0x1aac31b490183b2 0xf0c482c62b1207 0x242646d8104920f)) (q (w 0xc7a485c2c5063d 0x2194082490d857a 0x244645c843e921f 0x1d9a489c89d0b5d) (w 0x20942f249158aea 0xa1a48bc1bd104b 0x10bc3a3491983b6 0xc6402280549237)))))) (q (q (q (q (q (w 0xa4c167491d863e 0x248621787cc923f 0xc6414a8309055d 0x23540864923887e) (w 0x1d12492c74711ab 0x10ac3e349278862 0xbcc1e84929885e 0x24b621787949257)) (q (w 0x24be27981ad0391 0x5a498c48708e1 0x5a499c70d0e86 0x1f2238cc7910e32) (w 0x1fb249ac42f084a 0x11143f74937884a 0x24ee21287f31273 0x1faa044c2150111))) (q (q (w 0x1094392493d884a 0x25062ba87ec927f 0x250e0de88770219 0xba40c484d90969) (w 0x56e091815a896b 0x13663c380c70e01 0x16c435ec64d0d79 0x251643a810c8b63)) (q (w 0x251e2b985750fe1 0x13d24a4c1f304cd 0x163433f494b85aa 0x25361cb87468cff) (w 0x1bec3fa83ed0fb1 0x254635a8668929f 0xb2418f49538d2a 0x255e24284f492ab)))) (q (q (q (w 0x25660998139049d 0xe424adc28109e9 0x1cc101495d866a 0x13aa4afc26704d6) (w 0x12f441481bf10da 0x13cc3a587f10292 0x257c0b981ad030e 0x1fb43b387250ad2)) (q (w 0x258634d868890db 0x7ac12e85010be6 0x1e04063896384f2 0x92c44a86fb10da) (w 0x1d9c3f587250222 0x1fcc28c87ed088a 0x13d43f8486d8502 0x1a542a384851052))) (q (q (w 0x15a428086850b26 0x14643f787ed088a 0x38c08c49658fea 0x9a43f7886d1102) (w 0x25940f081eb0f02 0x1d9c29b82370502 0x1f2429987f30a76 0x1d2a436c7f5085e)) (q (w 0x20a40a487f103b2 0x1a542f185470452 0x1a1434385930b12 0x11142b4850112ca) (w 0x1fd428c87ef0fda 0x217e42f866892cb 0x25a6251896789d6 0x7643f884bd1052))))) (q (q (q (q (w 0x99c0b980470336 0x1fbc392856904d2 0x1fb42228959050e 0x78443687f50fde) (w 0x14dc4b281eb0f02 0x1d9c29987f3046e 0x25ae21787c90a76 0x25ac44a85bd050d)) (q (w 0x25940f081eb0f02 0x14dc3f58725046e 0x14cc3f9853b0ece 0x16f6436842f0f92) (w 0x13d2436c6b50d09 0xb1c18f489582e2 0xb1c029831e92cb 0x217e42f84a292d7))) (q (q (w 0x25b614982950631 0x25be3b281490fbd 0xb9c18b83a50721 0x25c61a680a507b6) (w 0x25ce25089510d4d 0x178a486c90d055d 0x8a44bac6870d56 0xf6a4bbc1eb0a02)) (q (w 0x1a124bcc319071a 0x14042ad889b9136 0x25ee2b481eb04f2 0x15322dec4250b79) (w 0xccc3e9497d8d2a 0x1f4c299881892ff 0xb4c23b84969303 0x118c271447788c2)))) (q (q (q (w 0x14dc299880e9307 0x1f3c29887d4930b 0xa8c2714985930a 0x13d4230849709e6) (w 0xc7a4c4c895130f 0x84c134498b8056 0x263e4758696931b 0x26460df88250451)) (q (w 0x2642412c825037d 0x15e24c8c1eb02fe 0xc2da89938d46 0x5e40c08995825a) (w 0x23ec0cd826682f3 0x26443c082690082 0x6d42de87250fe6 0x1fba0c0c42503c2))) (q (q (w 0x6060c08991884a 0x24d24cbc3a10a91 0x8a20c0c1810a66 0x6060c08917922e) (w 0xe4c1c8806f04d1 0x1b5c18b80931192 0x15a4072897107b6 0x1fcc28c879b043e)) (q (w 0xd3421887b90a66 0x266635586869193 0x22bc46489770f01 0x14643dc805300a2) (w 0x1fd43a587f30862 0x24f4299893b084a 0x6060c089351102 0x232628089750455))))))) (q (q (q (q (q (q (w 0x7840f582690f01 0x1b5c04988c912ef 0x14643cd893d12e2 0x14c45787f30fea) (w 0x1d2c21887b900a2 0x2204299893b084a 0x23260c08149126a 0x39437d89630f01)) (q (w 0x232406089639146 0x1ee40298051115e 0x1d2c3f984310a32 0x24ec212879b0fea) (w 0x24d4440893f0a66 0x24da0c0c1810292 0x6060c089350a6e 0x2614464c5190fad))) (q (q (w 0x26760bf81be9337 0x10943b3853b1269 0x12ec27741818302 0x268611e86d6933f) (w 0x25d62808975045d 0x196634386ab0cb1 0x6fc2eb88ed0209 0x39400b801902f2)) (q (w 0x7ac0f682230f02 0x1e6c3f487990e46 0x268e02080c10e4a 0x16240bc85d1037d) (w 0x25d4343809b013e 0x1e6439189a30a02 0x258c45749758fd2 0x1c9606087250f36)))) (q (q (q (w 0x14c3a5814912e9 0x1ee422280410e4a 0x17440de47258862 0x14024b1c6870b12) (w 0x1d2c0a4896312ee 0x22ba4b1c7ef088a 0x25c44b1805300a2 0x220421887b90e4a)) (q (w 0x8ec11c823d0dae 0x1d9c3f687f30a32 0x24d429d85370a66 0x1e6c3f587f50fde) (w 0x14d43ea41818302 0x14cc3b947258ec6 0x602392c7250a76 0x15e40014181884a))) (q (q (w 0xbcc18e45798af6 0x66c0d482828af7 0x73c0e8819c92c7 0x19a42514975839a) (w 0x7644bf46698b26 0x268e0ec84f492ef 0x140a4d2c02d063d 0x17842a649a78a32)) (q (w 0x1aac2e849a9845a 0x26140a487469357 0x48c09281ce935b 0x774141497592ea) (w 0x19b443584a6935f 0x78428086890b16 0x26c61ed82d904d2 0x15224d9c38d063d))))) (q (q (q (q (w 0x1e6c1c983a51342 0x10c44b287b89343 0x26c407280e7115e 0x26cc29987f30a32) (w 0xe424d8c4310f72 0x3844ba82c70052 0x5fc37d874b1146 0x30412e826104f2)) (q (w 0x1e040f587ef0f36 0x14ec3b385330fe6 0x1fc4480874a936b 0x155c25384bd02fe) (w 0xf541ed83dd05b2 0xb9c19049b78ad2 0x26dc4da838b1342 0x1a5435385f30cda))) (q (q (w 0x1a1434485930b16 0x26c43c081eb0a02 0x146421887b91366 0x1fd43f787670fe6) (w 0x14ec0c085bd0ad2 0x24ec49f893d1102 0x24d429b89370a66 0x7ac1304181884a)) (q (w 0x16462c885f88b7b 0x156a2f9c6b10b7a 0x8f44cb45f98a32 0x4a422f84508cdb) (w 0x173e2e786a68d0b 0x12e2344c3f50aad 0x15624cbc0470092 0xbc418e49a18976)))) (q (q (q (w 0x14cc28c87f29363 0x1e042f98556936b 0x22bc1e880e507ba 0x3042b482c7071a) (w 0x14ec3b387f5136a 0x12e40b989970fe6 0x1ee417884b10976 0x14cc34288810862)) (q (w 0x24d429b84250f36 0x1ee417883190302 0x220421281810862 0x25e617889788be7) (w 0x25e44dac4310f71 0x10940c088810be6 0x17ce19687f08303 0x1f020c0c1811269))) (q (q (w 0x121c4be49b78666 0x26e6243854c92fb 0x26d24ddc4cf0965 0x220417889b5884a) (w 0x26fe28b8560937b 0x1b824e0c5170ac9 0x8f436949c38666 0x271e21286d6938b)) (q (w 0x14124e4c4250ecd 0x14e422849cb83d6 0xa6422849cd8a6a 0x101447349cf8252) (w 0x1ee24e8c3d111cf 0xd341ed49d3936e 0x101415749d581ca 0xe3415e84d507a2)))))) (q (q (q (q (q (w 0x273c19084b10526 0x24f44da85370a66 0x22044de8181126a 0x24d442e89b493af) (w 0x1094457485d937a 0x276e15e831893b3 0xf4420289dd855e 0x21744ec8015069a)) (q (w 0x12e4258804309aa 0x26d429b8533139e 0x22044eb8935127a 0x223242ec181137a) (w 0x6744dec1390a5e 0xf6c1e880e5080a 0x275e1b6852e939f 0x6741c88139111a))) (q (q (w 0xd3429980e500da 0x252c270856293bf 0x1bc0fa852f0722 0x6740cd81c304d2) (w 0xf5420282af137a 0x273c173831713be 0x24fc49e885d0302 0xd3400a8533136a)) (q (w 0x9aa4e7c9351102 0x22044ec89cf01ca 0x103445183d4939f 0x2426484822a9147) (w 0xe424efc23d0126 0x278600a83a5014a 0x1bec0f580c713bd 0x10943b387f30f02)))) (q (q (q (w 0x273c4f089c713c7 0x26d449e82e7062e 0xd3445185330a76 0x24fc4ec8015126a) (w 0x2772451c1811102 0x228c1e884050812 0x6044ec8015069a 0x26d449e8881126a)) (q (w 0x4e40cd826a9147 0x10344f182690406 0x220442e8181079a 0x24d4299853b127e) (w 0x277610b8564939f 0x66a4afc26712be 0x21742b3895f035a 0x273c299853b127e))) (q (q (w 0xc6417383a5138e 0x60449e800b058e 0x228c00389b500a6 0x277a4f1c881126a) (w 0x1d9c3f9878103d6 0x304299853b084a 0x271c4e783d513c6 0xb1c18c82e7074a)) (q (w 0x26d4029893d0016 0x24d41c488a3000e 0x26ac34349c79102 0x5fc28288690d0f) (w 0x1fcc3c0874b03d6 0x24ec21287ef0ece 0x26fe25d89be939f 0x26f40cd49e389fe))))) (q (q (q (q (w 0x257c1e5826a937b 0xcd41a389cf137a 0x14c01189c70722 0x21740c088a3058e) (w 0x26d449f893d1102 0x14dc49b85330a76 0x9ac4e748a3926a 0x14402283db066a)) (q (w 0x217445180410086 0x14cc29d89b51102 0x228e49a8537126e 0xbcc1e489bd12bd) (w 0x14ec1c683470642 0x101448643478a66 0xf544afc295121b 0x1d2a4dec8bd07b6))) (q (q (w 0x25944ec49c7884a 0x228c1a389bd01ca 0x220449e893f136a 0x26f60c0885d126a) (w 0xf524e7c3dd1381 0x276420289e581ca 0xb9c15e82c7055e 0x24d40c0831d063e)) (q (w 0x228c4da893d1102 0x39c17983da93b3 0x21740c08347137a 0x24fc49e8881126a) (w 0x24aa1a3c8a3136a 0xc841c682bd11ce 0x239a4dec01105e6 0xc841e88293057a)))) (q (q (q (w 0x279c173895e93cf 0x60449a893d1146 0x19ba4afc9b51102 0x129c2fa89e98d02) (w 0x1fcc3c0817f0b7a 0x257c1ea80c1084a 0x22040c089e705b2 0x24dc49d89b5127a)) (q (w 0x272445185330a6e 0x21744c889350a76 0x228c4d98347138e 0x72a1a3c935136a) (w 0x24de2b381ad0362 0x57449dc1670395 0x27641638975033a 0x14ec49f8937063e))) (q (q (w 0x26cc14a89bd0a6e 0x24f44da88a3068e 0x60442e89351102 0x228c14a82e7121a) (w 0x24d4440893d136a 0xe344f343478302 0x26d445183470642 0x60449a8881127a)) (q (w 0xd1e0f5825c8303 0x19aa1c6c17f0949 0x178e2f1885d8d56 0xf42440c5170ac5) (w 0xd4a451c4050692 0x91c141490d86d2 0x24de22284a6926b 0x96a49ec4bb0acd)))))))) (q (q (q (q (q (q (q (w 0x123c277493f8b22 0x19ae4d5866a92bf 0x8a24c8c4a70376 0x162e0f0858b0bca) (w 0x159a2f2c3331031 0xa5c1ed49ab86de 0x1a8c30f49b3852a 0xb644c8461f8c02)) (q (w 0x16242e881ba9323 0x18043518614936b 0x1f1230ac29b05c6 0xbc41ed49bd8a32) (w 0x27661cd854c9393 0x15724dcc5691371 0xd9421d49e7897a 0xd941b3843a93d7))) (q (q (w 0xd2e1a583da93db 0x10ea4f7c69b0cb5 0xffc15749f187fe 0x231e463854693e7) (w 0xaba4fac23d090e 0xffc1e849f786d6 0x13cc0b7849693f3 0xe9c15749fb89de)) (q (w 0x209411649fd8746 0x28064fe839093ff 0xf524dac9b50be1 0xf245004a038612) (w 0x11a42514a018612 0x174433784eb0372 0x164c2c4858d0cf6 0x97c2f785f10bea)))) (q (q (q (w 0x5fc2b48279097a 0x16361fe89f28b13 0x15222c9c8e30d41 0x27f421d45ef8736) (w 0x17d64f184a08be3 0x1292471c193039d 0x22fc0dd49e393d2 0x5242c989b8940b)) (q (w 0x1b3c36280168b27 0x4e40ef82868d8b 0x264c3004a07826a 0xa124c9c29b0006) (w 0x7a44ca41ff83fe 0x4bc00b4a0983c6 0xa140b6824e825f 0xed42204a0b850e))) (q (q (w 0x4b2506c2a30552 0x26d412f48b19162 0x28461b68560941f 0x1d1a509c36507a1) (w 0x1bda50ac745085a 0x8ba50bc7c7019a 0x28660a48825904a 0x286e3a384270e91)) (q (w 0x1d52227c45f089d 0x287e3a28a1d865a 0x1d14510c2f10631 0x289620085649447) (w 0x10da513c5650eb1 0x28a61ee8109107e 0x422501ca0307b5 0x16aa515c42f012a))))) (q (q (q (q (w 0x21142a44a2d8d56 0x28c628c8a2f8ad6 0x1ada423c847086d 0x15ac1e08a339206) (w 0x14cc29b8450946b 0x28de454825e88a3 0xf541e8804905f5 0x8ac46d810c9473)) (q (w 0x85c286852e9477 0x138e18684e28a1b 0x13c2257c4af04dd 0x12f42504a3d83ba) (w 0x290606b8108947f 0x18da521c1110509 0xf145208a2d945a 0x16cc0874a4581ae))) (q (q (w 0x10ac35f85b38bfe 0xcf419b8992948f 0xebc1d682ae866f 0xb7406483c49493) (w 0x13bc0d884e29497 0x19ec2754a4d89ea 0x19bc340863a949f 0x19be16e84a70782)) (q (w 0x422528c21704cd 0x24ec0e74a53818e 0xc7c012891c9277 0x295e024886094ab) (w 0x22961e188a5086d 0x16c62b585b10215 0x18f427f864d0d19 0x16142fe861694b3)))) (q (q (q (w 0x18c2172c00305ca 0x296e11588cb9196 0x18b434d86190629 0x21604286ea8c33) (w 0x8aa52ec32b0e95 0x29860848a5f91b6 0x1d62531c4cf0eb1 0x298c3aa4a6587c6)) (q (w 0x10da531c5730ada 0x43241bc62d106e 0x1d52533c38111a6 0x29a63ac84cf0652) (w 0x23c2535c8750211 0x182c14d4a6d8146 0x211c1f18a6894df 0x133c532843694d3))) (q (q (w 0xca435a87550c8a 0xcac3a24a658c52 0x29ce0b3815a94e3 0xe0c2b586bd0c61) (w 0x1aac32384368d7b 0x191e1f185570d52 0x211a53ac6b70ad5 0xf8c5134a7787ea)) (q (w 0x297652e8744944f 0x145c29286470eb1 0x29e61f188468c8f 0x1ada513c3dd144d) (w 0x15ac354c6a90d56 0x1d2a53ec55714f7 0x237c32e4a7f8876 0x121c236865d8ad6)))))) (q (q (q (q (q (w 0x45c45b48df8eaa 0x14cc1678318916f 0xccc3aa4a818e86 0x2a1632686309507) (w 0x1572543c0a30d79 0x29a2354c56b0d52 0xdd2534c94d0852 0x2161ee83ed010a)) (q (w 0x2a1a544c3ad0881 0x2a362148a8b8566 0x2a043a285330e8e 0x14d439e87510e92) (w 0x2a462c886be951f 0x15aa549c56b04c2 0x10a405180c9148e 0x291e21d84110dd6))) (q (q (w 0x14d439e8a8f0726 0x14cc3a38a690e96 0x29a63a48a810e8a 0x1cf44a680a31451) (w 0x271c29987470a6a 0xf4406083fd0e96 0x191a4e3ca6907b6 0x186c18a46478976)) (q (w 0x29fa30dc6bb0d02 0x14cc50d87490c8e 0x10f2323c36f06da 0xe6c3a586c7022e) (w 0xdb41b78647129a 0x1d12323c5330e8e 0x210452746818652 0x1d642678755090e)))) (q (q (q (w 0x1d2c3a884bb14f2 0x28a62998a1b0e92 0x1afc2f5c5ff0bd5 0x1d122ffc56b0456) (w 0x17fa534c2f51516 0x1baa540c099047a 0xf74208855d04f2 0x2a0436383ad06ea)) (q (w 0x5c44280690e7e 0x1acc35a86a714d2 0x1cf43a1870d0ad6 0x14540f085330e8e) (w 0x10ea1bac7510a6a 0x1cf454086c7075a 0x28a41ba87591172 0x1d1c29a84bb0e9e))) (q (q (w 0x7842998a1b0e86 0x271c25486470a2a 0xf1406486ea86eb 0x18dc21d83dd0822) (w 0xb642b586b70d56 0xdd41c9894d0e96 0x14cc4e387491436 0x1cfc13c86a886eb)) (q (w 0xdbc3758515110a 0x28a63a183dd080e 0x29a61c9894d14fd 0x28543a38a29150e) (w 0xf5403985149453 0x28a43ac84050a4a 0xbdc3a280170566 0x1cf43a3837505e2))))) (q (q (q (q (w 0x271c25485350a66 0x1d4425d87430e1a 0x271e1b6843a86eb 0x28a618e80270631) (w 0x2a2e3a587550d02 0x29fa547c27904b9 0xf4417887450656 0x191e1b6836f0c8e)) (q (w 0x77454ac8950505 0x13d40b88288952f 0x289c4234a9983ba 0x1d24323874b129a) (w 0x1d12513c5331436 0x1cf43a88a29151a 0x1d241ba87470a6a 0x45c1424a8d8a66))) (q (q (w 0x28a452387449537 0x14d439e8a8d0726 0x14cc3a483750e8e 0x45c54c4a47944e) (w 0x2a7608b8440951b 0x2a7e54086c7075a 0x14cc3a385350e7a 0x1a6c31c4aa183c2)) (q (w 0x286c5504aa38d32 0x2a743634aa18a66 0x1452552c3930736 0x289c52384a91542) (w 0x98c0cb4a278c8e 0x1cfa523c5110972 0x12ac354827904ce 0x2a2c2698a470a2a)))) (q (q (q (w 0xff43ac86eb0302 0xf4445183dd080e 0x1425d870d07b6 0xdd651383750c8e) (w 0x15aa323c3930875 0x285430dc2b30c36 0xdd416c82f10e8a 0x1d442998747144e)) (q (w 0x17ac11743758a62 0xdd653183748d53 0xb3e18c8a29059d 0x2a1a386c487149d) (w 0xacc194874b0c8e 0x1d1c50d82cf0e8a 0x14d429983d10e7a 0x15bc186830b0ea2))) (q (q (w 0x13543ac84d10eaa 0x1d3c3a18375055e 0xccc3a543758a62 0x29941bf48a38eaa) (w 0x422513c7450566 0xc3421d4a478146 0x19443518600949f 0x180628f844b0536)) (q (w 0x1a5432f883b08da 0x18a431886b50c9a 0x18a6159848706fe 0x148c30486430d21) (w 0x121c23646318536 0x18a619286288ca3 0x192432fc8d10701 0x1816302829a94cb))))))) (q (q (q (q (q (q (w 0x1d1450a8a690c51 0x135418682cf0eb2 0x1d3438587410616 0x1d1c3a8849b0e86) (w 0x1b1a314c75514c6 0x29a639e823d022e 0xd941b38a8314fd 0x1d0c3a78629055e)) (q (w 0x14c41ba833509f2 0xb6416746298a66 0x1a6c31c8a8b8782 0x28c1c04aa18c5a) (w 0x1cf43a18aa1154f 0x253451383e30e8e 0x29fc53187470ea2 0xd941b387491436))) (q (q (w 0x13443ac82af0692 0x14d42998629099e 0x1d3c1ba83350a62 0x35c13043758e86) (w 0x289e17482ce8c53 0xaba340c6810e86 0xbb44fc4a27944e 0x1a06340875493f3)) (q (w 0xa6a53fc0d70789 0x10ac2b546098c12 0x2a84422854c9543 0x1aec2b54845847a) (w 0x187e30f829a8d77 0xf6a31ec64d0c79 0x2a442b54aa981ce 0x2aae051822a9523)))) (q (q (q (w 0x1d42556c8510ea9 0x2ab43a848df91be 0x2abe4fd8754955b 0x12cc258804b05f1) (w 0xf8c32484369563 0x2a46548825c8c93 0x108c42183fd0e95 0x1582559c7471436)) (q (w 0x28c39e4ab5881e 0x182c263829a956f 0x2ae61c984408c17 0xee4558844311bd) (w 0x1d1415982a90e86 0xacc5364abb8ea2 0xff41ea86470182 0x14d439e8abb0e92))) (q (q (w 0x14cc3a3874506ea 0xdd43a789fb0ea2 0x160c06a80029577 0x21416c8643078a) (w 0x52c36384b10ca6 0xe6c221844b067a 0x237c1c284710726 0x1d343858741150e)) (q (w 0x1d443aa84870936 0x1adc35586370146 0x1ae434d865b0c5a 0x214545433d9542) (w 0xe4c1cd83790d8e 0x2a22042c7470e86 0x21142a686c714d2 0x1a5431b833d010a))))) (q (q (q (q (w 0x1acc35b86b50d56 0x121c3a3873d1542 0xf0a042c7510eaa 0x110219ec56b1466) (w 0x212316c43f06d6 0x1d64299853509f2 0x21655d8375156a 0x21231bc3fd1085)) (q (w 0x2aec31b874913f6 0x21645183750e9e 0x21231bc1710505 0x2161ba874f13f6) (w 0x1d04556860111bd 0x1d44159874d0e16 0x196e45c85608c03 0xbfc24d8aa50c01))) (q (q (w 0x196c3ac89fb0e8a 0x1d1c1ba84f9144e 0x1d0c04282af0a66 0x27ec34046b38e9e) (w 0x21415786b30e96 0x14cc1ba87430e9e 0x28545598a26810b 0x2142340c7430e9e)) (q (w 0x1d1c3a88755154a 0x14cc34080850a2e 0x1ace1ba874f13f6 0x1d2429286490eb1) (w 0x1d1417482f1055e 0x20ec34c869b0652 0x2abc28b87430e9e 0x12c4359874b129a)))) (q (q (q (w 0xdd43a780850a0e 0x21629986810ea2 0x1d3c0428573155d 0x42a042c53106ea) (w 0xa6434246498192 0x22603480888d03 0x562227c129089d 0x119429541598246)) (q (w 0xd4614b83508a57 0x114a297c4650a5d 0xa4c16544538252 0x80e09382028597) (w 0x65a1aac29706a9 0x4940cc4197824a 0x676092819c8333 0xbe20cdc1250335))) (q (q (w 0xa5c1a942f9852a 0x576091815c86a7 0x14b2166c2930599 0x49c100452d88ca) (w 0x67e092819e8403 0x138217ec29505f9 0xa5417d44e188c6 0x1256230849485f7)) (q (w 0x139224cc4610931 0x118424b44e588c6 0x1a1614b890c892f 0x273234cc46513ad) (w 0x119428646b38252 0x114609484508a1b 0x123235ac5731075 0x1174291448d88b2)))))) (q (q (q (q (q (w 0xaee14582ba8a47 0x612171c28d05c5 0x47c0f84185823a 0x7be08f81ee83e3) (w 0x13320a6c11b0299 0x116c26544cd88b6 0xd1614783448997 0xd0a1a0c28f0681)) (q (w 0x4740c14343851e 0x53e08d814e8307 0xada15cc28b0571 0x48422442b78516) (w 0x111e09084468893 0x222a225c1210895 0x15d43364425884a 0x1ade2158a408cdb))) (q (q (w 0x7fa35cc12512c5 0xa3417241ff824e 0x5e608e817885cb 0x280241dc9b312e1) (w 0x108453c4845852a 0xcde14783369117 0x248a452c4211149 0x246c492490d8546)) (q (w 0x160e2c18002924b 0xa2c2c5850005 0x15fc001457d8afa 0xe2c080028aff) (w 0x4b201ec5970079 0x16dc09645818b6a 0x16d62dc812c8b2f 0xa6a096c5bb0259)))) (q (q (q (w 0x181c14d45b78c06 0x15ae35f856a8537 0xf22d2c6ab0b49 0x1a6c2d0403d8d56) (w 0x168e32685a28b43 0x18322d3c64d0b4d 0x1a8c2df45b98d46 0x16fe35185c88b77)) (q (w 0x15f22e4c6a50c41 0x1a942cb457d8d4a 0x16de35285b68b2f 0x18122bfc6930afd) (w 0x19e42e146038d26 0xe33c80028b87 0xa6a2dac6790b69 0x190c2ce429b8cf2))) (q (q (w 0x181632186108b3b 0x160a303c6430c49 0x190c30445838c86 0x16562fe85948c13) (w 0x17ea2e3c5fd0b8d 0x17f42c245fb8bfa 0x48e09180168b0b 0x5a098c131002d)) (q (w 0x49400b41298252 0x49e0938016824b 0x5a2fec72b002d 0x1ccc00b460d8e6e) (w 0x188637480168c23 0x4fa00bc72f002d 0x3c09f40098012 0x4e009813e801f))))) (q (q (q (q (w 0x112209fc717027d 0xa4422344498522 0x112e148844a888f 0x111a224c4570891) (w 0x115c225444788ae 0x189614c844e8897 0x1aca229c45f08a5 0xda428646438532)) (q (w 0x114614c84508a1b 0x4fa094c2990251 0x1e8c2fe413f8f3e 0x18363d7860c8bfb) (w 0x1882308c7ab0c21 0x1e9c00b46218de6 0x19362178a46802f 0x222a33cc42b1489))) (q (q (w 0x10bc54346938ae2 0x1a8e155890c8d37 0x1d3c3a189ed055d 0xe5430446a5810a) (w 0x27ec32386008d57 0x28543a2856d0612 0x1d1c51384b10eb2 0x1424299850f0cb6)) (q (w 0x1d0c35282a905fe 0xdd424d84f90e9e 0x13d2042c531010a 0x260c0d88133092e) (w 0x2a3a300c9fb06eb 0x19fc275465b819a 0x3c00481268d4b 0x1afe06b8a2a8d67)))) (q (q (q (w 0x10fa374c415087d 0x22d43ac471787ba 0x1cbe4818a748e57 0x28ea399c2dd1469) (w 0x122445847378126 0x222e30385de8f3f 0x3aa45ac0470335 0x9a2486c269008e)) (q (w 0x160c2ef496380ea 0x152446c838092e3 0x1cf453480a311b3 0x275e04a810c939b) (w 0x2a7a4f6c2e7059d 0xd9c1b7851503c2 0x1d1c29a873d089e 0x286c3a1874f055e))) (q (q (w 0x2a02500c0850a66 0xeb428a86c703c2 0x28044e3843b06ca 0x1d1c29a873d089e) (w 0x286c3a1874f055e 0x15924e3c0850a66 0x1d6445c8a018a4a 0x1d3c15789c70ada)) (q (w 0x23b451549c78e86 0x2640f0822b0bd2 0xeb41b686c70a2a 0x113c316843b14d2) (w 0x30404285330e8e 0xabc1fe834907aa 0x1cf44e387430e9e 0xb7430d49c78a6a))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c18482cf0e8a 0x286c4e387470ea2 0x2143a987490a66 0x186e064864c810b) (w 0x10ec1da81130dd6 0x2142b58865087e 0xaa43a385350e7a 0x1d242998a1b138e)) (q (w 0x285626d89fa810b 0x15b42b987590eaa 0x2492519c9c70e9e 0x1d141c982b30146) (w 0x2141ff89ed0876 0x1cf43a389c71466 0x1d443a185350a66 0x24960518a3a810b))) (q (q (w 0x32418a89130215 0xbf2489c1150dd6 0xc7c18c89c7808a 0x13d40d889829467) (w 0x27a435d4a4189de 0x29163a98755147e 0x291e050809d0b09 0x2544a24a79821a)) (q (w 0x4c0048932950f 0x92c0ed8a89801e 0x1d3c1428287049a 0x2a3e11e8a2e9517) (w 0x1bac54fc0c91455 0x2a8608b81150d8e 0x197a552c4bd0ea9 0xf5232fc5ad0736)))) (q (q (q (w 0x14c40424aaf866a 0x2ace4eb86c6810b 0xe6c1e18aa30d69 0x24c5354aa38676) (w 0x2ad63a3853b0e7a 0x45c36380c91546 0x10ac3ac85190dd6 0x10441ee87550c5a)) (q (w 0x2143ab83fd0e92 0x1d0c3a782af081e 0x22ac1e14aa38ea2 0x2aee48283809157) (w 0x2af61cd80950786 0x12ec53e4abf8676 0x14641ee89fb1583 0x103c3ac80850eae))) (q (q (w 0x2a8c3a1874f055e 0xabc1fe87490856 0x2732551c7430e9e 0xcec08b86c70736) (w 0x14dc29c862d0e8e 0x1d6428c83fd0e92 0xabc0428757081e 0x273655187430e9e)) (q (w 0x236250dc5371435 0x8dc14248d98132 0x2a8c50d89cc9587 0x1d0c3a782af07fa) (w 0x1b1c0648abc939b 0x22ac2ad4a1b822e 0x155a455c279019a 0x23ac1e084ff093a))))) (q (q (q (q (w 0x196c27e83c2893b 0x134c2794aa38ab6 0x2af64e6843a89a7 0x12c2562c8d3020d) (w 0xda42b24ac78976 0x29860f58a609593 0x12e4565c1ad09c9 0x25432f4acd8962)) (q (w 0x45c363833b1542 0x1b1c0648ab50cbf 0x2ad608a81170dd6 0x2362567c0250245) (w 0x18b415748d9847a 0x1d5c55a87430e9e 0x2545334ad1810a 0x266427f4ad38736))) (q (q (w 0x2b5e06485b095ab 0x2b662cb86650919 0xdfc25089e90c5d 0xcec16e82b3088a) (w 0x1ad44a98a3e8c5f 0x23c24a9c519088a 0x16cc33948f18566 0x295c51489328b67)) (q (w 0x13f42a443cf879e 0x14e439e8a690456 0x16b43a888a1105e 0x25451588f115a6) (w 0x2b6e08b86c70736 0x2b7608b8ad30d8d 0x2a3c56fc5390e79 0x28aa547c519155a)))) (q (q (q (w 0xf54060856b10ca 0x30456d843e95c3 0x1b1a56dc3d50e8a 0xd941d6874715c2) (w 0x2b443a48abd0746 0x27343a1874f055e 0x27840548932875b 0x10ec1d1891a93c3)) (q (w 0x1d0c3a782af075a 0xfb445543ad939a 0x132426388b09157 0x2af60f08500939b) (w 0x2b32568c2d907a1 0x3345514acd85e2 0x2a2c5524aa387da 0x155c22184b10ea6))) (q (q (w 0x18d44b086a709fe 0x2afc1e186c70c72 0x1bac3ac80c90a32 0xc3418484151172) (w 0xeb43a7874307ba 0x18d604287570676 0x18e606483ed0785 0x2a2e56b81150dd5)) (q (w 0x9a2552c7490882 0xf02571c0c103c2 0x9245214a5994b2 0x18d631a874695cb) (w 0x1d543a982dd12a5 0x11443a889fb0962 0xc3418486350a6e 0xeb404287570e9e)))))) (q (q (q (q (q (w 0xeb43958393087e 0x18d655287490e8a 0x159a395c74f1511 0x149c3954a8987ba) (w 0x12360b2848c95cf 0x284233bc5870ced 0x12f42ab4a1186d6 0x156c0d384ca95d3)) (q (w 0x14dc4fd44cb8aae 0x267e242899e95d7 0xc52576c2d309dd 0x8442914aef856a) (w 0xbea578c5450a9a 0x12342a44af38616 0x88c0f7448d8a8a 0x16dc332848c95eb))) (q (q (w 0x180c32083fa8ccb 0x140c1118ade87f7 0x13fc03283408447 0x88c1c046038a02) (w 0x182433a84ca8447 0x187e30f86028997 0x239c57689e10721 0x19063a787430ace)) (q (w 0xbdc32083c90acd 0x14dc34084b105da 0x14645744641899e 0x39c17b83d68ceb) (w 0x2b7e10b852e93c3 0x43257bc3cd04d1 0x299421b4af98146 0x2bee1fa843694cb)))) (q (q (q (w 0x223a57ec0e30dd6 0x2944994aff85aa 0x1d41a940a98152 0xbb44fc893387ae) (w 0x1d1a580c2a907fe 0xc44195874b15b6 0x1d1c56e843e95b7 0x2b6c19a832b0e96)) (q (w 0x2c0e1a983d095b7 0x2902582c115087d 0xacc46f4b0785aa 0x14d439e4b098ea2) (w 0x2c3608b83b49617 0x10fa56dcadb0ead 0x8dc5174b0f8cbe 0x2c4622082850726))) (q (q (w 0x1d1c58881171565 0xcac3a587570a32 0x2ace2b588650eb2 0x1cf415980990d79) (w 0x1af629885350ea2 0x1b1a588c2b306fd 0x2141c983af0d7a 0x1b1c1cd869a8d7b)) (q (w 0xacc35e8441022e 0x14d439e85310ea2 0x2acc195874b0e8e 0xebc54786c68d37) (w 0x1af63ac84410726 0x1b1c111833515c1 0xe4c1d78aad1462 0x22cc4b088d10876))))) (q (q (q (q (w 0xe6c54742238a32 0x1d6435e81170d8e 0x2a3e03b89628d7b 0x1452559c18d09c9) (w 0x2acc2584ae18956 0x6341354ab38972 0x2c561d384409627 0xe9c21d46358c6a)) (q (w 0xa8c2478a40962f 0xeb44f88aa49633 0xf5419a850293e3 0x28c429d8a68954b) (w 0x1a6c21f87590eae 0x27c41c9832b0e96 0x18d258dc32b0e96 0x27c458d83ff0872))) (q (q (w 0x1d2c34d8311075a 0x14ec39e46358656 0x45c36389450126 0x1a6c31a83a70882) (w 0x1a6c299832b0e96 0x1a6e57f84408c6b 0x29d448180c90785 0x2c543a349f18676)) (q (w 0x1004375874913e2 0x10fc1ee88b9082e 0x1d2c31a874f0e86 0x42a4f8c7570656) (w 0x2c5643980c111da 0x18d42b3830b07ae 0x2c7626d85669637 0x192608a86490dd5)))) (q (q (q (w 0xeb458d8a8b0e91 0x2a2e4f8832b0e96 0x1d458dc2fb07ad 0x2c7e51c8353001a) (w 0x1d1c56d865f0e91 0x27c43ab832b0e96 0xcac3a58a8b162e 0x2ac4247868093e3)) (q (w 0x292a545c4cf111e 0xf74558c8730c7a 0x10043a484170dd6 0x18d4195874b13e2) (w 0x1d4c5458a1c95b7 0x22e4209840115b6 0xc443a7874313e2 0x27c6195874b0c6a))) (q (q (w 0xf7434d8ab10ea5 0x10043a484170dd6 0x1d2c4f88085087e 0x1d2a34dc6350656) (w 0x53250ec32b0882 0x90411e80970b8e 0x153423883830caa 0x2c2424382b30896)) (q (w 0x13e424d85310ea2 0x20bc4f788d113e2 0xcda04bc7551166 0x2bbc1e283250196) (w 0x25c3a982dd0e66 0xe9c1d787470d8e 0x240c44e8a1d0726 0x1c2c3a68a750d76))))))) (q (q (q (q (q (q (w 0x1d2420b86eb07ba 0x27c4042843f0802 0x1d5431a832b0e96 0x2b9c2b140978d36) (w 0x53654387468197 0xc961d786c7074e 0x27c404285c78876 0x2a8234dc32b0e96)) (q (w 0x1d2444ec87311da 0x18d434d8401143b 0x25e195874b012e 0x27c404b85330e8d) (w 0x102c20382ae812f 0x12e41868aca880f 0xb642fa46358962 0x17d61ea83d7066a))) (q (q (w 0x13ba34dc4d10961 0x24cc1e849f189a2 0x9ac03982029267 0x16fc0c14ab184ce) (w 0x258427f45bf8b02 0x100421d4acb9166 0xa9415483ac95b7 0x2bbe34084b095cf)) (q (w 0x2a22584c3dd0875 0x2c4258bc4a10976 0x12ec2b14b118676 0x2c8e04981089643) (w 0x2c96186830b07a1 0xc62593c4dd0ac5 0xb6442c4b2985d2 0x2a8e13c8aa29657)))) (q (q (q (w 0x2b3431a82a91265 0x210c1b28932965b 0x2cc6423874a965f 0xb3a30ac03b0c29) (w 0x210a599c31905a2 0xb9c4994b3586ca 0x2ce6060810a966f 0xac41bf833507b6)) (q (w 0x6b40cb4b3b8632 0x1d44222846c967b 0x2cfe18c885b0562 0x158a5a0c8230849) (w 0xaa459b4b4389ae 0x42c0628a78968b 0x2cb61788b2c968f 0xae2203c40707ad))) (q (q (w 0x2d261c0837f003e 0x2d2e15784d50acd 0x132e2ab83070995 0xbd4413c8270971) (w 0x2bfc50883b0969b 0xdac59a43b1899e 0x1a6e174869a966b 0xf5c1e7c075079d)) (q (w 0x10da5a7c2f11086 0xcbc2db48399072 0x25344234b518c1e 0x2d562db860e96a7) (w 0x11bc0108b51056d 0x1d343aa88df090e 0x106a46fc0970e82 0x1a9c2654b51854a))))) (q (q (q (q (w 0x210427387410e9a 0x2d5e3ac849b0a32 0x28d25acc2bd15d5 0x2a45ac8391066a) (w 0x12c43a482d905ea 0xe4c5ab84cf0c82 0x2a0c1d086c7073a 0x11443a587571662)) (q (w 0x2a604b87450e9e 0x27bc222837711bd 0x1d44423839d1166 0x51423746418a6e) (w 0x8842a344898912 0x99a541c46f11bf 0x12ec2518b3182e6 0x1cfc541848509de))) (q (q (w 0x1a5428081e103d6 0x27bc3208a7510ba 0x111442088b312c2 0x14ec39e85370ea2) (w 0x184c2ca80328c83 0x11b42378021056e 0xe8424486410a82 0x111445989ef108e)) (q (w 0x1cf43a880a90ea6 0x25c1bb853b0a6e 0x1d2c5a987570e96 0x1a0423a888e8067) (w 0x165618489f68153 0xf6a320c40d0ac9 0x13ba4fbc34f01ca 0x28441574a838616)))) (q (q (q (w 0xc7a5abc4cf15fe 0x271e162885b138e 0x28ca5acc0a30d6d 0xc2c1ba4b5b857a) (w 0x2a0e5418a4086eb 0x28f21bac37513f5 0x14cc5a94a3d8922 0x7ba019c74b0066)) (q (w 0x18243484b538bba 0x217430a84a296bb 0x1d342228a75148a 0x1d5425e80970e82) (w 0x34c08546158ea6 0x29bc5238944948b 0x2902523c3f307de 0x20d43324b5f890a))) (q (q (w 0x199627387410e9a 0x1d2441ac3dd169d 0x1d143a5803307c6 0x14dc3a84b61812e) (w 0xfcc1f78b610c2a 0x1d5c3a5803307c6 0x2bf45574b638eb2 0x16e415c873f06fe)) (q (w 0x291c4798001148a 0xf7438587410e9a 0xf8c3a483f307de 0x191404b874b0066) (w 0x21cc54288ed1082 0x1d1c5a78615086a 0xf7404b874516c6 0xf8c3a483f307de)))))) (q (q (q (q (q (w 0x1d643ab874b0066 0x1d1441a80328003 0x146430f4615812e 0x1d442228a751332) (w 0xfbc3a0874d0a6e 0x1d2c01983e307e6 0x187e3a387530eb2 0x146429c8ab70cc9)) (q (w 0xcc1f983ef08ce 0x1d645b0861f0e96 0xf52000c7570002 0x13fc332c3351672) (w 0x2cec16c84a10aa6 0x23b4542885d1332 0x1d44222887314ea 0xf8c3a483dd0002))) (q (q (w 0x25c3a2874b0066 0x1d645b0861f0ea6 0x187c1bb894d0eae 0x1d643ab874b16c2) (w 0x2c2a2a9c5330003 0x2a1433283810146 0x154c3a3887311da 0x1d641f187490002)) (q (w 0x10d401983dd0e96 0x1d1a000c0330e96 0x133c54445538a6e 0x28cc26d8a888c3f) (w 0x12841de810a8ccb 0x11b424284ef0976 0x21744f786650562 0x21cc53a88b311da)))) (q (q (q (w 0x228c30f8753088a 0x1d243ab85530ea2 0x25c3a280330002 0x23cc2dc8b48877b) (w 0x187e542868c8aa7 0x228c332c4cf0acd 0x1a36000803307ba 0x1d344398a850aa5)) (q (w 0xf7c23380970e82 0x1d2419d803307c2 0x154e3a583bd0eae 0x29bc58b82e10b09) (w 0xdfc282801f00be 0x2a1442e89990702 0x1d44222887314ea 0x1d3434687530aa6))) (q (q (w 0xf84000870b0e82 0xcec3a5803307be 0x10d43a48757077a 0x18541dec0330e96) (w 0x154e0b38158886b 0x185643a8af90e79 0x1a3629b87470a72 0xcc1ee8b1507a9)) (q (w 0xf3c2fa470b877a 0x111453a885d1332 0xf7438584350ea6 0x1d141de80010066) (w 0x1d5c3468751012e 0xce50a82ae8003 0x21dec2a909c1 0xf3c1e844358a66))))) (q (q (q (q (w 0x18521e7c2e7117a 0x1d1c00086158a6a 0xb0418f4001886a 0x1a3619d8380886b) (w 0x2ab2385c33b06fd 0xcec53348358a32 0x2c1400048bd812a 0x25f6420897c948b)) (q (w 0x27f4524814d0d8d 0x291420a8441029b 0x29163a1874f0002 0x291e1e089050709) (w 0x1c01183550721 0x2a2615e8a67923a 0x291600081151489 0x1d1416289fb1069))) (q (q (w 0xb161c9874f012e 0x1c2c31589030c71 0xac416287470676 0x107415186a3061a) (w 0x2b9c220843f0726 0x1d2404b87450002 0x1a8e52286eb0eb2 0x2baa41ac5371559)) (q (w 0xb12556c3190616 0x146441a8aad1582 0x1d1400083a713fa 0xfb43a1874f012e) (w 0x291437587590e92 0xcec50d42c58726 0x41628747106b 0x1bac3ac874907da)))) (q (q (q (w 0x1d4a162c6a3148a 0x29d447584b10cea 0x1d643a483ed0eaa 0x13e43408a4f0dd6) (w 0x291420e830910b6 0x457382c50876 0x2bba50dc0970e8a 0x25c3a2885b09f2)) (q (w 0x1d4c32e8b3e955b 0x286c2778485155a 0x291420e8309149e 0x1d1457382c50876) (w 0x1a8a162c001012e 0x1d643a483ed106a 0x416287470dd6 0x2c541e942c5948a))) (q (q (w 0xffc1738319070e 0x25c3a2800113fa 0xeb21e9c7430e9e 0x1d1c00083ff0d7a) (w 0x2c3232ec2c507a6 0x1a8e0008ae70546 0x10fc35182230759 0xf4c3a380010cba)) (q (w 0x2902111c759058a 0xeb416a82d11442 0x1a8e1ff8b368cbb 0x2b9c1e982230cba) (w 0x13e404b87450002 0x2344a24223858a 0x1d1415e8319108a 0xffc1d6874f012e)))))))) (q (q (q (q (q (q (q (w 0x1af43a343d38002 0x10ec1ff83ad07a6 0x197600082c50446 0xafc340882b0971) (w 0xbc45148319063a 0xde42a246bd89f2 0x2584417846d09fe 0x121422288b313de)) (q (w 0x1d4c58c8a4d0ea2 0xf4c3a385190d7a 0x10ec1ff83ad0cba 0x1d1400082c50446) (w 0x88e3ac874f012e 0x2914573841d0b8d 0x88c3ab80850546 0xc9404242c58002))) (q (q (w 0xc9600082230eae 0xc9421d83d30589 0x18543a342c58002 0x88e1118757058a) (w 0x1d1a162c8b91695 0xc9600083a7161e 0xb6419283dd1469 0xb443a383190676)) (q (w 0x1d1457382c5074e 0x88c3a1874f012e 0x10fa192c7570002 0x1d0c3a788b90c92) (w 0x15ac43280010446 0xeb61688a3286f3 0x1d1419283790546 0x28ca192c749012e)))) (q (q (q (w 0xde615182d115fe 0x1d5c2208ab50e91 0x2c2a192c001064a 0x2141d786c7047a) (w 0xf4e427854c875f 0x14c43a88487075e 0x419283930eaa 0x1d1c50e8440875f)) (q (w 0x419283af0a66 0x3ac03a8ae0875f 0x99c1348563032a 0x8ac2a381e10a2e) (w 0x28c2d688a1105e 0x1cf437587490c36 0xaf444e87468b8f 0x2d5c1d646159466))) (q (q (w 0x19e439f43ad8546 0x1cf43a485c70146 0xf74220853514d2 0x1d1c242843b082e) (w 0xc6416c83ad0a66 0x1d0c3a7888f05a6 0x1d1419283af010a 0x18541118001012e)) (q (w 0xa8c1d783ad0882 0x1d143a48325010a 0x88c3a1874f012e 0xf3c0a643258002) (w 0x88c19284010876 0x25c3a287430e9e 0x15b43ac40018002 0xaea0a6c001012f))))) (q (q (q (q (w 0xfa42db860f003a 0x119c4818913078a 0x1d4c4fd85ab05ba 0xb1417f84db0216) (w 0x1bac1d189fd0192 0x10fc32f81150e8e 0xb5404288b90eae 0x1d043a6874f0e86)) (q (w 0xaee29385648447 0xc9621f865f0eae 0x14521d6cabb0781 0xcec3ab8531089e) (w 0x1cf404c83ad066a 0x157c14282450426 0x1b1c19283dd0872 0x27f4524872b0e8e))) (q (q (w 0x136c26e81dd05ba 0x223c27784f50ea6 0x1d3c3a183930446 0xc9629385628447) (w 0x13cc24981a90195 0x298c44784b71516 0xf1452582d90ea6 0x32408585ab1206)) (q (w 0xf7445c84130dd6 0x88c220843b022a 0x1d143a4874f0e86 0x287c0a6800114ba) (w 0x88e56a862a8197 0x8b21d6c59104bd 0xc3427743af8bd6 0x15d400043e9855e)))) (q (q (q (w 0x1d1c58e89fc8b6f 0x1d0c04287570cbe 0x10fc0a687490e9e 0x1d2c00085730eaa) (w 0x1d541bc88b90b6e 0x43a787430ae6 0x5342db874b0196 0xaf4544831e810b)) (q (w 0x1d243ab865f0e8e 0x110421d88b9081e 0x1d0c0a6874f010a 0x171e06585b70e96) (w 0x23441e28b2b0705 0x2542d585ad1206 0x14cc3a3839b1542 0x45c36380c90b8e))) (q (q (w 0x10ec1ee84170dd6 0x53404284410e92 0x2162db874b0196 0x133c15783651471) (w 0x1dc1a940cb89b6 0x1d0c0658566829b 0x2b72065c4010e9e 0x2bfc51c8747066a)) (q (w 0x1d5406582a3074e 0x10043a1843f0ae6 0x29c43a5856d0eb2 0x2892065c0850002) (w 0x10041e782af06da 0xf522dbc74f0e86 0x149c3428a5101d2 0x1c3958a250d72)))))) (q (q (q (q (q (w 0x6c40ee828105e6 0x252c2778319123a 0x27f42db82d505a2 0x10fc5a783cf022a) (w 0x1d2c3ac87550802 0x32c2ba856d0ae6 0x214000874f0e86 0x10ec20080968197)) (q (w 0x21400085750e96 0x6c42b140018196 0x4d409c81de810b 0x148428f89cc812f) (w 0xf3e06683c28197 0x1d9a2dbc32b0ec1 0xccc3b845c78666 0x186e19687708c2b))) (q (q (w 0x1d9a315c1730375 0x171c3b846498656 0x113622684b88cbb 0x157232fc4bd12d1) (w 0x122c4e646bd84f2 0x1cae0fb80088dd7 0x1cfe06780d30b09 0x104620a8411055d)) (q (w 0x3c38847438876 0x159a3a2c76b0026 0x146427f474d881e 0x20d6071826a8e9f) (w 0x154e01281c50aa5 0x7223a2c0090e89 0x644135484f88f2 0x244e0e981ca913b)))) (q (q (q (w 0x73a4b4c0510641 0x241a49dc93b02ba 0x73a385c70b0676 0xbc45974907805a) (w 0x27ce1b589f29437 0x28761eb807507a1 0x235250fc19d0391 0x64417d48d5812a)) (q (w 0x28d61378a0307b6 0x291622785150a79 0x186615986191621 0xf1e1e3890506fd) (w 0xeda52ec1f704cd 0x2bc21d9c3b3054a 0x1dac3a243b796ba 0x298e12582848e8b))) (q (q (w 0x159a534c1fd04d1 0x5ac0ae4a718362 0x2a860aa81c89513 0x2ab6135807304cd) (w 0x18cc557c5d90375 0x324215810a956b 0x14241b4852e956f 0x2aee0ec84f28a13)) (q (w 0xf52560c0550639 0x2c1c1ba4ad591ce 0x2b9e0f5850095bb 0x80a32cc65909fd) (w 0x74c2794aef842e 0x1a962b486a495e3 0x128c57ec66b0371 0x2c362ec81be9617))))) (q (q (q (q (w 0x151a587c06f024d 0xcb43dc4b11905e 0x2c5e0c7826a962b 0x2cde0928123039d) (w 0x2ce625c8b3d0961 0x6ec335c66b0949 0x2cf620686f69677 0x13fa59fc2b108e5)) (q (w 0x7ac2814b4b888a 0x2d7623481bc969f 0x2d561458b55056d 0x8a25b0c9990a05) (w 0x115c4ca4b6383d6 0x76c1414b658522 0x2da6277880096cf 0x18425b5c98f0a8d))) (q (q (w 0xd9c1eb4b6d8666 0x13825b7caa906a6 0xd9c1a94b718362 0x2904169831e96e7) (w 0x10145648ad496eb 0x96a202c9b3054a 0x159a564c1e304e6 0x10fc0c04ad589be)) (q (w 0x27662b489d896ef 0x15625bcc2d3123d 0xb4448f4b7b897a 0x2dfe222850096fb) (w 0x2e06259830b0971 0x25c1c32b0fe1 0x17540dc4927924e 0x23860a488e08bab)))) (q (q (q (w 0x1d843b883290ecd 0x1e2c0638704970b 0x2e2642487ec970f 0x173249fc93f0ad5) (w 0x18320c1c1830b06 0x1736402800f0012 0x2e2e0ea81d10011 0x1e1400780090e29)) (q (w 0x49409181c8971b 0x48e09f800f0012 0x72c0e48041159d 0x2e360098b8c959f) (w 0x48a5c7caad159d 0x2e3c13541238026 0x14ba5c8c187171f 0x2e4e2b3856306de))) (q (q (w 0x2c4635684871621 0x22aa5cac1ad09e5 0x1522455c33b0a32 0x1dc1ed48399072) (w 0x5b40b481c8972f 0x8c611882669733 0xd9c1a84b9b835a 0x26ae4d5852e86a3)) (q (w 0x20025cec88d035a 0xcac3e24b9f8666 0x2e8e19587c29743 0x99a5d2c4dd15e1) (w 0x26ac2964ba78426 0x26ae19589b68a5b 0x26de1f183e50e11 0x2ea63c083e50ddd))))))) (q (q (q (q (q (q (w 0x24425d5c4cf09e1 0xbea5d6c441074e 0x17ca5d7c3db1406 0x27f22f9c9d31356) (w 0x80c13449d38616 0xfd43f34bb1931a 0x1f0a4dbc9b70df2 0x146440a49bd937a)) (q (w 0x20de41b868c9767 0x1b5a5dac4450ed9 0xc342704bb78666 0x15942b181911773) (w 0x2ef610d8ba71777 0x12e25dfcba70509 0x14c45224bc18322 0x2f1619587b49787))) (q (q (w 0x10725e3c4830a79 0x253a5e4c2a3054a 0x2f2421f494f936e 0x644298844e936f) (w 0x29a403a8aad0a2a 0x2ee42b2444f802a 0x2f2e10d8bb98ac6 0xd425decbbd0509)) (q (w 0x145429983518796 0x8c01481cc8797 0x2f362b784ea8053 0x2e640e680430339) (w 0x2f3e0b681690266 0x2bd25e8c48709d5 0x3a202fc20700be 0x75c27a4af58092)))) (q (q (q (w 0x2f562d280f497a7 0xf125ebc4cf0ac5 0x2f2421d4bd985ba 0x2f7607183d497b7) (w 0x128a32cc65908d9 0xe6c46c4bdf82fe 0x2f8601888b091b3 0x2f8e2b685750fe9)) (q (w 0x2136222884d0d75 0x1d2a523c33b148d 0xe6c365494d929a 0x14ec1cd874697cb) (w 0x1b4a5f3c73d0d8e 0x1b225f4c6c90a76 0xe6c3624beb8736 0xe5c1cd86d697db))) (q (q (w 0x1f241d086d297df 0x754123828897e3 0x2fbe5f78bf097e7 0xa0a44dc89b0ab1) (w 0x10c0e44bf183a2 0x29242204bf5839a 0x1a3430f850497ef 0x5ac0e6461f8676)) (q (w 0xa8c5ba416b82de 0xa8c17e831c96eb 0x2fee0c88a5097f3 0x2ff60ee81db0e89) (w 0x11025ffc403087d 0x28a45604c0193fa 0x40401f804e9583 0x14a4157403f81f6))))) (q (q (q (q (w 0x114e14c84528203 0x1142321c45f0c85 0xddc494445188be 0x138e23184e29807) (w 0x1652602c11114c5 0x10ac53f4595852a 0x1ace00986b294ff 0x279a2fcc56d0bf1)) (q (w 0x10bc55349e78ade 0x1a36213868c954f 0x18e2525c4291495 0x10c408546398856) (w 0x21fe215887e980f 0x2d9257cc42f15f1 0x15cc5e84b658242 0x28e64628a3897a3))) (q (q (w 0x60a55fc427157d 0xab42024183823a 0x101609c8bbc855b 0x28c2428c57310a1) (w 0x10a43374a318ada 0x27b615189ec8cdf 0x2732569c42f15a5 0xa7454549cd88b6)) (q (w 0xf1e21383c69517 0x32a375c4590dd5 0x10ac45e40cb88b6 0x1e7e22c879e917b) (w 0x29e246ac42f11a9 0x10b44784a79885e 0x2c7e4628b1e91e3 0x2b60568007015d)))) (q (q (q (w 0x12c4259804b05f1 0xbe609f86b2815f 0x19d20fec1fd089d 0x10a4399444f8ae6) (w 0x1ace1518a8a8ceb 0x1862385c4270e15 0x109c5234619885a 0x10b6216862e8e67)) (q (w 0x1a02317c1ad09c1 0xa0a523c47f0a22 0x142c56f4a8b92b2 0x1241e682fc95bf) (w 0x2e363c28b8c977b 0x3026002800701d1 0xf52605c4011439 0x11142374c0d87ba))) (q (q (w 0xb423d8a88981f 0x3046122828288f7 0x672609c32b0de9 0x12b40258c15835a) (w 0x7245fa8c14982f 0x30666088122982b 0x186260dc2b308e1 0x118c278461985ba)) (q (w 0xacc4084c1d88c2 0x30542794c1f8f8a 0x308e025831c9843 0x90a612c32d0f79) (w 0x2042613c5970bda 0x12c0cb4c29890e 0x158a0cbc4b30962 0x14c4c54c2b8a5e)))))) (q (q (q (q (q (w 0x30b613c85f89317 0x13962598b8109c9 0x2cda5c0c487101d 0x2e2c0078b378026) (w 0x30be0e881d5027e 0x2e2c00780130bf9 0x1f22618c1d503a2 0x30ce3f987d90d1a)) (q (w 0x129a464c8c90fa9 0xa941664c3585ba 0x133c1e684b0859b 0x30e61788a28986f) (w 0x13ca61dc895049d 0x11dc18c4c3d89ba 0x30fe07b811888ef 0x2524620c8b504d1))) (q (q (w 0x9044584c438272 0x1b40ad82348483 0x10042b34c45800e 0x24d2624c4cf188f) (w 0x133c279493583ba 0x2f9c08b894c9897 0x2f9e24984f4929b 0x313626e852d164d)) (q (w 0x27f25cdcb9b09e5 0x16a40834c4f882a 0x16a61f68abe820f 0x202255fc27d0259) (w 0x1732628c8050a32 0x3c00988ad0a32 0x1f0a629cc510012 0x315e40c8c55865a)))) (q (q (q (w 0x4a262cc1910965 0x117c004800f0026 0x31760f982f898b7 0x317e40d85191031) (w 0x31864a481c10505 0x3aa631c1a30b7d 0x3196556826b0092 0x1d8a633c0950d19)) (q (w 0xa4c18c4c6997d6 0x121c2a34b339666 0x3945cb826898d7 0x31b60c88b8e972f) (w 0xa6414a829f1565 0xc6e240831a9567 0x120606280c30b09 0xf5a2c2c0910b09))) (q (q (w 0x7cc1324c6f81c6 0x99606d826498e3 0x2f32639c1df0505 0x2f2a5e6c9510cf6) (w 0xe6c3464bcb8272 0x86c317856298eb 0x5c424c824f0546 0x2e4c1de852e98ef)) (q (w 0xf3463243bd9772 0x30fe61f828498f3 0x31ee1de81b11725 0x31f627281b10965) (w 0x303263fc2d907b5 0x29ec2fc4c0d866a 0x7742794a7b8ada 0x2b3e0728ace9903))))) (q (q (q (q (w 0x320e12681170511 0x8f41cd80991351 0x32160f5822a9353 0x1b4a44dc89b0a01) (w 0x14dc3694c87885e 0x9a43654c89885e 0x2c3c5f4851912f6 0x21141e682f30046)) (q (w 0x1b041ee8319063e 0xddc20086e50806 0x1b7429986e3088a 0xaf451086df1912) (w 0x1b6c1fe82af190e 0x21160c083ff0d9e 0x21144bdc42b0da9 0x322621886d0908b))) (q (q (w 0x4c3624845908a 0x1b6c00486db001e 0x3c00480168d8b 0x492645c7fd0026) (w 0x1c62646c0130012 0x1eec009800f0012 0x1ef40a48760991f 0x324e1ac8b549923)) (q (w 0x220a64ac5d91105 0x31c37c4c97917e 0x326e085887f1933 0x19ae0bf866b1105) (w 0x1a1e28086870371 0x3276230846309dd 0x1e1c3bf86190ef9 0x326230cc7890f1a)))) (q (q (q (w 0x178c1144c9981ae 0x7ac222814917be 0x5040b981c88bc7 0x28c04986d2993f) (w 0x1d6c0bf876e9943 0x4c00488ae9947 0x6740e54ca5801e 0x329e0ae8005004a)) (q (w 0x32a636580950ef9 0x328436480950ec5 0x6ec43b887e9957 0x32963f58ca4995b) (w 0x3c00980090bf9 0x4c2e64caf8ff2 0x325664a856a8b9b 0x32b2658c1490ba9))) (q (q (w 0x32ce40a8cad82fe 0x8b265ac56f0d75 0x31c5914cb78146 0x1740f4822e9973) (w 0x57c108812c80bb 0x28142d7421188ba 0x18e65168638940b 0x30ca65dc8bf0c55)) (q (w 0xcec5a74c33950a 0x151c2348b62969f 0x21042b586950bd6 0x1dbc0a4880a997b) (w 0x2f7a65fc1bd1106 0xdb41da4cc1897a 0x1d8c6558a609987 0x54e0a981cc94c3)))))))))) (q (q (q (q (w 0xb44662c1150881 0x15b42ae4cc78632 0x4143218caa8abb 0x45c41584b9018e) (w 0x1574358886503b2 0x290466386f704f2 0x2bb425d8a290a9e 0xb44220843b07ba)) (q (w 0xc6415782d309ea 0x15763e68795063a 0x1f22663c86510fd 0xfbc3044cc98666) (w 0xfcc1f78a6e9997 0xbde17b84b8999b 0x1f4a1f9c3f31995 0x8e42c34ccb9992))) (q (q (w 0x2abc2b54ccf8476 0x1f544648ae699a3 0x334e1a789e495cf 0x128a334c6690d29) (w 0xbc450e4cd593d2 0x33666678a6e99af 0x29aa66dc0d30af1 0x31c37b4cdd9956)) (q (w 0x12f466a8cb499bf 0xeb61d6856a99c3 0x338e0eb81d30e39 0x1e5416782a50ab9) (w 0x134417484b6859f 0x230417889288abb 0x24a406b8a9099cb 0x331c2b54ce78f8e)))) (w 0x33a63e389290ada 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(20,96768768532615),(25,76473450457222096153542850),(30,1878041729362509835),(31,8117486221324924985492),(46,11437247068317056983059),(47,1378133375638200343),(66,139104596926637),(68,116560246309013),(75,131953543487662),(84,1139543762806857955),(86,117659959230615),(87,8707921672962785788108),(101,37783248910037095450738722),(118,119859250954395),(119,138552827412575),(128,76473598022154291630325941),(131,202866203770902),(145,8412526042313250930856),(146,873792345753075846),(147,873796743799586950),(148,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873797843311214726),(159,107214464712872),(166,1089988771796639923),(167,10847144907794660253702),(169,792729753027199111),(172,819750800968704134),(173,1035923583082487942),(174,1035927981128999046),(181,128104850071694),(188,2170465435547780508135207559380998),(192,1835103),(193,163425616307353245215308726278),(194,10994736881380184383498),(203,8707921672960638042284),(204,1053944579064430763),(205,1053937981860438154),(206,1053944578930204810),(207,1053944579064422538),(247,11289668611578937106450),(248,11289920815357093109778),(254,1099011912291967123),(255,837769598262837394),(256,1089973376620331187),(257,1089971177462849682),(264,14905496164052754554914),(273,1544798451580813394),(280,102816753836202),(288,2028448957263792785910361177210905),(306,842270998262947987),(333,1805998431794724930),(342,139102919499930),(347,1468220762757849094),(348,1468229558850871302),(349,139104530170037),(354,76473229087284363116740802),(357,963883583378350214),(358,1035945026109628550),(359,40047658884367133403066093822995513403),(369,12175256455500821782538),(370,262466865186225991416331452422),(379,1058470171944239243),(380,1026919683100868776),(381,1053955576194228362),(382,1053962173263995018),(397,8523418192982236782734),(402,139104530301109),(411,247615514129579597171806781446),(414,4722789871818260496410),(416,12470404365078758055954),(417,12470512451469814947858),(418,12470512453668838203410),(419,11585073225236054728730),(421,1094495120404332698),(424,995413179554291858),(425,1089988771796639890),(426,1089990970819895442),(442,76171219020333937954742472),(444,9335137988668561154249),(454,13355929156954310008879),(466,8412692696941886718105),(469,139103322202272),(470,4722789854223926640666),(471,1950089428668301334),(472,9335137998014879834326),(473,123159866687640),(475,62476312257363901406299697866275913794),(478,9335142504363957059756),(483,27506309415048039130251290),(485,73753441132047226266411154),(487,104575551798932480008347677),(489,576517933217022008),(500,72846340947973834312057026),(505,14942425704640249831490),(509,307039356319764441765379588124),(514,9335133468024087371936),(515,68916852301775236653883546),(520,8412728729037172129949),(530,157236672782361),(534,284758853980834210783664201807),(538,113812943519879),(547,194620672491619),(548,194621209362531),(549,194621209395299),(550,1094503917571096746),(551,14020088509202183315548),(552,1859799),(553,16242262243),(571,128106997825704),(573,128106460790951),(576,15089733908563463725062),(580,1612345298024587305),(582,113652309276032744794407000),(586,131957033582760),(587,128108541313192),(588,131957033337000),(590,4650209049288385189583074884517069763633700946),(599,8670992143371883397274),(602,8670987641972487217325),(613,63140926257732844179407102635525439554),(614,13429788193594314162220),(617,132506923172013),(620,1035930179346415643),(624,1080994218401956012),(625,1135037413930541228),(626,9298240006267967209642),(644,16443400372),(646,16443400371),(657,13724936101522781667380),(661,138554908754132),(662,134706416681140),(663,134706416484532),(681,100067437764751),(686,1085496716705767594),(693,28992077918),(700,14351864145614343323654),(701,120410415939723),(702,14499438098204019736582),(703,14647012050793696149510),(704,14315123789751604543522),(705,14942159955973048975366),(706,123615100178949695544115210),(707,15089887040847405711394),(708,2535581007247903430780451551420442),(709,1896113853172211750),(710,8412728729038447247554),(711,19260629030),(712,3547451),(713,34155954861282805223448623),(714,1026942225639629000),(715,14499591230488700059682),(718,3318037),(720,3449113),(721,3514649),(722,3416349),(723,3514653),(724,37783175023969511699333145),(728,8590704666),(729,199567668887574),(730,14794739135668052885538),(731,113261912268854),(732,3187015),(733,3186983),(734,11585073224686030372890),(735,2028384577127457100133599765872650),(737,3285287),(739,123157517049910),(740,3219795),(742,8929251051358054056050),(743,25568862246),(746,576512432504389670),(748,3547439),(749,3186995),(752,3088695),(753,284758853980834193189330411567),(754,133057014022241),(757,3547447),(759,13872528067959399579673),(760,8412728728488423030978),(761,16107962574),(762,7505387898412236316570225952514146),(764,1711436585595797564),(765,3350845),(766,1035908187906162790),(767,4722789852024635015190),(768,76171219020333937954750664),(769,916177787583101432530488442964),(770,3318087),(771,3318099),(772,1824012830304206914),(773,123315045795677291196088386),(774,1089951383434608754),(776,1080944184179867760),(778,131953609941046),(780,4908922549543368172693783256358970),(781,131953609793590),(782,3514703),(783,284755831186615783449415794710),(784,702641815480746012),(786,15705358563),(788,1414180314733232170),(789,20268277807),(790,15101239456),(791,1080994218401956011),(792,307044495029306091031446962228),(794,9298240006267967611082),(795,15637807273),(796,1292601818639646749),(798,3514715),(800,139104597270685),(801,1859767),(803,15101296729),(804,123157516771382),(805,3514721),(806,157236001693722),(808,1612350795918622790),(811,3023207),(812,35063091988392191936053318),(813,11585118278274758623261),(814,131956429209654),(815,38690238422652149723578410),(818,139104396075228),(820,1697916440328028202),(821,486447588594638895),(822,1693417238075727897),(823,32342381650910976496230442),(826,4722848418613416312911),(827,13466573562360965169186),(828,414381198463688726),(830,3088753),(831,3481969),(832,16242229475),(834,1103514963975757970),(835,35063091961341453690814502),(836,114852675792886373586575389),(838,12618090910408166268950),(841,68725987041368),(844,134706416525492),(845,1085496717980852429),(849,73148314107924214735036621),(850,1914091971288039519),(852,1950088878576943126),(853,14942313108601580388418),(857,76473487400253688167121097),(858,1693417239149863000),(859,157236270161942),(860,1053943479552794762),(861,28455207006),(862,114852675792881974466011165),(863,1288079527045980185),(866,810742502202212376),(884,123708816752797),(885,309519165997612314212440637474),(901,34760011924706101771681818),(902,1855553422805008487),(904,819735405792378934),(906,837749804301860922),(907,15100805213),(908,927821796849270862),(910,963869287847886934),(912,981864992377716826),(914,7651115062),(917,73450656099157882072006791),(919,23287824478),(921,34760011924705551143452694),(923,423369154989801497),(925,1135006073687965820),(927,15089733922307694616582),(929,8412728726288393060509),(930,819754099772031030),(934,139104060448981),(935,1666400589322141778),(975,259998541189180248672323338274),(1039,196819561537571),(1040,3383655),(1041,3383583),(1042,2029367053930761338902),(1043,1058470171139195019),(1044,1035951067181686880),(1045,95668988403846),(1046,12550815771),(1047,3449209),(1048,1008908577555570715),(1049,3383599),(1050,120409073991837),(1051,2596433184796368979650289248952342),(1052,38689906309194081282752568),(1053,564566854535789587791952896143),(1054,1035947773545725979),(1055,2892063),(1056,27717009502),(1057,1058466873409683663),(1058,121506236194840),(1059,576514084926357592),(1060,131956831207521),(1061,3481959),(1062,38689869460746878073749542),(1063,1049465718582927530),(1064,522479686094930008),(1065,1855553423006302264),(1066,129205167079599),(1067,15839617219),(1068,13893189703),(1069,127008023109834),(1070,3416427),(1071,1661887643309064234),(1072,113813010735243),(1073,120960977592459),(1074,3547423),(1075,1058448728514674830),(1076,1360143716006092842),(1077,12550619179),(1078,3383667),(1079,113812742398087),(1080,133603213631658),(1081,28723642462),(1082,19261292638),(1083,2482463),(1084,13892698183),(1085,131956429242426),(1086,166033168457775),(1087,19193880635),(1088,16980476021),(1089,166033436925999),(1090,8965991420966902775942),(1091,4722875449008146022456),(1092,4612194984016065790008),(1093,2777395),(1094,139104596893867),(1095,139104396075240),(1096,15101296793),(1097,1139543212648317130),(1098,132503567728809),(1099,123708548317337),(1100,963850593868234838),(1101,316950433269082905973854011442),(1102,129205167055002),(1103,132503500562592),(1104,3449143),(1105,131956429144110),(1106,38689205310399632647012378),(1107,3416379),(1108,2580767),(1109,316950433232094832887673085981),(1110,1134987379708313724),(1111,1008886590141939808),(1112,247613398103490327562007412770),(1113,28186771550),(1114,1053937981860438171),(1115,1139536065151385753),(1116,9335079445721964413122),(1117,139102986281120),(1118,517963990832963609),(1119,3481903),(1120,14362984543),(1121,107214867234971),(1122,14765744323),(1123,38689906340698385469980694),(1124,1135040161366581334),(1125,2810167),(1126,1292563883072208918),(1127,16980418780),(1128,3449175),(1129,2810143),(1130,48384350666777),(1131,3383639),(1132,38689906295679433438584857),(1133,2547999),(1134,963870386218524806),(1135,113643749932732747138621479),(1136,576517383460937775),(1137,1058442130840731787),(1138,11745468576),(1139,9335079443522806939842),(1140,1008923976489705526),(1141,3416445),(1142,3514655),(1143,1135006074023149614),(1144,3800425643785433858070),(1145,1747451636638908482),(1146,1139513522478481561),(1147,2072805),(1148,842274846687830140),(1149,102816686686381),(1150,67706745750898610778406958),(1151,1058448728581857446),(1152,16174743727),(1153,3416411),(1154,2842967),(1155,896312544523829383),(1156,252231819058167830),(1157,127008023109774),(1158,8043622687135694553234),(1159,29058351126),(1160,9335079445720555077792),(1161,1085463729074946190),(1162,123157517180982),(1163,252231819058339878),(1164,16174653600),(1165,117659421892654),(1166,113812742455430),(1167,1035945575462789254),(1168,15369683039),(1169,68917073707743966135894176),(1170,423386197487181874),(1171,13825851438),(1172,14631485535),(1173,990912328639307915),(1174,14362894431),(1175,1085464278965002406),(1176,1612350795918393382),(1177,8929215044004330766538),(1178,16174735529),(1179,13355960682153647882282),(1180,8634085096041432768608),(1181,8486322025257252274310),(1182,16980344941),(1183,4722789854223926706218),(1184,126458870636646),(1185,51680200933398),(1186,8590704662),(1187,16107962497),(1188,102816619602090),(1189,132505715417264),(1190,7895990178399509725230),(1191,1135030266030686301),(1192,3383659),(1193,37783175123059703584325706),(1194,127007485706375),(1195,16174678121),(1196,101717040799896),(1197,132506721919137),(1198,972895730300797011),(1199,132506990731465),(1200,3449203),(1201,116011027546259),(1202,118211392684167),(1203,1634877041063854184),(1204,932356186829086859),(1205,118211392954503),(1206,1695939),(1207,8486484158686758821927),(1208,11326598117525976858630),(1209,1715930838837510218),(1210,8633913992245169733770),(1211,963867638781190230),(1212,1058466323385409690),(1213,119856968753176),(1214,4722875446258695864376),(1215,131955757424726),(1216,131949046661206),(1217,1135037413930401964),(1218,7651246166),(1219,76171219020333934464827560),(1220,76171219020333935068840108),(1221,113811198763143),(1222,102816753819802),(1223,3121529),(1224,914289554805350442),(1225,247613398103490317664657686534),(1226,2028404384168011861222355525255174),(1227,129207784136843),(1228,3416435),(1229,1135024761694109782),(1230,1360145915297783846),(1231,16174129257),(1232,14020592919508079771708),(1233,16175136943),(1234,113810661818503),(1235,1666400589322010674),(1236,4722834905063338852377),(1237,16107815009),(1238,7895990152560785154087),(1239,16174743721),(1240,129207314800782),(1241,14698438810),(1242,21139677226),(1243,9298172442926029996188),(1244,13872460506818700574776),(1245,1139543212648317098),(1246,1135040160829710414),(1247,139102985822317),(1248,16980344949),(1249,131951596675096),(1250,963853888912826423),(1251,8634116677871190270156),(1252,1058466323049865370),(1253,13651108582383788974135),(1254,309519165997517728723721584674),(1255,16979501149),(1256,76472970792326687528386754),(1257,71637267540893617756922050),(1258,986406529451647123),(1259,157236471717913),(1260,13872419970023470596121),(1261,118211393175753),(1262,139102986346675),(1263,30239925420057),(1264,1058466873409495179),(1265,1914089222441615402),(1266,990912328639144083),(1267,14020088508102268911676),(1268,3481963),(1269,123709823819987),(1270,8486488679886425268418),(1271,3449191),(1272,132506923630797),(1273,68917073748282960992862402),(1274,316947713075254236279340212246),(1275,1094495119531794579),(1276,1058469622188753101),(1277,1085497268005273800),(1278,8412728726839155589314),(1279,2066283060076317294614),(1280,139104530170069),(1281,120410617782426),(1282,19260629034),(1283,131953543463072),(1284,16616688732438838669006218255830958086),(1285,100067639034008),(1286,1013427577661161624),(1287,270248416389709850),(1288,139104060383445),(1289,990912329109119178),(1290,9335137995266369102024),(1291,8043744272225300602907),(1292,3800277004654618165270),(1293,73148683047312037668110543),(1294,120960977551507),(1295,70729023428980979902234762),(1296,129207314800838),(1297,8670956111825212129326),(1298,139104597319899),(1299,581901340111435754874072531138),(1300,13893189767),(1301,157236001456153),(1302,2842911),(1303,576524530286788664),(1304,563013181648863288),(1305,1053962173465329862),(1306,542281213413427157804422217866),(1307,1292566082363932698),(1308,8634067138824709456076),(1309,423369154989801494),(1310,132506990731433),(1311,13356005721448725102666),(1312,1135039612953886924),(1313,12349317273),(1314,604185469818179189645885489330),(1315,15235178663),(1316,8412728726838417309849),(1317,12765628834750780792861),(1318,9298244509318241878237),(1319,130307229155533),(1320,134702725243050),(1321,1288081174434127894),(1322,113812742455463),(1323,13892804747),(1324,287236849347507371761057022026),(1325,1544765462205054998),(1326,133603213615274),(1327,1292563883072307222),(1328,4340886311299181669023284824834074),(1329,12148015257),(1330,316941969976585270539126980630),(1331,4908882931230759982413695115706511),(1332,133603213394067),(1333,70375052623894),(1334,3468384250458058186778),(1335,1837523629186318402),(1336,139102986313901),(1337,1035925232752582790),(1338,27918336094),(1339,4722929486155689426973),(1340,15090724729621026455562),(1341,563013181648896060),(1342,4722929496601989464156),(1343,1558296054712582203),(1344,4722789869067065245721),(1345,1135039612953886923),(1346,3514711),(1347,70375053123609),(1348,1049465169229701254),(1349,100067370705048),(1350,132506252026009),(1351,14161502355),(1352,4722789854223926706202),(1353,4722789853673566847002),(1354,16174678185),(1355,1974441),(1356,16174620832),(1357,15101001881),(1358,15101264025),(1359,1288079527045734425),(1360,1040428282691272873),(1361,63145348290971402350547985950191345693),(1362,111833755868118619438080050),(1363,1540279456911474743),(1364,986403780672577675),(1365,1396163716999209010),(1366,12550750355),(1367,29058523178),(1368,1089973926376145066),(1369,1135039063264878779),(1370,23018725418),(1371,19193880605),(1372,15100805209),(1373,16175169711),(1374,1666430276203339874),(1375,1000293334364073782189368819741),(1376,113813010890890),(1377,1310777),(1378,188572552609814),(1379,129207784521837),(1380,11585118260682304167978),(1381,4722888963654916227154),(1382,76171182131347190535807180),(1383,66195846802871445708161179),(1384,120960977616971),(1385,5839142937),(1386,139102986543277),(1387,70375053156381),(1388,277330306866276245182980882466),(1389,139103322202328),(1390,623994626214575619726189887691),(1391,16443408563),(1392,73753441181594520896553131),(1393,12549775387),(1394,12282208409),(1395,916151800327005080940880289847),(1396,114852675792886373922201692),(1397,1085497267870949576),(1398,132506990485703),(1399,1103514961828012178),(1400,132506990272685),(1401,1067481768373346442),(1402,914332989407846546),(1403,995415927796752562),(1404,19193847863),(1405,106390195055573523063570461),(1406,199564514902054),(1407,1139543212648243401),(1408,8929282601297611768013),(1409,73148129640483477639479442),(1410,15101296797),(1411,9298244509317235048649),(1412,15101263965),(1413,3984978658960616013862),(1414,238047421874214),(1415,873796744135131270),(1416,14056995508698240311352),(1417,129205167038618),(1418,123159127662688),(1419,102816082509963),(1420,1135039612953878729),(1421,70730278001249820706291850),(1422,139104395952333),(1423,599233709292125307270466224332),(1424,16980541549),(1425,1288081174165667865),(1426,130306826453197),(1427,139104597450925),(1428,129206509478086),(1429,13892149319),(1430,623994928667413969166757707983),(1431,599234011523580212577161568458),(1432,12550815787),(1433,1035947225669820618),(1434,1058466323519676623),(1435,4624869764775942602002249773301894),(1436,8670987639222433071242),(1437,486447588594540586),(1438,9335047917225567240220),(1439,1612398074918617126),(1440,227055661146137),(1441,139104597401773),(1442,8929215044004330725581),(1443,123623217016592193135329309),(1444,846849518089057878094811643982),(1445,13651113095330943262802),(1446,129207784562827),(1447,111829918476942290041921591),(1448,8265136760399987286172),(1449,14757656497436332810258),(1450,30226318708691662163992582),(1451,76473450479740094625972418),(1452,1288079527045980215),(1453,8634058129426230116553),(1454,1360144818739372079),(1455,1135039612953657449),(1456,1878064824006098994),(1457,11437499272096421175334),(1458,29922832695026112912244742),(1459,16174743725),(1460,129757943210096),(1461,1715941834557816888),(1462,1080944184179867745),(1463,599229175598864247485581377675),(1464,1080994218401956017),(1465,1089992620221554834),(1466,9298244509316563935374),(1467,14765260895),(1468,1049465171377447046),(1469,114852675792886373922201660),(1470,1035947225669755014),(1471,13651113095330943262770),(1472,1089997561312190569),(1473,131956428636239),(1474,1080987069697146934),(1475,1080966175620202523),(1476,131956832206950),(1477,1026919682966675591),(1478,837768498281513018),(1479,873801143859667114),(1480,873801143859667117),(1481,139104463192244),(1482,132502963724459),(1483,120410080764051),(1484,101716571013289),(1485,8892172918375430095021),(1486,1139543758712709291),(1487,16108003425),(1488,138552290541665),(1489,133054732320865),(1490,139104395583661),(1491,102816753819818),(1492,8264979100320718872634),(1493,1139543212648366256),(1494,9335079445721561710752),(1495,8634062630277010899082),(1496,8929066406522781909138),(1497,1089999761073676394),(1498,8486321992267675230262),(1499,123155503783960),(1500,1139544862251368620),(1501,76473561182699992212930731),(1502,1053963822531436699),(1503,102816485294240),(1504,1058470170803527855),(1505,604188190048847275151204991154),(1506,117661569392726),(1507,73148572393866443120623782),(1508,1135028616763613340),(1509,1139542662825058485),(1510,1634875391796412520),(1511,1053944579802652841),(1512,202317723697255),(1513,132506721837225),(1514,1878051626175143962),(1515,139104597450987),(1516,104576031423286146071388186),(1517,9298172442927036965020),(1518,990912328639144093),(1519,13355929156955920621615),(1520,247613398103490327562007363609),(1521,16913268865),(1522,837753099548024890),(1523,132504641470633),(1524,83568655515672),(1525,819738701038542902),(1526,5608467799828595417175),(1527,123159664853081),(1528,12349464749),(1529,100617059377312),(1530,96768768655499),(1531,8412728719690920362137),(1532,8634058125027780444298),(1533,1103511113872875695),(1534,1085467577835462710),(1535,123709756276893),(1536,8412728725738905682080),(1537,14630510679),(1538,12147990681),(1539,19193782298),(1540,102265051635847),(1541,1139534415481356435),(1542,120406858768467),(1543,13208386729564038815782),(1544,12282405040),(1545,113260167438364),(1546,8744810635517526139046),(1547,130305752514731),(1548,8412539553112133042344),(1549,13208337187767973437478),(1550,16175112368),(1551,9298194954321929101383),(1552,8892384588107202551974),(1553,113810930253963),(1554,126457662546022),(1555,247605237042488134778759692312),(1556,1135033558256984169),(1557,1139543762471125172),(1558,14020088509200773636125),(1559,1026919682966675598),(1560,8486529193589360418918),(1561,1062225701984066208323351543830),(1562,13355924648408021327914),(1563,76473450479738995382902939),(1564,129207314800775),(1565,8892163909526706585752),(1566,139104395591853),(1567,1008927824915161240),(1568,8633918497494601662635),(1569,8633918500243850543278),(1570,569508035411287266775788642451),(1571,139104060448987),(1572,1139543212648308955),(1573,139104396075184),(1574,1139543762806407341),(1575,68917073748281861346967709),(1576,138554707320949),(1577,9298248983227028275317),(1578,133054732320881),(1579,133057014775922),(1580,1062978719843836079),(1581,124806650757288),(1582,8412557571359201657000),(1583,1135040163111411824),(1584,6899911046516270555303),(1585,2028392006581302911773276692037642),(1586,981896331747737756),(1587,12618090910408166268953),(1588,963870386016690230),(1589,13872528067961144795192),(1590,1058452577610760367),(1591,990912328102273181),(1592,842273747780321434),(1593,1080965077317025960),(1594,12618090910408098652182),(1595,626470204061704963775727493272),(1596,8154375214119725007003),(1597,9335142504363957059761),(1598,9298240006267967250602),(1599,120410617364555),(1600,16175169705),(1601,123706870669465),(1602,11437499272096421175318),(1603,117657945497624),(1604,113259898986520),(1605,1053941280395296874),(1606,68915929865476964667949194),(1607,927840490828922958),(1608,8486430115490425069607),(1609,289708195511483172388931690502),(1610,576519582484226095),(1611,233653402034223),(1612,119857236893723),(1613,1288149350665142331),(1614,1974501),(1615,96768767647783),(1616,117657945169943),(1617,8633913996085943459883),(1618,1008905284121591904),(1619,4746653355894328173782950527434919),(1620,963872585039691799),(1621,117659959230487),(1622,58829979476015),(1623,1035926881885814886),(1624,4722830405312002252842),(1625,8929278036666497851439),(1626,233104854622302),(1627,1396163716999208998),(1628,10551960980966120595481),(1629,28522668079),(1630,2596435666116945811596841817931831),(1631,11142887389289425362991),(1632,109412398870107956040917039),(1633,1103501220080320664),(1634,15101264029),(1635,29058883643),(1636,123159664533590),(1637,131956429471830),(1638,15053106169082507141186),(1639,15089887043596923011106),(1640,70375052795946),(1641,1094495670428459155),(1642,1914089222441812010),(1643,1058466873409659027),(1644,247613398103490330311524712482),(1645,117570471193471488425607174),(1646,7896026202251343937562),(1647,963856087936098331),(1648,4612194984015730294826),(1649,8892294512816187367510),(1650,129206979223647),(1651,65894352951968873040011314),(1652,981902374900252731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576365,get4 s2576365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1a675c24d0e39 0x10943694ced8222 0x31c37b8ced19df 0x15ac43289770216) (w 0x100c5824cf18ec6 0x33d606386f719e7 0x33c43e48cf78216 0x33a42b6856b10ca)) (q (w 0x86401f4cf18efa 0x301467cc285141a 0x2fda67dc403022a 0x5140654bf7822e) (w 0x19fc2a3822d09d6 0x16b42d7882f1142 0x7643e98487020a 0x15a43b1871b0f26))) (q (q (w 0x97c64f822c8197 0x16ac2d688a71142 0x2fdc65580cb020a 0x14c467a87cf13da) (w 0x1f3467881811182 0x1df467487630f2a 0x19b42aa88468197 0x25dc67686d317de)) (q (w 0x15b4459882f0f92 0x15b42b5886519ee 0x1df413c86f70ec6 0x100c08a8b76993f) (w 0x9e437b8c9f0302 0x32e3be8ce90196 0x230449489ed17ed 0x8f43698cf10302)))) (q (q (q (w 0x1e543e680cb0a62 0x25dc3e440cb8ec6 0x2dde2b68ce692ef 0x30140ea81d10e39) (w 0x24043e94c9f99da 0x298453582370ade 0x9e437b8c9f1956 0x1f1c49480d716ee)) (q (w 0x1a8a5bbc76303d6 0x32ac08246a38552 0x33ba674c6a317ee 0x31c43286f7193e) (w 0x1f242b88a910ad6 0x1d8c3ea81eb0302 0x33be2b68a9099db 0x23b46778ce91181))) (q (q (w 0x33b467a825d0bee 0x2ddc0f587950f9a 0x33a63be87d50ec6 0x1f4c38e8cfb1991) (w 0x1bdc0ec81d503a2 0x15c42ff4ced84f2 0x45411b81810f92 0x32ac67682870506)) (q (w 0x33a413c86f7193e 0x1d8c3ea81eb16ee 0x43a065c0cb0efa 0x1f1a5bbc25f1152) (w 0x1ed2674c0d719ea 0x123c27a4ced865a 0x33c604f857899df 0x7540e882130e39))))) (q (q (q (q (w 0x24a267ac287050a 0x84c4804cf797fe 0x33f60d780f899f7 0x3d267fc5310f9d) (w 0x28b45254d0187ba 0x34160128a889a07 0x121c2a389bf09d5 0x341e3238548937f)) (q (w 0xaba684cbef145d 0x2f542d54be797ce 0x26640608aa497ab 0x2a966738a751522) (w 0x24a2673c1410451 0x3422685c1810802 0x3645494d098302 0x34360f58a9081b3))) (q (q (w 0x33e664f811519f1 0x1f54142811714c1 0x343e2b285270436 0x8f414281170da5) (w 0x33942704d11846e 0x149c29486a31266 0x23044948a250ace 0x33e437b80c71a1e)) (q (w 0x1c744bb8d1103b2 0x33e63b181d103aa 0x3374687c24b1535 0x342c20b8401142e) (w 0x1f4c2b9897719f2 0x7440ea871d03b2 0x25de06587d70efa 0x2f3a66ec21b0ac9)))) (q (q (q (w 0x332c67cc1711756 0xa0c4ac8cdd0e3a 0x327e06587d7193e 0x16c2689ccdd0505) (w 0x31c3e485750302 0x25dc64f86f70efa 0x34562b98c6a993f 0x15943e787d30a2e)) (q (w 0x16b42988cf9105e 0x344c59187d5049e 0xa0c06587d714c2 0x45c36987631a22) (w 0xa1c08a86f7018e 0x345e3be8c9f12ee 0x14241278843179d 0x23044948a250436))) (q (q (w 0xa1c14181171a2e 0x327c4bb80cb0fae 0x32e459e87c6993f 0x10dc32788650d6e) (w 0x1d8c3698cab17de 0x1f242ba818107ba 0x1c7461e897e967b 0xa0c59e824b049a)) (q (w 0x25dc06587d70efa 0x2c8a59ec7c9193e 0xf743b18d0b17aa 0x1fc1a14bd58da6) (w 0x51409680f30c0e 0x8ac11687cf03d2 0x240c4508531079e 0x16ac2d687d50b4a)))))) (q (q (q (q (q (w 0x32ac530827104ea 0x342c5ea86d31646 0x285c1438d11022e 0x105c20086f70f8e) (w 0x25dc64f83dd167a 0x1d8c3be871b0f96 0x301a03fc0cb0fae 0x219460340cb90ea)) (q (w 0xbc44138b388687 0x25de4ce87d0904f 0x17ac0f4805d1521 0x112c244405d8ad6) (w 0x15e42c185810ca6 0x252c18682ae933b 0x11245ef4a1789e6 0x8ec4ca4449898a))) (q (q (w 0x43c04f899c932b 0x26520f1c1e304b2 0x8bc114809f0472 0x23b40a4805d03c6) (w 0x27bc2b585eb10e6 0x26140ba817d1166 0x1c6c3e587930376 0x15ac2ec87470ec6)) (q (w 0x1f5c3e485710302 0x1d1a02ec49b09f2 0x8a20f1c07f0376 0x16044cac23b0286) (w 0x43c04d809f0af2 0x78c0be825704a6 0x1e4c02e827704e6 0x1d1c3b1871b0f96)))) (q (q (q (w 0x176443988ed00fe 0x15c40c0856b0bd6 0x1763be87d70f92 0x2a4a0f1c8830fa1) (w 0x78a4cec0cf03d2 0x176403f874700ba 0x1f5c3e485710ad6 0x2d9202ec77d0302)) (q (w 0x9dc0df81470286 0x2674549825b01a6 0x15ac2c885d91592 0x29ec1ee8aa4933b) (w 0x26c04f8b6494c3 0x52465e822f0476 0x2a460f5856b0bd6 0x333c2c3814316c5))) (q (q (w 0x9cc54884470caa 0x1c6c3e5849b14c2 0x5d40be856b0bd6 0x1f42139c1eb133a) (w 0x7ac4ce827302fe 0x1743ea88c915ce 0x1d1c3b188b312c2 0x15c40c0877d00fe)) (q (w 0x43a02ec7d70f92 0x336a4cec1bf044e 0x50c2c08a61819e 0x2b240df8277028e) (w 0x16442ec8a9304b6 0x283c3a34a918ad6 0x1df402e8ce900fe 0x23b42ec899c941f))))) (q (q (q (q (w 0x1d8c439856b1526 0x15b4674807f0e8e 0x33dc02e877d0fae 0x283c13c86f7022a) (w 0x267602e87d70efa 0x283e674856d0b61 0x1c32552c09b19e1 0x1f4c243846f1042)) (q (w 0x110c25d8149059e 0x12e425b87cf13da 0x23044948ce5089a 0x5cc0bf87d1141e) (w 0x1d8c3ca856d133a 0x1fc02e87d70e8e 0x76c38e42cf8efa 0x112e225846e889b))) (q (q (w 0x5f40a381431411 0x26d4130470d82ea 0x1f543b181eb19d2 0x9cc4b08ae6933b) (w 0x1f5c2b687d51166 0x2cbc21e42739192 0x9e437b81150806 0x12e425d84431136)) (q (w 0x23044948ce5096e 0x1f5c2b688c904e6 0x5fc3e887d503d6 0x174167899d02e6) (w 0x1fc3a387630efa 0x9ce0a4898480bb 0x1122167c17f127d 0x94c0df44498caa)))) (q (q (q (w 0x160c0be80d8896f 0x141428d80610682 0x181c53a89990a02 0x15d44708cfe81b3) (w 0x111c28e85008c0f 0x160a329c653025a 0x6f40a38653019e 0x96c4ca817d02ea)) (q (w 0x1f540f58347059e 0x26642ec85eb0c0e 0x238453a856b114e 0x1df438d87cb0f26) (w 0x60403f87470ec6 0x2eaa1a3c7c90aea 0x121424387d303ba 0x1c7426783248c0f))) (q (q (w 0x181e24386070fa6 0x181c3e981db1755 0x6e2303c485090e 0x52425b489b82ea) (w 0x126c303844a927f 0x333c32a897709f2 0x27bc44d893f0452 0x15ac45985d90bd6)) (q (w 0x60438d87cb0aea 0x1743be81490f92 0x1fc3a38763068e 0x17540be8aa48897) (w 0x8bc4ca82390b02 0x17ac44d8b630473 0x1e4c2ba856b0bb2 0x1f540f5871b0f96))))))) (q (q (q (q (q (q (w 0x1d8c3be81490896 0x1f240c0807f0e8e 0x15ac2ec84b68897 0x6043e483470aea) (w 0x12de3be807f0e8e 0x226c25b82390451 0x1d8c38d87cb0f26 0x17ac2ec807f0e8e)) (q (w 0x6043e485750ad6 0x15d466842398efa 0x195428e8586896f 0x36403084470a06) (w 0x43c53a89990ca6 0x5d412b86530b06 0x7ac25b817f02fa 0x51c0a18cff0faa))) (q (q (w 0x29d447689990472 0x1f2c3c9857510e6 0x1d1c3b1877d0e36 0xd1c3e4818100fe) (w 0x33a412f40d98896 0x43e0df85d1114e 0x5d63b188e11309 0x76c0ee83250e39)) (q (w 0x26fa0bec4cf1896 0x21f211cc67b0d2a 0x342c11c425f9066 0x1f440be87d304be) (w 0x5d44c281eb0faa 0x43a0bac76303d6 0x5d4139810f82fe 0x285a0bac76303d6)))) (q (q (q (w 0x52467f423986d6 0x5f43e8810f04bf 0x1f540ba85730fa6 0x341a087c76303d6) (w 0x24a46858a250a2e 0x145403a83ca82eb 0x1a840ba856a80eb 0x94c3ea825f161a)) (q (w 0x5d63b181eb021e 0x5f63b18cab13fd 0x343c143824d0899 0x9cc0be8117050a) (w 0x94c0ba85730fa6 0x34443b181eb021e 0x1fc3a387630efa 0x1b4a03fc0d900ba))) (q (q (w 0x1e543e688b713be 0x1df403f876319d2 0x33e202ec0d900ba 0x86c2b1407f83ae) (w 0x43e5fa8a1e81b3 0x23405e417582a2 0x94e33b84cc82fb 0x111453a885d094d)) (q (w 0x9ce16e838c84bf 0x10ea1a3c6b31171 0x112e512838d8d32 0x113638385190e11) (w 0x2be225bc97103e1 0xe5c21b44cd90ca 0x43443b81be8a3b 0x19de0d6826a8c0f))))) (q (q (q (q (w 0x12da43bc0530399 0x10da031c11f00c6 0x297c32644b7999a 0x14c0e7464d8146) (w 0x226e266864e90fb 0x147460983f51741 0x4fc0078c8c927f 0x25de2408a6e92e3)) (q (w 0x2be24cec8ed156d 0x66c55648d391a6 0x99a4dac203001a 0x20142e649bf9882) (w 0x12c256819a8b9b 0x159c286867707b2 0x1034071856504d2 0x2d1c5374677906a))) (q (q (w 0x12b457943f187e2 0xf8c3f148358096 0xdcc04449ff9036 0x282602080ea86e7) (w 0x283e38280c90fc5 0x151250bcd03156d 0x3aa50fc45d08b2 0x1bda52fc005000e)) (q (w 0xbe256bc7c715ae 0x107c1ec4ae7842e 0xa5c1508295053e 0x107e06b875a8543) (w 0x13d2579c4e10acd 0x36c4574b3d8922 0x281408540df81be 0x2e860a48c1a96cb)))) (q (q (q (w 0x1f025d5c1f704d1 0x18825eac7bf097a 0x304e00780090026 0x3c00480130c21) (w 0x1ffc3d488b09837 0x149c35948b18e62 0x99c0f0822e9883 0x327e19c8992991b)) (q (w 0x25c2314c17f0c51 0x5246074cbd8352 0x202c635881299a3 0x1e1c635878a99b7) (w 0x33c609c8bb899d3 0x33de3bd88830f7d 0x301a659ccb30f19 0x33e608886fb018e))) (q (q (w 0x65a67fc95f0d01 0x337c3be4d0388c6 0x1e0465687d899bf 0x149c5dc4d078fde) (w 0x7746254d118272 0x34660f082669a2f 0x243904d1b8f16 0x28f268ec013001e)) (q (w 0x200460d4d1f899e 0x30f60ed8c3c9837 0x348619583a10da1 0x10da68ec7dd1a39) (w 0x25c41334d219a42 0x349647b8c5d1a47 0x1c12693c09514a5 0x27fa694c81b07ea)))))) (q (q (q (q (q (w 0x230c15049ff8666 0x1f5c54f87088543 0x91c44f48c38dca 0x34ae5ea87c4913f) (w 0x156a696ca310b99 0x21a697c7d71192 0x21e07c80fd06e2 0x268207cc2f11671)) (q (w 0x12143cf84ef04ee 0xd7c1db40fd8a8a 0x121c4288305105e 0x31321dbc8471166) (w 0x133c0cb49a18272 0x14e44d08681189b 0x310c61f86649a63 0x99c1348971048a))) (q (q (w 0x30fe47b89a118ba 0x2f7413482ad0299 0x33f20a6c0e3081a 0x35c3f342ad8502) (w 0x34b439d4bdd8f1e 0x1f3c464885099fb 0x34ce5f78d2d8fa6 0xccc40d8a311031)) (q (w 0x113435a87009a6b 0x1e3c0bf8816889b 0x8fc1f780fc9a6f 0x211c18286950d4e) (w 0x34cc28c8841145e 0x1e4c3be8bef0f9e 0x14e439287d70e36 0x2cc219821f0a76)))) (q (q (q (w 0x310a07ec535150e 0x21443fc43ef83e6 0x7cc60d8c5d18a6 0x9a40ee8c5c9887) (w 0x2d9c37b80e30506 0x8dc3e983f50f8e 0x28bc42888470d26 0x1f5c3e687cf1192)) (q (w 0x14d4543853b0a72 0x13da07ec3a101fa 0x30fa699c4dd03b6 0x24f42514c3f926a) (w 0x5fc22283dd10ba 0x1df43e8884714ea 0x26843e78c3f189a 0x14d429c87250c86))) (q (q (w 0x10cc0da821f0a76 0xe8407e8a870166 0x3f60428bb88167 0x2d0e26b852d1685) (w 0x2cc543853b12fd 0x25fe0ee8b3c8167 0x306a69cc1b103bd 0x337c0854d3b8666)) (q (w 0x34fe06385b09a7b 0x2fa45f78a79096d 0x23b408580d30a76 0x1b9442088730c8a) (w 0x1b6436186cd0d96 0x12de0598433043e 0x24fa53cc02d02b5 0x23b44a78d3d104e))))) (q (q (q (q (w 0x210443988470c8a 0x34f26a0c433036a 0x350443a8d43872e 0x12dc29d86431486) (w 0x204c62f8b7e896f 0x12f45d94d419032 0x202c28c8b7a9767 0x2dee4068811101e)) (q (w 0xc0c26283390f3d 0x2b2c2808545040e 0x1464518825f17be 0x2fbc371817f088a) (w 0x1b9436f86dd17d2 0x1a5436186cd0d96 0x29d44cc885d1082 0x2f4044823484bf))) (q (q (w 0xa9416982d514aa 0x22652084610c02 0xccc52acb870215 0x253c15089ed0112) (w 0x2514423893f011a 0x19140da8d3d1a86 0x290c43988ed1082 0x87c21980b304be)) (q (w 0x12dc29c853b0a6a 0x10cc29d8d088113 0x14d43718519046e 0x2cc124825f8dca) (w 0x76c26940898112 0x34c464a86de8543 0x2cc0da86cb0a6a 0x2b9405989c30112)))) (q (q (q (w 0x2b9619487bc896f 0x2d3459c82f11935 0x32560da887311da 0x211c5d488270efd) (w 0x26ac69e8397192a 0x1a04219887311da 0x6d4698853b036a 0x14d429c84b70112)) (q (w 0x1c0c22285f49753 0x30426c80c70e0e 0x1bba2facc9b0216 0x17d4389877707e2) (w 0x211c50f830507ba 0x266429d8d3d072e 0x29d434a88ed10ba 0x14e45d4884110e6))) (q (q (w 0x22629a84b70112 0x1b121f8c4bd14f9 0x5cc5b381dd18e2 0x42c0dd86e10182) (w 0x15ac47685d90666 0x2cc044828310e6 0x97e059825f096f 0x2104322893f1789)) (q (w 0x24fe09284b88beb 0xbc44f08a1d1452 0x211c1ee894f118a 0x2b1c34449e18866) (w 0x1bdc46487d705e2 0x17d44f0839715ae 0x2d922fac8410d4e 0x278613481730182)))))))) (q (q (q (q (q (q (q (w 0x14d43408a430be9 0x924044853b0a72 0x1bfc60945f584be 0xe5c42383f5143f) (w 0x17d41f7873b0e3a 0x92452181b516ce 0x17d629d808904be 0x2b1e42383331a51)) (q (w 0x10cc56383971995 0x97c1248a43158f 0x9244d785f50a76 0x290c29d8ac704be) (w 0x3aa12fc25f0492 0x11c1f78665186e 0x99c1348971188a 0x17d647b8b6718ba))) (q (q (w 0x211c535839302f9 0xdcc13583dd0182 0x23ec0d485670ac6 0x1a042fa81df1a72) (w 0xa0c0da85350a72 0x22412f84b71486 0x319417889aa82fb 0x2b044d543738972)) (q (w 0x31ec1b984ad032a 0x14d429c86811726 0x290c0be813503ba 0x97c14181b5096e) (w 0x2784438417d8112 0x30fc4e1419583f6 0x22421981b5032a 0x2cc0be824904be)))) (q (q (q (w 0x77434085f48113 0x1f4a059c2830a72 0x1f8a0bec6e10732 0x1464428419593ce) (w 0x97e1848bbc83f7 0x30c2108c11b0421 0x4e45a143738ff2 0xa7e14f89ec8733)) (q (w 0x1a2225bc24d1535 0x4742df46898ae2 0x21c608e8c628b7f 0x1c32492c42f1249) (w 0x10bc536470d823e 0x94e22d8252935f 0x2512203c9b3080d 0x108c28e49c38862))) (q (q (w 0x108621088368847 0x32a28ecc7904d5 0x10bc5a340cb8862 0x10a62148bd8906f) (w 0x187a4f0c24518c1 0x307411c4427884e 0x187e08b8cf88473 0x12cc133846305f1)) (q (w 0x26f435a49e79292 0x20324dec7c10f7a 0xaa458d49ed9a82 0x29b65d7835306ce) (w 0x1b843e98c5f0bdd 0x2b5e0d689709583 0x40258dc2f91a45 0x4f44738565163a))))) (q (q (q (q (w 0x2d0e19587c08203 0xa125a3c1a90335 0x12f43f74ba9848a 0x240c4cc849c977b) (w 0x21944eb86d6893b 0xe543054bc58ad6 0x1fb441b885117a2 0x2f1408886fb0a72)) (q (w 0x21042b5867b10ca 0x14643f487230f32 0x79c3cf460b8112 0x140426184c50672) (w 0x14642228bdf1596 0x22cc4b086bb13d2 0x2f6645e86d683cf 0xfbc27a81dd1949))) (q (q (w 0x1fbc0f3878116ce 0x8dc3918799036a 0x14642a28485145e 0x2243fa88410d2a) (w 0x61423481be83cf 0x90c02f812b0a02 0xc2f685cb0bba 0x1bec062857d0afe)) (q (w 0x28404a86d70222 0x1e644a2810b013a 0x219435d88bf0e46 0x59445989610ad6) (w 0x1b5c08886fa80bf 0x17c0c2c095018e 0x79c24d89450216 0x146410f8a2f0a8a)))) (q (q (q (w 0x15ac43288410d2a 0x7ba02fc0890fea 0x29ec2ee81e784f6 0x31c1fc80030a06) (w 0x274050837b018a 0x20dc4a2810b14de 0x2fbc1ca81110df6 0x22cc432896100be)) (q (w 0x1fc429c87ed0ad6 0x1fd43f985190c16 0x1e6439187e90f92 0x1b9202fc089043e) (w 0x1b8204ec519150e 0x2a1c360424393ae 0x172e54386dc8aff 0x17b63728c1f11a9))) (q (q (w 0x28c2305ca870dc5 0x172a05ac945016a 0x21942a28243090e 0x21042b5809d0d2a) (w 0x90e29c8d2d0c16 0x31c0f0826f17c9 0x42c28181730182 0x21944b0837b0376)) (q (w 0x15ac4598945117e 0x1b8c37285190d76 0x42a41bc39b0d82 0x2194048833112ee) (w 0x1f4c1cf856b128a 0x1c6c3e587930dee 0x90e12188370da6 0x177400180a11289)))))) (q (q (q (q (q (w 0xa3c08f820703de 0x22cc4b08acb0a02 0x31c29c85cb16ba 0x15fc08580c3018a) (w 0x22fc4328a2f0a8a 0x1aec2b5809d0d2a 0x1b7208fc21f1082 0x1f7c40887010b52)) (q (w 0x47c30545a989b2 0x31c1348be4823f 0x140c08581e10182 0x22cc1bd88ed12c2) (w 0x1b9428c894510e6 0x47c1cd86c10dc6 0x140c0f38d2e823f 0x29bc2ef834107f2))) (q (q (w 0x31c24085830c4e 0xe7c0858ab7018a 0x23c47686a712c2 0x210445980b50122) (w 0x1bdc3ea894510e6 0x1c6c3e587931192 0x87c08f86d30fae 0x17e02f8115022e)) (q (w 0x17a048c0e304d1 0xe6c372405f8a6a 0x47e200844a816b 0x32a44a241e787de) (w 0x34f4085857f018e 0x1f62225c87311da 0x1b5c08c88bd029a 0x15fe3f987c917de)))) (q (q (q (w 0x42c0b980c104d5 0x176443285cb8376 0x20a425d84eb0d06 0x2cc04b87f11726) (w 0x15fc12481110506 0x14e402f8089036a 0x25140c2810a80bf 0x1e04059c87311da)) (q (w 0x17e04487c900be 0x15ac47685d90b95 0x45408b844b10e6 0x159a02fc53500be) (w 0x61620086a316e2 0x112e220862d0769 0x15fe22083931461 0x1f8a2e5cbe50ef9))) (q (q (w 0x33438445df9546 0x1c6e33f8bd08c17 0x28ba397c72f079d 0x1b14629871d0736) (w 0x25461988728f97 0x20de3e48bef0dae 0x30a2132c1f904c9 0x1b924bbc3d31462)) (q (w 0x1b8a4ebca311456 0x28bc46489d71456 0x107413280870182 0x110421f862d0726) (w 0xa141228237141a 0x1f9a043c87311da 0x6a404342659186 0x91c0da81df035e))))) (q (q (q (q (w 0x22441b8285050e 0x2a7c383408780be 0xa120d7c6e30faa 0x2adc38348c38492) (w 0x230c04349d78fca 0x1afc3f3408780be 0x2a8e2bf86e50f1e 0x2d763be887f0f8d)) (q (w 0x1b8c3c686bf0fc9 0xa1411b8b5d1546 0x22441b808700be 0xa12043c87311da) (w 0x21c12486bf80be 0x2245e287c8810f 0x9ac0718242906f 0xa1c12381df0352))) (q (q (w 0x21c02f81b5050a 0x1b141cd871c8487 0x230c1214aa399fa 0x2742f7424380be) (w 0x8dc2bf87d70dca 0x20dc4208695050a 0x2ffc383409d80be 0x1f543c6809514a6)) (q (w 0x22404e87f30dc6 0x21cc476808700be 0x21e02f88c30486 0x76c11b82451545) (w 0x17c44f8285050e 0x21e02f88c3010e 0xe0c34682b30fbd 0x2b5c62e8266813b)))) (q (q (q (w 0x23dc5c98c7b09ae 0x1aec64b87ee8487 0x135e3c08ca50732 0x103c297c52f01f9) (w 0x10fc0da81df0732 0xa1c121808909ae 0x17c5d486bf048e 0x220c40a4243810e)) (q (w 0x34943978b8c89af 0x105c68e8a1f0676 0x329421f83dd0802 0x227c48c85cd0112) (w 0x246444f871d1752 0x17c0438ba90486 0x21e25e8bd080bf 0x1b7a121c2f11629))) (q (q (w 0x17a2bfc7d10736 0x19f435a405f8a6a 0x12f44a6867d97a2 0x1d543a987510a32) (w 0x4d40ea88ef0eae 0x1cbe0648ac48d7f 0x87c29c86bf0505 0x288a35fc24700be)) (q (w 0xe0c19687490562 0x1ad434a88d718ea 0x1b1c3a8839b012a 0x1d1c28c81170a72) (w 0x23bc3ab87551146 0x1afc09a805f03aa 0x5460a888fe8d7f 0x1afe12386bf0505))))))) (q (q (q (q (q (q (w 0x19f241bc1f9024d 0x1fbc3f684bd0a32 0x23fe3fa87f30fe2 0x25363e98a870dc1) (w 0x23fe5f788ff0666 0x1fbc3f6867b010d 0x2b1c42087f50fe2 0x34d247fc8ff1486)) (q (w 0x288e1248bef046e 0x2a1e3fa8a310fe5 0x9245f782371446 0x279a47fc53911fe) (w 0x27fc42349e78322 0x7ec3f649ff97de 0x27fc3fa87f30fe2 0x22ac37d41fb97de))) (q (q (w 0x1f243f987d90f02 0x7ec5218ac70fea 0x7ec59685f283f7 0xa0c0e889e70d02) (w 0x2acc5c741fb8d02 0x2cb44d548ab8322 0x8dc543868113fe 0x1afc0fd824917de)) (q (w 0x14e402f88a311fe 0x12f41cd867c83f7 0x1d4436382498a32 0x1d543a987590e8e) (w 0x1b411a47518eae 0x9a40e0818f01d6 0x41c5e8475384ce 0x12f447887c4820f)))) (q (q (q (w 0x2344c58c25020e 0x12f42228668820f 0x1f5c3ea87cf0d6a 0x2d4a083c1071192) (w 0x16cc25346698006 0x23c43e0832105b2 0x203440c87d3088a 0x41e015808d020e)) (q (w 0x202c478898b0f7d 0x41e04681070fa2 0x111425e885f17a1 0x1b7437186e50b67) (w 0x1f542d987ce8eb3 0x1d663ac839b0fae 0x217e3e9839b0dc1 0x39411a81070155))) (q (q (w 0x5cc0e081c30182 0x310c3a9826704d2 0x23bc0438372820f 0x217c3ac81731292) (w 0x74414081070afe 0x41e420867b00be 0xdce1e989771701 0x1d663e7839b0db9)) (q (w 0x99428c81af0fc9 0x1b8c28c86e4835f 0x121c2a388c90736 0x8dc56083730eb2) (w 0x210434a81070506 0x45c3a881150d7e 0x1e1a083c05f03f6 0x1e3c3c6878b0492))))) (q (q (q (q (w 0x9263c486cb0efa 0x1b94132c0c71455 0x2f4442884bd1192 0x204413c8b7a86e7) (w 0xdcc5d988168ea3 0x11343a88bd110a2 0x12f405a87d686e7 0xdcc2bf875917a2)) (q (w 0x1b845c38a2a816b 0x23b405a83738fa6 0x21cc33d86950d4e 0x45408382491082) (w 0x22aa05ac1fb022e 0x41e00089e703a2 0x1dfc1598b2d0ef5 0x1a5446b868d0706))) (q (q (w 0x32a41cd85190d6a 0x1e3c3c6878b0f0e 0x92634086cb0efa 0xcb40d78b2d1379) (w 0x2104439869511da 0x16a20d7c68110a2 0x32c3de87cf165a 0x1a040d7880f09b2)) (q (w 0x23ac59685de8197 0x16ac3e088a71206 0x1c1404a8a2b11e2 0x206c3e986e1170e) (w 0x1a04065880d1032 0x1b8c61686e48197 0x9e469741af8d82 0x6bc1cd87d70dee)))) (q (q (q (w 0x2104353843b07ba 0x41c12480cb0726 0x1afc02f8681016a 0x14e40fd8117022a) (w 0x1b846938704816b 0x48c0c382308197 0x307449a89011822 0x8cc497410783b2)) (q (w 0x240460881af8246 0x7ee0ec8c1d126a 0x2d605a805f0002 0x1b941cd85ed0fad) (w 0x9143e542498fae 0x11360e881d5046e 0xa122bfc05f0001 0x2d402f8001089a))) (q (q (w 0x2d414380b51186 0x40ec828680bf 0x17e29a805e816b 0x1e1c36e8d270e01) (w 0x32c3c5444d8f9e 0x845aa40cb8fa6 0x34ec65245a988de 0x151c2438cae8bbf)) (q (w 0x205a35fcc1b18a6 0x4545c44751888a 0x1f2e5c38c068eb3 0x217e13c80c704b9) (w 0x228e3bf8ab70ddd 0x15fa02fc53b00bd 0x3dc2fa457f8a76 0x9a41f782450cca)))))) (q (q (q (q (q (w 0x26846928c5d1752 0x17d649a88f70d02 0x204c3e0842d0fc5 0x1d6433e88190fa6) (w 0x3dc2b384bb1316 0x2ac5f78119029a 0x53603680fd0a2e 0x5340538b6d11f9)) (q (w 0x1b44a4818f036a 0x9a414089e1046a 0x7540e88c5d18f6 0x29e02f88f70afe) (w 0x100458f8b250acd 0x29c08a8753030a 0x14a411a806d0d0a 0x3f462e826913c2))) (q (q (w 0xa040e881d518f6 0x29e02f857f11ee 0x91c5c98ad70461 0x23dc05382831822) (w 0x7540a840a780be 0x31ea0a6c39913ce 0x14ec05382871752 0x17c2bf8681029a)) (q (w 0x7645d28c18814f 0x14d4053414d926a 0x17c47b857f029a 0x546207843a814f) (w 0x2f420c2c417087d 0x7540ba42319642 0x10b614f8af282eb 0x2144118c5170461)))) (q (q (q (w 0x19fc5f783330fda 0x1d4e02f894d0d76 0x21ec19980b30f91 0x21cc4768a55014e) (w 0x2ce05387530222 0x1d4e3e983970fe1 0x31d23acc4bb0cf9 0x8c435a472f8e5e)) (q (w 0x23b4417867f089a 0x45443988b30d76 0x21d4065444d822e 0x29c08b8115089a) (w 0x1b02065c0b300be 0x16c2226c39b1a7e 0x32c2e5844d19be 0x29c0598115022e))) (q (q (w 0x32e0ea82888167 0x15fc4728bf30bbd 0x25f2226c0b31752 0x32bc2268ab91586) (w 0x2ea44728bf31836 0x303a059c57f0166 0x14ec059444d8282 0x48c62581748167)) (q (w 0x7645d28c1d1822 0x17c05380b30afe 0x1e944e6405f8a72 0x38420340a78e5a) (w 0xcd41ee8a648167 0xbda070c3db07ae 0x10341ea41758326 0xbde028857a8327))))) (q (q (q (q (w 0xe0c40782b30f85 0x268462644078d1a 0xaac18589fa8aff 0x16c651983190546) (w 0x2f22efc8830fc1 0x231449f487585a2 0x230e2228c3490f7 0x24da19fc33f193d)) (q (w 0xd0c31f48ef85b2 0x10bc3e843438852 0x330425e896691e3 0x10c43db48fd8ad2) (w 0x24f45e847b78856 0x20cc3eb867b1a16 0x1f4c47881e30b12 0x4540c241e3818e))) (q (q (w 0x23f437b87d7030b 0x28a20f1c48703c6 0x16260bf84451322 0x23c40c081e30fa5) (w 0x1f3c2c4877c83c7 0x87c478842f0e4a 0x3e4460891b0a72 0x3e632188c1000a)) (q (w 0x55c02989b112e9 0x3e6460800501f2 0x3e40f3c1e70301 0x222c0f745898a6a) (w 0x81c1ab80650c06 0x151c27f8b7f089e 0x1a9434e868b0d5e 0x162407788c9097a)))) (q (q (q (w 0x1f3c3e98445090e 0x87c2b4842f0e4a 0x23c407c82510772 0x2e6a0f7c5390a6a) (w 0xfbc0048b6703b6 0x17d43008a830926 0x3e449081ef1452 0x230429c829f0a6a)) (q (w 0x81e685856683df 0x1f4c22284870cbd 0x3bc21787250f9e 0x87c2b4862f040e) (w 0x5cc29c829f11e2 0x23040f7815710fa 0x17d608080088b13 0x162421a81d70c02))) (q (q (w 0x14c43e81cd030e 0x14e414f81ef02ae 0x3e446089210016 0x1a7207cc8c11872) (w 0x1ad425e81578d4a 0x20044048c51090e 0x6044fe87f90ffa 0x10c43dd41ef8726)) (q (w 0x180e21887bc8b13 0x3e232fc4310f81 0x1f7a07cc9290a76 0x10ac3f346af8856) (w 0x1fe621587dc8f77 0x117e22f813b1a05 0x1c6207cc53b01f1 0x10c43e247198862))))))))) (q (q (q (q (q (q (q (q (w 0x222e21587209067 0xc3a47ec42b0fc5 0x10ac3a4430f8eb2 0x1d664a987d48e93) (w 0x1f3a47fc42f1131 0x10bc3e9492f885e 0x11144b9844e926f 0x3bc25e842f0faa)) (q (w 0xf5416c83dd0802 0x604036807107b6 0x24dc49789290a6a 0x1b647880f911fe) (w 0x1f543be844503c5 0x23c449481e7085e 0x29cc14140719236 0x2dfc11b81e1046a))) (q (q (w 0x1a9434e868b0a8e 0x12f421787d51192 0x14d42b4807101de 0x3e4036848711e2) (w 0x3052036c92f126e 0x2fc40e880718466 0x81a0f1c56709c2 0x3940fc826f0c5e)) (q (w 0x24a40c088c10d46 0x23043518d0b03c6 0x23fc49481810a6a 0x28fa036c06d01f2) (w 0x12f40f1c487179a 0x208432841e7888a 0x113c18c86a70562 0x81e2228a1d07ba)))) (q (q (q (w 0x111410382d903c5 0x3bc25e842f0faa 0x14d446088f100da 0x23fc49b892f1252) (w 0x342c50e406d81f2 0x23fc03682f1165a 0x24a429a868101f2 0x39c5b7406d9182)) (q (w 0xff41a941e3801a 0x81e0c083db07ae 0x24a400682f314ae 0x1b6460806d0a6a) (w 0x1b2345c42b0fc1 0x125416b406d8a76 0x1a7621887c2892b 0x2f42352c4310f7d))) (q (q (w 0x1f9232bc9310cae 0x54445493d8856 0x1a64512493f8022 0x286c270494d8272) (w 0x1a8c2008567129a 0xc2c49949678302 0x14d410349738552 0x3e447f82f314ae)) (q (w 0x53448e42079252 0x3e4200843b16fa 0x24a403681811242 0x2ccc6728adc92ef) (w 0x262e494829f1242 0x2c1a4c8c05516e9 0x10fc59989f319ca 0xa7c490892d0882))))) (q (q (q (q (w 0xaba4d5c9290302 0x262c21d83fd1322 0x24a40c0829f125a 0x1544d849919242) (w 0x81c00680f91322 0x81e494806d12ee 0x764480807109e5 0x1c6103806d020e)) (q (w 0x12e45bc81c309e9 0x1c467289b11442 0x1b407c82070c86 0xe9c019406d9252) (w 0xe1c1e840718746 0x118454140f98632 0x1184300410786ea 0x27ec18682079482))) (q (q (w 0x1b21bac5b1057a 0xb54541406d8a76 0x180659982f1020e 0xf5a036c06d1181) (w 0x1b2073c2ef01ce 0xd344f2406d8a76 0x4400a871885df 0x25de218877a8e33)) (q (w 0x1df2036c53900d9 0x10c43b04991885e 0x2c38c443180da 0xcd408383d08e33) (w 0x152434a886d1696 0x15a458e88330a32 0x1c644fe83a70726 0xea4644823d0b12)))) (q (q (q (w 0x10c446081810876 0x26f6301869d0d4a 0x60411e81171911 0x2b444a949cd8862) (w 0x26f41c983890cbe 0x180c34e81810876 0x254e35288c10a6e 0x27f42b383891649)) (q (w 0x254c419843b0302 0x230438c85890302 0x27f41c489f892a7 0x1c644a9843b137b) (w 0x254e0c088c10b12 0x278614a82e713f9 0x279e0c080f9193a 0x7be29b82e703dd))) (q (q (w 0x3e22c7c58f0209 0x254c4f388c503de 0x233c4f080f893cf 0x3e64a9818113ce) (w 0x3e451083871085 0x3e60c0843b12a6 0x279e0c081151811 0x27ce036842f0ec5)) (q (w 0x8140bc80610209 0x78410189a7132a 0x5cc148845704ce 0x18603684a50942) (w 0x1ae4133849f1579 0x12ec27982810376 0x17ac4a8886d00c2 0x1a8434a85d910ca)))))) (q (q (q (q (q (w 0x4162b485190a8a 0x246c082842f1309 0x119c4aa848500a6 0xe4c4f9898b1482) (w 0x23fc00c88f101de 0x21b403086e2820b 0x8f443285eb12a2 0x13ac44386830cf6)) (q (w 0x9448d8483090a 0x15a44aa82c900a6 0x12f400c845313e6 0x1d62030c8f1126e) (w 0x24dc030892f085e 0xe4c47f89e7020a 0x248435188c51492 0x10fc07c88f101de))) (q (q (w 0x3044a9892b0302 0x1861e882d907aa 0x1b4082c42f00b9 0x1d644f280608eb3) (w 0x2a3c1a9406181f2 0x3e43ac806106ca 0x254c6728b2e80c3 0x123c24885f4910f)) (q (w 0x255416480250906 0x2534229806d0a7a 0x2314443806112ce 0x254c07c89210302) (w 0x23fc4f281048593 0x3e4431806d0592 0x154c5e342c992a6 0xb54168894b063e)))) (q (q (q (w 0x259c1648365076a 0x2924443845300c2 0x1a8c49088c500da 0x10ec0c0895301f2) (w 0x79c3b640618302 0x1dc43b787750ee6 0x10bc46440f980da 0x1b4215876483cf)) (q (w 0x11640a488708593 0x11cc2ac84a10076 0x128c0f581e508da 0x2dfc15884bb0912) (w 0x1abc2d889fb088a 0x254443688eb0a6e 0x152434a86971042 0xea41d3897b047a))) (q (q (w 0x6042b4843b0726 0xb243fc87b71252 0x184345893d0a32 0x14640ab86b48077) (w 0x1abc47e8487097a 0xec29b8647127a 0x18434589290302 0xa5417489fc8077)) (q (w 0xa4c26889fc82af 0x55c42d831913f6 0xc3a174c43b074e 0x10fc0c08115009a) (w 0xc7402884b50302 0x27f449881490e92 0x1a5449f82b11042 0x55c35a8a290632))))) (q (q (q (q (w 0x1fe449481810726 0x1dfa026c7b70592 0x13421d41578856 0x23f429b86af0d02) (w 0x1edc494818105d2 0xec49e85190ff2 0x25ea01dc0610f76 0xb240c0823d022e)) (q (w 0x1c414985b0809b 0x8142cb40718302 0x7440ea860f0026 0x13040b981c9056e) (w 0x1284253888b08b6 0xc7c16c82eb00a6 0xac43a48a330632 0x12240a081490296))) (q (q (w 0x254440f846f0ca2 0x26e424386951042 0x1abc222807111fa 0x10fc1c9804d0a6e) (w 0x1fe44948c030876 0xb243db8311127a 0x18434581810076 0xba6005893e80e3)) (q (w 0x10ec1d183a70589 0xec17480710302 0xee03089290ff2 0x45c64340618a66) (w 0x1c64f98181047a 0x24da175c5310075 0xbac49786011112 0x23040c0843f00e2)))) (q (q (q (w 0xe4c03080ef11e2 0x287451488fe85d7 0x10ea187c8c110c6 0x99a175c18105d6) (w 0x19ac4c881dd0e56 0x230448d891d0336 0x29c425d81d911e2 0xb54168894b09de)) (q (w 0xc3c16c88630066 0x233c03088c10a62 0xbac21d803b118a 0x164c4f9442b8302) (w 0x334c082445b926e 0x116c48d805311fe 0x1c4460803b00da 0xabc21582d1063e))) (q (q (w 0x218c497829f1402 0x10ec21f83930a62 0xbac01d88cf118a 0x41603088c10302) (w 0x4140308ce5061d 0xec299892880c3 0x2734220403b80c2 0x249a082c18100c3)) (q (w 0x155c0a484bb1576 0x1a5c41088eb08de 0x293424285470d2a 0x162401d83dd0ad2) (w 0x113a175c8330862 0x1114175865f1622 0x15a428c85370c06 0x1a94200883307ba))))))) (q (q (q (q (q (q (w 0x41434e81810076 0xffc38c858913fa 0x182082c03b0302 0xec1ff871913fa) (w 0x155a030c5890302 0x15a427784bb0b9e 0xeba175c03b07ba 0x151c1c886a1011a)) (q (w 0x524175848505a6 0x25da187c4310ad2 0x8ac64281e110aa 0xe44350808d0bd6) (w 0x268c24282d30a8e 0x10c42b4830f124e 0x268c493430f8a32 0x151c234848505d6))) (q (q (w 0x1ab4436882f09fe 0x12c425d85570d4e 0x15a418783350792 0x27f41fe82af07ba) (w 0x14641ff87190b12 0xec0c084011066 0xc3e434843085d7 0x25dc64281030b79)) (q (w 0x5cc18789270322 0x23ac2ab84bb0966 0x1a5c2ec85eb0b22 0x197c24385470d42) (w 0x114429b860305d6 0x1a741ee85690a32 0x41420088330862 0x1860c0803b00c2)))) (q (q (q (w 0xe9c4fe82931245 0x32741fe83ff0872 0x248c11e876a8207 0xea41d3838b108a) (w 0x41603681810872 0x8c175c90100a9 0xc7c1e482f30722 0x8dc01d82bd13b6)) (q (w 0xabc1498a20861f 0x100464e830f040e 0x60401d83fd07fe 0x8f45fb8844840f) (w 0xaf418c82d901f2 0x2b3429b83fd055e 0x11440c083ff0802 0xc3e08b86da81f3))) (q (q (w 0x25b407c876b047a 0x14dc0828441040e 0x60401d83fd00da 0x7bc18c40f980c2) (w 0x1a04566838b12da 0xffc20081030a6e 0x40e01d80610302 0xbac4ac8281130d)) (q (w 0xec0c0840100da 0x14dc2208bf7020b 0x10045108a830926 0xf241c8831f0046) (w 0x276c1798103057a 0xff41ff8c9d055e 0x1844b681810076 0x1afc4c7844e83df))))) (q (q (q (q (w 0x200440488050ffa 0x81e09e81370276 0x12540ea863705ad 0x100410382af00aa) (w 0xff41ff856907ba 0xc7c011803b0302 0xe4418c82f312da 0xabc15e83190792)) (q (w 0x1144566820707fa 0x15a41ee840101f2 0x18429b896d03de 0xec0c083ff0206) (w 0x10bc37b40618a66 0x18401d81810806 0x184038844081f3 0x8f442240718302))) (q (q (w 0x15a41c98a490a92 0x78467341038302 0x1d64242826f0906 0x5cc08180710a8e) (w 0x17ac4a8882f094a 0x155c35886a70d5a 0xb641e68937097a 0xc6422988f11632)) (q (w 0x14f40f382bf1442 0x27cc1ee806d0ad2 0xabc460840101de 0xec1fe83ff1242) (w 0x40e030892d0302 0x2d3425c81c300a9 0x88459f831883cf 0x21b451f850105b2)))) (q (q (q (w 0x155c353882112a2 0x7be25e84450ad2 0x81e0f08cab0455 0x8f40388a491089) (w 0x24b401d818107fe 0x1c603089f31242 0xbdc48d81490cad 0x27cc15882c111fe)) (q (w 0xffc49082af1182 0x24b40c0803b07fa 0xbae0308937125e 0xbac35e89f71321) (w 0x18407783dd0ad2 0x3e401d81810802 0x93c35c43af8206 0x22140fb8bf700a6))) (q (q (w 0x145c4c8851504d6 0x1b42b485570d7a 0x189407c80ef07ba 0x124c5ba81030a62) (w 0xc6417983cd0792 0xabc2008a4d05a6 0xec1fe83ff1242 0x1844608181125a)) (q (w 0x2fdc10385148857 0x17ac41785470a2e 0x1b42b486b10d5a 0x27cc490892d07fe) (w 0x1c4081803b0302 0x76c4b8420780c2 0x9a413581f7085f 0x3bc49082791322)))))) (q (q (q (q (q (w 0xec0c0840100c2 0x2642218c10301f2 0x246c0fb8a1902fe 0x76c0ec8cab0012) (w 0x27cc0368bf7020a 0xbcc5ba88f1125e 0x156c28b851503c2 0x10ac25d84f30862)) (q (w 0x3bc1ee8493079a 0x15a44d58485040e 0x293416983190792 0xffc49082af0802) (w 0x23040c0892d07fa 0x14c4312803b00c2 0x29a44c841058206 0x81c1d786bd079a))) (q (q (w 0xf742b482eb069e 0x24bc243862501f2 0x24dc25e81030a62 0x18407788f1020a) (w 0xbae01d81810802 0x32ac0298a191235 0x2fdc0f0888502e6 0x145c4c8851504d6)) (q (w 0xbcc10385570d7a 0xc6418f83c9079a 0x24dc24384bd05d6 0x15a44788625020a) (w 0x27cc1ff83dd00da 0xec490840101de 0x3e40c088c1125a 0x1840818531125e)))) (q (q (q (w 0x295c0ec805481df 0x13d40f3850f07b6 0x28841698a291362 0xbc41fe83ff055e) (w 0x24b401d810301de 0x60403089211182 0x2fdc4ec884481f3 0x1a5447f89f700ba)) (q (w 0x11b41ed882114ae 0x2b3424384430a1e 0x28a415880f9126e 0x24bc07782f11442) (w 0xffc03680710a62 0x24b401d89210802 0x40c0c080611182 0x216c18489c680c3))) (q (q (w 0x24a401d837500db 0x1c603087f90f6e 0x22e2077c5e11909 0x60403885b1057a) (w 0xba43fc87b70076 0x1c603089290a6e 0x146422781ef16d5 0x1edc01d83dd0ad2)) (q (w 0x3e624380610592 0x1eec45c841316b5 0x24a401d818101f2 0x1a2c17487f90f6e) (w 0x24f403888fd00c2 0x18449485370d5e 0x55c63284b880e3 0x5240dc8b6302e6))))) (q (q (q (q (w 0x151c24289a30e92 0x1ab42ec85eb105e 0x12ec28c85570d62 0x22e457587430f76) (w 0xb2401d83dd0ad2 0x110402685370d5e 0x1fe4228869b13fa 0x6043db892905d2)) (q (w 0x4545e440f980c2 0x27f4081c4410076 0x24a40c082e90ff2 0x70c533410580c2) (w 0xc7c0828c4b1376 0x27f407c82a5057a 0x1fe43db81810d36 0x24a4228893d05d2))) (q (q (w 0x35c37c40f980c2 0x4160f5826104f2 0x55c0c888690e91 0x12ec2598173020a) (w 0x164447585f90aae 0x151c35086970bb2 0x16542208743009a 0x22e43dd86350a32)) (q (w 0xec1ee81810ad2 0x121c17482c90ff2 0x40a082c06111fa 0x1840c08929074e) (w 0x5cc68c81568207 0x5244348b630452 0x17ac2ec80610592 0x140c046895c83cf)))) (q (q (q (w 0xb2449481eb190a 0x64463241ef80c2 0x1d240f78157040f 0x1a542f5886d03ce) (w 0x24f42b485470d42 0x60420b848700c2 0x40c11881ef8076 0x1a0c3db82bd0632)) (q (w 0xe9c220804d11fa 0x114403880f9020a 0x14dc3578181127a 0x2112118c0611252) (w 0x17ac64288b70126 0xb243fc81570462 0xe9c220804d05d2 0x14dc35781050206))) (q (q (w 0x24a4228807101f2 0xec0c08061127a 0x11bc27d891682af 0xb240a481e70cc2) (w 0x81c3a441e780c2 0x105c0f7815703ce 0x110418c804d0206 0x60408283a7057a)) (q (w 0x114449e87b70076 0x1c407c88fd090e 0x18449485370d5e 0xee03089290a66) (w 0x16c2026c4bd014d 0x9a42bf40618716 0x29e1a68bae80e3 0x1f605b807d17c1)))))))) (q (q (q (q (q (q (w 0x2ba07cc18f1275 0x15b440d40af899e 0x182c3f341038ae6 0x55e0ca87e0820b) (w 0xf0a0c0c03b1289 0x28b40cac03b01ae 0xca43c041e78d6e 0x81e01d8cb083df)) (q (w 0x81a118c30d13f5 0x51411642c982fe 0xec42042e98476 0xdd65de87f085d7) (w 0x32a1d7c03b108d 0x240c53f40cb849a 0xec46681088793 0x20c05280ba8857))) (q (q (w 0x10c61518b508177 0x1f0222dc8a904c1 0x15cc40944698ae6 0x12562b987e28927) (w 0x329225ac5750f71 0x7740ed84c18aea 0x13fe2ba87ee89f7 0x140e01d800102fe)) (q (w 0x2032287c5750fb1 0xe9c45c45698ae6 0x10de01d84368b13 0x1e3c37786391145) (w 0x8dc5b345938efe 0x7dc0c382f88b2b 0x1d9a2cbc26b04d2 0x16f601d87ed11c2)))) (q (q (q (w 0x12622e7c3a90881 0x7bc3c5449982d6 0x2f5425141ef8ef6 0x1fd22f0c7c50f7e) (w 0x313c22045f586ea 0x182e088824e8c07 0x49231cc71b0c75 0x5243b84647831e)) (q (w 0x81c3b84657901a 0xe74458465f901a 0x2ee407e8a8a8d07 0x1a5e5038a0a8d17) (w 0xcf234ec90d04cd 0x2e4447a433d8076 0x10ba351c90103b2 0x75417c442f83ba))) (q (q (w 0x6441338b8f03ee 0x133c55d46a591ee 0x1abe01d88388d5b 0x432084c03b0211) (w 0xec1bf410d8076 0x42e01d810a86ff 0xf0a1e2c03b0789 0xec1e043c38076)) (q (w 0xe0e01d83828783 0xe021c2c03b0709 0xec18a43818076 0x1ac601d8942862b) (w 0x28c235ac03b1475 0xec52946b78076 0x17fe01d85fe8d7b 0x28ba35fc03b1501))))) (q (q (q (q (w 0xec2b547198076 0x1c6e01d88b28ad7 0x21ca395c03b14e9 0xec35d47498076) (w 0x1d6601d8a588d77 0x2a4a3dbc03b11b1 0xec53547bb8076 0x601d80008ff3)) (q (w 0xf3a410c03b1691 0xec42643cf8076 0x20e601d8aca9067 0x2c8a420c03b10a1) (w 0xec53e48458076 0x213601d8c9a908f 0x32e2428c03b14f5 0xec65a48558076))) (q (q (w 0x21c601d8ce090db 0x2a42167c03b059d 0xec5bb48738076 0x175601d85d4910f) (w 0xeb2444c03b11c1 0xec69043ad8076 0x1cde01d87369117 0xeda458c03b1a19)) (q (w 0xec5b243b78076 0x22601d80889167 0xfc2460c03b12f9 0xec30343f18076) (w 0x27601d809c8c0f 0x2d2466c03b15f5 0xec1e940b58076 0x236601d8a7687a7)))) (q (q (q (w 0x17a24ec03b0939 0xec203405f8076 0x1cbe01d872e880f 0x1d2201dc03b01c1) (w 0x52435840e1933a 0xb6451683c491c3 0x243c31f48f1953e 0x23fe542838291fb)) (q (w 0x42a486ca5b0701 0x2194086490f9152 0x13da48dc633122f 0x13de099816d09c6) (w 0x1d82490c02705ad 0x1db23dac7b5124a 0x1b22491c7cf124a 0x24a63698927924a))) (q (q (w 0x1dec3c48a170ddd 0x940ae492b8efe 0x24b602b81cc804b 0x24be0e48d050395) (w 0x1df432d88a9156d 0x196e3eb87c70dee 0x164e3bf833b0b25 0x23863b188e10f9d)) (q (w 0x20620d9c1870365 0x1ac07f4937865a 0x24f6063810a81ff 0x264a49fca050219) (w 0x173202cc36100b2 0x8b21b0c24d0496 0x23ac39549438e1a 0x254604a810c928b)))))) (q (q (q (q (q (w 0x2882291c6910a45 0x144093469185a2 0xed4527495390fa 0xcf619d833c92bb) (w 0xe0a4b3c1bb0001 0x234c1c248cb9196 0x25de432810a91a7 0xac446a497b8c7e)) (q (w 0x2459b497d8632 0x144611498b801e 0x2ac24c7c199033a 0x11143f94991974e) (w 0x37407f83d4932b 0x26760e7800081ff 0xf1e19d80cd078d 0x78a4d5c2d31465))) (q (q (w 0x1a1a0f1c19b0096 0x2f0a343c14903d6 0xc524dcc5150c86 0x100458f49cd8562) (w 0x279e2098b1c93b3 0xdfa4f9c1eb1219 0x187418a42238446 0x136c2678a3893f3)) (q (w 0x280642b87a693ff 0x10ec2af895f1171 0x19642a18222940f 0xd1a2a1c4450566) (w 0x78c0cc43478802 0x78e060810a8333 0x1cda18ac2d90629 0x223c3fe465983d6)))) (q (q (q (w 0x22243ad4a1b88c2 0x602511ccbf0f0e 0x1ccc3bf4a2b9956 0x74c5c847338f1a) (w 0xe6c04a8380945b 0x28c605187f8945f 0x15aa51dca850709 0x25142ac4a3f8bd6)) (q (w 0x294e0608a30928b 0x295620b81151175 0x1d2452cc8ed0215 0x1caa532c0c114b7) (w 0x4545d44a6796c2 0x45c4a886c094d7 0x29de064884494eb 0x15b43e989a10fad))) (q (q (w 0x7645c74a7b8ae6 0x278c35d4a7d8322 0x225c208843e93c7 0x2a0e1f184369503) (w 0x2a1e0c381d1171d 0x2512547c9e90d75 0x99a4a2c4bd0ade 0x2a460f085af1976)) (q (w 0x32ac11e8737021a 0x1d1c02e87630da6 0x72c01281c89527 0xccc54d87c8804b) (w 0x119c3a388e11956 0x32ac08b8cc88397 0xa145588173127e 0x1d1c2738283012e))))) (q (q (q (q (w 0x72c3e7805d0a62 0x14c40b989908397 0x1740e588e1127e 0x2e744c848e18e8e) (w 0xccc45b87c8953f 0x2382551c7cd0f2a 0x15aa470caa31956 0x28fc1144aa3955e)) (q (w 0x92c6754a3f8292 0x174c2c58266955f 0x8dc3b18747037a 0x1d1a2c5c1cb00ba) (w 0x23843eb856f1546 0x14c44c8817311c3 0x1d1c3b181490f9e 0x5cc2c5805d0396))) (q (q (w 0x10141de41cb91c2 0x22422c5c11711ca 0x1f5c22788e187ba 0x13e43e884e70b16) (w 0x1741168cab1992 0x1c6c45081cb0ec6 0x8ba2c5c2eb0d4e 0x32ac4228ab395c6)) (q (w 0x75438e8d0f0da6 0x211602e8bf10ec6 0x211414481171389 0x162c11b83330f92) (w 0x1c6c3a488a111da 0x162e2b981cb0ec6 0x1c6c3fc88a11565 0x15cc4fa48458ade)))) (q (w 0x1f3c273868b0a2e 0x21143eb86d30a62 0xccc3e481171956 0x1743b1858b0faa) (w 0x108b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(18,8486322025807343861928),(20,96768768532615),(25,76473450457222096153542850),(29,542278793643060787966204633110),(30,1878041729362509835),(31,8117486221324924985492),(38,70726772642440921022365736),(44,2028471240184499819158772492877830),(46,117660227911766),(47,1499264),(48,72846414743955679473230031),(49,282270278373146871828672757766),(54,8634116679520659103951),(56,626470808782878217861223268506),(58,9003105606939358675099),(62,3122240455364267479428002563906189049081307158),(63,9335137971074227364009),(66,139104596926637),(67,1657393389933256807),(68,100613904670767),(72,120409074057373),(75,131953543487662),(78,846820508149126327687409426454),(83,70730241089747271422206090),(84,1139543762806857955),(86,117659959230615),(87,76473450479738995181469900),(89,8412701696994047139979),(90,16174546990),(93,7969961801733878522003),(101,96218610139289),(108,139104060121269),(111,8264983604474263158880),(112,8590680093),(115,990912328303599755),(118,119859250954395),(119,13909362977973501091862),(124,69520134529876093897367686),(126,1139544862251368625),(127,990912325082046604),(128,9335137989217176010933),(129,16913399937),(130,9298140883638609731611),(131,9298244509318107455688),(132,19193348118),(133,2342938),(134,2342934),(135,8633913992795529773222),(143,1139543761732985012),(145,8412526042313250930856),(146,873792345753075846),(147,873796743799586950),(148,124804368777350),(150,14905419600110310195234),(151,873791246241448070),(152,873797843311214726),(159,107214464712872),(166,1139543212178202799),(167,10847144907794660253702),(168,139103322177749),(169,792729753027199111),(171,940906974040123966614305194044),(172,819750800968704134),(173,1035923583082487942),(174,1035927981128999046),(181,128104850071694),(186,1058470171944280203),(188,2170465435547780508135207559380998),(190,8855401009271242760281),(192,1048598),(193,163425616307353245215308726278),(194,16980385949),(201,1139531116342124698),(202,1558296054712647739),(203,8707921672960638042284),(204,73148646149317538956542123),(205,1053937981860438154),(206,1053944578930204810),(207,1053944579064422538),(215,596756014533390891336538120360),(217,8707705472689995358348),(229,963870387493281878),(241,2343067),(243,414381199000559638),(247,1080987069697179706),(248,11289920815357093109778),(253,16174735535),(254,1099011912291967123),(255,837769598262837394),(256,1089973376620331187),(257,1089971177462849682),(259,576517380843626538),(264,1819518574713471015),(273,35063091961362347096424518),(280,8892366596801457397960),(284,1085489020795371696),(288,2028448957263792785910361177210905),(289,8670978641370167517280),(292,9298194958725479071868),(297,307042983687456028022492430370),(303,128657693171867),(306,1288077326143430681),(313,109411771653779054783848495),(333,1805998431794724930),(335,1035948325181448397),(336,16175161517),(342,6826092539524871831700),(347,1468220762757849094),(348,1468229558850871302),(349,139104530170037),(354,76473229087284363116740802),(356,4722848424658582560815),(357,963883583378350214),(358,1035945026109628550),(359,4722848401019082522671),(369,12175256455500821782538),(370,262466865186225991416331452422),(372,1396172513025007638),(373,3383424),(375,990912328974688403),(379,120410416210059),(380,1026919683100868776),(381,1053955576194228362),(382,1053962173263995018),(391,125909182193688),(394,183632065585222),(397,8523418192982236782734),(402,139104530301109),(411,247615514129579597171806781446),(414,4722884447410435317786),(415,2332724718724998253253191903821830),(416,12470404365078758055954),(417,481935743771074586),(418,12470512453668838203410),(419,5132048865549338369752181948137666),(421,1094495120404332698),(424,995413179554291858),(425,1089988771796639890),(426,1089990970819895442),(432,1089972826193207410),(441,86447051503473951885164656),(442,8855491120847081283680),(444,9335137988668561154249),(447,1540279456911474758),(448,1540279456911474710),(449,1540279456911376406),(450,1540278906820018198),(454,1103514964714029236),(460,139104463184045),(466,8412692696941886718105),(469,139103322202272),(470,576493741612023834),(471,70375254491224),(472,9335137998014879834326),(473,123159866687640),(475,2596455472855711875676756696039490),(478,9335142504363957059756),(480,1558296054712647754),(481,1558296054712647706),(482,1558296054712582170),(483,284753715345052506867613786141),(484,1878051628255887419),(485,73753441132047226266411154),(487,12765561280206010277917),(489,70375724220472),(500,72846340947973834312057026),(503,1053945129424298158),(504,4722929496602325114972),(505,14942425704640249831490),(509,307039356319764441765379588124),(514,9335133468024087371936),(515,846824135369716858559388114966),(520,8412728729037172129949),(527,837769592356388891),(528,316947410253454002462005059606),(529,1585337444088905815),(530,157236672782361),(531,34760233285634986286137366),(532,12765628834750780792858),(533,252231818252861462),(534,5132043911673376540432648176787628),(535,1085492866602901675),(536,1008927827197239452),(538,113812943519879),(539,1585337444088905816),(547,194620672491619),(548,8276119424661462350836712159436845),(549,1013427577325617304),(550,13208620921142909927527),(551,14020088509202183315548),(552,1859799),(553,16242262243),(557,1292565532004139034),(559,129207985717422),(564,131955220815950),(571,128106997825704),(573,128106460790951),(576,15089733908563463725062),(580,1612345298024587305),(582,113652309276032744794407000),(585,131957099864170),(586,131956026122330),(587,128108541313192),(588,1080992017096761486),(590,8458081755156015649691427482067026),(599,8670992143371883397274),(602,123159127793742),(603,15100879001),(608,1008905284121591937),(613,63140926257732844179407102635525439554),(614,29058850871),(617,132506923172013),(619,11142923420280904179759),(620,1035930179346415643),(624,1080994218401956012),(625,1135037413930541228),(626,9298240006267967209642),(635,76171219020335036996460713),(637,1085490667579646081),(639,128657893892202),(641,8634085128478770290731),(644,16443400372),(646,16443400371),(647,123159933100122),(654,995407130629849244),(657,14905527722240192970804),(661,138554908754132),(662,134706416681140),(663,76473487395749538381070513),(673,319423593227630013914054017103),(681,100067437764751),(686,1085496716705767594),(692,131956831428710),(693,3539072),(700,14351864145614343323654),(701,120410415939723),(702,14499438098204019736582),(703,76473487400253688703828142),(704,14315123789751604543522),(705,14942159955973048975366),(706,123615100178949695544115210),(707,15089887040847405711394),(708,76472970819354333613318338),(709,70730056473637716092436518),(710,8412728729038447247554),(711,25841073602582),(712,3547451),(713,76170370253893075687104570),(714,16174653497),(715,8966144543353965183130),(718,3318037),(720,3449113),(721,3514649),(722,3416349),(723,3514653),(724,59485062437019639940397353020015870023),(728,8892384612299277197510),(729,4612203994514123972650),(730,14794739135668052885538),(731,113261912268854),(732,3187015),(733,3186983),(734,8486511180287073583151),(735,247605539200129040543652315146),(737,3285287),(739,123157517049910),(740,3219795),(741,963872585039945786),(742,1089970077414260850),(743,123709487841433),(746,70371898638374),(748,3547439),(749,3186995),(751,11142887382686181580847),(752,896344759624742151614636867626),(753,284758853980834193189330411567),(754,133057014022241),(757,3547447),(758,76170813065820638844485719),(759,13872528067959399579673),(760,8412728728488423030978),(761,16107962574),(762,9298240005718076661856),(764,1711436585595797564),(765,3350845),(766,1035908187906162790),(767,576491542320398358),(768,76171219002313491393200335),(769,68917073748280760425775261),(770,3318087),(771,25841342136342),(772,1824012830304206914),(773,6826115061372037636253),(774,1089951383434608754),(776,1080944184179867760),(778,131953609941046),(780,4908922549543368172693783256358970),(781,131953609793590),(782,3514703),(783,10552262773820952797243),(784,702641815480746012),(786,15705358563),(788,11585037213481465954351),(789,20268277807),(790,15101239456),(791,1080994218401956011),(792,307044495029306091031446962228),(794,9298240006267967611082),(795,15637807273),(796,190772851605607),(798,3514715),(800,139104597270685),(801,1859767),(803,7158178969948368552070),(804,123157516771382),(805,3514721),(806,391843957598208026),(808,1612350795918622790),(809,67133518563449852033142546417290903586),(811,8855473083357954695207),(812,517946396499173401),(813,76170370380010360679350322),(814,131956429209654),(815,72544035498877165318299690),(818,139104396075228),(820,1338782651207984607975840436797446),(821,486447588594638895),(822,1693417238075727897),(823,32342381650910976496230442),(826,4722848418613416312911),(827,1139531114798760093),(828,414381198463688726),(830,522479686430548056),(831,3481969),(832,16242229475),(833,594245072359000954019892265000),(834,1103514963975757970),(835,287236849531992808752303956010),(836,14020088509751603503133),(837,9335151511563211817112),(838,12618090910408166268950),(840,1058466323519627465),(841,68725987041368),(843,1080963977805299864),(844,134706416525492),(845,1085496717980852429),(846,981887535050621074),(849,9335137975472408092825),(850,76473524266697695753003180),(852,1950088878576943126),(853,14942313108601580388418),(854,139104396075183),(855,4722888953758908874808),(856,3154427926),(857,76473487400253688167121097),(858,30790016974870),(859,68727194976312),(860,1053943479552794762),(861,3473536),(862,157234122432534),(863,576508584750628889),(866,810742502202212376),(884,123708816752797),(885,309519165997612314212440637474),(901,34760011924706101771681818),(902,247607957310063223079140941863),(904,819735405792378934),(906,837749804301860922),(907,15100805213),(908,70376529526840),(909,3440768),(910,963869287847886934),(912,981864992377716826),(914,7651115062),(917,3408000),(919,4243161012349989756950),(921,4908882922159277873238764220268566),(923,30790016974873),(925,1135006073687965820),(927,15089733922307694616582),(929,8412728726288393060509),(930,819754099772031030),(932,3506304),(934,139104060448981),(935,1666400589322141778),(936,9298212923639857995875),(937,1080987070233444441),(940,35063091961364546388115530),(975,259998541189180248672323338274),(986,7896134305131719491634),(987,4722888948260679376921),(989,576493191252230170),(997,10552618576337483726927),(1020,8590147606),(1039,196819561537571),(1040,103375185313602399407587406),(1041,3383583),(1042,2029367053930761338902),(1043,8670987648569691291822),(1044,1035951067181686880),(1045,95668988403846),(1046,12550815771),(1047,3449209),(1048,1008908577555570715),(1049,4722884455657577693222),(1050,130305953980587),(1051,7158178974346951868550),(1052,576524531696156754),(1053,564566854535789587791952896143),(1054,1035947773545725979),(1055,2892063),(1056,63779258556504),(1057,1058466873409683663),(1058,70730056473663004859875366),(1059,576529479565672540),(1060,131956831207521),(1061,3481959),(1062,157244793782331),(1063,1049465718582927530),(1064,68727195009084),(1065,1855553423006302264),(1066,1288061932712206361),(1067,15839617219),(1068,13893189703),(1069,127008023109834),(1070,3416427),(1071,1414199006430904349),(1072,113813010735243),(1073,120960977592459),(1074,3547423),(1075,1058448728514674830),(1076,1360143716006092842),(1077,12550619179),(1078,28455182449),(1079,113812742398087),(1080,563012083009732650),(1081,21270183481367067735327128900281384994),(1082,7416487435122425118868),(1083,932341891634348167),(1084,13892698183),(1085,581900130890490747562029564038),(1086,932341341542989959),(1087,19193880635),(1088,16980476021),(1089,166033436925999),(1090,8965991420966902775942),(1091,270248416054034454),(1092,70375656841263),(1093,12987435652986237100124),(1094,139104596893867),(1095,139104396075240),(1096,15101296793),(1097,1139543212648317130),(1098,132503567728809),(1099,123708548317337),(1100,963850593868234838),(1101,23690141751),(1102,129205167055002),(1103,132503433453728),(1104,3449143),(1105,1288149352678916154),(1106,38689205310399632647012378),(1107,3416379),(1108,2580767),(1109,9298240006265349996719),(1110,1134987379708313724),(1111,1008886590141939808),(1112,4722884429816101527578),(1113,3154460698),(1114,1053937981860438171),(1115,1139536065151385753),(1116,9335079445721964413122),(1117,139102986281120),(1118,517963990832963609),(1119,3481903),(1120,576522881623326776),(1121,109412029908202684592807978),(1122,14765744323),(1123,38689906340698385469980694),(1124,1135040161366581334),(1125,1400667868462891030),(1126,12987084357369814777885),(1127,16980418780),(1128,3449175),(1129,391858252256043030),(1130,48384350666777),(1131,3383639),(1132,576529478290440221),(1133,2547999),(1134,963870386218524806),(1135,113643749932732747138621479),(1136,15100747869),(1137,1058442130840731787),(1138,11745468576),(1139,9335079443522806939842),(1140,1008923976489705526),(1141,3416445),(1142,3514655),(1143,13356357003319171670058),(1144,61356379956227389966729241),(1145,1747451636638908482),(1146,1139513522478481561),(1147,2072805),(1148,842274846687830140),(1149,102816686686381),(1150,23286988822),(1151,1932092624492609558),(1152,16174743727),(1153,3416411),(1154,2842967),(1155,896312544523829383),(1156,252231819058167830),(1157,127008023109774),(1158,26599578134316626766872598),(1159,2580506),(1160,9335079445720555077792),(1161,1085463729074946190),(1162,123157517180982),(1163,3547158),(1164,16174653600),(1165,2809878),(1166,113812742455430),(1167,1035945575462789254),(1168,1044953874295808135),(1169,8486466144289054720050),(1170,47832514355250),(1171,6715299437806151417880),(1172,7896026202246511738904),(1173,70730204155715732374257722),(1174,7600851288121161105542),(1175,8597218666330316988586),(1176,1612350795918393382),(1177,8929215044004330766538),(1178,16174735529),(1179,133057014022223),(1180,8634085096041432768608),(1181,8486322025257252274310),(1182,19193618461),(1183,3154460694),(1184,126458870636646),(1185,51509613241051774149857492653679403030),(1186,563013732679901244),(1187,16107962497),(1188,102816619602090),(1189,132505715417264),(1190,9335142496116613521581),(1191,1135030266030686301),(1192,19193847833),(1193,512565815771121345115649622159),(1194,127007485706375),(1195,16174678121),(1196,101717040799896),(1197,132506721919137),(1198,71637156810886830148354200),(1199,132506990731465),(1200,3449203),(1201,116011027546259),(1202,118211392684167),(1203,20268302378),(1204,932356186829086859),(1205,118211392954503),(1206,1695939),(1207,8486484158686758821927),(1208,1026919682631098536),(1209,8929291605748087439565),(1210,8633913992245169733770),(1211,3547162),(1212,1058466323385409690),(1213,2842650),(1214,932356179446390809),(1215,16175128745),(1216,131949046661206),(1217,1135037413930401964),(1218,7651246166),(1219,76171219020333934464827560),(1220,76171219020333935068840108),(1221,68915929865478614002499726),(1222,102816753819802),(1223,1053956124741828779),(1224,1089973926577488042),(1225,247613398103490317664657686534),(1226,8929232996822739083360),(1227,129207784136843),(1228,3416435),(1229,1135024761694109782),(1230,93469629595694),(1231,16174129257),(1232,139104463233197),(1233,16175136943),(1234,113810661818503),(1235,1666400589322010674),(1236,4722834905063338852377),(1237,8634125685069908115657),(1238,7895990152560785154087),(1239,396364600662482970),(1240,129207314800782),(1241,14698438810),(1242,599233708074473546525510582444),(1243,9298172442926029996188),(1244,73753441168072177142481074),(1245,1139543212648317098),(1246,71032804631087402815512770),(1247,1053945129088696492),(1248,16980344949),(1249,8590581782),(1251,8634116677871190270156),(1252,1058466323049865370),(1253,13651108582383788974135),(1254,183631797149770),(1255,16979501149),(1256,76472970792326687528386754),(1257,71637267540893617756922050),(1258,986406529451647123),(1259,1288162548965933170),(1260,5132048863433349210006662137102540),(1261,118211393175753),(1262,139102986346675),(1263,30239925420057),(1264,68917073739274662092333259),(1265,576520133112578090),(1266,990912328639144083),(1267,139104395993293),(1268,3481963),(1269,123709823819987),(1270,916151800327122249307646722098),(1271,3449191),(1272,132506923630797),(1273,284752808613771781502900035606),(1275,1094495119531794579),(1276,235850546364486),(1277,1085497268005273800),(1278,8412728726839155589314),(1279,76473450488742895968469198),(1280,15839289450),(1281,120410617782426),(1282,19260629034),(1283,626471715477224915537260904642),(1284,981870491076804751),(1285,100067639034008),(1286,1013427577661161624),(1287,1080983767806246939),(1288,139104060383445),(1289,990912329109119178),(1290,9335137995266369102024),(1291,481935743771074589),(1292,3800277004654618165270),(1293,139104396025962),(1294,120960977551507),(1295,810742502202245148),(1296,129207314800838),(1297,91282533493061179851931695),(1298,139104597319899),(1299,581901340111435754874072531138),(1300,13893189767),(1301,117659959230592),(1302,1085474175374975149),(1303,188022327492633),(1304,70374583099418),(1305,1053962173465329862),(1306,542281213413427157804422217866),(1307,1292566082363932698),(1308,8634067138824709456076),(1309,1932092074401251350),(1310,132506990731433),(1311,4722830384421281349679),(1312,1135039612953886924),(1313,12349317273),(1314,604185469818179189645885489330),(1315,15235178663),(1316,8412728726838417309849),(1317,12765628834750780792861),(1318,9298244509318241878237),(1319,130307229155533),(1320,134702725243050),(1321,85220741799991),(1322,139103321825437),(1323,13892804747),(1324,3514394),(1325,1048602),(1326,133603213615274),(1327,119857237680263),(1328,14351864159359312551942),(1329,12148015257),(1330,1269888),(1331,576524531696025650),(1332,133603213394067),(1333,123707340529821),(1334,599233709255209296722970951818),(1335,1837523629186318402),(1336,139102986313901),(1337,1035925232752582790),(1338,10552551008599177617436),(1339,1288079524898250777),(1340,1035937327380496551),(1341,1089988769178722390),(1342,1085496715833204911),(1343,1558296054712582203),(1344,8412728714191080497305),(1345,12987084357369814802520),(1346,3514711),(1347,106665178685613),(1348,1049465169229701254),(1349,100067370705048),(1350,132506252026009),(1351,2973824),(1352,157792468361263),(1353,963870387493601366),(1354,16174678185),(1355,1974441),(1356,16174620832),(1357,15101001881),(1358,15101264025),(1359,76473487157031818082287789),(1360,1040428282691272873),(1361,8590319658),(1362,14351864157160289263626),(1363,1540279456911474743),(1364,986403780672577675),(1365,1396163716999209010),(1366,12550750355),(1367,963872036626833494),(1368,1089973926376145066),(1370,23018725418),(1371,19193880605),(1372,15100805209),(1373,16175169711),(1375,1000293334364073782189368819741),(1377,1310777),(1380,11585118260682304167978),(1383,66195846802871445708161179),(1385,5839142937),(1386,139102986543277),(1387,1067478468093370536),(1388,277330306866276245182980882466),(1389,139103322202328),(1391,16443408563),(1392,73753441181594520896553131),(1393,12549775387),(1394,1035941171577012321),(1395,1103507265045233832),(1396,114852675792886373922201692),(1397,1085497267870949576),(1398,132506990485703),(1399,1103514961828012178),(1400,132506990272685),(1402,914332989407846546),(1403,995415927796752562),(1404,19193847863),(1406,199564514902054),(1407,1139543212648243401),(1408,8929282601297611768013),(1409,73148129640483477639479442),(1410,15101296797),(1412,15101263965),(1413,3984978658960616013862),(1414,238047421874214),(1415,873796744135131270),(1417,129205167038618),(1419,102816082509963),(1420,1135039612953878729),(1421,1026923531458674856),(1422,139104395952333),(1423,599233709292125307270466224332),(1424,16980541549),(1427,139104597450925),(1428,129206509478086),(1429,13892149319),(1432,12550815787),(1434,1058466323519676623),(1436,8670987639222433071242),(1437,486447588594540586),(1438,132506654736553),(1440,227055661146137),(1441,131955220676705),(1442,8929215044004330725581),(1443,1053939631262097546),(1446,129207784562827),(1447,111829918476942290041921591),(1451,76473450479740094625972418),(1452,1288079527045980215),(1455,1135039612953657449),(1457,11437499272096421175334),(1459,16174743725),(1460,129757943210096),(1465,1089992620221554834),(1466,9298244509316563935374),(1468,1049465171377447046),(1470,1035947225669755014),(1473,131956428636239),(1474,1080987069697146934),(1475,1080966175620202523),(1477,1026919682966675591),(1478,837768498281513018),(1479,873801143859667114),(1480,873801143859667117),(1481,139104463192244),(1482,132502963724459),(1483,120410080764051),(1484,101716571013289),(1485,8892172918375430095021),(1486,1139543758712709291),(1487,16108003425),(1488,108202698242195238399959087),(1489,133054732320865),(1491,102816753819818),(1492,12282405024),(1493,133603213615258),(1494,9335079445721561710752),(1495,8634062630277010899082),(1496,8929066406522781909138),(1498,8486321992267675230262),(1499,123155503783960),(1500,1139544862251368620),(1501,76473561182699992212930731),(1503,102816485294240),(1504,1058470170803527855),(1508,1135028616763613340),(1509,1139542662825058485),(1511,1053944579802652841),(1512,202317723697255),(1513,132506721837225),(1515,139104597450987),(1516,67705454226584381300605015),(1517,9298172442927036965020),(1518,1135026965348057115),(1519,13355929156955920621615),(1521,16913268865),(1523,72846193301954303540723881),(1524,83568655515672),(1525,819738701038542902),(1526,5608467799828595417175),(1527,123159664853081),(1528,12349464749),(1530,96768768655499),(1531,1026944423790395545),(1532,8634058125027780444298),(1533,1103511113872875695),(1534,1085467577835462710),(1536,8412728725738905682080),(1538,12147990681),(1539,19193782298),(1541,1139534415481356435),(1542,120406858768467),(1543,13208386729564038815782),(1546,8744810635517526139046),(1547,130305752514731),(1549,1080962878159519856),(1550,16175112368),(1552,8892384588107202551974),(1555,247605237042488134778759692312),(1557,1139543762471125172),(1559,1026919682966675598),(1562,13355924648408021327914),(1564,129207314800775),(1565,8892163909526706585752),(1566,16980517037),(1568,626471715477242924436937056437),(1571,139104060448987),(1572,1139543212648308955),(1573,139104396075184),(1574,76473450479738993033724076),(1577,9298248983227028275317),(1578,133054732320881),(1579,133057014775922),(1580,1062978719843836079),(1581,124806650757288),(1582,8412557571359201657000),(1583,1135040163111411824),(1587,12618090910408166268953),(1588,963870386016690230),(1589,13872528067961144795192),(1590,1058452577610760367),(1591,990912328102273181),(1593,1080965077317025960),(1594,12618090910408098652182),(1595,626470204061704963775727493272),(1598,9298240006267967250602),(1599,120410617364555),(1600,16175169705),(1601,123706870669465),(1602,11437499272096421175318),(1605,1053941280395296874),(1606,11437823592292419944470),(1607,927840490828922958),(1608,8486430115490425069607),(1609,289708195511483172388931690502),(1611,233653402034223),(1612,119857236893723),(1614,1974501),(1616,117657945169943),(1617,8633913996085943459883),(1618,1008905284121591904),(1619,4746653355894328173782950527434919),(1620,963872585039691799),(1621,117659959230487),(1622,58829979476015),(1623,1035926881885814886),(1625,8929278076250460217391),(1627,1396163716999208998),(1630,1026919682966642856),(1633,1103501220080320664),(1634,15101264029),(1635,29058883643),(1636,123159664533590),(1638,15053106169082507141186),(1639,15089887043596923011106),(1640,108203104088588605979025455),(1642,1914089222441812010),(1643,1058466873409659027),(1644,247613398103490330311524712482),(1645,931003453725894969261518831672),(1646,139102986379445),(1649,8892294512816187367510),(1651,1396207697464320050),(1652,931003453578122858288237723704),(1654,117661569523798),(1655,132506654941360),(1656,1139544862251368629),(1657,15101288605),(1658,963868738293334102),(1659,11142887376095554420783),(1661,132503299317935),(1663,1090003616814358729),(1664,1279143794234859546),(1667,8634085152671851610159),(1671,15100977305),(1672,1139544312495554741),(1673,139102986346672),(1674,1693417239149862968),(1675,139104396075177),(1676,12550750259),(1677,1080957376573947955),(1678,981883686357368922),(1679,1139543212648358057),(1685,9298240005716868702286),(1688,76473487400253686019449006),(1689,139104396050605),(1691,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c0fe83cb087d 0x9a4133816d197a 0x211467a8285050e 0x14c431283330f92) (w 0x72c3e6858b0faa 0x144413343cb80ba 0x64427386a509ca 0x1e540e583cb150e)) (q (w 0x25dc347458b80ba 0x119c221899b0a02 0x99c0f0889d0182 0x2a1c0c884e709ca) (w 0x2a1c27286810f2a 0x162c0c887d50f2a 0x17427381cb0796 0x11fe23f88668d4b))) (q (q (w 0x10407584011991 0x147423f84b8908b 0x227407b8aad108a 0x11fe0c8826719ea) (w 0x11fc340851d0971 0x33d435289dd01ee 0x162c44e82671562 0x1740e583cb0322)) (q (w 0x226443e8cec8797 0x219c44e8aad0082 0x50402e81cb0322 0x15cc3fc43cb8796) (w 0x3042b98a5a88ff 0x2abc39b86d28b17 0x165c0ea8283046e 0x9a40f087cd0ec6)))) (q (q (q (w 0x72c2c5826b030e 0x85c1de46a580ba 0x219e0c388459772 0xcd41dd83d90f8d) (w 0xb6422789a707ba 0x219c3eb84bd094a 0x1c6c35389e912c2 0x1f542b982eb0d76)) (q (w 0x9ac0f081730d4a 0x72c273858b04d2 0x72e1e587d100ba 0xeee38e8ce31679) (w 0x26ea1e5ca510ac5 0x3645c943d98322 0x2fbc4ab83d28b17 0x266e67788b88d4b))) (q (q (w 0xeec10d85650d4a 0x1e5435189a10f9a 0x14f40ec8283046e 0x1a9602e81cb0fa6) (w 0x1e541dd899b19b9 0xeee0ec82830f9a 0x111425189170ce5 0x32ac25d83bb0f9e)) (q (w 0xa0c5c7858b02e6 0x29ec0ec86a30f92 0x1f443ea87950aea 0x1740e587d307b2) (w 0x7643e943bb8d4a 0x44c54043d98396 0x1a9617588528d47 0x1a92429c2eb0d29))))) (q (q (q (q (w 0x13d42428901046e 0x1f4c2b688c907b2 0xeee1dd87d70396 0x4e44c381910049) (w 0xf645c748c9826a 0xeec22981910f2a 0x8f438c43bb80ba 0x78e0f1826a938b)) (q (w 0x29ee0dd89f582e6 0x15ac43285d900ba 0xc7a540c3bb0e8e 0x158a2a9c4830aa6) (w 0x133c45a4ab38a52 0x36606c8ba7131a 0x1f241dd8d0f1525 0x2ec245aca810aea))) (q (q (w 0x66c141800d008e 0x1c7455884cf03ba 0x1f5c4d088b51726 0x1741dd8a810ada) (w 0x1c721ddc1cb0fa6 0x22d60e587d3152e 0x1f4a540c1db09e5 0xd42549c1cb187a)) (q (w 0x133c0cd89b903fa 0x9a42b18565008e 0x22d40fb852704ce 0x72c3e987951526) (w 0x12021a8c05d0776 0x22d6085810d013e 0x8a40f08b31040d 0x6fa549c1491142)))) (q (q (q (w 0x2a4c2e985ad13ea 0x1d1c29887cf0292 0x1d8c3ca8aaf145a 0xd443eb856d0776) (w 0x8dc02e81cb0fa6 0x1f3e27c89ac8f2b 0x10ac3e785311191 0x32ac127898d0182)) (q (w 0x1d8c14182370f2a 0x72c3e983510776 0x26123cac63700ba 0x7dc1338173040e) (w 0x13e43b181db0e3a 0xd443eb856d0776 0x5bc02e81cb0fa6 0x764000405d8f2a))) (q (q (w 0x1f4c3ca805d0f9f 0x13e44c2405d8396 0xf643a388890776 0xd443eb856d0ec6) (w 0xeee11b828286a3 0x1740e584f50fa5 0x92c480405d86a2 0x10046208bfc8397)) (q (w 0x158c2b38c4b1172 0x1dac24d84cf1402 0x1d6a1a8c7750ee2 0x76c39e89bf195a) (w 0x10043b284f303b2 0x158c2b3874d15be 0x15cc3b8856d0eea 0x1bb21ecc76f122a)))))) (q (q (q (q (q (w 0x1d941ee8185142e 0x31a446a47478802 0xac415e86c900ba 0x25b451988b71172) (w 0x1dac20087470ec2 0x1dd426d876f122a 0x1d1e2b987710ada 0x5fc3b1c0c71165)) (q (w 0x1cf44df87958eb6 0x1bb45fe81d913ba 0x232626e876f030a 0x86c3a2817112b5) (w 0x159446482870506 0x15b43ba84dd0e8e 0xf6448a85730ee2 0x1a0452f807087b3))) (q (q (w 0x257c2938071923a 0x2b7c5fe81d915da 0x1d3462588b90802 0xd4450085630ace) (w 0x1dac1ec849b099e 0x1dc42b68775030a 0x26aa1a8c9150ae6 0x14dc03043d98546)) (q (w 0x1d160638a5a80c3 0x32f23a3c30105c5 0x1d36143828502da 0x232629884530905) (w 0xb5e45c843905ad 0x1d224adc239087d 0x26ae15988ff91fe 0x211a4d6c9bd15b5)))) (q (q (q (w 0x105c08149bd8a32 0x100408149f5887e 0x1eac2c48102942f 0x23c418c4a2d9002) (w 0x22e445b82d10dc2 0x1f8c50787d30206 0xf7450b8a2d0e0a 0x1eac21f844113ea)) (q (w 0x283c1e248f19002 0x27d61ee84010fc6 0xc4c2d58903087e 0x23c43e088d5021a) (w 0x23c61cd80950206 0xa1c10d816d1835 0x105c52a8565050a 0x22e2478c10311e2))) (q (q (w 0x40c40087ab112e 0x23c647886e1087e 0x283e21f8a2d0881 0x1fc450788f10fa5) (w 0x2914254851491e3 0x152c4fa85170ac2 0x8b418c846b05b2 0x240c41788a10f82)) (q (w 0x16b415882b303c2 0xcd446a87370b56 0x2b4c1cd823d15f2 0x1f4c3b88cab101a) (w 0x1eac29985350a62 0x69c68045618dc2 0xc0425d82530ace 0x204c22284a70946))))) (q (q (q (q (w 0x3040a487550322 0x9a411682e902e6 0x169442e88a104ce 0x7ac2d585ad0f16) (w 0x1cdc08681e103ca 0x1d56398823d0126 0x253418582f109c1 0xf4421d85670f82)) (q (w 0xcd446a84010566 0x1cbc569839b0fc6 0x1dc440c853b0fa6 0x40c2b688190eaa) (w 0x14ec3e949f58e0a 0x1d543b889f5012a 0x20642b686e10e0a 0x45408b81030ac2))) (q (q (w 0x12b46428d1a8eab 0x304270823d13be 0xf544a6830b0ee2 0xf4421d85670a72) (w 0xcd42d684011142 0x1cbc569810d0fc6 0x203429b87d3012a 0x1c142b088190eaa)) (q (w 0x40c08b86e1022a 0x9a22b0c7f111e2 0x10042b283d50a1a 0xf4457a83d48a1b) (w 0x23c60a4842a8eab 0xef219bc02f066d 0x15d42b0494d9796 0x2a3c25349f580be)))) (q (q (q (w 0x285e4d78772941f 0x1be637c8a7f0ddd 0x1e2a516caf90ee5 0x1b5a52ac7e301ae) (w 0x7dc3a686bf0222 0x1fac134826b03c2 0x14cc3e485350ece 0x14d43b3856d14a6)) (q (w 0xf12549c5330f92 0xdd4549894f0c72 0x159c4fd87f50fe2 0x97c17e82a30616) (w 0xb643f580c10092 0x1263ec85310fda 0x1aec4f4886b0949 0x27ec3fa8be306ea))) (q (q (w 0xa8c184830b0ace 0x14c416c87eb05fa 0x9aa17ec0490fde 0x12602482fd0096) (w 0x278a17ec50b04d1 0x22342798be30bea 0x1fbc0b981a9035a 0x524354856a8c73)) (q (w 0x2a1c0518be30e96 0x18e413583cd0aca 0xb643cd81e10a16 0x14cc3e485350ece) (w 0x12602485310fda 0x1d2c051823711e1 0x99c060818711f6 0x14c43f6804904d2))))))) (q (q (q (q (q (q (w 0x14cc3e485350ece 0x151c1ca8cd88093 0x12fc2b185171082 0x1a544f484a50bea) (w 0x251c41482eb0d76 0x6a40d684f30fe2 0x1c8c3cc81a102e6 0x1f2429a87670fd2)) (q (w 0x1fbc29887ed0a66 0x251c0638a30897f 0xa0c08881db0df6 0x8dc11e82850dae) (w 0x22042fa46398ece 0x1fc44148bd10a8e 0x1d2a354c5310fda 0x1aa457888818592))) (q (q (w 0x1f2431c87670362 0x1a5433d85350a66 0x1fbc29887ed05d6 0x1aa401288808d53) (w 0xb6425f87670266 0x1fbc29887ed0f02 0x30f44a346a98a6a 0x124354888197c6)) (q (w 0x1aa6051822e8093 0x17ac00081c90282 0xb3e0f5856b059e 0x23c65f189a1128d) (w 0x14dc3e482cf0fdd 0x4e4558878111e2 0x1243f985390ece 0xa0c3058286859f)))) (q (q (q (w 0x4cc09c82790df6 0x12ec5c9460b8a72 0x7243a5817f094a 0x17ac4f48b630282) (w 0x1fd431c856b0d76 0x2ac43c082cf0c16 0x1fbc3f982d90272 0x14e43b385370f92)) (q (w 0x1ae2167c04911e2 0x13c42428547046e 0x1a544f484a506ea 0x5cc3f782eb0d76) (w 0x96c453872a86eb 0x6cc3c081eb0c16 0x22343fa851906ea 0x12c0d681ab0a5a))) (q (q (w 0x1d9c47882cf02e6 0x1fcc16c81390a72 0x158c2fa404b8092 0x128425d84f30a5a) (w 0x111409c872b10ba 0x1fcc02588f10fda 0x12e02487ef05b2 0x20d5c05f1561)) (q (w 0x12840bf85f503a6 0x1cac42e87ef141e 0x17fc1bd89a68367 0x18e40f5825b8d6e) (w 0x14dc29c87c90ece 0x26640d984450fda 0x6ac3c082d90e56 0x6c429685630fea))))) (q (q (q (q (w 0x12c0d488f10fe6 0x12609c87ef0092 0x1fd44cc85190a01 0x7844788b930e56) (w 0x12e27c813904ce 0x23c40d5cc970d75 0x6c40d4804b0f02 0x16f20d9c7ef09f2)) (q (w 0x1fcc29885351102 0x26543f641b38366 0x1fd2167c5390a6a 0x1f242b1863904b6) (w 0x1e0429b81eb0a5a 0x13e42228ab10fda 0x266416787670272 0x76c3f8425b8e56))) (q (q (w 0x1fb4434849f17a2 0x22fc12d87f30a62 0x6a40d886bb0cfe 0x1d2c0d982cf0ece) (w 0x6ce0e888810fde 0x72425d8bdf0e95 0x14643fa888d0ac6 0x266442e85010a2e)) (q (w 0x111429b87ec84b7 0x504051825b0f92 0x1d9c5b18c8503d6 0x17ac141805f046e) (w 0x6cc478872b0ad6 0x1d2a12dc4f90fde 0x21643dc42cf840e 0x127e2fa8bd086f7)))) (q (q (q (w 0x14643f889a10fe9 0x78425d850117a2 0x266433f82670096 0x1e04478872b0d76) (w 0x1fb422284f904b6 0x14e4558404b8fde 0x1e0427c81390096 0x644c9404b84b6)) (q (w 0x7840f6826901be 0x12744d3894f07ce 0x1f6419d82db05c2 0x14643f487230f32) (w 0x9a206fc9990fea 0x37c5cb820314a6 0x14e43e4876706ea 0x146439587ef0a6e))) (q (q (w 0x37e27c8b930fea 0x13cc22285f50945 0x1cac42e80df0fda 0x62c0d681871726) (w 0x1e04478804b02e6 0x1fbc09c84f904b6 0x24c2025c1b30092 0x4b40a282e906fa)) (q (w 0x229c2f586ab1592 0x15ac180884b1182 0x12fc43686390e56 0x5cc16781870f02) (w 0x1fa439187990342 0x1f2429a87671102 0x1fcc29887ed0a66 0xdec49840df8096)))))) (q (q (q (q (q (w 0x52435d884b1742 0x37c01281458e96 0x22040d980490266 0x14cc3e485350ece) (w 0x1fcc29888290fda 0x18e435240df8096 0x22340c385170f02 0x37c3fa8145004a)) (q (w 0x6cc02481331052 0x1f2429a87671102 0x1fcc29887ed0a66 0x165411440498096) (w 0x1e0206fc26703c2 0x15ac2f580df0592 0x6b4012874b0292 0x1d9c02487f109e6))) (q (q (w 0x14c429a88810fda 0x1fbc099804b0fe6 0x7ac3dd40498366 0x37e16184828097) (w 0x1d220a2c8a910bd 0x101404b418b8ade 0x5b456b41a1850e 0xa140d0858b1322)) (q (w 0x12ac13341b3850e 0x141c28886250ac6 0x5fc2ea425b8a62 0x312a161c78d102a) (w 0xb264dd8c4d0352 0x15aa167c90b0fa9 0x28c16742e9998e 0xc061888ba2859f)))) (q (q (q (w 0xcb440c8b570875 0x1ebc4028a1d05da 0x17c2176c7c30802 0xdd620087af100a) (w 0xdd43e189e7126d 0xd4c17689d886eb 0x28e41ba8adb06ca 0x76c0ee85cc85db)) (q (w 0xdd606088b286a7 0x203a1bdc0930219 0x1cc504437d859e 0x127647c8a4287cf) (w 0x99c06081731165 0x13c605188d2897f 0x2802283c1d305f1 0x24e43f64511899e))) (q (q (w 0xebc60683808a5b 0x2b522cac71b11a2 0x5f43f845bd8826 0x17562ba808882fb) (w 0x2305c5750d5d 0x17560008d070baa 0x140c31cc5750f01 0x1a964b687908a07)) (q (w 0x1aae0b4898d12e1 0x2a8424184ab1191 0x124651e81550922 0x1472357c47b09e9) (w 0x99c13589dd01ee 0x159c185862e8e47 0x85c134831d04be 0x6445dc81cd185e))))) (q (q (q (q (w 0xa54190425f950e 0x51435e474b8526 0x1b044a886f6828b 0x1eee2b98c1a8f23) (w 0xcd420088430859 0x234463a8a2f092a 0x1f4c1b980950b5a 0x251c3d588b70dc2)) (q (w 0x2216c8010206 0x16ac0e4885d17be 0x6b414183730466 0x14ec2b38a710976) (w 0xac438542338f16 0x100424a8a33019a 0x111411983dd0826 0xe6c21683990926))) (q (q (w 0x206438288b70dc2 0x20043c587ab0fa6 0x14e40c285690ae6 0x251c081853b0a6a) (w 0x1cea119c05f08d2 0x24f43c843738ada 0x56c53c886e885b 0x1b541e386e282b7)) (q (w 0x196c46a86cb0d82 0x1be413c87e6878f 0x229c481825d078a 0xf7437cc84d0b56) (w 0xe4c2e5843b1932 0xa0411a81e1078e 0x289c3168117022a 0x125c08384f505e2)))) (q (q (q (w 0xac464e802b0582 0x2f8c18e82d9063e 0x454178841c8057 0x10ec15182a516ea) (w 0xac5be891f0882 0xae5f1831f063a 0x9c5be8bdb123d 0x107664c86f8878f)) (q (w 0x10742c9c5930f19 0xa0411a81e10cb6 0xf745e4849709ea 0x1f9c633881c8df3) (w 0x234412e85510dca 0x10742d585ad114e 0x196c2c98c99109a 0xa04269800884bb))) (q (q (w 0x9740f08235048a 0x8c37c843b0726 0xc642d8891d05b2 0x45c0ad8c9d078e) (w 0x2072011cbe3022a 0x10b4654425d8ada 0x34dc47743c7821a 0x15b418c8811102e)) (q (w 0x209c64e8a4d05a6 0x16341e385ab10ba 0x45401186010876 0x97464e8001022e) (w 0x2ea41b9402397c6 0x10fc11c81db083b 0x56c01580230882 0x190c02f8be30d4a)))))))) (q (q (q (q (q (q (q (w 0x8cc29d85350a72 0xae5f1805e8047 0x8e11989350045 0x3fc342837507a9) (w 0x2d142b28863009e 0x15fc28185d5081a 0x429d86431342 0x1302027c05f0a6a)) (q (w 0x3fe44f89191752 0x17a0adc5351a61 0x1d8c37d43758aea 0x13c00083750f02) (w 0x8c02f815b0a06 0x14e424b404f8466 0x2472216c31f05a6 0x242168477062e))) (q (q (w 0x327427a84f309ba 0xed2216c247048a 0xeac316806106f2 0x22dc21682810882) (w 0xde445c442d993a 0x327422083ab087e 0x1546661856489a7 0x22dc45c843b0a76)) (q (w 0x1a143aa4593993a 0xb4448e8565000e 0xde621c8379074e 0x1f1c36a839b12f9) (w 0x190e65687d08c03 0xf0a32dc8651099 0xcec32d80d70c7e 0x172c45e46f98c86)))) (q (q (q (w 0x437c86cb0efa 0x1143008cb30b97 0x29fc3f040458002 0x180632d866b0c7e) (w 0x180465487330ef9 0x49c022831d05b2 0x11600080ab046a 0x114006805517f1)) (q (w 0xaf427a84bb14e6 0xb4c57682bf0582 0x2b6c1ee8a330562 0x164c15183790876) (w 0x327445b842d09a6 0x56c02781850d4a 0x8e11980230a6a 0x24f42d788bf19ed))) (q (q (w 0x8cc0ad81150dea 0x116011877b0002 0x227c48c8ba9191d 0x1160118233008a) (w 0x1f14027c56d00bd 0x222022c023008a 0x8c02287b9096a 0x91c0d740238002)) (q (w 0x1160ec8c1d048a 0x8e11981fb0045 0x17a044c94700bd 0x106a055c9f50ae6) (w 0x12c407b836f079a 0x199434d8bd7099e 0x11c12289010d72 0x3174133826912e2))))) (q (q (q (q (w 0x268449a88f70d02 0x8c25a802b0a72 0x9a20d7c05f0156 0x31720fdc001097e) (w 0x2d9c49a81fb193a 0x2ac48080ab0046 0x11602280aa83f7 0x323c09f84cf0859)) (q (w 0x6bc05589a11726 0x7ec0228247048a 0xdcc1408b9a808b 0x11402f8247048a) (w 0x8e055802303f6 0x3fc647813f09a5 0x227c48c841d1752 0x14d4055805f0046))) (q (q (w 0x28e41b48b1e8047 0x75c59e4045963a 0x7ee09c8ab0835f 0x17c2119c4091639) (w 0x7ec27042478802 0xcd451c42c18c5e 0x10262b888cc86f3 0x25ca20ec5711505)) (q (w 0x3274526430d861a 0x12fe64e89fa885b 0x13da118c2a30461 0x4fc4c544f782e2) (w 0x36609c80d8827f 0xfc22c9c0051239 0x15c446c43f18ade 0x17c604a872e8ae3)))) (q (q (q (w 0x281a19fc28f067d 0x644433460188ca 0x196e2b988c08c5f 0x26f2118c2ab0461) (w 0x124c66d42ab8ada 0x1bd609c8a9e8d37 0x1be6126824b0011 0x1452385c173127d)) (q (w 0xacc27842fd85fa 0x1cce02981528e5f 0x1d564dc82990a29 0x9a42b2825b00e9) (w 0x182e1cb860a80eb 0x1e4660281110e99 0x12923dcc95911f5 0x1142b247e995fa))) (q (q (w 0xde41114045881a 0x1e1c22284010566 0x1e343c487810efa 0x100417642238622) (w 0x150c3f642ed8fe6 0xcd41b2843b0f92 0x8cc1888a39163e 0xde6011805f0a72)) (q (w 0xbb6011831105d9 0x240400085030ec5 0x100437d8ca5048a 0x268449a82ed06f2) (w 0x8cc1118311008a 0xbb6011805f0a72 0x45c43282650dbd 0xd941bf84410c66)))))) (q (q (q (q (q (w 0x27641598a39066a 0x1f4440587030802 0x14e411182ed0fde 0x8c18880450466) (w 0x28e44f589d8808b 0x8c18882330802 0x100446288cf048e 0x24d465242238466)) (q (w 0x1752123c4dd0467 0x9144ee8901137e 0x26840578935194a 0xc4429a8681163a) (w 0xbb629c802b0046 0xda4293853b163d 0x133c4ff84db048e 0x8c18885670aca))) (q (q (w 0xac02f89470aea 0x251c2ba82ec848f 0xaa123c24700be 0x14d44d0414d829a) (w 0x14ec5f7804485db 0x1f6425d85630a2e 0x23b461a8bdf0c3e 0x17442eb844510ba)) (q (w 0x1fbc29a81bb0fe6 0x3fc128815b0a06 0x8c01585390fda 0x15d43f5814d0002) (w 0x2ba022c08900be 0x8c434084b1079a 0xfbc1348535099e 0xc44022878103e6)))) (q (q (q (w 0x14e401582470046 0x17c2ba87eb029a 0xbb411940458112 0x22402f85750056) (w 0x76c1b9402b808a 0x40c1428287048a 0x2262b68248808b 0x222057c1170a76)) (q (w 0xe4c2f64089822e 0x16340448441112e 0x15b440487b30fae 0x14ec29c80230622) (w 0x226015805f0802 0xc4429c80af087d 0x224015805f0046 0x20d429d8b02815f))) (q (q (w 0xc4429489490a4e 0x3fe2b385650046 0x39407f8535023d 0x22401580af0a1a) (w 0x39619685608113 0x56a07fc573170d 0x2bc04484cf1576 0xac05780ab0446)) (q (w 0x17c43eb40898a6a 0x1f9a055c6e50e12 0x14d412e40af8ada 0x2bc29d804f0156) (w 0x45408b808900be 0x14e4203404f8056 0x1f54371839b012a 0x234401183110a6a))))) (q (q (q (q (w 0x1c1a055cab70b5a 0x14d43f2414d8a6a 0x45c044814d0156 0xd1a055c02b022a) (w 0x133c42b85670a6a 0x8c18880e51436 0x13c24d802b0866 0x2ae29d80aa829b)) (q (w 0x347450f85f10d89 0x172c2ef415b8e3a 0xf1c2d788bf1256 0x190c3e341f38002) (w 0xe4c0468619013a 0xf744ee843b046a 0x22fc0de814103e6 0xf1c2d685af11a2))) (q (q (w 0x914480800107de 0x14e449a853b02b6 0x22401183111342 0x13c0158115022e) (w 0x15840a680ab09f2 0x17c01584330ae6 0x2762b6878e809f 0x2462055c56d0209)) (q (w 0x227c0224105809e 0x10a2022c05f009e 0x220c2e889030e2e 0x31340668c8b029b) (w 0x56e62d81b5171a 0x56c0f9c8f71635 0x1145d48d1d143e 0x2d444f80890056)))) (q (q (q (w 0x116011804f020a 0x347405a814d0045 0x224015804514d6 0x536082804f113e) (w 0x31340adc37300bd 0x29ac62d80b5036a 0x227c082802b008a 0x35c0a64223809e)) (q (w 0x34745c682231916 0x224015804514d6 0x226082804f113e 0x29ac04481f302b5) (w 0xac44f8105008a 0x14bc1434045809e 0x1c12027c8bb081e 0x15cc3c540898ae6))) (q (q (w 0x114072805e820b 0x8e011802b0866 0xbe2015c0c70b1d 0x25ec1e1404593ba) (w 0x1b54049876480bf 0x8f404985fe829b 0x23920adc7670dae 0x23b421242238222)) (q (w 0x326451b884c8463 0x6260c480248467 0x15a11ac84d1145 0x1fe2122c007001a) (w 0x1b843b882478126 0x1d9c12386d68493 0xbb60498180848f 0x141a052c0a500f1))))))) (q (q (q (q (q (q (w 0xacc1bf436583ae 0xde64a981ce86d3 0xfbe1eb8b7307b5 0x141e41085b90cc5) (w 0x902297c20f157d 0x2ca120c39f047e 0x5244ce40b385e6 0xdac1f445438282)) (q (w 0x163e011805c87d3 0x1722e5cccd086d 0x1dca2eac33b0a6e 0x14cc61545df8046) (w 0x103c0d881390bdb 0xf9c13345f194e2 0x35c37743e784d6 0x186664c877f0192))) (q (q (w 0x257a30fc8fd0785 0x78439b464389ba 0x23b460387608cc7 0x1b163fc87490146) (w 0x92619680e50491 0x1c5e4cc89c1169d 0x9aa20fc41f0ec9 0x2104380471d94be)) (q (w 0x28c49f47018e0a 0xcf45718a668efb 0x5dc0dd47c78676 0x16ec2bc85b5029e) (w 0x82c04085990b36 0x2dc018822d06b6 0x22fc15982b500ca 0x1cdc56985a11142)))) (q (q (q (w 0x29d42d685af11aa 0x24c37386fd0de2 0x8c376823d0736 0xae42dc85988b6b) (w 0x2dc1ad820b0102 0x2b4c2d680650b42 0x1cda2ddc39b021a 0x202637687d7847a)) (q (w 0x16742b684fd0a45 0x11ac040854d0a96 0x2dc116835b0416 0x19441785a11142) (w 0x20240868ad30b5a 0x1bb411e839b0126 0x742dd420b8046 0x7611e80930e6e))) (q (q (w 0x16d401186ed0416 0x27f2105c39b11aa 0x16a4236435b93e2 0x8f401186ec8a47) (w 0x1a3448283ce8a9b 0x153436043cf8676 0x9ac0fb874c8a9b 0xe2c594459d84d2)) (q (w 0x57c237438b93fa 0x11143c3415f82ca 0x2ed43b745a98f12 0x16ee32687668b6b) (w 0x1a4659a8691055d 0x1ac2404c4510971 0x210e0a488298126 0x110242cc8cf0089))))) (q (q (q (q (w 0x2052431c49705aa 0x21e407881d010e 0x1f643f98bd90f91 0x1402880f88f93) (w 0x219e19986fa81f3 0x269a031c03900c5 0x333c376486d866a 0x1bf437782770046)) (q (w 0x82432942778dce 0x151c635848b0dd6 0x82626485190ae6 0x83c13b825104fd) (w 0x29bc30485fb0412 0xaac4b084c9098e 0x1b9c37e871b10a2 0x14641f885730de2))) (q (q (w 0xce429b86f68413 0x161c32a84471072 0xaac10784c90dd6 0x1bc437386fd10a2) (w 0x59428c83f10ae6 0x21042b985490a8a 0x139c38088530a32 0x1b0213bc5190ae6)) (q (w 0x1a54104839f153a 0x15cc13b839305d6 0x219c470820990ce 0xe4c584820884ef) (w 0x219c13b854d0d6e 0x9de48283c28413 0x298439f84490b01 0x21cc56482270212)))) (q (q (q (w 0x1aec4f4859110ca 0x17640df81470286 0x258c34e427f8ad6 0xf0e19d89f2873f) (w 0x27f41d384db15d5 0x30740e5812287e3 0x61c1f389128893 0x13261dc82870222)) (q (w 0x132422481711201 0x2f8c53244c989ea 0x13241278cfb04d2 0x13d448081710046) (w 0x26a436b44c98a9e 0x2e54497454d8ece 0xc6425484828b03 0xabc24782bf12be))) (q (q (w 0xafc2a9455d8aba 0x64463e88aa8b0f 0x604444837c8b23 0x17ee049893e86fb) (w 0x22dc13586e302e6 0x15dc2b787f3103a 0x1dcc3d7880506fa 0x1d5c62a837d8046)) (q (w 0x1c006805500e6 0x45c3eb86e28adf 0x1dcc5d187f30aef 0x1dca329c1e10046) (w 0x26122bbc0230aee 0xd4c1dd46f18846 0x28fc40743bb83ea 0x15d41dd86b5059e)))))) (q (q (q (q (q (w 0x206432985770fe6 0x78401187730ade 0x1d5c003800d00aa 0xd8439b86e2859f) (w 0xd4c48c8289046e 0x8c3b9837d1032 0x8c3eb877286a7 0xd8448c8c5686fb)) (q (w 0xd4c1be86e30172 0x7843ab8055059e 0x1bc039800d000e 0x1dca037c06903ea) (w 0x1f5a167c0230e6e 0xd4e011877303c2 0x9aa1bec3970811 0x15d42b585d90c56))) (q (q (w 0xd4c3718d0f0fe6 0x8c03782030eae 0x3042ba8a5a86a7 0x277c37143bb86a6) (w 0x1dcc1dd87f31a1e 0x8c037820303c2 0x1dca037c3530182 0x15aa1a9c02313be)) (q (w 0x1bc21ddc8650ae6 0xf743f988690aea 0x26fc1428665022e 0x99c4d088f502e6) (w 0x1bc01187730eae 0x208c32285af117e 0x20742b6856a8adf 0x21941dd88190ade)))) (q (q (q (w 0xeee037882d0216 0x1b8c01182ed0ee5 0x20642b983bb8776 0x2bb448e83468adf) (w 0x133c0c28a5f1172 0x26844df8c490cca 0x15d43f9825d04d2 0x2014037856f0776)) (q (w 0x1c340dd406f8f5e 0x24c2d7842b117e 0x8f44eb80d7059e 0x22dc26986e3022a) (w 0x1ebc40288030f5a 0x1f943c680230ee6 0xb3e2ba87f304ba 0x9cc0df814304a5))) (q (q (w 0x22fc1f5827104ea 0x16bc1a1823310ba 0x3340bf887f0b56 0x8c3b987350e0e) (w 0x1f0c2b687e509ce 0x1fcc12e8185059e 0x15fa119c78d0aea 0x1d5c11988150152)) (q (w 0xaa054c06f04ba 0xae01187730126 0x2a605485731031 0x285a119c2e90fc9) (w 0x8cc3c64253803a 0x10fa054c06f0152 0x45c119c8970b1a 0x9d640287af04e3))))) (q (q (q (q (w 0x26435f89431545 0x1eb41ff8c010faa 0x9742b585eb1006 0x20143d7878d0756) (w 0x1b8c0118773047a 0xc043f98275087e 0xb3e3ab806f0152 0xac0dd870d06a5)) (q (w 0x8c3b988030f5a 0x24f42d788bf018e 0x1b8c16781150e0e 0x1d5c18087f304ea) (w 0xae054806f0f1a 0x1a0413ac47d1441 0x16bc45f84d7104e 0x1dcc3ab8093021a))) (q (q (w 0x1f0c037878d0046 0xb0a167c0a90056 0x203c3408149104e 0x1bc01187730eae) (w 0xb0e054802b0f86 0x1eb439a817f04fd 0xd84144427f9006 0x205413a88268603)) (q (w 0x8c3b9875704fe 0x119c054806f0f1a 0x1be01587c30586 0x40422984ed0b0d) (w 0xd8433285670506 0x20644bf89a10b9a 0x192c211833307ba 0x22dc3f98749130a)))) (q (q (q (w 0xb0c233806f103a 0x1f0c01187af100a 0xb3c37180a90056 0x1fcc45b825c8057) (w 0xb3c371802b0aea 0x1102015c7af100a 0x14c4aa406f92b6 0x9d629b87d48153)) (q (w 0x2f0455887230809 0x132213fc0230322 0x29dc37142c383b2 0x53c2e485c0859f) (w 0x22a449e4343868a 0x9743a2434590be 0xc7a1a9c78d0e0e 0xd4a1ddc1cd0d5e))) (q (q (w 0x9741d643eb822a 0x196c12943ad8a9e 0x110460083930faa 0x1b8c62a83110dd2) (w 0x76411b83611032 0xa1c142870703a2 0x1dcc1f583ad04f2 0xac3d788050046)) (q (w 0x1792129c54f04a2 0x15921d6c02b03b2 0x94c3c643ff8a52 0x94e01581730322) (w 0x1b8a065c1110195 0x11ec18f4425884a 0x14dc544447b839a 0x32441d87e48993))))))))) (q (q (q (q (q (q (q (q (w 0x6b418081110e0e 0x13cc40284c90392 0x144306810b0182 0x8c27a847b00a6) (w 0x28b43ea84250056 0x1dcc5d183331032 0x1d2447683ad0046 0x14c19043018aea)) (q (w 0x285a1d6c2f1058e 0x1f9459482b101ae 0xddc18087f31602 0x9d43c6802318aa) (w 0x1d0c1a944258726 0xc043f987af100a 0x1ebc40282c50546 0xc043f982a90546))) (q (q (w 0xfac2204425884a 0x10fa23dc3010fe6 0x20144db82af06d6 0xee418087f30f5e) (w 0x16ac16c83c88993 0x1044168810b0632 0x2014264803f07ba 0x315418087f30f5e)) (q (w 0x94c5cc85cd0432 0xa144ac881d0056 0x11ec524878d07d6 0x1ebc40c8425100a) (w 0x35c01183010fe6 0xd0c116403f8f1a 0xad40f4848b0702 0xf4c54285eb0a3e)))) (q (q (q (w 0x15ac38c88ff0bfe 0x1f0c04c823d0e92 0xe4c52486910dc6 0xac0da87af100a) (w 0x9d423383010fe6 0xfc22087e50ae6 0x1fcc01183eb0ee6 0x2064212878d0602)) (q (w 0x21e450b403f903a 0x1e20f4c53904ea 0x78419a80ed00f6 0x193456980f1016e) (w 0x285c306801d0b42 0x42c02885ad015a 0xe6c04c823d03d2 0x1ebc40288b70dc6))) (q (q (w 0x1dcc13a837708ce 0xac18087f30a72 0x2a406b83110772 0x315c01f878d0056) (w 0x2d3423e896883d3 0x2a41788c0b0c1a 0xfc0f487e518aa 0x206418087f30056)) (q (w 0x7a6556860c807f 0x6445e0847d12d2 0xbd40f442538056 0xfc0c880a904a6) (w 0xfe40c8c550056 0xfc01587af14f9 0x7a642784f48153 0x2a401f8c4b06a5))))) (q (q (q (q (w 0xc0422087f28153 0xfc0ec80a884a7 0x1ebc03740a98056 0x76418087f3007e) (w 0x2a408a803f0056 0x28b201fc3010fe6 0x8dc65b85e911da 0x1dcc13a81410506)) (q (w 0x170c0a740a98046 0x7c401080310bba 0x28bc1cd80650706 0x173412886e3040a) (w 0x119c0da819d06c2 0x23445fa81c9007e 0x1dcc051822b196e 0x2a451685ad1142))) (q (q (w 0xac14182750046 0xa1c08b89588043 0x1fcc01182830042 0x124440c40218602) (w 0x6041c185730562 0x1fcc64186e30736 0x23443b980a30602 0x8c0158a2d0b5a)) (q (w 0x8dc010403f84ea 0x602010c03f0506 0x76440c803f8ae6 0x1dcc13a80a30056) (w 0x1b8a010c0210046 0x28b404987d50752 0x87c18087f30302 0x1592054c56b10ca)))) (q (q (q (w 0x60412e803306da 0x10fc08b86e30126 0x843d788050472 0xac0ec83010fe6) (w 0x10ec45c84e28067 0x13cc49781ad0066 0x1ebc40281d909ea 0x8418087f30056)) (q (w 0x45c1674033843e 0x20743f2818b11da 0x1d0c45c858d0e0e 0x1ebc40284410876) (w 0xcc40c83010fe6 0x22e412e80a88317 0xc043f987af100a 0x24c01f40a98316))) (q (q (w 0xcc40c81170dc6 0xc043f980a9087e 0x2f9c2c089868067 0xa9415181d91482) (w 0xbac33d8086807f 0x8410f803f1032 0x20143d780330056 0x1c1c53b87e4807f)) (q (w 0x2fdc37184170802 0x1ebc18087f30546 0xe9c5154087900a 0xa8c5fb821f0876) (w 0x1ebc18087f30066 0x219401f8087100a 0x1f5201fc0330ad6 0xb6c18c82bd066e)))))) (q (q (q (q (q (w 0xf143e182d905c2 0x16ac30f89031496 0x1cd40498a770192 0x7644a540879006) (w 0xac22085731032 0x101a054c3010fe6 0xe9c16887d51466 0x16b421d88d10726)) (q (w 0xee40438a7707ba 0x45438388150042 0xa8c5fb86e30126 0x20143d783010fe6) (w 0x10ec1d3853c810f 0x2a404387e50802 0x1fcc12e821f0042 0xce019803f0602))) (q (q (w 0x1fcc015859107d5 0xfe01086810602 0xb4c21d831f068d 0x26ec4478aff0386) (w 0x21543c640879896 0x45413f86e30e0e 0xac129803f022e 0x8434083010fe6)) (q (w 0xe4c43284e70066 0x203c2b9865b0ad6 0xbb437140218042 0xa1c18087f3022e) (w 0xaa01fc02b03b2 0x97401f402b8d5a 0xcc01088190056 0x8f454d86e28043)))) (q (q (q (w 0x8418087f3046e 0xae276892e8043 0x14aa010c0210bbd 0xce21d860106de) (w 0x1b4436d86cf0715 0x146c4258522807f 0x15cc24388410d76 0xbfc1c983770db2)) (q (w 0x8436d86cf13fa 0x83c0d1879e8153 0x27a42a285590946 0x1aec1ab86950d4e) (w 0x1adc155883905d6 0x1b9425d85190ada 0x1b343618a15097e 0x1b7422282ff0db6))) (q (q (w 0x62c05486e08317 0x1b742998021088a 0x1b3c4fe83a70726 0x2a629b86df0db6) (w 0x2a20c5c5310041 0x214201fc32d007e 0xfc37040a984f2 0x83e28c8944807f)) (q (w 0x1b6c36783f1007d 0x97644486c684a7 0xa0c01186c903b2 0x1b741c98719046e) (w 0x1b942b6803f0a6e 0x14cc010403f84a6 0xfc167c51904eb 0x1b2201fc2530dca))))) (q (q (q (q (w 0x15b436380231112 0x8dc48086dd0dca 0xb4e3dc89be84a7 0x1b1c0a4822903c2) (w 0x94c2a384851346 0x15ac17585eb0d2a 0x1b742b680230d92 0x211a129c6e5059e)) (q (w 0x316428c84bb1612 0xfc29984510042 0x10ea16dc6e50ada 0x5cc43442e1807e) (w 0xf742ab84bb0966 0xbac2ec86a705c2 0x1b942b684510ad6 0xb6c363853b0d92))) (q (q (w 0x1b7412986e5059e 0x9e466286c084a7 0x10ec01f83dd0ab6 0x15b401f82eb0d4e) (w 0xb3c12986cb0dca 0x292a129c5370dca 0x12ec25086710c7a 0x105c36083dd15da)) (q (w 0xb7401086dd088a 0x14cc45c86b30dbe 0x10ec20086d50da2 0x94c36786db007e) (w 0x11bc122854285b7 0x18ec29f81731096 0xf043ac866f0cea 0x84222833506aa)))) (q (q (q (w 0x245c31f424585ba 0x9141c8808d1496 0x1b4435986df05b6 0x1b5445c83dd0dba) (w 0x105c36085330802 0x1b3c36d803f0876 0x9161bb8be904a6 0x5cc36380c91165)) (q (w 0x16c426784b3010e 0x1b543608245057a 0x10ec45c8401082e 0xfc36786db04a6) (w 0x94c0a885330d02 0x113a043c537007e 0x237c28041519612 0x544372868b0a2e))) (q (q (w 0x1a9c4258961181e 0xbac35d871b0d2a 0x15cc01f86df088a 0x14cc01080230d92) (w 0x1b8429b86dd090e 0x26b436a4151810e 0x6cc08a86c101c2 0x8c2b986cf0db6)) (q (w 0x54404386e10a66 0x6cc2c8825c8367 0x14dc22886dd02a2 0x1b842b980230d92) (w 0x15cc3a24151810e 0x1b2c22081150d82 0x21c370803f02a2 0x2bfc50883b4807f))))))) (q (q (q (q (q (q (w 0x12ec1394087899e 0x10a431d89e90ac6 0x9162b986e08367 0x6bc127425383b2) (w 0x14f44cd85650436 0x94c14185730dc2 0x1b6c2ba86d7007e 0xef2129c0230d9e)) (q (w 0x6be37a824f035e 0x7643708151176d 0xf9c52381ce84bb 0xccc36b8a2504fe) (w 0x2fec133856501ee 0x1014370889d0322 0x7640e881d503e6 0x1b6c12f86c4839f))) (q (q (w 0x1b4c01182530d9e 0x29440e081c304ba 0x3f410b82690182 0x7540f981d9039e) (w 0x10cc08c41cf83a2 0xfc4cd853c84bb 0x159407b825d0dae 0xa1c36d898d0436)) (q (w 0x31b401186f5129a 0x9760e782830d9e 0x1b742228a8f0945 0x12ec0b9825d035e) (w 0x31b42c589910dbe 0x8412981cf0506 0x30ea0e7c0230d9e 0xa0c01180750436)))) (q (q (q (w 0x17ba129cb8f04c6 0x9762d6882f128e 0xb6e27082a312b9 0xb5c158839b0705) (w 0x8dc12e82db0ace 0x149428b8b8f18ee 0x17463682531772 0x234414188f7150e)) (q (w 0x30414381090b5a 0x1b8212ec0231956 0x304129825d08fe 0x94e29980231956) (w 0x248a12ec0230c35 0x97424888d50566 0x784493873717d6 0xa0c11b853300ba))) (q (q (w 0x21dc01387b50046 0x9a42cb81e1110a 0x63c11b81c704a6 0x8c14188f7171e) (w 0x149c03a40278a66 0x1aac0b4826303e6 0x9c0e641c791ee 0xa0c5438b8f038e)) (q (w 0x153c54388f9004f 0x20bc2a541c78506 0x26bc21585ad08d6 0x1d43d185170212) (w 0x2fb411b82630a62 0x26400a800b0022 0xa0c2a788f90d9e 0x8c0e3875f00ba))))) (q (q (q (q (w 0x297417c42538182 0x9a212ec2671732 0x1b3c12e82530cc6 0x8dc47b854f11f2) (w 0x71c011875f0506 0x3040f0864c84a7 0x4cc0c3859704ce 0x94c011875f046e)) (q (w 0x8c02e8283038e 0x149c5dd41c791ee 0x7540e881f314ba 0x2f020e3c1c703b2) (w 0xc6a129c299052a 0x94c0c88379038a 0x291c47141c58d02 0x644133889d0082))) (q (q (w 0x1c7420085f28083 0x12a40e28041024e 0x99c556825304fe 0x2ee444e819101ee) (w 0x10140e385630aca 0x1060ec81d503e6 0x172093c1d90be5 0x22f424a41c58736)) (q (w 0x311c0e280210ff2 0x45c16d81cf1956 0x8c02e81c7024e 0x14a45fd81d9080a) (w 0x10410b82690182 0x97a093c1d503e6 0x49c0e2c8f70e96 0x10452881c30382)))) (q (q (q (w 0x1060ec81d503e6 0x266c51280150d39 0xeba093c56511ee 0x9763cd81cf8aea) (w 0x159407b81270231 0x6bc67d898d0436 0x25342a788f9050e 0xa0c01189910322)) (q (w 0x8c29e81c70082 0x61c0fd4041838e 0x10601181c70082 0x2e72093c5750dad) (w 0x6be01181fb0272 0x6a601181a91515 0x6f429885730cad 0x4243fc85af117e))) (q (q (w 0x30401180011956 0x6bc0d4826b0082 0x3ac0088bf68353 0x1d3420b8401155a) (w 0x23dc08b859d1176 0x3ae2de81af0272 0x3ac0d4895916cd 0x25dc35040eb8046)) (q (w 0x16ec2ba83970a92 0xf7430580488353 0x99c0c681ad0ace 0x3ac02e81a903c2) (w 0x1d9a0c6c023046e 0x159c1ee860b124a 0x9ac13481ad03c2 0x3ac02e818d0182)))))) (q (q (q (q (q (w 0x193a0c6c023046e 0x3042dd842312ee 0xf744a381e104d6 0x15945938075111a) (w 0x6bc02e818d0a2e 0x3ae11b802301d6 0x6360868a910d69 0xa0c0d8850b0ac5)) (q (w 0x3ae0d780eb11f6 0x2ac44c880970505 0x8c34b41a98046 0x52411e86dc835f) (w 0x2c820d8c6b1031a 0x19fc2a284eb0a2e 0x15cc2d685af105e 0x1dc43b6810d090e))) (q (q (w 0x465581b117d6 0x6c6011804100ba 0x16b40b988a11919 0x71e0a4810d0c0e) (w 0xa6629381f700e9 0x14f216dc9470301 0x7446a42e18a16 0xa6454b81f2803b)) (q (w 0x6c407580230a7a 0x25fc02289be8363 0x10dc3b883dd0cca 0x43441186450666) (w 0x6c4075804111ee 0x8c2ba805d17d6 0xbd642289be85db 0x8c39e870b0351)))) (q (q (q (w 0x28840cc872285ff 0x22f415887650632 0x134c4bf81f311aa 0x2fac075804105fe) (w 0x84364875f00ba 0xbb43b381b10a62 0x682176c0230ec2 0x6861428a0b01b2)) (q (w 0xbb60118cab05d9 0x31401e81770259 0xce419f82050c12 0x14c44bf802103e6) (w 0xcb408a820b0ee2 0xc4c1958767064e 0x2b4c2d582b50062 0x3ac655810d11aa))) (q (q (w 0x1da43ae870f0362 0x1cf4364805d17d6 0xc617680410046 0x68201ec0d9035d) (w 0xc602080230062 0x106a096c4ad0e45 0x2acc184821715ee 0x4b609685670ac6)) (q (w 0x5de36a891b0d19 0x5dc2ba89c30039 0x46407886770f92 0x119c011804100ba) (w 0x845f780310362 0x25fc0f9401d8532 0x32ac0d880eb003a 0x215c019401d8046))))) (q (q (q (q (w 0x14c404384cf17ae 0x1b52019c1b1003a 0xe0c1c2833b0736 0xb5c0058158810f) (w 0x18cc04382b11192 0x10042b184ed099a 0x3641418045042e 0xc447b805d026a)) (q (w 0x14c401080231956 0xcc4df801d0362 0x26fc4da804101d6 0x10401185310066) (w 0x6c200ec1b101d6 0x7402082f50a62 0x2ad4043403381d6 0x2e4c25584830562))) (q (q (w 0x25c0ef816702de 0x1ad206cc1730042 0x6a406c8283046e 0x14c40d482630a1a) (w 0x3ac02e81e10066 0x4018801d0362 0xc60118cab0082 0x5cc655893f0001)) (q (w 0x8c018804104ce 0x7465582da8063 0xf200ec0310046 0xa140118a0b0082) (w 0x29642eb401d803a 0x4b42584031837a 0x5040184033899e 0xc606080410002)))) (q (q (q (w 0xa4c52f80df0201 0xfa405e403d8906 0xa4c01e88dd10ea 0x8541e584ed0906) (w 0xcc4df826313ba 0x7740f982990a7a 0x153c24e88f70046 0xa1401881170506)) (q (w 0x7402080eb11ea 0x20ac18e82ca8067 0xbd45588483095a 0xc7c2f9403d8a7a) (w 0x2ee206cc99700aa 0x247c06c89bf05c2 0x17ca01ec03d0a62 0x19c25688750642))) (q (q (w 0x265c02a812f155a 0xf414e82a309c2 0x77c0b7809711ba 0x27443428564807b) (w 0x8c29e80df11ce 0x156005800711ee 0x1d4284855f07a1 0x25c13184ad00aa)) (q (w 0xf452f81df02de 0x127414181170062 0xa1401980230a9e 0x7402080eb11ea) (w 0x142c28e85648063 0xc41338ab10972 0x25c2a7849d0046 0x23d414180410066)))))))) (q (q (q (q (q (w 0xbd2018c01d01d6 0xc44df8bb90a16 0xc6019804101d6 0xce039850b15dd) (w 0xf341848431055d 0xcc4df84b110ae 0xc42b3856306de 0x153c24e88f70046)) (q (w 0x3ac47a8285022e 0x25a018c01d0082 0x23d41418b93111e 0xf600e804101d6) (w 0xf426784ab0351 0x96c229868108ea 0x1dc2018c0410062 0x401183330efa))) (q (q (w 0x1d9a01ec26b02e6 0x4011803d0efa 0x2f201ec26b02e6 0x1420d80b106d6) (w 0x2f5c26d8b470332 0x85c0fa82150ac6 0x77421780450532 0xc41358269007a)) (q (w 0x23d41418285022e 0x104075801d093a 0x153c011805d11ee 0x1bb43ca876e803b) (w 0x140c49f40318002 0x28c0c0803d8002 0x277a018c0230062 0x156063823d1286)))) (q (q (q (w 0x8c3b780d713bd 0x8c32c876e80cf 0x1dbc0f5806680eb 0x8f403a40678046) (w 0x15203ac0230ede 0x215404985ad1142 0x8c3b781150e06 0x15d43f787a50ff6)) (q (w 0xacc465822c80ab 0x264298880b0292 0x2eb43df839300ba 0x8402a84d30882) (w 0x8c3b7823d00ea 0x15d43f787fd0f4e 0x15445b86de80ab 0x1e9c3c4856d1a6e))) (q (q (w 0x204c2ba87ef0ffa 0x45c4ef86de80ab 0x9ac5d681e10182 0x8c3b7801d04ce) (w 0x15d43f787fd0f4e 0x3662b688168163 0x1560b980550162 0x15602a84e70925)) (q (w 0x24aa058c1b50a05 0x10fc1ee8401082e 0x5fc3bc810509a6 0x17c40f940df80aa) (w 0xa1c4c881f702da 0x37c00e8267050a 0x1eca06fc1730046 0x4dc1b940eb8ada))))) (q (q (q (q (w 0x13dc144412d827a 0x24645df837303ba 0x10fc06f81730206 0x59e2b687c4825f) (w 0x51c0f681e502f1 0x50e116822b0286 0x5fc06f812f0139 0x5b40f940df80aa)) (q (w 0x2f8c1428287174e 0x37c05889471232 0x24c0a840df82e6 0x15cc3b8412f9956) (w 0xcc13541478046 0x45c081868b04ce 0x37c0b98023128e 0xce02a817f020a))) (q (q (w 0x52401085310f0d 0x16b4450822d0286 0x45c365823d021a 0x5fc3c187770162) (w 0x20420a1c0df00aa 0x346439b416f8ada 0x5de11e814302e6 0x45c0bcc56d0dc9)) (q (w 0x45c0a8419997c6 0x68629b894082a3 0x66400e81c702a2 0x50e0a180df02ee) (w 0xe920bbc02306a1 0x46405e839304ba 0x8541ee80f709b6 0x7740f980450796)))) (q (w 0x9ac1338b670506 0x236c085404591ee 0x14c44a081490452 0x30402282371322) (w 0x2f8c133826b03c2 0x174049808d02a2 0xcc0bb81430146 0xce011817301be))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,16980295867),(16,1982578),(17,183),(18,8486322025807343861928),(19,76473524082046262001918104),(20,96768768532615),(21,72846525437937515333279914),(24,8634085135078860750935),(25,1053945125799321643),(29,542278793643060787966204633110),(30,8634085135078860529686),(31,123709487775768),(32,139102583742639),(36,128657894252640),(37,4722884429266077171738),(38,70726772642440921022365736),(39,626470808745980225564555190432),(42,1053913238418612267),(44,2028471240184499819158772492877830),(46,14362787926),(47,50583642456090),(48,8892384605702140387535),(49,282272998751415932072799461382),(51,8633594198733441425433),(54,8634116679520659103951),(55,1085491218274975904),(56,344405969359504834549885484396314432487580),(58,1053905541837316121),(62,3122240455364267479428002563906189049081307158),(63,9335137971074227364009),(66,139104596926637),(67,103371201042077302919839766),(68,131951865372700),(72,120409074057373),(75,131953543487662),(78,138550948405306),(82,64987511238522682488291475),(83,70730241089747271422206090),(84,563013181514407965),(85,9298140883638945275931),(86,117659959230615),(87,138553095888986),(88,8634085135075839959083),(89,8412701699742826209419),(90,16174546990),(93,7969961801733878522003),(101,96218610114713),(108,138554169630826),(111,1053930282392346667),(112,8590680093),(114,131950053163087),(115,990912328303599755),(117,16913031297),(118,119859250954395),(119,13909362977973501091862),(124,8486434621845811880075),(126,1139544862251368625),(127,1080966175620341787),(128,9335137989217176010933),(129,16913399937),(130,131953878638650),(131,9298244509318107455688),(132,19193348118),(133,2342938),(134,2342934),(135,8633913992795529773222),(143,1139543761732985012),(145,8412526042313250930856),(146,873792345753075846),(147,123155503915032),(148,124804368777350),(150,138553834438785),(151,8301877106365375635479),(152,873797843311214726),(159,8412526041763293757582),(161,8633657221087725182998),(162,562982392370012182),(163,16107184182),(166,981884784526180375),(167,10847144907794660253702),(169,792729753027199111),(171,940906974040123966614305194044),(172,819750800968704134),(173,8264961083725534986290),(174,1035927981128999046),(175,1612345298024603689),(179,138552290582606),(181,128104850071694),(183,138553901195366),(186,1058470171944280203),(187,1056822),(188,138548666703896),(190,8855446079355061403737),(192,1048598),(193,163425616307353245215308726278),(194,16980385949),(196,71032878224385271357874344),(197,1892466),(198,842203920335233046),(201,1139531116342124698),(202,1558296054712647739),(203,8707921672960638042284),(204,138549270683672),(205,1053937981860438154),(206,1053944578930204810),(207,1053944579064422538),(208,123159731773542),(213,70375925309487),(217,5132053776805204168304699088691226),(226,626470203065373612714256285838),(229,132503299285145),(231,6510313560),(241,19194667178),(243,414381199000559638),(244,1085494515601891498),(247,1080987069697179706),(248,11289920815357093109778),(249,1139513522142937256),(253,1089973926376087722),(254,1099011912291967123),(255,837769598262837394),(256,1089973376620331187),(257,1089971177462849682),(259,576517380843626538),(260,702630269064978460),(263,563013182924087356),(264,1819518574713471015),(273,96218878550169),(280,235851754168345),(281,8412728727937257570457),(282,157244794028188),(284,1085489020795371696),(288,247614909260764848597254815769),(289,8670978641370167517280),(290,131951596937240),(291,8264961083725534986266),(292,8855256894082093015066),(297,129205704024239),(303,42041703709566067864962077983834947726),(306,1288077326143430681),(312,1026944424797028505),(313,109411771653779054783848495),(314,1761394),(315,1544785255830536218),(319,76473487395750089076465839),(333,1805998431794724930),(335,1035948325181448397),(336,16175161517),(341,68727195140188),(342,6826092539524871831700),(347,1468220762757849094),(348,1468229558850871302),(349,139104530170037),(352,73148867591322213893497014),(353,8892339552660617142363),(354,76473229087284363116740802),(356,9335137998015013798062),(358,1035945026109628550),(359,14429429877),(361,8633918499693893370008),(369,12175256455500821782538),(370,262466865186225991416331452422),(372,8590680123),(373,3383424),(375,990912328974688403),(378,76473487395749536703299756),(379,120410416210059),(380,1026919683100868776),(381,1053955576194228362),(382,8966135548799899549850),(390,1090001416650145997),(391,125909182193688),(394,183632065585222),(402,139104530301109),(414,4722884447410435317786),(415,284756435391235138334423597062),(416,12470404365078758055954),(418,68723436568605),(421,1094495120404332698),(424,12214870070),(429,596758131887771846591286796482),(434,8892357563211104788655),(436,12618036865563303231567),(441,1135006073687965825),(442,1499233),(445,19193585689),(446,1585335794821423133),(447,1540279456911474758),(448,1540279456911474710),(450,1540278906820018198),(454,1103514964714029236),(460,139104463184045),(463,981900729794314396),(469,139103322202272),(470,8670956121173276352647),(471,70375254491224),(472,9335137998014879834326),(473,123159866687640),(475,2596455472855711875676756696039490),(477,8892262988718240293006),(478,9335142504363957059756),(480,1558296054712647754),(481,284753715345052498620337020950),(482,1558296054712582170),(483,1288147153655660696),(487,284754017687192385712879280150),(489,70375724220472),(492,1053970420540760265),(503,8929210537655118545042),(504,76473450448213247967027394),(505,14942425704640249831490),(509,307039356319764441765379588124),(511,139102986608821),(516,1585335794821431325),(520,8412728729037172129949),(526,1585335794821455960),(527,981886985562406939),(528,316947410253454002462005059606),(529,1585337444088905815),(531,34760233285634986286137366),(532,12765628834750780792858),(533,252231818252861462),(534,1135039612953886941),(535,1085492866602901675),(538,113812943519879),(539,1585337444088905816),(547,194620672491619),(548,8892123373281232617625),(549,1013427577325617304),(550,13208620921142909927527),(551,14020088509202183315548),(553,16242262243),(557,1292565532004139034),(559,129207985717422),(564,131955220815950),(571,128106997825704),(576,15089733908563463725062),(580,1612345298024587305),(582,113652309276032744794407000),(586,131956026122330),(587,128108541313192),(588,1080992017096761486),(591,911200040096166724810037846112),(599,8670992143371883397274),(602,123159127793742),(603,15100879001),(607,132506990723272),(608,1008905284121591937),(613,63140926257732844179407102635525439554),(620,1035930179346415643),(624,1080994218401956012),(625,1135037413930541228),(626,9298240006267967209642),(632,47834259308599),(637,1085490667579646081),(639,128657893892202),(643,109118173252582246693093454),(644,16443400372),(647,123159933100122),(648,1139543212648063082),(657,7261360160768999016161786257326156),(662,8634112177563386011744),(663,1000293334364073784938147889181),(678,554652149333029545123311706150),(680,9335043412526429175960),(681,70126220951337874474057905),(686,4888642616122395453819870019666086),(688,131950053294176),(692,131956831428710),(693,3539072),(696,68725987016733),(700,14351864145614343323654),(701,120410415939723),(702,14499438098204019736582),(704,72846377850447738093035693),(705,14942159955973048975366),(706,123615100178949695544115210),(708,76472970819354333613318338),(710,8412728729038447247554),(711,1753174),(712,9298240006267967332527),(713,113812742455435),(714,66194370797589734380724246),(715,8966144543353965183130),(720,3449113),(721,3514649),(722,3416349),(723,3514653),(724,8634112156672665083962),(728,8892384612299277197510),(729,4612203994514123972650),(730,8634112154473641828406),(731,113261912268854),(732,3187015),(734,139103322087597),(735,247605539200129040543652315146),(739,123157517049910),(741,1010265462251925879490217705538),(743,123709487841433),(746,1040431577198977107),(748,3547439),(749,3186995),(752,896344759624742151614636867626),(753,284758853980834193189330411567),(757,3547447),(758,1139540462526955700),(760,1139534415212716205),(761,16107962574),(762,9298240005718076661856),(764,1711436585595797564),(765,30239724224537),(766,1035908187906162790),(769,68917073748280760425775261),(770,3318087),(772,1824012830304206914),(776,1080944184179867760),(778,131953609941046),(780,119859250954267),(781,131953609793590),(782,3514703),(783,414381199000289302),(784,702641815480746012),(786,15705358563),(788,11585037213481465954351),(790,15101239456),(791,76473487395723697643184299),(792,307044495029306091031446962228),(794,9298240006267967611082),(795,15637807273),(796,123157785616442),(798,3514715),(800,139104597270685),(801,1139543212379676845),(803,7158178969948368552070),(804,123157516771382),(806,391843957598208026),(808,1612350795918622790),(813,62129319903288),(814,131956429209654),(815,72544035498877165318299690),(817,98410049232921),(818,139104396075228),(820,1338782651207984607975840436797446),(821,486447588594638895),(822,1693417238075727897),(828,414381198463688726),(830,522479686430548056),(832,16242229475),(833,594245072359000954019892265000),(835,287236849531992808752303956010),(836,14020088509751603503133),(838,12618090910408166268950),(840,71032804604064704868483266),(841,68725987041368),(844,134706416525492),(845,113647882534899287434543160),(849,1026944423119003801),(850,1597518),(852,1396163716932059174),(856,3154427926),(857,76473487400253688167121097),(858,30790016974870),(859,68727194976312),(860,1053943479552794762),(861,3473536),(862,157234122432534),(863,576508584750628889),(885,309519165997612314212440637474),(890,9335142475223610605741),(892,1026922431410020487),(902,247607957310063223079140941863),(904,819735405792378934),(906,837749804301860922),(907,1032518465439183130984138104887),(908,70376529526840),(909,3440768),(912,981864992377716826),(914,7651115062),(917,3408000),(919,463918595878543415),(921,932341891634372743),(923,30790016974873),(925,1135006073687965820),(927,15089733922307694616582),(930,8590417949),(931,1486237360290619402),(932,3506304),(935,1666400589322141778),(936,9298212923639857995875),(937,1080987070233444441),(938,9003105611336935686322),(945,32438747480093),(968,125355802468505),(987,4722888948260679376921),(989,1080962878159519873),(995,56522004955947568431063127),(997,10552618576337483726927),(999,16174686254),(1012,3984978645766476480550),(1020,8590147606),(1028,129207046324394),(1039,196819561537571),(1040,103375185313602399407587406),(1041,3383583),(1042,2029367053930761338902),(1043,8670987648569691291822),(1044,30239724191769),(1047,3449209),(1048,1008908577555570715),(1049,4722884455657577693222),(1050,130305953980587),(1051,7158178974346951868550),(1052,576524531696156754),(1054,1035947773545725979),(1055,2892063),(1056,63779258556504),(1057,56628540203033),(1060,131956831207521),(1061,3481959),(1062,157244793782331),(1064,68727195009084),(1066,1288061932712206361),(1067,15839617219),(1068,1139531664017686696),(1069,127008023109834),(1070,3416427),(1072,113813010735243),(1073,1049465172115390624),(1074,3547423),(1076,1360143716006092842),(1077,12550619179),(1078,1666447868993364018),(1080,563012083009732650),(1083,932341891634348167),(1085,581900130890490747562029564038),(1086,932341341542989959),(1088,15033802881),(1089,166033436925999),(1090,8965991420966902775942),(1091,270248416054034454),(1092,70375656841263),(1093,12987435652986237100124),(1095,139104396075240),(1096,15101296793),(1097,1139543212648317130),(1098,132503567728809),(1099,123708548317337),(1100,963850593868234838),(1101,23690141751),(1102,129205167055002),(1104,3449143),(1106,38689205310399632647012378),(1107,3416379),(1110,1134987379708313724),(1111,1008886590141939808),(1112,4722884429816101527578),(1113,3154460698),(1114,15090724718075416166429),(1115,1139536065151385753),(1116,9335079445721964413122),(1119,3481903),(1121,109412029908202684592807978),(1122,14765744323),(1123,38689906340698385469980694),(1127,16980418780),(1128,3449175),(1130,48384350666777),(1131,3383639),(1139,9335079443522806939842),(1140,1008923976489705526),(1141,3416445),(1142,3514655),(1145,1747451636638908482),(1146,1139513522478481561),(1147,2072805),(1152,16174743727),(1153,3416411),(1155,896312544523829383),(1156,252231819058167830),(1158,26599578134316626766872598),(1159,2580506),(1160,9335079445720555077792),(1162,123157517180982),(1164,16174653600),(1168,1044953874295808135),(1170,47832514355250),(1172,7896026202246511738904),(1174,7600851288121161105542),(1175,8597218666330316988586),(1176,1612350795918393382),(1177,8929215044004330766538),(1181,8486322025257252274310),(1182,19193618461),(1183,3154460694),(1184,126458870636646),(1187,16107962497),(1189,132505715417264),(1190,9335142504363957100716),(1195,16174678121),(1196,101717040799896),(1199,132506990731465),(1200,3449203),(1202,118211392684167),(1203,20268302378),(1205,118211392954503),(1206,1695939),(1207,8486484158686758821927),(1208,1026919682631098536),(1210,8633913992245169733770),(1211,3547162),(1212,1058466323385409690),(1215,16175128745),(1216,131949046661206),(1217,1135037413930401964),(1219,76171219020333934464827560),(1220,76171219020333935068840108),(1222,102816753819802),(1223,1053956124741828779),(1228,3416435),(1229,626470506182456906985476997296),(1231,16174129257),(1232,139104463233197),(1233,16175136943),(1234,113810661818503),(1235,1666400589322010674),(1237,4722830402015615115286),(1240,129207314800782),(1241,14698438810),(1242,599233708074473546525510582444),(1245,1139543212648317098),(1247,1053945129088696492),(1248,16980344949),(1249,8590581782),(1250,576524529883865113),(1251,8634116677871190270156),(1252,1058466323049865370),(1253,13651108582383788974135),(1254,183631797149770),(1255,16979501149),(1257,71637267540893617756922050),(1258,986406529451647123),(1260,5132048863433349210006662137102540),(1261,118211393175753),(1263,30239925420057),(1264,68917073739274662092333259),(1266,990912328639144083),(1267,139104395993293),(1268,3481963),(1270,916151800327122249307646722098),(1271,3449191),(1272,132506923630797),(1274,16107626608),(1275,1094495119531794579),(1276,235850546364486),(1278,8412728726839155589314),(1281,120410617782426),(1282,19260629034),(1285,100067639034008),(1286,1013427577661161624),(1287,576519582752784426),(1289,990912329109119178),(1292,3800277004654618165270),(1294,120960977551507),(1295,810742502202245148),(1297,91282533493061179851931695),(1298,139104597319899),(1300,13893189767),(1305,1053962173465329862),(1306,542281213413427157804422217866),(1309,1932092074401251350),(1310,132506990731433),(1313,12349317273),(1314,604185469818179189645885489330),(1316,8412728726838417309849),(1319,130307229155533),(1320,134702725243050),(1322,1080983769819512859),(1323,13892804747),(1324,3514394),(1325,1048602),(1327,119857237680263),(1329,12148015257),(1331,576524531696025650),(1332,133603213394067),(1334,599233709255209296722970951818),(1335,1837523629186318402),(1339,1288079524898250777),(1341,166045450461231),(1344,16175169709),(1346,3514711),(1347,106665178685613),(1350,132506252026009),(1354,16174678185),(1355,1974441),(1356,16174620832),(1357,15101001881),(1358,15101264025),(1362,14351864157160289263626),(1363,1540279456911474743),(1364,986403780672577675),(1365,1396163716999209010),(1366,12550750355),(1368,1089973926376145066),(1372,15100805209),(1373,16175169711),(1377,1310777),(1383,66195846802871445708161179),(1388,277330306866276245182980882466),(1391,16443408563),(1392,73753441181594520896553131),(1394,1035941171577012321),(1395,1103507265045233832),(1396,114852675792886373922201692),(1398,132506990485703),(1399,1103514961828012178),(1404,19193847863),(1410,15101296797),(1413,3984978658960616013862),(1414,238047421874214),(1415,873796744135131270),(1417,129205167038618),(1419,102816082509963),(1420,1135039612953878729),(1422,139104395952333),(1423,599233709292125307270466224332),(1429,13892149319),(1436,8670987639222433071242),(1437,486447588594540586),(1438,132506654736553),(1440,227055661146137),(1441,131955220676705),(1446,129207784562827),(1451,76473450479740094625972418),(1452,1288079527045980215),(1455,1135039612953657449),(1457,11437499272096421175334),(1460,129757943210096),(1466,9298244509316563935374),(1468,1049465171377447046),(1470,1035947225669755014),(1473,131956428636239),(1474,1080987069697146934),(1475,1080966175620202523),(1477,1026919682966675591),(1478,837768498281513018),(1479,873801143859667114),(1480,873801143859667117),(1481,139104463192244),(1483,120410080764051),(1484,101716571013289),(1487,16108003425),(1488,108202698242195238399959087),(1491,102816753819818),(1493,133603213615258),(1495,8634062630277010899082),(1496,8929066406522781909138),(1500,1139544862251368620),(1504,1058470170803527855),(1509,1139542662825058485),(1511,1053944579802652841),(1513,132506721837225),(1515,139104597450987),(1518,1135026965348057115),(1521,16913268865),(1523,72846193301954303540723881),(1527,123159664853081),(1528,12349464749),(1530,96768768655499),(1531,1026944423790395545),(1533,1103511113872875695),(1536,8412728725738905682080),(1538,12147990681),(1543,13208386729564038815782),(1546,8744810635517526139046),(1547,130305752514731),(1549,1080962878159519856),(1550,16175112368),(1552,8892384588107202551974),(1555,247605237042488134778759692312),(1559,1026919682966675598),(1564,129207314800775),(1566,16980517037),(1573,139104396075184),(1574,76473450479738993033724076),(1577,9298248983227028275317),(1580,1062978719843836079),(1581,124806650757288),(1583,1135040163111411824),(1591,990912328102273181),(1593,1080965077317025960),(1599,120410617364555),(1600,16175169705),(1601,123706870669465),(1602,11437499272096421175318),(1605,1053941280395296874),(1608,8486430115490425069607),(1609,289708195511483172388931690502),(1614,1974501),(1616,117657945169943),(1617,8633913996085943459883),(1618,1008905284121591904),(1619,4746653355894328173782950527434919),(1621,117659959230487),(1623,1035926881885814886),(1627,1396163716999208998),(1638,15053106169082507141186),(1640,108203104088588605979025455),(1642,1914089222441812010),(1643,1058466873409659027),(1646,139102986379445),(1651,1396207697464320050),(1652,931003453578122858288237723704),(1655,132506654941360),(1656,1139544862251368629),(1657,15101288605),(1661,132503299317935),(1663,1090003616814358729),(1671,15100977305),(1672,1139544312495554741),(1673,139102986346672),(1674,1693417239149862968),(1675,139104396075177),(1676,12550750259),(1678,981883686357368922),(1679,1139543212648358057),(1685,9298240005716868702286),(1689,139104396050605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576365 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc05881170d95 0x37c0bb81430126 0x2502019c05502fe 0x14dc2518021088a) (w 0x21742b184bb0a66 0x682022c1b90ba2 0x2f8c48a80450292 0x85c011803309fe)) (q (w 0x8c0518914808b 0x8c022805d00ab 0x1160ee81db0982 0x2f8c0da801d0079) (w 0x5244a08537008a 0x8c48a8045104a 0xd4201ec1e10066 0x24fc4598619025e))) (q (q (w 0x289408a81170046 0x2c62328ae6808b 0xa1410988f705f1 0x2c401e8033008a) (w 0xdca01ec1dd03b6 0x1160ed81dd0426 0x24c06fc56d0ee9 0x3de0118199127e)) (q (w 0xcc01e8045050a 0x11657c805c807b 0x40a0a1c093007d 0x1d8c0444151807a) (w 0x5fa0d0c11502ff 0x1cc03487bb055a 0xa140ff821302da 0xcc01181050342)))) (q (q (q (w 0x17c447a4073807a 0x7401182851416 0x45c097893e82db 0x85c011814702da) (w 0xf4019807301fa 0xf601e894702a2 0x1ce07f890f04c1 0x8c10086f51369)) (q (w 0x249402e412f8426 0x8c48a812f0a66 0xa0c11b81e1036a 0x14cc4944151807a) (w 0x5b439b835082db 0x8dc0a88117025e 0x6d401182870506 0x37a097c03d03c2))) (q (q (w 0x54601181990e6e 0x7841438283046e 0x37a01ec12f007a 0x10041ea40df8046) (w 0x5b62ec8868825f 0x5fe01980f7050d 0x76c01e81b5137d 0x10b421f419982fe)) (q (w 0x2f8c07b81dd10c6 0x10a20d4c17f0066 0x163420880af0156 0x240c21f80eb07ba) (w 0xcc07b81bb0ba2 0x3640bf81db025a 0x6a458c8199013a 0x298c50640ab97c6))))) (q (q (q (q (w 0x10fc157858d00da 0x2c6405581670c5a 0x3ac09683730352 0x5fc0ee81db01ee) (w 0x24fa036c03317c6 0x28cc15e80ab9956 0x22e420080330046 0x3de036841317ee)) (q (w 0x1b4401185fb0ec1 0x3dc352841317ee 0x327403686a50066 0x136c4fe80aa81ef) (w 0x8c45b843b09de 0x1a9403688cf0066 0x233c1f8417f81ee 0x10ec16a85510876))) (q (q (w 0x3dc467817f116e 0xaba07bc06d0d4a 0x137426d84c107fe 0x114c2a9417f919e) (w 0x123c15f82bb09ea 0x159c26e817f0982 0x6664b6802312fe 0xaec25184450041)) (q (w 0x76c2b384c10976 0x2cac3f441a983ba 0x13cc24284bb08e2 0x21744f781a909ea) (w 0x5240df85d10ba6 0x13fc01981991282 0x12d4011806d122a 0x5fc2b3419981ee)))) (q (q (q (w 0x6a62ba879a82ff 0x18ca0d7c4f90a79 0x291419a838102da 0x7ac50c416d8a4e) (w 0x6520d8c023122a 0x1742fb833b0c7a 0x65628785370c52 0x123c15f855309e9)) (q (w 0x23dc0ca802311ce 0x24540f583dd0352 0xc0c64941958046 0x129c280850508b2) (w 0x1a3c66884730946 0x28c04f86610ce6 0x52422281b1161a 0x24540f581951282))) (q (q (w 0x26fa0cac4b50046 0x65431c81b19342 0xcc0da84f908a6 0x1b40cc84ff007a) (w 0x14cc00e419581ee 0x130460280308333 0x8c299888100ba 0x2fbc0b640318332)) (q (w 0x13044a0805d1956 0x220429885330062 0x245401e8033036a 0x3dc03681a90046) (w 0x2c2a018c1950042 0xc207bc149088a 0x255c5d04031952e 0x174c4f7853300ba)))))) (q (q (q (q (q (w 0x7740188033037e 0x5b601189150292 0x5b60b6897f1281 0x8407b8b3d1281) (w 0x77464084bb02da 0x8c48a84ff0066 0xcd402a838482db 0x34cc26085270a2a)) (q (w 0x1741598ba1090a 0x174c46889ef0a66 0x52407b81bf0042 0xf401986251282) (w 0x8c48a84ff0062 0xf1a02ac06d02da 0xfbc035821d0496 0x103413080c107b6))) (q (q (w 0x2c7c01081eb0abe 0x143c00e85310c72 0x129416c82dd0a6e 0x175c453885d11da) (w 0x257c26081bb0ba2 0xcc15182a50c86 0x13fc0188311007a 0x1b40b68023122a)) (q (w 0xb7459d405580aa 0x143c473817e80d7 0x13fc018803300d6 0x1540b6806d0352) (w 0x17541e04055993a 0x84011856707ba 0xc94080850f05ba 0x130427f895f0352)))) (q (q (q (w 0x1a1c31c410183b6 0x11142b18517137e 0xf40da81011282 0x240c011891509fe) (w 0x8401981bb0ba2 0x12ec0ed84c1064a 0x1b40b6803100aa 0x15602a84bb09e6)) (q (w 0xa1c1418117049d 0x5b619281018046 0x76c50f87631719 0x105c299801d02da) (w 0x3a20b6c567064a 0x10041d583d7022a 0xbec33582dd1a3a 0x322c009800f171a))) (q (q (w 0x2fdc055400f8622 0x149c2998755052e 0xf40118199001e 0x136c26e84bb11ee) (w 0xcc018805502da 0x40402a401380da 0x3a6689806c8157 0x99c3bc80cd0365)) (q (w 0x1e9c3cb86f30336 0x1b401e81b50022 0x19c36f416d8062 0xc403680d70366) (w 0x1b5411e85e280cf 0x19c3b287e10fbe 0x1e1a033c4bb0046 0x26fc3c4875b01ee))))) (q (q (q (q (w 0x5b44cd8bf700ce 0xf7420084170abe 0xcc0da802301d2 0x137425d8463007a) (w 0x2ac02a806d09b6 0x17f2033c0130042 0x1e9c0ac848301ee 0xa4c00880150ebe)) (q (w 0xcc0da80230016 0x1b7a055c4530042 0xdec36a407580ea 0x2fdc03a82730eca) (w 0x175c42e88ed0156 0xcc01181bb0ba2 0x118c01080550062 0x4c03684db0976))) (q (q (w 0x2762033c06709da 0x289421d89fd0a52 0x1dfa03ac401118a 0x1d4033878900d6) (w 0x137426d89bf001e 0xcc0da84630976 0xc4188806d007a 0x8d2007c01300aa)) (q (w 0x10040dd85d711da 0x1540198567030a 0x6d401e806d0362 0xf1a007c013001e) (w 0x26fc502837b007e 0x45c0da803d0266 0x3c0bb8a99022a 0x11a2007c03300aa)))) (q (q (q (w 0x86c639401381ca 0x23b442a40318f76 0x98402e85f7007e 0x15601180c70c9a) (w 0x1eea033c45b1279 0x1ae09e81370276 0xcc0d08ac3196d 0x22840078147128e)) (q (w 0x1740a488690ba6 0x8c29885330ad2 0x66408281470066 0x19a036c021001e) (w 0x51c08280ff03d6 0xcc03940678112 0x51c036810503d6 0x4cc4df8033801e))) (q (q (w 0x251c0c281b5007a 0x86c0274073801e 0x3f44a382850062 0x1b427c81b5050e) (w 0xca027c00f00e6 0x13c08b811505a6 0xf40da8023128e 0x3e0078103001e)) (q (w 0xce145828f09e1 0x37a01ec2130505 0x20a40bc404f8bf6 0x20a40a3406d81be) (w 0x912039c00f1896 0x1ce00780731896 0x19941928cff1171 0x743708c4d099e))))))) (q (q (q (q (q (q (w 0x6d4367803f0ae6 0x1d6007813d0272 0x1acc2478aed00e1 0x105c45c80b1111e) (w 0x2f5c42b83250802 0x4e40da84cf0cca 0x1b4038c00f027a 0x1b403981b5012e)) (q (w 0x15cc28887aa80db 0x272039c49b01d6 0x5cc386809784ce 0x1ec40a881e1009e) (w 0x37c11e856d100e 0x257c29b83b4809f 0x5bc02784410c5a 0x13e0bc80df0292))) (q (q (w 0x840f5818d0139 0x2ae0a882270a62 0x8f40a4816f087e 0x5ba074c17901be) (w 0x2ae06f81490156 0x112a037c4ed00dd 0x120c29b844105a2 0x7840f5809681ef)) (q (w 0xc9c03e409781be 0x1c2406080f50346 0x169c20183db0376 0x17a405788bf0b46) (w 0x109c19a83390bce 0x26404b890d0456 0x15741c9805d02ce 0x8c220862d1802)))) (q (q (q (w 0x37c007813d00e6 0xf7440387b102f2 0x110c25484ab0042 0x2ac298806f01ee) (w 0x8f402784d101d2 0x46c0a080730ada 0x5240b78179001e 0x13e038806d01be)) (q (w 0xf3a037c5370039 0x105c04c80890736 0x8402e849507ba 0x14c429b8a250aca) (w 0x4e40da80230062 0x15a4037810500ea 0x40c03681470292 0x32ac3584031809e))) (q (q (w 0xa0c2b481490be2 0x51c3dd83990a62 0x3c0118031049e 0x316c0f98c4c809f) (w 0x312a036c00f036a 0x3c027806d03b6 0xa841b9404f8062 0x3c018804f0206)) (q (w 0x37c421816e8063 0x40c0ee8b3d02f2 0xf7438b404f8062 0x17e06b833b00be) (w 0x16ac010811f092a 0x61402e808904ca 0x4d401185310a6e 0x51c122806f020a))))) (q (q (q (q (w 0x3c018804f1a3e 0x51c421856880e3 0x13c68b824500e2 0x40a018c00f0062) (w 0x1cc018806b116e 0x117c488404f801e 0x45c0da806f112e 0x1c600780730062)) (q (w 0x28f41b98d0f0061 0x13c5408071009e 0x1f609d812c80eb 0x1cc03a84d117ee) (w 0x1c40278031001e 0xdcc12580be80e3 0x29241578371022e 0x225c546807d1122))) (q (q (w 0x343c0364075822e 0x125c4f8891900ea 0x3c0398117112e 0xc40278a8d00e2) (w 0x2d6402f85aa8063 0xc2423a8892809f 0xdbc0d4888f055e 0x133c47b856717ae)) (q (w 0xc45f1800f128e 0x3c5f184cf12be 0x143a02fc031128e 0x240c06083cd078a) (w 0x2c40cb85d104d2 0xf740ed81dd10d2 0x6d42b38c4b17ae 0x25042678023122a)))) (q (q (q (w 0xb644dd817300be 0xc45f189471126 0xc9427d406d801e 0x17c03686811896) (w 0xc44a38be3099e 0x2aec4a3400f801e 0x82018c00f0002 0x1d5404c86390786)) (q (w 0x245402e801d17de 0x143c29b81270046 0x6a415788e706ce 0x76411b8c1d1896) (w 0x240410d8cfb09b6 0x426e84c10396 0x33bc0188947001e 0x251c007800103b2))) (q (q (w 0x1304480821b0aca 0x3c000803109ba 0x329c60a405f928e 0x1b600780010046) (w 0x574014802d0721 0x3c00081d90046 0x128c4bb86728053 0x9a401080c1088a)) (q (w 0x940b9806d0332 0x130467d805f1282 0x76462584ff0046 0x137425d800f0002) (w 0x240444a89470062 0x3c000894703b2 0x86c0cc838c805b 0xc6141802d0aca)))))) (q (q (q (q (q (w 0x49443b824908d1 0x3b4056808b00f2 0x7841e885330a4a 0x15425685090042) (w 0x5cc2b3856500ce 0x22407f807317ea 0x5a45cc8147020a 0x8c080807f179e)) (q (w 0x45c14182370866 0x3c0008287022a 0xa0c66e8031005a 0x297c1ec892c8063) (w 0x2e9c24b8029008e 0x10429b839f131a 0x84c007800102e2 0x308423c806c8053))) (q (q (w 0x13cc0b881230052 0x45460e8c4b09ea 0xa0c011811712b2 0x3c00082870872) (w 0xa601680310802 0x11e10d8ae10649 0x5c403c89210249 0x22e402381010116)) (q (w 0x14cc0ce80ad00e6 0x25640e68bf50392 0x1ac20784390046 0x5041ee861f066a) (w 0x3b40f080c90856 0x8ac08281eb0042 0x125453b85ad1142 0x45404480310802)))) (q (q (q (w 0x9140498283046e 0x3c0008287022e 0x1560148147005a 0x6445e584e10bd9) (w 0x78402a804104ce 0x29dc2d688a10456 0x91404484950126 0x104c2008029028e)) (q (w 0x4544ac8031081e 0xa0c1438237022e 0xb400780010046 0x7040e280128053) (w 0x9fc07e8a510386 0x14dc21985330d02 0x7440ea87bb0082 0x401481d9005a))) (q (q (w 0x3fc4ef4013801e 0x3444010803183d6 0x343c1228147030a 0x4140e881d50f76) (w 0x401481d90026 0xc202ac02d001e 0x149c1428021022a 0x343c12281470436)) (q (w 0xb40e881d50f76 0xa40ec8013020a 0x2022018c00f0002 0x13c130805d02e6) (w 0x3ca027c02303d6 0x277c0f0821d00f6 0x24c35e85ab0b4a 0x9141ee81470502))))) (q (q (q (q (w 0x7440ea87bb1a1e 0x159420b8089019a 0x289424a8013020a 0xa40ec802d0062) (w 0xb9202fc00f0002 0x19e07285610662 0xb7c098887d08d1 0x52c03c8067006a)) (q (w 0x14cc0238569015a 0x8ac01080650a62 0x46c45388a1009e 0x16b419a82d90282) (w 0x19e4076842b0b56 0x8c04986bd03ce 0xf7424d81470866 0x343c122805500e6))) (q (q (w 0x159420b8089019a 0x289424a8013020a 0x84c11b802d0062 0x1eec02f82850432) (w 0xa40e881d903aa 0x3282009c00f0002 0xbc42f940298286 0x40c0ec8a94805b)) (q (w 0xc6009800f0002 0x43201ac061149d 0x274c42d40478052 0x181415c88d500ba) (w 0xbc233814f0b8a 0xe4c4a5849702c2 0xc403e80eb0046 0x59c27984f502f2)))) (q (q (q (w 0x3c000810303b2 0x4342d688a1045a 0x4c06f8be30052 0x138c2568476805f) (w 0x5040e4802f0876 0x16b44508031045a 0x13cc06f8029021a 0x40c0ec8be309ea)) (q (w 0x4c0b3800f0002 0x37c0bc8139047a 0x40c0ec81010026 0x2f8c018800f0002) (w 0x4045f1402f8026 0x4009810303b2 0x172027c031001e 0xcd4299816f0e5e))) (q (q (w 0x12ac01085150a62 0x8c04e8c15190a 0xbc0e4821b19f6 0x240411b822d0282) (w 0x4342d688a1009e 0x76406f8be30052 0x3c00080130206 0x14dc49980ae80ab)) (q (w 0x129415482dd0a62 0x261c06c898309c6 0x5cc41a80550322 0x8dc11681410392) (w 0x12ec02781391202 0x3c000810303b2 0x22842d5885d0062 0x2f8c014810d0b5a)))))))) (q (q (q (q (q (q (q (w 0xbc188801301be 0x408181d909e6 0xa1a017c013001e 0x2f8c0178031822e) (w 0x4009810303b2 0x4e0c0800f801e 0x3c52d402f8126 0x4a02ac0c1009f)) (q (w 0x3c070405f8146 0x27144e783ae80cb 0x82033c00f0742 0x2214010406b8a6a) (w 0x1c627c845280db 0x10da039c4f90405 0x3c2a44075801e 0x1f6007854480f7))) (q (q (w 0x8203fc00f0a8d 0xd3c01040898692 0x25e28980208117 0x156204cc00f0aad) (w 0x3c2ad409d801e 0x2b627c82008157 0x1a02057c34b0041 0x13e434c40b189f2)) (q (w 0x33600786be817f 0xbaa06cc00f1149 0x3c38c40df801e 0x396007848c81c3) (w 0x1c6a074c00f0ad5 0x3c39540eb801e 0x3ce007874881db 0x1eda07ac00f0d75)))) (q (q (q (w 0x3c3fc40f7801e 0x3fe27c893281fb 0x20ca080c9f70041 0x29a40104103801e) (w 0x47e27c8bb0820b 0x82093c00f1071 0x13e462f412d83fa 0x50e27c8c528263)) (q (w 0xef20a3c4f91725 0x3c444414f89f2 0x56600784ca82a3 0x108a0aec00f1385) (w 0x3c2104161801e 0x5a6007888a82cf 0x33a20b6c4f91561 0x3c458416f801e))) (q (q (w 0x5e600783b682ef 0xf4a0bfc4f913d9 0x3c01d4181801e 0x63627c830c8077) (w 0x820cac00f040d 0x3c32f41978b2e 0x66e007833c8333 0x288a0cec4f914d9)) (q (w 0x13e457741a1801e 0x12e007804a8347 0x231a0d4c00f1355 0x3c50741b1801e) (w 0x6e600787448367 0x16520ddc4f90c5d 0x13e416041bd801e 0x7160078a66837f))))) (q (q (q (q (w 0x7ea0e3c2fd0041 0x13e41f741db89f2 0x77e0078ae883bb 0x56a0f3c00f1389) (w 0x3c174415b801e 0x7ce00785ca83db 0x1f1a0fbc00f048d 0x2eac01041fb801e)) (q (w 0x7fe007854c83fb 0x2532007c00f0355 0x9c01041ab89f2 0x80627c82f4804f) (w 0x3aa010cd110041 0x19f43b842039142 0x414323826a840b 0x3d42228cd4840f))) (q (q (w 0x8663de87bf0417 0x40e3c481030f0d 0x303a10ec1170051 0xf740e74229890e) (w 0x91e0f586b4848b 0xe4c37685710ee9 0x1d9c1c982448493 0x9163af876b0b12)) (q (w 0x15c43b384390509 0x9143ba86b7046e 0x1db2122c6ed0726 0x5cc3b7820b0a6e) (w 0x2fc25d8a5117f6 0x14ba12dc5650ace 0x83c1fc83f70c12 0x1dc20efc16503be)))) (q (q (q (w 0x1da43b781df1346 0x12143ba875d0e1e 0x110c68c850083bf 0x77c0c889010b22) (w 0x1a54353896100fa 0x1adc06f80eb046e 0xe4c12d87750a32 0x73a0efc2450dda)) (q (w 0x39c388420f8726 0x39e032876505de 0xb142de89e70401 0x31406186688403) (w 0xd6c2da810b0a02 0x25843b8807d090a 0x210411f869511da 0x1adc06f80f301d6))) (q (q (w 0x6410087750a32 0xe9c1d1803f01ce 0x1d7438789fd0752 0x1bb41c9875f0ed6) (w 0x1db40ef824504a2 0xe4c2b8403f8a6e 0x137c4df40c38dda 0x2d5c10240e789aa)) (q (w 0x12ec0738139137e 0x159c28b80bf042e 0x1dac06187750aca 0x185205fc3930ebe) (w 0x2fc3b340c3963a 0x77c29b876d007e 0x5cc0d9403f848a 0x39e0dc86ec817f)))))) (q (q (q (q (q (w 0x7a201fc03f0eb6 0x328c2da800103b2 0xb6460b84a50942 0x3fa0efc4bb0ede) (w 0x3d44f481df1426 0xec42b3803f003a 0x10cc01f83330ee2 0x1bb41f2876507ba)) (q (w 0x22dc65540ff841e 0x1d940798a850d1a 0x1741c9875f0ed6 0x77e07f8767007e) (w 0x32aa0f4c1171955 0x1dac2b3818d1492 0x1d9c0ef84010ebe 0x1d6a07fc03f01fe))) (q (q (w 0x3cc476801d0d7a 0x3fe07f803f0dda 0x17e41f682330ec9 0x309a0c6c75f0ed6) (w 0x45c0c6827b04fa 0x1c3c3b48cab012a 0x1f40b286a70dda 0x17428c80df0d2a)) (q (w 0x3fc3ba86b7007e 0x3fc124403f8726 0x1d9c01f801281ff 0x1dac351403f81fe) (w 0x45414240ff8ebe 0xfc1c986b7046e 0x636655801282cb 0xfc0b281850ee9)))) (q (q (q (w 0x8dc4e080e082cb 0x2c120c2c393050a 0x6340efc1150c06 0x32aa100c75f0ed6) (w 0x3fc10042058a6e 0x806110850081ff 0x92107c84b01e9 0x2b62110c133030e)) (q (w 0x26405586eb034e 0x9dc34640998a82 0x1d7c13840ab8676 0x1d9c13a8cab0ed6) (w 0x24f4376423f8656 0x2cc50e8710848b 0x102c1518a290ed6 0x1f2059c2e7007e))) (q (q (w 0x153c1c9851916be 0x1a4403ec0eb105e 0x2ce3b5875f0166 0x1dc2124c66701c9) (w 0x5942e340b38166 0x17419d882084b7 0xee42338761138e 0xfcc28c824884bb)) (q (w 0x392124c75d0ed2 0x3961af83570a0e 0xfec47985b904b9 0xc1429b805d01ca) (w 0x73c075882f11a2 0x119c1c9854f16ae 0x1dac3af875d0ed2 0x5943b3803f01e2))))) (q (q (q (q (w 0x20bc12440e589ce 0x3943ba81cf01d6 0x1d9c233839309ce 0x96c3b840e582ca) (w 0x2d5c03040e581ca 0xccc19587710ec2 0x1d7c0c281110766 0x73c1ee803f0ed6)) (q (w 0x5943b386930eea 0x49a030c3930eca 0x1f41fd835f06ae 0x1d8407286910b6a) (w 0x1da4199832b0ee2 0x3c43b5875f0eba 0xc1403083b9007e 0xe4c0b28767039e))) (q (q (w 0x594061876680c3 0x1dd4030803f0832 0x96c05985b6807f 0x1d9c1c986930eca) (w 0x82a01fc03f02ca 0x146407b406182e6 0x2ce1ee816880fb 0x262061c96101d5)) (q (w 0x8dc65b807f02c6 0xe5436d8117050a 0x1e7439384550736 0x1b6a04cc0230ed6) (w 0x79c072c2371536 0x119c04c86b701ef 0x9ec011876b035e 0x21441bb84030dfe)))) (q (q (q (w 0x20bc07485eb07ba 0x26607688eb01d6 0x7ec4d382550f09 0x2643ee833b0336) (w 0x50c42880eb12c2 0x4f409d81370e76 0x3dc070409987ba 0xe6c54e86da81c3)) (q (w 0x12fc40040f78726 0xa1411b865b024f 0x4ec6578463054e 0x20020b1c13d026e) (w 0x1b6c64e823d0cb6 0x32bc07b8163022e 0x4f409b813b0316 0x26604c806b0ed6))) (q (q (w 0x3454420824101c9 0x1e743938455098e 0x69c075882f024e 0x32bc155814310a2) (w 0x2643e6853704ea 0x4dc39d8463054e 0x2661ee813d0276 0xe6c072c30f0879)) (q (w 0x26407080f78726 0x4ec09b813d0286 0x8f41c980e481c3 0x14dc6578d151082) (w 0x3ac41780e10f9a 0x4ec09b813d0286 0x224436d40e18132 0x17407b865b047a))))))) (q (q (q (q (q (q (w 0x3840c58275195e 0x4f409d8137043e 0x8c3b540998132 0x118c2308b690132) (w 0x26623184650ac6 0x2643f58c9d173d 0x3860b981948133 0x2072ca3b01e5)) (q (w 0x17640d040f782a2 0x2643c8826a824f 0x2641118122826f 0x4ee04c82ae8247) (w 0x292209ec09913f9 0x26400441438132 0x58e04c8b8a8013 0x2fda0b2c099185d))) (q (q (w 0x2644b841858132 0x66e04c89e0832b 0x16320cbc099032d 0x26421741a18132) (w 0x4fe04c813e834f 0x1e420f3c09917cd 0x26412f41fb8132 0x92604c86f88483)) (q (w 0x8ca12dc09906c9 0x2640ef42338132 0x77e2fa820a8133 0x92c017c02f0dad) (w 0x329212ec0230ece 0xba024c25d0092 0x8c3b38049049a 0x19043ec4049850a)))) (q (q (q (w 0x10ac06380d70df6 0x1b5c049810f0282 0x2f3c65281cb0436 0x240411b81d90f02) (w 0x86e0118767187a 0x10610d85370081 0x112410980910231 0xb0c3ec8b91194a)) (q (w 0x22543fa80490f36 0x97648081d90082 0x24c02e82cf0361 0x72c0a086d703fe) (w 0x13d4652810f090a 0x1fd411b80230ece 0x24040ec8041112a 0x5dc13a410f84ba))) (q (q (w 0x5dc02f805c82ef 0x1bec13c80c70ece 0x1e0408789590446 0x8c02087f504ba) (w 0x6b44c340419202 0x2f3c10d84f3004a 0x10448081d90046 0x2e3c25d8060804b)) (q (w 0x262447a802709e6 0x1043f680250442 0x1fbc3cd81d91202 0x6ac01340258046) (w 0x18c0fb402791ea 0x129400c824902b6 0x4b45c781730c8e 0x345428b85210a32))))) (q (q (q (q (w 0x3ac076882f10ba 0x1e6c01387f50bea 0x1fbc01287f10f32 0x8dc01187ed04a2) (w 0xa0411080490502 0xa0c00cc0490046 0x19ec24f87ec804f 0x3452020c7f101be)) (q (w 0x145c29682290402 0x25840208bb90042 0x3294075882f13de 0x645f8802703aa) (w 0x1fbc01287f10ece 0x11200cc0230fda 0x3cc47680218a6e 0x6600c80230ece))) (q (q (w 0x1b5c088893d0df5 0x3cc47680130126 0x643c080230ece 0x16405b40198092) (w 0xe1c5be4025860a 0x1064fc80f2804f 0x48a022c5370f25 0x1260ec80cb180a)) (q (w 0x16614782911395 0x162022c0330089 0xcc3c940598186 0x16602c803384ea) (w 0x64462c802b1345 0x2c410f80590eee 0x11ca015c0450066 0x5241458291041e)))) (q (q (q (w 0x1143d0802b0e82 0x11b44cf84a08057 0x3ac07a89ef13d2 0xac3d282910516) (w 0xae14680450f42 0xa44145820f0ca1 0x1143d0802b0f52 0xac011875c8057)) (q (w 0xac04785848057 0x11617880ae8067 0x18c202cc1330311 0x18601583e107be) (w 0x16fc04f815f0455 0x6cc25081a50306 0x217422284fd077e 0x3ac4f788a101da))) (q (q (w 0x18e01580d101aa 0x3ca047c8350acd 0x111405f40c391da 0x58205fc105155a) (w 0xf54065c3dd1136 0x1fc43e9808b00aa 0x2e1c07e40d184ea 0xf5406880a30806)) (q (w 0x9d43e9808b00aa 0x71a068c06b0ee2 0x54003806d095e 0x15404583db01a2) (w 0x62c3124105801a 0x1c0368105038e 0x15404580d1002a 0x2be43b840d1801a)))))) (q (q (q (q (q (w 0x206c0978b82820b 0x1f043c58705068a 0x2e602a80b90222 0x2e2087c1450e09) (w 0x54587806903c2 0x84c03b8007001a 0x1a601180d1015a 0x1d205cc12f0fe1)) (q (w 0x206a091c7f102fa 0x100c09787050152 0x1e2c1ea83dd0246 0x1dc02a80df0c8a) (w 0x1fc2034c06901a2 0x2a61c9813d00ea 0xf7405489cd0721 0x280c1ed83d505b2))) (q (q (w 0x187402a87c1002a 0x1a406f80f30c8a 0x1c0068015161e 0x158c0bf406980ee) (w 0xf6c16c84a10976 0x3b422289e91332 0x78429b880d01ea 0x1a44e4881301a2)) (q (w 0x2e2054c07700aa 0x7840bf81af06ea 0x2e64e480ed1332 0x8bc108814b0b05) (w 0x48e01580a31556 0x15403b80b901a1 0x100c06587f08173 0xf543c5810f0fa6)))) (q (q (q (w 0x1f4c29c87710146 0x32c678881a8197 0x78405c8539015a 0x1dc02a80691392) (w 0x1ea054c0a901a2 0x1b8411b81850ea6 0x5409880cd0d72 0x37c34a80d1001a)) (q (w 0x2fc40685370fa6 0x2724409877104d6 0x18dc24140b980aa 0x7540aa81cd062e) (w 0x32c05f880c8197 0x2a1c60d881305b2 0x7840df85630172 0xb640fc8a03002a))) (q (q (w 0x1c405481f507b6 0x34403b80551392 0x9ac41a856280e3 0x139407080008173) (w 0x2c458980b90b22 0xf6c0688537101a 0x1c45d781f90ee2 0x2a402a8077001a)) (q (w 0x2e602f877080e3 0x2a403887d303f2 0x3d445f896680e3 0x2e601180b8817f) (w 0x3361a680cb8fa6 0x34405482170159 0x1e2c12380d08153 0x1e404186e10126))))) (q (q (q (q (w 0x154066821f0152 0x1e404186e1047a 0x87c05480cd00aa 0x290c11e86e080f3) (w 0x1e40468247046e 0x1e2a03cc78b01a2 0x1e603c87050372 0x1e4054c0230ee1)) (q (w 0x111443581b280f3 0xb640658537101a 0x2724409807907b6 0x1e60688055019a) (w 0x2b6177836f15bd 0x14ec13781730331 0x2a2066c0550a6e 0x57406687d30146))) (q (q (w 0x2054c0790f82 0x1e400680a9146a 0x8c08240a980aa 0x23b4054834d0fa6) (w 0x17c3e940a981e6 0x1c441b80ad0ee2 0x3400a80070152 0x1c403c806880e3)) (q (w 0x2a6222881280d3 0x3cc476837b0dc1 0x20c3e540ad8ee2 0x23b44fa80ad014a) (w 0x1e43e0805501e6 0x32c1a6806900e2 0x1c6035877080d3 0x1c6038805f1301)))) (q (q (q (w 0x2963f18b590f15 0x219405280db01f5 0x105419d8aa70c66 0xe4c1d481430fa6) (w 0x1dc403487e3002a 0x44c04180710046 0x2e405d87d280e3 0x4a038c11300e2)) (q (w 0x8c3b880838052 0x1943f1407180e2 0x1a603480710e0a 0x182038c0a301f9) (w 0x1ec03a841d041a 0x16b4411882f0c8a 0xa030c1091212 0xac1fd40038056))) (q (q (w 0x2b6015829a814b 0x29ba05cc02b11e5 0xac2bc40bb8056 0x336015857c8197) (w 0x1cfa068c02b0dd5 0xac0c140db8056 0x3ee015848081c3 0x2a92082c02b1999)) (q (w 0xac386410f8056 0x4c60158158825b 0x22d20a1c02b02f1 0xac0f941458056) (w 0x9601580248293 0x7a2015c0510c21 0xafc2c940518046 0xddc52b81dc8297))))))))) (q (q (q (q (q (q (q (q (w 0x3603582f3001a 0x36006853b0b1d 0xbdc008814b0341 0x55617983d68297) (w 0x4a013c0270631 0x52c013844100a2 0x9e0aa800505e6 0x2724028c12701d1)) (q (w 0x417980271552 0x5540a5800d05ee 0x440aa81a113b6 0x9ac028402785e6) (w 0x3442d80b1169a 0x15ec02182f70002 0x2021c2f3015e 0x2be432e405180a2))) (q (q (w 0x23a2057c0f311da 0x394542837f0146 0xc64158805d01e6 0xcd4021800d004e) (w 0xbcc43082f307b6 0x3466b887a801b 0x9e50e800d0252 0x362021c4850899)) (q (w 0x7c406a83e109fa 0x166c2ed80cb015a 0x16c1b180810b32 0x16e10680b70036) (w 0x8b402d8b410b3d 0x8c434f85e90cda 0x16e1d080930e6e 0x9e61c82f1004d)))) (q (q (q (w 0x1aa2040c4990905 0x2b60f581410406 0x25d40e684ed0961 0xa4c14e80810906) (w 0x49409480ad052a 0x20638a87110316 0x494040896d00ad 0x2ce40cf4081843e)) (q (w 0x20429b858e815b 0x49414a8129015a 0x20429c875e8103 0x2b60378081824a) (w 0x30429b80711131 0x49429c87111366 0x28c1cb816680e3 0xf8c29b818b1132))) (q (q (w 0x1c8429c8711115e 0x2de05688ad00e2 0x30406481370c41 0x32455c80aa8193) (w 0x1b3c0518081022e 0x2264390833b00fa 0x1c4405688ad0a6e 0x2dc03881250a72)) (q (w 0x1ec11b8a428103 0xe4c34688d70d2a 0x1f43678113087a 0x226419d80a30a32) (w 0xf741f686210a6e 0x2b445680b70102 0x4940c580710e42 0x2fa038c5390e22))))) (q (q (q (q (w 0x1a94092407b82e6 0x42c06089b280fb 0x2262040c0f311da 0x2b605180ab84ea) (w 0x102040c0810249 0x230c05580418566 0x5cc129801705ba 0x20407a89e90e42)) (q (w 0x17f403e812500f6 0x12c056401780e2 0x8c38880d70212 0x3cc47680170e2a) (w 0x5e0b980810e42 0xa0c0e4823719cd 0x17a42fb826102e6 0x2722025ca5903d6))) (q (q (w 0x183a038c34d01ba 0x824382407d819a 0x9ec42840ab8e12 0x2de1fa82aa815b) (w 0x134068823b00fd 0x1a241fa839d0262 0x1fec39685190ae2 0x2b406f86a70d2a)) (q (w 0x2464645404d87ea 0x44411b824d0d36 0x1c0c6028a4300ff 0x1dbc40b8519009a) (w 0x13606f86950046 0x1fc64585170109 0x30145218287049a 0x69c141407f8222)))) (q (q (q (w 0x5b40d688f5029e 0x204a042c023028e 0x29ec199800103b2 0x1e24042824b0506) (w 0x176403f8703127a 0x37c34a80e910ca 0x13613a8537009a 0x1dba03fc0c10379)) (q (w 0x1343e8802300be 0x2164ab8180809b 0x13d44978581131d 0x1dbc11e8084815b) (w 0x204c02686df0046 0xe84199881303b2 0x182042c04d0dbe 0x16c39b80d703d6))) (q (q (w 0x8f43fd872d0126 0x1b7c1d080230ede 0x15540524061809a 0x19b403a835f060a) (w 0x208c443882f0c8a 0x10ac084812d0b5a 0x24c1d0823d1212 0x1d400d8024814b)) (q (w 0x16844508645045a 0xe8411e85ad1046 0x1cb405280d3021a 0x18404280010ff6) (w 0x1b7c011876f0126 0x198c048401b809a 0x1dbc11e801b0f12 0x1c0c02686df0046)))))) (q (q (q (q (q (w 0x205a00dc0610fc2 0x6c1d0857100ce 0x13436f80230ede 0xdc01c81b28037) (w 0xde0c38000804b 0x2026c40d0df5 0x6a43b64061913a 0x8c0e8805880cf)) (q (w 0x42c01c804080b3 0x23441828369067e 0x3ac0e780a110ca 0x201cc1a901d2) (w 0x20c43ec40419782 0x10e02184f480eb 0x6da042c1d30441 0x1d6a052c11d0236))) (q (q (w 0x2fe02e805f03da 0x3263b687690285 0x1d8202fc05f0b1d 0x19a065c0a3047e) (w 0x19e2c7876111d2 0x9a015c0530055 0x14dc02f402787ba 0x2ec1ce814881a3)) (q (w 0x2be42c740d98646 0x39613a858e81bb 0x28c03fc07f01f9 0x44e2c783970223) (w 0x26c208dc41f009d 0x1c52015c0790056 0x1c60068071075a 0xf7412a886d07a9)))) (q (q (q (w 0x30428c82ab013a 0x2761998a5480f3 0x49609781930df5 0x392026c4010099) (w 0x3fc3b340e58146 0x4b64b58000824f 0xc72013c02702c1 0xea083cb75020e)) (q (w 0xf5a084c1090182 0x21c439c412f8c6a 0x47608e81210e5a 0x8ca090c21d0881) (w 0x3fc0734131822e 0x39e01180d10eb6 0x192209bc0190001 0x46a073c76101ce))) (q (q (w 0x124361411b8046 0x1fa0a1c7310dce 0x394009407f872e 0x34401180e6828f) (w 0x42641f810881cf 0x2fe01180bf0ec9 0x220c00080490c29 0x9c3b7893d0dda)) (q (w 0x81405f8a9d0ece 0x23b43ad80df0c8a 0x163c07485d901e6 0x8c073803f0a6e) (w 0x208201fc01301a2 0x36c1ea8613066a 0xf7408583110182 0x1c3c233839702c2))))) (q (q (q (q (w 0x2a1447680df0c8a 0x4c43b340bf81e6 0x46c011875f017e 0x284011875b01ce) (w 0x14dc011858f1956 0x1bb403f81268143 0x163c07e841f018e 0xfc05082750eb6)) (q (w 0x30c2c78af90046 0xe5c084403f8a6e 0x19b203fc2f1004e 0x1f9c28c823d01de) (w 0x1862050c14d0daa 0xea401440bf8092 0x145c0e240c38242 0x6e00d87ee81a3))) (q (q (w 0x6a073c40d0acd 0x24ea007c001001e 0x62077c321120e 0x8c3b8800f0666) (w 0x204425e80788213 0x258406f86a7007e 0xd641a0411b81d6 0x1114090c5050a02)) (q (w 0x27c06d86270236 0x35c07589610146 0x4c08e81eb019e 0x3ac4b081eb02fe) (w 0x42400d8147007e 0x95c3a384a48237 0x185c08281570652 0x3b442e80df0d4e)))) (q (q (q (w 0x4a082c4bd0fb6 0x1c7c08280db013e 0x34c08d8a5517ba 0x3c00c801b01ae) (w 0x3cc476810b0212 0x46e01f8848820b 0xc1c27481230a45 0x129c250832902f6)) (q (w 0x64c1ed86e705b2 0x140419a845d06b2 0x22840f584450a0a 0x2174075896113de) (w 0x9d406e40ed81da 0x3cc47680ed01bb 0x30406380cf01a6 0x2fc4111824e81db))) (q (q (w 0xc2c27081390266 0x2e1c20680e707ae 0x304011811b01da 0x23b4082810b013a) (w 0x6400d810901e6 0xc0c171400f801e 0x4bc1788ae48033 0x39e40680c10162)) (q (w 0x1db4089804515c9 0x342022c03f0046 0x64c068c565066a 0x1140f580e7081a) (w 0x1db426c880d0182 0x1fb401f883d0046 0x4ba022c00f007e 0xfc05880c1005a))))))) (q (q (q (q (q (q (w 0x7ec050402d801e 0x2c4007805909ca 0xb430c803f0046 0xbc45c2402d81ae) (w 0x2c4016841f025e 0x304007803f0046 0x2e12050c147005b 0x107c13a858f004e)) (q (w 0xb406f86450142 0x2e2016c00f0046 0x345432d835d065e 0x4844988457044a) (w 0x36c3098627056e 0x121c194881f021e 0x33c06980d7013e 0x25844f780df0d2a))) (q (q (w 0x28600981eb01d6 0x114050802b1685 0x3cc4768af9001e 0xae04e80230c2a) (w 0x51c3b888e90191 0xb42a7802b04ea 0x4ba015c03f0046 0xb63f880c10486)) (q (w 0xb402680d10249 0x1d9c06080b103d6 0x23b406e8023018e 0xac3b3807501e6) (w 0x13c007803f0046 0x574648822e8057 0x4840a88446805b 0x29406d86550c4e)))) (q (q (q (w 0x258424d80cf008b 0x27c1dc80e90bb2 0x2c4413802d0146 0x3ac45081eb001e) (w 0x8c01f802b0002 0x3e07988ed0216 0xfc00081511079 0x3cc476800f0216)) (q (w 0x8c32e81470056 0x136402486dc801f 0x36c3138121088a 0x28c04f80930286) (w 0x31c0f5803f09ce 0x258400980cf01ae 0x12c007801b01d6 0x6ca015c00f03b2))) (q (q (w 0x48412c820b0032 0x25401986170c4e 0x34c06b80eb12c2 0x16dc1888013019e) (w 0x31c37680490d92 0x8c2da870f0eda 0x3cc476810b007e 0x66007801b0056)) (q (w 0x51a015c0bf0299 0x76405640198032 0xcac3b0803f0046 0x6600780230032) (w 0x6401f802300a1 0x92405983d68033 0x7340e48057182e 0x240411b8b630282))))) (q (q (q (q (w 0x7640ba897909e6 0x8c051858f0056 0x30400c8059001e 0x228406f864501ae) (w 0x4c01f80b101d6 0x16da015c04f028e 0xce01180c112f2 0xe401d82f10ec1)) (q (w 0x1db4019858f1956 0x3043878769007e 0x1bb402486c90742 0xce011841f018e) (w 0x1c94655807f00cd 0x1bb4024803304ea 0xfc01180c7083e 0x13c015800f0032))) (q (q (w 0x7ac04f80448057 0x3ac4b080cf01ae 0x25ba019c0e90bb2 0x4016822f104e) (w 0xb40518032805b 0x126c06b80eb1142 0x13c0f580b10002 0x8c01f80190056)) (q (w 0xc54258402d828e 0x1e406d84bb003e 0x209c3b0815d01b2 0x19143878769083e) (w 0xb243ba80df0d4e 0x2584079861d0162 0x3cc476810b01d6 0x32c3228026803f)))) (q (q (q (w 0x9d42c7801301be 0xac016801f083e 0x64011803f001e 0x1240174019809e) (w 0x1bec07b80230ece 0x1d9c01f87ed018e 0x13c00780190046 0x6615b8102801f)) (q (w 0xefc09580e10365 0x1404282812100c6 0x7bc1888019044e 0xc06686230c1e) (w 0x1e0c051809f0136 0x25843ad87870e26 0x1e242d4802501d6 0x3c01f80230026))) (q (q (w 0x3943ad4003836a 0xc00cc00f0046 0x3cc476810b0026 0x26c03e82b68007) (w 0x1e1a00fc0a3013e 0x963ad803f02a2 0x3c00180010046 0x6600c80128007)) (q (w 0x96011800f0049 0x40ec80431841 0x27bc3c48787004a 0xfc00c800301d6) (w 0x7c4984003801e 0x1bba00cc0eb13de 0x31400fc77f00e2 0x1c4c188801901aa)))))) (q (q (q (q (q (w 0x163c3c5803f0f0e 0x3c011875b0146 0x7bc00180250002 0x3cc476810b001e) (w 0x3ec06a801e8033 0x2ec087810b0e26 0x196c1ae832f0172 0x1e1c389878302de)) (q (w 0x37c34a878b0f02 0x27c01f80f311da 0x9400080a30b1e 0x1d6c00c82250006) (w 0x3c0f78023001e 0x3044bc40198026 0x64024810b046a 0x163c07988ed0006))) (q (q (w 0x1d6c04986cb0146 0x1e1c07b800f0046 0x8c007875b007e 0x312c06c878e803f) (w 0x1bbc3898783028a 0xc3c081d90092 0x23b406f86450032 0x1d6c04986cb01e6)) (q (w 0x3c00f877b0046 0x1d6c01f878701ee 0xe0098023001e 0x874007c5cf0b1d) (w 0x1d6c00180a30052 0x33cc00140198046 0x964808000803f 0x17c00180c30025)))) (q (q (q (w 0xae011875b004f 0x3cc47680270489 0x7e00f802b0046 0x3f4476884d0031) (w 0x3a00cc61901e6 0x8c07f80290146 0x23b40868003022a 0xe00f801901e6)) (q (w 0x141419a8c7f0365 0x2007c0eb12c2 0x14c00040198322 0x9e0eb8000803f) (w 0x2015c18f0001 0x70c000402d83aa 0xce0e08000805f 0x201ccb170001))) (q (q (w 0x2e3c000403b82c6 0x10e0b28000807f 0x2022c16b0001 0x2b3c000404982a6) (w 0x13667d80008097 0x2027c1970001 0x4fc0004051925e 0x1660dd800080a7)) (q (w 0x202fc2410001 0x96c00040638e66 0x1c607c800080cf 0x203ac5910001) (w 0xeec000407990ee 0x1fe323800080fb 0x2042c0850001 0x2f4c0004093840e))))) (q (q (q (q (w 0x1ee0da807a812b 0x2032000c0ef0001 0x944001409b8152 0x27e0f18002813b) (w 0x7600182750039 0x404020801f0251 0x6403882f10002 0x104058806b0006)) (q (w 0x17cc000c00305e2 0xcc02f85f28083 0xdc0d58283005e 0x68c5dc40338006) (w 0x76c1338aad00bf 0x104019c0030066 0xf7416c8c6e80d7 0x204425e82ab094a))) (q (q (w 0x7840bf800f088a 0x3d44f480e30122 0x1c600180eb12c2 0xc844ea801f0101) (w 0x6cc32882d90562 0x5cc07a884b088a 0x2da040c0030056 0x2060408811097a)) (q (w 0xdf41cb81110ee9 0x37c322808100ba 0x130c26286828103 0x82c204848903ca) (w 0x203440d809b02fe 0x1c405580810ee2 0x37c322801b026e 0x3ac4b080f51096)))) (q (q (q (w 0xca42f0408182e6 0x2b9407a89e9088a 0x206c0a280d88123 0x1dc439887ff0f82) (w 0x219406f86450122 0x4dc03880ab01d2 0x1c604081730036 0x5fa040c1df0fd9)) (q (w 0x3ac4b083331a32 0x1ac03881370006 0x9ac00140418082 0x1c604087ee80d7) (w 0xa040c1f50005 0x1b400140198032 0x246131800280db 0xa04dc26d0005))) (q (q (w 0xdc00140a184d2 0xae0158002806f 0xa051c8f50005 0xe400140a593ca) (w 0xfe01f80028073 0xa054c11f0005 0x12c00140ad972e 0x13e02780028097)) (q (w 0xa030c0610005 0xbbc001405980b2 0x2de0e380028167 0xa05cc1fd0005) (w 0x1fc001407580ea 0x216042800280ff 0xa049c0930005 0x2754001406f80de)))))))) (q (q (q (q (q (q (w 0x16e04e805a8007 0x1fc036808b016d 0x9d4057805c8117 0x1c2020c0230082) (w 0x9c03140718666 0x7c4b281ae804f 0x16d43a7877480c7 0x2be3e78986813b)) (q (w 0x4ea05bc0550141 0x2ee00f8435053e 0x8e41c8831700f9 0x2945d78067035e) (w 0x2c3c03b8081015a 0x244015804100fe 0x18c03ec019016e 0x1fbc296800e814b))) (q (q (w 0xf7405e8168801f 0x2a442c8389071e 0x2ebc0398215026a 0x2440158007033a) (w 0x2a600c80df0c8a 0x2a428c87511021 0x3ac0e289610a0a 0x3c0528baf066a)) (q (w 0x5cc020808500fa 0x2440f0802b0032 0x25c5d7400f816e 0x3c036804f004e) (w 0x6401580b70122 0x1f3c025400f8082 0x8c007804100d6 0x7c4d28078801f)))) (q (q (q (w 0xce0308032804f 0x7840bf817300e1 0x1d407589610142 0x26a020c0330162) (w 0x4dc199817f03c2 0x3ac4b080b100ea 0x24a019c0330082 0x2e40ca802d004e)) (q (w 0x17cc0358033006e 0x106096807e8067 0x862019c0550065 0x14427a404b9a56) (w 0x13e01980190f9e 0x1fdc3ef805b0db9 0x82c078876d0e52 0x28c25d81730232))) (q (q (w 0xa0c279803f046e 0x4dc05a801d0036 0x13c042800f0f9e 0x2624012400f8066) (w 0x3c01980850f9e 0x4a007c023009e 0x68415e8391011a 0xd3400180b30336)) (q (w 0x1ac03f81af001e 0x29c03f400380c6 0x6bc01c806b0032 0x23c1eb40138006) (w 0xec024401b8802 0x343c023401d80a6 0x20a019c0f311da 0x3c0198009096e))))) (q (q (q (q (w 0x3c00d809d006e 0x2ebc0758961066a 0xc01c806b0032 0x2241ea40038026) (w 0x2ec045400987fa 0x4035862504ea 0x60078009001a 0x26a004c02b0115)) (q (w 0x24035400d812e 0x2600180610c4a 0x2401b80b90039 0xc40c640138006) (w 0xc13a8013005e 0x145d7800d001e 0xc00080610012 0x940b880948003))) (q (q (w 0x2840408059032a 0x2040a74003806e 0x6bc0018040800b 0x1600280a08007) (w 0x19c1c882cd03cd 0x20403b8b0f032a 0x279c0d7813d0142 0x3c030807f000a)) (q (w 0x282002c02b006e 0x134039400980be 0x1400380090142 0xe01b80610006) (w 0x23b408680650299 0x16cc3f0400581e6 0x2aa004c7df0fce 0x272006c09900ca)))) (q (q (q (w 0x23b402e833b15f2 0x4e075896101e6 0x3c034800d0011 0x1a4004801302e6) (w 0x184001817300fe 0x21a004c001001e 0xea006c05d1956 0xac4163800d1a1e)) (q (w 0x2400f8027063e 0x3c00080f3150a 0x2de401a8982801b 0x7c01784f509e6) (w 0x18400681070b62 0xc01b800f0002 0x10c019861a801b 0x6e01486ec8027))) (q (q (w 0x2bc27a80570089 0xac01b80090f9e 0x26030800d0006 0x1c050803d00e5) (w 0x1840b9804b0026 0xc4014861a800f 0x23b4003802f021a 0x1840b9804b01e6)) (q (w 0x434002801a800f 0x45c08a80f311da 0x340048007016a 0x1ac00780010006) (w 0x320c13a818c8003 0x3c05c8195005a 0x15403580370002 0x23b401080018046)))))) (q (q (w 0xf543b2400381e6 0x269c1ee83350676 0x1dc43b78775089e 0x3ac00186a712c2) (w 0x1bc05081e101be 0x64000853700ba 0xe03580010316 0x25fc0ca804d0141)) (q (w 0x1ac01b80030002 0x1ec000853900aa 0x2c000c05500d6 0x1600880008007) (w 0xc00b80150001 0x23b404f4001800a 0x101e6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h60 h61 h79 h94 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576365 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4146,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1283,Z2358,Z3632⟩,⟨(R Z484 u2 2),(R u96 Z1649 96),Z2636,Z3830⟩,⟨(R Z723 u94 94),(R u40 (R u34 Z1906 34) 40),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z1039,(R Z2193 u59 59),Z3323,Z4056⟩⟩,⟨⟨(R u1 Z104 1),Z1343,(R u63 Z2385 63),Z3699⟩,⟨(R u15 Z530 15),(R u98 Z1732 98),(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),(R u60 Z2978 60),Z3998⟩,⟨Z1076,(R u60 Z2242 60),Z3434,Z4091⟩⟩,⟨⟨(R u65 Z231 65),(R u60 Z1414 60),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3745⟩,⟨Z618,Z1779,Z2757,Z3918⟩,⟨Z917,Z2086,(R u60 Z3085 60),Z4020⟩,⟨Z1156,(R Z2297 u61 61),Z3500,Z4110⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3792⟩,⟨Z653,Z1872,Z2802,Z3936⟩,⟨(R u18 (R u4 Z973 4) 18),(R u34 Z2135 34),(R (R Z3224 u125 125) u128 128),Z4038⟩,⟨Z1235,Z2331,Z3572,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1293 18),Z2363,Z3639⟩,⟨(R Z510 u66 66),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u60 Z2656 60),Z3837⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1936 98),(R u123 Z2941 123),Z3960⟩,⟨Z1053,(R u123 Z2199 123),Z3331,Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3716⟩,⟨Z547,(R u98 Z1739 98),Z2732,Z3874⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 Z2019 40),Z3010,Z4005⟩,⟨(R u82 Z1103 82),Z2256,Z3460,Z4095⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1426 96),Z2512,Z3760⟩,⟨(R u15 Z622 15),Z1791,Z2768,Z3923⟩,⟨Z935,Z2096,(R u60 (R Z3094 u59 59) 60),Z4024⟩,⟨(R (R Z1177 u95 95) u119 119),Z2307,Z3517,Z4115⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2598,Z3801⟩,⟨(R Z665 u79 79),Z1881,(R u40 Z2871 40),Z3942⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),(R u63 Z3235 63),Z4042⟩,⟨Z1247,Z2336,Z3578,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4157,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1303 18),Z2368,Z3649⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1669 1) 34),Z2680,Z3848⟩,⟨(R u96 Z815 96),Z1958,(R u123 Z2953 123),Z3984⟩,⟨Z1064,(R Z2218 u111 111),Z3339,Z4080⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),(R u123 Z1371 123),(R u63 (R u15 Z2402 15) 63),Z3722⟩,⟨(R Z564 u79 79),Z1746,(R (R Z2747 u119 119) u125 125),Z3879⟩,⟨(R u82 Z903 82),(R u40 (R u8 Z2027 8) 40),(R u127 (R u123 Z3055 123) 127),Z4009⟩,⟨(R u82 Z1115 82),(R Z2270 u124 124),Z3465,Z4101⟩⟩,⟨⟨Z342,Z1447,Z2538,Z3765⟩,⟨(R u15 Z631 15),(R u98 Z1827 98),Z2782,Z3928⟩,⟨Z948,Z2112,Z3193,Z4028⟩,⟨(R u96 Z1210 96),(R (R Z2323 u111 111) u125 125),Z3538,Z4119⟩⟩,⟨⟨(R u65 Z447 65),Z1506,(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨Z671,Z1892,(R (R Z2907 u119 119) u128 128),Z3947⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),(R u63 Z3267 63),Z4046⟩,⟨Z1260,Z2342,Z3591,Z4137⟩⟩⟩,⟨⟨⟨⟨Z88,Z4162,Z88,Z88⟩,(R u82 Z1328 82),Z2375,Z3683⟩,⟨Z522,(R u98 (R u65 Z1695 65) 98),(R Z2699 u124 124),Z3860⟩,⟨(R (R Z825 u72 72) u79 79),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u60 Z2966 60),Z3994⟩,⟨Z1071,Z2230,Z3412,Z4085⟩⟩,⟨⟨(R u1 Z212 1),(R u60 Z1398 60),Z2474,Z3737⟩,⟨(R Z612 u68 68),(R Z1769 u36 36),(R (R Z2752 u119 119) u125 125),Z3883⟩,⟨(R u82 Z910 82),Z2067,(R u127 (R u123 Z3062 123) 127),Z4015⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2276,Z3493,Z4105⟩⟩,⟨⟨(R u1 Z411 1),Z1464,(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z638,Z1852,Z2789,Z3932⟩,⟨Z964,(R u34 Z2125 34),(R Z3199 u61 61),Z4033⟩,⟨(R u96 Z1217 96),(R Z2327 u125 125),Z3543,Z4124⟩⟩,⟨⟨Z455,Z1510,(R u123 Z2629 123),Z3823⟩,⟨(R Z718 u94 94),Z1900,Z2912,Z3951⟩,⟨Z1027,Z2172,Z3317,Z4052⟩,⟨Z1273,Z2349,Z3596,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4147,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1285,Z2359,Z3633⟩,⟨Z486,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z2643 u119 119),Z3832⟩,⟨(R u15 Z737 15),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z1044,(R Z2195 u59 59),Z3325,Z4057⟩⟩,⟨⟨(R u65 Z125 65),Z1344,(R u63 Z2388 63),Z3703⟩,⟨(R u15 Z531 15),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 Z2013 40),Z2990,Z3999⟩,⟨(R u18 Z1081 18),Z2250,Z3437,Z4092⟩⟩,⟨⟨(R u65 Z232 65),(R Z1415 u32 32),Z2488,Z3756⟩,⟨(R u15 Z619 15),Z1782,Z2761,Z3920⟩,⟨Z922,Z2088,(R u60 Z3088 60),Z4021⟩,⟨Z1158,(R Z2299 u61 61),Z3503,Z4111⟩⟩,⟨⟨(R u1 Z423 1),Z1490,(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨Z654,Z1874,Z2804,Z3937⟩,⟨(R u18 Z974 18),(R u34 Z2137 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4039⟩,⟨Z1236,Z2332,Z3574,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1296 18),Z2364,Z3641⟩,⟨(R Z511 u66 66),(R u34 (R u1 Z1663 1) 34),(R u60 Z2665 60),Z3839⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R u98 Z1937 98),(R u123 Z2942 123),Z3981⟩,⟨Z1057,(R u123 Z2204 123),Z3333,Z4061⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),Z3718⟩,⟨(R Z560 u79 79),(R u98 Z1740 98),Z2733,Z3875⟩,⟨(R u18 Z894 18),(R u40 (R u8 Z2020 8) 40),(R Z3012 u124 124),Z4006⟩,⟨(R u82 Z1108 82),Z2258,Z3462,Z4096⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1432 96),Z2513,Z3762⟩,⟨Z627,Z1794,Z2776,Z3924⟩,⟨Z937,Z2102,(R u60 (R Z3095 u59 59) 60),Z4025⟩,⟨(R (R Z1179 u95 95) u119 119),Z2309,Z3521,Z4116⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2604,Z3803⟩,⟨(R Z666 u79 79),Z1882,(R (R Z2881 u24 24) u55 55),Z3943⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4043⟩,⟨Z1248,Z2338,Z3579,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1316 82),Z2369,Z3651⟩,⟨(R u15 Z518 15),(R u98 (R u65 Z1689 65) 98),Z2692,Z3854⟩,⟨Z816,(R u40 Z1959 40),(R u123 Z2954 123),Z3985⟩,⟨Z1065,Z2223,Z3341,Z4081⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R u123 Z1376 123),Z2435,Z3724⟩,⟨Z565,Z1763,(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨(R u82 Z906 82),(R u40 (R u8 Z2031 8) 40),(R u127 (R u123 Z3056 123) 127),Z4010⟩,⟨(R Z1126 u94 94),(R Z2272 u124 124),Z3467,Z4102⟩⟩,⟨⟨Z345,Z1452,Z2539,Z3773⟩,⟨(R u15 Z632 15),(R u98 Z1828 98),Z2783,Z3929⟩,⟨Z949,Z2114,Z3194,Z4029⟩,⟨Z1212,(R Z2324 u111 111),Z3539,Z4120⟩⟩,⟨⟨(R u65 Z449 65),Z1507,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨(R (R Z693 u6 6) u16 16),Z1893,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3948⟩,⟨Z1023,(R u98 Z2163 98),(R u63 (R u60 Z3269 60) 63),Z4047⟩,⟨Z1262,Z2343,Z3593,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4164,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u82 Z1329 82),Z2377,Z3684⟩,⟨(R u15 Z524 15),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2700,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2006 u104 104) u111 111),(R u60 Z2968 60),Z3995⟩,⟨Z1072,(R u60 Z2233 60),Z3417,Z4086⟩⟩,⟨⟨(R u1 Z213 1),(R u60 Z1403 60),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3738⟩,⟨(R Z613 u68 68),(R Z1770 u36 36),Z2753,Z3884⟩,⟨(R u82 Z912 82),Z2076,(R u127 (R u123 Z3063 123) 127),Z4016⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2281,Z3495,Z4107⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z650,Z1860,Z2793,Z3933⟩,⟨Z966,(R u34 Z2126 34),(R Z3200 u61 61),Z4034⟩,⟨(R u96 Z1223 96),(R (R Z2328 u111 111) u125 125),Z3553,Z4125⟩⟩,⟨⟨Z459,Z1519,Z2630,Z3826⟩,⟨(R Z720 u94 94),Z1901,Z2921,Z3952⟩,⟨Z1032,Z2174,Z3318,Z4053⟩,⟨Z1274,Z2354,Z3604,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1288,Z2361,Z3635⟩,⟨Z498,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z2647,Z3833⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u40 (R u34 Z1916 34) 40),(R (R Z2938 u59 59) u61 61),Z3957⟩,⟨Z1048,(R Z2196 u59 59),Z3327,Z4058⟩⟩,⟨⟨(R u65 Z126 65),Z1349,(R u63 (R u15 Z2392 15) 63),Z3704⟩,⟨Z542,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z2014 40),Z2997,Z4000⟩,⟨(R u18 Z1083 18),Z2253,Z3452,Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1421 96),Z2499,Z3758⟩,⟨(R u15 Z620 15),Z1789,Z2762,Z3921⟩,⟨Z926,Z2089,(R u60 (R Z3092 u59 59) 60),Z4022⟩,⟨Z1161,(R Z2300 u61 61),Z3505,Z4113⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1494 u94 94) u95 95),(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z663,Z1875,Z2805,Z3939⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4040⟩,⟨Z1239,Z2333,Z3575,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1297 18),Z2365,Z3642⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R Z2670 u36 36),Z3840⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),(R u98 Z1948 98),Z2948,Z3982⟩,⟨Z1058,(R u123 Z2210 123),Z3335,Z4062⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3719⟩,⟨(R Z561 u79 79),(R u98 Z1742 98),Z2736,Z3876⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u8 Z2021 8) 40),(R Z3013 u124 124),Z4007⟩,⟨(R u82 Z1109 82),Z2262,Z3463,Z4097⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u96 Z1437 96),Z2525,Z3763⟩,⟨Z628,Z1795,Z2779,Z3926⟩,⟨Z938,Z2103,(R u60 (R Z3096 u59 59) 60),Z4026⟩,⟨(R (R Z1180 u95 95) u119 119),Z2311,Z3524,Z4117⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1498 u94 94) u125 125),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R Z667 u79 79),Z1886,Z2898,Z3944⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),(R u63 (R u60 Z3265 60) 63),Z4044⟩,⟨Z1251,Z2339,Z3582,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1322 82),Z2370,Z3661⟩,⟨(R u15 Z519 15),(R u98 (R u65 Z1692 65) 98),(R Z2695 u124 124),Z3858⟩,⟨(R u96 Z819 96),(R (R Z1984 u7 7) u55 55),(R Z2963 u125 125),Z3986⟩,⟨Z1069,(R u60 Z2226 60),Z3359,Z4082⟩⟩,⟨⟨Z194,(R Z1388 u95 95),(R u40 Z2446 40),Z3733⟩,⟨(R u4 Z573 4),Z1764,(R Z2749 u119 119),Z3881⟩,⟨(R u82 Z907 82),Z2064,(R u127 (R u123 Z3057 123) 127),Z4011⟩,⟨Z1129,(R Z2273 u124 124),Z3488,Z4103⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1453,Z2541,Z3774⟩,⟨(R u15 Z633 15),(R u98 Z1839 98),Z2787,Z3930⟩,⟨Z950,Z2115,Z3196,Z4030⟩,⟨(R u96 Z1213 96),(R (R Z2325 u111 111) u125 125),Z3540,Z4121⟩⟩,⟨⟨(R u65 Z450 65),Z1508,(R u123 Z2622 123),Z3816⟩,⟨(R (R Z695 u6 6) u16 16),Z1894,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3949⟩,⟨Z1025,Z2166,(R u63 (R u60 Z3270 60) 63),Z4049⟩,⟨Z1267,Z2345,Z3594,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4166,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1337 u94 94),Z2380,Z3686⟩,⟨(R u15 Z525 15),(R u98 Z1730 98),Z2706,Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u60 Z2969 60),Z3996⟩,⟨Z1074,(R u60 Z2235 60),Z3418,Z4088⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),(R u60 Z1404 60),(R (R Z2484 u111 111) u128 128),Z3739⟩,⟨(R Z615 u68 68),Z1777,Z2755,Z3885⟩,⟨(R u82 Z914 82),Z2077,(R (R u123 Z3068 123) u124 124),Z4017⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2285,Z3496,Z4108⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z651,Z1866,Z2794,Z3934⟩,⟨Z967,(R u34 Z2131 34),(R Z3201 u61 61),Z4036⟩,⟨(R u96 Z1226 96),Z2329,Z3559,Z4126⟩⟩,⟨⟨Z471,Z1520,(R u123 Z2634 123),Z3828⟩,⟨(R Z721 u94 94),Z1903,Z2922,Z3953⟩,⟨Z1037,Z2179,Z3319,Z4054⟩,⟨Z1280,Z2356,Z3613,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1290 18),Z2362,Z3637⟩,⟨(R Z509 u66 66),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u60 Z2652 60),Z3835⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),(R u40 (R u34 Z1917 34) 40),(R u123 Z2940 123),Z3958⟩,⟨Z1051,Z2198,Z3328,Z4059⟩⟩,⟨⟨(R u65 Z127 65),Z1355,(R u63 Z2394 63),Z3706⟩,⟨Z546,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u8 Z2015 8) 40),Z2998,Z4002⟩,⟨(R u18 Z1094 18),Z2254,Z3456,Z4094⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1425 96),Z2511,Z3759⟩,⟨(R u15 Z621 15),Z1790,Z2767,Z3922⟩,⟨Z934,Z2091,(R u60 (R Z3093 u59 59) 60),Z4023⟩,⟨Z1167,(R Z2302 u61 61),Z3506,Z4114⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2594,Z3799⟩,⟨Z664,Z1880,Z2859,Z3941⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4041⟩,⟨Z1242,Z2335,Z3577,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1299 18),Z2367,Z3644⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1668 1) 34),Z2679,Z3841⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),(R Z1955 u104 104),(R u123 Z2952 123),Z3983⟩,⟨Z1063,(R u123 Z2212 123),Z3337,Z4064⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R (R Z1367 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3721⟩,⟨(R Z563 u79 79),(R u98 (R Z1745 u66 66) 98),Z2745,Z3877⟩,⟨(R u82 Z901 82),(R u40 Z2025 40),(R Z3015 u124 124),Z4008⟩,⟨(R u82 Z1114 82),Z2267,Z3464,Z4098⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1444 u124 124),Z2537,Z3764⟩,⟨(R u15 Z630 15),Z1796,Z2781,Z3927⟩,⟨Z940,Z2109,Z3177,Z4027⟩,⟨(R (R Z1181 u95 95) u119 119),Z2320,Z3536,Z4118⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R Z668 u79 79),Z1887,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3945⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),(R u63 Z3266 63),Z4045⟩,⟨Z1256,Z2341,Z3589,Z4136⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4161,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1323 82),Z2371,Z3670⟩,⟨Z521,(R u98 (R u65 Z1694 65) 98),(R Z2697 u124 124),Z3859⟩,⟨(R u96 Z822 96),Z1997,Z2965,Z3992⟩,⟨Z1070,(R u60 Z2229 60),Z3363,Z4084⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R Z2458 u16 16),Z3735⟩,⟨(R Z588 u16 16),(R Z1768 u36 36),(R (R Z2750 u119 119) u125 125),Z3882⟩,⟨(R u82 Z909 82),Z2065,(R u127 (R u123 Z3061 123) 127),Z4012⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R Z2274 u124 124),Z3489,Z4104⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1455,(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u15 Z634 15),(R (R Z1850 u68 68) u104 104),Z2788,Z3931⟩,⟨Z960,(R u34 Z2122 34),(R Z3198 u61 61),Z4031⟩,⟨Z1215,(R (R Z2326 u111 111) u125 125),Z3542,Z4123⟩⟩,⟨⟨(R u65 Z452 65),Z1509,(R u123 Z2628 123),Z3817⟩,⟨Z701,Z1898,(R (R Z2911 u104 104) u128 128),Z3950⟩,⟨Z1026,Z2170,(R u63 Z3272 63),Z4051⟩,⟨Z1268,Z2348,Z3595,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,Z2381,Z3697⟩,⟨(R u15 Z529 15),(R u98 Z1731 98),Z2707,Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u60 Z2977 60),Z3997⟩,⟨Z1075,(R u60 Z2239 60),Z3432,Z4090⟩⟩,⟨⟨(R u65 Z225 65),(R u60 Z1410 60),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3741⟩,⟨(R Z617 u68 68),Z1778,Z2756,Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,(R u60 Z3082 60),Z4018⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2294,Z3498,Z4109⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z652,Z1867,Z2799,Z3935⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3220,Z4037⟩,⟨(R Z1231 u72 72),Z2330,Z3560,Z4127⟩⟩,⟨⟨Z472,(R Z1521 u32 32),(R u123 Z2635 123),Z3829⟩,⟨(R Z722 u94 94),Z1905,(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨Z1038,(R Z2191 u59 59),Z3321,Z4055⟩,⟨Z1282,Z2357,Z3620,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
