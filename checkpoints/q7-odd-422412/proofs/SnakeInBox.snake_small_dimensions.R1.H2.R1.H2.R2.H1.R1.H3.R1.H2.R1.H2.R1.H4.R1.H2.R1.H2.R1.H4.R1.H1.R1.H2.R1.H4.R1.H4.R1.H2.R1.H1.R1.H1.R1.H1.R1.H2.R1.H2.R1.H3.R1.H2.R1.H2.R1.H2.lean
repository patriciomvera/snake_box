import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2577650 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 126458467762266) (lf 548871) (lf 548871)) (lf 133602945179827) (lf 12617969311018801217558) (lf 3408183)) (node (lf 14161240211) (lf 12550824107) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 1417385) (lf 8486466157489772093634) (lf 15772442827) (lf 827416)) (node (lf 8633913991695816810658) (lf 62127843434569) (lf 1693419988130267224) (lf 136351119769646))) (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (lf 12148170901) (lf 66526426882073) (lf 3522881)) (node (lf 47832446984211) (lf 12685099188) (lf 1892455) (lf 3424633)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 1080994218402152620) (lf 14630469660)) (node (lf 15906218155) (lf 63228026200147) (lf 7852630109) (lf 113262180548666))) (node (node (lf 352267) (lf 101167352135846) (lf 12765561280206010400794) (lf 3490127)) (node (lf 10330573028832560971784) (lf 1663171) (lf 66527500755017) (lf 3473791)) (node (lf 3288670247) (lf 120410416439435) (lf 1990771) (lf 1597603)) (node (lf 11812593834) (lf 133605092909203) (lf 3514795) (lf 1876035))) (node (node (lf 3154255879) (lf 66524279021593) (lf 6241820701) (lf 3342687)) (node (lf 10478164998020038557708) (lf 1630279) (lf 9150666052579048063176) (lf 15435874320)) (node (lf 58827026571307) (lf 14832771277) (lf 7852679253) (lf 16241680498)) (node (lf 131953275027628) (lf 14295916693) (lf 3260711) (lf 15369617486)))) (node (node (node (node (lf 1138823) (lf 136354072559706) (lf 1138823) (lf 1138823)) (lf 133602945163411) (lf 119311441748119) (lf 3522871)) (node (lf 15944596496403) (lf 1548349) (lf 8634112179769926238370) (lf 3441009)) (node (lf 1876141) (lf 8486466157489704943750) (lf 1941613) (lf 16107044888)) (node (lf 1417261) (lf 62127843385361) (lf 136904835801273) (lf 113261912113206))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 16443220149) (lf 136903762043093) (lf 3227973)) (node (lf 118209782145171) (lf 175925887434800) (lf 1612345298024710182) (lf 3187075)) (node (lf 127005338443943) (lf 1663051) (lf 62129722695729) (lf 15704342556)) (node (lf 15906349229) (lf 63228026183699) (lf 208914994790460) (lf 15369453626))) (node (node (lf 13624369291) (lf 1515577) (lf 121510733439131) (lf 3391829)) (node (lf 32437539397643) (lf 630857) (lf 66528037642281) (lf 229392)) (node (lf 7046832169) (lf 8634058123378647646346) (lf 1666395641519816786) (lf 14630469667)) (node (lf 3288719405) (lf 8929206034056095482002) (lf 3457297) (lf 15436636262))) (node (node (lf 10035389090457605734408) (lf 136351858475188) (lf 121510666338508) (lf 3342691)) (node (lf 352291) (lf 47834057990151) (lf 9150666052578913616040) (lf 16643981328)) (node (lf 58827026554891) (lf 15906480269) (lf 66528305913909) (lf 102266258800686)) (node (lf 32439284441139) (lf 14832803989) (lf 3244331) (lf 133054732320846)))) (node (node (node (node (lf 1204363) (lf 16108003440) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 118761685926038) (lf 3506491)) (node (lf 12080816274) (lf 499771) (lf 827491) (lf 3359091)) (node (lf 30239724216359) (lf 7047028807) (lf 7315742797) (lf 1335324)) (node (lf 7315234859) (lf 132505178595529) (lf 136904768684216) (lf 15369420854))) (node (node (lf 13745036271623) (lf 1396146674501828646) (lf 16711885013) (lf 3211591)) (node (lf 118209782145159) (lf 21475295280) (lf 127558852821190) (lf 3416479)) (node (lf 127005875364007) (lf 58829979607051) (lf 1657386792259289136) (lf 11677319203)) (node (lf 26941189349415) (lf 120410953392339) (lf 3162371) (lf 133053390143546))) (node (node (lf 15944059559947) (lf 8120639543) (lf 14698569883) (lf 3473751)) (node (lf 14698111123) (lf 1745091) (lf 108807751488355205353373736) (lf 12482723856)) (node (lf 11879653543) (lf 7315497035) (lf 16443662547) (lf 1876131)) (node (lf 3288702993) (lf 6241853525) (lf 3522845) (lf 16107724912))) (node (node (lf 3422773267) (lf 32439015923739) (lf 1576312102422495310) (lf 3457383)) (node (lf 1400995) (lf 118211393167559) (lf 1630362445917470794) (lf 11677319192)) (node (lf 90068884532266470469812234) (lf 12322848423588720623686) (lf 134706483601589) (lf 117659421818926)) (node (lf 32439284424723) (lf 52232775721043) (lf 3457327) (lf 15369683030)))) (node (node (node (node (lf 1597587) (lf 16644874360) (lf 1597587) (lf 1597587)) (lf 4094107701) (lf 66526426882133) (lf 3408193)) (node (lf 47830433718291) (lf 499765) (lf 1876195) (lf 3342709)) (node (lf 30239724199943) (lf 99135754527527676485877768) (lf 62129722466349) (lf 548892)) (node (lf 7315234829) (lf 1080978823360118984) (lf 1925339) (lf 133053121708086))) (node (node (lf 13423149193) (lf 101717107957927) (lf 52233044189267) (lf 3342667)) (node (lf 48929945329673) (lf 614467) (lf 1908841) (lf 3359103)) (node (lf 8486285992611741450374) (lf 129206509478091) (lf 132506990739632) (lf 12482723875)) (node (lf 97318524510375) (lf 120410819158163) (lf 3326211) (lf 14362001475))) (node (node (lf 13691363466) (lf 66524279119897) (lf 6241869909) (lf 3391835)) (node (lf 981886983751221386) (lf 1745101) (lf 136904835915977) (lf 14362001424)) (node (lf 15637815465) (lf 7315496973) (lf 2007157) (lf 15704809578)) (node (lf 7583703057) (lf 102762974726248130400632852) (lf 3309861) (lf 16644595832))) (node (node (lf 10403111059) (lf 1414162721943142426) (lf 1777873) (lf 3342697)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 15906726115) (lf 1597464)) (node (lf 102815948431499) (lf 13960339658) (lf 1117027413064843444) (lf 126455514972206)) (node (lf 92484965266054652776169490) (lf 52232641470535) (lf 3309875) (lf 133055269191766))))) (node (node (node (node (node (lf 155659) (lf 128657491050586) (lf 155659) (lf 155659)) (lf 102816485367955) (lf 12617996333166656798742) (lf 3424567)) (node (lf 14161436819) (lf 12550824091) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 1482921) (lf 7896134315035445444742) (lf 15772442795) (lf 1875992)) (node (lf 8633859947400709554314) (lf 44535523123217) (lf 1693419988130267192) (lf 102266795671606))) (node (node (node (lf 2617434119) (lf 131957099724906) (lf 2617434119) (lf 2617434119)) (lf 16443154611) (lf 66526426865689) (lf 3547567)) (node (lf 47832446984199) (lf 12685099180) (lf 1612345848116297798) (lf 3449251)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 1067481769849749676) (lf 827420)) (node (lf 12685025453) (lf 63228026216531) (lf 7852630077) (lf 117660227125306))) (node (node (lf 2885902347) (lf 101167352135830) (lf 12765570287405265141786) (lf 3162451)) (node (lf 1269787) (lf 1728707) (lf 66527500754985) (lf 3506559)) (node (lf 3825541159) (lf 129206509461643) (lf 64329148555347) (lf 13825761358)) (node (lf 11812593830) (lf 8043744303020015894674) (lf 3547567) (lf 1597541))) (node (node (lf 5301739527) (lf 136901614297269) (lf 6241755165) (lf 3514795)) (node (lf 1269911) (lf 47834058006599) (lf 9150666052579048063144) (lf 15704342544)) (node (lf 58827831877675) (lf 15906513101) (lf 7852679221) (lf 16643981347)) (node (lf 131953275027624) (lf 14832836821) (lf 3309863) (lf 126457662455886)))) (node (node (node (node (lf 1204359) (lf 15436914790) (lf 1204359) (lf 1204359)) (lf 6863008549520194945170) (lf 119311441649815) (lf 3359035)) (node (lf 46732801122323) (lf 4094124085) (lf 8929260084949279064226) (lf 3457393)) (node (lf 1876149) (lf 1646665) (lf 7584194667) (lf 16241279000)) (node (lf 3288703019) (lf 14027448525) (lf 136905574121688) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 9002857885867424759956) (lf 14564384969) (lf 3260741)) (node (lf 12282159239) (lf 175925887434800) (lf 128108608643271) (lf 3219847)) (node (lf 100616656707719) (lf 50033081294923) (lf 1657386792527921232) (lf 16107044892)) (node (lf 15906218125) (lf 102157552558725185994768402) (lf 208914994659388) (lf 126456320278586))) (node (node (lf 13624500363) (lf 3825655861) (lf 14832853195) (lf 3359063)) (node (lf 50029725442059) (lf 11953940565911115726914) (lf 62129453998121) (lf 1335312)) (node (lf 7046897705) (lf 1679437) (lf 1666395641519816754) (lf 14631067738)) (node (lf 3288719401) (lf 1744981) (lf 3424537) (lf 15704342595))) (node (node (lf 1204243) (lf 136351858475176) (lf 6376087639) (lf 3359079)) (node (lf 417827) (lf 56630151012359) (lf 1925227) (lf 229400)) (node (lf 58827831861259) (lf 1695823) (lf 112434528969722038816768052) (lf 11677491246)) (node (lf 63225610018867) (lf 16443416725) (lf 3309867) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 16241279077) (lf 1335435) (lf 1335435)) (lf 3825639475) (lf 118761685827734) (lf 3522875)) (node (lf 14228299922) (lf 4094124085) (lf 860261) (lf 3391859)) (node (lf 56628003282983) (lf 5973352521) (lf 7315742765) (lf 11677319196)) (node (lf 4094042157) (lf 16174948559) (lf 1990891) (lf 126456051843126))) (node (node (lf 22541666230281) (lf 1396146674501828630) (lf 16711885001) (lf 3342663)) (node (lf 963870385950048390) (lf 175925887434800) (lf 127558852821158) (lf 3441021)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 132507057856689) (lf 11678277678)) (node (lf 3288719403) (lf 133605092925651) (lf 3187075) (lf 136351925076026))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 14698504347) (lf 3490135)) (node (lf 12550627467) (lf 1679561) (lf 136905372803303) (lf 548880)) (node (lf 12416524455) (lf 6241787981) (lf 16309313715) (lf 15435874339)) (node (lf 7583703085) (lf 5973385237) (lf 3178789) (lf 16241279043))) (node (node (lf 5570256915) (lf 1414163272303001642) (lf 14832836817) (lf 3506535)) (node (lf 1466531) (lf 127007486189767) (lf 1630362445917470762) (lf 12214255640)) (node (lf 102816082665643) (lf 114912858300615) (lf 136905641074869) (lf 119858445107246)) (node (lf 63225878470707) (lf 48934106587207) (lf 3522863) (lf 126458199326806)))) (node (node (node (node (lf 873787397950750854) (lf 128658296356966) (lf 873787397950750854) (lf 873787397950750854)) (lf 7852204085) (lf 48934106603545) (lf 3440961)) (node (lf 30238247673863) (lf 4094009373) (lf 1908965) (lf 3252619)) (node (lf 56628540203047) (lf 14027399367) (lf 110016382146554406048989228) (lf 1597468)) (node (lf 90673421238059478307651596) (lf 1728595) (lf 1925307) (lf 136351656640566))) (node (node (lf 1138699) (lf 101717107957911) (lf 12765570287955625001034) (lf 3359055)) (node (lf 10330428896601853558792) (lf 680003) (lf 66528037642343) (lf 3383707)) (node (lf 8486322021408760414342) (lf 113813212455051) (lf 132506990543024) (lf 12483584058)) (node (lf 96768768688294) (lf 133604958691475) (lf 3350935) (lf 14362894422))) (node (node (lf 13691617421) (lf 3825541145) (lf 51133398294557) (lf 3490139)) (node (lf 51129237069845) (lf 1876173) (lf 136904835915945) (lf 14630469648)) (node (lf 15637881001) (lf 14027432139) (lf 8121131123) (lf 16107044899)) (node (lf 132503030849709) (lf 14564368595) (lf 3326245) (lf 117661569302606))) (node (node (lf 12013723795) (lf 12685107379) (lf 14765719760) (lf 3359083)) (node (lf 1384611) (lf 118211393151111) (lf 15906726091) (lf 13825064984)) (node (lf 102816082649227) (lf 13960339654) (lf 2039929) (lf 128654538260526)) (node (lf 92487031301390908245950482) (lf 52232641470487) (lf 3326259) (lf 136353804124246))))) (node (node (node (node (node (lf 548883) (lf 131956025983066) (lf 548883) (lf 548883)) (lf 102816619585683) (lf 12617996332616565440534) (lf 3473719)) (node (lf 7748434236364146507923) (lf 12550758555) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 1876137) (lf 8486430125394151096454) (lf 15772246187) (lf 15435874328)) (node (lf 8633913990596238000266) (lf 62127843434513) (lf 1693419988130136120) (lf 12214362166))) (node (node (node (lf 4765048839) (lf 133056611369066) (lf 4765048839) (lf 4765048839)) (lf 12685090997) (lf 66526426767385) (lf 3178821)) (node (lf 12282159251) (lf 12685050028) (lf 1612345848116297766) (lf 3473785)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 1080994217999302828) (lf 1875996)) (node (lf 11879686285) (lf 50033618214931) (lf 7315628093) (lf 119859250413626))) (node (node (lf 5033517067) (lf 101167352037526) (lf 121510733439179) (lf 3277139)) (node (lf 32437539397651) (lf 1859779) (lf 57731273269289) (lf 3539327)) (node (lf 7046766631) (lf 8634058124478226456770) (lf 64329148555315) (lf 14362001443)) (node (lf 11745444006) (lf 8929188018558074372242) (lf 3383707) (lf 1876163))) (node (node (lf 5301985297) (lf 136901614297257) (lf 14832853205) (lf 3162467)) (node (lf 1261718) (lf 56630151028807) (lf 8855486620552901755048) (lf 16107044880)) (node (lf 32438747488267) (lf 15906611405) (lf 8121131093) (lf 16644333688)) (node (lf 131953275011240) (lf 16443449557) (lf 3424553) (lf 128656685744206)))) (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 8929043885775664726162) (lf 118211661586583) (lf 3391803)) (node (lf 29139004497941) (lf 4094124077) (lf 8929278099347788546210) (lf 3482023)) (node (lf 1026919682631073954) (lf 5436416071) (lf 62129722712141) (lf 16643981336)) (node (lf 4094009387) (lf 132505178595533) (lf 136905574121656) (lf 119858981978166))) (node (node (node (lf 13356032135) (lf 136355683172466) (lf 13356032135) (lf 13356032135)) (lf 1499191) (lf 16711885015) (lf 3293509)) (node (lf 14429642887) (lf 21475328056) (lf 128108608643239) (lf 3375485)) (node (lf 127005875314855) (lf 58829979639883) (lf 1657386792527921200) (lf 16241279004)) (node (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 208914457788476) (lf 128655343566906))) (node (node (lf 909820593553113227) (lf 3825655849) (lf 121510733373595) (lf 3408215)) (node (lf 50031738724379) (lf 1646787) (lf 108807456308923179341512744) (lf 11677319184)) (node (lf 7046766601) (lf 5436448843) (lf 1666395641519685682) (lf 1876003)) (node (lf 3288719377) (lf 6241820755) (lf 3375389) (lf 15705071722))) (node (node (lf 1812127763) (lf 136351858458792) (lf 6376087631) (lf 3408231)) (node (lf 811043) (lf 56630687883271) (lf 59930565173291) (lf 286744)) (node (lf 90067113590792198824411146) (lf 52232238784587) (lf 136905641320661) (lf 13087653934)) (node (lf 32439150206995) (lf 9003002018649834406036) (lf 3391789) (lf 119861129461846)))) (node (node (node (node (lf 1597579) (lf 16242221170) (lf 1597579) (lf 1597579)) (lf 4094074931) (lf 118211594469526) (lf 3350935)) (node (lf 1237015) (lf 4094124061) (lf 893029) (lf 3424627)) (node (lf 30239321546759) (lf 7047094345) (lf 7584194637) (lf 12214255644)) (node (lf 7315267629) (lf 16174948557) (lf 1990875) (lf 128655075131446))) (node (node (lf 40133852274697) (lf 1396146674501730326) (lf 1117012018962530504) (lf 3490121)) (node (lf 48929945346069) (lf 1597507) (lf 127558852591782) (lf 3473789)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 132506789224625) (lf 12214255651)) (node (lf 3288719399) (lf 118211795902611) (lf 3195139) (lf 13825065027))) (node (node (lf 42333143965709) (lf 3825639449) (lf 990912328639266970) (lf 3539287)) (node (lf 14698111115) (lf 1745097) (lf 132506789404873) (lf 1597456)) (node (lf 15637749927) (lf 7315529805) (lf 16309182643) (lf 15436374118)) (node (lf 3288670225) (lf 7852499029) (lf 3195173) (lf 16241942642))) (node (node (lf 5570453523) (lf 1414163272303001626) (lf 1810649) (lf 3211625)) (node (lf 1859747) (lf 113812943986823) (lf 1630362445917274154) (lf 12482723864)) (node (lf 96218878664843) (lf 114363102478534) (lf 1117027414004498644) (lf 11677769774)) (node (lf 63225610002451) (lf 52232775721031) (lf 3162419) (lf 128657222615126)))) (node (node (node (node (lf 1105927) (lf 131956831289446) (lf 1105927) (lf 1105927)) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3473729)) (node (lf 47830433718279) (lf 499757) (lf 1941733) (lf 3375481)) (node (lf 56628003266567) (lf 14564270279) (lf 132507057873101) (lf 13825064988)) (node (lf 11879686315) (lf 50033618231379) (lf 1794235) (lf 12482797626))) (node (node (lf 2885787659) (lf 101717107859607) (lf 12765570287955625000986) (lf 3408207)) (node (lf 10330573028832560988180) (lf 811075) (lf 62129454243913) (lf 3408255)) (node (lf 8486322024707295297670) (lf 120410282221707) (lf 132506722107568) (lf 548899)) (node (lf 96768768688294) (lf 133605361377491) (lf 3449251) (lf 14630469699))) (node (node (lf 3154255883) (lf 8120639529) (lf 6241869901) (lf 3539291)) (node (lf 10478164998020038606868) (lf 1876181) (lf 136905372803273) (lf 827408)) (node (lf 1400875) (lf 14832738507) (lf 66528306159701) (lf 16107462768)) (node (lf 132503030849705) (lf 14832804051) (lf 3162407) (lf 119860592590926))) (node (node (lf 14161207443) (lf 12685107371) (lf 1859683) (lf 3391851)) (node (lf 1417379) (lf 127007486173319) (lf 15906726059) (lf 14362001432)) (node (lf 129205167055019) (lf 13893189830) (lf 66528306077785) (lf 131953073193006)) (node (lf 102816619602099) (lf 12617996333166656897094) (lf 3391797) (lf 14630559834))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055537627226) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133603213631667) (lf 119311441748167) (lf 3506487)) (node (lf 1220629) (lf 846779546229620890) (lf 133606435250403) (lf 3408241)) (node (lf 1482925) (lf 8486466154191170060422) (lf 1062978719843958954) (lf 15704342552)) (node (lf 8633913991695749628042) (lf 62127843418129) (lf 1693419987324829752) (lf 13087719478))) (node (node (node (lf 10134560903) (lf 136355146301546) (lf 10134560903) (lf 10134560903)) (lf 16443187381) (lf 14564384981) (lf 3195205)) (node (lf 14429642899) (lf 4094107697) (lf 1612345848116068390) (lf 3539321)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 1974385) (lf 15435874332)) (node (lf 15906250925) (lf 63227757748243) (lf 208914994790492) (lf 12483076154))) (node (node (lf 11476885643) (lf 100617260679318) (lf 14832853203) (lf 3293523)) (node (lf 50029725442067) (lf 598083) (lf 66528037642313) (lf 196624)) (node (lf 3825606697) (lf 8634004080183119200394) (lf 64329148424243) (lf 14362632278)) (node (lf 1450033) (lf 8929206032956583854226) (lf 3326221) (lf 15435874371))) (node (node (lf 5435957261) (lf 101717040857256) (lf 14832853197) (lf 3309923)) (node (lf 319523) (lf 56630687948871) (lf 9150634525732254580904) (lf 16241278992)) (node (lf 58827831894059) (lf 14832738445) (lf 8121131061) (lf 100067235512366)) (node (lf 1466419) (lf 16443482325) (lf 3162411) (lf 131955220676686)))) (node (node (node (node (lf 1597575) (lf 16107044965) (lf 1597575) (lf 1597575)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3473723)) (node (lf 46731190542357) (lf 4094124061) (lf 1876069) (lf 3539313)) (node (lf 1368103) (lf 5973286983) (lf 62129722712109) (lf 286748)) (node (lf 3020251149) (lf 14027448521) (lf 136905573990584) (lf 12214640694))) (node (node (lf 891803995751907463) (lf 31339772796967) (lf 136903762043081) (lf 3342661)) (node (lf 14429905047) (lf 21475328048) (lf 128108608413863) (lf 3391869)) (node (lf 100617059360903) (lf 50033081278475) (lf 1657386792527724592) (lf 16643981340)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 3129438) (lf 131953878499386))) (node (node (lf 1155085) (lf 3825655833) (lf 14698569931) (lf 3424599)) (node (lf 12550627475) (lf 1679555) (lf 108807751456828358694338600) (lf 12214255632)) (node (lf 89464347826477860678582280) (lf 6241755211) (lf 1666395090623021106) (lf 1335397)) (node (lf 7583703087) (lf 7852433491) (lf 3391773) (lf 16107044931))) (node (node (lf 3422740499) (lf 1531963) (lf 6376054863) (lf 3424615)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 59930564976683) (lf 1335320)) (node (lf 90068884478223274941366282) (lf 6375989319) (lf 136905641320629) (lf 113261375242286)) (node (lf 63225878454323) (lf 1761367) (lf 3359023) (lf 14362124374)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 7852171315) (lf 1777753) (lf 3375425)) (node (lf 30238247673875) (lf 4094074909) (lf 958565) (lf 3506547)) (node (lf 56628540153895) (lf 7047028745) (lf 7584194605) (lf 12482723868)) (node (lf 7315365933) (lf 16174948553) (lf 1990843) (lf 131953610063926))) (node (node (lf 11275411590) (lf 1396146124410372118) (lf 1794139) (lf 3260747)) (node (lf 48932092846103) (lf 581699) (lf 127008761233574) (lf 3539325)) (node (lf 6715398561535624495238) (lf 120410416455883) (lf 132506990739664) (lf 12215148598)) (node (lf 1360113478899417126) (lf 133605361361107) (lf 3293443) (lf 13826023502))) (node (node (lf 9887797121270329483274) (lf 8120639541) (lf 1810525) (lf 3359067)) (node (lf 14698373275) (lf 1876169) (lf 132506789404841) (lf 13825064976)) (node (lf 12416589993) (lf 7315628109) (lf 1099011914909499570) (lf 15704342563)) (node (lf 7583703081) (lf 7852433429) (lf 3227941) (lf 16643981379))) (node (node (lf 10134659219) (lf 1414163272302936090) (lf 1810641) (lf 3309929)) (node (lf 434217) (lf 127008023060679) (lf 1630361895557480490) (lf 548888)) (node (lf 129204361732267) (lf 114363102478534) (lf 1103514964915290292) (lf 15369355310)) (node (lf 63225878437907) (lf 52232775720983) (lf 3277107) (lf 131955757547606)))) (node (node (node (node (lf 188423) (lf 133056342933606) (lf 188423) (lf 188423)) (lf 12416622771) (lf 48934106505241) (lf 3506497)) (node (lf 47832447000599) (lf 499741) (lf 2007269) (lf 3408249)) (node (lf 56628540137479) (lf 15638012103) (lf 132507057627309) (lf 14362001436)) (node (lf 12684992683) (lf 63227757764691) (lf 133056612221114) (lf 13087752250))) (node (node (lf 221195) (lf 100617327796375) (lf 12765570287955624935450) (lf 3457359)) (node (lf 10330573028832560988168) (lf 1630403) (lf 62129454243881) (lf 3441023)) (node (lf 1384489) (lf 129207314800843) (lf 1085497268139327664) (lf 1335363)) (node (lf 96768768688294) (lf 120410953375891) (lf 3482023) (lf 14631329882))) (node (node (lf 5301739531) (lf 8120639513) (lf 6241869853) (lf 3318163)) (node (lf 10478164998020038606860) (lf 1026937276964864194) (lf 136905372803241) (lf 1875984)) (node (lf 32438747504683) (lf 15906480331) (lf 66528306159669) (lf 16241279011)) (node (lf 97318457409704) (lf 16443416787) (lf 3211559) (lf 13825253454))) (node (node (lf 12013756563) (lf 102816351084699) (lf 63229100089443) (lf 3457387)) (node (lf 1482915) (lf 127008023044231) (lf 130307900137643) (lf 14630469656)) (node (lf 129204361715851) (lf 1712209) (lf 66527500640313) (lf 133052584837166)) (node (lf 100617462112403) (lf 12617996333166656897046) (lf 3359031) (lf 15369715802))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b32417c3bd081d 0x128a418c1d9039e 0x1292419c2b7057a 0xb7a41ac0e701da) (w 0xc6c1bc48378642 0x20c4298483986fa 0x19ae35d866a9077 0x1aec30b483d8c2e)) (q (w 0x18862e18620907f 0x186c420c6a30d41 0x1a8435186889087 0x211e0ec82b0908b) (w 0x17ba424c32306f5 0x12ec2c0484b8d76 0x171435c85ae909b 0x214635d869c909f))) (q (q (w 0x1a72429c6bb0d71 0x12ec42684a30cd6 0x215e35d860a90ab 0x3e4316865f0bb1) (w 0x16fc33848598596 0x1a7242ec4a910b7 0x217e2d7885390a6 0x1a742c14861909a)) (q (w 0x17be41f85ee90c7 0x90a428c8510bfd 0x55427448658492 0x21a61ad883690cf) (w 0xd6c1bd486b86f6 0x21be35d868490db 0x5f40e248718d72 0x21d608d81b690e7)))) (q (q (q (w 0x21de0db884b0d09 0x16ba43cc1cf0561 0x170c362487b8d86 0xa3c395487d8b5e) (w 0x2206170837a90ff 0xdf2441c10f048d 0x12ec41d486b90d6 0x22162bf85309077)) (q (w 0x7ec2e986a90be9 0x2bc07245f581f2 0x22261288230910f 0x222e18f84af09cd) (w 0x15e2446c2910555 0x17bc446488f844e 0x224e0e78891836e 0x225629e83630a71))) (q (q (w 0x12ec2c388450a59 0x76c29c48458a16 0x225e284850b100a 0x82a44cc1db0381) (w 0x215c30b489b843e 0x227e09884b2913b 0x22863dd87470035 0x1902451c68d0c7d)) (q (w 0x16f430146418cc6 0x1abc35886188c07 0x195a453c2af114b 0x170430846578d76) (w 0x1836358860c8b83 0x6a2e0c5c10cb5 0x1ab23a5c7bf0e96 0x1cec00d48a98cae))))) (q (q (q (q (w 0xe3c16f473b8f3e 0x22b617c83749157 0x16ba455c4671155 0x21f430446bf8d7e) (w 0x11b423787ec90fb 0x17c62df85f0915f 0x1e32458c38b05bd 0x1ffa459c78b08d6)) (q (w 0x6a45ac7f108d6 0x1aec2ff47518ea2 0x22de42185848bff 0x8d445cc5ff0c2d) (w 0x193e351864e9177 0x6a45ec6bb0c95 0x1b0239bc7870e6e 0x170c2f948bf8d1a))) (q (q (w 0x23060ba81c08be7 0x1e2c461c2510ff5 0x231e0988246918b 0x432464c6b10d5d) (w 0x20fc32548cb82aa 0x1fc43a3810c8c97 0x233631282ca8e8f 0x16ee07c85bb0bb5)) (q (w 0x232a2edc17b0389 0x163c2c8849f0ade 0x35c07248cb81de 0x23461df8410919f) (w 0x234e07780f3048d 0x35c06980cf0e95 0x235e06980e491ab 0x236615f82c30829)))) (q (q (q (w 0x70a46dc0d10035 0x1ac432c48dd8262 0x237e17c837a8cb3 0x1fca470c2f106f5) (w 0xc1a471c7f709a6 0x4c425a48e5857e 0x23a609881c491cf 0xdec1bc83070096)) (q (w 0x207c1d18800860f 0xabc41f86b891d7 0x23b614f883f8b5e 0x23be3d5828f0e4d) (w 0x23c6396828f0f61 0x1ca2479c29f0e25 0x12ec25348f5853e 0x1ccc3b6801a91ef))) (q (q (w 0x2364469801a8e67 0x1edc3a1801a91a7 0x23e60bd81c08e87 0x4e247dc3b50821) (w 0xc8c273413981de 0x1b0a47ec53b0a72 0x127c2c646c38cc6 0x81412148ff8936)) (q (w 0x240e2df868a9203 0x241624e83630a49 0x1a7433dc6bb0cf5 0xa540b38276920f) (w 0x9ac08182689213 0x9ae0e682b084d3 0x1a52485c1c70385 0x1aec34846958d46)))))) (q (q (q (q (q (w 0x243617d837a8d23 0xab2487c15703bd 0x244e2d58911914a 0x1a1248ac8a50b55) (w 0x16f435949178d22 0x148a2dec6a10b56 0x232434f46a1893a 0x70234fc5830b4e)) (q (w 0x185c156491982e6 0x247644e82749237 0x1aa42d8491f855a 0x3e400385d31243) (w 0x5a60b081691247 0x1a72492c6b10d25 0x1ac433649278d22 0xa7c15746938d26))) (q (q (w 0x16cc2d880069253 0x16ce18d88e48b63 0xdea495c8c90d0d 0x15642d4492d8056) (w 0x24c62ad854c925f 0x214611a88510b0d 0x16ce1be85b306f1 0x227415749338682)) (q (w 0x24de0ce8184926b 0x24e612782510e19 0xab444ec89d04ed 0x1e0249ec2911277) (w 0xb7a49fc7b302ce 0x170c30949418722 0x184e2ad85aa8b87 0x3924a1c2950b55)))) (q (q (q (w 0x2540724945814e 0x3d424c848a928f 0x25261a1837c8917 0x714305815d04ed) (w 0xcfc1be45c58b8a 0x252e12882b08c17 0x18ea4a6c4bb0b0d 0x16fc30e463b90de)) (q (w 0x21be147891e8b7f 0x1a2a48fc17d0381 0x1a2e15885bf8b7e 0x153a4a7c1f310dd) (w 0x22e4119495183e6 0x19fa4aac2ad12a7 0x255e307867f8d1a 0x67e0cf81a30381))) (q (q (w 0x9d24acc1510381 0x1ac433e495b83e6 0x13ca4aec6010cfb 0xf124abc27712ae) (w 0xe441bd495f87be 0x258e2e1827292c3 0x190a4b2c5090a6d 0x259e31286438d52)) (q (w 0x128a4b4c2cb0756 0x1f6446d496b8972 0x119445548db9012 0x25b61c9847a9157) (w 0x25be3be81cd0dc9 0x25ba4b8c4210b0d 0x25ba4b9c1af039e 0x43c11a496f9062))))) (q (q (q (q (w 0x25de28585ac92eb 0x1a121dcc3b908a9 0xbcc1bd4979917a 0x25f601480e492f7) (w 0x1044178842705bd 0x1fc072497f882a 0x10ac17884129303 0x11ec1b984129307)) (q (w 0x25fc16f83db07ba 0x142c29749859306 0x19be351866e930f 0xb7a4c4c2f906f9) (w 0x119423d498b88ce 0xa40168414931b 0x26461f182de931f 0x104a4c9c02d06ed))) (q (q (w 0x3924cac029005a 0x3440724997881a 0x266e191847a9333 0x139a4cec10703c9) (w 0x267e29b853b02b2 0x2686213842b05bd 0xb7a4d1c2fb0829 0x11ec209835b0636)) (q (w 0x269e21982de934b 0x9b24d4c1e7048d 0x268420949ab8202 0x26be22880e4935b) (w 0xf7416f49b1882a 0x164411385769367 0x11944c549b58b16 0x26de21085849317)))) (q (q (q (w 0x7860f1810103c1 0xde20f1c44506ed 0x15642c544458092 0x12e42c849b98972) (w 0x13924dec2491377 0x26fe2c5858f02b6 0x7940ab81590b21 0x27060e181c502ea)) (q (w 0x13d24e1c17f0389 0xc741bd49c58cfe 0x22c61c788b0938f 0xdd24e4c2bf06f9) (w 0x11ac45049cb8726 0x54c09c49cd8e96 0x6a4e7c2470486 0x2722377c6f90dde))) (q (q (w 0x11b43ff49c98582 0x248431249d18fc2 0xc4312c2cb000e 0x2fc0478089006a) (w 0x7c44914921817a 0x11b440449d383d2 0x3ec00d49d58fd6 0x1d2c236874281f7)) (q (w 0x27661cb82de93af 0x276e2c5849f1369 0x27763c6846d0f11 0x1bfa4abc16712ad) (w 0x91a4efc6fb08da 0x11ac3ed49e1840e 0x9024f1c8af0fba 0x11bc3f049e58492))))))) (q (q (q (q (q (q (w 0x11bc45049e78fe2 0x11bc3db49e98e86 0x11bc3fa49eb8f76 0x11bc36b49ed8fca) (w 0x17449049ef8db2 0x1dbc237877093e3 0x1fdc23787e693e7 0x1e8c23587a493eb)) (q (w 0x1fb4066871e93ef 0x1fcc235880093f3 0x1dc4235877293f7 0x1bf423586fe93fb) (w 0x1d9c12786f093ff 0x142c22f85ac9403 0x1fdc23588049407 0x122624c8488940b))) (q (q (w 0xaba503c31d0605 0xcfc1ba491d923a 0x162c0ad858e9413 0x8cc45c82b09417) (w 0xd640cc88589173 0x16b412b825d07ae 0xab406e80df0b56 0x173630b85cd0d5a)) (q (w 0x1612506c1ff0485 0x214e2ad85af10a6 0x10ec507c6590d79 0x98405f4a118b5e) (w 0xcbc3124a138066 0xc6c25a432b8656 0x10b42084a158646 0x286614f82ac942f)))) (q (q (q (w 0x148a45bc8b70559 0x9c42a7452386ca 0x142c278427189ee 0x2876269853c9437) (w 0xe761d2839d0c49 0xe960e384b90a79 0x287e12f82b10b0e 0x27624d3c431134d)) (q (w 0x69c29149d9872a 0x1052510c53d0a6e 0x25640e24a2385f2 0x289641882b092b3) (w 0xcd42dc86150c71 0x21f41194a27800e 0x4b426b84b290fb 0x16bc36186529453))) (q (q (w 0x28ae35e85ae8d87 0x169c516c6af0d62 0x1abc35886bc945f 0x18be31782ca8d5f) (w 0x128c2d788bf0ce1 0x1af645285ac8ce3 0x194a45fc39306f1 0x1abc2d646538cc6)) (q (w 0xe6423d46af8b5e 0x28ce2e186c49463 0x182213cc5af04f2 0xe4c1bd46098c46) (w 0x28de1bf852a946b 0x28e6207802b0821 0x1dba51dc29504e9 0x182411b4a3d86f2))))) (q (q (q (q (w 0x28e4182840e947f 0xb401582449483 0x291613285909487 0x11ea523c42d137d) (w 0x117c3894a49885a 0x90c01481389497 0xf7c4df4a4d8482 0xd941b1847a949f)) (q (w 0xb7c4d38a4e94a3 0x21c643885ae949f 0x90a529c4bb0945 0x54c2c84a5580fa) (w 0x12ca52bc4db0966 0x18a41654a59825a 0x14ac49585a68c53 0x12cc016830294b7))) (q (q (w 0xbf425b4a5d8962 0x12c443384b694bf 0x2986269858a90cf 0xde2531c34306f1) (w 0xb7c4588a658672 0x29a60aa84e494cf 0xe143664a6b8b22 0x29be2ac85aa94db)) (q (w 0xab2316c62d0595 0x1b042d74a7184be 0xde2539c68d0d83 0x290253ac339071a) (w 0x29d416f4a77885a 0x259e4b382ca94f3 0x16ba32dc6630cb5 0x21843be4a339466)))) (q (q (q (w 0x1a1441d4a7b8ef2 0x1de42d786b90d76 0x23cc45b46b98efa 0xb641cc46bb84be) (w 0x29fe1c9899e94fb 0x1db44f984271481 0x2a0e06180e49503 0x1bc2519ca3304e9)) (q (w 0x29cc31f4a8584be 0x10f2539c3710c7f 0xdc2507c5af141e 0xbe42074a8785ce) (w 0x2a2e26985369513 0x104a546c10f0949 0x97c45b4a8f815a 0x2a4e12782b09523))) (q (q (w 0x2a5612180290481 0x122a41dc37f1075 0x3d4244448b858a 0x83e079820e8913) (w 0x4f209bc0ef026d 0x127c2ba413d81de 0xf0e16183c28aeb 0x12322bbc49f0aed)) (q (w 0xafc184448d81ea 0xc0615f83008613 0x832181c2bf0605 0xb0c1e3420d81e6) (w 0x6060788180878f 0x60a0c2c0f10309 0xb0c1e2418381e2 0xf2616183c8878b)))))) (q (q (q (q (q (w 0x222a09dc0ef0275 0xafc182488b8936 0x82e079820a860b 0x15e2447c49f111d) (w 0x3c40c34579893e 0xd261608348830f 0xd121a3c2c1068d 0xb0443443458582)) (q (w 0x138e24d84e290d3 0x1392270c49b09c1 0x126c27444e58936 0x149624e852489d3) (w 0x139a290c49d0a41 0x3cc44d44e78936 0x257e161895e9137 0x281a49bc0f1126d))) (q (q (w 0x3a40b74a07857e 0x133624984cc82df 0xcca19ac2b90669 0x3a40b843338572) (w 0x133e24984ce82e3 0x15aa268c49309a1 0x3ac0fd456b892e 0x7e607581f883f7)) (q (w 0x146a090c0e70241 0xaec1d7451b892a 0xeae15d83aa875f 0x5b21d6c2bb0759) (w 0x39c092416d81d2 0x48e0738122824b 0x120a177c2b705dd 0x3b4240448381da)))) (q (q (q (w 0x121607684848903 0x17d246dc76511b5 0xae451345f581d6 0xc1e00a8306944f) (w 0x5a24bfc8d912fd 0xae4195416981d2 0xe7615d839c8657 0x1a4c2c8d91309)) (q (w 0x16e400345b78b6e 0x1e2da80068b73 0x3e22dac5d301f1 0x175c07c45d38baa) (w 0x3e62ec80f88bab 0x66a0a7c5e5029d 0x17f410e419b8bda 0x175e31382ca843b))) (q (q (w 0xc62165c62b0595 0x19241ec43198c6a 0x11c6330847087b3 0x173a2d7c6c50b5d) (w 0x1ac40cd45cf8d62 0x876358821c8337 0x172a1ecc6b107b1 0x1a8c0a745cb8d46)) (q (w 0x172634685c8829f 0x174218cc6630631 0x1aa433245d18c46 0x177635485dc8bb3) (w 0x1a2f2c6a90bcd 0x1aac2e940078d56 0x175e35585d68ba7 0x18a22eac69b0ba9))))) (q (q (q (q (w 0x1a0c2f045e78d36 0x17b634186368bc3 0x191a165c6830595 0x197c2db45fd8cbe) (w 0x188e32f862c8b6f 0x17ea2e3c6150b8d 0x18542dc45fb8c2a 0x3be077801a8b73)) (q (w 0x6a07fc0ff0035 0x3c400d40f581ea 0x3ce079801a81e3 0x6a07ec0fd0035) (w 0x1d3c00d46158e7e 0x18a63aa801a8c4f 0x6a315c7610035 0x1c4400d462d8eba))) (q (q (w 0x18de3b2801a8c6b 0x6a323c7590035 0x34086401b8d96 0x4e009810c801b) (w 0x43200bc0170219 0xaf4241410d8e82 0x120615e84808907 0x120a242c2bd0909)) (q (w 0x124424044838922 0x121624884848903 0x1222324c7c50ea1 0x1264246465f858a) (w 0x19860aa888a891b 0x185207ac2c501e9 0x1f0c3134615856a 0x4363e2810c8c4f)))) (q (q (q (w 0x18aa314c7c90c51 0x1f44316462b8faa 0x18d638d86348c5b 0x191a31bc7d90c6d) (w 0x1b5400d46478f9a 0xc1e00483068037 0x198e20e84190c45 0x2a1a332c2e106e9)) (q (w 0x1a363b78683865a 0x1dec25d850b0a55 0x1df452787810b26 0x18f632c863c8d37) (w 0x1c4c06682951465 0xdfc1c9868c8d47 0x404273853c8d1b 0x267c354c6a1034e))) (q (q (w 0x1ac60668a3a8d57 0x1dcc351c9fd0d45 0x29fa362c76903ce 0x280c2d6877d0a12) (w 0xa5413a88570d5a 0x1ddc22b8713019a 0xfb411080908d97 0x79c2c9877b0d96)) (q (w 0x8ec44d409180f6 0x290403d80910b1e 0xb7c36284270822 0x1da42ab87730eee) (w 0x164c3b684890b2e 0x228c34686b88123 0x1dcc3b889fd0d82 0x88623d837f0ef2)))))))) (q (q (q (q (q (q (q (w 0x21041f6ca850b05 0x12ec285852b0d12 0x884520896d0efa 0xf9c3c0847b06fe) (w 0x2442ac83e50ada 0x1db43bb82df0ef2 0x160a048c5930ef6 0x1a7429685a9054e)) (q (w 0x28ac42789031192 0x1a3434d42218d82 0x1dec36088a31206 0xb7c1d987710b26) (w 0xdfc3bc876d0eee 0xf6c1ee877308f6 0xb7c04883b313fa 0x2462ca876d0eee))) (q (q (w 0x1a26009800d01e5 0xaba34dc33b06f1 0x33443746c592de 0x1bc4389825f0d97) (w 0x155c2cb81e70ed2 0x164c3b9876d0912 0x1c4614782ac8dab 0x286239fc0cd0e25)) (q (w 0x1884378871304be 0x26923a0c7810b5e 0xde4203840d06ba 0x27f43b7838b06f6) (w 0x1e0436a874108da 0x24416c87770eda 0xa5449a46d58ee6 0x14ec38981c70d62)))) (q (q (q (w 0x26fc1ca847b06ca 0x10b4351474f8eee 0x165c0f387690e9e 0x2443b684890aae) (w 0x122636a85930ee6 0x2842351c6591455 0x13bc2d6474f865a 0x195c46482770882)) (q (w 0xabc30b861910ae 0x1da40e38295019a 0xd9438985970a76 0x26fc1ca847b08ae) (w 0x164c3bd80910eee 0x273c3b347518736 0x21ec32983ff013e 0x1bc4005807d0106))) (q (q (w 0x10b43b889fd0786 0x12241cd8751082e 0x1dcc04882d90daa 0x1b5618988588913) (w 0x16041e9818f028e 0x9dc295852d0b06 0x240c42080dd01be 0x1ad435985d10b86)) (q (w 0x12ec28585ab0d6e 0x1c4c3be8295019a 0x1ddc22b83611442 0xd2c398876b0eea) (w 0x11b435c418f8ef6 0xdfc1ca838b0ede 0x844273818f08f6 0x165c2bc87690206))))) (q (q (q (q (w 0x164c04882d90ef2 0xac20c7c7810ab2 0x1884378883104be 0x1de43be884d0d4e) (w 0x130c42c43d3882e 0x77c44a45d18982 0x40c08384e707a6 0xb643c0818f0af2)) (q (w 0x12242ac87730122 0x1dc431f8682831f 0xe2c3b78a4108da 0x28f21e9c47b06fe) (w 0x16ac356884f08da 0xd741b08713052a 0x1db41e9877308ae 0x1dec3b980910ef2))) (q (q (w 0x1da424485590b26 0x117c4a140918b2e 0x27f442786ad0e26 0x165c3b48091085a) (w 0x12242ac8773031e 0x2c03e89ce8123 0x12242a88090831f 0xf4e42786168123)) (q (w 0xde2244c8710a5d 0x1654048463f866e 0x1ad6544876e8123 0x1a8235cc46d13fa) (w 0x1d4629b853d034e 0x1df450d867f0d81 0x76429747558ef6 0x103c1708a728eb3)))) (q (q (q (w 0xedc1d989fc8ebb 0xdfc418852e8ec3 0xa7614e85ba8ecb 0x1c4c06686a3087d) (w 0x1a8e196876908ae 0x3342d688a9087d 0x219a3e1c29508be 0x190423e837105c2)) (q (w 0x1f163bb887b0eaa 0x142c3e4c7c30e25 0x1dbc19687690efa 0x1dec2cb85950ee6) (w 0x3342e6488b8b26 0xdc438982e308be 0x1e0443d884f0c82 0xa44398876b0eea))) (q (q (w 0x15b453045cd8ee2 0x17341d9875c926b 0x173623d837f126a 0x185c34e8479143d) (w 0x269c3788781109e 0x1a8c44585cd082e 0x164c3bd876f065a 0x1db43bb82df0122)) (q (w 0x16543b985970ed2 0x1df428586ae8b9b 0x28ca351c77b052a 0x1d44255855703ce) (w 0xca435183931396 0xa541ee83e708ae 0xaba255c713019a 0xe4c29d86a3838e)))))) (q (q (q (q (q (w 0x142c32e877d0c42 0x12ac3e1843f0a12 0x115c3898295019a 0x16fc15744ab8ef6) (w 0x20c43b286af8522 0x25b43be875d8a16 0x1dec255847b1117 0x185c1488a708957)) (q (w 0x1e042cb8769109e 0x173425589a70de2 0x1ddc16f80910b26 0x1dcc2cb87690eda) (w 0x109c35a44ab8b2a 0x12ac3b089fd08da 0xb7c04885950ee6 0x14aa255c76d0eee))) (q (q (w 0x240c29745cd90e2 0x1d861ae83788d6b 0x1af4157487188f6 0x250e03e83c28d7b) (w 0x16a24d2c1a7121d 0xf4c1584a119256 0x293e30b82ae9477 0x28f6194832d1479)) (q (w 0x29c615888430b0d 0x14ec29b81c70972 0x5c006873294e7 0x2c06c4a7f8026) (w 0x1dbc19687c4950f 0x2441bf83950716 0x1f162c9877b0956 0x164c51eca3d0ef5)))) (q (q (q (w 0x292c21f47c58f8a 0xab430b86570e7e 0x1f14378829104be 0x1cfe2cb87690f02) (w 0x1f1610480a50485 0x1dbc285832d0f91 0x1dec1ca838b0efa 0x12ac2cb87690b26)) (q (w 0x21960f388648f93 0x14f428481c70d79 0x1df254bc4d30a6e 0x117c3e18a970a16) (w 0x1f2451e87130522 0x1dec2cb87690e7e 0x122239fc0910b26 0x25bc41f44898a16))) (q (q (w 0x16543b947c991e6 0x237a39fc73f147b 0x27f4236876f0716 0x12ac39f85950ee6) (w 0x10c449a40918122 0x1a3431e843a8957 0x1dbc196846d0746 0x22a421e463d8726)) (q (w 0x1cfe51685aa8d1b 0x19ca35cc6b90ee5 0xb9c251843b0cb6 0xf4c50c4673865a) (w 0x2a5e1e982ac9153 0x16b454cc5090a75 0x28ac47688c9038e 0x33434685aa9537))))) (q (q (q (q (w 0xa5439f468d852a 0x166c3b4473f8ed2 0x169c14a850b0ef6 0x1df45168a9d8b56) (w 0x2443bf87810ab6 0x94c2c14a9f88ae 0x2bc25d86f10ece 0x1ae4540897f0ef2)) (q (w 0x1acc4208a9f13fa 0xf8c22b877d153a 0x156c232871307ba 0xb7c048877f0f02) (w 0x139a54ec76d0eee 0x267c3a885230202 0x2a7c27d8378953f 0x1cfa54fc393133e))) (q (q (w 0x1a741f6473f8ab6 0x11dc3a884b9109e 0x1c4c22b873f0b36 0x2443bf87810ab6) (w 0x2a7c54043ed953a 0xf8c54e83ed0d72 0x1ddc16f846507ba 0x33450743ed8eda)) (q (w 0x2a761d1873f8ed2 0xace35b86210565 0x92447985ad1062 0x2a742cd877b0a16) (w 0x2a7638984570efa 0x2454fc8e506f5 0xde4551c3491543 0x11fc31e86730ede)))) (q (q (q (w 0x1de439f859b0ef6 0x1dc41d18a9d14c2 0x11943b9871308ae 0x12e42c780910efe) (w 0xf8c1f383ed0b16 0x18f63b6877705be 0x16ac35885470879 0x1ab430686590ce7)) (q (w 0x33414a884f1456 0xdc2552c769153b 0xcb4536852b0c76 0x2a942cd877b0a16) (w 0x1df44df8a890ede 0x1c4c048877f0eee 0x103c170858b0972 0x2a9e2a385aa954b))) (q (q (w 0x186442b88c90d62 0x1cfc14a82ad0c2e 0x1cfe124859b0ed2 0x1cfc3bd847f0ce1) (w 0xb845528a610ef2 0xf7422b863d081e 0x1dfc23287730e26 0x162c25c858f0122)) (q (w 0xb7c1f183e707da 0x167a31ec76d0eee 0x12c10f8225050e 0x38c1bc82670686) (w 0xe4c05380af0e66 0x2a042088a39137e 0x163c31e89fd0d72 0xf741f383ed1416))))))) (q (q (q (q (q (q (w 0xb7c04883e308ca 0x28c41f6c76d0eee 0x19c645385aa8c7b 0x1ae62ad845f053e) (w 0x117c14f85bd0b09 0x15642a445bd8ab6 0x1cfe31186768e67 0x2a0626685b90cf1)) (q (w 0x2a962e986750999 0x23cc50c845f1229 0x245612f855b0e26 0x11fc42689071435) (w 0xec452049078ab6 0x20c412f868a9553 0x1df423d86f11076 0x1a2e236876f12da))) (q (q (w 0x1dfc3c089150de1 0x2a14156483b8122 0x1da442786170522 0x1e0441d87730b3a) (w 0x1a3622f868c9077 0x245628b851510b1 0x22da555c8c90b51 0x156c556c25f0522)) (q (w 0x219c280848c955f 0x25b43bc82f906fa 0x11b4213876f0d16 0xb7c048877313fa) (w 0x1e041f6876d0eee 0x222c4f9468b9076 0x28640f989529563 0x2bc3898a850ece)))) (q (q (q (w 0x2ac41d88411012a 0xa7c548495388f6 0x105c35d86f0950b 0x1dec3b4855b12a6) (w 0x20ec34585990b3a 0xb7c048877f0f02 0x1a2e1f6876d0eee 0x1aee2c782491431)) (q (w 0x18f241dc9a50a6d 0x1db43bb82df0862 0x15642c7463d8d16 0x28644a9c5ab0492) (w 0x1ab4389845f053e 0xb7c218884f0c2e 0x2696345876d0eee 0x19ca548c291107d))) (q (q (w 0x14c2339c45f019a 0x2ace1588ab18b7e 0x11fc3b882e70945 0x134c1ef877914ee) (w 0x9242c8858f0972 0x1afc30b866f055a 0x1dec31e8291109e 0xb7c218876f0b32)) (q (w 0x1dfc345876d0eee 0x1dcc2ce87690122 0x1dec3b4888b134a 0x26943b985990b3a) (w 0x1a2c21883ed08f6 0x18f63b6877705be 0x295c05781370965 0x104451c848d09a6))))) (q (q (q (q (w 0xe641d885991482 0x1dbc4f9846d0ee6 0xb7c218847b0122 0x280a445c76d0eee) (w 0x14c2453c29f114e 0x232448185ab1372 0x117c15786190c3a 0xaba4d2c71311e6)) (q (w 0x20c44d24ab19562 0x1df423d837f0ee6 0x1da24d2c43112da 0x16642ce877b0eba) (w 0x10c44b6877d08f6 0x1a2c31e888b134a 0x1db43bb82df07da 0x63e041818e87db))) (q (q (w 0x29fa31ec1c70d71 0x259c1d6468b8eee 0x1d7628585a6875b 0x104c207807d078d) (w 0x146a4d2c2f71117 0x1234258451b8d02 0xba400f84028d03 0xd4c1a7837085d3)) (q (w 0x2ad61af834694ff 0x152c2a480750755 0xd5c1a784f0956f 0x2aee02f85b89573) (w 0x12ca4b3c967156d 0x104a55ec4b7063e 0x185c1584abf85fe 0x2b0e03f82429583)))) (q (q (q (w 0x2b160eb825d1119 0x11ea563c2e707f9 0xe541f64ac988d2 0x222a565c47b072e) (w 0x2692566c2d50636 0xb5423449a585aa 0x2b2c3e44acf85a6 0xb4c26a875095a3)) (q (w 0x2b4e1cd854c89ab 0x90256ac4810a91 0x9241564ad7840e 0x17542f4816e95b3) (w 0x2afe0568abe95b7 0x4da56ec31f1369 0x2b7e25984b1005a 0x91c122821f041d))) (q (q (w 0x2b8e055813515c3 0x1632434c3db10d1 0x137416f4ae58492 0x10bc21482de95cf) (w 0x12c418e8a5c8853 0x2bae1f389b495d3 0x20da576c4d314c2 0x26d241bc3e306c2)) (q (w 0x14da577c2d509ba 0xa441564af18a3a 0x2bd614882ae95e7 0x2bde16a83231369) (w 0xfb43bb8aef0f91 0x1d043b98ad108ce 0x16d42f2816c95a3 0x1afc34a854895f3)))))) (q (q (q (q (q (w 0xb8c01a831895f7 0x16ec31784b90706 0x75412a8461112a 0x286454d81c703a2) (w 0x1b343e4829f11da 0x1cc43b587750e26 0x21ec42786170696 0x1ddc4d3841708f2)) (q (w 0x10b43b886f10eda 0x91a18ccad10e82 0x98c2c74383840a 0x1f2626d8a448d9b) (w 0x2a6e16a82d907d9 0x166c3b48a9d0e25 0x1da63bf83191496 0x292254ec0951505))) (q (q (w 0x14c2568c35b06ba 0x40c2bb46af8d5e 0x150c2d34afd89ca 0x1d543568a4b0e9e) (w 0xc64196877f109e 0x1da43bd877d0a16 0x1d043bb89b509a6 0x222c3b84a4b9536)) (q (w 0x276a57fc2e105ce 0x19bc57f84a30972 0x292c3bc847f0d7e 0x1da43bd877f086e) (w 0x292e54d87410632 0x2bc2563c3a3158d 0x1b0c5634af193b2 0x32c22d8624958f)))) (q (q (q (w 0x110c04c82e30e26 0x196c17483ff07fa 0xcb43a7887b0ca6 0x1bc41d187690ef6) (w 0x269c216834b0ee2 0x1dfc18c8a4b082e 0x1dac3ba87770eda 0x1b32174c7410e62)) (q (w 0x2b6412143198ade 0x1b362c982e888b7 0xab23b4c4bf1229 0x11a45244a4b8532) (w 0x924454871295b3 0x244219858f15ff 0x2b62580c74105d2 0x244191843705a6))) (q (q (w 0x2b6617487411536 0x101421e806d0b6d 0x84242839d0cce 0xdc425384a3065e) (w 0x1904329865b0cde 0x1dc4173887b0d7e 0x296c28a850b15b2 0x1504398876b0eea)) (q (w 0x13643bc84b90616 0x15643a082e90122 0xba451e8a6d1602 0x142c366877a8617) (w 0x156442786ad0b4e 0x244219830b0b16 0x1642185c74105d2 0xc2c3be84dd15fe))))) (q (q (q (q (w 0x1d0417480910866 0x244219899a8617 0x2892197c74105d2 0x1644124884f0c2e) (w 0x10cc1858457065e 0xcbe3a082e90122 0xe7604884331595 0x115c1ce832f0ef9)) (q (w 0xba63a082e90616 0xde2185c2950ce5 0xbe4258432f867e 0x19ce2b9858e873b) (w 0xb7a366c32906f9 0x134c09c473187be 0x75c2dd474189be 0x1df644084a28eeb))) (q (q (w 0x220616a82f11115 0x1dd2318c5d70c61 0x84c2fa477583a6 0x289618f837a9337) (w 0x104251ec31f06e9 0x14da52dc3c10152 0x134c4568a6d86be 0xd7c1bc4acb871a)) (q (w 0x2bfe19c837495b3 0x1d424a0c38d1281 0x2c0616f839109ba 0x21aa581c3c10821) (w 0xd7c3544b05863a 0x2c1e4cf83790d53 0x267a536ca6d0ea1 0xc7c3a846a98d52)))) (q (q (q (w 0xb4c2c98b0986f6 0xd744d94b0b8722 0x2c3e269839c961b 0x255218ac3150945) (w 0x2c4e1488b1183e6 0x1d561bc83290ea9 0xf1a58ac2fd06f5 0x1f45444b1787b6)) (q (w 0x219a58cc2f90826 0x1a5a58dc4b1064a 0x15642a646978ca6 0x2c7e4bd82de963b) (w 0xff2590c3a307fd 0x217c2c34b238746 0x2c962ad8a7a90bf 0x2c8a593c55b116d))) (q (q (w 0x1b0e1bd82e10d86 0xbe43c0899f1649 0x1dbc54d88b1085a 0x105c3b6877705d2) (w 0x2ca63b08468964b 0xdec5928509145d 0x10b421587810ab6 0xba43b78a9b1162)) (q (w 0x1dcc22f876d0eee 0x1b0c3b84b258e26 0x2a6c4588417164a 0x1db43bb82e90ede) (w 0x170413b46c38ee6 0x1b0c594847a8b83 0x1db43bb8a9b1162 0x2682361c2e90ede))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc54d88b10c7e 0x2c963b6877705d2 0x269a594c44b06e9 0x1dbc54d88b10c7e) (w 0x2cae3b6877705d2 0x2cb654d82d30869 0xc741ba833f0d01 0x29ec59683ed064a)) (q (w 0x22c459587810ab6 0x1ddc174876f1536 0x2c9420b85410eda 0x28243a846818d86) (w 0x22c41f68325063a 0x18fc3b687771536 0x1dbc54d88b10d02 0x1b0c3b6877705d2))) (q (q (w 0x2a6c45888e08d03 0x1db43bb82e90ede 0x1d52504c46707da 0x1de42cc877b08fe) (w 0x1db43bb8a9b1162 0x1d5636182e90ede 0xfb43aa82f31651 0x22c4340847b08ce)) (q (w 0x1dbc3b687771536 0x2c023aac6c305d2 0x1ddc3b68a7b865e 0x2a6c458832e964b) (w 0x1602594c76d0eee 0x2104251854907e6 0x11fc35f866f0d2a 0x135451087790972)))) (q (q (q (w 0x1e042ad8b290ef6 0x1d545048771164a 0x1a0423d846707da 0x1dbc54d88b10d86) (w 0xfce3b6877705d2 0x11a4340c9c708f5 0xba43b78a9b1162 0x244169876d0eee)) (q (w 0x1dfc2ca83f30efe 0xf9c16f42e987e6 0x1b0e2e1827687e7 0x15da3aac4d30961) (w 0x8a42c6476d87ca 0x914052820e8453 0x159448a49c78482 0x1f40774a098ace))) (q (q (w 0x2b40724b258052 0x2cae17d84129653 0x5c62da85e502e1 0x1d9a2f2c25f0f35) (w 0xf4c4464b2d80ca 0x2cc614a85ac965f 0x2452599c15d0381 0x16b259ac4c70992)) (q (w 0x261a59bc4630a2a 0x95c5254b398b7e 0xab410d85aa9497 0x227457a4b3b8532) (w 0x954156489d8522 0x72c07c4b3d8516 0xa3c5274b3f8392 0x4c39b4a4f909e))))) (q (q (q (q (w 0x1c525a0c791002e 0x156c2a44b43853e 0x2d060068b40968b 0x7125a3c3db0785) (w 0x7125a4c9590276 0x24dc0e24b4b805a 0x2bc44d349378386 0xf6c4a14b4d8862)) (q (w 0x2d3e1ad83489287 0x2d0241ec83d0949 0x12ec5384b418f22 0x4ea5a8c1cf14e3) (w 0xd944cf4b5382aa 0x2426066890896ab 0x255a5abc10f0389 0x2bac2c54957852a))) (q (q (w 0x26d457e89be95d7 0x245e48b852a95fb 0x15225acc40710d5 0x88c10646938d26) (w 0x103c592841296b7 0x12e4087885096bb 0x13ca428c4b1096e 0x19fc29684a50362)) (q (w 0x26625afc90310b6 0x166449b4b61814e 0x2556127895496c7 0x25525b2c1f30522) (w 0x93c45c4b67851e 0x2da645d82b09173 0x268c5b5cb170825 0x1ec0794b6d85f6)))) (q (q (q (w 0x4ec080818496df 0xdf25b8c9371692 0x2dc25b9c02d08a6 0xdea5b8cb49008e) (w 0x24da5a7c37d169e 0x104a5bac1c5008e 0xdf4434c37b10d2 0x22724d1c2fb1346)) (q (w 0x144c2d44b7782ba 0x22ec1564b79851a 0x2dee147824f1177 0x1054208831d0609) (w 0x2bd25bfc3bf16fb 0x11525c0c1d91672 0x4bc49b4b83868e 0x2e1e0988244970b))) (q (q (w 0x71245dc9391175 0x268a5c4c0f101de 0x262409d4b8b815a 0x70c0e081530096) (w 0xbe40258b48971b 0x2da25c7c37b06f2 0x2e4e0878b91849e 0x2e5605680a70e95)) (q (w 0x12c425b8155026d 0x2e6656c899e972f 0x2552366c6cd09ed 0x27c5bd495583e6) (w 0x1bf405386ee9737 0x2e7e17c84b6973b 0x90a5d0c2f9172d 0x4e40818153041e)))))) (q (q (q (q (q (w 0x2dac20a4ba395c2 0x4740898922974b 0x47623f85488227 0x12e42ac8a110a59) (w 0x141a508c5910b1e 0xbba245c5930916 0x1532283c2b70c62 0x17cc0db4631924a)) (q (w 0x2ea60f98230974f 0x126424d839d1015 0x26244348a229757 0xf6c5ac486985f2) (w 0x17be2f781b69447 0x2d6615e84911245 0x20425d6c2f90969 0x2ebe24d849d0a6e))) (q (q (w 0x2ec6192831f0825 0x2ece30b85ff0461 0x99a5dac15d1279 0x2ede2c78a0b044a) (w 0x2bd25dcc55b0b05 0x2944504bbb839a 0x440594bbd8156 0x2ef40724bbf8012)) (q (w 0x2f0e2a285a89783 0x91412080ab16dd 0x2f1e04680c0978b 0x2c224b0c2f512c1) (w 0x134c2594b098722 0x7a414982729793 0x2f2e04f8b908527 0x11ac36d89ff039a)))) (q (q (q (w 0x14442f68332979b 0x13cc27b864500ba 0x200c2008169075e 0x12cc24382e108fa) (w 0x159425c8807096a 0x16142c38b270ace 0x11ac3de87fd0842 0x210430b867b117a)) (q (w 0x5a60e682b10c36 0x28141eb80351229 0x105c26980bd017e 0x156410b858f0b1a) (w 0xcce3de87490ffa 0x28121d7c46313e1 0x105c20f896d122a 0x1d243fe89e3075e))) (q (q (w 0x118422b846b0f7a 0x27dc2cb8806875f 0x27c60f481eb0bdb 0x11ac19983af0b55) (w 0x134c2968a048667 0x15642c683af8972 0x20244f883330b52 0x11ac457829f02d2)) (q (w 0x1864464809f1172 0x1874481861b0b96 0x5a60e6824f0562 0x5a40f881f50bd9) (w 0x27fc0e6809f1172 0x4444fd87210db6 0x2f34087811b0232 0x2604121416988d6))))) (q (q (q (q (w 0x362199c0a503eb 0xa44be82430506 0x1e345e283330e96 0x5a623587bf02d2) (w 0x22d400680171399 0x2ac05289cc8bdb 0x27c62ad880692fb 0x7cc4fb4bcd8b26)) (q (w 0x2f3e2c9859b100e 0x2d9a5e8c1f316cd 0x11ac390809f179e 0x2f3e2cd89f713fe) (w 0x224c139810f1351 0x9942f681ad02ba 0xa845e7878d12fa 0x261c401859b13ee))) (q (q (w 0x1c842c58227053e 0x1640f0861710ae 0x6bc3b285090716 0xe4c50285310972) (w 0x924158861d1206 0x1b6c0e6837f02d2 0xd2202cc9e308d6 0x2f3c1bc81ad86ba)) (q (w 0x7864f1805908f6 0xb457584af0271 0x17b623d859306f6 0x27dc46a81ad1325) (w 0x3942f6880302ce 0x278c45a810f036e 0x162a2f6c47b035e 0x153c2ac83f912d6)))) (q (q (q (w 0x27ec403847f0a96 0x1d2c06c8b1513c2 0x79c23589e300fe 0x19ac072897d048e) (w 0x16413285ed0d22 0x92415886171096 0x25f436d81cd02d2 0x224e23581e10f1a)) (q (w 0x164c2cd898115c1 0x17b412388931006 0x7843c6897d04ca 0xac430b884b00b2) (w 0x92423586db039a 0xce4401405982d2 0x43c0db816706f2 0x1fc067824713ee))) (q (q (w 0x25404f878d01ca 0x1ff44f1805d1242 0x27fc39087bd0e92 0x186c2e586171096) (w 0x92436d81cd0562 0xd2c23c841702d2 0x1efc45a8059134e 0x85c0fc41e188d6)) (q (w 0x201c23f854f0a92 0x39406c826f0b2e 0x27c04c85b70bf2 0x1ff4490809507f6) (w 0x7439087bd0e92 0x200c02e846b0e96 0x1d2c58a89fb14ca 0x11e44d3834b03c2))))))) (q (q (q (q (q (q (w 0x278c45a8059082e 0x185c34889ff0f7e 0x734158861b0b96 0x5a4124846b0db6) (w 0xe4c41d853c80b3 0x273410489f083c3 0x202425a824705fa 0x17b613489e312fa)) (q (w 0x33c2da815f13ed 0x18410880e50b62 0x6dc136806b00ba 0x4d40878153139a) (w 0x2d444fd85ed0992 0x161425c81e1140a 0x9a4210897d0b0e 0x212c42080591012))) (q (q (w 0x73415886170c36 0x5a412486db13fe 0x1ef43a487fd13c6 0x200a02cc1af08d6) (w 0x30c13b8167179a 0x16c428c85b480bb 0xc404680890a5e 0x248405f80bd070e)) (q (w 0x27dc147805c82d3 0x5a404a80e511aa 0x202421084c90b0a 0x243de87490ffa) (w 0x27fc39080590076 0x172c420861710ae 0xac430e89030c36 0x11ac36d81cd0492)))) (q (q (q (w 0xc5c5e380f880bb 0x19e400984cf0312 0x16e42db826304ca 0x27c04c809d0f1a) (w 0x1ef43a487fd02d2 0x15ec124803b08d6 0x1541c38068862f 0x2742f6c5b90c5e)) (q (w 0x30405f808f0112 0x1ff418b814d0996 0xec23587bd0e92 0x1842f643178492) (w 0x132e0a680bb0112 0x2e42e9829701c1 0x14bc03483570a32 0x19d42eb8055070e))) (q (q (w 0x107c1fb84cb099e 0x1742bd83170836 0x1d243fe88b50942 0x1c8402c803b0f7a) (w 0x172c30c85cf13fe 0x18742e489030c36 0x1b6c0e682490562 0xd0c2d9405588d6)) (q (w 0x143c0cd405d8012 0x73414d816100a6 0xcec472837680d3 0x2445a89a70866) (w 0x19c07040b993c6 0x173c2dd808d052e 0x19e0e682b10c32 0x106c1ec83fb02d1))))) (q (q (q (q (w 0x115c033862f011e 0x2e42c5847b0ab2 0x1ff42978765070e 0x6bc3df87bd0e92) (w 0x186c2e589ff0076 0x200c034861d1206 0x18644f1805900ba 0x1c8436d81cd0562)) (q (w 0x174401850b08d6 0x12ec25f84bd1012 0x92402c805513f6 0x6bc0f08a0508d6) (w 0x142c401405593c6 0xdfc4f183790686 0x15429680678a62 0x1640d781e1140a))) (q (q (w 0xac430e890313c6 0x11ac36d81cd0492 0x1a6285852c80ab 0x924158861d1206) (w 0x15425c86db039a 0x16402e846b1006 0x2a82047c4a113c6 0x28141c9837b063e)) (q (w 0x278c02c84a1011e 0x19c502408f80aa 0x2024033c4d3075e 0x12e404789fb12e2) (w 0x1874420890300aa 0x16412482b10c36 0x11ac36d81cd13fe 0x19e25c806680ab)))) (q (q (q (w 0x23e1c984dd153d 0x1744018069140a 0x240c4b8880900ce 0xac430d861d1082) (w 0x27fc4f180590012 0x12e423586db039a 0x1a618f88e480cf 0xf9c1bb833b08d1)) (q (w 0x278c05c847b0b1e 0x16a205cc00900d2 0x1564464829f0a16 0x11e429889bf0d0e) (w 0x281405c837f071e 0x22d402e8803011e 0x1c844f180090f7e 0x1884494408f8972))) (q (q (w 0x2e61bf85310d1e 0x269c2c783e708f5 0x2e41bc833b05be 0x23c26984d9140a) (w 0x12e4033825f1012 0x278c02c87bf116a 0x1b6c0e689ff0e42 0x269a033c05508d6)) (q (w 0x1644047c4790d36 0x16423587bf116a 0x156033805513c6 0xb2404480311501) (w 0x248405e80bf02d2 0x128422289471426 0x11ac3de87490ffa 0x2d6205cc4210076)))))) (q (q (q (q (q (w 0x259427a84f102c2 0x2fc04680890062 0x11141948947017a 0x130c4018a050b66) (w 0x2e44fd805d0976 0x16401d80090e92 0x1084033872113c6 0x240c2e586170cf6)) (q (w 0x186c42089710c3a 0x97c36d81cd0562 0x27fc23580551012 0x131c50487648063) (w 0xc41c98a050992 0x210448189710b0a 0x97c158861b0c3a 0x73402a88090842))) (q (q (w 0x1d243fe86db13fe 0x278c0d7846b0f7a 0x15618e88e48063 0x11ec5028a8b0869) (w 0xd741af850b11ca 0xd2427a82d305b2 0x7140ae85051006 0x17fc33d8235021e)) (q (w 0xde41948a190c2e 0x25f4459824f012a 0x278c4fe837b0056 0x11ac39089ff0062) (w 0x43c2e2861680b3 0x93c1478b9b055a 0x165c23f880680cf 0xac430b867b09ee)))) (q (q (q (w 0x5740be81c71006 0xb44fd81c50386 0x19c4fb88d5162a 0xdec4ff8721049e) (w 0x30c4f183790652 0x27f4235805901ca 0x9fc12340678062 0xdec46a802d038a)) (q (w 0xa3c22d40b981ca 0x36403f872113ee 0x278c033878d0172 0x27f4235805901ca) (w 0xc7456440bf8062 0x239416980e185aa 0x9dc0ae81c50262 0x2c05f861710ae))) (q (q (w 0x2e44fb80d9051e 0x39406180670f1a 0x27f41bd872100b2 0x166235803113c6) (w 0x3945df80e1060d 0xdec02c80490676 0x278c01889fd06f2 0x97c2108a7080b3)) (q (w 0x7bc25e876880cf 0x27dc13a85a90a62 0x235442b88c91206 0x185c30c861d0186) (w 0xac40728807053e 0x92411e85590ada 0x19c40485910b16 0x4bc09884e513f6))))) (q (q (q (q (w 0x43c5e5878d024e 0x27f43de87490ffa 0xdfc4ff87210062 0x22c41e58479071e) (w 0x28140ec88b50f7e 0x1b6c4f180590726 0x11e42c840b988d6 0x6740f2815902ae)) (q (w 0x70c02c8393038a 0xc44f189fd0172 0x14bc2638a08817f 0x210448189710b0a) (w 0x1084158861b0c3a 0x4fc05f880904be 0x7140e1819d03ca 0xe4c50281d90172))) (q (q (w 0x1b6c4ff805906fe 0x1d243de803113fa 0xc64f1846b0ffa 0x14602880531245) (w 0x166063808901b9 0x14da05cc47f0a95 0x19437240bf89ba 0xe1429840e18fce)) (q (w 0x5a64b185ae82c3 0x16dc2f541e18522 0x34315429782da 0x1cea14dc8150026) (w 0xb263d48013001a 0x3407880ef0379 0xb2218bc10d0026 0x165c10642c9802e)))) (q (q (q (w 0x5c18b420d850e 0x11241ee83c6862f 0xf6609781c4875f 0xa7c22f82b312ed) (w 0x14f41b186a08567 0xa140e243f78a72 0x116e0ed81c287f7 0x392265cabd0605)) (q (w 0xb8425b44cf84fe 0x14661ee83c28a1f 0x24da1e1c4130785 0x70a2e2c1c502ee) (w 0x70a2e4c15702a6 0x10b413645eb825e 0x291c5d8858a8bdb 0x1a6e4ec853c8d0f))) (q (q (w 0x120a3b2c21f048d 0xdc23b4c5bb0cd2 0xb45b547bf865a 0x2bc469483b931e) (w 0x258e09782469127 0x1f721dac3b505bd 0x1fa24b2c6db00ca 0x156c41249818ab6)) (q (w 0x27362ad86e69353 0x165c5d249e180ca 0xa1c03d820c93ef 0x282623f879293fb) (w 0x70a509c1330389 0x2ecc1554a718266 0x2a8601481c29503 0x16342c7832514d1)))))))) (q (q (q (q (q (q (q (w 0xf9416a8a6a96a3 0x1b52535cb510aee 0x64c0a3821906a6 0x14b42d485a70a56) (w 0x964212891486a7 0x6e4120425984c2 0x169e25d852c84c3 0x276426a46d5839e)) (q (w 0x14e226ac2d5059a 0x276423d4b5989a6 0x2e6e196843e96d7 0xc12349c6930945) (w 0x2e961e3888b0016 0x7ea2e6c50b0b99 0x178c2fc812501ee 0x9dc01080710b6e))) (q (q (w 0x212c42b81b704e6 0x3de0b382ab0c2e 0x178e42b803f04ed 0x59c15580f70c2e) (w 0xaae0b385e281ef 0x12ca2f1c16709e5 0x5640e145f989b6 0xa8a5d8c1290966)) (q (w 0x1b02150c2a1020e 0x1bca151c47f10ba 0x13a242ec79b0842 0x6a447e4bb38646) (w 0x4bc01741a98212 0x3bc5e2402f8156 0x139429a81c0978f 0xb5453e4bcb8646)))) (q (q (q (w 0x34406a80ee94fb 0x2f3e1118240979b 0x11525e9c8d31141 0x29025eac467067a) (w 0xde25ebc40f063e 0x5fc0e04bd99162 0x2c8434b854e97b7 0x5540e146978746)) (q (w 0x2e225efc15917bb 0xfec0bd80e5014e 0x33c5e94be1838a 0x2f8e057888701a6) (w 0x3ea584c2d31611 0x4ec142817b128a 0x167c5f08be31692 0xd2441c4be19392))) (q (q (w 0x137c1fb4be585a6 0x2406052890097cf 0x1d0a5f4c59b0f99 0x8aa5f5c0ef1392) (w 0x16ac04381e70ab2 0x183446480dd04ea 0x12325f6c2950b9e 0xfbc018448d858a)) (q (w 0x2c961618b248063 0xeba4a1c4091285 0x127429143af8102 0x29a624d8a688a47) (w 0x2c325dec0af1779 0x5c3444b0d8586 0x2fe1c880be8d13 0x258a1c8c46b1641))))) (q (q (q (q (w 0x11b434149638162 0x2b361908acc8d07 0x2f02577c2d715dd 0xaec1d64b21910e) (w 0x2b8e0058ae2875b 0x2e32563c46d158d 0x245c74b8d8012 0xa5e0748296971f)) (q (w 0x2d42511c2c31445 0x4045f34b5191fe 0x245624a89149783 0x44a59ac4931669) (w 0x124c2e8411381ce 0x1a2608686888ba3 0x2202591c46b1645 0x16744fb4be7885e))) (q (q (w 0x1d3e236874e93ef 0xd22159c1d90565 0xb22226c049089a 0x4bc57042c98f52) (w 0x2fc614f891297df 0x12925f9cb3309e5 0x245434bf588fe 0x21625fbc0e5150f)) (q (w 0x12bc5a94bf98a1a 0x940904b53805a 0x2ff616986a097f7 0xc5e0e18127062d) (w 0x2832253c2e7094d 0x14140e04a0d814a 0x300603f820e97ff 0x300e107800b0271)))) (q (q (q (w 0x301624d849d0a71 0x139a603c3050825 0x23244bb4bfd97fa 0x90c1118c009813) (w 0x2f944724c0181ca 0x12c2d94c0b969e 0x140e281848c981b 0x13a62598abd09d1)) (q (w 0x2392607ca0d002d 0x11c1be8839110e 0x14145a748398096 0x304e5e688869823) (w 0xb5416c83dd1461 0x30562ef81209463 0x3ba60bc4d30b19 0x2e2260ccbc5025e))) (q (q (w 0x90a60dc0a50156 0x20b260ec58d0446 0x2e2260fc81f0976 0x2662610c013002e) (w 0x5c31b4c23814a 0x309640c800d0026 0x2b0a265c4cb096d 0x306c0fa4ac3814a)) (q (w 0x23620fac9c91832 0x309e00788a1177a 0xde2614c55b0ff1 0x30ae25984cb0a6a) (w 0x155a616c32d09ed 0xe40174c2f8ab2 0x5cc44c40398602 0x5de0bb81bc8603)))))) (q (q (q (q (q (w 0x141a618c3a30a91 0x108c12c4c338846 0x20642ad881484b3 0x4c00b80f4986b) (w 0x1a2261bc499001a 0x5c0774c3983fa 0x30f61ef85769877 0x30fe37383850fd1)) (q (w 0x2022620c55b1051 0x2be2621c72f08be 0x3a40228c45831a 0x311e049822a808b) (w 0xf861f083df0455 0x31263cc855b0f35 0x2bf242ec85d0f15 0xc8c51e4c4b87ce))) (q (q (w 0x12ec2c14a3d89ca 0x2240468050989b 0x261a028c0df01ba 0x90a495c9771256) (w 0x2b5e1038ad70052 0x4ac61ccc390485 0x1dd43174c4f8052 0x236418e899098a3)) (q (w 0x164218ec411082a 0x15da191c3230642 0x14ea2bbc20703fa 0x10c44ec89918a3e) (w 0x1e41214c53934e 0x70a62ac205050e 0x2ff41fb4c57824e 0x3166054824297fb)))) (q (q (q (w 0x184a62dc1310481 0xe4c29e4a2d945a 0x317e3b6859098bb 0x12c6154c618b1a) (w 0x4c447481c3126e 0x8ca615c48d15c6 0x99461b4c6383e6 0x2a244ff4c6584c6)) (q (w 0x22c4455883707ba 0x237c633c6f90e06 0x11942338b1e98d3 0x1c0c6338c6913fe) (w 0x76435e4b1f8df2 0x1c24363850b053e 0x115c19f87071612 0x1c0c23282df0dd6))) (q (q (w 0x1af61bc84670df2 0x1df2633c1d9114d 0x73415786170cd6 0x2bac25c8be10de2) (w 0x1c14381854108fe 0x13ac14f8031163e 0x10b437586c7121a 0x1bd25f0c6bd13fe)) (q (w 0x185c42b89090b2e 0x242614f81cd055e 0x11341a48887171d 0x2424378837906ba) (w 0x1bac2758be10e16 0x1af437f89ff0d8e 0xd0c5ce831c889b 0x2426381835d161a))))) (q (q (q (q (w 0x1134383890d06f2 0x1af44ff8031159e 0x24245ce8982889b 0xc448683790686) (w 0x1b1a484c6bd13fe 0xde4354870918ce 0x2c7c38186eb159e 0x1bfc22689090e0e)) (q (w 0x764558444d8d7a 0x11dc22646bd853e 0xa7c49c8912889b 0x277c22489969213) (w 0x113437d846f0dfa 0x1c342ad89088893 0x1c241c286bc932f 0x265c4da8aef0972))) (q (q (w 0x104c05786f30d8e 0x1bac1de870b0892 0x119c4d0846505be 0x1bf437c870313be) (w 0x115c22686fb08de 0x15641248bf08893 0x1c2a4cbc58b0b22 0x1c34484855b0b2a)) (q (w 0xc7c05786f3132e 0x2684224840f0822 0x119c37e86eb05be 0x1bec4ef846f08ca) (w 0x115c37c8703089a 0x5c00680f08893 0x1f8c08d8788889b 0x265e2698ade9213)))) (q (q (q (w 0x8c2558c47f1001 0x11fc08d85e312ba 0xf3c39f495d83e6 0xc440a484d106a2) (w 0x12a427b854f0a96 0x59c4ae81b7094a 0x19fc42d85f108fe 0x8c430089250c0a)) (q (w 0x28e21a8c11b03e6 0x1eb21e7c00f1366 0x1943f445f183e6 0x2cc07246018dce) (w 0x1cfe009801a8c0b 0x4c00b800d0c51 0x5c14d495d9016 0x26ce5d385ae8537))) (q (q (w 0x2c7e3cd811b1041 0xc7e18f8325105d 0x2e7618d8321105d 0xaba5d3c12f10e5) (w 0x7c411b4be1839e 0xda61b4852498cf 0x7ec2b585fb0d31 0x2a7413a41fb842e)) (q (w 0x185c2ff885718c6 0x14960f98291055a 0x14942fdc24f0df9 0x126c2c545258ff2) (w 0x164c3cc449f893e 0x94451d4a9d8f2a 0x23e44808c1898d3 0x26ae08389aa9203))))))) (q (q (q (q (q (q (w 0xa722e0c5c1087d 0x159c3b442998532 0x297a14ec5a90ab6 0x8409247698266) (w 0x8c0914125836e 0x16d42ee81248247 0x10e41e68968824b 0x294c5fd84a48873)) (q (w 0x16d433585dd0976 0x297e33f84f292d3 0x2c92555caab0c31 0x1a444b34b258682) (w 0x2fee1a0837892cf 0x22fa635c0cf1141 0x4a42fc4c6d867e 0x146e2ea851a8bf3))) (q (q (w 0x31be5ac81a107ed 0x1d1a361c6c30b5d 0x702638c1dd03b6 0x115c4b64c73838e) (w 0x30a45938913082e 0xb45a74c758ff2 0x31e60ec816098ef 0xe4c2848a730ad5)) (q (w 0x16ac2d683d7016a 0x117c06e86990fee 0x26c38f85b91406 0x71408782350dfa) (w 0x5740b581e903e2 0x278c4fc893d04ea 0x1fb43a287b9109e 0x173c30b88570bfe)))) (q (q (q (w 0xa4415686191192 0x16b4277843e816b 0x17ec05a878a98f7 0x1fd42ca85410f16) (w 0x1e2a05ac7a30b26 0x2d63d180b50a4a 0x70a255c4ab13b1 0xe2c31f45258252)) (q (w 0x29be22b8a6e8c7f 0x16d263ec8b108f5 0x15645694c7f8bba 0x320626e869a95a7) (w 0x2a42641c9e3109d 0x14244974c85839e 0x12a418884d0925f 0x73436c4311894a))) (q (q (w 0x144c24185e289a3 0x16c42db85b50cce 0x9cc14981f303e2 0x44442b867b0556) (w 0x223444886170232 0xbba149c1670522 0x129425484c506de 0x16d43338633090a)) (q (w 0x7c2d885b70b72 0x7c42ff866b046a 0x5940af81f303d2 0x22344488a810c2e) (w 0x17ec08d8291165e 0x13ac3a287ef0f72 0x164c3fc401f89a2 0xa443c5827303e6))))) (q (q (q (q (w 0xaae446861710ae 0x3e424085630a95 0x1b42dc85b70cd2 0x2ea463181190222) (w 0x164c3fc895b03e6 0x1a44155816502be 0x223430b85ff10ae 0x1e2c3a287ef0f72)) (q (w 0x7c2fd84eb0522 0x224200fc78b09a2 0x17ec149406d8bf6 0x59c268806d0236) (w 0x1fbc3dc801f0fea 0x2d43b8878b0e8a 0x59c0b4401f8f46 0xf342fe83aa80db))) (q (q (w 0x12042af854a816b 0x1b6208cc66701f2 0x31ec13b415f80ca 0x186442b86571192) (w 0x9943a341698c2e 0x147c573429384c6 0x14fa155c53b0a7a 0x3062177c58d125e)) (q (w 0x250c2ab436f97b6 0x80412143ab847e 0x1d1c465856f0756 0x9ca1d5c1c102ea) (w 0x1c44cd448582ce 0x29aa038c27704e6 0x153a262cb510446 0x56c52c45fd88fe)))) (q (q (q (w 0x97442b80708c67 0x59c15780f70c2e 0x1e8c2cc89f881ef 0x24be12f86fc9123) (w 0x213c30b895b855a 0x266e3fd87a30522 0x296657a81c711b9 0x1e8c4fc8b7711d1)) (q (w 0x154c1234a81803e 0x2cbe35c871e95cf 0x1fec59785990fd9 0x160a5a8c5930ff2) (w 0x4fc25c851b04ae 0x71c0ca88fd0a72 0x16a4284835716a2 0x186c46488410c26))) (q (q (w 0x1d143f887ef0c32 0x13ac3fd87a30522 0x256c29385930ff2 0x2d463fd87a30522) (w 0x21342c182590df9 0x186c46488410b52 0x1d143f787b90c32 0x76436c42598976)) (q (w 0x1fdc12c8af516ef 0xa442c98c2916a2 0x9663f987fb0f46 0x278c1c98b0b160d) (w 0x1602583c7f10b2a 0x174421c84a3061e 0x1d40f78ab90a26 0x2e430985a9079a)))))) (q (q (q (q (q (w 0x1a444648841023a 0x186430d866b0cf6 0x256c03ac47f0c2e 0x1ee458387f91852) (w 0x1e8c14887450fde 0x1fd43f9899b0ff6 0x71c2d3495b84b2 0x57430e81c11206)) (q (w 0x27e412f893d055a 0x2d463d182910dfa 0x2b1435681d312d1 0x1d42d48a4b15ea) (w 0x16543fc8c2908fe 0x256c3fb850b16a2 0x1ee43f982590fea 0xa4411687450fde))) (q (q (w 0x266c00f87fb0f46 0x117c38f42598ee2 0x1fe43f6861312b7 0x2ed24b4c5930b32) (w 0x1bf44fc88e904be 0x1fda525c01f0f46 0x30a42d4850b1856 0x25a43fa8a4b0b2a)) (q (w 0x96452c86191192 0x1e8c148801f0ee2 0x16544fc42598ff6 0x134407b49698f46) (w 0x1d143f787b90a26 0x1e8c148801f045a 0x1ab414e85e281ef 0x215c0e581c90cfe)))) (q (q (q (w 0xa4413b889d0c1e 0x3de07b896902ce 0x142c57a85bf0da9 0x1fcc58387f7039e) (w 0x266c12c87fb0f46 0x3da0e5c5930fea 0x1e8c2a087450fde 0x164c3fa81cb0942)) (q (w 0x2cba07bc2590ff6 0x1fe42cc87ed09a2 0x72e3fd80f704b2 0x1d414ecbbb0db1) (w 0xa443a287ef0f72 0xa444978c7480eb 0x17bc57a45bf8f46 0x132c08784d10bc7))) (q (q (w 0x59c24685bf15c6 0x72c3fa80750fe6 0x266c07b87f91852 0x7c3d187fb04b2) (w 0x142c5558af480eb 0x1fd403a87f7039e 0x96407b8c290396 0x1d63d182910ff6)) (q (w 0xe4c29d84fb117d 0x196c185871e81ef 0x16bc43d86ad0b86 0x16643f680f71906) (w 0x164c54881c70ff2 0x2ddc54840f78f46 0x3de3d180f70fee 0xca42d585470881))))) (q (q (q (w 0x23242d9845f0d62 0x4bc38f88570cae 0xab42e286170c32 0x1740fa82490526) (w 0x1fb42c987f90522 0x3dc2cc89e313f2 0x72e3d1801f00ea 0x72c098890b1501)) (q (w 0x15a0e5c01f0b32 0xcd431c85c700c2 0x6642a38441144e 0x16b40fb8359007a) (w 0x1ac406f889d0b56 0x232438f889108be 0x186442b86570b9e 0x22bc2688af50c2e))) (q (q (w 0x164c3fc85990fda 0x13ac3d182910e8a 0xf607b81cb0ee2 0x1fda02bc9b90b51) (w 0x27e43d140f78a16 0xa444ad81688333 0x306409383aa82d3 0x92432f87c50386)) (w 0x2bd41568a59038e 0x1eec2cf819902d2 0x7c03a87a30522 0x5a63f6803d0fea))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(15,117660227911766),(23,891813343278465159),(24,14630510679),(28,569517103203583688025312657543),(30,129206979084374),(34,247610677466957843638193053736),(40,3166841946425577600608726120151796729356886022),(42,1035947225669755014),(43,14020647011080978899004),(44,85837127803408787347546131),(46,1058472370632253579),(51,4464621029226292051993),(52,1049465171377447046),(54,3948026603128125538351),(56,52174511276858908223245567086349860904),(58,136353804664918),(71,9187505488733301915787),(72,133604085973038),(90,14942281583953877557266),(92,13651113095330943262770),(95,1121528814205788361),(112,131955220676655),(119,873790146729820294),(120,873792345753075846),(121,873796743799586950),(122,124804368777350),(123,1080981565628833878),(124,14905419600110310195234),(125,873791246241448070),(126,873793445264703622),(127,873797843311214726),(134,107214464712872),(137,2089335797133173826439968242941962),(140,549957784193497929607120731413282958934050),(142,13651113095330943262802),(144,10846928735012546469894),(145,10847144907794660253719),(146,411078048925814595148352666896638757109794),(155,819750800968704134),(156,1035923583082487942),(157,1035927981128999046),(158,1035927981531652230),(167,127243279689435022388150280),(175,117653516181551),(176,13577312602188029493265),(180,8043744288723947995222),(182,10994520702001000833034),(183,10994736874783114616842),(184,2150183023526277184971203076702218),(187,1058442681200779430),(192,1053944579064430763),(193,1053937981860438154),(194,1053944578930204810),(195,1053944579064422538),(199,1035943925054292115),(204,981902378993893403),(205,126034501461787381667807244),(207,12685009069),(212,74962293182682366792278184),(214,1053963823470960778),(240,51681006338090),(241,8154447284910453022918),(250,932346290217803914),(252,11289668611578937106450),(253,36272091640008663909163026),(261,837769598330101906),(262,56826413423925238221193362),(263,1089973376486105234),(270,126034796609696959604080660),(272,4464634545524142047326),(276,1121523863249158325),(304,6789226075725338370219),(308,16644513974),(309,175925618925585),(312,7505387856700126030729720984199195),(316,423370803921633306),(329,9187442420744721891414),(331,163425616307353245215308726278),(332,1842027227269890082),(333,8929251051358054056050),(334,1441269534274576431),(336,1548474),(337,4243233078744483151910),(341,616566985757421333402327842989),(345,4169446095850024706065),(356,837768498281513018),(357,14794739153262386675778),(372,11677712430),(375,940909694381535612592572465212),(384,132503701938349),(385,963883583378350214),(386,1035941177416278150),(387,64685206127272410331078795),(388,1035945575865442438),(389,940939013525358918276846411805),(392,891425031574052344718489354278),(394,13208332681419164295238),(395,8412539555311223431340),(396,1121529912375042229),(398,8412710711340798935190),(399,1094502817254269129),(401,136903225057464),(405,2028466290842674116885172300431366),(407,129207314809039),(409,12349530259),(418,1053962173398221003),(419,1053955576194228362),(420,1053962173263995018),(424,163354646046384696539016463816118745096239),(425,4237642502641024136902981601790237691821367330),(436,131957301543053),(439,71031550067823011882721426),(449,842273746773524627),(456,12618090910408166268950),(462,1044962122311327951),(466,132505110650929),(470,282280555275775397087943393298),(471,133055739748507),(474,68916704768357243050016915),(476,8117553797862142460051),(481,65894427117316265315844242),(482,1089988771796639890),(483,1089990970819895442),(484,1089990970954113170),(487,68916926151810173283926151),(489,2629726),(492,100617059385479),(496,7859263338288086687922),(502,112163609231406),(505,9039931538342447481026),(507,1085496168627437740),(509,102816082608283),(532,9187505488733838868674),(540,2028476197083329784508317662986258),(546,114363102093451),(548,14831837208),(550,68915929865476964667949194),(557,132502896615590),(568,1837520880809984078),(576,194620672491619),(577,194621209362531),(578,11585037196439035723823),(580,508965588073840688),(581,1062978720112394410),(582,16242262243),(591,16711983320),(595,13208337187767973437478),(597,75264598474125008059375810),(610,616567288431679170616388640935),(613,8523413693231168536710),(614,13282160193960348811304),(615,102816351084694),(616,117653515935791),(618,1085496168560754889),(624,1117024664621465800),(625,1117024664621465768),(626,1080992019110232232),(627,1117020816129196200),(628,9150666051479267508390),(641,16242204843),(643,247614002861602096447494873094),(647,127008760971335),(652,995415378779332754),(653,2271899778577775211286597128749090),(656,131957302050988),(657,130307833176236),(658,127005405601961),(693,13724918087124272185396),(698,136355885498580),(699,1103498469489172659),(700,136355885252788),(723,13577348635934797389872),(727,3539038),(728,14351864145614343323654),(729,1035945575932575878),(730,14315123789751604543522),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,4464630029828544200733),(736,232760536037143348928926007322),(737,3547451),(738,837765749569536138),(740,12416573609),(741,3449113),(742,508965588745044048),(743,3416349),(744,2454431560583041301546289728946210),(745,14499591230488700059682),(746,14647165183078376472610),(747,14499591248083033849922),(748,3187043),(749,102816082608267),(750,3186983),(752,3285287),(753,265738769448386598),(754,1116992766971658265),(755,14647165200672710262850),(757,100617126535303),(758,977399329055998120),(759,1445681871819456550),(760,8633913959255793655859),(761,3547439),(762,282280554095039643588122443794),(764,1121523315976298665),(765,117653516001335),(766,13651108587333000773682),(767,3383607),(768,133054732320815),(769,3449143),(770,963870386151374982),(772,3547447),(773,129207314800838),(774,3416379),(777,1711434386572542012),(778,80273610948675),(784,3547457),(785,14942313105852063088706),(786,2028448957264014187361744988487686),(787,80273610948709),(788,1035908187906162790),(789,1089951383434608754),(790,1080944184179867760),(791,15052993570294320398402),(792,1878064824006098994),(793,1040455771153162409),(794,80273610948636),(795,1116972981198831736),(797,3023183),(798,797203662216323101),(799,14698537165),(800,3514703),(801,3187027),(803,1053922586415644778),(804,125903880405126),(805,2810177),(807,3449175),(809,3514711),(811,3383643),(812,3416411),(813,3514715),(815,15705358563),(816,136355079839911),(817,122408203798455938494070850),(818,114363102478407),(821,3383655),(823,3449191),(824,63777848918064),(825,1121515068766748853),(829,3383659),(830,3416427),(831,3481963),(832,120960239395017),(833,100949254004974105169363023),(835,616567892894588977933123772566),(836,1026919683100868776),(837,810743601982406702),(838,4280068013498871275549),(840,3383667),(841,35063091988392191936053318),(842,3449203),(843,284755831186615783449415794710),(845,8892375604000108069040),(847,4464634542775094444088),(848,130307833036972),(849,21476286524),(852,614091105900292577526392905928),(853,614091105900292577526392914120),(855,508963937866702896),(856,1414180314733232157),(858,1914091971287842864),(860,544998782937727005),(861,1441288786332549149),(862,508963937866457105),(863,3440734),(864,3473502),(865,423371354281426970),(866,175937967996988),(869,409860005442240541),(870,13356375063347413663786),(887,80273610948632),(904,175925820325917),(920,9039931532844889342146),(921,1666466560019808338),(923,819735405792378934),(925,837749804301860922),(927,68915413320611903080284176),(928,9187564044322335940742),(929,927821796849270862),(931,963869287847886934),(933,981864992377716826),(935,481935743771099215),(936,1085496168627699916),(938,1121528813870399686),(940,1657386792527724561),(942,1711431637659377756),(944,121509995208909),(946,833266548525547670),(948,1040455772629491847),(950,134706416525492),(954,15089945614031377539106),(958,13208805619304965660770),(991,100949253964441708053258310),(993,3984920108318981578781),(994,133603012305043),(996,1121523315305275561),(1047,1094495120471548102),(1048,11677868081),(1049,196819561537603),(1050,196819561537571),(1051,1026942225639678146),(1052,8486434619646050132102),(1053,73148055835466941607329927),(1054,1445712661903589414),(1055,6308724784),(1056,3449209),(1057,3088705),(1058,36574175489444981777039408),(1059,175929444204561),(1060,128106997817542),(1061,3383599),(1062,13872496542763753201752),(1063,3383390),(1064,571996609764109550677930729494),(1065,544998783139381304),(1066,36574286196931022469922886),(1067,3383611),(1068,2028448957264014187371642338213922),(1069,3481959),(1070,1117010367546597430),(1071,544992735825428536),(1072,4464634545523806421080),(1073,1855549574715605048),(1074,100615380738099),(1075,74962256293719262832951494),(1076,1040456872678252694),(1077,8412692695292820635842),(1078,113813212455110),(1079,265743167696117786),(1080,118761216139469),(1081,129205167055014),(1082,11142297321521979711530),(1083,1661854653933240358),(1084,175929444204591),(1085,3506270),(1086,423369154989801494),(1087,131948912025659),(1088,8929206035155875651785),(1089,100617260548135),(1090,111225640025567413313937456),(1091,14429905050),(1092,1396182408629731366),(1093,8929206035155875692742),(1094,175925820325936),(1095,136355885252793),(1097,968374534997622918),(1098,132506722082992),(1099,70125741106289679358845018),(1100,132502896615594),(1101,837771247731761298),(1102,32438814588954),(1103,1044962122311065775),(1104,963850593868234838),(1105,3481935),(1106,3121473),(1107,508965587872251933),(1108,6308691997),(1109,8412710713539755106498),(1110,1040449725382910154),(1111,119861129502799),(1112,1026937277300465858),(1113,981902378725531702),(1114,125908712865887),(1115,544999332492312632),(1116,247725470517501974),(1117,1116925696628015126),(1118,3383639),(1119,16174932170),(1120,96768768712843),(1121,1117010361103884343),(1122,1117010367546572857),(1123,1040432131183337622),(1124,3416445),(1125,9187573042176412975271),(1126,14315123807345938333762),(1127,14698373270),(1128,986407080079573139),(1129,7932924192900087103622),(1130,102814740168794),(1131,12550586507),(1132,14430003350),(1133,9150283194377475915866),(1134,127005875372207),(1135,127008023118031),(1136,118211460325577),(1137,9187528005075795230806),(1138,1035945575462789254),(1139,1044962120432017583),(1140,127005875364010),(1141,8929260079443331440723),(1142,6308626461),(1143,126456320278589),(1144,133053390143549),(1145,11677442094),(1146,15704342589),(1147,13208413754460270542886),(1148,102816149790859),(1149,972895731307430035),(1150,74962293209726508034556072),(1151,16711983288),(1152,7158178974896976429231),(1153,3481969),(1154,131957301846188),(1155,36574249303445074409619530),(1156,8486430115490425069607),(1158,118211460325511),(1159,101716705263788),(1160,25568968760),(1161,63777848918072),(1162,279807395206457740615961870370),(1163,1670897591410032720),(1164,102816149790893),(1165,27649343544),(1166,270248416591085594),(1167,129205167063215),(1168,3122240455364105195389349438561857214248787978),(1169,2028404384168011861222355525255174),(1170,3416435),(1171,3088755),(1172,21475229725),(1173,4169446096401391386672),(1174,114363102060679),(1176,1666398390298755122),(1177,8486488679886424727686),(1178,9187573055923462799573),(1179,1053944579131490442),(1180,16643465271),(1181,270248416993689626),(1182,32439351459866),(1183,9150422825756194070571),(1184,8892357580805304344770),(1185,119861331779735),(1186,14429667475),(1187,1261591),(1188,129206509420683),(1189,175929981067312),(1190,13872496541113814548536),(1191,4243016880121228533786),(1192,13651108582383788974135),(1193,14020647011079904788537),(1194,4243021385370123313174),(1195,32644945174211963790794778),(1196,11745444009),(1198,1035926881885814886),(1199,1103514963975757970),(1200,132505044328583),(1201,968374537145409671),(1202,119860592590895),(1203,562165746292053944971454513336003915743298),(1204,1094492369678155803),(1205,1612416766616289350),(1206,132505916866767),(1207,16107552817),(1208,13872496536164938219545),(1209,16106528815),(1210,1396207697464320022),(1211,1711429987989159996),(1212,3023191),(1213,127007553347785),(1214,8043744287073070301279),(1215,8412683686994054316182),(1216,1089984367642452046),(1217,118211393167510),(1218,8412683685344585539734),(1219,1657386792460615728),(1220,127008023109834),(1221,1026942225773822146),(1222,120411020501200),(1223,118211594215559),(1224,1085481873164337325),(1225,936862535503896711),(1226,118761685573767),(1227,75264524642109965081100456),(1228,14698070163),(1230,131953543487656),(1231,74962293209726508034818248),(1232,1026940026482163906),(1233,1026938926433222791),(1234,8929264583050610270409),(1235,1121521666105114818),(1236,1089999760805240938),(1237,16644513965),(1238,8412683683694915371158),(1239,14698569878),(1240,120410953269398),(1241,423364756406353958),(1242,9187568547375831777492),(1243,13872496542762007986201),(1245,136903694680169),(1246,136903694032953),(1247,75264635363109006095352008),(1248,9187559531376926834827),(1249,129204361674891),(1250,1914089222441615402),(1251,8929061902373466046630),(1252,1695939),(1253,132505044336838),(1254,133049028091920),(1255,8486326530506415587462),(1256,125908712800351),(1257,16616688732438838669006218255830958086),(1258,1117012568180719711),(1259,8043708237934213775455),(1260,1085492868750647490),(1261,1121529363693240532),(1262,981897980679020598),(1263,119860592631832),(1264,1089937638129524783),(1265,119861130412127),(1266,100617260679225),(1267,125908444364895),(1268,7896134285344537362527),(1269,117661570195551),(1270,1053959974374162527),(1271,117661569376272),(1272,1089990964712218714),(1273,963883581632667694),(1274,1080981572138434655),(1275,968382784086392978),(1276,981902372282785819),(1277,1035947775424774239),(1278,56826413423925238221193367),(1279,119861129502744),(1280,100067235536942),(1281,14020034461607131578397),(1282,1080983771698561119),(1283,977398780709625990),(1284,8486321992267675230262),(1285,136905573990569),(1286,101167352160403),(1287,423388948615282714),(1288,75263602093174969743147056),(1289,127005338452103),(1290,127007620407462),(1291,136903627784342),(1292,21475295261),(1293,1630365194696540234),(1294,1121528813870252208),(1295,113650834045464184061886489),(1296,8892384613399460028624),(1297,1026940026482221263),(1298,128107064975561),(1300,1085494518957400233),(1301,3407966),(1302,544998783139414076),(1303,63778922938460),(1304,1080982672120635598),(1305,423371354281492506),(1306,16174932166),(1307,1657439569421631592),(1308,118761685926023),(1309,6308692016),(1310,8855486620551492485288),(1311,1950088878576943126),(1312,69521204589670402503540930),(1313,109413756493959),(1314,1121523865061089449),(1315,75264635363109006095343816),(1316,136903963369680),(1318,8486331036855090659496),(1319,51681006321693),(1320,15906570445),(1321,13208413754460270772294),(1322,950360688727310483),(1323,1121523315976634537),(1324,1441278886633922619),(1325,1094493471136735379),(1326,70126220951341723301773506),(1327,1914089222441812010),(1328,1121530463808970968),(1329,129206576603275),(1330,129206576603341),(1331,8670996651920655450306),(1332,1080992019110232231),(1333,616567288431679170616388649127),(1334,1085496168627699915),(1335,208923652759612),(1336,127005405601927),(1337,8892393607397393498168),(1338,132506923425997),(1339,75264118741673954950840514),(1340,72846451628433328431497410),(1341,5050916747325053835670998794993858),(1342,131955691233486),(1343,12322848430735546228806),(1345,1228827),(1346,544999332492058649),(1347,119859250946183),(1348,1040450275608510671),(1349,1121528814205984976),(1350,1612380482799722594),(1351,118761685827719),(1352,6308716592),(1353,175925551824921),(1354,101167352135815),(1355,6308724792),(1356,132505111232621),(1357,14295613486),(1358,100063209406518),(1359,8486466158589753491590),(1360,96768768532615),(1361,4746653365566915466453483746058440),(1362,2271889873848535090615370251567138),(1363,14020043460559512240179),(1364,569518614729860658275137683650),(1366,544999332492304409),(1367,544998782736490521),(1368,8486484121854260568154),(1369,508963937866678320),(1370,1067481768373346442),(1371,916177787583101432530488442964),(1372,1630361895557636173),(1373,123615579938415747535085574),(1374,127008761258150),(1375,127008090284167),(1376,27649310768),(1377,101167351947411),(1379,4243215057748501389391),(1380,981903480251351244),(1381,9187564043225576104141),(1382,1089990971021205705),(1383,14832845001),(1384,136903627743435),(1385,1666466566462398514),(1386,111838699131638170830815314),(1387,1094477526137757831),(1388,130306088231117),(1389,2150183021712667094620374800023562),(1390,75264561522081818073440455),(1391,8560329705972183711912),(1392,8929061901822569136274),(1393,1089998115900416135),(1394,136905574121529),(1395,1094499516303065238),(1396,70126220951343373106135234),(1397,9187568547375831818456),(1398,75264561580636860640370904),(1399,1121529364297220297),(1400,72846451646456523369586882),(1401,21475319864),(1402,21475319856),(1403,9187568545176003158217),(1404,2028384577127457100133599765872650),(1405,522480785271013458),(1406,616567288431679170618536394952),(1407,1058460275534569670),(1408,616566985978854322080776290498),(1409,1094493471136465043),(1410,8412692695292820660418),(1412,132506856317129),(1413,133606837706953),(1414,1026942225236975816),(1415,9187564043226314367183),(1416,4243021385370190667798),(1417,517946396499173398),(1418,127007553347719),(1419,1089990971155439762),(1420,1040450275608486035),(1421,74962256293719262833090758),(1422,1666466560019677234),(1423,9150620988537844391975),(1424,100615649837142),(1425,12618090910408166268998),(1426,8080624277619236724887),(1427,544998782736498744),(1428,14429667463),(1429,972895730904776839),(1430,819750794995089425),(1432,1711427238203187229),(1433,11812593707),(1434,299615645683329272013247643682),(1435,1711429985975631901),(1436,1445717609974202416),(1437,208928684867637),(1438,175925820301337),(1439,14905419600110645796898),(1440,819754099772031030),(1441,12214313014),(1442,1666398390298886226),(1443,981904030141407378),(1444,1035927981598785670),(1445,109413152407687),(1446,75264524660127665212825794),(1447,1053962173465280650),(1449,128106460790951),(1450,614091105752709613889171071176),(1451,11745443879),(1452,1121528814205984944),(1453,1103514961828012178),(1454,7969961822627082592394),(1455,1052283189531956009201350492207),(1456,14698602643),(1457,986390584720933002),(1458,517946396431818774),(1459,2176963526166969524246),(1460,252231818924048406),(1461,8892357585203820658882),(1462,73148055835488931839885447),(1463,873796744135131270),(1464,70730646787499311108415622),(1465,986402129056063623),(1466,1053944579131490459),(1467,117655328178225),(1468,1711431637256331309),(1469,2176963519569899757590),(1470,8486470663288824971398),(1471,69521315270132641979064454),(1472,508965587134144529),(1473,579422437386256546727319519370),(1474,8633913996643820191879),(1475,1040432681274695830),(1476,873794544776331398),(1477,125358755668103),(1478,64987400589598832329089163),(1479,7933036814229268979851),(1480,247724370334785558),(1481,752131377562066966),(1482,981902926401323098),(1483,8523413684433464967302),(1484,614091105752709606742278381768),(1485,104576031423286146071388186),(1486,1094495120404390089),(1487,1040455773166624934),(1488,69823804979453883109982342),(1489,599232499111764944048062873734),(1490,4908912642396202648349303235002568),(1491,1058448729051619463),(1492,11437499272096421175334),(1493,125908511481958),(1494,1044962121573064870),(1495,15369633904),(1496,127008761045161),(1497,1117024664621293736),(1499,1121530462130905270),(1500,1693419988063158328),(1501,175925820252177),(1502,100615448510550),(1503,117659959222411),(1504,1121528814071316649),(1505,14020043469356679004211),(1506,873799495061913738),(1507,7158165463545855164550),(1508,1121528813870399654),(1509,8597218681173656813736),(1510,986394982230483078),(1511,1103483076057931942),(1512,4243016879569727856662),(1513,6752183951195412414550),(1514,986403780873633931),(1515,70428415467721786926940354),(1516,1026937277166207170),(1518,128104917229737),(1519,15637799081),(1520,175929444237359),(1521,968376736503873622),(1522,1053962173465305226),(1523,9187568539678377894089),(1524,13087760490),(1525,752181411381821518),(1526,1032498819066746058076244385818),(1527,73146875099735434166681735),(1528,63777848885277),(1529,13356235439114648641634),(1530,13208386729564038815782),(1531,119859250905223),(1532,153825742750172195952898288667683769876514),(1533,120410483581067),(1534,614091106010991057464523587752),(1535,129206240805039),(1536,9039994569494434865302),(1537,599232499111751435999570624679),(1538,16175112368),(1539,69521204589668203077222534),(1540,1878063174201868348),(1541,70730646931632093517660294),(1542,8486466158037581258886),(1543,8412544060559849750675),(1544,8043712772873949372554),(1545,8080642284869578449030),(1546,14462490573459618586630),(1547,1121530463808970936),(1548,7158165463547801387146),(1549,873798944769106058),(1550,9187523484988258820246),(1551,9150675058121249792105),(1552,68915929865478614002499718),(1553,14698340499),(1554,1116991675178483832),(1555,878302542450212950),(1556,1089988765688963158),(1557,599235825428872510129172832431),(1558,13355924648408021327914),(1559,1094498968359288949),(1560,13651113095330339184727),(1561,20106601897586539520666268628722851846),(1562,136355684065397),(1563,124806650757288),(1564,68915671629080378624770198),(1565,564559297457987292910505246854),(1566,134706416476340),(1567,1089984367172657233),(1568,1090003059340124272),(1569,136354072559709),(1570,2028392006581302911773276692037642),(1571,73752297262757529670533266),(1572,1117025760709615670),(1573,5050926655077383331691285249196232),(1574,13872496542763753201720),(1575,68915671629080378624761991),(1576,2292159898610742275262896285294626),(1577,75264524628594219201986733),(1578,6936818046012461760659),(1579,100617126535337),(1580,968375087236792467),(1581,1040432681274720431),(1582,132506722099376),(1583,9187582063672540201140),(1584,1121529363692978356),(1586,1121521114201645228),(1587,11437247068317056942099),(1588,66526762164272),(1589,7896048721899419648086),(1590,132506923524303),(1591,75264524655624065786445995),(1592,8892294512816187367510),(1593,11745443889),(1595,8634058125025498710151),(1596,1657386792259280913),(1597,7708172336237054321208571025776666),(1598,8412706208291061620930),(1599,10884029392041627942946),(1600,75264524628591470892826800),(1602,62128715685935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577650,get4 s2577650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134444e89690b3d 0x1e8c0b4877102ce 0x2a320b4c03d0fea 0x72e17781c30972) (w 0x156444a80f70b51 0x12e42c8858d134e 0x1afc356866f094a 0x70c23f884f021e)) (q (w 0x29640e382490fe6 0x1fe41e98af5055a 0x1eec3f887710b2a 0x7c03a87a30522) (w 0x3de0b4803d0fea 0x3dc3d183d30539 0x16ac1eb81fa81ef 0x232413a805901ba))) (q (q (w 0x185c30c88570b9e 0x4bc41c40dd88be 0x9240e181c103ea 0x2bd41568a59038e) (w 0x1bf42a0871f01ba 0x1fb44f1859f0332 0x15ec3d18291045a 0x7c03a80f7007a)) (q (w 0x2c84055893281bb 0x29bc23d416981ca 0xf145ea41998b1e 0x1fc44d3843103eb) (w 0x14d40cc41fb8f76 0x303c60c81fb0b22 0x1fc40ed81dd0526 0xdb44c341998f76)))) (q (q (q (w 0x240c30b867b1436 0x263415542598c3a 0xd1c1dc429d98a6 0x119401c88c11142) (w 0x2bbc14e89d9072a 0x1eec3f8829318a6 0xe65e081690b2a 0x276425284311375)) (q (w 0xe40e181cb021e 0x9643fb81990073 0x1eec3f881690fb6 0x186446486170cd6) (w 0x1fe43fa87f308fe 0x22820b4c01f0b2a 0x34406a8bbd17de 0x1fc401c4199803e))) (q (q (w 0x185c33581990f76 0x1fcc23f86191192 0x7c2ca87f90fea 0x1fdc2858bf28073) (w 0x5a423f81c70072 0x1fd43d182910fe6 0x19ec2ca81990ff2 0x7ec4e040398c2e)) (q (w 0x30ac0728b21014a 0x7c2ca81990262 0x3e40fb80b482d3 0x74405c811d0b56) (w 0x19b436c89251192 0x163c25c8559094a 0xa443a287ef0b22 0x306205ac47f0f46))))) (q (q (q (q (w 0x29aa0e5c7bb03f6 0x72c5068c0f18a6 0x49c37e8b3d016a 0x9240a381c3021e) (w 0xe457a82ad038e 0x1fe40cc81690fe6 0x1fc406e84370b2a 0x1d43d182910f76)) (q (w 0x3dc01e87f5003e 0x13444fc889c8073 0x16e4032847080eb 0x215c13981f70db2) (w 0x1fe430b803f0042 0x165457a889d0bc6 0x59c03a843709a2 0x1fd407b80390ee2))) (q (q (w 0x1d143dc8291007a 0x49c4e340218f46 0xf62ad872c8073 0x1d615b82bb0809) (w 0x43c0da81c305d1 0x75415840b5838e 0x3de14f871c81bb 0x15da0b4c4db0969)) (q (w 0x185c135419987ce 0x93c36341b5909e 0x179437941cb8d9e 0x73c41f41fb9272) (w 0x434009844c84b3 0x46c17382a28527 0xa6e40a829a853b 0xbbe37482510d9d)))) (q (q (q (w 0xcd615782ad039a 0xd6602584ff1569 0x1f2a1b6c29f0e55 0xeae15d87bd0e9e) (w 0xf4e3ee80cd0e39 0x16421ebc12d138d 0xafc258444d89a6 0x21e41b64471858a)) (q (w 0x5c39f44b5855a 0x73436744d1801a 0x13fe49f882689f7 0xe422dfc28f0d91) (w 0x15dc2c745c7882e 0x179619687288bc7 0x1642307c2e70951 0x142c3f3463992d6))) (q (q (w 0x944612466d8fca 0x5c31a46d59682 0x18b239fc013001a 0x1e8e009800d002e) (w 0x1ff43a487bd10b1 0x224633d84f69073 0x16aa485c56f182d 0xe7c312492f8d6e)) (q (w 0x163460e876c873f 0x674149476d8b22 0x256e08d8bf4927f 0x209c41683510f65) (w 0x209a1a8c7d7102e 0x208a4b4c7b302ce 0x25da4b5c7af02ce 0x343a5498d8d5a)))))) (q (q (q (q (q (w 0x1e8a4cdc0170026 0xb9c40e47a39022 0x266e3ff899a9373 0x104a268c6df09a1) (w 0x14044c449bb9636 0xbe45d589ba93f3 0x269459288ac9377 0x2c6c4338bb31512)) (q (w 0x128417c8bab073a 0x12844dd48ad89d2 0xf5e08183d6934b 0x222a4ddc49b0961) (w 0x283617c8a8907be 0x30ea513c2f90825 0x292e009810d001a 0x21aa52cc4bb10bd))) (q (q (w 0x21ae17c89890582 0x281a535c4d707ed 0x271a503c02b0816 0x26a24e3ca4d1806) (w 0x142c51749a98a16 0x4b40ac84b294df 0x1cfe392873e825b 0x2f12540c9771009)) (q (w 0x18b2546cbc7026a 0x2aae314863714b2 0x288e4c78a231329 0x2ad637480650fd5) (w 0x13520d5c1ab06d1 0x54613436985ae 0x2b161f78be289ab 0x2bc23dfc46d0f7d)))) (q (q (q (w 0x98c60e4af185b6 0x23f660288fc960f 0x28c257bc2d715ed 0x3a457c4a3187b6) (w 0x2c960748c4495f3 0x320228dc4950a35 0xaec21c4b2f85aa 0x274e07589d28873)) (q (w 0xa72155c1090555 0x23fc262429d88de 0x135600c84d4898b 0x2e6a578c2cf15e1) (w 0xc8457b4b4188da 0x2bde1668b2e8643 0x3c2235c46b0d2d 0x213234bc0ab014a))) (q (q (w 0x2cbe3f387e31302 0x18025a8c69701c9 0x20ec5624b9b8746 0xa4a41dc0af01ae) (w 0x11fc2354bb38342 0x1e9422f871688d7 0xe441738800976b 0x142c2d34bdb8806)) (q (w 0x2fce03a87b897c7 0x2002601c4631661 0x3ca607c727019a 0x4c42744c1d840a) (w 0x30ee2108708984f 0xf247ecbfd11f9 0x27c42d685a908be 0x14446014bfd8b52))))) (q (q (q (q (w 0x6a60d488fc9807 0x31161fb8bdd11f9 0x141e25280250a0d 0x19b41bf8bfb0c8d) (w 0x169c0b085310a16 0x158c42c41618976 0x2cc42d48ab907aa 0x40c01c4ab9852a)) (q (w 0xd4e48a83528073 0x2e7c4d281551159 0x26964fc88ad873a 0x28d24fcc45f0fb9) (w 0xda416f4c5385f2 0xda62cc846508ce 0x3162631c15d04e5 0x5cc1494c75840a))) (q (q (w 0x320e1048c589903 0x2412468c0a911a1 0x7042458379034e 0xde2482c17f0686) (w 0x1f2c48a4c878096 0x31442d347578eae 0x314647882ac922b 0x18d2644c9c91711)) (q (w 0xaba645c0d3019e 0x33c31645ef8bde 0x15045d14c8d81a6 0x3445de88d2991f) (w 0x33c06986369923 0x325617387e89927 0xf1c16a83db180d 0x325e1d185fc980f)))) (q (q (q (w 0xe442018c95103d 0x301e6038b7c992b 0x315a06ec25d01b9 0x49c0de4c5783ba) (w 0x20c52a4c9983ba 0x16c41e588cc94ab 0x326e008803b078a 0x324264ec94106f5)) (q (w 0x2a7a648c3ef01aa 0x11fc6164c9f9612 0xe7e1d3839e9943 0x1844156886504e9) (w 0x16745b143a78c3e 0x59c44e46118012 0x184609786108c3f 0x2d8e0058b7315c1))) (q (q (w 0x27b25b9c5950156 0x7342f781670b32 0x1c743d086d7051e 0x2b84010810f08de) (w 0x2dcc4f980ab0016 0x2d7a308c6110b2a 0x186430e88c900ae 0x73c14f850b055e)) (q (w 0x18425afc47f00af 0x1144208461181ae 0x184630880b1085a 0x166c1418c77048d) (w 0x244f1897d0042 0x91a5b9c6110062 0xb454382838506 0x2dcc058842d0826))))))) (q (q (q (q (q (q (w 0x2ac07246118c22 0x1212308c61116e7 0x185c123885703ce 0x59c2f782af021e) (w 0x328e19b89a6890b 0x1c743d0828f0909 0x27cc01081cd08de 0x166457089ed025e)) (q (w 0x27bc055800b0b2a 0x28c651883c4994b 0x329605588cf1949 0x39406b859516c5) (w 0x7925b1c0ab194a 0xfd43494ca582ae 0x55c64043f187e2 0x221a1fac1c3038a))) (q (q (w 0x2c570898f08a2 0x2c44678b630162 0x2c9a349c59516c6 0xa7c38b48cf853e) (w 0x18045938b638522 0x1dfc4798b269903 0x329e24684b691e7 0x23cc59789e10b09)) (q (w 0x25bc158861b1082 0x128c619858693c3 0x185c30d866b1082 0x2acc42383870712) (w 0xe1e12f84bb03b2 0x22fc4b083930d51 0x1fe423f8387140a 0x22d400e89fb0b2e)))) (q (q (q (w 0x1fbc30887fb115e 0x166c3fa89ff0db2 0x244f18b21150e 0xa0a308c6930062) (w 0x2c845438611026a 0x1a4c004897d0062 0x221c2cb8a868c23 0x221a457c6110d26)) (q (w 0x1a4e3088693150e 0x25f6400846d0fc5 0xa0a590c00b16d9 0x2c400588871076) (w 0xa0e45786930c22 0x1846402846d0fcd 0x27c2349c46d0db5 0x1c5a457c98108da))) (q (q (w 0x192c20049f197e2 0x192e12f84210562 0x2cc2597c0d501c9 0x244a5b6caf5114a) (w 0x824f8c9f10522 0x2aca619c0310b2e 0x291a654c4bb04be 0x2bc6194cab8ada)) (q (w 0xecc4bf4cad8b2a 0x223a657c38b1162 0x320c2ab842d084e 0x8241e08a5b111f) (w 0x309412f82b29907 0x1c9436f849f101a 0x4243ff88110e06 0x32bc23c810b020a))))) (q (q (q (q (w 0x320c5e98887088a 0xc414185930cbe 0x16546198cad11b2 0x211c2df86d0984b) (w 0x17b434345bf855a 0x7040f281071356 0x90c07285c9008e 0x2f4c2aa8551139e)) (q (w 0x30944e88b7d0782 0x16540188c33195a 0xed44bf45ed8506 0x27c21dac9830032) (w 0x10ac440468784be 0xde44818a369103 0x241c42683290d4a 0x1a9625d850b082e))) (q (q (w 0x213615f82c106e9 0x27c616182bf081d 0x25ba51bcb810035 0x472612c1c70382) (w 0xde248bc50b122e 0x19c37d4c33961a 0x1bea641c46f0fc6 0x11bc3f54cad88de)) (q (w 0x2bc64880e49963 0x32ce61189e89923 0x18a4315855b0d49 0x1a9631686370c8e) (w 0x3fc07d826d178d 0x245a5e3cc2304db 0xfc442a837f07f2 0x156c25d847f08f6)))) (q (q (q (w 0x191c314862b0d4a 0x24cc31688a10c6e 0x17b42cc82831846 0xfc422585b287e3) (w 0xfc61418c910506 0xfe601081d91905 0x16741fc8cb10041 0x32441f889f513de)) (q (w 0x15c34543f18506 0x3ec4d38c1b0e7e 0x19244e480fd01fe 0x2fac57040578506) (w 0x11fc2ce863f00ae 0x18b432386290c56 0x16641b585ed0506 0x308c141893307e2))) (q (q (w 0x2cbc4688bd280af 0x15c1f780af085a 0xe6202bc3f10506 0x19b45b643f98642) (w 0x764237871d0f42 0xfe423d84570042 0x2f544d3859d0b32 0x5406a89ef1462)) (q (w 0x308c4fa89e713d2 0x15c1f885ed0506 0xec456e830487f3 0x10b45be849f0826) (w 0xfc402b83f9015e 0x1c7a02bc5ed0506 0xfc636c81d9114e 0xc43f6805d0fea)))))) (q (q (q (q (q (w 0x821fcc057140a 0xa0c45080e5019e 0x15c1fc8031177a 0x207c4778b2687f3) (w 0x1a2e44383f88c93 0x7041bc85050309 0x49c4d581e508f2 0x2b0c20889cf048e)) (q (w 0x1a2c067808100fe 0xfe4057828311a6 0x26fc1ef8afc8d17 0x1a2c216849f0822) (w 0xfe402b8881015e 0x122c2cf468b8bda 0x25640e081e5034e 0x2b1402480471746))) (q (q (w 0x2bc3458011110e 0x15c2f6828307f2 0x206040888687f3 0x278c0578b7d180e) (w 0xa0c2f6805707f2 0x1aa424d8a6c80af 0x1d4424d86aa87f3 0xbc44cf83650bdb)) (q (w 0x2b441bc468b86f6 0xde2354c2df0d4b 0x2e644d046ab87f2 0xfe41928a6c8e7f) (w 0x1a1a19fc379067e 0x269c19f48558ab6 0xdd4160844b12da 0x16643a8849b00d2)))) (q (q (q (w 0x15c1c982830c7e 0x1c7c12f85bc86eb 0x82440c0310fda 0xe4c1418c9f0b36) (w 0xdd61ba803100ae 0x14da468c2831921 0x1cfa469c49b093a 0x260c1c988d3085a)) (q (w 0xdd41f784d5015e 0x30cc208473f80ae 0x260c469873f12da 0x15c1c98375015e) (w 0x1cfe14f88b686eb 0x1bec38e855b1509 0x8423787e90fd6 0x32ca499c417122f))) (q (q (w 0x260e1ba89e30506 0x260c00880d503e9 0x8423787b705be 0x24cc218843313ce) (w 0xdd44f185950b3a 0x842108cb083eb 0x291401b4917922e 0x27a201bc4dd064e)) (q (w 0x245a193c0150032 0xb7c01b85950b3a 0x11ec23384650892 0xc244f1805703ea) (w 0xa0c1ba832713ce 0x8448b8cac806f 0x1f8c2fe87e883eb 0xdd42ce89e28613))))) (q (q (q (q (w 0xd1c06883b88bfb 0xee64f1846513d2 0x2eec0b388910c2d 0x2f2c11e85909123) (w 0x22444f98c57038a 0x27bc194804b01ca 0x1f8c4f6847f0f42 0x354010846f0fd2)) (q (w 0x17f40fa85990772 0x279c4ec84790b2a 0x15c01b8395064e 0x22461ba89e30506) (w 0x85c0fb811313e5 0x1294184811d08b6 0x6243358691047a 0x2864009861701ca))) (q (q (w 0x282c25c824904c6 0xe6c1ef858b0b1e 0xec06a889108aa 0x16644f6847f0772) (w 0x1f8c3f4871d0f42 0x7d423787df0f6a 0x11e42ca85fd0042 0xdc1ca89d908ca)) (q (w 0xa0c4f189e7064e 0x2dfa01bc37500ae 0x2f5c51041138152 0xda08ec599088e) (w 0x11b43d2418991a2 0x117c59841f78f42 0xc263ee871d0f42 0x1e9441c81631139)))) (q (q (q (w 0x1594184846d1006 0x16142c384c30982 0x186430d88c91082 0x4c0e382110562) (w 0x39462b8c450186 0xf042aa89d7139e 0xa0c0578b7d0b3e 0x97c1a5841712fa)) (q (w 0x147428489d513be 0x27444d0899f0a3e 0x10ac1f784d51492 0x62401b805708f6) (w 0xdc1418ac506ea 0x1c7436587a08773 0x2b3c18244c18fba 0x2d544d044c38826))) (q (q (w 0xee4261842d0856 0x2bc26a818913a2 0xfbc1ba80570506 0x32444e84189806e) (w 0x2bc26a84131342 0x6241cb8395060a 0x15c1ba803707de 0xf6c21a40378506)) (q (w 0xd04222845480af 0xafc1798057178e 0x6264dd8b1a80af 0xb0465142f380ae) (w 0xbcc1dcc37906eb 0x1654246828308f6 0x1dda2fec0370b32 0x20c411e8291090a)))))))) (q (q (q (q (q (q (q (w 0x1ea4406889f0966 0x17f424d881111fe 0x166423d848d05e6 0xdc141859d0b2a) (w 0xa0c02b837a85e7 0x15e179803712da 0x134c29e81a703bd 0x123451480571516)) (q (w 0x16742ca85991856 0xde202bc03705e6 0x1fd202bc0570896 0x1b642cd81d9114e) (w 0xc43f6871f0042 0x77a2fec05705e7 0x269c29e889f0a3e 0x22043fd8a8b09a6))) (q (q (w 0x166c24687f91452 0x105c4ff80210b2e 0xdc3dd88b508f6 0x15c01885fd0fee) (w 0x165c6148bf08d97 0x27fc38f802104be 0xc43fd87778062 0x1b2c22b80571063)) (q (w 0x1d442c98aec9103 0x2a2c2698365134e 0x17f43fb86cb1102 0x15c01888b50f76) (w 0xa3c2f74057806e 0x1c743d089f302ce 0x132c237810f0262 0x1664246802113da)))) (q (q (q (w 0x27bc0ec85950b3a 0x27d414189e3006e 0x16740fa436580ae 0x7d22fec5950bdf) (w 0x11ec2658ae90e82 0x16641b4848d1856 0xc9c1b285950b3a 0xa0c02b89e313ce)) (q (w 0x3d45cf4057806e 0xd9617c8b1916ba 0x1b2e02b88df006d 0xef4203848d10cd) (w 0x1d464688056877b 0x220623683850db5 0x1dbe3b7846d0ee5 0x1612349c6930dad))) (q (q (w 0x224630d8841115e 0x1e92453c66d0611 0x11b41c288031702 0x164c2cb88a7914e) (w 0x211c30c88c91122 0x105c4ef825f0d26 0x29244ea861108f6 0x2246365875100ae)) (q (w 0x221a453c8a70c21 0x2bc23a8411075e 0x16fa1d7c89100ae 0x229c12486b70c42) (w 0x10442aa85970486 0x2bc30884750d26 0xebc2c9889100ae 0x1c821d7c6cb0ea2))))) (q (q (q (q (w 0x227a3a8c71d08da 0x1214048813115ce 0x12e4401853d038e 0x16b42c3846d176a) (w 0x232442085970612 0x22dc30c861b115e 0x14743a8829f1432 0x277c12f8a730a12)) (q (w 0x292405786cb13aa 0x11ec4d0842b082e 0x234c02b83ef09aa 0xa0c64883af006e) (w 0x97c489430980ae 0x2bb414f89d5115e 0x115c23a87510892 0x234c18483690d96))) (q (q (w 0x15c1f784d5075e 0x12bc1234485806e 0x1b2e20884130aaa 0x12142c98a2108ea) (w 0x234c02b80af0612 0x261a02bc3af006e 0xecc544430990ee 0x121645889a1075f)) (q (w 0x14e444f89ab121d 0x11f428484b90486 0x15242d4858303ce 0x1a4446488411262) (w 0x185c30c861b100e 0x97c4898a1908be 0xa7c53089d5115e 0x1d444ef839b07be)))) (q (q (q (w 0xe544ec89a10822 0xfbc26a80af00ae 0x21de46889d1006e 0xf1a448c47900ad) (w 0x15c43b8a7d0102 0x2bc46888910822 0x2eac17c89ac878f 0x2bc26a83c70716)) (q (w 0x15c01b84a107de 0x27d435e871c878f 0x8425c84d308de 0x12341908a5d13de) (w 0xdc2ce859903ea 0xa0c193805706fe 0x1c220fac3c713c6 0x1bd2193c82b0c96))) (q (q (w 0xc240b384ff0c96 0x209c32587068613 0xf5e31983d68c97 0x192c274810f0611) (w 0xfb401b837f064e 0xe4c4b7838f0716 0x300c64d430980ae 0x227420080c5083e)) (q (w 0x25ac45e88c900c2 0x1cac41187090f5e 0x1d6c3e7880f0dca 0xac455986170c32) (w 0x162c2c784b90492 0xdfc1f6896f0612 0xe2c1c78393078e 0x7d424683d700ae)))))) (q (q (q (q (q (w 0x309a030c39b006e 0x257c03081311382 0x2541be845505c2 0xe4c59780d50682) (w 0xf1c448802100ae 0x16742cc848d07ae 0x1cea030c03703ea 0x1843168647146e)) (q (w 0x15c1c9837f0506 0x308c2cc859d03ea 0x2812030c05708ee 0xe4c030828385e6) (w 0x18602b83c703ea 0x1820fac23d01c9 0x244445342f38b2a 0x90c4ec829f0492))) (q (q (w 0x15541d987510d26 0x278c44880af0822 0xc426a805713a2 0x1842cb859305e6) (w 0x2bc5d58cae8613 0x12842cb83090042 0xc426a806100ae 0x2e0a01bc03705e6)) (q (w 0x16a202bc01100f2 0xcdc4d040619222 0x46c5b442f38582 0x32a43c9430984a2) (w 0xc9e01b87970de6 0x268219bc1d91565 0xf1e1bc82c10672 0x8cc2c181e7185d)))) (q (q (q (w 0x20643ec82de8803 0x1d9a274c42d0856 0x1c543c9879516be 0xdc3cb87990f36) (w 0x11944558a7a8c67 0x1a2e46f868a8c97 0x1bba43bcc4b137d 0x236c39d862b155e)) (q (w 0x11542ce80d101aa 0x2d8407e4891886e 0x29b429d84d703be 0x101c448835f067a) (w 0x123420b8037172e 0x97c53944079342 0x229e01b879b0de6 0x26c2455cab50f01))) (q (q (w 0x101e20382ff015a 0xd42324c6491041 0x23cc3c043519902 0xd4649c864906a2) (w 0x105c4488409135d 0x1e0c23f89568c93 0x1c543c987950ece 0x35c1a880370f32)) (q (w 0x192405680e50186 0x101c1fc899f0a12 0x24da1a8c527082e 0x3542288b89131e) (w 0x22421fcc0e516c2 0xfe420b80ad0812 0x1ecc4a38bd087f3 0x29cc416872f0e1a))))) (q (q (q (q (w 0xd7c22988a71272 0x105c1a8859d07f2 0x2cb436743519342 0x114601b84078f12) (w 0x192640f88cf0e4d 0x23643b3c0e308a9 0xd42453c2c30582 0x3921a8c8a711a6)) (q (w 0xbfc44888bd88a6 0x123420b8867077a 0x18ac483862885ff 0xcf431686370c8e) (w 0x2784455433d8652 0x105c17f84511272 0xef61c28b8085ff 0x1e243ca86cf0f06))) (q (q (w 0xdb445b48678f2e 0x22f41fc48ab9882 0xbfe45382ff0b3a 0x102c22a81890679) (w 0x29c056840901c6 0x2684246841705fe 0x210c2df4189914e 0x1eba17fc8ab129a)) (q (w 0xcf6414872b129e 0x207c393894f0f55 0x210461a858487f3 0x1b7c36a88470c36) (w 0x41408488111032 0xdc1a881890216 0x1cfa0c4c595082e 0x644eb4351915e)))) (q (q (q (w 0x1d42204c00f002a 0x24e44ea841706a2 0x22f601b818913ba 0x233e3a8845f12c9) (w 0x26c060803313a5 0x58c1158921010e 0x247413b81e702d6 0x26c01a862491a3)) (q (w 0x32406d89210182 0xa845da88d1018a 0x2440ee899b0b2e 0x1ef43a48803119e) (w 0x147c0e385ad08be 0x2774539853d0a12 0x125c1a58693006e 0xa7c45b85650ab2))) (q (q (w 0x1864464861710ae 0x21042c384b90b96 0xd63a88a190c36 0x14bc2d6888113f1) (w 0x30428587568183 0x76414f85650ace 0x161426484c70d26 0x232442089030b0e)) (q (w 0x211c30c861b0c3a 0x268445e80350c22 0x277c34989390812 0x27744e889d50ea2) (w 0x105c01b82690312 0xe140ec86b4806b 0xab44c089cd0c3a 0x166401a40db916e))))))) (q (q (q (q (q (q (w 0x1bac55687168313 0x164c1a8451f807a 0x27744ef8253082e 0xd43a889d5006e) (w 0x1cfc39240358312 0x11b44014189986a 0x1844336850b0d6b 0xeae1d587b48e7f)) (q (w 0x1f9201ac4750069 0xdc0fd46b58d6a 0x22dc4d480da8eaf 0x22f64558881853e) (w 0x142c2408ab71049 0x233403085d90c86 0x190e249857d0976 0x26a42ad8c3f0a55))) (q (q (w 0x1f2c32148cf8b06 0x211c1c28b388c87 0x1c74364872903b2 0xd423d48d18e56) (w 0xa7c61a891291b7 0xb7c392859511e7 0x236c22b846708ca 0xd601a89f10eae)) (q (w 0x15f44c08c791399 0x110206dc0db00c2 0xf4c49e83ad09de 0x1f743f287a100b2) (w 0x185c32b8913092e 0x186446485ad0b9e 0x1663a8829f1432 0x2fb406280c90b61)))) (q (q (q (w 0x45404881db1336 0x3e4019814f0222 0x1d2440187a50a26 0x2334311805908da) (w 0x186c1d5803713ba 0x16b439f8913092e 0xa7c50c86191192 0x135c21281c70ea2)) (q (w 0x267c29d82a10972 0xfbc2cb853714e6 0x22bc349844904d2 0x244c2b385650ab6) (w 0x1ad4288873f0a12 0x286430c88c90b5a 0x275401b89dd04a2 0x1d4414f88db08ae))) (q (q (w 0x1662c9803513a2 0xa7c02c88af1225 0x94446d84570ea2 0xdc01a89dd13aa) (w 0x1660ec8066806b 0x19e01a859513c5 0x19c01a85ef13c5 0x1b3c1598796806b)) (q (w 0x1d8401a40678e2a 0x1e340338a9c818b 0x79c5c7896f1172 0x10442ab809516de) (w 0xf741f3868b079e 0x237c234865f05ba 0x11240fd89f1018a 0x150401a803708ea))))) (q (q (q (q (w 0xdc0fd8a1880cf 0x1adc088c621018b 0x29ca0a7c29f12ee 0xdc0fd841715b2) (w 0x2724033847b1342 0x58c0cd43ab806a 0x174428981d100a6 0x208c37287af103a)) (q (w 0x14e14f875b0f9e 0x25344008a031035 0x2324420858700a6 0x186430d85650ace) (w 0x14e14f80c5116e 0x1ca439381d91089 0x21ac029872b0d92 0x7ec21384170b2e))) (q (q (w 0x27244d0834b006e 0x19c23d80350756 0x1b7c1598bae80a7 0x19e3ff880d0e4a) (w 0x16b428488df133d 0xacc30c882b1192 0x1ba422f829f018a 0x14c40488270e5e)) (q (w 0xdc0fd803500ce 0x2094159880680a7 0xf42ad89cd1882 0x142c25d869e807b) (w 0xa7c1b687290e4e 0x22b401ec03d1226 0x7ec24684570d16 0x1aac01a419b806e)))) (q (q (q (w 0x1b8c48386e68757 0x18841bc88470652 0xeac455894d0d4e 0x105c213886b0c92) (w 0xdc0fd819b08f6 0x267a029c053006a 0x11ec284842710d6 0x20ac464868b0b5a)) (q (w 0xa7c06282b30c32 0x1cbc62186e91272 0xdc3cd8809006a 0x19a029c053104e) (w 0x14c01b87911272 0x3940678b7080a7 0x2e3c17d840b1712 0x19e4e4803706f6))) (q (q (w 0xe1c08f809b1721 0x123c38186df03b2 0x11fc0cdc0370f22 0xeae0538b02870f) (w 0x1cac402845f0079 0x166c5e882c8875b 0x1cdc07f80fb0c6a 0x104404a80a70c56)) (q (w 0x298c4e48037121a 0x2ff207dc47b0892 0x2fc436440ff853e 0x29c07e42c9939a) (w 0x298c4e480fb0822 0x21c423440fb921a 0x164c23d80fb07ba 0x3ea1e7c03500a6)))))) (q (q (q (q (q (w 0xf1c01a40fb9866 0x188442386de878f 0x94c405894d0d4e 0x234c38187a3073a) (w 0x42424d88190f22 0xf1c0858499020a 0x14c01b83cf082e 0x29c1da4053806a)) (q (w 0x1e4449c88f2878f 0x115c4c585950e4a 0xd44e4803708f6 0xbcc1bc43cf80a6) (w 0xbce1e78053006a 0x66c0ef853d1021 0xdac406806708fe 0x202c084810507de))) (q (q (w 0x166424c849b073a 0xbcc40c8595102a 0x14e0298035079e 0x19e23d84571062) (w 0x6220cdc84d0069 0x1fc440c84210b2a 0x1124033819b1316 0x14c01b847b03f6)) (q (w 0x66e2cb801e80cf 0xbce01b80530062 0x1fec46185bd0e3d 0x1fb44598067082e) (w 0xc417987f9006e 0x2efc07242f380a6 0xf3e01b8349088a 0x1a9a220c59505e5)))) (q (q (q (w 0x29b425c85870222 0x19c1798599082e 0x3122088c03703f6 0x12e4259810f046a) (w 0x17fc42085850b0e 0x39430b861b012a 0x147c08888ab0b7e 0xdc0fd859d08a6)) (q (w 0x2c544488599091a 0x1104029843507b6 0xbcc01a884d1316 0xbfa088c067082e) (w 0x44419f86490b3a 0xdc0fd8067082e 0xd617980350882 0x27c5e8859d0f65))) (q (q (w 0x1e6c416870d0e5e 0xdc22080350ff6 0x10d201ac2f300a6 0x14c033803505ba) (w 0x1fa42368806806b 0x10ac567847a80a7 0x9da033c03513c6 0xa3c0b3806507a6)) (q (w 0xd447080668223 0x1fec22b877685e7 0x19c340803105e6 0x2c7c5b44067806a) (w 0xbce01b879b0f02 0x10ac17b8447081d 0xcfe0ec892a85ff 0x207440d88ef070a))))) (q (q (q (q (w 0x16aa220c7e30dc2 0x584232c36d1882 0x186430e88c91206 0x2f443d741618562) (w 0xa7c495446d9052 0x5843f58827070a 0xdc0fd88d103b2 0xb2616486e882c3)) (q (w 0x29c220846d02c2 0xc7451c88d1012a 0x1674223811d10ce 0xb5c16982cd0b2a) (w 0x112422b803703f6 0x19c215847b05fe 0x4760338599006a 0x17f20b0c1d91951))) (q (q (w 0x1c7208ec067023a 0x186217fc71f08de 0x1fa218ec9f51812 0x19a220c7f908de) (w 0x31245f844ef8b2a 0x11ea28fc0370e2a 0x10ac033840f03c6 0x78e01a811d05e2)) (q (w 0x159e08e897b0069 0xdb438f80590e4d 0x16614f86c9053e 0xd22decb0508f5) (w 0x25c22f7c11d1612 0x30a46208841183e 0xab4489861b0ab6 0x16601b81fb00b2)))) (q (q (q (w 0x1cbc413814f1055 0x159c19785ef00b2 0x47403384570892 0xb342de84ef03c6) (w 0x47401a82d705aa 0x16614f8060806b 0x1cfa033c09f1171 0x278c2168a610b26)) (q (w 0x45c08f8922823b 0xec45c8b9103e2 0x125c2618b89012a 0x19ac41988350422) (w 0x71c2c584b90c2e 0x26fc29d890f12fa 0x16b42848acf13a2 0x41c15686191192))) (q (q (w 0x163c50582670812 0x292422b89130ab2 0xa7c4ee89df049e 0xd44f1842d0ea2) (w 0x265449b414f806e 0x7dc289814f0012 0x243c2c985970d6a 0x41c28483ab0a76)) (q (w 0x26fc2c78a0b04ce 0x47456789d1085a 0xab430c88c90b5a 0x93c22b89130ab2) (w 0xa7c01b89dd13be 0xd44f18a490ea2 0x9242ac8912823b 0x1e220a7c5910b16))))))))) (q (q (q (q (q (q (q (q (w 0x78e01b878b08de 0x7c637d846f0df9 0x155a08ec5950239 0x15b41d9858f1136) (w 0xcbc3528468865f 0x237c32f83ab006e 0x164c23a8035023a 0x1d74394411d8b2e)) (q (w 0x186414f836d1192 0x2a3a197c2b11226 0x4740cd42fb85f6 0x66a08ec031006e) (w 0xdc018811d1492 0x142c508411d806a 0x1e5438a8797053e 0xdc1978249049e))) (q (q (w 0x41413388fe8337 0x165408e432f8216 0xf74170888a823b 0x25f453b847f0946) (w 0x102435a873f15da 0x278c57584b900a6 0x2bb424544c393a2 0x31e42088611161a)) (q (w 0x9cc260809502ba 0x166c0fb81f317a2 0x278c57584b900a6 0x1874481885713a2) (w 0x23242d684c30a12 0x19ac22b829f0c32 0x93c3a88a190c2e 0x11d4567803713ba)))) (q (q (q (w 0x1b8a260c4490d26 0x111c5eb44c398f2 0x2bac4f8898b09b2 0xdc23a84c1065e) (w 0x2bbc18e82ac89df 0x27b44c5829f049e 0x13bc4f582ff03c6 0x1304224847508ae)) (q (w 0x1e5a18ec037065e 0x13be3c486cf18f2 0xd426085990639 0x134c574431d823a) (w 0x27c5e887a08983 0x78c01b801f08de 0xbfc0f884410b3a 0xd418e8a4913c6))) (q (q (w 0x2b441a442ff823a 0xd401b8379171e 0x41c487853a863b 0x163c2d682670a12) (w 0x244c30c85591192 0xd401b829f1432 0x9aa2b3c47508ae 0x1c4c23f811b107a)) (q (w 0x1b24394872d0e4e 0x137c57684b90ace 0xd401b832f15d6 0x1c522dec475023a) (w 0x2bac26f85bd0ace 0x47401a8037065e 0x734338456788ea 0x1c543678559053e))))) (q (q (q (q (w 0x924500824f0b1e 0x112422b831d0ace 0x11d401b803505fe 0xcbc17f8be701f6) (w 0x11d408e8035006e 0x3ec46f887681f7 0x11d417f811d17ce 0x3ee01b8035065e)) (q (w 0x166c1bc835d079d 0xc407d801f05fe 0x28944c540fb806e 0x11d408e8aeb109a) (w 0xbfc07d8037065e 0x11fc3be40fb806a 0x2a2c29b89fb0972 0x19ac46485ad0a12))) (q (q (w 0xacc30b8619140a 0xbfc22f829f1432 0x1c7c08e87f90fda 0x22cc12780310db2) (w 0x3ec52489ff006e 0x292401887f5006a 0x2f0208ec03501f6 0x265c26984b302a2)) (q (w 0xdc19783b8863b 0xd407d847b05fe 0x22d4533411d823a 0x10cc08e884d0b32) (w 0x3ec524847b0862 0x58201ac03505fe 0x20e207dc03506fe 0x144428984250066)))) (q (q (q (w 0x21c27980bd0176 0x15c4115847d019a 0x57400984b3127a 0x71422d81dd0a6a) (w 0x43c0f381e90386 0x275c04a8b7b16ce 0x28e420881f70542 0xeac1d985971482)) (q (w 0xe544d0803713ba 0x27641e5869313c6 0x1d4401a89d10812 0x17c2d8403393be) (w 0x22245b4806f0136 0x266c10880f9028a 0x233431181c703ba 0x1d243ee88970a72))) (q (q (w 0x109422f84b90f7a 0x142424a85110a26 0x3fc1a886130b06 0x27740198053115e) (w 0x27641e58693006e 0x277c01a89d10812 0x2592019c751053e 0x7dc2cb80530d72)) (q (w 0xcc3b781cd0222 0x19ec46488410b96 0x186430d85ff10ae 0x1a4c4ea80c50c2e) (w 0x277449c82690ea2 0x2ce44234033806e 0x1a4c49c806f83b2 0xdc4ee803506fe)))))) (q (q (q (q (q (w 0xd41bf806e810f 0x21e043861080df 0x29da019c6b50066 0x2f621689350766) (w 0x134c2b982670b21 0x1dba07fca6114ae 0x1294087811b0386 0xf7c2c584b90a6a)) (q (w 0x3fc4be8a7708fe 0x276405e848d00a6 0x1bc30b86110cd6 0x274435a80351432) (w 0x93c34987510812 0x278c01989df085a 0x21a019c03713ba 0xcc35a8035072e))) (q (q (w 0xc8c124806e810f 0xe5c3088693010e 0xce01a86b50066 0x20aa043c0fb1035) (w 0xd40198393075a 0x1bc01e882681f7 0xdc0fd80fb0592 0xf601a80330726)) (q (w 0xe2c2508bab0909 0x142088c9c9006a 0x186408f81170b9e 0x31445d845f019a) (w 0xdb4402881d0f5e 0x1f3c407872b0dca 0x14601b87970eb6 0x7ec0378087104d)))) (q (q (q (w 0x12ec2004087806e 0x21c36786e90dc2 0x185c30d85ff1082 0xe4c2cb80510b7e) (w 0x7ec32f80350066 0x32bc1d98095006e 0x4444e480351162 0x94c03740518066)) (q (w 0x1e4440688110dbe 0xe4c01b80511032 0xcda028c0350066 0x1b1c38481fb0976) (w 0xdfc01b870d0e0a 0x14408880350726 0x117c36440518066 0x3ec01e80870db6))) (q (q (w 0x1234456803703f6 0xd4019839300a2 0x1c2449c82b2807b 0x1bfc38386f30d8e) (w 0xcc1c980370dd6 0xfe201ec03d006a 0x200439387ab019a 0x1be066894e80a3)) (q (w 0xcc01a83930505 0xa1c236403d807a 0x87c04a80e30096 0x99c08888691312) (w 0x163c5058bb7148e 0x117c1278bf10ab2 0x1e5c1c7872b0e12 0xf1c1c9862d006e))))) (q (q (q (q (w 0xbec01a838b093e 0xd41c98805085a 0x2aca043c03d0066 0x2e3425c8249038e) (w 0x28345d084b10b1e 0xbe40888365091a 0x272417d837f006e 0xf42168033006a)) (q (w 0xa7c37540fb810e 0x211c157824f0223 0xdfc4c3868f0c42 0x66a08ec1d9006a) (w 0x1c1c401872908be 0x156404381d9023a 0xe4c1c780fb137e 0xcc01e842d093e))) (q (q (w 0x93c02c411f806a 0x1b8c36386c90a16 0x26fc2ac8087023e 0x10b424f838f01f6) (w 0xf401a80330726 0x47e0bd8b48810f 0x167c04386330e6e 0xf1c17d857b006e)) (q (w 0xe3c07d8cab0716 0x272424f88b10726 0xd4019803d085a 0x21e1a4837c807b) (w 0xcc1c983f11409 0xf43f687f5006a 0x2ee43d940338062 0x12e454d86011622)))) (q (q (q (w 0x43c42084b3038a 0xa7c06288bb0c36 0x1654246803703f6 0x2c4c396403d8066) (w 0xdc0fd803d0e2e 0x2ea01ec0330b2a 0x18c0a685b10112 0x23342c1821101f2)) (q (w 0x21042e580130c46 0x186c0ed8513084a 0x256402c88b708c6 0x147c14f80c50382) (w 0x1bcc38a84511892 0x1cd43c787890f36 0x12c01d803d0f0a 0x2540718455068e))) (q (q (w 0xec42ca84110b3a 0x11e41ca89d90796 0xcc01a8477114e 0xca01ec03703f6) (w 0x26c55d40898b2a 0x13340a288bb012e 0x118c311862f0cee 0x119421284230b06)) (q (w 0x232442088bd1882 0x1c2406286190c36 0x1f3c407872b06da 0x1f9c3cb882b0eb6) (w 0x128401b81fb007a 0x2c44368403d8112 0xec4208859d012a 0x1b244ec80590b4a))))))) (q (q (q (q (q (q (w 0x1b9c37289cd0592 0x22401e86cf0dd2 0xd423b88a708f2 0xf601b81fb0066) (w 0x11e41cb8aa913b1 0x2ee01a8477114e 0x2fc430b846312cd 0x31423f84250846)) (q (w 0x20a440e88bd1882 0x1f3c407872b0e12 0x10dc01e80bb1056 0xdc0fd83ef0066) (w 0x2c443d6403d8112 0xec4208859d012a 0x208c39489d9053e 0x11e401e8795104a))) (q (q (w 0xcc01a8477114e 0xf6044803703f6 0x5145e689471175 0x202c2668abf0966) (w 0x19142c18ab708fe 0xb2c34888410cee 0x185c30d84250c46 0x3140c4846108c6)) (q (w 0x1c943818bf1053e 0x1e444068815186a 0x123c24d87c11032 0x7ec044848d007a) (w 0xdc23b8479114e 0xfbc0198437006a 0x2ee18d840e807b 0x1b9c4128b810f61)))) (q (q (q (w 0x142c230864281f7 0x36c30984c70a2a 0xcc21b88cf1102 0x36e29388d1053e) (w 0x36c413811d0dd1 0xd41bf886701f6 0x186446486170d22 0x1874481861b1082)) (q (w 0xdc0fd88d1018a 0xfbc019859d0a4e 0x262a01ec089007a 0x22601a838f1392) (w 0x104420783730ecd 0x272416f89a10762 0x22401a838f0716 0x31601e80330113))) (q (q (w 0xa6c1ce83871015 0x206440688110b2a 0x126408281090936 0xdac1c980c50216) (w 0xfbc0198035007a 0x262c5ce8320807b 0x10b44f8849f006a 0xe6407f82de818b)) (q (w 0x1044071845515a2 0x27c401a803714ee 0x10b4062849f0112 0x16744a3846c818b) (w 0x1cac384862d01aa 0x2afc1df80370f2e 0x127c4f889d915fa 0xd419080c50762))))) (q (q (q (q (w 0x10b40198595091a 0x2d9436840db807a 0x2e44375414d8d8e 0x43c0a681d90d7a) (w 0x167425b80fb10ce 0xdfc01b8095081a 0x27c44ec8afd0112 0x3141d889b50972)) (q (w 0x127c24680350642 0xf40198595085a 0xc8406289af01b6 0xcc2ca848d006a) (w 0xa7c19f403d807a 0x31608e86c68113 0x1e84220809f16c9 0x7c23781e303e2))) (q (q (w 0xcc2ca8037007a 0x20a404f895481b7 0x1e5c38487af06da 0x3143834161806e) (w 0x4742f88066818b 0x31404f814d03b2 0x19e01b803d003e 0x1e543678b810f05)) (q (w 0xdfc01b80fb00ce 0xf400f8161006a 0xe4c0198595006e 0xcc2ce803501b6) (w 0x24c201ec5930067 0x125423186910872 0x1a1c30b8097084a 0x28645e8835100b2)))) (q (q (q (w 0x22bc12980310ea2 0xdc4ee805303e6 0x277c01e89d503ee 0x2340f4821c80b3) (w 0x25f42438a5680cf 0x4fc0338839097a 0x1684230856f04ce 0x53c2c8858b08be)) (q (w 0x30425c8b370a2e 0xd41bf86bd03b2 0x1d444f1842d0066 0x240c30c88c90d26) (w 0x93c14882ad0c3a 0x19e01b89dd13be 0x18441cb80bd13b1 0x27444f1803500ce))) (q (q (w 0x2ca418240678812 0x19a42a784810942 0x104420985b90736 0x30c06480e70f7a) (w 0x1ac404a80970136 0x7cc588894f1752 0x1a440338053159a 0x1d4430b85ff10ae)) (q (w 0x10b41278291055a 0x278c4ee81f700b2 0x13ac01a803713be 0x166401940538066) (w 0x3242dc405380a6 0x25c04d886f0c5e 0x1c94211842506ae 0x2ab448980611622)))))) (q (q (q (q (q (w 0xa443e0874d091e 0x205401b879103e6 0x19e2cd803280b3 0x14e019859b00a5) (w 0x240c297833d0f2d 0x25bc28482b10c3a 0xd0c4c48b490916 0xdfc06180d9008e)) (q (w 0x7c01a83930066 0xca046c0370062 0x25e01a8393134a 0x18dc31a845f10a9) (w 0x14204dc74b0c56 0x25417983270612 0x241407283ed12de 0xe4c1c5803306fe))) (q (q (w 0xf401a8053071e 0x1bba060c03703f6 0x14c04680c10136 0x23601b81fb007a) (w 0x30d43d480590e05 0x25c04683c71032 0xe2c23c82fb03f6 0x7c01e803500a6)) (q (w 0x1ba02cc0370062 0x1cdc31a86ef049e 0xdc3a5873b0c56 0x14608d805080df) (w 0x1e0c38a80cd1279 0xdc0db80510f1a 0x14615886171096 0x23602681ab0915)))) (q (q (q (w 0xdc3cb86af0f05 0x1c2204bc03506fe 0x25c12786f50d5e 0x14412485910972) (w 0x25fc071808d02ba 0x291c1f6896f07be 0x1bc1a18989120a 0xbec24f83c71162)) (q (w 0x7c02c842d1392 0xcc1bf80370062 0x14c1c783930716 0xcc2cc803d006a) (w 0x13fc44e403180ce 0x71c0e28c690f66 0x8b4510853b16a6 0x309451d40338062))) (q (q (w 0xce01889390066 0x1b2c5a981c5080d 0xd620985931442 0x185c32b843d12c9) (w 0xba412482b1006f 0x219c61288e90486 0x164c22b8033006a 0x15541cd84130b2e)) (q (w 0x10441ee846905b6 0xc401b40338062 0x21e41b682a8806b 0x27041748973006a) (w 0x162c12486cb16a6 0xc140198a610b1e 0x11a4004804714a2 0xf041ee855101b2))))) (q (q (q (q (w 0x2b3c20884130736 0x30c2cb845701c6 0xa442e040338062 0x1b6c368832d02ce) (w 0xba40e686d70dc6 0xd601881c70382 0xca01bc031109d 0xd430f403388ee)) (q (w 0x2e2432380cd05d2 0x2e5439d80f10c6a 0x39401880a7015a 0xcc22b85970b26) (w 0x1340f38c62806b 0xd9c1ae803d8456 0x14600884690126 0xfa41a2805b0079))) (q (q (w 0x76c009805105b2 0xd741a2403d97be 0x6940ce804c80a3 0x14ec0ac803d03be) (w 0x215c46485ad0a12 0xab42ac86170c32 0x14422b82911226 0x1c5a01ec8d31442)) (q (w 0x164c0fd803d1152 0x9a42cb82a108ee 0xa4454b403d8062 0xacc3d740538062) (w 0x1e943d686d10e2e 0x7ec01e805300b3 0x3942cb8593015e 0x16e0188a90807b)))) (q (q (q (w 0x71c02d88ed0e2d 0x2f42348a510a76 0xd401e8477159e 0x19e01885970066) (w 0x7044ac81a503c9 0x2a04401406f809a 0x10ec06685e4811b 0x186432b88c9011a)) (q (w 0x103c1cd82ad0c2e 0x162c49d84af07a6 0x54c133813b0ade 0x1bc0ae81751196) (w 0xc414880091382 0x1ca402780de80df 0x24ec0ae8167009a 0x25dc395404f8522))) (q (q (w 0x13c04680cd0e52 0x223430c85cf1192 0xa44037809112de 0xef437a404f80b2) (w 0x1c1c37d87090d8e 0x19c433804f049e 0x164c028859708ae 0xcc01a803d159e)) (q (w 0xc14365858a809f 0x2bc20884130aa2 0x24019803d009e 0xce23a8acf006a) (w 0xc406682950b81 0x94c4284035865a 0xf42f68aaa807b 0x1be4057873704a6)))))))) (q (q (q (q (q (q (w 0x105c04a8473085a 0xb3c4f888d909d2 0xafc16880150032 0xcc162800f059a) (w 0x16a019c0310b26 0xd845aa403d838e 0x14626f8a44809f 0x321202cc49f137d)) (q (w 0x12ec63c40678062 0x2360e38c0480df 0xac2048c2570b69 0xc441f409783f6) (w 0x2261c280888137 0x1b3a05ec8a517c1 0x29aa060c6e10236 0x3461040c58202))) (q (q (w 0x36e0948168801b 0x3c205ec0bd12ed 0xf8c52040df82f6 0x46c3cb40fb87ba) (w 0xc435f411d903a 0x5360188c68827f 0x283a0a7cc730561 0x250c12141538062)) (q (w 0x290407d8ba482c3 0x26043f540fb8066 0x258c05480f082d3 0xc41fe4189848e) (w 0x6ae018843e8337 0x10ea0f1c0310879 0xc420141e98062 0x7de018840483e3)))) (q (q (q (w 0x110a129c03107fd 0xc41b842838062 0xaa601888ec8537 0x21f2159c03110a5) (w 0xc434642c58062 0x88601882208593 0x28aa165c0310b5d 0xc443d42f38062)) (q (w 0xc1601886c085ff 0xc2a13cc03104f1 0xc43e143098062 0xc8e0188a7e8617) (w 0x782174c03105d1 0xc42e641e18062 0xa8e01882a2864f 0x218219bc03115f5))) (q (q (w 0xc4517433d8062 0xd160188a2c867f 0x31ea1a3c0311465 0xc403643518062) (w 0xd5e018848880db 0x2d21b0c0311365 0xc436140b58062 0x1d6018807486cb)) (q (w 0x9621b3c031149d 0xc452c42598062 0xdce0188a6e86e3 0x217a1c3c03117b5) (w 0xc45f943998062 0x6d601881b48757 0x317a018c0311929 0x2a8a1d6cc1709a6))))) (q (q (q (q (w 0xe4c29d837906be 0x3ee4c580fa877b 0x1941e3c1c105d1 0xf8e32981f0879f) (w 0xe4c1bc88d306e9 0x5860b0855687d3 0xfb63aa82bf0981 0xde21f8c16710e9)) (q (w 0x70c17443f994da 0xde400481ac87fb 0xb9c4ae41ad953e 0x10064c5847a87ff) (w 0xba2201c4790b1d 0x89c61e41bf837e 0x99a202ca61089a 0x23741744267844e))) (q (q (w 0xabc5f08407838e 0x98c5e7858e8813 0x2e1c0158302884b 0x1f2413280db0866) (w 0x23740ce88e881b7 0xbf42cd8ca6833b 0x7fc62c4303826a 0x10ce05488fa83ff)) (q (w 0x1cc221bc0b11655 0x10e62c8858f09ba 0x1cb221dc17f11d1 0x55c01c443d853e) (w 0x98c5e78c16887f 0xf3403986248883 0x6de0a181b680e7 0x69e54581a71439)))) (q (q (q (w 0x63e005818f16f9 0x1ab2092c1b70249 0x110e2d681b7806e 0x2f82224c1c70135) (w 0x2b5c41d4451853e 0x4bc10280ee88b7 0x1232232c2450486 0x4c425b446d8b36)) (q (w 0x11ce1fd80e488df 0x26da23ac393034d 0x116c12244858ab6 0x54a22dc0ad019e) (w 0xe8c14144878746 0x134c5a68a608913 0x123e60c82e88917 0x303224ac39506f5))) (q (q (w 0x29e2260c1850012 0x196c5a040bf817e 0x13fe2698470899b 0x134c28fc47114b9) (w 0x5400c801a8a73 0x155601b8ac08aa3 0xe8c0f145678492 0x111622280e483c7)) (q (w 0x246a2b8c3a303ed 0x2404345af806e 0x12c22dcc741005a 0x129218dca5d0636) (w 0x240c44245bd816a 0x7da2dfc3050aaa 0x6dc2d445c18ca6 0x172e0e78554836f)))))) (q (q (q (q (w 0xc122e6c63105e5 0x89411445cf938a 0x162c1338590844b 0x99e33f83048453) (w 0x1c7a2f2c50b036d 0x5f40a745ed8552 0x17be2cd801e829f 0x15522f8c5fb0f15)) (q (w 0x14922f8c5f116ee 0x12ca292c74718e2 0x2a922fdc1c30a66 0x34c63541498292) (w 0x87c1fb81b9050e 0x1492112c107044a 0x894292cc711232 0x12cc258802d0b1a))) (q (q (w 0x1492112c7fb09a6 0x25041fc4525844e 0x14942268ae907ca 0x1fc43dd801f044a) (w 0x17c43fb87fb09a6 0x532112c01f0b36 0x14963c583e5838e 0xdc43145fd8382)) (q (w 0x18062bd88c50bff 0x1494308c3f70972 0x30a42f785fd02e6 0x17c43fb801f044a) (w 0x5f40b98610844b 0x7042f887f7003e 0xc421f2c78b07ca 0xa642a58679045e)))) (q (q (w 0x26c42d8695049a 0x11fc182813f0aaa 0x1fcc3a287ef0fea 0x14960e3859b045f) (w 0x16f22fec64105fd 0x11fc18284b910b6 0x5cc3fa83f7045e 0x1e2c29281c102fa)) (w 0x17c43fb801f0ff2 0x8be1f282250fe6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14499438098204019736582),(6,8412589094907057373352),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(15,117660227911766),(16,14362820694),(23,891813343278465159),(24,846824135369716858559388114966),(25,1094496220117393614),(26,32342160285471893740666909),(27,413),(28,8929061902373466005673),(30,1450043),(34,247610677466957843638193053736),(39,74962293182703810289180872),(40,1121528812863414441),(41,483384),(42,1035947225669755014),(43,579422437386256546727319494803),(44,9187577558973267247304),(45,483376),(46,1058472370632253579),(48,63778922659896),(51,7583785007),(52,1049465171377447046),(54,481918149437308975),(55,13577348635934461648913),(56,52174511276858908223245567086349860904),(57,16617236416925606785221221818539524102),(58,188022327369750),(64,118211661455507),(67,8634058125027982229642),(68,4169446096401324023825),(70,16175112241),(71,9187505488733301915787),(72,117270269065076169429549090),(75,175938504933424),(77,491568),(90,401447),(92,13651113095330943262770),(93,972895731106586825),(94,508965587939459119),(95,616566986052672832369434681538),(96,1035927973007777808),(98,1085496168560328873),(109,75264155630656302175609001),(110,175929980952593),(111,7158178969948368552070),(112,131955220676655),(119,873790146729820294),(120,873792345753075846),(121,873796743799586950),(122,124804368777350),(123,13825065021),(124,14905419600110310195234),(125,569521334997426736627015286978),(126,873793445264703622),(127,75264524642109967363121334),(134,107214464712872),(136,499736),(137,69521315270132644193656966),(140,549957784193497929607120731413282958934050),(142,8855473083357954695207),(143,8486344547104015343750),(144,10846928735012546469894),(145,10847144907794660253719),(146,411078048925822023393198867443441444667426),(150,1040455771018895529),(155,819750800968704134),(156,1035923583082487942),(157,1035927981128999046),(158,1035927981531652230),(159,420),(164,2271889873848535090615370587144226),(166,8120623152),(167,1441281085925613624),(169,50583642456090),(175,117653516181551),(176,604188189753717388217981264050),(180,1117025762320228430),(182,10994520702001000833034),(183,10994736874783114616842),(184,2150183023526277184971203076702218),(187,1058442681200779430),(192,1053944579064430763),(193,1053937981860438154),(194,1053944578930204810),(195,1053944579064422538),(196,532372856547274895651708911754),(199,69521167655635012883234963),(204,1103503417291497651),(205,1540279456911474758),(206,127005875364013),(207,12685009069),(211,1121528813870252205),(212,74962293200719306162569384),(213,1558296054712582170),(214,579425459774628592790428836040),(218,3758481425),(219,7785513020),(223,96768433111086),(229,12214280208),(240,3959832618),(241,12765664863547799822362),(244,1558296054712647754),(248,1540279456911376406),(250,101717107859610),(251,1540278906820018198),(252,11289668611578937106450),(253,16644489273),(255,968375087236817043),(261,837769598330101906),(262,56826413423925238221193362),(263,1089973376486105234),(270,126034796609696959604080660),(272,544999334170427496),(274,73148535500378294627721302),(276,1121523865061081256),(279,73148350978876769347469398),(297,1540279456911474710),(300,7583793199),(304,6789226075725338370219),(307,363),(308,16644513974),(309,175925618925585),(310,9150458859502760444038),(312,7505387856700126030729720984199195),(316,32438948806682),(321,1558295504352788506),(329,1026919682631098536),(331,163425616307353245215308726278),(332,1842027227269890082),(333,1504246261309063238),(334,34760565381070958293868591),(336,1548474),(337,517972787932479526),(340,393245),(341,75264524556531677361733805),(345,66528171720760),(354,30790016974870),(356,522467590057451549),(357,432),(372,1425454),(375,136351656124432),(377,416),(381,118761685901447),(383,428),(384,132503701938349),(385,8929264577001349898375),(386,424),(387,64685206127272410331078795),(388,114860719424482289627127837),(389,486438792501616669),(392,891425031574052344718489354278),(394,13208332681419164295238),(395,8412539555311223431340),(396,1121529912375042229),(397,70126220951341723503149250),(398,75264524655623515695136942),(399,1094502817254269129),(400,136905439715529),(401,1504253408134668358),(403,62129588469840),(405,2028466290842674116885172300431366),(407,16711983286),(409,12349530259),(410,1441288232414707759),(411,63779392733266),(414,544999334170386520),(415,7785513052),(418,66528171753532),(419,32989308665882),(420,1053962173263995018),(424,940939005888303287318314573850),(425,284383374390356128959444418741978210379772631227629602),(427,62129588273200),(428,130305953980587),(432,26391433527334),(434,32989308600346),(435,3959816221),(436,8892371100401084883138),(438,16107044925),(439,71031550067823011882721426),(440,544997684231733304),(441,63779258589276),(442,9187505489833484738763),(449,842273746773524627),(451,846820508149126327687409426454),(456,12618090910408166268950),(460,66527433523256),(462,1044962122311327951),(463,19109680895795185690677187267669344262),(466,132505110650929),(467,15791237168294584082458),(469,188030850195478),(470,9187568552323835166900),(471,8966158070098450620623),(474,8412683685344585105555),(476,9187505489833484746959),(478,596757829582484924594896044208),(481,65894427117316265315844242),(482,1089988771796639890),(483,11812552750),(484,1089990970954113170),(487,96768432398353),(489,981897973699403803),(491,8929264587446643253417),(492,100617059385479),(496,7859263338288086687922),(497,1932092624492609558),(500,1121528813065019599),(502,75264524642109967430238414),(504,91277847448039477437923375),(505,9039931538342447481026),(506,8412557572458780418214),(507,1085496168627437740),(508,1085496168627699919),(509,102816082608283),(510,11812519982),(511,69519876230419213707763783),(512,8412701704691165757634),(513,136905573933240),(514,9187568552323835429075),(515,127005874331694),(516,1441278886633414716),(530,1121515066753458342),(532,9187505488733838868674),(537,972895731307700371),(539,972895730905047175),(540,616566985757439349450776002744),(541,1058472918307430539),(542,16241279037),(543,8929061901823307538601),(544,9187564043223428407462),(545,7248511036),(546,114363102052491),(548,1450044),(550,1121528813870317752),(552,175929444130845),(557,7932942225992777425031),(562,58639802162356030840946826),(565,284758551601751309691830812694),(566,16242204859),(567,1040455772025577647),(568,15571148995),(569,102816082608278),(570,1121528813870244013),(576,194620672491619),(577,194621209362531),(578,13872496542212252172313),(579,517964540790104090),(580,12765664862997775466522),(581,75264635367615354703216834),(582,16242262243),(583,7158165463545855164462),(586,132505044361414),(591,16711983320),(595,13208337187767973437478),(597,75264598474125008059375810),(602,175937967030319),(608,70730646913613845308473515),(609,13577857542692556046415),(610,75264561576132708304052391),(613,8523413693231168536710),(614,15827788350986566361114),(615,102816351084694),(616,98967590600720),(618,13087727702),(624,1117024664621465800),(625,1117024664621465768),(626,1080992019110232232),(627,1117020816129196200),(628,977399330868134008),(631,13577884615422711234614),(637,100059182407727),(639,136905372786883),(641,16242204843),(643,487301631484064890391735115939970007236679),(647,127008760971335),(652,995415378779332754),(653,277331515939561726010775109666),(655,8560329705974331457736),(656,131957302050988),(657,130307833176236),(668,75264524642109967228846280),(680,13087326224),(682,458800),(691,1515568),(693,13724918087124272185396),(696,12618090910408099020822),(698,136355885498580),(699,1103498469489172659),(700,136355885252788),(723,13577348635934797389872),(727,491576),(728,14351864145614343323654),(729,1035945575932575878),(730,14315123789751604543522),(731,14942159955973048975366),(732,5050916749138959100948054231335079),(733,15089887040847405711394),(735,544997683292143664),(736,1932092074401251350),(737,3547451),(738,837765749569536138),(739,12618550290764498919446),(740,12416573609),(741,7583760431),(742,63779392602162),(743,59380809154602),(744,2454431560583041301546289728946210),(745,14499591230488700059682),(746,14647165183078376472610),(747,14499591248083033849922),(748,3187043),(749,102816082608267),(750,3186983),(752,3285287),(753,75263602219316446341030067),(754,63779258589244),(755,14647165200672710262850),(757,100617126535303),(758,14362001456),(759,129206979051606),(760,117659958911062),(761,3547439),(762,282280554095039643588122443794),(764,1121523315976298665),(765,8892398123648451731622),(766,335),(767,66528238960696),(768,7896026185208108482646),(769,3449143),(770,963870386151374982),(772,3547447),(773,129207314800838),(774,3416379),(775,13208332681419566997542),(778,80273610948675),(784,3547457),(785,14942313105852063088706),(786,2028448957264014187361744988487686),(787,80273610948709),(788,1035908187906162790),(789,1089951383434608754),(790,1080944184179867760),(791,15052993570294320398402),(794,80273610948636),(795,1116972981198831736),(796,108208048306936699987705926),(797,3023183),(798,797203662216323101),(799,14698537165),(800,3514703),(803,1053922586415644778),(805,616566985757461871847160774850),(807,3449175),(809,3514711),(811,3383643),(812,3416411),(813,3514715),(815,15705358563),(816,136355079839911),(817,122408203798455938494070850),(818,114363102478407),(822,1080992567254687822),(823,3449191),(825,1121515068766748853),(830,3416427),(831,3481963),(833,100949254004974105169363023),(836,1026919683100868776),(840,3383667),(842,3449203),(843,873798944500670602),(845,8892375604000108069040),(848,130307833036972),(849,21476286524),(852,616563056268892239941934317762),(853,74962293200719307437891784),(861,1441288786332549149),(866,175937967996988),(870,13356375063347413663786),(874,9150404814659709632569),(887,80273610948632),(904,175925820325917),(921,1666466560019808338),(923,819735405792378934),(925,837749804301860922),(928,9187564044322335940742),(929,927821796849270862),(931,963869287847886934),(933,981864992377716826),(935,481935743771099215),(938,1121528813870399686),(940,1657386792527724561),(946,833266548525547670),(948,1040455772629491847),(950,9187568547372878717078),(954,15089945614031377539106),(991,12322906976431257542726),(994,133603012305043),(1047,1094495120471548102),(1049,196819561537603),(1050,196819561537571),(1051,1026942225639678146),(1052,539769061058762446553242501160),(1056,3449209),(1057,3088705),(1060,128106997817542),(1068,2028448957264014187371642338213922),(1069,3481959),(1070,1117010367546597430),(1074,100615380738099),(1076,1040456872678252694),(1077,8523422702080295076047),(1078,113813212455110),(1081,129205167055014),(1082,11142297321521979711530),(1087,131948912025659),(1089,100617260548135),(1091,14429905050),(1093,8929206035155875692742),(1094,175925820325936),(1095,601707171408358357520178626707),(1097,968374534997622918),(1098,132506722082992),(1100,132502896615594),(1103,1044962122311065775),(1104,963850593868234838),(1105,3481935),(1112,1026937277300465858),(1119,16174932170),(1120,96768768712843),(1123,1040432131183337622),(1124,3416445),(1126,14315123807345938333762),(1129,16175112400),(1130,102814740168794),(1131,12550586507),(1134,127005875372207),(1135,127008023118031),(1137,9187528005075795230806),(1138,1035945575462789254),(1139,1044962120432017583),(1140,127005875364010),(1141,8929260079443331440723),(1143,126456320278589),(1144,133053390143549),(1146,15704342589),(1147,13208413754460270542886),(1148,102816149790859),(1149,972895731307430035),(1150,74962293200719305290121384),(1151,16711983288),(1152,7158178974896976429231),(1153,3481969),(1154,8855495627750747005067),(1156,8486430115490425069607),(1157,9187573055923462537397),(1159,101716705263788),(1162,4103501831972760588003893858323376422833782818),(1167,129205167063215),(1170,3416435),(1171,3088755),(1172,21475229725),(1174,114363102060679),(1175,237502296981564),(1179,1053944579131490442),(1180,16643465271),(1183,1026919682966642856),(1184,8892357580805304344770),(1186,14429667475),(1187,1261591),(1188,129206509420683),(1189,175929981067312),(1192,13651108582383788974135),(1193,14020647011079904788537),(1197,108203104088588605979025455),(1198,1035926881885814886),(1200,132505044328583),(1204,9150639005135377129515),(1205,8855491099955487432747),(1206,132505916866767),(1207,16107552817),(1209,16106528815),(1210,1396207697464320022),(1211,1711429987989159996),(1212,3023191),(1213,127007553347785),(1218,8412683685344585539734),(1220,127008023109834),(1221,1026942225773822146),(1222,1855545176065015868),(1224,1085481873164337325),(1225,936862535503896711),(1228,14698070163),(1230,131953543487656),(1231,74962293209726508034818248),(1232,1026940026482163906),(1233,1026938926433222791),(1235,1121521666105114818),(1244,8855473044873370263623),(1246,136903694032953),(1249,129204361674891),(1251,599232499111769452597506064552),(1252,1695939),(1253,132505044336838),(1255,8486326530506415587462),(1260,1085492868750647490),(1261,1121529363693240532),(1266,100617260679225),(1272,14497276099),(1275,968382784086392978),(1278,56826413423925238221193367),(1283,119310837670039),(1284,8486321992267675230262),(1289,127005338452103),(1290,127007620407462),(1291,136903627784342),(1292,21475295261),(1293,1630365194696540234),(1294,1121528813870252208),(1295,113650834045464184061886489),(1297,1026938926433362055),(1299,1040450275608486038),(1300,1085494518957400233),(1306,16174932166),(1308,118761685926023),(1310,8855486620551492485288),(1311,1950088878576943126),(1312,69521204589670402503540930),(1313,109413756493959),(1315,75264635363109006095343816),(1316,136903963369680),(1317,1026919682631073959),(1318,8486331036855090659496),(1320,15906570445),(1321,13208413754460270772294),(1322,116010826260627),(1323,1121523315976634537),(1325,1094493471136735379),(1327,1914089222441812010),(1328,1121530463808970968),(1329,129206576603275),(1330,129206576603341),(1332,1080992019110232231),(1334,1085496168627699915),(1336,127005405601927),(1338,132506923425997),(1345,1228827),(1347,119859250946183),(1348,1040450275608510671),(1349,1121528814205984976),(1350,8523269561548874596490),(1353,175925551824921),(1354,101167352135815),(1356,132505111232621),(1357,14295613486),(1359,8486466158589753491590),(1360,96768768532615),(1363,14020043460559512240179),(1368,8486484121854260568154),(1369,508963937866678320),(1372,284382826316084952122706882718765975769634922863804445),(1374,127008761258150),(1378,118210050842758),(1379,4243215057748501389391),(1380,981903480251351244),(1381,9187564043225576104141),(1383,14832845001),(1385,1666466566462398514),(1386,111838699131638170830815314),(1388,130306088231117),(1389,2150183021712667094620374800023562),(1391,8560329705972183711912),(1392,8929061901822569136274),(1393,1089998115900416135),(1394,136905574121529),(1396,70126220951343373106135234),(1397,9187568547375831818456),(1398,75264561580636860640370904),(1399,1121529364297220297),(1400,1085496718383546573),(1401,21475319864),(1402,21475319856),(1403,1121528813668868272),(1404,247605539200129040543652315146),(1406,616567288431679170618536394952),(1407,1058460275534569670),(1408,616566985978854322080776290498),(1411,1121523862846480534),(1412,132506856317129),(1413,133606837706953),(1415,9187564043226314367183),(1417,517946396499173398),(1418,127007553347719),(1419,1089990971155439762),(1422,1666466560019677234),(1424,8929206034605582499975),(1425,12618090910408166268998),(1426,247606446115881703097323814922),(1428,14429667463),(1431,14698070155),(1433,11812593707),(1434,299615645683329272013247643682),(1437,208928684867637),(1438,175925820301337),(1439,14905419600110645796898),(1441,12214313014),(1442,1666398390298886226),(1443,981904030141407378),(1444,1035927981598785670),(1445,109413152407687),(1446,75264524660127665212825794),(1447,1053962173465280650),(1448,873798944500695178),(1449,128106460790951),(1451,11745443879),(1452,1121528814205984944),(1453,1103514961828012178),(1457,1523773),(1461,8892357585203820658882),(1463,873796744135131270),(1465,12282183815),(1466,1053944579131490459),(1468,1711431637256331309),(1469,2176963519569899757590),(1470,8486470663288824971398),(1474,8633913996643820191879),(1475,1040432681274695830),(1476,873794544776331398),(1477,125358755668103),(1481,752131377562066966),(1483,8523413684433464967302),(1485,8929151923232279519279),(1487,1040455773166624934),(1488,69823804979453883109982342),(1491,1058448729051619463),(1492,11437499272096421175334),(1494,1044962121573064870),(1496,127008761045161),(1497,1067478468093370536),(1501,175925820252177),(1502,100615448510550),(1503,117659959222411),(1505,14020043469356679004211),(1506,873799495061913738),(1508,1121528813870399654),(1510,986394982230483078),(1514,986403780873633931),(1515,70428415467721786926940354),(1516,1026937277166207170),(1518,128104917229737),(1519,15637799081),(1521,13577348635934730281008),(1522,1053962173465305226),(1523,9187568539678377894089),(1524,13087760490),(1527,73146875099735434166681735),(1528,63777848885277),(1530,13208386729564038815782),(1531,119859250905223),(1532,153825742750172195952898288667683769876514),(1533,120410483581067),(1535,129206240805039),(1536,9039994569494434865302),(1538,16175112368),(1539,599232500292500697545736077446),(1541,70730646931632093517660294),(1543,1035947767908229147),(1544,8043712772873949372554),(1545,8080642284869578449030),(1546,14462490573459618586630),(1547,1121530463808970936),(1549,873798944769106058),(1550,7158178974346951868550),(1553,14698340499),(1554,16107520049),(1555,74962256293718160435437736),(1556,1089988765688963158),(1558,13355924648408021327914),(1560,13651113095330339184727),(1562,136355684065397),(1563,124806650757288),(1564,68915671629080378624770198),(1565,1080930438539321431),(1566,134706416476340),(1567,1089984367172657233),(1570,74962293200719305290145964),(1571,73752297262757529670533266),(1574,13872496542763753201720),(1575,68915671629080378624761991),(1576,1441284934148702264),(1577,132506655056079),(1578,6936818046012461760659),(1579,132503433502889),(1581,1040432681274720431),(1582,132506722099376),(1584,1121529363692978356),(1586,1121521114201645228),(1587,11437247068317056942099),(1590,132506923524303),(1591,75264524655624065786445995),(1594,968376736571383955),(1595,8634058125025498710151),(1596,1657386792259280913),(1598,8412706208291061620930),(1599,10884029392041627942946),(1603,114363102224523),(1604,932341339932147846),(1605,102814740168732),(1606,1080966725309087856),(1607,569508639874179046496250413171),(1608,120410953146502),(1609,1116995522328051832),(1611,111829881547431942942285874),(1612,1085468127255675049),(1614,8892357580805170053314),(1616,109412029908202684592807978),(1618,131953811923116),(1623,73450656225275166661820566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc17283930fb5 0x144c288853b0b76 0x129427981170a12 0x12e442d867f0946) (w 0x1fd41fb847f060a 0x7040ae817d02e6 0x1ee43a287ef003e 0x1fcc2f887f70f16)) (q (w 0x13ca1f2c5610ac6 0x9342d184f1008a 0xc142aa809b0cfe 0x71c2cd87f508fe) (w 0x1fcc117856307ca 0x9bc3c587ef044a 0x11b40d787f9003e 0x57c3ed4045803e))) (q (q (w 0x1fdc1c980450ee2 0x30a4300415f8be2 0x256c47187fa844b 0x17c43c584b9044a) (w 0xc1442d87710ff2 0x71c2f64045808a 0x17bc3fa80450a7a 0x1160af85f10fee)) (q (w 0x1120afc0370d39 0x173a00fc01f0b2e 0x11240e04045865a 0xe8c1968282844b) (w 0x8be3c687890f2a 0x287a1f2c5fd0d05 0xd92236c6170d3a 0x26a292c0cd051e)))) (q (q (q (w 0x156c164456183b2 0xf8e1f182fe8593 0x76402d45bd85ce 0x110e14884428b9f) (w 0x24219fc55b067d 0xabc15681d103aa 0x292421680fa8123 0x3940978c8c8bdb)) (q (w 0x91a2f8c1c50bdf 0x17bc2f884cf899e 0x2ac47c862c8bdf 0x7122f8c5ef014a) (w 0x8f43e885db0d2e 0x323414346018bde 0x17bc1ec81c5047e 0x17c40d181e487b3))) (q (q (w 0xf6413d8241024e 0x5ec34b41a38c02 0x68e2f787d10346 0x16f433784170c71) (w 0x9ee173847f027e 0x13da1ecc45f0e51 0x9443d9426784ce 0x17c602581c08bdf)) (q (w 0x9e2300ca3f0595 0x13c43e5427983e6 0x2fa308c2b9057a 0xf542b540bf8a3a) (w 0xb5419285e287ab 0x7f41038c6109ca 0x178e0ed8688864b 0x6f60fe8c99037a))))) (q (q (q (q (w 0x7f4344819d0649 0x5ec11d88ff037a 0x171c2c7419d847e 0x193c2ce85770e96) (w 0xb4411d8095027e 0x81c102862b01e6 0x325c3ed4325977a 0x1f743f487e50fc6)) (q (w 0xf141ed858e8b8f 0xb9c2b84613987a 0xc9605583248ae3 0x200a30cc17b0379) (w 0x1dca30dc8070172 0x1dc43bd877908d6 0x16f436c461d8efe 0x23ac129461f8dc2))) (q (q (w 0x73415446318b7a 0x187c31886338e3e 0x4fc32786950b8e 0xb7c5ea84950c3a) (w 0x79c2188417002a 0x81430980d3012a 0x1a411f861909ba 0xc942cd80af0012)) (q (w 0x7f41d688ff18c2 0x1532102c2070476 0x2e6c0fb449591d6 0x207a309c2e70c36) (w 0x1fd224ac613092a 0x125447187f90172 0x4fc32786950b8e 0x15dc4b68a9b0b3a)))) (q (q (q (w 0x8142c785590332 0x79c63083ad0b36 0x149c04a81fd040e 0x8fc11d88ff0c32) (w 0xdea05cc325015e 0xc94004805508f2 0x1a42c84205815e 0x12e4298836c80d3)) (q (w 0xdfc4b9809b0b22 0xdc342806906f6 0x2e4034c0090476 0x176c057861d040a) (w 0x81c04a823f064a 0xaa4395420583ce 0x1a419243ad8a62 0x81420b80af0172))) (q (q (w 0x8fc19285db05d2 0xdc34283ac80d3 0x2a6c23d897306fe 0x8ec2c785770332) (w 0x5404784b90172 0x1234259849b0bb6 0xc9411f8069040e 0x23e14f80bc80d3)) (q (w 0xe4405ec97918f1 0x207c40087e30dc2 0x128c23f86e28333 0x1944481885b18f2) (w 0x1f92102c38705ce 0x81610287dd08d6 0x201c37380bd0061 0xc60cc82050fd2)))))) (q (q (q (q (q (w 0x2f62a683a30c35 0x2c72102c3870fb9 0x105c342858f0d22 0x1b84475819918f2) (w 0x66640e881f0fc6 0x5ec0dd81590339 0xbca0cec325047e 0x156405e81bb924a)) (q (w 0xc21c3c20703ce 0x6641c3858f082e 0x1a40fe8c610972 0x81c04a823b0172) (w 0x9ec3f3403183ce 0x12e40cc80311046 0x2e403481fd18c2 0x79c10380950476))) (q (q (w 0x31e431d86828063 0x201c41486e7187e 0x66401888250fd2 0x2e40348c610972) (w 0x81c0fe80950476 0x123400484cb03ce 0x8fc19280af00d2 0x6743b84031840e)) (q (w 0xc43ed86d900ca 0x7f4103806918c2 0x16742cd80af0476 0x1a60e385548063) (w 0x14da05cc29f0d91 0x12ac0d3419993b2 0x98c485419d8212 0x15bc0b0831884f7)))) (q (q (q (w 0x1f420b0c2630402 0x16745a7431989fe 0xe1e13e81c0864b 0x2b221d6c9930489) (w 0x11ae02a88e505aa 0x2bc60d843b00b9 0x269c2c8405d9392 0x125620580548877)) (q (w 0xd22255c86d06f9 0x15de5348a3d05a6 0x1052309c0310489 0x186617c83c10152) (w 0x90230dc0d716e5 0x137c29e42418c26 0x4ac13282408c27 0x187624e8bb28257))) (q (q (w 0x13a230fc2d915e1 0xe3c4bd44e9884e 0x18e616b8af68c63 0x2262089c00b0225) (w 0x13fc0ce463b82ea 0xd622f8034833b 0x267a245c4ff0915 0x27c4520464391a6)) (q (w 0x19262388ae88c8b 0x2f5a328c49f15d5 0x1f402b466b93e2 0x13e169804e80af) (w 0x3218dc4710635 0x3a456d400d821a 0x20e0418410821b 0x52221cc2c30871))))) (q (q (q (q (w 0xaec03941498926 0xe7e15d839e80e7 0x3ea338c49f15f9 0xac24a40fb93e2) (w 0x13e16d804e892b 0x63a03dc07b0105 0x71c1e340838152 0x5260e48148831f)) (q (w 0x19de08489911341 0x23aa33dc503096d 0x2f62e68925017a 0x173605783b30821) (w 0x1eca340c24f0b5d 0x312341c6f504be 0x16fa062c13702a2 0x17bc3c1415183b2))) (q (q (w 0x17be0ae83ce8b7f 0x321a2f1c1dd0bc5 0x10ac23d46878726 0x167449b46898c86) (w 0x18c41f9847a8d17 0xe4c30f848b169a 0x26e43f343f389a6 0x184e0ee86128917)) (q (w 0x16d2318c96f0135 0x51c2d68b3b032a 0x432346c2af055a 0x9d413980430316) (w 0x4361788c9c8087 0x223a13ac3e90801 0x8241e086190cbe 0x188435d42f194b6)))) (q (q (q (w 0x252c41343c18596 0x2fe441344018f2a 0x12fc25e87630fae 0x14c429784930976) (w 0xb9c23f8a528927 0x1a3e147871c8c33 0x11b2348c1670fc9 0x59c1b246938842)) (q (w 0x1a9612786fe8d3f 0x13c2353c6190c51 0xe143ac46af8cfe 0x208c64b881c8d63) (w 0x1ad63fb8829100a 0x1baa283c5070945 0x150457746b984be 0x2860508c668d77))) (q (q (w 0xd361a6835509e1 0x50e0a581430949 0xd565ac83631439 0x1eaa05fc2d9017d) (w 0x1e5235ec7ad08fe 0xe4c4b946bf9412 0x192e233864a8d83 0xeb2361c29f0e4d)) (q (w 0xc0a1bbc3770056 0xbd442443038b2e 0x25b21d6c4e505eb 0xeb41c984dd035a) (w 0x56c30d85890b36 0x166c1a441ad8606 0x139c45f82d3075b 0x186c00481ad09c6))))))) (q (q (q (q (q (q (w 0x15da0adc15b0606 0x2409582410b36 0x6b417a84e0835b 0xb425585b8835b) (w 0xbd6120859b025e 0x138600780091789 0x1ff44098c310fdd 0x1382271c4970922)) (q (w 0xbd45f284e702aa 0x56c0048303035a 0x18cc36c415b8c36 0x12241548720835b) (w 0x56e2cd815a85eb 0x924270c9730aa9 0x70c0b98ca489cf 0x139c174812f038a))) (q (q (w 0x2f605e82f289cf 0x207c4168be31049 0x2e9c5218b4e8aef 0x16e6273861b0012) (w 0x6b62dc81ad05d1 0xddc1bf85a30a5d 0x30c12c82f50652 0x139c0d680bd16e6)) (q (w 0xbfc32d896f05d2 0x249435a80370d0a 0x186c18185b905e6 0x114439641ad8b2e) (w 0x188417486b5035a 0x16e417989250596 0x6b630d85970606 0x139c0d681e71529)))) (q (q (q (w 0xc0e1c981ad8b36 0xde429b835f0759 0x56c30d80090606 0x2ac123415b835a) (w 0xc0e0058bee835b 0x2dca1bbc42d086d 0x366005800901b2 0x56c06c84790771)) (q (w 0x7641b343ad86ee 0x1b7c39288110773 0x3641f483ad0f52 0x25ba1d6c37702b6) (w 0x26a21bc1c70bd6 0x56c21b84e796c6 0x192c4b6443786ee 0x3c1d6849f086e))) (q (q (w 0x3661bb815b01b2 0x47a1bbc0091709 0x40c4ce411f8012 0x10de5b185ae875b) (w 0x95c12e857f06a5 0x84e109811886a7 0x132459a82150231 0x145c2ad8583189a)) (q (w 0x1a5428a862306a6 0xd1419f86850d5a 0x1c3c3918037027e 0x4662ad83730e32) (w 0xcdc1d085990e41 0x2cd42dd86690902 0xd1419f82190a2e 0x1ca438c870f0e46))))) (q (q (q (q (w 0x16040a5855b06e6 0x57c2ad833d0b0a 0xa9c29842158e5e 0xc4e26383130b06) (w 0xc4c08c84230dd5 0xdc1a286850d3a 0x466397855b042a 0x11ec1bf81510d91)) (q (w 0xacc20b811908ae 0x1baa08cc72f0d72 0x1b8a0a8c6b9090a 0x30dc5e4421583b2) (w 0x288c5d043139496 0x237c0194353973e 0x250441b83ae86e7 0x19121d7c03306e6))) (q (q (w 0x133c57040bb8176 0x19ec265800b0056 0x11cc57144238a06 0x4c423784cb0056) (w 0x1c427683108903 0x1ec440f85a9021e 0x240446e856b0386 0x16ec3bf86790d32)) (q (w 0x1e6437381d1039a 0x96c12f8255049e 0x118414f8a190492 0x1f54409875f0e5a) (w 0xb2c2e18621038e 0xbcc464830510b6 0x100c29d44618e16 0x97c2848559105a)))) (q (q (q (w 0x23242d685ab0492 0x71c17984610b5e 0x20a4396829f0e16 0x5ba201c6e703b2) (w 0x1c42fa85e90006 0x95412780430baa 0xb2c2d7809b0b86 0x6bc409875f0f62)) (q (w 0x18aa001c70b053e 0x1a5c123416f819e 0x133e15380708993 0x1ec1118241041d) (w 0x1134526858f0272 0x83e31082ca80f7 0x734276c43d0135 0xfda281c77f0dce))) (q (q (w 0x23e428145158372 0x8fc11b87988a5f 0x15ae087809503ce 0xa1c2c2c2890135) (w 0x14bc0e381c50ad6 0x140c0bd82cb0c12 0x1a043cc452f81a6 0xa1c14480a50e16)) (q (w 0x18ac03c87d516de 0x134c21a40798a5e 0xd7463e84950816 0xde41a48a6d05b2) (w 0x1d621a4cbe50726 0xca41bc86e706fe 0xd24414850b09ea 0x20943ea8815169e)))))) (q (q (q (q (q (w 0x167403c815d0a5e 0xc1433f80370d0a 0xb9424143498b36 0x16c42db88cd0cce) (w 0x1b9c1e5805f00c6 0x1d7c1bf89d90f7e 0x1f5440a88130fa6 0x14ec0e384ec80bf)) (q (w 0x142c288882900be 0x1fa461680450a12 0x18ac03588250692 0x201c03c815d0a5e) (w 0x19fc17f86410b3a 0x2a8202fc59b060a 0x140c1278555038e 0x140c017870b0f32))) (q (q (w 0x9e02f80270056 0x2632017c8dd0f31 0x100c157405f806e 0x1e641282cb0c42) (w 0x140c0e881d50005 0x1e427586e70136 0xe39687b1052a 0xc6a1a4c29106c9)) (q (w 0x231a0d3c1a709a6 0x86c2d7435d843e 0xde63ba82990bca 0x53e281814f18a1) (w 0xe0a1e5c4d318dd 0xe2c57f43838262 0x14be2fe87be886b 0x134c50e8c5d0635)))) (q (q (q (w 0x235c0b780e48ad7 0x30c1a4416f804e 0x2dec385434981ca 0x1ec41a480950e5a) (w 0x4cc087815d02de 0x93c385416f8a06 0x140c0b781c08693 0x140c01785030386)) (q (w 0x9c5c38798805f 0x155447882490692 0xbc0e385030136 0x93c2018554805f) (w 0x2a620b7c8250e16 0x115c21e85ad0d46 0xe2cd80028807 0xdc30b8349029d))) (q (q (w 0x11b4385414f82de 0x764373416f882e 0x20a401b86850aee 0xf542f2402f805e) (w 0xde4153869912ee 0xdc35688130ebe 0x12e4013876c8693 0xd2402d852d0f62)) (q (w 0x1a14124825504b6 0x142c0a78799006e 0x286439643498af6 0x2094017870b0692) (w 0x20a401b80030c2e 0x9c2c48c388007 0x71c3d8853d0556 0x20542d785550522))))) (q (q (q (q (w 0x184c0a787990faa 0x14ea013c4310a06 0x166c28e87b1007a 0x142423085ac805f) (w 0x149c0e382a70a76 0x209401b86ad004e 0x1f5440a89a7005e 0xa013c4ed0006)) (q (w 0xdc013882d02de 0x290c603400388f2 0x9e63a84130b3a 0xa7c351891f00f1) (w 0xdc30b85030e5a 0x7442f784ce805f 0x16c57986a3028e 0x1b9c01787b10522))) (q (q (w 0x185c40983930fd2 0x53c16585c3006e 0x1ab430b8402807b 0xc01e847b006e) (w 0x2bcc59984ce8007 0x74c0eb802f0f62 0x140c40984ed038e 0xb2c2e180370c2e)) (q (w 0xe0a780031052 0x316c46e82010bc5 0x1be453289a0805f 0x1bba01ec6fb0e06) (w 0x165c17882e906ee 0xc3447b81fb0362 0x51c0c580f90c46 0x14b427a821b0aca)))) (q (q (q (w 0x142c19e8371064e 0x1c0437b86ed0976 0xdc342834b082e 0x1c1c182867f10b6) (w 0xcec194842d0e1a 0x1c0c37c89a10df6 0x1e4321870880f3 0x2684215842d06be)) (q (w 0x1c0c37c86fb1162 0x1bea03cc705084e 0x109c38186f917b2 0x1994529407980f2) (w 0x1bec458830510b6 0x1c3421387030df2 0x6342e840f9885a 0x16042d484f30432))) (q (q (w 0xf3434e86ad0cfe 0xcfc19b8037060a 0x190c284855b0566 0x1c341a586f70dda) (w 0x6fa0a7c70508fe 0xc3424981c70362 0x13c40ae8191021e 0x141c13384a514a6)) (q (w 0xca4342885b0cfe 0xdc182855f0aba 0x1c2425d833d01f2 0x1e4001847f029e) (w 0x105c1f787010e0a 0xd2c216870d0856 0x1be437d88b11342 0x21ac38384270e06)))))))) (q (q (q (q (q (q (q (w 0xf438186fb084e 0x1c0c37c86fb1162 0x166437f403d884e 0xc2ad833c80f3) (w 0x1c1420b85930e1a 0x147434440f9885a 0x3e438489d9009e 0x1c0c37c89a1085a)) (q (w 0x57c2c0404f884e 0x105c2c980030ab6 0x187c25c842d0e1a 0x3e638186f91342) (w 0x16d41d085d915a9 0x53e2ad8197166a 0xcfc22c82990c5d 0x1bdc3768219029e))) (q (q (w 0x52c09f86950e02 0x188c109414f898e 0x16a422c8517166a 0x1bdc376814f0b56) (w 0xdc356855b0e02 0x131c0a5813f0d2a 0xdc34e858100f2 0x105c001855b0566)) (q (w 0x1c0c37c89a10696 0x1c3402784a109d6 0x164c07c8709085a 0x1e62cd86f4809f) (w 0x7ea07cc0650d8d 0x12e407c82e9113e 0xacc01b869d0b02 0x165c001848d0ab6)))) (q (q (q (w 0x13c216870d082e 0x14240cc40f9807a 0x17942d484b90e12 0x52e37c87030b02) (w 0x156c0a7c5950005 0x1c3421384170296 0xdc356869d085a 0x1bd4148804f0e0e)) (q (w 0x194378414b81f2 0x59c01a86ea82bf 0xd60278707007a 0x197429d86210d45) (w 0xc2c06681ab0a12 0x1bac0b7c29108be 0x1bfc19680f90dea 0x13c383803d0296))) (q (q (w 0x1c0c37c842713b2 0x64614a83448317 0x1c24285830b0dd5 0x52c37f832d0316) (w 0x13c38380f90dea 0x156c2f240f9807a 0x86c2b289148297 0xe6419e83810d0a)) (q (w 0x1bb42858327006e 0xd2c20b87010dee 0x1c1c38186f91342 0x1c3425d804f007a) (w 0x1c2407c8705085a 0xa441e685aa8317 0x2de42a581ef0ba2 0x1a7435686950b02))))) (q (q (q (q (w 0x156c01b813f066e 0x1bdc376800308fe 0x66638687050696 0x19dc47e8bdd0a79) (w 0x2bd401a81c705d2 0xb2c31085950dfe 0x109c4ec86f50332 0x13c38380f90316)) (q (w 0x10b438186f91342 0xcb43574035882e 0x1bfc182850908fe 0x165c2ce86430006) (w 0xf421587070e0a 0x109c0c589d901f2 0x13c01a87030df2 0x165c0014035885a))) (q (q (w 0x13e386855b007b 0x1b1a07cc2d50219 0x4442d5410d839a 0x165c013411188ae) (w 0x286412481fb015e 0x1ab4088896d0dd6 0xd416580370c42 0x7ec5794027809e)) (q (w 0x4462c98002809f 0x1bd41658621009d 0xecc05d418b804e 0x6664b6847b16d6) (w 0x262c52885cd08d1 0x1be438180f90c86 0x62e1c9818b006a 0x1c340c583450005)))) (q (q (q (w 0x115c01386f50522 0x71c18f853e8317 0x1424001809b0066 0x3ec1cb8443068a) (w 0xd438184570316 0x9c37a82910e1a 0x11fc28d85a88317 0xcdc22e86ad04ae)) (q (w 0x26c2d781d103aa 0x1bfc2ad8037068a 0xec400186c70736 0x11ec5b581990176) (w 0x1bd4148818b12da 0x1c0c376870d004e 0x1c1429380350df2 0x62e22f86ea804f))) (q (q (w 0x1c1c2cd8af30de9 0xb2c310818b0e9e 0xe6c21c86ff0492 0x2dac1ca80bb0762) (w 0xd437c87031492 0x286205dc6fb004e 0x1654019418b8c42 0x1c0c05d80fb15de)) (q (w 0x3e2019c027006a 0xf0205dc6f90e06 0x1aa401a896d07ce 0xcc1c980bb0dd6) (w 0x9e37c8703004e 0x222a019c82f075d 0x103c1ee803306d2 0x142419f403388f6)))))) (q (q (q (q (q (w 0x2bb4386863d0a76 0x1bac37f83730006 0x115c01982f71316 0xd4013870308f6) (w 0x23740fd40338df2 0x18f422f855b17e2 0x57c013870d0006 0x1b1c0138c530df6)) (q (w 0xa5403c40bb8dd6 0x1bac22f818b125e 0x1e4297870680f3 0x9242ac840f05c2) (w 0x2ec2268a61080a 0xd40138c530df6 0xc4a03cc03306fe 0x89c11e8adf0c76))) (q (q (w 0x11345308bc914ae 0x13a05dc41109a6 0x1bd41658621015e 0x28e437780bb0b3a) (w 0x1044629839500ae 0xec424683971316 0xcc4ec80790dfe 0x1c0c01a80270df2)) (q (w 0x15e03c86ff0b32 0x1c1c2ca852f0dfd 0x103c17085930df6 0xdfc4ec80570766) (w 0x1c0c0138c530066 0x1192013c0350df2 0x1b1c0ec86f90ace 0x2bc46b80270e12)))) (q (q (q (w 0x194404b40338de6 0x14b41bf84b908f6 0x1b1a02bc50b06ae 0x1a1402b807983b2) (w 0x1c1c16580370c42 0x1c2401a859b0b2e 0xce019822d004e 0x9c38481cf0551)) (q (w 0xce01986f10dd6 0xd636383b90dd5 0xcc37a80270e12 0xa444a98af28067) (w 0x2ea40d8827280af 0x7cc0f040bb83e6 0x1bfc210880881f3 0x3ee0f881f70746))) (q (q (w 0x167a0afc947046d 0x272c3db418b8a82 0x19120ccc2bf0582 0x6ae16182cd085a) (w 0x2d3a0f7ca131925 0xa24112421381ae 0x50c59286cc8437 0x209c151847f05c2)) (q (w 0x315431b803b0b36 0x92410c885b0cfe 0x20842aa809b060a 0x23a40e3810f025e) (w 0x9bc40b81c1038a 0x86c2cb8003035e 0x50e08786008077 0x79c01d879b038a))))) (q (q (q (q (w 0x7120e0c21b050e 0x1824165421998ee 0x242cd82128437 0x7bc5a481c1005a) (w 0xee0e281c10076 0x70606780e5012a 0x235a0f7c2190c6d 0x7040f7803b012a)) (q (w 0xcda01dc59d0b36 0x19fc278874f0b42 0x14ba0e0c32d060a 0x17a417585e7062a) (w 0xcb4133816d052e 0xe84020813f0cde 0x144428981c10752 0xc14133867f09e2))) (q (q (w 0x167423f8809065a 0x165c001859b104e 0x9bc40b87d71042 0xee01d87eb035e) (w 0xd1c0a986ad154d 0x156c19b4153806e 0x10a0f7c3a302db 0x84e0a381f30496)) (q (w 0x24220bbc1db02ed 0xa10cc0c100ca 0x15bc00142018402 0xa662ab8002844b) (w 0x1232160c5410ae9 0x154c00142cd8a82 0xbde1d9800285d7 0xa185c3b70005)))) (q (q (q (w 0x15041e2430d8776 0xc7e2a083c8862b 0xa103c2070005 0x82400143278ada) (w 0xcee2a089da8413 0x2b8a19ec7c50005 0x150419043498a82 0xd5e2a08be68643)) (q (w 0x2b821b4cb0b0005 0x150433843718a82 0xde62a0865086e7 0x30021c0c5411869) (w 0x150426243978a82 0xea62a089c68743 0x2c8201cc5410071 0x32bc00143af8a82))) (q (q (w 0xede2a08c068767 0x5a21ddc54107ad 0x150421f41698a82 0xf162a08b5a8783) (w 0xa1e4c5411879 0x1504630427b84f6 0xf562a085c6879b 0x2c5a0cec19d0005)) (q (w 0x58400143d78a82 0xbc6178800282c3 0x138a05ec5410179 0x150418143dd8a82) (w 0xf9e2a084808607 0x108a03dc54100f5 0xbc00144038a82 0xbe43f87ae8007))))))) (q (q (q (q (q (q (w 0x27da202c28f0b5d 0x2b40058473005a 0x109e25c84ee8847 0x10ae22f84cd05fd) (w 0x191c46a8c8b0186 0x34c64487430b36 0xbca21ec0cf0846 0x10ac31a443f8cb2)) (q (w 0x93408a82308887 0x151c1338af9052e 0x16ac28985630a86 0x32c06385ad0e9e) (w 0x110c31a829f08be 0x189c30a826f035e 0x4fc30180370d5a 0x108c6448743065a))) (q (q (w 0x31c2ce874a818f 0x191a063c03d0846 0x251421180c70b36 0x224c39b40c7887a) (w 0x108c0638945022b 0x112447c40c7887a 0xb145a14297818e 0x2541d68c1703f6)) (q (w 0x23e42118b4911ae 0x87c01e83c503ce 0xa1c0088887041a 0x31c0bd82970512) (w 0xd4413b40c7887a 0x836066845f052a 0xa5e4c485f11911 0x155210dc21b0469)))) (q (q (q (w 0xc2438a435183f6 0x1e22211c0d50f1a 0x4c4201443d808a 0xc1423f8a5e8807) (w 0x13ca221c7e30fca 0xc1433f80451562 0x11760ae850908b3 0x1af40f082911785)) (q (w 0xc14356867f09e6 0x142422e859d006e 0x13f422184fd02ba 0x17b222ec50902ba) (w 0xf6419f44618f9a 0x142424e8461104e 0xb4c22e859d1006 0x13f40d086a106c6))) (q (q (w 0x2b1c20b8a50867f 0x1a84401833f0fea 0x57422181a10b3a 0x13f422e881b0a12) (w 0x200c4a38570867f 0x115416c831488c3 0x68427e85230d42 0x1184232c0470022)) (q (w 0x6840c280470042 0x118627e82ff0ca6 0x7840f988870f29 0x1eb40d08185008e) (w 0x110c40d833f08c2 0x11741ac850902ba 0x1094613433f89fa 0xdc4205861d0a66))))) (q (q (q (q (w 0x227c23783bb0386 0x60400882cd0262 0x100a1ddc4fd0342 0xf2a0c4c1310312) (w 0x1e6a0dccbc90372 0x6da201c7b301f2 0x12ca0dbc5bf0522 0x6dc2ff440b8a2a)) (q (w 0x102c25c84030ab6 0x148423283bb0372 0xd640ae85090316 0x6840c0833f059a) (w 0x1143d241b789fa 0x9a462343598f42 0x12cc26b861d0582 0xcfc166831d018a))) (q (q (w 0xa0413e80110012 0x148435082d902f6 0xeee0d084fd036e 0x2b1416681f50995) (w 0x2c1a0fac2c10456 0x14e4131807b140e 0x1ee51484d30eaa 0x9f4023809303e9)) (q (w 0x1ec00882d90502 0xb4c1dd8a290c3a 0x5ec0d085210d42 0xb3419f8009036e) (w 0x1dc072404789fa 0x9f414082690456 0x6e416c82c1050a 0x29c407882810312)))) (q (q (q (w 0x135c30e82cf0a66 0xcfc16681830816 0x11c0c286a10a42 0x2022023c1a109fa) (w 0xd643d6407b808a 0x239c503847a8127 0x4c446381c30a66 0x60c03488fc8307)) (q (w 0x87c35083630a42 0x6042e4861d0a46 0x11c01e84fd0342 0x804130406984d2) (w 0x315c001861d11fa 0x148401e8181093a 0x31120c1c1a109fa 0x1e944468189838e))) (q (q (w 0x2542098020836f 0x161c11a8663082e 0x12e40878b530cce 0x128420585fb0906) (w 0x19fc279847d036e 0xc1430b869d0c12 0x200c3c680370596 0x57428487bd0ffa)) (q (w 0x1a841a585210302 0xf40a784fd0342 0x6de02380690306 0xa620dcc43d0f29) (w 0x8d40f380950786 0x156420b81b90462 0xb2c2c185870c12 0x2d4c2568011029e)))))) (q (q (q (q (q (w 0x12e429981c3021e 0x14840c0815d0a12 0x1a8416c803d030a 0x1a40c184fd0342) (w 0x1a634e81b7008e 0x71c049c88d0125 0x142430b806907ee 0x148401e814f02ba)) (q (w 0xdc02381a109fa 0x18840c4809280d3 0x57428480690596 0x68427e85210302) (w 0x1a6023803d029e 0x57428482510371 0x1a4124818309fa 0x9443c64189808e))) (q (q (w 0x1a412481830312 0x209a034c047029e 0x142403487eb00f6 0x11c0a784fd02ba) (w 0x9ec32f816080d3 0x924107809280f7 0x8941e58c17038e 0xd8c0c086130c3a)) (q (w 0x68429080690d42 0x13f4023803d029e 0x24a0b0c50902ba 0x18840e3853315ca) (w 0x58409d82cb0386 0x614004815d0a12 0x184c30e807b044a 0x1a841b1803d0302)))) (q (q (q (w 0x53c0d0852100d2 0x2b62023c4fd008e 0x68427e86a1071a 0xa8c3d54069808e) (w 0x1a429040938f5a 0x2fd2034c4fd0342 0x194c17f41618976 0x105c0fd82b28303)) (q (w 0x62621681838f36 0x1e4c54584270961 0xdd41ad87890b7a 0x1e443c389a7082e) (w 0xe7c17187888343 0x1cdc0b5801d06fa 0x30c21180d104ee 0xb8439a878f08aa))) (q (q (w 0x1e0c14a87950736 0xd7c0d0401d8e2a 0x1664166859d003a 0x1e444d3834b08ce) (w 0xdc35686850f0e 0x94c16585c30cb6 0xbfc32983910f1a 0x7c20b83e305c2)) (q (w 0x484188401d8312 0x177433a87930d7e 0x16d42e98395143a 0x7340e882550f2e) (w 0x28640e381d903aa 0x1e3c2cc86cf0552 0xdc30b87150e6a 0x5ae2bd813f0cde))))) (q (q (q (q (w 0x32c2d8829f0d19 0x5ac3c6845f090e 0x269c3798099013a 0x1e1439a878f003a) (w 0x185c38a87870f22 0x62400f80370d5a 0x6041c8401d8306 0x27642d83048133)) (q (w 0x32e38e84050f41 0x20220b5c1c716b1 0x8c20c1c72f019a 0x32091c2330246) (w 0x126c28f418997be 0x5f416641a185ae 0x6e604a81f0836f 0x6820eac8730599))) (q (q (w 0x7341b341a18932 0x7d612f81b483e3 0xc4a100c24f0369 0x76c2268a61044e) (w 0xcb43a141dd83ba 0x235410fc4890c8e 0x89621f80c3019e 0x35c64982fd169d)) (q (w 0x19543108096844f 0x202417083a303ee 0x89c0728095169e 0xb840c080fa812f) (w 0x167404b4181969e 0x71c0ac81e509a6 0xb342ed81c30966 0x194c2ce80fa812f)))) (q (q (q (w 0x2540fd82350c0e 0x5663cd8c9301ca 0x4a4114841707c5 0x89e2e082fe8253) (w 0x33c07280950251 0x235a094c4af05c2 0x8c66448229977e 0x1da417081590252)) (q (w 0x25e04b810f059a 0xdec47c85350759 0x12c424d8189064a 0x25e2cd82cd012e) (w 0x176c34b838301bd 0x2724098815b11d2 0x15ec2ce81808253 0x394008859b012a))) (q (q (w 0x4a400f8097019e 0x284c0db8768812f 0x25e09480970462 0xe1a094c22501c9) (w 0x16ba0acc2890892 0x86c39b418183f6 0x8d43cd4189821e 0x4fc42086030b06)) (q (w 0xb0416a851f0972 0x1dc134822b0ab2 0x7ec04a81890406 0x166c166801f0252) (w 0x1de1148133021e 0x193c2ce850f01f5 0x166c166801f027e 0x3dc19688088313))))))))) (q (q (q (q (q (q (q (q (w 0x8bc200814d05ea 0x196407280c301ae 0x6de165862105e6 0x7c0db80950311) (w 0x1dc0e181c70b36 0x3414f872480ef 0xb340c080771762 0x1de04b81590b36)) (q (w 0x17e40e18bc903c9 0x235c0944159859a 0x16943a741298266 0x1a9411a4181808a) (w 0x60447a41898f1a 0x180c0c483a301ee 0x254087801f027e 0x60600f81290b3a))) (q (q (w 0x79c10182370e6d 0x8940c0815d050e 0x4cc087813f0c06 0x60600f8129012a) (w 0x6de29c83ed0d75 0xf4418780eb10b1 0x16ac0fb854d032a 0x6241d180990b52)) (q (w 0x193c30182df0696 0xbcc464813f0d2a 0x179418c40eb821e 0x15642b980eb17d2) (w 0x16bc12481470b1e 0x622075c2110136 0x4fc30184170132 0xa240c04189812a)))) (q (q (q (w 0xb5426c833a8303 0xf740c4818101d6 0x2541d58bbf0b3a 0x340ac810f0252) (w 0x4fc2fc864f0d2a 0x25c0d0801f059a 0xf9a03bc0770b36 0x25c03b813103aa)) (q (w 0x117c0f1407785d2 0x3ae04c87fe812f 0x302c0758049128d 0xcec0ad84170b66) (w 0xcdc1c081c10fc2 0x1d1c4ae847f0746 0x166c063889f101a 0xb7408481050216))) (q (q (w 0x126401e87ff0936 0x273c04a80ea8093 0x1f8419d815b082e 0x7bc0e081e71032) (w 0xb744ae847f192e 0x1a543ff83a30936 0x42c0848747027e 0x1c0a075c03d020a)) (q (w 0x105c24f88190842 0x126425882e11646 0x117c39241298936 0x193c09480ea82b3) (w 0x1d1c3ff8049027e 0xf4082810b0212 0x1242cd880c8093 0x2064274833a8093))))) (q (q (q (q (w 0xd1424d82dd05b6 0x124392845f053e 0x14ba024c03d0ffe 0xdfc3f081a107fe) (w 0x127424d85370726 0x41408581090e8e 0x20440ac805e81d7 0x1ffc088880d01d6)) (q (w 0x158436f405f8522 0x73426840eb8522 0x4a608481050216 0x3ac40884491809) (w 0x12602487a90522 0x42c12488ff0da9 0x1ea2075c109020a 0x14a02fc05f007a))) (q (q (w 0x1c0a029c04901d6 0x4fc42080eb090a 0x17c024832f1032 0x41408581090e8e) (w 0x14e02987a880bf 0x31c17481290299 0xcbc40c879100a6 0x1262ce805f0092)) (q (w 0x126024805b0f51 0x23440881d909a1 0x42408581050092 0x14e05883028093) (w 0xc7a02fc0b1075d 0x3ae01e808d8b3a 0xb7a082c5cb0f5d 0x12ac1668a150616)))) (q (q (q (w 0x12dc161860b125a 0x25240c541098092 0x31c20683b11712 0xb0c458807d015a) (w 0xa4345410b8092 0xc7c0598bbf0b32 0xdf2085c07d0216 0xa401581c51822)) (q (w 0xbdc18580b3177e 0xb0c458807d0216 0x444043410b8092 0xc2c17b838b177e) (w 0xac02482c31162 0x22c417b807d0166 0xd42043c0490586 0x2cc5d0812980b2))) (q (q (w 0x2320acc2cd00fa 0x166c03e8159015a 0x1b041ef8393071e 0xba416188b107b6) (w 0x23602480870216 0x1cec52389391625 0x14041a18ba1022a 0xc7c056840d06fa)) (q (w 0xe3c03e80950b32 0x22c408583df0726 0x12404680870586 0xa40848128811b) (w 0x2b403e831f0056 0xe4c1c7808d02b2 0x22c41ed86c107be 0x21c08582e90586)))))) (q (q (q (q (q (w 0x1f405940298092 0x21c206837a810f 0x1462014c029125a 0x2bc03e847b088e) (w 0xc540a740878052 0x1f40438b4707b6 0x2d8a043c029015e 0xc7a046c63101d6)) (q (w 0x232056c1110b32 0x4c4260408d8726 0x71c61281c31182 0x2cc07584e68167) (w 0x2b40468b8901d6 0x2ac05780870726 0xa603e82c30052 0xa8a03ecb4905d1))) (q (q (w 0x1cdc31486470236 0x44432f8298810f 0x2b610c8360811b 0x2612059c04905bd) (w 0x1244d040eb8092 0x42e02489d88213 0x5a094c049134d 0x12400940178092)) (q (w 0x5660248b008027 0x2d320c0c0490851 0x1245c541898092 0x70602489a28343) (w 0x2daa0eac04910d1 0x1244a041e38092 0x7de024869a83df 0xa4a101c049189d)))) (q (q (q (w 0x1241d942118092 0x89602483b48433 0xfd2114c04906e9 0x1244c5422b8092) (w 0x36024800c8463 0x24fa119c0490871 0x1242f642538092 0x9a6024831684c3)) (q (w 0x6f213bc0491495 0x12413a41bd8092 0x9ee024843a84eb 0x2fa13ec04907e5) (w 0x1241a940bf8092 0xa160248c7c8503 0x772001c0490005 0x80c12040498092))) (q (q (w 0x2d120eec10704c6 0x5b2101c2bb057a 0x99a0b6c2bb057a 0xaf415c82e902ce) (w 0x2ccc13342938f3a 0x289a14ac2bd0572 0xa5a159ca890052 0x1f5a14bc1d5014e)) (q (w 0xdfc284814d1516 0x19f414d8611029b 0xadc17f82f30c82 0xa540e384eb0572) (w 0x18440d9814c852b 0x99c320867d0536 0xae415b82ff05e6 0xa5417484eb057a))))) (q (q (q (q (w 0x604159414d8f6a 0xc0403b42959596 0xa6e0d7803d07de 0x94410189270b0d) (w 0x2c3c20b84b90fae 0xa6c3dc82b3073a 0x13ac01e82cd029a 0x27e04f86f68407)) (q (w 0x194c14087b90756 0xf4166820305fe 0x80e0a684eb045a 0xa0c0998bcd0f79) (w 0xad415c80c316ea 0x93c4ba41338576 0x3945df86f7126e 0x193430486590266))) (q (q (w 0x8b404f80750caa 0xfbc101829309d6 0x2eb45c986f680eb 0xdec0e38535012a) (w 0xbe40d0829703aa 0x80c14980750f72 0x84c57a4075829a 0x254204fc29115e6)) (q (w 0x1f2a099c2bb057a 0x4ca0a6c0750222 0x5360a681338376 0x534101c59b0f39) (w 0x89a03ac0750f96 0xa0a0a6c2bb056e 0x4cc08842939506 0xae414941338406)))) (q (q (q (w 0x27425442038576 0x2d5c25442938236 0x4fc133866f02ba 0x1f2c15e82b9056e) (w 0x99e03a87c70266 0x1f1c13382930ed5 0x1d615e82b700ea 0x99e182867f1435)) (q (w 0x80a0b8c18d02e1 0xbfc113865b012a 0x6363de82bb056e 0x153a113c2670f95) (w 0x10d408441bb8376 0xa0c06687188213 0x89a149c2bb0572 0x1f3c15e82b90266))) (q (q (w 0x53c0c6407580ea 0xa3c1d341338f72 0x80c061865b0e32 0xf43ce80af110e) (w 0x1e14099814f0f7a 0x444178413380ea 0xaec15e81ba831b 0x2bc0ea41bb8266)) (q (w 0x80e14f85ae83ab 0x1c62113c0650da5 0x2dc37b42038406 0xbfc329819b0406) (w 0x2de15d82b7029a 0x172c1cc82170291 0x97c0dd83370aaa 0x105c21687d70dee))))))) (q (q (q (q (q (q (w 0x1ed405b87b90566 0xaec39e82bd044e 0x1dac2508133058e 0x12a40578882816f) (w 0x6ec09f81e70cde 0x2dc3e382bd056e 0x1f5a0a4c0750f0a 0x105c2be84b90b16)) (q (w 0x1564337819b1066 0xbfc19b813f0ca6 0x4cc15d82bd056e 0x5243dc80b70f8e) (w 0x1f5c0b68132816f 0x2f2413387ce8293 0xaf415c87cb059a 0x1e1405b81310266))) (q (q (w 0x195c149414d80ea 0x1d43c284090c2e 0x110463283cc82db 0x1f3c5e4817709a6) (w 0x5342cc87bd02da 0x1e740a481330522 0x2dc03a87850262 0x25421683aa829b)) (q (w 0x43c25c82470b16 0x156433784a91066 0xcdc09f865303ce 0x5343e382ff0376) (w 0x4cc15d82bd056e 0x53603a87850292 0x12a441981450241 0x1d400082bd056e)))) (q (q (q (w 0x8aa000c0b7035e 0x1f1c0988c5b04c6 0x7e42fb85e10002 0x4fc0f382170cde) (w 0x1415e81bb066e 0x4cc03a87850576 0x5341378149016e 0x77409582108003)) (q (w 0x1d60d187ae800b 0xa0c01f83230c49 0x107420c832b03d2 0x1d4a01fc0010746) (w 0x2de07380ed0c1e 0x273a076c02f0b5d 0x3e43cb412b835e 0x53c174896b1846))) (q (q (w 0x24da099c7af0b32 0x4407280950286 0x7cc09980d10b32 0x1e5a099c14f0f5e) (w 0x4ce2ce81331846 0x9aa0a1c47f1045 0x21941a34145849e 0xbc0a4c0cd0e22)) (q (w 0xdc30b826f0e56 0x1c42017c133100a 0x185c099c72b049e 0x1c240178797006e) (w 0x185c0998708805f 0x2943cb8133806e 0x1d4362402f805e 0xdc34086170f2e))))) (q (q (q (q (w 0xbe017870906da 0x175a03ac0010b6d 0x4003414d8002 0x60008ab8800f) (w 0x1e5c174811d0435 0x5b60d58260823b 0x1152062c0c50279 0xa45fd80d508ee)) (q (w 0x79206ac341165e 0x40409d413d8782 0xab40ec82ee8203 0x4ee16586210136) (w 0x1360ba81a50099 0x1b8c06082a30dc1 0x6c0e682ae8183 0x69649b82e88337))) (q (q (w 0x2fd20d5c1310881 0x9242d7409d813a 0x9140ab800c8377 0x242e287650386) (w 0x4bc4398245025e 0x2c40e041e98156 0x22c0f6821c8163 0x174c14582570ad2)) (q (w 0x4842ef8007029a 0xc642858044800f 0x82c3a182990af2 0x191c3a581071392) (w 0x574088814f030a 0x3c416882c301ea 0x30c301815e808b 0x7cc0ae8279027e)))) (q (q (q (w 0xafc25b810f0e76 0x18d2045c0f501e2 0x19c18c87d90592 0x16643a584d50746) (w 0x1e1c23782e9030e 0x3c415f80f50116 0x4440c3408b8e76 0x3d4045804508de)) (q (w 0x66a022c0f1057e 0xdc30b8635053e 0x3d415f846f05d2 0x55413b408b81e2) (w 0x2e5c23884b702e6 0x31c03b414d857e 0x5345cb8107035e 0x3c415f80f5007a))) (q (q (w 0x1d2a022c08b008a 0x166c2ce86471942 0x323c04a85708117 0x3e439b40f589aa) (w 0x1d2c39d862901ea 0x1d0c04581870b32 0xc14329867f1392 0x18a4078815d05fe)) (q (w 0xf40c3408b808a 0x1eda045c08b0222 0x24da07ac0f11392 0x18d207cc1850202) (w 0xf4080c73b0a4a 0x4020a6c74b02ba 0x19fc65087cd02fa 0x3d40ae814d060a)))))) (q (q (q (q (q (w 0x22c3a580450c52 0x183c26a410181e2 0x3e442d847f021e 0x16641828647126e) (w 0x167431480f5029e 0x3c4022808b0202 0x2982045c019008b 0x2e1a078c3550302)) (q (w 0x46439540f586ba 0x104c1eb841481f3 0x7140ab82528203 0x29c47d41198386) (w 0x236193808c829b 0x76c174415585ee 0x57e0b982e882af 0x4920b9c2910d01))) (q (q (w 0xdbc1744125851a 0x26604c820482fb 0xba20c2c89905d1 0x3d408c41878c26) (w 0x84a07ac131170e 0x2d41514119854e 0xdc30b809e816b 0x48a04fc2f30c1a)) (q (w 0x97c388412398fe 0x70612484368337 0x210c2c040038006 0x14dc0e384b915ea) (w 0x16020e1c55b0a76 0x18844208af5074a 0x14242d486b70d66 0x70e2ad82910386)))) (q (q (q (w 0x42615982f90211 0x1c5207ac0f505d1 0xa3c09d41db880a 0x24da09dc7150f2e) (w 0x1eba0f6c8e90096 0x52e3d987ad0296 0x9120fcc4590885 0x65427942038ace)) (q (w 0x8c2de416382c6 0xa8c25181210afe 0x30520cac47f05ce 0x73c2e98a53004a) (w 0x1c1423f816102c6 0x1c1c38487010dda 0xd34286852a82c7 0x1862848060840b))) (q (q (w 0x1aaa105c37705d1 0x243a109c3931612 0xfb450e844d0092 0x69e269831b034e) (w 0x102210bc1d70561 0x93410b421b841e 0x7fe13181fe842f 0x1042034c0690a75)) (q (w 0xd5407881810792 0x87621786ba81e3 0x2d6201cc2650071 0xa44124855900c2) (w 0x742268a610092 0x1641cd87328093 0x13fc14a40618c8a 0x1ce1a78072844f))))) (q (q (q (q (w 0x8ae1be8b4b1691 0x1caa0a9c45f02a5 0xc2437f4247841a 0x544397424d8dd6) (w 0x1b2410686da82a3 0x1ecc1848808841b 0x49e09382e884a7 0xba209bc1af026d)) (q (w 0x4bc174417f82fe 0x77e0d781de825f 0xba20e2c1c505d1 0x4c4174417b82f6) (w 0x5d60ba82e88263 0xba209cc1af0271 0x67c1744261860e 0x99e4e182e8833f))) (q (q (w 0xba2135c1af191d 0x6bc5d0426f9712 0x9e61fd82e884ef 0xba2141c5c905d1) (w 0x6bc3a042939836 0xa5e55082e8852b 0xba214cc8f905d1 0x227c174429b91d2)) (q (w 0xac60d78a4c855b 0xba215ac1af0751 0x241417442b79932 0xaee5ff82e88573) (w 0xc7215ecc5705d1 0x36c17442c1835e 0x20e0d7808281b7 0xba2006c00d05d1)))) (q (q (q (w 0x68c17442c38c76 0x9a613482e88347 0xba2163cc5b05d1 0x17417441bd837a) (w 0xb260d7863080bb 0xa02062c1af0189 0x47c1744281835e 0xee01d82e8823f)) (q (w 0xba20bbc17705d1 0x6bc36240df81be 0xb4646082e8859f 0xba2169ca1305d1) (w 0x31c17442d79912 0xb6e5ba82e8818f 0x47209ec13d05d1 0x6ac174411d835e))) (q (q (w 0x13602682e88357 0xba20d7c1e905d1 0xe417440038006 0x7a60f682e88073) (w 0xba20f6c22b05d1 0x124174405380a6 0x3c00a808a8093 0x8ae0e383ce8117)) (q (w 0x1d216ec15d031d 0xe1455940758146 0xb7e0ec86d08147 0x28a128c251086d) (w 0x1e8436884bb03b2 0x13a051c7ab0f5e 0x1ecc01b8617045a 0x2b4c335404f84a2)))))))) (q (q (q (q (q (q (w 0x1552128c5910b1e 0x1040b842df85be 0x10639c87ab10ea 0x5c624b84910a95) (w 0x96410b824b0081 0x1e9c3d78105039e 0xb2c2f980370c2e 0x41621682508083)) (q (w 0x10410bc2910591 0xb64112404189d6 0xd5c16b8373014e 0x1bd2112c42d05f6) (w 0x9463d782df049e 0x1a5404fc171013d 0x13ac12881f3027e 0x27a020c1110082))) (q (q (w 0x5fc0f6409f83e6 0x534059417f8686 0x68410e818105ae 0x24b45fb414d9392) (w 0x7b40a688e483db 0x5fc636837b159e 0x4a44b68393045a 0x13c1b5819914ea)) (q (w 0x1b42020c1110082 0x1c5c154814d839a 0x196c0b9824c82ff 0xb2c17f86ad0b86) (w 0x1042cc817f006e 0x1d411b40418222 0x5940d88b3f0142 0x78402d824b01d2)))) (q (q (q (w 0x185c0f9817115e6 0x1a541658609006e 0x2d8c3404075827e 0x1a5404f80a18dea) (w 0x2bca04fc4eb027e 0xdc30b81050492 0x7a074c13f0d2a 0x8b40f980e900ea)) (q (w 0x13c020809f0142 0x7642aa40418222 0x504073812280eb 0x15545d4828d0516) (w 0x5c416586090b5e 0x27e0f9813f0d2a 0x18242e180bb1119 0x295a05dc2910c42))) (q (q (w 0x462073c4db0c92 0x26c2e1869502e2 0x7cc165813f013e 0x94410b84eb0522) (w 0x113204fc0410942 0x13fc26981890382 0x4440278041013e 0x27e0a1881c8083)) (q (w 0xd2074c5cf0dc1 0x944099825102e6 0xfc41538ba8806b 0x1b60f9806d0236) (w 0x4160f9816703c1 0x7cc02d82dd03c1 0x17cc03687068233 0x2ec12782cb0c12))))) (q (q (q (q (w 0x464050406d9036 0x284082806c8177 0x1b605d80410596 0xf1a05dc1570555) (w 0xf9437d406980d2 0x1c1c37f837f0726 0x53c034801f0e0a 0x5cc02d81c70066)) (q (w 0x1040368035045a 0x2eec36340698142 0x185c050806902e6 0x10b407f4069806e) (w 0x149c18c856b03ee 0x16c37a406d89a6 0x2860e38555049e 0x13c11682cd00da))) (q (q (w 0x1b601a804100d2 0x1b40ce80a107ed 0x1a402784d30082 0x17407a4035806a) (w 0x196c13884888083 0x19f409f869505fe 0x16a027c3a305e6 0x26641374069842a)) (q (w 0x1b64e480d50526 0xb4413440a18316 0x1e34066815281ff 0x1c5414785990222) (w 0x1d2082c0350f06 0x1d63d786d10d06 0xcc07c819b04a5 0x1bfc0cd87208067)))) (q (q (q (w 0x16cc19484891012 0x196c35680330042 0xbfc01b86210b86 0x30c0d7806d0596) (w 0x41402e807501ca 0x16cc22482ba8067 0xcc15c8b63044a 0x44408281af00da)) (q (w 0xd9c0ec86ce8067 0x1e0c3cb81058e2a 0xefc50b4119806a 0x8f404240a98152) (w 0x16413d83eb0472 0x11ec142832109ca 0x8a4229844f0896 0x9bc05485b30c7e))) (q (q (w 0x27240c580d5034a 0x16601c80330416 0x51c12b825f02c5 0x52c2d782530136) (w 0x19bc33e8b6301f2 0xbcc2e1865b0d5a 0xb2c17f8037027e 0x82c01a806d00b2)) (q (w 0x111202cc0330232 0x63405782d70432 0x11241e340859392 0x2142d98c0b0096) (w 0x82c02c806d16c6 0x76a019c0330232 0x16601a878303f6 0x1b608c80410065)))))) (q (q (q (q (q (w 0x4b414182eb058d 0xff40ba813d03ca 0x4c403681c5034a 0x1f2019c0330232) (w 0xe4c45f81ed0a0a 0x442036c0330b32 0xd43c180330092 0x21740e1408580da)) (q (w 0x44400e82b30726 0xcc03680850f36 0x62a036c0350f06 0x7445f896d0896) (w 0x1b601a806d0066 0x22fc38a832902dd 0x1b40a7878d0726 0x1b601980350f06))) (q (q (w 0x8740c086730165 0xce4075846a810b 0xe4c0d788bf06f6 0x1b4019805d0b32) (w 0x17410580a080bb 0x55c07f405d80da 0xcc009c2bd0026 0x236186808c8143)) (q (w 0x7bc05d8187002d 0x1ec00c8209011a 0x84a046c111029e 0x282054c0330222) (w 0x4440a782d700f6 0x17405480d9011a 0x1b202ec06d0066 0x982020c05d0082)))) (q (q (q (w 0x2af40d283fd0a6a 0x10416682ad173e 0x1b402e81310066 0x71434381a48083) (w 0x17402081310222 0x9aa019c06d0066 0x2bc443812b00fe 0x13841b386b88083)) (q (w 0x176019807512e6 0x20ac0e783670e5d 0x1b6019805d0f66 0x1fe384825f01d9) (w 0x1e0c38a828f0669 0xcc01b8617006a 0xb5456781e2811b 0xdec02088e500aa))) (q (q (w 0x27242cc83930222 0x156046806d0066 0x154050c21300d9 0x3946368a8680ab) (w 0x1b402a808d0156 0xa2c09240558142 0xb2c12c85cb0be6 0x196c1d3406d839e)) (q (w 0x26c349810c8143 0x1741c98b63006e 0xcc04681d50042 0x28404b405d80aa) (w 0x18dc052872f0306 0xe4c1a4880914c6 0xa4441581110b32 0xcc084802100ce))))) (q (q (q (q (w 0x1e6c02a87d90f66 0x2f12033c03500ba 0x92462e80d50cc2 0x149438881c71012) (w 0x185c3ec872f06ce 0x20ac1c9837b006e 0x1d8c033896900da 0x1743d9879b102e)) (q (w 0x1542508033006a 0xbdc11d841080ab 0x604193858f02aa 0x1aec13a405d82b2) (w 0x102033c39307d2 0x44406c8033044e 0xe34222404180aa 0x63426a811500ba))) (q (q (w 0x17606c83ef015e 0xdc30b8b63059d 0x26a046c03300db 0x1e0c38a828f09f6) (w 0xce0198097806a 0x2fc09486bb153d 0x66406c83930082 0x23402a803306d6)) (q (w 0xdac0cc80670316 0x2a7a020c08d00aa 0x364088836900ba 0x2341c980410066) (w 0xfe2019c055006a 0x6641c984d304fa 0x1541b58033011a 0x1062e786e88067)))) (q (q (q (w 0x2c09780ab06e1 0x4c464883b680ab 0xcc02980af06e2 0x71c124817c80bb) (w 0x1f4402d8af300cf 0x1a443d0408d805e 0x4ec3c140a18066 0x44c02e40a9806a)) (q (w 0x1a0c05140b38066 0x882051c0330f66 0x12ec30c81690cda 0x1a4020830510b6) (w 0xcc051859901d2 0x28e05480b30042 0x155438881d90d91 0xedc52a824900ea))) (q (q (w 0x2a402980af16fa 0xcc05182cb0c42 0x1eac03786d080a7 0x1be01987b30f42) (w 0xfc133806b0035 0x2b1c47b8023021e 0x1b5c36d82e70ae2 0x228c0d7805b03b2)) (w 0x20d417f865b0ca6 0x8e182885b0976 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34714700478037713882166367519380580743122765758493),(1,8892371077308789702702),(2,9187320822454533054599),(3,312047499297970129331802322202770304161591971738107910),(6,98967590600750),(9,1085468127590965294),(11,98967590600851),(13,80273610948624),(14,119309226369078),(15,14362787926),(16,14362820694),(17,2620634321282636149505889236458510643796336686),(19,16174997528),(20,14161666199),(23,16107331696),(24,1121499123834839191),(25,1695930),(26,1523767),(27,413),(28,9187316318854703898670),(29,9150620991289979502638),(30,1532018),(32,136347495833659),(33,52174349017582079009859655311515041832),(34,94018043199622),(35,15906488491),(36,616566985867966638719412650030),(38,7453281838030795137070),(39,34760565358555159717298235),(40,1121528812863414441),(41,614090803521196144189026213934),(42,837770145065492526),(43,14020966784803711713339),(44,16644522166),(46,7932937721840910884910),(47,8043748803868984664179),(48,61481845719324408449308839558192717922),(51,71031550063299063303249966),(52,128650444619835),(54,16107651119),(55,13577920657414138241082),(56,52174511276858908223245567086349860904),(57,2028471242300452216018334853971974),(59,8523359635189950996526),(60,7583703064),(61,75264524655616365983866994),(62,1035927981262946350),(63,131953878573168),(64,118211661455507),(65,8486470661088258187311),(66,616566985277769950991608094835),(67,4746653354684074017435684610555951),(68,4169446096401324023825),(69,1597611),(70,96722921064772239823953966),(71,508965587939352605),(72,117277610963816738579562513),(73,70730646787462470421659686),(75,12483739695),(76,846820508149536170096974290966),(77,491568),(78,517972787999858726),(79,8855491124144945102947),(80,1053944572620955691),(81,614090803521214158587535695918),(84,136355549495478),(86,8486430115488411803690),(88,118211393020039),(89,69521315270121649077116974),(90,517972787932479537),(91,1612415116274950179),(92,499728),(93,75264524556531677361709102),(94,70730646931578211273465906),(96,70730646769448071912087568),(98,8892384585907574980655),(99,14429937710),(101,113262180548664),(108,136903090692231),(109,75264155630656302175559726),(110,175929980952593),(111,7158178967747667476526),(112,131955220676655),(115,9187519004480456212649),(118,131953878499384),(119,873790146729820294),(120,5050916748231600545349192463335539),(121,873796743799586950),(122,127005875159086),(123,13825065021),(124,136355548913692),(125,103372308143959300899389462),(126,873793445264703622),(128,8043748798918967836787),(130,100063141912630),(133,132505379938498),(134,3288719384),(136,1925234),(140,16107651254),(142,72544035498868365467181078),(143,1035930730847363118),(144,10846928735012546469894),(147,100616656707630),(148,136903761952962),(151,100616522227758),(152,127005875298350),(155,819747502366441519),(156,1035920284480225327),(159,420),(162,1441182120482643985),(164,96720817753091287584038941),(166,102258474098735),(167,1794162),(168,1693489807051382812),(173,963884132261617799),(175,102815948431406),(176,108203325485551235583762470),(181,1121528814205984817),(182,9187514494833112236232),(187,1085496714423746606),(189,102815813951534),(191,12482723887),(194,132502762373166),(197,128657491705971),(199,11408908334),(200,544998783004925981),(202,3992233582707386744269500476126972255016435752),(207,12684992558),(208,14430101639),(209,1080966727187955758),(211,9187564043226314358990),(212,74962293200719306162569384),(213,9187564043223428407342),(214,100617260679303),(218,3758481425),(219,75264524642109967228846195),(220,1540314091594899526),(221,1515580),(222,72844680538322124657705006),(223,96768433111086),(224,1523897),(226,11409866798),(229,12214280208),(238,1121499123834855559),(239,97318323159087),(241,1085488470972596418),(244,70730683757550851753033774),(248,32438747373585),(250,66523607801873),(252,579425459663894030720105799722),(253,16644489273),(255,1121514516997644435),(256,30239724085265),(257,100616455241776),(258,111234531356220838533414989),(259,102816619585650),(262,114860719424538915549700112),(263,321),(264,98967590625448),(265,1117025214444388559),(269,127005874855996),(271,57493857411620293063866376159171895322),(277,93463790362641),(279,7018293144695921571928420030791706),(280,121510733349058),(281,9187564034978970435768),(288,1121499123901980838),(291,940939013525921878126946377787),(294,114860719424538916086571032),(307,129203757473838),(310,9150458859502760444038),(311,873778601320824878),(315,69823804979453883109654575),(316,102815478538286),(317,1121523864255873208),(320,8523413693780991590447),(329,873798943158386734),(330,9187564044321865908271),(331,96767157788718),(332,102816149495854),(333,127005875322926),(334,34760565381070958293868591),(336,1548474),(337,517972787932479526),(340,393245),(342,1044962122311065646),(344,8486331036855090610223),(346,569508639911113083534466506799),(347,1085468126920122414),(352,75264524655623515695136815),(353,132502762119214),(354,30790016974870),(356,16106618927),(357,432),(358,15705333875),(361,127005002620974),(365,1053944578527420462),(366,3288711211),(377,416),(383,428),(386,424),(400,136903225057395),(409,12349530259),(414,101167351881842),(418,66528171753532),(419,32989308665882),(420,1040433780785995891),(432,26391433527334),(434,32989308600346),(435,3959816221),(440,6863013045421294633075),(444,1121523865396904051),(459,9039742366815723110515),(464,75264487744095128089059443),(470,16107610289),(475,569518312461471699435135221875),(476,62126366629905),(478,596757829582484924594896044208),(482,1103481976277581939),(483,11812552750),(486,1121523862913581171),(487,96768432398353),(489,981897973699403803),(490,7505070978810781986970028349177906),(492,128649974751323),(494,1666451723256750181),(496,7859263338288086687922),(497,48384350666774),(510,11812519982),(515,127005874331694),(533,481935193209544730),(537,972895731307700371),(548,1450044),(550,1121528813870317752),(552,175929444130845),(557,7932942225992777425031),(570,1121528813870244013),(579,517964540790104090),(580,12765664862997775466522),(581,8855473096552094556231),(583,7158165463545855164462),(586,126458401448087),(595,13208337187767973437478),(602,175937967030319),(609,13577857542692556046415),(612,7158160957199126675594),(613,8523413693231168536710),(653,277331515939561726010775109666),(658,50031738830877),(680,13087326224),(682,458800),(693,9187564043226314358960),(696,103367400792108542871592982),(706,1548336),(723,13577348635934797389872),(727,491576),(734,463919145969901590),(737,3547451),(741,7583760431),(750,3186983),(770,963870386151374982),(772,3547447),(780,886401642377635721902182555727),(784,3547457),(790,1080944184179867760),(796,136905372541104),(802,8486475169637500305608),(803,1053922586415644778),(809,3514711),(813,3514715),(830,3416427),(831,3481963),(832,4026982425),(833,136351924568121),(839,113254932652091),(842,3449203),(847,481918149437284378),(850,119852807692343),(851,487322567697236210098364656279447784841295),(856,1657386792527716369),(860,8120639516),(861,1121528812863561843),(862,8634112156672665083962),(863,8634112154473641828406),(865,15435874365),(887,80273610948632),(904,175925820325917),(923,819735405792378934),(929,927821796849270862),(1050,196819561537571),(1052,539769061058762446553242501160),(1069,3481959),(1074,100615380738099),(1091,14429905050),(1098,132506722082992),(1104,963850593868234838),(1119,16174932170),(1130,102814740168794),(1131,12550586507),(1138,1035945575462789254),(1143,126456320278589),(1146,15704342589),(1150,74962293200719305290121384),(1153,3481969),(1172,21475229725),(1186,14429667475),(1187,1261591),(1200,132505044328583),(1209,16106528815),(1246,136903694032953),(1266,100617260679225),(1278,56826413423925238221193367),(1291,136903627784342),(1292,21475295261),(1300,1085494518957400233),(1306,16174932166),(1321,13208413754460270772294),(1350,8523269561548874596490),(1353,175925551824921),(1379,4243215057748501389391),(1411,1121523862846480534),(1412,132506856317129),(1418,127007553347719),(1428,14429667463),(1438,175925820301337),(1447,1053962173465280650),(1448,873798944500695178),(1457,1523773),(1465,12282183815),(1503,117659959222411),(1508,1121528813870399654),(1510,986394982230483078),(1530,13208386729564038815782),(1541,70730646931632093517660294),(1543,1035947767908229147),(1545,8080642284869578449030),(1550,7158178974346951868550),(1563,124806650757288),(1565,1080930438539321431),(1596,1657386792259280913),(1599,10884029392041627942946),(1603,114363102224523),(1605,102814740168732),(1606,1080966725309087856),(1609,1116995522328051832),(1616,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577650 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe2419882ed000d 0x13c5298205032e 0x5842d3809b0a62 0x1f740ec80dd08fe) (w 0xcc01a86d70fca 0x188433f890305e6 0x216c25d88350596 0x18642614007860a)) (q (w 0xcc25d8023000e 0x104182885b1206 0x764477809a800f 0x1bc00380238dc2) (w 0x841ee83051206 0x28c09f869500a6 0x71c10140078152 0x1060178370807f))) (q (q (w 0x10404a8c3b0b79 0x166441182a3021e 0x2a405980210916 0x20ac40e80330fce) (w 0x30ec563404f800e 0x13c402805d0042 0xbc3f3881d1056 0x1e01980a9000e)) (q (w 0x10b4030832108f5 0x15a027c13f0d2a 0x13c30b86ad08ae 0x16643c186bf006e) (w 0xcc01a842d0166 0x95463f404f800e 0x155404d8121032e 0x1b440ec80630d62)))) (q (q (q (w 0x1af425184bf0dea 0x1e8417385990126 0xcc01a87390f4e 0x14e182885b1206) (w 0x1b5c0ec868f0135 0x14a4000405b8066 0x128c36e86c9097a 0x11fc0eb81d303b2)) (q (w 0xb9c5b180690136 0x14c2cc805b016e 0xc1433f885b0042 0x8c02780370d5a) (w 0xd408287828003 0x2bc0408a16809f 0x26f42aa405380ba 0x2b1c0ec8c79082e))) (q (q (w 0xcc3d087a50da2 0x522030c0370d0a 0x18e36d86c9051e 0x12e412483970b19) (w 0x18c0ec8c790aaa 0x16c01b86850c2e 0xee436d406380c2 0x18c04a85710e42)) (q (w 0x14c010806100b6 0x1c17f8653009e 0x3b2000c0230002 0xf8c20b85910492) (w 0x43c25c8041012a 0x208c04f82a30946 0x8442d808d0916 0xdc02e83050c2e))))) (q (q (q (q (w 0x1e5c3d7802f103a 0xcc01a80070002 0x832003c14f0003 0x2d8c03482af03b2) (w 0x1ab416585c30c42 0x1b4417f865b006e 0x91c411402383b2 0x26c01187af100a)) (q (w 0x1c000811116c6 0xdc35682cb0b86 0xdc2000c2ff0cb6 0x20c08083b7005a) (w 0x16a003c033015e 0x5fc14786c900ca 0xcc07080010592 0x2d8c10d40018002))) (q (q (w 0x10605480010047 0x106020807f1055 0x8e00080230231 0xb6c0f4804d03c9) (w 0x2bc31680db04ce 0xbc1fe80f50156 0x10408c81310046 0x603680010066)) (q (w 0x1eaa011c4070135 0xbe01987a1094e 0x78c0b684dd06f1 0x401983b10216) (w 0x225413d4041885a 0xb340bb8c36809b 0xab40d581310072 0xd40248782809f)))) (q (q (q (w 0x4269804f0002 0x13e16188fc8093 0x14e37181f10e51 0x16e36b81f10e39) (w 0xa3c388886504e5 0x59c02d80650d92 0x170c01b861700a6 0xd9202dc0330596)) (q (w 0xcc05083d30d1e 0x118c0ca851a80c3 0x156c0c885dd0b52 0x1b1c010809103a2) (w 0x1c0438286ed0df6 0x97c34186b90166 0x26c011825704ba 0x1ab442d8b630b5e))) (q (q (w 0xd401b83050c2e 0x402c85270066 0x26c12f810c80c7 0x18e0318b630b5e) (w 0xb9c2cc80b5104d 0x8c05988210042 0xa3c01987eb06ce 0x18c3d980590e5e)) (q (w 0x18c3f586e900ca 0x93434140238066 0x170c5b185af04be 0x1ab417f865b0596) (w 0x8aa031c023006e 0x1cbc292836702ba 0x202401987eb0f66 0x8e03186e90046)))))) (q (q (q (q (q (w 0x19436d85250d91 0x1bfc2b8870480c7 0x194c04c40658df6 0xb94039406985fe) (w 0x128c27b8057004a 0x1afc3ca84a50a92 0xd943c680c90b32 0x12e41e3815d0a4a)) (q (w 0x1a542c785910ab2 0x185c356885b0cfe 0xc1409f81c70492 0x1e4c04d85af006e) (w 0x7438a8049051e 0x1e0c39a878f0f12 0xdc2012c033006a 0x9402a8bcd01a2))) (q (q (w 0x42c05d40558046 0x10b40ff8433002e 0x9401c800100ba 0x117c2d540178046) (w 0x10c2cc85450fba 0x12e45fa84a50fca 0x71c1fe804d021e 0x2cf404d824904b6)) (q (w 0x1c7434786fb0196 0xcc3d087df0fc6 0xdc35686170002 0xc1442d82cb0b86) (w 0x15407240438046 0x11541f0810a80ab 0x8c4023804b0a76 0xff431c83c7047e)))) (q (q (q (w 0x34131809b038e 0x15414980e30586 0x401982a116c6 0xe601180250072) (w 0xbc1a384a7181d 0x90c08784b903ce 0x71c12483fd009a 0x945b1809b0b5e)) (q (w 0xc1442d80210002 0xe402180170046 0x26c03385ae802f 0x9400b80a516c6) (w 0x12401c818b0046 0x9604b80178046 0x163c15882230569 0x1a201cc00100a2))) (q (q (w 0xe41228417012a 0x10450b40438066 0x1060128023015e 0xb9c02d84170371) (w 0x1b8436b86d10072 0x26c2d781cd0492 0x1664020802116c6 0x8c17f8653004a)) (q (w 0x1e82020c033002e 0x14ea023c03300c2 0x16c01740498a3a 0x2f42ac858d0972) (w 0x25412181e70092 0x4a408780690216 0xe402184170862 0x26c2d781c70492))))) (q (q (q (q (w 0x104003802116c6 0x5c000830510b6 0x1e01280230066 0x1c5414781bb0899) (w 0x401a8783003a 0x2f2460981b6802f 0xd240198599059a 0x7600080070046)) (q (w 0x2c1c5b1844901e1 0x5c00084d3015e 0x5aa010c023000e 0x62c0db809b09f2) (w 0x84000803316c6 0x8c0038017003a 0x13a00bc14f000f 0xff419e848f024e))) (q (q (w 0x26c2d781c70492 0x164000811116c6 0x59c031401d800e 0x86023817f00a6) (w 0x1c0888017003a 0x8e0038110803b 0x400e80070005 0x53c088802100b2)) (q (w 0x1a7c16e4003800e 0x33414785250136 0x1c543c180170f1a 0x5e01a80230f2a) (w 0x4c0e0833d091d 0x5c0a7811100f6 0x60008003000e 0x170c0b386dd00e1)))) (q (q (q (w 0x14c0a381c9039a 0xe2d7809b0596 0x2d8c000814d0135 0x408880350006) (w 0x1542000cb63000e 0x3c148809b0456 0xcc3db879f0116 0xe2cd80018002)) (q (w 0x2003c1fd0001 0x34c000401781ae 0x8613f8000803b 0x2011c0cf0001) (w 0x16740004025850e 0xce01e8000805f 0x201ac2070001 0x5ec000403982be))) (q (q (w 0x1060bc8000807b 0x2021c8d50001 0x27f4000404784f2 0x12e14c80008093) (w 0x2026c8d70001 0x322c000404f9926 0x14e646800080a3 0x202ac45b0001)) (q (w 0x90400040578346 0xc6018800080b3 0x202dc1bd0001 0x56c000405d823e) (w 0xee01d800080c3 0x2031c0df0001 0x1dc0004067818e 0x1b60ee800080d7))))))) (q (q (q (q (q (q (w 0x2037cc1d0001 0x2c40304001800a 0x9940938058800b 0x1ce1d0805880e3) (w 0x1e4c3c68ca10f11 0xe4000806280eb 0xac02380e48003 0x1745a78c0b005a)) (q (w 0x10c2158742805b 0x8c00e80c300a2 0x2d3c0158c0a808f 0x19c02e80e50006) (w 0xc4026806e80bb 0xf601e8b5080c7 0x9203bc333091d 0x12c01881c70b0a))) (q (q (w 0x63c2aa404b809a 0x8c03b80010492 0x24a438a4001803a 0x1d603a879480f7) (w 0xb203fc20f00f5 0x1a9c3a1402d80ce 0xbc02e40818c8e 0x19c5df804c80bb)) (q (w 0x71c549807e8107 0x9bc04a829700ca 0xbfc329801f01ca 0x17401782cb0c42) (w 0x20e019808300ce 0x45c0c985111071 0x155465081f903d6 0x1b0c07b82c5046a)))) (q (q (q (w 0x106c340824f11ea 0x1a40328075083e 0x39403e809502ba 0x182417f8653003e) (w 0x19c182867f0596 0x3dc34086fa80d3 0x20c005806880fb 0xc02e802f0066)) (q (w 0xc00b802c8017 0xcb41ec402d8016 0x286202ec4870912 0x174034c7210d4a) (w 0x188417f865b00fa 0x7c117807d8596 0xb417f865b0186 0x19c001800b002e))) (q (q (w 0x4bc077400b8066 0x26c0e381a8805b 0xf400540838512 0xabc12f80788117) (w 0x15c01282890b5e 0xec00582cb0c42 0x8fc0e2403b8116 0x22c01d806f009a)) (q (w 0x132201dc00b16e6 0x74011802d0042 0x136005803b0043 0x5c03380051815) (w 0x2044504005803a 0x1e6011801d009e 0x1e4055803f037d 0xc182885b000a))))) (q (q (q (q (w 0x9b201fc05700ce 0x13401f8035035a 0xec00e8023005a 0x20c01240358016) (w 0xd404582b70006 0x4c037403b8016 0x2c5b9803b000e 0x2c0108007806a)) (q (w 0x10c10f88a08027 0x196c009805b035a 0xc016800505fe 0x1c061801d0046) (w 0x19c00580350066 0x67c1d6800c800b 0x1c401e8025078e 0x2a003c00b000a))) (q (q (w 0xa92006c00500c6 0x9403b8263030a 0x2dcc01e800d000e 0xf402580050016) (w 0x14000800b000a 0x67c02440018016 0xb4c07e400581ca 0x8c00e80010072)) (q (w 0x1ac0838039000a 0x16019800100ce 0x19c03580390535 0x60198001000a) (w 0xa5409c81030799 0x39c09b400580b2 0x114437540078996 0x2e25a824f0e12)))) (q (q (q (w 0x36001802f169d 0x472009c0e50056 0xb340fd82770b96 0x860728003012a) (w 0x2015c05f00c1 0xa74371402d8582 0x2b40e686d70dc2 0x314265403580ea)) (q (w 0x8441c680848073 0x137c0128041190e 0xa242c78591078a 0x7340da809b0492) (w 0xb8424a80870182 0x29c00082cd04ee 0x2c24472800c8077 0x1fc310800a807b))) (q (q (w 0x23a01fc9730596 0xfc000404188be 0x6d405c85ae8093 0x8cc026c2490097) (w 0x1aec0b68645072a 0x10b402480c51792 0x1260008003059a 0x12402bc1fb0095)) (q (w 0x2c03d40498002 0x124302400b92e6 0x6cc127807a8093 0x194c03280350096) (w 0x19f4165862105fe 0x12d201ac01f05e6 0xd401c800703f6 0xb2c31080e5012a)))))) (q (q (q (q (q (w 0xb34024802f128a 0x1bf2003c0010006 0xe63fd86d903ea 0x57407280310049) (w 0x92402c810f06c2 0x25cc16485550512 0x160268004804b 0x41668025036e)) (q (w 0x1b1c12f86e88063 0x54402582a9039a 0xde01c80370d3a 0xc00388870062) (w 0xec01f40078002 0xc000842d081e 0x82014c0070052 0xa0407280290426))) (q (q (w 0x1c00182cd0002 0xf2014c6050043 0xb34000800b0582 0x18840148011000e) (w 0x15c01080030596 0x28a40ef40118002 0x94002856b08ea 0x3e2002c001059a)) (q (w 0x28d2010c9730552 0x25407d802105c2 0xbfc329802f01ca 0x4444380050072) (w 0x160008003000e 0x251c01a40079652 0x4c166803f034e 0x240008003005e)))) (q (q (q (w 0x402b8007000a 0x90a002c00516e6 0x11c323400780e6 0x514013801e8013) (w 0x72c0e6807f00fa 0xb2c310804b0016 0x400180170186 0x27940da400b800a)) (q (w 0x222008c0ef0036 0x1d0c00d805308be 0x7402180510c8e 0x2a3400340138046) (w 0x1340028023003a 0x400280130156 0x8c00e8008800f 0x2f22004c003000a))) (q (q (w 0x2743f94013826a 0x27440040218fea 0xf54010805d1006 0xf3408781e70972) (w 0x92402c80550486 0x4fc025865b0d2a 0x30c03680ab05fe 0x1c0048013002e)) (q (w 0xc16680050016 0x3cc00840078002 0x8c00e80010013 0x15401b400b800a) (w 0x2c02b804b0492 0x14000800700ae 0x1cdc100801a800f 0x46011801d0dde))))) (q (q (q (w 0x14a005c02b0015 0x10c02886470082 0x4001803f01b2 0x140038023003a) (w 0x1fc24480688027 0xb2c0e3865b0c42 0xef4194801f05fe 0xb44b088bf0342)) (q (w 0x5c06180010022 0xb340038013000a 0x36400440118006 0x8c00e80010022) (w 0xfa004c005000e 0x1400b80010016 0x2c541094001800e 0xa7c1a2400b8726))) (q (q (w 0x10c028804f08be 0x1400080030016 0x60198009000e 0xafc0004003801e) (w 0x1e00a8000800b 0xc02280190001 0xaa438d4009800e 0x1edc2a883cf038e)) (w 0x3400180010012 0x7000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h7 h31 h32 h55 h59 h61 h62 h79 h80 h95 h96 h111 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577650 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1265,(R Z2194 u59 59),Z3574⟩,⟨(R u65 Z450 65),(R u125 Z1491 125),Z2511,Z3813⟩,⟨(R u82 Z906 82),Z1793,(R u125 Z2743 125),(R Z3932 u76 76)⟩,⟨Z1071,Z2017,(R (R Z3092 u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4156,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1322 82),Z2233,Z3619⟩,⟨Z528,(R (R (R Z1549 u78 78) u96 96) u126 126),Z2594,Z3860⟩,⟨Z938,(R u98 Z1836 98),(R Z2801 u126 126),(R Z3951 u78 78)⟩,⟨(R u82 Z1109 82),Z2070,(R u62 Z3194 62),Z4053⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1389 u95 95) u123 123),(R Z2301 u61 61),Z3686⟩,⟨(R Z591 u16 16),(R u98 (R u65 Z1692 65) 98),Z2655,Z3884⟩,⟨(R u18 Z971 18),Z1893,Z2912,Z3992⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2106,Z3337,Z4088⟩⟩,⟨⟨(R u7 Z306 7),Z1414,(R u62 Z2348 62),Z3757⟩,⟨(R Z697 u16 16),Z1746,Z2694,(R Z3912 u72 72)⟩,⟨Z1027,(R u98 Z1942 98),(R u62 Z2971 62),Z4012⟩,⟨(R (R Z1232 u72 72) u96 96),(R u98 Z2152 98),Z3503,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4131,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1277,Z2200,Z3579⟩,⟨Z460,Z1500,Z2537,Z3828⟩,⟨(R u82 Z912 82),Z1798,Z2753,(R Z3936 u76 76)⟩,⟨Z1076,Z2030,Z3117,Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1332 82),Z2252,Z3635⟩,⟨Z554,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z950,Z1852,Z2872,(R Z3956 u78 78)⟩,⟨(R u82 Z1120 82),Z2083,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2309,Z3708⟩,⟨Z626,(R u34 Z1719 34),Z2665,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u18 Z983 18),Z1903,(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u32 Z1184 32),Z2116,Z3395,Z4092⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z1443 u76 76) u96 96),(R (R Z2380 u78 78) u126 126),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),Z1764,Z2699,(R Z3916 u72 72)⟩,⟨Z1039,(R u98 Z1950 98),Z2981,Z4018⟩,⟨Z1236,(R u98 Z2161 98),Z3521,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z922,(R u34 Z1802 34),(R u62 Z2761 62),(R Z3942 u78 78)⟩,⟨(R u18 Z1083 18),Z2043,(R (R Z3122 u123 123) u128 128),Z4043⟩⟩,⟨⟨Z146,(R (R Z1363 u31 31) u59 59),(R u112 Z2261 112),Z3644⟩,⟨Z558,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z961,Z1872,(R (R Z2884 u55 55) u64 64),Z3981⟩,⟨Z1130,Z2091,Z3317,Z4062⟩⟩,⟨⟨Z249,(R u32 Z1401 32),(R u125 Z2321 125),Z3721⟩,⟨(R u79 Z657 79),(R u98 Z1732 98),Z2673,(R Z3902 u72 72)⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R u125 Z2944 125),Z4004⟩,⟨(R u32 Z1196 32),(R u34 Z2128 34),Z3458,Z4096⟩⟩,⟨⟨(R u1 Z423 1),Z1464,(R (R Z2404 u15 15) u48 48),Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1777,(R (R Z2721 u55 55) u61 61),(R Z3922 u76 76)⟩,⟨Z1048,(R Z1979 u55 55),Z3001,Z4023⟩,⟨Z1247,Z2171,Z3540,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1299 18),Z2226,Z3615⟩,⟨Z516,(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z934,Z1824,Z2769,(R Z3947 u78 78)⟩,⟨(R u18 Z1095 18),(R Z2060 u72 72),(R u127 (R u125 Z3164 125) 127),Z4047⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1369,Z2277,Z3670⟩,⟨Z580,(R u34 (R u1 Z1666 1) 34),Z2647,Z3880⟩,⟨Z966,Z1881,(R (R Z2907 u119 119) u128 128),Z3985⟩,⟨Z1156,Z2097,Z3327,Z4081⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1410,(R u62 Z2335 62),Z3735⟩,⟨(R Z669 u78 78),(R u98 Z1739 98),Z2681,(R Z3907 u72 72)⟩,⟨(R u82 Z1009 82),(R u34 Z1924 34),Z2965,Z4008⟩,⟨(R u32 Z1202 32),Z2140,Z3495,Z4100⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R u112 (R u80 Z2479 80) 112),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R u125 Z2731 125),(R Z3927 u76 76)⟩,⟨Z1057,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3017 u126 126),Z4028⟩,⟨Z1256,Z2181,Z3560,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4128,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1267,(R Z2195 u59 59),Z3575⟩,⟨(R u65 Z452 65),(R u125 Z1492 125),Z2512,Z3823⟩,⟨(R u82 Z907 82),Z1794,(R u125 Z2744 125),(R Z3933 u76 76)⟩,⟨Z1072,Z2018,(R (R Z3093 u59 59) u64 64),Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1323 82),Z2239,Z3620⟩,⟨Z532,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z940,(R u98 Z1837 98),(R Z2804 u126 126),(R Z3953 u78 78)⟩,⟨(R u82 Z1113 82),Z2076,(R u62 Z3195 62),Z4054⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3697⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z2656,Z3885⟩,⟨(R u18 Z972 18),Z1894,Z2920,Z3994⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2112,Z3339,Z4089⟩⟩,⟨⟨(R u7 Z307 7),Z1424,(R u62 Z2349 62),Z3763⟩,⟨(R u80 (R u79 Z751 79) 80),Z1751,Z2695,(R Z3913 u72 72)⟩,⟨Z1032,(R u98 Z1943 98),(R u62 Z2972 62),Z4013⟩,⟨(R (R Z1233 u72 72) u96 96),(R u98 Z2154 98),Z3505,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1282,Z2205,Z3589⟩,⟨Z469,(R u32 Z1501 32),Z2538,Z3829⟩,⟨(R u82 Z914 82),Z1799,(R u62 Z2755 62),(R Z3937 u76 76)⟩,⟨(R u18 Z1077 18),(R u112 Z2039 112),(R (R Z3118 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1337,(R u112 Z2254 112),Z3637⟩,⟨(R u79 Z555 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2623,Z3868⟩,⟨Z951,Z1854,(R (R Z2880 u55 55) u64 64),(R Z3957 u78 78)⟩,⟨(R u82 Z1121 82),Z2086,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1395 32),(R u125 Z2310 125),Z3716⟩,⟨Z627,(R u34 (R Z1729 u2 2) 34),Z2666,(R Z3899 u72 72)⟩,⟨(R u18 Z985 18),Z1905,(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨(R u32 Z1187 32),Z2117,Z3434,Z4093⟩⟩,⟨⟨Z406,(R (R Z1445 u76 76) u96 96),(R u63 Z2394 63),Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,Z2700,(R (R Z3918 u76 76) u78 78)⟩,⟨Z1043,Z1958,Z2989,Z4020⟩,⟨Z1239,(R u98 Z2163 98),Z3524,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4147,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u62 Z1507 62),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z924,(R u34 Z1810 34),(R u62 Z2762 62),(R Z3943 u78 78)⟩,⟨(R u18 Z1087 18),(R u112 Z2045 112),(R u127 (R u125 Z3161 125) 127),Z4044⟩⟩,⟨⟨Z158,(R (R Z1364 u31 31) u59 59),(R u112 Z2266 112),Z3651⟩,⟨(R Z562 u76 76),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3876⟩,⟨Z962,Z1874,Z2898,Z3982⟩,⟨(R u7 Z1132 7),Z2093,Z3318,Z4063⟩⟩,⟨⟨Z261,Z1404,(R u125 Z2322 125),Z3722⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),Z2678,(R Z3904 u72 72)⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R u125 Z2956 125),Z4005⟩,⟨(R u32 Z1197 32),(R u34 Z2132 34),Z3488,Z4097⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),(R u112 Z2472 112),Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,(R (R Z2722 u55 55) u61 61),(R Z3923 u76 76)⟩,⟨Z1051,Z1985,Z3007,Z4024⟩,⟨Z1248,Z2172,Z3543,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4153,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1303 18),Z2227,Z3616⟩,⟨Z520,(R u32 Z1514 32),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z935,(R u98 Z1826 98),Z2776,(R Z3948 u78 78)⟩,⟨Z1100,Z2064,(R u127 (R u125 Z3165 125) 127),Z4048⟩⟩,⟨⟨Z194,Z1370,(R Z2297 u61 61),Z3680⟩,⟨(R Z586 u16 16),(R u34 (R u1 Z1668 1) 34),Z2652,Z3881⟩,⟨Z967,Z1882,(R (R Z2909 u119 119) u128 128),Z3986⟩,⟨(R (R Z1176 u71 71) u95 95),Z2100,Z3328,Z4082⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u32 Z1411 32),Z2336,Z3739⟩,⟨Z678,(R u98 Z1740 98),Z2682,(R Z3908 u72 72)⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),(R u62 Z2966 62),Z4009⟩,⟨Z1212,(R u98 Z2145 98),Z3496,Z4103⟩⟩,⟨⟨(R u65 Z446 65),(R u125 Z1480 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3801⟩,⟨(R u82 Z901 82),Z1790,(R u125 Z2734 125),(R Z3928 u76 76)⟩,⟨Z1063,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3071,Z4029⟩,⟨Z1259,Z2183,Z3561,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4129,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1273,(R Z2196 u59 59),Z3577⟩,⟨Z455,(R u125 Z1493 125),Z2513,Z3826⟩,⟨(R u82 Z909 82),Z1795,(R u125 Z2746 125),(R Z3934 u76 76)⟩,⟨Z1074,Z2021,(R (R Z3094 u59 59) u64 64),Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1325 82),Z2243,Z3632⟩,⟨(R u79 Z550 79),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨Z941,(R u98 Z1839 98),(R Z2805 u126 126),(R Z3954 u78 78)⟩,⟨(R u82 Z1114 82),Z2077,(R u62 Z3197 62),Z4055⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1392 u95 95) u123 123),Z2307,Z3703⟩,⟨Z624,(R u98 (R u65 Z1695 65) 98),Z2657,Z3886⟩,⟨(R u18 Z974 18),Z1899,Z2921,Z3995⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2114,Z3341,Z4090⟩⟩,⟨⟨(R u7 Z310 7),Z1429,(R u112 Z2356 112),Z3765⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1752,Z2696,(R Z3914 u72 72)⟩,⟨Z1037,(R u98 Z1948 98),(R u62 Z2977 62),Z4014⟩,⟨(R (R Z1234 u72 72) u96 96),(R u98 Z2157 98),Z3510,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1285,Z2211,Z3591⟩,⟨Z471,(R u32 Z1502 32),Z2539,Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),Z2756,(R Z3938 u76 76)⟩,⟨(R u18 Z1081 18),Z2040,(R (R Z3119 u123 123) u128 128),Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,(R u112 Z2255 112),Z3639⟩,⟨(R u79 Z556 79),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2624,Z3873⟩,⟨Z952,Z1866,(R (R Z2881 u55 55) u64 64),(R Z3958 u78 78)⟩,⟨Z1126,Z2088,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨(R Z244 u71 71),(R u32 Z1399 32),Z2311,Z3718⟩,⟨Z628,(R u98 Z1730 98),Z2670,(R Z3900 u72 72)⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z4002⟩,⟨(R u32 Z1190 32),(R u34 Z2122 34),Z3451,Z4094⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1446 u76 76) u96 96),(R u63 Z2396 63),Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,Z2707,(R Z3920 u76 76)⟩,⟨Z1044,Z1960,Z2994,Z4021⟩,⟨Z1241,Z2166,Z3528,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4148,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z512,(R u62 Z1510 62),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z925,(R u34 Z1811 34),(R u62 Z2767 62),(R Z3944 u78 78)⟩,⟨(R u18 Z1089 18),(R u112 Z2051 112),(R u127 (R u125 Z3162 125) 127),Z4045⟩⟩,⟨⟨Z159,(R (R Z1366 u31 31) u59 59),(R Z2273 u76 76),Z3658⟩,⟨Z569,Z1659,(R (R Z2645 u119 119) u123 123),Z3877⟩,⟨Z963,Z1875,Z2904,Z3983⟩,⟨(R u7 Z1135 7),Z2094,Z3319,Z4079⟩⟩,⟨⟨Z262,(R u32 Z1406 32),(R Z2324 u111 111),Z3724⟩,⟨(R u79 Z659 79),(R u98 Z1736 98),Z2679,(R Z3905 u72 72)⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R u125 Z2957 125),Z4006⟩,⟨(R u32 Z1199 32),(R u34 Z2134 34),Z3489,Z4098⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),(R u112 (R u80 Z2474 80) 112),Z3794⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,(R (R Z2724 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨Z1052,(R (R Z2005 u111 111) u119 119),(R Z3012 u126 126),Z4026⟩,⟨Z1251,Z2175,Z3553,Z4119⟩⟩⟩,⟨⟨⟨⟨Z88,Z4154,Z88,Z88⟩,Z1311,Z2231,Z3617⟩,⟨Z521,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨Z936,(R u98 Z1827 98),Z2782,(R Z3949 u78 78)⟩,⟨(R u82 Z1103 82),Z2065,(R u127 (R u125 Z3166 125) 127),Z4051⟩⟩,⟨⟨(R u1 Z200 1),Z1375,(R Z2299 u61 61),Z3682⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1669 1) 34),Z2653,Z3882⟩,⟨Z969,Z1887,(R (R Z2910 u119 119) u128 128),Z3989⟩,⟨(R (R Z1177 u95 95) u119 119),Z2102,Z3333,Z4083⟩⟩,⟨⟨(R u7 Z303 7),(R u32 Z1412 32),(R u62 Z2337 62),Z3741⟩,⟨(R Z694 u16 16),(R u98 Z1742 98),Z2690,(R Z3910 u72 72)⟩,⟨Z1023,(R u98 Z1936 98),Z2968,Z4010⟩,⟨Z1215,(R u98 Z2148 98),Z3498,Z4104⟩⟩,⟨⟨(R u65 Z447 65),(R u125 Z1482 125),Z2488,Z3803⟩,⟨(R u82 Z902 82),Z1791,(R u125 Z2735 125),(R Z3929 u76 76)⟩,⟨Z1064,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3085,Z4030⟩,⟨Z1262,(R Z2191 u59 59),Z3564,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4130,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1274,Z2198,Z3578⟩,⟨Z459,(R Z1494 u95 95),Z2525,Z3827⟩,⟨(R u82 Z910 82),Z1796,(R Z2749 u119 119),(R Z3935 u76 76)⟩,⟨Z1075,Z2027,(R (R Z3096 u59 59) u64 64),Z4037⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1329 82),(R u112 Z2250 112),Z3633⟩,⟨(R u79 Z551 79),(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z948,Z1850,Z2859,(R Z3955 u78 78)⟩,⟨(R u82 Z1115 82),Z2080,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R u125 Z2308 125),Z3704⟩,⟨Z625,(R u34 Z1714 34),Z2664,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u18 Z981 18),Z1901,Z2922,Z3996⟩,⟨Z1182,Z2115,Z3380,Z4091⟩⟩,⟨⟨(R u7 Z357 7),(R (R Z1441 u76 76) u96 96),(R u112 Z2357 112),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z2697,(R Z3915 u72 72)⟩,⟨Z1038,(R u98 Z1949 98),(R u62 Z2978 62),Z4017⟩,⟨Z1235,(R u98 Z2160 98),Z3517,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨Z472,(R u32 Z1503 32),Z2541,Z3832⟩,⟨Z917,(R u34 Z1801 34),Z2757,(R Z3941 u78 78)⟩,⟨(R u18 Z1082 18),(R u112 Z2042 112),(R (R Z3120 u123 123) u128 128),Z4042⟩⟩,⟨⟨(R Z139 u71 71),Z1343,Z2257,Z3641⟩,⟨(R u79 Z557 79),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2630,Z3874⟩,⟨Z960,Z1867,(R (R Z2883 u55 55) u64 64),(R Z3959 u78 78)⟩,⟨Z1129,Z2089,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4061⟩⟩,⟨⟨Z247,(R u32 Z1400 32),(R u125 Z2319 125),Z3719⟩,⟨(R u79 Z656 79),(R u98 Z1731 98),Z2671,(R Z3901 u72 72)⟩,⟨Z995,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z4003⟩,⟨(R u32 Z1191 32),(R u34 Z2125 34),Z3452,Z4095⟩⟩,⟨⟨(R u1 Z420 1),Z1447,(R u63 Z2399 63),Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1768,Z2710,(R Z3921 u76 76)⟩,⟨Z1046,(R u7 Z1976 7),Z2995,Z4022⟩,⟨Z1242,Z2170,Z3536,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1297 18),Z2223,Z3614⟩,⟨Z515,(R u32 Z1512 32),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z926,(R u34 Z1815 34),(R u62 Z2768 62),(R Z3945 u78 78)⟩,⟨(R u18 Z1094 18),(R u112 Z2054 112),(R u127 (R u125 Z3163 125) 127),Z4046⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R (R Z1367 u31 31) u59 59),Z2276,Z3666⟩,⟨Z575,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨Z964,Z1880,(R (R Z2906 u119 119) u128 128),Z3984⟩,⟨(R (R Z1151 u31 31) u55 55),Z2096,Z3325,Z4080⟩⟩,⟨⟨(R Z270 u2 2),(R u32 Z1407 32),Z2329,Z3733⟩,⟨(R u79 Z660 79),(R u98 Z1737 98),Z2680,(R Z3906 u72 72)⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),(R Z2962 u123 123),Z4007⟩,⟨(R u32 Z1200 32),(R u34 Z2137 34),Z3491,Z4099⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1471 u31 31) u61 61),(R u112 (R u80 Z2476 80) 112),Z3799⟩,⟨(R u18 Z891 18),Z1780,(R (R Z2726 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨Z1053,(R (R Z2006 u71 71) u111 111),(R Z3016 u126 126),Z4027⟩,⟨Z1254,Z2177,Z3559,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4155,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1316 82),Z2232,Z3618⟩,⟨Z522,(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨Z937,(R u98 Z1828 98),Z2795,(R Z3950 u78 78)⟩,⟨(R u82 Z1107 82),Z2067,(R (R u125 Z3175 125) u126 126),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1381,(R Z2300 u61 61),Z3684⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1689 65) 98),Z2654,Z3883⟩,⟨Z970,Z1892,(R Z2911 u128 128),Z3991⟩,⟨(R (R Z1178 u71 71) u119 119),Z2103,Z3335,Z4084⟩⟩,⟨⟨(R u7 Z304 7),(R u32 Z1413 32),(R u62 Z2339 62),Z3756⟩,⟨(R Z695 u16 16),(R u98 (R Z1745 u66 66) 98),Z2691,(R Z3911 u72 72)⟩,⟨Z1025,(R u98 Z1937 98),Z2969,Z4011⟩,⟨(R (R Z1229 u72 72) u96 96),(R u98 Z2151 98),Z3500,Z4106⟩⟩,⟨⟨(R u65 Z449 65),Z1490,Z2499,Z3806⟩,⟨(R u82 Z903 82),Z1792,Z2736,(R Z3930 u76 76)⟩,⟨Z1065,Z2011,Z3091,Z4031⟩,⟨Z1264,(R Z2193 u59 59),Z3572,Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
