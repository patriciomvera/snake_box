import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7583703085) (lf 136904298930377) (lf 737315)) (node (lf 114908697043081) (lf 101717107875993) (lf 56631426072614) (lf 15369683030)) (node (lf 3959644171) (lf 1035937878814244998) (lf 134705476960436) (lf 3959644171)) (node (lf 88859811120682653817520134) (lf 50033618231379) (lf 3178857) (lf 88859811120682653817520134))) (node (node (lf 4764917767) (lf 63225878454323) (lf 53332555817037) (lf 11677679662)) (node (lf 12013723795) (lf 1548349) (lf 136905372803303) (lf 15436914790)) (node (lf 8117414155484147122316) (lf 1663051) (lf 7315628093) (lf 8117414155484147122316)) (node (lf 11342766217) (lf 14832804051) (lf 117657408552976) (lf 11342766217))) (node (node (lf 1812062219) (lf 16443154611) (lf 53332555800657) (lf 131953610063926)) (node (lf 47832446984211) (lf 4026925088) (lf 16175177933) (lf 47832446984211)) (node (lf 6509830169) (lf 8707854109071898132620) (lf 3309861) (lf 6509830169)) (node (lf 4094009387) (lf 972895731106496662) (lf 117657945423896) (lf 4094009387))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 13060754226330580041762) (lf 737347)) (node (lf 119307280507029) (lf 1876169) (lf 132506722107568) (lf 119307280507029)) (node (lf 1368227) (lf 7583965201) (lf 3293509) (lf 1368227)) (node (lf 26941189349391) (lf 66526963769369) (lf 10469720092) (lf 26941189349391)))) (node (node (node (lf 1597575) (lf 91882494582086001678942224) (lf 9150593986187843240136) (lf 1876003)) (node (lf 7674638247921714299016) (lf 136901614182553) (lf 127558852821190) (lf 827482)) (node (lf 10470252682) (lf 7047028807) (lf 66527500640313) (lf 10470252682)) (node (lf 127005875314855) (lf 50033618214931) (lf 3309933) (lf 127005875314855))) (node (node (lf 13355835527) (lf 92484965266054652776169490) (lf 6241869901) (lf 126455514972206)) (node (lf 14161436819) (lf 499771) (lf 136905372803273) (lf 1876082)) (node (lf 2214780943) (lf 112163810721930) (lf 7248511036) (lf 2214780943)) (node (lf 15637815465) (lf 16443449557) (lf 126453501706256) (lf 15637815465))) (node (node (lf 5033385995) (lf 16443220149) (lf 53332488683552) (lf 1597498)) (node (lf 47832446984199) (lf 680003) (lf 62129722695761) (lf 47832446984199)) (node (lf 2214830097) (lf 5033746447) (lf 3162411) (lf 2214830097)) (node (lf 7315267629) (lf 1777753) (lf 15369175064) (lf 7315267629))) (node (node (lf 1140973579) (lf 3825655861) (lf 860261) (lf 1597541)) (node (lf 7969714099905612644488) (lf 1630279) (lf 63779392733266) (lf 7969714099905612644488)) (node (lf 10773348927599370633250) (lf 53331750363153) (lf 3293515) (lf 10773348927599370633250)) (node (lf 26391433494542) (lf 123709622509781) (lf 126454307012636) (lf 26391433494542)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 51133398212635) (lf 933923)) (node (lf 1204243) (lf 33539064487963) (lf 66528037642343) (lf 933978)) (node (lf 3394471143134332141580) (lf 14564270279) (lf 66527433523256) (lf 3394471143134332141580)) (node (lf 8486285992611741450374) (lf 118211795902611) (lf 3219847) (lf 8486285992611741450374))) (node (node (lf 84122371432583) (lf 1482805) (lf 6510321693) (lf 12214288438)) (node (lf 954862087519248530) (lf 499757) (lf 9150634525732254580904) (lf 15435972710)) (node (lf 2147663886) (lf 6241787981) (lf 3260675) (lf 2147663886)) (node (lf 1400875) (lf 1761367) (lf 85772107743256) (lf 1400875))) (node (node (lf 10403045515) (lf 31339772698647) (lf 123709890896033) (lf 827450)) (node (lf 100615582834823) (lf 1728707) (lf 62129655578704) (lf 100615582834823)) (node (lf 123705863938201) (lf 4966629390) (lf 3211569) (lf 123705863938201)) (node (lf 15906218155) (lf 66526963769431) (lf 136349643374616) (lf 15906218155))) (node (node (lf 122891) (lf 3825639449) (lf 1908965) (lf 16107724912)) (node (lf 7969822190145161560200) (lf 6912925767) (lf 2007157) (lf 7969822190145161560200)) (node (lf 1876137) (lf 132506252353737) (lf 3211609) (lf 1876137)) (node (lf 96768768655502) (lf 136904298930391) (lf 11677319203) (lf 96768768655502)))) (node (node (node (lf 1543577607) (lf 1080961229026328744) (lf 50583642390554) (lf 11677417518)) (node (lf 3422773267) (lf 32989308665898) (lf 66527500754985) (lf 126458870415456)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 136904768684216) (lf 6936696433977169445004)) (node (lf 3825606697) (lf 5973385299) (lf 95667175669776) (lf 3825606697))) (node (node (lf 110511187435657) (lf 4094107701) (lf 123709890863261) (lf 12214550582)) (node (lf 3691192343) (lf 4094107681) (lf 1941613) (lf 16643981426)) (node (lf 270365) (lf 14832771277) (lf 3211543) (lf 270365)) (node (lf 11745468587) (lf 48384350666774) (lf 100065759117336) (lf 11745468587))) (node (node (lf 13624369291) (lf 30239925518358) (lf 123709823778976) (lf 933946)) (node (lf 118209782145159) (lf 1679555) (lf 132506990739664) (lf 118209782145159)) (node (lf 319523) (lf 6510223433) (lf 3350935) (lf 319523)) (node (lf 15906349229) (lf 53332287332377) (lf 10469457948) (lf 15906349229))) (node (node (lf 96216999387271) (lf 8120639513) (lf 57731273482311) (lf 16644595832)) (node (lf 6107144219) (lf 127008023060679) (lf 7852679253) (lf 6107144219)) (node (lf 1026919682631073954) (lf 1080987069898653896) (lf 3228003) (lf 1026919682631073954)) (node (lf 3288719401) (lf 136903762043033) (lf 1335354) (lf 3288719401))))) (node (node (node (node (lf 1138823) (lf 3288670225) (lf 123709622395033) (lf 1335386)) (node (lf 114909770817677) (lf 136901614297257) (lf 128108608643271) (lf 14362230870)) (node (lf 6107127819) (lf 1646665) (lf 2039929) (lf 6107127819)) (node (lf 100617059377319) (lf 63227757764691) (lf 3211625) (lf 100617059377319))) (node (node (lf 11208302727) (lf 32439284424723) (lf 6510321755) (lf 123156980039726)) (node (lf 14161207443) (lf 4094124085) (lf 132506789404841) (lf 16107044965)) (node (lf 8117414157133615890572) (lf 6107537483) (lf 7785513052) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 16443416787) (lf 9664413712) (lf 15637749927))) (node (node (lf 2885804043) (lf 12685090997) (lf 53332555800609) (lf 12214747190)) (node (lf 3691175943) (lf 3758489632) (lf 16175177901) (lf 3691175943)) (node (lf 270353) (lf 5436432455) (lf 3326245) (lf 270353)) (node (lf 3020251149) (lf 118761685926038) (lf 10201284632) (lf 3020251149))) (node (node (lf 112711552966797) (lf 101167352037526) (lf 1035953273856082082) (lf 1597530)) (node (lf 119307280507017) (lf 1745101) (lf 1085497268139327664) (lf 119307280507017)) (node (lf 1400995) (lf 62128917192781) (lf 3342661) (lf 1400995)) (node (lf 26941189316623) (lf 66526426767385) (lf 123155772080156) (lf 26941189316623)))) (node (node (node (lf 1204363) (lf 97318524526737) (lf 9150593986187708924056) (lf 15435874339)) (node (lf 7674638256168252850316) (lf 1116994424628740264) (lf 127558852821158) (lf 1876058)) (node (lf 10403070090) (lf 5973352521) (lf 66528238960728) (lf 10403070090)) (node (lf 100617059360903) (lf 63227757748243) (lf 3285391) (lf 100617059360903))) (node (node (lf 11208417415) (lf 92487031301390908245950482) (lf 6241869853) (lf 131953073193006)) (node (lf 86321931657363) (lf 4094124061) (lf 136905372803241) (lf 16643981413)) (node (lf 1812127759) (lf 1679437) (lf 3162371) (lf 1812127759)) (node (lf 12416524425) (lf 16443482325) (lf 131951059927056) (lf 12416524425))) (node (node (lf 5033517067) (lf 16443154581) (lf 53332488618016) (lf 14362001466)) (node (lf 84023517546404981246148614) (lf 811075) (lf 62129722695729) (lf 84023517546404981246148614)) (node (lf 6509830173) (lf 5369315398) (lf 3244331) (lf 6509830173)) (node (lf 7315365933) (lf 53332287348821) (lf 126454038577176) (lf 7315365933))) (node (node (lf 1140973575) (lf 3825655849) (lf 893029) (lf 1876163)) (node (lf 7969822190145161576596) (lf 5839069255) (lf 63779392733234) (lf 7969822190145161576596)) (node (lf 1384611) (lf 132506252353741) (lf 3342667) (lf 1384611)) (node (lf 25841342136334) (lf 136903762043093) (lf 131951865233436) (lf 25841342136334)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 50033349713947) (lf 1335410)) (node (lf 3422724115) (lf 33539064422427) (lf 62129454243913) (lf 16643981402)) (node (lf 121508719730843) (lf 15638012103) (lf 136905574121688) (lf 121508719730843)) (node (lf 8486322021408760414342) (lf 117661972979906) (lf 83572547584016) (lf 8486322021408760414342))) (node (node (lf 92919001325703) (lf 3825639475) (lf 6241755165) (lf 12214362166)) (node (lf 1237015) (lf 499741) (lf 9150666052578913616040) (lf 136354877866086)) (node (lf 1745010702) (lf 7315529805) (lf 3293443) (lf 1745010702)) (node (lf 32438747504683) (lf 47834326425623) (lf 10200834072) (lf 32438747504683))) (node (node (lf 11476787339) (lf 30239992635415) (lf 123709622460577) (lf 1876026)) (node (lf 118207768879239) (lf 1859779) (lf 62129655578672) (lf 118207768879239)) (node (lf 123705863938193) (lf 1712209) (lf 3162419) (lf 123705863938193)) (node (lf 12685025453) (lf 66526426882121) (lf 10469269532) (lf 12685025453))) (node (node (lf 122887) (lf 8120639541) (lf 1941733) (lf 933955)) (node (lf 1269787) (lf 5839052807) (lf 8121131123) (lf 1269787)) (node (lf 1482925) (lf 123709085524113) (lf 3244381) (lf 1482925)) (node (lf 96218677297294) (lf 123709622509721) (lf 11678277678) (lf 96218677297294)))) (node (node (node (lf 1543626759) (lf 1080961228892078224) (lf 50033282596890) (lf 11677491246)) (node (lf 5570256915) (lf 32989308665882) (lf 66528037642313) (lf 131956428636256)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 1121530463204868280) (lf 8117288054694580748428)) (node (lf 7046832169) (lf 6241853525) (lf 100065222246416) (lf 7046832169))) (node (node (lf 110512261177481) (lf 7852204085) (lf 123160135106764) (lf 123157516910646)) (node (lf 5838675991) (lf 3825606689) (lf 7584194637) (lf 5838675991)) (node (lf 6509830173) (lf 15906513101) (lf 3178789) (lf 6509830173)) (node (lf 11745452171) (lf 47834259308566) (lf 10201022488) (lf 11745452171))) (node (node (lf 86321394720907) (lf 828762948696850582) (lf 123709555343520) (lf 16643981370)) (node (lf 819738705199775878) (lf 1745091) (lf 132506990739632) (lf 819738705199775878)) (node (lf 352291) (lf 7583965257) (lf 3178821) (lf 352291)) (node (lf 8707709976289488486540) (lf 66526426865689) (lf 10469531676) (lf 8707709976289488486540))) (node (node (lf 79174434898054) (lf 94300641405253634983526424) (lf 57181517660230) (lf 14362034262)) (node (lf 50031738724379) (lf 118210990497927) (lf 8121131093) (lf 50031738724379)) (node (lf 1368103) (lf 1008921229187940496) (lf 3260771) (lf 1368103)) (node (lf 3288719377) (lf 136904298930389) (lf 1597475) (lf 3288719377))))) (node (node (node (node (lf 1204359) (lf 7583703081) (lf 136904298930329) (lf 15033172003)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 128108608643239) (lf 136353804124246)) (node (lf 6107389979) (lf 5436416071) (lf 66528306077753) (lf 6107389979)) (node (lf 127005338443943) (lf 63228026200147) (lf 3342697) (lf 127005338443943))) (node (node (lf 10134610055) (lf 63225878470707) (lf 53332555816989) (lf 11677769774)) (node (lf 12013756563) (lf 4094124077) (lf 136904835915977) (lf 16108003440)) (node (lf 2214813719) (lf 6107521035) (lf 7785513020) (lf 2214813719)) (node (lf 12416589993) (lf 14295916693) (lf 123154966773776) (lf 12416589993))) (node (node (lf 5033287691) (lf 12416622741) (lf 53332287299617) (lf 136351656640566)) (node (lf 5838659591) (lf 581699) (lf 132507057627309) (lf 5838659591)) (node (lf 794657) (lf 5436432399) (lf 3211559) (lf 794657)) (node (lf 7315234859) (lf 118761685827734) (lf 123155503644696) (lf 7315234859))) (node (node (lf 918828891648401546) (lf 100617260679318) (lf 1876069) (lf 15033983072)) (node (lf 119307280490633) (lf 1876173) (lf 64329148424243) (lf 119307280490633)) (node (lf 1466531) (lf 53331750395921) (lf 3342663) (lf 1466531)) (node (lf 26391433527334) (lf 103972048106303450790821912) (lf 10469810204) (lf 26391433527334)))) (node (node (node (lf 1335435) (lf 132503030849709) (lf 51133398278219) (lf 15436374118)) (node (lf 7674638256168252850312) (lf 1116994424494424216) (lf 127008761233574) (lf 15435874394)) (node (lf 1286173) (lf 7047028745) (lf 66528238960696) (lf 1286173)) (node (lf 127005875364007) (lf 63228026183699) (lf 3252619) (lf 127005875364007))) (node (node (lf 13355901063) (lf 100617462112403) (lf 6510321749) (lf 11677876270)) (node (lf 99516339658901) (lf 4094074909) (lf 132506789159081) (lf 16644874360)) (node (lf 2147696662) (lf 5436448843) (lf 3187075) (lf 2147696662)) (node (lf 15637881001) (lf 14832803989) (lf 9664610320) (lf 15637881001))) (node (node (lf 10403029131) (lf 1499191) (lf 53332220182560) (lf 737338)) (node (lf 100615582834835) (lf 1630403) (lf 62129722499121) (lf 100615582834835)) (node (lf 6509830169) (lf 5369315342) (lf 3309867) (lf 6509830169)) (node (lf 11879686315) (lf 66526426882133) (lf 131951596797976) (lf 11879686315))) (node (node (lf 139279) (lf 3825655833) (lf 958565) (lf 15436636262)) (node (lf 7969822186296669536392) (lf 6912811079) (lf 63779392602162) (lf 7969822186296669536392)) (node (lf 1482915) (lf 123709085556881) (lf 3162451) (lf 1482915)) (node (lf 96768768688294) (lf 119311441764505) (lf 10469916700) (lf 96768768688294)))) (node (node (node (lf 873787397950750854) (lf 132503030833297) (lf 50583642456138) (lf 16643981347)) (node (lf 1812127763) (lf 32439015923739) (lf 62129454243881) (lf 15033213024)) (node (lf 121506572181645) (lf 13490512009) (lf 136905574121656) (lf 121506572181645)) (node (lf 3288670247) (lf 116562394103954) (lf 85771570872336) (lf 3288670247))) (node (node (lf 110511187370119) (lf 4094074931) (lf 105180088500219139439820828) (lf 13087719478)) (node (lf 1677910035) (lf 12685050028) (lf 1941731) (lf 16107061360)) (node (lf 1318945) (lf 7315628109) (lf 3326211) (lf 1318945)) (node (lf 10994466657705893576714) (lf 48384350765126) (lf 10939990040) (lf 10994466657705893576714))) (node (node (lf 13624270987) (lf 30790016974886) (lf 123709823844560) (lf 15435874362)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 62129655382064) (lf 118209782161559)) (node (lf 123705863905425) (lf 6510223437) (lf 3277107) (lf 123705863905425)) (node (lf 15906250925) (lf 66526426882073) (lf 95667980976156) (lf 15906250925))) (node (node (lf 385039) (lf 3825541145) (lf 2007269) (lf 1597554)) (node (lf 1946378251) (lf 56630687883271) (lf 66528306159701) (lf 1946378251)) (node (lf 1876141) (lf 132505178546321) (lf 3318163) (lf 1876141)) (node (lf 1450033) (lf 136903762043081) (lf 12214255651) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 1810525) (lf 13087653934)) (node (lf 5570453523) (lf 32989308600346) (lf 66528037642281) (lf 15033319520)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 7852630109) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 7852499029) (lf 9664151568) (lf 7046897705))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 121510263619740) (lf 12214640694)) (node (lf 3691175955) (lf 4026990640) (lf 7584194605) (lf 3691175955)) (node (lf 2214797329) (lf 14027432077) (lf 3195173) (lf 2214797329)) (node (lf 1417261) (lf 119311441748167) (lf 10201096216) (lf 1417261))) (node (node (lf 112711552835723) (lf 101167352135846) (lf 1013430876934635680) (lf 14362001475)) (node (lf 963870385950048390) (lf 1679561) (lf 1085497268139327664) (lf 963870385950048390)) (node (lf 417827) (lf 7584096337) (lf 3195205) (lf 417827)) (node (lf 1433647) (lf 66526963769417) (lf 13087506460) (lf 1433647))) (node (node (lf 95667109314694) (lf 101717107974297) (lf 57181517660198) (lf 123159664394326)) (node (lf 3959644179) (lf 127008023044231) (lf 8121131061) (lf 3959644179)) (node (lf 56628540203047) (lf 1080978823225868432) (lf 3309923) (lf 56628540203047)) (node (lf 7583703087) (lf 123709622493337) (lf 1597603) (lf 7583703087))))) (node (node (node (node (lf 1335431) (lf 7583703057) (lf 136903761928345) (lf 15033720928)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 128108608413863) (lf 15033172058)) (node (lf 10470252690) (lf 5973286983) (lf 66528305946681) (lf 10470252690)) (node (lf 100616656707719) (lf 63228026216531) (lf 3244397) (lf 100616656707719))) (node (node (lf 11208351879) (lf 63225878437907) (lf 6241869909) (lf 15369355310)) (node (lf 14161240211) (lf 4094124061) (lf 136904835915945) (lf 933989)) (node (lf 2214813711) (lf 12175256454401242972170) (lf 7785381948) (lf 2214813711)) (node (lf 11879653513) (lf 14832836821) (lf 15369109520) (lf 11879653513))) (node (node (lf 2885902347) (lf 16443187381) (lf 53332488683600) (lf 548922)) (node (lf 5838921751) (lf 614467) (lf 1974385) (lf 5838921751)) (node (lf 2214830105) (lf 5436399631) (lf 3309863) (lf 2214830105)) (node (lf 4094042157) (lf 118211594469526) (lf 10201374744) (lf 4094042157))) (node (node (lf 1171471) (lf 1515577) (lf 827491) (lf 1876035)) (node (lf 6789122479188201341064) (lf 1026937276964864194) (lf 63228563054643) (lf 6789122479188201341064)) (node (lf 1859747) (lf 62128917192777) (lf 3195211) (lf 1859747)) (node (lf 26391433527310) (lf 103972048137830297449857048) (lf 15369207836) (lf 26391433527310)))) (node (node (node (lf 1597579) (lf 97318524493969) (lf 51133398278171) (lf 16107044899)) (node (lf 7674638256168252833928) (lf 33539064487979) (lf 1908841) (lf 16107044954)) (node (lf 3394471143134332141588) (lf 14027399367) (lf 66528238829624) (lf 3394471143134332141588)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3187075) (lf 127005875298439))) (node (node (lf 13356032135) (lf 98968060313746) (lf 6510321741) (lf 136351119769646)) (node (lf 117108525703317) (lf 499765) (lf 8855486620552901755048) (lf 131956831289446)) (node (lf 2147696654) (lf 6241755211) (lf 3195139) (lf 2147696654)) (node (lf 8560118009301034123400) (lf 16443416725) (lf 136349106503696) (lf 8560118009301034123400))) (node (node (lf 13624254603) (lf 31339772796951) (lf 123709890961569) (lf 15033172026)) (node (lf 118207768879251) (lf 1663171) (lf 62129454063665) (lf 118207768879251)) (node (lf 88521223381137) (lf 5369282574) (lf 3178801) (lf 88521223381137)) (node (lf 12684992683) (lf 53332287348809) (lf 10201481240) (lf 12684992683))) (node (node (lf 3154255887) (lf 8120639543) (lf 1876195) (lf 16107044931)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 63228495937586) (lf 7969822190145161576584)) (node (lf 1482921) (lf 132505178579089) (lf 3178841) (lf 1482921)) (node (lf 96768768688270) (lf 123709622509769) (lf 136349911810076) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 50583642456090) (lf 16644333688)) (node (lf 3422740499) (lf 270248416591036442) (lf 66527500755017) (lf 15369764960)) (node (lf 121508719730837) (lf 14564335817) (lf 136905573990584) (lf 121508719730837)) (node (lf 3825541159) (lf 1744981) (lf 10939924496) (lf 3825541159))) (node (node (lf 92919001391241) (lf 3557187605) (lf 123709890928797) (lf 117659958689846)) (node (lf 1677910023) (lf 4094107697) (lf 129757540335786) (lf 136355548954736)) (node (lf 2214830105) (lf 14832738507) (lf 3350935) (lf 2214830105)) (node (lf 10994520700901422022666) (lf 48384350765078) (lf 95667712540696) (lf 10994520700901422022666))) (node (node (lf 11476885643) (lf 30790016974870) (lf 123709823844512) (lf 16107044922)) (node (lf 118209782145171) (lf 1646787) (lf 62129386946608) (lf 118209782145171)) (node (lf 123156108083344) (lf 7583965261) (lf 3211577) (lf 123156108083344)) (node (lf 12684992653) (lf 66526963769429) (lf 100066027552796) (lf 12684992653))) (node (node (lf 96216999387275) (lf 8120639529) (lf 1892455) (lf 16643981379)) (node (lf 3959660571) (lf 98531217821732469624815622) (lf 66528306159669) (lf 3959660571)) (node (lf 1876149) (lf 132506252353681) (lf 3162467) (lf 1876149)) (node (lf 3288719405) (lf 119311441666201) (lf 475171) (lf 3288719405)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 53332555817045) (lf 117659421818926)) (node (lf 10403094675) (lf 32438948806682) (lf 108807456308923179341512744) (lf 136354475212896)) (node (lf 8117414157133615939724) (lf 8560262142083443769480) (lf 7852499005) (lf 8117414157133615939724)) (node (lf 12416524455) (lf 14564368595) (lf 13087408144) (lf 12416524455))) (node (node (lf 1138699) (lf 12685058227) (lf 1843297) (lf 15369420854)) (node (lf 5838659603) (lf 4026990624) (lf 13429734148748914294828) (lf 5838659603)) (node (lf 270361) (lf 15906611405) (lf 3227941) (lf 270361)) (node (lf 3288703019) (lf 118761685926086) (lf 13087473688) (lf 3288703019))) (node (node (lf 95118293082253) (lf 101167352135830) (lf 1859683) (lf 14362894422)) (node (lf 1253401) (lf 1745097) (lf 132506990543024) (lf 1253401)) (node (lf 811043) (lf 6510223377) (lf 3227973) (lf 811043)) (node (lf 26941189349415) (lf 53332287234073) (lf 117658213859356) (lf 26941189349415))) (node (node (lf 2951695242168969052168) (lf 136901614297269) (lf 57181517430822) (lf 14362124374)) (node (lf 6107127827) (lf 963880284776317062) (lf 136905641074869) (lf 6107127827)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 3342691) (lf 88858040197222780681601030)) (node (lf 3288702993) (lf 136903762026649) (lf 14362632278) (lf 3288702993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aee10381fd0b31 0x1a7c35ec35d0695 0x57c23e46bf8d6e 0xc5c173447d82b2) (w 0x12441f085ca8d83 0x1a6c1f085cc8d87 0x41409646c58d6e 0x1a4c32d81450d8f)) (q (w 0x1b2e082864e8d93 0x142a366c3f705cd 0x41432a46cf8922 0x5f40f246d18d1a) (w 0x1b560fe82c28da7 0x178236bc2a70bd5 0xf1236cc2bf054e 0x41409746db81a6))) (q (q (w 0x5140a185a48dbb 0x113428484d68b4b 0x163c2a946df8586 0x8ae0b4822b0a76) (w 0x12c22a9c26f04a9 0xaf2370c313090e 0xc5c1e246e38552 0xc3c18046e5861e)) (q (w 0x15cc2c6855e8dcf 0x122a21ac43505aa 0xfe428c4573831a 0x1bae20285188dd3) (w 0x17fe32f85ff0029 0x116a376c28101cd 0x180c00a46ef86e2 0x199400a46038cc6)))) (q (q (q (w 0x17e400a46078c0e 0x14dc2b145f98c92 0x1b32378c54305aa 0x2c08346cd87da) (w 0x63413241078212 0x1bce1fc85168213 0x1bd631d826f0d3d 0x5a42ab85910a79)) (q (w 0x1bde2ad82d48aaf 0x14de0b485370a85 0x150e0b0816504c9 0x1be616682d1078d) (w 0xb0237dc18d03e5 0xa9c32c46fd8566 0xacc2ea46ff8bda 0xb34169848c8e03))) (q (q (w 0x1c16248847e8e07 0x9ee355855704f5 0x155e2f9861d0029 0x150e37c85430029) (w 0xfb42f9c3910785 0x6460b081908e0f 0x1c2632a80f70bd1 0x1c2e23884750a29)) (q (w 0x1c3618b831d09c1 0x14aa387c1ad063d 0x429d87118b1e 0x87412d471382d2) (w 0x14b4295800084b7 0x14b627984ec8a57 0x1c56136826f0ba1 0x118a38bc2ab0a4d))))) (q (q (q (q (w 0xb0a231c16708de 0x1244288471984de 0x1c76247831e8e37 0x136238fc2250535) (w 0x163c2b647218972 0x18ac0fd85aa8adb 0x1c960ee81fd0e47 0x97a391c6bb0e45)) (q (w 0xe9c1734727843a 0x1cae0b9821a8e53 0x136426f81a90961 0xfa41f782e68353) (w 0x1cb620082e68963 0x144c28c82470a01 0x145c0d684ae8e5f 0x67c0c847318a26))) (q (q (w 0x52399c26504be 0x156a2dac5bf0b6a 0x156e16a80010e22 0x87e10f82230e25) (w 0x1c461e183a108ad 0xb9a0b5c16b0029 0x11d4397473586e2 0xce422b47378a26)) (q (w 0x1bc40b4473988b6 0x116418b84568de3 0x5c401d82e68e77 0x1b6e36686da8077) (w 0x97a39ec0bb0259 0xaa414d473f845a 0x1d0e279850e8e83 0x156a3a2c4230829)))) (q (q (q (w 0xf0a3a3c323064a 0x54c1be474987e2 0xb8c16f845508ae 0x1d3625084e08e97) (w 0xe061c483810ab5 0x100e20183fd05cd 0x14440fa848f09c1 0x1cb23a7c2790586)) (q (w 0xdac39a472d87f6 0x1d46036812e8e6b 0x4ba3a9c0f70259 0xd74225475580ea) (w 0x1d6603681308eaf 0x11323adc35d09a1 0x10c4224475d86b2 0x61c14082628863))) (q (q (w 0x1d7e2118448830f 0xefa2b1c56305a9 0xb41e147618602 0xaac14d4763877e) (w 0x1d863b187608ecb 0xb6017802d04c5 0x11523b3c2830a31 0xac0c8476987e2)) (q (w 0xed23b5c25d04be 0x5542db476d85e2 0x1dc6248847a8edf 0x129c245819f0a31) (w 0x1dd60c4848a8ee7 0xbfa2afc55f05a9 0xbfe244848b005e 0x12842894777891e)))))) (q (q (q (q (q (w 0x1dee1f887608ef3 0x1df621181450895 0x116a3bfc031010d 0x68c2574781826a) (w 0x16623c2c5190f07 0xd4c1b0845d02a6 0xf1c06a840a8f0f 0x158416a440b877e)) (q (w 0x9e40a382be8ac3 0x1e26036834e828f 0x1e2e31486cf0c55 0x105a3c6c4230895) (w 0xe9c22d478f81f6 0xbc435e479188b2 0x1e4e25084d88d7b 0x8ba231c2d308c5))) (q (q (w 0x11d4280422f82ca 0xe5616883948a03 0xe4a194c2cf0651 0x5840c9439385a2) (w 0x1b8623886e08327 0x12ba180c2cd0601 0x11c425944af88e2 0x6d60ad81b48967)) (q (w 0xbda24fc469093d 0xb1c19342f7858a 0x6de0ad81b6864f 0x5fa114c15d0451) (w 0x11ac25f417f82b2 0xe3e164838e897f 0x11820c0c1590301 0x33c383446182be)))) (q (q (q (w 0x61e06881868e0f 0x8aa373c2cd0dcd 0x185413d422b82ba 0x1d2e21b874a84f7) (w 0xe023a3c2c70e8d 0x14cc00043818592 0x14d629a80008a67 0x2297c52f0001)) (q (w 0x14ec0b440018a62 0x14ee29e81688a63 0x5a229ec53f02d1 0x157416a41698a82) (w 0x14fe2c7857685ab 0x159a2a0c58f0a91 0x164429745498b22 0x14ee2c8853a8a5f))) (q (q (w 0x15e216ac59105a9 0x163429e455d8b1a 0x157e2c6855e8a7b 0x22b3c58b0af5) (w 0x15d42b440018b16 0x14ce2ba85328ad3 0x14d22b0c5750ac1 0x58400a45358ab2)) (q (w 0x5b60b6801482c3 0x520b3c1670029 0x59400a416382c6 0x1566306801482cb) (w 0x522bac6130029 0x165c00a45778c2e 0x1e0038178802b 0x5e2006c00d02f1))))) (q (q (q (q (w 0x17f40bc40118022 0x119c165846082f3 0x15e60d186e088c3 0x5e20b3c2d302cd) (w 0x19b42ac41798cd6 0x15d633a85748ab3 0x522bbc6790aed 0xf342b040158b3e)) (q (w 0x4ac1a8457b87a6 0x1d922c5c41b0776 0xadc286458d81f6 0x6422c7c4d30a4a) (w 0x1c0b240238046 0x41439e4591801a 0x165e09a81510b6e 0x17f615487230581))) (q (q (w 0x1752306c2a7057d 0x107421c841701f6 0x185e18586f08c27 0xb0a335c36b0f15) (w 0x126437846e184f2 0x10ac38b4497892e 0x1405187328933 0x1c8e15885368e2f)) (q (w 0x1cce35d87010581 0x1d9617982eb0ab5 0x98a3bbc45f0eed 0x54c22c418f831e) (w 0x8aa3c5c43906da 0x1c2ab47958332 0x13522abc00d0022 0x9e415f479786c2)))) (q (q (q (w 0x1e6e0fa82c08f33 0x1d1a2cbc5970ba9 0x12e426f438d871a 0x163427284168f3b) (w 0x163607d82ab0a4e 0x1754316879f8c32 0x139627285268f43 0x188421b841d0f41)) (q (w 0x1e8630e862705ce 0x13cc21582b30a4d 0x1e9605983c48f47 0xeda3d3c2790e85) (w 0x16dc1e487a98176 0xbcc17587468f57 0xf561ea87a88f5b 0x1dde27487770a15))) (q (q (w 0x16223d4c0bf0e8d 0x16260e584bf0ac2 0x160e29d8583093d 0x17523d7c37d08a9) (w 0xf542db47b18f46 0x1ece3a587b087ab 0x1ecc1bb87510b31 0x115c09a8619020a)) (q (w 0xb9c3d0862f08aa 0x1884316861d0c4e 0x12f425d86f08f67 0x18bc3d3862c8f6b) (w 0x1ecc1fe85b70792 0x1ece30e862705ce 0x1e7a3dbc37f0785 0x18b43a585d50856))))))) (q (q (q (q (q (q (w 0x187431382e707f6 0x165c30f479f8f66 0xe8c293877b0856 0x146428b84a109e2) (w 0x4d415482bf04ce 0x189c17383fb08ae 0x1e7c3d987a10c3a 0x13c428b45978c32)) (q (w 0x18823cfc52704ce 0x1e8639c85978b2e 0x16da38bc0a90e2d 0x4d40a886bb0dc2) (w 0xf560a883d48d77 0x175435dc1530d75 0x10e43d846e18f46 0x1b84315836b08aa))) (q (q (w 0x18bc31085970f42 0x126430c46e18c5a 0xf1a3d0c62d09e6 0xe1c3bb47b18052) (w 0xf24335861d0c3e 0x1752335c62d0b2e 0x19ac22c84390f42 0x19ae31684f30b2e)) (q (w 0x1dde1f987a70b6d 0xf24316862f0cd6 0x155a335c6e10c42 0xd0c22345578c4e) (w 0xbda1a1c3b5082a 0x5ec24542f7803a 0x1e9e1ae84468f43 0x143c285819d093d)))) (q (q (q (w 0xd0e1c383428f73 0x106a10ac2150aad 0x53415f47bb820a 0x135c0cc850c8f7b) (w 0x124423047bf893a 0x8d411c84eb0a1a 0x15842be87bf02d2 0x148c29384bd0976)) (q (w 0x13cc3d383dd07ae 0x17c4317842306ba 0xe523d3c6250c36 0x28e1e283bf0146) (w 0x148c29381cb097d 0xd542af858709e6 0x186c31281450896 0x157e31783d707ba))) (q (q (w 0x157a3dfc587097d 0x123c390455f8f4e 0xd4c279850b0a46 0x18ac317855f088e) (w 0x117c275455f8f4e 0x157e211855e8e43 0x1e9e189830f09b1 0xd2a2afc55f0c59)) (q (w 0xf1217bc34d05ee 0xcbc1a547c181aa 0x6c29a47c38662 0x1f161a7834b008a) (w 0xe3a390c21d0e41 0x27627584e9013a 0xc9a1c7c0d3078d 0x1161a7834b008a))))) (q (q (q (q (w 0x18823e3c2a90a49 0xc4c245455f8abe 0x1cd422c47c9891a 0x105c14885268f97) (w 0x19ac39d841d09da 0xe1c24c85d507aa 0x18bc31684f30c42 0x186430f855f0c46)) (q (w 0x81413b86e28523 0x126615482c087ab 0x1d1a39dc4b909c5 0xeec20a80ff018a) (w 0x1c040a347cd882e 0x52439941478baa 0x1dba0a4c5990baa 0xaf20a3c149028e))) (q (q (w 0x13ec3da8277040a 0x526294852709fa 0x13420a3c6bb028d 0xd5e1ab84fb8976) (w 0x13f63e583e908ad 0x165a35dc3c90eed 0x1cce22a837106d6 0x1ccc315814708ad)) (q (w 0x157c31182910d76 0x28a3b7c62f0c5a 0x1bba3bbc2df061e 0x28a335c66b07de) (w 0x1cea3e7c2df05f2 0x143429181f5091e 0x5442db82790586 0x1b8416e82df087a)))) (q (q (q (w 0x19ac09a844f08a2 0x13cc2af86230522 0x113e20e862f0c5a 0x10e43d9877708b5) (w 0x1aec0a385270e02 0x1dbc20e844f0c56 0xa44317862d09e6 0x13b20a3c55f0c46)) (q (w 0x1184274429186fe 0x14f42a581b4889f 0x98c11e822e88a3 0x8541bd454b84ca) (w 0x85626d84d9034a 0x157e1c580bf0775 0x19ae1fa83eb05cd 0x1aee20383ff05cd))) (q (q (w 0x1de4370c3ab0e5d 0xce436047018942 0x12a439746c1874e 0x130426c473b85be) (w 0x1dde15482be8edf 0x121e1e2848704c5 0x5fe0bf85330a8d 0x151e16f83190e5d)) (q (w 0x1c403985350ad5 0xbc42af834f008a 0xd743e283ba8f67 0x1de43a3862b05e6) (w 0x13a427784f10132 0xe1c2f8847708c2 0xc8c2b0857d0ac6 0x1d1420b861b0c4a)))))) (q (q (q (q (q (w 0xe1c1a183cf0796 0x1884211862d028e 0x1dcc2ab47d18c46 0xb8c10a84b50986) (w 0x1de4397851909fe 0x1df210ac6270942 0x1f3c10a862b06ba 0x18840a387d10c3e)) (q (w 0xf2c3e642158c46 0xe1c1a182f1079e 0x18b431085f10c4a 0x18ac39d87608aaf) (w 0x1df420b835d06fe 0x18a42ab861f020a 0x18742118619042a 0x188c31081470c4e))) (q (q (w 0x18643098732842b 0x854313873b0b2e 0x18843168387028e 0xb7c17185968aaf) (w 0xeec04b87c48c27 0x15f42bf856105d6 0x94c192817e85d7 0xd2c04b8195003e)) (q (w 0x118417883bb08fe 0x147427484ed05d6 0x17543c384d709a2 0x189420e84270856) (w 0xd5c1c385f10c36 0x105c0828618812f 0x1cbc315848f012e 0x184c0a386270aae)))) (q (q (q (w 0x18843168387042a 0xc040028394812f 0x184c30e84a10ef6 0x1e242cc417f8626) (w 0x107422a835306da 0x17543c585fc84a7 0x4d431686190b1a 0x165c129817f0e72)) (q (w 0xba4313872f0626 0x25c30f86130146 0x25e3108215028e 0x5fe257816f0a01) (w 0x1d7a10ac3850719 0x187c1fc85b7029a 0xf2431681470686 0x188c3108423012e))) (q (q (w 0xbae1c3876c84a7 0x1eaa1a1c7350edd 0xfc430f8387080a 0x18b404b814704a6) (w 0x3440c740978c42 0x63e26082e6828f 0x94e104853b0aa1 0x149a1abc3a305cd)) (q (w 0x81429b438d89e6 0x31c098451d8402 0x8ae119822a8a77 0x8a2204c31d0811) (w 0xe7c1ca45518aaa 0x144426782c28aaf 0xe1c1db458d889a 0xed61c383b48b2f))))) (q (q (q (q (w 0x13622ccc21d04b9 0x14022dbc2e7067e 0x92428a45d58752 0x14c42a081b68493) (w 0x15061f983c4836f 0x7ba2f8c2790c89 0x12743da45fd8362 0xf8422446138936)) (q (w 0x3f408085348c33 0x9cc15782be8c37 0xafc11d85268c3b 0x7e4298423b855e) (w 0x40c299462183ee 0x10dc173462381fe 0x9c415f46258872 0x7e40b446278546))) (q (q (w 0xd0c396462983ee 0x27c091462b87f6 0x68c0c9409f823e 0x68e37085128327) (w 0x5fe397817f0e61 0x592370c5570789 0xc44180472f8142 0x1c4a399c3c70786)) (q (w 0x634131476f8382 0x67c117825e8ee7 0x67e2a5819102de 0x1c4a12ac22504a9) (w 0xf12165c2cb08ce 0x1352389c31d0626 0x1284245477b86a6 0x63e386818e8efb)))) (q (q (q (w 0x135a3c3c2f1069d 0x1d4098478986c2 0x1f360be81e88f57 0x17aa3e8c35d0899) (w 0xa623e9c65701ee 0x1c2ba47d58552 0x17e23ebc6a9001a 0x1f66329800d000e)) (q (w 0x1c0b1816103d9 0x1f623edc179001a 0x443ed47d98022 0xd601a80e88fb7) (w 0x170a1bdc2e306f5 0xb9a3eec69307c2 0x7c23efc36d06e6 0x12da3f0c0250056))) (q (q (w 0xc743c147e388c6 0x1e1218ec5150a2e 0xc7428083a905be 0x8e419886168f07) (w 0x148c26881c70332 0xdea30bc4d30a4a 0xe4074437b85be 0x1f9625084da8f0b)) (q (w 0xc023f3c37505cd 0x1fa61ca80a3000a 0x8ba253c4a70915 0x11fa3f5c2410152) (w 0xb8c1be47ed85e2 0x90412e47ef85be 0x150e2a185fe8fe3 0x17fe1df83130ec1)))))))) (q (q (q (q (q (q (q (w 0x8ba3f9c05303d9 0x286131825d0142 0xf23fac3010789 0x1fcc0f847f78636) (w 0xb7420186ee8fe7 0x14541d4818e8ddf 0xc5401e418f8a32 0xea61ae8640807b)) (q (w 0x116a3fcc0750265 0x2b407847fb8962 0x164600885908ffb 0xb2a39dc2e10e75) (w 0x2436d42cb82be 0xc76385831c8db7 0x1ed23ffc14b0861 0x11a430947b588d6))) (q (q (w 0x125e23484968c27 0x1e622c8c1790b21 0xa9c1604799829a 0x1f6632987d89003) (w 0x152a3d8c0250f61 0x9403d48038316 0x8fe11f825e900b 0x64611780050321)) (q (w 0x201e238847309b5 0x122e24587c90965 0xb7c17183a10f5d 0x1ebe25085148967) (w 0x1f2635884910d71 0x20160f887f31009 0x97a0dcc1b903d9 0xe1c274480981aa)))) (q (q (q (w 0x20361b584e29017 0x203e35684f30d51 0x442bb84f30fad 0x203e4078007001a) (w 0x1c006801102cd 0x440b0416788de 0x14061d185009023 0x1912409c4f30d69)) (q (w 0xeac0bf481589e6 0x205e248850c82ff 0x1ca240cc51d0ac5 0xf0c1e386f90622) (w 0xc6418b85188623 0x1ca606b825e8633 0x120240dc18d04b9 0x175428c448185e2))) (q (q (w 0xf4c28545158a2a 0x95a40ec7b50c26 0x1c0b1481f844a 0x8b412e41638022) (w 0x208e07b85e09043 0x208a412c12f0dba 0x2e42e04823820a 0x18642dd4827818e)) (q (w 0x13403246198c9e 0x1762032c123023a 0x2ec325482981f2 0x2ec31b482b8b76) (w 0x52413c8270b72 0x1c2ac482d801a 0x1566350800d0022 0xd42350c0110fad))))) (q (q (q (q (w 0x7f416047d780ea 0x9b409f82be905f 0x88e11182589063 0x47408c80610875) (w 0x11d423885129067 0x21c0d38218906b 0x4fc2e541a78116 0x20de21685608433)) (q (w 0x1c8a41cc4430a4d 0xd8c27d4723855e 0x10bc216856286c7 0x20ee391852489f7) (w 0x20da41ec3dd0eb9 0xc3c17f4837885e 0x141429242ff8912 0x6ec0f7450589a6))) (q (q (w 0x2106080852a907f 0x129a421c4050a2d 0x14f43df4185830a 0x14f60a282be894f) (w 0x116c22b84370fbd 0x21163c584030f7f 0x4e433e85a10bbe 0x1a0409a81450286)) (q (w 0x168609f85c10cbe 0x19ec2e0c1050535 0xaa431b8683044a 0x81c3c445df8c96) (w 0xa7403385fc8c6f 0x1f7c22d45fd825e 0x19f6061852a8cbf 0x64a06ec0ab01b9)))) (q (q (q (w 0x10943c74193804e 0x1e262bf84608d03 0x1172148c4f10521 0xfec22b478f8fbe) (w 0xff43ef43fb8f96 0x112a423c45708b2 0x30c0984849884a 0x21360fe84989097)) (q (w 0x137c386833f05cd 0x210607e88408e1b 0x2f433e484f8a62 0x19f62118526817b) (w 0x1cb2428c72d08b5 0x214e22c845b0872 0x5a423084f709d5 0x6cc0f248558afa))) (q (q (w 0x1c361d3870c8367 0x1f9a2fec1050bf9 0x26411547e786de 0x1e6a04cc29d0532) (w 0xd641a5422b8552 0x15ac2b1832705da 0x15ae13382be85db 0x1f8439748578552)) (q (w 0x6343b9825d0fe6 0x1f8621187568e5f 0x90618e82410f05 0x3b20d6c1ad0ee9) (w 0x5ec13040ed8072 0x1294203851884c3 0x17f433d431d850a 0x17f60828754894b)))))) (q (q (q (q (q (w 0xa723bac64b0cf6 0x7d425248598552 0x129632582a90932 0x129625287750c3d) (w 0xaa430fc1050539 0xca602a83288eeb 0x115a42dc1830141 0x554423485d8e5a)) (q (w 0x12962d084a4908f 0x217e21b873510a5 0x25a0c7c18f09b5 0x19c0bd81e303e2) (w 0x80c16141e383ea 0x218e134853090c3 0x7660ec81d30fc9 0x17c638a85f10b71))) (q (q (w 0x58a38ac0bb0f55 0x1a820b1c179001a 0x58412e46a18d52 0x97610e829a82c3) (w 0x282432c0f7025d 0x11a428541898312 0xa4c0f3486788da 0x99c10e88088527)) (q (w 0x21ae250851890d3 0x19ee33d80c70c71 0x148c29383330b11 0xb4c16684888667) (w 0x112c19684188913 0x44416432d8842 0x4143184589800e 0x21b6030811a905b)))) (q (q (q (w 0x582437c0ad01cd 0x14e4065416182ca 0x56c0ac81ea8197 0x21c605680ea8a73) (w 0x85620c8215082d 0xffe1ff80af01d5 0x1d720a5c14b1001 0x1984378475d879e)) (q (w 0x8a400c6890c02 0x75c08d40238342 0x13cc27441a1856a 0x21ce1c1855a83af) (w 0xe1c2cb8125082d 0x7360e6816290eb 0x195432b88170cb5 0x50409d85b090ef))) (q (q (w 0x21e61f0865a8283 0x16ea2c4c5a70b11 0xd7435a487990f2 0x21f61af85ac90f7) (w 0x67a43fc7430d69 0xbe38b854b005e 0x1ada0c4c16f0311 0x1c408471790fe)) (q (w 0x1932006c00d02f2 0x20940bcc5d901f2 0x33439f4811825e 0x1dac0c880a08e7f) (w 0x1d4c36385e08323 0x21fe27986ce8ed7 0x1bba1a1c2e50685 0xb842a346ef85ae))))) (q (q (q (q (w 0x8fe121823e8a8f 0x129a259c39f0965 0x53c42244a788d6 0x87e0ae821e908b) (w 0x9023c1c70b0f05 0x201c0c742418e16 0xd0e16c8342831f 0x151a377c2e10ddd)) (q (w 0x201c3864547862e 0x19cc1da865c8e1b 0xa437042c5858a 0x7440b1465d8f62) (w 0x74605d875282c7 0x1b86326842b0bb1 0xff622b83fd0f95 0xee42cb82f10d19))) (q (q (w 0x1f2e1b087868f63 0x193a245c18d0915 0x1542325c64b07a2 0x1d0c3e440018002) (w 0x1c0c39745518a22 0x10741c64703831a 0x15462a887168f93 0x178a0e8c13703a1)) (q (w 0xb6c2054137826e 0xba43d242db859a 0x125424986f08817 0x1256370838c8927) (w 0x185a378c16f10b5 0x3dc14d46178f6a 0x12c438847178556 0x1c461b686f90fbe)))) (q (q (q (w 0xd023d2c3c90f6d 0x192c32d405d80ba 0x1ede05987588c97 0xb6e16b82d105b5) (w 0x195c32a887f0cb1 0x20fe03b883e90b7 0x195c2e682a90f31 0x14723ccc1450fa2)) (q (w 0x158c22184990c3a 0x16f415483630292 0x1b1436185c70b66 0xf841eb83dd10f2) (w 0x1f420a4c43f0f32 0x3542a14363828a 0x7240a282c087c3 0x10b42858525092e))) (q (q (w 0x15441c68273085e 0x204c357866f0c1e 0x216c1b182a90d6a 0xafc154865886c7) (w 0x150e28384f30887 0x196443b886909d9 0x149c21788008aa3 0xf5415482010cfa)) (q (w 0x18742a185510932 0xf0c1bf83dd07ae 0xf4425280d50792 0x994054854a87ab) (w 0xaa4279883884cb 0x1c1432a86b107aa 0x9940bd83c505d2 0x129406a83c90786))))))) (q (q (q (q (q (q (w 0x5261b1814907a2 0x204c154867d0d1d 0x173a0a4c1490cae 0x7f436f436384f2) (w 0x2ac0a780e687ab 0xf441e184a48a87 0x1b1c3ee45518792 0x1b0e05980d510f2)) (q (w 0x4621f0c3e10b69 0x37c14645b5829e 0xf840b0816b02da 0x5861d882db01bf) (w 0x2fc29a875d0ac5 0x2134317416b8036 0x5b60a4865b0d6e 0xd9c1cc82331031))) (q (q (w 0xafc224832d0536 0x52c07d88490d02 0x124a0a5c2a7084a 0x1d5c26b8421083e) (w 0xb0415282a306ba 0x1acc35586770c2a 0x524349865b0d6e 0x1d743d486bc851b)) (q (w 0x22216dc757083e 0xf1418086e5062a 0x1f441e482db094a 0x1b2436e80b30036) (w 0x81c2d7807700b6 0x52c2f7828d03ea 0x1aac33b86150d26 0x1adc359865b02da)))) (q (q (q (w 0x6c1dd40898292 0x1d5c1e5840d0e8e 0x1d7417887870d7a 0x1854349835d0fa2) (w 0x2242bb80910d56 0x52435b86b30d0a 0x11243d284168297 0xc0c039874682db)) (q (w 0xba4180834f0d7e 0xf241cd86930146 0xd743e887570722 0x2440a580d70e66) (w 0x185421f80890aee 0x2260a486b70d56 0x52609680b302d9 0x1fd2044c1450111))) (q (q (w 0x52e1ca82df073e 0x5760ae815f09dd 0x2fc17785630a6a 0xe1c2cb83b5018a) (w 0xbd4182838082db 0x165c1dc83b70c22 0x1cca146c5970d62 0xb6e361814b8296)) (q (w 0x18440b5c16b0db9 0x108420f816d0cb2 0x19520b6c03f0892 0xa340b6860b02d6) (w 0x107c21082c510ce 0xf4401f8449089a 0x1d3c2dd403f894a 0xd4c05980d50d8e))))) (q (q (q (q (w 0xfc005814b089a 0x5b613b886082d7 0xfc00582db02d5 0xf443af403f8112) (w 0x1542146c4a502d7 0x129436183c5005e 0xbe3af83c902d6 0x1f6410684c309b9)) (q (w 0x215c43c86e704fa 0x99439481830af2 0xf242a883c50152 0xa340b080d70ebe) (w 0x224017803f087e 0x14940e48496805f 0xaa424c861d0a16 0x1124198842d09e6))) (q (q (w 0x9dc400403f889a 0x7241eb83dd085e 0x18741c682bf0a4a 0x13cc1548499007e) (w 0x193434686010cc2 0xc7a017c02f0d22 0x19201dc4ad0076 0xe9c3b0403f82ae)) (q (w 0xbe0a2802e80cb 0x19720abc38b10e5 0xb341df4161800a 0x11cc26c416b85a2) (w 0xc4c180418388e2 0x6b60d68188851b 0xf020bfc17f0e61 0x81c3cb42c585f6)))) (q (q (q (w 0xbbe18783be85b7 0xbd601480250789 0xc0e0a181390b29 0x1b1c098806d0b45) (w 0x167405c87588627 0x4d40a881530b76 0xc7e11584de862b 0x1a1a196c0750f99)) (q (w 0x4fc2e24331828a 0x4e42f04367828a 0xe2e09f85b08703 0x10ea1ccc0b90d8d) (w 0x1d121cfc2dd05be 0xcfc0d443c186fe 0x12ac3b343e18672 0x10961428808881b))) (q (q (w 0xe2a17ac2f50efd 0xd74347438b8272 0x12b617d86da8927 0x13660a281390bc5) (w 0x137605580cf01d1 0x170a2bcc1fd0579 0xdfc20a462f84f2 0x514327465d8786)) (q (w 0x1a061f9845a8cef 0x1d42032c3a100c9 0x5f432046858286 0x1b42ce417d8d5e) (w 0x1afe09c85e68d7b 0x1a7a2aec55d0b0d 0x1943f44587828a 0x15ac3b940658ec2)))))) (q (q (q (q (q (w 0x1bc0f780968d87 0x64c0f746c580ce 0x1b1c414419383da 0x940b046c9825a) (w 0x102e205834e82c3 0x1de443582470a01 0x1b6e02d811a8a03 0xf661ec83df0ac5)) (q (w 0x99c0fa872f012d 0xf7e160882f057e 0x1ca236fc70d08b5 0x35c2f9422d845a) (w 0x145c25483568be7 0x1d41a743578a32 0x176262805c8dcf 0x1cbe1aa84210895))) (q (q (w 0x16b2389c713095d 0x1fc43d74731840e 0xcbc1a6427f84fe 0x7c0cb876e8e8b) (w 0x7a40f38095008e 0x25611c8131025e 0x65e3c981d50e99 0xb020eac4c30fc9)) (q (w 0x16b204ac2c3012a 0x21142f6475d8286 0x1a7433a86a90272 0x23a3aec75d028a) (w 0x1843b3c11b01ca 0x1dfe0d8829c8edf 0x1d763ae813f0b9d 0x11723cbc75f0d21)))) (q (q (q (w 0x71c29b47998806 0x12360c6848c8f4b 0x106a3d4c387082d 0x18ac3bc47d9870e) (w 0x7cc04b47f18942 0x200625084888feb 0x204e0e581c50539 0xe4a40cc13f0e29)) (q (w 0x10429543938fd2 0x3bc01580dc8fd3 0xdc37481af01e2 0x12ac20682170512) (w 0x3761c383ba8057 0x3c63b586c90c99 0xeea144c13f0e79 0xd2620d81330692))) (q (q (w 0xff2206c773012d 0x1bb21fec6ef0c4a 0x14a2019c03301a2 0x2cc09846c98392) (w 0x128e25184e08ddb 0x1bbe030836f011d 0x2523b5c0ab0235 0xeb4058482980ea)) (q (w 0x92612182488163 0x160a1d6c2a1057d 0x5441fe419b8336 0x160e13782be87fb) (w 0x2523dec7230f79 0xf3c2b1406f80de 0xbc41dc48398796 0x216e15485289093))))) (q (q (q (q (w 0x192430c4f30a45 0x1832433c76907e2 0x4e42f5460d8272 0x7cc03b821a90d3) (w 0x4e437e421b8fe6 0xed433d83b88dfb 0x21de137865a90e7 0x1b6632683810db1)) (q (w 0x14ea43cc1390bdd 0x195a29dc6430eba 0x792440c68f020a 0x213c09741e583fa) (w 0x30c134826b054a 0x220e09882c30582 0x173c35c86bb10d5 0x1aa4133826d04de))) (q (q (w 0xa8c29848858cea 0x221e09580bd0536 0x4b412b884110c5 0x1cc10fc21f110e) (w 0x220c152826b00e2 0x1e12431c2c10586 0x6343214785829e 0x221e3a583789107)) (q (w 0x1c323bdc2070ef5 0x54c42e470d8d82 0x37242ec6250f16 0xe8c1ca40dd85e2) (w 0x1a5a1d1c5570a2e 0x2142d24557828a 0x2ec2e24889826a 0x223603388649117)))) (q (q (q (w 0x976059825d04bd 0x166a32fc8350cbd 0xa14375488f80da 0x224640086708dd7) (w 0x4b2449c0f30235 0x12ac270425d84ba 0x58e23981628957 0x1cfa1a1c2e30685)) (q (w 0xb74256473f84fa 0x1fc640087f0895b 0x6a2386c8070e19 0x5ac3b041a98306) (w 0x68e41a81a28ec3 0xf822ffc16b0bfd 0x122417f43e185ba 0x11460ad845085ff))) (q (q (w 0x66a1abc2d106ad 0xb7c01d419b88d2 0x1960b580648077 0x1dba015c14f0055) (w 0xec44394489829e 0x55e16481568edf 0x5fa439c2df110d 0x140c017417f906a)) (q (w 0xb8617084ac805f 0xea172c2e507c1 0xb8c439403b86ea 0xf8605d85c286eb) (w 0x4de0a081370b89 0x18e20a0c26d057d 0x48a05cc5c30172 0x1360858107009a))))))))) (q (q (q (q (q (q (q (q (w 0x196a083c1a10239 0x42a0d0c5bb04f2 0x2c03d44ad80a2 0x47c26c407b800a) (w 0x21dc3184835826a 0x21de137877690e7 0x1762443c6cd09b9 0x47244ac2a90566)) (q (w 0x9d4161404d809a 0x6a41f78454912f 0x13bc10e810887df 0x16da231c45f08c6) (w 0x195a1d3c3a70d82 0x84425545b786ba 0x86e0dd821a8957 0x1124226835909f5))) (q (q (w 0x13ec36482089133 0x14c2104c35906ba 0x664294823b0392 0x1142364c2c1057e) (w 0xa64023889b837e 0xcd421a489d8536 0x214c1b9885c913f 0x1f7c1bb83749143)) (q (w 0x1e2e3c587fb0962 0x1fee25083a70e01 0x121e06a8285090d 0x145a421c2851085) (w 0x28c341456b8ad6 0x3bc12280e89147 0x5e64118178848b 0x168a452c1430b35)))) (q (q (q (w 0x20b431c48a78286 0x16ac0a18094905b 0x183c351866f0e4a 0x51e14281468cdf) (w 0x70c04982370f29 0x44408782bf0582 0x3ec153829c8127 0x44613c85b0821f)) (q (w 0x9ac31081b30a61 0x30411141b384d2 0x1f9419d874c8183 0x88e1e8844c8387) (w 0x49c1a78307088d 0x16aa093c3590896 0x169c1fe42378286 0x4fc0a185930b3e))) (q (q (w 0x1be0fd806e8b4f 0x19fa38dc2790e35 0x119c34486a71016 0x4fc2e8467f88da) (w 0x193c426869a8f2b 0x200e00288029017 0x47a13ec27d10dd 0x18e03181db067e)) (q (w 0x4d422d86bf0e21 0x13641c583f30606 0x1afe1c580d503b7 0x126422584cd10b5) (w 0x5be0b7872a899b 0xafc22485070cf9 0x1c4644a82be8a0f 0x9cc13b85090c2d))))) (q (q (q (q (w 0x185e06888028a13 0x111e22384c910c1 0x174c2f284c91075 0x8e43d244c9833a) (w 0x215226ac52509aa 0x12f4309872b8466 0x13ec41b84c909aa 0x1b3c285819d0936)) (q (w 0x13cc2ed85d30bca 0xf7428444c9885a 0x176c2e985e50992 0x17ba264c42d09e6) (w 0x118404e44d58e86 0x1bdc2be856d102e 0x13541e883dd106e 0x108c216842f0992))) (q (q (w 0x17bc27985db0bca 0x8d442a409d8bc6 0x143440b849d0c26 0x158428484bd09e6) (w 0x17941c688610976 0xf7427985db0ba6 0x2742f185ef07ae 0x8d4223850a846b)) (q (w 0x17bc27985e3013a 0x17bc44a838c813b 0xb0429082da846b 0x4d40aa8595040e) (w 0x11643bd859485b7 0x14842ee85e7108e 0x184a216c2db083a 0x142c13985e1084e)))) (q (q (q (w 0x149422b83c90e86 0x10742ed85d3085a 0x13cc04e823505b6 0x4d438842db8bde) (w 0x4443a183c908ae 0x107404e85ef05b6 0x59c3be409d846a 0xfc422d400d801a)) (q (w 0x8d617787608223 0x1d1c2be84f9089d 0x210216dc3250a66 0x1ae098812d00d6) (w 0x1cc2177c1530f15 0x189c427442d82a6 0x127605d8848888f 0x196204cc2b70131))) (q (q (w 0xd642b144c9854a 0xf64224844d083e 0x132416044d58e5e 0x1ef2264c62d03ee) (w 0x1354308853704e2 0x1a4426486730d4e 0x225a264c5cf029a 0x53431684c903f2)) (q (w 0x1b7c22c414d8b9e 0x9c415682be8993 0x17b407a852b0c42 0x2d405b868305de) (w 0x1eac40c8095025e 0x16b433a86a900ea 0x184433986a700de 0x173c0a6869d027e)))))) (q (q (q (q (q (w 0xcfc21e40f58c5a 0x554423879109be 0x1ad42d6837707fa 0x1aa40fa81fd03f6) (w 0x20a407a862d0cea 0x18b435386730c22 0x7f4414414d8eba 0x18b435386730c22)) (q (w 0x2bc20442ad8eba 0x1a840198281035e 0x9c047827d00be 0x3d40a7814d0062) (w 0xce0a78766804f 0x3942ba80270119 0x9e07a814f0156 0xe42b0839705cd))) (q (q (w 0x99c13980e70c52 0x9c08e82a10a7a 0x1ae429d803300b6 0x122436686bb0d06) (w 0x1eac05986750d52 0x1844339809503ea 0x1d409780f30d4e 0xd4c07a814f0c5a)) (q (w 0x1074226835906aa 0x5343ae869d0892 0x47413383ac804f 0xec350403381d6) (w 0x23c173802900be 0x1aa401886ef011a 0xd0201dc14f0cea 0xdc17386a1098a)))) (q (q (q (w 0x22c04780550072 0x2b401d857500b6 0x9c01980ab015e 0x11342248353083a) (w 0x1ad434e86750d52 0x7d43d580b3055a 0x1a9c3088673012a 0x18b403a812f01e6)) (q (w 0x3d40a7814d0eba 0x18c08b805c804f 0xe401b82e70d42 0x22c047805300aa) (w 0x1f9c01d857500b6 0x1aa405580af015a 0x158a01dc14f0cea 0xd543918833072e))) (q (q (w 0xafc22581270542 0x3ac0198267083a 0x53c01383c90076 0xab435a869d01ea) (w 0x7e40fa87ab0166 0x1a9c3088673012a 0x18b403a812f01e6 0x1a42013c14d0eba)) (q (w 0x4bc01385ed01f2 0x9e3ae862d00ea 0x1a9c339861100dd 0x9c2d6875d0c5a) (w 0x9bc3818642804f 0x126415f81f504ce 0xce32c82a9004e 0xaac013877f03dd))))) (q (q (q (q (w 0xee32c85ed01ee 0x196401d81350455 0x19642f68135111a 0x14e142825e8077) (w 0x1561c480bf0691 0x1760d888590cb1 0x110a031c23d0211 0x3e613780f58eba)) (q (w 0x1d7422584230d21 0x47624c8658822f 0xf243cb41278eba 0x1d7409880b3078a) (w 0xba417883470d06 0x49c0fa874d0d62 0x8220a6c11706a6 0x14ac29a81c70a9e))) (q (q (w 0x4c4024801f0596 0x8c42ba8091025e 0x7c41a8816300f2 0x6540f181ed0fe6) (w 0x53423f847b02f6 0x1ac4247887d06be 0x12ac3a684df09c2 0x77435386730c22)) (q (w 0x7d408b83530eba 0xba048c027024e 0x1e407c86430066 0x24435c875d004e) (w 0x15841eb844880f3 0xda41b28169106e 0x53630e816d03fe 0x58e0c5818d005d)))) (q (q (q (w 0x58c321826f0885 0x9c0fa807903e2 0x24435c814d0b5a 0x1a9c3ae8117024e) (w 0x45c43d86110ce6 0x1d743db83c480f3 0x45e03686dc8123 0xce35c875d0065)) (q (w 0x536348875d0731 0x190c0b1c2a907bd 0x173c3ae8675029a 0x1a7432c8033080a) (w 0x10b424c414d80f2 0x53439c816d8076 0x196403c869d0eba 0x1a743ae816c829b))) (q (q (w 0x15aa0b6c65900f2 0x116c2a382e70756 0x1d74154816d08ae 0x19d4354872d0cb2) (w 0x1ad40a680790d3a 0xca425b40338066 0x136c26f848506d6 0x130444282be829b)) (q (w 0x7bc0c68643029a 0x1964155875d03da 0x1e434e80330bda 0x3ec348414d804e) (w 0x17b432c814d00ba 0x53632c875d0456 0x174418888303d9 0xaa433a83fd0b9e))))))) (q (q (q (q (q (q (w 0x9c019812703ea 0x1a740a686590d52 0x414348403380f2 0x1bfa019c6590066) (w 0x1a7433a86a90c4a 0x1e6c3ce405d80f2 0x1d7420e805d0a52 0x1b43e588a2829b)) (q (w 0xc5c16f80330d62 0x16b41b886b5061e 0x6be03c869d06e6 0x173a0b6c16d0d69) (w 0xec1fe82a91062 0x1a7433a86a90cb2 0x1ae20f6c16d00f2 0x6bc0f6885101f2))) (q (q (w 0x19d403c869d05ba 0x6c40c941af8d52 0xeac08781f50a36 0xb9c34885ed0582) (w 0x115c39c862500ba 0x1d7401386750d52 0x64e03c869d0066 0x64c0f6c1510075)) (q (w 0x9b42e784050cb2 0x93403c869d04ce 0x3d407c86b9035e 0x100c3a785ce81eb) (w 0x1d7433a86a90792 0x173a07cc0790d3a 0x1cb420186b90e36 0x1e434e86750d52)))) (q (q (q (w 0x64e1e480330d62 0x3ec08780930535 0x1d7435386590dfe 0x1962049c5ed01ea) (w 0x1cb43ae84c1063e 0x11640b686750d52 0x173a07dc0790d3a 0xf243ae874f03da)) (q (w 0x1e434e845902da 0x17207dc0fb0d72 0x1ae416080f905ba 0x3ec38681f50eba) (w 0x17416040f98cea 0x1c340fa80f90802 0x1a7407d875d0cea 0x24c348405d80f2))) (q (q (w 0x17435a81930872 0x1e434e80fb083a 0x16b4103811c80bb 0x1d7435a819306da) (w 0x24e02e80790d3a 0x100c341849d0b9d 0x1b04049836b09fa 0x1aa41e4805d08a6)) (q (w 0x1ac403c869d0cea 0xba4048405d8066 0x1b143c3834f0d06 0x6640ff80990362) (w 0xaa424c87770f36 0xd4c1bb85ad0cb2 0x1e434e875d0d4e 0x3d402e80330d62))))) (q (q (q (q (w 0x1ddc1fe83628067 0x19d435486590076 0x174019845b0eba 0x1cec35c80790d3a) (w 0x1740198455029a 0x68a019c0790d3a 0x1b74348403b8952 0x2640d881ef00ce)) (q (w 0x80410286590eee 0x9c353812703ea 0x3d401986b50eba 0xce09e8758804f) (w 0xad202ec1050265 0x21fc013407983b2 0xfc42e583c90ba2 0xb9426083ee8123))) (q (q (w 0xfc404885cd0e6a 0xfa42e485bf0962 0x9c279850a8123 0x123c1f885d10792) (w 0x17242df84b10686 0xe1429f844e8127 0x13cc0e586130a62 0x109c39185628133)) (q (w 0x16cc11c809910c2 0x126c0ce85c70b7a 0x184c2b0872a8133 0x149c2928427097a) (w 0x171c2de85b30132 0x170c24d819d09e6 0x9c27987430a16 0x16fc258832b0792)))) (q (q (q (w 0x174404884770b92 0x24604985cd07e2 0x9a049c1fb0b25 0xaa42e8841d071a) (w 0x129c29240998b76 0x7fc101842904e6 0x13cc1c682c1057e 0xddc01385930b86)) (q (w 0x26422b8455026a 0x16cc2e885bb0552 0x16ea04cc4c70122 0x4d41ab82670eee) (w 0x1da422b836b046a 0x3d604c80910b92 0x24407a873b00c9 0xe8405140658132))) (q (q (w 0x174204cc455077e 0x170c01387010f46 0x26417c86250b62 0x24403285c908aa) (w 0x45c2dd40998b7e 0x2641bb8593026a 0xe3415585ba81eb 0x13f420e84370b62)) (q (w 0x16fc39a85d101ea 0x26601380990b92 0x1c0404880f508ad 0x24403285c90132) (w 0x3dc2d840658b86 0x81c2c9825d05de 0x17342df85c90582 0x50c24c409180ca)))))) (q (q (q (q (q (w 0x2442dc4099840e 0x183407b82670e3e 0x164c17785b10716 0x16fc2e482a90132) (w 0x19601380650b9a 0x16ea048c2670e05 0x1e7c3bb406580ca 0x102c3ac40f58552)) (q (w 0x103c27640f980da 0x13cc112838d0e3e 0x107c21086f681f7 0x4763f583c2821f) (w 0xb5c093c3f10ec1 0x1d402e413385a2 0x21e4422879480bb 0xb0209ec6790d5a))) (q (q (w 0x53632b86d710d2 0x5b614d84e5082d 0xd6c26b82bb0a21 0x1ed428241938936) (w 0x6be15e827304ee 0x25a0e5c5630a3a 0x50c2d4407780ee 0x7b60e484a683b3)) (q (w 0x164a08bc1170b55 0x19320f7c143027e 0x123404b41ff8132 0x82604e85ea8407) (w 0x1d020ebc38703ad 0x12ec291422b820a 0xc9420d42318852 0x3fc02a42358206)))) (q (q (q (w 0x8f63d6834c80ab 0x66411282691139 0x6e610681b884db 0xa9414b81bf0581) (w 0x9ac134824f0a62 0xa0636b8656849f 0x472076c40701d9 0x1bcc21280d507f2)) (q (w 0x12cc1ca411d850a 0xaae1c88736852f 0x13cc3e342ad8786 0x1432172c4b90597) (w 0x42c08f42f984de 0x9941e1409f813e 0x17c41f9863a8217 0x175c1e487430862))) (q (q (w 0xc5e2eb81390c8a 0xc7e2eb83c90861 0xfc431d83f9026e 0x4ec18f4137862e) (w 0x1014413413b8bae 0xf242cb8638862f 0x18ea18fc1370bbe 0xc5c2eb83c90ffe)) (q (w 0x190209bc137063e 0x7d426584b9101a 0x123c15986fd0a4a 0x17c43a142b38806) (w 0xacc1e481370c8a 0x2054285813b0c76 0x18fc2eb81370c8a 0x118209bc3c90c6a))))) (q (q (q (q (w 0x12f43dc413b8a7e 0x149409d85810a62 0x159c230413b8552 0x11e409d82290aaa) (w 0xecc184852d09d2 0x142c0ce85f50c7a 0xf243a1827309e6 0x1dbc2ef413b817e)) (q (w 0x10d4391838c8453 0x165c1db83830ac6 0xcac11483090276 0x18f41f984030bbe) (w 0x18d431f86330bea 0x67421f8137021a 0xf243a184f30a16 0xe3444f8524821b))) (q (q (w 0x4342f8413b89e6 0x4361e485030e86 0x16e442e80330b35 0xfc42008405104e) (w 0x18d431f810d0c8a 0x51431d4033826e 0x4de0728086821b 0x4320cec1390bad)) (q (w 0x67431a863f108a 0x2bc08a878e821b 0x8a60e982b4833b 0x189403080810f31) (w 0x43445240818072 0x100c0ce80e8821b 0x4fc2dc419d80c2 0x54c3df410d821a)))) (q (q (q (w 0xacc01980268567 0x18c215ac63f0c6a 0x18e4086888f0dba 0x1e9c05142b5856a) (w 0xc5e0a286648613 0xc7e112826f04ad 0xe7a192c013110d 0x13a2194c3a70c56)) (q (w 0x18e2195c383073a 0x18ec08683c90ebe 0xf3c3a340338066 0x1de4123800c8687) (w 0x836108820d10d6 0x846230855d097d 0x1c7c3d4851f09d9 0x16221a4c225070e))) (q (q (w 0x7d40fd84e306ee 0x11c40ba817102ee 0xd5e0fe86a508e6 0x4fc15f82a90ca5) (w 0x210c38585c904ce 0xddc0c1435b88ea 0x5dc0b886850b12 0xc1c3b8418382ea)) (q (w 0x1b3c1c284e70396 0x203c20d84190852 0x11cc23287e30642 0x5d42ac86670c12) (w 0x1a94356817702e2 0x9c14d82210306 0x414154829d0362 0x5c61ad868b0ca6)))))))) (q (q (q (q (q (q (q (w 0x11bc03a87a103d1 0x15cc04b835708e2 0x5c6238846f02e2 0x9c15481050e3d) (w 0x5c431f868b0ca6 0x5d6133825c82e3 0x7d40b885570931 0x2820bbc653100e)) (q (w 0xf442c6418384ce 0x36440141cb84de 0x1a2a044c08901b3 0x5c434b84cd0846) (w 0x155c0bb86a50ca6 0xa14374417182e2 0xd5e0a2860682ef 0x46a1adc6d50cad))) (q (q (w 0x1b6a027c04f00b2 0x13c26c4059829e 0x894296404f826a 0xbbe0b882ee86c7) (w 0xb9a1b2c2e30729 0x5c436642e782e2 0xdae0b884b086d3 0x421b8c1710e69)) (q (w 0x5c4003401182e2 0xdce0b88700800f 0x1b021c1c1710cd5 0x5c435d438582e2) (w 0xe460b8862a8713 0x1f7a1ccc1710b21 0x5c43ed439d82e2 0xc460b88310873f)))) (q (q (q (w 0x214a1d3c171108d 0x5c442243ad82e2 0xfa60b886248767 0x1f9a1f7c1710fe1) (w 0x5c41fe440182e2 0x7360b881cc87fb 0x1fea201c1711141 0x5c4006440782e2)) (q (w 0xfee0b883fa801b 0x202204c17110bd 0x5c40ce408182e2 0xace0b882b2833b) (w 0xca2192c1710649 0x5c4106432982e2 0x83611e834e82e3 0x126211ec2510585))) (q (q (w 0x946154877704da 0xb1e16482c70f75 0x19820dbc1c1036d 0x4ba0e0c647058e) (w 0xbba081c0710206 0x13dc0cd42c785b2 0x7ba164c5110a1e 0x1a1a16cc38b05de)) (q (w 0x102e224864f0d8e 0xc4621d83a10621 0x25220bc13f0b7d 0x7a40ac823d0c7a) (w 0x8f60e087ab00ea 0x106c02087c30ab5 0xf343a38351082a 0x10560e0838707a6))))) (q (q (q (q (w 0xd4420d87e90add 0xf9e0e0874707ce 0x5640af84810c15 0x5d60ba82be82bf) (w 0x107e08180bd021d 0x282210c1c10ec9 0xecc34d40a19042 0x10963388237028a)) (q (w 0x54426e81ab01d5 0x21920a8c0ab07e6 0x195c0a6829d03c2 0x53643482810bd6) (w 0x6ae1dc83470899 0x832040c0810339 0x10743d4419d86a6 0xa060a285fc841b))) (q (q (w 0x15ea1a3c1c1083d 0x704299441f8382 0x10b60e085348853 0xb52218c1c10ac5) (w 0x70429542d58382 0x10de0e0852e886b 0x1eca21cc1c10f89 0x704311443b8382)) (q (w 0x10fe0e0861a887b 0x2072221c1c1092d 0x70427d444f8382 0xbb60e082ec88a7) (w 0x210205ec1c10179 0x70419944658382 0x2560e080948667 0x87a1ecc1c107b1)))) (q (q (q (w 0x704431421f8382 0x11c60e0883888df 0x1ba239c1c11131 0x704284406f8382) (w 0x111e0e0844688eb 0x216dc1c105b5 0x70403540018382 0x43e0e0810e80d7)) (q (w 0x4ea0d7c1c1035d 0x4cc433413b8382 0x102620483fa8383 0x4bc149c2930581) (w 0x16942d3830288f3 0x11fe07b829c88f7 0x4c213fc18d04fd 0x20642dd41ab8356))) (q (q (w 0x121605d85928903 0x1932012c0251005 0x9d41588169087a 0x19442fb85bb025a) (w 0xb0416182390932 0x2cc0f881f5002e 0x62c012880301a2 0x1f5413385988473)) (q (w 0x8e409f85bb0dc6 0x7c40fa81f30362 0x62c012880301a2 0x5363e9814c804b) (w 0xa6a11cc0bd0a61 0x1732023c299008e 0x51409f869b0766 0x8de3388869046e)))))) (q (q (q (q (q (w 0x3213ac71f0219 0xae3bc802b09fe 0x1be40b583f301b5 0xa6605980dc81b7) (w 0x162c1e783cb0e8d 0xbc4175838700aa 0x10f63ba85f8879f 0x180a1a8c2f106a1)) (q (w 0x6c600981b1087a 0x63e40084a1031d 0x1432031c0630ee5 0xcbc225443d8336) (w 0x2246c355069a 0x40c09886c700e6 0x85e10b84a28003 0x85609780730429))) (q (q (w 0x43a1a3c12d068e 0xd3400e8307086a 0x40c07f84110696 0x32e21b80ca821f) (w 0x94a1a3c359068d 0x154c15182a5032a 0x16920cac5830e32 0xc4122420b8416)) (q (w 0xe342c3434b81a6 0xe34215809c892f 0x4c06d409d8a06 0x7160e284a681b7) (w 0xd61fb80d30069 0x216046833d0109 0x2361b582c703dd 0xb9c00382fb0e1d)))) (q (q (q (w 0xb1e004806100be 0x169217ac13505e9 0xbd609a82f508b6 0xbd417dc45b06cd) (w 0x4d417d42f5826a 0xfa408a803485f7 0xb1a01ac00908ba 0xd2c07780e9015e)) (q (w 0x34c01a85a50062 0xd609a82f505f6 0x4d401a845b09b1 0x3be0a28698806b) (w 0x4d40188161010d 0x1364004836900c2 0x45601a83f30b4a 0xd9c01a80090119))) (q (q (w 0x115a01ac1150716 0x169418183f307d2 0xc6c004813503de 0xbbc1c5408d806a) (w 0x24046803106ce 0x45600482d8811b 0x7c40f981a50399 0xfa41ca82c482c3)) (q (w 0x2400280af08ae 0x4541f980d301d2 0x115a0e6c08d026a 0x91407481cd0162) (w 0x4d408a80d307e6 0xb9a058c08d000a 0x14170876306ca 0x4d406980e9015e))))) (q (q (q (q (w 0x2c426c8367011a 0xcb404b40e98012 0x4340568007041e 0xd9c09a802d01ce) (w 0x3bc0fa85a509b2 0x90c0d28006805b 0xbf404281d3005a 0x34c04681350052)) (q (w 0x16941b380e906d2 0xd9a003c0090162 0xe52014c0b1071e 0x1c014800507da) (w 0x27c058836701d2 0x3a41c28369067a 0xd4058836709b2 0xe09a80030012))) (q (q (w 0xd3c26b82e90e39 0x21c047806703ea 0x47c0568228800b 0x3ea003c05b00b2) (w 0xaa41c640298552 0xd600782ee805b 0x1762042c8230e3d 0x434042808d8272)) (q (w 0x23e01388950d7e 0x22540424035806a 0x100c2f980de813f 0x4d41d8839d06d6) (w 0x5aa058c36d0006 0x2c6058841707e6 0x2c400180db05dd 0x1fda01ac035011e)))) (q (q (q (w 0x4d406784dd02a2 0x52047c3f30006 0x1ce41be40158286 0x1b941f981350163) (w 0x1c7c15c881e81a7 0x34c059802701b7 0x229c0a1859d020a 0x23c00a800f07fa)) (q (w 0xd40f783030006 0x35437280b081a7 0x3c1fe80d3021a 0xc0c1f9808f002a) (w 0xc09a803503de 0xcf43b58394802b 0xd5a01ac2e30672 0xc442f980af00b2))) (q (q (w 0xc09a803505ce 0xd9c06a85a509b2 0x1bec3738096811f 0x29c1ab84ad00ae) (w 0xb341748353011e 0x5418780030602 0x18140d74057877a 0xe3433e82bb084e)) (q (w 0x13cc11b81930e86 0x10042c380270552 0xf0c1e483ed07f2 0x16941b380d500ae) (w 0xb3400a83310cee 0x161c07d802680af 0x9a047c36707f2 0x43419886770052))))))) (q (q (q (q (q (q (w 0xde4261802a8053 0x1f92015c33b05ce 0xdd4123804d0452 0x1ba40d18513015e) (w 0x13641b381350e6e 0xaec40f40b1802a 0x123c250842509ae 0x2cc06780270162)) (q (w 0xa42c3802b06a6 0x15c08682a9011e 0xc18086770662 0x13642d282cd061e) (w 0xe52015c01506ce 0xb8c01ac035014e 0xac1e1850106f2 0xd9c09a80290b0e))) (q (q (w 0xc3c001830109b2 0x15c08682a9011e 0xa600a86770662 0x136409a8035078d) (w 0xae1b3836907da 0x12b415e81f51111 0x13408d826f0542 0x35406780e1021a)) (q (w 0x136409a802b01c6 0xe141fc85870052 0x541b38369067a 0xe8444980da8057) (w 0x4d41e283bf0166 0x28a01ac0af004e 0xa400a83170056 0xc1ab805b006a)))) (q (q (q (w 0x43433b85a509b2 0xa418b802b0f82 0xf1201ac01506ce 0xa40158035019e) (w 0x5600a831706ce 0xa613388090de9 0xae1b3841705b1 0xac00a81350d01)) (q (w 0x6a416f8308806b 0xa4222800480af 0x1ff41ab822f00b6 0x4d416e8039064a) (w 0x169426c80150006 0xd8c086400584ce 0xc043b087c106fe 0x8dc3678817000a))) (q (q (w 0xac00a800300ae 0x3bc16584b909e6 0x1601a86770b0e 0xfdc36781a90849) (w 0xb2c25c80050792 0x1364015801509e6 0xd407785870cee 0x17fc3744005804e)) (q (w 0x43440f82670746 0xc0a580b301aa 0x1e141c9402987f2 0x33c05587070e66) (w 0x169426c80030052 0x21b2014c36707f2 0x1c1c1e182e7014e 0x19da015c0cf0156))))) (q (q (q (q (w 0x1409a81110052 0x12b40454005802a 0x16c02680590452 0x1600280268053) (w 0xa2c25b84830559 0x73c045807d0212 0x46412180110452 0x3ac01b80a70152)) (q (w 0x4d426e83c3078a 0x2c00280150006 0x161a008c0ab019e 0x9c00883f9005a) (w 0x19dc030833f066e 0x1c1c00983e905ce 0xfdc3c24011883a 0x25c0848274806b))) (q (q (w 0xb941a083210fae 0x161c1e382e9004e 0x29c05282a10cee 0x48c1f983f901e6) (w 0x44030802b0236 0x5409a803505ce 0x1438380cf0026 0xf426e40118156)) (q (w 0x16941f981510a82 0x33c00181350022 0x1e02008c0cf03b6 0x121c13a4013802a) (w 0xcc408284970346 0x9c33b82a9083a 0xe52002c013000a 0x2cc09183c3015e)))) (q (q (q (w 0x4d438f80db0542 0x16c33b810d020a 0x1364001801106ae 0x4c19880050b4a) (w 0x1341218028806b 0xf0c1ca80af01d6 0x136400a813501aa 0x4400983570b4a)) (q (w 0x1601a80050006 0x9a014c213012d 0x12b409b4005800a 0x136409a88350246) (w 0xb401340358b4a 0x19dc00a8035083a 0xd5c02d83f90b0e 0x169426c80030022))) (q (q (w 0x1222016c00507e6 0x136409a87c9000e 0x12b401380078b4a 0xfb41fb82e7002a) (w 0xd5c1fc8587062e 0x141f980030022 0xd0201ac02d0542 0x169426c805b009e)) (q (w 0xdc0898006806f 0x21c072802705ca 0x16c01682a1006a 0xc5c1ab82e70b0e) (w 0xfe426c85a50cee 0x141f983ed07ee 0x5400181350022 0x9e43a180268007)))))) (q (q (q (q (q (w 0x44400987950792 0x54001836700ca 0x7f404a4003826a 0xee4182844c800b) (w 0x1e217845308e2 0x1de2008c073087d 0x5d2009c86b048e 0x10b400340158552)) (q (w 0x103c30086890d0e 0xedc04d80410816 0x4c41dc801d025a 0x21240d58698800f) (w 0x4bc0248350803b 0xd643b6815700e2 0x112422680c50f86 0x1a1a016c2f11092))) (q (q (w 0xadc13640358d96 0xe61438870806f 0x10ea01ec1ad0915 0x1d5c1ae82f10f86) (w 0x1934325875e8083 0x31c2fa802c8093 0x1aba027c0c70c7a 0x57c01640578fa2)) (q (w 0x740278056805b 0x1a3c08b8656803b 0x15e0ff85a2809f 0x117202cc84d04a1) (w 0xeec1e48125041a 0x21e1c38135076a 0x1c0a047c1610ee5 0x1264327409b850a)))) (q (q (q (w 0x634031808e8147 0x112c1a2841880c7 0x2cc0338062811f 0x42a053c12d025e) (w 0x1d7c30c83c901aa 0x41432d80490846 0x1260538035031a 0x12643bb81f50121)) (q (w 0x10f2024c0490c9a 0x1874161883d0562 0x21cc32d858309e6 0xd4082882d0bee) (w 0x4bc211808e8123 0x1a7c43b863a811f 0x11dc048808f0c9e 0x3e2048c049098e))) (q (q (w 0x19ec1af80a98792 0x71c40f81950592 0x9bc41e82250b06 0x1934349863908de) (w 0x24430086890d0e 0x77426384770092 0x75c40982108093 0x41420d83230596)) (q (w 0xcc433b8587070e 0x11dc02480030b42 0xf5c2184049898e 0x108c3af85070e46) (w 0x1cbc41e809503f2 0x1b7401a86510cb6 0x25c03a85390eaa 0x11840eb40918092))))) (q (q (q (q (w 0x314057c42d0afe 0x15402e82350163 0x168433b8587070e 0x14e423b80910006) (w 0x246024809700ea 0x127c27a82f90301 0x10dc2c284310a8a 0x7e0fc801f085a)) (q (w 0x10a419380210fad 0x7ac14a88550ad2 0x3f40fc81f7003e 0x1d543d582930202) (w 0x1934349883d091a 0x24434486870662 0x12404b80750a72 0x7e01384c708ee))) (q (q (w 0x143415883e30335 0x68415f82c30e86 0x196c27985f70b76 0xff444a84948043) (w 0x192432d861d0042 0x8600f84c708ee 0x1914024c2a90e3d 0x66431e889a8123)) (q (w 0x21430f82bf0442 0x33e44a85c10582 0x1d5406788770569 0x24436e8071020a) (w 0x2cc033809700c6 0x41436386dd0eaa 0x21d2010c01f0042 0x116422d841d0792)))) (q (q (q (w 0xc2d0847b06ee 0x8600f8021026a 0x9a033c0b30d85 0xff405c40218042) (w 0x89413782570db2 0x24632686630c72 0x5e41fe862f0eed 0x2e63268663014e)) (q (w 0x7d41bb81530991 0x1bc04a88250b46 0x180405c809700ea 0x1be32686630d12) (w 0xe0409f83fd0b85 0x1bc04840958cc6 0x843498027012a 0x1ec2a5401f803e))) (q (q (w 0x1be13285508043 0x19e15480670d8d 0x1ee32d88730e85 0x112c04b810f014d) (w 0x195c1ae87d107aa 0x19442fb865b0c9e 0x29c04b40918c9a 0x1ba05cc755014f)) (q (w 0x25c25280d5031a 0x1f441ea82230fba 0x1a4c347868706ba 0x17f4033809680df) (w 0x7c048806f019f 0xdf 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,225321409567195093466133741586),(1,1761313),(2,4169414546461900931086),(3,1008854700881346582),(6,9187564043223227007144),(8,1842004685469474831),(9,1121528813870317749),(10,100609273626650),(14,4868347825001033207903147333967904),(15,16644972775),(16,824250001341415567),(17,126455515504777),(18,12282355847),(19,114),(20,132503030603822),(21,36558151416934245607417879290962927761),(22,569487178489068539521494868000),(23,1035928528602734689),(25,119309226369078),(26,15033171995),(27,34760306928479048470765614),(28,75263602079690012673384598),(29,1121528813199229129),(30,9150666051479267631279),(31,4543804506497413293108400376414352),(32,284760364990507754332868591648),(34,1486237360424845382),(35,32989308665867),(36,63225878470682),(38,8117414157133615890578),(39,131951059927072),(41,1121496924475826326),(42,6107619347),(43,9664602202),(44,4243260098690631000096),(46,50031738871830),(49,1040432130981806222),(50,123709487775768),(51,8523220016998996467744),(53,14351832620417891352593),(55,1117019716214775840),(59,79724190720046),(60,1121528813870096564),(61,1116992770864250938),(64,557131656484337686070839877773),(66,702624767815409719),(67,68009751716821545016410145),(68,74962256289208513494114401),(70,10469457953),(71,53332421115930),(73,684626311486234648),(74,132506251378721),(75,1425454),(76,7583784977),(77,9187518980838405824665),(78,5755929149781794578492),(79,85769624969271),(80,101167352037523),(81,123151745155104),(83,1040432122323795994),(84,968322853521063953),(87,2454456319081853858187163784527878),(88,2454456319081853858187164120137738),(92,127005874192410),(94,1751930493898776586),(96,391845606865551379),(101,212942008510136900825406062598),(103,1040432125343916064),(108,118209782341767),(109,4243016879569996300310),(110,517970588104056854),(118,75263048690874751508447377),(119,126458870415393),(120,10469244950),(122,1121515060645552160),(124,972895722380984337),(129,6107168779),(131,8117378128336596975764),(132,1040432131183337622),(134,12214255649),(136,1121520016703488160),(142,136903627563161),(147,9187514500331140169928),(153,1121522766153703619),(157,2454456318477575429358876589785116),(158,1117016412377776161),(160,32989040082969),(163,1121523313090437255),(164,7932536851442604179482),(165,1035946121862725766),(166,131951865233455),(174,7718191139),(175,15435751459),(177,8523269560994420449312),(178,873796743799586950),(179,124806650757288),(180,14905419600110310195234),(182,4243165518150721036314),(183,131953543487632),(184,9187564043225642967215),(186,824191721117319194),(187,1121523864993980569),(188,1277979),(190,8855473083357954695207),(191,9187559539076595646664),(193,100617394896953),(194,1121523315976298665),(195,100616656593031),(196,127005942538409),(199,1121528813870055600),(200,8486331036855224877224),(203,1121528813870252205),(206,517489162924478601401691422734),(207,8486326528305781686406),(208,136349642866745),(209,136904768725208),(211,594274089419844137426158207116),(216,107213860454534),(217,960671695807917995167299452962),(218,1342097980676988938),(219,247606446115881701447854997514),(220,132502896615590),(224,9187514500331140153544),(225,1121528813870227632),(226,33853944681719847442513954),(229,4464621025927757226016),(232,47832715468825),(234,1121528813869990061),(235,544998783407841367),(236,126453501706273),(241,3288653839),(242,62125561430054),(246,33853944681719847845167138),(247,10201727009),(257,1040455772025577518),(260,1117024659453141020),(261,1008903635055517729),(266,284756435575738605669515001882),(267,1085494517749325969),(268,126454038577185),(269,8855225379884650250379),(271,16616546745664767841152858178443100166),(276,12685050033),(277,6107390002),(278,968375087236817043),(279,12081062034),(280,63779258458189),(282,6107578379),(283,16107044897),(284,247604632505755320172889169930),(285,6174449696),(286,100058779738144),(287,103916131229846),(288,9187559539074112315559),(292,136904768463029),(295,7869822532058464216403369890365463),(296,4243201529355218305056),(297,2271877479334687806636249575604240),(298,517946396499173414),(301,828762947891413043),(302,6789226010846232313882),(304,828762948696719399),(317,614054529363309102598229131288),(318,55315034689386229911437448),(319,9187564043223428407471),(320,53332421337135),(324,5838684185),(326,128108541304966),(328,134704335314994),(329,2176931999320511832078),(331,1080987619788210320),(332,680106772564500567),(341,9187523502582592594067),(345,1013428676434567313),(346,123707273224246),(357,66528171884603),(362,1769969634775760968),(365,19109721492803252088451594549830238214),(371,116561924391106),(373,517970588104065111),(374,1010190205586511094408360329226),(375,1013428126678753425),(379,12027736550504988753992),(380,66528238960695),(383,1044962122311319761),(384,126457260597382),(385,10470162465),(393,79168796885014),(394,1013398437380964407),(395,15033983009),(396,136903225057464),(398,1121523314298642585),(399,544998780790300694),(404,9187564043775734653122),(405,517967839459205205),(408,15033122849),(409,35062981289907302915776584),(417,16617317566374991582866159095785865222),(419,2332724721747607972706895016493082),(420,4243161012352003268634),(427,1008886590141939745),(429,1080895800164605984),(435,15033630753),(440,1085491219483205826),(441,1121528813870358744),(445,123159598211216),(448,10469720097),(449,1121515618656944322),(450,121510599205058),(452,1121515617918664857),(453,10470228001),(454,66528171753532),(456,9187564043776003088578),(457,1035946675779821768),(458,14228807826),(460,98968060395688),(463,810744701695393960),(467,1013430875457790097),(468,1080963972637270070),(470,9187491972985744785565),(473,1013416579323601041),(474,517963990832963654),(480,116004987035722),(487,284757342565278253867430330374),(490,4464621025927287398432),(492,15052993577442018426905),(495,8523269560994420457504),(496,83568924221463),(499,10962377447925249089119589856510445259272373813254),(503,1121530463808970977),(509,9187564039927376658592),(510,1085491218274820249),(511,75263491412736369298186390),(512,1085484072456175761),(513,9187491965286881665169),(515,9187564043225978699970),(516,9187564039925631549597),(518,1040432681274490926),(522,20106906160966786723153420287257755654),(523,13087473697),(527,14942407690241203429452),(528,247614305093047990154204168202),(532,1823976541990764550),(534,1841990940500246534),(536,1837523629186318408),(538,1751918947952836614),(540,15089796978749791723538),(541,34760417748571573528920098),(543,1842004685469474822),(545,299613227610234533879222730786),(547,2028387050589462625693962239942662),(551,2454458798287142515702087429718050),(552,30225064158939170161885194),(560,23757373539),(561,8375646064413279936594),(562,1751932692922064902),(567,3689614557359716450336),(569,1837523630058831904),(570,2454458798286810483315961254846498),(572,265738769448304654),(573,16174415905),(574,6980165667),(575,32989308600349),(576,83568722657327),(578,684626314036174864),(585,131947905630289),(588,3959816224),(594,1753174),(595,33853944681719847509622818),(599,1080992019110232232),(612,8892344067806392090784),(614,508960090381312032),(620,15033663521),(640,1121528813870317779),(650,136904768422068),(662,66528171671602),(664,14315123789751604543522),(667,15089887040847405711394),(668,3154403342),(673,55616380669045303061651592),(675,16711819465),(676,3219787),(687,63227757641747),(697,1044962122311065775),(699,1116972981198831736),(700,62126433959983),(707,136354475212833),(711,544999334170427496),(720,14362001441),(722,15033565217),(730,56825306493165181198278796),(731,131947905556538),(746,16443449524),(751,14362787926),(761,972895731307700371),(766,50031738871840),(767,1049465171511795922),(769,80273610948698),(779,100617059246215),(782,8120606752),(784,14315123789751940145186),(787,32439150051353),(795,7584153617),(814,7969961796231957798986),(815,75263934278737916188688529),(823,1080943082922696718),(827,15032860705),(830,63778184716348),(831,1753189),(834,213009),(862,9664151567),(867,50031738748950),(868,14315123811742910791712),(871,544999334170386520),(872,15435874331),(873,463901001410535466),(875,1080949679992578107),(876,10469720120),(878,50031738748942),(880,10469744698),(883,5369282607),(885,1121523865665069209),(886,10133700622),(888,101167352111273),(898,544997684231585830),(900,126454307012635),(905,8855486620552029077654),(906,47831910187033),(907,3959832605),(908,66524144861216),(911,517946946456313882),(912,124806583189619),(913,1842027227269890082),(914,131951059410991),(915,101167351906355),(916,968375087236792467),(923,136904768684244),(924,123709555318944),(925,136905372664009),(926,47830903504921),(927,100617461899411),(929,66528171720760),(930,51132660031502),(931,247615514018863101733507317766),(932,1121520016703504534),(933,1080987620124303517),(934,1121528813870252208),(936,2147696657),(937,32437740740630),(938,3154378778),(940,2147663889),(941,62129655578721),(943,53332421574688),(944,1035946675981140168),(948,1121520017039089872),(955,3959881760),(956,1121530463808970968),(961,9187559539074112323751),(963,56630687957006),(964,27381252195),(966,53332421509152),(969,1121528814205984976),(980,517964540790104090),(981,3154378774),(983,1121530463808970936),(984,1035891142120103958),(992,972895730301067417),(998,463901001410535438),(999,127008090284233),(1000,62128917250080),(1002,3959832618),(1004,517963990765748250),(1006,1116976276981891161),(1008,62128917274656),(1010,1121528814205984944),(1014,57181517570086),(1015,131955691233424),(1018,93469629595694),(1020,3154329622),(1024,136905372786883),(1026,792729752825946256),(1028,968375087236792473),(1029,1080987062314065952),(1032,10469244942),(1033,59927343505434),(1035,544999334170386488),(1037,1040432681274720431),(1041,10469466139),(1045,117657945194519),(1047,62126433886240),(1054,66526963638304),(1055,96768768483467),(1057,1121530462734835865),(1061,30238717362183),(1062,62126366777376),(1067,12415623200),(1072,66528171884636),(1074,32437740740622),(1077,1121528813870317752),(1081,136351656132665),(1083,66524413354016),(1088,16107044891),(1093,1008889885857865751),(1096,136904701403248),(1097,8117288054694178029595),(1098,1278013),(1102,247606143921320289786875199528),(1107,9664413729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x24632787e10cad 0xa8c02182050471 0x11bc36e86c7054a 0x1adc112829b053e) (w 0x41435586150c8a 0xe541d2804c81a7 0x53c1e187cf0056 0x136082808e8057)) (q (w 0x87a047c01f0122 0x1b7438c8071040a 0x1c7c09682a50186 0x181434a869f0d36) (w 0x244082808f0c76 0xaa047c06f003e 0x168c20e80b30542 0x95c15f86d9094a))) (q (q (w 0x81c22583c90fba 0x1f44112826f0396 0x1a1c31c871906ba 0x198c32686930d1e) (w 0xae00f806f011e 0x64186841305b5 0x1fc3ac8637069a 0x3fc036820706c2)) (q (w 0x13ac22f803c8033 0x9343d58001012e 0x422000c0b901fe 0x1404b803d0e42) (w 0x187400080b30256 0x196c32b80b909e6 0x33c00f86510bee 0x2184208812c8003)))) (q (q (q (w 0x132c20f80bd05ee 0x14c42b2849b099e 0x1c8c118850d02d2 0x40c03d84f3055e) (w 0x1c6415f8201040a 0x196c31888730cae 0x1902037c6510bee 0x1bc08280498092)) (q (w 0x1ee23b801f0002 0xaa438f82b50139 0x1bc08280d300f6 0x11dc00f802b0002) (w 0xae33181628003 0x18e2037c68f0c9a 0x1a4c037807b90ee 0x600f80010c9a))) (q (q (w 0x1be000801f046d 0x1fe40f480b304c1 0x87440d809700ea 0x99c15c82bb0536) (w 0x2cc21083ba80ff 0xf422f84630656 0x13ba047c0030b42 0x314147842d0f12)) (q (w 0x7f43fc857903ce 0x1fc047809700ea 0x1a5430285a108ee 0x36a03fc003028a) (w 0xc8c03f810d018e 0x1ea402a841b046a 0x19dc1988035070e 0xc0a285a1003e))))) (q (q (q (q (w 0xed203fc06f0002 0x15f420f842905e6 0x8c402a823508c2 0x17dc32d84f303ae) (w 0x172048c3870ca2 0x8d404780970162 0x57423b85af00aa 0x1ea41c3841b065e)) (q (w 0x23e08280030b42 0xf601e845f03ad 0x2fc0f3804b015d 0x7f43fc8129018a) (w 0x23c09e803d012e 0x7c20d867f02ba 0x1fc0488105070e 0xc2d0814300de))) (q (q (w 0x170a00fc4770002 0x198c1c088a70766 0x1fc000813f003e 0x24408280da803f) (w 0xf600185a1018e 0xf4326831f0d25 0x1bc00f810d018e 0x400185a108ee)) (q (w 0x11ac2694001804e 0x84031401f88d2 0x10bc2254021831a 0xf64239403d86aa) (w 0x12e01e82710a6e 0x18e0da84290a99 0xf52037c0a90899 0x1cc10f407f86ba)))) (q (q (q (w 0x4c4100820500e2 0x1d4002408f88de 0x11440388864800b 0x1be1af806e8123) (w 0x1d6a04ec27704a5 0x11ca054c46908d6 0xf441e843107ae 0x5640f2860e815f)) (q (w 0x4c4008812c8163 0x185400286b68023 0x1432b40b98d56 0x1882069c6510bee) (w 0x4bc149853908ca 0x37e153847e81b7 0x1fe3aa807f1101 0x41423286890a61))) (q (q (w 0x1194038812e81c3 0xafc1518531017a 0xdc10082050186 0x224322846f011e) (w 0x2e40208097094a 0x196c35986150d56 0x1fc04b40378d6e 0x20f41eb833280ff)) (q (w 0x13cc211878d0ebe 0x2e6328865b0c9a 0x712071c04d0d25 0x149421f829d04ee) (w 0x2bc15487770c3a 0x180434484f3007a 0xbc00b84c7009a 0xbe26380b901c6)))))) (q (q (q (q (q (w 0x126430e88130139 0x17f43a882cb0eee 0x193c30286950d3e 0x1ea04ec687006a) (w 0x2e401780e3009a 0xbe00084c7013a 0x1ee15484f30cf9 0xf5c1ee84750a19)) (q (w 0x195424884f30d9e 0x19442fb865b0cae 0x13342118036813b 0x1b3c34740378d6e) (w 0x1fa057c67d0d1a 0x18e203fc0010112 0x226344868f00b2 0xf44252807f00f6))) (q (q (w 0xdc27982a9015e 0xbc000809d0002 0x1ee40484a4806f 0x227422785c5043a) (w 0xe6c133827304f2 0xe3415f863b040a 0xaa42c782f90932 0x202c27986cf0922)) (q (w 0x1a5434f86990d36 0xbc01b864f0c0a 0xff42e5402f8002 0x1a409740378bd2) (w 0x2dc05a84470852 0x5a4298825300d6 0xde336803680d3 0x18a035c09101bd)))) (q (q (q (w 0x6fc021801b044e 0x219438b815b03c2 0x1a2031c0df0ea6 0x4142fe829d037e) (w 0x1ddc24c81990552 0xff42e886930c4e 0x196c24c80630bde 0x131c35586150cf2)) (q (w 0x1b43a2886080ff 0x136c2ce83530972 0x123c22182b309c2 0xac40fa83c907b6) (w 0xb0c3a1850d112a 0xbc0d085bb057e 0x17dc324861d09e6 0x7b2048c0010caa))) (q (q (w 0xe3429282770866 0x22542ec82bf0582 0x19242fb809107fa 0x1fc30e84f3098e) (w 0x123c23e4091805e 0xcd401b84db094e 0x18c13c84b90392 0xe3429281f50332)) (q (w 0x24415484990eee 0x403f84f30c3a 0x1a201bc02f098e 0x4c2034c19904e2) (w 0x1cf405d844700e6 0x227410e8729094a 0x196c30a86ab04e2 0x15dc15f82670332))))) (q (q (q (q (w 0x25c01281f5107e 0xa6c20e889280ff 0x2ac110823b0102 0x1fc2e8827b019a) (w 0x54c012883f0aee 0x18c12882090c8a 0x213404b86790d56 0x6640fa80990b5e)) (q (w 0x126410082a9057e 0x96a012c6b70cb6 0xdfc382852d02f6 0x3543e083c305d2) (w 0x12f40b4841f094a 0x21cc0d082770976 0x14342c7861d04ce 0x195c36784910792))) (q (q (w 0x13cc32885f70caa 0x5a420f84a480ff 0x16cc2e580650d9e 0x107c03d40658b9a) (w 0x5a444e850b043a 0x1abc305884d0996 0x2060e4846b0552 0x1ea048c60f094d)) (q (w 0x11f41cd821d089e 0x213424886cf113a 0x82415a80810122 0x9bc133819900c6) (w 0xcd423582bf04e6 0xaa429281c9071a 0x19424c802509e6 0x149423583350392)))) (q (q (q (w 0xe340cc827304f2 0xaa42798499057e 0xdc017802500fe 0x80410f40258002) (w 0xbe2378071040a 0x522012c025004d 0x31420a40378846 0xbac178805501ba)) (q (w 0x161c00080ef00c7 0x16840a286950c0a 0x9419880250006 0x1acc06e869280cb) (w 0x1934154813a80f7 0xf4c1e686d101ba 0x168409287b100f6 0xc33f81450272))) (q (q (w 0xe6c094819c80f7 0x37402a82eb010e 0x1acc34982f10f52 0xc33f85a10c2a) (w 0x17a41d9821880ab 0x19409c81d90cda 0x11d203fc001004a 0x1b3c40b83d3079a)) (q (w 0x18c04a868f09e6 0x19fc2d0815f00fe 0x19403d80550006 0x960138001004a) (w 0xf240fa844d0145 0xdec17387370386 0x200425083530a8e 0x1754125803e80ab))))))) (q (q (q (q (q (q (w 0x14643d783290712 0xb0413382a1112a 0x1e4c0fa84c10586 0x128402a81970e9a) (w 0x4a01fc0251002 0x85c260800d0706 0x4e40081970f26 0x2ec1c484990b75)) (q (w 0x25c13387ab0a32 0x84c26084a50586 0x1d343c9801303ea 0x482009c4a11002) (w 0x1e407981070106 0x91c1d7812d01e2 0xf0c43587790166 0x101c20083eb0a02))) (q (q (w 0x15601288010a8e 0x13a41c382a90c99 0x1de413384f1057e 0x1134445406390d6) (w 0x18c1e48389000e 0x15425282ff08be 0xfc009835306de 0x9c01288010942)) (q (w 0x183c3518346800f 0x4e1ae84931102 0x23c36e801b005d 0x4c1d4402f8c76) (w 0x1a1c017869a8027 0xbe32786050d2a 0x124c1ae80cf0cad 0x19940b1869a807f)))) (q (q (q (w 0x81416140558c9e 0x1963c6864c80c7 0x25a03cc0cf0d1d 0x1e40158067109a) (w 0xae02a803f00ca 0xfe44080490cad 0x804061826901c1 0x11bc04782bf040a)) (q (w 0x1e3430086390e3e 0xfc03280a90552 0x1c015802f0026 0xb541838044800f) (w 0x1342db40138a92 0x9ac031402b8926 0xfe039884a805f 0x9a015c02b0f19))) (q (q (w 0xf043b04007800e 0x37409884a5068a 0x1163af83c90f1a 0xc041cb80170e8d) (w 0x1d841e2865d0726 0x129406283ce8093 0x3fc02280b30092 0xd641e482150e76)) (q (w 0x1954211878d0ebe 0x5b2022c6510bee 0x11408282a90846 0x1260038027004a) (w 0x774034811d0b85 0x1a24300864d098e 0x180c116839e80ab 0x15406c883f037a))))) (q (q (q (q (w 0x15613381f50de2 0xfe400b828d0789 0x12c2e180cb02ee 0x7dc08080fd0166) (w 0x15404b87550f56 0x9341d8806f0b46 0x12640cc86890c02 0x3d200bc64d0eee)) (q (w 0xb421d83c90882 0x18043268017094a 0x94346803d0d12 0x5e0138049000e) (w 0x10e4008402b8056 0x12c1f282ed060e 0x8042b8810101fa 0xf40098175040a))) (q (q (w 0x140c15484990eee 0x112c1cd86890c02 0x1a3c3008041089a 0xac326868d0926) (w 0x9c00b8025000e 0xd400a864e8023 0x11432640118022 0x5e08280368027)) (q (w 0x1ddc03a826901b5 0x1a2431c8251007e 0x192009c013009a 0x5741a1402b8b6e) (w 0x1f6400e83cb017e 0x6c252867f070e 0x1b1c36e8105002e 0x94009802b0112)))) (q (q (q (w 0x1e0138011000e 0x1c405e824f0eed 0xd431d86c70dba 0x193c30286950d0e) (w 0x63a003c011000e 0x463bb81f504ce 0x1bc2009c3f50e75 0x4424c40178506)) (q (w 0xcc42b886a8023 0x5f40d982548037 0x1d540fe84650d46 0x193200ec03f047a) (w 0x198a015c65501ba 0x6ec04b402d820a 0xd60c580968067 0x1f201bc18d012d))) (q (q (w 0x83c04b403d83ba 0x1060ee819e807f 0x69a022c573012d 0x7740c8404983ba) (w 0x13641f80968097 0x25a011c1dd0045 0x206c04b4055830a 0x19610d809680c7)) (q (w 0x25a033c617012d 0x5c404b40698372 0x1c613f809680df 0x25a039c20b012d) (w 0x8404b40798136 0x5e00b80968043 0x25a03dc805012d 0x3c0d8407d81b2)))))) (q (q (q (q (q (w 0xc2d040098012 0x145c14885fe801f 0x10c0db407f8a32 0x17dc32a87cd0da6) (w 0x11b423384ea8087 0x30406484348103 0x1fe1f8807e8107 0x20bc01782690085)) (q (w 0x194432b835b03fa 0x8940408250805f 0xcc408283488087 0x21e0038677001e) (w 0x5fa044c1530805 0xfc408884570a8e 0x81c0aa859c811f 0x22540a082c10b76))) (q (q (w 0x31c0154091862a 0x24404780978bbe 0x94043824d0cae 0x100c2ce408f8086) (w 0x4d4324808d0286 0x100c0828056811b 0xaa438f8085005a 0x940438237011a)) (q (w 0x23e0478085826a 0x934426860f0039 0x9c042808f005e 0xbe0438026803b) (w 0x20e0d9808304b1 0xd4c1bb80f90b39 0x4e1f880130382 0xbc00e824d012e)))) (q (q (q (w 0x25e021808f804a 0x20a03fc85700fd 0x1ddc023815b03be 0x177c15484990faa) (w 0x23c112808100fe 0xbc012824d012e 0x2340124047804e 0x20e023802f00ff)) (q (w 0x8ac331408d813e 0x20c112808d0812 0x940178047026a 0x400ec027003a) (w 0xb3c00484b68003 0x164347400985a6 0x1d42017c2250102 0x2f436440198032))) (q (q (w 0x100c44a86e101e2 0x24408180190b3a 0x17dc32886570c9a 0x21c000801d08ee) (w 0x2242021c0430033 0x74334864900b2 0x17f401740478002 0x6602380430032)) (q (w 0x1f9400684b500a9 0x8f2006c06f03aa 0x442ce800d03f6 0x68c22a8377049a) (w 0x20041c8886b048e 0x404383ef0942 0x214006c01d0032 0xe440d183fa8023))))) (q (q (q (q (w 0x4d400888010942 0x740008087001a 0x8ac3434001804e 0x4603f8676801b) (w 0x116a00cc15b0161 0xa4264401d880a 0x8cc035402f86ee 0xa6c15f81bf040a)) (q (w 0x3dc15380df0582 0x4c436e83e08087 0x1564158130808f 0x175a02cc8650b61) (w 0x18f4021c2b50086 0x52a035c0010c62 0x5c3a487130556 0x94035807d07e2))) (q (q (w 0x17fc39b406f800e 0x3c4177874b052e 0x35c003813307e2 0x94035806f0166) (w 0x904131406f800e 0x2cc415828500a6 0x16fa015c4a50056 0xb4257873d0dd6)) (q (w 0x22540ba407f85ae 0x1fc04480819046 0x1c0358017000e 0x1fe012806f094a) (w 0x1fc02b81050029 0x1bc003806b0056 0x22436b4015804a 0x195c440804f02ea)))) (q (q (q (w 0x400a86410ce2 0x190200ac025000e 0x4318863d0086 0x54013402b800e) (w 0x1d423c80d2802b 0x5400380890e4a 0x7c0024043804a 0x53400cc01903fa)) (q (w 0x19c200fc0150086 0x7c2fd8669000a 0x22444a4005802a 0x60c1614015800e) (w 0x8403d81f502de 0x54002802b006e 0x14012802b07be 0x1444080a6802b))) (q (q (w 0x6400ac0150056 0x534044866e8033 0x54012801900ea 0x1d402c4015800e) (w 0x213410140198e2a 0x192433882d3059a 0x400280150c6a 0xcc414c8052800b)) (q (w 0x1dc01987f50482 0x3c0778367050a 0x28439f8782802b 0x19c142801506ae) (w 0xd9c000810d004a 0xd41314015800a 0x54013401f81a2 0x2cc06e8330802b)))))))) (q (q (q (q (q (w 0x3bc000810d0082 0x9f40254021801e 0x4d40688031030e 0x150a015c001021a) (w 0x8405080cd0046 0xd9c14284d90056 0x940028001021a 0x197a00ac027002a)) (q (w 0x101442183a70756 0x54010c4030716 0x140868025026a 0x1ce417340158002) (w 0x101414287ef0632 0x169418181ef075a 0x140868025026a 0x1940b240238002))) (q (q (w 0x7c039803f019a 0xdc03c840d00c6 0xd9c1428023002a 0x940008005021a) (w 0xe140288048803f 0x2b401c81190246 0x97c1178173047e 0x140868285026a)) (q (w 0xae02d80250002 0x2cc33b805d0661 0x51c26c83570056 0x54000810d06ce) (w 0x1400f80250046 0xce4114808a8057 0xb9c02f85b5020e 0x97c0768399014a)))) (q (q (q (w 0x2ac39f803d07fe 0x4d4015800b019a 0x6240a3801f09b2 0xd9c1428023002a) (w 0x940008005021a 0x9409a80230042 0x2e0008005021a 0xd4c26884b90011)) (q (w 0x1014375845b091e 0x4d418b8417004a 0x19c40008005021a 0xbc0f740058016) (w 0x2609a800506ce 0x664119875104a5 0xafc160829b037e 0x175c07b82a701be))) (q (q (w 0x431885f50c7a 0x98a005c005098e 0x560bd81e30dda 0x1c2200fc7ed0ca9) (w 0x5400f825d0fda 0x123c44a84a50582 0x2c14286eb023a 0x94003800507fa)) (q (w 0xff403a8810802b 0x5600a8007000a 0x1c00082b50015 0x1da401d81c08017) (w 0x52a00fc3f1000a 0x1f42ce83130166 0xd4c1b880f90be6 0xfc40028089003e))))) (q (q (q (q (w 0x9400980048043 0x2c0108081000e 0x16e2005c025000e 0x18c415a85d703a2) (w 0x1af402a40138002 0x8e24283128043 0x20ac010808901e1 0x5e2010c015004a)) (q (w 0x1b40ba80230112 0x4c01080470552 0x12940038015004a 0x7a005c00b0027) (w 0xf1417486e706a6 0xfc400587ab0166 0x24a005c025000e 0x6438a84790112))) (q (q (w 0x56012848100ea 0x59a005c00b0025 0x1c401b801700d2 0x6c3184013808a) (w 0x128400980050002 0x21942eb4013800a 0x431882b500ea 0x1bb43a440178026)) (q (w 0x4c1f8850100ea 0x14012800b000e 0x6400a84a48033 0x128400980170dd6) (w 0x1c002800b004a 0x334393400b804e 0x440268357001a 0xa14002847b0052)))) (q (q (q (w 0x19c0a28001021a 0x43409a8009005e 0x2c23d80250002 0xc2c1f34009800a) (w 0xbac3d480c50736 0xa04082838701ba 0x1e1c2af83310cfe 0x19dc09f80ef05e2)) (q (w 0x3c29c80030a06 0x240058075004a 0x5e43d480948007 0xc1fd8089083a) (w 0x4d4012800508f6 0x48a001c00b001e 0xe2412480ad00c2 0xc744358515080e))) (q (q (w 0x4d41b384d9050a 0x1284000800b021a 0x601280050006 0x41fd839106e5) (w 0x94250800b026a 0x12000c0050006 0x4013400388f6 0x1a000c00b0006)) (q (w 0x72001c001062e 0x167c2df837702aa 0x49c25286850512 0xb4416b8025005a) (w 0x400180050c92 0xc40080248007 0x1000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h39 h55 h59 h61 h62 h79 h95 h96 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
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
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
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
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1197 32),Z2266,(R Z3997 u109 109)⟩,⟨Z392,Z1428,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4117⟩,⟨(R u15 Z632 15),(R Z1795 u103 103),(R (R Z3016 u121 121) u126 126),(R u15 Z632 15)⟩,⟨Z941,Z2065,Z3793,Z941⟩⟩,⟨⟨(R u1 Z103 1),Z1242,Z2331,(R Z4024 u109 109)⟩,⟨(R u65 Z446 65),Z1500,Z2678,Z4142⟩,⟨Z722,Z1852,(R u62 Z3197 62),Z722⟩,⟨(R u82 Z999 82),(R u98 Z2148 98),Z3907,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),Z2446,Z4046⟩,⟨Z528,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u117 Z2782 117),Z528⟩,⟨(R u15 Z784 15),Z1955,Z3495,(R u15 Z784 15)⟩,⟨(R u18 Z1081 18),(R Z2218 u111 111),Z3929,(R u18 Z1081 18)⟩⟩,⟨⟨Z288,(R Z1391 u123 123),(R Z2511 u53 53),(R Z4083 u109 109)⟩,⟨Z595,(R u98 Z1737 98),(R (R Z2910 u119 119) u128 128),Z595⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2021 39),Z3639,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1132,Z2242,(R Z3951 u109 109),Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1205,Z2270,Z4002⟩,⟨Z402,Z1440,(R (R Z2641 u119 119) u123 123),(R Z4125 u109 109)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u34 Z1802 34),Z3091,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨Z952,Z2077,Z3816,Z952⟩⟩,⟨⟨(R u65 Z127 65),Z1256,(R u62 Z2337 62),Z4028⟩,⟨(R u65 Z452 65),(R u62 (R u32 Z1504 32) 62),Z2690,(R Z4148 u121 121)⟩,⟨(R u15 Z729 15),(R (R Z1900 u103 103) u109 109),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u15 Z729 15)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3912,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1332 82),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4052 u93 93)⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),Z2871,Z532⟩,⟨(R u32 Z791 32),(R u39 Z1971 39),Z3517,(R u32 Z791 32)⟩,⟨(R u18 Z1089 18),Z2223,Z3933,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z302 15),(R u32 Z1395 32),(R u34 (R u18 Z2557 18) 34),Z4089⟩,⟨Z613,Z1746,(R (R (R Z2933 u59 59) u61 61) u185 185),Z613⟩,⟨(R u18 (R Z900 u2 2) 18),Z2029,Z3668,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2250,Z3955,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,Z2285,(R Z4011 u121 121)⟩,⟨Z406,Z1453,Z2652,(R (R Z4130 u109 109) u121 121)⟩,⟨(R Z695 u142 142),(R u98 Z1827 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z695 u142 142)⟩,⟨Z966,Z2094,Z3868,Z966⟩⟩,⟨⟨Z172,Z1288,(R u62 Z2345 62),(R Z4034 u93 93)⟩,⟨(R Z510 u66 66),(R u62 (R u32 Z1515 32) 62),Z2697,(R Z4155 u121 121)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u34 Z1916 34),Z3323,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1023,Z2170,Z3918,Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1349,Z2476,(R Z4057 u93 93)⟩,⟨Z546,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z546⟩,⟨Z816,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3546,Z816⟩,⟨(R u82 Z1109 82),Z2229,Z3938,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u32 Z1406 32),(R u98 (R u82 Z2583 82) 98),Z4096⟩,⟨Z617,(R u39 Z1763 39),Z2965,Z617⟩,⟨(R u82 Z909 82),Z2054,Z3726,(R u82 Z909 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2255,Z3981,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1230 u96 96),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z4018 u93 93)⟩,⟨(R u1 Z423 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2656,Z4135⟩,⟨Z718,(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z718⟩,⟨(R u18 Z981 18),(R u34 Z2119 34),Z3900,(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R u18 Z1299 18),Z2370,(R Z4040 u109 109)⟩,⟨(R u15 Z518 15),(R u32 Z1618 32),Z2753,(R Z4165 u121 121)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1942 98),Z3424,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u117 Z1053 117),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3923,(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2485 u111 111) u128 128),(R (R Z4062 u93 93) u121 121)⟩,⟨Z558,(R u98 Z1731 98),(R (R Z2906 u119 119) u128 128),Z558⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2016 39),Z3613,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),Z2236,(R Z3945 u93 93),(R u82 Z1120 82)⟩⟩,⟨⟨Z332,(R u32 Z1413 32),Z2597,Z4100⟩,⟨(R u15 Z622 15),Z1780,(R u62 Z2971 62),(R u15 Z622 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2058 u103 103),Z3769,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1187 32),Z2259,(R Z3986 u93 93),(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1199 32),Z2267,(R Z3998 u109 109)⟩,⟨Z394,Z1429,Z2623,(R Z4121 u121 121)⟩,⟨(R u15 Z633 15),Z1799,Z3071,(R u15 Z633 15)⟩,⟨Z948,Z2067,Z3794,Z948⟩⟩,⟨⟨(R u65 Z117 65),Z1247,(R u62 Z2332 62),Z4025⟩,⟨(R u65 Z447 65),(R u32 Z1501 32),Z2680,Z4145⟩,⟨Z723,(R u39 Z1854 39),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z723⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),(R Z3908 u109 109),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1325 82),Z2448,(R Z4047 u121 121)⟩,⟨(R u15 Z529 15),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R u117 Z2783 117),(R u15 Z529 15)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u39 Z1959 39),Z3496,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1082 18),(R (R Z2219 u111 111) u123 123),(R Z3930 u109 109),(R u18 Z1082 18)⟩⟩,⟨⟨Z293,(R (R Z1392 u95 95) u123 123),(R Z2538 u121 121),(R Z4084 u109 109)⟩,⟨Z600,(R u98 Z1739 98),(R Z2911 u128 128),Z600⟩,⟨(R u82 (R u65 Z862 65) 82),Z2025,Z3641,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1135,Z2243,Z3952,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1211,Z2275,Z4005⟩,⟨Z403,(R Z1442 u96 96),(R (R Z2642 u119 119) u123 123),(R Z4126 u109 109)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u34 Z1810 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z960,Z2080,Z3823,Z960⟩⟩,⟨⟨(R u65 Z128 65),Z1259,(R u62 Z2339 62),Z4030⟩,⟨Z486,(R u62 Z1510 62),Z2691,Z4149⟩,⟨(R u15 Z735 15),Z1905,Z3317,(R u15 Z735 15)⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3914,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1334 82),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4054 u93 93)⟩,⟨Z536,(R u34 (R u1 Z1669 1) 34),Z2872,Z536⟩,⟨(R u32 Z793 32),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3521,(R u32 Z793 32)⟩,⟨(R u18 Z1094 18),Z2224,Z3934,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z305 15),(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),Z4090⟩,⟨Z614,(R u39 Z1751 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z614⟩,⟨(R u82 Z901 82),Z2051,Z3670,(R u82 Z901 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2252,Z3957,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,Z2294,(R Z4012 u121 121)⟩,⟨(R u1 Z414 1),Z1455,Z2653,(R Z4131 u109 109)⟩,⟨Z707,(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),Z707⟩,⟨Z967,(R (R Z2111 u109 109) u121 121),Z3895,Z967⟩⟩,⟨⟨Z175,(R u18 Z1290 18),(R u62 Z2349 62),Z4036⟩,⟨Z512,(R u62 (R u32 Z1516 32) 62),Z2699,Z4156⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1917 34),Z3325,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1025,Z2185,Z3920,Z1025⟩⟩,⟨⟨(R u65 Z232 65),Z1355,Z2479,(R Z4058 u93 93)⟩,⟨Z547,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z547⟩,⟨Z818,Z2011,Z3553,Z818⟩,⟨(R u82 Z1113 82),Z2231,Z3941,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u32 Z1407 32),(R u98 (R u82 Z2586 82) 98),(R Z4097 u121 121)⟩,⟨Z618,(R u39 Z1764 39),(R u62 Z2966 62),Z618⟩,⟨(R u82 Z910 82),Z2055,Z3745,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2256,Z3982,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1234 u96 96),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4020⟩,⟨(R u1 Z424 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2664,Z4137⟩,⟨Z719,(R u98 Z1838 98),(R Z3123 u128 128),Z719⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),Z3901,(R u18 Z983 18)⟩⟩,⟨⟨Z186,(R u18 Z1303 18),(R (R Z2376 u109 109) u126 126),Z4041⟩,⟨(R u15 Z519 15),(R u32 Z1623 32),(R u62 Z2767 62),(R u15 Z519 15)⟩,⟨(R u15 Z781 15),(R u98 Z1943 98),Z3488,(R u15 Z781 15)⟩,⟨(R u117 Z1065 117),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3924 u93 93),(R u117 Z1065 117)⟩⟩,⟨⟨Z275,(R Z1388 u95 95),(R (R Z2486 u111 111) u128 128),(R Z4063 u93 93)⟩,⟨(R Z559 u79 79),(R u98 Z1732 98),(R (R Z2907 u119 119) u128 128),(R Z559 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2017 39),Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1126,Z2239,Z3947,Z1126⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1418,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4114 u109 109)⟩,⟨Z628,Z1781,(R u62 Z2977 62),Z628⟩,⟨Z917,(R Z2059 u103 103),Z3771,Z917⟩,⟨(R u32 Z1190 32),Z2261,Z3990,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),Z2268,Z3999⟩,⟨Z400,Z1430,Z2624,Z4122⟩,⟨(R u15 Z634 15),(R u34 Z1800 34),Z3086,(R u15 Z634 15)⟩,⟨Z950,Z2070,Z3800,Z950⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2333,Z4026⟩,⟨(R u65 Z449 65),(R u32 Z1502 32),Z2681,Z4146⟩,⟨(R u15 Z725 15),(R u39 Z1867 39),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u15 Z725 15)⟩,⟨(R u82 Z1007 82),(R u98 Z2152 98),Z3909,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),Z2453,Z4048⟩,⟨(R u15 Z530 15),(R u34 (R u1 Z1663 1) 34),Z2795,(R u15 Z530 15)⟩,⟨(R u32 (R u15 Z787 15) 32),(R u39 Z1962 39),Z3500,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u18 Z1083 18),(R (R Z2221 u111 111) u123 123),Z3931,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1393 u95 95) u123 123),Z2541,Z4086⟩,⟨Z606,(R u98 Z1740 98),Z2922,Z606⟩,⟨(R u82 (R u65 Z864 65) 82),Z2026,Z3651,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2247,Z3953,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1212,Z2281,Z4006⟩,⟨Z404,(R Z1446 u96 96),(R (R Z2646 u119 119) u123 123),(R Z4127 u109 109)⟩,⟨Z671,(R u34 Z1815 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z671⟩,⟨Z961,Z2083,Z3854,Z961⟩⟩,⟨⟨(R u65 Z129 65),Z1264,(R u62 Z2341 62),(R Z4031 u121 121)⟩,⟨Z497,(R u32 Z1512 32),Z2692,Z4150⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1906 34),Z3318,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),(R Z3915 u121 121),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1341,(R (R (R Z2460 u47 47) u64 64) u176 176),(R (R Z4055 u93 93) u109 109)⟩,⟨Z541,(R u98 (R u65 Z1689 65) 98),Z2875,Z541⟩,⟨(R u32 Z796 32),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3524,(R u32 Z796 32)⟩,⟨(R u82 Z1103 82),Z2226,Z3936,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z4092⟩,⟨Z615,(R u39 Z1752 39),(R (R (R Z2935 u59 59) u61 61) u185 185),Z615⟩,⟨(R u82 Z903 82),Z2052,Z3697,(R u82 Z903 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,(R Z3958 u121 121),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1224,(R (R (R Z2297 u47 47) u61 61) u173 173),Z4013⟩,⟨(R u1 Z417 1),Z1464,Z2654,Z4133⟩,⟨Z715,(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),Z715⟩,⟨(R u18 Z971 18),(R (R Z2115 u109 109) u121 121),Z3896,(R u18 Z971 18)⟩⟩,⟨⟨Z176,(R u18 Z1293 18),Z2351,Z4037⟩,⟨(R u15 Z513 15),(R (R (R Z1548 u93 93) u96 96) u126 126),(R u125 (R u117 Z2731 117) 125),(R Z4162 u121 121)⟩,⟨Z777,(R u34 Z1922 34),Z3327,Z777⟩,⟨(R Z1046 u53 53),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3921,(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2482 u111 111) u128 128),(R Z4059 u93 93)⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z548⟩,⟨Z821,(R u39 Z2013 39),Z3559,Z821⟩,⟨(R u82 Z1115 82),Z2233,Z3943,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u32 Z1411 32),(R u98 (R u82 Z2587 82) 98),(R Z4098 u121 121)⟩,⟨(R u15 Z620 15),Z1766,Z2968,(R u15 Z620 15)⟩,⟨(R u82 Z912 82),Z2056,Z3756,(R u82 Z912 82)⟩,⟨Z1182,Z2257,Z3983,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2329,Z4021⟩,⟨(R u1 Z426 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2665,(R Z4138 u121 121)⟩,⟨Z720,(R u98 Z1839 98),(R u62 Z3194 62),Z720⟩,⟨(R u18 Z985 18),(R u34 Z2134 34),(R Z3902 u93 93),(R u18 Z985 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),(R (R Z2380 u109 109) u126 126),Z4042⟩,⟨(R u15 Z524 15),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u62 Z2768 62),(R u15 Z524 15)⟩,⟨(R u15 Z782 15),(R u98 Z1944 98),Z3489,(R u15 Z782 15)⟩,⟨Z1076,Z2198,Z3926,Z1076⟩⟩,⟨⟨Z283,(R (R Z1389 u95 95) u123 123),(R Z2487 u128 128),Z4081⟩,⟨(R Z564 u79 79),(R u98 Z1735 98),(R Z2908 u119 119),(R Z564 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2019 39),Z3633,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,Z2240,Z3948,Z1129⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1423,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4115⟩,⟨(R u15 Z630 15),Z1792,(R u62 Z2978 62),(R u15 Z630 15)⟩,⟨Z935,(R Z2060 u103 103),Z3773,Z935⟩,⟨(R u32 Z1191 32),Z2262,Z3992,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1202 32),Z2269,Z4000⟩,⟨Z401,Z1436,Z2630,(R Z4124 u109 109)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u34 Z1801 34),Z3087,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z951,Z2076,Z3813,Z951⟩⟩,⟨⟨(R u65 Z126 65),Z1254,(R u62 Z2335 62),Z4027⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),Z2682,(R Z4147 u121 121)⟩,⟨(R u15 Z726 15),(R Z1877 u53 53),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u15 Z726 15)⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3911,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4051 u93 93)⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1666 1) 34),Z2859,(R u15 Z531 15)⟩,⟨(R u32 Z789 32),(R u39 Z1965 39),Z3505,(R u32 Z789 32)⟩,⟨(R u18 Z1087 18),(R (R Z2222 u111 111) u123 123),Z3932,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,Z1394,(R u34 (R u18 Z2551 18) 34),Z4088⟩,⟨Z612,(R u98 (R Z1745 u66 66) 98),Z2932,Z612⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,Z3663,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2249,Z3954,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1214,Z2283,Z4009⟩,⟨Z405,Z1452,Z2647,(R Z4129 u109 109)⟩,⟨(R Z694 u142 142),(R u98 Z1826 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z694 u142 142)⟩,⟨Z963,Z2086,Z3866,Z963⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1286 u93 93) u121 121),(R u62 Z2343 62),Z4032⟩,⟨Z498,(R u62 (R u32 Z1513 32) 62),Z2696,Z4154⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 Z1910 34),Z3319,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1021,(R u98 Z2163 98),Z3916,Z1021⟩⟩,⟨⟨(R u65 Z227 65),Z1344,Z2474,(R Z4056 u93 93)⟩,⟨Z542,(R u98 (R u65 Z1692 65) 98),Z2878,Z542⟩,⟨Z814,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3545,Z814⟩,⟨(R u82 Z1107 82),Z2228,(R Z3937 u121 121),(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u32 Z1401 32),(R u98 (R u82 Z2577 82) 98),Z4095⟩,⟨Z616,Z1754,(R (R (R Z2938 u59 59) u61 61) u185 185),Z616⟩,⟨(R u82 Z907 82),Z2053,Z3725,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2254,Z3959,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1227,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4014⟩,⟨(R u1 Z420 1),(R (R Z1468 u31 31) u157 157),Z2655,Z4134⟩,⟨Z716,(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),Z716⟩,⟨(R u18 Z972 18),Z2117,Z3899,(R u18 Z972 18)⟩⟩,⟨⟨Z184,(R u18 Z1296 18),Z2368,Z4039⟩,⟨(R u15 Z517 15),(R u32 Z1617 32),(R (R u117 Z2749 117) u119 119),Z4163⟩,⟨(R u15 Z778 15),(R u98 Z1936 98),Z3328,(R u15 Z778 15)⟩,⟨(R Z1048 u53 53),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3922,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2484 u111 111) u128 128),(R Z4061 u93 93)⟩,⟨Z554,(R u98 Z1730 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z554⟩,⟨(R (R Z828 u79 79) u96 96),(R u39 Z2014 39),Z3582,(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1119 82),Z2235,Z3944,(R u82 Z1119 82)⟩⟩,⟨⟨Z329,(R u32 Z1412 32),Z2594,Z4099⟩,⟨(R u15 Z621 15),Z1770,Z2969,(R u15 Z621 15)⟩,⟨(R u82 Z914 82),Z2057,Z3765,(R u82 Z914 82)⟩,⟨(R u32 Z1184 32),Z2258,(R Z3985 u93 93),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,Z2330,Z4023⟩,⟨(R u65 Z437 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2670,Z4139⟩,⟨Z721,Z1850,(R u62 Z3196 62),Z721⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3905,(R u82 Z998 82)⟩⟩,⟨⟨Z194,(R u82 Z1319 82),Z2435,Z4043⟩,⟨(R u15 Z525 15),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z2776 u53 53),(R u15 Z525 15)⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1948 98),Z3491,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1077 18),(R (R Z2217 u111 111) u123 123),Z3927,(R u18 Z1077 18)⟩⟩,⟨⟨Z287,(R (R Z1390 u95 95) u123 123),Z2488,Z4082⟩,⟨Z565,(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z565⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2020 39),Z3635,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1130,Z2241,Z3950,Z1130⟩⟩,⟨⟨(R Z378 u136 136),Z1424,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4116⟩,⟨(R u15 Z631 15),(R Z1794 u103 103),Z3007,(R u15 Z631 15)⟩,⟨Z938,Z2064,Z3774,Z938⟩,⟨(R u32 Z1196 32),Z2265,Z3996,(R u32 Z1196 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
