import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610018867) (lf 136903762043081) (lf 3359067)) (node (lf 10134659219) (lf 101717107875993) (lf 1908841) (lf 133050571571216)) (node (lf 1269903) (lf 13490512009) (lf 16443662547) (lf 128657893703776)) (node (lf 129204361732267) (lf 50033618214931) (lf 3375389) (lf 129204361732267))) (node (node (lf 11208417415) (lf 1089971177462849682) (lf 14698569883) (lf 3457383)) (node (lf 1237015) (lf 1414162721943142426) (lf 136905372803273) (lf 102265050841116)) (node (lf 12081004712) (lf 128656552321162) (lf 136355885252788) (lf 1966192)) (node (lf 7315267629) (lf 6241853525) (lf 3408175) (lf 7315267629))) (node (node (lf 13624270987) (lf 16443220149) (lf 6510338135) (lf 3391859)) (node (lf 14429642887) (lf 4094107697) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 127005338427527) (lf 14832738445) (lf 1121530463204868280) (lf 127005338427527)) (node (lf 1360113478899384334) (lf 12617996333166656897094) (lf 3359035) (lf 1360113478899384334))) (node (node (lf 11745222795) (lf 101167352037526) (lf 194621209395299) (lf 3408255)) (node (lf 50031738707979) (lf 56630687883271) (lf 13577380161132188794928) (lf 119861129461846)) (node (lf 11879653513) (lf 62128917192781) (lf 3162371) (lf 11879653513)) (node (lf 62125695688721) (lf 66526963769431) (lf 3293509) (lf 62125695688721)))) (node (node (node (lf 9799024774) (lf 63225878470707) (lf 136904298930377) (lf 3490139)) (node (lf 12013723795) (lf 136901614182553) (lf 66527500755017) (lf 100065759117336)) (node (lf 1286289) (lf 15638143177) (lf 16309313715) (lf 1835104)) (node (lf 129204361715851) (lf 120410953392339) (lf 3178789) (lf 129204361715851))) (node (node (lf 9740205152083657170950) (lf 7852171315) (lf 53332555817045) (lf 3309929)) (node (lf 47832446984211) (lf 12550824107) (lf 1117024664621220008) (lf 128653330300956)) (node (lf 56628540203047) (lf 7315497035) (lf 13872528070710125199448) (lf 56628540203047)) (node (lf 15906218155) (lf 14832804051) (lf 3522863) (lf 15906218155))) (node (node (lf 1155085) (lf 30239992635415) (lf 778327) (lf 3539315)) (node (lf 1253401) (lf 175930450870320) (lf 1639370194860736556) (lf 131953610063926)) (node (lf 1035927981128999046) (lf 6375956551) (lf 1925339) (lf 1035927981128999046)) (node (lf 97318524477583) (lf 119311441748167) (lf 3522875) (lf 97318524477583))) (node (node (lf 10035389090457605750796) (lf 3825655849) (lf 16242262243) (lf 3539327)) (node (lf 14698127515) (lf 117661167575174) (lf 132506789224625) (lf 131955757547606)) (node (lf 32438747504683) (lf 132505178579089) (lf 3350935) (lf 32438747504683)) (node (lf 7583703081) (lf 66526963769429) (lf 3408207) (lf 7583703081)))) (node (node (node (lf 4764852231) (lf 11289920813158069854226) (lf 1794139) (lf 3375457)) (node (lf 14161436819) (lf 1116994424494424216) (lf 13282160193960348811304) (lf 123155503644696)) (node (lf 1843345) (lf 7181393995) (lf 66528306159701) (lf 136354877866086)) (node (lf 1053944578930204810) (lf 120410953375891) (lf 3309861) (lf 1053944578930204810))) (node (node (lf 2885804043) (lf 93091568025198314593337364) (lf 123709890978005) (lf 3178861)) (node (lf 10268893319) (lf 4094124085) (lf 1630362445917470762) (lf 1277980)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 136905641238745) (lf 10847144907794660253702)) (node (lf 15906349229) (lf 16443449557) (lf 3391797) (lf 15906349229))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 12987084341976450662480) (lf 3375481)) (node (lf 10330573028832560988168) (lf 1745097) (lf 132507057627309) (lf 119859250413626)) (node (lf 7046766631) (lf 1504253957957533710) (lf 1056863) (lf 7046766631)) (node (lf 96768768688270) (lf 118761685926086) (lf 3440961) (lf 96768768688270))) (node (node (lf 14026940559) (lf 3825639449) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 14698111115) (lf 7047028807) (lf 132506722107568) (lf 123159932829786)) (node (lf 58827831894059) (lf 1008921229187940496) (lf 3514795) (lf 58827831894059)) (node (lf 132503030849709) (lf 53332287234073) (lf 3539279) (lf 132503030849709)))) (node (node (node (lf 13355786375) (lf 102816485367955) (lf 12765570287955624935450) (lf 3162467)) (node (lf 810733705035423890) (lf 32439015923739) (lf 132506789404873) (lf 133051108442136)) (node (lf 160532187676712) (lf 12175328519691929477130) (lf 136905641320629) (lf 136355146301546)) (node (lf 3020251149) (lf 1089988771796639890) (lf 3162411) (lf 3020251149))) (node (node (lf 10403029131) (lf 12685090997) (lf 1008927827197329564) (lf 3375473)) (node (lf 12282159251) (lf 103916399665309) (lf 130307900334251) (lf 136351119769646)) (node (lf 100616656707719) (lf 13758980237) (lf 136905574121688) (lf 100616656707719)) (node (lf 26941189349391) (lf 9003002018649834406036) (lf 3473719) (lf 26941189349391))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 123709823844560) (lf 3219847)) (node (lf 14564139161) (lf 5839069255) (lf 62129722695729) (lf 131953878499386)) (node (lf 11879653543) (lf 6510223433) (lf 1056889) (lf 11879653543)) (node (lf 3288719405) (lf 118211594469526) (lf 3547567) (lf 3288719405))) (node (node (lf 1812127763) (lf 8120639513) (lf 127558852821190) (lf 123154966773776)) (node (lf 10478164998020038606860) (lf 5973286921) (lf 1666395641519816754) (lf 133055537627226)) (node (lf 10994736874783114616842) (lf 63227757764691) (lf 3490065) (lf 10994736874783114616842)) (node (lf 132503030800529) (lf 136903762043093) (lf 3424599) (lf 132503030800529))))) (node (node (node (node (lf 1138823) (lf 63225878454323) (lf 136903762043033) (lf 3391835)) (node (lf 12013707411) (lf 136901614297257) (lf 66528037642343) (lf 136349106503696)) (node (lf 1237135) (lf 14564335817) (lf 16443662515) (lf 131956428636256)) (node (lf 102815948431499) (lf 63227757748243) (lf 3391773) (lf 102815948431499))) (node (node (lf 13355901063) (lf 1089973376486105234) (lf 14698504347) (lf 3506535)) (node (lf 47830433718291) (lf 12685107379) (lf 136905372803241) (lf 117658213859356)) (node (lf 1368103) (lf 1679437) (lf 2039929) (lf 136355683172466)) (node (lf 7315365933) (lf 5973385237) (lf 3440943) (lf 7315365933))) (node (node (lf 11476885643) (lf 9002857885867424759956) (lf 794719) (lf 3424627)) (node (lf 14429905047) (lf 175925887434800) (lf 1941613) (lf 123157516910646)) (node (lf 127005875298439) (lf 15906480269) (lf 1990891) (lf 127005875298439)) (node (lf 1360112928808026126) (lf 12617996333166656897046) (lf 3391803) (lf 1360112928808026126))) (node (node (lf 11745222791) (lf 100617260679318) (lf 133606435250403) (lf 3441023)) (node (lf 10537361555) (lf 127008023060679) (lf 13577380161131920359472) (lf 123159664394326)) (node (lf 15637815465) (lf 62128917192777) (lf 3187075) (lf 15637815465)) (node (lf 3288702993) (lf 53332287348761) (lf 3342661) (lf 3288702993)))) (node (node (node (lf 2617319431) (lf 63225610002451) (lf 136904298930329) (lf 3539291)) (node (lf 14161207443) (lf 833265998702641304) (lf 66527500754985) (lf 102264782405656)) (node (lf 1843357) (lf 1663051) (lf 16309182643) (lf 128658296356966)) (node (lf 837765199746654346) (lf 133605092925651) (lf 3195173) (lf 837765199746654346))) (node (node (lf 900812294115631238) (lf 4094107701) (lf 53332555817037) (lf 3342697)) (node (lf 47832446984199) (lf 12550758555) (lf 1925227) (lf 131951865233436)) (node (lf 56628003266567) (lf 6241787981) (lf 13872528070710125199416) (lf 56628003266567)) (node (lf 12685025453) (lf 16443416787) (lf 3211569) (lf 12685025453))) (node (node (lf 95117487743115) (lf 1396146674501828646) (lf 1843297) (lf 3277173)) (node (lf 48929945346069) (lf 175930450837552) (lf 1639371844329504812) (lf 136351656640566)) (node (lf 1035927981531652230) (lf 1504253957957566534) (lf 1925307) (lf 1035927981531652230)) (node (lf 96218744414351) (lf 119311441748119) (lf 3350935) (lf 96218744414351))) (node (node (lf 10035389090457605750792) (lf 3825655833) (lf 1892455) (lf 83572547584016)) (node (lf 12550627475) (lf 126457260597382) (lf 132506990739664) (lf 133055269191766)) (node (lf 58827026571307) (lf 132506252353737) (lf 3416479) (lf 58827026571307)) (node (lf 7583703057) (lf 53332287332377) (lf 3440975) (lf 7583703057)))) (node (node (node (lf 2617434119) (lf 102816619602099) (lf 51133398212635) (lf 3490145)) (node (lf 7748434236364146507923) (lf 1531963) (lf 13282196222757367775272) (lf 126454038577176)) (node (lf 10537345169) (lf 6107521035) (lf 66528306159669) (lf 1884262)) (node (lf 1417261) (lf 133605092909203) (lf 3326245) (lf 1417261))) (node (node (lf 5033287691) (lf 12416622771) (lf 123709890977997) (lf 3244397)) (node (lf 12282175639) (lf 4094124077) (lf 1630362445917274154) (lf 100067235512366)) (node (lf 10847144912192706764806) (lf 14027432139) (lf 136905641238713) (lf 10847144912192706764806)) (node (lf 15906218125) (lf 14564368533) (lf 3359031) (lf 15906218125))) (node (node (lf 1140973575) (lf 101717107957927) (lf 15101305049) (lf 3424633)) (node (lf 12416393367) (lf 1745101) (lf 131957302050988) (lf 123157785346106)) (node (lf 3825606697) (lf 1504253957554880526) (lf 25636634718) (lf 3825606697)) (node (lf 96768768655502) (lf 118761685926038) (lf 3473729) (lf 96768768655502))) (node (node (lf 11879456909) (lf 8120639541) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 14698373275) (lf 5973352521) (lf 1085497268139327664) (lf 126458467762266)) (node (lf 58827026554891) (lf 1080978823225868432) (lf 3547567) (lf 58827026554891)) (node (lf 132503030849705) (lf 66526963769369) (lf 3162451) (lf 132503030849705)))) (node (node (node (lf 10134610055) (lf 102816619585683) (lf 12765570287405265141786) (lf 3309923)) (node (lf 954848893111279762) (lf 1414163272303001642) (lf 132506789404841) (lf 136349643374616)) (node (lf 1417385) (lf 120410282221707) (lf 136905641074869) (lf 1917034)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3244331) (lf 7315234859))) (node (node (lf 11476770955) (lf 12416622741) (lf 1008927827197264028) (lf 3457393)) (node (lf 14429642899) (lf 103916399599773) (lf 15906726059) (lf 1425454)) (node (lf 127005875314855) (lf 14832771277) (lf 136905574121656) (lf 127005875314855)) (node (lf 26941189316623) (lf 1761367) (lf 3522871) (lf 26941189316623))) (node (node (lf 9731956871) (lf 828762948696850582) (lf 1859683) (lf 3416479)) (node (lf 1269787) (lf 6912925767) (lf 62129454063665) (lf 133053390143546)) (node (lf 12416524455) (lf 7584096337) (lf 8657969249) (lf 12416524455)) (node (lf 3288719401) (lf 1777753) (lf 3178821) (lf 3288719401))) (node (node (lf 5570224147) (lf 94300641405253634983526424) (lf 127558852821158) (lf 126453501706256)) (node (lf 10537361549) (lf 14027399367) (lf 1666395641519685682) (lf 136354072559706)) (node (lf 10994736881380184383498) (lf 63228026200147) (lf 3522833) (lf 10994736881380184383498)) (node (lf 797232803100295312) (lf 123709622509769) (lf 3473751) (lf 797232803100295312))))) (node (node (node (node (lf 1204359) (lf 63225475784723) (lf 136904298930389) (lf 3440987)) (node (lf 14161191059) (lf 136901614297241) (lf 62129454243913) (lf 1179664)) (node (lf 10335993998) (lf 15638077641) (lf 134706483716307) (lf 133055940280416)) (node (lf 102816082649227) (lf 63228026183699) (lf 3490077) (lf 102816082649227))) (node (node (lf 13356032135) (lf 3825639475) (lf 990912328639266970) (lf 3539303)) (node (lf 47830433718279) (lf 12685107371) (lf 1080992019110232232) (lf 123155772080156)) (node (lf 56628003282983) (lf 5436448843) (lf 66528306077785) (lf 1982578)) (node (lf 11879686315) (lf 7852499029) (lf 3457327) (lf 11879686315))) (node (node (lf 13624500363) (lf 1499191) (lf 6376087639) (lf 3473779)) (node (lf 118209782145159) (lf 1441222253529727024) (lf 62129722712141) (lf 126456051843126)) (node (lf 819750800968704134) (lf 8707854109071898132620) (lf 1990875) (lf 819750800968704134)) (node (lf 97318524510375) (lf 12617996333166656798742) (lf 3473723) (lf 97318524510375))) (node (node (lf 783705509597364358) (lf 1515577) (lf 15705358563) (lf 3473791)) (node (lf 10537361547) (lf 127008023044231) (lf 132507057856721) (lf 126458199326806)) (node (lf 15637881001) (lf 62128917192721) (lf 3293443) (lf 15637881001)) (node (lf 7583703085) (lf 48934106505241) (lf 3162443) (lf 7583703085)))) (node (node (node (lf 1543626759) (lf 63225878437907) (lf 8265118743802991411352) (lf 3244381)) (node (lf 12013756563) (lf 1116994424628740248) (lf 66528037642313) (lf 117657945423896)) (node (lf 1253521) (lf 6107537483) (lf 1099011914909499570) (lf 131956831289446)) (node (lf 1053944579064430763) (lf 118211795902611) (lf 3227941) (lf 1053944579064430763))) (node (node (lf 900812294652502150) (lf 3825639445) (lf 53332555816989) (lf 3391851)) (node (lf 10256632912558071889926) (lf 846779546229620890) (lf 59930564976683) (lf 133051376877596)) (node (lf 56628540137479) (lf 7315529805) (lf 13872528070710125068344) (lf 56628540137479)) (node (lf 11879686285) (lf 14295916693) (lf 3162419) (lf 11879686285))) (node (node (lf 95118293049483) (lf 1396146674501828630) (lf 12987084341976450695256) (lf 3342709)) (node (lf 48929945346057) (lf 178126521466952) (lf 132507057873101) (lf 1490998)) (node (lf 3288670247) (lf 1504246260973486094) (lf 1794235) (lf 3288670247)) (node (lf 792729753094504590) (lf 119311441649815) (lf 3375425) (lf 792729753094504590))) (node (node (lf 114908697059465) (lf 8120639543) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 14698111123) (lf 1646665) (lf 132506990739632) (lf 136353804124246)) (node (lf 58827831877675) (lf 132505178546321) (lf 3449251) (lf 58827831877675)) (node (lf 91882494582086001678942224) (lf 66526426865689) (lf 3457359) (lf 91882494582086001678942224)))) (node (node (node (lf 4764917767) (lf 100617462112403) (lf 12765570287955625001034) (lf 3514795)) (node (lf 29139004497941) (lf 33539064487979) (lf 13282196226605859799080) (lf 128653061865496)) (node (lf 15100747921) (lf 7181262859) (lf 1675405039931916340) (lf 131957099724906)) (node (lf 3288703019) (lf 1089990970954121427) (lf 3162407) (lf 3288703019))) (node (node (lf 2885902347) (lf 12685058227) (lf 123709890928797) (lf 3342701)) (node (lf 14429659287) (lf 4094124061) (lf 1630361895557480490) (lf 117659421818926)) (node (lf 100617059377319) (lf 14832738507) (lf 136905641107641) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 3408183) (lf 8707709976289488486540))) (node (node (lf 3154255887) (lf 101717107957911) (lf 15101305041) (lf 3449251)) (node (lf 14563877015) (lf 14228750536) (lf 130307833036972) (lf 126456320278586)) (node (lf 7046832169) (lf 1712209) (lf 8658034801) (lf 7046832169)) (node (lf 96218677297294) (lf 972895731106496662) (lf 3506497) (lf 96218677297294))) (node (node (lf 7674638247921714299016) (lf 3825541145) (lf 128108608643271) (lf 117657408552976)) (node (lf 8043618171440365453450) (lf 7047094345) (lf 1990771) (lf 128657491050586)) (node (lf 58827831861259) (lf 1728595) (lf 3383707) (lf 58827831861259)) (node (lf 132503030849681) (lf 66526426767385) (lf 3359063) (lf 132503030849681)))) (node (node (node (lf 11208351879) (lf 133603213631667) (lf 14832853203) (lf 3408231)) (node (lf 954862087250813074) (lf 1414163272303001626) (lf 136904835915977) (lf 1245208)) (node (lf 1482921) (lf 128657491853515) (lf 136355885498580) (lf 133057014022256)) (node (lf 4094042157) (lf 1744981) (lf 3309867) (lf 4094042157))) (node (node (lf 10403045515) (lf 16443187381) (lf 995415378645057692) (lf 3482023)) (node (lf 118209782145171) (lf 103916332548252) (lf 130307900137643) (lf 102266795671606)) (node (lf 100617059360903) (lf 15906513101) (lf 136905573990584) (lf 100617059360903)) (node (lf 1360113478899417126) (lf 48934106587159) (lf 3211577) (lf 1360113478899417126))) (node (node (lf 96216999387271) (lf 101167352135846) (lf 63229100089443) (lf 3359103)) (node (lf 50031738724379) (lf 5839052807) (lf 13577380161132188991568) (lf 136351925076026)) (node (lf 15637749927) (lf 6510223377) (lf 1056881) (lf 15637749927)) (node (lf 3288719377) (lf 53332287348821) (lf 3227973) (lf 3288719377))) (node (node (lf 3422773267) (lf 101717107974297) (lf 127558852591782) (lf 128652524994576)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 1666395090623021106) (lf 1785946)) (node (lf 102816082665643) (lf 63227623530515) (lf 3162391) (lf 102816082665643)) (node (lf 1080961228892078224) (lf 136904298930391) (lf 3490135) (lf 1080961228892078224))))) (node (node (node (node (lf 1204363) (lf 32439284424723) (lf 136903762026649) (lf 3473755)) (node (lf 10403111059) (lf 136901614280857) (lf 62129454243881) (lf 85772107743256)) (node (lf 1286297) (lf 14027399305) (lf 134706483585203) (lf 136354475212896)) (node (lf 129205167055019) (lf 12470404365078758055954) (lf 3522845) (lf 129205167055019))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 1810525) (lf 3211625)) (node (lf 47832447000599) (lf 102816351084699) (lf 1117020816129196200) (lf 126454307012636)) (node (lf 56628540153895) (lf 6241755211) (lf 66527500640313) (lf 2031736)) (node (lf 12684992683) (lf 14564368595) (lf 3506479) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 31339772796967) (lf 778331) (lf 3506547)) (node (lf 7896026202252887867526) (lf 175930450870328) (lf 62129722712109) (lf 128655075131446)) (node (lf 1035923583082487942) (lf 5436399631) (lf 1990843) (lf 1035923583082487942)) (node (lf 97318524510351) (lf 12617996332616565440534) (lf 3506491) (lf 97318524510351))) (node (node (lf 44531361898505) (lf 3825655861) (lf 16242229475) (lf 3506559)) (node (lf 12550643867) (lf 126458200129735) (lf 132507057856689) (lf 128657222615126)) (node (lf 1400875) (lf 132506252353741) (lf 3326211) (lf 1400875)) (node (lf 3288670225) (lf 66526426882073) (lf 3359055) (lf 3288670225)))) (node (node (node (lf 2617368583) (lf 11289668611578937106450) (lf 9150593986187708924056) (lf 3318163)) (node (lf 14161240211) (lf 1116994424628641944) (lf 66528037642281) (lf 119856968712216)) (node (lf 1843353) (lf 7181279307) (lf 2007157) (lf 133056342933606)) (node (lf 1053937981860438154) (lf 133605361377491) (lf 3260709) (lf 1053937981860438154))) (node (node (lf 1138699) (lf 7852236853) (lf 12839352759550854397980) (lf 3457387)) (node (lf 10268893331) (lf 1548349) (lf 1630362445917470794) (lf 136349911810076)) (node (lf 10846928735012546469894) (lf 5436448781) (lf 13872528070709319761976) (lf 10846928735012546469894)) (node (lf 15906250925) (lf 14832836821) (lf 3326259) (lf 15906250925))) (node (node (lf 774704907479523466) (lf 1396146674501730326) (lf 12987084341976450695248) (lf 3252619)) (node (lf 48932092846089) (lf 1679561) (lf 132507057873069) (lf 117660227125306)) (node (lf 3825541159) (lf 1504253957957566478) (lf 133056612221114) (lf 3825541159)) (node (lf 96768768688294) (lf 118211661586583) (lf 3408193) (lf 96768768688294))) (node (node (lf 11879456911) (lf 66524279136281) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 12550627467) (lf 5436416071) (lf 132506990543024) (lf 1753174)) (node (lf 32438747488267) (lf 132506252353681) (lf 3482023) (lf 32438747488267)) (node (lf 97318524526737) (lf 66526963769417) (lf 3490127) (lf 97318524526737)))) (node (node (node (lf 9597689991) (lf 133602945179827) (lf 12765570287955625000986) (lf 3539297)) (node (lf 99516339658901) (lf 33539064422427) (lf 136905372803303) (lf 131951596797976)) (node (lf 123155772539024) (lf 58829979607051) (lf 136905641320661) (lf 133056611369066)) (node (lf 4094009387) (lf 981902380739747986) (lf 3326247) (lf 4094009387))) (node (node (lf 9597722763) (lf 16443154611) (lf 123709890863261) (lf 3285391)) (node (lf 118209782161559) (lf 4094074909) (lf 15906726115) (lf 131953073193006)) (node (lf 127005338443943) (lf 15906480331) (lf 136904835801273) (lf 127005338443943)) (node (lf 1433647) (lf 16443416725) (lf 3424567) (lf 1433647))) (node (node (lf 9731956875) (lf 101717107859607) (lf 15101272273) (lf 3187075)) (node (lf 119309428007061) (lf 1630279) (lf 1974385) (lf 128655343566906)) (node (lf 7046897705) (lf 6510223437) (lf 8658034785) (lf 7046897705)) (node (lf 1450033) (lf 118761685827734) (lf 3522881) (lf 1450033))) (node (node (lf 1204243) (lf 8120639529) (lf 128108608413863) (lf 119856431841296)) (node (lf 10478164998020038606868) (lf 7047159881) (lf 1666395641519816786) (lf 131956025983066)) (node (lf 10994520702001000833034) (lf 50033618231379) (lf 3293449) (lf 10994520702001000833034)) (node (lf 132503030833297) (lf 123709622509781) (lf 3408215) (lf 132503030833297)))) (node (node (node (lf 13355835527) (lf 133602945163411) (lf 14698569931) (lf 3424615)) (node (lf 954862087519273109) (lf 1414163272302936090) (lf 136904835915945) (lf 100066027552796)) (node (lf 1482925) (lf 119860459298954) (lf 134706416484532) (lf 136355548954736)) (node (lf 3288702989) (lf 7852433491) (lf 3359023) (lf 3288702989))) (node (node (lf 11476787339) (lf 12685058197) (lf 6510338139) (lf 3359091)) (node (lf 12282159239) (lf 103916332482716) (lf 15772442795) (lf 117659958689846)) (node (lf 127005875364007) (lf 15906611405) (lf 136904768684216) (lf 127005875364007)) (node (lf 1360113478899417102) (lf 48934106488855) (lf 3326265) (lf 1360113478899417102))) (node (node (lf 11745239183) (lf 101167352135830) (lf 194620672491619) (lf 3383707)) (node (lf 50031738707987) (lf 6912794631) (lf 13577380161132188991536) (lf 1523770)) (node (lf 12416589993) (lf 7583965201) (lf 1056865) (lf 12416589993)) (node (lf 7583703087) (lf 53332287348809) (lf 3260741) (lf 7583703087))) (node (node (lf 5570453523) (lf 136901614297269) (lf 127008761233574) (lf 131951059927056)) (node (lf 1269911) (lf 15638012103) (lf 16443662563) (lf 126458870415456)) (node (lf 96218878664843) (lf 63228026216531) (lf 3522841) (lf 96218878664843)) (node (lf 1466419) (lf 123709622509721) (lf 3539287) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ba394c38f07a1 0xd2a337c1eb03be 0x168a395c35b0886 0x197c2e6472d8caa) (w 0x1c0c1f986968e5f 0x15cc2eb47318e3e 0x194e32a86528baf 0x7ac16547338ba2)) (q (w 0x167e32f859e8e6b 0x154a39bc4830a51 0x19722bac5750cba 0x154c30887398cbe) (w 0x170239ec4510e77 0x15bc31045c18cbe 0x19423a0c4730e7f 0x1d0e2a987398e72))) (q (q (w 0x12a23a2c26504bd 0x197c31c474782ba 0x154c271865d0e93 0x1d3632786328e97) (w 0x17723a7c4c90b1a 0x132616684c90e9a 0x7522bcc6150af1 0x4a40de4187830e)) (q (w 0x1d460ef82ca8e9b 0x1d4e37b842d0d55 0x19a23aac6670aa5 0x1aaa3abc5530ae6) (w 0x5c40df4759856a 0x149e29384e28eb7 0x184431c82cb08a2 0x195c2d6475d8b9a)))) (q (q (q (w 0x84608c82110b12 0x92a2d6c0c30209 0x11dc253475f84da 0x8f4290476185fe) (w 0x13c419e84ec8a43 0xbec18183d68ec7 0x1d9e17d82ea8ecb 0x13b23b4c5c10b99)) (q (w 0x4fc23d476b892e 0x1dbe201853e8edb 0x1aec3b8c0610011 0x184e30a86128ee7) (w 0x18f42f647758baa 0x17be30a85ee8bdb 0x15b42db45a78b4e 0x180632f86008eef))) (q (q (w 0x15c630485710b8d 0x164c16685690bc5 0x198e33185528ef3 0x1b823abc7570b75) (w 0x16923bdc4470892 0x174c0e0877d8ade 0x173432f85b28eff 0x17e632a85f88b67)) (q (w 0x19922fac65f0be9 0x16962a985a50c7a 0x15cc2d447818382 0x98a3c1c1c10b53) (w 0x17d43084785827e 0x1e26201853c8f0f 0x1e2e361826d0e0d 0x4642de86590b15))))) (q (q (q (q (w 0x1e362ed82cc8b7b 0x15a608c85690b25 0x8b6166822d0bc6 0x4122c9c7750591) (w 0xe441e9478f81e6 0x1e4e07580088f23 0x184082479581de 0x4623ccc0ef0f2f)) (q (w 0x1dfc164474f8e9e 0x1e6e07680088eff 0x18443cec65f0bcd 0x180e32d86028f3f) (w 0x1e8e20b87a18bee 0x1e9638984970e41 0x1e9e37484970dc9 0x1ea609b849b08f9))) (q (q (w 0x11c43d5c73f0bf5 0x16de39685b68f5b 0x752396c6550bd5 0xdfc37947af827e) (w 0xad435847b18e1e 0xb24397865c8f67 0x120c238465d8aa6 0x16f62de827a8e5f)) (q (w 0x13c23dac45d0e01 0xe341e947b78ece 0x13b418284a68f73 0x185433347bb89de) (w 0x1ef610d825e8ccf 0x1efe181830909e1 0xa323e0c56f0c75 0xb2a146c28f023a)))) (q (q (q (w 0x1954321428f83ba 0x18fe32f863e8c87 0x14ba32fc15f03f5 0x1da414e47c38ca2) (w 0x1f1e32b85608f8b 0x1f2608c80010b12 0x14b23e5c16b02e6 0xfcc29647cd8a22)) (q (w 0x1f4632d86408f9f 0x1906320865b0c39 0x15862b185610001 0x1a6a2b1c1a50321) (w 0xa7a3e9c26b04da 0x5c435c47698ed2 0x110c38446b98dba 0x15ce2b985c88fab))) (q (q (w 0x412137c26f0f9d 0x4a423945c98142 0x1f5e2b785b88f9f 0x179a3ecc26d0595) (w 0x15bc2e945e78e92 0x16cc126456f8c76 0x18f431745b3858e 0x69c0d581d08c5f)) (q (w 0x18ee0ac81d0834f 0xa72310c7d70c41 0x196c316463d8412 0x12d22dac5b50e93) (w 0x15cc14d47d788ba 0x1f760eb84f08fb7 0x11b22f9c6570be5 0x195c2f247df8902)))))) (q (q (q (q (q (w 0x1cd62a887348bcb 0x1ade35b81dd0cfd 0x1ada3f0c1b703be 0x17d431c466f8cde) (w 0x12d41a484728beb 0x15ac2b6862d0c3e 0x5c40e185a10b46 0x1084082434988ba)) (q (w 0x15b632a861e8ad7 0xf622d0c43305a9 0xb522d1c021004a 0x3b4082462d875e) (w 0xfdc1fd82d48cab 0x93c2db81bc87ef 0x1ade20482d48b6f 0xa423f1c1ff04c5))) (q (q (w 0x8f428f47e58236 0x16823f3c5390a7e 0x10741e947e98862 0x11c4310824e8fd7) (w 0x994240853e8c43 0x14f40b284a48fdb 0x58c29f47ef8a72 0x7540bf81fd02be)) (q (w 0x6240ea47f183a6 0x1fd631784b28fe7 0x17143fbc77d037d 0x97c0ad81468b8b) (w 0x176a3fdc2630ff3 0x176e16680010f8e 0x98a3e3c36b05a9 0x1de408c47fd843a)))) (q (q (q (w 0x1ffe17e82e88ef3 0x10ea2c9c5930899 0xf4a21cc43905a6 0x59429e443b871e) (w 0x85412f48018a72 0x154c39c852c9007 0x201639d844c8e73 0x154c20a86030cc1)) (q (w 0xc3418985da900f 0xc1417d847c9013 0x20361fe83d29017 0x13f2407c33f09a9) (w 0xb2408c4b50532 0x13c200cc0190602 0x1e1c2284301892e 0xddc2ed4787878a))) (q (q (w 0x120427843778702 0xb2c29781d71027 0x101435b481584f2 0x1f1e1b387c68d6f) (w 0x13c427581af101d 0x18ee31d81d4902f 0x93240cc35b089d 0x19942a947578eae)) (q (w 0x4ec24d847a8ccb 0x20761ac84509037 0x51a40fc4271009 0x199c2fe482182b2) (w 0x19842a946678aa6 0x178e2f182cc8cc3 0x17f2272c4e50a71 0x15cc33445fd8c2a))))) (q (q (q (q (w 0xf42150c5530542 0x17642dd482385d6 0xf4401183d28b77 0x209e142853c904b) (w 0x14fa411c8251045 0xff422c48258506 0x1cde3a187369053 0x97412f8021028d)) (q (w 0x20ae16d83c08e87 0x20b619f833d08b1 0x97a417c48308d9 0x56c29f48318116) (w 0x11ea419c49f08f6 0x177416648358276 0x11ec01282e88bbb 0x1d1c23f483788f2))) (q (q (w 0x196c330474788f2 0x20e614f85c38b86 0x208a41dc4970a71 0x574252483d87fa) (w 0xb32420c53f107f 0x68426445e18bc2 0x11cc0a884949087 0x1854304415188da)) (q (w 0x170e2e1829c8c13 0x113a30fc72d0c3d 0xb6c1a5472d8e76 0x1cae16d872a8e77) (w 0x412422c49709d5 0xb5c1a8484780ca 0x212e13582ca9093 0x1fca137c55704dd)))) (q (q (q (w 0x11043c347f380c2 0x164e2af85928f0f 0x1fc23aec5590eb9 0x159400047f180c2) (w 0x62b380008acb 0x4622b3c5890231 0x163408c45898b16 0x16362c781188b17)) (q (w 0x8c208cc5910231 0x177c16642318b62 0x154e3348552859b 0x8c22c1c65b0b05) (w 0x18542c242318cb6 0x15ee2ec857a8b0b 0x161a2bfc5d90afd 0x195c30c45878bb2))) (q (q (w 0x15f632b857c8b1f 0x16622c8c6570b29 0x19642c445958cae 0x162e327858a8b13) (w 0x16322ccc64f0bb9 0x18dc166458d8c6e 0x15de3078576859b 0x17822b2c60f0ac9)) (q (w 0x172c2cb45b18c1e 0x16be2e585ae8b2f 0x22dfc5cb0b7d 0x5743b040018b96) (w 0x17663d5846c8b97 0x98a2eec3110e75 0xc4420d45df803a 0x183e15a82c68bc3))))))) (q (q (q (q (q (q (w 0x13ba30ac311100d 0x122c3bc4619867e 0x2fc41044898912 0x1fea245c25f04ba) (w 0x173231bc0050116 0x1e8420d464f8aea 0x13c40d784d48caf 0x145c41d465989d6)) (q (w 0x19a604583968cb7 0x14ba39dc64f0595 0x75c24082cb0e66 0x1382399c4ef09d6) (w 0x1407a476186be 0x87c05c825e8f57 0x208624b8816900f 0xf62426c1ff0e89))) (q (q (w 0x101432d484f85ca 0x13dc32185ea90a3 0x14c16f835090a7 0x21562eb82c680a7) (w 0x11b420a86090c45 0xb1a42bc31105b6 0x29c1e148598c9e 0x217600e800890b7)) (q (w 0x124242fc50f09ed 0x17ea248c5890c4e 0x11741e084af0c5e 0x189e1bf831105b6) (w 0x20da430c37308b1 0xdd41e94863892e 0x994287853c90cb 0xb2c2b784e290cf)))) (q (q (q (w 0x18de04886368adf 0xf4a434c37507a1 0x15a431a486b816a 0x21a616b886890db) (w 0x22c1cd4415882a 0x11e2437c3d707a2 0x11e2438c2e30932 0x341a9487385c6)) (q (w 0xf5a16ec2dd078a 0xc9c1a54875816e 0x3400048778656 0x61a8834b0066) (w 0x1cf2006c3370641 0x1834217487986b6 0x1fc1c3442f8b32 0xc6203fc4f909ee))) (q (q (w 0xc661a8834b0066 0x210a1c3c0c5109d 0x120c26e84e30662 0xcc419384ae89bb) (w 0x210e2b4862a8c1b 0x213e23f82ff08f5 0x97a43dc5cd0595 0x126432c487d811a)) (q (w 0xdd427d4499859e 0x220610e825c90ff 0x220e132850f0a75 0x5e62c5859b02f1) (w 0xc6618c85e50f19 0x11ec23c80250289 0x98411982228b17 0x2fc0a1859b84c6))))) (q (q (q (q (w 0xb8c20083d68bcb 0xf5c0288848910b 0x128416a4849820a 0x10041fc82d4910f) (w 0x21ce24e887287f3 0x222623c82fd106d 0x20ec445c3b50fcd 0x12843f3488d892e)) (q (w 0x1334275488f85a2 0xb4418287e69123 0x198c32184f6860b 0x225610d82629127) (w 0xf5244bc27f0a79 0x90428f489986ea 0xccc19a88289137 0x227605488088667))) (q (q (w 0x2242415c37f1055 0x199c41548918f8e 0x225e28c88968ccf 0x227e26881f709e5) (w 0x21ca450c3030931 0x16242d5487388c6 0xeac16a41ed83da 0x128c24b81468b13)) (q (w 0x13f411485148b57 0xf8c42d48a389ee 0x1506287854090b7 0x22960f281e90ad1) (w 0xf4a108c2250421 0x13aa112c393017a 0x57c27848a7866e 0x229e45386589153)))) (q (q (q (w 0x1142455c0b304bd 0xe9c1cd48ad87c2 0x11e41848746915f 0x191e2fe86469163) (w 0xb2a459c50f09f5 0x1734228852f09b6 0x198c2ba86130ca6 0xdfc1e148b58eaa)) (q (w 0x22e61bf83c0916f 0x178a2b8c571053d 0x8a4107c20f0b5e 0x22ee24b84788b5f) (w 0x14ea45ec3b10a3d 0x2e411148bf8482 0x138a460c25d04c2 0x37420b48c386b6))) (q (q (w 0x840458008918b 0x159c2ca817a8117 0xcbc1d1822c82f7 0x3e407b8153033e) (w 0x8b613c86ca833f 0x1062197c1b700c9 0x76c2b343a38622 0x10d416a459583b2)) (q (w 0x9c41634435886e 0x76c08c44378562 0x7d40e848c783b2 0x232e0f881d09193) (w 0x233607680af0209 0x1e8a1cbc3a7072d 0x16823d1c8b906fe 0x158c0ea45a1875e)))))) (q (q (q (q (q (w 0x6440e7456383a6 0x101444886b6919f 0x23460fa81d29123 0x19a2469c13708f5) (w 0xc4425a4669874e 0xdfc32b882a91ab 0x106c3d083c08caf 0x235e0ae81488f43)) (q (w 0x9ac3c584030d21 0x236e09181d491b3 0x13da445c88b0a71 0x8dc11046418c82) (w 0xf4404583d691bb 0x237e2d481be8117 0x16ca32ac0bb0ca9 0x16ce15a855104d6))) (q (q (w 0x22470c8af07ad 0x10c2b148e38112 0xbf417548e583aa 0x23a61ec83d311cf) (w 0x65c3e448eb8722 0x1e6e078879a91db 0x982477c3210849 0x6a427648f1827e)) (q (w 0x30405d800891e7 0x11fc0ae814491eb 0xad416448f788f2 0x236646c86c291f3) (w 0x4740ad822304bd 0x1f2247dc59b028e 0x13ea47ec12b024a 0x1f4427d48ff8412)))) (q (q (q (w 0x240e2d481bc9203 0x212a482c2090495 0xc2c25a484b83be 0xc2417f83d6920f) (w 0x242e132853c9213 0x14f440082390515 0x6a40d98046921b 0x219e43384fa8367)) (q (w 0xf641e9801f11cd 0x23ec00e859a91cf 0x7400f847e921f 0x2fc05c80089223) (w 0xc00380c69227 0x245e4898104922b 0x98412e80bf11c5 0x246e09486fe9233))) (q (q (w 0x204a48ec49708f5 0x8242d9481386aa 0x1f8e09187e28b67 0x13aa48fc45d09f1) (w 0xb6c1a849218942 0x24961af84e29247 0x1e022d2c5a50385 0x246c36147818252)) (q (w 0x249e1af86789237 0x24a62ad835b08a1 0xd3a495c55d0e41 0x1f6c2a9492d86b6) (w 0x5dc2b2859c8fb7 0x61403081d082ef 0x73c01e885c8b3b 0x151c110485d83a2))))) (q (q (q (q (w 0x7c442e4221855a 0x24c619e84d4925f 0x412499c4ed09e2 0x75249ac0af01d6) (w 0x18c00449378556 0x24e249dc0611273 0x7c40e781d302fe 0x24f642782e89273)) (q (w 0x24fe0af815b039d 0x4124a0c2d708fd 0x10b4358494380c6 0x251e09e81d4928b) (w 0x252608b83fd0521 0x252e473813f00c9 0x1a1a4a6c2d306e1 0x1a3a4a7c6af07e6))) (q (q (w 0x129a4a8c6fb07e6 0x1f1c27849539212 0x1b4c21686a092ab 0x18c0ad81488d43) (w 0xd2a4abc1d1039e 0xe4c47449598622 0x168c01288e092b7 0x250e060894291c3)) (q (w 0x224aec13d04c5 0x98a4afc05700b6 0x151c1cd49618552 0x30400f810492c7) (w 0xf5c1d3896292cb 0x251437e496387b2 0x144c244871292cf 0xab4044822092d3)))) (q (q (q (w 0x25b622e86c492d7 0xc4e189830d06ed 0x10f24b7c06303a9 0x1c224b8c2cf05a2) (w 0x5040e9497392ce 0x11a423d49759222 0x74a4bbc54b0a8e 0x119a4bcc01b0042)) (q (w 0x20fa4bdc4c10a86 0x20fe29d853d0612 0x147c1d882d11081 0x2c0144841907e) (w 0x15dc08c400b85f2 0x1a403581990016 0xa6168894c8017 0x24fc0e9803f0321))) (q (q (w 0x1a60af815b0236 0x12620ccc48309bd 0x116217cc2d10f8e 0xdb416a44998f8e) (w 0x137e30f846c86db 0xbaa2bbc64108d9 0x187e1cd886f000a 0x11ea320c1710961)) (q (w 0x47c15f493f893e 0x157c38442bd857a 0x157c135873a857f 0x11743a08664929b) (w 0x1b2c1f386888e83 0x25fe012808a92fb 0x9a4c0c1b10f75 0x260e03180bf027a)))))))) (q (q (q (q (q (q (q (w 0x26161f083e70d21 0x261434d83e30e0d 0x1b8c1f9868c8d37 0x141c04882228d1b) (w 0xb6c2384507846e 0xb441698372930b 0x1bb24c4c459130f 0x1c6a346c69b0d1a)) (q (w 0x8dc12e498b8622 0x10cc18d8424931b 0xf4417f8822931f 0x264e01f81ce9323) (w 0xf524cac2eb07ad 0x264c0e943d585d6 0x22dc32384fc9327 0x5740e9464786fe))) (q (q (w 0x1e542d6499782c6 0x266e25189329333 0x26761e882ff0a7d 0x1b223dec0b90f79) (w 0xf2c334499f86b6 0x26861da889a8cd3 0x22da44fc369113d 0x60446548b7888a)) (q (w 0x2576062895c9347 0x20aa2eec4470bb9 0x156c40c482b888e 0x26962af82c69033) (w 0x17924cec4011339 0x111c33345e5800a 0x266e08d899a8ccf 0xb7239bc5550e6d)))) (q (q (q (w 0x111c32b42dd8892 0x1e8622287a08caf 0x25a24a4c0d91291 0x157c40245118a22) (w 0x252e00e894a92d3 0x1cca42bc44910ad 0x110c49447338ab2 0x20562ac88149253)) (q (w 0x22e242dc44110b5 0x110c49648b9888a 0x258e2a68962925b 0x212a40cc4431031) (w 0x111c30a484b8aba 0x1e8e22287a28c2b 0x1372313c4490c4d 0xad432e44dd8aaa))) (q (q (w 0xd7402a8350934f 0x166a4d4c44105b6 0x1442e449ab827a 0x26b608081d08b93) (w 0x1eaa4d7c45d08dd 0x13143bc47ab8006 0x11dc46b4779898e 0xd7434249b1804a)) (q (w 0x26d61ae866c9367 0x73c4c981a90321 0x26e616784d4936f 0x412401c0b91005) (w 0x8d412f49bb8f36 0x88c0028146937b 0x270616d8712937f 0x270e09f81350f75))))) (q (q (q (q (w 0x98a4dcc9b9094d 0x20aa4e2c0b9043e 0x12fc23447ad8f5a 0x11ec42784a8897f) (w 0x200e40181208953 0x20ae38984830e4d 0x21824e3c42d0ced 0x218616882d30752)) (q (w 0x14ea4e4c8430925 0x4f400449cb892e 0x8dc12f49cd9232 0x24f423f49cf8a76) (w 0x21f605c887c927b 0x274637888b70dc5 0x19624e9c2db0e1d 0x73a1a1c4eb0686))) (q (q (w 0x2dc12f49d58302 0x2766109812093af 0x1a024edc3ab0a3d 0x26c12149dd86be) (w 0xeb41d5824293bf 0x1afe4be86be875b 0x97a4bec6131031 0x220610e88810042)) (q (w 0x8409c89d904bd 0x27862a584688043 0xf4c1ec82fd0c59 0x874109851e8c5b) (w 0x26e64dc893293c7 0x9724f2c0bd04bd 0x4ec4ec49e7827e 0x14fa4f4c25f04c2)))) (q (q (q (w 0x27ae29d88bd917a 0x9324f6c0c311e1 0xa0c09049ef8412 0x85412e49f184fe) (w 0x27d624b858a93e7 0x18824fbc3110de1 0xcec1b846218252 0x27ee2ab872c93f3)) (q (w 0x25fa4fec5570e79 0x6440e8497f8006 0x25624ffc003003a 0x111c2f04959888e) (w 0x27fe4ff81488bc3 0xd3a2e2c5c5053d 0x1f2a2d3c1bf0b4e 0x154a092c12b024a))) (q (q (w 0x4a4388412b9206 0xc0c39449038d96 0xc44764a0185f6 0x1482476c1c1037a) (w 0x77c16443b18762 0x81e10382508a43 0xaa47fc37f11fd 0x1c2a015c30700da)) (q (w 0xd441a782db0622 0xb1649582c480db 0xc1e2ae85590e3d 0x1f52501c26d0e75) (w 0x264c48c4a05821e 0x282602f88c8940f 0x10623f2c11f0fc9 0x16ec3af44198ae2)))))) (q (q (q (q (q (w 0x269613c89a48ae3 0x23021f7c3ef1039 0xbec41b481d89ea 0x3c099447988f2) (w 0x4c2099c1bd037e 0x164409941318026 0xcc426441338ace 0x282e0c481d08993)) (q (w 0x213c23f891105d1 0x283631784b0909f 0x24ca49fc137127d 0x2492507c76b0352) (w 0xd7433a492583d6 0x235e00e88d69423 0x1452509c42d1189 0x16442b3439f873e))) (q (q (w 0x21fe287887e8b23 0x170a50ac4a112a9 0x25f42ea4a178412 0x2866216872c92fb) (w 0x11bc23982f10929 0x287619f82d49437 0x1f6a3dfc4ef0f7e 0xe7c27e47db82e2)) (q (w 0x193422f839f89f2 0x117e2b385690b1e 0x230a0b4c1690379 0xebc3df458f8ab6) (w 0x13c426888868f7f 0xda41b6488789de 0x5c414d4369910e 0xa6c03e821086db)))) (q (q (q (w 0x25e44714211853e 0x4fc478825d1326 0x20fc11b88409187 0x287e22e84fc907f) (w 0x20d2467c993119d 0x21b4265416582ca 0x21b619484ca906b 0x1d2a510c6350995)) (q (w 0x17c0e8474b8906 0x2302512c1671447 0x5c42e24a27826a 0x28a602a81be8b8b) (w 0x1aea515c1dd0fb1 0x79c1654a2d83a6 0x1f3a518c269145f 0x6ac3b547cf85b6))) (q (q (w 0xd643c341ab8362 0x22b20d8c2d907be 0x19fa16cc7271366 0x19ea456c35d06b6) (w 0xed44f14a3386ba 0x26864d0853c946b 0x14ec1d783090819 0x9ac3354a378a7a)) (q (w 0x7bc0e84a398ce2 0x8b434441ef82fa 0xd7433b422d8fa6 0x28f64d9873c9477) (w 0x48251fc1df0cb9 0x1d020fcc1f703f2 0x1a02520c12905b6 0x9b43384a4380aa))))) (q (q (q (q (w 0x12f40064a458d06 0x1584318400d808a 0x291e09d88c0897b 0x48c524c26504c1) (w 0x14fa525c1c10596 0x1ae438c4a4d892e 0x293e00182ea8d73 0x275a528c2b50cd9)) (q (w 0x280a529c27d042e 0x28fa52ac55903be 0x278c29e4a3f8aba 0x1f7e3ef853e94af) (w 0x48252cc2670ad1 0x13f2144c2870512 0x23fa52dc20906fe 0x157c4d348ff8a1e))) (q (q (w 0x297628c89ca934f 0x176a483c171120d 0xf6c44c437986f2 0xc5e18b841a9133) (w 0x26ba52fc1a50241 0xf8439c4a618252 0x1b740b8871894c7 0x22ae0ff88aa94cb)) (q (w 0x1c32533c0b304c1 0xfcc36e4a699352 0xd744e389b494d7 0x1a741f98726936b) (w 0x29ae535868a938f 0x1bba536c9b308a1 0x29b2537c69d07c6 0xf8c3494a6d938e)))) (q (q (q (w 0x29ce02a867694e3 0x19dc53981e10381 0x6403a41e18dee 0x1b7c0b8871a94eb) (w 0x166c01288fa94ef 0x4745234a798c6e 0x1f0e2ba87c2948f 0xf4c1ec82fd081d)) (q (w 0x103e24187c285fb 0x24ca350c6a10da1 0xf343ff46d18936 0x940a34a7b8046) (w 0x1d0c4df88c094fb 0x1a5c1f186e8937f 0x1a2c1f186ce94ff 0x240a189189503))) (q (q (w 0x2a0e02a86829233 0x248a00bc0170055 0x1574492402b8892 0x10fe21f8a129247) (w 0x1d42492c27f139d 0x110c1f747518aba 0x6662aa819887df 0x2182221c2391379)) (q (w 0xb4450a4861874e 0x1b6222806c937b 0xb624e7c4491481 0x155c1f742d98882) (w 0xe8e22383a287df 0x28aa181c3030609 0x111432343058ab2 0x11162ac8a028883))))))) (q (q (q (q (q (q (w 0xd3a0fbc1f706d1 0xd74015436986ba 0x280e1b286848c8f 0x40407988e11331) (w 0x6a409048e18186 0x285606e86a89427 0x1f0a515c0dd0d61 0xb6c3794a419056)) (q (w 0x1a12542c3c5116e 0xd7c0154a8780aa 0x1a9c06e86f29513 0x2a3610d80089517) (w 0x1b4a547c13f0951 0x1a4a367c6cf07c2 0x1d02548c6e507ce 0x2a4e38d87131382))) (q (q (w 0x1bba3ddc9b90f75 0x1c824dcc7251526 0xf843774a419482 0x26043dd4a938e12) (w 0x1eec0ae88ce9303 0x30c12f415d9266 0x253e4a786a4919f 0x2a560e88167053d)) (q (w 0x289a260c30b0981 0xf6c4324a27823a 0x10cc17c82d490cb 0xa8254bc5490862) (w 0x1b3c36e4a9982e2 0x2a7621686fa9537 0xb5c27e87e308e5 0x1f8e1e983d706ea)))) (q (q (q (w 0x169a04ac0950461 0x86c4f242318622 0x280e501873c8b4f 0x264a54fc45d0fc5) (w 0x87c4f24aa1826a 0x282e02c8a0a9547 0xaa3c8c0bd0f21 0x9e434e4aa586b6)) (q (w 0x8743fc87fc954f 0x1ff643c87208ff3 0x2aa610d80bd0ff5 0x280a555c9c70ff9) (w 0x280e3908aab021a 0x2a4c38d80b7153d 0x112c2a587130e4a 0x15b433087d107b6))) (q (q (w 0x151c5558a030cc6 0x2294159865c9407 0xe942d885e30232 0xd841b187130e6e) (w 0x27f4402827704e6 0x1c8450186df1482 0x98c048859a86c7 0x15b439787128e6f)) (q (w 0x48c1eb82d70cc6 0x2dc1ed83d30e6e 0xd8c55583e10dde 0x25621b1c7211406) (w 0x1bf43aa85ef06b6 0xf5c16b85430e36 0x1bbc05b83d3071e 0xd8c3fe83db07c2))))) (q (q (q (q (w 0x45a1b1c7211556 0xf4c377472f80be 0x223fec3db07c2 0x43434b4a03810e) (w 0x2a562b98a949483 0x10dc3e182b30911 0x15d42e68279134a 0x2a7e0848682934b)) (q (w 0x16b21b1c3630e4d 0x219420b4aab80c2 0x21963aa8609100a 0x4d411d80d70521) (w 0x2a8c11282630126 0x35e05e821f0726 0x221d8c3b10a19 0x4345084aad81de))) (q (q (w 0x27ec40283e10d1a 0x2cc08b4a118896 0x28464b38a10955f 0x28f2558c3b701f9) (w 0x2844083868d0212 0x7c40904a118896 0xb441d389949567 0x1fe447389958736)) (q (w 0x1c2d68aab0186 0x16446447f99422 0x2326554800880b3 0x13f41778513041d) (w 0xdfc1e080771126 0x1c94389800908ba 0x10a4215871b0dde 0x1d542fe880513fa)))) (q (q (q (w 0x83e54986630c86 0x287a508c44b048a 0xa4c5084a1f86fe 0x23262a587f91192) (w 0x1fe42a5844b041d 0xb1a107c2450526 0x1c9428882cb033a 0x1f0c39c85cd0856)) (q (w 0x1eda0cec575100a 0x193e32782cb03ae 0x2f40ce83db07ae 0x4d44a985a704ca) (w 0x83c00480bd112a 0x151c3fc83631192 0x270445c420f8dfa 0xf1239cc5fd0e4a))) (q (q (w 0x2843dbc8b713a6 0x17f400387f991f6 0x83c37783e10eaa 0x68c20988389193) (w 0x117432084b5106a 0x1c6c389827304ee 0x1b7c53b8725033a 0x201421586610e92)) (q (w 0x1c06188fa8827 0xdda464c20f1192 0xf141e182e105de 0x23a2170c8b70e1e) (w 0x26560618377932a 0x10ac17080a10f2d 0x1d5440289fd0bfa 0xbe37783e1005e)))))) (q (q (q (q (q (w 0xba170c277145d 0x1a72017c8c91556 0x23264b989a5020e 0x10a41f0844b0dbe) (w 0x1bbc1f088050856 0x112c46449d38e26 0x201436f842b0852 0x1fea517c20f1423)) (q (w 0x274c06187fd0a16 0x1c4a017c20f005e 0x2322017c02f145e 0x1c4c40284290856) (w 0x1bba464c44b07c2 0xbc36f88c91556 0x7cc550402f841e 0x224c17785ae9193))) (q (q (w 0x17f41bf88b909fa 0x16be33186430eaa 0x2f4517c63711d1 0x10ac2d786ef1543) (w 0x91422684510852 0x117403b85750c22 0x1f8a2d7c6d50dae 0x16bc1ed8a9b0186)) (q (w 0x198c321856d0896 0x1b5436b845d0012 0x269434345af8db6 0x4140328109021a) (w 0x10b421487f90172 0x15d4308844d0856 0x1b6e3aa85fd0dde 0x1e342be88150159)))) (q (q (q (w 0x22dc45c801505de 0xbc36d85ae815b 0x38418b457d841e 0x54177878d0ac2) (w 0x1c2c03b88b71172 0x15f4004870f0f62 0x1d5430485fd0dde 0x10a4228802f0b5e)) (q (w 0x15d4308844d0856 0x2a840044317841e 0x1ff218bc02f062e 0x1bbc06183d714f2) (w 0xc5c1ed83e10afb 0x83c4e94317841e 0x18dc1d882248b5f 0x87e0048aa3043e))) (q (q (w 0xc5c232802f0b5e 0xf8439c8754862f 0x1ce650887128db7 0x1ce41ed86db0af9) (w 0xc5e18b8543041e 0x1dc1aa82450159 0x2054083869880ef 0xd5400480770d5a)) (q (w 0x17f4214842d0856 0x201439e85cd0ca2 0xf841b185750eaa 0xc7a03bc02f0dde) (w 0x9dc29740ad866a 0xc7e28985110ad2 0x9944a987dd0595 0x24439b89e5026a))))) (q (q (q (q (w 0x17341aa80bd11d2 0xd8c00485750e7a 0x83c017831700ee 0x172c132864e8a23) (w 0xf5c048873713ca 0x2f428883db0ffa 0xbc10780770012 0x35c004407786c6)) (q (w 0xbc18b80770b5e 0x7cc09a81ce805f 0xbe01786fc80ef 0x2206bc3c30ddd) (w 0xba107c7911556 0x1f5c38d43178a9a 0x1446389872514ee 0x23ec05080c301ad))) (q (q (w 0x17f421283750c6e 0x35e40284270eaa 0x1d2406b830b0a21 0x1aec01785490cc2) (w 0x2dc4e340d7862e 0xf84377879111f6 0xc5c01780d707b6 0x1446048883081af)) (q (w 0x178c0ae8193063d 0xe944d9835903ea 0x117421283751126 0x15d432887130e36) (w 0x28820aec32b084e 0x12040cd8529063e 0xc2c45384af096a 0x1d241aa832b02ba)))) (q (q (q (w 0x201439e845d0ca2 0x1c9438d85750cc2 0x35c26b85490e26 0x5761b1802f062e) (w 0xf6c1f0820f0ddd 0x35e01780d702ba 0x35a0aec2b5053d 0x1e4c017c02f0a8a)) (q (w 0x1bba06bc02f01de 0x64e1f087fd0186 0x2652107c4130df9 0xf840c986ef011e) (w 0x135c06b86bb041e 0x26e20c9c02f06c6 0xf40ea820f8246 0x265401780430326))) (q (q (w 0x83c12d403d800e 0x21c046819d04ca 0x64e017803d0012 0x6740c9826513c9) (w 0xbc004808d0dfa 0x23c3fe4193807a 0x64c0cec0091406 0xbc3cd802f007a)) (q (w 0x1bbc36d86fc807b 0x25ca0c9c007132a 0x24225880501c6 0x64c0ce802f0326) (w 0xf601e8549005e 0x64e00480e512cd 0x3943508a990d51 0x64c402419d83fe))))))))) (q (q (q (q (q (q (q (q (w 0x298a0c9c6ef07c2 0x23c286850f0e8a 0x11940c9808d010e 0x64e01e802f0dde) (w 0x30c10f819d0ff5 0x10b435d846501b6 0xbc06d80c310ca 0xf437e844b0326)) (q (w 0x294c4e340d781ae 0x1644978a3d0242 0xbc00480431192 0xd8c01e80d70326) (w 0x8941d889e480b3 0x64c02c808d011e 0x1514232803d005e 0xbe01e8543007a))) (q (q (w 0x235201ec3af1045 0xbc393405988ba 0x64e1c1837881af 0x1bba0cec3db07a5) (w 0x3cc2d6420f8892 0x1409e80630b36 0x10842d6421f818a 0x166c48782258b46)) (q (w 0x83c10f80c5000a 0xd2210fc5450a9a 0x1b7c38d868500aa 0x11a423f43178e4a) (w 0x50c1c382e5071e 0x70210fc20f043e 0x167c35d831f950e 0x19bc2a882cb0b9a)))) (q (q (q (w 0x87e2a4821e8693 0x87c1bcc4470df9 0xe1e2418922843f 0x19ca04ec09d01f9) (w 0xebe163873514a2 0x19ba1d8c0bd11d5 0x23ea209c1d703a2 0x111e0048aab0a9a)) (q (w 0x13ba1d7c551075d 0x264440b4449901e 0xbaa294c549083a 0xe3c22342ff85fe) (w 0x30c474879b0762 0x111e1bc820f043e 0xe3c1e484690e8d 0x27b40348a8e871f))) (q (q (w 0xf24212804100ca 0x15342a484691162 0x1f5408884590a8a 0x111c107879b0b5a) (w 0x114c3f54041843e 0x83c3ea80c30082 0x1274394888a8083 0x10cc21882d505c6)) (q (w 0x1f5402083fd1052 0x1061bc820f088e 0x1aec3d981dd0efd 0x48c2a886df0d0a) (w 0x1c03084318b36 0x153408581110186 0x16b402887d50a8a 0x83c10f83790f36))))) (q (q (q (q (w 0x98c11989488867 0x10cc032813f13da 0x152423485ad1036 0x42c1bc85450f36) (w 0x30c10f811108b2 0x1043ea8447041e 0x10cc54b83788867 0x10622380410faa)) (q (w 0xf5c285847704c5 0x1534218443387a6 0x42c3c880091556 0x16b4028807108ae) (w 0x10410f87d50f36 0x10610783790186 0x4120b2c165148d 0x1514020421f84ae))) (q (q (w 0x21c477404186f2 0x16d42574431800e 0x111e091845b049e 0x10922bec5b30dbd) (w 0x195400445af8f36 0xf242d7831b00ca 0x11a4088804111ee 0x1cca1e4c7d507ee)) (q (w 0x104365868904f2 0x3042b583d88b6b 0x11a41e482e51222 0x15ae02086cc8793) (w 0x1f540888129062d 0x15342b587130d76 0x168c2b143178792 0x195407884210012)))) (q (q (q (w 0xf2c2d743c9820a 0xe443b944218182 0x10841e480630b5e 0x1ccc39343c9836e) (w 0xf2419b85b50fa6 0xffc1ed83170a9a 0x41218bc7d507ee 0x16bc18d80650846)) (q (w 0x4443a3838f05ca 0x1963ea83f708d2 0x1aea18dc31b0011 0x1f5408883490252) (w 0x1942b587d30e26 0xd32032c7d507fe 0x17343ce868506be 0x4440858721075e))) (q (q (w 0x14436687d30faa 0x108c1ec810505ae 0x15341e4830b083e 0x1f541ff804100ca) (w 0x3fc18d842480cb 0x19405d80c10796 0x1712032c7d507ee 0x1acc35e8055056a)) (q (w 0xc6e34f86c70ce2 0x1962a2831700c9 0xde201cc039009d 0x1961bc854900ca) (w 0x19603284530fa9 0x1f3427085130ef1 0x1f04247848d0a5a 0x17442e9856f0ca6)))))) (q (q (q (q (q (w 0x1a140f5873506be 0x154439087250e36 0x1f5218bc7d50222 0x1f543f4806508b2) (w 0x1b7a032c20f06f2 0x42c4b843498f66 0x1941fd8459069b 0xf421c7c77b0faa)) (q (w 0x1f541fd82e3083a 0x1f041c3872085c7 0xe1e2a882cb0ba6 0xebe38e85b30db1) (w 0x8b40f583870e4d 0x1a1402087d5021e 0x1ac40508713075e 0x107429486cd0c5a))) (q (q (w 0x42c16785450a9a 0x43c34e80410222 0x1f541fd845905c6 0x1961078065071e) (w 0xde2171c1eb0ec1 0x10744c843878a8a 0xde444587e9093a 0xe3e10787d508a6)) (q (w 0xebe33889230d91 0xe3e1c3838f00c9 0x83a1e4c4971111 0x1f54032838f1052) (w 0xe3e0ac899a80cb 0xf2e4fa849708f6 0x20f21fdc0550b89 0xe2e1fe865b0716)))) (q (q (q (w 0x125c28d828b0a7d 0x143220ec83b1066 0x15f220fc3a9076a 0x1ac434e854d0142) (w 0xe24085810f07a6 0xd9c3e3872507ee 0x1f543668721070e 0xfde1bc80650082)) (q (w 0x15a410082b70129 0x138426384c50bc6 0x15bc3e0848f0a4a 0x7ac1f685cf0ba6) (w 0x1a1418b873507ea 0x43c08886b10d3a 0xd543ea85510216 0x1c9438d84d700ca))) (q (q (w 0x1c9c02086cd04da 0xc0a04ac3f7070e 0x1f5403287e91402 0xdcc20e82d4856f) (w 0xf4c07f84250666 0x28140328041107a 0x1f541fe82b70222 0xe243e38720856f)) (q (w 0x11a40328303056e 0x1f5404a83790a8a 0x7ac135856e862f 0xc5c36686850d3a) (w 0xadc1c487e70902 0xd5402085510606 0x15142348a0500ca 0x2541fe83790222))))) (q (q (q (q (w 0xde42a4820f0faa 0x75c22287268083 0x1cea032c04109de 0x1f4c03283070826) (w 0x75418d40658082 0x13bc21989b103ae 0xf5c2a38543102e 0x180420b81e0812b)) (q (w 0x48c16585cd0b3e 0x97c13186bb04ca 0xc1c36684130f5e 0xdd42138065012a) (w 0x19602083d30a16 0x1b7c37a8a730eb5 0x17342cf8601082e 0x1d4439040958082))) (q (q (w 0x1f8404ac09503c3 0x10cc4d887f10d76 0x20ec29e853904ca 0x10c41682eb00ca) (w 0x140407a843d0006 0xf5c1ba83930752 0x40407f897107a6 0x109c085810f0222)) (q (w 0x19606d85470a86 0x1a12107c3490585 0x75c0e886bb03ba 0xc5e22286c6856f) (w 0x1a1218dc0410ae9 0x8c2199c71b07f6 0x1a1437e8a7700aa 0x1c82118c0410e36)))) (q (q (q (w 0xe8c37e43738aaa 0x115403243798e36 0xe4c00f800880cb 0x23d41e983d7020a) (w 0x59c3b4438780ca 0x13bc02381d7041e 0x11544168341066a 0x1f1410743938f66)) (q (w 0x107c4c981ff03ae 0xea41e884750b96 0x265c2538393087a 0x150c40b89710a8e) (w 0x6321c9c7b308aa 0xadc27780450366 0xe4c35d833303ae 0x11542a385430f66))) (q (q (w 0x1bf20d9c5470dbe 0xcd418e42b79456 0xe4e15b86de8667 0x6ce2a3822d0366) (w 0x10418387b310b1 0x40c11681b30dbe 0x43c08885470186 0x1d6c18b87268367)) (q (w 0x1ecc16185cd0b3e 0x111436e43078082 0xc1e02083070d7a 0xc1c0eb84ef0fc1) (w 0x167c43d4307845a 0x1c9c3f081c106e6 0x98c40b82650246 0x20b4183843304be))))))) (q (q (q (q (q (q (w 0xbac02886bb087a 0x4143cb83a90a16 0x150c0d983d307ae 0x25c408880030a8e) (w 0xa7a0d9c10f08aa 0xb0c2e685c1056e 0x75c0b386df0f66 0x14f4277804704ca)) (q (w 0x10f4280882d0682 0xccc410838b1046 0x6cc22a89710a86 0xc1e2a38065070e) (w 0x74431d81ad03f9 0x18241bc4317808e 0xadc1a0c29f0b8e 0xc5e3d9831702ce))) (q (q (w 0x11c354804901f1 0x1ecc1a0816702e2 0xb142e78583056e 0x1ecc18b86bb0cde) (w 0x1a72024c6df0222 0x1b3402480f984d6 0xccc2a38427060e 0x1941c3810f0a86)) (q (w 0x1f841c980948093 0xbac29e883b04ca 0xf5c35d83750a02 0x124081806107a6) (w 0xc2a38543084e 0xe1c0d989710222 0x10cc29c404980ca 0xf4c1eb850105d6)))) (q (q (q (w 0x1940d980490186 0x42c4b883870006 0x1964d8808a8093 0xf5a045c9b709dd) (w 0xf5c175801f0036 0x256204ac0c30b5a 0xc443ce8601082a 0xafc22741b38082)) (q (w 0x26cc0d986110082 0x1bf438d8709084e 0x12421c85430212 0x6ce38484530093) (w 0x1042af83db103d 0x8c2024c1b30092 0xa4c4d9868503ba 0x10409485a48367))) (q (q (w 0xa4e19d86188463 0x226002808907a9 0x275a162c4a31049 0x1043964307850a) (w 0x3d452783d6862f 0x2012199c0950186 0x157c226433b8082 0x10432e43418082)) (q (w 0xe1e2ac872686e7 0xf5633d81290ce1 0x221f6c11b0da1 0xea401e43f5830a) (w 0xea60208662807b 0x4121fbc0410889 0x128c27543fb8e5e 0x1056334825e8827))))) (q (q (q (q (w 0x124411803d0c3d 0x257405e8008807b 0x1041e0441f84c6 0x108602084508783) (w 0x105a211c0410899 0x10422744178082 0xf1602083c48867 0xf0a1e3c041078d)) (q (w 0x10420d43c38082 0x10e6020875c8837 0xd421a7c041069d 0x1041a543518082) (w 0xd4e02083528697 0x1d5a21ec0410b25 0x1042a944458082 0x113e0208660889b))) (q (q (w 0x1992228c0410ea9 0x10400044538082 0xa8602082a08003 0x21da029c04100a5) (w 0x10442444758082 0xc660208318891b 0x2312247c0410e79 0x1043a0449d8082)) (q (w 0x13160208892894f 0x2532263c04112d1 0x1042e145018082 0x106602084188a27) (w 0x27ea294c04113f9 0x1043ed452d8082 0x154e0208a188aa3 0x1e02095c0410255)))) (q (q (q (w 0x10441c456b8082 0x15d602089a68adf 0x28fa2bec04114a9 0x10450b45838082) (w 0x103e020840e8b27 0xda22d1c0411509 0x10453643698082 0x16be02087c28b4b)) (q (w 0x1eda017c041005d 0x1041b145b38082 0x16d6020887886c7 0x1d2a2e1c0411169) (w 0x10406b45c58082 0x272c24b88bc8083 0x6e00d894681af 0x223401ec7e90079))) (q (q (w 0x172e0e886ba8b8f 0x4922e7c05100aa 0xb0c0df81c104e2 0xe042f885d70b52) (w 0xb6c18887a106a6 0x9c62fe83c4824b 0x270438985d90781 0x6b407d80388587)) (q (w 0xe6277834500e6 0x11f207dc4150a19 0xada1c0c3c9088e 0xe5c3d0808f01fa) (w 0x11944e0850d06ea 0x9fc36680a70702 0x48411c82330476 0x13ac1a184c309a2)))))) (q (q (q (q (q (w 0xf6c132853702be 0xc442a386df0dde 0x151437e85430e36 0x177403383528687) (w 0x15fc2f6868501a2 0x1aec2ff85fb03ea 0x29c1358621078a 0xadc09240678622)) (q (w 0x1aec08580550f66 0x4840fc81f10d0a 0x19c36680fb042e 0x128c3d284651382) (w 0xd0c29d89cb0902 0x1bbc1ed84d703ae 0x1adc2a286fd07fa 0x102c34e85430e36))) (q (q (w 0x3ea068c5470dbe 0x27fc0454125842e 0x29c13586210d76 0x11944e081250d9a) (w 0x125c29b87a50242 0x13c44cd88870902 0x44432f408b89ae 0x272c422856309a2)) (q (w 0xb9c00f80250006 0x1bbc04580d10ffe 0x1adc3e3854507fa 0x151c205869d0a86) (w 0x9ac2db408b8812 0x1c4c3668129014e 0x1aec23d825d02e2 0x134409081f302b2)))) (q (q (q (w 0x1adc4aa84eb03ae 0x1bbc34e86df0f8e 0x13fc20583fd0e36 0x14642a185470a06) (w 0x22e04585350a62 0x34616d84df06a5 0x1162045c08b0931 0x2620fcc08b080a)) (q (w 0x2661dc850d0106 0xd0e2f685dd0e35 0x188c2f788090695 0xf94131812308e2) (w 0xf0405080a50146 0x142c1a185fb078e 0x150c232809906ea 0x14e4240839d112e))) (q (q (w 0x42c38982db0a2e 0x266202810f0d3a 0x150c1e383430bf5 0x29c11d83b906ea) (w 0x1a7404c86cd0516 0xd5429e8801021e 0x1bbc428871305b6 0xb441c5851703f2)) (q (w 0x22e392808b080a 0x1c9404585450df9 0x13ac28b8a1c8117 0x14446d40998a72) (w 0x1cfc35d835308e2 0x181c0b38a770bda 0xc4415a83790832 0x1c6c35886df056e))))) (q (q (q (q (w 0x2084240871305b6 0x10d42a185470132 0x1bf404584270e4a 0x266045834d0dde) (w 0x1c6c09280670d99 0x7c4090854308ca 0xb6c34e83db0dfa 0x1062033c6ef0e26)) (q (w 0x29dc18887b301ba 0x150c2a3871b0dbe 0x14dc03386bb0d62 0x13ac24084a30a62) (w 0x10d419f88450f7e 0x264204840b0d6e 0x1bf404584270e4a 0x115404587250092))) (q (q (w 0x6bc09040498116 0xdac4de892102be 0x128429c853f0a32 0x1c9402487e90812) (w 0x740a440498116 0x73c46b81d080cf 0xc4403686e68117 0x1bcc01586e080db)) (q (w 0x28e4d084588133 0x20ec526823d13b5 0xfac1f885e2814b 0x152c1c78976824b) (w 0x12dc3b541f9892e 0xa2c20e815f08d2 0x224423483c88687 0x9fc4c6853c869b)))) (q (q (q (w 0x6c4f0893c8703 0x23c446188c1034a 0x8544f2401b827e 0xe2e05e87b8842b) (w 0x18e4219833109c1 0x16221b0c3610c22 0xe3e29f853d0942 0xe5e1ab842b0865)) (q (w 0x12921cec3cd0a7d 0x26344e543e59212 0x53c0de43eb84fe 0x21140d78300829f) (w 0xfc60028a2e835f 0x4ca205c1571391 0x16a45254133829e 0x184465414f8bae))) (q (q (w 0x10843cf8350882b 0x177c3fd441986b6 0x10ce141825e883b 0x11fa223c1cb1279) (w 0x24dc08244df827e 0xe5404f809289ff 0x22044708260813f 0x106a281c0c101d6)) (q (w 0x117442b450b86fe 0x14c608582be8a1b 0x1b7c29ac54b0e35 0x1e8c16182b708ba) (w 0xdfc38989c10902 0xcfc37e884509d6 0xf6c02484270b42 0xd9c1fe86ef0812)))))))) (q (q (q (q (q (q (q (w 0xafc49583870d6e 0x1eb437e433f8a62 0xe640ea84250246 0x7ec00380610076) (w 0x128c0d68073009e 0xe427783450902 0xf6c02484f509d6 0xd9c1fe86ef080a)) (q (w 0xafc49583870d6e 0x59c4d686ba8073 0x1d2406d829f0c82 0x189430e84250ae6) (w 0x139c161846d06ea 0x1b7c15a845d0902 0x1c6c31386fd0a9a 0x24ac02486b7099a))) (q (q (w 0x1bbc4e080390986 0x1c4c15f838707fa 0x14c435883db067e 0x1ce4e686ba809f) (w 0x18f432082650d9a 0x175c2b98749041e 0x1b7c15a86250c3a 0x5840fd41ad8d62)) (q (w 0x11cc09181d5004e 0x3b40c88009035a 0x444078810101fe 0x1bf422e853101b6) (w 0xff4377871b0c4e 0xafc1c3892b0092 0x13da013c1d707b6 0x175c3e8820f1106)))) (q (q (q (w 0xdd41e085ff0bee 0x1d8c0eb8027084a 0x117437e854d009e 0x1334268871b0c4e) (w 0x270417380390986 0x10241ed80490e26 0xcfc29883fd0dde 0xafc49583870d6e)) (q (w 0x9c24b834c804f 0xff4495804909ea 0x132a013c2bf070e 0x12d40cd8031097a) (w 0x17f43a482dd095e 0xe0c311861d0bde 0x1204161846d01a2 0x12438d845d09d6))) (q (q (w 0xc2c19183db09ae 0xcdc42289c10e26 0x24ac35b8367004e 0xafc1c383fd0dde) (w 0x13e2a586de8073 0x152437e8657056e 0xcdc42287130072 0x12429880270616)) (q (w 0xd9c1fe86ef07b6 0xafc49583870d6e 0xe6087869c804f 0x105a068c2bf014e) (w 0xf1c2fb86030726 0x7141c086cd01a2 0x25ec0d281210316 0x20b414984130a96))))) (q (q (q (q (w 0x9c22c888d084e 0x12437e837f09ea 0x58615f83871256 0x32c36688270d39) (w 0x17e407b863d078e 0x182c30285870ae6 0x1ac415b849d0f46 0x1bf41bf80270f66)) (q (w 0xafc1c3892b0092 0xb541da804f0197 0xb6c21380ad02c2 0x25c427a888d0e26) (w 0x124377802708b2 0x13e15f83871256 0x152c36f88ff0195 0x3441e385f70fa2))) (q (q (w 0x24ac02486fd06fe 0x122a056c2bf070e 0xcd411b897b0312 0xb5428f882d0526) (w 0x1b7c06583b50a66 0x2b4366854b1116 0xb6c2138971009e 0x13d422c888d0e26)) (q (w 0x24ac01382bf0092 0x1fa2027c6ef070e 0x13d422c804f111e 0x24ac01382bf0092) (w 0x223c21a404f870e 0x12427a8459009e 0xe1c4958027057e 0xdfc286871a809f)))) (q (q (q (w 0x120425087e90dfa 0x1c4c21386ef102e 0x12427a8459111a 0xe1c4958027057e) (w 0x13d4445404f809e 0x9c1c38049015b 0x1dc2065c92b057e 0x7fc20e80931306)) (q (w 0x276c1db84fb0202 0x14e400b827f0a1e 0x34436682c50a7e 0x1f442fc83c70142) (w 0xb6c01585e90bd6 0x12427a871305ce 0xdac1aa86ef070e 0x9c028892b0f8e))) (q (q (w 0x70435d4017857e 0x133c27681d703e2 0x11f4091815b0242 0x16a42f6835105ae) (w 0x116c27b86490c8a 0x143c28d853f106e 0xe1c02480171076 0x1f1c1b58355004e)) (q (w 0x14415f892b009e 0xdfc2a486fc802f 0xe1c4958049002e 0xee200bc6ef057e) (w 0x166c13185330106 0x34436682610e6e 0xe1c02484f508aa 0xafc49587c7004e)))))) (q (q (q (q (q (w 0xdfc2a583c70142 0x11c409185490dfa 0xac2f585f90ada 0x120424b871305b6) (w 0xe1c0248051002e 0x24ac02783550dde 0x219c4f74017857e 0x17fc2fb85bb0fa2)) (q (w 0x1240688209078e 0x9c15f83871256 0x3464d181208107 0x293429e851b137e) (w 0x1aa07bc2c50a96 0xf1c45c80cd03ba 0x17c42f5857b0bf2 0x34435d8a8706a2))) (q (q (w 0x3dc13f82850d3a 0x13d404186cd058a 0xdbc34287c706aa 0x1b7c0138017009e) (w 0x152437e837f0a96 0xe1c49580490dde 0x2a1c3c14083857e 0x13b435d864903ae)) (q (w 0x48c0ad80d109ee 0x143c28d845b096e 0x20ec41b8a4d08fa 0xb5c16d8713092e) (w 0x152437e837f0106 0x9c1c38049002e 0x1f1c1b5836f0dde 0x5e15f892b009e)))) (q (q (q (w 0xb5c16d88bb0e25 0x20e37783871256 0x3fc36f89070849 0x7fc37e82630a9a) (w 0xeac27b84f906fe 0x48c06585390a1e 0x1f3c23984810d9a 0x1bbc013845d08da)) (q (w 0x1f443a4871b0f8e 0xd442f5856d0bd2 0x13d400b84690106 0xdbc54383870092) (w 0x13c1aa82bf1256 0x10c449c81208197 0x82409186cd04c6 0x15b427c847303fe))) (q (q (w 0xd9c2f485eb0fa2 0x222c38d845d0106 0x14e41d5851b0a1e 0x1a436f87c7004e) (w 0x1c4c06586bb0a9a 0x13d400b846910c6 0xafc027836b0092 0x232a066c92b070e)) (q (w 0x14409081f111e6 0x153403480cd06a2 0x32c35d808306aa 0x5c23488630e26) (w 0x146c1b5804909ea 0x1f1c1c380270a72 0x1a615f892b009e 0x1bf41bf885312b1))))) (q (q (q (q (w 0x9c29c850f00d2 0x117404183550dde 0x13d423488630e26 0x5c38d804f06d6) (w 0xafc1c3892b0092 0x4f412b89ba80d3 0x1b7c09189050d9a 0x1bf4028854d03a6)) (q (w 0x16ec2f7895906a2 0x13a423686250c46 0x32c35d80690902 0x1174041835504ca) (w 0x13d423488630e26 0x5c38d804f06d6 0xafc1c3892b0092 0x3b44e686cc80d3))) (q (q (w 0x484212820902fe 0x173c18586df0d76 0xd2c27c854d150e 0x17bc3e886fd06a2) (w 0x15dc311861d06fe 0x143c1da851b08da 0x14f424084a309d2 0x1174034853f071e)) (q (w 0x9c04188630e26 0xdac1b383550dde 0x13c1b786850f8e 0x24ac02484f508d2) (w 0x5c38d82bf070e 0x25fc1fa854e802f 0x2a1c35d81d30b9e 0x1a1402484f500a2)))) (q (q (q (w 0x13a41c6838906de 0xafc3e383ab0a72 0x24ac0138387002e 0xb7c47e8176809f) (w 0xd40cd807d0452 0x13f4236846f1022 0x106c46a84af09ee 0x180c3a487d10ada)) (q (w 0xc4422e85e90bd6 0x1a4027834e80d3 0x1c4c1aa84ab0622 0x12041c486fd06ea) (w 0x223c41e83ab0a72 0x24ac3e3804909ea 0x9c1c38017057e 0x3d448b8064809f))) (q (q (w 0x1aec0c481d30216 0x1a140288a870b9e 0x14e4274838d06de 0x20f41d583890a96) (w 0x12427a888f0f8e 0x24ac1c38027002e 0x1a6027871b057e 0x24ec0c4806503a5)) (q (w 0x59c260406592ae 0x1df42f681c3069e 0x1aec09489050b72 0x42c19986cd00ca) (w 0x9941c6871306aa 0x1b7c29c84e9071e 0xeac27283890a96 0x119c1b387c7107a))))))) (q (q (q (q (q (q (w 0x5c02484f5111e 0xafc4958387004e 0x13e034804f0e36 0xf4c06980c30685) (w 0x20ec0528a4d0a36 0x5c02484f5009e 0x24ac3e38387004e 0x171c22c404f857e)) (q (w 0x9c00b888f009e 0x24ac1c3804909ea 0xdb450a4017857e 0x77434140278dea) (w 0x13e30f83948093 0xf1a032c31b10f5 0x183c352406986fe 0x114a03ec0170da6))) (q (q (w 0x1f0429340838f82 0xf1a065c45300ca 0x77c03240cd8bfa 0x1b6036834e81a3) (w 0xdca069c901089d 0x17b422940f5802e 0x40642a844c81ef 0x22fa0adc7f508a5)) (q (w 0x18bc22941618472 0x74403381ce82ef 0x11bc39f845280cf 0x69600b831a8317) (w 0x286a0d6c1550921 0xc440ad41fb848e 0xaec15c812082b7 0x1b1c1bf85e0841f)))) (q (q (q (w 0xf7c2f142298d82 0x194440a424787ba 0x156c20c42578b9a 0x75431d81488527) (w 0xa7e0f583728293 0x114215cc2b501e9 0xafe16d827184e2 0xf2161c8d50d81)) (q (w 0x1f7a01ec82907fa 0xea415f856d07b6 0x12d216ec2db08ba 0x9b436e417782ee) (w 0xa8610482a085cf 0x12920dec1df0379 0x9ac127430b8612 0xcce49687088637))) (q (q (w 0x1294168830914ad 0xc26109821d13d6 0x84c03b8ab3039d 0x28d44c489e2866b) (w 0xc2400d83fd0a7a 0xcd4109821d0242 0x6e12c818504aa 0x28da184c7b50dfd)) (q (w 0x11043784337946a 0x14f219fc7050dc6 0xd0e4ed8399074e 0x1a21a2c3e30cd5) (w 0x20c271406985b6 0xd3605f8a8c8107 0x6d21b5c1850669 0x247c37a41b589a2))))) (q (q (q (q (w 0x2ac44f1436d8df2 0xecc07e436f946a 0x134085840d066e 0x3bc05980c30576) (w 0x128c09084a1069a 0x84c12a821d13d6 0x40c18e8046866f 0x152c16980ef0a9a)) (q (w 0x128c090834d0306 0x87412a821313d6 0x19ec15f86748707 0xafc3d883c2870f) (w 0xea42fc86ef0727 0x5c16a840d131e 0x12c08b43b387b6 0xcdc1d984050706))) (q (q (w 0xd0c07780b30142 0xd3406184a10436 0x35c4f584a30242 0xcde10e82550426) (w 0xdba1a1c7b109f5 0xc72026c2bb009a 0x15c02580470a9a 0x84c090818301de)) (q (w 0xf1c1bf8a42808f 0x12e16d836d0056 0x12e02583430e1d 0x1e9c375891f0dcd) (w 0x17e432185ef0096 0xd542a683a908a2 0x11c55784590d76 0x28d44f182d3009a)))) (q (q (q (w 0x152c19b853d0a1e 0x35c2518121002e 0x84c10e81ff13d6 0x9541b584d70142) (w 0xd3407780c304b2 0x1c14184833e808f 0x13600b84508097 0x1c0a06bca6f0e11)) (q (w 0x16d437442bb94fe 0x12c02685fd0726 0x11a449e80d7002e 0x2cc06180030142) (w 0x87412c834d008e 0x17d4491404b83fe 0x1bcc33d88b701af 0x117433e431d8e1e))) (q (q (w 0x1f0439f892308da 0xcde2d182db0bf6 0x1be434080d70b65 0xdb206bc31d066e) (w 0x168a19bc4fb06fe 0x18fc459433f8bfa 0x248c1ed86390a7a 0x1c3c33d87b1063a)) (q (w 0x58c00d431d8e1a 0x44412c8185039a 0x1f44227401b869a 0x7fc00b850f066e) (w 0xf6c06b4163843a 0x120418e81630a7a 0x12c088821313d6 0x8740508255008e)))))) (q (q (q (q (q (w 0xb7438a40d783fe 0x120418e801701ae 0x12c088821313d6 0x8740508255008e) (w 0x179c2ee40d783fe 0x1c7434089dd1246 0xc7406b87170df2 0x12c4f584810222)) (q (w 0x84c0508255008e 0xc49e81ff043a 0x9641a680c308d2 0x6c35a40d7843a) (w 0x1e741a7805100aa 0xc44491835f0c72 0x1b9c37486e10cea 0x4444f5848101ae))) (q (q (w 0x954109821d0096 0x15342a580c3008e 0x11e1d5839a8037 0x14f2025c1df0e41) (w 0x1c0a06bc8af008e 0xaea0b1c8ad124e 0x101c145421d86b6 0x7dc28b865b1396)) (q (w 0x29720fbc11b023e 0x3ec44b425584fe 0x3ee13f82170a32 0x108a16ec01b04c1) (w 0xb7412e431d87c2 0xd0e25184f085bb 0x4e609c828305b9 0x14821a6c0050761)))) (q (q (q (w 0x5fc20a436b8aba 0xbe2ab802e86db 0xb821b0c55b06c1 0x24404442e18ab2) (w 0xdbe2aa85c48113 0xb221c1c55f0b85 0x148c01742c9802e 0xe4e2aa840e805f)) (q (w 0xfc21d5c55b0b69 0x7dc49840bd817a 0x24a20fbc76b0602 0xec63a885d50c26) (w 0x1a921d9c50507a1 0x1b404c43b581ba 0x26625f847e80db 0x14ea1dbc0550cfd))) (q (q (w 0x29bc247430b8616 0x3de07b8a888773 0x62a1e0c1dd0cf1 0x62e37f87050612) (w 0x1ec21e1c9b3091d 0xcde06987d1066e 0xf461dd8a6f0841 0x1c9c34e826f0d99)) (q (w 0x9e436e426f8e12 0x5641f643f18d16 0x6040334159828a 0xfb64c586fc8303) (w 0x1af2199c7210666 0x9b438f42e785ce 0xeac38f44078d92 0x95c39044098e0e))))) (q (q (q (q (w 0x7cc559440f8d3a 0x1d408980188827 0x44e35b853e8033 0xd0a20ac35b0db1) (w 0x19bc1b9434383e6 0xd40ca8178882f 0x233a0bcc29d0536 0xbcc0cf419584ca)) (q (w 0xa762f88350833f 0xbce36387d90e31 0x114a20cc0170989 0x5c032441b802e) (w 0x108e188834e883b 0x15ba213c1dd0571 0x9ac347443182e2 0xb1c1b58406886b))) (q (q (w 0x77c2704407802e 0x37415a856e8883 0x1c8c16d84a688ab 0x96c40386ed0246) (w 0x2e400b8265032a 0x11be002895a88cf 0x11f619d89b5091d 0x223a245ca9f0d5d)) (q (w 0x5a42b3449189ea 0x5a613382690b2a 0x12ba103c0a9040d 0xc02192c325065a) (w 0x1b5224ec76b067a 0x1b1a252c6d708ba 0xf8424744af92da 0x13060b8874c897b)))) (q (q (q (w 0x235401a82df0bb5 0xc94177838506f6 0x185422e83a306a6 0x18bc2f683110846) (w 0xd6228860908a6 0x1bf216fc9c303a5 0xcdc22742ef8a16 0xcde3378064864b)) (q (w 0x297c4ec827d04b5 0xdee00289aa84b7 0x4f40be81f1039d 0x77c0658528870b) (w 0xbec1d988708197 0xb54439865905aa 0x12741fc865b1076 0x22a429f42fb892e))) (q (q (w 0x7ac34243b38946 0x8c4b0859a8947 0x12fc04c893d000a 0x12fe53886fe8133) (w 0x7c01184ff0bc9 0x131609f84df127a 0x133e00480630ac5 0x252c25382db0ddd)) (q (w 0x119c40380910e46 0x2405c810104ca 0x4fc09e80610e22 0x288c0e781d10246) (w 0x1b7414b8719002e 0x24635c816703ae 0xd441ae810f0e0d 0x99c08c8565002a)))))))))) (w 0x54c03c86cb045a 0x173c091824b04a2 0x16ec36581d7039e 0x1e622985ed089a))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15090940898555117887506),(5,370242004494155684002153376734995344924686),(6,15906463915),(11,129),(12,515043206896254627164032450700),(13,1121499123834839191),(16,6899911046515666509959),(19,52176945458194211648724393209652174875),(20,123159598211216),(21,1504258906229702670),(23,1035928528602734689),(26,38689869460746877939703822),(28,1843224),(30,9187514500331140153544),(32,9150620989088540393569),(35,1103514964244193426),(36,1116971880478548015),(37,16106528815),(38,428),(39,73148498570862451714842824),(41,1504258905759424519),(44,13355960682153648021546),(50,8590393392),(51,8486322025807343861928),(52,12618090917005437362198),(54,100953940049995807582715918),(57,828762946549137454),(59,1085468127255675049),(60,2765540159261226447128405582806354823531864074),(62,11806925115755695177784),(63,916177787583101432530488442964),(65,576522881690370096),(68,8486475169636828995731),(69,8597218666330316988586),(72,614088988509009092282434281499),(74,8486475169636829028506),(76,8929264580849372061862),(78,4462655056206179551408873255616652),(79,329429556983314167756427346892381201023123),(81,75264561508571018922795192),(82,9187568552323835429075),(86,1121523865396904051),(94,1035946124077547667),(101,4722911480553474228271),(102,1932092074401251350),(104,70376327938095),(105,576524531696025650),(107,9187568539678109270162),(122,491568),(123,4722875446258225520654),(124,10201014327),(125,9187573047676252905653),(128,8590426168),(137,1121523865665241272),(140,222104838832168),(146,1837521980254421017),(149,576487143736950822),(152,10847144907794660253719),(153,6125540257300004097690147737665578),(156,1121499123834757255),(164,8486322025257252274310),(167,130872972157224901929197582),(168,891425031574052344718489616454),(172,72846414748439485005226118),(173,576520133112717354),(174,1414162721406165018),(176,136904768463029),(177,131956428898385),(178,8929264587446643253417),(180,117276946601783268303298598),(187,576519582752784426),(188,6368939076971017257972522568499240),(189,32038674276311596202786826),(192,71032878224385271357874344),(195,1058448728514674830),(197,599233709661082659456545456166),(201,34759827421229969580310534),(202,118209782366265),(204,13577348635934797389872),(206,118211594076249),(207,5760432135305891039584357900853274),(210,413),(211,103915594293390),(213,1121528813870096557),(214,33853797224871843798065196),(215,1121528813870252205),(216,576514084456439830),(217,8634058090386184167471),(218,72845344643625127272333452),(222,1360149213027319846),(240,175937967030319),(246,33851841631294956146851856),(247,842269349196734606),(251,616567590700045578468744102033),(252,1121528813870080169),(253,59822521210098784730594229708680224808),(259,11437373171306787553299),(263,103916399558813),(264,6368958884011645846577117779017768),(266,968375087236817043),(270,72543814282076662012780625),(271,833266547585925262),(272,56826413423925238221193362),(274,8080642278821190549639),(276,856725237389530740534217719834),(278,136351656902713),(280,4722830383870988599310),(291,1837521980254511180),(298,9187573055923462529205),(299,15201202598604197003289),(301,3793263735438554786575352534868118),(311,13873068559294688067700),(312,576509136654090262),(324,136901614207129),(326,136351858475160),(327,1441222253261217809),(329,508960090112966670),(334,237499880882190),(335,70376327970833),(336,4722884429266077171738),(347,119857236893723),(348,3959816221),(349,8855446079355061403737),(350,12685099164),(351,576517383058546710),(353,109415830275254040306040874),(354,1121528812863414441),(356,21475328048),(358,220457719136328),(364,12987624799772540149847),(366,1121499123901980838),(367,74962293209700666021634190),(368,175929980952593),(369,1657395039200706577),(371,1116994974383554617),(375,12766128746953534160922),(377,96723216208173270867722288),(380,1085496168560730313),(381,9187573055923462791344),(382,74961665925842512922214550),(383,128108541304966),(384,1121528813870252208),(385,136905439715529),(386,1441218404903411729),(387,1121514516997619865),(388,8634112177563386011744),(389,75264635363109005356892328),(393,3357699280217485934598),(395,70375254491216),(396,826975986097646090927729082438),(397,1396146123604959254),(398,12987084355170791555159),(399,1360166255524700198),(402,4908922549543367785345734207529010),(407,648596970684858415),(409,12323506033806444019726),(410,72844680538322124993282214),(411,1080959577745260600),(413,70375254491224),(415,129665780637790831972638742),(416,193520556802136),(417,1121528812326477993),(418,5608458770086332391440),(420,12483526717),(421,183623811153990),(422,1035948325248360595),(423,183623811153934),(425,183623408467982),(432,1855545175393804336),(433,9150666050926625685601),(436,1504255606821888014),(437,175929444237359),(438,132502896615563),(439,544997684231667760),(441,8590426160),(443,73148498570861897797746822),(444,1558374128561127450),(445,8929061901823173116039),(448,1121515066753458342),(449,544997683829080120),(450,8892172917275381571719),(451,69521130482893446224986128),(453,972895731307700371),(455,9187564034978970435768),(457,544997684231733304),(459,1585337444088897613),(462,9187523502031762817175),(463,112443752355270242096021554),(465,1558304301117038618),(468,3440768),(469,7584096344),(470,7859263338288086687922),(471,13577884602226021564470),(472,508960090112852015),(473,1121528812863619241),(474,8264843959346414444571),(475,1080943082922696719),(476,963853891731726416),(480,1008885487811043375),(481,79173427929176),(482,1540279456911376406),(483,1540278906820018198),(484,9187564043226314383574),(485,75264524655623515695136942),(488,12987192445410139103312),(490,8486322008206566809616),(498,8855486620552029077654),(501,9187564043223428407462),(502,15705260107),(503,193522167455817),(504,1116994972370288697),(506,842269349062525062),(507,8120623152),(508,136903762043084),(509,8264929560728911937686),(515,11807033231835310555183),(516,1117024664016584792),(517,36271648864101102483046444),(519,15201053949030168395864),(521,132503232192687),(522,1080966171660525626),(523,1080959577745260604),(524,63779392733266),(525,424),(526,458800),(527,7932924208295196278922),(528,1585337444088873040),(529,1504261105521393678),(531,32438747373585),(535,3431499767861029175324),(536,4722848401019082498074),(537,1121496924475957398),(538,981868287690743863),(539,1441222253462593561),(540,15200662114420499546160),(541,1094495120471548054),(542,436899747295887408),(543,12765583798204147130397),(544,13577380161132188794927),(545,103916131229846),(546,576491542320398358),(547,69823804974932690558115974),(548,8892384607350803529900),(550,3539072),(551,3408000),(552,3506304),(553,3473536),(554,576510784042254365),(559,7504788693721075031186426613301288),(567,1094501167717859475),(570,183624683593798),(572,1044962122311319761),(574,8043483056852662231128),(580,36573880323514957748928556),(581,136347495137296),(582,12323397936965328486480),(583,70375254458448),(584,1121528812863561843),(588,1085491220020134100),(590,1121528813870227632),(593,9664602161),(594,8634112156672665083962),(595,4722884455657577693222),(596,9150666051479267508390),(599,8634112154473641828406),(606,576527279267176528),(607,8486511163792654278743),(608,91277847448039477437923375),(610,8929264587448522301615),(611,6510313560),(612,4021867640762111950892),(615,8633913992245169766538),(622,7464226349789387355817909219360840),(623,1040455772025577647),(639,842269348727013518),(640,53330005327897),(641,7932942225992777425031),(643,134704335896755),(645,12765664862997775466522),(648,116010826260627),(649,576493741612089370),(660,66526963761232),(662,66526963794000),(666,1532010),(672,1121523865061097589),(680,4722848401019082522671),(681,576514084724932637),(688,213856219643910),(690,222652312666118),(692,224853617901608),(693,4722830383871055749134),(694,3449191),(695,576493741612023834),(696,1950125162796302374),(697,3547451),(698,53330273763357),(700,3514641),(702,66528037232687),(705,7583793199),(706,3514653),(709,8560329705972183711912),(710,220455571390504),(711,1657386792259428400),(712,162181455118376),(713,4722884429816101527578),(715,3350823),(716,218258695880776),(717,8929061901822569136274),(718,102816149790859),(719,3383599),(721,103371644061172647422779414),(722,12987624804171660656737),(723,968376736571383955),(724,3547439),(725,9187564044322335940742),(726,118209782169742),(727,576527279736946744),(728,222656742391880),(733,3547447),(734,36269877760486248263516184),(735,3350841),(736,3383611),(740,10334953487),(741,96768432914478),(747,3547457),(753,224306009833544),(754,1089998115900416135),(758,3481935),(759,3514703),(761,3187027),(764,3449175),(766,3514711),(769,3416411),(772,3514715),(774,1630361895557636173),(775,1441222253462618141),(777,3514721),(778,576519582350270546),(791,3481963),(800,13355929156955920621615),(801,3449203),(803,12322888965331752198158),(809,3449209),(815,833263249520951440),(819,4722884453457749278807),(838,1117015867252736089),(845,1117015863091470423),(848,8265123232005697019962),(859,136904298930380),(860,9150639005139001606187),(863,9150548930945954291766),(871,8265105217604838694970),(917,12322934004627232448586),(920,9150666047626010296409),(923,8929174493463661822102),(927,3481959),(929,8486331036855090659496),(932,3416427),(934,11142297321521979711530),(935,4021867631414115401768),(936,175929444204591),(937,8855419025868775497821),(940,1080949679992578107),(941,11142315338119512449038),(943,1396182408629731366),(945,132506722082992),(946,118211527385238),(947,126457864577158),(949,1121528814205984944),(950,1044962122311065775),(951,1121523864993988761),(953,80273946492974),(954,2892097),(955,3449143),(958,3481903),(962,1040432131183337622),(963,38689205292383034577305622),(964,1121530462063755417),(965,1117015865104793657),(966,213310893555784),(967,120409073827982),(970,12550627462),(971,96217603424395),(972,102816082477195),(973,14698111110),(980,1085494517078286505),(981,981886983818403975),(983,1040432130981970062),(989,74962293200719305290121384),(990,102816686727315),(992,3481969),(995,132506252378321),(996,1918659564040838266886),(997,32340684347767820887670790),(1000,3416435),(1008,131951059410991),(1010,136351858401432),(1011,1121529363693240532),(1012,123709890977992),(1014,136903694032953),(1015,9187577558973267247304),(1017,129204361674891),(1019,1914056233065988110),(1021,8486326530506415587462),(1025,828762948294213779),(1027,133603012305043),(1029,127007620407462),(1030,1121520016703504534),(1031,130307833176236),(1033,132502963167313),(1036,193521630584924),(1037,1085494518957400233),(1038,6863017558368784269427),(1041,1035946675981140168),(1045,136354877808745),(1047,13208413754460270772294),(1049,1121523315976634537),(1050,4132561606655254822952),(1051,1044962122311319752),(1053,1121530463808970968),(1055,75264561576132708304052391),(1056,75264561576132708304060583),(1057,198465338834984),(1058,1121528814205984976),(1059,6420160574466575908998),(1061,1441214006856900633),(1062,100615380738099),(1063,1040455773099180175),(1069,12618009843415447429145),(1070,792729753094414482),(1071,1666466560019808338),(1072,1080987619922960528),(1073,9187564043226314358984),(1076,118761684885575),(1077,118761685926041),(1078,1639371844329496620),(1079,8929206035155875692742),(1082,972895730301067417),(1086,101167351947411),(1087,1666466566462398514),(1090,1121523315238314134),(1091,9187564032779745624237),(1092,1044962122311344342),(1096,9187564045425740357849),(1098,842273746773524627),(1100,968382781602865235),(1101,134706416484541),(1102,225331384385906642157557702662),(1103,1085495067303846033),(1104,1085496168560664777),(1105,112443752355270242096283730),(1106,224857711607857),(1109,101167351930931),(1110,131951059804241),(1111,1089990971155439762),(1115,12618090910408166268950),(1117,1121528813870399686),(1121,1040432681274704047),(1123,222104838873135),(1124,1085468127255666827),(1125,1085463729074946190),(1126,120406792102030),(1128,1085463728604979342),(1129,1044962122311000233),(1132,8265118744350733107257),(1134,1103514961828012178),(1135,1950085030084952078),(1137,98416425255046),(1138,8633913992245169840270),(1139,1035946125889290383),(1140,1035946125889290374),(1142,6125438744705404038538038238920710),(1144,1040432681274695830),(1146,14429642890),(1147,8523413684433464967302),(1148,1441222253462552605),(1149,599232499111764944048062873734),(1153,9150620988537844391975),(1154,11437499272096421175334),(1157,136905573990457),(1158,9187577545776375971992),(1159,599232499111764944048062873743),(1160,127008760782983),(1161,12282159242),(1162,963870386017198219),(1163,100615649869962),(1164,1040432681274458250),(1165,8486511180284925698087),(1166,1121528813870399654),(1170,1121523862846480534),(1172,193521630584920),(1177,1085496168627437740),(1178,102814606057614),(1180,1085463729074913426),(1181,11745247375),(1182,1040455773099180166),(1183,1121523315976298665),(1184,127008760971335),(1185,118209245298823),(1186,85768417288283),(1191,9150593952648576835612),(1192,9150566928848098377817),(1196,1504261105521393734),(1198,968374537145409671),(1199,9799082127),(1201,968382784086392978),(1202,118210855911559),(1203,119857237205085),(1205,56826413423925238221193367),(1207,96218677297287),(1209,123159933321309),(1210,1040455770549117063),(1212,96768768532615),(1214,176479200354396),(1216,74962293200719306162569384),(1218,1612345848116207654),(1219,131955691233424),(1221,15704219723),(1224,1049465171511795922),(1225,96768768655499),(1227,128104850071694),(1228,968376736503939206),(1230,1121514518809747640),(1231,1080963972637270070),(1236,12322888965331752443921),(1239,13208386729564038815782),(1241,9664471121),(1246,1121528813467541680),(1247,599232499111769452597506064552),(1248,15435751495),(1250,133602945056915),(1251,136349643186265),(1253,1121530463808970936),(1254,828762948495360138),(1255,38689869460746877603864623),(1256,846818694760842776950768074774),(1258,1058442681200779430),(1261,134706416476340),(1263,4949432886693967323635782427803794),(1267,1040432681274720431),(1268,8523238036351483216022),(1269,1121529363692978356),(1270,1040449723772100783),(1271,11437499272096421175318),(1272,136901614297260),(1273,828762948898177171),(1275,1008926170479853643),(1276,1008927826593251472),(1283,828762948562706598),(1284,132502896590993),(1285,1058442681200550027),(1286,1914089222441812010),(1287,75264524655624065786445995),(1289,130304208887976),(1295,111829881547431942942285874),(1298,96768768483371),(1299,8929061902373466005673),(1300,1360113478899417105),(1302,96768164479022),(1304,1441222253194059793),(1305,1035907085978312785),(1308,819738704729284624),(1309,981863890114265169),(1312,131951127035928),(1314,1116992772810154000),(1316,100616455241785),(1318,1121528813870317752),(1324,1842003587367272488),(1325,111829881506892948957519927),(1327,98967926169768),(1328,108203104088588605979025455),(1330,9150639005135377129515),(1331,101167352037529),(1332,827016490277817631779909394449),(1333,9150422813660022513722),(1335,117657945514073),(1338,515043206896254624415253381260),(1339,128655343083563),(1341,14564253847),(1342,1035937327380496551),(1344,7896044216647773003834),(1345,1116971880478531599),(1349,8486484144393913065499),(1350,842273747645841542),(1351,74962256293718160435437736),(1352,8486466127797655748697),(1353,123159664599129),(1354,130872714015405558066536474),(1357,9150593984536695742522),(1358,9150566911255912357917),(1362,12322934004627232448526),(1363,10201538617),(1365,968374536943911051),(1366,102814740267142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c51281d706e5 0x5c35c86dd052e 0xdcc048807886a3 0x5d40b3801706a2) (w 0xa6438c816d0d72 0x25ba03cc6dd052e 0x244c13140918282 0x8dc16e8222852f)) (q (w 0x1d0c29e81470112 0xd642f14089949a 0x49419d848f0852 0xa662288613072e) (w 0x1960ed827500c9 0x1d3a0edc1dd0839 0x7144994275865a 0x6bc24b8478865b))) (q (q (w 0xd4611987848677 0x283a1acc0b311e1 0xbd40d64373892e 0xbd62f6841a835b) (w 0x85c209439792b2 0x13f2214c9e71186 0x15842cc820506fa 0x132c41a86310c66)) (q (w 0x440d0815509b2 0x70c09582f10066 0x1cfc22685a9135e 0xca422787d108a6) (w 0x1c92019c45d02ee 0x151c39241a18a8a 0x8160f5866a8387 0x1e1a194c5430e49)))) (q (q (q (w 0x10821bec2db06ba 0xf9c37d44518aae 0xf141e3837f0d1e 0x114e473810487cf) (w 0x153a233c50707a5 0x12bc16144cb89ea 0x22dc37742c38d8e 0x12d2257c3db07fa)) (q (w 0xafa0bac175062a 0x11bc39242bf802e 0x12d6028806c88df 0x5e2041c0170105) (w 0x5e60a9820904ce 0xf52268c1f113a9 0x13d411143d580aa 0x85e10b87248447))) (q (q (w 0x1c9226cc5190e49 0x13d428e446388c6 0x11a627a846889cb 0xb2a274c5090e49) (w 0x13d41cd42cb802e 0x108600b84208737 0x14aa275c0170a5d 0x13d41ca44ed802e)) (q (w 0xe6627a8398872b 0x1c92270c01709c1 0x5c16344f78a2e 0x138e00b84e2858f) (w 0x1112282c4f50fcd 0x13d44374445802e 0x113600b844c8a0f 0x113a1d4c0170751))))) (q (q (q (q (w 0x5c30a444f802e 0x143640387248a13 0xc0a28bc4f50bc9 0x5c333430389ea) (w 0x10de00b84368a33 0x166a28dc4f511f5 0x5c247451d89ea 0x147e27a889a891f)) (q (w 0x243a290c01711f1 0x5c253452789ea 0x14ae27a8840894f 0x144a18bc017062d) (w 0x5c2a84513802e 0x14c627a883e8a5f 0x4aa299c0170aa5 0x5c147412b802e))) (q (q (w 0x150e00b856a851f 0x28c22a2c0170add 0x5c0d84547802e 0xb6600b82d88363) (w 0x164a2a7c017139d 0x13d44df4551802e 0x155600b85a48aa7 0x289a2abc0170b5d)) (q (w 0x5c1b1455989ea 0x156e27a873686c7 0x1021bbc4f506ed 0x13d40b24041802e) (w 0x8c600b823082cb 0x53a052c4f50149 0x13d4051414f802e 0x13e27a804e8147)))) (q (q (q (w 0x237204fc4f5013d 0x13d44ed455d89ea 0xa8600b82a08abf 0x5da2b1c0170c1d) (w 0x5c0ad4177802e 0xc7600b831c82b7 0xe1a138c01704e1 0x5c1e84387802e)) (q (w 0x95612a872487a3 0x27aa0fbc1f70e49 0x13d406b456789ea 0xee600b83b881af) (w 0x62a2b5c4f5115d 0xf0a0c5c01709ea 0x5c06943c3802e 0x3de00b80f681a7))) (q (q (w 0x1c92023c4f5008d 0x5c23e40fb81f6 0x105e00b841688fb 0xa7a22ac01708a9) (w 0x5c080429f802e 0xb8e00b82e28203 0x192179c01705e5 0x5c2184065802e)) (q (w 0x34600b80d08863 0xd219bc017066d 0x5c0654035802e 0x13d400b83248197) (w 0xa6600b8298864b 0x13121bdc4f506f5 0x13d404444c589ea 0x10ee21d87248113)))))) (q (q (q (q (q (w 0x1c92220c0170881 0x13d404c42fb85f6 0x13d64e287248133 0x12f2214c4290e49) (w 0x5c01944bd802e 0x5e00b837c8067 0x464249819b0e99 0xcc417b85b10c52)) (q (w 0x1f043be844109c6 0x1d6436c411983be 0x2dc20184668337 0xc1e1428789060e) (w 0xcc612887770751 0x1427f802512c5 0x21841cd437d8182 0xdf6031837c8883))) (q (q (w 0x1c22233ca9d0e0d 0xc5c3844493938e 0x3ac1be8aac89ff 0x15de1be80088adf) (w 0x4022bdc4ab0665 0xfb41a9457f84d6 0xff42c3c3d705ae 0x12ac08280510af6)) (q (w 0x15ee02685ef0a9a 0xfb434283690e11 0xe3428383fd06d3 0x15ec24b845305fe) (w 0x414028804d0bde 0x70c2a684ab0176 0x155c1ed858685ff 0x141e255804d0bde)))) (q (q (q (w 0x120417f872704da 0x41402f805106fa 0xbfe2b780bb0a9a 0xd4c27883110ded) (w 0x123416b835509b6 0x75c082805107ae 0x43c22b840e89b7 0xf6c342836903d6)) (q (w 0x1341fb85ef09b6 0x17c0288507034a 0x2ec2a684ab020a 0x1bc2207c2ff0ade) (w 0x1d8c0b18423091e 0x17bc1ed83fd07f2 0xe342824457809a 0x75c22b44db87a6))) (q (q (w 0x103c39384db083a 0x1534082805f00a2 0xbfc2b780bb0386 0x1c9c3b7869c881f) (w 0x103c132826d04d6 0xbfe2bb853505fe 0xab4207c2af0201 0x86c44a82650396)) (q (w 0x2ec08286cd0b4e 0x15bc1be82ff0012 0xdf60eb80f485ff 0x1b3222bc2ff0b3a) (w 0xcc417f856f1556 0x115c15782ad03fe 0x1e6405081d50246 0x15bc17f818500c2))))) (q (q (q (q (w 0xcc6072879685ff 0xd040eb8a950c2d 0x1e5c004443d887a 0x8b420e44579286) (w 0x26609f809889b7 0x141e20d845d1419 0x18bc258845d0e25 0x14d60b384c30836)) (q (w 0x1c6a027c04f1045 0xe6229ac4bb0a6a 0x203c26a842505a6 0x10c00381a90976) (w 0x139c1c08a8e8733 0x74c28e83cd1426 0x4fc3b684df02ca 0x63401f800708d2))) (q (q (w 0x11320b2c4bb0352 0x12ec38d43818b52 0x4fc20f8098879b 0x24740e283728133) (w 0xcb6196847a838b 0x1c9c10485710899 0x264c09186df0d9a 0x5940e2832d09ce)) (q (w 0x3426584d30732 0x6a40c6853508d2 0x42c4fb400d8976 0x25c00c81658aaa) (w 0xffc22c401981fa 0xdce53d8104831b 0xdcc4358a75022d 0x63414689de86e7)))) (q (q (q (w 0x64272839b06e6 0x12cc02686130a9a 0x139c509841b0c5e 0x23dc23d893d0936) (w 0x59c26183cb02b2 0xc1e6853508d2 0xfc01d8043000e 0x203c0c282a9054a)) (q (w 0x134c26a833d05a6 0x660d484bb001a 0x284c13e80b313d1 0x14d423480191036) (w 0x6a425d800d09a6 0x11a410f893c831b 0x87e27282431332 0x9fc0448a7b1249))) (q (q (w 0x206c24b88bb10c6 0x63404d821e8113 0xaa4152803f0086 0x284c044800705a6) (w 0x135416780191036 0x340c281a909a6 0x12ec23485350006 0x1d40b284b28137)) (q (w 0x4ac20d81d70c5e 0x1aec091804d0c26 0x8ec016825d0a9a 0x22404d80fd012e) (w 0xcf400c881b1426 0x203c26a84d3059e 0x3415282a9030a 0xc021803b007e))))))) (q (q (q (q (q (q (w 0x11a40d481670986 0xe1e685350976 0x1c9c49e819d09d5 0x21404081050396) (w 0xaa4146822d0486 0x3615582a512ea 0x3417f84471269 0xb4c27283a90ca6)) (q (w 0x12041548099038a 0x284c27389750012 0x11a40c7832d0936 0x64426a84d30a6a) (w 0xe0d484bb0006 0x59c261815b0e35 0xc0d086fd0976 0x95423280fa8007))) (q (q (w 0x1aa425386a6801b 0x1b5c25386d48033 0x1c1c21f86ae805b 0x10e24189ae8077) (w 0x1b1203ac5fd0099 0xeac36940858a32 0x1a8426340898db2 0x192c1cf40978da6)) (q (w 0x1b241d586c28133 0x3ee0d286108137 0xeba03ac075116d 0xa6a07ec481092e) (w 0x14bc013407980f2 0xee01d86fa804f 0x1aba0adc1dd037d 0x59618b84bd08ce)))) (q (q (q (w 0x192c31581fb073d 0x99c134858d0ad2 0x46c0be8066831b 0x6760eb876a8323) (w 0x92a0d4c3b50de1 0x1452098c24d0262 0x37c27d8513045e 0x7d424e40df841a)) (q (w 0x38607082a0837f 0x13fa0fdc3a70729 0x131a106c97302c6 0x1bf210ec317043a) (w 0xf1210fc0a700ea 0x61c234422f8142 0x956159845e8477 0x53a12ec3450cf1))) (q (q (w 0x9ac0ed427d80aa 0xa8634886c30cf2 0x293441d823d0241 0x1c2211ec1f303e2) (w 0x216a10ec973043a 0x9b416342a986fe 0xb4e3ca8104859f 0xa4a196c54b08d1)) (q (w 0xcb449e429385ae 0x8643b9433d80c6 0x72c0318795055a 0x93c03a8434868b) (w 0x2404980a1015e 0x14f407e83db03f6 0x106c3bb87c102c2 0x1bbc09187950752))))) (q (q (q (q (w 0x90411a854d047e 0xb3c36640758472 0x1d4393844d0bae 0x4fc0908345055e) (w 0x18402f833d026e 0x24d4004407580c6 0xa940e84093845a 0x1b2a057c2af06fa)) (q (w 0x194c3bb84ed049e 0xb4441b84810752 0xa34121850f09ca 0x2449a82190102) (w 0x11a416980930142 0x2060a081230a96 0x184412882d90d85 0x7fc1d481a50eee))) (q (q (w 0xab4050810f021a 0x6143cc80ef122a 0x20637781230102 0x24e49a80b10011) (w 0x24c346894104e1 0x6142a584690dde 0x25041f3409383aa 0x1bbc1d485f90a9a)) (q (w 0x152c2348093021e 0xbbc18886fa8127 0x3cc11482f307ee 0x113c301810501b6) (w 0x24a09bc44d0bae 0x152c37781370142 0x20604081d303ae 0x204090899711a5)))) (q (q (q (w 0x1d4057854b08d2 0x414079821c8103 0x8c08681090222 0x247449e847f03fa) (w 0x8e234893f03a6 0x1a72049c14105a5 0x7f2057c6cd0636 0xa1c08680d5149a)) (q (w 0x124206ac59d122a 0x2ba09bc8630792 0xea43bb8009126a 0x24c05080d50246) (w 0x24fc09080230282 0x1d4040854b08d2 0x4fc11d84c48047 0x8e35d80750046))) (q (q (w 0xdea03ac1ff0a25 0xa143b74093818a 0xd940f584e0815f 0x50606886d881ab) (w 0x1c9a066c0cd0099 0xec36e41619526 0x7460b084ea8077 0x4ac22683d511bd)) (q (w 0x1a7410f86cc83f7 0x8760b3854483fb 0x47c13f802105b9 0x5ee0cb817a8043) (w 0x4e601081390241 0x41210fc32d0385 0x46c0c0405b80b6 0x8a644488328303)))))) (q (q (q (q (q (w 0x1c0028109108d 0x15a211ac0b901c6 0x40403281d9044e 0x9ac2808299088a) (w 0x6942e68406844f 0xebc08a891a8473 0x1b141b7848306b6 0x1f040e0890307ee)) (q (w 0x8b40ef841b0efa 0x454361423b81a2 0x1b2c362836f06b6 0x8b211fc22d03be) (w 0xe8408c4115822a 0x1e2c204835b1032 0x8fc2be8269022a 0x8ac11d8055148a))) (q (q (w 0x134309841b01a2 0x15a208ac7210472 0x19ca032c29900ca 0xa1453341198222) (w 0x8fe17f86ba8477 0x121c009889d025d 0x1184236847302a2 0x16c42cb861b0c52)) (q (w 0xc3418882db0bc6 0x4be25f86e48027 0xee41e1835d04b9 0x9061f0845082a3) (w 0x90e18080290a09 0x2072143c3e30841 0x66c080428d93e6 0xa960db87fa8337)))) (q (q (q (w 0x9c61388347091d 0x9262538249078d 0x13d2169c3810eb5 0x1d4c1a042ef827e) (w 0xc46135828e85e7 0x3742b1884d0a25 0x1c0c15d82f2865b 0x19621b80648577)) (q (w 0x2020a5c1590295 0x9fc1ce408185fe 0x7ac5224159924a 0x11342eb80f5058e) (w 0x62e48d818a85ff 0x1c82138ca6f04e1 0xbd4199433d8756 0xd160ee8a288667))) (q (q (w 0x1bf422a81090d61 0xdbe09f83ea868f 0xdce4d7873f0835 0x5a1bdc2650201) (w 0x29c1c0c6ef14de 0x1bf21cac6ef0d3a 0xd7408386b10a66 0x79c52c82468733)) (q (w 0xc3c080848f03c6 0x1b7c1ae871b0572 0xc6419384fe83c7 0xd2c22583df07ba) (w 0x12ac24786ef05b6 0x10442a6834903c6 0x1ac416d834b0732 0x1bbc1ae8395020e))))) (q (q (q (q (w 0x152c1f641e385ea 0xac1a580510f1e 0x1bbc16d835d05ea 0x233407889cc83cf) (w 0x1c9c5378105050a 0x1bbc1f684bd091e 0x4f410e81d48573 0x3c407480090692)) (q (w 0x1b7c08280db01da 0x4c32580de81db 0xf741de8001059a 0x91c39f864307be) (w 0x106c1d484bd091e 0x14407686fd061a 0x26a4015834b0d76 0x2840f386df05ea))) (q (q (w 0x1b3437782db06ba 0x12ac15c401383c6 0xc4c35d80510632 0xac029834b08ea) (w 0xbd418b80cd1352 0x6c400b80b307ba 0x78c36680130702 0x4e1ae86ef05b6)) (q (w 0xefc0008475048d 0x3941a440018152 0x1dd4165401781de 0x90a015c9b30842) (w 0x11ba029c497047a 0x75c0e040a98172 0x17602e88d081bf 0x3b634e82790e4d)))) (q (q (q (w 0x102a019c0330a0d 0xb2c494822b05ee 0x3c62e686110592 0x6c624e83f91075) (w 0xc5a0f1c35111e1 0x17bc1ab834f064e 0x68c07841e7809a 0x7b210ec4e309c2)) (q (w 0x1d7c15882b3029a 0x93a0f6c2cf07ee 0xb4c36942438142 0x15ac1ec42b98e02) (w 0x57c52f42d387ae 0x1aea0afc1d303aa 0x73435d41d39412 0x7d60fa86ba839b))) (q (q (w 0x1960d285cd00c9 0xbd621d83db0755 0xbde1c880bb07a5 0xc3624788130aad) (w 0x129a126c5bb0499 0x1aea007c00f0022 0x5f435d401183e2 0xc3e1c286ba82fb)) (q (w 0x1b02189c5190dfd 0xacc1644085810a 0xd540eb83008633 0x29c2fc85a2864f) (w 0x1aea042c0850752 0xd0c35d434b9196 0x5e616081788687 0x1bc21a8c2550591)))))))) (q (q (q (q (q (q (q (w 0x146451d43138626 0x6460f8819086af 0x3320f8c3ab0e19 0x57c47840cd8326) (w 0xe0615b83788327 0x4c21acc28506b1 0x78c0c941318b22 0x9e42b14193827e)) (q (w 0x9941a48100870b 0x7b21ccc429072b 0x175c16441ed8412 0x7ac1b284388737) (w 0xd6c07884e286cb 0xe76434895881e3 0x3c21d3c3f70d99 0x173418c83af8c72))) (q (q (w 0xed61e7855a8633 0xa6a0f6c1ed0d99 0xa34004416d82da 0xb7c35d428d827e) (w 0xfbc1f484dc85bf 0xef61ad83ab1032 0x124a1dfc0130d09 0xeac1ed816110ea)) (q (w 0x744050889882c3 0x9b422284fd0706 0xb5c0b086cd0412 0x1c8422e882b105e) (w 0x194438987270e36 0xea4321856d034a 0x12c4436817682c3 0x18d4326839f052a)))) (q (q (q (w 0x190c15882b30ad2 0x5341b941778752 0x40420e817702aa 0x68c13a41d188ba) (w 0x9dc160819909c6 0x57a0ccc48304e6 0x4f44ae8261042e 0x1a437d40c5818a)) (q (w 0x8f432f415f8e22 0xcec1e48301149a 0xb2a10bc49708f2 0x8520f4c26903d2) (w 0xc277421584fe 0xfe42af83d284eb 0x11fa0d8c49d0362 0x10042484277876a))) (q (q (w 0xcee1418558852b 0x3d21c1c9910a71 0x8760d28639043a 0x208c3f7837510bd) (w 0xf1623a85e2873f 0xcf639383e10679 0x148c1c183751145 0x10641ce807e8707)) (q (w 0x17cc32583830a1e 0xe7c176878d059a 0x20641ed83a10c1a 0x1b642528089082a) (w 0x190c02686130bde 0xeec22787490752 0xc5400780cc80ff 0x20641ef800108ea))))) (q (q (q (q (w 0x105416d872b154a 0x17bc36a86d90112 0x1c82000c04d0c26 0x13430989671032) (w 0x33653580968113 0x1bf2166c2d10a09 0xf0a154c69d0552 0xd7c1cb42d1938e)) (q (w 0x1c8434289c10dfa 0x4d609a86ba862b 0x1aea0a2c1b70289 0x4f435d41898312) (w 0x18e03186ba827b 0x1aea0e7c1cf0d75 0x6dc0c741f383e6 0x7560ea86ba831f))) (q (q (w 0x1aea0c2c1850d75 0x18435d413f827e 0x17e02f86ba80c3 0x1aea0e5c1cb0d75) (w 0x71c35d41c98392 0x5fe0bf86ba838f 0x1aea0a3c1b7028d 0x1fcc35d41a7834e)) (q (w 0xe5e0db858a8707 0x146a1cec7a90d75 0x6dc47b439f836e 0xf1e0db85268777) (w 0x1aea1e4c85d0d75 0x61c35d43cd9272 0xf3e49d86ba830f 0x1aea1eac1b70b55)))) (q (q (q (w 0x167435d43e992f2 0xfb63d786ba87d7 0x1aea1ffc76d0d75 0x281c35d440193da) (w 0x102e0db8742880f 0x154a0f7c1ef0d75 0x1dc35d441f836e 0x10e63cb86ba80ef)) (q (w 0x1aea21dc8c90d75 0x1e6435d443f9416 0xf2e0db83ca888b 0x1aea1fdc3fb0d75) (w 0x6dc53e408b8116 0x2f60db80bc888f 0x1aea1b6c36d0d75 0x19c35d44518f0a))) (q (q (w 0x11864f386ba80cf 0x105a19ac3350d75 0x6dc0a54417836e 0x104e20986ba8297) (w 0x1aea19bc1b7066d 0x234435d4465898a 0x5260a486ba88cf 0x1aea237c4cf0d75)) (q (w 0x10a435d44739286 0x11d626886ba8853 0x1aea1fac3f50d75 0x10f435d445788ae) (w 0x8f611e86ba887b 0x1aea0c8c1910d75 0x71435d41bf837e 0x24604886ba838b)))))) (q (q (q (q (q (w 0x1aea040c0810d75 0x239435d43318662 0x6060c086ba88f3 0x1aea0dbc1b70469) (w 0x14c35d423585de 0xbbe1b786ba80a7 0x1aea1acc3590d75 0x78c35d405d80ba)) (q (w 0xdbe1cc86ba83c7 0x1aea19dc33b0d75 0xa3435d41938326 0x24e04986ba851b) (w 0xe8a062c0c50d75 0x296c2314399885a 0x1cc421043a388b6 0x18440838109115a))) (q (q (w 0x48c0eb8a2c8843 0x11342dd8905083a 0xacc24284c888c7 0x5e407a808309c2) (w 0x120e086867288f7 0x6941c9836514d6 0x1b7436c86d50da6 0x66a173c24505ce)) (q (w 0x66e38181a50842 0x3d20d1c1a30991 0xef43894393855e 0x184431c87210e12) (w 0xef639384ab034a 0xd7429481070925 0x6942e6824503da 0xca40f6c44d0b76)))) (q (q (q (w 0xef426b81010692 0x1a121dec6df04da 0x404210c3490212 0x1c2413683bd03b6) (w 0x42c1a443bd8e4e 0xef413684858202 0x21fc4c843bd8e4e 0x23b2252c53f0a7a)) (q (w 0x4a412882070156 0x1d34018817a8963 0x117a018c6d50a86 0xc410482b30962) (w 0x160c0f480d10456 0x16a40d285cd03be 0xea4321844d0b76 0x117e20184a482f7))) (q (q (w 0x160c0f482670061 0x173436c814103be 0xc622685a9034a 0x11c406984810a81) (w 0xf5c1e982d706ea 0x11342dd82510142 0x1a120a0c3a90ada 0x107423181eb00be)) (q (w 0xeac40c83a108f6 0x1c24389872106b6 0x113430886390ae6 0x118e36f84ab034a) (w 0x1bbc0a0c4030281 0x1c4c0bd869d0252 0x148c068884b04ca 0x1c8410481a50b9a))))) (q (q (q (q (w 0xef425584630062 0xd242bf869c8063 0x1a2a0bdc10b021e 0xc2231c26b021e) (w 0x9ac01c403182f6 0xc6018832888e3 0x2ac2b0816f01c1 0x1a740a086ef040e)) (q (w 0x9440b4826504d6 0x1c4c37e8129120a 0x82422685bb0b52 0x38600881808157) (w 0x17fc13580a70499 0x117a053c2a90d3a 0x49c2b441418512 0x15fc21b89050566))) (q (q (w 0x6942e6829904d6 0xefa093c44d0b76 0x49c34e810d0282 0x190c38487130dfa) (w 0x152436f82090752 0x91401880e1077a 0x140434e40318652 0x152405586de81c3)) (q (w 0x5ec1948031077a 0x2ae0ed86848063 0x4c2093c1eb0231 0x241415982b1029a) (w 0x11342dd8101083a 0x5e41a841318412 0x4c4136826904ce 0xea42e685730c86)))) (q (q (q (w 0x11ac10481a5089a 0x50636f80310956 0x50416783050841 0xca439381a50b9a) (w 0x53608689148283 0x8a20b4c3b10db1 0x77c10e416f893e 0x1c220c0c6d9082a)) (q (w 0xc6439040a7814e 0x4c42b981790e12 0x12ac36f81a5089a 0x504291803108d6) (w 0x7a4133825482f3 0x82439080d10b06 0x11ac25586df040f 0x6942e685230062))) (q (q (w 0x5e40a083a90c86 0xf4c21f88f482f3 0x14e11e80a500a6 0x6fc13581d70055) (w 0x100c1fc869d093a 0xae384805307b6 0x19241a481d70735 0x12dc1d181070ed6)) (q (w 0xac3778137014e 0x5e436f82090dfa 0xae01881410a92 0x100c05a80a507a5) (w 0x3840ec806480a7 0xe8c09b40658d3a 0x190c03280530dde 0x1b7c38486fd0752))))))) (q (q (q (q (q (q (w 0x5e42a481410062 0x49c20e402b8056 0x14e36c802b08c6 0x81a032c4710261) (w 0x6941d485cd0c86 0x11ac255805300ca 0x50401580310a46 0x29e132848480a7)) (q (w 0x14c24b8891149a 0xca40a0802b0062 0x403f86ee8057 0xb9c369802b0dae) (w 0x79415887c88003 0x1074080812d00f6 0x11342dd890513de 0xc60d285cd03d2))) (q (q (w 0xc2029c02b02c1 0x24a40ba83db1216 0x113c3a481a50c22 0x117427c850f09fa) (w 0x1c4c10483a90c86 0xac02987210e36 0x25ca000c7090002 0x9ac34940538212)) (q (w 0x5d4135803080f7 0x13f422787490d3a 0x8241d4864308ba 0x438d8713021e) (w 0x639086df0056 0x173416780790aa1 0xac2268573034a 0x3dc33e40318412)))) (q (q (q (w 0x82c04c40798e16 0x241203fc7cb0b1a 0x14bc09484c10582 0x19e204cc7130412) (w 0x128a07bc691021a 0x1c2434e8319021a 0x4c4135826d034a 0x1b7c000846b0e42)) (q (w 0x423586df00ca 0x49e235818080cb 0x1a2c093810f0da5 0x436c857d1096) (w 0x49e03281a50b9a 0x1d442be80f10f15 0x18e42e6846b03be 0x91411c82b3034a))) (q (q (w 0xfdc08487e0825b 0xad409686ab0e3e 0x3c2096c2450472 0x11ac384812d0a46) (w 0x69439086390002 0x824025852f0566 0x19401581270e36 0x1734390884b0072)) (q (w 0xd3a000c065034a 0xb8c02a835f095a 0xe942444065868a 0x128c07040f18656) (w 0x68404481070212 0x5ec38487210002 0x22642184948003 0x38624783270839))))) (q (q (q (q (w 0x11740bb816d0319 0x1d242b6844d0ae6 0xea43218209089e 0xd54036412784d2) (w 0x1c240f6872680db 0x135c36f80310692 0x26436f40318002 0x16ec2d4871b0062)) (q (w 0x1c4a018c02b089a 0x7440984127824e 0x1c6c093844f0e92 0xac00084d70dbe) (w 0x1c6a018c0310a46 0x16ec01886df0132 0x5ec015844d0b52 0x26600888868063))) (q (q (w 0x19e1a1827500cd 0x155c29480f1098d 0xac408389c704de 0x9b416782b30692) (w 0x91438487130e4e 0x1b7c0d286510b9a 0x15a42a3868481e3 0x123c21581250212)) (q (w 0x19c34e8355062e 0xd2415881d7020e 0x914163841d0566 0x1c2436f81a50b9a) (w 0xc407881a10dfa 0x67c26340f18002 0x251415b80f50a66 0x1a7408383490d62)))) (q (q (q (w 0x1c2437e80f104d6 0x68436f81a50b02 0xc40d040f18062 0x3c60bd80f08063) (w 0x7743428031068d 0x1c6c53b87130982 0x1b7c015844d0b52 0x6b42ab403181e2)) (q (w 0xac408389c70a52 0xb3c1d382b30692 0x914384872704da 0x1734018846b09ae) (w 0x5ec36f8001034a 0x1a743b7813681e3 0x1b7c098826504d6 0xac234849708d6))) (q (q (w 0x49607880310002 0x38417d810714dd 0x10741a4870903ae 0x3c401880010202) (w 0x104c24e40e1824a 0x228427b84d905aa 0x3841328a4d1396 0xc400080f10056)) (q (w 0x7dc34240e1824a 0x11a420e828f03ae 0x4960d285cd0796 0x1c6c15988350c81) (w 0xc8c24e81d701ea 0x272c45084f705aa 0x9941338269149a 0x113c3a486df024a)))))) (q (q (q (q (q (w 0xf2c234845b09ae 0x914018800101c2 0x60bd802b01e2 0x62452f827f0519) (w 0x4fc19d83ed145a 0xfe41c582d48057 0x4243d54031852a 0x53a070c0bf00b6)) (q (w 0x67c1a040f18166 0x158c21680dd0a66 0x184c2c282b50aea 0x4960d285cd009a) (w 0xf0415c41278d5e 0x29940ad8682825b 0x50600086cc8263 0x10ba0adc1dd029d))) (q (q (w 0x43434441618742 0x26c1b283f30ce2 0x436486cb034a 0x5b61ed82928137) (w 0x1441e983d90e42 0x30c09f81930ab6 0x68c07a417586c6 0x43434181eb01aa)) (q (w 0x12f434683dd07be 0x18e440c835b0756 0x5d437781a50c22 0x147206ac4ab0136) (w 0x5de002813d017e 0x5e6234846506c5 0x66c0b182791481 0x5e406a871f097a)))) (q (q (q (w 0x26e04d81750dde 0xf6c1eb82cd05d5 0xcec1f280c3091e 0x50406180930136) (w 0xf4c0b683d881ab 0x4fc015855b00a2 0x30c049809b01aa 0x1a12015c35b0282)) (q (w 0x1c4c34e8013021a 0x69430882870027 0x3541ac8a6e81ab 0xac377835b091e) (w 0xf12015c1410136 0xb41768203114a 0xb5c17580d3083a 0x14fc1eb850f04ca))) (q (q (w 0x17bc1ed83a10a72 0xdd4026848f062e 0x115a016c0c311d2 0x34e061834d0f36) (w 0x16b402f81630059 0x48c0698377011e 0xcec47483e50ab6 0x30c049802b0136)) (q (w 0x14dc1e9402d8282 0x4fc20083ff04ee 0x26c0a080c3005a 0x352016c02b08d2) (w 0x1bbc232809b86b6 0x5040158469005a 0x4fc06983768057 0xb604980c30a3a))))) (q (q (q (q (w 0x1cc03081890b95 0x1c82069c1d704ca 0x20a015c7090056 0x3560ef80d10fda) (w 0x10240f880430331 0x160c22383d707b6 0x69431c83a90ada 0x34413282610246)) (q (w 0x5c48c40438186 0x21f4111811d0086 0x6540a780510b5a 0x3442c1844d04ca) (w 0xac0ef81410186 0xb4c0748348802f 0x10e08e80c3088e 0x65c021846b075d))) (q (q (w 0x48c04681bd0446 0x144130825f0b5a 0x3442c1814f04ca 0x69422685a903be) (w 0x148c0a080c30056 0x53c14e4017802e 0xd244be836a8087 0xacc2de408d92e6)) (q (w 0x55c1158a9b07c6 0x160c1d580cb0106 0x1bbc000835b01a2 0x5b601581df002e) (w 0xd6c0ef80cb0439 0x9ea0bcc46b02eb 0x87412384870b7e 0xd6c1d58083050e)))) (q (q (q (w 0x3442c1822b06c2 0x13430981df034a 0x1bbc0b685230107 0x5e0158001002e) (w 0x1c82015c3630281 0x31200bc709002e 0x30c17a40c580c6 0x220b6c0170282)) (q (w 0xc5c4b98331018a 0x2a4061816d06b6 0x64a062c0170282 0x31411a816d879e) (w 0x31600b81410186 0x64c22884e9109d 0x1a6c1d5417b827e 0x1bbc015817b0166))) (q (q (w 0x5ee00b8141018a 0x26e062809b0ddd 0x5fc4f884e908c1 0x24f4237806107da) (w 0x8d4194816d017e 0x5040bd809b027e 0x113204dc017018a 0x234084868504fa)) (q (w 0x5c0a081a10186 0x20a046c09b03be 0xac041c5230002 0xae04d808d0dde) (w 0x44cf80cb0d95 0x15424140c58136 0xfc41208617029e 0x1bbc36e86cf02d2))))))))) (q (q (q (q (q (q (q (q (w 0x234062835b03be 0x36c0ae40cb8136 0xd1402881050916 0xc642cf85c10eb6) (w 0x77c25e8a650e32 0x5c235832906b6 0x26c015808d0dde 0x12f438c40cb8196)) (q (w 0xacc09981710652 0x175c2d4836b0456 0xec449483f10c2e 0xd6c06580b30d36) (w 0x11ac00b8001018a 0x77c04686ef0056 0x23437780830136 0x5e38487210136))) (q (q (w 0x168a015c34d0059 0xf9c16d815f1522 0x23603180088107 0x26e0eb8a490839) (w 0x3d2062c39504c1 0x44408583490946 0xad41964017802e 0x1c82065c6770cda)) (q (w 0x11cc0044017802e 0xddc012851c8267 0x9606180bd05a6 0x2b20aec9850da9) (w 0x1f1c24c803d0942 0x2b61fe80170712 0x482089c7630225 0x4fc19d846908ea)))) (q (q (q (w 0x125c0a083ff05de 0xfcc186415f802e 0x1b0c365822d0d12 0xb7a0b4c0170002) (w 0x1eea0b6c0170006 0x7d40b6417b86da 0x5a400b81d300be 0x5a600b810d03ea)) (q (w 0x69430882d90e11 0x1bbc049804082db 0x24e0a0816d0e12 0x5b630885550e11) (w 0x12f2049c1690125 0x5a638c867d06ba 0x1a520bfc3c70209 0x10c436b86a9070a))) (q (q (w 0x16c1a486df01b6 0x173401780bf0212 0x6060868727034a 0x70429482730015) (w 0xd740ed82e1068a 0x15e4339805503ba 0x16a40d285cd009a 0x109c354400b889a)) (q (w 0x213414d41898cfa 0xd1433682b50ac6 0x6942e6818902e2 0x63622685730b52) (w 0x5fa098ca830261 0x2fc36f818d01d2 0x604098802f000a 0x152422685a90e12))))) (q (q (q (q (w 0xc720bfc0930282 0x94377872700a6 0x14e0a0804d0c26 0x50401282d90ddd) (w 0x1c24029804d0c26 0x6061ab8a3280a7 0x14e049817f00a5 0xbdc049c0d90521)) (q (w 0x30c016840103c6 0x1524234881b08ca 0x36600b80530282 0xad421680dd0879) (w 0x1b04344869f07e6 0x4fc35e86c30d96 0x17c086810908ce 0xba206ec0170002))) (q (q (w 0x13cc014880b05fa 0x126c140881b0972 0x4842098077073a 0x2405c81e30ab6) (w 0x5c23a8383051a 0x24a0bfc13f0a2e 0x10041da83d303c6 0x206c23f84650186)) (q (w 0x50409f817f08d2 0x5c02980d901ba 0x9e4086869c8127 0x4241a487270202) (w 0x14b41f7816081b3 0x18440f385210a52 0x1540ee835d0b9a 0x1b0c3658671034a)))) (q (q (q (w 0x123206ec0010d7a 0x1bbc1ed879b1366 0x184405982d90786 0xb4420d85ed034a) (w 0x37428b841101ba 0x14c04980d90822 0x43406640538e12 0x2544092894e819b)) (q (w 0x1a3c092868681b3 0x364247835504ae 0x3340d28017021a 0x1bea06ec0530212) (w 0x33406e8125824e 0x37638480530212 0x374093c10702d9 0xfcc0054161834a))) (q (q (w 0xd74021400b8dba 0x32c16b805503ba 0x36437780b310ea 0xf6c0d285cd07c2) (w 0x494021c47d0016 0x24c0b0847d0016 0x1c2406e814100a6 0xf1c112851c8017)) (q (w 0x402029c0c3073e 0x43c0858349154e 0xa3a005c7270016 0x3c2049c67307e2) (w 0x19cc049805503ba 0x19dc22a866c8127 0x32e22685a9068a 0x37633586470d25)))))) (q (q (q (q (q (w 0x1a42078c9b3050d 0x184407841258026 0x1bbc0928709034a 0x504083815f0056) (w 0xae084800b0216 0xdc41eb85370ec5 0x72404c87670eca 0xe342ad8121122e)) (q (w 0x23a410a80e30a22 0x57c061802d0662 0x42c0a081770676 0x3c6084800b002e) (w 0x3741f18181050d 0x1c24071810500a2 0x41c08489130012 0x1844377814102ee))) (q (q (w 0xac20d85ed034a 0x3c4005810b02be 0x1a3c034869281c7 0x58619f804c824b) (w 0x4bc1f180690de1 0xcc4050812502c2 0x1bbc02685fd01c6 0x57c083802b01e2)) (q (w 0x272015c00b0216 0x6bc0d5802913f2 0x41449280370242 0x39424b88850276) (w 0x30c004839f0a3a 0xde0db80170212 0x37204ec25d070d 0x27402a835d050e)))) (q (q (q (w 0x17b40d286110212 0x4b204ec6ef0836 0x97437880550a92 0x1bfc15f80690212) (w 0x13405085fd013a 0xdc37781b7073e 0xa42068504813b 0x11a425b88450606)) (q (w 0x27424b8109042e 0x5c0858107006e 0xa601581410016 0x19ec12e85190ced) (w 0xdc02a815a806f 0x9422686ef013b 0xf1c082810701d2 0xa428b80bf0212))) (q (q (w 0x42c0158141036e 0xc1c06480128053 0x1c24005814106b2 0x23c1fd4013821e) (w 0x5dc061802d11d2 0x5040bb879a8057 0x74c0fa8274811f 0x5c1dc815106aa)) (q (w 0x112c01586ef0896 0x1c2400980290282 0x4843e380988027 0xb41fe82150716) (w 0x2c0a0833b002e 0xc8419c81b48057 0x200c28887e9084a 0x75c13281cb137a))))) (q (q (q (q (w 0x2407a8101018a 0xcec0478439020a 0xaf42a4801302ee 0x2c0a080170692) (w 0xeb43e3402d8052 0xc02284ef084a 0x26f42e582590fd2 0x9fc07a81d7080e)) (q (w 0x3fc081836d0242 0xaf41a4802d1226 0xa40a0833b002e 0x2a2a001c0130016) (w 0x7fc0ae8513130a 0x44c12f81230902 0x4040eb8265080e 0xa40a0834901ea))) (q (q (w 0x106c39f86ef002e 0xc009802b0016 0xae0e886a88027 0xd2407a80d30201) (w 0xa40a080130172 0x2c0af80030996 0x102c11b841e8007 0x4e00b82c50a7a)) (q (w 0x4c1ed84c70625 0x94377810104ca 0xb62a489730692 0xc0a080bd00a5) (w 0x158c01586a6808b 0x106c31781a50b9a 0x28415f87128057 0x129a029c26504c2)))) (q (q (q (w 0x23e389871b1382 0x6635382db0031 0xf6c0298123011d 0xd2408082650026) (w 0x50401680450dde 0x11600580290006 0x9841ed80a102c1 0x2a0403e40538026)) (q (w 0x994142802b012e 0x1734291801709ae 0x9c289402b834a 0x28415a825f03fe) (w 0x48c04b81610032 0x15cc009805307b6 0x94377802b089a 0xc014802d008a))) (q (q (w 0x203200cc1410016 0x50400580c3015a 0x6341ed822e804f 0x19ec339801305b6) (w 0x3d408081dd04ca 0x152401386ef0692 0x640a080290222 0xc005804d0bfa)) (q (w 0xae26684ee804f 0xf540ae80e10319 0xc94287853b0902 0x28412f81ff0056) (w 0x1adc09181610f8e 0x4c02983db080a 0x3d408081d704ca 0x9c01286ef0692))))))) (q (q (q (q (q (q (w 0xa400b841b0e7e 0x640a0800b0006 0x6c402880de8027 0x56406185a90b5a) (w 0x4dc22681230f36 0x1524234891d1176 0x2c28b84970006 0x6c2001c0170026)) (q (w 0x30c492834906fa 0x4c0a08017092e 0x67200cc00b0052 0x132c09b80f5096e) (w 0xc00c80170692 0x2c01480130282 0x49a005c1a10007 0x4c2009c109034a))) (q (q (w 0x6622685a90086 0x2592012c0e10081 0xdd401d802f0f56 0x11f41ed83d307ae) (w 0x30c0268609004a 0xad403a8194804f 0x1b4c352807d0352 0x17340058013004e)) (q (w 0xb62013c141034a 0x694308800b004a 0x9601386ef0282 0x99428988ab0d21) (w 0x1f40d482b5070a 0x1c1c36980130d4a 0x5040d285cd004a 0x9e08580258016)))) (q (q (q (w 0x1434039813502f5 0x4040eb8265080e 0x5c194834901ea 0xa60018141004e) (w 0x24c0c481710195 0x4440d285cd089a 0x2c01380290057 0xc0a080250652)) (q (w 0x94001836e804b 0x9e0098141002e 0x362014c0030651 0x6426380cd021a) (w 0x4c4b980290e12 0x4e013800b0282 0xc1b780198216 0xac0a08017004a))) (q (q (w 0x5040d083290032 0x1c4a009c0030026 0x4f423c4019877e 0xca4004813300c6) (w 0x2a2012c0030282 0x30c1988025046a 0x62012c1410006 0x9601287090212)) (q (w 0x8d409f83cd13e1 0xc00b80250852 0x6ca012c1410026 0x2c00183290212) (w 0x9601286df0e12 0xca402686090701 0x1b7c005802512e6 0x10ec090400b8006))))) (q (q (q (q (w 0x1434039402586da 0xca40068025014e 0xc0a081a10016 0x842006c0170026) (w 0x54c0ec857302e2 0x40407a844d0312 0x3d40ee81188027 0x2c0858349001a)) (q (w 0x5c0888012802f 0xc00683290002 0x6005810b0692 0x84c00040038a9a) (w 0x3610c80008017 0x2009c54b0001 0x3bc000401781e6 0xa61538000804f))) (q (q (w 0x2015c0e70001 0x3ac000402d8556 0xee1568000805f 0x2021c1c30001) (w 0x614000404582fa 0x1d610d800080a7 0x203ec2a30001 0x1e54000408f8306)) (q (w 0x25e44a80008127 0x204cc9630001 0x25ac00040a7926a 0x2b611080008153) (w 0x2062c1870001 0x7bc00040c987d6 0x3362d380008197 0x2069c4450001)))) (q (q (q (w 0x7e400040d98f7a 0x37e281800081bb 0x2070c20f0001 0x6c00040e385ba) (w 0x39619a80008037 0x2073c25b0001 0xfd400040e9861e 0x3be0c8800081d7)) (q (w 0x2078c23f0001 0x8c00040818102 0x8601080008047 0x2079ca8d0001) (w 0x87c00040ff8272 0x1b2414f86708003 0xa0c09a80e28207 0x46629880e28227))) (q (q (w 0x24ca00cc0190e11 0x1b9a045c0ef0116 0x9fc071412782d2 0x44c02281cb0242) (w 0x11407f80ea8227 0x25cc08382a881ff 0xdfc366871b0a12 0xea42fc86ef0dfa)) (q (w 0x922096c0f10026 0x1c0416d8a1f06fe 0x4b436186ff0de2 0x1bbc1d485f90c86) (w 0x10c07880030026 0x4be34684c6825b 0x4c605f80630209 0xe6435140418082)))))) (q (q (q (q (q (w 0x39a099c6e70dc2 0x754516811703e6 0xd6c39080e900ba 0x134304813302ca) (w 0x2fc031813d018a 0xac013802f0012 0x106078804101b6 0x146423685250831)) (q (w 0x10c22e873f06fe 0xb6c37887010836 0x4c02ec6e30dfe 0x3c400180410e0e) (w 0xf8c0424041825a 0x2840588125018b 0x6c06980f281cf 0x14c089891681d3))) (q (q (w 0x1ce06c80728227 0x3cc01d82af06f6 0xe4c01d40d98226 0x32400d81d70267) (w 0x4c406c40c981a6 0x10409681130192 0x75c04685ca81b3 0x9940178027083a)) (q (w 0x9c017807301fe 0x10409680d9011b 0x36613582ca8083 0x1bbc08883150e35) (w 0x10400180f10026 0x28425a810481ff 0x1162096c04d0bde 0x136c1aa81d70892)))) (q (q (q (w 0x1bbc0878083025a 0x4c02685fd01de 0x43c26d408381e2 0x4c016808b03ae) (w 0xf6c0428038805b 0x10407f802d0106 0x10c07880030dde 0xe62bf8204805b)) (q (w 0x20e078891501a5 0x4940eb80d90d99 0x41400480a107d2 0x175c02685fd0dde) (w 0x20c0788003089a 0x1bf403487128107 0x1342fe81050142 0x1e2034c0f10dde))) (q (q (w 0x1c840348051062a 0x1bbc00980030222 0x1a6021804101e2 0x10408780830085) (w 0x16437e4079879e 0x5240b3871b0e26 0x4ca041c41b0c5e 0x4840eb81c7001a)) (q (w 0x1b4077834300ce 0x1e4002808300a2 0x1342f780690086 0x4c01680f10006) (w 0xb64c5850a801b 0x1bbc02686090dfa 0x4c006801701b6 0x22006c04301e2))))) (q (q (q (q (w 0x75c4c04067827a 0x25a034c2af01ea 0x244c07581050396 0x14e006813100a6) (w 0x40416482790409 0x43c390803b055e 0x11342eb80410222 0x752020c0530e4e)) (q (w 0x3cc069806104b2 0x3409880530082 0x19c01482968083 0x104014c027005e) (w 0x2fc131406d801a 0x18c04d81cc80f3 0x19c0368093017e 0x340208027005e))) (q (q (w 0x4c034803a8083 0x34020805300ee 0x2c01280f280a7 0x104006813100a6) (w 0x9600680290017 0x9407280790125 0x2c013802f00ce 0x1ca005c00d0082)) (q (w 0xabc08080c904ca 0x3400581130076 0x2c074800c804b 0x2340068131004a) (w 0x1c7a005c00d0016 0xf22006c6c9059e 0x218c0d880a9010e 0x6bc0d580110606)))) (q (q (q (w 0x11a40e280dd0242 0x9600580130086 0x114014c0810085 0xcf438440418016) (w 0x32029c0f10dde 0x360d285cd05fe 0x43c116824b0d99 0x34157803b03fe)) (q (w 0xea43bb84a90246 0x14c088801308d2 0x10407880230236 0x22006c0430016) (w 0x9c00580450122 0x340148041805e 0xf44384400d8016 0x184c0848163020e))) (q (q (w 0xa607886ef009a 0x832029c05f0195 0x28a014c0030052 0x10d202fc987080a) (w 0x14f4050824f095e 0xa2c02f851f013e 0x40c0308009021e 0xc157807d034e)) (q (w 0x17f4234893d0246 0x42c1d48777009a 0x3404880130052 0x46c022804100a6) (w 0x2c0788023023e 0x40c01c80f4801b 0x7ac12586708073 0x11c420e405f8582)))))))) (q (q (q (q (q (q (q (w 0x43c01c805f0d9a 0x3401d81ff0e42 0xea409187770052 0x2440098469127a) (w 0x8c02980450082 0x36021800b01e2 0xa602685ef06d1 0x92c24086bf0aad)) (q (w 0x103c01d81ff106e 0xa417c810f045a 0xc234844d0b76 0x1c9c02880530026) (w 0x440e781230696 0x940788023008a 0x2c011811f0082 0x36021800d01e2))) (q (q (w 0xfb40098469109d 0x4fc0788023008a 0x2e021800b001a 0x3610082670495) (w 0x8c40aa816b0111 0x1fdc20d40118a86 0x9601984a68047 0xfdc20e815700fd)) (q (w 0x2984321800f0372 0x940b583a90ada 0x11342dd8129001a 0x82c00a8564801f) (w 0x44136875f049e 0x3c0e081df118e 0x11342dd85a9001a 0x2984178802502e6)))) (q (q (q (w 0x4a425383a90ada 0xa0c09d80e2801b 0x2dc23b83d6801f 0x14aa008c403015e) (w 0x9940718147023a 0xea00ac00b01a2 0x4742b3402584a6 0xce07183d5028e)) (q (w 0x35201cc0b506ed 0x1ba437183ab07b6 0xcbc47181048083 0xd6c34b40458016) (w 0x1c24366831704d6 0x434001897303c2 0x424005844d0bae 0x24f40b7814480a7))) (q (q (w 0x15c0a6810480bf 0xcbc47a810480c3 0x8741db40638016 0x58c3f080230542) (w 0x59c2ae803a8047 0x2d453d80230a7a 0x14419940238a46 0xabc1328023020a)) (q (w 0xeec3f08417083a 0x11ac03180070006 0x4c23480530016 0xb9406080988047) (w 0x17a011c023000a 0x2c009802308d2 0x1c242c7869680bf 0x120407e826b0162))))) (q (q (q (q (w 0x24441cb841d020a 0x69431c805f02de 0x1f8400984690046 0x702011c00b00a6) (w 0x41402888191236 0x184c39080bb03be 0x14e22685a9009a 0xf6c46c83ab05e5)) (q (w 0x14c06b899d1046 0x4244b981e104ca 0x11342eb804d0c26 0x17f415486cc80a7) (w 0x153c380405f8dde 0x1c4c02f86c300c7 0xc02986ef021a 0x2c0118013009a))) (q (q (w 0x474185853c80a7 0x1c02fc0ad0aba 0xabc132803b008a 0x7ec20b833702ce) (w 0x2c02987e10046 0x99402f803a808b 0x105c19b8167055e 0x1f84022800503f6)) (q (w 0x8e005802300a6 0x1c8430988190e11 0x5c0158973009a 0x53a011c023008b) (w 0x16b402880c30096 0x9c4377404b889a 0xaec0ef81c10e12 0x15c082810d0142)))) (q (q (q (w 0x134309800b0212 0xc7a029c44d0b52 0x24f409180530fc2 0x16a400480030002) (w 0x2c011804b089a 0x97c13281e08003 0x53a029c0750172 0x16c08287e100a2)) (q (w 0x14c000805f817e 0x8c005844d0bae 0x14ac08e840a8003 0x414132801b01c6) (w 0x1c0a033c05703c2 0x1a14020801514d2 0x12c004806702c6 0x175c029804d0bde))) (q (q (w 0x2c0118001089a 0x8c005844d00be 0x46008823a8003 0x782000c0450001) (w 0x5d43c5401581f2 0x1c8408a846b01a2 0x29a011c00b0002 0x106003810d065e)) (q (w 0x3da022c17906c5 0x1c1c380827900ca 0x16a431c8013008a 0x11340d280d10bde) (w 0x8c000800b009a 0xf2c00540018e42 0x1bcc11386928047 0x9ac02c8694808b)))))) (q (q (q (q (q (w 0x114094824f086a 0x1d2422685bb0586 0x8cc01d4045889e 0x11c06b890d0516) (w 0xf6c1aa88230766 0x11e14a84c7062e 0x123c21180cf0d1d 0xd7402a81db00d6)) (q (w 0x1c6c084868503ba 0x1342f7857912ce 0x4c0228167008e 0x1a4448d831a808b) (w 0x11342dd80450d86 0x8c1bb80a1016a 0x4005801308d2 0x85c00c40458006))) (q (q (w 0x24009806108d2 0x62a022c001008a 0x13c24083db098e 0x4c14a897309e2) (w 0xc042298391071a 0xcbc037810900e2 0x11e00380bb020a 0x1bfa025c0c50d39)) (q (w 0x8c02586c300c6 0x1bbc001801308d2 0x2c0228041008e 0x124c26340458002) (w 0x184c2aa810912e6 0x4341b44047809a 0x11c05a810500a2 0x114001804d0bde)))) (q (q (q (w 0x90c082404b8026 0x19e41a980570376 0x1c041fb830513ee 0x1c1c3c586c30012) (w 0x2c1dd82d70096 0x16ec2eb804d0bde 0x11a40228003089a 0xe4023404b8026)) (q (w 0xe602580450006 0x1bfc184800d0e01 0x2c02580390d86 0x52c49e400d8026) (w 0x1b342a787128073 0x3437780390e36 0x4005801308d2 0x1040018046801b))) (q (q (w 0x2c00680450e12 0x3044b282d2801b 0x1a340fe4045800a 0x43416c40478dde) (w 0x112025c6ef008e 0x16c00c40458006 0x8c02685fd01ce 0x1bbc00184690002)) (q (w 0x660068013008a 0x11400c80fb0095 0x41200cc00d0006 0x4dc48880470162) (w 0x114377854f0dfe 0x4c23487010006 0x2c00680190d86 0x25cc097400d8002))))) (q (q (q (q (w 0x1c1a00cc109021a 0x942b3402380ba 0xfc08b892501c2 0x3c008891d092e) (w 0x16b41bb800912be 0x227c09040098186 0xc41978433092e 0x1c03a80bd042a)) (q (w 0x30c000800b0012 0x257c01440098b5a 0x110c01d400f80a2 0x1f9440d818f0242) (w 0x1d402080bd019a 0x16b4004800f000e 0xc234800b0186 0x26000800d0026))) (q (q (w 0x484047840f0075 0x19d2007c01b1226 0x3cc02b809d03b6 0x3c1528285020a) (w 0x99413f8283089a 0x11a400581370066 0x400680130006 0x642aa400f8012)) (q (w 0x284059868d13a2 0x4602686130bfa 0x4344b9812f0e11 0x41402880290212) (w 0xc004800f0022 0x19d2004c00d0026 0x99420e81dd006e 0x11a409b80e30476)))) (q (q (q (w 0x1b944b98034801f 0xb6409381070dc2 0x8c02686130aaa 0x74169800f1222) (w 0x16c0828051003e 0xc0048005017e 0x2c006801308d2 0x25cc1bc40018002)) (q (w 0x36c009804d0c12 0x600080170056 0x2002c32f0209 0x175c00a40098222) (w 0x2c006c44d0d9a 0x4613280aa801f 0xf44118367071e 0x3c0a5891d0922))) (q (q (w 0x4c234800107fa 0x2aa007c0090016 0x2c004800f045a 0x5600a86cc801f) (w 0x774366854300f5 0x5200cc0ab1472 0x175c00c80158072 0x41422680510222)) (q (w 0x11a4000800f018e 0x12007c00b0026 0x1600380bb0222 0x494055826b0d99) (w 0x7e377804d0bfa 0xcbc08280a1002a 0x1422685d70012 0x400780070006))))))) (q (w 0x1e005801308d2 0x252007c0030881 0x203400780a5052a 0x16b44af80c307fa) (w 0x1f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835123),(1,219),(2,8302003191761444323375),(3,819739804778414195),(4,1187955),(5,46),(6,131953610391599),(7,75263934274218370958246003),(8,12416319535),(9,235),(11,1794203),(12,8486322012611122946062),(13,136901480046743),(15,4665494015381259272159530852933654),(16,136901480063111),(19,1269899),(22,12766200804547840630810),(23,1269907),(25,616566985831082195159677296687),(29,103366039781530),(33,114),(34,118207835857011),(36,1116971880478548015),(38,428),(73,1269894),(85,9664135215),(111,968375087236604039),(113,136901547188390),(118,16644243513),(140,75264487744095128357593203),(149,26391433527334),(155,9187564043226314358899),(167,15975704609030874193934),(267,9187564043226314358928),(278,136351656902713),(392,1441182120482643985),(441,517972787999858726),(523,131951059501103),(526,458800),(550,432),(564,15705333875),(691,1121523862913581171),(724,3547439),(726,118209782169742),(740,10334953487),(747,3547457),(772,3514715),(1008,131951059410991),(1164,1040432681274458250),(1166,1121528813870399654),(1199,9799082127),(1308,819738704729284624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x2ac0a782790091 0x1444af800f089a 0x1a7406185ad000a 0x41400d803a800b) (w 0x704095805102ce 0xabc13280e30246 0x113420b841d0b52 0x44019400f8fc2)) (q (w 0x2c234800f026e 0x5607680aa801f 0x1c0028111001e 0x1600580010026) (w 0x172400f4007808a 0x11a400682170032 0x44400580130006 0x2aa001c0070002))) (q (q (w 0xc11680078222 0x1a001c0010016 0x41400e80e304ca 0x3b4003400d817e) (w 0x2c0028003001a 0x43c00040038002 0x46412f40038006 0x1b34188869c800b)) (q (w 0x11342eb80ab1472 0x12003c0090016 0xc01780271232 0xc04980bf0022) (w 0x24c00140058016 0x3e0a1891c801b 0x4637383730dc9 0xb437a83730de5)))) (q (w 0x159c09184810022 0x182413280e301be 0x36c010804d0156 0x14006800f002e) (w 0x11a40018009000e 0x52001c00b0026 0x43c00580030012 0x430002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h39 h55 h59 h61 h62 h79 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1239,Z2257,Z3733⟩,⟨(R u65 Z434 65),Z1428,Z2647,Z3915⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1829 98),(R u125 Z2944 125),Z4136⟩,⟨Z1053,Z2077,Z3451,Z1053⟩⟩,⟨⟨(R u65 Z128 65),(R Z1285 u81 81),(R u125 Z2321 125),Z3789⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),Z2690,Z3945⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1901 u97 97) u103 103),(R (R Z3017 u114 114) u126 126),(R (R Z4164 u62 62) u126 126)⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3538,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R u63 Z2388 63),Z3835⟩,⟨(R u79 Z556 79),(R u32 Z1617 32),(R Z2749 u119 119),Z4040⟩,⟨Z962,(R u98 Z1949 98),(R Z3123 u128 128),Z962⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2191 u59 59),Z3589,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1392 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3882⟩,⟨Z638,Z1766,(R Z2883 u55 55),Z4114⟩,⟨(R u82 Z1008 82),Z2025,Z3317,(R u82 Z1008 82)⟩,⟨Z1192,Z2229,Z3639,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1248,Z2266,Z3739⟩,⟨(R u65 Z446 65),Z1440,Z2655,Z3923⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1839 98),(R u125 Z2956 125),(R (R Z4140 u62 62) u126 126)⟩,⟨Z1065,Z2091,Z3488,Z1065⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1297 18),Z2330,Z3799⟩,⟨Z528,(R u125 Z1491 125),(R Z2699 u114 114),Z3956⟩,⟨Z935,(R u34 Z1911 34),(R Z3092 u59 59),Z935⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3543,(R u82 Z1109 82)⟩⟩,⟨⟨Z247,Z1355,(R u63 (R u39 Z2399 39) 63),Z3841⟩,⟨Z565,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2778 u50 50) u62 62),Z4046⟩,⟨(R Z967 u81 81),(R u39 Z1969 39),(R u127 (R u125 Z3164 125) 127),(R Z967 u81 81)⟩,⟨Z1161,Z2198,Z3596,Z1161⟩⟩,⟨⟨(R Z377 u16 16),(R u32 Z1399 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3886⟩,⟨(R u79 Z648 79),(R (R Z1794 u97 97) u103 103),Z2904,Z4120⟩,⟨Z1025,Z2053,Z3328,Z1025⟩,⟨(R u32 Z1200 32),Z2235,Z3682,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1259 u17 17),Z2276,Z3758⟩,⟨(R u65 Z452 65),(R Z1446 u96 96),(R Z2670 u50 50),Z3931⟩,⟨(R u80 (R u79 Z812 79) 80),(R u39 Z1866 39),Z2968,Z4156⟩,⟨(R Z1074 u81 81),Z2103,Z3495,(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1311,Z2356,Z3810⟩,⟨(R u79 Z543 79),(R u32 Z1501 32),(R (R Z2722 u55 55) u61 61),(R (R Z3960 u62 62) u126 126)⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),Z3111,(R Z940 u17 17)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3564,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),(R Z2460 u16 16),Z3858⟩,⟨(R Z590 u16 16),(R u98 Z1736 98),Z2795,Z4055⟩,⟨(R u18 Z974 18),(R (R u39 Z1983 39) u55 55),(R u63 Z3235 63),(R u18 Z974 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3616,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z388 80),(R u32 Z1406 32),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨(R u79 Z659 79),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z4124⟩,⟨Z1038,(R Z2059 u103 103),Z3337,Z1038⟩,⟨Z1212,Z2241,Z3688,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1267,(R Z2300 u61 61),Z3765⟩,⟨(R Z506 u66 66),Z1464,Z2679,Z3937⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1877 u33 33),Z2995,Z4160⟩,⟨(R u18 Z1082 18),(R Z2114 u97 97),Z3517,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),(R Z2378 u126 126),Z3826⟩,⟨(R u79 Z550 79),Z1532,Z2733,Z4032⟩,⟨Z951,(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z951⟩,⟨Z1132,Z2166,Z3577,Z1132⟩⟩,⟨⟨Z329,Z1381,(R (R Z2482 u111 111) u128 128),Z3868⟩,⟨(R u80 Z610 80),(R u39 Z1751 39),Z2872,Z4061⟩,⟨(R u82 Z997 82),(R u39 Z2016 39),(R u63 (R u32 Z3271 32) 63),(R u82 Z997 82)⟩,⟨(R u32 Z1184 32),(R (R Z2222 u111 111) u123 123),Z3620,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1413 32),(R (R Z2641 u119 119) u123 123),Z3909⟩,⟨(R Z695 u16 16),(R u34 Z1814 34),(R (R Z2934 u59 59) u61 61),Z4130⟩,⟨(R Z1046 u17 17),Z2067,Z3397,(R Z1046 u17 17)⟩,⟨Z1227,Z2252,Z3719,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1242,Z2259,Z3735⟩,⟨(R u65 Z440 65),Z1429,Z2652,Z3916⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1836 98),(R u125 Z2945 125),Z4137⟩,⟨Z1057,Z2080,Z3452,Z1057⟩⟩,⟨⟨(R u65 Z129 65),(R Z1286 u81 81),(R u125 Z2322 125),Z3791⟩,⟨Z516,(R u125 Z1480 125),Z2691,Z3950⟩,⟨Z917,Z1905,Z3071,Z4165⟩,⟨(R u18 Z1094 18),(R u34 Z2132 34),Z3539,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1337,(R u63 (R u39 Z2390 39) 63),Z3837⟩,⟨(R u79 Z557 79),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2753,Z4041⟩,⟨Z963,(R u98 Z1950 98),(R u127 (R u125 Z3161 125) 127),Z963⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2193 u59 59),Z3591,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1393 u95 95) u123 123),Z2525,Z3883⟩,⟨(R u79 Z645 79),Z1780,(R Z2884 u55 55),Z4115⟩,⟨(R u82 Z1009 82),Z2028,Z3318,(R u82 Z1009 82)⟩,⟨(R u32 Z1196 32),Z2230,Z3641,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1251,Z2268,Z3741⟩,⟨(R u65 Z447 65),(R Z1441 u96 96),Z2656,Z3924⟩,⟨(R u80 (R u79 Z807 79) 80),Z1852,(R u125 Z2957 125),Z4153⟩,⟨(R Z1070 u81 81),Z2093,Z3489,(R Z1070 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1299 18),Z2331,Z3800⟩,⟨Z532,(R u125 Z1493 125),Z2700,Z3957⟩,⟨Z936,(R u34 Z1916 34),(R Z3093 u59 59),Z936⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3546,(R u82 Z1113 82)⟩⟩,⟨⟨Z276,(R (R Z1363 u31 31) u59 59),Z2435,Z3847⟩,⟨Z569,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2779 u50 50) u62 62),Z4048⟩,⟨(R Z969 u81 81),(R (R u39 Z1979 39) u55 55),(R u127 (R u125 Z3165 125) 127),(R Z969 u81 81)⟩,⟨Z1167,Z2200,Z3613,Z1167⟩⟩,⟨⟨(R Z378 u16 16),(R u32 Z1400 32),Z2594,Z3895⟩,⟨(R u79 Z656 79),(R (R Z1795 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z4121⟩,⟨Z1027,Z2054,Z3331,Z1027⟩,⟨(R u32 Z1202 32),Z2236,Z3683,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1262,Z2285,Z3762⟩,⟨Z455,Z1447,(R Z2671 u50 50),Z3934⟩,⟨(R u80 Z814 80),(R u39 Z1867 39),Z2969,(R (R Z4157 u62 62) u126 126)⟩,⟨Z1076,Z2106,Z3496,Z1076⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),Z2357,Z3813⟩,⟨(R u79 Z544 79),(R u32 Z1502 32),(R (R Z2724 u55 55) u61 61),Z4017⟩,⟨(R Z941 u17 17),(R u98 Z1932 98),Z3112,(R Z941 u17 17)⟩,⟨(R u82 Z1121 82),(R u98 Z2158 98),Z3572,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 Z307 39),Z1369,(R u80 Z2474 80),Z3860⟩,⟨(R u80 Z597 80),(R u98 Z1739 98),(R (R Z2801 u114 114) u126 126),Z4056⟩,⟨(R u18 Z981 18),(R (R u39 Z1984 39) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 Z981 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3617,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z393 80),(R u32 Z1407 32),(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨(R u79 Z660 79),(R u34 Z1810 34),(R Z2911 u128 128),Z4127⟩,⟨Z1039,(R Z2060 u103 103),Z3339,Z1039⟩,⟨Z1215,Z2242,Z3697,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1273,(R Z2302 u61 61),Z3773⟩,⟨(R Z507 u66 66),(R (R Z1469 u31 31) u61 61),Z2680,Z3938⟩,⟨(R u82 Z906 82),Z1887,Z3007,(R (R Z4161 u62 62) u126 126)⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3521,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1328 82),(R Z2379 u126 126),Z3829⟩,⟨(R u79 Z551 79),Z1534,(R u125 Z2735 125),(R (R Z4033 u62 62) u126 126)⟩,⟨Z952,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z952⟩,⟨Z1135,Z2170,Z3579,Z1135⟩⟩,⟨⟨(R u79 Z331 79),(R Z1388 u95 95),Z2488,Z3875⟩,⟨Z618,(R u39 Z1763 39),Z2878,Z4062⟩,⟨(R u82 Z998 82),(R u39 Z2019 39),(R u63 Z3272 63),(R u82 Z998 82)⟩,⟨(R u32 Z1187 32),Z2223,Z3632,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z421 1),Z1418,(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨(R u80 Z699 80),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z4131⟩,⟨(R Z1048 u17 17),Z2070,Z3399,(R Z1048 u17 17)⟩,⟨(R Z1229 u96 96),Z2254,Z3721,(R Z1229 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1245,Z2261,Z3737⟩,⟨(R u65 Z441 65),Z1430,Z2653,(R (R Z3917 u62 62) u126 126)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1837 98),Z2946,Z4138⟩,⟨Z1063,Z2083,Z3456,Z1063⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R Z2324 u111 111),Z3792⟩,⟨Z521,(R u125 Z1482 125),(R Z2696 u114 114),Z3952⟩,⟨Z924,(R u34 Z1906 34),Z3085,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3540,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R u63 Z2394 63),Z3839⟩,⟨Z558,(R u32 (R Z1628 u31 31) 32),Z2756,Z4044⟩,⟨(R Z964 u81 81),Z1955,(R u127 (R u125 Z3162 125) 127),(R Z964 u81 81)⟩,⟨Z1156,(R Z2195 u59 59),Z3594,Z1156⟩⟩,⟨⟨(R Z349 u103 103),Z1394,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3884⟩,⟨(R u79 Z646 79),Z1792,Z2897,Z4118⟩,⟨(R u82 Z1011 82),Z2031,Z3325,(R u82 Z1011 82)⟩,⟨(R u32 Z1197 32),Z2232,Z3661,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1254,Z2271,Z3745⟩,⟨(R u65 Z449 65),(R Z1443 u96 96),Z2664,Z3929⟩,⟨(R u80 (R u79 Z808 79) 80),(R u39 Z1854 39),(R Z2962 u123 123),Z4154⟩,⟨(R Z1071 u81 81),Z2094,Z3491,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1302 18),Z2333,Z3803⟩,⟨(R Z533 u15 15),(R Z1494 u95 95),Z2710,Z3958⟩,⟨Z937,(R u34 Z1917 34),(R Z3094 u59 59),Z937⟩,⟨(R u82 Z1114 82),(R u98 Z2152 98),Z3553,(R u82 Z1114 82)⟩⟩,⟨⟨Z281,(R (R Z1364 u31 31) u59 59),(R Z2458 u16 16),Z3849⟩,⟨Z574,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2782,(R (R Z4049 u62 62) u126 126)⟩,⟨(R u18 Z971 18),(R (R u39 Z1981 39) u55 55),(R u127 (R u125 Z3166 125) 127),(R u18 Z971 18)⟩,⟨(R Z1176 u95 95),Z2205,Z3614,(R Z1176 u95 95)⟩⟩,⟨⟨Z386,(R u32 Z1401 32),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨(R u79 Z657 79),Z1799,(R (R Z2907 u119 119) u128 128),Z4122⟩,⟨Z1032,Z2056,Z3333,Z1032⟩,⟨Z1205,Z2239,Z3684,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1264,(R Z2297 u61 61),Z3763⟩,⟨Z471,Z1452,(R Z2673 u50 50),Z3935⟩,⟨(R u80 Z821 80),(R u39 Z1868 39),(R (R Z2991 u50 50) u62 62),Z4158⟩,⟨(R u18 Z1077 18),(R Z2111 u97 97),Z3498,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2368,Z3817⟩,⟨(R u79 Z545 79),(R u32 Z1503 32),(R (R Z2726 u55 55) u61 61),Z4023⟩,⟨Z948,(R u98 Z1936 98),Z3113,Z948⟩,⟨Z1126,(R u98 Z2160 98),Z3574,Z1126⟩⟩,⟨⟨(R u39 Z310 39),Z1370,(R u80 Z2476 80),Z3861⟩,⟨(R u80 Z598 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u114 114) u126 126),Z4059⟩,⟨(R u18 Z983 18),Z2011,(R u63 Z3269 63),(R u18 Z983 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2220 u123 123),Z3618,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R u32 Z1411 32),Z2623,Z3907⟩,⟨Z669,(R u34 Z1811 34),Z2912,Z4128⟩,⟨Z1043,Z2064,Z3341,Z1043⟩,⟨Z1218,Z2243,Z3716,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1274,(R u125 Z2308 125),Z3786⟩,⟨(R Z509 u66 66),(R (R Z1470 u31 31) u61 61),Z2681,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u82 Z907 82),(R (R Z1899 u97 97) u103 103),(R (R Z3012 u114 114) u126 126),Z4162⟩,⟨(R u18 Z1087 18),Z2117,Z3524,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R Z2380 u126 126),Z3830⟩,⟨Z554,(R (R Z1549 u96 96) u126 126),Z2736,Z4034⟩,⟨Z960,(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),Z960⟩,⟨(R (R Z1151 u31 31) u55 55),Z2174,Z3582,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R (R Z1389 u95 95) u123 123),Z2499,Z3880⟩,⟨Z628,(R u39 Z1764 39),(R Z2880 u55 55),Z4063⟩,⟨(R u82 Z1000 82),(R u39 Z2020 39),(R u63 (R u32 Z3273 32) 63),(R u82 Z1000 82)⟩,⟨(R u32 Z1190 32),Z2224,Z3635,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1423,(R (R Z2645 u119 119) u123 123),Z3913⟩,⟨Z722,(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),(R (R Z4132 u62 62) u126 126)⟩,⟨Z1051,Z2074,Z3422,Z1051⟩,⟨(R Z1234 u96 96),Z2255,Z3722,(R Z1234 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1247,Z2265,Z3738⟩,⟨(R u65 Z443 65),Z1436,Z2654,Z3918⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1838 98),Z2948,Z4139⟩,⟨Z1064,(R Z2086 u33 33),Z3458,Z1064⟩⟩,⟨⟨Z139,(R u18 Z1293 18),Z2329,Z3794⟩,⟨Z522,Z1490,(R Z2697 u114 114),Z3955⟩,⟨Z926,(R u34 Z1910 34),Z3091,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3542,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1343,(R u63 (R u39 Z2396 39) 63),Z3840⟩,⟨Z562,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2757,Z4045⟩,⟨(R Z966 u81 81),(R u39 Z1965 39),(R u127 (R u125 Z3163 125) 127),(R Z966 u81 81)⟩,⟨Z1158,(R Z2196 u59 59),Z3595,Z1158⟩⟩,⟨⟨Z360,(R u32 Z1395 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3885⟩,⟨(R u79 Z647 79),(R (R Z1793 u97 97) u103 103),Z2898,Z4119⟩,⟨Z1023,Z2051,Z3327,Z1023⟩,⟨(R u32 Z1199 32),Z2233,Z3680,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1256 u17 17),Z2275,Z3756⟩,⟨(R u65 Z450 65),(R Z1445 u96 96),Z2665,Z3930⟩,⟨(R u80 (R u79 Z810 79) 80),(R u39 Z1855 39),Z2965,Z4155⟩,⟨(R Z1072 u81 81),Z2102,Z3493,(R Z1072 u81 81)⟩⟩,⟨⟨Z194,(R u18 Z1306 18),(R Z2354 u62 62),Z3806⟩,⟨(R u79 Z539 79),Z1500,(R (R Z2721 u55 55) u61 61),Z3959⟩,⟨(R Z938 u17 17),(R u34 Z1918 34),(R Z3096 u59 59),(R Z938 u17 17)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3561,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1366 u31 31) u59 59),(R Z2459 u16 16),Z3854⟩,⟨Z585,(R u98 Z1735 98),Z2783,Z4054⟩,⟨(R u18 Z972 18),(R (R u39 Z1982 39) u55 55),(R (R u125 Z3175 125) u126 126),(R u18 Z972 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2211,Z3615,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z387 80),Z1404,(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨(R u79 Z658 79),(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),(R (R Z4123 u62 62) u126 126)⟩,⟨Z1037,Z2057,Z3335,Z1037⟩,⟨Z1211,Z2240,Z3686,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1265,(R Z2299 u61 61),Z3764⟩,⟨Z497,Z1455,Z2678,Z3936⟩,⟨(R (R u80 Z829 80) u96 96),Z1872,Z2994,Z4159⟩,⟨(R u18 Z1081 18),(R Z2112 u97 97),Z3506,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1323 82),Z2370,Z3823⟩,⟨Z548,(R u32 Z1512 32),(R u125 Z2731 125),Z4030⟩,⟨Z950,(R u98 Z1937 98),Z3117,Z950⟩,⟨Z1129,(R u98 Z2163 98),Z3575,Z1129⟩⟩,⟨⟨(R u79 Z328 79),Z1375,(R u80 Z2479 80),Z3866⟩,⟨Z607,Z1746,Z2859,Z4060⟩,⟨(R u18 Z985 18),(R u39 Z2013 39),(R u63 Z3270 63),(R u18 Z985 18)⟩,⟨Z1182,(R (R Z2221 u111 111) u123 123),Z3619,Z1182⟩⟩,⟨⟨Z406,(R u32 Z1412 32),Z2630,Z3908⟩,⟨(R Z694 u16 16),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z4129⟩,⟨(R Z1044 u17 17),Z2065,Z3357,(R Z1044 u17 17)⟩,⟨Z1224,Z2250,Z3718,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1277,(R u125 Z2319 125),Z3787⟩,⟨(R Z511 u66 66),(R (R Z1471 u31 31) u61 61),Z2682,Z3944⟩,⟨(R u82 Z910 82),(R (R Z1900 u97 97) u103 103),(R (R Z3016 u114 114) u126 126),Z4163⟩,⟨(R u18 Z1088 18),(R u34 Z2125 34),Z3536,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),(R u63 Z2385 63),Z3833⟩,⟨(R u79 Z555 79),(R (R Z1550 u96 96) u126 126),(R u125 Z2744 125),Z4039⟩,⟨Z961,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),Z961⟩,⟨(R (R Z1153 u31 31) u55 55),Z2179,Z3587,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1390 u95 95) u123 123),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3881⟩,⟨Z637,(R u39 Z1765 39),(R Z2881 u55 55),(R (R Z4064 u62 62) u126 126)⟩,⟨(R u82 Z1007 82),(R u39 Z2021 39),(R u63 (R u32 Z3274 32) 63),(R u82 Z1007 82)⟩,⟨(R u32 Z1191 32),Z2228,Z3637,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z426 1),Z1424,(R (R Z2646 u119 119) u123 123),Z3914⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1828 98),(R u125 Z2943 125),Z4135⟩,⟨Z1052,Z2076,Z3439,Z1052⟩,⟨Z1235,Z2256,Z3724,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
