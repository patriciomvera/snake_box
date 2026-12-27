import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2570490 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115288719513) (lf 794717) (lf 3187075)) (node (lf 5570256915) (lf 47834057990151) (lf 132507057873101) (lf 133051376877596)) (node (lf 990895282651873420) (lf 8781650092016033906830) (lf 1121530463204868280) (lf 131953878499386)) (node (lf 129205167022219) (lf 66526963769429) (lf 3309881) (lf 138553095848026))) (node (node (lf 11208302727) (lf 103366643826842) (lf 1876195) (lf 9663963152)) (node (lf 5838659603) (lf 7047028807) (lf 1974385) (lf 14630469667)) (node (lf 794689) (lf 63228026183699) (lf 25636634718) (lf 13825065027)) (node (lf 1071952929991475342) (lf 12765570287955625000986) (lf 3211591) (lf 16644874360))) (node (node (lf 11476770955) (lf 105565801365660) (lf 66527500755017) (lf 136349106503696)) (node (lf 119307280507029) (lf 129206509478091) (lf 134706483716275) (lf 11677491246)) (node (lf 1368103) (lf 7852433491) (lf 3227907) (lf 16107724912)) (node (lf 32439284424723) (lf 53332555817045) (lf 3539291) (lf 138555109113976))) (node (node (lf 5301985295) (lf 1728707) (lf 131407546245323) (lf 136349643374616)) (node (lf 102814874558603) (lf 13758980237) (lf 139104664576213) (lf 128655075131446)) (node (lf 3825541159) (lf 119311441748119) (lf 3309861) (lf 138552290541646)) (node (lf 1396146674501828646) (lf 995415378645057692) (lf 3539307) (lf 1396146674501828646)))) (node (node (node (lf 1597575) (lf 136351858475160) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 12013723795) (lf 118211393167559) (lf 1135037413930598604) (lf 12214255651)) (node (lf 188431) (lf 7584096335) (lf 14020102025498824900668) (lf 12885450816)) (node (lf 4094009387) (lf 119311441764505) (lf 3473723) (lf 15704342624))) (node (node (lf 13355835527) (lf 35738222026781) (lf 1892455) (lf 105562780467216)) (node (lf 100615582834835) (lf 14564270217) (lf 132507057856689) (lf 1876003)) (node (lf 10625756967207180632080) (lf 133605092925651) (lf 8658067569) (lf 14630469699)) (node (lf 62126769446959) (lf 121510733439179) (lf 3162451) (lf 133056342933606))) (node (node (lf 13624270987) (lf 106115490054320) (lf 108807751488355205353373736) (lf 100065759117336)) (node (lf 972861642219094152) (lf 129207314800843) (lf 134156727894194) (lf 136351119769646)) (node (lf 30239724199943) (lf 14295916693) (lf 3350935) (lf 16912449603)) (node (lf 92487031319405306755432466) (lf 68725718605853) (lf 3309923) (lf 92487031319405306755432466))) (node (node (lf 113811198713999) (lf 1679555) (lf 1071986469458690218) (lf 102265050841116)) (node (lf 120409073868939) (lf 1695823) (lf 2039929) (lf 138550679928886)) (node (lf 1400875) (lf 122609976631447) (lf 3408175) (lf 131955757547606)) (node (lf 101167352135846) (lf 6510338139) (lf 3482023) (lf 101167352135846)))) (node (node (node (lf 1335443) (lf 32439015923739) (lf 8634112179769926238370) (lf 3383707)) (node (lf 14161436819) (lf 127008023109831) (lf 16175194319) (lf 12885426211)) (node (lf 237585) (lf 7584096273) (lf 139104664527037) (lf 12885688384)) (node (lf 25841409253391) (lf 136903762026649) (lf 3350935) (lf 16912449632))) (node (node (lf 7305658333200028598407) (lf 68723570860061) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 118209782161559) (lf 50033081294923) (lf 132507124957360) (lf 15704342563)) (node (lf 417827) (lf 120410953375891) (lf 8658034785) (lf 1876035)) (node (lf 106114751783057) (lf 122610245066907) (lf 3424599) (lf 133056611369066))) (node (node (lf 86321394720907) (lf 12953518256) (lf 1080992019110461640) (lf 13087473688)) (node (lf 3959660571) (lf 8043708269824413548682) (lf 2007157) (lf 13087719478)) (node (lf 127005875364007) (lf 14832803989) (lf 3547567) (lf 13825212494)) (node (lf 1089971177395601554) (lf 139103053766869) (lf 3457383) (lf 1089971177395601554))) (node (node (lf 927837190347636870) (lf 1876169) (lf 1941613) (lf 117658213859356)) (node (lf 981886983818403978) (lf 12322848423038629232654) (lf 13872528070710125068344) (lf 113262180548666)) (node (lf 32438747488267) (lf 972895731106496662) (lf 3178801) (lf 14630518874)) (node (lf 66524279136309) (lf 778331) (lf 3424627) (lf 66524279136309)))) (node (node (node (lf 4764852231) (lf 1414162721943142426) (lf 827491) (lf 3506559)) (node (lf 1237015) (lf 7896134315035445444742) (lf 16040943791) (lf 1597603)) (node (lf 532505) (lf 63228026200147) (lf 139104597409980) (lf 128655746220096)) (node (lf 1360112928808026126) (lf 1117012018828214424) (lf 3178821) (lf 16107044965))) (node (node (lf 2885804043) (lf 106115557187741) (lf 1071984270166769830) (lf 126453501706256)) (node (lf 963870385950048390) (lf 58829174300683) (lf 1666395641519816754) (lf 16241680498)) (node (lf 1466531) (lf 8929188018558074372242) (lf 8657838145) (lf 15436636262)) (node (lf 131954281685166) (lf 999920078253867162) (lf 3359067) (lf 136355548954736))) (node (node (lf 5301739535) (lf 680003) (lf 1630362445917470794) (lf 10201333784)) (node (lf 3959644171) (lf 630859) (lf 68727597867061) (lf 12214599734)) (node (lf 1035923583015338118) (lf 12617996333166656798742) (lf 3522847) (lf 128656685744206)) (node (lf 7852236853) (lf 139103053766813) (lf 3342697) (lf 7852236853))) (node (node (lf 96766755192968) (lf 1026937276964864194) (lf 68726792478765) (lf 15369207836)) (node (lf 121508719730843) (lf 999912930287337614) (lf 136905641107641) (lf 12483076154)) (node (lf 90068884478223274941366282) (lf 53332287348821) (lf 3424567) (lf 128657491050586)) (node (lf 66524279136281) (lf 14967070927) (lf 3375481) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 794713) (lf 3219847)) (node (lf 5570453523) (lf 56630151012359) (lf 139104127639757) (lf 136349911810076)) (node (lf 990895282651824268) (lf 6510207053) (lf 136904768684216) (lf 133053390143546)) (node (lf 837765199679471754) (lf 66526963769417) (lf 3359035) (lf 827488))) (node (node (lf 13355786375) (lf 103366643761306) (lf 1908965) (lf 10939924496)) (node (lf 47832446984211) (lf 14564270279) (lf 7584194665) (lf 14631067738)) (node (lf 6509797393) (lf 102158438002440724053245970) (lf 1958111) (lf 13826023502)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3244363) (lf 16913309820))) (node (node (lf 13624254603) (lf 1581121) (lf 66527500754985) (lf 138548129792016)) (node (lf 101715094462601) (lf 113813212455051) (lf 134706483585203) (lf 119858445107246)) (node (lf 30239724216359) (lf 14564368595) (lf 3260675) (lf 16241942642)) (node (lf 63225878470707) (lf 53332555817037) (lf 3318163) (lf 63225878470707))) (node (node (lf 113809185431691) (lf 1859779) (lf 131407546245291) (lf 138548666662936)) (node (lf 120407060603019) (lf 15906611405) (lf 1117027414004498644) (lf 131953610063926)) (node (lf 7046766631) (lf 122610110881943) (lf 3326245) (lf 14362083414)) (node (lf 1396146674501828630) (lf 1135028616763703452) (lf 3285391) (lf 1396146674501828630)))) (node (node (node (lf 1204363) (lf 136352328261784) (lf 106994141352965631956762658) (lf 3473789)) (node (lf 14161207443) (lf 127007486189767) (lf 1135039063399366860) (lf 12215148598)) (node (lf 1812127759) (lf 6510206993) (lf 14020102025498824769596) (lf 13087801408)) (node (lf 4094042157) (lf 136903762043081) (lf 3506491) (lf 16107044960))) (node (node (lf 11208417415) (lf 68723839311931) (lf 1612345848116297798) (lf 9664225296)) (node (lf 118207768879251) (lf 15638012041) (lf 132507124990184) (lf 1335397)) (node (lf 1335331) (lf 133605361361107) (lf 8658067553) (lf 14631329882)) (node (lf 62125695688721) (lf 121510733439131) (lf 3277139) (lf 136354877866086))) (node (node (lf 11476885643) (lf 106115490054320) (lf 136905372803303) (lf 102264782405656)) (node (lf 972878684850667668) (lf 120410416439435) (lf 134156727763122) (lf 102266795671606)) (node (lf 56628540203047) (lf 14832836821) (lf 3449251) (lf 16913031292)) (node (lf 133603213631667) (lf 68725987057749) (lf 3342691) (lf 133603213631667))) (node (node (lf 113811198697611) (lf 1745091) (lf 1071986469458493610) (lf 105563585773596)) (node (lf 837755303000948874) (lf 5302214727) (lf 66528306077753) (lf 105565599039546)) (node (lf 32438747504683) (lf 118211661586583) (lf 3440943) (lf 133055269191766)) (node (lf 101167352135830) (lf 794719) (lf 3539313) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 1414163272303001642) (lf 8929260084949279064226) (lf 3408255)) (node (lf 86321931657363) (lf 118211393151111) (lf 16175194287) (lf 12886237248)) (node (lf 532509) (lf 1728595) (lf 139104664395965) (lf 12885729344)) (node (lf 1360113478899417126) (lf 136903761928345) (lf 3375425) (lf 15435874405))) (node (node (lf 84122371432583) (lf 68723839311925) (lf 128108608643271) (lf 9664462864)) (node (lf 118209782145171) (lf 58829174317131) (lf 132506990739632) (lf 15704809578)) (node (lf 811043) (lf 133605092909203) (lf 8658034753) (lf 1597541)) (node (lf 132504104607919) (lf 122610245001371) (lf 3473751) (lf 136355146301546))) (node (node (lf 112710479126669) (lf 1597507) (lf 1117020816129425608) (lf 113259898847256)) (node (lf 6107144219) (lf 8634004080183119200394) (lf 68727597867123) (lf 113261912113206)) (node (lf 127005338427527) (lf 1761367) (lf 3383707) (lf 13825253454)) (node (lf 3825639475) (lf 121510733455517) (lf 3539303) (lf 3825639475))) (node (node (lf 139279) (lf 1745101) (lf 68727060930667) (lf 119857237147676)) (node (lf 981886983751221386) (lf 131405532717255) (lf 13872528070709319761976) (lf 117660227125306)) (node (lf 58827831894059) (lf 999917878962077846) (lf 3309875) (lf 14630559834)) (node (lf 35737953558553) (lf 778327) (lf 3473779) (lf 35737953558553)))) (node (node (node (lf 4764917767) (lf 103916399648939) (lf 860261) (lf 3539327)) (node (lf 3691192343) (lf 8486430125394151096454) (lf 16040911055) (lf 13825064995)) (node (lf 794649) (lf 63228026216531) (lf 139104597278908) (lf 131954281152576)) (node (lf 1071953480082866342) (lf 1794139) (lf 3195205) (lf 16108003440))) (node (node (lf 2885902347) (lf 139101174472891) (lf 1071983720075411622) (lf 128652524994576)) (node (lf 1253401) (lf 58829979607051) (lf 1666395641519685682) (lf 16644333688)) (node (lf 1859747) (lf 8929206032956583854226) (lf 3162371) (lf 15704342595)) (node (lf 1466419) (lf 999920078253801626) (lf 3391835) (lf 138554572243056))) (node (node (lf 43433863553039) (lf 811075) (lf 1630362445917470762) (lf 15369175064)) (node (lf 6107389979) (lf 7315497035) (lf 112434676543674628493180980) (lf 12214640694)) (node (lf 1035927981061849222) (lf 12617996332616565440534) (lf 3277089) (lf 131955220676686)) (node (lf 1499191) (lf 139103053717661) (lf 3391851) (lf 1499191))) (node (node (lf 96766755176584) (lf 1630279) (lf 68727060930637) (lf 126454307012636)) (node (lf 846763051944411276) (lf 1071970524325265550) (lf 136905574121688) (lf 15369453626)) (node (lf 102816082649227) (lf 66526963769431) (lf 3473719) (lf 131956025983066)) (node (lf 66524816023593) (lf 14967038159) (lf 3408249) (lf 66524816023593))))) (node (node (node (node (lf 1204359) (lf 136901614297241) (lf 1859683) (lf 3375485)) (node (lf 14161191059) (lf 98530627489893313900199942) (lf 139104396091597) (lf 138548935098396)) (node (lf 221207) (lf 6510207049) (lf 2072701) (lf 136351925076026)) (node (lf 1053937981793255562) (lf 66526963769369) (lf 3391803) (lf 1876064))) (node (node (lf 10134610055) (lf 102816283967642) (lf 1941733) (lf 100065222246416)) (node (lf 3691175943) (lf 15638012103) (lf 13577380161132188991536) (lf 786467)) (node (lf 6510092317) (lf 102158438020455122562727954) (lf 1949918) (lf 14362001475)) (node (lf 62125695688749) (lf 12765570287405265141786) (lf 3457359) (lf 128658296356966))) (node (node (lf 10403045515) (lf 11806492703664571351088) (lf 66528037642313) (lf 85772107743256)) (node (lf 101715094446217) (lf 129207314784459) (lf 133605898215603) (lf 11677728814)) (node (lf 56628003282983) (lf 14832804051) (lf 3293443) (lf 16643981379)) (node (lf 63225610002451) (lf 68725987057755) (lf 3514795) (lf 63225610002451))) (node (node (lf 96216999387271) (lf 630857) (lf 131407411962027) (lf 10940022812)) (node (lf 120409073885339) (lf 14832738445) (lf 1135041812513980628) (lf 133053121708086)) (node (lf 7046832169) (lf 119311441649815) (lf 3326251) (lf 15369683030)) (node (lf 1396146674501730326) (lf 1135028616763637916) (lf 3375473) (lf 1396146674501730326)))) (node (node (node (lf 1335435) (lf 1531963) (lf 106994141370980030466244642) (lf 3539325)) (node (lf 12013756563) (lf 127008023060679) (lf 16175194347) (lf 12482723875)) (node (lf 1288081172219478030) (lf 7584096333) (lf 14020102025498287898684) (lf 113262583201856)) (node (lf 1433647) (lf 119311441666201) (lf 3522875) (lf 16241279072))) (node (node (lf 13355901063) (lf 68723570860085) (lf 1612345848116297766) (lf 13087408144)) (node (lf 100615582834823) (lf 1044953874296258696) (lf 1085498367919587504) (lf 15435874339)) (node (lf 319523) (lf 120410819158163) (lf 8658067521) (lf 786499)) (node (lf 62126769446953) (lf 121510733373595) (lf 3342675) (lf 138553901154406))) (node (node (lf 13624369291) (lf 12953551032) (lf 132506789404873) (lf 105563317338136)) (node (lf 972878684850667656) (lf 129206509461643) (lf 1099011914909499570) (lf 105565330604086)) (node (lf 56628003266567) (lf 16443449557) (lf 3482023) (lf 117661569302606)) (node (lf 133603213598867) (lf 68725987057741) (lf 3408231) (lf 133603213598867))) (node (node (lf 783705509597364358) (lf 1679561) (lf 1062978719843958954) (lf 13087506460)) (node (lf 981870491076804746) (lf 5302214671) (lf 13872528070710125199448) (lf 12482797626)) (node (lf 58827026571307) (lf 999917878962176198) (lf 3457327) (lf 136353804124246)) (node (lf 100617260679318) (lf 6376087639) (lf 3359091) (lf 100617260679318)))) (node (node (node (lf 873787397950750854) (lf 1414163272303001626) (lf 8929278099347788546210) (lf 3441023)) (node (lf 117108525703317) (lf 127007486173319) (lf 16040943847) (lf 1597475)) (node (lf 794653) (lf 50033618231379) (lf 139104127525053) (lf 15369502784)) (node (lf 1360113478899417102) (lf 1117012018962530504) (lf 3522881) (lf 15436914790))) (node (node (lf 110511187435657) (lf 68723570810909) (lf 1071984270166999238) (lf 9664503824)) (node (lf 118209782145159) (lf 58829979639883) (lf 1990771) (lf 16107044899)) (node (lf 1368227) (lf 133605361344659) (lf 8657969249) (lf 1876163)) (node (lf 132503030849681) (lf 120410684874907) (lf 3490135) (lf 138554169589866))) (node (node (lf 1171471) (lf 581699) (lf 1117024664621449416) (lf 117657945423896)) (node (lf 50031738724379) (lf 8634058123378647646346) (lf 68727329415221) (lf 117659958689846)) (node (lf 127005875298439) (lf 12617996333166656897094) (lf 3408159) (lf 15369617486)) (node (lf 4094107701) (lf 139103053766861) (lf 3178857) (lf 4094107701))) (node (node (lf 79724123619464) (lf 1876173) (lf 62129722712109) (lf 10469769244)) (node (lf 1286173) (lf 131405532717199) (lf 136905641238745) (lf 119859250413626)) (node (lf 58827026554891) (lf 999917328870719638) (lf 3359031) (lf 15369715802)) (node (lf 66524816023607) (lf 778319) (lf 3309941) (lf 66524816023607)))) (node (node (node (lf 9597689991) (lf 103916399648923) (lf 893029) (lf 83572547584016)) (node (lf 30238247673863) (lf 8486466154191170060422) (lf 16040911023) (lf 13825761358)) (node (lf 532497) (lf 50033618214931) (lf 139104060407996) (lf 136352327729216)) (node (lf 1071953480082866318) (lf 50033349713947) (lf 3293509) (lf 16242221170))) (node (node (lf 9597722763) (lf 139100906021021) (lf 1908841) (lf 131951059927056)) (node (lf 5973155865) (lf 99739700883462732043010058) (lf 1666395090623021106) (lf 16912449571)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3187075) (lf 15705071722)) (node (lf 32439284441139) (lf 999919527894007962) (lf 3473755) (lf 136355683172466))) (node (node (lf 3154239499) (lf 1630403) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 102814874558611) (lf 14832738507) (lf 139104933028083) (lf 15369420854)) (node (lf 8486322024707295297670) (lf 122610110882003) (lf 3178789) (lf 133054732320846)) (node (lf 31339772796967) (lf 139103053652125) (lf 3441003) (lf 31339772796967))) (node (node (lf 5570224147) (lf 47834058006599) (lf 68727060930605) (lf 128653330300956)) (node (lf 990878240020267148) (lf 1071978770998050958) (lf 136905574121656) (lf 126456320278586)) (node (lf 129205167055019) (lf 53332287348761) (lf 3522871) (lf 133055537627226)) (node (lf 66524816023577) (lf 122610177982670) (lf 3424633) (lf 66524816023577))))) (node (node (node (node (lf 1335431) (lf 136902151184537) (lf 63229100089443) (lf 3391869)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 1080994218402152652) (lf 11678277678)) (node (lf 221199) (lf 7583948873) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 1053944578863022218) (lf 136903762043093) (lf 3440955) (lf 15435874400))) (node (node (lf 11208351879) (lf 1548349) (lf 2007269) (lf 102264245534736)) (node (lf 5838921751) (lf 15638143177) (lf 132507192107241) (lf 1335392)) (node (lf 6510092313) (lf 120410953392339) (lf 8658067577) (lf 14362894422)) (node (lf 62125695688745) (lf 122610379350227) (lf 3490127) (lf 131956831289446))) (node (node (lf 11476787339) (lf 106115557171377) (lf 108807456308923179341512744) (lf 10939990040)) (node (lf 119309428007061) (lf 120410282221707) (lf 134156727894226) (lf 15369355310)) (node (lf 56628540153895) (lf 16443416787) (lf 3326211) (lf 16644595832)) (node (lf 63225878437907) (lf 53332555816989) (lf 3162467) (lf 63225878437907))) (node (node (lf 113809185431687) (lf 11953940565911115726914) (lf 1071986469458690250) (lf 100066027552796)) (node (lf 120409073868947) (lf 1062970472097464460) (lf 1135043461982748884) (lf 136351656640566)) (node (lf 7046897705) (lf 122609976631495) (lf 3359023) (lf 126458199326806)) (node (lf 1396146124410372118) (lf 1826911) (lf 3457393) (lf 1396146124410372118)))) (node (node (node (lf 1597579) (lf 33539064422427) (lf 133606435250403) (lf 3359103)) (node (lf 14161240211) (lf 118210990497927) (lf 16175194343) (lf 12483584058)) (node (lf 237593) (lf 7584096329) (lf 139104664527069) (lf 119859653066816)) (node (lf 26941189349415) (lf 136903762043033) (lf 3309885) (lf 16643981408))) (node (node (lf 13356032135) (lf 68723570860077) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 118207768879239) (lf 1663051) (lf 132507124990128) (lf 15436374118)) (node (lf 352291) (lf 133605361377491) (lf 8658034801) (lf 1597536)) (node (lf 91882494649641645356941328) (lf 122610245066955) (lf 3408215) (lf 131957099724906))) (node (node (lf 13624500363) (lf 12953551024) (lf 136905372803273) (lf 10201096216)) (node (lf 1269787) (lf 129207314768011) (lf 133605831098546) (lf 12214362166)) (node (lf 100617059360903) (lf 16443482325) (lf 3514795) (lf 119860592590926)) (node (lf 837769598262853778) (lf 68725987057693) (lf 3424615) (lf 837769598262853778))) (node (node (lf 927820697673220230) (lf 1745097) (lf 1071985919098699946) (lf 113260167282716)) (node (lf 981886983818403986) (lf 43435743043599) (lf 13872528070710125199416) (lf 13087752250)) (node (lf 58827831877675) (lf 999917878962176150) (lf 3522863) (lf 138552827412566)) (node (lf 1515577) (lf 6376087631) (lf 3391859) (lf 1515577)))) (node (node (node (lf 1105927) (lf 1414163272302936090) (lf 1876069) (lf 3473791)) (node (lf 116558434312338) (lf 127008023044231) (lf 16040943823) (lf 1335363)) (node (lf 204817) (lf 63227757764691) (lf 139104597410012) (lf 126456722931776)) (node (lf 1360113478899384334) (lf 977398781112287384) (lf 3547567) (lf 15705350250))) (node (node (lf 109961364447366) (lf 95509714830349899516968988) (lf 1071984270166999206) (lf 15369109520)) (node (lf 819738705199775878) (lf 50033081278475) (lf 1666395641519816786) (lf 16107462768)) (node (lf 1400995) (lf 8043744303020015894674) (lf 8657969217) (lf 15435874371)) (node (lf 132504104607889) (lf 999920078253867210) (lf 3539287) (lf 133057014022256))) (node (node (lf 3154255887) (lf 614467) (lf 1925227) (lf 119856968712216)) (node (lf 3959644179) (lf 1679437) (lf 68727597867093) (lf 119858981978166)) (node (lf 819750800901554310) (lf 12617996333166656897046) (lf 3490079) (lf 126457662455886)) (node (lf 7852204085) (lf 121510733389981) (lf 3309929) (lf 7852204085))) (node (node (lf 96766755192972) (lf 1876181) (lf 68726792478797) (lf 10469810204)) (node (lf 121506572230797) (lf 1071978770998051014) (lf 136905641238713) (lf 12483035194)) (node (lf 58827831861259) (lf 1777753) (lf 3408183) (lf 126458467762266)) (node (lf 66524279136297) (lf 14967070935) (lf 3252619) (lf 66524279136297)))) (node (node (node (lf 10134560903) (lf 103366643826858) (lf 958565) (lf 85771570872336)) (node (lf 3691175955) (lf 598087) (lf 16040714415) (lf 14362632278)) (node (lf 794641) (lf 63227757748243) (lf 1056863) (lf 138551351017536)) (node (lf 1071953480082833550) (lf 12765570287955625001034) (lf 3342661) (lf 16643981413))) (node (node (lf 10403029131) (lf 139101174472861) (lf 66528037642343) (lf 133050571571216)) (node (lf 101715094462613) (lf 120410416455883) (lf 134706483716307) (lf 16912769148)) (node (lf 1867938) (lf 5973385299) (lf 3195139) (lf 16107044931)) (node (lf 63225610018867) (lf 1810525) (lf 3490139) (lf 138554706460786))) (node (node (lf 3154239495) (lf 1663171) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 120407060603027) (lf 15906480331) (lf 136905641320661) (lf 126456051843126)) (node (lf 3288670247) (lf 119311441748167) (lf 3260709) (lf 136353267253326)) (node (lf 31339772698647) (lf 1135028616763703500) (lf 3457387) (lf 31339772698647))) (node (node (lf 3422773267) (lf 56630687948871) (lf 139104396091627) (lf 131951865233436)) (node (lf 990895282651873428) (lf 1071978770998018190) (lf 136905573990584) (lf 128655343566906)) (node (lf 129204361715851) (lf 66526426882073) (lf 3178809) (lf 136354072559706)) (node (lf 94300641436780481642561560) (lf 6510321753) (lf 3449251) (lf 94300641436780481642561560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e31981ab0d89 0x1f1612a825b0855 0x1f1e09681330859 0xbf23e4c5ff0ad5) (w 0x10fc3c747cb808e 0x15442ca47cd8f0e 0x1f3e06782208b2b 0xbfa2fec5ff0bf9)) (q (w 0x36c37b47d1804a 0x1f5620784348fa7 0x159a3ebc38d04f1 0x10fc27645678c22) (w 0x1ddc06d86fc8fb3 0x154c30785208fb7 0x1f7e30885f88fbb 0x160a307c6110c1d))) (q (q (w 0x170c2b045838c22 0x1f86133813d0b3a 0x10c42e8c54d0ba1 0x183e30785f88fc7) (w 0x1f9e3ec87e58a42 0xbda2bac7df0ae9 0x12417f47df8522 0x1fae16182788fd3)) (q (w 0x15623f6c2c105f9 0x5f40d045598aa2 0x1fc60a581928fdf 0x65406781690445) (w 0x159e2b385e48fe7 0x19fa3fac1cb043d 0x14823fbc77b078e 0x155c2a787f98c32)))) (q (q (q (w 0x1ff605783728ff7 0x1dc23ffc0450775 0x652400c3eb07e2 0x474319480382e6) (w 0x73400a48058242 0x7d40f048078272 0x1f3e11387ce9013 0x12aa2b5c56b032d)) (q (w 0xe3c281480b88fe 0x1c9c34f8014901b 0x154e2a986048e4f 0x79a2d2c5e90b49) (w 0x17142d3480f8422 0x152e2a585788b4f 0x37e06f80e30029 0x162a2dcc6110b71))) (q (q (w 0x18242c2458b8a9e 0x16fa408c5550b0b 0x14b43c8458b8b16 0x1a3c06f86f49027) (w 0x1a8c00a40df8dde 0x37407086a38e56 0x181206fc0df01ca 0x1d2c00a472b8b72)) (q (w 0x1a4c00a48158d7e 0x1cbc00a46938e16 0x1a3c00a48178d4e 0x1854290468f8dde) (w 0xe261c487d68c2b 0x14623ebc54d0ad9 0x90621284270482 0x3ba40cc1ef03c9))))) (q (q (q (q (w 0x3aa077c0f10016 0xeda075c00f0026 0x792078c25f04c2 0x6ec10a45758aea) (w 0x109421385169037 0x16c62ff85b0903b 0x1a2e368868b0029 0x14842b685e90c2d)) (q (w 0x15ba368c1970adb 0xf5413c456f8aa2 0x20863048606903f 0x1e3a2a7c54f0aad) (w 0x155e36c871103ea 0x1a7e3b2869f027d 0x1afe3d186bf027d 0x166413347658476))) (q (q (w 0x4dc09c821e9047 0x10942138518904b 0x2096412813f104f 0x152609e85490ac5) (w 0x13222b1c4dd09fd 0x87a414c421084e 0xdd2415c2210096 0x11aa416c25d04c2)) (q (w 0x127c292482f82fa 0x20ce26e84c89063 0x1c7241ac6090b75 0x1eea41bc52d0a4e) (w 0x1c7241cc7ad0896 0x1e3a41dc52f0a6e 0x1e3a41ec52b0a4e 0x1c7241fc52f0a6a)))) (q (q (q (w 0x1e3a420c7110a62 0x210642085390a66 0x210e36c85310dcd 0x1a9e3538785027d) (w 0xa722bcc7c90af1 0xb2c1db429d84ba 0x1c8c34e80148f93 0xfcc1f587628d3b)) (q (w 0x21161f587868e47 0xfac3c684070f11 0x21261f58784908f 0x212e3c385310f55) (w 0x21362108427098d 0x19ea0acc13502b1 0x1862427c6fd01a2 0x14c43dc46198b8a))) (q (q (w 0x13f2428c83f0f16 0x12c2429c423084e 0x15342f34855854e 0x1e441e487708a9b) (w 0xa5417f45e78cea 0x13cc21e84b090af 0x5cc10b48598bf2 0x159c252485b8462)) (q (w 0x17c62ff85f08acf 0x12ba308c6110bd9 0x11c4256485d88e2 0x1b5c0a5877690bf) (w 0x154e2a985ec90c3 0x12222f6c5f909e5 0x20842fd4863884a 0x15e62bc81988bf7)))))) (q (q (q (q (q (w 0x1574432c6010a75 0x5d4433c13d0002 0xfac3c4416d82da 0x17be30485ee90d3) (w 0x12aa435c1730331 0x14ec000486d88e2 0x7d4330453b8a7a 0x5cc364453d83e6)) (q (w 0x15442c646c98e0a 0x1636269850a8aa3 0x104a437c14b0861 0x1c32209c13b0842) (w 0x160c30248718456 0x21ce1e785068b07 0xc0243ac4710a11 0xfd43a848778592))) (q (q (w 0x11c024846e87eb 0xc46188875a90f3 0x13ca2f6c43f0bd9 0x11fc234487b887e) (w 0xfd61f583f490fb 0x145a43fc8010592 0xfac32c488189a2 0x22161f586d89107)) (q (w 0x221e38581f50e8d 0x207a444c1c30979 0x207e1db83d187a2 0x1b143e185670329) (w 0xfac40b45678a3e 0x223614482f69117 0x220625b84711101 0x1b12447c3ab0445)))) (q (q (q (w 0x17a42ef46c587d6 0x852449c5891123 0x18242ed48958386 0x116a44bc5770bb7) (w 0x84a449c2171126 0x52c0f048998aa2 0x97c13083bc9137 0x166430085a8913b)) (q (w 0x227e26884f08b53 0x21ea450c23b0a35 0x11cc286487b8a3e 0x22960fc871c9147) (w 0x57624f849b02b9 0x1f7a2e7c5ff0b9d 0xd2c13c45ff8936 0x9c01782f88fbf))) (q (q (w 0x22a622984aa914f 0xdd2455c4910a49 0x6ec0f648ad8526 0x22c627284fa915f) (w 0x1162459c1bb0449 0x114427d48819102 0x22de01282f8916b 0x7b245cc49105ed)) (q (w 0x191c00a48bb82b2 0x21942cc46478ca2 0x10422ccc2670002 0x219a328c49d0932) (w 0x932432c1bd0382 0x5cc44942098412 0x22fe20284c8917b 0x892460c1cb03d9))))) (q (q (q (q (w 0xd3428b48c38396 0x10462108410918b 0x231e29585390e3d 0xf8e1f1827307c9) (w 0x131a1f2c3890ff9 0xcac1dc87fd869e 0x232e16482f69193 0xb741dc48cd892e)) (q (w 0x72c26748cf877a 0x1556304855491a3 0x183e290860f09e1 0x20d430948d389a6) (w 0x235e290839f11ab 0x23661f4852b078a 0x236e15882b70b31 0xb4a46ec40f098d))) (q (q (w 0xb4e1dc83b7009a 0x12f2244c2e30911 0x116246fc45f0422 0x15542dd48e188e6) (w 0xad406983a28aab 0x122624484aa8b77 0x16f62ef85e90b79 0x177e15a845f073e)) (q (w 0x1ec03b801d006d 0xde1e283a2803b 0x13222f4c48308cd 0x6ec26548e38396) (w 0x8fc12648e589a2 0xbee29182fa91cf 0x1824309c6130a41 0x18642da46078c0e)))) (q (q (q (w 0x4fa304c3590a42 0x141a30cc6c70d0e 0x8e412646878c0e 0x167e2cf826691d3) (w 0x1492304c0a70c11 0x17142da48eb892e 0x23b62a8861a8b6b 0x15f2477c5210432)) (q (w 0x78c30d857d8b2e 0xb41b745978a42 0x7bc12848f186da 0x23d62be81e691e7) (w 0x23de478829b06d9 0x7a40f5802b02b1 0x185e30b852091f3 0x10aa3f2c7e509e5))) (q (q (w 0x23f620288fb887e 0x78a47fc4950a49 0xbc14c4901814e 0x10d2481c435086e) (w 0x112c27d490588aa 0x242626e8516920f 0x86227cc4f903d5 0x1014215490b81b6)) (q (w 0x243e06d83a2921b 0x131a2cec59d04cd 0x139c2634911880a 0x245624685249227) (w 0x13fa2d4c5a904cd 0x17142df49178722 0x171647685208b7f 0xb42476c48d1151))))))) (q (q (q (q (q (q (w 0x24662348467009e 0x92a2e2c5c50429 0x23541d0491b844e 0x247606a88d58a42) (w 0x7a248fc29106d9 0x13fa490c1eb0056 0x98c20949238406 0x104609d84108827)) (q (w 0xcda0abc13502ad 0x109c271433784c2 0x139621384e489c7 0xa6220ac13b0829) (w 0x4e40e8429984ba 0xcee130833a83a3 0x61a0c1c1370305 0x4dc0c24187826e))) (q (q (w 0xb4612f82d0830b 0x56a19cc2610671 0x97414d415b826a 0x73e09c81ce8537) (w 0xb52273c42709cd 0x109424342d584be 0x24962118450890f 0x122a22ac42308a9)) (q (w 0x108c229448b884a 0x17fe1fd85fe88a7 0x19420aec13502b9 0x4bc0bc46518276) (w 0x1f6629787d882f3 0x136a223c41b088d 0x95c15e44db883e 0x112620d8448857b)))) (q (q (q (w 0xc920e4c1310391 0x964191432584b2 0xa1e12a82868647 0x102a142c2550509) (w 0x4cc204440b8266 0x1036099840c8813 0x22b23e4c3f90f91 0xfa401b48ad87f6)) (q (w 0x5b6097816c806f 0x246dc25711b5 0x151c00045458a8a 0x14fe29f80008a8f) (w 0x22a0c5410001 0x157409e40018a86 0x15762af813c8a87 0x99a09ec5610279))) (q (q (w 0x186c29042678b36 0x157e30085c68a43 0x99a29fc6030a7d 0x17dc2a042678c06) (w 0x62f180008a83 0x15122aec5e30ab9 0x170c2ce45458b86 0x15962c885648ac3)) (q (w 0x522a3c5910a8d 0x4ec00a4135826a 0x4ae09580148277 0x5209bc1370029) (w 0x1a5c00a41398272 0x166e35580148b23 0x522cec6af0029 0x1adc00a45c38d72))))) (q (q (q (q (w 0x178e33280148b8f 0x522fbc6bb0029 0x188c00a46018d66 0x1e003813e802b) (w 0x4fa006c00d027d 0x1a6409f40118022 0x102e12d840a827f 0x1032204c25b0811)) (q (w 0x1064205440d84b6 0x102620c84088817 0x1042206c4190819 0x108420a441184c6) (w 0x10662108650882b 0x4aa09dc2630275 0x94c2c8412b8d2a 0x166e399859a8b23))) (q (q (w 0x167209fc735027d 0x1d0c2e1459d8e72 0x171e3a085c68b87 0x17da2f1c66d0bc5) (w 0x1cf430045f78e8e 0x5631680148c03 0x1822301c23b1049 0x1c09c460987e6)) (q (w 0x20d4309461b801a 0x18b615a88d68c47 0x1322328c2e3095d 0x1f82332c3370122) (w 0x612336c4410886 0x61411246958096 0x142c3e783a08d2f 0x1f743098605106a)))) (q (q (q (w 0x15ce2a285728d33 0x1ff2355c4851151 0xd1c26746af868a 0x123c29246b38992) (w 0xbdc02482d48d6f 0x126c29246b985fe 0x1cce43184aa8d77 0x241a39ac2af05f9)) (q (w 0xf242dd473989be 0x1cf618989108793 0x6123a0c08b066d 0xc4c2654047808e) (w 0x1f3e0dd88be8e87 0x12223fec6230745 0x7bc48d48258896 0x1b6022806c90c7))) (q (q (w 0x142a190c32111b5 0x7bc12648a98c0e 0x235e2458466917f 0x12da46dc1ef0495) (w 0x15842eb490789a2 0x175e2a385d88ac3 0x11ee23e847b0fc1 0x145a23ec2270499)) (q (w 0xb2446b45d9890e 0x235e100824c8fc3 0x68c12749118472 0x138e27185169237) (w 0x111a191c5a90645 0xf7413c444782ce 0x249e28e85a987b6 0x138c462c34b1189)))))) (q (q (q (q (q (w 0x24ae23985069253 0x24b613d831306d9 0xdcc1b6808b0675 0x123c2268434925f) (w 0x10f44364931851a 0x24d60db824e9267 0x1f5249bc2a50955 0x103c23347d5892a)) (q (w 0x13cc0eb84da9273 0x138419484c689b7 0x136e26d84ec9277 0x111e276844709e1) (w 0x1d2278c1b704a1 0x1234405493d85c2 0x24fe146836c9017 0x24aa4a0c3f70a49))) (q (q (w 0xa9421b492b89a6 0x8ec11149438876 0x24e416e8918928b 0xa5c1b94947881e) (w 0x252e0e882249293 0x202a4a6c93706d9 0x6ec0f1480b854e 0x11fc405894c929f)) (q (w 0x12fc28c494d891a 0x254e070822292a3 0x254448c49558302 0xeec04783389233) (w 0x1a5634a82208673 0x11ec0fd81ad0489 0x143428584d909ae 0x7ee24284e2835b)))) (q (q (q (w 0x9e2242c1a310bd 0x122a1e9c3d707a6 0x55a1ebc46705c6 0xabc44044e3805e) (w 0x217e1dc83bb0626 0x138e21b84e30869 0xd6a412c48f1049 0x9e2050c31f0142)) (q (w 0x240a1c3c38b070e 0x9e2440c4350546 0x9421c8c3930722 0xd3c4584951840e) (w 0xce619c83b692af 0x140a4acc2070499 0x8fc28e495b840e 0x17a616285e88a3b))) (q (q (w 0x87c111808d03a1 0x18542f884b683a3 0xc8618c8320896f 0x88227cc4f90991) (w 0x8f41f0495d8396 0x242626e89090a32 0x11b2332c665098d 0x72c47c495f880a)) (q (w 0x258e26884fc92c3 0x259624d82910869 0xdca132c265050d 0x138a3e8c2930fa2) (w 0xeea4b3c503040a 0xa24497496987a6 0x1f2c237496b84de 0xbda166c497059a))))) (q (q (q (q (w 0x99c2d0428b8516 0x1f2e13783e084cf 0x25b622181470859 0xbfa4b7c23b043d) (w 0xb743ef497180aa 0x1ff606d87fc92e7 0x25d619980b306dd 0x11fc40588c504f1)) (q (w 0x9b41398394918b 0x15562aa810c872b 0x259e291844b12cd 0x247a4bbc1bb0991) (w 0xa441fd83730116 0x10d4153890492f3 0x7ee13981fa920b 0xd5a4bdc3f90d75))) (q (q (w 0x24cc22c497d8636 0x201c11049338856 0x17b63ee85ec92ff 0x7a22c5c58b042d) (w 0x154410b49818376 0x13961a684e49307 0x261626c84d708f5 0x4d24c3c0d50741)) (q (w 0x1b4a4c4c02b0116 0xc2436c498b8616 0x7f4373498d8dc6 0x35c06c8546931f) (w 0x44006868a9323 0x6cc0cd49938dba 0x264e0038992932b 0xd361a68343098d)))) (q (q (q (w 0x1ac1804997881e 0x266e1fc82fc9333 0x1d024cec3fb0a49 0xb7c16843438686) (w 0x264a3a0c46f08d2 0x73411049938dba 0x1ec155801c933f 0x1ee2458938803b)) (q (w 0x265c44082a704f1 0x238249cc40f092a 0x23410f473d8e7a 0x1fc0b649a18446) (w 0x268e022888a80ff 0x7cc2ab838f0cb1 0x269e24f82fe934b 0x12f40a588af1109))) (q (q (w 0x17942b78611032e 0x8c445e45eb8bd6 0xa4c45b88ac8c23 0x216c2c188a2915f) (w 0x17c448342318462 0x216e11385dd0a36 0x22de149806705f1 0x22ae1fa83e71155)) (q (w 0x10ea45ec3e70a49 0x15d443d49078282 0x127c42286c50296 0x222a2bac3f50936) (w 0x2ce39180b3016a 0xf9c2ed85ef10bd 0x17742e7842c90bf 0xbe4457806c8bbb)))))))) (q (q (q (q (q (q (q (w 0x13ea036c49f077a 0x2494458487b92ae 0x140626885009163 0xf9c14982cd1115) (w 0x104c46583f50e46 0x1c8c1f38331065e 0xb3640083f5092e 0xdca459c8b30979)) (q (w 0x222a465c36d1312 0x8c437b80e901ce 0x33c1df83d30cea 0x207c1de83b70f22) (w 0xdd4456828905e6 0x1c8c424851f07ce 0x12443c5872f1002 0x21a424f86c507d6))) (q (q (w 0x39e1fa88bd092e 0x21c07488af1115 0xfd439183e7075a 0x15d240fc0e71002) (w 0x15d63c7888303f2 0x22141bb83870712 0xb2c17980b306da 0x21241f388cf077a)) (q (w 0x1e2c39788010e46 0xfac1fa88bd0922 0x222a179c0e70132 0xbe445788ad80c6) (w 0x1c8c1f3836500da 0x39c04388bd07ea 0x1b61798801075a 0xf4433a82310f21)))) (q (q (q (w 0x1b41b6828907a6 0xf9c1df881f0dee 0x200439188490a3e 0xfac248878b0e5e) (w 0x125c434849f0d8a 0xbcc06783f5117a 0xddc1c3857480db 0xafc44288f1015e)) (q (w 0x1f241db80b31116 0x264179808700da 0x22f4248878b01ce 0xfd4391884907ce) (w 0x1b61f5872f1002 0x11c423989290f21 0x1f0c2f584a4810f 0xbe445388b700aa))) (q (q (w 0x147c1f387cd010e 0xd7c1f5878d0626 0x127c36283b506c2 0xcbc24b884710d2) (w 0x2114391880100da 0x18ca073c3f50936 0xed41f388b7022e 0xfac1fa880100da)) (q (w 0x1c8c073838f1106 0x43e087867481cf 0x1294216818f08b5 0x147c2a685d11122) (w 0x222c02282f88463 0xcc41fa83e701ce 0x1b41da872306be 0xf9c1da82f71002))))) (q (q (q (q (w 0x1c8c1af880107ea 0x21fc1dd40e780da 0xbda179c80107ce 0x126c4828387057e) (w 0x1cbc1fa884907ce 0x1c8c1af880107d6 0xeea17bc4a100da 0xfd41f388bd05ea)) (q (w 0x177217ac0e71002 0x21c01884590282 0xe1c44582a90f9a 0xabc15f82cb04f2) (w 0x211442382f50776 0xbcc434841505ee 0xfd442483e701ce 0xcbc19883eb0e5e))) (q (q (w 0xd841af8801064e 0x1e2a043c06d0e46 0x21e1f580871156 0x1f4417e87ff1115) (w 0x1b419883f507ce 0x39e04387231002 0xaa617c80251345 0xfd41f3828906e6)) (q (w 0x1c8c400806d0662 0xf9c1b582a885e7 0x2004036833107ea 0x216c3c842a98e46) (w 0x5cc308845b1126 0xb9c37b867508e2 0x222c01f80e901c6 0xc4c15483730526)))) (q (q (q (w 0x33c362878d0662 0xcbc42382f304f2 0x126c422849710d2 0xfd424f83e70776) (w 0x1b4193808701ce 0x1cbc42488010e46 0x23843c840e787d6 0x10b42e685db10be)) (q (w 0x211436288470296 0x126c24f843d0f16 0x22143e882ad0922 0xa241b980b3003e) (w 0xed443482791116 0xabc43f82bf0596 0x21241f3808701ce 0xc9c198872f07ea))) (q (q (w 0x2004036832f0f1a 0x22b2043c3eb0e46 0x1b419883f500ce 0x18ca059c7231002) (w 0x19d417c80b30222 0xf9c1e883d90512 0xfd41f5872f1092 0x200403680870752)) (q (w 0x22cc37b40e78e46 0x8c40b481730be6 0xeac3c683130ace 0xb344238869010e) (w 0x2004036832f07d6 0x15436288450e46 0x45c44140e98166 0x10f43e6887b071e)))))) (q (q (q (q (q (w 0x18cc197884901d2 0x39c3c884730166 0xfd42ff82cd10d2 0x1c8c40080870752) (w 0x1e2a059c3eb00da 0xf9c29280b30922 0x182a059c3eb07ea 0x1f34239892b0462)) (q (w 0x1244458878b0f1e 0xbe417e828906be 0x147c1f386c50166 0xefc3c683271092) (w 0xcbc166884710d2 0xea41fa85ff108a 0x1c8c400806d010e 0x20c41f580e70f22))) (q (q (w 0x4e2036c3f507ce 0x73c26740878112 0x39e23c85088167 0x219a074c32f099d) (w 0xcbc05941118312 0x4dc09a81a08313 0x8c60ab843a8343 0x117a149c9a50db1)) (q (w 0x126c42b42a9880a 0xb9e0c1846e859b 0x10ea179c1c30d1d 0xa4411842f58522) (w 0x5340a2886685ef 0x146417183e0828b 0x214c3d042fd8a36 0x95413382848663)))) (q (q (q (w 0xa162f784ba84cf 0x7821afc56f0325 0x25943ca43658386 0x10221d5c4210846) (w 0x123417343ad8296 0xf4614f842e876f 0xfae01380290875 0x64c10981411301)) (q (w 0x14221fac56f0aa2 0x52c3c3451f8bf6 0x15d615282fe8acf 0x17360de822d0425) (w 0xb74236821b039d 0x177624185170a32 0x14641d4821b08d9 0x145444743a98a2e))) (q (q (w 0x11bc29183ba8a2b 0x11841d785248bd7 0x146c10e85ea875f 0xe9c28d421d8a2a) (w 0x874231821b0a4a 0x19940e783a9075e 0x2442ee8261070e 0xd3426e84c9098e)) (q (w 0x73c1d48908843b 0x17741a6821d084a 0x137426484c70122 0x13ec211861a843b) (w 0x131c1308091043a 0x11ba10ec4dd0992 0x18ba16fc46905be 0x1c421a6c06100ae))))) (q (q (q (q (w 0x48438643a78612 0x15b40cc43a98ea2 0x11860a586d0875f 0x1b62231c3090e35) (w 0x29c1ab45158ace 0x1c4408f86288acf 0x17ae18487548bbb 0x1b4a2f9c89b0c31)) (q (w 0xc243d345fb931a 0x1c04068867e8c17 0x177640285dc8c23 0x11a2314c5370f75) (w 0x148216fc2df0916 0x1b16115848b9132 0x170a368c0610e19 0x1c8e3ce800d000e))) (q (q (w 0x1bec00680070d1d 0x4dc09a819a8f87 0x1f2609f800d000e 0x1e6a3ffc3090b8d) (w 0x20163aa88018612 0x207e378830b0c4d 0x1f223e1c0110f85 0x147c27747c98022)) (q (w 0x3400886928a3f 0x139a422c715000e 0x66a423c4c90d66 0x250c14c48498926) (w 0x215e13d843a8533 0xc4242dc345066d 0xf1c34243118616 0x1064264485f878a)))) (q (q (q (w 0x19fc184866e8833 0x1d3c184877a90d3 0x21fe24884b090f7 0x220e37b83c70cd1) (w 0x102a442c47f0959 0xc2431e488b8b96 0x53e0a781ec911f 0x1902449c30b0c61)) (q (w 0xf3c3c048998616 0x1042453c85f0ce6 0x121a455c48d091e 0x12643f7448785c6) (w 0x1d0e26887428fdf 0xc46188888f0c5d 0x146a2f3c8a70bcd 0x1142243c519090e))) (q (q (w 0x114627e84ff054e 0x223e16780e30775 0x104a252c43f0949 0x8ec12544c18982) (w 0x12cc2478452915b 0x17c425e4453895e 0x22c615a83a2915f 0x1f52459c17308b5)) (q (w 0xbe2153c2a70546 0x14c43e042f985f6 0x1c4217dc83d0f22 0x7a2409c8c71026) (w 0x126c49248b78406 0x1f8c30b48bd8922 0xdfc32c47e3880e 0xdf43c7437f86f6))))))) (q (q (q (q (q (q (w 0x19521bec37f0cc2 0xdf43b68763070a 0xdfe2a9850886fb 0x14921c2c3090cbd) (w 0x4430045538932 0x19563cb8007001a 0x9dc211839709f5 0x1492463c271084e)) (q (w 0x81c47448e1893a 0x10561318414920b 0xd0a484c2611311 0x1264417434386c2) (w 0x24a61008992905f 0x247a4abc25f12e5 0xfc4487491f87f6 0x22361fd888c87e3))) (q (q (w 0x1632487c0110c35 0x14a4451458d8a4e 0x159e1f985669147 0x22121f6c3ed12f9) (w 0x126c17a4885891a 0x53e05a814e85eb 0xf222ddc3ef0b75 0xfec3e843c987de)) (q (w 0x25961fd896a8fa3 0xa4a050c3f30141 0x241f242938486 0xb4e07882d287cb) (w 0xc8a1f9c84d1225 0x126c17b432384b2 0x1146429845085ef 0x234a3f3c52f0fcd)))) (q (q (q (w 0xfbc2ef48d38a4e 0x11ee20e847a8bbf 0x512489c41d1309 0x106c3364145825a) (w 0x25ae24985248cdb 0x119c234804f05a1 0x23361fc88cc85a3 0x243a446c4911119)) (q (w 0x125c3f0490f827e 0x24ae297892a8fc3 0x18b203dc49500f5 0x12544a3462d87de) (w 0x25ce0d98618928f 0x2462362c52d0d89 0x454342491984c2 0x1bec3e1497d8f22))) (q (q (w 0x26060da84b08f87 0x266a4c2c4070859 0x1f2430c49898592 0x190a4c6c4b10846) (w 0x19ba4d1c7610616 0x10ba4d2c61f0616 0x5040cf49a984fe 0x109416849ab80aa)) (q (w 0x10844d7c275135b 0x108c21284ac9363 0x10dc4a18454895b 0x26d61fd88309367) (w 0x11a4233804f0305 0x26de1238518809f 0x26e63d4843f0f79 0x1c00680110b39))))) (q (q (q (q (w 0x442fb49bb8f2a 0x1e844dec007001a 0xa6614c843a937f 0x27063b584d30edd) (w 0x26324e1c2b508bd 0x2c40f549c5831a 0x272624684ae938f 0x11a22dec5bd08bd)) (q (w 0x134c3d149cb892e 0x1c8a4e6c7a10f3a 0x442fb881509a6 0x17de4e68007001a) (w 0x1c00680110275 0x4409a48158842 0x274621f84ee939f 0xef2047c08f099d))) (q (q (w 0xcbc26349d387f2 0x244e187891293ab 0x1f7a4ebc90f03d5 0xdbc1ba882d0546) (w 0xe843a1850a8547 0x1f742df86050e87 0x181443a47df8ff2 0x78e0e181e2905b)) (q (w 0x191a1bfc37f0971 0x1c32d800d0022 0x1c09b46478cb6 0x205442348758022) (w 0x1d3a4edc20313b3 0x1a724eec3f707f6 0x1d54008800d000e 0x1d5c0a586d28d3b)))) (q (q (q (w 0x2786068867293bf 0x117a4f1c44b09c5 0x22440cc843105de 0x84c2c487d70ba2) (w 0x1a74203814b02e6 0x124430c859d0caa 0x70c249848f091a 0x12e421e896293cb)) (q (w 0x52c2e885f1085a 0x16742c48587080e 0x6340b989e30426 0x18622c3c1c303b6) (w 0x21f432a8587132a 0x8ec3e1822713ca 0x243c4198723026e 0x340038135102a))) (q (q (w 0x4fc27483310022 0x7a44c94587849a 0x4400381350b0e 0x13a4198800d121e) (w 0x10942554587827e 0x137427e49638846 0x1d4415a8770932b 0x278606d89e093cb)) (q (w 0x52c459889703c1 0x1f0c4c681c3112f 0x264c23881ef0476 0x101c25384a90406) (w 0x1c2e1844b0b3a 0x243c419800d0022 0x11fc32a8815084a 0x12a412744a78b0e)))))) (q (q (q (q (q (w 0x25cc42444a7894e 0x1c09b81350c32 0x1094008813f001a 0x70c203889692e7) (w 0x263624784e2912f 0x167444b896f0f85 0x129c4b9818d131a 0x195441985c3026e)) (q (w 0x344878011000e 0x11fc4c98815027e 0x80c0f7842508e2 0xd042b044a78b0e) (w 0xa840b2844905b6 0x10c422f84bd0972 0x5cc44b8193085a 0x22442e887d7080e))) (q (q (w 0x7842bb85ef0af6 0x21f20b2c14b0386 0xb6e0b28655091a 0x20cc391896f0f86) (w 0x4dc2cd85910b3a 0x7bc27484a10272 0x4fc40a82031326 0xb6c39141398b0e)) (q (w 0x8340e781831066 0x264c0f784e90942 0x6342c388150406 0xb6e11d85188307) (w 0x1cc43ca81830df6 0x4e40038427082e 0x26dc4424139894e 0x20cc39181650caa)))) (q (q (q (w 0x1e5416d87c3039e 0x109c20b84230e62 0x13a42508139001a 0x80c4c984a703de) (w 0x1e7209cc587102a 0x145c0b283e113aa 0x8fc12388850caa 0x264c0f784e90942)) (q (w 0x105c13a88150406 0x9dc1cb87950e62 0x81c138842309f6 0x4421382db0f86) (w 0x14642c384a70272 0x129c09c8011084e 0x4e4225898c8273 0x161c40a8203031a))) (q (q (w 0x6cc24989c48273 0x4e41cbc6190307 0x178c09180148273 0x48e0068011000e) (w 0x19720c3c1870339 0x18ca253c14b0136 0x5208bc1170236 0x52c1b24561801a)) (q (w 0x15ee00887228aef 0x161e23882af08b9 0x52c1afc35f0a41 0x1b9c0a587aa8b23) (w 0x18fe08f863e8bdf 0xcbc46782a30771 0x14a430b472387ee 0x9fc03082f08f2b))))) (q (q (q (q (w 0x221605381e490fb 0x65c0c980390221 0x10b426887ce8073 0x152c2e784ef1012) (w 0x5a40c941118bfa 0x1f3e0e081e68327 0x107c0b081d70279 0x2ac05781369013)) (q (w 0x233e03687f8912f 0xf7a4b7c0610ea1 0x25ce07f80fb00a6 0x1962089c1130ce9) (w 0x1742a249b78232 0xfdc053876293ab 0x109c21184fa93cf 0x1b840a587a493d3))) (q (q (w 0x1ee24f5c1971006 0x22ca4f6c5370a66 0x6e403b49ef88e6 0x27ce0d8824e93e3) (w 0xe8a4fac1cb0995 0x125c4c4458b8b16 0x27de20088a29313 0xf2e1e683cb0b3d)) (q (w 0xf360fb81f10a91 0x116a166c0670599 0xfac14c45499122 0x27ee06c853a93f3) (w 0x1e524fec481095d 0x14824ffc4730a92 0x36c01b49839306 0x1204160846a9403)))) (q (q (q (w 0x56e013815a8583 0xcda424c849033a 0x93a359c4cf0d66 0x20d43a14a038366) (w 0x204408647439042 0x12c2502c2171023 0x29429d4a07889a 0x282e1e389869413)) (q (w 0x1712506c0550339 0x21e44cd4a0f8386 0x143243cc2c905ce 0xb8c13c499b878a) (w 0x219a42ac4af10aa 0x219e04f80a503ee 0x79a508c1b710fd 0x284e0cc810b8216))) (q (q (w 0x8624fdc0d713f5 0x27ec2a148119022 0x284c11781490286 0x15bc47782130b9a) (w 0x173629085510afa 0x142a504c09f1411 0x5cc2454a15878a 0x285e207821c8917)) (q (w 0x65a43cc49710f1 0x17c4ea4a198346 0x24604881ce93ab 0x286e20589d50b91) (w 0x11f228dc4e10a35 0xd2c42a4a1d83de 0x1fee3fd810c90ab 0x206c1e280db0e85))))))))) (q (q (q (q (q (q (q (q (w 0xad41f8474381b6 0x287e0da84ae9037 0x1c9a510c1730425 0xabc17c47278152) (w 0x289603088029447 0x1dfa0e4c5730391 0x262a2b9c7c1078a 0x254a4c5c6d707f2)) (q (w 0x4d40f6417b82f6 0x4fc0088007001a 0x13417c4953921e 0x262e4c58624944f) (w 0x28a612a825906b5 0x21ba515c3090f5d 0xe4427f486f84fe 0x28be294878a945b))) (q (q (w 0x1d82454c3c51151 0x1922518c7bb0612 0x19324c7c53d131e 0x21d229ec53d114a) (w 0x20ca43ac13f001a 0x3407648a5902a 0x21343ce4a338022 0x52c13f87e2946b)) (q (w 0x28e634a821e946f 0x11a22bdc79d0af5 0x28ee291881510ea 0x7a251ec3090f71) (w 0x7a6003800d026a 0x9d413b83e11039 0x28fe43a8224903b 0xa6c1b84a41921e)))) (q (q (q (w 0x21d451982248537 0x290e0dd85c49467 0x2292522c1731305 0x83c0ca48a5921e) (w 0x29262258502948f 0x292e131825d0869 0x3b6001800501d9 0x52519c90f1465)) (q (w 0xdec4694a4d8616 0x1c0088560949f 0x29461bb80cc8ac3 0x205400689e30b39) (w 0x278e29180070022 0x7a2529c1c30b85 0x1b243d941e9921e 0x2412e823094ab))) (q (q (w 0x4843534a5784c6 0x20ac490813694b3 0xac066482b843e 0x15e62bc81e69243) (w 0x117c178840510ad 0x215e3a8852313ca 0x27e2440c88112cd 0x148c3a049f98a46)) (q (w 0x296e18487008e83 0xe822c8c1690b21 0x2162190c3a30642 0x21661bd85230fba) (w 0x26a24fec52313f9 0x11cc3ad49a98296 0x7d43af4a5d8eb2 0x7d451e4a5f8da6))))) (q (q (q (q (w 0x2986184867e947b 0x3400380110bc5 0x29960b989c294c7 0x3400380110b8d) (w 0x299e092866e8b8f 0x28b2228c4c108a1 0x120e42985110906 0x1322260c523009d)) (q (w 0xeda516c4c70122 0xede131800f04be 0x220622585231101 0x22c1ab83770195) (w 0x133c3598313010a 0x2964422408586a6 0x19ae08a866a8197 0x840a08a1900f1))) (q (q (w 0x148c118843b07d6 0xa1a52cc27b0d67 0x17429f85a1053e 0xf342cb428780be) (w 0xc74143429f8376 0x1fe430485b506ae 0x259a143c37b014e 0x1122440c881071e)) (q (w 0xc140a681630bae 0x2843f1842b0572 0x1694203827f10fa 0x18542d886170ba2) (w 0x53418b859882c7 0xd5415c82b3060a 0xdec43e80a10fc6 0x16c430b85a504fe)))) (q (q (q (w 0x5cc48540a18c2a 0x8461088198829b 0x16ea18bc3a70e35 0x16f41f84355878e) (w 0x1cac28343a782e6 0x5cc06a82168893 0x141e3e1865514c6 0x19540088a530299)) (q (w 0x264c3e18007001a 0x16f60e1814c8b33 0x1ec4030814b10d5 0x1c0c37287a90eba) (w 0x21f611d824c8baf 0x1f0c34e806113d5 0x19a2485c2510346 0x52c4c24967822a))) (q (q (w 0x14842b7890a94a7 0x29a630c80cb10fa 0x117c2f085510299 0x101c3ad85e1856a) (w 0x14d437181c302e6 0x29b6030857894d7 0x29be1fb869f014e 0x5cc0e18a6b0ef6)) (q (w 0x1b8c0a5875b0e02 0x1e9c3d7887d0a6a 0x29ae29a81390f6e 0x101c29885e10ebd) (w 0x1dfa538c8430386 0x1b240e18a7114de 0x14c43af88430e0a 0x22b40db889894e3)))))) (q (q (q (q (q (w 0x1d7c3d987bd14e2 0x29ac428884b0bde 0x29a430c80cb0a62 0x1dc44f38a6c9133) (w 0x21f643e86f6915b 0x5cc20385e10ea1 0x70c45686d90386 0x1b640a5875102e6)) (q (w 0x1e243c6878710fa 0x21f630c80cb1132 0x1bfc37085770f49 0xad40b6845e9133) (w 0x1be4382801b0886 0x9540e281bf0de2 0x7841b281e5085a 0x173c2a5814b0fc6))) (q (q (w 0x101c30985db0c2a 0x1b2c53286d28037 0x184c2ed84070036 0x1bf42de86de8037) (w 0x152c2eb88990036 0x15bc30985850c2a 0xfdc34f401b8a42 0x1bd4456c0a7037f)) (q (w 0x29960a5836503ca 0x1b9c1fb80a10d3d 0x1b6c34486cf0da6 0x78a050ca650dae) (w 0x1bf436f8777115a 0x6c2eb88990142 0x1854290854b0ade 0x1bdc2a585768037)))) (q (q (q (w 0x185436c878d0f0e 0x594382401b8036 0x1d143cf87b30f7a 0x28429886a68143) (w 0x6c421883f1096 0x21f40f782070c06 0x1d62050c6190196 0x10b4230840700c2)) (q (w 0x2034128843d0346 0x18542e7839b07fa 0x29c34f41658296 0x1de40e183f703ce) (w 0x70c37845778dfe 0x1a7c268886f0972 0x10b421e880d09fa 0x52c0b28577080e))) (q (q (w 0x18542f885cf0a96 0xfdc0b1869e82cb 0x27bc22f82b50dae 0x1b843748173080e) (w 0x1b2c34486cf0da6 0x13a430985db02ca 0x58e290856f0bae 0x5960e1847d0915)) (q (w 0x1bf436f87a50f52 0x15dc23e88a88d13 0x152c3d987b509a6 0xe7425e46df8c2a) (w 0x5cc0e188ef08be 0x184c2ed86150be2 0x117c03f84b8873b 0x7c427583c50642))))) (q (q (q (q (w 0x1c143838283056a 0x17c41ce86f10d1a 0x95430985db106a 0x59c20d87e30542) (w 0x18542e78407085a 0x42c477407f8296 0x152c0b981c30332 0x42e290856f0c2a)) (q (w 0x1bc437a8a37037d 0x52c36f807f0216 0x514030819880ff 0x11e415c81d3038e) (w 0x134c22d845f0972 0x1b9c3748173080e 0x1b6c36786d30dc2 0x18542f8807f0d96))) (q (q (w 0x14842b786130bb6 0x1a240b1801b0bae 0x19f203fc5210ade 0x139427e410b822a) (w 0x2614085414592b6 0x58e30a85cf0296 0x1b541fb83c90dad 0x199c203842b04fe)) (q (w 0x58c36986e10dd2 0x184c41a86150b9e 0x58c08a867a82c7 0xfdc1e4877c82c7) (w 0x173c41a89a90ed6 0x1efc34086150c26 0x1b943d4875d0f62 0x24140a2843d02c6)))) (q (q (q (w 0xd5434241c78c32 0x5d42a3859f08ee 0x11640408319025e 0xad431683a308be) (w 0x184c2ed88350506 0x5d642f8255080e 0x5d40e9c1150cdd 0x52c3f188e902eb)) (q (w 0x1da4242846083e3 0x1dbc21f806110e6 0x148c3b686711382 0x7140b642b9887a) (w 0x18425c82350332 0x229c22184d30a16 0xfdc3bf87810ce6 0x106c51b82830572))) (q (q (w 0x18542f887dd0c0a 0x95420385210ade 0x74c0b6c14b0fc6 0x52c3f182a103e2) (w 0x28e20e2c41b11d2 0x12e428581bb044e 0x1ba433384d3079e 0x71c20381c50dce)) (q (w 0x17c43ee860502c6 0x1fc474810b0c2a 0x58e30c80cb0142 0x134c1e7847d0a15) (w 0x58c3d587ad0cf6 0x23a40e387dd0c0a 0x32c30c80a100fe 0x23a41e4868082c7))))))) (q (q (q (q (q (q (w 0x18220e2c613106a 0xfdc3b5837b04fe 0x1ec43df81c50efa 0x1b943de87a90eba) (w 0x32c03f81c702c6 0x74203fc0a10c32 0x5d20b1c2390d2a 0x10b420d87e30542)) (q (w 0x101c30a85cf0296 0x2774053874c82eb 0x6ec0b1817502da 0x52c0f081e5085a) (w 0x101c30a85cf0a96 0x7bc103801b0caa 0x32c30c80a100fe 0x5b6065807f1252))) (q (q (w 0xc24343886d0f4d 0x1d9c1fb8777078a 0x234c277837b087a 0x1eac3ab87ad09a6) (w 0x148c3ee85f902da 0x1fc0f782070142 0x29c3b5416d8196 0x33c458877d07ee)) (q (w 0x58c34083cf147e 0x20d40f081e50376 0x52c30a86130a96 0x1d743ce87b10f7e) (w 0x6c0b686e50f52 0x32c03f81ef040e 0x74200dc0a10c32 0x1bdc33a81690472)))) (q (q (q (w 0x27941ce83c908be 0xfdc41a85db0ee2 0x28dc20387630c26 0x1b643c687870f22) (w 0x32c00d87510f12 0x178200dc0a10c32 0x1c1c0e18173080e 0x29bc3c0407f8dd2)) (q (w 0x1c1c0b981c300fe 0x25f203fc6e90296 0x1d843da807f120a 0xbec29587ad0f7e) (w 0x18450c825080ff 0x10f421685d30ade 0x1e1c0a58407028a 0x1d443c486d90f1a))) (q (q (w 0x6c17d820700fe 0x6e30c80cb0142 0x184c2c287970b31 0x7bc473867c80ff) (w 0x1a7c05381e3022a 0x152c03f877907ee 0x1fe37f86e10c2a 0x148c27184230b31)) (q (w 0x161430c80a1882a 0x58e00d81458c26 0x68c03088030f85 0x298a0b6c23f049e) (w 0x23bc271842301a2 0x5b44b381730386 0x1fc00d84150a46 0x1864290856f0196))))) (q (q (q (q (w 0x5b408a866682eb 0x15bc065807f02ea 0x78a0b6c6190a42 0x1a7c053816503de) (w 0x5b44ee86f10da6 0x186403f86150a96 0x186203fc1630196 0x1acc31341638b7a)) (q (w 0x184178827b0616 0x58c3788619056a 0x14842b786130b0a 0x28020b1c6170b4a) (w 0x1b2c36986e9056a 0x184c41a865502c6 0x58e03f801b082a 0xb40118a5106b1))) (q (q (w 0x10ec14c81ef04f6 0x15dc053814103c6 0x1b843bc83f70d3e 0x16c42a585230dfe) (w 0x246c401402d8c2a 0x70c109822700c2 0x184c2c2861902e6 0x32c3e185210ade)) (q (w 0x5cc0e185cc82cb 0x1c8434d87530ec2 0x58c01681650de2 0x186420a801b00fe) (w 0x8c03c898a80ff 0x50421d829913f2 0xfdc0ca81990346 0x1b4c36b817300c2)))) (q (q (q (w 0x15bc016807f0d96 0x105430c85230a42 0x32a011c1630036 0x5a40e8402d8c06) (w 0x1fe12781a3032a 0x1fc08a82390cf9 0x1d64290856f00c2 0x744211887480ff)) (q (w 0x26920b1c52309c6 0x1841aa82f114b2 0x186406581630472 0x15bc3098835056a) (w 0x1fc30b85a50a42 0x186420a801b0046 0x8e40b1407f8196 0x59403f81d282cb))) (q (q (w 0x32c20a801b0046 0xa64211800680ff 0x68c0cb8141086e 0x293c4df416d8a46) (w 0x25440f787650d3e 0x28ca0bac16d04a2 0x1840ba83f70eea 0x32c0b2861902c6)) (q (w 0x5940e985210ade 0x1054011807f0196 0x1c14c40238036 0x1840cc807f8282) (w 0x15bc0a2877d07ee 0x6c20a85230a42 0x1c0c0b9879d0eba 0x51630c80230f62)))))) (q (q (q (q (q (w 0x58e309883506a9 0x10540b281150d01 0x6c0658023028a 0x4e43d940238d4e) (w 0x162a0a2c7b50f5e 0x1c0406a816582e6 0x5d61cd867f0fee 0x1b2406a83c70b15)) (q (w 0x5d409c87050d06 0x4e43af41758c32 0x289438241c58eb6 0x93c3eb82070346) (w 0x28411f8589049a 0x14d4298852b028a 0x17042a882188143 0x1b2406d83550386))) (q (q (w 0x256437387050d06 0xad40508175044e 0x14c429581450c32 0x14c40e280cb0a6a) (w 0x6c01180cb0a6a 0x20e4103880c8143 0xe6c1fe80a105f6 0x14d4295801b0852)) (q (w 0x2042050c0cb0046 0x1a7c05388e70c22 0xfdc03081730386 0x4e4371877b0e02) (w 0x1fc2bc4175840e 0xfdc34f80a700ff 0x1e8436480610386 0x5d437387050efe)))) (q (q (q (w 0x14ac0a286190a46 0x8c05085350a62 0x71406584150036 0x8c29885350196) (w 0xbec44087ba8143 0x5d629585350e96 0x2843db81390f79 0x32c29a853102ea)) (q (w 0x286011801b082a 0x22440cc814110ad 0x5342c487d70b4a 0x5cc3a8839b00c2) (w 0x279c030807e838b 0x148c0e2877107ee 0x70c0b987510f0a 0x22043c5407f8f1a))) (q (q (w 0x7163c882fb0a52 0x1e2436c807f0ded 0x6c20a86190142 0x8c301817480ff) (w 0x32c20a801b00fe 0x1cbc30181c48143 0x6c011807f0142 0x249200dc0cb082a)) (q (w 0x4e42b189950726 0x89c2834023840e 0x2861bd860e80ff 0x6dc3e1834d13d5) (w 0x5d611f824f0346 0x1fc12781b70245 0x15bc0ba807f903a 0xe6c30985210b0a))))) (q (q (q (q (w 0x5d62b68174838b 0x1b9a0e3c1150ce5 0x152c05085ef110a 0xfdc0e341d18c2a) (w 0x28b426881d10d3e 0x14842b7890b03de 0x71401181750822 0x1ebc4e887b282eb)) (q (w 0x274438241c58f4a 0x277a0e8c6fd0e02 0x5cc4f5835f00c2 0x13440d181c503a2) (w 0x239c516824f03de 0x15bc3ee85f9047e 0x104401186190a42 0x74c1aa8a60838b))) (q (q (w 0x28b20e8c613106a 0x9441bd81ef113e 0x27ac0cc81a30bde 0x18644b3817300c2) (w 0x15bc3ee85f90822 0xfdc34f81d30a42 0x71408581d1038e 0x186400d81750046)) (q (w 0x14c44df41758196 0x32c0118175038b 0x12a449340238036 0x109c271813f089a) (w 0x148c11f8a2d049e 0x6dc1a6816c82eb 0x2844df41f184a2 0x28b411ac4d10433)))) (q (q (q (w 0x186434f81f103de 0x14842b780cb0272 0xfdc03f81c683e3 0x1864309858503e2) (w 0x32c00d802302ea 0x18434e407f902a 0x7bc10c416d82da 0xfdc34f816d04a2)) (q (w 0x15bc08581d1038e 0x134430c80cb0a42 0x28b426e801b145a 0x8c00d80cb047e) (w 0x1c0ab416d80fe 0x81c51689b3084e 0x32c291816d049a 0x205403f80230036))) (q (q (w 0x45408f861e8047 0x5b609c89be80ff 0x5b442884dd1459 0x32c0118531102a) (w 0x243c51c40238036 0x32c301802282db 0x278c1a684608047 0x6dc0d186191326)) (q (w 0x5d6103885312a2 0x211c5168427121d 0x32c0ba81d1902a 0x1afa0bac0230036) (w 0x8c0ba81f18a56 0x1c00687fe82eb 0x214c34e82198022 0x5d60658175040e)))))))) (q (q (q (q (q (q (q (w 0x9fe29a852b0f75 0x8c0ba81d10035 0x9d4211873282eb 0x34526869c8507) (w 0x25440db8011000e 0xa66065820710a6 0x12b4150c90f13b1 0xa0c48742b98a46)) (q (w 0xa642918815108e 0x6fe0df8a328533 0xa6601182990035 0x243c26783b10449) (w 0x214c1fe881510ea 0xfdc5194319840e 0x81c42989050632 0x1a7c05385968633))) (q (q (w 0x28e40f789290376 0xa82190c23911d2 0xa6418c869d1002 0x32c00d802302ea) (w 0x8e1bb83708037 0x1a9a0bac0d11305 0x34433c401b8036 0x6ec0f580a903d2)) (q (w 0x2a609f82170426 0x16243eb80610329 0x19543e181730152 0x93411388e70d3a) (w 0x2a610082510346 0x7a609f801103d1 0x32c30c80a90035 0x7a429182828153)))) (q (q (q (w 0x6c10080a9042f 0x20140f440a98196 0x18437842838402 0x32c141801a8533) (w 0x209c0b640a98152 0x6c10082170476 0x6c14180a90196 0x32a00dc6a70196)) (q (w 0x205426040a984a2 0x26342ce416d88fe 0x11840038011001a 0x14ac10bc4250952) (w 0x264c40a86bf0982 0x13c41a681a30c32 0x6c0b682510c32 0x170a141c6a70196))) (q (q (w 0x214451680d1141e 0x1c5318011001a 0x130421284830a22 0x264c09f88150f86) (w 0x32c12688e7044e 0x21d218cc2830036 0x130416f8355884a 0x19fa1c9c523102a)) (q (w 0xe4c00d439d822a 0x20b2141c3190506 0x1afc51d85f70fba 0x93c113820703a2) (w 0x6dc29184ad0633 0x81c17d83188763 0xa0c0b68523095a 0x13a18cc0cb0036))))) (q (q (q (q (w 0x68c4c98815042e 0x148c1d8834d0632 0x81c0b682fb0c32 0x85e065801b0506) (w 0x1a9c02784250431 0x6c291869d102a 0xecc51f404f842e 0x21d44878a3308de)) (q (w 0x93c25688150472 0x93a10bc523036e 0x48c35342198472 0x85c29184ad0432) (w 0x148c4d78a328247 0x1fc3534283902a 0x13c10b88e90633 0x21d21d8c0cb0036))) (q (q (w 0x20542918741135e 0x243c08f86368767 0x25541d980e50442 0xec412386a700fe) (w 0x32c00d82170246 0x200443a40e5809e 0x1a7440a86a705be 0x13c07285230c06)) (q (w 0x7a2027c0cb0036 0x39640a84c1084a 0x392091c11510d1 0x32c00d804f0402) (w 0x11a410d88f881cb 0x108c21289411206 0x205409f828304e2 0x23a4126852303d2)))) (q (q (q (w 0x13c100801b01ca 0x14c40ba401b8196 0x20744df817314c6 0x4e435387c30caa) (w 0x147a027c227047e 0x1afc15c89bf0bee 0x12bc0f782fb08e2 0x21fc2788951087a)) (q (w 0x170a072c2270a46 0x1c00889bf149e 0x5d60e886bf001a 0x1a7c05481ef040e) (w 0x18640278523095a 0x32c00d83f907f6 0x15c06d8a048153 0x18cc3b880a702e6))) (q (q (w 0x86e3c486d90dee 0x89c34f80e50152 0xfec1fc8619009e 0x1df2054c0cb0036) (w 0x70c2da80db010a 0x122c3fc89830376 0x2054053852b02e6 0x264c35f87c30caa)) (q (w 0x13c34f8085844e 0x6c1fd83f90c32 0x86c06580a9048e 0x32c30c80a9036e) (w 0x6c1fc83fb0d3e 0x454531404f844e 0x2a611f86a7103a 0x7440e1879d02e9)))))) (q (q (q (q (q (w 0x9444a8848b03de 0x89c4c987c30caa 0x39634f80a904fe 0x2a407282470109) (w 0x2161fc83fb0d3e 0x5cc06d85291305 0x1bdc3c587710f22 0x13c05480850f12)) (q (w 0xfe40658619044e 0x12b44de404f8036 0x14c442c40858a46 0x4e412581ef010a) (w 0x28b4143877c810b 0x70c12a814b1006 0xd7c2b784d10262 0x148430785970c12))) (q (q (w 0x14c41bd80a702e6 0x1f0c32a881503de 0x4e447389bf1326 0x2140db807f0346) (w 0xfe434f861905d2 0x6c1fd80cb009e 0x234c31f40858d4e 0x26fc35f81d106f6)) (q (w 0x93c0f78207036e 0x1a9c1fd869f049a 0x6c065808501cb 0x8d42434085809e) (w 0x7bc103885102eb 0x32a10dc69f11ce 0x81c0ba4235849a 0x5d6065823503de)))) (q (q (q (w 0x86c0ba85350739 0x6c1fd869f0196 0x5d63538085009e 0x7444df85f70141) (w 0x9fc126820703de 0x211a0e8c3fb0d3e 0x70c3c6824d040e 0x27fc2e684050376)) (q (w 0x1e2c3c881730a52 0x1cb43c486d90dee 0x5d40e887830d4a 0x32c30c804f010a) (w 0x266c351404f8036 0x3400380110c0a 0x14ac21284710fba 0x89c40a86bf0982))) (q (q (w 0x6c027816d07f2 0x5b407240858d4e 0x21400d80cb009e 0x32c1fc80a8810b) (w 0x26e43d340a98036 0x13444d98313099a 0x5040a584f30ace 0xdec05081e30376)) (q (w 0x26fc0538597110a 0x148c4c987c3102a 0x14842be87f90b6a 0x18c2072c7dd0bf2) (w 0x394353416d823e 0x186442883fb0d3e 0x2a4126820703de 0x2a604280cb0036))))) (q (q (q (q (w 0x2a40428393009d 0x21608a8670809f 0x19e2016c02d009d 0x39651980a9822a) (w 0xbec19041758472 0x32c00d83fb120a 0x25620e8c02d009e 0x6c1fc804f02ea)) (q (w 0x29c4a7421b8196 0x9344c98a3903de 0x32c1fc804f02ea 0x18542a580850036) (w 0xbec00d83fb03a2 0x17da042c02d0436 0x2842cb84d112ee 0x28605389bf102a))) (q (q (w 0x264c17d81ef0d3e 0xb403f890511d2 0x214027821707f6 0x264a042c01b0196) (w 0x23a40f7827f0142 0xb4042804f120a 0x6c1fd869f0196 0x6c1fc804f01ca)) (q (w 0x20740f4402d8d4e 0x32c016820111ce 0x22a2027c01b07f2 0x1dd44298665139a) (w 0x7a440a842704ee 0x80412682270d7e 0x13c06583fb005a 0x190a00dc01b07f2)))) (q (q (q (w 0x14ac13f84f1023e 0x32c01682010036 0x1c6a00dc6a7009e 0x1932016c65f024e) (w 0x1a8a027c1210236 0x216008800d000e 0x1912050c11b0c8d 0x171a072c11b022a)) (q (w 0x1dd404241758f36 0x63400d80a0810b 0x85e31b856083a3 0x86e34e83fb0d3d) (w 0x5d211ac30b0c6d 0xa0e184824b836e 0x46c30e42878d3a 0xc2434e42b9823e))) (q (q (w 0x1d3c02d86308643 0x1d8452e850c80b7 0x4041a880968727 0xcc4487409781f6) (w 0x1a1c25184ec81f7 0x20ca1a8c6150bfa 0x182c3ab439d921e 0x1c1c06d87808763)) (q (w 0xf261488372878f 0x123c48780071175 0x1c4e743cf8a4a 0xbfa21bc00d027e) (w 0x220c37a44438936 0x4409a88b688df 0x11f624587c2826b 0x27da10bc11f042d))))))) (q (q (q (q (q (q (w 0x1afc0b983f50c1a 0x89c32a81750f86 0x6dc12682510346 0x74447f8251042e) (w 0x19a406986f487eb 0x2454475831081a7 0xa1c128431183a2 0xa1e18881d111d6)) (q (w 0x934113847d0ca9 0xfd40c688f90376 0x8043234287850e 0x191a143c11b050e) (w 0xa1c08d823f11ae 0xc4633c8a62850f 0x1a1a143c287022a 0x244418843f588e6))) (q (q (w 0xa1e14380a1022a 0x6a23ec8a30ef5 0x4b4404401b87ce 0x120e1fc887687cf) (w 0x1fb2242c48f140d 0x125c16044a3892e 0x13061f48a0a8583 0x25a2252c52f0949)) (q (w 0x4c443244cd913a 0x13ae29588a889cb 0x6b2279c3e90e85 0x125c24141ad8a6e) (w 0x13f62958a148907 0x21521f7c3ef1161 0xfa42754507895a 0x13ae29584f287d3)))) (q (q (q (w 0x1a9a279c4730f11 0x3409a4511850e 0x13a409f80fb000e 0x129207dc20310a6) (w 0x28a4392413588e6 0x54424e89b28a3f 0x1bcc1bd86f682a3 0x4d609a89ba8a6f)) (q (w 0x1586288896b0c31 0x11a22b6c81502a1 0x46c33144698932 0x68c09a86548aef) (w 0x43c32c413584a2 0x72c2088846821f 0x144628886188b13 0x5322ccc93f04f1))) (q (q (w 0x243c264414d8376 0x146628c8815084a 0x16f611381690425 0x1a7c4df837b0d4d) (w 0x14de29b87048b87 0x5d4292849f0641 0xfba288c5110d4e 0x158428845c781aa)) (q (w 0x5660ac88c08a23 0x11ea2b0c1270ca5 0x244c252447b83aa 0x10fc3e287c70fce) (w 0x18542e787dd0bca 0x174e090871a894b 0x132a2ebc0b10e4d 0x48433545e18652))))) (q (q (q (q (w 0x17f61ec83b88bcb 0x1c5a305c1211089 0x48434946118242 0x187e01a80748c3b) (w 0x9e231bc4910601 0x234047463f8d56 0x23e35783de811b 0x135c01b82d90cd9)) (q (w 0x183c3f2883509b2 0x48438a42d98c26 0x191603482fe89b3 0x19362c2822b09d5) (w 0x120c17382950825 0x120e00182c9092e 0x1782017c02f06e5 0x9741b645e189c2))) (q (q (w 0x4ec17a466384c2 0x199e14889791196 0x2ca335c56f0331 0x19c613182610026) (w 0x1f720c0c181026d 0x14f4366467980da 0x14bc29387ba8a7b 0x1d841f787808cf7)) (q (w 0x188c1f7467d8f6a 0x11f623e87788d03 0xa6014802506e5 0x1a0e29385290f71) (w 0x1a1636e809b0cb5 0x1a2603680db0741 0xae615c81170cb1 0x1182346c2170d4d)))) (q (q (q (w 0x36c340469380c2 0x1e2409087188d2b 0x1aae090870e8d47 0x228a359c9b70e21) (w 0x279411583f10e56 0x1c443c587710f12 0x1b5609084628d93 0x28c43c846db8752)) (q (w 0xfbc10788a28dbf 0x22442df860508ba 0x14a43ca87f90fba 0x117615a806d08e6) (w 0x11f6387822b08f9 0x1bda370c81b0ef5 0x290c3ef46e58612 0x10844d646e780da))) (q (q (w 0x9b413783de8dd3 0x1c0e189862c8de7 0x1c9e06d822b0dcd 0xefc395c0db0dcd) (w 0xeba399c22b1026 0x1c621d7c06d0296 0x6d442e47418d2a 0x5cc30286190a1a)) (q (w 0xad41f7858b0b72 0x204c1df86a301b6 0x8ac1d485dd00da 0x36c15a81648a1b) (w 0x143424986190d46 0x1b41d483bf0456 0xea440983bf0e82 0x1aac3b8416580da)))))) (q (q (q (q (q (w 0x23a0b2c1650a1b 0x23e4a3840f05c6 0x20c2b2817911dd 0xf7c19e83230b3e) (w 0x6c0c681b513fa 0xadc158831311ee 0x8bc1f88689060a 0xd4c30986e7106a)) (q (w 0x115c37984b5077e 0x13c03680db011e 0x1c3438487110bba 0x59440987330e26) (w 0x1a043c441658a1a 0x24d20bcc06d0ea2 0xefc31786e7044e 0xfbc49a863a8acb))) (q (q (w 0x184c3738835044e 0x159403680db077e 0x36c1df8179023e 0x1596311868882f3) (w 0x5e40b2458b8626 0x1aae29586a68d03 0xb8c47646818d02 0xdc404c810c8e67)) (q (w 0x19b4215827b05de 0x8bc20283f10562 0x156441a85cf045a 0x1b9c19e83450d5e) (w 0xf7c29086130c2a 0x1d443c787870e66 0xefc3c2872d0d4a 0xac603680db0de6)))) (q (q (q (w 0xbbe0368287072d 0x1b9c1138935042d 0x23c0b283bf0562 0xae2158c0db0d02) (w 0x89c49a824d040e 0x36c0b283bf0dce 0xa6a0b2c6ab0562 0x73a002c0050112)) (q (w 0xa6e265800505de 0xac608f89350c61 0x1b5c0308173075d 0x12cc4a8801c8cdb) (w 0x7617282e3036e 0x212259c3df1126 0x188c33e416582ca 0x1e44090871e8cfb))) (q (q (w 0xefc33e468182ca 0x73a33ec06d05f6 0xd3c2658005800a 0xbbc39983df068a) (w 0x1bcc17d867d011e 0x1e0406d87a30f22 0xbbe106868102ca 0x19f61ef801d1345)) (q (w 0x1e4441284110d5e 0x248c00246ab8f46 0x1d061a2834f0996 0xbbc355808f0cfa) (w 0x1bcc0b287910d02 0x8ac1c94165841a 0x8ac38c42ef8e1a 0x184c41a86e707de))))) (q (q (q (q (w 0x21342cc467d80da 0x1b9c33e88708b33 0x1a061df867d81b6 0x11f2355c1650d06) (w 0x1a0c1df86ab0c0e 0x1dc223ec06d02ca 0x27cc31746ab90f6 0x10144598619023e)) (q (w 0x13443448313098e 0x1d641c98687044e 0x176c41a875114ba 0x1b434186131042) (w 0x1d0e51587888727 0x1d0c370c45d0dc1 0x1a0c30988350726 0x11f40b283bf00da))) (q (q (w 0x1dec18487708727 0x5941c986aa88fb 0x1d2e21088468727 0x1a223a6c333039d) (w 0xefc47b875d8626 0x23c30988350de6 0x1b40b286830726 0xabc40a83d68ec7)) (q (w 0x184c41a83bf0746 0x194a3b2c06d0d06 0x1da63a887678236 0x1d8c29180db0ec9) (w 0x6b21c9c1650726 0x184c2ca8821060e 0x1dcc39483bf0a42 0x1b4115874f0d42)))) (q (q (w 0x6b63bf877b0d06 0xe4c183c1650d55 0x165604786808727 0x1d72340c7270e19) (w 0x8ac18b46a1877e 0x213445a84d10a16 0x208437986810d42 0xefc2ca8613106a)) (q (w 0x142e036839302ca 0x1126239844907dd 0x1c6a2cac9e91169 0x142c296c5290a5a) (w 0x10cc263450b82ca 0x534264443389f6 0xe9c2e084050aa2 0x53606d82b507de)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,4665489063924366846435387254423731),(3,1867911),(6,1867915),(8,1867923),(10,657604719695413264),(13,14966702233),(14,9187564037727346761873),(17,968389381894357081),(20,999917878961627271),(22,1080969473886650465),(23,8191327264455261339783),(27,12765709902292852490266),(28,3367548648892260790728930442054176270729756678),(35,128654538793103),(39,12886147169),(45,8043708236831480209423),(54,95),(61,76171292834334579537576138),(63,10470162529),(66,1785946),(67,873796744135131270),(70,133605830647955),(71,623995230714383414939600142530),(72,116010960470195),(75,6936682921528885657740),(80,1245281),(84,15369207905),(89,8966135548799832473746),(101,192),(105,981886983817609243),(111,707150362641645626),(114,10470228065),(115,114852675792886373519163437),(116,1094498968963571890),(117,107214867234971),(118,119857237680263),(119,119859250954395),(120,122060556427459),(125,16711688375),(133,128653330301025),(135,10470228064),(136,69955552220664109067963232467118645286),(137,10469769281),(139,1179673),(145,131955221037153),(149,80273610948643),(154,911194599560858907930411343985),(155,873792345753075846),(156,139104932995265),(157,124804368777350),(158,14905419600110310195234),(159,195),(162,8633945489401927565418),(166,604188185362824775845779300399),(167,968374537145409671),(168,9150666051479267631279),(171,100067236438150),(172,73450729886136376067539078),(173,126456052375695),(174,1076474122610204806),(177,38689574267800754443640861),(178,41875611089512437483223254212376281147),(182,119856431898714),(186,1966192),(188,40380189012104038830044811131819352123),(189,846779546028187787),(192,8670843515787013144710),(193,16174817455),(194,128654538793098),(195,71939720181063231424544906),(196,73450582456316567458594962),(201,1360181098931675174),(208,71938244391981243870298246),(214,5030631859725666489605517920968763),(223,1026943323137605718),(226,16644055137),(227,119857237205082),(228,2312358120432819174024336059219974),(231,102266796662930),(232,122602056826927),(233,113260167438414),(241,11437499272096421175318),(244,15302328503),(248,16912490593),(253,9335169527061703000269),(260,1116998823077920920),(264,91276076326414622486913038),(267,1179745),(268,106115422879901),(269,14965981262),(270,9335174031210683580598),(280,71939609680754869359984774),(282,125903745851471),(288,1139536612692541596),(293,106114751537264),(306,12027736546106740891654),(307,247614002861602096447494873094),(319,138554572284001),(321,869292044593143887),(322,1878064824006098994),(323,7121267441558950232111),(325,8781690632659353026761),(329,8006855301971831169081),(332,927843781712404495),(333,22290609837908312371514237480592563086137301663841),(334,1035945575462789254),(335,67960412152772101404085898767929458710),(336,138555110088932),(337,68916963067816319242567830),(339,1094503917571219657),(340,1630427866859126826),(344,8892312534362259988570),(348,1245328),(350,12175256455500821782538),(352,1085496716705767594),(358,1040453573605990535),(360,71939794188743398680805580),(361,70730351792736862400528588),(362,1053962173263995018),(364,11693407059935912877382263540166254265434208747546),(365,1139544861982597307),(367,9298240007917839073450),(371,71939757254709658328088714),(375,517271073270051412395876169341864531050555),(377,56220437682920203387068467),(378,1040455773166624934),(379,69823804979453883109982342),(380,113813011087502),(381,16913465473),(382,9335151499467107565724),(387,41875611039993929143651847401456222267),(392,1277980),(395,131954280882240),(396,1278096),(400,13825351777),(401,282280555275775397087943393298),(402,12470512453668838203410),(408,15369437304),(411,981902380739747986),(412,73148203431966121018425546),(413,1089990970819895442),(417,119861331779735),(422,113259361722383),(424,316950433453554853059087794264),(426,1941675),(431,4722789847626051567654),(434,11437499272096421175334),(446,136353804386393),(447,316950433269082905973854011442),(450,1080947479962837016),(451,9187505488733838868674),(452,8412692696941886718105),(456,9187505488733100589209),(457,343045836853348072642288804235093673484347),(458,136354006221005),(459,16174817326),(462,1139547611231715554),(468,13825998926),(469,125908511481958),(470,13060772240176380764199),(471,4722830383870988599310),(472,1080990368231374945),(473,1058468522609983626),(475,1085496715900305582),(483,1135026965348057115),(484,8523395679932774998166),(485,123315045737123898500644930),(486,123617129618052973334986786),(487,8892357586301117382806),(488,1612345848116092966),(489,8412710713539151020189),(491,76171182144862937690120394),(497,138553297944732),(498,68916963040788673358667911),(499,1819518574713471015),(500,563013731606028348),(501,1071983720074961031),(502,12618090910408166268950),(503,12765628834750780792858),(504,1558296054712582203),(505,9298276039463033012434),(506,38690238436166247341867100),(516,194620672491619),(517,194621209362531),(518,194621209395299),(520,15705358563),(521,16242229475),(522,16242262243),(524,9003105614084372316335),(537,75264635376620353927921863),(539,1867943),(545,1040453573606424718),(547,7627077366491404415415201427030088),(548,2596457949340253374254621141884954),(552,9187559539076998037683),(553,1117025214578360496),(554,136355549880520),(558,37783101309053563839307835),(560,38689426680315922522431502),(561,1080969470195392576),(564,1062978719843737770),(567,981886983817895994),(573,20771479616320841815933116225465679906),(574,131956025802831),(577,599234011486632664189098901639),(578,132506654941360),(579,1139544862251368636),(580,76171219038350535756120285),(581,38689574254271261716135983),(593,1058467972115964046),(594,21270183533374755887196226201644826664),(595,8486186851289478258711),(598,132507124932784),(601,41875732783970059393227771395430891599),(603,4722888963654916227154),(608,12765583798204147130397),(614,68916963058801972490772634),(620,15369502817),(621,7627107077052457967525339046019156),(625,8781695141208057626798),(626,2028404386284037923462673126735878),(627,138555110105300),(629,1032536902406527520764768780347),(632,132504104665233),(633,1053911039865626720),(636,75264598406563314047271062),(638,14020088509750865256508),(640,1121523865061097589),(643,8892402621749917139120),(645,2810224686199851151726968290613135101592821819),(646,14631305306),(648,999905232430301278),(650,1035927976296177703),(652,139104597467324),(653,1139544311153205436),(654,1139540462862344349),(655,1540348726613663766),(656,28992077918),(662,131954281291901),(667,1117010367815032890),(669,14351864145614343323654),(670,9150449851754151936057),(671,14499438098204019736582),(672,14647012050793696149510),(673,14315123789751604543522),(674,14942159955973048975366),(675,15089733908562725388294),(676,1914089222441812010),(677,3449143),(678,3481969),(679,3514655),(680,3547451),(681,15772401839),(682,1562800749489078286),(683,1116998272918749241),(684,3547423),(686,14794739135668052885538),(687,3187043),(688,927825092632232001),(689,1139547611231617208),(690,4722789871818260496443),(691,1540279456911474743),(693,1891538234929102862),(694,1117024664486863023),(695,3547439),(697,9298276025712023183453),(698,8781699639858607759502),(699,138548666663009),(700,16624574905800796888285198),(701,1982578),(702,3547447),(705,3121467),(706,3416379),(707,1630433370859986986),(708,76171477315285565692141751),(709,7785102511540955471931),(710,14020088512500852293692),(712,51686301618930709220950063),(714,9187577558973267247304),(715,4722789852024635015190),(716,4929197529088858709148429392117954),(717,80273610948709),(718,1035908187906162790),(719,15052993570294320398402),(722,3481935),(723,3514703),(724,9335079443521531822237),(728,3449175),(730,3514711),(732,3383643),(733,12765628834750780792861),(734,1414234198319259698),(735,3514715),(737,16644751449),(738,4722789854223926706202),(739,104576031414278396255363101),(742,174245343079428345645767602044337928880162),(743,3449191),(744,3481959),(745,131954281152609),(747,6752197464743073595478),(748,9335151511563212128460),(749,3416427),(750,1573008),(751,32342381650910976496230442),(752,1139544310817661106),(753,702641815480746012),(754,12886179937),(755,138553096110173),(756,9335124487216131956941),(757,125907906732129),(758,38690090848697360352739384),(759,9150620988537844391975),(760,3449203),(761,11437765008663691845682),(763,138555110080629),(765,131955221250102),(766,9335052420824926757018),(767,127008023109834),(768,1053922586415644778),(769,16980123835),(771,25569525854),(772,576509136654090295),(773,1572961),(775,4722911482202540408888),(776,126456722931809),(777,27918336094),(778,28186771550),(779,28455207006),(780,1425454),(781,125357346152594),(782,864771402066083937),(783,905307647472943244),(785,23287824478),(788,1135039056150757441),(790,4722848418613416312911),(795,8892330556458291216526),(799,5132063720829920483788770913091778),(802,8781650092015765282961),(803,1245208),(806,126039482375448200147902523),(808,1085498366912733360),(810,1917034),(817,122060287959235),(818,9003105606939157643476),(819,571995401502796126497476264070),(821,1950084479993561102),(822,4422015942459938325660716440707119),(824,133603750527158),(828,3383424),(829,138554572284025),(830,4929204951892505307395019772747835),(833,136355549028477),(834,125906296438807),(835,4722929496601989464156),(836,1558296054712647739),(837,819735405792378934),(838,144),(839,837749804301860922),(841,38689426680329117131735087),(842,38689574254288856049901627),(843,8633918497494601515146),(844,3793251341227086400811801053454418),(846,1687630),(847,1753174),(849,15705047146),(851,96),(853,131956026753114),(855,133605831188693),(857,12886147168),(859,16175128798),(860,71939720343215909902057670),(861,15503966415),(863,2064508),(866,4612109392530448465962),(868,4868357726708844552031505830608955),(872,927847080649941007),(874,131954281029711),(877,131955221332065),(879,138554572914812),(880,7018307999973404286169161705054267),(882,102262165332026),(883,601677549331022881359477039130),(884,8781708650906891436236),(889,138553297944777),(897,7785102518687781052495),(913,8966144560948835467414),(915,73446966471072129072242747),(917,73446966471072129072201787),(921,614091105937186065674684440776),(922,1071978770997559371),(924,9187573055923462799573),(926,896342341883292443312474710090),(928,338961617419128120056336216252524655026362),(929,131957099675727),(933,1135043461848539314),(934,8966086009753687212211),(942,1558361475721683003),(947,113259899002958),(948,13825671246),(970,233104854622302),(993,1523770),(996,130857185968303),(997,995415378108162204),(998,1117019159009239136),(999,11437247068317056942099),(1000,1071975473000079495),(1001,102261024579611),(1002,1094503917638443206),(1003,3481903),(1004,13872496542763753201752),(1005,1035947773545725979),(1006,27717009502),(1008,76171182131347190535807180),(1011,4464634545523806421080),(1012,8781650092016101015691),(1013,68916594069877852527411339),(1015,1058448728514674830),(1016,11142297321521979711530),(1017,91280836198875739233411086),(1018,1094478076094898346),(1020,28723642462),(1021,576512431094939662),(1022,4722789871818260430907),(1024,131956764057679),(1025,11142315338119512449038),(1026,131956764950625),(1027,8965991420966902775942),(1029,1139543212648243401),(1030,1121523864993988761),(1031,93693927983656080322551830),(1033,16913006721),(1034,227),(1035,80273610948704),(1036,1396217593001721878),(1038,139103590629532),(1039,927843787484176442),(1040,3416445),(1041,14315123807345938333762),(1042,76171514199766513923948765),(1043,16980418748),(1044,16309330098),(1045,58639839069355527435075730),(1047,1062978718233223343),(1048,14899863727),(1050,3416411),(1051,136352327803005),(1053,136352327802993),(1054,16644055165),(1056,16644571265),(1057,136351656714294),(1058,1572928),(1059,1135043461848514738),(1060,72846562317888475188551850),(1061,136354877939814),(1062,16309330130),(1063,1035930179346415643),(1064,16644964481),(1065,16711983288),(1069,995415378779332754),(1072,8486484158686758821927),(1073,106114683740217),(1075,20106601840632532152688240744504418314),(1077,11142315338119445266446),(1082,1867947),(1084,8670987648569691291822),(1085,1080983771161567322),(1090,1396163716999208998),(1091,1116999922856960055),(1092,13651108582383788974135),(1093,224308023312483),(1094,1085485721589465289),(1095,8670969634721742692491),(1096,3481963),(1098,11585073225236054728730),(1099,7932973744041330139274),(1101,11437445227251558137903),(1102,122060489121946),(1104,1139544860908855483),(1105,14020088508102268911676),(1106,139104933011684),(1109,16175194339),(1111,1896078671618916402),(1113,13355929156955920621615),(1116,1085489569880162502),(1118,131407277580488),(1119,12953550905),(1120,1094477526070509718),(1121,1094477526070542490),(1122,76473450479740094625972418),(1123,136904567341208),(1124,8966135555399117086874),(1126,129207314800838),(1127,3506304),(1128,1094498968359362743),(1129,4612231017210527285304),(1130,4722789871818260496410),(1131,106115490046105),(1132,563003285842837578),(1133,106115489988665),(1134,1099011915513651410),(1135,7505387856700126030729720984199195),(1136,15503966383),(1137,1099011914909311159),(1138,133604756594739),(1139,139101174431901),(1141,15772401871),(1142,74962293209729256948269256),(1143,4722789853673566847002),(1144,999917878962176135),(1145,12953452601),(1146,1950088878576943126),(1147,569519521424225367597751271618),(1149,13208413754460270772294),(1150,13208891140419489685574),(1151,15772475614),(1152,1396163716999209010),(1153,589329584920792352575284904130),(1154,1121502422637977753),(1155,1071983720075411495),(1156,116009685147786),(1158,1612413468148555846),(1159,1867955),(1162,16175161566),(1163,1121530461929537689),(1164,42041764581562445830645806811278049468),(1165,12953550897),(1166,38689094629935189986861085),(1167,1040450275608510671),(1168,7969822193993452159111),(1169,1121530462130938039),(1173,114852565094406983399596124),(1174,999917878961135687),(1175,73148203422957272563351750),(1176,1085494518957662409),(1177,7343118714436594789648017815846982),(1178,132504104698001),(1179,1085498367919333575),(1180,4929207435329698817189611755372738),(1181,1139544311555875029),(1182,923349533773119624),(1185,1071983720075436198),(1186,1139516821147566234),(1187,601710194387062244390360170690),(1188,8523395679932774531207),(1189,8929066404872709161106),(1190,76473450479736795956920521),(1191,1396214294534086678),(1192,136902151110809),(1193,15302320278),(1194,1058449279075721355),(1195,1026942225639629000),(1196,136902151209113),(1197,1121523865061171353),(1198,1094478076094898330),(1199,1062978718233084003),(1200,8966153550553824026798),(1201,16175186149),(1202,8929206035155875651785),(1203,102265051160634),(1205,16175055023),(1206,13208413748962376736809),(1207,113256140496911),(1208,1071978770998018063),(1209,623987674079266906143974391953),(1210,8966117537701804040339),(1213,15503941839),(1215,73449401725068866288173190),(1216,1085498367650685073),(1217,4722789854223926640666),(1218,13208386729564038815782),(1219,104575551798932480008347677),(1220,129207314800782),(1223,1116992773347090489),(1224,15089733922307694616582),(1225,1490998),(1227,1094503917571219669),(1228,71939277553795349765021835),(1230,15973671119),(1231,1094478076094660755),(1232,103366643761299),(1235,999912930018713742),(1237,1071953480081793039),(1240,1071985919300157646),(1242,14430101679),(1243,10201333825),(1245,1884262),(1247,2031736),(1249,13355924648408021327914),(1250,132507124498607),(1251,968375087236792473),(1252,132506990764208),(1253,1062978719843999914),(1254,1135043461781430389),(1257,986403781008244890),(1258,14942159963120948363279),(1259,125356675096726),(1261,9298253493974353764530),(1263,8486430115490425069607),(1264,119857236893723),(1266,981897975645864011),(1268,16711983320),(1270,136355549028417),(1271,109412398870107956040917039),(1272,8855301942176283476108),(1273,106115489980561),(1274,1099011913835569335),(1277,14351864159359312551942),(1279,4612194984015730294826),(1281,132504104698031),(1284,14351864157160289263626),(1286,1071953480082866191),(1287,38689869402176441069002778),(1288,1085495067438227601),(1289,767614100285683728870908674075),(1291,9335174031210683621558),(1293,282281160218219465731658104847),(1294,12952510521),(1295,1085498367919120529),(1296,11585037196439035723823),(1297,113812742193227),(1299,932353984919879819),(1302,1099011914909302966),(1303,131950053400672),(1306,15369650290),(1309,129758144528607),(1310,74962255690154988343337015),(1311,125356876382362),(1312,15302353050),(1314,38689574254271261716111386),(1315,91276150149420264703877134),(1316,1121528813870317752),(1317,130857454854339),(1321,108203104088588605979025455),(1322,9150639005139001606187),(1323,1071983717994905774),(1325,1080966171660509242),(1326,8855491110951476633678),(1327,9150512902143969075257),(1328,1080949678986092572),(1331,927827291655487553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570490,get4 s2570490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83449188151459 0x19542248174874f 0x1a06268869d01b6 0x5941df808f074e) (w 0x13221d3c3930a16 0x1a8649184c70e9a 0xc4c3b1c06d0ac9 0x1a042ca476591ee)) (q (w 0x9e417187651476 0xefc1d386f30e82 0x142c4f48165041a 0x14ac51743938726) (w 0xc1c0b28393074f 0xe4e1848790860f 0x5960b283070dbd 0xbba183c67b0f81))) (q (q (w 0x204c1df86b70c0e 0x1b22177c06d011e 0xefc17786b70daa 0x4843c742ef811e) (w 0x1e2a303c71d0a17 0x204c33e44f389e6 0x204c395467b8a1a 0x1b340ee84308cfb)) (q (w 0x6ec1f889c705d6 0x23bc0f788350b9e 0x36c16c86130c2a 0x1a4438487110e2e) (w 0x204c33e822b045e 0x11ac202816900da 0x776303848d08ce 0x1c6a303c7270e21)))) (q (q (q (w 0x181c18486130c9a 0xea4036881303ba 0xb741718377077e 0x6b20eec34b0732) (w 0x19ec0ee870f11da 0xb8c13a86f3077e 0xbbc0b2834b07be 0x13c1c786b2835b)) (q (w 0x5940d681dd871e 0xad41df87fc835b 0xbbe03687510f12 0xe3c303c01d0571) (w 0xbbc294883d0f16 0xbbe1a583df0ee2 0x167c2658a09053d 0xaec189830f1046))) (q (q (w 0xfc434484d109ae 0x1d6c41a822f06a2 0x36c0bc86130dce 0x1a6c3af87590da6) (w 0xf7c16b87530e42 0xbbc295834b0a22 0xefc0b28377035a 0x14ac0bc429f80da)) (q (w 0x5e60b281ad05de 0xc2441a86e10f5d 0xaee036852b0c26 0x6b4177829f02f2) (w 0x114a0bcc3bf02ca 0x1dec08f8631036e 0x1bcc0bc874f0612 0xbbc1a583df05c6))))) (q (q (q (q (w 0xaea0bcc1ad02ca 0xf7c1df87670c0e 0xa7e1c782ef0696 0xa7c15dc11b0cad) (w 0x5941778179071e 0x1640944179835a 0x150c2ad8a09021a 0xfcc202896d0aba)) (q (w 0x8b411782b70626 0x1cac06d83f10d12 0x185441a854f0b9e 0x1e3c36c86130ff2) (w 0x1cb435287510f0e 0x2ec12187710f06 0x2ee03682fb0a22 0x68c0db84a50eb5))) (q (q (w 0xb640f781f70492 0x47c113822f0c5e 0x36c34d87210dce 0x1d7c3ab86d300da) (w 0xb64433810c8253 0x8b411782b705da 0x1b8c06d84eb07e2 0x1e6435a873f0f4e)) (q (w 0x161409483090f72 0x1fe42a78613106a 0x2ec476887b00da 0xddc1cc82fb0a22) (w 0x186205dc06d01ea 0x15403080770362 0x1fe42a78117021a 0x1b406d86d90136)))) (q (q (q (w 0xc2408d865e8137 0xe3c3b38915022f 0xb8c04780bb0d4e 0xf8c37983df04ea) (w 0x5e41df81650696 0x20541f940bb835a 0x5941a580bb06ba 0x104427a84c68253)) (q (w 0x5e642688250956 0x11242688815098d 0x45c3c4878b01b6 0xb8c0bc876908fa) (w 0x148c1ae834b07be 0x2ec094838f077e 0x148c0bc83a702ca 0x2ec1ef82e306ba))) (q (q (w 0x5e609481650696 0x13c03686c50e21 0x12ac27a84cb0376 0x6b6291846b02d2) (w 0x6b414fc1170d65 0x5e4094838f0752 0x1bcc1ae884d12ae 0xd2c05d83df05c6)) (q (w 0x11440f541ad82ca 0x14a404d41eb8406 0x1dc43a886590f16 0xb5e08b87668137) (w 0x6b430381eb0136 0xe3c0bc808f08ce 0x255c17182e50252 0xd8c42686f307be)))))) (q (q (q (q (q (w 0xd2c05d852306ba 0x1c0c1f9409b82ca 0xc2447687ba8177 0x1a543da4129811e) (w 0x4a403687610f02 0x1e8c3b083bf05f6 0xb8c04d87910de6 0x4a60b2834b07be)) (q (w 0x1e44094838f0aed 0x1c6a04dc1650136 0xf92094c83b13da 0x49c32b4165851e) (w 0x19d20bcc70f0ee2 0xc2433a41ad8b8e 0x20d41f780d50cfe 0x19ba0f5c06d0c26))) (q (q (w 0xb663a8874f0982 0x20d43c485bb0ce9 0xea403686130bca 0x8a452242ed9082) (w 0xbb438786730ef2 0x18fc249861913c2 0x104449d83e104da 0x26c1df82410d6e)) (q (w 0xbbe0368841041a 0x44e2f281130e21 0xefc17782ed0d55 0x1e244f283f085db) (w 0x2cc04484ce85df 0xdbc058830f86de 0x104434483518626 0xefc177804f0d6e)))) (q (q (q (w 0x1b44208623041a 0x162c2cc43638a1a 0xf6c1ee8841077e 0xd4402743a780da) (w 0x184c41a82ef0d12 0xe9c208806d041a 0xbb4420809b077e 0x6a176c3630d56)) (q (w 0x188c17743518ada 0x6d424242ef80da 0x21341b3843486c7 0xd9e29184210846) (w 0xdc405588150165 0x184c41a86890626 0x834146836306a2 0x2104177804f0036))) (q (q (w 0x287a1a8c06d0bba 0x2ac06443638a46 0x243c26740938126 0x20d434483130193) (w 0x16a41a884110c26 0x26c1df82ef09b2 0x1b417681131082 0x24ec1f042ed8a1a)) (q (w 0xd464a3840f05c6 0x251c287858b11b9 0xe9e036809b077e 0xf821f2c26d0f95) (w 0xf9447b8733068a 0x90623f8241128e 0x10d6036891d0ce9 0xf941df88f70626))))) (q (q (q (q (w 0x1126176809b06a2 0xc3a228c75d1299 0xdb4058827b121a 0x464189865906de) (w 0x11443c587cd0d12 0x1fe430a85bf0b9e 0x1c442d488ff0f0e 0x8341df84490f0a)) (q (w 0x1dc403682ed0136 0x298416c44499082 0x1b43fc85bf130e 0x1146092867285b3) (w 0x23dc18982d90e1e 0xefc120835107ca 0x83404d82ed1082 0x205416842418892))) (q (q (w 0xf7423f848d094b 0x112412086db0983 0xd8a120c09b05da 0x504018436388fe) (w 0x10b444b828f00ca 0x11ac202817f026e 0x23f2018c03505a2 0xc428784c705d6)) (q (w 0xabc1b1878b0f9a 0x173c34483f10626 0x6c01a80930b7e 0x1e1c32c87f90c2a) (w 0x1e3c38883a70232 0xea442083bf0ee2 0xbb437482790bba 0x44c1ee83db0a46)))) (q (q (q (w 0xc6036809b0482 0x13c00d83630da9 0x9041d485dd0062 0x872018c09b05da) (w 0x10cc1b84065902a 0x1dc40a687508127 0x5343d7417f8f12 0x229210ec77b0eb6)) (q (w 0xc604d803113d2 0x14c43af814d0289 0x5160bf85310efe 0x128428281cf0a22) (w 0x104426383330992 0x8344b586190d6e 0x1b41df809b0062 0x1e240f587508483))) (q (q (w 0x2ac0e7428f90a2 0x1322055c36f0996 0x2ac19981cf102a 0x8341df817f01ca) (w 0x10620bfc06d0a22 0x238429288f70e9a 0x2144288817f0c32 0x1b40188241041a)) (q (w 0xbae0b985de82ff 0xbb63af852f0eb5 0xd8e3d9852f0f5d 0xe9e3bf852f0ef5) (w 0x104420c874d098d 0x2da1f8c8e10a4a 0x23c426580ab0112 0x1843fd40ab86de))))))) (q (q (q (q (q (q (w 0x1b43b1874f13c2 0xd8c0a6877e8867 0x264219852f05da 0x1324208828d06e6) (w 0x2ac1898333039e 0x8341f88619043a 0x5362cc84108157 0x876137826d098e)) (q (w 0x106420282eb0c31 0x89c243426f8992 0x154413781bb042a 0xe9c06d86890b82) (w 0xbb41b1821d0626 0x5fc05585110a4a 0xc404d83bf0482 0x19b43bb40ab80da))) (q (q (w 0x16fc344874f0ef2 0x121a0bfc06d0ff2 0xc412080ab047e 0x14c43af40ab8136) (w 0x714353421d8ea2 0xc4408a86a68483 0x114c0db831884df 0xc404d80ab0a1e)) (q (w 0x7ac08542eb87ca 0x74e428828f03a6 0x74c0e3c1c70ee1 0xc3a0e9c2eb077e) (w 0x14c43c4414d829a 0x83430c817314aa 0x1dfc298877083d7 0x15a441a8689051f)))) (q (q (q (w 0x1840a581eb0332 0x5fc425821d1086 0x5fe4b589310c32 0x66603685650e9d) (w 0x11f403688510ac9 0x5fc0ccc8510332 0xefc0a68313097e 0x16a41ee84e1041a)) (q (w 0x2ac213809b03a6 0x1a2406d8554829b 0xc4c147817f80da 0xf3c04c80610192) (w 0x874455896b0c32 0x534288852510a2 0xc41df80ab084e 0xac11840ab80da))) (q (q (w 0x103c146894306e6 0xb6421a414d892a 0x23dc18986ab10a2 0xefc48a83e506a2) (w 0x9e20e9c09b0156 0x12343748919129a 0x109c28c428f88fe 0x1d6c47d875685b3)) (q (w 0x36c08680610ebe 0x1fe430a854f0b9e 0x9ec20286ab00da 0xdbc1b6830f0132) (w 0xa3c428820d0c32 0x8fc16c8279029a 0x154c0e983dd07b6 0xbae055809b0062))))) (q (q (q (q (w 0xa3c17583130331 0x74c1ee83db047e 0x26c01880ab077e 0x144448a88508333) (w 0x1b401880ab0332 0x396072810e8157 0x9bc087c23f1405 0x55a0ccc09b0062)) (q (w 0xa341b884390056 0xdc20abc523089a 0x133c2878089126e 0x55c20884c70166) (w 0x55e291884d0b52 0x26c1df81990b16 0x1b4106826f0156 0x1704253866a8333))) (q (q (w 0x1a240bf85a91262 0x1841898427097e 0x6c0ab81eb028a 0x210c10e810f0c32) (w 0x26c28283bf0332 0x83413780ab0062 0xac43b8410f8942 0xc4137823f021e)) (q (w 0x27cc15c410f8136 0x213440a80c882af 0x1fe42df86890626 0x822064c06d10a2) (w 0x324355417f8036 0x1292087c3bf021e 0x143c516419988fe 0xf74106881505a2)))) (q (q (q (w 0x9bc087809b0a46 0x14c4143410f8156 0x275a0e9c77f0ee2 0x27120f5c0b10402) (w 0x744177421d8366 0x148c10e8619077e 0x74603680ab0062 0x143c25781b70571)) (q (w 0x14141df81d1028a 0x87430c84a111ae 0x9bc11f8523021e 0x51604d80ab0062) (w 0x74a0ccc3dd0331 0x87430c8199028a 0x2ac29180310136 0x2ae036826f021e))) (q (q (w 0x1aac05583bf0191 0x205435040ab8156 0x83401880ab09ba 0x299c38640318136) (w 0xf941a887328157 0x1c3c22887708193 0x131c0b982a8821f 0x25ac18984d10c32)) (q (w 0x184c316860f0bb6 0x1b43c489e50ea2 0x1c441c4865903fa 0xddc1df87850f1e) (w 0x44c42083dd0062 0x158438641458136 0x2134381879683a3 0xe2402741d38eaa)))))) (q (q (q (q (q (w 0x21041ee83bf03a6 0x44c018809b028a 0x123437488c4828b 0x1dd41c48178851b) (w 0x44c1ee828d028a 0x1d420a2c0310136 0x184c41a8789035a 0x19fa0bcc06d077e)) (q (w 0x2ac184871b024a 0x51409481790157 0x1f9c47285c482f3 0x1e1c06a82290626) (w 0x1c4433a878b086a 0x2ac03681290f1e 0xddc1df817906a2 0x43c018809b028a))) (q (q (w 0x3561df82ee8157 0xa9c087c5ed0f0d 0xe2432c81fd01aa 0x1e3c388878b0b52) (w 0x4a401883770f0a 0x26c05583dd028a 0xc240e840d580da 0x20141c44129805a)) (q (w 0x51401880d50252 0x1aac04d80ab07ba 0x43c3c540ab828a 0x7f4177880b054e) (w 0xddc3c787110cb2 0xe24027806d1082 0x213408985a907ba 0x26c01880ab06ba)))) (q (q (q (w 0x131a055c50d077e 0x1fc18989350a26 0xefc30988350d12 0x1a9c05586b70822) (w 0x1a9c0e2806d0136 0x6c0d9850680ff 0xe64055807f0a46 0x48c018834b07ca)) (q (w 0x24d415c407f8d4e 0x46c33040d5847e 0x26c06a807e821f 0x209c1ee83890156) (w 0x1fc04d80ab047e 0x209c1c482d70062 0xc403f83dd047e 0x1fe353809b0156))) (q (q (w 0xf8413a80c90245 0x1a9c018834b0136 0xe2416b40d580fe 0xf7411f828d05b2) (w 0x26c353807f01aa 0x71c03fc0ab0062 0x195c08d87708157 0x1dd405583dd0712)) (q (w 0x1fe03f809b0062 0x209c11f81270e29 0x2ae2d487850cb6 0xc403f838f01c9) (w 0x1fc1c7838b0156 0xf7a018c09b0062 0x187203fc26904d6 0x1cbc009800f0012))))) (q (q (q (q (w 0x235c0ab86188137 0x1cbc04d8531050e 0x1fc28984dd0e8e 0x98c1308671098e) (w 0xc6036820d0062 0x20dc3e085330e3d 0x2ae27388e28137 0x18b42ed84d10e79)) (q (w 0x35615a861307ea 0xbe460802f02b1 0x352091c0cf11a9 0x1a0c18340d580da) (w 0x1c5c1d786cc8253 0x9d441241458da2 0x1bcc1a5839907be 0x6b60bd897e82f3))) (q (q (w 0x1d420e2c9e91049 0x48437b41d183a2 0x83601881fd8dd6 0x1a9a114c90f0441) (w 0x6d43e4828d89b2 0x1a5a154c48f0bba 0x2d446042b1900e 0x37409b415582aa)) (q (w 0xb463fa895d0096 0x5e60e2838f02f1 0xdb4265834b09cd 0x165c13d801b0376) (w 0x46408282f10cb2 0x169418983ef00c2 0x184c30b862d106a 0x1c4436c8557056a)))) (q (q (q (w 0x204c1df87510f12 0x25ca08cc06d0c32 0x135c06084fd044e 0xc8c1b68375067a) (w 0x33c040830304f6 0xc4c1f7830505e2 0x18b441a88210b4a 0x1b4415a86130c2e)) (q (w 0x1c7c389871d0e32 0x1774027801b0242 0xefc1a986190232 0xaa41d48813096a) (w 0x28fa060c06d07c6 0x5543a582d101f2 0xf8c0fe80c10396 0x3060bc850d0062))) (q (q (w 0x1a8a08cc62d0f11 0x18b437f41558c5a 0x5541d441c58de2 0xefc04d83f30626) (w 0x7f606084110d5e 0x44006806f0341 0x9d432881b5000e 0x1044357849307be)) (q (w 0x6ec2f9406f8182 0x23dc267854b0526 0x1b6408c83130c2a 0x1b420887110f0e) (w 0x1e1c34986d88233 0xc4c0aa41a180da 0x464027838f11ee 0x13c35341198752)))))))) (q (q (q (q (q (q (q (w 0xefc08c801b02ab 0x7f440986f300de 0xd0c27c41198182 0x3e400686968553) (w 0x148c01780b505a2 0xaa44b084f70912 0x4640e588d111c6 0x1bc10683df04ea)) (q (w 0x104435783e303fa 0xa82037c50d0182 0x1abc1a584110e72 0x124c256865107be) (w 0x11dc22c40c18366 0xcf43578323080a 0x2040db865107be 0x176c1f78305103e))) (q (q (w 0x1bdc46c8613106a 0x12d41df8353091e 0x1bfc15a806f0df2 0xc438385270de2) (w 0x1abc05d408180da 0x1c1429380810822 0xefc37886ff0e0e 0xd9c15040818062)) (q (w 0xe8208cc6b70177 0x185c41a87d70fe6 0x6dc30c834d0c26 0xf7c17184530346) (w 0xfcc18986f305f6 0x8e408c84110d5e 0x1bc06083bf0102 0x207a040c06d07c6)))) (q (q (q (w 0x30637b83df003a 0xf7c00e89050571 0x5e420886af0182 0x1bc1f180810062) (w 0x124c32883de803b 0x16c23040818366 0xb8c22981a3036e 0x162436b86f307be)) (q (w 0x1ddc35780810d86 0x1dfc29381190822 0xc400e86f50f02 0x1dc202dc06d00de) (w 0x5e420886af0966 0x1bc00e874f00b6 0x16e3728700803b 0x27c42ee406f8de2))) (q (q (w 0x1e2406a878a8103 0x35438d40c18f22 0x48404d871f0e32 0x26c1df83a90182) (w 0x297422d409b803a 0x10ea060c7610eb2 0x46624e829702a6 0x201c06e8137043d)) (q (w 0x5e60bd81ad01bb 0x4640bc80f91481 0x205435783df04ea 0xf8c00e803100de) (w 0x1d603a85dc8233 0x5ee4a48029003e 0x8a406ec0e101b9 0xb940bd806f04ea))))) (q (q (q (q (w 0x1c00682b082f7 0x1bc13a817b01f2 0x6b606e82b082f7 0xfac21d802100e9) (w 0x3e40d64021852e 0x148c00680210562 0x1bc172827502f6 0x72c15488d08043)) (q (w 0xf7c0ee802080eb 0x26c08c88150d5e 0x1aac00e83e30062 0x3543804021803a) (w 0x4a437886ff0e0e 0xac40e9800c8233 0x10e20bdc23901ba 0x5e414b815308aa))) (q (q (w 0x54e24e806f0472 0x46409483bf02f5 0xc400e86f302a6 0x5ee1f18021077e) (w 0xdd41a580af0731 0x4a409141d391e2 0xa5c0e98313077e 0x88a091c06d0de6)) (q (w 0xc11c8123030a 0x54c1df80310232 0x7401083e30de6 0x1aac05d817b0062) (w 0xd9c00340bb803a 0x46611c88e102f2 0x88c4cf8041012d 0x241411c80dd035a)))) (q (q (q (w 0x25e3aa80068083 0xae2091c785000d 0x25c091824f0506 0x10648282390082) (w 0x8405d806f0232 0x8600e83e30062 0x25e09483bf0389 0x20d41d080cf0451)) (q (w 0x1b411c81290c26 0x25c1ef82750136 0x741f18031077e 0x104435783f30626) (w 0x25e00e86ab0042 0xad4316892d05e1 0x18a438f409b80da 0x130c2ca40bb8a5a))) (q (q (w 0xb43c5411991ee 0x48e1c987ba805b 0x1d0c06a85d30f15 0x741d480bb0246) (w 0x1c0bc40bb877e 0x2ec020823901ab 0xc403783df04ea 0x1044357801d07c6)) (q (w 0x1aaa010c0970042 0xa6a00ec021003a 0x1bdc1a2834f0696 0x19441ef86f3011e) (w 0x1c14293820d0366 0x7424c80310e0e 0x8601886f100b6 0x6c020c11b0c95)))))) (q (q (q (q (q (w 0x1bdc1a2834b11ee 0xb8c4768a5a80b7 0x23c37b805b07be 0x1bec37880210de6) (w 0x20ba010c01d0062 0x186a02dc2e305ba 0xd141a784cb039a 0x126402d83df0dd2)) (q (w 0x44204bc021003a 0xd2c47b40bb83ea 0x1ccc1ef4111868a 0x7404786f30222) (w 0x165c25381e08253 0x54e03686150a96 0x54c36c81270c91 0x14f444d4127931e))) (q (q (w 0x152c09387170d9a 0x6ec093c06d0c2a 0xf7c1a2834f0996 0x1864094801b0e66) (w 0x23c17d86f3012e 0x5fc48a4129803a 0x841f181290472 0x211a094c01d012e)) (q (w 0xfca0a9c22508ca 0xe8410f831308ca 0xefc0a980cf01f2 0x21d4236415380da) (w 0x1e1a0bdc8f7098a 0x297a0bfc5f30c22 0x5ec0bf8293147a 0x1b40dd86150a96)))) (q (q (q (w 0x184c41a852502a6 0x1b408882fb0bf6 0x5a44af842c82a7 0x1b340a2843f0296) (w 0x54c38d87170e3a 0x186417d86150b9e 0xf7c17182dd00da 0x1bcc01083e30222)) (q (w 0x25c094801d011e 0x20c15b81c882a7 0xe841d1801704b2 0x8cc11080cf01ba) (w 0x6ec09884b5044e 0x6a4016401780da 0xc5c4c78017048a 0x49c41a85930246))) (q (q (w 0xbec30987dd03a2 0x18640a9801b00da 0x841f18031077e 0x4a400e808f012e) (w 0xc4c27384ca802f 0xefc11080cf0742 0xb603681110472 0x20d40168007100d)) (q (w 0x8e44aa82fb0c26 0x7404786f300da 0xb61f18021002e 0xb400d82390411) (w 0x25c01083e3002e 0x9d413b83de802f 0x44440a80aa805b 0x20e00e808f0de6))))) (q (q (q (q (w 0x2ae1a2834f13e9 0x20646080270101 0x20c399836902b2 0xf7c172802d0de6) (w 0x23c05584e713ea 0x276c4154083803a 0x27d419980830472 0x5c0e580ab09ce)) (q (w 0xf8c0108097005a 0x11ac0d18192802f 0xb74171848d0ca2 0x154c30c814b14b6) (w 0x15bc37e86f70de2 0xf7c01886cb0a42 0x1bcc00e808f0222 0xd7a010c06d1026))) (q (q (w 0x1b43ad89df0352 0xb434c8122805b 0x12fc2368169028a 0x165408c831309a2) (w 0xb6036881311ee 0xb41c7829f03a1 0x1652016c619077e 0xb2041c8f7097e)) (q (w 0xb741718017122a 0x4441ef802100b6 0x8600e86f3011e 0x11ac30c81a30b21) (w 0xb8c246896b0ca2 0x14ac52d806d05ba 0x1c1c37e86cb0dee 0x4441ef80310de2)))) (q (q (q (w 0xb600e86f3011e 0x68204bc1170f15 0x1da404b83091236 0x28bc3c840978472) (w 0x245430c809704fe 0x842a9802d120a 0x74047801707c6 0xf7c40a86ae8043)) (q (w 0x25e40a8466805b 0x148c01682e305ba 0x8600e8021005b 0x25a06ec0310f85) (w 0x44616e82e3091a 0x25d405a818108d9 0x230a017c02f0106 0x1d423287f501f2))) (q (q (w 0x1bcc1f18525005e 0x44402d82dd05c6 0x23c01080ab07be 0x25a00bc01d002e) (w 0xb8c16e80170a46 0x7406e80ab07be 0xb448a40178042 0x743b883090ef6)) (q (w 0x19a200bc0170e9e 0x7637586f7024a 0x1bfc37a81630cd1 0x1bdc38285310de2) (w 0x296a010c06d0062 0x8fc1858627126a 0xc437886f70042 0x296a010c017041a))))))) (q (q (q (q (q (q (w 0x1bc400b802d8272 0x1bdc10680210062 0x32452d40218062 0x5c37b86f10df6) (w 0xd2c002402f8062 0xbc1f083450bc2 0x8400b83e506a2 0xbe153814c800b)) (q (w 0x84378828f14b5 0xc41ed83dd0dee 0x5c1068005047e 0x148c0cc8a5a80b7) (w 0x1bc400b800500b6 0x1601080310dee 0xe1c27d844f14b5 0x1bec00e83dd0b52))) (q (q (w 0x1bda00ec4dd0dee 0x1bc4002801d005a 0x1852002c0170062 0x169404d401d80da) (w 0x2644a740218c2e 0x148415184cf0afa 0x1b41df862d0626 0x16e21f80ba805b)) (q (w 0xb63b8802d0f11 0xc4c2cc838d0d65 0xefc3b887890c5a 0x1b6203ac3a90242) (w 0xf7403a40838242 0x209c2d4884107b6 0x5c0898005047a 0x1044090802c80eb)))) (q (q (q (w 0x209c42083dd00ea 0x142c04181f50752 0x5c0898005047a 0x18402d856a805b) (w 0x1e1c3c5814b0352 0x154c30c802f0242 0x142c041802d051e 0xf7441385a90752)) (q (w 0x2104002823d07b6 0x82016c0170226 0x1304231402180da 0x186436880210e32) (w 0x13c1c6816502f2 0x1c3c38687110b52 0xf741df802d0e2a 0x44c4208005047a))) (q (q (w 0x209c06a4021802e 0x4844db402d847a 0x14010802d0036 0x13a017c0170226) (w 0xbc388802d0036 0x5c00281130042 0x8430180168043 0x1b446a4021800a)) (q (w 0x24c07680b6805b 0xf9417e8595068a 0x81c43a89451342 0x209c17183870ac6) (w 0x44c09c823b05b6 0x5c01084dd000a 0x13ec2278486805f 0x137411e8827070e))))) (q (q (q (q (w 0x209c2d483dd00ca 0x14010802f047a 0x12c3fa4005802e 0x53c0c2402192ba) (w 0x8f416887f50042 0x5c06e81cb0226 0x2d40404021800a 0x154c4ae82d101ee)) (q (w 0x83448a8113047a 0xbe00b80050042 0x5c1a9881d037d 0xb4405a89528097) (w 0x12c1ee823d0dd2 0x84106802f0a46 0x102010c005002e 0x8437d86f703d6))) (q (q (w 0x82002c031000a 0x1600280170c06 0x165c30780990045 0x221c299801780da) (w 0x2344345825d0e16 0x6ec004800f0026 0x98426384d1099e 0x239a010c74704c6)) (q (w 0x14c400b802383de 0x1d1c010872f07c2 0x1a2c0dd84d109ba 0x1fc46884cf098e) (w 0x3c00982690dde 0x24130825d04d6 0x16018800504c6 0x2610a85830b19)))) (q (q (q (w 0xe8a007c06d0219 0x1b41d0401780da 0xbe036839e8043 0xd6a018c06d06b1) (w 0x1b41ab404b80da 0x19603683a480b7 0x234a03ac06d05e1 0x1b42cb407f80da)) (q (w 0x20e03685208103 0x185a047c06d0c25 0x1b4477409380da 0x26e03684b6812f) (w 0x1a1a055c06d0fcd 0x1b43ca40b580da 0x32603689fe8177 0x173206ac06d0915))) (q (q (w 0x1b41af40dd80da 0x3de036846081db 0x283a07cc06d1305 0x1b4143410d80da) (w 0x45e03685ec8223 0x147a08cc06d07e9 0x1b4288412380da 0x3ae075889c80db)) (q (w 0xf22092c05101f9 0x33c007412787f6 0x3c2ac80828253 0x53633c8604828b) (w 0x1a9a0a7c173012d 0x79a0a9c8450a72 0x292c48141598386 0x187435341638896)))))) (q (q (q (q (q (w 0x44006800702cb 0x5e634e849112c6 0x12a0bdc23d043d 0x534284417f8b6a) (w 0x6060a988ce829b 0x117a0c9c285011d 0x3a0ccc12f0266 0xb244e941a180c2)) (q (w 0x6b630f82788353 0x24a0e2c2390445 0x14a40a641c99122 0x56c0cd414d88e6) (w 0xad4032415b833a 0x2d626980b48397 0x1c020e4c1c908bd 0x20a0e6c77b01b6))) (q (q (w 0x70c04b41d191ea 0x12c19f8324812f 0x2b42eb40318062 0x74e03080748097) (w 0x7763c3811b0cb9 0xcea0f5c4910955 0x38409241fd868e 0x231a092c1130bba)) (q (w 0x11a2102c853040a 0x6cc256420982fa 0x8040ab420d8a46 0x7a2110c82703d2) (w 0x88e29187c9048e 0x1d54111820d1001 0x8fc111881d07f2 0x2674332420d8442)))) (q (q (q (w 0x9d413b89cd0dd2 0x88c09a83e9084e 0x191c46b8201044e 0x20541cd85230236) (w 0x54435f80bb0a9a 0x18641cb881502ea 0x4d630c820d137e 0x546101820503d1)) (q (w 0x4d404283f90641 0x6341cb817502a2 0x3ec09a41518d4e 0x6340a883f7010a) (w 0x6c08741358d4e 0x186435381110a62 0xc02087c0fb026a 0x902088c25d04be))) (q (q (w 0x1b417d81358272 0x63624f899882a3 0x23da0fdc3d503f5 0xfec33342018cc6) (w 0x81624988488407 0x46209cc13902f1 0x14bc08b41198a52 0x2d629380b4822f)) (q (w 0x542073c22f01cd 0x43c0364151821e 0x145a036c15110a2 0x109c212879d000a) (w 0xecc4d8800c800b 0x3ec036410f8a46 0x3ee0d9825080db 0x5461fd83f7021d))))) (q (q (q (q (w 0x3cc077803f0205 0x3be06d81ca807f 0x3ca081c84d121d 0x40c26740f3808a) (w 0x1a7415a88d90626 0x1a9c32a86bf010a 0x40e1fb815107f6 0xc4c047883501dd)) (q (w 0x1f0c4df80b30a62 0x4404286a70d3a 0xfec25a80050caa 0x40c51684dd07ee) (w 0x1b410581e881df 0x54402581ec82a3 0xd4c21b890f001a 0xfdc25a8103000a))) (q (q (w 0x141ce80ef07f6 0xfec1fb84b50206 0x12e1fd83f7021e 0x1b4027806d0d65) (w 0x21d40bd81be809f 0x40c002804b121e 0xfdc1fd84b506a6 0xf143b04005902a)) (q (w 0x3be030875a8097 0x3fa081c9350709 0x12c3a7403f807e 0xe0c23d84fc8097) (w 0xe444ad40ff8702 0x54601282f8821f 0x124414487e91119 0x5ee248873482f3)))) (q (q (q (w 0x34a0dfc4971339 0x5cc07c40d393c2 0xbfc02482028397 0x1f3a024c7d10bfe) (w 0x58421640a38146 0x103c046416782ce 0x7b61ed851a83d3 0x1fc2101c0050a49)) (q (w 0xa9c13c420b82e6 0x2244499420d932e 0x88e03688448443 0x1ae2032c0db00c9) (w 0x1fc450d4225893e 0x102a119c1731006 0x4f42af89d5075e 0x8cc0d281a70a86))) (q (q (w 0xc92119c17313de 0x127c322423b8682 0x9062548204847b 0x1220a6c4d30299) (w 0x208a122c49b0522 0x37212ec3c10786 0x70411940dd82e6 0x15bc44881c3037a)) (q (w 0x8ce041809301ba 0x150a074c0e90af5 0x7c4353425f83aa 0x1a9a09ac153026a) (w 0x211c2bd41538236 0x1a744e1808483e3 0x9a6267857a84c7 0x1a9a135c4e50425))))))))) (q (q (q (q (q (q (q (q (w 0x4d609a81750a6a 0x15e213fc4c90af5 0xa0e0978131025a 0x25c0e1819103a1) (w 0xcbc2bd4191826a 0xa16207857a83a3 0x13b2143c4b50829 0x4d4277428f826a)) (q (w 0xa5e194857a8527 0x15ea14dc32b0af5 0x137c2bd429f866a 0xa8e25a84128543) (w 0x202153c8c90af5 0x4d43044081826a 0xac625a892e8553 0x19e215ac7d50af5))) (q (q (w 0x4d422342b7826a 0x20e09a808285a3 0x23a00ec1350039 0x4d4467408f826a) (w 0x24e09a809285af 0xce216cc13509b5 0x19942bd42db896a 0xb8e25a896485bb)) (q (w 0x15ea0c4c1890af5 0x12d44a5407b80f6 0xbae49c857a85cb 0x273204dc1350135) (w 0x12d42fb42ed896a 0xbc609a837e85df 0x15ea059c0b30af5 0x4d406a42fb8e46)))) (q (q (q (w 0xbf650b857a81ab 0x3da076c13501d9 0x4d407c40f7826a 0x43609a810c81f3) (w 0x120a0fdc4b503f5 0x2342bd4301896a 0xc0e09a83ae811b 0x25a016c1350059)) (q (w 0x4d40e44097826a 0x51609a81448393 0x15ea0c9c1350325 0x12d40fe43059052) (w 0x39e09a80e683fb 0x53a183c8a50af5 0x142bd414f826a 0x80e101857a800b))) (q (q (w 0x72a0f6c1ed0af5 0x7a42bd41cb826a 0x836106857a83d3 0x8ca06ec13501b9) (w 0x101c2a44135826a 0xdec3bf42338126 0x10fc4c2430b8ee2 0x1bf452986ca861f)) (q (w 0x70c0a743118dfe 0xc8e2d8801c862f 0x1744049432587da 0x64e18d81928653) (w 0x10b202bc05701ed 0x2a43c2432b8652 0x205c08a85e28153 0x205c08f8014865f))))) (q (q (q (q (w 0x2a411f8826802b 0xcd61bd81168667 0x191a19cc1910289 0x69c0cb415382a6) (w 0x42450485430286 0x8dc0c581948213 0x12e20cbc20f03aa 0x5ac107c40907ce)) (q (w 0x163c0cb821301aa 0x52c0a485450b92 0x79c06c810701ae 0x15bc0e183390102) (w 0x17c404185510afa 0xeb425c4197803a 0x17240ea81d906ca 0x5ac0b885450212))) (q (q (w 0x4140a7810d012e 0x17c40cb80a5013e 0x20c00e856f0afa 0x22417d409f8386) (w 0x2260c480e9011a 0xb5a046c5f10039 0x208404740a582fe 0x11cc11940e99146)) (q (w 0x6262d2809282ff 0x4320cbc8310c31 0x6ec18241d981b6 0xc140488a348467) (w 0xbee199828c8123 0x12f409e807d0a89 0x101c26a822f02ee 0x105c08c80e902fe)))) (q (q (q (w 0x1b740e187310d52 0x742f8828d00da 0x1d541d582dc80fb 0x100c184807f022e) (w 0x93448281ef0f42 0x2a408d82390cb6 0xa3413b84270842 0x2a617d86bf0736)) (q (w 0x1e5c08b8a1d01d1 0xfe44bd88eb1376 0x1e8420183090eaa 0x1dd414682fb0d7e) (w 0x46c32d40a98152 0xa34103885281d3 0x45c20080a8822f 0x1f2054c79b01d2))) (q (q (w 0x78c1b2809d028e 0x231c0f7865b0756 0x1d541778853022e 0x1b741e2845d0232) (w 0x15f404886fb0d7e 0x2a43cd82fb0106 0x65a03ec28d00da 0x2441d5840713de)) (q (w 0x1bec35f80bb1122 0x1b4054879b05f6 0x1f43ba83f9051a 0x27608b88c680fb) (w 0xa3c1e684450795 0xbb403f892b01ce 0x105c04e87a10b86 0x1afc36e87310d52)))))) (q (q (q (q (q (w 0xadc30285f905f6 0x2a4048879b0df6 0x17aa05dc28d00da 0x1f63cd80bb00fa) (w 0x20043aa821b11d5 0x1f43cb809d06a6 0xa4c0fb80fe813b 0x2ac05a85f90c0a)) (q (w 0x1aa41d582b7087e 0x1e843cd86dd0e62 0x2a4048809d05da 0x1dd41e2828d00da) (w 0x9d403e87970fc2 0x2ae17d86bf0842 0x1dd405581930d3d 0x70c13a84210fc2))) (q (q (w 0x1f43cb86fb0dba 0x24417d809d05da 0x17ac146806d0152 0x2464b1807d8f36) (w 0x80420383130135 0x134c03f83770b86 0x148c17d86bf04e2 0x123c4dd848d0f2e)) (q (w 0x276274807d0122 0x15f404e823303c1 0x123c4dd814b0106 0x1864146806d0dba) (w 0x27603e80910926 0x45c27887a103de 0x8d4146807d05d2 0x7bc34281e48153)))) (q (q (q (w 0x26ec041857d0296 0x24424986c7091e 0xa3403686dd00fa 0x7e404e40918152) (w 0x2a432d80910662 0xa3403686dd05d2 0x2440f587548123 0x1f6212842300fa)) (q (w 0x1e1202bc1ab00ad 0x264094407d80fa 0x18c0b2409180aa 0x1fac45c409d8bba) (w 0x2a603e83fb02f2 0x13a055c06305f1 0x2b440b404f8162 0x22c111812102aa))) (q (q (w 0x27417c40ad80da 0x2c6001806d0596 0x17740288a2701f9 0x1b40898003013a) (w 0x10c02680fc816b 0xcdc1a480b48177 0x13c05680b110b6 0xc4c052404f8116)) (q (w 0xdac04c869f04f6 0x294c31d404f809e 0xb92056c6250c72 0x1f400340b1830a) (w 0x13c04580b9000f 0xbca05cc1bf016b 0x167420384bd05ca 0x24430081370d16))))) (q (q (q (q (w 0x22c1898261004a 0x153c2f882f90123 0x242417a82d7003a 0x2e40e88287009e) (w 0x1902073c0b506d6 0xc3c21e809b0a02 0x15c31d80ad080e 0x2b60a5801d0b9e)) (q (w 0x3a631e811f0f15 0x15f40a588190159 0x47c3c340ad8106 0x2b44c940ff8c72) (w 0x186417b80e901fe 0x39c00180ab031a 0x13c18980991172 0xa1c1b5836107f6))) (q (q (w 0x2b605c80b503a2 0x1a3c20388df062d 0x17ba073c6010b3a 0x134432e84ff03f2) (w 0x79c25d81ef0296 0x10f418881c303c6 0x39c00f80af055a 0xbfc24f80b10c32)) (q (w 0x173c2f885db0122 0x23c4c9854f0afa 0x26416b8083003a 0xd841fd808b0626) (w 0x9e41da82af06d6 0xbd41308327057e 0xa1c05682cb1212 0x2d40e8804f0172)))) (q (q (q (w 0xd84024409180fa 0xfec130849b06d6 0xac0ae86b88093 0xac413980b9009e) (w 0x2d41fd836106d6 0xf417c402b8122 0x11ba01ec0fd0176 0x71c00780210322)) (q (w 0x864c9803d01a6 0x1654016843f0ae5 0x1bdc18887010bb2 0x264c0c886f50dfa) (w 0x114026800f0c6e 0x16fc2e78021019e 0x186416b801d0a9e 0xb8c1898099044a))) (q (q (w 0xd24139808b03fa 0xd841b582b1068a 0xac17a809107f6 0x13c05c8287016a) (w 0x740e188ae801f 0x18042ce868f080e 0x3c16a81510d16 0xac4139808b0626)) (q (w 0x2441fd836106d6 0xa1c05a802b05ea 0xbba007c04f0172 0x187404d88a1120a) (w 0x205c2ce832f080e 0xb540a880b70c02 0x9cc04581fd0626 0xd841b582b1068a))))))) (q (q (q (q (q (q (w 0xac17a809107f6 0x13c05c8287016a 0x38401e4021801e 0x18c511802e8057) (w 0xac18c81c70bce 0xb5c2df81251142 0xd241a2800f0042 0x22c18982b103fa)) (q (w 0x2441b5836107f6 0x4d4321400f816a 0x18ac31a86210c76 0x1ac4d340218c4e) (w 0x79401180208057 0x3fc074814b00ae 0x177418c802b0c32 0x6b2010c0830afa))) (q (q (w 0x18c05582c30086 0x26412280210047 0x2a405c836107f6 0x2d41b5800f052e) (w 0x22c00180b704c2 0x8603e804f1326 0xc6411c80e10451 0x8a015c07d0bba)) (q (w 0xac010402380fa 0x98400180b70046 0xa5c1b5804f0116 0xae2001c0b5001e) (w 0xc0458015015e 0x239c2734015816a 0x22f4061827f12b6 0x6e405b8087065e)))) (q (q (q (w 0xb8449e8077003e 0xbe424882d504da 0xfec027808b05fe 0x1044048836b06c2) (w 0x5405c80030092 0x2d4007829704c2 0x33c0e2868e801f 0xcbc181814502e6)) (q (w 0x11c04e86010b3a 0x18640078055004a 0x12405c808b0132 0x13c4c980b50006) (w 0xdac1fd8015047a 0x1f40064003816a 0x9cc16282da801b 0x5603e8278801f))) (q (q (w 0xf4a008c07d0021 0x1f41c8401f80fa 0x8e03e890e8043 0x1f22012c07d05d5) (w 0x1f443a402b80fa 0xf603e84cc805f 0xc1a021c07d021d 0x1f4106404580fa)) (q (w 0x12603e8088808f 0x48a026c3fb0d6d 0x1c840268725014e 0x16d412b825503a6) (w 0x1b02026c2d70b4e 0x49a026c04d0306 0x1d2001c91f0006 0x7242d38169141a))))) (q (q (q (q (w 0x96c12b825505ae 0x169c0398074809f 0x18ac12b825505ae 0x123c0278057836a) (w 0x6042d381d2809f 0x13c30c825704aa 0x292026c721009a 0xfec027c725014e)) (q (w 0x96412a804d0d6e 0x18e08d864e809b 0x1cb409081830e11 0x1ac00d806280d7) (w 0x245439d406b8e5a 0x96412d888880ef 0x21e0c481d280fb 0x19612c825700c9))) (q (q (w 0x21e12b8255010d 0x136035804d00ed 0x1f2035c0870e41 0x26243944077811a) (w 0x1963f786ed00ca 0x1a4315811f0e59 0x20d4442814100ca 0x48c2db85af0afa)) (q (w 0x18aa032c725014e 0x10ac02c843d1302 0x16cc2d285d100ea 0x95c12a80a70246) (w 0x13439b872504b6 0x80c24680650e42 0x19603b8059891a 0x6d4384811d0c55)))) (q (q (q (w 0x90425880778366 0x194376817d0412 0x164151848d03b6 0xca42184059809a) (w 0x1f636080658296 0x1cdc12d825500b2 0x9540324059809a 0x13439b806584b6)) (q (w 0x1340ed8848810f 0x140a044c17d091a 0x5f416082530042 0xa8c15084fe8117) (w 0x9042278209002a 0x193c010808b02fa 0x1c240fa81f30e8a 0x5f416080890366))) (q (q (w 0x76c12980870d82 0x21e02c81ef009a 0x1340ed80570409 0x21c390807d02fa) (w 0x13439b825b04aa 0x272c23882f080af 0x134415082a30386 0x113c00a802f09fe)) (q (w 0x13412d822b0a06 0x15c376805903de 0x56a010c2530042 0x15e0d984af06aa) (w 0x1d2402b80210e11 0x123402681db0272 0x3ec38440218e42 0x7bc010874503ea)))))) (q (q (q (q (q (w 0x15c384402180b2 0x76c010864f03e6 0x8602c848d009a 0x8424080771391) (w 0x10f440681228043 0x173c218842b03be 0x7cc3a2864f003a 0x1cdc12d825503ea)) (q (w 0x1d202bc1ef009a 0x173c2d284311356 0x95c12a801d0126 0x15c38481b304b6) (w 0x13439b80210646 0x95403e8059091a 0x86026873704b6 0x7404985cf0441))) (q (q (w 0x1cdc12d825704aa 0x124c010873b009a 0x954026873700fa 0x126c035402184b6) (w 0x13629280650e6e 0x13400d80630e59 0x95402789b50d82 0xc24396404d84b2)) (q (w 0x8439f804d0e42 0x1b409087088043 0x8639680210d9e 0x52002c00507f9) (w 0xaa434f404d864e 0x5a027c27b0522 0x134413f40179446 0x19fc08a878a80af)))) (q (q (q (w 0x18e113821280b3 0x1960cd85bd0491 0xee4007832d0029 0x512007c013003e) (w 0x842a0401381de 0x6010800080d7 0x151a03ac0210a89 0x8441140778042)) (q (w 0x21e010853a80fb 0x2642044c0210a7d 0x8401c408b8042 0x23601089d48073) (w 0x27ea048c02109c9 0x8409a40938042 0x26e010826a8133 0x37204ec02104b9))) (q (q (w 0x8408440a98042 0x86010809e8157 0x58a04fc1bb0101 0x11041e840ad891e) (w 0x84c01d8214815f 0x2c614280b28077 0x3aa059c0cf012d 0x5205ac0f107b2)) (q (w 0x148c01540b78902 0x2ee0d882168173 0x2e2061c1c30011 0x1a9c305801b0176) (w 0x8e40ec864a8037 0xaec0728103044e 0x1403689930572 0xfec329815507ee))))) (q (q (q (q (w 0x1600d86a70236 0x70c0868a1d0101 0x8b40b880aa8173 0x20c08680970ade) (w 0x264c12180210672 0x8bc086409780da 0x264c1218021012e 0xd04016409780da)) (q (w 0x6413381070fb2 0x100c2008309061a 0x10fc21780f7015e 0x173c15b85f90296) (w 0xc4c0164019803a 0x21c20f85428157 0x70c0b581710972 0x5c404840af825e))) (q (q (w 0x154410a80f902d6 0x23d404140bb8106 0xa1427140dd8a2a 0xa640a240e1892a) (w 0x31403c40e58672 0x1c2062c249007e 0x14c02880150512 0xa407983730202)) (q (w 0x31404a80c7017e 0x27cc1248011007e 0x4fc35f8005047e 0xf14353400582a6) (w 0x161df8005010a 0x7bc103807f137d 0x1a9c02483ff04a2 0x93c11f86bf102a)))) (q (q (q (w 0x160a9806d000a 0x4142be88f303c5 0x26fc2c680090c1a 0x1f0c02481c312a2) (w 0x89c11f86bf102a 0x14036899302a6 0x30c1344009849e 0x205410389bf0156)) (q (w 0xa63e180db04a2 0x181444a805709f9 0x1a242e085b90aa2 0xfe3e180db102a) (w 0x2140e780290d7d 0x93c113823f0022 0x1b44c980050012 0x87a002c21902a6))) (q (q (w 0x26ea004c02f0046 0x41c16f80f7092a 0x26404b85050c02 0x264c12180490042) (w 0x1f0c0d180f500da 0x4ac2cd8815005e 0x860038011001a 0x8c40a895903e1)) (q (w 0x26ec17b83208047 0x8c02289bf0032 0x8404280db012e 0x44353859b0256) (w 0x92c40a800d000e 0x3d41a980090f86 0x68c036899302a6 0x140d88619036e)))))))) (q (q (q (q (q (q (w 0xfc18982688013 0x21406d83c5012e 0x1a9c010859b0256 0x1f0c1258815000e) (w 0x3400881cf0d7e 0x241138239047e 0x140db81b10c32 0x1607a806d1326)) (q (w 0x9ba004c10b0f11 0xf2002c68d000a 0x140654019858e 0x861038a48800b) (w 0x562011c7d30ee1 0xdec2b34029814e 0x11621e828e807f 0x14634681b10055))) (q (q (w 0x172a00dc01b02a5 0x1de2029c40d00ee 0x6c35b40578132 0x25600d855280e3) (w 0x25e02789710289 0xe1bb80030a6d 0x2382055c01b0d75 0x126c04b40bf8036)) (q (w 0x7a405840978036 0x6c14282a70536 0x31600d828a8187 0x2d40fd804d05a5) (w 0x13614389310036 0xb4c34f8313007d 0xfe00d81fb009a 0x1c1a026c0cf012d)))) (q (q (q (w 0x1c1437f8701029a 0x5bc23c845a812f 0x31e43d8022816b 0x62073c3d70775) (w 0x1af200cc01b01c6 0x4bc09986b10192 0x1e4427988b28193 0x15fc0ff40e38dee)) (q (w 0x4b40b081d5010e 0x78c06b802901aa 0xa8448b40d58386 0x72403b888a81d3) (w 0x23c2ed81730332 0x66136801881d7 0x1952023c395008d 0x68c08380ef9006))) (q (q (w 0x78c0f782510172 0x15bc00e854b014e 0x264c002869f0106 0x22fc03f40f180da) (w 0xc04b8707044e 0x2204bc0f10e0a 0x934113823f1442 0x29c0e181e303de)) (q (w 0x20c2a8801d0a96 0x1b44c980050d3e 0xc4c02685fc8013 0xc37b856712ce) (w 0x16d405380970012 0x264c002869f05ae 0xc2a004c01b00da 0x9ec02780a50636))))) (q (q (q (q (w 0x241c014404d814e 0xc9204bc2870936 0x25c078c6f50006 0x742a580a7009a) (w 0x1b44c980050d3e 0x2ca004c6190012 0xc7c0eb81a9015e 0x12e40a481430626)) (q (w 0x152c2f88029097a 0x29c0e1801d0102 0xc02788cc809b 0x1a7c02680039326) (w 0xc0204bc993000a 0x101404b40b380ce 0x2430c806d10f2 0x2e406d80848013))) (q (q (w 0x264c002869f014e 0x29c078808580da 0x1434f806d1326 0x2f406a40098012) (w 0x10ec18b804f01b2 0x126c12182870caa 0x50405381e309d2 0x742a580290292)) (q (w 0x1b44c980050d3e 0x21e4202804c809f 0x264c002869f009e 0x1a3a026c61900da) (w 0x13e14a80118022 0x10ec11880270885 0x1b4027801b0936 0x2cc06f4027801a)))) (q (q (q (w 0xa1c16480c5007a 0x259c08f8627004e 0xe6c24d804d0dee 0x214004c0090036) (w 0x1bdc2018324804f 0x264c05380270dea 0x24002869f00da 0x9e0d8868c8013)) (q (w 0x1360f7803d84a2 0x264c05381c30102 0x13e002869f00da 0x1a40c340858012) (w 0xc08f86270362 0x126c03680850dee 0x282001c00d0012 0xc01e86a7040e))) (q (q (w 0x1340f140038012 0x29c00e854b01e2 0x1434f806d1326 0xaa001c0030012) (w 0xf41038157048e 0xe004849b0006 0x6544018409015d 0x20c2b7801d0be2)) (q (w 0x63c03182488013 0x75c25c402b8346 0xac40180090812 0x5240a1808b0b96) (w 0x15440f782830052 0x35c2a585f10ade 0x740418081020e 0x29c21481c301ca)))))) (q (q (q (q (q (w 0x1434f806d1326 0x26001806f0006 0x1864001804f00dd 0x172c10740038012) (w 0x35c045816b00ea 0x434510803b0426 0x154400e85f10386 0x260a4812d0106)) (q (w 0x2419c8107148d 0xf430c80098056 0x15bc2a881ef0052 0x7404180810a96) (w 0x70c002869f014e 0xae214806d1326 0x6c00682cd0021 0x1c1c479807e8023))) (q (q (w 0x2b43828537007e 0x121400f85b5050e 0x189c00886ef036e 0x264c00282d7023e) (w 0xac37b896700da 0x1c347403b8006 0x33c01d888f001e 0x7c00886f10342)) (q (w 0x14430c86ef014e 0x189c0db8485091e 0xb5c2a78003023e 0x1a7c01586f712ce) (w 0x6c0368993000a 0xddc0108536800f 0x1c19286f4801f 0x1a7c0368993014e)))) (q (q (q (w 0xac37b8041001e 0x22001c0050006 0x7bc04185510ade 0xa40e180a70102) (w 0x1434f801d0a96 0x2402003c06d1326 0x24404d809304be 0x19dc0af81a50292)) (q (w 0x364141819510d6 0x152c053810701a2 0x20c2a8856f003a 0x260b980050d3e) (w 0xf1c141877300ad 0x29c08380db039a 0x2402007c0050d3e 0x524124809103de))) (q (q (w 0x8fc0d181a7034a 0x3c077886b0ee6 0x41c06d80d9039a 0x20c2b7801d0a96) (w 0x1b44c980050d3e 0x5b4011400f8caa 0xde403e401181b6 0x9f42b382b3083a)) (q (w 0xc4c06080e31166 0x16b41de840b0062 0x24c04582af0b96 0xa0c435814901d6) (w 0x33c08380d901ae 0x16d432a8173014e 0x176c041856f05ae 0xe6c002869f011e))))) (w 0x1f8036 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,127006546542707),(2,215),(3,869257956846690351),(4,47152276411048795585241115),(6,139),(7,4868357726708364909681581320691739),(8,981886983012311067),(9,8855364958479628582934),(10,116561924391106),(11,104579721240502737086144538),(12,120410281844875),(13,223),(14,420),(15,2810220604971463851257929782741830930585215003),(17,119859250462747),(18,581901641937062285611019812978),(19,12953460911),(20,11437499287489785290790),(22,50583642456090),(23,171),(24,846853145309220564801958363154),(27,12765709902292852490266),(28,411077715827796721407849408258558233034758),(30,12953518255),(33,9187523495984113393817),(34,1693481561117065304),(35,74962071826272477618126962),(36,8338914727845095194738),(37,9298140911124588765262),(40,15973490863),(41,34458297014635613919461382),(44,16107405424),(45,1540279456911474710),(50,6369265933342784345085024506699826),(53,1787947744971800582),(54,1581239),(56,1974503),(59,1841990940500246534),(61,76171182131349938308202610),(64,30790016974870),(65,432),(67,1751918947952836614),(68,1769933346462318598),(69,1842004685469474822),(70,1823983689890152463),(71,416),(72,247605841542286926641138581510),(73,1751932692922064902),(74,1925295),(76,309519165923802806174831992866),(78,14315123814493904920648),(79,98410049232918),(81,11437373171306787553299),(82,47834259308566),(84,309517352276634317415055220770),(85,1892559),(88,71032915243979706371031154),(90,13356005718149585920045),(91,8892398125846535667906),(92,7120961158848318750742),(93,247606143921333798935885725702),(95,1892527),(97,71032915284526946693070962),(99,8855419053361532190747),(100,138554169499683),(101,192),(105,119859250954267),(110,69519949675059811975553046),(112,8671014676762847461490),(115,5111761503278835184087314562891930),(116,1121513417552896114),(117,2312459644815036283742985773989894),(118,26391433527334),(124,32989308600346),(136,1071978770997993614),(157,124804368777350),(158,14905419600110310195234),(162,1745010702),(167,481917599077490714),(179,1612345298024603689),(186,1966192),(189,1085489569879670859),(193,16174817455),(208,1288072927291588630),(212,1058466323049865370),(229,481918149437284378),(238,15436284006),(246,1139527816330846322),(261,91277847448039477437923375),(264,91276076326414622486913038),(270,132507124637871),(280,71939609680754869359984774),(285,12470525977662262501394),(305,13356424607341361250346),(306,12027736546106740891654),(308,124258908258418),(311,156),(321,247723820377620494),(322,129208120270962),(334,1035945575462789254),(335,120410684416114),(340,48384350666807),(346,1058473471284658290),(347,413),(350,12175256455500821782538),(360,931039717331005828323848421448),(363,428),(364,931043344219167655751412547668),(366,9003029041347177382002),(371,71939757254709658328088714),(382,9335174026812368273522),(385,463901001343385614),(395,4243233054552609906714),(405,57181517660198),(410,4464621029226963460152),(422,113259361722383),(446,136353804386393),(472,1080990368231374945),(475,1085496715900305582),(517,194621209362531),(520,15705358563),(593,1058467972115964046),(650,1035927976296177703),(654,1139540462862344349),(677,3449143),(679,3514655),(680,3547451),(691,1540279456911474743),(695,3547439),(698,8781699639858607759502),(707,1630433370859986986),(730,3514711),(735,3514715),(743,3449191),(749,3416427),(756,9335124487216131956941),(780,1425454),(803,1245208),(810,1917034),(846,1687630),(847,1753174),(851,96),(993,1523770),(1005,1035947773545725979),(1031,93693927983656080322551830),(1063,1035930179346415643),(1072,8486484158686758821927),(1073,106114683740217),(1077,11142315338119445266446),(1084,8670987648569691291822),(1113,13355929156955920621615),(1133,106115489988665),(1156,116009685147786),(1168,7969822193993452159111),(1185,1071983720075436198),(1207,113256140496911),(1220,129207314800782),(1225,1490998),(1245,1884262),(1247,2031736),(1263,8486430115490425069607),(1288,1085495067438227601),(1289,767614100285683728870908674075),(1323,1071983717994905774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3243a980990ec1 0x29c00f80130342 0x1a7c16b854f0caa 0x2402c401f800a) (w 0x3ac15783bb07b2 0x36406b886b0292 0x20c2b780cf020e 0x68434e40098036)) (q (w 0x29c214801f0012 0x195430c80ab0006 0x1434f82d70a9e 0x34a00fc06d1326) (w 0x102c131400f801e 0x1a6c0e080770b96 0x6840a7805f00ba 0x176c00f800f028a))) (q (q (w 0xb5c04781730a9e 0x264c05384290caa 0xc002869f00da 0x39a00fc6190156) (w 0x8440f340218036 0xb1400a89430282 0x29c06781070042 0x15bc00e854b092a)) (q (w 0x86002869f0106 0x7bc13489090199 0x5040f381e50376 0x9400a8943006a) (w 0xa1424a82cf058a 0x1ec00c82e6804b 0x46c3378653004a 0x6844b7834d022a)))) (q (q (q (w 0x18640538021028a 0xb5c2a78285092a 0x1434f801d0a96 0x8c415589208033) (w 0x159c13d837d056a 0x7bc1348313014a 0x5040f381e50376 0x17a402380151286)) (q (w 0x16d42a5801905fa 0x264c05382d7003a 0x295c14280050d3e 0x7c05580c3092a) (w 0x31a00cc06d0006 0x2c058402181b6 0xb4157831305ce 0x12543b0804b006e))) (q (q (w 0x1d3c16b85bf050a 0x38426880448017 0x7b43af82dd06f6 0x19bc00582fd047e) (w 0x5140d0896f022a 0xb5c2fc854f0042 0x1b44c980a7056e 0x186405580050d3e)) (q (w 0x64001801f050a 0x7bc0a080648007 0x742a5808103ce 0xa005c0830aa2) (w 0xe3e18071017e 0xa200cc3d90a39 0x1a7c4c980070296 0x152c003c06d000a))))) (q (q (q (q (w 0x2643d6401f803a 0x161c1dd40218f26 0x6600d83d90032 0x960d381a50121) (w 0xa0c010c0210f4d 0x792014c1730606 0x82c0a581a311b6 0x4c411380210057)) (q (w 0xa4083814f0396 0x20c2b7801d0a96 0x22010c06d1326 0x260b981070606) (w 0x3ac01882650579 0xac2d585a30b42 0x89c000806b0112 0x17c02e81310382))) (q (q (w 0x6840a2814f0396 0x264c05380210012 0x153c2da854b0ade 0x1a7c16b801d0106) (w 0x1044036839b0092 0x186400f86550006 0x22cc23a82368003 0x1e1c3d3840b022a)) (q (w 0x23401585c90b1e 0x152c2b785db0a0a 0x4c40de81c1044e 0x20c0478021028a) (w 0x29c0a781cb003a 0x1434f8993001e 0x90c30c801f0002 0x632a800300da)))) (q (q (q (w 0x191a004c0a70171 0x26fa007c03d040e 0x3c0ba81ef066a 0x1a7c08d89bb007a) (w 0xc00086a7000a 0x14a007c0950003 0x9c00540218266 0x29c24c806d1326)) (q (w 0x264c0e180050d3e 0x7c30c402780da 0xec2013c027003f 0x203c18140298006) (w 0xa7c09d402d8296 0x344c481a900ce 0xb431c802910f2 0x1a7c05380cf020e))) (q (q (w 0x4013811f1326 0x3c00e854b0c32 0x36001806d000a 0x10b40b3843f03fd) (w 0x6f404680210b02 0x277c0f381e50146 0x90c00987570d36 0x742e7854b00da)) (q (w 0x17c16b854f0342 0x4e053814500ba 0x340a280551312 0x46c013800f0c32) (w 0x29c001800108ae 0x1b44c980050d3e 0x29c083802c801b 0x1a9a007c0050d3e)))))) (q (q (q (q (q (w 0x6c4008400d801a 0x186424c80090016 0x29c00081c3000e 0x152c00689930d3e) (w 0x1e0368005003a 0xb430c849900a1 0x29c00081070fb6 0x152c00689930d3e)) (q (w 0xc0368005003a 0x3e443181e48013 0x6740cf81690282 0x52008c01d0a96) (w 0x81c07480430aea 0xb6200ac01b0222 0xf142fa809d088a 0xc5400b808d010e))) (q (q (w 0xaa402d827b063a 0x128c00a87ab06f6 0x1ab43d381dd0eee 0x16d415b85f90f26) (w 0x17c02a82d70b7e 0x1a7c053814500ba 0x125c0368993000a 0x62c01c40158036)) (q (w 0x106c05d8091002f 0x6f4010832b02ce 0x79c0f280a30262 0x17c02e80150296) (w 0x51404a86190026 0x173c2b780070012 0x115c00e80830a96 0x1a7c05380030002)))) (q (q (q (w 0x340368993000a 0x1cc31940098236 0x264c24c80110362 0x242008c05500da) (w 0x3b4010816b02ce 0x17401281c103ca 0x186406e851500be 0x5142a585cf0022)) (q (w 0x1e2c011801d000e 0x3400487830f0e 0x29c001800108ae 0x1b44c980050d3e) (w 0x2a400c87ac8003 0x21840a58793109e 0x33c06d8a13025a 0x5cc03683170386))) (q (q (w 0x20c2b7801d0a96 0x1864001808f0bb6 0x260d9800a800f 0x1a7c05380010926) (w 0x1c0368993000a 0x1b44c981c30caa 0x1a7c0538008800f 0x7c0368993000a)) (q (w 0x123403689930386 0x2d2003c001000e 0x15c42e581af0816 0x64049808b0f5a) (w 0x213c3ed81430292 0x3c141819510d6 0x29c12180cf020e 0x152c0b989930d3e))))) (q (q (q (q (w 0x176c041856f003a 0xc0368005011e 0x3ac0bd87568013 0x15402f805d0056) (w 0x5140d081c1044e 0x15bc004814f0396 0x74041854f0a96 0x19540c1861905ae)) (q (w 0x29c00180010942 0x1b44c980050d3e 0x2600d8007023e 0x2da005c48d0439) (w 0x3a425884af089e 0x360db848d040e 0x17542d6823b05a1 0xa0413e80930116))) (q (q (w 0x1d5a008c0d701b6 0x16c18980110352 0x343d5837b0552 0x3c0ee87db0c72) (w 0xa0c2fc85b50a96 0x128415b82d7003a 0x264c002869f014e 0xedc30c811f00da)) (q (w 0x1c00480030016 0x3608380cf0002 0x59c12482270175 0x28c0f2802103de) (w 0x1d5c3a989df036e 0x173c2a5806d069a 0xcc14e400f803a 0x284417f8079054a)))) (q (q (q (w 0x140ee8639036e 0x5c05d40118036 0xcac046841b027a 0x8409881bd02ce) (w 0x52c05181e703ca 0x17c02e800f0022 0x173c2b7805500c2 0x7404181450a96)) (q (w 0x264c002869f014e 0x2c30c800d00da 0x1c0048457091a 0x1a9c0008003023e) (w 0x1434f40018f86 0x600080ca8007 0x87c00040058472 0x40f7809e8003))) (w 0x14053802f049a 0x1b4001899304de 0x196 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h84 h86 h90 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570490 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1426,(R u40 (R u16 Z2450 16) 40),Z3866⟩,⟨(R u1 Z424 1),Z1764,Z2782,Z3958⟩,⟨(R Z721 u80 80),Z2010,(R Z3121 u123 123),Z4061⟩,⟨Z1069,Z2235,Z3586,Z4132⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨(R u15 Z525 15),(R u34 Z1802 34),Z2859,Z3997⟩,⟨(R u16 (R u15 Z787 15) 16),Z2083,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4079⟩,⟨(R Z1181 u95 95),(R Z2299 u61 61),Z3644,Z4150⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1547 u86 86) u90 90),Z2655,Z3916⟩,⟨Z595,Z1881,Z2947,Z4020⟩,⟨Z917,(R u34 Z2125 34),Z3321,Z4096⟩,⟨Z1247,Z2330,Z3741,Z4167⟩⟩,⟨⟨(R u15 Z320 15),(R u98 (R u65 Z1694 65) 98),Z2729,Z3938⟩,⟨Z652,(R u98 Z1938 98),Z2997,Z4045⟩,⟨(R u18 Z972 18),Z2200,Z3495,Z4113⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2377 u112 112),Z3809,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1444 u84 84) u90 90),Z2511,Z3875⟩,⟨(R u65 Z446 65),Z1777,(R Z2804 u86 86),Z3983⟩,⟨(R u16 (R u15 Z729 15) 16),(R u40 Z2019 40),(R Z3199 u61 61),Z4065⟩,⟨(R u18 Z1081 18),Z2253,Z3594,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1503,Z2594,Z3903⟩,⟨Z541,(R u98 Z1840 98),Z2898,Z4002⟩,⟨(R u16 Z803 16),Z2093,(R u63 Z3266 63),Z4083⟩,⟨Z1191,Z2307,Z3697,Z4155⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1653 u80 80) u95 95),Z2673,Z3923⟩,⟨(R Z613 u80 80),Z1892,(R (R Z2960 u123 123) u125 125),Z4032⟩,⟨Z934,(R u98 Z2152 98),Z3328,Z4101⟩,⟨Z1260,Z2339,Z3773,Z1260⟩⟩,⟨⟨Z336,(R u98 Z1731 98),(R Z2748 u125 125),Z3945⟩,⟨Z664,Z1958,Z3071,Z4049⟩,⟨Z1023,Z2209,Z3538,Z4120⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2385 63),Z3830,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1464,Z2537,Z3881⟩,⟨(R u65 Z452 65),Z1789,(R u127 Z2840 127),Z3987⟩,⟨(R u16 (R u15 Z779 15) 16),(R u40 Z2031 40),Z3221,(R Z4070 u112 112)⟩,⟨Z1141,Z2265,Z3613,(R Z4140 u112 112)⟩⟩,⟨⟨Z139,Z1510,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨Z548,Z1854,(R (R Z2910 u104 104) u128 128),Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,(R u63 Z3270 63),Z4088⟩,⟨Z1216,Z2315,Z3719,Z4159⟩⟩,⟨⟨Z275,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2696 u84 84),Z3927⟩,⟨(R u15 Z621 15),Z1900,Z2965,Z4037⟩,⟨Z961,(R u98 Z2161 98),Z3339,(R Z4105 u112 112)⟩,⟨(R Z1285 u90 90),Z2361,Z3789,(R Z1285 u90 90)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1737 98),Z2753,Z3950⟩,⟨(R Z668 u79 79),(R Z1984 u55 55),(R Z3094 u59 59),Z4053⟩,⟨Z1037,(R Z2220 u123 123),Z3545,(R Z4124 u112 112)⟩,⟨Z1398,(R u63 (R u15 Z2398 15) 63),Z3837,Z1398⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨Z512,Z1794,(R u127 Z2847 127),Z3992⟩,⟨(R u16 (R u15 Z783 15) 16),Z2070,(R (R Z3225 u125 125) u128 128),Z4074⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2275 u112 112),Z3632,Z4145⟩⟩,⟨⟨(R u1 Z206 1),Z1529,(R Z2645 u123 123),Z3912⟩,⟨(R Z564 u79 79),Z1868,(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨(R u82 (R u65 Z864 65) 82),Z2114,(R u63 Z3274 63),Z4092⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z2325 u125 125),Z3733,Z4163⟩⟩,⟨⟨(R u15 Z309 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨(R u15 Z632 15),(R u40 (R u34 Z1906 34) 40),Z2978,(R Z4041 u112 112)⟩,⟨(R Z966 u84 84),(R Z2195 u59 59),Z3467,Z4109⟩,⟨(R u18 Z1306 18),Z2365,Z3800,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u98 (R Z1745 u66 66) 98),Z2762,Z3954⟩,⟨Z707,(R Z2006 u104 104),Z3113,Z4057⟩,⟨Z1046,Z2224,Z3575,Z4128⟩,⟨Z1404,(R u127 Z2422 127),Z3858,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,(R u40 (R u16 Z2453 16) 40),Z3868⟩,⟨(R u1 Z426 1),Z1765,Z2787,Z3959⟩,⟨(R Z723 u80 80),(R u40 Z2013 40),(R (R Z3122 u123 123) u128 128),Z4062⟩,⟨(R Z1070 u86 86),Z2240,Z3589,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z528,(R u98 Z1827 98),(R u40 Z2871 40),Z3998⟩,⟨(R u16 Z792 16),Z2088,(R u127 Z3260 127),Z4080⟩,⟨Z1182,(R Z2300 u61 61),Z3665,Z4152⟩⟩,⟨⟨(R u65 Z227 65),Z1606,Z2656,Z3917⟩,⟨Z599,Z1882,Z2948,Z4024⟩,⟨Z922,(R u98 Z2145 98),Z3323,Z4098⟩,⟨Z1248,Z2331,Z3756,Z1248⟩⟩,⟨⟨Z330,(R u98 (R u65 Z1695 65) 98),Z2730,Z3939⟩,⟨Z653,(R u98 Z1948 98),(R Z3015 u90 90),Z4046⟩,⟨(R u18 Z974 18),Z2203,Z3496,(R Z4115 u112 112)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2378 u112 112),Z3823,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1446 u84 84) u90 90),Z2512,Z3877⟩,⟨(R u65 Z447 65),Z1778,(R Z2805 u86 86),Z3984⟩,⟨(R u15 Z735 15),(R u40 Z2020 40),(R Z3200 u61 61),Z4066⟩,⟨(R u18 Z1087 18),Z2257,Z3595,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1504,(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z542,(R u98 Z1841 98),(R (R Z2906 u104 104) u128 128),Z4003⟩,⟨Z830,Z2096,(R u63 Z3267 63),Z4084⟩,⟨Z1192,Z2309,Z3703,Z4156⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1654 u95 95) u128 128),Z2678,Z3924⟩,⟨(R Z614 u80 80),Z1893,(R (R Z2961 u123 123) u125 125),Z4034⟩,⟨Z935,(R u98 Z2154 98),Z3333,Z4102⟩,⟨Z1274,Z2341,Z3774,Z1274⟩⟩,⟨⟨Z342,(R u98 Z1732 98),(R Z2750 u125 125),Z3946⟩,⟨(R Z665 u79 79),(R u40 Z1959 40),Z3086,Z4050⟩,⟨Z1025,Z2211,Z3539,Z4121⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u15 Z2392 15) 63),Z3832,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1469 u31 31) u61 61),Z2538,Z3882⟩,⟨Z486,Z1790,(R u127 Z2841 127),Z3988⟩,⟨(R u16 (R u15 Z780 15) 16),Z2064,Z3222,Z4071⟩,⟨(R (R Z1151 u31 31) u55 55),Z2269,Z3614,Z4141⟩⟩,⟨⟨Z172,Z1513,Z2623,(R Z3909 u112 112)⟩,⟨Z554,Z1855,(R (R Z2911 u104 104) u128 128),Z4008⟩,⟨(R u18 (R u1 Z840 1) 18),Z2106,(R u63 Z3271 63),Z4089⟩,⟨Z1217,Z2317,Z3721,Z4160⟩⟩,⟨⟨Z288,Z1659,(R Z2697 u84 84),Z3928⟩,⟨(R u15 Z622 15),Z1901,Z2966,Z4038⟩,⟨Z962,Z2170,Z3341,Z4106⟩,⟨(R u18 Z1290 18),Z2362,Z3792,(R u18 Z1290 18)⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R u98 Z1739 98),Z2755,Z3951⟩,⟨(R Z670 u79 79),Z1996,(R Z3096 u59 59),Z4054⟩,⟨Z1038,(R Z2221 u123 123),Z3560,Z4125⟩,⟨Z1400,(R u63 (R u15 Z2401 15) 63),Z3839,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1478,(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨(R u15 Z518 15),Z1795,(R u127 Z2849 127),Z3993⟩,⟨(R u16 (R u15 Z784 15) 16),Z2076,(R (R Z3226 u125 125) u128 128),Z4075⟩,⟨(R Z1177 u95 95),Z2276,Z3633,Z4146⟩⟩,⟨⟨(R u1 Z211 1),Z1530,(R Z2646 u123 123),Z3913⟩,⟨Z565,Z1872,(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R u82 (R u65 Z866 65) 82),Z2115,Z3317,Z4093⟩,⟨Z1235,(R Z2326 u125 125),Z3735,Z4164⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u15 Z634 15),(R u34 Z1911 34),Z2990,Z4042⟩,⟨(R Z967 u84 84),(R Z2196 u59 59),Z3472,Z4110⟩,⟨Z1341,Z2374,Z3803,Z1341⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z1746,Z2767,Z3955⟩,⟨(R Z718 u80 80),(R Z2007 u104 104),(R (R Z3118 u123 123) u128 128),Z4058⟩,⟨Z1063,Z2229,Z3577,Z4129⟩,⟨Z1412,(R u127 Z2425 127),Z3859,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1430,Z2488,Z3873⟩,⟨(R u65 Z441 65),Z1768,Z2793,Z3960⟩,⟨(R u16 (R u15 Z725 15) 16),(R u40 Z2016 40),Z3177,Z4063⟩,⟨(R Z1072 u86 86),Z2242,Z3591,(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3901⟩,⟨(R u15 Z529 15),(R u98 Z1828 98),(R Z2881 u55 55),(R Z3999 u112 112)⟩,⟨(R u16 Z793 16),Z2089,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4081⟩,⟨Z1186,(R Z2302 u61 61),Z3684,Z4153⟩⟩,⟨⟨(R u65 Z231 65),(R Z1628 u31 31),Z2664,Z3918⟩,⟨Z605,Z1886,Z2958,(R Z4025 u112 112)⟩,⟨Z924,(R u98 Z2148 98),Z3325,Z4099⟩,⟨Z1251,Z2332,Z3763,Z1251⟩⟩,⟨⟨Z332,(R u34 Z1719 34),Z2739,Z3942⟩,⟨Z654,(R u98 Z1949 98),(R Z3016 u90 90),Z4047⟩,⟨(R u18 Z983 18),Z2205,Z3525,Z4117⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2379 u112 112),Z3826,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1447,Z2513,Z3879⟩,⟨(R u65 Z449 65),Z1780,(R u127 Z2834 127),Z3985⟩,⟨(R (R u15 Z750 15) u31 31),(R u40 Z2025 40),(R Z3201 u61 61),Z4067⟩,⟨Z1129,Z2258,Z3596,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1507,(R (R Z2616 u55 55) u59 59),Z3905⟩,⟨Z546,(R Z1850 u104 104),(R Z2907 u128 128),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z2097,(R u63 Z3268 63),(R Z4085 u112 112)⟩,⟨Z1200,Z2311,Z3706,Z4157⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2679,Z3925⟩,⟨(R Z616 u80 80),Z1894,(R Z2963 u125 125),Z4035⟩,⟨Z936,(R u98 Z2157 98),Z3335,Z4103⟩,⟨Z1280,Z2343,Z3786,Z1280⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1735 98),(R Z2751 u125 125),Z3948⟩,⟨(R Z666 u79 79),(R u40 Z1962 40),(R Z3092 u59 59),Z4051⟩,⟨Z1027,(R Z2217 u123 123),Z3540,Z4122⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z3833,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1470 u31 31) u61 61),Z2539,Z3883⟩,⟨Z498,Z1791,(R u127 Z2843 127),Z3990⟩,⟨(R u16 (R u15 Z781 15) 16),Z2065,Z3223,Z4072⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2270 u112 112),Z3619,Z4142⟩⟩,⟨⟨Z185,Z1519,(R Z2641 u123 123),Z3910⟩,⟨Z558,Z1866,Z2912,Z4009⟩,⟨(R u82 (R u65 Z859 65) 82),Z2109,(R u63 Z3272 63),Z4090⟩,⟨Z1218,Z2320,Z3722,Z4161⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),(R Z2699 u84 84),Z3929⟩,⟨Z628,Z1903,Z2972,Z4039⟩,⟨Z963,(R Z2191 u59 59),Z3462,Z4107⟩,⟨(R u18 Z1299 18),Z2363,Z3793,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u98 Z1740 98),Z2757,(R Z3952 u112 112)⟩,⟨Z671,Z2000,Z3111,Z4055⟩,⟨Z1039,(R Z2222 u123 123),Z3572,Z4126⟩,⟨Z1401,(R u63 (R u15 Z2402 15) 63),Z3848,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1479,(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨Z520,Z1796,(R u127 Z2850 127),Z3994⟩,⟨(R u16 (R u15 Z785 15) 16),Z2077,(R (R Z3227 u125 125) u128 128),Z4077⟩,⟨(R Z1179 u95 95),Z2294,Z3639,Z4148⟩⟩,⟨⟨(R u65 Z221 65),Z1536,Z2647,Z3914⟩,⟨(R u16 Z584 16),Z1874,(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3318,Z4094⟩,⟨Z1236,(R Z2328 u125 125),Z3738,Z4165⟩⟩,⟨⟨(R u15 Z314 15),(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨Z650,(R u98 Z1936 98),Z2992,Z4043⟩,⟨Z969,Z2197,Z3488,Z4111⟩,⟨Z1343,Z2375,Z3805,Z1343⟩⟩,⟨⟨(R u1 Z421 1),Z1751,Z2768,Z3956⟩,⟨(R Z719 u80 80),(R Z2008 u104 104),(R (R Z3119 u123 123) u128 128),Z4059⟩,⟨Z1064,Z2230,Z3579,Z4130⟩,⟨Z1413,(R (R Z2430 u79 79) u112 112),Z3860,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1439,Z2499,Z3874⟩,⟨(R u65 Z443 65),Z1769,(R Z2802 u86 86),Z3982⟩,⟨(R u16 (R u15 Z726 15) 16),(R u40 Z2017 40),(R Z3198 u61 61),Z4064⟩,⟨(R Z1074 u86 86),Z2252,Z3593,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1500,(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u15 Z531 15),(R u98 Z1839 98),Z2886,(R Z4000 u112 112)⟩,⟨(R u16 Z796 16),Z2091,(R u63 Z3265 63),Z4082⟩,⟨Z1189,Z2303,Z3686,Z4154⟩⟩,⟨⟨(R u65 Z232 65),Z1643,Z2670,Z3921⟩,⟨Z607,Z1887,(R (R Z2959 u123 123) u125 125),Z4027⟩,⟨Z926,(R u98 Z2151 98),Z3327,Z4100⟩,⟨Z1254,Z2333,Z3765,Z1254⟩⟩,⟨⟨Z333,(R u34 (R Z1729 u2 2) 34),(R Z2747 u125 125),Z3944⟩,⟨Z663,(R Z1955 u104 104),(R Z3017 u90 90),Z4048⟩,⟨(R u18 Z985 18),Z2207,Z3536,Z4118⟩,⟨(R (R Z1367 u31 31) u59 59),Z2382,Z3829,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1455,Z2525,Z3880⟩,⟨(R u65 Z450 65),Z1781,(R u127 Z2837 127),Z3986⟩,⟨(R u16 (R u15 Z778 15) 16),(R u40 Z2028 40),Z3220,Z4069⟩,⟨Z1130,Z2259,Z3603,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1509,(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z547,Z1852,(R (R Z2909 u104 104) u128 128),Z4006⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,(R u63 Z3269 63),(R Z4086 u112 112)⟩,⟨Z1208,Z2313,Z3718,Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2690,Z3926⟩,⟨Z618,Z1898,(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z960,(R u98 Z2160 98),Z3337,Z4104⟩,⟨(R Z1282 u90 90),Z2345,Z3787,(R Z1282 u90 90)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1736 98),(R Z2752 u125 125),Z3949⟩,⟨(R Z667 u79 79),Z1971,(R Z3093 u59 59),Z4052⟩,⟨Z1032,(R Z2219 u123 123),Z3543,Z4123⟩,⟨Z1394,(R u63 Z2396 63),Z3835,Z1394⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1471 u31 31) u61 61),Z2541,Z3884⟩,⟨(R (R Z509 u66 66) u90 90),Z1792,(R u127 Z2846 127),Z3991⟩,⟨(R u16 (R u15 Z782 15) 16),Z2067,(R (R Z3224 u125 125) u128 128),Z4073⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2271 u112 112),Z3620,Z4144⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1526,(R Z2642 u123 123),Z3911⟩,⟨(R Z559 u79 79),Z1867,(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨(R u82 (R u65 Z862 65) 82),Z2112,(R u63 Z3273 63),Z4091⟩,⟨Z1228,(R Z2323 u125 125),Z3724,Z4162⟩⟩,⟨⟨(R u15 Z308 15),(R u34 (R u1 Z1666 1) 34),Z2700,Z3930⟩,⟨(R u15 Z630 15),Z1905,Z2977,Z4040⟩,⟨(R Z964 u84 84),(R Z2193 u59 59),Z3465,Z4108⟩,⟨(R u18 Z1303 18),Z2364,Z3799,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u98 Z1742 98),Z2761,Z3953⟩,⟨Z706,(R Z2005 u104 104),Z3112,(R Z4056 u112 112)⟩,⟨Z1043,Z2223,Z3574,Z4127⟩,⟨Z1403,(R u127 Z2420 127),Z3854,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R u15 Z524 15),(R u40 (R u34 Z1800 34) 40),(R u127 Z2852 127),Z3996⟩,⟨(R u16 (R u15 Z786 15) 16),Z2080,(R u63 Z3235 63),Z4078⟩,⟨(R Z1180 u95 95),(R Z2297 u61 61),Z3641,Z4149⟩⟩,⟨⟨(R u65 Z225 65),Z1542,Z2652,Z3915⟩,⟨Z594,Z1880,Z2946,Z4016⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u34 Z2119 34),Z3319,Z4095⟩,⟨Z1239,Z2329,Z3739,Z4166⟩⟩,⟨⟨(R u15 Z317 15),(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨Z651,(R u98 Z1937 98),Z2994,Z4044⟩,⟨(R u18 Z971 18),Z2198,Z3493,Z4112⟩,⟨Z1349,(R Z2376 u112 112),Z3806,Z1349⟩⟩,⟨⟨(R u1 Z423 1),Z1763,Z2781,Z3957⟩,⟨(R Z720 u80 80),(R Z2009 u104 104),(R (R Z3120 u123 123) u128 128),Z4060⟩,⟨Z1065,Z2233,Z3581,Z4131⟩,⟨Z1420,(R u16 Z2448 16),Z3861,Z1420⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
