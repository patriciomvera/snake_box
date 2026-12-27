import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 368681) (lf 15435874405) (lf 368681) (lf 368681)) (lf 1630279) (lf 1612345848116297798)) (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 6862972516324592599178) (lf 15906480331) (lf 1974385)) (node (node (lf 99516071190675) (lf 12483584058) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026295952) (lf 16443482325) (lf 16712114393)) (node (node (lf 85837127663781805736230924) (lf 126456320278586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 32439015923739) (lf 53332555816989) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3424615) (lf 2617368583) (lf 2617368583)) (node (lf 30239724199943) (lf 138553901154406) (lf 30239724199943) (lf 30239724199943)) (lf 598087) (lf 66527500754985)) (node (node (lf 96216999387275) (lf 126453501706256) (lf 96216999387275) (lf 96216999387275)) (lf 12685025453) (lf 13893157006) (lf 64329148424243)) (node (node (lf 118207768879251) (lf 15704809578) (lf 118207768879251) (lf 118207768879251)) (lf 133602810945683) (lf 66526963769369) (lf 139104127525053)) (node (node (lf 8117414155484147122316) (lf 15436636262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094124085) (lf 139103053766861) (lf 3309873))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 50033081294923) (lf 58830516477995)) (node (node (lf 97317584773257) (lf 10201374744) (lf 97317584773257) (lf 97317584773257)) (lf 97318524510375) (lf 12396716463577138528272) (lf 68727597867093)) (node (node (lf 7969822190145161576596) (lf 123156980039726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16443154611) (lf 136904298930329) (lf 3350935)) (node (node (lf 2214830105) (lf 128656685744206) (lf 2214830105) (lf 2214830105)) (lf 139100906021037) (lf 778331) (lf 3522875))) (node (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 120410416439435) (lf 68727060930637)) (node (node (lf 5570453523) (lf 14362574876) (lf 5570453523) (lf 5570453523)) (lf 3288702993) (lf 5973385299) (lf 2040023)) (node (node (lf 85232590957988797898440714) (lf 12214640694) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12416639143) (lf 12765570287955624935450) (lf 3522841)) (node (node (lf 88521223381137) (lf 14630559834) (lf 88521223381137) (lf 88521223381137)) (lf 811075) (lf 106993846205060452603936802) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 1335431) (lf 1335431)) (node (lf 1482915) (lf 16107044965) (lf 1482915) (lf 1482915)) (lf 12027736542807803314182) (lf 15638257891)) (node (node (lf 1140973579) (lf 10939924496) (lf 1140973579) (lf 1140973579)) (lf 3288703019) (lf 15906480269) (lf 7584161841)) (node (node (lf 99516339658901) (lf 13825761358) (lf 99516339658901) (lf 99516339658901)) (lf 63225610018867) (lf 119311441748167) (lf 136905641107641)) (node (node (lf 103914386186389) (lf 136351925076026) (lf 103914386186389) (lf 103914386186389)) (lf 1414162721943142426) (lf 68725987057749) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 138554169589866) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 860233) (lf 108807751488355205353373736)) (node (node (lf 113811198713999) (lf 136349106503696) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 5302231057) (lf 1666395641519685682)) (node (node (lf 963870386017198226) (lf 16241680498) (lf 963870386017198226) (lf 963870386017198226)) (lf 8929061901273753084066) (lf 119311441764505) (lf 139104060407996)) (node (node (lf 2214780943) (lf 16107724912) (lf 2214780943) (lf 2214780943)) (lf 68723570860085) (lf 123709890928797) (lf 3326259))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 50033081278475) (lf 1630361895557480490)) (node (node (lf 792721505079378060) (lf 131951596797976) (lf 792721505079378060) (lf 792721505079378060)) (lf 792729753094504590) (lf 63228026183699) (lf 139104933028083)) (node (node (lf 1269787) (lf 128654538260526) (lf 1269787) (lf 1269787)) (lf 12685058197) (lf 9150593986187843240088) (lf 3514795)) (node (node (lf 2214797329) (lf 138552290541646) (lf 2214797329) (lf 2214797329)) (lf 851282596235411612) (lf 6510321697) (lf 3408193))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (lf 58827831861259) (lf 8043708269824413548682) (lf 139104396091627)) (node (node (lf 14161191059) (lf 15369207836) (lf 14161191059) (lf 14161191059)) (lf 7583703057) (lf 7852466261) (lf 1990839)) (node (node (lf 120407060603019) (lf 131953610063926) (lf 120407060603019) (lf 120407060603019)) (lf 101717107974297) (lf 121510733373595) (lf 3490077)) (node (node (lf 88521156264080) (lf 131956025983066) (lf 88521156264080) (lf 88521156264080)) (lf 1859779) (lf 8929260084949279064226) (lf 3195211)))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 1482925) (lf 16643981413) (lf 1482925) (lf 1482925)) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 3154239499) (lf 9664225296) (lf 3154239499) (lf 3154239499)) (lf 3288702989) (lf 5302214671) (lf 132506990739632)) (node (node (lf 1237015) (lf 14631067738) (lf 1237015) (lf 1237015)) (lf 63225878470707) (lf 14430134423) (lf 68727329366077)) (node (node (lf 121508719763613) (lf 1753283) (lf 121508719763613) (lf 121508719763613)) (lf 102816351084699) (lf 68725987057693) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3391851) (lf 10134610055) (lf 10134610055)) (node (lf 127005338443943) (lf 136355683172466) (lf 127005338443943) (lf 127005338443943)) (lf 14564270279) (lf 136905372803273)) (node (node (lf 927820697673220230) (lf 95667712540696) (lf 927820697673220230) (lf 927820697673220230)) (lf 26941189349415) (lf 7584096335) (lf 134706483585203)) (node (node (lf 10330573015638421454868) (lf 16912769148) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4094074931) (lf 136903762043081) (lf 3162371)) (node (node (lf 6375563279) (lf 16644595832) (lf 6375563279) (lf 6375563279)) (lf 8389107765) (lf 139103053717661) (lf 3473719))) (node (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 99740291179273090748661770) (lf 129758144315562)) (node (node (lf 1543675923) (lf 10469269532) (lf 1543675923) (lf 1543675923)) (lf 96768768655502) (lf 118211795902611) (lf 139104933028021)) (node (node (lf 6107144219) (lf 138550143057966) (lf 6107144219) (lf 6107144219)) (lf 1499191) (lf 1794139) (lf 3211535)) (node (node (lf 6509830161) (lf 1876182) (lf 6509830161) (lf 6509830161)) (lf 21475328048) (lf 15101296856) (lf 3522881))) (node (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 630859) (lf 139104127639725)) (node (node (lf 12013756563) (lf 133051376877596) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 7852433429) (lf 1117025763931635894)) (node (node (lf 837755303000948874) (lf 12482797626) (lf 837755303000948874) (lf 837755303000948874)) (lf 1116994424628740264) (lf 120960977617050) (lf 3440927)) (node (node (lf 319523) (lf 15033213024) (lf 319523) (lf 319523)) (lf 1679555) (lf 893029) (lf 3211601)))) (node (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 128658296356966) (lf 1368103) (lf 1368103)) (lf 127007486173319) (lf 1908841)) (node (node (lf 5301723143) (lf 119856431841296) (lf 5301723143) (lf 5301723143)) (lf 11879686315) (lf 13893189830) (lf 132506990739632)) (node (node (lf 3691175955) (lf 1335397) (lf 3691175955) (lf 3691175955)) (lf 92487031319405306755432466) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 6936696433977169445004) (lf 1876035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103366643761306) (lf 139103322218715) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 14564270217) (lf 9150666052579048063144)) (node (node (lf 79724190736521) (lf 113259898847256) (lf 79724190736521) (lf 79724190736521)) (lf 1360113478899417126) (lf 6510190609) (lf 68727597867123)) (node (node (lf 119307817394327) (lf 13087653934) (lf 119307817394327) (lf 119307817394327)) (lf 7852236853) (lf 123709622493337) (lf 3260675)) (node (node (lf 1288081172622163982) (lf 123159127523406) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3391803))) (node (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 129207314784459) (lf 62129722712109)) (node (node (lf 3422740499) (lf 102265050841116) (lf 3422740499) (lf 3422740499)) (lf 3288719401) (lf 8043744303020015894674) (lf 9298262528114529304756)) (node (node (lf 3959644171) (lf 113261912113206) (lf 3959644171) (lf 3959644171)) (lf 170427993702422) (lf 51133398212635) (lf 3162391)) (node (node (lf 2214830097) (lf 16242098290) (lf 2214830097) (lf 2214830097)) (lf 175925887369248) (lf 15101264032) (lf 3227973))) (node (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (lf 102816082649227) (lf 893005) (lf 9298240007368016167116)) (node (node (lf 46732801187861) (lf 11678277678) (lf 46732801187861) (lf 46732801187861)) (lf 132503030800529) (lf 14295916693) (lf 206716307144808)) (node (node (lf 981886983751221386) (lf 119859250413626) (lf 981886983751221386) (lf 981886983751221386)) (lf 1531963) (lf 1810525) (lf 3178789)) (node (node (lf 1368227) (lf 131956428636256) (lf 1368227) (lf 1368227)) (lf 1745101) (lf 1941733) (lf 3342675))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391835) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 10773348927599370633250) (lf 15436914790) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 56630151028807) (lf 1612345848116297766)) (node (node (lf 918828891648401546) (lf 83572547584016) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633859947400709554314) (lf 13758980237) (lf 7584194665)) (node (node (lf 117108257235091) (lf 1597475) (lf 117108257235091) (lf 117108257235091)) (lf 1080961228892078224) (lf 14832803989) (lf 16712114361)) (node (node (lf 103914654638235) (lf 128655343566906) (lf 103914654638235) (lf 103914654638235)) (lf 1414163272303001642) (lf 68725718605909) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3457383) (lf 4764852231) (lf 4764852231)) (node (lf 56628540203047) (lf 131957099724906) (lf 56628540203047) (lf 56628540203047)) (lf 5973286983) (lf 66528037642313)) (node (node (lf 113809185431691) (lf 128652524994576) (lf 113809185431691) (lf 113809185431691)) (lf 11879686285) (lf 113813011087502) (lf 63228563054643)) (node (node (lf 100615582834823) (lf 16107044899) (lf 100615582834823) (lf 100615582834823)) (lf 102816619585683) (lf 12691792317210304249880) (lf 139104597410012)) (node (node (lf 8117414157133615890572) (lf 15704342595) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094124077) (lf 121510733389981) (lf 3162419))) (node (node (node (lf 110511187370119) (lf 3375473) (lf 110511187370119) (lf 110511187370119)) (lf 7046766631) (lf 58829174317131) (lf 1630362445917470794)) (node (node (lf 6493974569610265067656) (lf 15369175064) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524510351) (lf 1728595) (lf 68727597867061)) (node (node (lf 7969822186296669536392) (lf 11677769774) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685090997) (lf 136903761928345) (lf 3416479)) (node (node (lf 2214830097) (lf 131955220676686) (lf 2214830097) (lf 2214830097)) (lf 139100906021021) (lf 778319) (lf 3277117))) (node (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (lf 32438747488267) (lf 129206509461643) (lf 68727060930605)) (node (node (lf 10134659219) (lf 119857237147676) (lf 10134659219) (lf 10134659219)) (lf 7583703085) (lf 6241820755) (lf 2039991)) (node (node (lf 102814874558611) (lf 15369420854) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 12765570287405265141786) (lf 3244315)) (node (node (lf 123705863938201) (lf 15369715802) (lf 123705863938201) (lf 123705863938201)) (lf 1630403) (lf 106994141370980030466244642) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 1417385) (lf 16108003440) (lf 1417385) (lf 1417385)) (lf 118211393167559) (lf 128108608643239)) (node (node (lf 1140973575) (lf 95667175669776) (lf 1140973575) (lf 1140973575)) (lf 4094009387) (lf 1062970472097464460) (lf 1657386792527921200)) (node (node (lf 117108525703317) (lf 1753123) (lf 117108525703317) (lf 117108525703317)) (lf 63225878454323) (lf 14564384979) (lf 1121530463204868280)) (node (node (lf 121506572230805) (lf 138550948364346) (lf 121506572230805) (lf 121506572230805)) (lf 103916399648939) (lf 53332555767837) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 133057014022256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 598025) (lf 136905372803303)) (node (node (lf 113811198697611) (lf 138548129792016) (lf 113811198697611) (lf 113811198697611)) (lf 15906218125) (lf 6510207049) (lf 1666395090623021106)) (node (node (lf 963870386017198214) (lf 16643981347) (lf 963870386017198214) (lf 963870386017198214)) (lf 8929043885775664726162) (lf 123709622509769) (lf 1139544861982818492)) (node (node (lf 6375612439) (lf 16241279043) (lf 6375612439) (lf 6375612439)) (lf 68723570860077) (lf 139103322218701) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (lf 12416524455) (lf 58829174300683) (lf 130307900137643)) (node (node (lf 792721505079378056) (lf 133051108442136) (lf 792721505079378056) (lf 792721505079378056)) (lf 96768768688294) (lf 12470404363979179180050) (lf 139104664576213)) (node (node (lf 1946378259) (lf 131953073193006) (lf 1946378259) (lf 1946378259)) (lf 16443220149) (lf 9150562459341049888920) (lf 3547567)) (node (node (lf 270361) (lf 14631485530) (lf 270361) (lf 270361)) (lf 1135011022429913260) (lf 6510288929) (lf 3440961))) (node (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (lf 90067113590792198824411146) (lf 8634004080183119200394) (lf 132507057873101)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 5973385237) (lf 1892567)) (node (node (lf 120409073885339) (lf 133053121708086) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 120410684874907) (lf 3522845)) (node (node (lf 123156108116120) (lf 133055537627226) (lf 123156108116120) (lf 123156108116120)) (lf 696397) (lf 8929278099347788546210) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 1876141) (lf 16644874360) (lf 1876141) (lf 1876141)) (lf 118210990497927) (lf 15504007335)) (node (node (lf 5301723147) (lf 13087408144) (lf 5301723147) (lf 5301723147)) (lf 7315267629) (lf 5302181903) (lf 132506990739632)) (node (node (lf 1677910035) (lf 15033172003) (lf 1677910035) (lf 1677910035)) (lf 63225610002451) (lf 972895731106496662) (lf 1711436585663037532)) (node (node (lf 121506572181645) (lf 14631329882) (lf 121506572181645) (lf 121506572181645)) (lf 846779546229620890) (lf 105181121517887267174711324) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3441003) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 138554706460786) (lf 100617059360903) (lf 100617059360903)) (lf 15638012103) (lf 136905372803241)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 26941189349391) (lf 6510206993) (lf 16309313747)) (node (node (lf 10330573015638421454856) (lf 100067235512366) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187605) (lf 119311441666201) (lf 3187075)) (node (node (lf 6375530511) (lf 16913031292) (lf 6375530511) (lf 6375530511)) (lf 4094009373) (lf 139103053652125) (lf 3506487))) (node (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (lf 11879653513) (lf 120410416455883) (lf 129207784521898)) (node (node (lf 1812111379) (lf 10940022812) (lf 1812111379) (lf 1812111379)) (lf 96218677297294) (lf 133605361361107) (lf 139104664330421)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 52233044189267) (lf 3244303)) (node (node (lf 794657) (lf 15436791910) (lf 794657) (lf 794657)) (lf 21475328032) (lf 123709823844512) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (lf 129204361732267) (lf 6241755211) (lf 139104396091597)) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 14564368595) (lf 2039929)) (node (node (lf 981870491076804746) (lf 13087752250) (lf 981870491076804746) (lf 981870491076804746)) (lf 1116994424628740248) (lf 120960977551514) (lf 3473695)) (node (node (lf 352291) (lf 15369764960) (lf 352291) (lf 352291)) (lf 1679561) (lf 958565) (lf 3162451)))) (node (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 131956831289446) (lf 30239724216359) (lf 30239724216359)) (lf 8486430125394151096454) (lf 66528037642343)) (node (node (lf 43433863536647) (lf 123154966773776) (lf 43433863536647) (lf 43433863536647)) (lf 12684992683) (lf 113813011087502) (lf 1990771)) (node (node (lf 3691175943) (lf 15435874339) (lf 3691175943) (lf 3691175943)) (lf 102816619602099) (lf 66526426865689) (lf 139104664527069)) (node (node (lf 8117288054694580748428) (lf 1597541) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 846779546229620890) (lf 123709890977949) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 15638012041) (lf 9150634525732254580904)) (node (node (lf 97316511015053) (lf 14362542104) (lf 97316511015053) (lf 97316511015053)) (lf 1360113478899417102) (lf 7584096329) (lf 66528306159701)) (node (node (lf 119307280490633) (lf 113261375242286) (lf 119307280490633) (lf 119307280490633)) (lf 12416622771) (lf 136903762026649) (lf 3285391)) (node (node (lf 1288081172622131214) (lf 13825253454) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 103916399665309) (lf 6510338139) (lf 3440955))) (node (node (node (lf 2885902347) (lf 3408249) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 120410282221707) (lf 68726792478797)) (node (node (lf 5570224147) (lf 10469531676) (lf 5570224147) (lf 5570224147)) (lf 3288719377) (lf 8929188018558074372242) (lf 9298276040562678857908)) (node (node (lf 6107127819) (lf 14362787894) (lf 6107127819) (lf 6107127819)) (lf 170427993604118) (lf 50033349713947) (lf 3211543)) (node (node (lf 6509830173) (lf 16644751480) (lf 6509830173) (lf 6509830173)) (lf 581699) (lf 123709823844512) (lf 3260741))) (node (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (lf 129205167055019) (lf 630797) (lf 8855504637150434525356)) (node (node (lf 10182981059645284720658) (lf 12214255651) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 797232803100295312) (lf 14832836821) (lf 206716307144792)) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (lf 33539064487979) (lf 53332555817045) (lf 3195173)) (node (node (lf 1400995) (lf 133055940280416) (lf 1400995) (lf 1400995)) (lf 1876173) (lf 2007269) (lf 3211609))))) (node (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 1384611) (lf 15704342629) (lf 1384611) (lf 1384611)) (lf 56630151012359) (lf 1612345848116068390)) (node (node (lf 918828892453707914) (lf 85771570872336) (lf 918828892453707914) (lf 918828892453707914)) (lf 8633913990596238000266) (lf 15906611405) (lf 62129722695729)) (node (node (lf 99516339626131) (lf 1597603) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 16443416725) (lf 16712016089)) (node (node (lf 121506840682651) (lf 131953878499386) (lf 121506840682651) (lf 121506840682651)) (lf 1414163272303001626) (lf 68725718605901) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3539303) (lf 2617434119) (lf 2617434119)) (node (lf 56628003266567) (lf 133056611369066) (lf 56628003266567) (lf 56628003266567)) (lf 7047028807) (lf 66528037642281)) (node (node (lf 96216999387271) (lf 131951059927056) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 6510207053) (lf 1666395641519816786)) (node (node (lf 118207768879239) (lf 16107462768) (lf 118207768879239) (lf 118207768879239)) (lf 133603213631667) (lf 123709622509781) (lf 139104597409980)) (node (node (lf 2214813719) (lf 15705071722) (lf 2214813719) (lf 2214813719)) (lf 4094124061) (lf 139103053766813) (lf 3277107))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (lf 3288670217) (lf 58829979623499) (lf 1630362445917470762)) (node (node (lf 720655664502898824) (lf 126454038577176) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524477583) (lf 63228026200147) (lf 112434676543674628493180980)) (node (node (lf 7969822190145161576584) (lf 15369355310) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622741) (lf 9150593986187843240136) (lf 3449251)) (node (node (lf 270365) (lf 133054732320846) (lf 270365) (lf 270365)) (lf 139100905971869) (lf 1843297) (lf 3350935))) (node (node (node (lf 10403045515) (lf 3539321) (lf 10403045515) (lf 10403045515)) (lf 58827831894059) (lf 129207314768011) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 123155772080156) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 7852433491) (lf 1990887)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (lf 12282388647) (lf 121510733439179) (lf 3293467)) (node (node (lf 123705863938193) (lf 126458467762266) (lf 123705863938193) (lf 123705863938193)) (lf 1663171) (lf 133606435250403) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 1482921) (lf 16241279077) (lf 1482921) (lf 1482921)) (lf 127007486189767) (lf 15638257863)) (node (node (lf 3154255887) (lf 100065222246416) (lf 3154255887) (lf 3154255887)) (lf 7315234859) (lf 1695823) (lf 132507057856689)) (node (node (lf 954862087250813074) (lf 1753251) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225475784723) (lf 14564384967) (lf 2072701)) (node (node (lf 121506572230797) (lf 13826023502) (lf 121506572230797) (lf 121506572230797)) (lf 103916399648923) (lf 68725987057741) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 7047159881) (lf 132506789404873)) (node (node (lf 113811198697607) (lf 85772107743256) (lf 113811198697607) (lf 113811198697607)) (lf 8707709976289488486540) (lf 7583948873) (lf 16443662547)) (node (node (lf 963870385950048390) (lf 16644333688) (lf 963870385950048390) (lf 963870385950048390)) (lf 8929061901273685835922) (lf 136904298930391) (lf 1139544861982818492)) (node (node (lf 1812127759) (lf 16241942642) (lf 1812127759) (lf 1812127759)) (lf 68723570860061) (lf 123709890863261) (lf 3408183))) (node (node (node (lf 900812294115631238) (lf 3359091) (lf 900812294115631238) (lf 900812294115631238)) (lf 11342766217) (lf 58829979607051) (lf 129758144512202)) (node (node (lf 792721505079361672) (lf 136349643374616) (lf 792721505079361672) (lf 792721505079361672)) (lf 792729753094504590) (lf 12470512450370236071954) (lf 139104664576181)) (node (node (lf 1946378251) (lf 133052584837166) (lf 1946378251) (lf 1946378251)) (lf 16443154581) (lf 9150593986187843141784) (lf 3383707)) (node (node (lf 6509830169) (lf 15034138720) (lf 6509830169) (lf 6509830169)) (lf 1135011022027194524) (lf 12986944728738600517664) (lf 3473729))) (node (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (lf 90068884478223274941366282) (lf 8634058123378647646346) (lf 132507057873069)) (node (node (lf 12013723795) (lf 128653330300956) (lf 12013723795) (lf 12013723795)) (lf 97318524526737) (lf 7852499029) (lf 1892535)) (node (node (lf 120409073868947) (lf 136351656640566) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 120960977617098) (lf 3359007)) (node (node (lf 123156108116112) (lf 136354072559706) (lf 123156108116112) (lf 123156108116112)) (lf 11953940565911115726914) (lf 827491) (lf 3457359)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 1876149) (lf 16912449637) (lf 1876149) (lf 1876149)) (lf 127008023109831) (lf 15503777959)) (node (node (lf 43433863536651) (lf 113259361976336) (lf 43433863536651) (lf 43433863536651)) (lf 7315365933) (lf 12322848423038629232654) (lf 16175169712)) (node (node (lf 1677910023) (lf 15033720928) (lf 1677910023) (lf 1677910023)) (lf 63225878437907) (lf 1777753) (lf 1711436585663037500)) (node (node (lf 121508719730837) (lf 15033172035) (lf 121508719730837) (lf 121508719730837)) (lf 103366643826858) (lf 123709890978005) (lf 3408175))) (node (node (node (lf 13355835527) (lf 3457387) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 138555109113976) (lf 127005875364007) (lf 127005875364007)) (lf 13490512009) (lf 132506789159081)) (node (node (lf 26939175854093) (lf 102264782405656) (lf 26939175854093) (lf 26939175854093)) (lf 26941189316623) (lf 7583948817) (lf 1099011914909499570)) (node (node (lf 84122774184073) (lf 102266258800686) (lf 84122774184073) (lf 84122774184073)) (lf 7852171315) (lf 136903762043033) (lf 3195139)) (node (node (lf 1288047087359016974) (lf 14362984526) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 8389107757) (lf 9298167940976811344076) (lf 3522871))) (node (node (node (lf 1812062219) (lf 3342709) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 129206509478091) (lf 1941613)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 120410953375891) (lf 9298276040563618513076)) (node (node (lf 3959644179) (lf 12214362166) (lf 3959644179) (lf 3959644179)) (lf 1396146124410372118) (lf 51133398278219) (lf 3178773)) (node (node (lf 2214830105) (lf 15705227370) (lf 2214830105) (lf 2214830105)) (lf 175925887369248) (lf 123709823844512) (lf 3178821))) (node (node (node (lf 9887797121270329483274) (lf 3359103) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102815948431499) (lf 7315497035) (lf 139104396091565)) (node (node (lf 14161436819) (lf 138548935098396) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 14832804051) (lf 66528306077785)) (node (node (lf 981886983818403986) (lf 113262180548666) (lf 981886983818403986) (lf 981886983818403986)) (lf 1116994424628641944) (lf 990912328639266970) (lf 3490079)) (node (node (lf 417827) (lf 126458870415456) (lf 417827) (lf 417827)) (lf 1745097) (lf 1876195) (lf 3277139)))) (node (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 56628003282983) (lf 133056342933606) (lf 56628003282983) (lf 56628003282983)) (lf 8486466154191170060422) (lf 62129454243913)) (node (node (lf 5301985295) (lf 9664503824) (lf 5301985295) (lf 5301985295)) (lf 11611234445) (lf 113813011087502) (lf 64329148555347)) (node (node (lf 10256632912558071889926) (lf 15436374118) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 102816485367955) (lf 66526963769417) (lf 139104664527037)) (node (node (lf 8117414157133615939732) (lf 1876163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816283967642) (lf 139103053766869) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322021408760414342) (lf 1044953874296258696) (lf 1925227)) (node (node (lf 88520417992841) (lf 119856968712216) (lf 88520417992841) (lf 88520417992841)) (lf 1360113478899384334) (lf 6510157841) (lf 66528306159669)) (node (node (lf 6789122479188201341064) (lf 14362722350) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058227) (lf 136904298930377) (lf 3293443)) (node (node (lf 1288081172219478030) (lf 15369617486) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 139100906021045) (lf 794719) (lf 3473723))) (node (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (lf 32438747504683) (lf 129206375243915) (lf 68726792478765)) (node (node (lf 3422773267) (lf 13087506460) (lf 3422773267) (lf 3422773267)) (lf 7583703087) (lf 8929206032956583854226) (lf 2040051)) (node (node (lf 6107389979) (lf 119858981978166) (lf 6107389979) (lf 6107389979)) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3375385)) (node (node (lf 2214797329) (lf 16913186940) (lf 2214797329) (lf 2214797329)) (lf 614467) (lf 1859683) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 129204361715851) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 10182981059645553156114) (lf 12215148598) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1080961229026328744) (lf 16443449557) (lf 206716307046488)) (node (node (lf 85837127663781805736280084) (lf 12483076154) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487963) (lf 53332555817037) (lf 3227941)) (node (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (lf 1876181) (lf 1892455) (lf 3277145))))) (node (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 1417379) (lf 15705350250) (lf 1417379) (lf 1417379)) (lf 12027628456416746422278) (lf 1612345298024710182)) (node (node (lf 1171471) (lf 9663963152) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 14832738445) (lf 7584194609)) (node (node (lf 117108525670547) (lf 13825064995) (lf 117108525670547) (lf 117108525670547)) (lf 32439284441139) (lf 9003002018649834406036) (lf 136905641238745)) (node (node (lf 86322065875085) (lf 133053390143546) (lf 86322065875085) (lf 86322065875085)) (lf 1414163272302936090) (lf 68725718605853) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 56628540137479) (lf 136355146301546) (lf 56628540137479) (lf 56628540137479)) (lf 729161) (lf 108807456308923179341512744)) (node (node (lf 113809185431687) (lf 133050571571216) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 7583948877) (lf 1666395641519816754)) (node (node (lf 118209782161559) (lf 16241279011) (lf 118209782161559) (lf 118209782161559)) (lf 133603213598867) (lf 136903762043093) (lf 139104597278908)) (node (node (lf 2214813711) (lf 16107044931) (lf 2214813711) (lf 2214813711)) (lf 8389107771) (lf 139103322218709) (lf 3309875))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 58829979639883) (lf 1630362445917274154)) (node (node (lf 792713258540826760) (lf 128653061865496) (lf 792713258540826760) (lf 792713258540826760)) (lf 96218744414351) (lf 63227623530515) (lf 112434676557187076642734132)) (node (node (lf 7969822190145161560200) (lf 126455514972206) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443187381) (lf 8265118743802991411352) (lf 3482023)) (node (node (lf 6509830173) (lf 136353267253326) (lf 6509830173) (lf 6509830173)) (lf 139100905906333) (lf 6510321753) (lf 3375425))) (node (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (lf 58827026554891) (lf 8634058124478226456770) (lf 110016824881924623227781164)) (node (node (lf 12013707411) (lf 10469810204) (lf 12013707411) (lf 12013707411)) (lf 7583703081) (lf 5704933397) (lf 1990871)) (node (node (lf 102814874558603) (lf 128655075131446) (lf 102814874558603) (lf 102814874558603)) (lf 828762948696850582) (lf 121510733439131) (lf 3391773)) (node (node (lf 123705863905425) (lf 128657491050586) (lf 123705863905425) (lf 123705863905425)) (lf 1728707) (lf 8634112179769926238370) (lf 3162443)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 1876137) (lf 16242221170) (lf 1876137) (lf 1876137)) (lf 113812943986823) (lf 15638257831)) (node (node (lf 5301739535) (lf 102264245534736) (lf 5301739535) (lf 5301739535)) (lf 4094042157) (lf 5302214727) (lf 16175169768)) (node (node (lf 954862087519248530) (lf 14630469667) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284424723) (lf 14430134471) (lf 68727329366109)) (node (node (lf 121506840682645) (lf 1753155) (lf 121506840682645) (lf 121506840682645)) (lf 103916399583387) (lf 53332555702301) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3359083) (lf 13355786375) (lf 13355786375)) (node (lf 96218610196615) (lf 138554572243056) (lf 96218610196615) (lf 96218610196615)) (lf 7047028745) (lf 132506789404841)) (node (node (lf 783705509597364358) (lf 10200834072) (lf 783705509597364358) (lf 783705509597364358)) (lf 1433647) (lf 5302198289) (lf 16443662515)) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 123709622509721) (lf 3129438)) (node (node (lf 6375563287) (lf 16643981379) (lf 6375563287) (lf 6375563287)) (lf 4094074909) (lf 139103322218653) (lf 3424567))) (node (node (node (lf 900812294652502150) (lf 3391859) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749927) (lf 99739700883462732043010058) (lf 129758144512170)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 96768768688270) (lf 120410953392339) (lf 139104933028053)) (node (node (lf 3959660571) (lf 136351119769646) (lf 3959660571) (lf 3959660571)) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3178765)) (node (node (lf 270353) (lf 1753189) (lf 270353) (lf 270353)) (lf 175925887369248) (lf 123709890961569) (lf 3506497))) (node (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (lf 90068884532266470469812234) (lf 1679437) (lf 139104127639757)) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 6241820693) (lf 1761463)) (node (node (lf 120409073868939) (lf 138550679928886) (lf 120409073868939) (lf 120409073868939)) (lf 136901614182553) (lf 990912328639266970) (lf 3408159)) (node (node (lf 1335331) (lf 138553095848026) (lf 1335331) (lf 1335331)) (lf 1646787) (lf 860261) (lf 3490127)))) (node (node (node (node (lf 873787397950750854) (lf 3539297) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1026919682631073954) (lf 16913309820) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 118211393151111) (lf 1044962122311188646)) (node (node (lf 3154239495) (lf 14362476560) (lf 3154239495) (lf 3154239495)) (lf 7315234829) (lf 113813078204559) (lf 16175136944)) (node (node (lf 3691192343) (lf 1876003) (lf 3691192343) (lf 3691192343)) (lf 92484965266054652776169490) (lf 66526963769429) (lf 1711436585662906428)) (node (node (lf 121508719730829) (lf 15033983072) (lf 121508719730829) (lf 121508719730829)) (lf 103366643826842) (lf 123709890977997) (lf 3440943))) (node (node (node (lf 11208417415) (lf 3539307) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 15638143177) (lf 9150666052579048063176)) (node (node (lf 3288473615) (lf 13087473688) (lf 3288473615) (lf 3288473615)) (lf 25841409253391) (lf 7584096333) (lf 2007157)) (node (node (lf 88520954929289) (lf 11677491246) (lf 88520954929289) (lf 88520954929289)) (lf 4094074901) (lf 136904298930389) (lf 3227907)) (node (node (lf 1288081172622163990) (lf 119860592590926) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 8389107741) (lf 8265136760400524181660) (lf 3359035))) (node (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (lf 15637881001) (lf 113813212455051) (lf 68727060930667)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 3288719405) (lf 133605361344659) (lf 9150688575524852891828)) (node (node (lf 6107127827) (lf 13087719478) (lf 6107127827) (lf 6107127827)) (lf 170427993702438) (lf 51133398278171) (lf 3277077)) (node (node (lf 53328528777241) (lf 16107880560) (lf 53328528777241) (lf 53328528777241)) (lf 21475229728) (lf 15101296800) (lf 3195205))) (node (node (node (lf 86321394720907) (lf 3383707) (lf 86321394720907) (lf 86321394720907)) (lf 129205167038635) (lf 761933) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 11677319203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 16443416787) (lf 1693419988130267224)) (node (node (lf 981886983818403978) (lf 14362820666) (lf 981886983818403978) (lf 981886983818403978)) (lf 1116994424494424216) (lf 120410617757850) (lf 3522847)) (node (node (lf 811043) (lf 128657893703776) (lf 811043) (lf 811043)) (lf 1876169) (lf 1908965) (lf 3293523)))) (node (node (node (node (lf 1543626759) (lf 3359079) (lf 1543626759) (lf 1543626759)) (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 1646665) (lf 66527500755017)) (node (node (lf 81605370723237347941498886) (lf 15369109520) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218155) (lf 13893189774) (lf 64329148555315)) (node (node (lf 100615582834835) (lf 15704342563) (lf 100615582834835) (lf 100615582834835)) (lf 133603213615283) (lf 53332287234073) (lf 139104664395965)) (node (node (lf 8117414157133615939724) (lf 15435874371) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 121510733455517) (lf 3244337))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 84122371432583) (lf 84122371432583)) (lf 1384489) (lf 1663051) (lf 59930565173323)) (node (node (lf 97317584773263) (lf 123155503644696) (lf 97317584773263) (lf 97317584773263)) (lf 1360112928808026126) (lf 7584096273) (lf 68727329415221)) (node (node (lf 7969714099905612644488) (lf 119858445107246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170901) (lf 123709622395033) (lf 3326211)) (node (node (lf 1318945) (lf 126457662455886) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 6376087631) (lf 3506491))) (node (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (lf 58827026571307) (lf 129207314800843) (lf 59930564993069)) (node (node (lf 5570256915) (lf 113260167282716) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 1744981) (lf 2040039)) (node (node (lf 50031738707979) (lf 123157516910646) (lf 50031738707979) (lf 50031738707979)) (lf 12416639155) (lf 12765570287955625000986) (lf 3490073)) (node (node (lf 6509830169) (lf 123159932829786) (lf 6509830169) (lf 6509830169)) (lf 680003) (lf 63229100089443) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022219) (lf 14832738507) (lf 9298240007367613317292)) (node (node (lf 86321931657363) (lf 12482723875) (lf 86321931657363) (lf 86321931657363)) (lf 1080961229026328720) (lf 14564368533) (lf 16712114409)) (node (node (lf 85837127663781805736280076) (lf 15369453626) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064422427) (lf 68725987057755) (lf 3260709)) (node (node (lf 1859747) (lf 138553498501216) (lf 1859747) (lf 1859747)) (lf 1026937276964864194) (lf 57731273482279) (lf 3342681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28de17482dd1115 0x27f451cc4b1138d 0xf843004a3b945a 0x7dc3014a3d87b6) (w 0x21dc40f4a3f83e2 0x1db643b876c903f 0x290e0db8a418f8e 0x127a522c85f0f2d)) (q (w 0x186c4fe4a4780ce 0x21dc3e34a4993ea 0x293652083d49497 0x28b44fc85211191) (w 0x29460ae81b6949f 0x27b44c485bb03a6 0x2956054849e94a7 0xf5c3e8c74b0fa1))) (q (q (w 0xf5c3a487ce94af 0x5241cb4a598eea 0x297642f885c94b7 0xf5c37c8a5f8f96) (w 0x217442f884494c3 0x298e17483d6908b 0xffa532c15d12f5 0x21dc3c94a678a66)) (q (w 0x217442f881094d3 0x29b630d86f694d7 0x29be3a688750e5d 0x1bea538c87710b1) (w 0x21d242ec74510ba 0x1cbc4068a7390ee 0x180440f885894eb 0x1eda53bc61b14da)))) (q (q (q (w 0x12fc4504a7990ee 0x202c3c04a7b9436 0x29f61f682030fba 0x181c53fc7471045) (w 0x29ce53988589503 0x2a165368a838e5e 0x1e4a543c8590df1 0x29c43d547939496)) (q (w 0x2a2622f856c94e3 0x1932545c27b0729 0x1262546c3e507d2 0x105424c4a8f8802) (w 0x2a4e20b84989523 0x127a54ac8771085 0x11842b98a9780ca 0x2a6e22a849e9533))) (q (q (w 0x12823bbc74b0eed 0x9ec1694a9d814e 0x2a8611182b8953f 0xf5a551c25b0731) (w 0x21fc3974aa585ba 0x2a9e3ba874910ff 0x1dce3cc88490ee5 0x1282554c3a511dd)) (q (w 0xe944714aab8802 0x21c5554aad87a6 0x2abe0ae81b89557 0x17044ef4ab183a6) (w 0x99415d4ab38b7a 0x74c0e7889a956b 0x7f41938016956f 0x272c20a89e49573))))) (q (q (q (q (w 0x1e8e43387a29577 0x2af621986110c75 0x13a55fc3a707a1 0x2114345404f805a) (w 0x195c30d88458dfa 0x2b0e3b981b89583 0x6ea52dc39f14b5 0x1c92562c1cd022e)) (q (w 0x1f1a563c29b053e 0x19a43474ac994f2 0x2b36334864c9597 0x2b3e3ab88410fb5) (w 0x2b46436886f101d 0xe5a569c5410bb1 0x243400b4ad58786 0x1d344354ad79322))) (q (q (w 0x2b6e1b5813c95b3 0x1f3c409c8151025 0x1fb642487ec95bb 0x1eba3f7c8150fdd) (w 0x21bc3e44adf8e8a 0x2b8e1ea8ae190da 0x2b960b28169002d 0x2034400c8771001)) (q (w 0x2ba63a487be95cf 0x20123dcc86f0f71 0x244400b4ae995d2 0x26cc00b49119326) (w 0x265c00b4aeb9262 0x240400b4aed922a 0x2b3c07d490192e6 0x21ec3974acf87da)))) (q (q (q (w 0x2bbe2d585d690f7 0x176429f853907fe 0x16ac2d383fe95e3 0x1684229857295e7) (w 0x299e2948a6695eb 0x1e6257bc5990bad 0x1f3415e8af98e8e 0x5dc006817495f7)) (q (w 0x4400a817082eb 0x2bf62e189b482ef 0x2bfe1f283e70ad9 0xd6a580c8770f55) (w 0x27f44af86fb14e2 0x2c0e58087c694e3 0x21a43eb4b0586b6 0x2c1e29183ed0ff6))) (q (q (w 0x2c262fc85fb0e45 0x4b2585cadf0ee1 0x23f400b4b0d81d6 0x212443e48fd92ae) (w 0x1e663978799161f 0x1d2c3cd4b11857a 0xffa589c2bd0f37 0x21bc4364b158b42)) (q (w 0x1d263a48774962f 0x1dfc18c873b0f49 0x274448682168e77 0x24363ea83ec8eeb) (w 0x2c662fc85fb0e49 0x24c650b8931042d 0x1d0610187410f05 0xb2a3c1cadd07a9)))))) (q (q (q (q (q (w 0x2c141ec4add84f6 0x1ee43d643d992be 0x2c762f2864e9637 0x6d258fc86f1005) (w 0x10542504b219616 0x2c9620584a09647 0x2c9e4eb862b13a5 0x2bca522ca450f5d)) (q (w 0x6540874b298c5a 0x2ba595c3490a06 0x2cb6250849900d2 0xffa597c3e30839) (w 0x175c24c83e508fe 0x2cce2e1893a9663 0x15b259ac5c11395 0xe9447a4b3788c2))) (q (q (w 0x292c43a4b39874e 0xedc43ac72f07aa 0x23c41d289869677 0x23541db8950967b) (w 0x2d062e089ec967f 0x271a5a1c61b0c09 0x29640dd4b458b86 0x23e449c8016968f)) (q (w 0x140c0c5810e91f3 0x242400b450381ca 0x16f44e64909931a 0x2d2e2de89f49693) (w 0x27ec5a6c5df13ed 0x16f44f94b4f8b7a 0x2d4e2de891496a3 0x2d56472815113bd)))) (q (q (q (w 0x2ac5abc279059d 0xaf43b981ba96b3 0x8ee0fc823a8ee7 0x2d6e4c0814f11d5) (w 0x1a5a5aecaa70375 0x1d1c4234b5f886e 0x27fc2c389de96c3 0x21dc4174b6391ca)) (q (w 0x12825b3c85916cb 0x186434b4b698832 0x1d343db838696d7 0xdd410683728f6f) (w 0xdd616d83d686e7 0x2bee16d8afb07ad 0x2db621f84c30aed 0x10045b7c4c30a25))) (q (q (w 0x2dce34b89f896e3 0xe541cc80f10655 0x2dde42f885096eb 0xc441c286a70f76) (w 0x29245b94b79875a 0x1d3442c86f90c32 0x27d42ef86a7109a 0x27f44ff86b913ee)) (q (w 0x2dee28a851296e7 0x19143458a95105d 0x2df65b386f8952b 0x27f432b8a490c8a) (w 0x21de43b884c96ff 0x1a425c0c6550d29 0x95c34b4b838caa 0x2e1e20b84a0970b))))) (q (q (q (q (w 0x20be1e98a4b105d 0x292e105821106e1 0x2e261f183e70a25 0x2e2e1f183e50931) (w 0x1c5c5c6cae107a5 0x2bee1118afa971f 0x114c24b8a670a25 0x2e4626a81210aee)) (q (w 0x190c5c9cb6510d5 0x2c9659283fe972b 0x2e5e427886f0f59 0xc443538b9986ae) (w 0x126428785769737 0x1c5c56c884c973b 0x2b6618883ad0d4e 0x1bf25cfc2570879))) (q (q (w 0x12fc4eb4ba190b2 0x275c3738a2a9747 0x2e9e2fc867c974b 0x2ea637586e71439) (w 0x2ea44e986e513b1 0x2eae01c84a09753 0x2eb619d8343072d 0xe125d7cb1710b5)) (q (w 0xd5a5d8c3d31592 0xc4413282bf148a 0x2ece14d8282948b 0x2eca5dac397073a) (w 0x2ece1cb839d00ce 0x1de45dbc8670e61 0x99c5dcc2030006 0x186437c4bbb84be)))) (q (q (q (w 0x226c0e18afa977b 0x26e44728aed014e 0x2acc2e1816b02da 0x29144bd8bb300ca) (w 0xabc043891513f6 0x1aec37d4915860a 0x24562de8914948b 0x24545dfc5bd13ed)) (q (w 0x2f0629086fa922b 0x24545e1c6e71691 0x2dcc37089cc922b 0x2f0c4fd4b738bfa) (w 0x1e5c15e82d516e6 0x24541ab87af0e8a 0xe5a48ac5bd010e 0x21ac0768717073e))) (q (q (w 0x1eac28a874d0a26 0x125c08b835b14e2 0x15c42bb88bf0af2 0x265c1a8816d1722) (w 0x27ec37089fd0d72 0x13542e189b90dce 0x29c6437884e8f57 0x2bb43d58b9b12f5)) (q (w 0x1ae44dc80ad0156 0x25044fe89fb0b86 0x1b9c5a785bd13fe 0x2d245598b510dc2) (w 0x2e5c1ac47ab922a 0x1a544fc49158d4e 0xb0c14d8b7f0cfa 0x25ec1cb839d04b6))))))) (q (q (q (q (q (q (w 0x45c48a83050622 0x2e442bb88bf08a6 0x27dc4cb8b510bfa 0x27fc37089fd0d72) (w 0x2b457684d513f6 0x25042e189b90156 0x2acc3738b4f0b7a 0x24563d582231692)) (q (w 0x5b44728b7912f5 0x2bb448a814915ca 0x1ae44dc80ad0156 0x25044fe89fb0b86) (w 0x2d3c2de899713fe 0x2acc5a986e10dce 0x1eae3d582231692 0x24565a486eb1695))) (q (q (w 0x24525b9c2d50d29 0x99415f47ab8f56 0x257c3778b48922b 0x1a3a3d5c7ab0b7a) (w 0x1bac4ed4b798caa 0x274a5cbca1f16ff 0x2e5c5cdc6df0dc2 0x2f1631986969787)) (q (w 0x2f1e36e86e113b1 0x28c45e4c6e713b5 0x1ba44ec4bcb978e 0x25aa5e7c95b179b) (w 0x2f3e5e786ef0dce 0x2f4615d879307a9 0x1cc639987310005 0x1282399c461093d)))) (q (q (q (w 0x1ae43544bd38076 0x2f5e14c828497ab 0xb4a5ecc86f0f29 0x2f5c1684bdb97a6) (w 0x7ec1694bdd85a6 0xe1a5eecbdd03f2 0x2b261d383d31592 0x2f7e4c48265129d)) (q (w 0x1c5c5c9cb930c91 0xe5c1ce839f04b6 0x19241cf8aa297c3 0x1d1443588330e2e) (w 0x1a9c42688510e9a 0x15e421f8be1060a 0x1282551c5710aee 0x145437d4be18a1e))) (q (q (w 0x170c5c389b897c7 0x2a8c0b6816f15da 0x27ec37089fd0d72 0x170c4dc8be10dce) (w 0x105c01b85129547 0x2504572816917ba 0xe241d6826511ca 0x27dc4cb8149070a)) (q (w 0x1b9c4fd897b0622 0x1c5a5f2c6ef12be 0x2f9e2b88579074e 0x2f925f4c4530945) (w 0x21ac3dd8be717c6 0x21443a6874510b2 0x25ec18886a7109a 0x170c4dc8be11546))))) (q (q (q (q (w 0x257c4fe89fb0d72 0x1bbc3d589ff13ee 0x2d3c5a98ab30dc2 0x2d243758b4b0dce) (w 0xc441c4474d8b7a 0x213611182be8f57 0x1eac3a5c74b0f81 0x1ae438b47c190e6)) (q (w 0x26d437089c690a3 0x2f8e11186069547 0x2f960ff85f50bd1 0x2f9e035806d0ca5) (w 0x1b9c4fe86b913f5 0x1f043894beb8dc2 0x15b40b6857912f6 0x52420b850f15da))) (q (q (w 0x1bbc4af89ff17d6 0x194c12d8be713f6 0x26e422f864d0caa 0x1b9c5f28ab30b86) (w 0x2d2437585bd132e 0x26e422f84990e9a 0x2acc2de874d0b86 0x2e7622f8b9c8f83)) (q (w 0x2e745f5c5c31371 0x16f43a68ab30f82 0x19c03486528e9b 0x1d363a68b488f83) (w 0x2e825cec4bf1385 0x186c37e4ba18c36 0x2fbe334864e97db 0x2faa3a3c7470f99)))) (q (q (q (w 0x2acc22f8beb8b7a 0x2fce35b872297e3 0x2fd610c825b05a5 0x211a5fbc3a51761) (w 0x1c9a3a3c3d70e8e 0x1c8a423c6b7073e 0x127c4da4bf98cd2 0x2ff62de88be97f7)) (q (w 0x1aaa5ffc5bd12bd 0x12fc44b4c018622 0x1b7c36e85e89807 0x1ba437685e8980b) (w 0x7fc1f485e8980f 0x2c562ce8b149813 0x13542bb4c0b8ada 0x16741ff4c0d82da))) (q (q (w 0x143c205866f0ada 0x3024251864d07c6 0x2d445f586eb0dce 0x2acc5f8874d1692) (w 0x2d245498bea981f 0x16f45764a9397e2 0x304e20584989823 0x15b42ce8c1587fe)) (q (w 0x2a4c608801509aa 0x194c32680670cde 0x2fac37586e71812 0x2acc6078b4916a2) (w 0x2b1a549c74d17e2 0xa145f8c2110dae 0x15dc2b6816d0b3a 0x303e27e86d69813)))))) (q (q (q (q (q (w 0xa142898211158e 0x1b9c370816d01d6 0x19ec3924ac789aa 0x144c07b8b5f0716) (w 0x192455b882e982f 0x2d3c1cf85bd13ee 0x1b9c54986eb1696 0x1b5c60b482f9692)) (q (w 0xe5c07680e7063a 0xa0c05482c3105e 0x16741ff8bf1050a 0x114c24b8ac70ae2) (w 0x1d3412d8c09087e 0x2fac5a98b511526 0x135400a86e70dc2 0xf62417cb491566))) (q (q (w 0x250408b81c10446 0x16f41ecc95f11ca 0x1bbc05780cd05aa 0x10e41cf86eb1696) (w 0x125c1ce80ed0a26 0xf04042859d07fe 0x1d342d281eb08a6 0x2d4400a8b9117fa)) (q (w 0x15c4417839917d6 0x2d2460884d502da 0x2c0c1ac4ac79566 0x45c60bc3d31813) (w 0x2a42de895f156e 0x2ff4182839f158e 0x5b45c8839d0732 0x2d2400a86ef16a2)))) (q (q (q (w 0x2fac5598c11105e 0x16945728570905f 0x45c5908358958f 0x299c090851295cb) (w 0x53c5724b21802a 0x25ec47281c10622 0x2e462de895f13f6 0x125c4178b2117fa)) (q (w 0x1bbc5f58b5108a6 0x135456380870dce 0x2d4c60880151692 0x3052417c74d1566) (w 0x20bc2b6859d0b42 0x1d34608801509aa 0x2fac5a88ab31692 0xcf41418398905f))) (q (q (w 0x2e445da832b0422 0x2a4c3a685690b4a 0x1b9c3778b531566 0xd043934ac79692) (w 0xf625bac39516ea 0x16f44a0889b05b6 0x2fac05680a7073e 0x2dd414f828287b3)) (q (w 0x2a4c0b583d90e52 0x2d2c37386ef16a6 0x2ff456385710dd6 0x105c24c845314ce) (w 0x2b43a68b510016 0x21c417800717d6 0xf665598b490a16 0x27ec4bd831115c9))))) (q (q (q (q (w 0x226a572c5bd12be 0xf642de8ae50392 0x2ff456385710292 0x142c24c845314ce) (w 0x1b9c3778b511566 0x105c0058007010e 0x20bc05680a71692 0x2f6442743d997d6)) (q (w 0xc4413286ab109a 0x257c4fd897b1282 0x2b1e5a785bd13ee 0x2b961118b990d55) (w 0x8fc1de83c1042d 0x2e4612d8bbb072a 0x1a945ccc65517e5 0x20c4427864517b3))) (q (q (w 0x2e4442687950e86 0xc241898bb30ace 0x27ec4a08ae5060a 0x26544f889f712be) (w 0x2acc3a685bd1226 0x645a78b5316a2 0xf6428984c3158e 0x20bc0568031082e)) (q (w 0x1bac5a5808717d6 0x2a4c5a486ef0dce 0x1d0e5f8828287b3 0xe64417c3bd0655) (w 0x15dc2618ac71766 0x19403380ab00d2 0x1d3404383d9001a 0x2fac5a98ab31526)))) (q (q (q (w 0x1bac5a586e70dde 0x20bc5ba43d99692 0x15ac2b28bb50e86 0x135426784a308c2) (w 0x1b9c37086ef0a1e 0x213e2ce8b24905f 0x15dc2b8899587ca 0x16f44a04ac795ea)) (q (w 0x5b45c38c1095cb 0x2fac1ec882f158e 0x2d245598b5116a6 0x1c9a563c74d1526) (w 0x5b42b84b258d6e 0xffc608859d16eb 0x1284229840b082e 0x2acc5a4874d093e))) (q (q (w 0x2e461ec8beb16a2 0x5bc5d9c4610aed 0x2a4c3a6882f158e 0x2d4c5a88ab31692) (w 0x2cda417c3d917d6 0x128c287840b162a 0x2c52563c01108c2 0x128c2b683e30816)) (q (w 0x2c6e58d8382976b 0xf645da84531329 0x2acc3a68b4916a2 0x212441a499597d6) (w 0x1eac32487bd106b 0x16f44fd897b04ca 0x10fc4ca85710292 0x2d44559874d176a)))))))) (q (q (q (q (q (q (q (w 0x1bac5a58b4f17d6 0x1bbc5ff83d90dce 0x2b945498bbf1692 0x2fac1ec8be1105e) (w 0xd2c39147bd9692 0xa94167482f8e52 0xa841674849853e 0x212439489958536)) (q (w 0x2d2e12482ce95cb 0x105c5ee8285047a 0x2d4c57284a11722 0xf9456386eb0dde) (w 0x2fac1ec87bd17c2 0x2a4c5a48ab316a2 0xf94229884f0e9a 0x2acc5a88beb07b2))) (q (q (w 0x2ed23dec74d1692 0xf643de84a30a1e 0x2d245598b5117d6 0xc441c243d98e9a) (w 0x1ef643788308e9b 0x20c632a86b70e49 0x2f2a427c4f709b5 0x1a3a549cbc30bbe)) (q (w 0x1ebc1ab4ab38c5a 0xb5434b47458e8a 0x2b1e28087288f5f 0x2d261f283e70aed) (w 0x1fce3ea88670fe5 0x1f9a5a7c3ed0996 0xfb422787d510ce 0x2d4635c89c88fcf)))) (q (q (q (w 0x15da5a9c5990ba1 0xb6c4524b9188be 0xabc16e8bb59296 0x2ed651b8bb4977f) (w 0x17425f0c6570e31 0x13d42e84beb89e6 0x217c4104bf189e6 0x217e2cb83fe9043)) (q (w 0xffa5f9c5970ad9 0xec24d4bfd89f6 0x8441814bff8066 0x1a5412a863a9823) (w 0x14ac1ff4c158d1e 0x14f41ff4c198a4a 0x159460c85129837 0x30642e84c1d88fe))) (q (q (w 0x30862ca885e983f 0xbfa589cb1310c9 0x190a17fc3010416 0x2c04421430197b2) (w 0x308e35b86f897b3 0x191a5cacb950e31 0x2c4c5f64c25906a 0x2edc3ea4b138446)) (q (w 0x2ee23eac3ed0006 0x5a5dbc307061e 0x152c2ec4205840a 0xe72613c3f307f2) (w 0xe7c3944c29864a 0x30b627e87229857 0x2382617c22313a5 0x179a618c9cb02a6))))) (q (q (q (q (w 0x1241ff45e78bea 0x1e0c2e64049841e 0x30ce22f84988f07 0xf5a61ac5990e4d) (w 0x80a61bc3591606 0x1f1c1e9473b8e76 0x15dc23f85709873 0x3c41c681709877)) (q (w 0x30fe437876e987b 0x29ce3978a730df5 0x29d42e64c418d72 0x311658f88789887) (w 0x15fc623c72f0aba 0x1bac2f44c498b76 0x11243ea45e98dce 0xedc61c44418882))) (q (q (w 0x1b42354449838a 0x6ea625c5710ada 0xf4a626c3591616 0x1ac436b4c4f876e) (w 0x121433e4c518682 0x19241c086aa8cfb 0x314e32b86428703 0x200a62ac62b0d2d)) (q (w 0x5742b08a51187e 0x14fc29c83fe9007 0x315e16a8b6a987f 0x306a62cc3d70dfa) (w 0x5442b04c1b8a6e 0x19f262ec44718b7 0x317e34b868f054a 0x31861a0834b0729)))) (q (q (q (w 0x1582631c14f036d 0x2d2c1694c658afe 0x2a5e0368a969697 0x2b9e2af8ae70b99) (w 0x24d2633c1bf07a5 0x2a9c0db4c69872e 0x31b61cf839898d7 0x31be0db8b0b06b1)) (q (w 0x1272638c08f16b9 0x12c44a5449d810e 0x1f7c25583ec98e7 0x31de124823a98eb) (w 0x294263cc5150bb5 0x21e43974c7b954e 0x31f62c88c4290f3 0x254463fc3c311a9))) (q (q (w 0x21e2640c57f0b02 0x1c4c436c86d10de 0x32162bf8c429907 0x208a3efc7df07d9) (w 0x1804411c72f161e 0x1c62587c94b0c36 0x79c2ec4ae195c2 0x32263a58880990f)) (q (w 0x1ed2645c72f0712 0xd6444087b58fa6 0x77c6214c8d8e5e 0x127c01a8498991f) (w 0x324e0df85d69923 0x24f264ac5150ba1 0x324420e4c978dce 0x14b42e8441d8932)))))) (q (q (q (q (q (w 0x326e24285d09933 0x22c264ec4b51115 0x186c3004c9f83ce 0x1f663ec83ec9943) (w 0x328e12d843f0ca1 0x2fca652c15d0711 0x5742b04bf388b2 0x1f763ee83ec994f)) (q (w 0x1cba654c1d507a5 0x90c314487d90fa 0x24d2121c6010c0e 0x31fe0ae815118fe) (w 0x1a3a3f9c7f307d9 0x20544024cab8c32 0x32b60b78576900b 0x252a644cc890e5d))) (q (q (w 0x2c3c4a34caf950a 0x32be6578946961f 0x11a2658c1d31885 0x32ce327864d00de) (w 0x254265acc890709 0x31142af4cb78e46 0x13ec2ec4c458e5e 0x18643484cb98bae)) (q (w 0x32f604781b89977 0x13a5f2c3e917c9 0x7fc2f3404f849a 0x8e60fc82388bcf) (w 0x1b5a26cc3e709b1 0x17ec36c46d78bf6 0x17ae0ff85ea8db3 0x1372195c1fd0655)))) (q (q (q (w 0x7ec14044dd87ce 0xa160fd82848503 0x11a2141c1fb0505 0xf9c26d446987ca) (w 0x8f60fc823c89b7 0x2af2196c1fd0659 0xf8c20d4abd8bee 0x1b562fd86d48837)) (q (w 0x1b6a194c1fd0651 0xf9423646db8bf6 0x19ee2fc867a88db 0x119a235c3e508d5) (w 0x17dc31c446787ca 0x18de2fb86368c73 0x19e233fc5f90cfd 0x17dc31d46798bf2))) (q (q (w 0x213e1f3884e8c77 0x3012607c5fb181d 0x7ec5eb4c0583fe 0x301e0ff8c0697af) (w 0x17a2628c5fb18a1 0x7cc13645e983fe 0x189e2f7862684db 0x1022362c5f30d89)) (q (w 0xf74228440987b6 0x113e1ee844e88a3 0x18a2137c1f304dd 0x17cc36346298bde) (w 0xc660fa83188d8f 0x199a18bc1f5062d 0x17c433246678be2 0x132e1ef84ca8ccb))))) (q (q (q (q (w 0x9aa266c3df0999 0x7c4115426b83e6 0x8a60f882288457 0x1782203c3db080d) (w 0x7dc2f145e183ee 0x2b162de8ac48bc7 0x3192528c5c114a1 0x16f45584c658b76)) (q (w 0x2eee0f98bba9563 0x3072220c3dd0881 0x16ec6424c1d87ca 0x2b9e2dd8ae6990b) (w 0x1d0a65fc3f31661 0x1cf4001474383f6 0x1cfe39f80028e7b 0xa39ac7350005))) (q (q (w 0x1ce400147378e6e 0x1ce63bc82028007 0x80a3bcc77b0405 0x1dfc101477b8efa) (w 0x80e3c082028efb 0xfb23bfc7d707d9 0x220439743ed8fb6 0x1d9e43787668e5f)) (q (w 0x1da23afc8150ebd 0x1f4c3b04769902a 0x1dae3e9876a8ec3 0x1f823c0c8671031) (w 0x219c3ac47d390ce 0x1e1643387848eb3 0x1fa23c5c8670f15 0x21a439a47d790d2)))) (q (q (q (w 0x1de643487788e6b 0x1cda3bfc8690efd 0x215c3bd473790ae 0x1f6642b87d88ef7) (w 0x1df2001c8410005 0x21041f6477d9082 0x1d96405876487db 0x1cf23edc80b0fed)) (q (w 0x202c3ee473d9016 0x1e263e287888fbb 0x1ea23c8c7c50f21 0x1f1439f47a98f8a) (w 0x7e60fc80168e7f 0x5a104c209002d 0x7bc00b41ff83fe 0x7ee0fd801683df))) (q (q (w 0x5a0fec1fd002d 0x246400b4207840e 0x1f8648e80168f8b 0x5a3f4c929002d) (w 0x234c00b47f7924a 0x205649680169017 0x5a40cc921002d 0x2410b40179112)) (q (w 0x3e00782168013 0x85a009c013042d 0xf842f04217920a 0x178e1f085e28bc3) (w 0x178a2f0c5ed0bc1 0xfa42f345e38bda 0x17ae2fa85ea9083 0x301242bc24f1579))))))) (q (q (q (q (q (q (w 0xfa4603486787d2 0x21be27b8c5090d3 0x7fa2f4c3e90bd1 0x240c0f741ff87d2) (w 0x1f164cd87c483df 0x1f8210bc99d042d 0x26b43f447e19342 0x1fde4d487f68fd3)) (q (w 0x2052405c8dd1015 0x269440c48159362 0x5e44980169033 0x32fa401c5c11005) (w 0x1ee41c2488187f6 0x234e31d86969113 0x240e5d382a50416 0x29bc5434905982a))) (q (q (w 0x3c00481fc9233 0x24862bc85d6923b 0x2542492c5c1127d 0xe941e9492995de) (w 0x266e58f8878925b 0x1a524cec447188d 0x16ac2e84abd890a 0x187c3108a7c95df)) (q (w 0x301e0358282980b 0xe741cb829b0505 0x32fe00680f318a3 0x1e9a660ca6f0f8d) (w 0x114c20e47a78e7a 0x2226444876e9987 0x11b2662c6731829 0x128424c8cc780d2)))) (q (q (q (w 0x1a5c1528ba69993 0x20d443e4ccb8d1e 0x33364a4894b18a6 0x127a667c3b50e81) (w 0x2cfc1ea4cd1887e 0x161c62e4cd3946e 0x335e07784d899ab 0x16b466cc1e50bad)) (q (w 0x3376033828299b7 0xf5a66fc2470e81 0x297c37e4ce19982 0x2447c4ce387ae) (w 0x6e2672c00f0026 0x13242204ce7810e 0x33ae436871699d3 0x254435c8ced967e))) (q (q (w 0x33c63e883d299df 0x16a42bc85c119dd 0x325c4a68595127e 0x24e44a283ff0b4e) (w 0x33ce32a8c8299df 0x24f2677ccef129d 0x33be6778cf58dc2 0x1c4a67bccc107a5)) (q (w 0x2c5c2ae86a50c7e 0x1459784a08c7f 0x33ee2368cf980d2 0x13dc3934cfd883a) (w 0x31be1888c6e99ff 0x161c1db8ae30e2d 0xf0c3934ae38d72 0x340e14f867e9a03))))) (q (q (q (q (w 0x313a682c64d0ca6 0x34264398d078fa2 0x161c685c3b70e2e 0x7e2686c1bf0d72) (w 0xe7c67b4d0f8066 0x344e4a887271a23 0xa5433287dd1079 0x1de441486269a2b)) (q (w 0x344e6208d129053 0x177c5368b6718a5 0x324447c4a6d8d72 0x50a5b3c56b152e) (w 0x49447c4d17809a 0x149449e4d199642 0x24e44a283ff0ba2 0x198453e4cef99de))) (q (q (w 0x5242b84d1b8cc6 0x347e36787229a3b 0x3412690c43f0ad9 0x19b43484d0588be) (w 0x5442c3855e9a47 0x1adc35c8cb69a4b 0x6fc51b83d6996f 0x349e1a58728946f)) (q (w 0x28da694c34b0dad 0x23543e88a3783ca 0x2542695cd0d0e5e 0xb545714aef95de) (w 0x12142d6869511aa 0x6fc695894b0ba2 0x2534677894f0bb2 0x24fc6778aef192e)))) (q (q (q (w 0x2bbe182839695c7 0x3940864d2b8292 0x29b2696c1a3033e 0x19344a58949088e) (w 0x1bac2f48947182a 0x2514242847f127a 0x253c6778c97129a 0x33bc49485150bae)) (q (w 0x24a6571893f1276 0x2b8e3918d290e51 0x199a694c47f0c99 0x1924697c643051a) (w 0x33964a28ce49a63 0x1332699c1db0f05 0x32043944d358fe6 0x325c4a64c818af2))) (q (q (w 0x253c65b8a729a6f 0x1a745394cb78af2 0x13143ec883b1a62 0x21e43de8447133a) (w 0x111c2ef86429a73 0x195433489491a77 0x1bac65b89471a7b 0x1ef4258894b127a)) (q (w 0x32de49d894110f2 0x19a434786190df9 0x12ac2528d391292 0x24dc4a1887b14ba) (w 0x253c258894b12a2 0x24ec4a08d37196e 0x1f9265bc951127e 0x16cc1ff4d3f8e7e)))))) (q (q (q (q (q (w 0xb541eb4d418b62 0x172c6a2c6951a87 0x251c258894b1a7a 0x21e43e887bd0dd6) (w 0x24f449f893b0e5e 0x250465b89511a6e 0x34f63a0883e996f 0x1adc46a83c50e49)) (q (w 0x186467286f703b6 0x1a5434782f905ee 0x310c52e84b31116 0x30b2672c95110f6) (w 0x1bac4a34c2d89f6 0x35266168ae29a8f 0x34e26a5c3810ac5 0xf4a69cc4ab094a))) (q (q (w 0x195c3894d4d83be 0x354612082029a9f 0x19926a9c6691a89 0x35563898717052a) (w 0x20ec6a989510d72 0x250c0e984a50fb2 0x1cbc3e8894b126e 0x145c28e8879162e)) (q (w 0x19926abc949129e 0x129468a4d599076 0x34c268ac7130e2e 0x1ef437589470bbe) (w 0x1bac60a4d3190f2 0x19545de868e9ab7 0x252c69886b90e26 0x21e458b887b14ba)))) (q (q (q (w 0x1f6441d894f088e 0x147428b8d57094a 0x12c449b8943127a 0x19a46724bbd929e) (w 0x18645bc4ce592a2 0x1ae437b871316f3 0x2c5c43d8a5d19ca 0x310469c4ce590f2)) (q (w 0x250c5de8ce51292 0x12c44a5894f126e 0x17142468cb6977b 0x2ef65de857f0aa2) (w 0x34da65bc4330d1d 0x17943264bbd977a 0x3396373894c8bcb 0x1c8c35b8cab0ded))) (q (q (w 0x12042354cab929e 0x1f6440485929a63 0x1a9407084ca8b27 0x116432648098d4e) (w 0x120c0624d398cd6 0x1b9c620894c9aaf 0x6e26aec93d129e 0x164c0a481db0922)) (q (w 0x1aec21f84430ae6 0x251c2ef86a50c86 0x133c1ff841f0dd6 0x19cc4a48c4b0986) (w 0x24e465586550cd2 0x123449b8943128a 0x1ddc49e8579129e 0x21ec52e8b770e5e))))) (q (q (q (q (w 0x35744a888790f7a 0x33946398bbd127e 0x11cc3214cab927a 0x171c655447388fa) (w 0x3552672ccb11957 0x34526aac7dd107a 0x147449b89430c7a 0x345635c86810a2e)) (q (w 0x196c6aec7f31011 0x1c4c68a89490bbe 0x21ec43c8b77162e 0x253435c86eb128e) (w 0x145c28e89371286 0x2ef449e8cab0dce 0xa02655c94f19ca 0x15c4394838f0536))) (q (q (w 0x32dc68c85129a2b 0x251449c8d15162a 0x133c2b28ae29a2b 0x193c22c84651a2a) (w 0x19a43758be50c9a 0x110c32f86429a2b 0x12941f644438e72 0x24dc4a188090fea)) (q (w 0x110e221890c9a33 0x23e418980510e61 0x4440908125191a 0x2b8a6afc8f7126e) (w 0x190c1ce86550ace 0x24d4028844b0e86 0xc1418983110e62 0x144c26184cf0d56)))) (q (q (q (w 0x101410f84431abe 0x1af430086030802 0x1bbc4998d190dea 0x1ef437589470bbe) (w 0x21ec43c882116ee 0x25144a68d151292 0x145447b89371286 0x22c449e85170a3a)) (q (w 0x24fc4a78ce50a42 0x1b9c6558951177a 0x1ae46a74443927a 0x110e2218c728e87) (w 0xa0a5dec3410dad 0xe5a639c39d0782 0xe5a358c7270d62 0xe946994cab82d6))) (q (q (w 0x346619e832a99cb 0x2b2a699c39d0732 0x59c1cc4d4f886e 0x23e26b0c27f1abf) (w 0x136a6b1c1250242 0x2fcc6b2c57301e6 0x359e1fc859708b2 0x33b26b4c4371995)) (q (w 0x32fa676c5790b36 0x35ae26d8cbf81ea 0x2cfe46a8b3f1951 0x222c46a81d919a5) (w 0x334c59f8c9e99a7 0x346c17383d0967f 0x1c6438b86c30d82 0x334e13b867e993f))))))))) (q (q (q (q (q (q (q (q (w 0x193259fca37167d 0x174a669c65319a6 0x14546204d6d8a5e 0x110c4a085d11adf) (w 0x35c64a78951129a 0x1ae4221894119da 0x33b64a78951129a 0x24a46b9c52b0bb1)) (q (w 0xb5430c8b829253 0x2c5c1eb86f90e26 0x21ec43c87d114ba 0x123449481bf0e5e) (w 0x1ae42218941127a 0x15e44a78951129a 0x1f4459f85d89253 0x24a44a5872f1ade))) (q (q (w 0x253c4a68ced1ae2 0x24a6221894112a2 0x2cfe1f9862d1995 0x24a649e86e71251) (w 0x175c5798d731279 0x250449489451272 0x19cc5714b838886 0x35c6235857299db)) (q (w 0x312c26d800d01e6 0x1adc1cf8c349ae7 0x344c35b8a729aeb 0x253c0df85d10a2a) (w 0x2e0c4a684431282 0x32cc3168be49a27 0x3172659c6691596 0x23542bc887f100a)))) (q (q (q (w 0x344c2cc893f0b5e 0x35de49484431282 0x131426481150881 0x5442af8561036e) (w 0x23dc4a181e71162 0x1d244028c9d037e 0x2524659894b10fe 0x107c46a893f1aee)) (q (w 0x2bcc2d585af0b32 0x24e45c18d130af2 0x2504494848d128a 0x43a220c94d0886) (w 0x38e0a2814701c6 0x110e539884707a5 0xffa220cc970881 0x340a423c5a30b3e))) (q (q (w 0x24a63268653090a 0x2e0e3bd878d04d9 0x15ba64ec70f0c85 0x19cc3914d038a12) (w 0x130c21f83009a27 0x1932180c5710ae6 0x18c41ff4d778cd6 0x14c429383fe9af3)) (q (w 0x150c29d83fe8a63 0x35966b2856c8a77 0x15c26bdc3a707a5 0xe9c1ea4d7d82ca) (w 0x123c64e88089aff 0xf043944c9d8486 0xef43934d818ce2 0x3c41954d838da2))))) (q (q (q (q (w 0x9aa6c2c3950732 0x1a926c3c7390f16 0x1a5a6c4c87b16ee 0x18643024d8b84a2) (w 0xd2e1a586d89b1b 0x1b6633883c70e51 0x33ba6c7c0450289 0x19326c8c3f507f2)) (q (w 0x15e42e84d9397ca 0x110667a84409b2b 0x352c13484c90e7d 0x15ec64087df126a) (w 0x23dc49b89430afa 0x365e32186550c92 0x33a26ccc6eb1279 0x1b6446a4ce9898a))) (q (q (w 0x1ce236cc5790b02 0x14b449e4d9b8746 0x367e15487269b3b 0x15b26d0c117036d) (w 0x1c926d1c4850902 0x115424c4da58cea 0x2a3e21f8a8e9b4f 0x341449483f91ac9)) (q (w 0x2a242798d649b53 0x1f9e02f87e69b57 0x36b624c84310839 0x2a426d7c4f31511) (w 0x114c6b24db188a6 0x36d614f82809b67 0x10044a385df0c01 0x29f26dbc4991522)))) (q (q (q (w 0x1de43ce4db98482 0x28c47c479d85d6 0xcd43634dbb814e 0x12626dec6a50d56) (w 0xfe46d94dbf88c2 0x2c5468f83fe9b83 0x370e34483d69a3f 0x339a6d4c45f1b51)) (q (w 0x211c2b94dc58292 0xffc3378ae29b8f 0x1c4c23c8d549b93 0x291e52386529aab) (w 0x13ec6d74dcb88c6 0x1cae437872a9b5f 0x2d9a6bbc4551aed 0x2a242b98b6781e6))) (q (q (w 0x40c07b4dcd88be 0x29ae53585cc8207 0x1dfc01487e3080d 0x12ec25b86bb0c06) (w 0x252c5878caf0c36 0x251c22089371286 0x1dfa6e7c87b1042 0x252a6e8c7e3096e)) (q (w 0x251c537885917da 0x37563bf87e29ba7 0x180c0148dd1080d 0x250c4a58b0f0c36) (w 0x25026e8c441126e 0xb9c3a04dd79962 0x1f7c1eb8dd985c6 0x23dc49b8943096e)))))) (q (q (q (q (q (w 0x21642e586f90d7a 0x145c28e8a6f0f8e 0x1bac4a3894b0c36 0x250c4358d548b97) (w 0x1ae45378681126e 0x376e4a789510c7a 0x311a6eec40b1ab5 0x358c6ee85130986)) (q (w 0x193449f843f08c6 0x14546ed86691a2a 0x148445885170a3a 0x33d44a78dd70b96) (w 0x25142f48941129a 0x37422e5c4411276 0x147443d88210bbe 0x1bac4a38cb10a2e))) (q (q (w 0x188410f8602988f 0x74c6a186969a2b 0x21643e386f90c32 0x190a623ca6f188e) (w 0x1dfc3bc865f08e2 0x180c01484070fc6 0x311c35e86f50c02 0x32c428e85171a2a)) (q (w 0x21ec43c88210f7a 0x251c2e589490bbe 0x250c37786eb1266 0x250422088f7126e) (w 0x24f44a68cf5129e 0x18263048aca8b97 0x128232fc4010c01 0x11fc5fe4779810e)))) (q (q (q (w 0x23e4231849e988f 0x5b42bb48f99b76 0x12043474cb189ae 0xffc3188cca99eb) (w 0x353c61683fe9ac7 0x331c2504c2d8cd2 0x1512663c4151522 0x33226e8c3f307f2)) (q (w 0x12044814dd78816 0x33d667a8cca9207 0x1a52481c9031829 0x325c2e54ddb8cd2) (w 0x2a0e54186fc8b97 0xc5a6eec38d0ae1 0x5746344ddf8f4a 0x1f9a634c14918fe))) (q (q (w 0x33343de86450976 0x24dc4a185df10f2 0x25244a586570882 0x333630c8cca8fcf) (w 0x127c20084530c02 0x10a43004de18942 0x37362bc8dcc9bc7 0x25042e5857f127e)) (q (w 0x351a6f2c4411276 0x16342c48de50fce 0x25344a085cb0afe 0x106425147e792a2) (w 0x1f9e3f3893c9a8f 0x110449d8dcd0b95 0x114c2678d629b9b 0x6e40a485730ae2))))) (q (q (q (q (w 0x1fca6f0cde1010e 0x1ae437b88090852 0x29c44108de1129e 0x21e443d88590e92) (w 0x251c2ef8a6f10fe 0x250c4a289390dd6 0x16342c48579126e 0x25042e5857f127e)) (q (w 0x24ec49e894912a2 0x24e46f047f38882 0x14746ae4809928a 0x2084404894f0d72) (w 0x21e443d874914e2 0x1bac4a385df10fe 0x24dc4a1893d0fe6 0x24fc2c685890af2))) (q (q (w 0x24ec4a085cb0afe 0x37944a489510882 0x1f9e4a8894d0fce 0x19223f9c311182d) (w 0x1b9c3f3480984d2 0x357626b8d7c8fcf 0x31a23f3c7e71279 0x2b1449a89330646)) (q (w 0x2e1a634c1b9155e 0x67247cc8f91b76 0x22c463f80ff03c2 0x31a60438c690372) (w 0x32bc35b850d0a0d 0x134408386e1129e 0x128422a840b07fe 0x24e447c8c69093e)))) (q (q (q (w 0x23543f38579128a 0x110449d85cb0b02 0x12fc445887f0e92 0x1802083c9411296) (w 0x365c34186030052 0x374c6de85550c86 0x20144a3870d0bbe 0x21e453887bd10fe)) (q (w 0x1f74429887b1042 0x24dc4a1894b0976 0x172c4a0857d0af6 0x1a8c6e7894e8a0f) (w 0x15c2b183890dc2 0x7c24f873f087e 0x24d40dc8a51010e 0x41c06781630292))) (q (q (w 0x1f7c283894911f2 0x1ee425f84bb1116 0x21fc43c8749100a 0x23dc49b89431296) (w 0x23542bd857d0fce 0x24f44a085cb0b02 0xa02083c4411276 0x3204326864f08c6)) (q (w 0x1cfa283c6690db2 0x180441f84c90052 0x199c6a582690c06 0x1a3c14689350c32) (w 0x19cc32186491902 0x24dc24c8cc9087e 0x24fc2be870d11ee 0x15564a485df0d02))))))) (q (q (q (q (q (q (w 0x10fc2ac8ce7093d 0x186434786550c86 0x20842aa84010c02 0x1d2440287bd14e2) (w 0x177c43f887910f6 0x2f9408385071292 0x24fc4a68d99128e 0x24ec2e587e71282)) (q (w 0x171c4a041078882 0x1bda083c1070b96 0xe7c1ea450790b2 0x1b661fc8cec8aab) (w 0x8e2429cdcd020d 0x1a3c4a542398492 0x100430086190d06 0x371432184a10caa))) (q (q (w 0x21ec3a487bd1042 0x25242ef887f10f2 0x15b42b88a89087e 0x110449d85cb0af2) (w 0x25346cc8947020e 0x29c45b383009117 0x25242ef88790f7a 0x172c2bc888b10a6)) (q (w 0x110449d81070fce 0x325c4a68d99128e 0x1f9e1fc867a820f 0x29743e38dc30df9) (w 0x15b2429c87b14de 0x222e2298af516ce 0x41a47bc40f0941 0x41e4a085cb0b92)))) (q (q (q (w 0x172e25084151279 0x23e63008b790c85 0x24f249ac6b9195d 0x176466d89419832) (w 0x41c0f28939128a 0x2d9e55c83969287 0x24f42968d6f129d 0x14ac49e4b79820e)) (q (w 0x17445bc8d3698d3 0x2e825bcc951020e 0x25042ec4ba194de 0x25140838b790b5a) (w 0x102c49e4c7f9272 0x33bc220893b0942 0x13742894c81820e 0x339e59680070062))) (q (q (w 0x364434d893d0816 0x34dc220893b020e 0x33bc63f85cf1902 0x41c5bc85ad0b36) (w 0x305449a49439286 0x41c2968415129e 0x14544a284411276 0x2204242893d126b)) (q (w 0x17642eb85b907e6 0x110449d81071b22 0x32ba440c94312a2 0x356a5bcc94f0dd6) (w 0x24d263fc4990902 0x1ae45bc8c7f19e6 0x14b42958c19129e 0x2514220893b020e))))) (q (q (q (q (w 0x254449f85871272 0x24f428a894311aa 0x1d0c370894e926b 0x21e458b864d1292) (w 0x254449f85871296 0x1a6c5f28c9b11aa 0x250c2dc847f1522 0x41c6c889350ba2)) (q (w 0x364a5bcc4411276 0x110449d8a910d36 0x25244118db698ff 0x2de4347861918fe) (w 0x250c2dc847f1936 0x24ec6c889350ba2 0xe1a411c1070882 0x1b7c4a74b7995d2))) (q (q (w 0x11fc1f9841d1a1a 0x364449a85d10b72 0x2204220893b1272 0x208c46a8951127e) (w 0x3712411c943020e 0x6fc284856f154e 0x114c2eb8499093e 0x24ec0838c190b2e)) (q (w 0x24f449c89450882 0x4445ae456f9046 0x128424c8c1d010e 0x2514220893b0816) (w 0x41c2cb8cef037e 0x15bc2e885d9127a 0x15be69b81071046 0x3722411cd9d020d)))) (q (q (q (w 0x3644634888195e6 0x41c2b78939128a 0x177c58749359046 0x12842e58401128e) (w 0x6e404384411276 0x6fc51b88d502a2 0x24e44a28af30bae 0x1f444a581070ade)) (q (w 0x208c4a7872f0eee 0x208e2188cc88b97 0x24d44a485cb07e6 0x253449f84411276) (w 0x1cb41cf88748b97 0x1a3c0df82d50e0e 0x2bcc33985d70d2a 0x24e44a2853d1836))) (q (q (w 0x1b6249ac1070ade 0x2514677894395e6 0x24d4083856f1272 0x10c46a78cc8926b) (w 0x24ec2e5893507e6 0x1f7a2e5c56f0882 0x316a3d4c3170f52 0x126421f887f100a)) (q (w 0x2bcc2bc893f0816 0x172c2e885af11aa 0x110449d8939128a 0x325c49e856f020e) (w 0x174444589408b97 0x25142b785cb0b32 0x41c220893b1272 0x175c29e8af2820f)))))) (q (q (q (q (q (w 0x45c62644418bb2 0x15be3a583868a7b 0x1a3a2e5c7b506b5 0x1c8a445c3ff090a) (w 0x1c1e339868f0e0e 0x1c9249ac0f509b5 0x12dc3ef4939854a 0x157a49fc7411277)) (q (w 0xf0c46b494182a6 0x25162bf858112de 0xe624a3c27d0ca1 0x12c44ac494984f2) (w 0x25a4258895e929f 0x2c3e13d839c946f 0x2a5262dccc1157d 0x96c1674a958cae))) (q (q (w 0x31fe4a7896898d3 0x188e31186251a35 0x32060aa81590e7d 0x1ce264bc3b107a5) (w 0x1cf2657c2d705b2 0xffa676c15702b6 0x1744677c5ad0b52 0x343623c866699e7)) (q (w 0xf4a68dc58119c9 0xb641014d378742 0x115452a4d4b85ae 0xe6419e839c9adf) (w 0x4c00788fc9afb 0x295c4394d9192c6 0x365e0b583989b27 0x8e601982c50471)))) (q (q (q (w 0xb2a6c8c0091b21 0x2941684d998c1e 0x36de13d83989b3b 0xb4a6ddc2ef059d) (w 0x1c9a6decb4b047a 0xec1694dc3867a 0x372622f8daa9b8b 0x15b242fc4fb10bd)) (q (w 0x15c26e6c57301e6 0x1bc26e7c4fb09e6 0x11a26e9c5e70d6a 0x3786329864f0902) (w 0x15262a483f50a99 0x5ac1e186b10ae1 0x258c6c8454d8b4a 0x364619383968d63))) (q (q (w 0x22cc6f2ccdb187d 0x17640e281cb11ae 0x255c0df81d312be 0x58c0ce4de792c6) (w 0x37ae05482d09bd3 0x338a082c1051bd1 0x8f2671c2dd0c36 0x3940d14de98c2a)) (q (w 0x93c11e4ded833e 0x29c05188fc9bdf 0x37ce11882ca9be3 0x37d61cc80f10729) (w 0x66c0ce82a70105 0x5442e081b89bef 0x37ee20683fe9bf3 0x1ab635684f70dad))))) (q (q (q (q (w 0x2a726fec21905a5 0x2c542b84a9d882e 0x38066b489029bff 0xcaa701c6550c89) (w 0x1dec3f54e058682 0x381e17786948fd7 0x1a2c30182b10c89 0x38265b08a7f106a)) (q (w 0x305a705cc5313fd 0x2c141eb4e0d874a 0x384607681fc9c1f 0xe94582cb0507a5) (w 0x385652e86f89c27 0x34ca70bc4b51135 0x7e41694e1984f2 0x1bc6de4e1b83f6))) (q (q (w 0x3876250849f082a 0x1cf2709c1d51c25 0x19fa70fcd4b04c6 0x36d43264e21890a) (w 0x16944704db58ca6 0x8745dc4e23874a 0x12142db4e25844a 0x1a922dbc7270e4a)) (q (w 0x37542034e278bbe 0x29c43544dd587b6 0x38ae3cd82b89c53 0x1c92716c31106ad) (w 0x1e4c15c4e2f8682 0xf842f68bb88f27 0xe741d389009c63 0x38ce70881fb15d6)))) (q (q (q (w 0x38d63e38b0106ad 0xd2a71bcbaf0df1 0x2db4355434b8e3e 0x1e543de8a710c92) (w 0x19fa38fc5df109a 0x99438f4b6d8552 0x38e635c86f88e3f 0xffa38fc3110e3d)) (q (w 0x31cc1cb4e3b96be 0x136c27a857298e7 0x2ebc38a4cad995a 0x38fe27a84da9c7b) (w 0x390666584330941 0xfd42ce8cff1bfd 0xea41c1459d9692 0xc4470643a9860e))) (q (q (w 0x38362198b2e99ff 0x1a9a721c431165d 0x18c43474e458bbe 0x193c24086529c8f) (w 0x27404688949c93 0x2cce59981069c97 0x2d723ccc799057d 0x88c5884e4d813a)) (q (w 0x393e03f80cc9623 0x23ba51bca3712b1 0x1732728c985029e 0x19b43274e538b22) (w 0x6fc0668ab69cab 0x17640c285b89caf 0x12c44da4e598ba2 0x193c5b683989cb7)))))))) (q (q (q (q (q (q (q (w 0x1cf43c74b6d9c92 0x243f44e5d84d6 0x240272fca0f001e 0x39864bf800f0012) (w 0xb2a731c69512d1 0x3c00481fb03f2 0x1946874e65842e 0x223a687c2cf0596)) (q (w 0x4c7304e678966 0x39a66fa8d0e9cc3 0xe62732c0131cc9 0x39ae1388e699cd2) (w 0x39b62b384f509b9 0x39be39285010dad 0x38f437c4e718e52 0x385630d8e149c7b))) (q (q (w 0xa7c34a4e7390e2 0x29ae53586fa9ceb 0xe5273bc0f50aed 0x21a41af864f0552) (w 0xd0c1ca435f84ee 0x94412582ca9cf3 0x19c47378d809cf7 0xf046c24d818782)) (q (w 0x136627a84d89cdf 0x4fa563cac70dad 0x367c3914e7d8086 0x39fe33a8e069b3f) (w 0x19c613986710c9d 0x3a0613889950731 0x1b5273cc33b1cf1 0x12cc5ce46d5958e)))) (q (q (q (w 0x23bc25f8884958f 0x15fc2c088f4973b 0x23cc29088ac9d07 0x25ec2c088d89d0b) (w 0x3a2633486909d0f 0xa12745cc190bb1 0x12c44524e8d80d6 0x228c176891c9d1f)) (q (w 0x30ec2354e91940e 0xcac1cb4e938aee 0x3a5e25988a29d2b 0x3a664db84b31131) (w 0x27ba74acbad1d29 0x3a0e74188e30b22 0x1c9274dcb511389 0x177c4b24e9d8d92))) (q (q (w 0x3a86242867a9d3f 0x194a6f0c27b1bc1 0x1b946e94ea384f6 0x26e470b89f89d4b) (w 0x3a9e30b86f09c2f 0x385c5638e8f1129 0xfcc1fa85b8912b 0x2d8e7418b62958f)) (q (w 0x1ad413d86e50bcd 0x546c880f31bea 0x1c9475087268bcf 0x31e2741c3471c2f) (w 0x1362747c6fb0af2 0x8bc6ce44d98ace 0x8bc05282c88acf 0x38d41e84ea185e2))))) (q (q (q (q (w 0xc401b82d09c6b 0x3aae1398e549d53 0x3ab623281690ae5 0xa12757c1bf0bb1) (w 0x82c73d82d100ce 0x1a2a758c2510496 0x3ad616e8eb38c36 0x365a75bc047027d)) (q (w 0x1f4c39c4d978786 0x19a46938bf88fa7 0x1b441de87249a4f 0x17141ec8c8e9d73) (w 0x3aee1798696991f 0x295a75ec4470ac1 0x5ac2b84ebf85aa 0x3b0e13286449d83))) (q (q (w 0x21f2762c1df19c1 0x22ea540c5df1502 0x1a52763c8b30dde 0x148445d4ec98552) (w 0x3b364ed8ecb939a 0x2b5a767c4471451 0x19c1654ed18dde 0x38760558e1c9da7)) (q (w 0x20a769ced305a1 0x30fc2ec4ed58912 0xb4276cc3f31daf 0x390276dc255049e) (w 0x11b424f4e4187e6 0x368276fc3f31dbb 0xb1c1ce4da18382 0x21041188e649dc3)))) (q (q (q (w 0x9e470842318bea 0x212771c3970732 0x166c2eb4ee580c6 0x3ba62d68ed69dcf) (w 0x2562775c109028d 0x24439f4eed813a 0x1b4c1ff4eef8fbe 0x14ec1b68eea9de3)) (q (w 0x17ae1f485ea9de7 0x21a2433c5f510cd 0x17d42f448698bea 0xd2e280834a8bd3) (w 0x19f2736c0f31cd9 0xec6f4467d8bf2 0x311e1f28c469bd3 0x412653c5c1194d))) (q (q (w 0x4c48e41058776 0x3bd61398dba923b 0x349262ec5bf18b9 0x170c65e4d258b82) (w 0x33562df8cd4997b 0x38c277bc5c1155d 0x84c1af4e3183ee 0x36061088d8086bf)) (q (w 0x34d277ccaff1895 0x1b846ad4d3587be 0x38760028e1c9ab7 0x33fa72ec1f31cb9) (w 0xff42ce4cff83aa 0x3bce10a8ef28b3b 0x32ca661c3f31985 0x17bc3114cb387de)))))) (q (q (q (q (q (w 0x38960f88e248c47 0x3a42602c5ef1809 0x2bfc6b94e91934a 0x4a4003812a9ae7) (w 0x193c03784688253 0x85c48e412b8c9a 0x179e19385e6923b 0x386268dc5bb1a35)) (q (w 0x16fc4ce4e19801a 0x32ce1f98cb2933b 0x19ea77dc3a510e9 0x1d4c04f4efd853e) (w 0x1abc5de4eff8e6e 0x1b42b4846c977b 0x39864bf8e609e03 0x5c6002800702e1))) (q (q (w 0x262a781c45f14a9 0x177c3014f059a16 0x3c2622f849e9e0f 0x184601d86111bdd) (w 0x2724785c4b31155 0x221425988de9e1b 0x3c4614f82849e1f 0x3c42789c64b00de)) (q (w 0x2e9a788c2cb1da6 0x8641684f1587e6 0x20742f14f17810e 0x17dc2fc86908bc7) (w 0x3c6e78886949e33 0x18ea78ec2a91c0d 0x3b7c5974f159e2a 0x3c86037849e9e3f)))) (q (q (q (w 0x28d2791c4b51151 0x1282792ca210c36 0x1bc1404f278152 0x3cae3278f298c9a) (w 0x179403782990501 0x2b45d545e5963a 0x193c724867e963b 0x287430d8a308cff)) (q (w 0x286430d8a269757 0x3cbe0098e1a9e5b 0x2400780131029 0x1ae44ee4f319426) (w 0x192279ac9d91e67 0xfd420d4f37888e 0x3cee22f8c909e73 0x1a5279ec50d0931))) (q (q (w 0x3ac0b94f3f8cea 0x3d0e24480849e83 0x3d1616888570941 0x1c075823b06cd) (w 0x3d1e5af85d08477 0x1a5a7a4c6750e51 0x1b546d24f4b8c6a 0x166439446d58cea)) (q (w 0x3d3e2d68c189e9b 0x284c50786b9142d 0x2bac35c8e5e9ea3 0x240078013102a) (w 0x37d440a4f539ea2 0x3d5e13d864e9eab 0x24007801303fd 0xc6c48e4f598bea))))) (q (q (q (q (w 0x3d7600981f89eb7 0x3d7e51786b91455 0x1f0a7b0c28b1b0d 0x1ae44b6477d8efa) (w 0xe5a7b1c96b0f87 0x1b944204f6581ea 0x1b40b94f678d6a 0x32827b4cdf50732)) (q (w 0xf8c24c4f6b8bbe 0xb0c24f4dad9b5a 0x3dbe30d86f89edb 0x39de0b68e77072d) (w 0x39a26a3c0ad1a8d 0xfc46694f7184f6 0x2f6a669c3e907ca 0x52c39f4bdb815a))) (q (q (w 0x5ac2b9414b829a 0x3dd617a82ce9ee7 0xe741cc83bf1eb5 0x3de605282d29eef) (w 0xe4a7bdc0750301 0x8447414f7d82c6 0x3dfe25387de9d07 0x1b5a7c0c54b0ba1)) (q (w 0x1f9e70b8e710fce 0xb4a7c1c5691ed1 0x19543454f858466 0x3e263e08a9e9f0f) (w 0x3e2e3f382a51ce1 0x3e3633f82a50c9d 0x3c5634a8f150d2d 0x3c827c7c43f0aed)))) (q (q (q (w 0x21b44284f9180ce 0x3e4e317869690db 0xd627cac16d1a1d 0xef41cb4f978622) (w 0x21fc3f784949f33 0x3e7637588ba9f37 0xe7c12d8b9310a1 0x2b6445a8397073a)) (q (w 0x3b1c37088cd0d72 0x15a423080311c22 0x1264250843f183a 0x233c2cd88ad0af2) (w 0x1b9c46585df0b32 0x30cc4638f9d118a 0x16541ff88bb0816 0xf642cb88b71186))) (q (q (w 0x2b642e088bc95b3 0x2b642e188b895b3 0x3c004881895b3 0x37d25c9ca070026) (w 0x240fd4c1d84e2 0x244844f9d8026 0x3e7e4de8013001e 0x3bdc7d0c14f11c5)) (q (w 0x17e43474fa38372 0x177c4f24fa58bee 0x26e422389de9f4f 0x3e860ae8fa09f53) (w 0x3eae10c825b0595 0x259a7d6c1171175 0x2bb27d7c95304ca 0x3ec600780130012))))))) (q (q (q (q (q (q (w 0x68c0ce80610105 0xcc14282ce9f67 0x54446c4fb5800a 0x3ee67d6895a9f6f) (w 0x1f827d8c9f31f61 0x280c00780130012 0x397e0098e5e9f77 0x45c04682230ee5)) (q (w 0x1dce45a888f1302 0x287a715ce2b0e5d 0x17427dec96d0446 0x540bc4fbf8b5e) (w 0x53c6d04fc18022 0xb743a38eb49f87 0x1e4e3c983d09f8b 0xae27c3c2d51f0d))) (q (q (w 0x72c1e94fc784b6 0xe1402d826c9f93 0x4940fd4fcb8706 0x1fc2da4fcd8242) (w 0x189a2dac19d0332 0x2345a34fcf885a 0x17fc7164fd185b6 0x1cbc42c87b50df2)) (q (w 0x88c50c4fd394de 0x3f5615e8ab512ce 0x152a55fcae1157d 0x2de42b04ae189fa) (w 0x256c7dc8c6e96f3 0x3f5e11782d098df 0x176416a81bf1afd 0x126421984310d2e)))) (q (q (q (w 0x2cd43b68aae9fb3 0x166c7ec89cb0f8e 0x17640df849f010e 0x35fa557c4990862) (w 0xeb438c88730fa2 0x32dc32a8aaf11c2 0x6fc2e8857905aa 0x10cc34b84310bb2)) (q (w 0x27444c8849907fe 0xccc2738ace955f 0x2c7c0be83851282 0x1dbc06787670f72) (w 0x7a47d18ad7025e 0x324405480870156 0x111c22289b5093e 0x6fc4e7898f087e))) (q (q (w 0x107c4e5815d166a 0x11ec03a4acf82f6 0xf3a03ac1bf197a 0x1d4c03a809f016a) (w 0x34439887370e9e 0x3bdc0be817f003e 0x201c3e887770ed6 0x263c56785611006)) (q (w 0x272c0ae81bf1216 0x994083826904c2 0x1d62bc8b3513aa 0x276418886e312b5) (w 0x1dbc3dc83850dba 0x10fc24f80871dee 0x5740df8447136a 0x2f844eb40b59396))))) (q (q (q (q (w 0x3464ea89dd1996 0x5f419984e71809 0x16bc05a88e113b6 0x15e42af860101a2) (w 0xe1413086410ba2 0x2c7c58b8821070e 0x1dbc3b887670f72 0x10c404389d31dee)) (q (w 0x127c2008433081a 0x111c22289b51992 0x6fc485898f087e 0x27544e5815d166a) (w 0x20f433240b587e6 0xcce2c487dc81a3 0xf4223dc3b1199d 0x2bf2332c6fd14be))) (q (q (w 0x24ea3a9cb351b52 0x1f723b5c5170a3a 0x191c37e8471084e 0x246441a8a5d0d82) (w 0x201e32b887d10f6 0x1b1441ecdd910a9 0x1bf437c85170672 0x15c1374acf87a6)) (q (w 0x16342c487de999f 0x119623286529aff 0x333e15c8ccf0579 0x1c4a199c58d0665) (w 0xc741cb4fd988f2 0x3f2c10082289fb7 0x3e5c1888e2d004a 0x8a2100ca791602)))) (q (q (q (w 0x58c56b4fcb804a 0x3f7e0438f089fbb 0x1dd27f0c4c30d49 0x225a7f1c3c1077a) (w 0x12c425f89b51e06 0x154c2718b4e9fcb 0x2d3e26b8b748aa7 0x33427f3c0a716d1)) (q (w 0x11dc3ef4fe9810e 0x1b042118dd9193e 0x328437c86fd0d86 0x29fc3e88b1714ba) (w 0x21f4397887910f6 0x8a264fc61b074e 0x2bf2114c7390f0a 0x376449d4feb8152))) (q (q (w 0x2b3e42c8ace9277 0x19125abc0a116ad 0x2ac1674fed906a 0x3fc622f8dcc9fdf) (w 0x3fce05680ab15ad 0x33da7fac23305a1 0x74c2de8ff7874e 0x3fee0ac87309ff3)) (q (w 0x316c6ec85e3193d 0x74c2de8cf6993f 0x3ff624f8afc8b7b 0x276c79a8e8f10a1) (w 0x3562747c9d90e1a 0x319c7474d598ef6 0x1f1c0a787b698cf 0x6fc0f183d311c2)))))) (q (q (q (q (q (w 0x26444e88c3f0bb2 0x272c42385d68f6f 0x7140ae8ed911c2 0xf4c1c388bb037e) (w 0x1cbc3e3874b1f92 0x3a3e4c889d114de 0x238276cc25b074e 0x53c2b98fff8b36)) (q (w 0x225c0e78ac90292 0x2bf459a845f14aa 0x96c7fc89cd1db2 0x2e043224ed993aa) (w 0x1cba801c8352003 0x78c2eb456f8ade 0xbcc1778774a00b 0x16f474789cca00f))) (q (q (w 0x10dc2b285d09d1f 0x330c1ff8aaf1996 0x3a3c57e8b3509a6 0x2734386899113a2) (w 0x80a804c3a70b7a 0x316c17382e3100e 0x195c1d38e3d0d86 0x402e23887de900f)) (q (w 0x89c5b28c810c8e 0x3f245828ac90f8e 0x107c45d8fb90396 0x134c66183ff0f6e) (w 0x1b044038afd166a 0x275c32b861b1c7a 0x27444e7898f2012 0x18f44ad89911216)))) (q (q (q (w 0x1b061d385bd139a 0x1b6c03382110509 0x330c48283f51c82 0x27447478afd166a) (w 0xe9c12d870d1322 0x186c71e46db92ee 0x1adc36d89d70cae 0x2f2c42086c10d6a)) (q (w 0x1a6c37286dd1752 0x3b6431e825b074e 0x6ac39746c192ee 0x27641d38f9707a6) (w 0x1d2c56f87c712b6 0xc441c187bb14f2 0x256c12d86c113b2 0x2aba0d5c977074e))) (q (q (w 0x1b064c8841d07ea 0x3ff236dc0ad15ad 0x2cd422f84d71fe6 0x115432847b795fa) (w 0x2b46f747bb8cd6 0xb5416582cf0d2e 0x1b0422f8b3518b6 0xe9c2de89cd0f76)) (q (w 0x2abe6f78696900f 0xb5416582cf0066 0x201e4038afd18b6 0x327c42c86c30df1) (w 0x2afa564c61b14de 0x15e432a889705d2 0x117c544865114aa 0x2b2457e8b350f6e))))) (q (q (q (q (w 0x2ea45e5880713ae 0x242c4e7898f0dca 0x1ede34d89d5074e 0x1cf43c3878f0401) (w 0xe14012811900b6 0x29e41ab8f970706 0xe12100c3111602 0x29bc564cf97035e)) (q (w 0xc441d38b0114f2 0x117c59a4c5b93b2 0xe9c6334c8195fa 0x32d40d28c8c98cf) (w 0x6fc5698c66993f 0x21ac7e483d31176 0x8044e687c710b2 0xe9c485898f0b7a))) (q (q (w 0xf4a100c95b13b2 0x201c3e38753193e 0xc441d3870d18b6 0x27545f2895b13b2) (w 0x201c2fe8200900f 0x1ad2100c2af0f6e 0x15e42b28b8f0d6e 0x10dc2ec85d1037e)) (q (w 0x330c48286c11996 0xe9c386899113a2 0x118436d47b79082 0xffc2188dad0942) (w 0x201e4c889d11986 0x2afc52a82e9112d 0x201c2e885790aca 0x1adc7b384d709a6)))) (q (q (q (w 0x275c32b861b1c7a 0x18f41d389db0f6e 0x2bf459a86dd13a6 0x1ede6f285d889af) (w 0x714633c89711c2 0xf4c45d81bf039e 0x29bc3e38c9f9f92 0x27442de89cd09ae)) (q (w 0x2b4a26bc3a71322 0xf4c45d8ad3837e 0x1b9426b4de59f92 0x327c4e642018402) (w 0x274462d85bd0f8e 0x135e4ad83a71322 0x1f1c62dc1a507a5 0x327e5378cb5191a))) (q (q (w 0xc445808a791591 0x6ac10084d69593 0x319c4e641ab92ee 0x6fc0e981cf038a) (w 0x72c45d899113a2 0x2cd40ae8cb48403 0x12cc4e64c679396 0xe1c0438c689c7b)) (q (w 0x21c1684c698372 0x2a9c6448c689d1f 0xe1c7d5835a954f 0x1dbc3b887b915be) (w 0xfe42cb8db298d3 0x36ce10c82c89913 0x272a76cc6e50479 0x3b346214f678b0e)))))))))) (q (q (q (q (w 0x1a5a7d5c3d90dba 0x30247e44ff38c5a 0x30264ad88bb1f72 0x1cc27feca791871) (w 0x3fe44e650098236 0xb32806c97703c6 0xe9c604500f84b6 0x2ec60a78bb09813)) (q (w 0x3024806901191c2 0xe9c0d58305037e 0x3fe44bb4c0992ee 0x27347739010a01b) (w 0x6ac1828c67201a 0x8046048977074e 0x302616a83d48357 0x319e1e283c70ee9))) (q (q (w 0x277463382f31745 0x404e16a8ce0a01b 0x19cc1ff8f4b0ee9 0x1c9c39486cb0d9a) (w 0x6ac4ee899113a2 0x3b661068ed8a02b 0x3ac435a8cd70285 0x3b643ba82310096)) (q (w 0x1c6c3348f111f6a 0x35040c78b5f0d2a 0x3cfc80a85a50b62 0x6ac4ee899113a2) (w 0x78c1ec90131a22 0x7844e688971746 0x10ec34b418f83c6 0x335e57889cc8463)))) (q (q (q (w 0x225c4c889d1097e 0xbcc17889d71db3 0x2cd4809501598ce 0x1dd436687270b4a) (w 0x6ac4ee82ef05e6 0x1dd41788ed8a027 0x1c9c39486cd054a 0x405e59a8ce09db3)) (q (w 0x404c4eb8ed90b4a 0x6ac4ee82d5202a 0x404e39086949db3 0x26444e885bd19ad) (w 0x63c0d589dd073e 0x51c07f812c99af 0x2d7c0258fb5028a 0xffc3ba8f111d62))) (q (q (w 0x1b2c36686730cd2 0x277479f87270e52 0x12e4e889910356 0x3c447da8ff3155d) (w 0x12c6a086950cd2 0x27744c889d11e7e 0x186c48c404b8356 0x2abe34d8ba89233)) (w 0x1b244ed83d91232 0x277439389d70d6e 0x26444e88af10356 0x48cc1ab13ba)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(36,7822338328240803946633),(37,330794507981426383935066138972282816798873),(39,109962371203209),(58,38884401829037738377691461533154238493),(90,4746640986166522581100239937568827),(104,14905473674646081077292),(113,534854176828936409132123234440),(129,64383048328715367900954771),(130,8117409665079062012051),(131,11677712430),(148,117659959230615),(149,8707921672962785788108),(165,15089733908563463725062),(184,102265051635847),(186,119859250954395),(187,107214867234971),(199,40379641268190708403706900754327609376),(213,963872587053916285),(247,80273610948643),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(256,1753121),(257,14905419600110310195234),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(267,107214464712872),(276,2069053383298060412922936460328966),(277,10847144912192706764806),(280,132504641470601),(284,100067437764751),(285,569508035411287266775788642451),(286,1035927981128999046),(289,7302553858654636807934968194465862),(309,10994520702001000833034),(310,10994736874783114616842),(311,10994736881380184383498),(320,837765199746654346),(321,1053937981860438154),(322,1053944578930204810),(383,131953275027600),(384,7505387898412236316570225952514146),(395,11289668611578937106450),(396,11289920815357093109778),(404,1089973376620331187),(405,1089971177462849682),(406,1089973376620322962),(409,122408351372412926619615298),(421,134706416558269),(431,1058448729185902765),(441,136351858475160),(442,175925014822929),(448,7505387856700126030729720984199195),(468,11585118260682304167978),(492,1835103),(502,14794739153262386675778),(515,1468216364308684806),(516,1468229558448218118),(525,1035941177416278150),(526,8486466158039662133442),(544,9335174022963675021472),(545,96723400612530075793555488),(548,27649875997),(551,12175256455500821782538),(552,12175328513094859710474),(562,1058470171944239243),(563,1053962173398221003),(564,981897982156300426),(565,1053955576194228362),(566,1053962173263995018),(569,1630361895557636173),(573,15089999657227509891106),(590,113813011087375),(613,1522266157712302098),(614,1522279351851835410),(619,1089988769782669371),(620,995413179554291858),(621,1089988771796639890),(622,1089990970819895442),(641,121508115734677),(643,1855549574715605080),(664,9187505488733838868674),(669,9187505488733100589209),(670,3468235611326839463950),(676,1117015867454570648),(678,1139544311085883549),(681,247616723276760140688046702610),(682,175934544412704),(691,792729753027223687),(695,423371354281426970),(713,2515266406971510306941989988876316),(718,1139531116543705242),(730,41875225666782005104206695762565955729),(731,76473561110659443088392348),(734,794684),(741,238047958712342),(752,194620672491619),(753,224308023345251),(754,73450951463264431780536494),(755,9003105586046356021395),(756,1859799),(757,16242262243),(772,1139543212648358115),(776,128106460790951),(785,2535600816102142132265419658395682),(787,13282160193960348811304),(788,13282196226605859799080),(795,1117024664621465800),(796,1117024664621465768),(797,1117020816129196200),(799,567652471836953652352421959925243681923154),(815,1612398074985767010),(818,544992735422545968),(819,13429788193594314162220),(824,1139539913509036205),(828,1135039063399416012),(829,1080994218401956012),(830,1135037413930541228),(831,9298240006267967209642),(854,136355885244596),(856,819754099772031030),(864,4888630234908097339241466531127355),(866,13724936101522781667380),(867,13724936103172250435636),(874,76473708765689468830515373),(875,1117027414004367540),(876,9335169527061703000269),(877,7896138804887620280458),(899,9335174030110165246157),(911,4442229023492381101024680482299918),(917,76473708738656327737770163),(919,3539038),(920,14351864145614343323654),(921,120410415939723),(922,14499438098204019736582),(923,14647012050793696149510),(924,14315123789751604543522),(925,2312442300355490579888528234397714),(926,14942159955973048975366),(927,15089733908562725388294),(928,15089887040847405711394),(929,114852565094406983399596124),(930,231450889044006),(931,24763564064),(932,3514655),(933,3547451),(934,11585073225236054728730),(937,76171255940846431783010399),(940,3186967),(943,3514649),(944,3547417),(946,3318043),(947,3416349),(948,3514653),(949,123314898221719753516064834),(950,3383583),(953,38219077783379907297194162266996858912),(954,117659825176744),(955,3547423),(956,13893156879),(957,14647165183078376472610),(958,11695686131284848214050),(959,14499591248083033849922),(960,3187043),(961,29319919527920163138961440),(962,3186983),(964,3350823),(965,3186987),(968,3350827),(969,270242369075757094),(972,423364206314962958),(973,3547439),(974,2271877479334687806636249575604240),(977,3186995),(979,11326598117525976858630),(980,16617053857906804222975521130776256530),(981,11585073224686030372890),(983,16175136817),(986,3547447),(987,68917073626653331433922705),(988,3416379),(989,1085496716705767594),(990,3416427),(992,129207784038539),(993,9150404784419448447030),(994,80273610948709),(1000,3547457),(1001,12064621012759039246370),(1002,2028448957264014187361744988487686),(1003,3219787),(1004,14647165200672710262850),(1005,3318099),(1006,14942313105852063088706),(1007,15052993570294320398402),(1008,1035908187906162790),(1011,626472622208523650349258932396),(1012,1089951383434608754),(1013,12212194965348715659298),(1014,3481935),(1015,3514703),(1017,4243021385370123370518),(1019,1080944184179867760),(1024,3383643),(1025,3394610777814538125334),(1026,3514715),(1027,569518614766749642273240506514),(1028,13355924648406880313355),(1029,702641815480746012),(1033,3514721),(1034,1116972981198831736),(1036,1053922586415644778),(1039,3383655),(1040,3449191),(1041,8634058130525741744329),(1044,2271889873848535090615370251567138),(1047,139104060407989),(1048,139100838338669),(1050,3481963),(1054,13761780040724289822754),(1056,15705358563),(1058,4464621031976212299824),(1059,8412710713539151020189),(1060,130303873360014),(1062,11142297321521912561678),(1063,1103514963975757970),(1064,14020088512500852293692),(1065,544997683627753504),(1067,136355079839911),(1070,231455318769752),(1071,68917073748282960992862402),(1075,2040035),(1076,1859767),(1078,4612231017210527318076),(1079,136355885244595),(1082,51681073430560),(1083,3383667),(1084,3407966),(1085,3440734),(1086,3473502),(1087,3506270),(1088,5132063721132041249219137427275970),(1092,1292566082363998234),(1093,72846340947973834312057026),(1098,131956429406352),(1129,9150670554527394300072),(1147,113812943519879),(1148,896376796195283413657660768326),(1150,819735405792378934),(1152,837749804301860922),(1153,623996742093032377857938645192),(1154,623996742093032377857938653384),(1156,927821796849270862),(1158,14315123807345938333762),(1160,981864992377716826),(1162,11142315338119445266446),(1164,40380168695029997794085131725571358873),(1166,1026919683100868776),(1168,15100805213),(1170,119858445148206),(1172,9298240006267967611082),(1174,175925820129309),(1176,1135006073687965820),(1178,1089988771796639923),(1180,1139544858761240749),(1181,2292159902540046336915620455915554),(1183,18777373921608059592012762774524723234),(1184,104575551798932480008347677),(1185,5132063721132262610148021472133314),(1186,57128644878783260614418486),(1187,1062978718233125003),(1188,846779546028163211),(1191,927841586380546102),(1226,103915594293390),(1229,2842718),(1230,481935743771099215),(1307,1080987069697146934),(1308,1117005965339533409),(1309,1117024664017289336),(1310,196819561537603),(1311,196819561537571),(1312,2629919),(1313,1445707159580131350),(1314,1693419988063027285),(1315,1058470171139195019),(1316,9150621011627119288416),(1317,136351858475181),(1318,157783945510944),(1319,9150666047626010296409),(1320,1288079525166710806),(1321,86447346669393527331102742),(1322,113813010899089),(1323,29058531360),(1324,19260637216),(1325,102816283074587),(1326,3449209),(1327,3088705),(1328,544999333565956128),(1329,175929444007953),(1330,1008908577555570715),(1331,8412692696941886718105),(1332,3383599),(1333,36574286124868480227016736),(1334,309521584070648513799190675530),(1335,3383390),(1336,3416435),(1337,66528238878808),(1338,2891870),(1339,36574286196931022469922886),(1340,3383611),(1341,1080990364070625377),(1342,2028448957264014187371642338213922),(1343,3481959),(1344,4243233078744483151910),(1345,66527433572440),(1346,4464634545523806421080),(1347,226507516444776),(1348,1058466873409683663),(1349,1058449279075893423),(1350,15839617219),(1351,13892149319),(1352,127008023109834),(1353,8053940323),(1354,37783101309060161378582570),(1355,13892804747),(1356,120960977592459),(1357,129206509478030),(1358,118211392708743),(1359,1058448728514674830),(1360,11142297321521979711530),(1361,13825409102),(1362,175929444130848),(1363,53199192846840836311482394),(1364,1080949679992578107),(1365,13892116495),(1366,11806898077660827050016),(1367,1990758),(1368,1288082825849298958),(1369,132506990731465),(1370,11142315338119512449038),(1371,15033565217),(1372,8965991420966902775942),(1373,981898531575742554),(1374,132505983885488),(1375,4612172457768705810480),(1376,37783396483988588098945072),(1377,1364642366287462414),(1378,1288082823433101326),(1379,1135028616763613340),(1380,15237528571072066576439),(1381,139104396075240),(1382,1139543212648317130),(1383,4594389092932455556902313914637378760405696544),(1384,3121505),(1385,136904298405921),(1386,1139513522008596634),(1387,117657543196806),(1388,121506236194840),(1389,55314591967526261657600136),(1390,1058448728581857446),(1391,3449143),(1392,9150688561780017922200),(1393,9335169527061367455956),(1394,1139531663749259406),(1395,29319845736440270149648410),(1396,2842939),(1397,1134987379708313724),(1398,1008886590141939808),(1399,103366643630131),(1400,9335079445720152146073),(1401,9335079445721964413122),(1402,1139531116141191322),(1403,139103322202272),(1404,3481903),(1405,3800277003004343885838),(1406,14362984543),(1407,14765744323),(1408,3383607),(1409,2629943),(1410,270246216762392598),(1411,247617025360645595355291336728),(1412,16980418780),(1413,2547999),(1414,963870386218524806),(1415,1058448728716075162),(1416,3800452647788931833870),(1417,299615645461891765990941122574),(1418,9335079443522806939842),(1419,3416445),(1420,16980418748),(1421,1400652473420890154),(1422,113811198763143),(1423,3416411),(1424,68916704763853643288092819),(1425,127008023109774),(1426,139102986403957),(1427,1121524414682103910),(1428,626470506256257395728733413570),(1429,121508719665298),(1430,932353986194964614),(1431,1035945575462789254),(1432,68917073707743966135894176),(1433,13825851438),(1434,14631485535),(1435,990912328639307915),(1436,138548934582331),(1437,563001633689305117),(1438,1089973374874959933),(1439,1135039612953878729),(1440,136354072559711),(1441,13208413754460270542886),(1442,136353267253343),(1443,423364755399557134),(1444,14698438810),(1445,96218677321870),(1446,8634085096041432768608),(1447,1094495670428459155),(1448,9298086821201158496334),(1449,139103322202328),(1450,1008926173768187931),(1451,842269899086766219),(1452,932347939015483531),(1453,1035930179346415643),(1454,51679194169358),(1455,132505715417264),(1456,3481969),(1457,1135030266030686301),(1458,3383659),(1459,73449401725068866288173190),(1460,127007485706375),(1461,16174678121),(1462,76171182131347188388020378),(1463,972895730300797011),(1464,972895727079022663),(1465,16175169585),(1466,990912328639144083),(1467,3449203),(1468,232760536037143348928926007322),(1469,968389381894357081),(1470,199569481564264),(1471,16644890744),(1472,16174678125),(1473,2150183021712667094620374800023562),(1474,132503567728809),(1475,118211392684167),(1476,118761685803158),(1477,1695939),(1478,25568968736),(1479,563013731270230048),(1480,1058466323049865370),(1481,1053941280395296874),(1482,37782916841616125345742908),(1483,16643981414),(1484,139102985822317),(1485,2039910),(1486,1080949682140356636),(1487,7969898772231695442056),(1488,544997684231782488),(1489,131955757424657),(1490,16107061360),(1491,1135037413930401964),(1492,933990),(1493,9150675058121249792105),(1494,102816753819802),(1495,3121529),(1496,270248416590954525),(1497,986403781007851659),(1498,131953073455153),(1499,16616688732438838669006218255830958086),(1500,2028404384168011861222355525255174),(1501,2170465435547780508135207559380998),(1502,136355885252787),(1503,131951059410991),(1504,1693419988130209817),(1505,983142),(1506,136905372336297),(1507,2039922),(1508,16644989048),(1509,983154),(1510,14362796146),(1511,933942),(1512,2213825487468602064910),(1513,113810661818503),(1514,13651153631026661179442),(1515,1053944579265749130),(1516,3023159),(1517,113811198918791),(1518,8633913992245169733770),(1519,9150422825756194070571),(1520,14020088508102268911676),(1521,13208332681418425950255),(1522,16242229475),(1523,129207784136843),(1524,986402131606552718),(1525,123709823819987),(1526,1693419987928932440),(1527,1139543212648317098),(1528,15101239507),(1529,1058469622188753101),(1530,96216797241383),(1531,265739867953274906),(1532,1139544862318485724),(1533,117661301325902),(1534,8412710712439907877058),(1535,113813010833543),(1536,13651108582383788974135),(1537,117657408774241),(1538,2454431560583041301546289728946210),(1539,1053937981860438171),(1540,175933739204640),(1541,76472970792326687528386754),(1542,986406529451647123),(1543,1117027414004408500),(1544,1080963428250878096),(1545,118211393175753),(1546,9150670557827942875336),(1547,270246217567698966),(1548,8412728726839155589314),(1549,9187505493132019597506),(1550,846779546028318867),(1551,8412728728488423030978),(1552,8412728729038447247554),(1553,206724628684904),(1554,1914089222441615402),(1555,9150598488137598763160),(1556,1094477526070542490),(1557,139104060407869),(1558,76473450479740094625972418),(1559,1035945565730758695),(1560,981902376980406299),(1561,129207314800838),(1562,1139544861244612796),(1563,247725470517559318),(1564,27649343520),(1565,120410617782426),(1566,851278746333962378),(1567,8412728726838417309849),(1568,563016481593081944),(1569,436900847076180000),(1570,423388948615282714),(1571,1026942225639629000),(1572,563003285842837578),(1573,70730278001252019864174786),(1574,3468235611326839439374),(1575,175930249314333),(1576,8633918497494601515146),(1577,13356005721448725102666),(1578,136905372786864),(1579,16174096433),(1580,13873392827809613414432),(1581,175925887197207),(1582,12765628834750780792861),(1583,9298244509318241878237),(1584,134702725243050),(1585,10551960980964577091606),(1586,12765709902292852490266),(1587,1139528366153859229),(1588,710630781742501995691053891606),(1589,51679194202134),(1590,102815746965565),(1591,529893348547263387330131787802),(1592,423381797829787665),(1593,76473192009122789901680778),(1594,123314123386402266375880770),(1595,1035925232752582790),(1596,123709823385689),(1597,423388396711575574),(1598,4612122919274195189789),(1599,1080977172481187894),(1600,129206979223647),(1601,563013732344250460),(1602,563003285842886688),(1603,123709554892945),(1604,8929237562002467578061),(1605,423370803921633306),(1606,51680737902614),(1607,53332488683545),(1608,13893189767),(1609,15101296673),(1610,15101296729),(1611,175930249486368),(1612,136904298954967),(1613,130307229155533),(1614,1247046469598402444111371694857565554346160134192789567782743683227720),(1615,423371354281533490),(1616,13208413754460270772294),(1617,129758143275051),(1618,1414180314733232170),(1619,1558296054712582203),(1620,175925887213593),(1621,986391685037965469),(1622,599229175598864247485581377675),(1623,14315123789751940145186),(1624,1094495119531794579),(1625,76473487400253688167121097),(1626,423371354281492506),(1627,132506990485703),(1628,15101239456),(1629,132506990280809),(1630,1288072926284955665),(1631,1053958323832209555),(1632,2629726),(1633,8486488679886425268418),(1634,76473708761179824573751496),(1635,8634116677871190270156),(1636,1053962173465329862),(1637,1135039612953886924),(1638,1135039612953657449),(1639,747805852612901954708832616486),(1640,13892698187),(1641,1135039063264878779),(1642,12765709907790410670109),(1643,40379641275619557712826268118036979744),(1644,123709823361169),(1645,123708816728209),(1646,1053937981860438159),(1647,123616539322239865447612450),(1648,6308626464),(1649,4464621029226359152672),(1650,29319919527920163071852573),(1651,40213568972642385775932990387867746447),(1652,2332724719933924086383570313297926),(1653,563013731404709948),(1654,14942272563556993163270),(1655,8412728729037172129949),(1656,29058629664),(1657,8412728726288393060509),(1658,1135039612953886923),(1659,6308724768),(1660,8486466158039729242251),(1661,579425459663930110101102878920),(1662,579425459663930110101102854338),(1663,4243016879569727856662),(1664,1139544860908806301),(1665,66499000730108219589451930),(1666,76171182131347190535807180),(1667,238052656283677),(1668,209465353961501),(1669,563013731270000669),(1670,1639378441600868396),(1671,7158129430352400441490),(1672,12684345376),(1673,1139544862318362829),(1674,13208413748962376736809),(1675,4381495706021261461097490666356870),(1676,1089975025887764626),(1677,3579078226248215167005),(1678,120960977616923),(1679,626472924218563573681246240962),(1680,120960977616971),(1681,1085496718383251629),(1682,1558314196654506013),(1683,1139543212648267957),(1684,1062978719844114637),(1685,103366642786331),(1686,544757697290793403921059741836),(1687,7383693401798483610300883088785451),(1688,1067481768373346442),(1689,8929066404872709161106),(1690,34458075586179676921987090),(1691,175925820301344),(1692,1085496717980950733),(1693,109412029912708484048838735),(1694,13466573562360965169186),(1695,12064467880474358923270),(1696,9335079443521531822237),(1697,21476286496),(1698,175938035613728),(1699,1040445326933483655),(1700,9335169527061367455961),(1701,14905419600110645796898),(1702,175928370495513),(1703,1139543212648243401),(1704,122105197364106410166902818),(1705,1441290985154633760),(1706,63140865388219903370051416335550316610),(1707,7564079388915934544008),(1708,2271899778577775211286597128749090),(1709,1085497267870949576),(1710,1094495670428213395),(1711,846779545692643467),(1712,1058449279075721355),(1713,623997044324487280414646960322),(1714,8929215044004330766538),(1715,8929282601297611768013),(1716,9298244509317235048649),(1717,73148646126798443791212718),(1718,1013430876867133593),(1719,1058459725644292241),(1720,70730278001249820706291850),(1721,599233709292125307270466224332),(1722,1139534415480660029),(1723,1085496717980852429),(1724,75264524651118265860980930),(1725,175930249535520),(1726,102816485294234),(1727,123315045737123898500644930),(1728,9335169527061300076717),(1729,1139547609687875765),(1730,8929070911221921120426),(1731,2028384577127457100133599765872650),(1732,522480785271013458),(1733,132506721919145),(1734,1612416766616059942),(1735,65288783422205408773849233),(1736,1094478076094660755),(1737,25568870432),(1738,15101263965),(1739,1139531114798727325),(1740,1049465718582927530),(1741,117269494126185788209430562),(1742,792729752825897095),(1743,139104597278893),(1744,10551960978765352484889),(1745,130306826453197),(1746,1139544862318100653),(1747,129206509478086),(1748,623994928667413969166757707983),(1749,599234011523580212577161568458),(1750,1035947225669820618),(1751,1058466323519676623),(1752,1040451924875927757),(1753,792729753094307879),(1754,8670987639222433071242),(1755,1058449279075868826),(1756,16617053857906804222948496783695994914),(1757,1085463729074946190),(1758,8486322025257252274310),(1759,120410416398475),(1760,8929215044004330725581),(1761,1139544860908757171),(1762,896312544523829383),(1763,68916852301775236653883546),(1764,73148683047312037668110543),(1765,129207784562827),(1766,120960977551507),(1767,120411087610010),(1768,1117015867454570701),(1769,5030641767175432444328564204421298),(1770,30226244894692669781499910),(1771,8634058129426230116553),(1772,15089945614031377539106),(1773,139104396075184),(1774,8117553796212002873523),(1775,14757656497436332810258),(1776,71032730812578761746538634),(1777,1612345298024734790),(1778,1441288785057464380),(1779,100065289355297),(1780,109413622153383),(1781,932341891634348177),(1782,8117414157133615882380),(1783,1049465169229701254),(1784,7637771781922016583734),(1785,1040428282691272873),(1786,103366643761299),(1787,544755278406032920444406988938),(1788,1288079523354746894),(1789,69823878752919380542677186),(1790,96218677100583),(1791,76472970792326687394119834),(1792,5111781311226121239412234320969931),(1793,1630433364417462314),(1794,1103514961828012178),(1795,132506990272685),(1796,1052283189531956009201350492207),(1797,896344759033901351275193958474),(1798,1049465171377447046),(1799,247724370334842902),(1800,873796744135131270),(1801,2176963519569899757590),(1802,1896081971362013287),(1803,9335151511563211866284),(1804,8929066404873044705419),(1805,7158124910807975280774),(1806,968387731553378443),(1807,16616688732437931900868043437261340678),(1808,1135039063399309484),(1809,9335047917225567035451),(1810,2089335797133173826439968242941962),(1811,13651113095330943262802),(1812,1878064824006098994),(1813,423364756406353958),(1814,1396179110363324454),(1815,1139540460714762419),(1816,29922832695026112912244742),(1817,623980418384360266584017649725),(1818,270246217567830054),(1819,209465086214248),(1820,1693422187489157224),(1821,72846193324476700395323568),(1822,123159664254993),(1823,1089992620221554834),(1824,9298244509316563935374),(1825,1035947225669755014),(1826,13651113095330943262770),(1827,136905372827849),(1828,129207784546474),(1829,113259361722383),(1830,423381798836502550),(1831,7563957791726800871560),(1832,1080966175620202523),(1833,106390084249006641569333277),(1834,1085496717980573866),(1835,1008903082950590497),(1836,76170628652458287556034715),(1837,117661569523809),(1838,163425616307353245215308726278),(1839,8929251051358054056050),(1840,837768498281513018),(1841,1062949579429642294),(1842,8412526042313250930856),(1843,837748702038319162),(1844,7158183480145401471146),(1845,7158183480145401471149),(1846,133055739748507),(1847,76473487157030168680571050),(1848,9335169527061367193780),(1849,1715937986267193447),(1850,132502963724459),(1851,986399381686542483),(1852,102816753819818),(1853,101716571013289),(1854,65289410570967669760229511),(1855,139104395583661),(1856,842269349196808334),(1857,9335133493863080468661),(1858,9150287705671201398812),(1859,8264979100320718872634),(1860,1139543212648366256),(1861,8412728725738905682080),(1862,1053944578930204827),(1863,96768768655375),(1864,4746529559774594979481672800354320),(1865,8634062630277010899082),(1866,73146948904731627220058258),(1867,1053921484756230223),(1868,981897978128900186),(1869,9298248997517256466510),(1870,1139547611231781052),(1871,8486321992267675230262),(1872,788223404620783751),(1873,1058470170803527855),(1874,5030641769895663112414069523923122),(1875,614091408057942482793086238886),(1876,96768768532615),(1877,1085496717980590253),(1878,1058466873409249419),(1879,15101263905),(1881,13577348635934797389872),(1882,13577348635934797389871),(1883,65289410570967669760229521),(1884,1139547610761617589),(1885,132506721837225),(1886,104576031423286146071388186),(1887,29059588128),(1888,990912328639144093),(1889,13355929156955920621615),(1890,53332622573593),(1891,10200989720),(1892,132503836164269),(1893,1008923974476701785),(1894,1117015867252736089),(1895,9298212923638247186507),(1896,100615112966278),(1897,96768768655499),(1898,1067447679351627914),(1899,8412728719690920362137),(1900,40379641268190708366813412057152692256),(1901,128104850071694),(1902,8634058125027981770890),(1903,8634058125027780444298),(1904,6899884020519520125071),(1905,58639839069350577686372486),(1906,918845935957803149),(1907,123709756276893),(1908,68917073748269213271957657),(1909,65288783476248604570755208),(1910,927841582420713487),(1911,16617053857906804222925970537476907014),(1912,76473598022154291630325941),(1913,616555801939071663091001532552),(1914,1085496714558021774),(1915,1288079525166710798),(1916,8634067138824709456076),(1917,423370803787333661),(1918,1080994218401956011),(1919,1582191371073917348503010435743750),(1920,1053963822531436699),(1921,1058466322848276625),(1922,76169189346985196162121757),(1923,13208386729564038815782),(1924,129207314800782),(1925,1134986279256858703),(1926,1135020365459718241),(1927,927827294809759772),(1928,8744810635517526139046),(1929,130305752514731),(1930,623996742093032377854448730280),(1931,96768767614991),(1932,16175112368),(1933,8892384588107202551974),(1934,132503836156077),(1935,4746653365566915461945481910894726),(1936,113810930253963),(1937,1116971880479072335),(1938,9298276032309361516649),(1939,113812742463633),(1940,71335294344893546842390699),(1941,8707921672960638042284),(1942,9150639029324163661929),(1943,4624869764775942602002249773301894),(1944,1116991675178483832),(1945,1135024761962668147),(1946,1135040161366614133),(1947,13355924648408021327914),(1948,1035945026109628550),(1949,129207314800775),(1950,119311441715402),(1951,139104395591853),(1952,981870491076845706),(1953,1067447680156934282),(1954,9150634513084380995726),(1955,1085491220020011184),(1956,1139543211641372845),(1957,132504641470633),(1958,1139540463198101692),(1959,68917073748281861346967709),(1960,1135043461781430389),(1961,76171477310752275358351477),(1962,74960337634145321691955320),(1963,1062978719843836079),(1964,124806650757288),(1965,8412557571359201657000),(1966,564559297457987292910505246854),(1967,9298249016208954138736),(1968,2028392006581302911773276692037642),(1969,9150675031733708955702),(1970,950362888018804883),(1971,981902374900310045),(1972,8043694750228364476572),(1973,108203325485551235583762502),(1974,932356185419800747),(1975,1693419988130340967),(1976,8670843516337842946223),(1977,990912328102273181),(1978,1085463728873414798),(1979,68915671624569631903293594),(1980,788223404419457159),(1981,386605299826214757733571640212996262854666),(1982,6936818042713054355603),(1983,123314603015258981706301506),(1984,74961702841849758124408984),(1985,66800641758581733673107611),(1986,824254950485901447),(1987,1657454966879428712),(1988,8670987630975357599883),(1989,626472622208523650349258932401),(1990,9298240006267967250602),(1991,120410617364555),(1992,13892935819),(1993,132506654736553),(1994,66195846802871445708161179),(1995,1396179110363324438),(1996,1139513522210095258),(1997,423381800648753166),(1998,68915929865476964667949194),(1999,927840490828922958),(2000,119857236893723),(2001,86446239585475346231984142),(2002,1974501),(2003,8486484121854260568154),(2004,8265123242997524987979),(2005,73450508646787633893834784),(2006,117657945169943),(2007,8633913996085943459883),(2008,1008905284121591904),(2009,544755279439118145865691332752),(2010,70729023428980979902242951),(2011,837755298705260571),(2012,117659959230487),(2013,1035926881885814886),(2014,9150620988537844391975),(2015,139103322177693),(2016,119859855179931),(2017,10551960980966120595481),(2018,4464621031976144855072),(2019,1360181098931675174),(2020,21475328025),(2021,10847144907794660253719),(2022,7932973744041330139274),(2023,13282160193960348950568),(2024,423364205643743249),(2025,299616552599045912918604865591),(2026,747786514375139103323181146126),(2027,792729753027199111),(2028,1711436585662906445),(2029,846779546430816403),(2030,7896048723000072159366),(2031,129207314800655),(2032,1666447868389384290),(2033,1139528366154014888),(2034,8670956120621372547169),(2035,127007485730951),(2036,13892149263),(2037,963866537256673375),(2038,1914089222441812010),(2039,932341891634380939),(2040,1058466873409659027),(2041,132506654941360),(2042,824255500577259655),(2043,68725785452576),(2044,8389402683),(2045,117570471193471488425607174),(2046,21139783712),(2047,1013431426891825180),(2048,13356528173640116355114),(2049,15680817926927519858730),(2050,123709823361177),(2051,1085485170021507247),(2052,117570471175457089647689738),(2053,15052993570294253289538),(2054,529895465090055167233286217745),(2055,792729752825872427),(2056,7895909058078866554912),(2057,1139543211708489904),(2059,119861129117728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29bc30d87c7159d 0x1b744ed8aaf19c2 0x16942d78b35139a 0x335c02589d71232) (w 0x242c4e7818f1db2 0x12e34d81ab13ba 0x30d4579866900e9 0x1dd436687270e4a)) (q (w 0x274417a82ef03da 0x1d647083a51322 0x1c8c3398c3f0ba1 0x1b344c889d1031f) (w 0x24642cc90169233 0x246616a82f503da 0x1cfc4ea8269070d 0x272c25d87df1fca))) (q (q (w 0x339468d858f0b16 0x46408d81430a2a 0x1db453c8c630222 0xf541ec89cd0f8e) (w 0x275c18181e70182 0x8341a183491232 0x273c4c782a10792 0x23840a783a51216)) (q (w 0x2de2060c2d512ee 0x19a44e58b35016a 0x1c9461a857915e6 0x7b43ba86cd0e4e) (w 0xbd417782f300ea 0x53c1d2899113a2 0x1b944e9407591c2 0x276c345861b016b)))) (q (q (q (w 0x1c9c39486c90caa 0x13ac3ea434985aa 0x46408d80530976 0x318c0dc84b70f06) (w 0x273c4c783d9139a 0x5fc3e3876d1216 0x1f243b3814f02fa 0x34d2029c3a507aa)) (q (w 0x250452880db09ce 0x107c4e58b3500e6 0x79c5798599112e 0x15e40bf817d00a6) (w 0x20043b38b610692 0x1f1c3e487cd0eda 0x30403a89d707aa 0x256c4c889d1139e))) (q (q (w 0xe940d589dd0d36 0x25dc02588e1029e 0xf6477d405385aa 0xb544c889d115e2) (w 0x23840d589dd00a6 0x2a9a029c9770096 0x2384039c14f074a 0x1a5203ac3d912ee)) (q (w 0x6ac4ee818f0e3a 0x1d480989d11322 0x1ca060c1ab13ba 0x1d2039c8e107b2) (w 0x2c1a0bec04b00a6 0x1a2c2748479084e 0x2f2c30d86f90cca 0x29745b086e513a6))))) (q (q (q (q (w 0xba41ea87cb0f9a 0x5f42e281e7112e 0x273c4c780c113ae 0xe94029812f0d36) (w 0x3064bb804b11c2 0x3c440bec0331bdd 0x1a5c34a8f450cd2 0x30e20c7c6e50dba)) (q (w 0x63c4da8cbd0eda 0x79c44b81ab13ba 0x1be4418868a831f 0x1b944e98bcb0c36) (w 0x1f2c3e68a5d16c2 0x63c4eb82e907a6 0x30403981e7112e 0xe940d589dd0d36))) (q (q (w 0x25dc02588e1029e 0x2bc403a407380a6 0x6ac4ee899113a2 0x12e03980530096) (w 0x319c178900d112d 0x276a029c9cd13ba 0x1c9c35b86c91782 0x29444e585a500a6)) (q (w 0x1f1c3e5876d14ba 0xb544ee89cd07ae 0x1be45cc868a80a7 0x276c37289d30c36) (w 0x275c36e8a5d16c2 0xf3c17987cb0f9a 0x16bc16a839f18ce 0x1d664a86fa80e7)))) (q (q (q (w 0x276c1eb87cb14ba 0x1cc39386b70d92 0xb544ee80530b5e 0x21c5fa838680a7) (w 0x1db453c81b51c1e 0xe940a783cf0f8e 0x256c16a805311c2 0x1ce1ec8d1080a7)) (q (w 0x1b244ed8ecd14e5 0x3eaa060c3d90d6e 0x1cc06087270af2 0x1ce0d589dd139a) (w 0x2bf476986db05a1 0x35741ad821914de 0x1db45808a511396 0x256c7dc83d30f8e))) (q (q (w 0x3ee4029839f0183 0x27742d789771176 0xdf4646418f8356 0x201c2e8434998d6) (w 0x2bf459a86e51aba 0x1c9c36580c10692 0x277403985af031e 0x22ec7dc805312b6)) (q (w 0x1ce4bb81ab0096 0x31a40da8f171c25 0x1cc47083a5029e 0x12c45d8fb900a6) (w 0x12e0d5895b12ee 0xffa029c087201d 0x30633980739e96 0x225c0f080470195)))))) (q (q (q (q (q (w 0xd262d79004831f 0x2bc21e7c1e30ba9 0x139436344e783c6 0x19963c2873889d7) (w 0xb54363c3d919c1 0x27744c889d109ce 0x274427383d88db7 0x90411444e79322)) (q (w 0xc441ab8f97004a 0x327a3c1c3a10746 0x277427389d90622 0x1f364bb895b0356) (w 0x3bdc403c087059d 0x21fc645874904b6 0x3f4c3c1483182ba 0x242c4e789db19c2))) (q (q (w 0x29c4353872f0f6a 0x256c4ec831110f2 0x192c0b28d0e8f07 0x20c44e5856d0ae2) (w 0x1bcc4c88a9313aa 0x1a9c35484c30f06 0x1ca4157887914e2 0x276418887270d6e)) (q (w 0x6ac4ee839f12b6 0x8641ab478392ee 0x1b6c3c187cc9063 0x12c0d589dd09ce) (w 0x27641888bb08db7 0x1b6c47083a512b6 0x25da36dc9770096 0x139c182895b193e)))) (q (q (q (w 0x1e0e0d586db13ba 0x1e0c470814f17ed 0x1e0e4bb86db060a 0x3b521e7c541079d) (w 0x6740d0872d03c2 0x3c407382110682 0xcb61968329001a 0xcb4357c6af0e4d)) (q (w 0x1e0c1cf83a511c2 0x6ac4ee89770db6 0xc4402589d8865b 0x1b6e4ad8977060a) (w 0x1e0e4ad8fb9182d 0x256c7dc82d5186d 0x2774357804a8f9b 0x1b6c1968783073e))) (q (q (w 0x8dc166404b8356 0x177c043825b13a6 0x27540da838915ae 0x118422f814902ca) (w 0x272c57e85710ada 0x347463746af94a2 0x1a9c35484c30d5e 0x29444e587270d6e)) (q (w 0x1eb43a487b914e2 0x12c4ec8f970f66 0xe7c1d288e10f9a 0x25dc1968fb90f06) (w 0x1b6c0d589dd12b6 0x138423887d48097 0x46408d8059065b 0x3bdc653855f0b9a))))) (q (q (q (q (w 0x1d24402881314a2 0x27340ae83850f7e 0x35042d789cb083e 0x273c4c784e70b4a) (w 0x15e44c8890b13a2 0xf642cc8b3489cf 0x1e0e31886968d5f 0x139e4ad84e72021)) (q (w 0x46408d80570659 0xe24653855f0b9a 0x200440981b70372 0x1f1c3e7876d14f2) (w 0x2ba4653432d82ba 0x1cc402b80590712 0x6dc0dc81190236 0xb940c747cd82ba))) (q (q (w 0x6e43e680870e72 0x57448589cf131e 0x111c260418f85aa 0x37643f8826d05ca) (w 0x1f7c3bf878f0406 0x17c27084710fba 0xe24653855f0b9a 0x1db43dc8b1f101a)) (q (w 0xcb41eb818f0ede 0x272c20f89cd02ba 0x23842d28d410b5e 0x139c1d183a50742) (w 0x242c4e889cf131e 0x15e4157895b1322 0x13846dc418f8d5e 0x157c1aa85cd0746)))) (q (q (q (w 0x3f2469b83d708e2 0xcb458f8adf101a 0x200c3b787710eda 0x107c4e6815d14a2) (w 0x16946a085af1396 0x242c4e889cf131e 0x3f0a196c5791322 0x23841d2814f1112)) (q (w 0x63c45d8fb9065a 0x25dc36d804b0d5e 0x8040d589dd12b6 0x57e0af8c8a8097) (w 0x32d20c7c4fd0e4d 0x16f44e641ab8622 0x1f4410083d2865b 0x21321aac3a70e5e))) (q (q (w 0x46c0d982bd1c3e 0xd5c1ad8307061e 0x274c5348b010446 0x8041e986e50f8e) (w 0x273c4c784d706aa 0x27741d3895b1216 0x6ce0258977127a 0xd5622f8a471b69)) (q (w 0x180c30384250c51 0x2d7c24283fe89af 0x2c6c1ab44e78d2a 0x1f3610d83568db7) (w 0x222615f81ad06b9 0x3fea48cc26513a9 0x250639c815582aa 0x22241d582210436))))))) (q (q (q (q (q (q (w 0x1e6c64583830752 0xea6397874b0f6a 0x17621d5c1192011 0x178c68a48899836) (w 0x178e1878bb70e7e 0x275a444c5ad1111 0x291e16a82dd1bb6 0x1aaa557ce8913ad)) (q (w 0x1784275c6a709d6 0x2445db4acf90aa 0xafc15c801f05b2 0x1ed41ab835b06f6) (w 0xe8c111872f0f36 0xf6419680b515d3 0x25dc4ad804b127a 0x2d64c789cf1216))) (q (q (w 0x132c39e826302bd 0x1a9c35586bb01b6 0x57e3ed887914e2 0x178413281551915) (w 0x80c39c878102be 0x1ed471687cd0442 0x2764188872f191a 0x273c4c78ae9016a)) (q (w 0x12c49e895b1216 0xcb41d083a307b2 0xd5a05ac9db12ee 0x57e1118eb517b2) (w 0x1ed436e8e2d13b1 0x2e6c1ec82230e5e 0x24f44ad8977016a 0x186c55740b58096)))) (q (q (q (w 0xaf430282d50c32 0x1a9a196c01f004e 0x206c10185e10d7a 0x25c048873c8f9b) (w 0x207640e8ace9037 0x207c2f1832d06b5 0x98c12e8a691602 0x291c1e887930f8e)) (q (w 0x242c4e7898f13aa 0x263c40d432d8446 0x316c1ad45e39216 0x1ee456f87c7070e) (w 0x21343ca879714d2 0x9943c98d4b0bc6 0x273c183830f065a 0x2462183c2231216))) (q (q (w 0xc3e71a86db148e 0x88c1878311060d 0xb6c66c8896860f 0x1f1c64983d6865b) (w 0xcb415c8a690bc7 0x23842d7822306f6 0x275a36dc307074a 0x1ca432a866902be)) (q (w 0xe240d8884c82bf 0x1cbc0af89d504ca 0x1eb43da8af90f72 0x16bc36d83570f62) (w 0xc1c1cf83a511c2 0xc445d4415f8446 0x6cc05a89db02be 0x25dc4ad804b127a))))) (q (q (q (q (w 0x1cf43e68ba88363 0xe0c06b826304ba 0x29e443b8359070a 0x291c1e887c71602) (w 0x242c4e7898f13aa 0xc3c10d822102be 0x1a5c59485d684bb 0xb5416e81bf13ae)) (q (w 0x29e43e383d107a6 0x6c412e82650706 0x57c4e9899113a2 0x24f40d980b513b6) (w 0x57e4bb895b0096 0x3ee212ecb010bc5 0x9741ac85d703c6 0x6c4196895b0b5e))) (q (q (w 0x57c1d288e10b5e 0x6cc025893d12ee 0x13ec273415f816a 0x2b243e38de48363) (w 0xf3a12ec311193e 0xcb461b42638b5e 0x98c45d8fb90396 0x9741d288e10b5e)) (q (w 0x175a12ec95b0622 0xc1e0f282638b5e 0x25dc36e825d13b1 0x2d40d9804b127a) (w 0x3fe44ee404b82be 0x12a05ac9cd12ee 0x18cc3ba415f8dd2 0xa6415286508367)))) (q (q (q (w 0x1a5c33b8d7884bb 0x9941c1430f8d2a 0xbe417b8774865b 0x139e03e80c8879f) (w 0xdac3ba8f1d0da9 0x38bc1b345e386d2 0x200c5bc8111073e 0xb043ba8d270af2)) (q (w 0x96c334804b05e6 0x1c9236dc97702ba 0x31623c9c3470686 0x21643e389db1d9a) (w 0x5523cac3d914de 0x1ce40dd81b9004e 0x180c1678621010e 0x86412d82611502))) (q (q (w 0x1a5432a8f110c8a 0x1ef43978777065e 0x177c43d882110f2 0x349c71189ca8f2f) (w 0xb5480386db10ea 0x193421f8ddb12ee 0x1b6e73f866917de 0x1eb61bd8d0d0c89)) (q (w 0x1ec676982850595 0x1e5c3ba8803845a 0x178c36d89d51a86 0x39fc53787950f8e) (w 0x1ba44348bcf13a6 0x242c4e7898f0dda 0x12c1ec835112ee 0x178e05a89db13ae)))))) (q (q (q (q (q (w 0x178c36dc6e30095 0xe843a0876a8bc7 0x16f437e82e705c6 0x263c53788590c36) (w 0x274c4ed890b139e 0xf64376897719c2 0x24f42f1804b139a 0x1b522f1c04b0dc6)) (q (w 0x2a923b5c7750542 0x3ca45f747959982 0xabc108815f17ca 0x1e5e2f180b50cd2) (w 0x1b5248cc2551595 0x193403782810536 0x1e5c0af8be517de 0x2d433485e3055e))) (q (q (w 0xe1c65185608503 0xf543e38a791002 0x272c61888e1074a 0x26444e88b151a82) (w 0x19a416a8ab30af2 0xf644bb8d271bb6 0x17946ed4797816a 0x18bc56545e58cd2)) (q (w 0x376c15785e50ed6 0x2d42f182810f2e 0x275c16e86c6816b 0x12a05ac5e3016a) (w 0x13a436242818dda 0x225a2f2c6f90dfa 0x34f433346c5811a 0x19545b98ce08d8f)))) (q (q (q (w 0x57c4ec85df1d86 0xf6443c87bd13a6 0x2a944eb415f92ee 0x29bc3e3815f0ed7) (w 0x57e14089d507b2 0x57a3cbc43f0935 0x376a05ac5e3016a 0x20fc333415f85aa)) (q (w 0x3b0c324874108ea 0x2abe3688e168bc7 0x2d602586e30169 0x1922559c1d31399) (w 0x2b262ef88790f7a 0x135a05acab30169 0x3fdc4ee4ab3905a 0x1b0457e4acf92ee))) (q (q (w 0x2d459a8d671902 0x1d4c02586e912ee 0x12c4ee86e917ca 0x108c37b46c1959e) (w 0x30142a987538c02 0x38418584730cba 0x3914428871509c6 0x21dc58b8a5d1c4e)) (q (w 0x1f243e5881f16ca 0x3cd41e985df0f8e 0x273c4c786e913b2 0x25dc4ee83a71216) (w 0x274c567804b13b6 0x1b8c14086c113aa 0x27477b42818096 0x1adc7b789d68aa7))))) (q (q (q (q (w 0x16bc39487270cd2 0x2a9c1cf83a511c2 0x1f1c42c83d705aa 0x2d437689d314de) (w 0x272c0ae89db0502 0x2fea360c04b12ee 0x96c564843f088e 0x21c1eb82d5059e)) (q (w 0x274c43f87491dee 0x12c37489d912ee 0x275453787c70dda 0x1b064e5804b0d82) (w 0x33dc1cf8c231869 0x274c6ed89d70c36 0x2d41408a6f10b2 0x1f1c1eb82d513b6))) (q (q (w 0x12c37686c114de 0xb3c5728e8c954f 0xf5c0dc82d5010e 0x1ef453883010292) (w 0x1f1c43f88790e92 0x1bb44e98a6f0bbe 0x2a9c4ea86c10b32 0x2d402586e913b2)) (q (w 0x291c67046c18502 0x2a9e360893d0502 0x3bdc1eb881b1a95 0x322c3a4830b062a) (w 0x242c4e7898f10fe 0x12c5e6815d04ca 0x275453787c712ee 0x2a9e360893d154e)))) (q (q (q (w 0x1c8a523ca4707ad 0x19546e6856d109e 0x177c5648ec3087e 0x1bb443c89d30f7a) (w 0x99402586e913b2 0x330452389d512ee 0x24f455389cb0b32 0x1b6c14080b50d82)) (q (w 0x213e6598af28d83 0x1742523cb350d81 0x1ba452385991a92 0x2a9e14080b50096) (w 0x20cc3e88a5d18b1 0x10fc419c643106e 0x20de2e885151b5a 0x20dc6258beb1ae5))) (q (q (w 0x19a433989d50bbe 0x2a9c32a89db1322 0x1ba44ec80b50b32 0xa0452386ed13a6) (w 0x1d1c75948378096 0x1d1e781889705d2 0x30d4567cc0f0ba1 0x19ec10882a915cb)) (q (w 0x19544ed8c890e8e 0x20dc57e89d70b32 0x12c37486ed13a6 0x291c55386c1016a) (w 0x3fa432347478502 0x29a45b28ab515d3 0x2ad613283d70f8e 0x19bc6198daf1bf5)))))))) (q (q (q (q (q (q (q (w 0x274c2e88ab513aa 0x25dc4c889d11f8a 0x1664553865513b6 0xb7414080b5148e) (w 0x1d1c49e883713ae 0x12c37186c115fa 0xa060f38920816b 0x175a337c5af1649)) (q (w 0x80405a46c183ce 0x1d1e1b48eea816b 0x23d212ec06904b9 0xc6241bc8f10d72) (w 0x15fc4f649218f4e 0x9e46af4a47946a 0x2ad66958358954f 0x1d8e39b876302c1))) (q (q (w 0x41a578c0ad05a1 0x21c10c82b505a2 0x3744904b0785aa 0x3f643ef492183ea) (w 0x2c9617283d69637 0xcc41dcc77d0771 0x2ca60558b4a8efb 0x2dce4e084b11445)) (q (w 0x1d8a5ccc2f91789 0x3de25d8c0930132 0x2b41694bcd84f6 0x3c3c2c88f0c97b3) (w 0x271425988a697eb 0x29bc3e3837497ef 0x305e2bf8cea97f7 0x308e13882ed059d)))) (q (q (q (w 0x3952618c07f07fd 0x2740dd4c3784ee 0xbc411682d09873 0x316e16e88749897) (w 0x319e10b800f1f39 0x31a6009800f02e5 0x138423880971ddd 0x157c2b08df90992)) (q (w 0x310c58f84270eee 0x5442c088790e5e 0x327e5078e5e98df 0x328e037864b1a61) (w 0x43e0728505021d 0x1416455857f1131 0x335e47783b7145d 0x3396477815113d1))) (q (q (w 0x9ba675c7311071 0x31a41ce4cf780b6 0x162c3ef4d1b98ce 0x37d40b9458f8b1e) (w 0xf1c7a44d1d8732 0x34c612a82fa878f 0x139a69ec7491bf1 0x11c42b044e785ee)) (q (w 0x357e2be8879163e 0xe626b3c07d0189 0x31bc4704d7984ea 0x263c4e7890b1396) (w 0x59c7ee4db593b2 0x1dc05180c49b73 0x1400381729bcb 0xf4c5528cd69bdf))))) (q (q (q (q (w 0x3c7ad8f9899af 0x346e48e8d1a9bf7 0x35fa707c0670189 0xd0448e4e1388f6) (w 0x388e642896e9c3f 0x1a3a717c15d12a5 0x66a698c6951a62 0x6722cfc59f0216)) (q (w 0x289a71ac109078a 0x37440d4bdf97be 0xdae1b58d8e9cbf 0x22126c7c75b0239) (w 0x12ac6bf4e89874a 0x59c0b18aec9d1b 0x3b5635c89fe9d63 0x270a76cc4b11309))) (q (q (w 0x1dd2777c9c10cae 0x3b644ba4f0d8776 0x3c462d287289db3 0x3c00480130fed) (w 0x28244d38a7c9e2f 0x21c0644f1d9246 0xa9c0cd4f2985aa 0xa8479f43cb8796)) (q (w 0x3d2625889089e8b 0x15d27a5c2a50185 0x32927bcc43f0af2 0x160462e4ca584ca) (w 0x3eae14c8c669f3b 0x3e7446c4fc384aa 0x88c7834fd39306 0x3a5e74b89c09fb3)))) (q (q (q (w 0x26044c28f6f1311 0x26141328a229fbb 0x3fa677b898a9fcb 0x24427fbc1df1191) (w 0x3fe6009800f0012 0x3fee0e681c71159 0x271a78bca0b1e2d 0x12c4802c8b90a42)) (q (w 0x278c7fc5009949e 0x22a429088829ff3 0x40162e690050966 0x403646785211469) (w 0x29d42e290090b99 0x402677789c894eb 0x27744ed8f350e2d 0x3cae3348f2aa023))) (q (q (w 0x3b041cb859d1269 0x27ba2cec16b0b4a 0x18cc12c49359fd2 0x262c0ae89ee84b3) (w 0x153e1fc854e9fd3 0x28aa80ac0770191 0x28a280bca2f1882 0x1f7a80cc98b04ca)) (q (w 0x406e25b84bb0a32 0x276a51cca391459 0x28b280ec6ef0dc6 0x247ae5017a02e) (w 0x385a7aec00f042e 0x3a1c4bc49399272 0x23640a889789d0f 0x288c7af8e44a03f)))))) (q (q (q (q (q (w 0x12c44df50219456 0x409625889c0a047 0x318e6318a5111c5 0x23c447685df0601) (w 0xc060a48b5b029e 0x1d0a5adc6571905 0x7ec32950278b22 0x2b0e56182baa053)) (q (w 0x3a12815c6e31ce1 0x3c02742d00d0b22 0xaac7a14f0188fe 0x43e1a6810e8557) (w 0x330a741c3431d05 0x84436a4cc387e2 0x361e0f98d868dab 0x8ea7a1c1f31ec1))) (q (q (w 0x17c46ac423b81e2 0x1ede0f087b69ab3 0x1b1a7b0c1cf1fa1 0x2d246e346c78be2) (w 0x2ede0fa8bb69b8f 0x3932187c213061d 0xf0c2ce4e4d8b86 0x3e0e7c183988b3b)) (q (w 0x31ba7cdc5bf1f35 0x16fc75e4c6f8b76 0x2afe1d38abe8b7f 0xc3a0d8cf190361) (w 0x16ec60b430f85ee 0x305e0e38c6e8b77 0x31be51690211435 0x136c27a83f91ae1)))) (q (q (q (w 0x3acc4f44d719d26 0x3f4614f8c669d7b 0x3bc2806c5df0fc1 0x85458a87270db2) (w 0x408614c82829de3 0x18fa816c65713ed 0x32ea31fcb1f14e2 0x1664572502f85aa)) (q (w 0x176465c854a95cb 0x2a0c6208f24a063 0x40d60e18df8a067 0x23ba81bc1c111e9) (w 0x165c76b50398382 0x5dc5a4503b8d82 0x17644119030a07b 0x3ace32b8eb29047))) (q (q (w 0x19fa411cc271045 0x8b456e4c278552 0x40fe19181fc95bb 0x410613d8cd31cd1) (w 0x2eaa6efc0031bbd 0x271a5d5ca832066 0x8c402650338942 0x2eae5d590168463)) (q (w 0x3c5281cd0391191 0xa46ea4ec99d92 0x70447250438c06 0x1be430d8fbaa08b) (w 0x3752823cf171ea6 0x177c5144dd58d76 0x361e02f8d86a093 0xe122acc5590c8d))))) (q (q (q (q (w 0x3af44f6504b829e 0x3d245764ebd93ca 0x1ec2454f498fee 0x34fe69f840680f7) (w 0x3b4a826c4011941 0x7ec33f504f845a 0x414603e80cc8cff 0x1282829c2dd0571)) (q (w 0x1bbc4eb4f1f9e3e 0x415e37780b4a0ab 0x416622f89291b99 0x405282dc1691b8d) (w 0xf046fd50158142 0x9d46fd505d8732 0x1e540834dfba0ba 0x102c57a83fea0bb))) (q (q (w 0x41760e9905ca0bf 0x7ea830ce110739 0x418e1cc83970646 0x4f282ed05d20a9) (w 0x396a832c0ff03c2 0xb545ac90678dde 0x9e41cc839f10ea 0x179641e85e4a0d3)) (q (w 0x119241ed06920ad 0x20f482e446584fa 0x1bbc24f8e5a907b 0x20f641e806500da) (w 0x418c72dc39f07a5 0x1f1c377905d9322 0x1bbc4e9506994de 0x20f48349056a0d7)))) (q (q (q (w 0x9ec191839ca0d3 0x7c3ac811ca0db 0x357c6fc8c6b121a 0x1d244e589cf11c2) (w 0x1474377875990fe 0x28f45d085210a2e 0xd4430d887b1042 0x5240b6816320d6)) (q (w 0x41a441e8ed1019e 0x16942b8483da0ae 0x20f60e9883ca0d3 0x8b443a82d51da5) (w 0x9e41cc8dfb073e 0x41be02380c4a0d7 0x4152838c4d513ad 0x1bbc4ed483d907a))) (q (q (w 0x23ca41ec83d20e7 0x100466450758b4a 0x36d66da8106a0ef 0x2384224906b13b9) (w 0x1ba46da8a6f13a2 0x7d40fb86aa8893 0x380e12d8e029b6b 0x177c1e183990e52)) (q (w 0x274c4ec89d513ba 0x204c2e68c850af2 0x41ae43c87bd10fe 0x1a9c26484790f51) (w 0x3cd41d8863f1906 0x2ddc43c901113ba 0x263c537886b10f6 0x39c231fc9d9139e))))))) (q (q (q (q (q (q (w 0xf0c1cc820d1c06 0x15fc31f47a99bf6 0x27542ef87a913ba 0x14744e989d113b2) (w 0x21e43de906b0a2e 0x18fe374837906a2 0x21ac4ee857f2021 0x35845f7839f14de)) (q (w 0x20f4224863f04fe 0x11264e586e917ca 0x112231fc0a11ee9 0xf940fe44498dde) (w 0x41b413d839d0ca6 0x35862c088e08f53 0x1bbc2248cc120b9 0xffa224c6ef016a))) (q (q (w 0x21c0624cc1998a 0x4046179904e9c07 0x3cac5f7829b0da9 0xfec2408c149e57) (w 0x413e664849907e6 0x4176179822d0595 0x110e53787c70885 0x1be037800d1959)) (q (w 0xe624a4c94920c5 0x34445a4906300de 0x1be82b86ef0892 0x682224c3411b85) (w 0x10d40a14d11878a 0x1ba40374dc38862 0x18d4024843c80df 0x40a657f90288093)))) (q (q (q (w 0x1bbc6218d611395 0x1bc76881671ac3 0x41ac0b18d60a0d7 0x36c2af4d6180de) (w 0x1d642c08c6b100a 0x272c4c788e110fe 0x3b440b387598dde 0x1484037814906a2)) (q (w 0x41ae6b0851d0a2e 0xd4483581630eb1 0x145c290806f0292 0x3b423accd610a3a) (w 0x1bc3ac816d02de 0x205a037c6ef016a 0x31dc34b47599d7e 0x3c411d8367049e))) (q (q (w 0x74c037423b81d6 0x31de2ef8f3680df 0x40526b0c0a91ee9 0x10d467c501585ea) (w 0x28c24f84a1018a 0x41ae0379072886b 0x26da836c4531835 0xc0a83cc5c10b86)) (q (w 0xd0c1b3507b84a2 0x41fe27984daa0fb 0x8042e8851519c5 0x274c49e83d90d5e) (w 0x275c37189db0dda 0x382443086f8a103 0x42044ee8f350cae 0x274c4eb85df0c36))))) (q (q (q (q (w 0x1b8c4ed8351179e 0x24f437686e913aa 0x6fc32a883290c3 0x17442eb85151a92) (w 0x10fc37189db0d5e 0x20ce1ec8afd1922 0x15e42cd8d0b11c1 0x10dc2ec85d1037e)) (q (w 0x27744828cf51e6a 0x2f3c4e985df1066 0x27441a888611922 0x1ba44ea86e313b6) (w 0xf6457e86ed1986 0x1ab41fa8dfe9067 0x1c8c571838f077a 0x1ab64e886af0e52))) (q (q (w 0x275c2ef861b1529 0x1ab44ee8bcf13a6 0x276c00583511dfa 0x330c37489d50dc6) (w 0xb545ec825b0dda 0x2b405a823305a2 0x3bc2430cafd1066 0xbcc4828009077a)) (q (w 0xb44138886111ee 0x20cc11980ad17b2 0x2c37486ed1986 0x2d457e89d10dc6) (w 0x2f72419cafd1e76 0x26f2430c233015a 0x170c4df4a958b86 0x38262e189c29a17)))) (q (q (q (w 0x20ce59a86ef1065 0x27ba840c5c113c9 0x17044f150838b82 0x20ce3778832a10b) (w 0x2422782cf0511b1 0x170c4e450878b86 0x3c1459c8b8ea113 0x422e2e089109e0b)) (q (w 0x223a846c5c113d1 0x3a261e98a631d12 0x31ca847ca6d13b1 0x3bf435650918646) (w 0x26440b68323073a 0x2cd41ec8afd1912 0x2b5c37480b50dc6 0x2df462946ad9066))) (q (q (w 0x424e2ef861b16fb 0x21ac200881f1941 0x37342bc87430932 0x10fc5be50958bbe) (w 0x276479a85df212a 0x276c30d86ad13ba 0x1ba457e89d50dc6 0x2b5c4eb89d3166a)) (q (w 0x1abc6e646ad9066 0x2b5c356845f1b52 0x2cd43748be51066 0x5bc65646ad95fa) (w 0x165426d46af801a 0x2df61ec85770ae6 0x2cd40068461152e 0x1ab657e86ad0dd2)))))) (q (q (q (q (q (w 0x27aa656cc9907b1 0x420453690958b82 0x17044f35097a11a 0x1ab637786aca133) (w 0x270284dc5c31389 0x2a3c53b509d8b86 0x3d442ef8a6d14ef 0x422a547ca0f140e)) (q (w 0x30d27a8c011002a 0x352410882a9181e 0x372433d508b8b32 0x32242cc8d492116) (w 0x12046b24dc987b2 0x1ba45be509f87f2 0x20cc56b8461152e 0x95c11d4b7d966a))) (q (q (w 0x2d7c660863b1b9e 0x128459680bf0d2e 0x3a468880128477 0x594142906920ba) (w 0x3fac04181e90b3a 0x422c72184a10476 0x306c61f8c2d0dd2 0x20cc2cc85d10bae)) (q (w 0xf6466189d11322 0x2df40068b350d5a 0x36b46408e008477 0x330c4e889911836) (w 0x35a2596cb3507b2 0x175c6d6885f1902 0x330c4e889910bb2 0x2d242fcb3507b2)))) (q (q (q (w 0x3c54154829f1f06 0x2bc24c80bf0d2a 0x332c7208e0d0c6a 0x17442ca83ff0b36) (w 0x330c4c8885f165a 0x34464e88b3507b2 0x2bc70680bf0d2d 0x1b8c6888f091866)) (q (w 0x217c5be800d1066 0x344659a86ad0476 0x3dc138810118cd 0x47c05a8323073a) (w 0x12642b2856903d2 0x390470686351fd6 0x166c5be88331996 0x2cb42e8859507fe))) (q (q (w 0x330c4c8823b10be 0xf6459a8d1113a2 0xb0c34b41018d5a 0x3c2461986531c1a) (w 0x344443481011902 0x40659a86ad1066 0x47e292852b1981 0x8ee24c85090ad9)) (q (w 0x1ab648185f719e9 0x20ce66585f71209 0x20ca08fc52d023d 0x413c2058c15090a) (w 0x40637781009207 0x117c356843719e9 0x9ec17d49059b5a 0x1bbc0808afc96fb))))) (q (q (q (q (w 0x3446219841a8203 0x41b2080c6ed0201 0x13545ba4d6987ca 0x4400a90869c03) (w 0x41b62e189749fd7 0xb7e4eb82df112d 0x170e08085c312b1 0x15b27f5c00b1fd5)) (q (w 0x21dc71384c30d5a 0x422435c86fb10b2 0x306429585150db2 0x2d142e88a951fd6) (w 0x427457e83d91932 0x1c52713cd0b2136 0x34845364b8d971a 0x389c28a850b1c12))) (q (q (w 0x2d1484d83d90ba2 0x2bf43758d0b0dc2 0x142c6d14d21a13a 0x1b841ec8c191a92) (w 0xf6469090890ba2 0x348657e8feb152a 0x174460c850b17e5 0x2bf454a8feb1a42)) (q (w 0x114c60c4bf387b2 0x8ec7d28d2187ca 0x2a3c5094d4987b2 0x34845018a0b142e) (w 0x280e37583d90a2a 0x35241ec8c990476 0x348411d4a8f97e6 0x2fcc1ec8a8f1612)))) (q (q (q (w 0x30cc2848a888477 0xf642e88bf30476 0x1426080895a8477 0x2b5c5968fe703d1) (w 0xb7c30c88449513 0x2b4019893d0c2e 0x17ac5b48fe70832 0x21164ea89d70cae)) (q (w 0x275c422908f13a5 0x2b5c05a8ec11512 0x306c4ed8c3f0a2a 0x27744e88c8915fe) (w 0xf642eb823b13aa 0x15b421f8bf3166e 0x211611d80b516ea 0x185c2508ee1197d))) (q (q (w 0x10c421b80f301ea 0x241484789d69513 0x152c21f8a8913a6 0x211427984db1aca) (w 0x276c61f8515016a 0x2fcc6448aff1836 0x17ac4ee89d107b2 0x36aa422c23b13aa)) (q (w 0x5c2544cbf31902 0x2477883c5077a 0xcc30b862d0c5e 0x4043788b690832) (w 0x21146e4908b0bd6 0x322457f8c1b1512 0x2fcc11d89d107b2 0x2dd402541718ae2))))))))) (q (q (q (q (q (q (q (q (w 0x2a64080817115ae 0x3a9a0b8cbf30476 0x10c45af84a10472 0x5c4279854b086e) (w 0x2a242f588451b92 0x2bfc0808c3f1836 0x2fcc11d8c8913a2 0x5c61ec85d107b2)) (q (w 0x25ac7b1909312c9 0x4044b4896712de 0x8ee23086ae8473 0x106608085c112b9) (w 0x17c2f782231e85 0x180430387150c86 0x345432283110612 0x177c72284010caa))) (q (q (w 0x1bac840904f182a 0x207c5b28877162e 0x14ac37d885910b6 0x2cd41ec85d10a2a) (w 0x1ae420c908520f2 0x5c484c90951682 0x41e453b909680bf 0x42042ef908d0d72)) (q (w 0x17c3758c95212a 0x42645a08b3507b2 0x115460c405f82e2 0xf6479e845587ca) (w 0x152e83c9085166a 0x17422e0c5c112f1 0x420c02f83d90a96 0x2cd41ec8c9902e2)))) (q (q (q (w 0xf8c827405f82e2 0xb2a08fc3d9023e 0x10fc324825b1a86 0x88c20089250932) (w 0x2d943018ca10432 0x219442c87d1103e 0x47c8468bed0c36 0x6fc37590810bbe)) (q (w 0x2cd42e885d70a2a 0x106483c9095210a 0x2d0484c83d900be 0x2c7a8411f82e2) (w 0xf6464c811e8a97 0x220208fc171166a 0x32642e885250a56 0x17c2a5811f07b2))) (q (q (w 0x17e0b88b35210a 0x17a08fcd210ba1 0x6fc7e241718dce 0x324456b452593ae) (w 0x1abe57e8a991b9a 0x2b456b8b4f0095 0x191c12d82cf108b 0x149442c893d16ca)) (q (w 0x195c5608bed05aa 0x274c482843f13ae 0x1b942eb8a990d5e 0x2bf402f810107b2) (w 0x5c44ee89db13aa 0x14961ec85d10a2a 0x24f2440cfb906b5 0x225c0df850915f6))))) (q (q (q (q (w 0x7a46ae8ad6920b 0x2fc0438905015a 0x33042188b5f0942 0x30fc4e98a990bae) (w 0x5c457e86e51986 0x174402f8aff1612 0x30f2482c3d90a4a 0x373c3938dd30306)) (q (w 0x60e37284d30d96 0x275c28482df1625 0xb7c422893c85bf 0x21c57e805f0202) (w 0x2a4671893c85bf 0x10c44eb84a105be 0x330c0c183ff120a 0x6fc3728a9913a6))) (q (q (w 0x4042e885d70a2a 0x149402f8b0915fe 0x5c44ed8afd07b2 0x17446b486ae8307) (w 0x60c65689d115fa 0x3204357418387b2 0x2cd20b8c18302e2 0x17e0b8805f0dce)) (q (w 0x35120b8c6e11689 0x1f4458b87130caa 0x186437c886510b6 0x2a5402f857918be) (w 0x39cc3a14183a112 0x1bac68581831c12 0x166484485790d72 0x30642ec81bf213a)))) (q (q (q (w 0x17c2cb8feb152a 0x60e84d817107b2 0xb5432a8d930e25 0x15e416fc6970d1e) (w 0x172a269c1bf00be 0x1be428988650222 0x88c26986190866 0x134e1ec85d90b86)) (q (w 0xc14836839f1515 0x2c5c1ac8f970e2e 0x219442d81110f6a 0x186421986f90a26) (w 0x15e42698b3305be 0x17640df85c300be 0xb7a269c6b907b2 0x21c452e86f90c32))) (q (q (w 0x193432a82df8e26 0xffc2bc84d30aca 0x30642ec81bf0b2a 0x1ae42cb8feb152a) (w 0x17c1ec85992112 0x170c111905289a7 0x3e5c0d787aa8a4b 0x1494599827b20da)) (q (w 0x1c4c32a864f04b6 0x1e6c3da874b162e 0x186c37c886510b6 0x1bac68584d31c12) (w 0x426c2bc86b90bd2 0x60c2cc90890b86 0x5c60b883d900be 0x14ac60c83e31661)))))) (q (q (q (q (q (w 0x3e942ca85970b9e 0x6be37982388307 0x34142868a030931 0x14b40c186eb17ca) (w 0x5c41ec85970b32 0xa469f418380be 0x1804301864900b6 0x1ddc40f8b65036a)) (q (w 0x33c37c886510b2 0x259c47e8f630bbe 0x25ac4aa88fb12ca 0x2c120dac10112de) (w 0xedc50e894d0446 0x8e678288370d72 0x28cc47a8cff1315 0xaa414f83990472))) (q (q (w 0x2a405f86951e2a 0x16642bc8ad903d2 0xf6402f81bf0b36 0x38cc3f98e6089a7) (w 0x8243f48207073a 0x6d42698b211f9a 0x1b842ec81bf091a 0x15a421f841f0dd6)) (q (w 0x33d431a8619010e 0x384408885991866 0x159428984a10062 0x304c23081830816) (w 0x16542cb8fa507fe 0x5c45c583d900be 0x2fc5c08b94836b 0x2a4c09081e9076e)))) (q (q (q (w 0x28d44798a27102a 0x11842898031036a 0x30cc250843f0aca 0x3e941ff840b1826) (w 0x16542cb85990af2 0x17c0c185d90b36 0x5c45c586e107b2 0x411c5d78742836b)) (q (w 0x285c5078a13140e 0x85410782131416 0x288438f895089a7 0x8e44c58a331452) (w 0x82c1e682830732 0x2f421e8639041a 0x6fc2cd81e90152 0x166426983ff0bb2))) (q (q (w 0xf642ca85970af2 0x444043805f0ad2 0x12642308b8b0942 0x81431c843c817b) (w 0x4de2898b21026e 0x4dc21f80bd035d 0x118425085130062 0xffc20584990aca)) (q (w 0x17a468284d30b2a 0x2e2c0da85790b32 0x5c42ec86e10dd6 0x17c1ec85970306) (w 0xeb41cb8988817b 0x177c32b8b95073e 0x23cc50f8a2d144e 0x384405e8a31146a))))) (q (q (q (q (w 0x15a423085130062 0x1264250843f0aca 0x341426983ff0816 0x1b843758b8b036a) (w 0x15e40b881830bd2 0x166c2ca85970b32 0x2f6373805f07b2 0x2f402f8fff07b1)) (q (w 0x185c1828830826f 0x1be405a8619073a 0x2d9452e864704b6 0x21cc43588710f6a) (w 0x15a44eb86570e26 0x17ac4ea8b3f087e 0x3cd42068c330932 0x15e408089db0de2))) (q (q (w 0x2bf42cc89dd0a12 0x16542cb89d107fe 0x2f44c883d900be 0x2be16180ae8203) (w 0x32446e58653017e 0x358c3c1845f1e12 0x219c2ca83ff0b32 0x165c0808c1b0bb2)) (q (w 0x274457e899100be 0x34220b8c3d9017a 0x277409b85d9037e 0x165c4c88c1b0b32) (w 0x2f44e883d900be 0xedc5f041838202 0x36a44ea8183035f 0x4040b889d710ce)))) (q (q (q (w 0xf642cc89dd026e 0x17c2bc80bd15fa 0x15e41db87188203 0x17c2cc813713ba) (w 0x27720b8c0bd07b2 0x17c1ec85991a12 0x27720c1c0bd026e 0xf642cc80bd076e)) (q (w 0x24720dac13700be 0x2b41778ad70642 0x1adc35a8afb127a 0x2fc44b81b50e2e) (w 0x60c0b886550d2a 0x21c24c856508c2 0x39040df84330c6a 0x14242bc885f18be))) (q (q (w 0xffc57e859913ba 0x17c2ca859713a2 0x2f44e9899107b2 0x5c608086e51082) (w 0x21943e883b71951 0x145461f8bed15b2 0x60c0d741b587b2 0x275c0da85d9037e)) (q (w 0x165c2bc89d502e2 0x17c4e8859913ba 0x276c09b83d91322 0x2f408086e513a6) (w 0x372c057865282e3 0x32c455f8976815f 0x1acc2bb8a9715ae 0x195416a80bf015e))))))) (q (q (q (q (q (q (w 0x27742bc8cb70d2e 0x10cc6488f090b32 0x16542cb83ff1866 0x5c422f8dad0bb2) (w 0x264402f81010dca 0xf6405e89d115fa 0x18046838824815f 0x275c682861b0bba)) (q (w 0x10042ec81bf015e 0x5c422f8c331b5a 0x165c4ed86e513a6 0x2bf402f859913ba) (w 0x40409b83d9017a 0x2f62b2849a815f 0x2be08086dd015d 0x240c548847f198d))) (q (q (w 0x421483c8b3500be 0x102c5794101815e 0x17c1ec8101209e 0x1bac2a5908520f2) (w 0x1d0a080c0af166a 0x17c2bc86b91c6e 0x16ac6eb41378c36 0xf6409b908315e6)) (q (w 0x421483c8b3500be 0x423405790990a96 0x420484a8b410202 0x4060578b350dd6) (w 0x420c32a86b905bd 0x17c2bc8af31ab6 0x35dc60c85d9037e 0x2cd42a590850bd2)))) (q (q (q (w 0x4de05783d920f2 0x192c13b827b1a61 0x2e3c1d385c10732 0x2b1c35c819103ca) (w 0x17c2bc90831cb2 0x421460c85d9037e 0x304c1fa83d90a96 0x5c60579079166a)) (q (w 0x2fbc16180bf19cd 0x102c25081711bb6 0x30642ec813707ea 0x421483c83d91aee) (w 0x2cd42f490950a96 0x5744714137815e 0x5c61888389075a 0x88c4268aab1685))) (q (q (w 0x5c42e0827b124a 0x1c4c32a864f04b6 0x1d2c40f8b1710a2 0x219442c885b0f36) (w 0x1ae46238cf30df2 0xf6457990831252 0x421483c805f0af2 0x423430d854b0832)) (q (w 0x9ec5da4171815e 0x1f442e083d716da 0x1be44328b8f074e 0x2b1c72c86b903ca) (w 0xfcc02f85792106 0x14ac2ec81bf07ea 0x60e05783d9166a 0x2dba0dac7d11549))))) (q (q (q (q (w 0xc447cb86a90222 0x8e60578419166a 0x9ec32787211ed1 0x249411c85c105bf) (w 0x21643da8877036a 0x2bc84a86f910ca 0x17c1ec85af0c36 0x2c043e38aa48473)) (q (w 0x10641118e2d0643 0xeb60df80af211a 0xfb46ec84790d15 0x4bc29187fd0ffe) (w 0x28fc51e8bed03d2 0x1714412884b10ca 0x17cc02f85af083e 0x60c11c86bd0d76))) (q (q (w 0x423424c81bf0c36 0x17641d689250152 0x102c25083d90a56 0x4204080813702e2) (w 0x2d0484a85e90dd6 0x10360579079166a 0x2a420687d11d11 0x6fc2e083ad124a)) (q (w 0x102c250852b0bb2 0x5c40c185af20f2 0x1bac840908d0c36 0x2cd42f48101026e) (w 0xf640578b41212a 0xc841ab43ad80be 0x6d441286030d3e 0x2bc84684190446)))) (q (q (q (w 0xb7c49241b5837e 0x16bc11c83ad036a 0x176424c81bf0306 0xf640b8852b0816) (w 0x17a484a907900be 0x40409b908d0c36 0x2d0459a86eb2102 0x2bc59a86e7015e)) (q (w 0x17e0578b350dc2 0x25a450d822306ad 0x406103867e815f 0x2e3a09bc00508d9) (w 0x4020b8c3b70d72 0xa8c042410183fe 0x252a0c1c0c50196 0xa645be40af815e))) (q (q (w 0x1a54327868f04aa 0x275c0d789dc836b 0x36f211cc8e113aa 0x3a408642df84f2) (w 0xeb6334812a8643 0x16fa1ecc05f14dd 0x714442440d9336 0x5742af4419839e)) (q (w 0x23c455449b80be 0x14260e989b889a7 0x22fa292c1d313ed 0x17c4cd454b8396) (w 0x17060e288e28b2f 0x3fda2e1c1cb1159 0x12c44bd45cb8962 0x3f2408b8a428b9f)))))) (q (q (q (q (q (w 0x88c3cc45e980be 0xbd45c0461780be 0x1abe0e989de8cff 0x17c4dc840d13ed) (w 0x1ace2428c14881b 0x170a38fc1e50bb1 0x40b44fc45c3838a 0x1eae2238c528f33)) (q (w 0x3c622a9c55313bd 0x71447247f385aa 0xbd416847fd83a6 0x3fc090813e903f) (w 0x20c63348c14904b 0x21d241bc52b15e5 0x14bc2ec484180be 0x212e04e8616908b))) (q (q (w 0x213618f82711239 0xe5a428caa716cd 0x3672426c399109a 0x7ec687485b846e) (w 0x25ea42fc16702c6 0xbcc7eb487183a6 0x25d42e7898490eb 0x270477786448b9f)) (q (w 0x7ec1ca48779392 0x2a9c4288ab902c6 0x1e663cc89fe90a3 0x39a2481c27903f5) (w 0x24161e982d5073e 0x25a2492c2d51f8d 0x25a2494ca1b0446 0xee2425ca1b1096)))) (q (q (q (w 0x17c43d494b8672 0x254602f8ce090f7 0x27f2482c90507ad 0x74c4af499b83a6) (w 0x285e02f8a749407 0x20c251ec05f1889 0x3a6c4e348319632 0x29ae02f8a6a9487)) (q (w 0x6ea0dbc05f036d 0x17c2e641bb80be 0x6e602f81b88b9b 0x15820dec05f0379) (w 0x17c2af456180be 0x157602f855c8abf 0x12522b1c05f0ac5 0x17c5ae449580be))) (q (q (w 0x29d602f8b4694df 0x313253bc05f1675 0x17c6214a8980be 0x2a3e02f8c409517) (w 0x29ca548c05f1919 0x17c3974a7380be 0x21e602f88788e5f 0x21f243fc05f10fd)) (q (w 0x17c645487d80be 0x2a9e02f8c6a952b 0x2a02083c05f020d 0x17c6c44a8180be) (w 0x2afe02f8ec49573 0x2a12560c05f1df5 0x17c6d04a8580be 0x2bee02f8c8295b3))))) (q (q (q (q (w 0x1dca57ec05f1f45 0x17c436477380be 0x2c1602f8cb490db 0xea2589c05f16f1) (w 0x17c56443a980be 0x2c6602f8e2a9593 0x2c1a588c05f1621 0x17c6af4b0780be)) (q (w 0x15be02f856e965b 0x31c2599c05f1ec1 0x17c8024b3580be 0x1e5602f8794966f) (w 0x316a29ec05f0a79 0x17c0d54b3b80be 0x2b0e02f8ac28357 0x2e8259fc05f1755))) (q (q (w 0x17c80b4b4180be 0x2d1e02f8b5a968b 0x394a5a7c05f18c5 0x17c5414b5b80be) (w 0x2d7602f8c7c9507 0x2fea037c05f00dd 0x17c41e4b6580be 0x214e02f8852907b)) (q (w 0x30e25b3c05f18f5 0x17c2214b6980be 0x17e02f906a8887 0x33525b7cd3d10fd) (w 0x120467d4b798b2e 0x254a5bec695083a 0x54c58947738ee6 0xd4015843c972b)))) (q (q (q (w 0x2e86019823c8057 0x5f6165817d059d 0x2eae0db8a511f6d 0x6ea36dc6e10db5) (w 0x1edc4784baf811e 0x2fce03b819a97db 0x146628c851f0fbd 0x176228fc1e71089)) (q (w 0x28ca5fdc5d70362 0x19dc03d4c399bb6 0x28cc1db88f080f7 0x310617488a6987b) (w 0x6e20d0c0e90341 0x5ac7bb4c43829e 0x122424281a2988b 0x4e62a383ff0272))) (q (q (w 0x313627180df0fa9 0x13be27780d30fa9 0x316e6bf847b07a5 0x35c012805b0e7d) (w 0x2da40dc82bd0576 0x29a604e876d14d2 0x44c09880d3036d 0x2da68378d4081a7)) (q (w 0x6f2631c4991389 0x1ddc39741bd8292 0x1754281813e98d7 0x31c61ec886a8a07) (w 0x3ba42eb4c7b8e32 0x32060e788a698fb 0x26b450781c517d9 0x320664081d313f6)))))))) (q (q (q (q (q (q (w 0x332641c3d90f8d 0x322e03f819b0276 0x232a646c1bf04c5 0x6ea64ccc810396) (w 0xb544204ca98eee 0x32d61328a94995b 0x110a65fc39f1081 0x14e451888cb0396)) (q (w 0x14de27d85150a6e 0x13ec28a81df0885 0x110a29bc53713f6 0x145429b88cb1902) (w 0x14c44ec453789f6 0x26b450785371462 0x10c4619453787f2 0xf4c120847a8a73))) (q (q (w 0x8cc54f4c8187ae 0x331e5d683769983 0x33565ec80ab03f9 0x33860b680ef1d25) (w 0x3d6c165825d05a5 0xe7212ec27906c6 0x19b45b64ce79eb6 0xd0c3934b6d8c9e)) (q (w 0x34162ef8a2699ff 0x341e05a8d830ee9 0x11a2675cceb0ccd 0x24797446988fe) (w 0x342e77a8d09801e 0x127c06380630555 0x34f654b81729a63 0xa0a69fc3991bea)))) (q (q (q (w 0xa647c8846d1eda 0xa0c66e8f208533 0x351673c8d8499bb 0x33f26a4c6331b15) (w 0x315434b86730c62 0x33f65c58ddb0d2a 0x1c2a6aec3111309 0x23da6a4c6331a92)) (q (w 0x6842b8402b8056 0xb4c08341a182ca 0x32dc05f84a09abf 0x102c05a40bf8d2a) (w 0x390c09b8dac9ac7 0x4de5c58cc90a62 0x33aa6b2c8390ccd 0x3a92675c26904c2))) (q (q (w 0x35ca35ac6b510d2 0x16ac36c4d698b32 0x16bc0f285d48b57 0x35fe2bc85be9ae7) (w 0x5a427c599109d 0x6e26c4c011002a 0x2c444a94d8b811a 0x25aa6c9cfd51302)) (q (w 0x181430082230bbe 0x319c75c80b49b3b 0x11fc7a2846d17de 0x1074391872519f2) (w 0x18c431986ff0d1a 0x1b8467e88671f4a 0x10d40df89508dff 0x125c03182d305f6))))) (q (q (q (q (w 0x152a21ac2d508da 0x6fc433c1d30bb2 0x21c21a849e99f3 0x19d47dc8cf914de) (w 0xdb4664820d1bd2 0x1a3c33982990dc6 0x1c2c3708cfd1596 0x364a21ac6d10dfe)) (q (w 0xbcc38e81071b0a 0x21f457c87751a92 0x1b7416a86e3010e 0x1b8467e82990cea) (w 0xe7405a4d938ce6 0x11b40068a970656 0x1b743718d93093e 0x1b8467e86730532))) (q (q (w 0x1bfc565868f086a 0x391c68f44358dbe 0x1b3c6a48d068dff 0x1bfc33a83ff162a) (w 0x1b3e7d286e11986 0x1c746a485bd1f61 0x2a9a38ec675073e 0xc045534cfd8292)) (q (w 0x3ee43b98b770f7a 0x7b4071887b10f2 0x337408381a11b0a 0xbcc1298083156e) (w 0x1c0c56b80131732 0x3e9454c871d0e4e 0x1b846618b530dba 0xb5433a86e30cd2)))) (q (q (q (w 0x1ff44a840e38d2e 0x2d4c07185a50343 0x3da071c69705aa 0x29ba129c5651e02) (w 0x94e129849f010e 0x82426d8a971765 0x3ee40948cf904a6 0xd141a1836d0e4e)) (q (w 0x38c368870b0676 0x1b3c1fa86310056 0x10d466186ff0cd2 0x1b7c36e86e30dc2) (w 0x2392015cb8b1f4a 0x25e2071c97b125a 0x39aa094cb4f1756 0x1ebc4a8425385de))) (q (q (w 0xac3798aa28603 0xdb60e585e88687 0x18e2095c3f30255 0x31c438a443584aa) (w 0x2c7c2df89d48acb 0x38a443c45e990f2 0x7cc0fb86488d9f 0x1be44168fce8dff)) (q (w 0x3cd4381c47b151e 0x276448589cf13ba 0x1c76678872e8e17 0x1dd23b9c6c50371) (w 0xb2c6f9860b1a46 0x32a305c27b200e 0x3f6a3d7c0a5007e 0x21f254ccad71b72)))))) (q (q (q (q (q (w 0x9440654aa3984a 0x1040918ada969f 0x2eae100871c95b7 0x15fc2e64bb3873e) (w 0x31c60888aa6984b 0x2732661c1490402 0x264428a8c2518fa 0x33c6406820113a2)) (q (w 0x145c28e847b2015 0x309463283d313b6 0x140c0a289cd06de 0x2c7c3e3880d19e2) (w 0x242c4e7876f0eda 0x272c0a48201131e 0x10411f820d02d6 0x140e66180b51b72))) (q (q (w 0x41c4da8deb112d 0xeac40d80930112 0x325c1da87390406 0x263c48589cf07a6) (w 0x92c64181190402 0x6dc11f895b04a2 0x341e10081490372 0xed41ea82930e31)) (q (w 0x2c5c39e8c970406 0x205c40780590fa2 0x2734612857f18ca 0x145467888010bae) (w 0x341c09e81450316 0x140c0dc81b70232 0x8044c7890b139e 0x8fc4ad80190292)))) (q (q (q (w 0x272c6618db90082 0x1512281c0b502d6 0x63e2188d41031e 0x21c3b98fd7020d) (w 0x4fa683c2010372 0x1edc061818f030e 0x6e4043803d1a0e 0x52410089d11322)) (q (w 0x2d46dc80411766 0x31ac1b7824b04a2 0x92e28189dd1986 0x12c44eb83cf0199) (w 0x29c4e68d1f936a 0x348e4e889910f6e 0x14ec4e686731745 0x15064e889910a82))) (q (q (w 0x15062a086fb13b5 0x1dc452e8d23112e 0x52410080870372 0x51428a8187041a) (w 0x62c39487270d6e 0x104661824b027a 0x2ecc28189dd1b72 0x21642a04ba3816a)) (q (w 0x1c040c745418a2a 0x341c2eb8249007a 0x264444b85410eda 0x1ca40a2814913a2) (w 0x4f40c587270d6e 0x36e40208cc30496 0x2d428189dd1766 0x61c5d180c51746))))) (q (q (q (q (w 0x104661824b027a 0x1dd2020c0b51b72 0x63e08481871e96 0x92e384834706e1) (w 0x61c3ba82a50199 0x21744ed45038212 0x4e40db85430ee2 0x92c281813d0222)) (q (w 0x27444c886b709fa 0x4e628a81490402 0x6342e687590199 0x80409c87270af2) (w 0x14544e68db9007e 0x90435083568273 0x1fd439c83d7099a 0xc1d584e5076a))) (q (q (w 0x1643898c970e32 0x15843e88b170232 0x205c40781b9036e 0x2b9c3b68b011002) (w 0x27742bf8cf1184a 0x242c4e785150272 0x272c0a48201131e 0x256c5d9801902d6)) (q (w 0x273405a8db90082 0x19544e889910f6e 0x4440c7813e8273 0x8040dc81b7010e) (w 0xc409f418f8292 0xfc06680cb030e 0x1f1c1eb82d5099b 0x80409c818f0eda)))) (w 0x2d46dc803f0082 0x1db470181b88273 0x8040c383d70f8e 0x63e6dc803f0292))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(21,1139547611097399503),(32,64684246725421799616766105),(36,4888595568657619472939853511205009),(37,14362820790),(39,109962371203209),(41,792729752825061391),(47,1117019163707097185),(55,9150620989088540336225),(57,72846193301954303540723881),(58,1693477169714372724),(61,8892321548159524642955),(87,93700606493217123155705906),(90,1753274),(94,8154447284910385840270),(95,8892393606853006991505),(96,626470506403817828721353949353),(104,14905473674646081077292),(105,10552798666438186573843),(113,11806925115755695177760),(128,76171182131329593450250374),(129,64383048328715367900954771),(130,8117409665079062012051),(131,1425454),(135,134700644655253),(143,68917073743779361231331531),(148,10552519497145680920598),(149,8707921672962785788105),(155,616564870211096047189250138316),(156,586848262867955138055753638033),(165,15089733908563463725062),(170,14351864159359312551942),(175,139104396075057),(184,4612231017210392608797),(186,119859250954395),(187,107214867234971),(190,8597218666330316988586),(193,61661120461090940959932552),(199,4340898693118975963313900717482032),(208,15033663536),(213,517946946456313882),(215,14020088508102268911645),(216,1085489020795371696),(217,9187564044325020401836),(218,8892393622247847714960),(219,157232310468630),(220,157232310468622),(221,157232310435854),(222,157240564826126),(247,80273610948643),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(256,1753121),(257,14905419600110310195234),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(267,107214464712872),(276,2069053383298060412922936460328966),(277,10847144912192706764806),(280,8892123369431062618246),(284,114857251103395489003044956),(285,8929210537655454359691),(286,1035927981128999046),(289,7302553858654636807934968194465862),(293,1103501218134016168),(297,8892204445222357557421),(300,75264524430413293931511944),(302,4766930814040091064588401508540555),(305,139103321718941),(309,10994520702001000833034),(310,10994736874783114616842),(311,10994736881380184383498),(320,123705326968925),(321,1053937981860438154),(322,1053944578930204810),(332,8634058125027982057643),(341,130302598029450),(367,69520134529876093897367686),(383,131953275027600),(384,16175136800),(387,139103321694353),(391,9187564032778806075537),(395,11289668611578937106450),(396,11289920815357093109778),(400,954879131560116373),(404,1089973376620331187),(405,1089971177462849682),(406,11585037196439035723823),(409,122408351372412926619615298),(417,1139547611097399374),(420,139103321694361),(421,134706416558269),(426,8670987648569691291822),(431,1058448729185902765),(437,65288746528717261354746001),(438,32989040033817),(441,136351858475160),(442,175925014822929),(448,7505387856700126030729720984199195),(468,2535548808413768866215935795871778),(469,14351864157160289263626),(470,76473450479738995181469900),(476,2515266397298923014271456770277404),(483,1139543211641249949),(485,5111711970866114490478215791067284),(487,1085485170021507217),(492,413),(502,14794739153262386675778),(515,1468216364308684806),(516,1468229558448218118),(518,70730425516595134570651674),(524,10470162465),(525,1035941177416278150),(526,8486466158039662133442),(538,1117024664621465777),(544,9335174022963675021472),(545,1139531660124684320),(548,139102986346675),(551,12175256455500821782538),(552,12175328513094859710474),(554,71032804631086303169601739),(562,1058470171944280203),(563,1053962173398221003),(564,995415378242396298),(565,1053955576194228362),(566,1053962173263995018),(569,1630361895557636173),(573,15089999657227509891106),(586,1504245711217672206),(589,1558296054712647739),(590,113813011087375),(613,1522266157712302098),(614,534843295611012576391082418311),(617,1134986279256711183),(619,891425031574052344718489354278),(620,995413179554291858),(621,1089988771796639890),(622,1089990970819895442),(627,8892109854235006476430),(629,921139219441970303187357696050),(631,16617236399593237087901235419493253126),(642,9298140877039728304144),(643,1855549574715605080),(644,123159127375905),(652,123314123386405014953541657),(655,123709487784081),(658,128657893703713),(664,9187505488733838868674),(667,1139543761196064882),(668,1058466323519627465),(669,9187505488733100589209),(670,247725469443760142),(676,1117015867454570648),(677,123155503644705),(678,1139544311085883549),(679,9150593986187239162008),(681,708169410360348741612343779360),(682,175934544412704),(684,109411771653780155100643355),(686,1558296054712647754),(687,1558296054712647706),(688,1558296054712582170),(689,1558295504352788506),(690,68727262249020),(691,792729753027223687),(695,32989308600346),(711,123314123386407213708361757),(713,2515266406971510306941989988876316),(715,347),(718,9335142492817742848157),(719,66196547657538609962229900),(725,9335169527061703041229),(730,41875225666782005104206695762565955729),(731,76473561110659443088392348),(733,563013731606028348),(734,794684),(735,12765628834750780792858),(736,119857237147681),(737,10470228001),(741,1080947479962837025),(742,1585320401323098144),(743,1080987069697179706),(752,194620672491619),(753,33067857343278268256500813882572209388418291269666),(754,62476231120297846895965134748079497250),(755,9003105586046356021395),(756,8634040047399969873946),(757,16242262243),(772,1139543212648358115),(773,596758131850873848794912817327),(776,128106460790951),(779,463901001343385614),(785,2535600816102142132265419658395682),(787,13282160193960348811304),(788,13282196226605859799080),(795,1117024664621465800),(796,1117024664621465768),(797,1117020816129196200),(799,1085463728873414795),(815,1612398074985767010),(818,10884029392041627942946),(819,13429788193594314162220),(823,1139534413400612981),(824,1139539913509036205),(828,1135039063399416012),(829,1080994218401956012),(830,1135037413930541228),(831,132502896386157),(854,76171477306278366437531848),(855,123159932780577),(856,819754099772031030),(857,74962293182703810289180872),(858,614092012926716688527108096178),(864,123709823328401),(866,117657408233487),(867,307042983687456028022492430370),(871,63779392602162),(874,9335169527061702738093),(875,1117027414004367540),(876,9335169527061703000269),(877,2039994),(895,199018785882147),(897,511805451490984387251145705099331652354082),(899,9335174030110165246157),(901,7626810005900735749208462808555560),(910,491552),(911,123709554925713),(917,76473708738656327737770163),(919,432),(920,14351864145614343323654),(921,120410415939723),(922,14499438098204019736582),(923,14647012050793696149510),(924,14315123789751604543522),(925,2312442300355490579888528234397714),(926,14942159955973048975366),(927,15089733908562725388294),(928,15089887040847405711394),(929,114852565094406983399596124),(930,231450889044006),(931,65288746582760457151651976),(932,3514655),(933,3547451),(934,11585073225236054728730),(937,931039112868096016611281748041),(940,23690879008),(943,3514649),(944,3547417),(945,1825580289944514897476308764278790),(946,3318043),(947,3416349),(948,3514653),(949,1441283836515573792),(950,3383583),(953,10552501459650112389146),(954,117659825176744),(955,3547423),(956,13893156879),(957,14647165183078376472610),(958,2515266397298923009767857142906908),(959,14499591248083033849922),(960,3187043),(961,136905372541104),(962,3186983),(964,3350823),(965,3186987),(968,3350827),(969,139104060121269),(970,7583686688),(971,113812742193227),(972,9298240005718076661856),(973,3547439),(974,2271877479334687806636249575604240),(977,3186995),(979,11326598117525976858630),(980,581900129672843494267743715462),(981,109412398870107956041179215),(982,60487216347533177735584826015986638892),(983,6494042131851751071879),(984,8633913992795529773222),(986,3547447),(987,8412728714190879137937),(988,3416379),(989,1085496716705767594),(990,3416427),(992,129207784038539),(993,9150404784419448447030),(994,80273610948709),(998,549957784193497929607120731413282958934050),(1000,3547457),(1001,12064621012759039246370),(1002,2028448957264014187361744988487686),(1003,3219787),(1004,14647165200672710262850),(1005,3318099),(1006,14942313105852063088706),(1007,15052993570294320398402),(1008,1035908187906162790),(1011,626472622208523650349258932396),(1012,1089951383434608754),(1013,12212194965348715659298),(1014,3481935),(1015,3514703),(1017,16175112241),(1019,1080944184179867760),(1022,15033663521),(1024,3383643),(1025,70729023460506727251017897),(1026,3514715),(1027,96768768688143),(1028,13355924648406880313355),(1029,702641815480746012),(1033,3514721),(1034,1116972981198831736),(1036,1053922586415644778),(1037,14942159963120948363279),(1038,8276139231400080858977336694308914),(1039,1085463728604979342),(1040,3449191),(1041,614088989948012807706387939480),(1042,65289927079803932852248712),(1044,2271889873848535090615370251567138),(1047,139104060407989),(1048,76473708761182573486997692),(1049,76171477306278366437540040),(1050,3481963),(1051,76472970819354333613318338),(1054,9150666050926625734753),(1056,4026925088),(1058,123709487841433),(1059,8412710713539151020189),(1060,130303873360014),(1061,72544035498868367010684970),(1062,73450656103665879947215002),(1063,5132048865549338369752181948137666),(1064,73449401725068867697614982),(1065,66528037503008),(1067,136355079839911),(1069,1040428282691068039),(1070,231455318769752),(1071,58639802126322834567553158),(1072,70729798237272470224715911),(1075,118757994463265),(1076,1859767),(1078,563016481593065532),(1079,136355885244595),(1080,123157785034785),(1082,1085463728806281351),(1083,896344759624742151614636867626),(1084,416),(1085,420),(1086,424),(1087,428),(1088,11437945196085938413606),(1092,75264044999739702894657693),(1093,72846340947973834312057026),(1098,131956429406352),(1129,9150670554527394300072),(1147,113812943519879),(1148,896376796195283413657660768326),(1150,819735405792378934),(1152,837749804301860922),(1153,7158178969948368552070),(1154,11806790008317905551392),(1156,927821796849270862),(1158,14315123807345938333762),(1160,981864992377716826),(1162,11142315338119445266446),(1164,1139543212647915689),(1166,1026919683100868776),(1168,282270278373146871828672757766),(1170,1360184405720948774),(1172,8855473083357954695207),(1174,175925820129309),(1176,1135006073687965820),(1178,86447494243346117275418638),(1180,9335151511563211866289),(1181,2292159902540046336915620455915554),(1183,18777373921608059592012762774524723234),(1184,2028404386283927211470834052063238),(1185,5132063721132262610148021472133314),(1186,57128644878783260614418486),(1187,1062978718233125003),(1188,58639839069354977142194310),(1189,2515308499047396165929477815418908),(1191,927841586380546102),(1192,393248),(1226,103915594293390),(1229,136354475212833),(1230,481935743771099215),(1281,123157516566561),(1291,74962256181087482048905248),(1307,1080987069697146934),(1308,1117024662808625249),(1309,1117024664017289336),(1310,50583642456090),(1311,196819561537571),(1312,2629919),(1313,9298276038911934242894),(1314,1693419988063027285),(1315,9298276025712023183453),(1316,9150621011627119288416),(1317,136351858475181),(1318,157783945510944),(1319,9150666047626010296409),(1320,1288079525166710806),(1321,86447346669393527331102742),(1322,113813010899089),(1323,29058531360),(1324,19260637216),(1325,102816283074587),(1326,3449209),(1327,3088705),(1328,544999333565956128),(1329,175929444007953),(1330,1008908577555570715),(1331,8412692696941886718105),(1332,1022662088029662530512739385376),(1333,4464634536726975152160),(1334,309521584070648513799190675530),(1335,2147663886),(1336,3416435),(1337,8121122904),(1338,26390426730510),(1339,68722698223645),(1340,3383611),(1341,1080990364070625377),(1342,2028448957264014187371642338213922),(1343,3481959),(1344,517972787932479526),(1345,8121024600),(1346,544999334170386520),(1347,226507516444776),(1348,247725469443735566),(1349,53332488683552),(1350,15839617219),(1351,68727597850712),(1352,3691397142),(1353,8053940323),(1354,32438948806682),(1355,13892804747),(1356,64684468167427022296006790),(1357,129206509478030),(1358,118211392708743),(1359,1058448728514674830),(1360,11142297321521979711530),(1361,59380809154602),(1362,175929444130848),(1363,2147696662),(1364,1080949679992578107),(1365,13892116495),(1366,11806898077660827050016),(1367,76473745650166568704188588),(1368,1288082825849298958),(1369,1010267275345448851108805279782),(1370,11437828105237896060950),(1371,15033565217),(1372,63779392733266),(1373,981898531575742554),(1374,132505983885488),(1375,6509953049),(1376,32438814507037),(1377,1771099123350495248398),(1378,1288082823433101326),(1379,1135028616763613340),(1380,517972787932512298),(1381,139104396075240),(1382,1139543212648317130),(1383,9150688575524651630772),(1384,3121505),(1385,136904298405921),(1386,1139513522008596634),(1387,117657543196806),(1388,1288059731944095769),(1389,6752269527285920596103),(1390,8670811988390934077609),(1391,3449143),(1392,9150688561780017922200),(1393,9335169527061367455956),(1394,76473708765680674817933492),(1395,29319845736440270149648410),(1396,13356375013869389955087),(1397,1134987379708313724),(1398,1008886590141939808),(1399,103366643630131),(1400,932341891634348167),(1401,9335079445721964413122),(1402,1139531116141191322),(1403,139103322202272),(1404,3481903),(1405,68727262249052),(1406,10552519480646496944142),(1407,14765744323),(1408,3383607),(1409,2629943),(1410,32989308665882),(1411,3288653839),(1412,16980418780),(1413,2547999),(1414,963870386218524806),(1415,1058448728716075162),(1416,463901001410535438),(1417,27808651491857247890653210),(1418,9335079443522806939842),(1419,3416445),(1420,26391433527334),(1421,8276163990502950379972210094309442),(1422,113811198763143),(1423,3416411),(1424,68916704763853643288092819),(1425,127008023109774),(1426,175924612169745),(1427,1121524414682103910),(1428,932341341543014539),(1429,121508719665298),(1430,53332421484570),(1431,1035945575462789254),(1432,68917073707743966135894176),(1433,3154296849),(1434,43432856961041),(1435,871584748658467005220858331168),(1436,138548934582331),(1437,62126433886240),(1438,1089973374874959933),(1439,76171477310785264599113816),(1440,66528037625944),(1441,13208413754460270542886),(1442,9298276038914215903320),(1443,563013732679901276),(1444,14698438810),(1445,96218677321870),(1446,8634085096041432768608),(1447,6826056503580221882504),(1448,9298086821201158496334),(1449,139103322202328),(1450,1008926173768187931),(1451,842269899086766219),(1452,932347939015483531),(1453,12987070831177165439005),(1454,563003285641101341),(1455,132505715417264),(1456,3481969),(1457,1135030266030686301),(1458,3154378769),(1459,50031738748950),(1460,42041460303315733231494202125970423948),(1461,16174678121),(1462,76170997623352613229904026),(1463,50029926785038),(1464,972895727079022663),(1465,1080992567254663265),(1466,990912328639144083),(1467,3449203),(1468,563008783400951837),(1469,968389381894357081),(1470,4888640139939716502281388394299568),(1471,16644890744),(1472,16174678125),(1473,2150183021712667094620374800023562),(1474,132503567728809),(1475,118211392684167),(1476,118761685803158),(1477,1695939),(1478,563013732343971872),(1479,563013731270230048),(1480,1058466323049865370),(1481,1053941280395296874),(1482,27808651491857247890653213),(1483,16643981414),(1484,136905372278929),(1485,2039910),(1486,1080949682140356636),(1487,7969898772231695442056),(1488,1035927981128999055),(1490,16107061360),(1491,1135037413930401964),(1492,933990),(1493,1753148),(1494,102816753819802),(1495,1288072926284922897),(1496,1825612478804273427330400673480719),(1497,1753277),(1498,131953073455153),(1499,2028404386284037923462673126735878),(1500,2028404384168011861222355525255174),(1501,2170465435547780508135207559380998),(1502,136355885252787),(1503,131951059410991),(1504,1693419988130209817),(1505,983142),(1506,136905372336297),(1507,2039922),(1508,16644989048),(1509,983154),(1510,8670811983992216232071),(1511,933942),(1512,2213825487468602064910),(1513,113810661818503),(1514,13651153631026661179442),(1515,1053944579265749130),(1516,932341341542989959),(1517,113811198918791),(1518,8633913992245169733770),(1519,9150639005139001606187),(1520,14020088508102268911676),(1521,13208332681418425950255),(1522,16242229475),(1523,129207784136843),(1524,986402131606552718),(1525,123709823819987),(1526,599231896087750702533513723932),(1527,1139543212648317098),(1528,15101239507),(1529,66496823744058005491163275),(1530,9298086840444423774301),(1531,1089984369185931361),(1532,1139544862318485724),(1533,1085491218274975904),(1534,8412710712439907877058),(1535,113813010833543),(1536,13651108582383788974135),(1537,117657408774241),(1538,2454431560583041301546289728946210),(1539,1053937981860438171),(1540,175933739204640),(1541,76472970792326687528386754),(1542,986406529451647123),(1543,1117027414004408500),(1544,1080963428250878096),(1545,118211393175753),(1546,9150670557827942875336),(1547,284756435760206043108948066333),(1548,8412728726839155589314),(1549,9187505493132019597506),(1550,846779546028318867),(1551,8412728728488423030978),(1552,8412728729038447247554),(1553,842269349196734606),(1554,12987070831177367224352),(1555,76171182140359338062487722),(1556,1094477526070542490),(1557,139104060407869),(1558,76473450479740094625972418),(1559,1035945565730758695),(1560,68916594038347704447410317),(1561,129207314800838),(1562,1139544861244612796),(1563,1085496717980688557),(1564,8929309628390047711346),(1565,120410617782426),(1566,1135040157474242621),(1567,8412728726838417309849),(1568,1089950282312196145),(1569,1288061931168702478),(1570,68916852234211894783967389),(1571,1026942225639629000),(1572,563003285842837578),(1573,824254950418817166),(1574,16617236416925606785221221818539524102),(1575,175930249314333),(1576,8633918497494601515146),(1577,13356005721448725102666),(1578,136905372786864),(1579,16174096433),(1580,13873392827809613414432),(1581,53171655380214419114575678724651630624),(1582,12765628834750780792861),(1583,9298244509318241878237),(1584,134702725243050),(1585,1089982173786554446),(1586,12765709902292852490266),(1587,1026919682631098536),(1588,68916815309192502525001883),(1589,287),(1590,102815746965565),(1591,7505115550093248009750285254524978),(1592,10133700634),(1593,76473192009122789901680778),(1594,123314123386402266375880770),(1595,109412029908202684592807978),(1596,123709823385689),(1597,68726725247036),(1598,8412728714191080497305),(1599,1080977172481187894),(1600,123624471534807938846965792),(1601,321),(1602,563003285842886688),(1603,123709554892945),(1604,8929237562002467578061),(1605,4462667440744359578133654846775441),(1606,139103321694241),(1607,53332488683545),(1608,13893189767),(1609,15101296673),(1610,15101296729),(1611,175930249486368),(1612,16241279009),(1613,130307229155533),(1614,1247046469598402444111371694857565554346160134192789567782743683227720),(1615,1089970077414260850),(1616,13208413754460270772294),(1617,130305953980587),(1618,11585037213481465954351),(1619,1558296054712582203),(1620,238046415077390),(1621,986391685037965469),(1622,11878760480),(1623,14315123789751940145186),(1624,1094495119531794579),(1625,76473487400253688167121097),(1626,481917599077490714),(1627,132506990485703),(1628,15101239456),(1629,132506990280809),(1630,1288072926284955665),(1631,12683968544),(1632,8670811988390866698375),(1634,76473708761179824573751496),(1635,9150427335406357004440),(1636,1053962173465329862),(1637,1135039612953886924),(1638,1135039612953657449),(1639,747805852612901954708832616486),(1640,13892698187),(1641,1135039063264878779),(1642,512565815771121345115649622159),(1643,11807051246232075100192),(1644,123709823361169),(1645,123708816728209),(1646,1053956123936522411),(1647,123616539322239865447612450),(1648,70730241049204429214081162),(1649,4464621029226359152672),(1650,1080983767806246939),(1651,68915671624570731549229210),(1652,2332724719933924086383570313297926),(1653,168798665395774055638519414805783537401862),(1654,14942272563556993163270),(1655,8412728729037172129949),(1656,1020128184492794565959605002331),(1657,8412728726288393060509),(1658,1135039612953886923),(1659,10994736881380184383515),(1660,14496759841),(1661,579425459663930110101102878920),(1662,10402136086),(1663,1139544860908789941),(1664,1139544860908806301),(1665,66499000730108219589451930),(1666,9150638968851158327395),(1668,68915929865478614002499726),(1669,596758131740044746872449204366),(1670,1639378441600868396),(1671,7158129430352400441490),(1672,1049465170840576134),(1673,1139544862318362829),(1674,13208413748962376736809),(1675,4381495706021261461097490666356870),(1676,1089975025887764626),(1677,68916815340722098231640220),(1678,8043627195683057139850),(1679,529900603135401433259129765985),(1680,68917073739274662092333259),(1682,1558314196654506013),(1683,1139543212648267957),(1684,1062978719844114637),(1685,103366642786331),(1686,544757697290793403921059741836),(1687,7383693401798483610300883088785451),(1688,71636492556932600411832456),(1689,8929066404872709161106),(1690,34458075586179676921987090),(1691,175925820301344),(1692,1085496717980950733),(1693,109412029912708484048838735),(1694,981898528690495634),(1695,8043712764626873958556),(1696,9335079443521531822237),(1697,21476286496),(1698,8929070911222122463402),(1699,1040445326933483655),(1701,14905419600110645796898),(1702,175928370495513),(1703,1139543212648243401),(1704,122105197364106410166902818),(1705,1441290985154633760),(1706,63140865388219903370051416335550316610),(1707,7564079388915934544008),(1708,277331515939561726010775109666),(1709,1085497267870949576),(1710,8855274888140710928435),(1711,93469629595694),(1712,1085481321395208337),(1713,113812943986874),(1714,14315231909132372639788),(1715,6383294111765278867592),(1716,5132048863433349210006662137102540),(1717,73148646126798443791212718),(1718,1013430876867133593),(1719,1058459725644292241),(1720,599233709255209296722970951818),(1721,1139534415279661201),(1722,1139534415480660029),(1723,1085496717980852429),(1724,846779545893945483),(1725,175930249535520),(1726,102816485294234),(1727,12766142253354638237722),(1728,9335169527061300076717),(1729,1139547609687875765),(1730,8929070911221921120426),(1731,247610677356250354299502420008),(1732,107212048482320),(1733,1288055334098911249),(1734,1612416766616059942),(1735,14462490561363849658374),(1736,1094478076094660755),(1738,15101263965),(1739,1139531114798727325),(1740,1049465718582927530),(1741,117269494126185788209430562),(1742,886438214855515747064765530159),(1743,139104597278893),(1745,130306826453197),(1746,1139544862318100653),(1747,129206509478086),(1748,623994928667413969166757707983),(1750,1035947225669820618),(1751,1058466323519676623),(1752,1040451924875927757),(1753,792729753094307879),(1754,203417369329699),(1755,1058449279075868826),(1756,963873135131844742),(1757,1085463729074946190),(1758,8486322025257252274310),(1759,120410416398475),(1760,8929215044004330725581),(1761,7416487435122425118868),(1762,896312544523829383),(1763,8412701696994047139994),(1766,120960977551507),(1768,1117015867454570701),(1770,2454461274771351914339831692976134),(1771,8634058129426230116553),(1772,15089945614031377539106),(1773,139104396075184),(1774,8117553796212002873523),(1775,1338782651207984607975840436797446),(1776,71032730812578761746538634),(1777,1612345298024734790),(1778,7637672708777528352904),(1779,100065289355297),(1780,109413622153383),(1781,932341891634348177),(1782,8117414157133615882380),(1783,119857237680263),(1784,7637771781922016583734),(1785,1040428282691272873),(1786,103366643761299),(1787,544755278406032920444406988938),(1788,1288079523354746894),(1789,76472970648196653763477643),(1790,96218677100583),(1791,76472970792326687394119834),(1792,990912328974688403),(1794,1103514961828012178),(1795,132506990272685),(1797,896344759033901351275193958474),(1798,1049465171377447046),(1799,6309507128873035325576),(1800,873796744135131270),(1801,2535548817784198423396314847182882),(1802,1896081971362013287),(1803,9335151511563211866284),(1804,8929066404873044705419),(1805,7158124910807975280774),(1806,968387731553378443),(1807,1103507265045233832),(1808,1135039063399309484),(1809,76169041687463665823301664),(1810,2089335797133173826439968242941962),(1814,1396179110363324454),(1815,837769592356388891),(1816,29922832695026112912244742),(1818,76472675473257231524511897),(1820,1693422187489157224),(1821,72846193324476700395323568),(1822,123159664254993),(1823,1089992620221554834),(1824,9298244509316563935374),(1825,1035947225669755014),(1826,13651113095330943262770),(1828,129207784546474),(1829,113259361722383),(1830,43433863675926),(1831,7563957791726800871560),(1832,1080966175620202523),(1834,1085496717980573866),(1835,1008903082950590497),(1836,76170628652458287556034715),(1837,21476384800),(1838,163425616307353245215308726278),(1839,122406174435908355400884239),(1841,1062949579429642294),(1842,8412526042313250930856),(1843,837748702038319162),(1844,7158183480145401471146),(1846,133055739748507),(1847,76473487157030168680571050),(1848,9335169527061367193780),(1850,132502963724459),(1851,986399381686542483),(1852,102816753819818),(1853,101716571013289),(1854,65289410570967669760229511),(1855,139104395583661),(1856,842269349196808334),(1857,1139542662825058485),(1858,76171476923427309207920729),(1859,8265123232005697019962),(1861,8412728725738905682080),(1862,123315045737123898500702274),(1863,96768768655375),(1864,4746529559774594979481672800354320),(1865,8634062630277010899082),(1866,73146948904731627220058258),(1867,1053955572166901857),(1868,981897978128900186),(1870,1139547611231781052),(1871,8486321992267675230262),(1872,788223404620783751),(1873,1058470170803527855),(1876,96768768532615),(1877,1085496717980590253),(1878,1058466873409249419),(1879,15101263905),(1880,8264983604474263158880),(1881,111225787635561995961163824),(1882,13577348635934797389871),(1883,65289410570967669760229521),(1884,1139547610761617589),(1885,132506721837225),(1886,911198831170329092483483123760),(1887,29059588128),(1888,990912328639144093),(1889,13355929156955920621615),(1891,10200989720),(1892,623996742093032377855321178280),(1893,1008923974476701785),(1894,1117015867252736089),(1895,9298212923638247186507),(1896,100615112966278),(1897,96768768655499),(1898,9298167885994451165280),(1899,8412728719690920362137),(1900,1080977172749623354),(1901,128104850071694),(1902,8634058125027981770890),(1903,8634058125027780444298),(1905,58639839069350577686372486),(1906,918845935957803149),(1907,123709756276893),(1909,65288783476248604570755208),(1910,927841582420713487),(1912,5132063721132262569601880192155829),(1913,616555801939071663091001532552),(1915,1288079525166710798),(1916,8634067138824709456076),(1918,1080994218401956011),(1919,1582191371073917348503010435743750),(1920,128657693171867),(1921,1058466322848276625),(1923,13208386729564038815782),(1924,129207314800782),(1925,1134986279256858703),(1926,7896057746693142413469),(1927,927827294809759772),(1928,1139540462795194525),(1929,130305752514731),(1930,623996742093032377854448730280),(1931,1080962878159519856),(1933,8892384588107202551974),(1934,594245071879327059109264850984),(1935,579425459663930110096941596806),(1937,1116971880479072335),(1938,9298276032309361516649),(1939,113812742463633),(1940,720655664367935503),(1941,626472622208528154501192302766),(1942,9150639029324163661929),(1944,1116991675178483832),(1945,1135024761962668147),(1946,1135040161366614133),(1947,13355924648408021327914),(1948,1035945026109628550),(1949,129207314800775),(1950,119311441715402),(1951,139104395591853),(1952,981870491076845706),(1954,139104395698349),(1955,1085491220020011184),(1956,8855446074956612452486),(1958,1139540463198101692),(1959,68917073748281861346967709),(1961,76171477310752275358351477),(1962,74960337634145321691955320),(1963,1062978719843836079),(1964,124806650757288),(1965,8412557571359201657000),(1966,1026919682631073959),(1967,9298249016208954138736),(1970,950362888018804883),(1971,981902374900310045),(1973,108203325485551235583762502),(1975,1693419988130340967),(1976,8670843516337842946223),(1977,990912328102273181),(1978,1085463728873414798),(1979,68915671624569631903293594),(1980,986403777450582091),(1981,386605299826214757733571640212996262854666),(1982,6936818042713054355603),(1983,123314603015258981706301506),(1984,74961702841849758124408984),(1985,8154375214670621786268),(1986,824254950485901447),(1987,1657454966879428712),(1988,8670987630975357599883),(1989,626472622208523650349258932401),(1990,9298240006267967250602),(1991,120410617364555),(1992,13892935819),(1993,132506654736553),(1994,66195846802871445708161179),(1995,1396179110363324438),(1996,1139513522210095258),(1997,409871001766641678),(1998,12765628837499559862301),(1999,927840490828922958),(2000,119857236893723),(2002,1974501),(2003,8486484121854260568154),(2004,8265123242997524987979),(2005,1026919682966642856),(2006,117657945169943),(2007,8633913996085943459883),(2008,1008905284121591904),(2009,544755279439118145865691332752),(2010,70729023428980979902242951),(2012,117659959230487),(2013,1035926881885814886),(2014,9150620988537844391975),(2015,139103322177693),(2016,119859855179931),(2017,1049464069583937707),(2021,10847144907794660253719),(2022,7932973744041330139274),(2024,1067478468093370536),(2025,856725236208822016331158773818),(2027,792729753027199111),(2028,108203104088588605979025455),(2029,846779546430816403),(2030,113648177709826069249294394),(2031,129207314800655),(2032,1666447868389384290),(2033,1139528366154014888),(2034,8855491099955487432747),(2036,1135026965348057115),(2038,1914089222441812010),(2039,932341891634380939),(2040,1058466873409659027),(2041,132506654941360),(2042,824255500577259655),(2044,981883686357368922),(2045,85772108308513),(2046,21139783712),(2048,13356528173640116355114),(2049,15680817926927519858730),(2051,1085485170021507247),(2052,9298240005716868702286),(2054,69518621698681124309262435),(2055,792729752825872427),(2056,1085468127255666827),(2057,1139543211708489904),(2058,8892118861434261217419),(2060,9298212957725321977899),(2061,123314603015266129202921497),(2062,1499256),(2063,981886983817609243),(2064,1053939631262097546),(2065,1035941171577012321),(2066,1053955570086527073),(2067,940872213253382008009491488797),(2068,581900130890490747562029564038),(2069,9335142502161846821044),(2071,132506989699121),(2072,9150598488137263218840),(2073,1117001568769474638),(2074,1288079523153321998),(2075,1134992876326101017),(2076,1080949682677350433),(2077,68917073739262014017183889),(2078,120409610993820),(2079,7158178974346951868550),(2080,76171182131326297667141807),(2081,59485062437019639940388342522091995207),(2082,1008892084880678937),(2084,9298212923639857995875),(2085,1414163272303001629),(2086,13208765039629923311714),(2087,74962293200719308108980422),(2088,6494033124652764766344),(2089,1360149213027319846),(2090,16107626608),(2091,1523895),(2092,76171182131347190535807123),(2093,8412701696994047139979),(2094,1085468127255675049),(2095,5132014196578408429393584810639514),(2096,58639802099289691528446086),(2097,58639839069354975732777094),(2098,55616380669045303061651592),(2099,113261979508833),(2100,1139531116342124698),(2103,7416311777693990502540),(2104,1080984321253335152),(2105,16644497528),(2106,9335169515515353694236),(2107,1053962173465329735),(2109,1080965627274166416),(2110,6973693518111768363158),(2111,1089990421198299282),(2120,626468388938756412872705859722),(2127,8929291605748087439565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4441eb8a41036d 0x524100818f027e 0x30920c7cdb9007e 0x1c943e789dd1026) (w 0x1454100824b07ae 0x27740c687288a07 0x6dc3b68cf1018a 0x52410081110062)) (q (w 0xfc5d9816b1396 0x63609c80b51b72 0x27746128a57102d 0x63409e818b0e52) (w 0x8040c785150a06 0x1045d9816b1396 0x273405a8db9007e 0x4e44e889910f6e))) (q (q (w 0xfc0c380cc8317 0x276a0c7c2d51b72 0x1ce429d82470dfa 0x30c1d583b500fe) (w 0x21c02c83d3192e 0x6dc63287d114ba 0x200440b88110372 0x27746788c250eda)) (q (w 0x63409e824b0e4a 0x263c48589cf0a2a 0x5ac4e581490402 0x27346dc803f12b6) (w 0xb544e889910f6e 0x10409c818b031e 0xb5426680b51766 0x10605a8db90316)))) (q (q (q (w 0x1eda09cc3bf1e19 0x1020c5c9d11322 0x1ae458d418d83c2 0x173418c851d0a2e) (w 0x1ce43a085790f46 0xcc4147819d0772 0x1f1c40683d3073e 0x1dbc3b680cf162e)) (q (w 0x6ec5448a75025a 0xdbc088803113b6 0x242c4e78147027e 0xde44ad8201131e) (w 0x21c025823f02f6 0x92e12880cc831f 0x4b4102814500ee 0x6340c780ff1322))) (q (q (w 0x7840c589cd008a 0x140e21e8c30899b 0x5141288257019a 0x42c2668031006a) (w 0x7844e88991031e 0x634022818b139a 0x13b453487de831f 0x276c1eb86fb0f8e)) (q (w 0x275c1e78c8b0a76 0x12ac25884a50af2 0x295c40b88650b9a 0x263c48589cf1322) (w 0x27340f0820113a2 0x14540c6820d0316 0x4f40858544899b 0x1a5c21bc257086e))))) (q (q (q (q (w 0x9622a0c04503c2 0xb744eb854106de 0x24f44da84cd05aa 0x29405380310066) (w 0x219212cc0450316 0x10dc37e81111952 0x14ec4ed86970c32 0x8044e889911c9e)) (q (w 0x21c022818b03c2 0x214a21bc18f0a2a 0x1fc29d89db0402 0x63c28a89d11322) (w 0x784066843713ae 0x3fc0cd4437808a 0x17346f28579040a 0x295c2668817136a))) (q (q (w 0xb5417880bb127a 0x63c28a8259086e 0x27340f082011322 0x2ee0c680450316) (w 0x1fc29d885313b5 0x8044e88991018a 0x63e05d804503c2 0x4b401c85030189)) (q (w 0x51c0a2810b01fe 0x26441288255031e 0x2ec02281e113a2 0x2ec02281e10196) (w 0x275c1e780ca831f 0x11410681e1031e 0x2d3c0a3418f8176 0x145405d804503c2)))) (q (q (q (w 0xe421e4259831e 0x51410283ff079f 0x94412a807700fe 0x42c07f80cb018a) (w 0x2ec0c7851504b2 0x1140f089d11322 0x11fc83783fe8177 0x3fc56b827500e2)) (q (w 0x1f40cc819f0216 0x2ec09c89d11322 0x63e0f080410096 0x14542e687590195) (w 0x1dc54c42598af2 0x1043ba81090332 0x12c05d813903c2 0x2eb43ba418f831e))) (q (q (w 0x784020819900fa 0x9d602580bb0272 0x1dd413a82591dd5 0x8040ce819900fa) (w 0x12c05d8139139a 0xfc0f0818b0082 0x359c3ba4041831e 0x78405d80410212)) (q (w 0x1c2a020c18f007e 0xc64175869b0446 0x1e8c3cf870d096e 0x1ce43bd83b90fba) (w 0xd6c14782410406 0x145c1eb83d306b2 0x3bcc4ed85cd0a3a 0x1f405c8775065e)))))) (q (q (q (q (q (w 0x6740cc8579090e 0x297456f87c7101a 0x1dc43b680cf01fe 0xc40dd8db9025a) (w 0x242c4e789910222 0x256c0598201131e 0x27340f0817b06f2 0x12c05d81390316)) (q (w 0x21fa0c7c041010e 0x145454542599026 0x6642bc80b9027e 0x27340f08201033a) (w 0x12c05d81390316 0x347a0c7c18f0082 0xe6213ac03f014e 0x1f413a8ad700ce))) (q (q (w 0x63c07f81090eea 0x2ec09c8041031a 0x12c0f0818b139a 0x2ee41a887c8083) (w 0x1c720c5c6570ac9 0x3ee4548418d873e 0xe7c35b8e16831f 0xb3c5d082ca84eb)) (q (w 0x10f653f887c886f 0x121e49e82010f29 0xcaa25bc20112a1 0x14fc64344cd81ea) (w 0x15063608af30a07 0xd6c19880d90e75 0x1f443da83d306ae 0x254439782e705c6)))) (q (q (q (w 0x151613d89048a87 0x80448589cf0a85 0x1c26025895b06f2 0x1d12385c4011501) (w 0xb9c1dc887b0662 0x1f1c1e983d7051e 0x242c4e7817b07b2 0x1cee38683790402)) (q (w 0x157c25d84c50fb9 0x21e458f8581165a 0x2b2442d89d28abf 0x2b5c0dc83ab00b2) (w 0x8044c7890b02da 0x15044e647458292 0x3ee43a289cb0abe 0xe540a4806b04b6))) (q (q (w 0xd5c1ad8305072e 0x21ec43f8adf0e92 0x27541018739112e 0xebc16a82e705d2) (w 0xf5c2a2839f051e 0x242c4e787c707a6 0x2744100898f1322 0x121c384873b11c2)) (q (w 0x1ae1ec804b12b6 0x225c1ad80411f71 0x313c17487b511c2 0xf643e389510e5e) (w 0x256c100806b13ba 0xa06140823880d7 0x23844ee85910471 0x1f1c1008e5a8473))))) (q (q (q (q (w 0x16463798a928abf 0x1914384c68712a1 0x20d41008d8504b6 0x2aba39dc04b10fa) (w 0x164439d47458422 0x1b74340863d0e8a 0x14741d7893e8b23 0xf4c17382e30a2e)) (q (w 0x273c4ed895110a6 0x1cee100898f1216 0x1cea3a2d01b191d 0x16462af87c70b22) (w 0x63e1dc8331031d 0x2afc1e982e705c6 0x164447080411176 0x256c100890b139e))) (q (q (w 0x1c343e3804b06f2 0x12ec62d45919806 0x2afc64082e70e8a 0x12fc44b80411176) (w 0x273c2c889dd0472 0x1a04100898f1216 0x21ac3e3863d00d6 0x33b402a81608473)) (q (w 0xd64553802101ba 0x80c3b28fb90376 0x273c1e98c4f0762 0x256c100898f1216) (w 0x1d24035804b06f2 0xb9c39787b510fe 0x104140416185c6 0x5841eb42818d02)))) (q (q (q (w 0x1f1c31e82010502 0x277411c89cd10d6 0x584531889682c3 0x298a0b0c7c70402) (w 0x1502140c7c70402 0x2b622c8c9d11322 0x12c4ad8fb9156a 0x16440c785911176)) (q (w 0x25441e982e705c6 0x5843868281112e 0x1ed42af8239139a 0x273c43f872f0e92) (w 0xde44ad82011216 0x5861ec87c70096 0xb2c0c7c2d5096d 0x5844ea821904f6))) (q (q (w 0x1ae025848700d6 0x8040b0c1490371 0x1dd48038f928473 0xef463087248503) (w 0x157e13d8bee890f 0x128a2c8cff315e5 0x4fa39dc2c70c2a 0x1cec6f581ed0462)) (q (w 0x2c340b685b709f6 0x275c6a38ad71532 0x1c9c1068b5900d6 0x1c9c780804b077a) (w 0x39e45d68347068a 0xdcc5258281077a 0x12c03589d70abe 0x16de307869686e7))))))) (q (q (q (q (q (q (w 0x1dc435b8ecb10b9 0x39411c834f027a 0x8c40f68397161a 0x8341de8a99063a) (w 0x21c056828115ae 0xb2c1688deb04e2 0x1bcc5ac83730b6e 0x8c6025806b13ae)) (q (w 0x332427e83bd1869 0x18342e88fd107fe 0x1a547c9862d1b32 0x8c42d586970b22) (w 0x275c2af89d11322 0xb54379804b00d6 0x32542214231896e 0x20a2140c5910473))) (q (q (w 0x35441ab4373848e 0x1914252869f0fba 0x145c35b87250caa 0x12ac1b98a830df2) (w 0x273c1978281139a 0x27444c789911216 0x21642fe82d513ae 0x21f441a872f0f6a)) (q (w 0x1f1c1e9828f073e 0x3e4c3ba820107b2 0x1f1c482825b04e2 0x264411889b507b2) (w 0x27544ec895b0402 0x12c03589d70abe 0x4002118c4b705aa 0x1f1c41a890504b6)))) (q (q (q (w 0x274c2ef83d910fa 0x264425b82d50462 0x157c4ea89d90402 0x8c6025806b13ae) (w 0x195475c81b30d21 0x241412d82710c8a 0x1f1c02582011322 0x275c43e883507b2)) (q (w 0xf643e38d4300d6 0x275410089d30bbe 0x157c11889db0dbe 0x1ac4eb804b13b2) (w 0x8c62fe8bc28367 0x31f2140c2d512a1 0xf6454344fd83c6 0x183634b86190b6f))) (q (q (w 0x8c4348cf35031e 0x8c60d9806b13ae 0x1836035860d13ad 0x2f1421b473b831e) (w 0x6ea3a2c06b13ae 0x180c3538b0706a6 0x18643bb8a7f16ee 0x177c397887d10f6)) (q (w 0x9ec4ea8697096e 0x256c100818f0e8a 0x1ac4eb804b13b2 0x1cec4ed823113a6) (w 0x177c801887c8e77 0x96c13d89d50eb3 0x1ac4eb804b0e8a 0x277435c89db13a6))))) (q (q (q (q (w 0x6cc118873b0502 0x3d9a0d9c9d90402 0x23845878b8f1f2a 0x39a41cf8139067a) (w 0x26444ee8f35031e 0x1b7c4ed820d0402 0x1ac4eb8be50c16 0x12c0d985eb04f6)) (q (w 0x8c433484868463 0x17ac5f2860b04f6 0x1ac4eb804b0366 0xb5430c8a608367) (w 0x1a5434789db0463 0x1a54118868e8c17 0x1dd4368860a8463 0x19a439286b70402))) (q (q (w 0x1dd41de806b13ae 0x18242f5460b8096 0x17ae5f2806b13ae 0x276a304c18f0d2d) (w 0x17ac03589d70d22 0x182a2f5cbe50dbe 0x376c565827704aa 0x1ac4eb804b17de)) (q (w 0x3cd42db46918bd6 0x1cee18983568da3 0x26c16c82d71c62 0xcbc15c8603012a) (w 0x2c9c3ba82230c2e 0x186436889db0c66 0x276403589d712b6 0x29fc39787b50f36)))) (q (q (q (w 0x6cc49e89b510fa 0x12c12d82770c12 0x9de348806b13ae 0x11dc57d869f06ad) (w 0x1cbc3da8d4b0fba 0x180c26f8403096e 0x88c1ff832f0c0a 0x18cc59386310eea)) (q (w 0x273c30c86d113b6 0x256c4c789911216 0x276403589d713a2 0x6cc49e887d14fe) (w 0x3afc34b42b993ba 0x1a4410082b90e8b 0x275c72a89b50e5e 0x193c32a8e4900d6))) (q (q (w 0x190a13bc5eb04ee 0x15e4223899d0d3a 0x1b4c77887271396 0x1dd41ff85b7077a) (w 0x2c9c7c9862d13b6 0x19cc33a8fd913a6 0x1a5c34a86190caa 0x256c4c8804b031e)) (q (w 0x276403589d713a2 0x21f441a8a7f13aa 0x6cc49e89b504ee 0x3f6459389da8573) (w 0x1ac4ad86190da2 0x21f453f893d13b2 0x1cbc15c87450366 0x275c100827713aa)))))) (q (q (q (q (q (w 0x18244eb427780d6 0x3f8c39242b980d6 0x80411886b71e6a 0x273460b88e08d23) (w 0x272c39385911a82 0x1dd41de8ef10da6 0x264448589cf0cea 0x24f44ec89d1131e)) (q (w 0x12c348868d0da2 0x18b431786190366 0x275c15c862b13b6 0x19cc368459180d6) (w 0x276c2c883ff0d22 0x12c317862d0c56 0x1ac4eb89d11322 0x3f622c8c2b90c32))) (q (q (w 0x18ae4ec89d5087a 0x18b66ed892517dd 0x1a4630b8cf70371 0x206c6768119036d) (w 0x32bc3c58691012e 0x19b43ba832f1a96 0x12dc16a82d70d2a 0x273c36889db0c66)) (q (w 0xde4100898f1216 0x272c3bb863d0096 0x29fc30284011866 0x1e6c316827710fa) (w 0xae430c862b0e5e 0x16444e9895b0446 0x275c0d9893d0bd6 0x136435a41b380d6)))) (q (q (q (w 0x179c106831f109a 0xae62238aa284ef 0xae44e58c351c79 0x2940568897136a) (w 0x96c13c8ad71fae 0x9dc3ba90071cd2 0x179c32a866913aa 0x27444c887270e4a)) (q (w 0x1b2c4e880c084ef 0x1a544c886cd200e 0x9dc3668775200e 0x1ac4eb804b0366) (w 0x52a060c1b30dba 0x9de0dc81bb0236 0x8c2060cbb30181 0x18d418042318402))) (q (q (w 0x276c118867307fe 0x264435b86c90d96 0x1ac4eb89d10402 0x18d430444d98366) (w 0x12144e8899107fe 0x30ba2c8c7250e4e 0x1ed416a83571f26 0x1ad4182872f12a2)) (q (w 0x2644379859109ea 0x1c9433487270402 0x63434d8bcb127a 0x256c03589d70366) (w 0x3043ba84d90402 0x3e64603839489b3 0x83418f83bd0c16 0x30402581b309b2))))) (q (q (q (q (w 0x1adc11889da8183 0xf0433a8da51d3a 0x6cc03589d70182 0x320c62740c18096) (w 0x3044ee82010463 0x16465b2889689b3 0x80426c88e10082 0x29bc72f8a908083)) (q (w 0x325c1eb8d4b154e 0x84361892089b3 0xd641ad86f900aa 0x2c0452e81b70376) (w 0x13643e387cb0eda 0x263c48589cf1f72 0x1a6c1bc895b0402 0x12c06089dd0366))) (q (q (w 0x136602089db0c32 0x3c522f5cc6b0371 0x94c734827b0dca 0x6cc4c884d9020e) (w 0x12c03589d70182 0x112c1d542539766 0x2944da8897166a 0x2b5c39c8647015a)) (q (w 0x179c1da8711106a 0x1adc3618bab10fa 0x3b6c12d860d13aa 0x273c734827904f6) (w 0x8044c789911216 0x3044ee81b312b6 0x8fc4ed8bb30096 0x104440404b84a6)))) (q (q (q (w 0x1cbc3da895b0446 0x18bc4e9804b127a 0x106129806b13ae 0xa0402086dd0365) (w 0x1a5c4eb40418402 0x1060c7804100d6 0x12e1df83bb1cc9 0x413a035c4470ac5)) (q (w 0x33ea060c6eb0a1a 0x12620d9c41d08fe 0x1204571425388fe 0x3a4c2b984cf08d6) (w 0x216462c44d98b32 0x12b47bf45e78f8e 0x376c16184a08c13 0xe942b7460b8816))) (q (q (w 0xcdc5dc415382a6 0x4c4122801b051e 0x6ec09983d701a6 0x9161d38c7a81a7) (w 0x243219bc6b915f5 0x311a306c4b9097a 0x10c624f84a10862 0x2ae2315c1c51259)) (q (w 0x714477462d8bbe 0x19b61b2839c8c5f 0x1a460b181670fed 0xf4a34ece830fcd) (w 0x71453b40d381a6 0x1b0e70e812c8d6b 0x236205dc0bb0c91 0x2ab2364c8e3194e)))))))) (q (q (q (q (q (q (q (w 0x15822e0c9790b82 0x2c7c2e086c902a2 0x170639788790fa2 0x63a364c1c511e5) (w 0x2612365c5d90a5e 0x1672366c9e902ba 0x1c8433e454d8a9a 0x96c05d459d8552)) (q (w 0x29c443c46d18bbe 0x1b9617781068dbb 0x23923a2c6b90d4d 0xc4454a4765876e) (w 0x3e5c5818d7a8edf 0x1e7e59189d88ef7 0x1ce23e7c3ab12d5 0x6b41d583850742))) (q (q (w 0x1cbc3a58bb71522 0x118c13e8652870b 0xd5c1bd83d2901f 0x45c5b3437b8482) (w 0x10e02181429023 0x376a414c1e11d6d 0xf0c788484d9232 0xb3c1248a9e90b7)) (q (w 0x72c29e485d84f6 0x50421c8bfc90cb 0x58c0cc4439827a 0x22ee04e84949103) (w 0xb2c48cc2ef1239 0x152a492c31b20ba 0x2d344fa454b83a6 0x24fe2418ee4927b)))) (q (q (q (w 0x256e063829d0505 0x279a520c2791249 0x13dc26e4a4b9c8a 0x117622e865094c3) (w 0x1ff455b816717e5 0x74c4f94651837e 0x6fc0618ab694c7 0x13e627c84da8187)) (q (w 0x2632534cc6b1ded 0x184434b4a759716 0x200e4018e648c23 0x29de3778ae10e4d) (w 0x3702543c7951455 0x18cc75d4a898b42 0x2a4e1c78f948c67 0xffa54cc2111cdd))) (q (q (w 0x166460f4aa39e8e 0x3bf454c867a955b 0x2b420b8be8955f 0xfd42678dfe956b) (w 0x31c01f81ea957f 0x29c47b4ae18192 0x2c0e2fc8fd095f7 0x41a586d0690ff9)) (q (w 0xf0c6554b1b954a 0x2c9e2d086d89647 0x33825a6c485213d 0x348484b4f801a) (w 0x1b2e0f386ca96b3 0x317a1fec3fd157d 0x3e9460a4abf9f4a 0x10765c5841c971f))))) (q (q (q (q (w 0x1aca5c5c3e320bd 0x85c68446b387e6 0x2e0e0f98b829743 0x1dca1b9c5ef06e5) (w 0x1b8406047738402 0x19e655786788183 0x3132024c3f50091 0x7846454aaf87be)) (q (w 0x2eae0f090149747 0x33aa5b4c1e116d1 0x29340dd4bb383e6 0x2fa613d82ce976f) (w 0x1aca037c6f300dd 0x9ec5b646b387f6 0x2cfe3798b3e96db 0x41a526ca4d0371))) (q (q (w 0x103c1ff4bf3813a 0x300e0568fd697fb 0x301e1e083bd1eb1 0x305602a80211241) (w 0x2a2a60bc2d51d1d 0x411445f4bf597ea 0x1f0442e48bf9ff6 0x30c6224891c985f)) (q (w 0x1a3a617cc2f1bc1 0x392433586951f86 0x313658389509867 0x5e40ba80610345) (w 0x5d61e5819c80c3 0x25d217fc0c505fd 0x1aa1e5c9b702ba 0x12c41e5406b82ba)))) (q (q (q (w 0x407c0dc4c598d9a 0x1940bc4afd95fa 0x1c00680b098b7 0x318676789ee98bf) (w 0x1be2635c4e11a69 0x31ee4fc89fd1492 0xeb263ec15d0add 0x4848324c339866)) (q (w 0x209653388249903 0x262a645c12101ed 0x2ce659c88d9076e 0xdca030c0610339) (w 0xbcc48c4373980a 0x323e66a82d29233 0x226264ac0ad170d 0x38fc2bb4ca985b6))) (q (q (w 0x2c0c3294cab8ae6 0x118482d4b038c9a 0x33567d284fc9987 0xe241d383111465) (w 0x13ec4454387870e 0x172e2e585cc89f7 0x1732069c05501a5 0xa440c0488b9d1a)) (q (w 0x1f7c3ab874101f6 0xf0c2e140fb87da 0xa4615587288303 0x39c1c58e7b0279) (w 0x140c6234ce181da 0x311e52a85d90d82 0x3a2a675c0ff1101 0x1bac0204cdb99b6)))))) (q (q (q (q (q (w 0x33de0e288e899e3 0x23742a04cfb8b5e 0x16bc0e285c30b5e 0x106267dc41919f6) (w 0xd1409f4d078b5e 0x7141eb4345828a 0x84c7d283029a13 0x23745794d1f841e)) (q (w 0x407a691c5af11d2 0x151458d4d359f42 0x237a58dc8b71192 0x71446e4d47874a) (w 0x3546132856e9a93 0x25726b3c1cf1119 0x73c52b4d939c5e 0x2dba6cccbbf114a))) (q (q (w 0x23bc6d0c09d038a 0x2a144754da593d2 0x2b3a6d5c8ef11e6 0x2b3e6cf82110dc6) (w 0x166414f83c11a7d 0x8448158acf0b5e 0x1b8c6c04d3f8782 0xf04108902a9b03)) (q (w 0xb742f48ebc9b3f 0x21f40838b611b4a 0x15e437786e31092 0x34741cc80650292) (w 0x36046cf8655053e 0xf0456785af0b32 0xa7c37789b4853f 0x1b5214fc6ed1a7e)))) (q (q (q (w 0x1ba41e0829f0dc6 0xa8e15182fe853f 0x33fa17fd0430c01 0x15044fe4347868e) (w 0x7640ed88cd1152 0x76650989b103aa 0x9ec1f483e50ca5 0x190a2f4c5450783)) (q (w 0x260223cc47108f2 0x259a424c9830bbe 0x9945504acf9d3e 0x36bc29c83fe96c3) (w 0x33fe21584ee8a73 0xbea314c82d0c51 0x9ba17dcddb109a 0x140c6104d1d8f1e))) (q (q (w 0x19a469483ac9a7f 0x16c20287d49a53 0x108426484c51e6e 0x177c2df849508f2) (w 0x20d43f68447133a 0x16fe43f880510fa 0x13f23eac1cf1149 0x73c4418893113e)) (q (w 0x227e20c8ab70396 0x191a47cc83511f1 0x186432f4d818d0e 0x33060568cc08cbf) (w 0x2b246cfc6571441 0x63c1684da58c8e 0x113a0c7c0ad0466 0x17c423a82950fd6))))) (q (q (q (q (w 0x113e0a48772852b 0xe6412d86c50575 0x1e6c0838841073e 0x13e46fb46c58e5e) (w 0x2adc20c859b0ae2 0x32ac22986c5037e 0x41c43f8749089e 0x180a27cc6e9031e)) (q (w 0x190c15886551976 0x177c648843f1592 0x2efc16d88a71142 0x20d453f84f905aa) (w 0x63c08386ed10fa 0xb6c52b44f98dd2 0x13e445181cf0d8b 0x3cec0c781070e5e))) (q (q (w 0x13e60538f08831f 0x27e44fb893d1c15 0x174c83f85708ee7 0xbe43b945d38b36) (w 0x21f412d8835188a 0x27d401f8ac90196 0x174c2a589f313ee 0x29c0b58cab087e)) (q (w 0x32640df84f90dda 0xfc0c145d38dd2 0x174c3fe85c31912 0x1ba405381bf03a6) (w 0x40844ad45d3831e 0x256e3568c908fd7 0x32a644cafb0dc6 0x29c250802f0502)))) (q (q (q (w 0x1fac6368b3a9977 0x369464f4c6d820e 0x308c178825b1d22 0x31bc6368bd905a2) (w 0x29c05983050636 0x21e4538887d106a 0xbc46634c6d8dda 0x31b4628836705a2)) (q (w 0x128401d802f0072 0x29c65d81e10dc6 0x1b8c356403b8dd2 0x32ac21f803b15f6) (w 0x1ba427c86ed02d6 0x127a01dc5d3031e 0x1bb464446ad8d5a 0x28841db88ea98db))) (q (q (w 0x32ee5848c309913 0xb5466b8ff5020d 0x31b439789510fa2 0x13e405385d30076) (w 0x41a01dc007000a 0x21414e8bd90ed6 0x1ff44a882d515c2 0xec5448005014e)) (q (w 0x174e374872f0fa2 0x174c6cb8efd10b5 0x1ba401d8a8909f2 0x1ff41408ae08ba7) (w 0x1b8c5c7854d0556 0x1bb405385d315f6 0x29da155c03b000a 0x6fc60d8afb031a))))))) (q (q (q (q (q (q (w 0x2bdc0f385d11612 0x2a2400582ab0b32 0xa42155c6e90076 0xb541cf80c71f06) (w 0x1f440df83d707a6 0x1fac6cb872f0306 0xaac119802d17fe 0x29c27c803b1512)) (q (w 0x140c786e9000a 0x192c73c403b800e 0x11b461b81b50012 0x141f9840f0932) (w 0x63c371863a831f 0x17dc3748be50076 0x18e20c7c6ed04ae 0x1bb412b818f0dc6))) (q (q (w 0x19543458d98831f 0x210c15d825b0c9e 0x1cbc1ec80870f36 0x41c5da84a11992) (w 0x10d460183f3081e 0x2f9437186390c6e 0x2df212bc6190dd2 0x2c76f863b04aa)) (q (w 0x1437682570dc6 0xd482742918076 0x1bb412b86e30522 0x6fc2c842918076) (w 0xd9c7ad80731972 0x6d401880330d1a 0x35dc2fb800b0942 0xec0c78257186e)))) (q (q (q (w 0x41c37486ed17ca 0x16420c7c2911982 0xa446608107156e 0x32e4061418f831e) (w 0xffc12a8591037e 0x103c01a802f0c76 0x30dc0838083031e 0x1b8c1488cc11aee)) (q (w 0xec002800b04ae 0x17dc37486ed17ca 0x30e5df84b68107 0x2f64168827120f5) (w 0x30c08380ad0466 0x28cc7598a248187 0x27520c7ca1d1462 0x63c4e989db1ed6))) (q (q (w 0x29fc1b3838b1f16 0x100401c820d1086 0xb5418183d910fa 0xb4437182710942) (w 0x8cc5ec8cc120aa 0x30c37686e9015a 0x225c10086c48187 0x30e061872f020e)) (q (w 0x1d241cf844f0731 0x192c44f887f1082 0x1a3c16a848108da 0x140838c910d2e) (w 0x20e06180830076 0x2b447b86ed12b5 0x63e06180831982 0x63c68f8cc50531))))) (q (q (q (q (w 0xb445ec88f70dda 0x3304056803b0466 0x20e37180c30106 0x30e39787d10ed5) (w 0x30a0c7c1cb1199 0x179a0dac1070402 0x9562a58ecd07b2 0x30dc32582f919cd)) (q (w 0x7942368def1a62 0x2e3c818802f0902 0x324447b84a11f4a 0x20c053803b000a) (w 0x95c12a89da84af 0x6d63748be5036a 0x19a44ee857f066d 0x2e3c32a848108da))) (q (q (w 0x276c4ec89cb139a 0xec00288f71922 0x95604186e9014e 0x324466a8d570305) (w 0x2c002825503ce 0x20c0da803f014e 0x95636580ca8307 0x13fc5fe425783ce)) (q (w 0x2b6c1b5803d1ba2 0xa8c17e820f0492 0xfc12b81230196 0xa02124c00b014e) (w 0x60c1248257837e 0x3242148c1b50106 0xa741cc42a3927e 0xa4406382a3054e)))) (q (q (q (w 0xec12481e11bde 0x20c053803f0306 0x25420c1c6ed036a 0x8cc16882d50a96) (w 0x6d604180a70306 0xa640d983f91f01 0x2c0028edf036a 0x2f3437682d117b2)) (q (w 0x20c05381830466 0xda41b3403b8076 0x48c4e88fab1eb6 0x312c1688c230076) (w 0x29c0c1823317b2 0x67a01dc6e30106 0x20604082ad090a 0x251a041c00510c1))) (q (q (w 0x2ac16f412388c6 0xbbc1654183800a 0x3aba0d9c23304e2 0x1ff42e181b58a5e) (w 0x17647218b308493 0x1c3768cb90a06 0x92467b85c3037e 0x202a124c4190ffa)) (q (w 0x3e440384291838a 0x28c54b845700f2 0x29c01f825480e3 0x32403c8ed684ab) (w 0xa4400880a30d96 0x1ff40df824904aa 0x1e667b84190b86 0x3042124c48f0c8d)))))) (q (q (q (q (q (w 0x1a0c19b4255841a 0x171c54788f28533 0xcc43e642a391ca 0x1be47b786250c46) (w 0x19843ee86630d72 0x21ec436833716ee 0x2d1c46d88d111ce 0xf6442c82a78d72)) (q (w 0x239447985170a3a 0xa6428342ab8546 0x1ae415182ab07b2 0x1bac470429991e6) (w 0x23cc35c86811b56 0x2ce47ab88d48547 0x6fc0f388850d8a 0x22b455c85dd0bb2))) (q (q (w 0x109c153851b09c2 0x21b419b88590caa 0xa8c28a83d90e5e 0x1ae43868b4711da) (w 0x2542151c29911e6 0x365415142a785d2 0xa644798a8f0a2a 0xa8e613864e8533)) (q (w 0x306429586731ab5 0xab608b8a508557 0x10216fc08717d1 0x3cdc48f42fd8dc2) (w 0x5f2181c1f303ee 0x22c0aa43699cea 0x336a21ac1bb036e 0x7dc322444f83ca)))) (q (q (q (w 0x794620445783e6 0x121669b894088c7 0x9ec1518f8d2081 0x29bc41a8ae88547) (w 0x1e544a644b790fa 0x10a41b944f983be 0x2a0c19c828f09da 0x11dc38e895114e6)) (q (w 0x26ac49382590b9a 0x232c27c852103be 0x9662d28f7283bf 0x31d20efc1df1795) (w 0x129428c8a8b0af6 0x229c0ee8b6486e7 0x25420eec8cb129a 0x23c227cc8cb0396))) (q (q (w 0x232c0e581e50462 0x13e416a8ddb1466 0x2fec0ee81df13f6 0xb540ef89fb135a) (w 0x72c4a68a8709f2 0xebc38e41dd9196 0x23c40a68731195e 0x44c08a89d9089e)) (q (w 0x2747268a570372 0x229c3bb89ad141e 0x249c4d58a0d0d8a 0x77c4fd81cb0e5e) (w 0x12da0efc94d1196 0x2f3a27cca6f0566 0x1a5432a84f9022e 0x1e544a88a2b05aa))))) (q (q (q (q (w 0x77451281df138a 0x7764a688cb0396 0x150451983b717d9 0x283c1ba871d114e) (w 0x1f1c0ee894d135a 0x25420efcc9907b2 0x1b2c0d844f99932 0x141e0f386c10bb2)) (q (w 0x14664a68c990f29 0x55c55380db0ac5 0x11b20abc87f100a 0x78433980c900ee) (w 0x28cc4788ddb0d2a 0x27ec2a8857f0b02 0x146e0ee81df093e 0x28743778b6b1b39))) (q (q (w 0x2764200894d082a 0x10562508f09144a 0xc7434a864b0735 0x1fa464f846d0776) (w 0xfc022807f00ee 0x78427380cb0192 0x261c0a4815111e2 0x27ac28d8ca70ac2)) (q (w 0x10fc27c82d5082a 0x21fc40281dd093e 0x1464515887b1042 0x2e40c68880882b) (w 0x23c40f080ff027e 0x7745588df9130e 0x1fa443f874913f6 0x29bc08880a3014e)))) (q (q (q (w 0x77c64c8415010e 0x2e4423819a89cf 0x78407f813f1052 0x418c3e78cae8173) (w 0x26ac493839f075e 0x16f44a689ad141a 0x23c40a68c43130e 0x283c27389eb0172)) (q (w 0x1fa40ee89fb135a 0x1cbc52b80a3014e 0x6e40a48a6f0222 0x77c64c8415010e) (w 0x38ea05cc87f0e92 0x27ac5198af50a6e 0x26b4507858116b6 0x32644fd85150b9a))) (q (q (w 0xe7c2de44e783be 0x78407f819d0a37 0x17342bc84e711e2 0xb540a480b90a2a) (w 0x28c52b81b90fd2 0x77420a8087014e 0x28ac0ef8c9913f6 0x204c3a4872f0a32)) (q (w 0x299c4ec40a390fe 0xb544d68a0f1746 0x6e40a4872f14ae 0x7743a4894d013a) (w 0x17342bc80a3138a 0x326443f881313f6 0x6340ce40b983be 0x1f40248c9e882b))))))))) (q (q (q (q (q (q (q (q (w 0x32c06683ff006a 0x26b4507803f1c9e 0x19dc245403583c2 0x11c02283ff193e) (w 0x1dc06480cd00d2 0x42c08480350fd2 0x15e405c841501fe 0x27ec4d68a0f0b9a)) (q (w 0xb5440985191456 0x6e40a4872f14ae 0x253405189c5013a 0x21fc3a481df1932) (w 0x1ea05cc1dd03c2 0xffc64f8081032a 0x19c0348047008a 0x1fa403b80c9019a))) (q (q (w 0x3fc0858109006a 0xd60f089ad141e 0x11ec2da84df0fbd 0x12ac519839f094a) (w 0x10544238d410e3a 0x2e428a80351052 0x7744d68a0f03c2 0x44428c8a2b13f6)) (q (w 0x295c16c82d51c9a 0x2834493872f1356 0x271404e81b90292 0x77c64c894d0146) (w 0x3dea01ac87f0e92 0x352c3a780f9075e 0x1cf439887df0b1e 0x108401384a50296)))) (q (q (q (w 0x53406b82d71176 0x1c5c27480fa80cf 0x181a03dcc97076e 0x35aa040c2bf0c82) (w 0x204111896b0dde 0x376c7f98a25143a 0x123c03d8a33162a 0x13d454584ab094a)) (q (w 0x10fc2b985770af2 0x310c4f5898700ce 0x35c01a88f102a2 0x6e416a82d90292) (w 0x271404e8e4d14ae 0x2be458b87c70146 0x1da43a487ef1042 0x21f443c83d90e5e))) (q (q (w 0x26ac493887f10f6 0x25344d68a0f141a 0x77c64c89fb025e 0x146451580b303ba) (w 0x32645b2894c806b 0x1b5201ac035114e 0x2762033c2fb1e8a 0x249c2f2407b8dd6)) (q (w 0x2061d083d7141a 0x261c7b88f871ead 0xd44d6861b0102 0x21645e58081873e) (w 0x32641ec87c71086 0x2f9450e8a2b0e1a 0x18fc5fb407b80f6 0x271401a84b11456))))) (q (q (q (q (w 0x21c16a8bb68147 0xe7c12e885d15ba 0x283c6db8b0f1a66 0xd413c800d0222) (w 0x2e664c8cfc8167 0x1400686c30069 0x3ee2aa839281f3 0xf643e380f906c6)) (q (w 0x3fbc05582d505a6 0x2e401a82791932 0xd413c80a30222 0xdc70880fa8147) (w 0x21c16782d305aa 0x2a9c53787c70292 0x44401a89ad07b2 0x196c6358c488173))) (q (q (w 0x283424f84b7087e 0x109c5378087144a 0x3e664c89eb190a 0x27142528c6b1339) (w 0x32142bf842701f2 0x32645128a0d13d6 0x1fc404584c081f3 0x13a43ef877f0e7e)) (q (w 0x1c5c5f084270cb6 0x10fc1cf8a8b0c8e 0x123424f8ee30af2 0x249c07c8b4f16ea) (w 0xd44d68a0d1356 0x33c05c825b144a 0x28c3f480ef01d6 0x21f441a83d910d6)))) (q (q (q (w 0x2a9c5378055010e 0x28aa045cc990222 0x15dc809843f1b02 0xb540a889eb16ea) (w 0xe7c1e1884111e2 0x20d40458a331dc6 0x3ac077887d154e 0x44401a89ad0fd2)) (q (w 0x28c05c825b144a 0xbd4515408b9932 0x2c744e28bf70962 0xd40458ea9006a) (w 0xdc0188a9e8117 0x38440758b0e8173 0x22c05c80f98fd2 0x22e01a89ad0146))) (q (q (w 0xd405c89ad01f1 0x2f92059c0b30147 0x1945f38a9f0c26 0x326401a80a30166) (w 0x44464c8aa68147 0x2ebc4e240b38292 0x9e45ab8fef114e 0xd744b540f9806a)) (q (w 0x864088830506c6 0x3ec65f839281f7 0xb54537808705a6 0x1cbc3a487b501f2) (w 0xd413c811110fe 0x4182059cc990166 0x2cc3f480eb135a 0x210411f82ea81f3)))))) (q (q (q (q (q (w 0x28cc64f86570cba 0x1e8447883c30776 0x6dc04c8ced02a2 0x26ac4938a6f166a) (w 0x1d241cf8035055e 0x2d3c4f582b910fe 0x28940888c99138a 0x3e4138825b0146)) (q (w 0x1fa407580351dc6 0x2f8207dc9ad0166 0x1a5c51586570ab2 0x327c4208edb05aa) (w 0x23c41e183bb1466 0x21ac01a839f02a2 0x52e43e883507b2 0x2f842198ccb1455))) (q (q (w 0x16646108a330942 0x27ac2b88c3b0af2 0x29bc0db80870296 0x21fc1ec874910d6) (w 0x28940888c99141e 0x9c412d80ef0146 0x3ac771839f01f2 0x27ec4d680b30fd2)) (q (w 0x22e01a80fb0116 0x26ac0dd8c15036d 0xd41408ea88147 0x1e9a045cc990116) (w 0x271419883190126 0x21c583879f06ae 0x2a9c0dc811b0232 0x1ed43bb89ab124e)))) (q (q (q (w 0x184425040b38e5e 0xb7c0dc40f985a2 0x1cbc420877705aa 0x52e04381b881f7) (w 0x2a620cac46304c5 0x28c20eec271053e 0x1bb450e86e31ede 0x385c35b887b14ba)) (q (w 0x28c1ac41df8d02 0x77c4b58543022e 0x2cf41d283af03ba 0x15040ca88cb11e2) (w 0xba456f8749114e 0x1ec4a8887b10fe 0x26b45078a0d124e 0x1ee1cf8681006a))) (q (q (w 0x26b42a28d7b130d 0x1c72051cc99006a 0x1bb4037419588f6 0x9761a88bce83bf) (w 0x287216fcbc71461 0x86420086151686 0x229c0548deb0942 0xd425884bf138a)) (q (w 0xcc037843685d7 0x9244e24033858e 0xcc16784a104b6 0x183c42b8a1d0c0a) (w 0x21f441a8035049e 0x1a5c30c86950caa 0x208451882eb1456 0x123c631403390f6))))) (q (q (q (q (w 0x2ea2124c43f0802 0x96c32382490c0a 0x20d401a80330596 0x289434a865510fa) (w 0x28ac34b86191bb6 0x21ec4108a3105d6 0x29f2019c4f905aa 0xa3c21385170672)) (q (w 0x29741e98a830df2 0xbee1ec87c710f6 0xb2c12d864708e2 0x186401982190482) (w 0x376c34b8655144a 0x28c41758a2b0d2a 0xd450689ab124e 0x20d443d88211932))) (q (q (w 0x2f1c27c82d510fa 0x35ec22387628067 0x28c08d8a25189e 0x17464c89ab124e) (w 0xbac0ef896a85d7 0x125406781b914de 0x28405289c50fd2 0x1f1c64c80350152)) (q (w 0x1d2443e87ed07b2 0x28c40198a3310fe 0x2a2a175c087178e 0x80c19987dd0a2e) (w 0x2c9417084bd0972 0xd8e1ec87c7192e 0x8d6119823500dd 0x181469580b31439)))) (q (q (q (w 0xe7c147879d048e 0xd5c6bd83d3130e 0xb4410c823512d6 0x208456f82af05d6) (w 0xd434082d510f6 0x229c1ec87c7192e 0x28cc5e38a3106c6 0x283464c84f90066)) (q (w 0x3972059c9271356 0x34ac32381b900ae 0xd6c08d81190e22 0x91c12086f906ae) (w 0x261c1cf828f0f3a 0x28c5128d7b07a6 0xabc50689ab124e 0x21ec56f8a5d006a))) (q (q (w 0x21fc3a4887d106a 0xf643e38c99192e 0xb4405281de85d7 0x924175896b046a) (w 0x28c41b188a70166 0x26ac4938681178e 0xb5464c8035141a 0x2ce0198a3309f2)) (q (w 0x96c32380a31449 0x2a424f82cf087e 0x12fc34389c5114e 0x28cc0598a2b0962) (w 0xd427c82d50066 0x21f441a83d90f8e 0x105c05684a28067 0x17f45d440b388be))))))) (q (q (q (q (q (q (w 0x8de11b8bcc83bf 0x2a42025cdf30095 0x926553871d06fa 0x283c5798cef1879) (w 0xbae01989fb135a 0x28cc38c8c091701 0x283c2bc8af305d6 0xcc4fd8c99135a)) (q (w 0x28c429689d885d7 0xbac2e885150bce 0x32641ec87c710d6 0x6ba175c03313f6) (w 0x23c451983d910d6 0x33cc2bc8af306fb 0x27ec4d68a0f0ba2 0xbac5158a250066))) (q (q (w 0x2bcc677837c8727 0x27ec4d68a0f0af2 0xbac5158a250066 0x2b6406981ba86fb) (w 0x23c40f388cb022e 0x1ddc1748463114e 0x1cbc27c87c70eba 0x14541be85d707b2)) (q (w 0x28344d589270726 0x28ac01989fb1932 0x113c4ec40d385d6 0x1ec5198c4f11e2) (w 0x32644d68a0f0e3a 0xf643e3803313f6 0x1ec15388a680f7 0x3d9426e407b9932)))) (q (q (q (w 0x1bc428985991cda 0x1e0c04584330ba2 0xe7c59e869716be 0x32644a8871d05aa) (w 0x1ec515835103be 0xcc4fd80d307ea 0x174429589d88117 0x27ec069808b0b5e)) (q (w 0xda478a40338066 0x18c431a895105aa 0x1ec51580331996 0xd440ef8c99006a) (w 0x213a019c0d307e6 0xb0c21985d10942 0x376c5f78acb1a9e 0x28c040871c806b))) (q (q (w 0xf643e3884310b2 0x77c5f28a1d1932 0x28c61c407b8066 0xf644a887c705aa) (w 0x1ec51580331932 0x1a340be403385be 0x2063398b8e80f7 0x1bbc4b5408b87e6)) (q (w 0xe02019c9d90066 0x16942618573087e 0x131c35540a3a0d2 0x20ec39887d9061a) (w 0x1a1433386c71072 0x1640118293048e 0x3c1c15f8b19084a 0x21f453f872f0f36))))) (q (q (q (q (w 0x2ec23a887914e2 0x1ae40c540d38bbe 0x79e28a8a828317 0x14b446688c90c36) (w 0x22dc15586eb118a 0x29cc46642a79186 0xca155c52d0a2a 0xbae35c82df8dce)) (q (w 0x233415388cf0556 0xbac46642a78a5a 0x176412b86948557 0xa9c2bc87130caa) (w 0xf6443585d1119e 0x1b8446782ab054e 0xaae2cb8c5c84af 0x15e445c8cb3118e))) (q (q (w 0x1b9c2cc88bd15e6 0xa9c2e885af115a 0xbae12b88b71186 0xb5445881511585) (w 0x376c01a808704b6 0x413c25086690c9e 0x22b437082eb0816 0x2bcc2cc85af117a)) (q (w 0x95c2ec81bf0ba2 0x2f9415388b71186 0xca01ac6eb0dce 0x95e3738ec70622) (w 0x22b4467866f1edd 0xe7c1d283a710b2 0xf52175c1ab07b2 0x1ffc1cf81811bb2)))) (q (q (q (w 0x108c0ee85231c2e 0x177c7ec8601020e 0x171446088af118e 0x21f453f8b410c36) (w 0x1af435b872f0fa2 0x3dbc35c88cf0d76 0x2314763887b14ba 0x233401a88c90dd6)) (q (w 0x77637380330dc2 0x170c2ea844f1a0d 0x233c0ee8b1b037e 0x29743e88f6f0d72) (w 0x22dc461887b0e5e 0x23343738033054e 0x232437588c50dc2 0x35d446741dd806a))) (q (q (w 0x35ec7b788bd0e3a 0x1f1c42c815d034a 0x95c1ec82eb1522 0x231446681dd116a) (w 0x1bac3708ec70066 0xd601a88c90dce 0x24320eec5df0f55 0xea212bc57b0afa)) (q (w 0x23c4ac42a784ca 0x7444fe42eb911a 0xbc02641d19152 0xbe28981431b86) (w 0xd2026c5fb1c3d 0x10043cb430d822e 0x45c01a8fb886d3 0xe4e2cc857086fb)))))) (q (q (q (q (q (w 0xea601986e70081 0x181a20ac59915fd 0xc347d6436986d2 0x108e0608c9a861b) (w 0x27b45b78b071a11 0x100454083d90f8e 0x1b245b780870942 0x9ec51386e70066)) (q (w 0x27b40b188f3143e 0x1bac0c1881502da 0x10ce0438dbc884f 0x37d407dc39f01f5) (w 0x3b7c3778b2e88c7 0x21c6de84718942 0x118c43f87490372 0x5b400680070292))) (q (q (w 0x311c45444638bfa 0x71c0e188cd13fa 0x23cc50981bf0382 0x2e5c0b184630383) (w 0x2a5c5ed881488c7 0x12de04381ba891f 0x73c16a8cbf1be9 0x2ca405688150596)) (q (w 0x13065a580a91152 0x2dbc52383c311e5 0x30ec4fe89ed1516 0x6fc28a8a670a5e) (w 0x276c4668ce10286 0x3d44d88a13022e 0x4f446644c781ce 0x1d2425b81bf0392)))) (q (q (q (w 0x39c263835d0f66 0x37d41ce83051c22 0x22a40438e7b1362 0x118c12682190152) (w 0x2ca45a580ad102a 0x4f6260822d12da 0x3cc41508b7f086d 0x37d41ce8d7d0646)) (q (w 0x81a231c13d08c6 0xa844ca8fef015a 0x26c46be83991e62 0x123a09ec463027a) (w 0x2f2a09ec13d08c6 0x29479142078d36 0x8cc4928a2d1f0a 0x4f44e38a131a32))) (q (q (w 0x118e1cc8007040e 0x2464403448f9eaa 0x7743878a2d0b7e 0x284c4958a11135e) (w 0xc1443d8b770d4e 0x20d42ef84470c86 0x15e462e44b790fa 0x28d41e1872311e6)) (q (w 0x111c3218655096e 0x118c40a831d138e 0x20d443f8805091e 0x177c35386b710fa) (w 0x2ddc1038033143e 0x1306182813d10f6 0x289c2608e9313d9 0x4f4231881501ea))))) (q (q (q (q (w 0x1c8438c8a348983 0x19544ed8e010af2 0x21ac2608de11eae 0x81c5f2813d07b2) (w 0x123c1cf8463102a 0x30bc68582a288c7 0x28d425b8a270f82 0x4f44e389b11426)) (q (w 0x2645b7448f93da 0xa342648e5d0d92 0x111c79b86ab0c86 0x8b47c48a270bbe) (w 0x123c1e18dfb11e6 0x21ec43e8b77106a 0xde450989af13da 0x1445f289c7055e))) (q (q (w 0xc1470c83991afa 0x81c50f813d0066 0x32b4769448f88c6 0x23cc11689fd03b6) (w 0x284c6cb8dfb0726 0x314a25bc399073e 0x2ee2260cbe11ef2 0x210401380db048e)) (q (w 0x2cd45408f07050e 0x22a410c8e65039e 0x18fc52089192022 0x28d435f84c1145a) (w 0x1aac35384c3096e 0x20845bb886b106a 0x177c43d83d910fa 0xe7c2478465144e)))) (q (q (q (w 0x1446be83991c32 0x28444d7830508c6 0x287c4e38a131256 0x81c5f28033027a) (w 0x26743878ab8840f 0x111c43e88350c86 0x10146f187d8850f 0x2ec1358e5d0f1a)) (q (w 0x118e43d8821088e 0x3e52103c2070739 0xedc4f6884105aa 0x271c4d88a3516f2) (w 0x13449c448f827a 0xe5473482ed05e2 0x23cc4d8863d091e 0x2072026c6810d92))) (q (q (w 0x26453881190e7e 0x27b45b78879154e 0x8dc40a805102de 0x3e0c3298be50bfa) (w 0xcc35a8a351862 0x3d6c197831f12da 0xbb417883051e62 0x3dc41ca8df505aa)) (q (w 0x24ac4d7804d144e 0x52447989b11426 0x3ec09e89c70d92 0x136364814904f6) (w 0x6e43b687c71209 0x1345168f75010e 0x52413d89b10d92 0x9ec5bf8206809b)))))))) (q (q (q (q (q (w 0x5240e785ea80a3 0x205405288a900a2 0x144032808701e2 0xb540e78a4c81e3) (w 0x26c40438c5f1a1e 0xe7c0288149027a 0x22a413d80f1072a 0x20540b1804c81e3)) (q (w 0x14403280f1014a 0x3a4c26a89da809b 0x3c6026800d02da 0x3ee05280a11029) (w 0x7440e18ee711e5 0x1d8a0e8c8a9037e 0x642258a35189e 0x9e40fd80bb09b2))) (q (q (w 0x287c10385df04b6 0x32f40a480d70dd6 0x12cc3e3874913fa 0xcc1ec887f166a) (w 0x24ac4d783790dce 0x1344e38a271362 0x3ec0e888a90aa2 0xc32078c9db01e2)) (q (w 0x7464d88a1309fa 0x267450f84ed0c59 0x1ba401984c50dda 0x1cc448681d112da) (w 0x32f401388f302b6 0x1d244fe8495206a 0x12bc25984a90fda 0x21f443f8b3502ae)))) (q (q (q (w 0x111c4958a11135e 0x21c0e78a2713da 0x746078804d138e 0xbd44cd89b117f5) (w 0x12c7344237837e 0x195c15c825b040e 0x63c0b18541146a 0x12e4d88a130d92)) (q (w 0x1b2418e83bb1ef9 0xb0c17682f11e62 0x12c4fe418f81f6 0x289c11b8a2d0962) (w 0x13407889ed138e 0x744454818f01f6 0x26742708a8a8097 0x56c3988257121a))) (q (q (w 0x1d2424a81b9004e 0x29bc25584a50fda 0x26bc043887d10fe 0x27b4223892b1422) (w 0x271c0268a2701e2 0x74445480fb019e 0x16fc16f418f8096 0x28444d789db0812)) (q (w 0x1fb424a80271256 0x8de4e3844710fa 0x24342c182631469 0x7943f2823708ee) (w 0x56c47987310e7e 0x6e46fc8421004e 0x29bc3f68749092a 0x28444d7887d10fe))))) (q (q (q (w 0x289c4f684471256 0x27f406788a9138e 0x22a407d804b031e 0x13404380f103a2) (w 0x3c60e78a6e8097 0x1f7c47981c104ed 0x28b407b861d01fe 0x1a9c34c84c309ca)) (q (w 0x18041a986190d56 0x26bc04384010c0e 0x2b440a892b1422 0x45c46681110156) (w 0x25b421382c30932 0x21ec5bb88210dde 0x195421f887f0e92 0x21f441a864508ea))) (w 0x287c01985df0176 0x2f2405689db0dd6 0x4f412d804d144e 0xfb8096)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(21,1139547611097399503),(23,4381532852081048213366829793575056),(25,1982578),(26,123709487775768),(29,963884132261617799),(32,1753270),(33,65289410679054060817121415),(36,596752388456989396940082192529),(37,9150512904899258343544),(38,9150643509288452087928),(39,109962371203209),(40,9150643509288452178040),(41,792729752825061391),(47,1117019163707097185),(48,544759510679549847462585991314),(51,76473708765689471984582800),(53,12765628834200420999227),(55,1035928528602734689),(56,113813211979915),(57,72846193301954303540723881),(58,1693477169714372724),(60,113811735674913),(61,72846525437937515333279914),(64,9335169526511208865992),(65,8634008573885799587975),(69,1139547061341700301),(81,503678055741790088286143465109240276279323),(87,93700606493217123155705906),(89,8670956121173276352647),(90,1753274),(92,1058448728514551943),(93,58830449360938),(94,8154447284910385840270),(95,8892393606853006991505),(96,8892384605702140387535),(97,131955757015072),(104,14905473674646081077292),(105,1382802750310584181911351040286974821047517218),(113,11806925115755695177760),(120,1476534286),(124,8892262988718240293006),(125,74960300700127526741016599),(128,76171182131329593450250374),(129,64383048328715367900954771),(130,8117409665079062012051),(131,1425454),(135,134700644655253),(143,68917073743779361231331531),(145,1062978718568669323),(148,10552519497145680920598),(149,8707921672962785788105),(155,616564870211096047189250138316),(156,963874236656844957),(158,9150517408498885935224),(165,157239759601690),(169,50031738830877),(170,14351864159359312551942),(171,50032745381907),(175,139104396075057),(176,157240564908046),(184,4612231017210392608797),(186,623988277582909994478114914452),(187,107214867234971),(190,8597218666330316988586),(192,1139514622124163105),(193,8486434621845811880075),(197,4612231017211802509372),(198,1548320),(202,15089999657226100555808),(208,15033663536),(213,517946946456313882),(215,14020088508102268911645),(216,1085489020795371696),(217,8892172917275381571719),(218,123709487783969),(219,157232310468630),(220,157232310468622),(221,157232310435854),(222,157240564826126),(236,1139547053219913757),(238,896306371617738378730550288463),(239,1892466),(243,14563614824),(247,80273610948643),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(256,1753121),(257,14905419600110310195234),(258,873791246241448070),(259,74961887160650264221007992),(260,873797843311214726),(267,107214464712872),(276,2069053383298060412922936460328966),(277,10847144912192706764806),(280,8388870173),(282,824254950284402785),(284,1139534415547801632),(285,8929210537655454359691),(286,1035927981128999046),(289,7302553858654636807934968194465862),(290,68726725247035),(292,32439284269078),(293,6826056503580221866120),(297,121509928083654),(298,131953543487632),(299,117269494288334069109948482),(300,1139531115805499549),(302,1499250),(305,139103321718941),(309,10994520702001000833034),(310,10994736874783114616842),(311,10994736881380184383498),(314,9335133493862006169661),(315,1012721392766761445256486690830),(320,1450016),(321,1053937981860438154),(322,1053944578930204810),(323,37783175096033157212422223),(328,702641815480746017),(330,2211005499581924213504224828604426),(332,9150287690829002579996),(335,1139534413333717165),(337,9298240006267967332527),(339,2535566149850446600698311792255010),(341,481935743771074589),(342,10551947470167238508569),(348,486447589735653418),(367,1761394),(373,927841588460568591),(381,20106683054462959463798245758163238944),(382,2039990),(383,7261360160768999016160686343028808),(384,16175136800),(385,1630431714076123171),(387,139103321694353),(390,123705259122711),(391,9187564032778806075537),(395,11289668611578937106450),(396,11289920815357093109778),(400,954879131560116373),(404,1089973376620331187),(405,1089971177462849682),(406,11585037196439035723823),(409,122408351372412926619615298),(411,563016481593196636),(417,1139547611097399374),(418,7969808679346279465096),(419,139102986379445),(420,139103321694361),(421,134706416558269),(426,8670987648569691291822),(431,1058448729185902765),(433,2535600812172690321000476742778897),(436,108206498447123605403295782),(437,65288746528717261354746001),(438,32989040033817),(441,1010189298781438891347935494169),(442,175925014822929),(445,792375319070627035314632597536),(446,1013409981917487127),(448,7505387856700126030729720984199195),(450,16616688732438838410733783525577801734),(451,94909975088665088936460314),(457,1139534415481421978),(468,1491058),(469,14351864157160289263626),(470,76473450479738995181469900),(476,2515266397298923014271456770277404),(480,129205704024239),(483,1139543211641249949),(485,981897980947316763),(487,8560262138231797121159),(492,413),(502,14794739153262386675778),(510,9335038907827223019674),(515,1468216364308684806),(518,70730425516595134570651674),(522,139103322202307),(524,10470162465),(525,1035941177416278150),(526,1035945575932575944),(529,596758736424455115553405264077),(531,41210429099960877430776652033585889400),(536,1026942225639661710),(537,8486322025257252208655),(538,963203791195364248659031146513),(539,8486322025807343861928),(540,4624936620792319960538468557439124),(542,359),(544,9335174022963675021472),(545,1139531660124684320),(548,139102986346675),(551,8412728725738234290321),(552,12175328513094859710474),(554,71032804631086303169601739),(555,199018853261347),(558,1062978718434410635),(561,80076315231497168894443141128726043989931039884722186),(562,1058470171944280203),(563,1053962173398221003),(564,995415378242396298),(565,1053955576194228362),(566,1053962173263995018),(568,579425459663898571705410470022),(569,1630361895557636173),(572,199018786078797),(573,15089999657227509891106),(578,53171148235782918548197830368734437382),(579,1139540460647653546),(586,1504245711217672206),(589,1558296054712647739),(590,113813011087375),(613,1522266157712302098),(614,1089987120515678387),(617,1134986279256711183),(619,891425031574052344718489354278),(621,1089988771796639890),(622,1089990970819895442),(629,921139219441970303187357696050),(631,16617236399593237087901235419493253126),(637,72846340947973834647601346),(638,1026944423119003801),(641,123708548259985),(642,9298140877039728304144),(643,1085491218274787473),(644,123159127375905),(653,1548385),(655,123709487784081),(658,128657893703713),(664,9187505488733838868674),(668,71032804604064704868483266),(669,9187505488733100589209),(670,247725469443760142),(672,9335079445720152088721),(674,11806974659751723786272),(676,1117015867454570648),(677,15033630753),(679,9150593986187239162008),(681,708169410360348741612343779360),(686,1558296054712647754),(687,9335137998015013806255),(688,1558296054712582170),(689,1558295504352788506),(690,68727262249020),(691,792729753027223687),(695,32989308600346),(713,2515266406971510306941989988876316),(718,130307833176253),(719,66196547657538609962229900),(725,9335169527061703041229),(731,8121122920),(733,563013731606028348),(734,794684),(735,19109822912281631034617071769791774734),(736,981886983817887818),(737,10470228001),(741,106394327247843223807918159),(742,1585320401323098144),(743,1080987069697179706),(752,194620672491619),(753,33067857343278268256500813882572209388418291269666),(756,1441281085925613600),(757,2147696654),(772,15053052125886106165314),(773,626470506329972302883050610859),(774,14315123814493300736017),(779,463901001343385614),(787,13282160193960348811304),(788,15053083657681976754216),(789,21475319837),(791,131951865233441),(793,136905372328105),(808,8265132239754171080737),(815,1612416773058781282),(818,10884029392041627942946),(819,13429788193594314162220),(822,842273747042099354),(824,1139539913509036205),(828,73148867591322213893497014),(829,1080994218401956012),(830,1135037413930541228),(831,132502896386157),(840,8855279414832968810608),(846,626472622208523650349258973356),(854,623996742093032377856529334414),(855,123159932780577),(856,819754099772031030),(857,1117025214175879373),(864,123709823328401),(866,238047421792273),(867,307042983687456028022492430370),(870,1080983769819512859),(871,63779392602162),(872,770178765380444234),(875,1117027414004367540),(876,9335169527061703000269),(877,2039994),(878,371),(882,132503030833198),(895,199018785882147),(897,511805451490984387251145705099331652354082),(899,9335174030110165246157),(900,7584194592),(901,896279554946818086),(910,491552),(911,123709554925713),(917,76473708738656327737770163),(919,432),(920,14351864145614343323654),(921,120410415939723),(922,14499438098204019736582),(923,14647012050793696149510),(924,14315123789751604543522),(925,1396179110094749715),(926,14942159955973048975366),(927,15089733908562725388294),(928,15089887040847405711394),(929,114852565094406983399596124),(930,13651153631026661310514),(931,65288746582760457151651976),(932,3514655),(933,3547451),(934,11585073225236054728730),(937,931039112868096016611281748041),(940,8892123340291521175594),(943,3514649),(944,3547417),(946,1008892086827352125),(947,3416349),(950,3383583),(951,517946396431958042),(953,7342856270845887814182767992504394),(954,117659825176744),(955,3547423),(956,13893156879),(957,4612203964823819780118),(958,2515266397298923009767857142906908),(959,14499591248083033849922),(960,3187043),(962,3186983),(964,3350823),(965,3186987),(968,3350827),(969,139104060121269),(970,7583686688),(972,9298240005718076661856),(973,3547439),(974,2271877479334687806636249575604240),(977,3186995),(980,581900129672843494267743715462),(982,60487216347533177735584826015986638892),(983,6494042131851751071879),(984,8633913992795529773222),(986,3547447),(987,8412728714190879137937),(988,3416379),(989,1085496716705767594),(990,3416427),(992,129207784038539),(993,9150404784419448447030),(994,80273610948709),(1000,3547457),(1001,12064621012759039246370),(1002,131951059927073),(1003,3219787),(1005,3318099),(1006,14942313105852063088706),(1007,15052993570294320398402),(1008,1035908187906162790),(1011,626472622208523650349258932396),(1015,3514703),(1017,16175112241),(1019,1080944184179867760),(1022,15033663521),(1024,3383643),(1025,579424854020289055635369484460),(1026,3514715),(1028,13355924648406880313355),(1029,702641815480746012),(1031,1058470171138973835),(1032,409860005374984217),(1033,3514721),(1034,1116972981198831736),(1036,1053922586415644778),(1037,14942159963120948363279),(1039,1085463728604979342),(1040,3449191),(1041,614088989948012807706387939480),(1042,4624921765511848427887129443590280),(1044,65289410557456870878118033),(1047,139104060407989),(1048,76473708761182573486997692),(1049,76171477306278366437540040),(1050,3481963),(1051,76472970819354333613318338),(1054,9150666050926625734753),(1056,4026925088),(1058,123709487841433),(1059,8412710713539151020189),(1060,8634112156672665083962),(1061,72544035498868367010684970),(1062,139104396075177),(1064,73449401725068867697614982),(1065,66528037503008),(1070,1058448728514699406),(1071,58639802126322834567553158),(1074,30239925411854),(1075,118757994463265),(1076,1859767),(1078,563016481593065532),(1079,136355885244595),(1080,123157785034785),(1082,1085463728806281351),(1083,896344759624742151614636867626),(1084,416),(1085,420),(1086,424),(1087,428),(1092,75264044999739702894657693),(1093,8276094665860160089353458796740640),(1098,131956429406352),(1117,1504245711217672239),(1119,123155772538913),(1129,9150670554527394300072),(1147,113812943519879),(1148,1052357241145241328294950420550),(1150,819735405792378934),(1152,837749804301860922),(1153,7158178969948368552070),(1154,11806790008317905551392),(1156,927821796849270862),(1158,14315123807345938333762),(1160,981864992377716826),(1162,11142315338119445266446),(1164,8892357563211104788655),(1166,1026919683100868776),(1168,282270278373146871828672757766),(1170,596756014607177867081553363110),(1172,8855473083357954695207),(1174,175925820129309),(1176,1135006073687965820),(1178,86447494243346117275418638),(1181,2292159902540046336915620455915554),(1182,8634112177563386011744),(1185,5132063721132262610148021472133314),(1186,57128644878783260614418486),(1188,58639839069354977142194310),(1189,2515308499047396165929477815418908),(1191,927841586380546102),(1192,393248),(1229,136354475212833),(1230,481935743771099215),(1281,123157516566561),(1291,74962256181087482048905248),(1307,1080987069697146934),(1308,1117024662808625249),(1309,1117024664017289336),(1310,50583642456090),(1311,196819561537571),(1313,9298276038911934242894),(1314,1693419988063027285),(1315,9298276025712023183453),(1316,9150621011627119288416),(1317,916146359274931756155043266610),(1319,9150666047626010296409),(1320,1288079525166710806),(1321,86447346669393527331102742),(1322,113813010899089),(1323,29058531360),(1324,19260637216),(1325,102816283074587),(1326,3449209),(1327,3088705),(1328,1103514964244193426),(1329,15369764897),(1330,1008908577555570715),(1331,8412692696941886718105),(1332,50031738748942),(1333,4464634536726975152160),(1334,309521584070648513799190675530),(1335,2147663886),(1336,3416435),(1337,8121122904),(1338,1597518),(1339,626472621396763309622911492248),(1340,3383611),(1341,1080990364070625377),(1343,3481959),(1344,517972787932479526),(1345,8121024600),(1346,544999334170386520),(1349,53332488683552),(1350,15839617219),(1351,68727597850712),(1352,3691397142),(1353,66195846811884692344004763),(1354,32438948806682),(1355,13892804747),(1356,9335142475223409205418),(1357,129206509478030),(1358,118211392708743),(1359,1058448728514674830),(1360,11142297321521979711530),(1361,596756016009297068013580206256),(1362,175929444130848),(1363,2147696662),(1364,1080949679992578107),(1365,13892116495),(1366,76472970819353233967382722),(1367,2028471242300489109506482273075206),(1368,1288082825849298958),(1369,1010267275345448851108805279782),(1370,8080642292017880490119),(1371,15033565217),(1372,63779392733266),(1373,981898531575742554),(1374,132505983885488),(1375,1135039612953886941),(1376,32438814507037),(1378,1288082823433101326),(1379,1135028616763613340),(1380,517972787932512298),(1382,1139543212648317130),(1383,8634112154473641828406),(1384,3121505),(1385,136904298405921),(1386,1139513522008596634),(1387,117657543196806),(1389,6752269527285920596103),(1391,3449143),(1393,9335169527061367455956),(1394,76473708765680674817933492),(1395,29319845736440270149648410),(1397,1134987379708313724),(1398,1008886590141939808),(1399,103366643630131),(1400,932341891634348167),(1401,9335079445721964413122),(1402,1139531116141191322),(1403,139103322202272),(1404,3481903),(1405,113812943544455),(1406,10552519497145680920590),(1407,14765744323),(1408,3383607),(1409,1058470170803470504),(1410,32989308665882),(1411,3288653839),(1412,16980418780),(1413,2547999),(1414,9335061428024181473313),(1415,1058448728716075162),(1416,463901001410535438),(1417,27808651491857247890653210),(1419,3416445),(1420,26391433527334),(1423,3416411),(1424,68916704763853643288092819),(1425,1139531114798792861),(1426,175924612169745),(1427,9335169527061702992077),(1429,121508719665298),(1430,53332421484570),(1431,1035945575462789254),(1433,3154296849),(1435,871584748658467005220858331168),(1436,138550948626493),(1437,62126433886240),(1439,9298249016216269037656),(1440,66528037625944),(1441,13208413754460270542886),(1442,9298276038914215903320),(1443,563013732679901276),(1444,14698438810),(1445,96218677321870),(1446,1090001416650145997),(1447,8634062628076712550547),(1448,9298086821201158496334),(1449,139103322202328),(1450,1008926173768187931),(1452,76473192009125538680750227),(1454,563003285641101341),(1455,132505715417264),(1456,91277847448039477437923375),(1457,1135030266030686301),(1458,3154378769),(1459,50031738748950),(1460,5132014197182096328222133653192844),(1461,16174678121),(1462,76170997623352613364146330),(1463,50029926785038),(1464,972895727079022663),(1465,1080992567254663265),(1466,990912328639144083),(1467,3449203),(1469,968389381894357081),(1472,16174678125),(1473,262473513392659557448776220682),(1474,132503567728809),(1475,118211392684167),(1476,118761685803158),(1477,626466576730762747728709083290),(1478,563013732343971872),(1479,1117025214578606280),(1480,1058466323049865370),(1481,1053941280395296874),(1482,27808651491857247890653213),(1484,136905372278929),(1485,2039910),(1486,1080949682140356636),(1487,7969898772231695442056),(1488,8412526041763293757582),(1489,544759209075239204665674637457),(1490,16107061360),(1491,1135037413930401964),(1493,8892118859784725340299),(1494,102816753819802),(1495,1288072926284922897),(1496,1825612478804273427330400673480719),(1497,20605305834445075151186452002658992134),(1501,2170465435547780508135207559380998),(1502,136355885252787),(1503,131951059410991),(1504,1693419988130209817),(1505,983142),(1506,136905372336297),(1507,2039922),(1508,16644989048),(1511,933942),(1512,2213825487468602064910),(1513,113810661818503),(1514,13651153631026661179442),(1515,1053944579265749130),(1518,8633913992245169733770),(1519,9150639005139001606187),(1521,13208332681418425950255),(1522,16242229475),(1523,129207784136843),(1525,123709823819987),(1527,1139543212648317098),(1528,15101239507),(1529,11677589519),(1530,76169927396920719559032864),(1532,1139544862318485724),(1533,1085491218274975904),(1536,13651108582383788974135),(1538,2454431560583041301546289728946210),(1539,1139535512979595432),(1541,76472970792326687528386754),(1542,986406529451647123),(1543,1117027414004408500),(1545,118211393175753),(1547,96218407903247),(1548,8412728726839155589314),(1550,846779546028318867),(1551,8412728728488423030978),(1552,8412728729038447247554),(1553,842269349196734606),(1554,12987070831177367224352),(1556,1094477526070542490),(1557,139104060407869),(1558,76473450479740094625972418),(1561,626470506330030860124707995828),(1562,1139544861244612796),(1563,1085496717980688557),(1565,120410617782426),(1567,8412728726838417309849),(1569,1288061931168702478),(1570,68916852234211894783967389),(1571,68917073685208373128274065),(1573,824254950418817166),(1574,2617507855),(1575,175930249314333),(1576,8633918497494601515146),(1577,13356005721448725102666),(1578,136905372786864),(1579,16174096433),(1580,8855419053361532248091),(1581,981886983751221391),(1583,113259563843727),(1584,9298212975317508284491),(1586,12765709902292852490266),(1587,1026919682631098536),(1588,68916815309192502525001883),(1591,7505115550093248009750285254524978),(1592,10133700634),(1593,76473192009122789901680778),(1595,109412029908202684592807978),(1596,123709823385689),(1597,113648177709826071799431264),(1598,50031806079018),(1599,1080977172481187894),(1600,64986551913254707258335368),(1601,321),(1602,563003285842886688),(1603,123709554892945),(1604,1135033560404377661),(1605,64987511238522682488291475),(1606,139103321694241),(1607,62569069307998211073687698),(1608,13893189767),(1609,15101296673),(1610,118211392954503),(1611,175930249486368),(1613,130307229155533),(1614,1247046469598402444111371694857565554346160134192789567782743683227720),(1616,13208413754460270772294),(1617,130305953980587),(1618,11585037213481465954351),(1619,1558296054712582203),(1620,981863889644167215),(1621,8929210537655118545042),(1622,11878760480),(1623,14315123789751940145186),(1624,1094495119531794579),(1626,481917599077490714),(1627,132506990485703),(1628,15101239456),(1629,1139531664017686696),(1630,1288072926284955665),(1631,12683968544),(1633,8412701699742826209419),(1634,76473708761179824573751496),(1636,1053962173465329862),(1637,1135039612953886924),(1638,1135039612953657449),(1639,747805852612901954708832616486),(1640,13892698187),(1641,1135039063264878779),(1644,123709823361169),(1646,1053956123936522411),(1647,123616539322239865447612450),(1649,4464621029226359152672),(1650,1080983767806246939),(1652,2332724719933924086383570313297926),(1653,56826413324833400894414988),(1654,14942272563556993163270),(1655,8412728729037172129949),(1656,1892534),(1658,1135039612953886923),(1659,15369207841),(1660,14496759841),(1661,1139534415615197217),(1663,16617236399591422518548664261655207942),(1664,1139544860908806301),(1665,66499000730108219589451930),(1666,9150638968851158327395),(1670,1639378441600868396),(1671,7158129430352400441490),(1672,1049465170840576134),(1673,1139544862318362829),(1674,13208413748962376736809),(1675,4381495706021261461097490666356870),(1676,1089975025887764626),(1677,68916815340722098231640220),(1678,14905446625006609326090),(1680,68917073739274662092333259),(1681,1139534415615557660),(1682,1558314196654506013),(1683,1139543212648267957),(1684,76473450479738995382894798),(1686,544757697290793403921059741836),(1687,7383693401798483610300883088785451),(1689,8929066404872709161106),(1690,119859250954267),(1692,1085496717980950733),(1693,109412029912708484048838735),(1694,981898528690495634),(1695,68917073748282959448973457),(1696,9335079443521531822237),(1697,21476286496),(1698,8929070911222122463402),(1699,927827290380279867),(1700,13087506465),(1701,14905419600110645796898),(1702,175928370495513),(1703,1139543212648243401),(1704,481918149437284378),(1705,1441290985154633760),(1706,63140865388219903370051416335550316610),(1708,277331515939561726010775109666),(1709,1085497267870949576),(1710,8855274888140710928435),(1711,93469629595694),(1712,1085481321395208337),(1713,113812943986874),(1714,14315231909132372639788),(1715,100065222246433),(1716,5132048863433349210006662137102540),(1718,1013430876867133593),(1719,1058459725644292241),(1720,599233709255209296722970951818),(1721,1139534415279661201),(1723,1085496717980852429),(1724,846779545893945483),(1725,175930249535520),(1726,102816485294234),(1727,12766142253354638237722),(1729,1139547609687875765),(1730,8929070911221921120426),(1731,247610677356250354299502420008),(1732,107212048482320),(1733,1288055334098911249),(1734,1612416766616059942),(1735,14462490561363849658374),(1736,1094478076094660755),(1737,981886985562406939),(1739,1139531114798727325),(1741,117269494126185788209430562),(1743,9298194903193631940710),(1744,50033081049117),(1745,130306826453197),(1747,129206509478086),(1748,623994928667413969166757707983),(1750,1035947225669820618),(1752,1040451924875927757),(1753,792729753094307879),(1754,203417369329699),(1755,1058449279075868826),(1757,1085463729074946190),(1758,8486322025257252274310),(1759,120410416398475),(1761,7416487435122425118868),(1762,896312544523829383),(1763,8412701696994047139994),(1766,120960977551507),(1768,1117015867454570701),(1770,2454461274771351914339831692976134),(1771,8634058129426230116553),(1772,15089945614031377539106),(1773,139104396075184),(1774,8117553796212002873523),(1775,1338782651207984607975840436797446),(1776,71032730812578761746538634),(1778,7637672708777528352904),(1779,100065289355297),(1780,109413622153383),(1781,932341891634348177),(1782,8117414157133615882380),(1783,119857237680263),(1784,7637771781922016583734),(1786,103366643761299),(1790,96218677100583),(1792,990912328974688403),(1794,1103514961828012178),(1795,132506990272685),(1798,1049465171377447046),(1799,6309507128873035325576),(1800,873796744135131270),(1801,2535548817784198423396314847182882),(1802,1896081971362013287),(1803,9335151511563211866284),(1804,8929066404873044705419),(1805,7158124910807975280774),(1806,968387731553378443),(1808,1135039063399309484),(1809,76169041687463665823301664),(1810,2089335797133173826439968242941962),(1814,1396179110363324454),(1816,29922832695026112912244742),(1818,76472675473257231524511897),(1820,1693422187489157224),(1824,9298244509316563935374),(1825,1035947225669755014),(1826,13651113095330943262770),(1828,129207784546474),(1829,113259361722383),(1830,43433863675926),(1831,7563957791726800871560),(1832,1080966175620202523),(1835,1008903082950590497),(1836,76170628652458287556034715),(1837,21476384800),(1838,163425616307353245215308726278),(1841,1062949579429642294),(1843,837748702038319162),(1844,7158183480145401471146),(1846,133055739748507),(1848,9335169527061367193780),(1851,986399381686542483),(1852,102816753819818),(1853,101716571013289),(1854,65289410570967669760229511),(1855,139104395583661),(1856,842269349196808334),(1858,76171476923427309207920729),(1859,8265123232005697019962),(1865,8634062630277010899082),(1866,73146948904731627220058258),(1867,1053955572166901857),(1868,981897978128900186),(1872,788223404620783751),(1873,1058470170803527855),(1876,96768768532615),(1877,1085496717980590253),(1878,1058466873409249419),(1879,15101263905),(1880,8264983604474263158880),(1882,13577348635934797389871),(1884,1139547610761617589),(1885,132506721837225),(1888,990912328639144093),(1889,13355929156955920621615),(1892,623996742093032377855321178280),(1896,100615112966278),(1898,9298167885994451165280),(1900,1080977172749623354),(1901,128104850071694),(1902,8634058125027981770890),(1903,8634058125027780444298),(1907,123709756276893),(1909,65288783476248604570755208),(1910,927841582420713487),(1912,5132063721132262569601880192155829),(1915,1288079525166710798),(1916,8634067138824709456076),(1919,1582191371073917348503010435743750),(1921,1058466322848276625),(1923,13208386729564038815782),(1924,129207314800782),(1925,1134986279256858703),(1927,927827294809759772),(1929,130305752514731),(1930,623996742093032377854448730280),(1931,1080962878159519856),(1933,8892384588107202551974),(1934,594245071879327059109264850984),(1935,579425459663930110096941596806),(1938,9298276032309361516649),(1939,113812742463633),(1940,720655664367935503),(1941,626472622208528154501192302766),(1942,9150639029324163661929),(1944,1116991675178483832),(1945,1135024761962668147),(1947,13355924648408021327914),(1948,1035945026109628550),(1949,129207314800775),(1950,119311441715402),(1951,139104395591853),(1952,981870491076845706),(1956,8855446074956612452486),(1958,1139540463198101692),(1959,68917073748281861346967709),(1961,76171477310752275358351477),(1963,1062978719843836079),(1964,124806650757288),(1965,8412557571359201657000),(1966,1026919682631073959),(1967,9298249016208954138736),(1975,1693419988130340967),(1977,990912328102273181),(1978,1085463728873414798),(1979,68915671624569631903293594),(1991,120410617364555),(1992,13892935819),(1994,66195846802871445708161179),(1995,1396179110363324438),(1996,1139513522210095258),(1997,409871001766641678),(1998,12765628837499559862301),(1999,927840490828922958),(2002,1974501),(2003,8486484121854260568154),(2004,8265123242997524987979),(2005,1026919682966642856),(2007,8633913996085943459883),(2008,1008905284121591904),(2009,544755279439118145865691332752),(2010,70729023428980979902242951),(2012,117659959230487),(2013,1035926881885814886),(2014,9150620988537844391975),(2015,139103322177693),(2016,119859855179931),(2021,10847144907794660253719),(2022,7932973744041330139274),(2025,856725236208822016331158773818),(2028,108203104088588605979025455),(2029,846779546430816403),(2030,113648177709826069249294394),(2031,129207314800655),(2032,1666447868389384290),(2034,8855491099955487432747),(2036,1135026965348057115),(2038,1914089222441812010),(2040,1058466873409659027),(2044,981883686357368922),(2046,21139783712),(2052,9298240005716868702286),(2054,69518621698681124309262435),(2055,792729752825872427),(2057,1139543211708489904),(2060,9298212957725321977899),(2062,1499256),(2065,1035941171577012321),(2066,1053955570086527073),(2067,940872213253382008009491488797),(2068,581900130890490747562029564038),(2071,132506989699121),(2073,1117001568769474638),(2075,1134992876326101017),(2076,1080949682677350433),(2077,68917073739262014017183889),(2078,120409610993820),(2079,7158178974346951868550),(2084,9298212923639857995875),(2085,1414163272303001629),(2086,13208765039629923311714),(2087,74962293200719308108980422),(2088,6494033124652764766344),(2089,1360149213027319846),(2090,16107626608),(2091,1523895),(2092,76171182131347190535807123),(2094,1085468127255675049),(2099,113261979508833),(2100,1139531116342124698),(2103,7416311777693990502540),(2104,1080984321253335152),(2105,16644497528),(2106,9335169515515353694236),(2107,1053962173465329735),(2110,6973693518111768363158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b42ad81cf0371 0xc1407a86ab0aee 0x2ddc3a4843f01f6 0x177c43d887f0176) (w 0x1bbc21386eb143e 0x96c513808713b6 0x205405488a9027a 0xcc02580ab015a)) (q (w 0x22a4078804d1792 0x12e043804b0152 0x2614554862f1081 0x33dc0df903a809b) (w 0x1582055c5c30832 0x17643fe40f18922 0x63e04e85ea81f7 0x220a0e0c2f518a9))) (q (q (w 0x26920e8c1cf0396 0x3cb4511423799a6 0x108637480408813 0x109e4c28ca11301) (w 0xca247c09d1319 0x1a6c36b431f863e 0xcae34d832a8953 0x136a257c69b09b9)) (q (w 0x1a6c37844b78d36 0xc9619280328983 0xca194c69b0651 0x1a6c5f24327864e) (w 0x136634d8c0e898f 0xca26dc69b15c5 0x1a6c36c44dd9962 0x138634d8da889bf)))) (q (q (q (w 0xd2a273c69b1c31 0x1a6c736434b8d36 0x13d66c8803289db 0x3d7a27cc69b1d29) (w 0x1a6c7a945198d36 0x150e34d8e708a6f 0x36122a6c69b0fcd 0x1a6c59f45558d36)) (q (w 0x156e34d8b448ab3 0x3bc22c7c69b15c9 0x1a6c63745918d36 0x16d634d8f2a8b2f) (w 0x2c9a2e9c69b1699 0x1a6c11d45e58d36 0x179e42880328477 0x290a2fbc69b1a31))) (q (q (w 0x1a6c2d545fd8d36 0x181661480328b57 0x35a2307c69b1ae1 0x1a6c6a246118d36) (w 0x185634d8e048c27 0x34ca30ec69b0cf1 0x1a6c53046238d36 0x18b634d8a988c4b)) (q (w 0xe1a318c69b1955 0x1a6c03343878d36 0x133634d84cc80cf 0x1a7231bc69b1285) (w 0x108401946398d36 0x108669f86c08067 0xe6231dcaa91309 0x1dca31fc4f51206))))) (q (q (q (q (w 0x403405d464b9f52 0x3a330c6eb05be 0x2a42331c2f105da 0x177c7f6466f8622) (w 0x26fc4e0867790fa 0xae47d386448cf3 0x1c52341c87d106a 0xce43674685874e)) (q (w 0x1cbc3a5830b065a 0x37b40bc819e865b 0x1a1e30d8f0682f3 0x2a2a345c4bb1275) (w 0x19bc4b446998af2 0x1a761888cb48d37 0x13b628984ed05bd 0x22cc4af81d71515))) (q (q (w 0x14542bc85350a5a 0x145434c41d791ae 0x255c4b1883712be 0x20dc4af81db0d6b) (w 0x21b235fc95712c6 0x25b435f896f076e 0x75e46b857903ae 0x25b435fc515151d)) (q (w 0x2ad470088fc8d87 0x16044ac895d1c3a 0x1b2628a8a8b0962 0x714361844312dd) (w 0x75c46b851512da 0x75c36488d68d97 0x22fc4b189570a62 0x1b2c296895f0a6a)))) (q (q (q (w 0x2d74383896e8d93 0x235c28a86c912d2 0x258c4ab853103ae 0x14b44af8535117e) (w 0x18dc4b746c98d96 0x145467186c312d2 0x1b844b686c9020e 0x75429586eb12ca)) (q (w 0x258c60c852f006a 0x110a295c8d712ae 0x25bc4b686378a2a 0x14ac4af81db0d86) (w 0x75e46b81d70dc2 0x76c4a983a50e39 0x1c72295c1d711ae 0x257c297803503aa))) (q (q (w 0x254c46b83a50a56 0xfcc2a741d783ae 0x75e0eb80408a57 0x1022a7ca8f12d9) (w 0x1afc4b686c98a5a 0x25b42d786368d97 0x113c44681c90d92 0x25bc4b189570082)) (q (w 0xd2445981d70d96 0x18de0eb86cb12de 0x434364c33f072d 0x75c0b5819d01d2) (w 0x120c29840e989e6 0x25bc190819b0d86 0x13cc07483c30776 0x255c4b18f731d82)))))) (q (q (q (q (q (w 0x10434c81d702d6 0x257c28a88b3039a 0x40bc4b440e98c6e 0x62c0e988410dee) (w 0xe7c1e1896f0f86 0xf644b3819f10b2 0x25b422c84810906 0x14cc29a85a31b8e)) (q (w 0x14544ab896314ce 0x75c0b5863712be 0x280a074c04101d2 0x4ec06243218c6e) (w 0x1fc6f681a31be2 0x12c425f8959111a 0x15e44a284df12d2 0xc846428a8b12de))) (q (q (w 0x258c0208a670a6a 0x257c0eb851512ae 0x34b209dc95d0c6e 0xfe4295807f1b06) (w 0xd3439343218786 0x37b40d184ff021a 0x1b22086c1d70786 0x25620c3c3c3030e)) (q (w 0x44c3988093153a 0x6740a48aa70372 0x41447e8019030e 0x1dc1e1895511f6) (w 0x1cbc3bb8549021a 0x18dc4af88b3039a 0x10a412b410583ae 0x1adc26c86f7020a)))) (q (q (q (w 0x25b41ec88590e4e 0x257428a895512c2 0xf0c31b895f01d2 0x14c2082c57903ae) (w 0x258c2bc81050642 0x18dc02081d712ae 0x22cc0e685151516 0x34b2082c63712be)) (q (w 0x16cc3948d830912 0x4361e185310a4e 0x13641a682111f65 0x43429586b50e4e) (w 0x255c4b183c3020a 0x22cc02081cd03ae 0x734711863712be 0x3a44ae813b1166))) (q (q (w 0x3a631b895f0a2a 0x25b2082c6eb0169 0xf6428a88590dfa 0xe8c66f8950821b) (w 0x1aec35e871d0fbe 0x4342148a730277 0x25b40e98a8b08ee 0x14544aa88fb12c2)) (q (w 0x3a44a9863712be 0x257c2588e62821b 0x71446b41878c6e 0x258c3db8a028347) (w 0x68e6b381a312ae 0x68e0d181cb1165 0x255c4b1844f0081 0x166c08f8f728643))))) (q (q (q (q (w 0x12061d3871c823f 0x120e4a981a312de 0x120c11cc1a30471 0x258c2cd811f12da) (w 0x16bc11c411f8082 0xb7a11cc96d0906 0x3322241c5d10c6e 0x2d940c881071b6e)) (q (w 0x3d3c2058e590bb2 0x16bc67785ad0b52 0x10408f82390906 0x22340d1895712c6) (w 0x1bac7dc411f8642 0x120e75189528473 0x36dc0208dd708cd 0x257421f8ca712a6))) (q (q (w 0x256432e846288cf 0x2b3c60984790c86 0x13146db804112ce 0x15842ae895302b6) (w 0x25544b08ca702ae 0x21fc40289650346 0x118e499887d106a 0x111c534848312cd)) (q (w 0x120e0d1895905d6 0x118c2418c130081 0x2d94402893308ce 0x223426381a310fe) (w 0x166c0c2819112ba 0x17442bc8cef0b5a 0x255c4b18fbf12de 0x18dc2ec83210c6e)))) (q (q (q (w 0x2ebc27e8238830b 0x255c4b18321111a 0x1d244ac81850346 0x1b7c08f423990fe) (w 0x47e5e78239030a 0x23ca0c2c3510081 0xbdc79f41d983b2 0x14545394239956e)) (q (w 0x8e42d781d90bb2 0x19d439487250d6e 0xa8434a41d9837e 0x265a0ecc67503b2) (w 0x75445b432183a6 0x6fc569844111ba 0x6fc0ec823904c6 0x14c402041d98426))) (q (q (w 0x98e1408dda8473 0x76433a82810d29 0x82c138843683b3 0x1be452f83d28883) (w 0xd647e5835688c7 0x254c534895c88cf 0x122600a88248907 0x298c6a080470402)) (q (w 0x152c0df8ab7002a 0xbdc82844f38b66 0x13ce27987fc85ef 0x13fe57681c71015) (w 0x1dc09f812515d9 0x3ac462d45278326 0x4241a28199024a 0x2da417c8fb1078a))))))) (q (q (q (q (q (q (w 0xbdc2d285271cae 0x74c0df854b008e 0x13cc19083ff156e 0x149e3fe85b10b66) (w 0x1e4c096868d079d 0x3ec43a383451dd6 0x11c17b84f305f2 0x2bb2096c1bf0ffa)) (q (w 0x64c03b813f0062 0x149c0968e570196 0x74c2a58047037e 0x13cc19083ff156e) (w 0x4b63fe85b10b66 0xffc09685330401 0x16cc2d8854b0642 0x13fa096ca630ffa))) (q (q (w 0xbde0058011002a 0x2c321e7ccfb0ff9 0x373447e44f38726 0xfcc64889631986) (w 0x13fe22981d70b46 0x25b43e18ccd0ded 0x14544b189570a62 0x149e43d8a5d0e1a)) (q (w 0x3ebc3878fe11d81 0x36b421f8ac90c86 0x15e45bb87bd0a4e 0x2b3c545887b10f2) (w 0x75c28a81a312ca 0x14e44b3863712be 0x149e4b1895709fe 0x14c628a86df0a9d)))) (q (q (q (w 0x8e2293c9690a4e 0x252a11cc96312ae 0x91c14784290276 0xf5c6a68a8314e6) (w 0x25b40208a671166 0x8e4642857d0f8e 0x14544ae8a8b07b2 0x68c4aa88fb12c2)) (q (w 0x75c0bd896312ae 0x164a09dc63712be 0x1b0c5228a830852 0x75c0bd895512c2) (w 0x2a2c23b887b14ba 0x68c28a863712be 0x8e409d855112da 0x75c0f0810c8277))) (q (q (w 0x43609d86370a56 0x223425f84df12d1 0x16cc31b895f021a 0x61a11cc13b03ae) (w 0x1ca41e286b105f2 0x12c44b483c70ce6 0x75c2d9863712be 0x1b8411c41878276)) (q (w 0x1b0c11cc96f0082 0x4ec27f894e878f 0x68c11c8c8512ba 0x13fe31b895f0a2a) (w 0x177469c8531159d 0x257c642895d0276 0x68c28a82390c6e 0x25922a4c4ff12d2))))) (q (q (q (q (w 0x1bcc4b38531193a 0x21ec5bb8821078e 0x20ac2a488790f7a 0x12ac1f687f50666) (w 0x24cc27f852712b2 0x16244b08c8512ba 0x257c0d185151516 0x4ec23782390c6e)) (q (w 0x19ac245433392aa 0x223403f833308b2 0x25a429389590966 0x2a2c4ae857909fe) (w 0x75c0d18515190a 0x24cc09d863712be 0x1b842a342398472 0xfe41f986370a56))) (q (q (w 0xd8c1ea43338276 0x3314592896f1c26 0x25a4020853512da 0xf643e384bf097a) (w 0x23ec4b085151516 0x257c4b181a312aa 0x223409d83f30c6e 0xf1e0eb833303c2)) (q (w 0x4ec31b86eb1ba1 0x116429a804088b3 0x2232199c333078e 0x12c425989690382) (w 0xccc07441c192b2 0x5940b488fc81d3 0x7845d187af0667 0x12cc4b4888d05ea)))) (q (q (q (w 0x68c54585790962 0x2ec4b341e18a2a 0xe242b18a9b0d46 0x24c02b805912b2) (w 0x21e458f87b902ba 0xf1e0d18a69010e 0x1cc41b9860d1dfd 0x45408983c70e7e)) (q (w 0x2a2c5348b670af6 0x68c4aa88fb12c2 0x4ec31b895f0a2a 0x3a44a98239055e) (w 0x116602085351166 0x25ba0e0cdb10381 0x24c0c3873f1116 0x2ad4089895905d6))) (q (q (w 0xccc0dc81b70032 0x255447d89610292 0x22cc11c813b03ae 0x11644ae80410a6a) (w 0x18dc4af85150346 0x21fc3a483d9101a 0xb3402780c6830f 0x34e417a830f050a)) (q (w 0x22344b4807f014a 0x2ad44ac84b30962 0xfe41f98957000a 0xbd411e8f1a809f) (w 0x2952063c6331a72 0x25a4258895908a6 0x340c24c40c7818e 0x2234259895908a6)))))) (q (q (q (q (q (w 0x131c0c3804f018e 0x11644ae85a30382 0x257c0eb80410a6a 0x3a411c813b0c6e) (w 0x25642298f3c809f 0x374411c81d703c2 0x257c027813b0a56 0x127c17540c78c6e)) (q (w 0x254c5348087021a 0x13c063895d01d2 0x55c39841878346 0x61c446843f0c1a) (w 0xf1c2bd801f021a 0x31c4ae8a6916ce 0x3a44a9804f1516 0x255447d89610a2a))) (q (q (w 0x4ec31b895f0346 0x96c6fe8356809f 0xc4443d8adf0ede 0xcfc073832a818f) (w 0xca2074c397033a 0x1664584410d867a 0x1b8437180408277 0x7065c78a0a830f)) (q (w 0x2d041e887f31415 0x84c0ef8fbb1426 0x284a0ebc215041e 0x29740e081871ede) (w 0xb7c7dd853710f6 0x17e41fb89d10dd6 0x854109820f030e 0xfdc1558d228383)))) (q (q (q (w 0x4ec4f18b090af2 0x32820efca070382 0x1bac7dd85df20ee 0xfec109820f042a) (w 0x21ec41081871426 0x77c4de8fa51416 0x1dd40e0813b140e 0x77e109820f042a)) (q (w 0x3d5c08383cf1675 0x3e945ca8a0b12fe 0x2c0c327843f04b6 0x83c2fa821503be) (w 0xe7c2d783f71a46 0x15e42fc85fb0e4a 0x70409d89e31612 0xf4c28a8eae8277))) (q (q (w 0x1c941cf818703ae 0x1cbc3e885f90bf6 0x2c4a09dc13b0382 0x193c21f825b02ba) (w 0x83c2fa82151606 0x17e42fd8725073e 0x278c4bf8b090af2 0x113405b8efe830f)) (q (w 0x329c558801f01b6 0x298c4208a510936 0x27cc4cc8917091a 0x1cbc3bb839f0276) (w 0x61c5038879163e 0x16942bc897f13c6 0x1c9410982150792 0xabc58485f90bf6))))) (q (q (q (q (w 0x26f42238ca6816f 0x281c43c8b1f016e 0x15e44bf89e3030e 0x84c10a83c90b4a) (w 0x2c242fc85fb0e4a 0x41c0ae8d50816f 0x278c0c38a07016e 0x8544bf83c90b4a)) (q (w 0x17ec392839f0426 0x63205bcb090bf2 0x1c941e188e903b6 0x4ec4f985f90bf6) (w 0x195c33b40b7816e 0x83c10a87748277 0x70637081878426 0x14dc0ebce1510f5))) (q (q (w 0x854109820f016e 0x2de7d28a0b1426 0x3eec05b82df0ee9 0x70410a8213041e) (w 0x70631086f8816f 0x2de0c386eb016d 0x1ba0c3c59b1d81 0x166c57f41db8106)) (q (w 0x4440de417782ee 0x74c57641bd810e 0x7862ec8ab683bf 0x1742107c7951309) (w 0x1b40cd40bd817a 0x18e0df87fd00c6 0x113a036c2650c2d 0x3ccc37c419b816e)))) (q (q (q (w 0x85605b83fe8427 0x299a11cc0b715e5 0x2dc59042ab816e 0xbae05b8c18859b) (w 0x4a187c0b7187d 0x2dc0074013816e 0x2605b8008801f 0x30b21e3c0b71ab5)) (q (w 0x2dc42343c9816e 0xfde05b853a87a3 0x24721fcc0b71a81 0x2dc60543fb816e) (w 0x113e05b8f5a87ff 0x1eda229c0b71eed 0x2dc4444459816e 0x122e05b8d1a88df))) (q (q (w 0x319a24dc0b718d1 0x2dc5c544bd816e 0x149e05b8d2089ff 0x308222ac0b708a9) (w 0x2dc7a7452b816e 0x14de05b8cee8a63 0x4da29dc0b71741 0x2dc6224137816e)) (q (w 0x13f605b84fc8a8f 0x1502218c0b70861 0x2dc7d54541816e 0x10e605b84388a93) (w 0x200a039c0b700e5 0x2dc7ae454f816e 0x16a605b89248b27 0x13ea2d6c0b71559)))))))) (q (q (q (q (q (q (q (w 0x2dc48c44fb816e 0x16ce05b8c468b63 0x14e22fac0b71865 0x2dc2104539816e) (w 0x17e605b8aa28843 0x307a2fdc0b70cc5 0x2dc244460d816e 0x12265c28f14816f)) (q (w 0x11dc0988cff0265 0x18ce35c8ab888ef 0xf7e1ef83e11801 0xf7a31bc6eb131d) (w 0xb7c4c743df8dba 0x25421efc3df0cc7 0xbd4448866b839e 0x3d5c03d869705aa))) (q (q (w 0xd441ef897104f6 0x1ee31b8663098e 0x24dc111843d0c0d 0x267c1f083db00f6) (w 0x1b844c7407b8c6e 0x21f441088f887bf 0xf841ee83db10f6 0x1ec4d18637133e)) (q (w 0x32841ef89ae80f7 0xf841ed887b1042 0x18dc4cf807b134e 0x16646a785d080f7) (w 0x1ec377895487b7 0xf7679d806e80f7 0x6ea1efc3a52095 0x1f443bb83d7182e)))) (q (q (q (w 0x1ee03d898e87c3 0xf043d4816d03f1 0x12da31bc23308ca 0x1c6c2e844b797e2) (w 0x24c0ad81b88cc7 0x1a661dd8fda8d1b 0x1aaa174c2e90cd5 0x6e2335c60116e2)) (q (w 0x41f41ca46b594b2 0x242470d8bf28d87 0x217411e46c9810e 0x133c1ff423d953e) (w 0x112419546cb842a 0x3a046be853a8dab 0x1ca236bc27b10ba 0x21c5c346d98ad2))) (q (q (w 0x40e26881028dbb 0x1d92373c1cb116d 0xe7c4cb89ff0bce 0x309456887128bcf) (w 0x1ec34546e98afe 0x1bc61d085170d17 0xa4c16e82d90d8d 0x27fc0cd88aa8527)) (q (w 0x26cc81b81cd0392 0x7560ea892c8def 0x1cc2383c7951385 0x25603d809b012a) (w 0x1ec0c7805b0755 0xcc46578095057e 0xd6c1ab895101b2 0x282449189691252))))) (q (q (q (q (w 0x21ec56f87070f2a 0x25638e887d15f2 0x206c15f805b0371 0xcc46578d4b0756) (w 0x1d24057835b01b2 0x1c744a88adf15f2 0x24a443d887d10fe 0x25a44918a09055e)) (q (w 0x1d4a04dccf100f6 0x130c01740af8c3e 0x1c1e6948d268c3f 0x136a13fc27f17dd) (w 0xeac12b470f9946 0x2a2c3a484ab0d1a 0x17d2388c07b10fe 0x1b446fa45f58e0e))) (q (q (w 0x2c2c0db46d189ea 0x1cf4068470786b2 0x7c23a8059052e 0x15840bf871901b6) (w 0x1d9c58b81b71a4a 0x1f1c3e4876d1002 0x1c72068c07b0b0e 0x1b7c516417f8c76)) (q (w 0x1d241598c42852f 0x261443f804d0ade 0x136317863b11de 0x5b40bfc62f02fd) (w 0x1084452471782ca 0x40e40e381c313f2 0x293c53541c791de 0x28ba38cca2d13f2)))) (q (q (q (w 0x20b43134723a0d2 0xbac2e589f88e8f 0x23222e5c5150556 0x144c20d8dc3022e) (w 0x15c42bc83590b96 0x5400386eb1876 0x2b7c4b487171386 0xcec1ec887b101a)) (q (w 0xc144eb86ef0652 0x3400a8e1101ce 0x2e942e5c0f5000e 0x43439285968e9f) (w 0x190c37786e10caa 0x20d45388577087e 0x286c43e88790bbe 0x288c5d283050dd6))) (q (q (w 0x3d438b874f1722 0x1b4450d410d93ae 0xf341c981ec8da3 0x219446484390322) (w 0x2d2c73d80870152 0x7b678b89690aaa 0x1c644eb840b0599 0x5c4477818707a2)) (q (w 0x1c5c61d8ba5002a 0x5c63798b750af2 0x71c0e9818713f1 0x2e9428c81708873) (w 0x1b7c3684171945e 0xe2c3928171145a 0x2dd4073830503da 0x288c18e8577087e)))))) (q (q (q (q (q (w 0x30ec1918b910c3a 0x384438b8439174a 0x3d40868007001a 0xa5c21b40e7802a) (w 0x9c431682a102e2 0x10e4073820b183a 0x3d40868323002a 0x10e404d40e7974a)) (q (w 0xc8c00a80e7020e 0x41a073c0f5021a 0x2543e381718bd2 0x3a4c00a843907b2) (w 0xc8c38b800d0dd6 0x275c08680f501ce 0x82e37589d683db 0x248c72882a70e45))) (q (q (w 0x1a7403d89851412 0x41c82a89690622 0x41c45c88a23174a 0x261214bc9850e2e) (w 0xa865d281110cde 0xa9e08b81cb0ef5 0x2e9408683410651 0x3fc15388c8821b)) (q (w 0x26145d282a101ee 0x41a45178351021a 0x310a07bc71720e2 0x2a543a4825b0866) (w 0xc441a8820b10fe 0x71c72888ef130a 0x2e9400a800701ee 0x41544b440f7852e)))) (q (q (q (w 0x10e207bc0f7021b 0x1c7407b9071002a 0x3dc38b8397073e 0x1b7c5648a1a838f) (w 0x1404254839904b6 0x71c073831d0696 0x2dd45d28b911446 0x41c407b8577087e)) (q (w 0x1b845de40e78e2e 0x7b44eb8e010a02 0x212a07bc717072e 0x1bac377839d04b6) (w 0x275c07389c30e2e 0x41c5878e92838f 0x1c5c073800d038e 0xd2c2b841c7a0e2))) (q (q (w 0x3dc0e380f503da 0x172a07bcba50e2e 0x71e5d280f701ce 0x1a6a0f6c5df1445) (w 0x82e4b488c9022e 0x82c64580ff02fd 0x3dc4c2871720aa 0x275c26a81c7174a)) (q (w 0x176429f853681ef 0x72c0c641c78bae 0xa5e0b184f50417 0x724452819b13ad) (w 0x5414b89851022 0x23220e4c0f713d2 0x71e00a81c9038e 0x71e0e3825d12d1))))) (q (q (q (q (w 0x261436683a706d9 0x58c0c6863e8393 0x41c0df8015000e 0xc340f288a51666) (w 0x71c0f1825d12d2 0x1c9c35b8074852f 0x2f1c2d78a5d145a 0xdb45178771073e)) (q (w 0x261436681c9055a 0x232412e8969052e 0x27a40e381bf03c6 0x2d94083407581ee) (w 0x176429789d6838f 0x175a150c1e3052f 0x275c00a85d90a62 0x2a441058aee854f))) (q (q (w 0x25a407b81c902c6 0x36dc64d861c8393 0x16bc0b183c30e52 0x1b3418887068417) (w 0x1a6426c42ad930a 0x16bc1058d010a5a 0x724517420b82c6 0x229459981070416)) (q (w 0x6fc46482ad03ca 0x25a4150830d054e 0x275c07b807520aa 0x1d46728aa680eb) (w 0xa5c81c41c981ee 0x72603a81c9037e 0x7244eb851f0619 0x70c0478b6e8417)))) (q (q (q (w 0x27a44e1820b114a 0x82e07b807511de 0x2dbc0bf80870479 0xd4407b89e9038e) (w 0x70c00389d70dd6 0x2a020bfc07511de 0x21c2508401189a 0x70c0bf8a2316de)) (q (w 0x1d447789e9114a 0x82c3758a1b01ee 0x275c2978c8713ae 0x43403ac1c9061a) (w 0x34bc79b40f7974a 0x1ec5dd410d888e 0x70e03d873682ff 0x1cf2001c07b0005))) (q (q (w 0x1ec39f41c780f6 0x82e03d83ec8393 0x243211ec07b0fb9 0x1ec3ef429780f6) (w 0xa9e03d877e8543 0x1cd2194c07b0e61 0x1ec676434180f6 0xdb603d8e5c8697)) (q (w 0x30121f6c07b1c49 0x1ec40d443380f6 0xeae03d83aa8873 0x35520aac07b02a9) (w 0x1ec49044a980f6 0x147e03d8bb089eb 0x13ba296c07b1765 0x1ec1c244ef80f6))))))) (q (q (q (q (q (q (w 0x9de03d8276870b 0x3bfa298c07b0c11 0x1ec445453f80f6 0x16fe03d85be8b97) (w 0x12121b9c07b06e5 0x1ec6ef448580f6 0x10d603d84348bd3 0x34a17dc07b05f5)) (q (w 0x1ec1b140d380f6 0x182603d8e1286c7 0x11da12bc07b04ad 0x74c4fc407b80f6) (w 0x18fe52d871c88ef 0x16b209cc1390169 0x3ed43d845ad882a 0x19c63388b6c8d33))) (q (q (w 0xaea34dc6e314ed 0x1e6c0dc83d506fe 0x21fc39787490fa2 0x415c377823a86ff) (w 0x194399423b84ba 0x1b460a7856e80cb 0x1ff420c85b30b85 0x6fc77345b3837e)) (q (w 0x8ee11d80408dbf 0x11842bb850f1b7d 0xd72032c0650476 0x3fc4814423b8626) (w 0x373403281ff00ca 0xc4c194829688c3 0x233a2bbc359148a 0x1bde0df86f7108a)))) (q (q (q (w 0x1bdc38bc1d313fd 0x190c146836c8def 0x41a146c4471e6e 0x10f4783471997ba) (w 0x1c8e052881e887b 0x2b400288691bc1 0x1b0c0044731a0ae 0x8cc0d9905d0b52)) (q (w 0x39ec1af80088367 0x29401881b304aa 0x8cc82b827b0596 0x16646ee858e86bf) (w 0x131c37782a3096e 0xd7c37683670dc6 0x97416581b304aa 0x294398905704f6))) (q (q (w 0xc611980070062 0x8cc0188a9f20ad 0x136728804c8063 0x1ce20d9c44b1011) (w 0x26141d082558756 0x23221afc9231412 0x74c0e589f908b2 0x112e4d4862f0faa)) (q (w 0xe1222cc0571705 0x1f1c3da826906f6 0xf64397876f14d2 0x288c4918a0912a2) (w 0x12dc1d1871c896f 0x1b34156811b13d2 0x15f427742ad930a 0x4c42e6842b0036))))) (q (q (q (q (w 0x1ecc3af88130266 0x14f41ac870700aa 0x1ea02ac117039a 0x2b142e6801b02b6) (w 0x1d244098133036e 0x6e08b81cd0ebe 0x56c2be86a115cd 0x1e8c194820b0632)) (q (w 0x13c407e87550eae 0x4c4217801d01aa 0x7619a81cd0266 0x15f4214857709e9) (w 0x2b142e6815b0042 0x1d843b68817036e 0xd6c19a801d0eba 0x218c3d98bc10dfa))) (q (q (w 0x73408b80550036 0xca439c401b8a42 0x3cec22f8460803b 0xdbc1fb814680ab) (w 0x3560a4876e80f7 0x19da07ec6eb15ad 0x123c08340d381a6 0x185a098c1070c2e)) (q (w 0x96c47e8131093a 0x41c07e87e107c6 0x4c676881fb07ca 0x472099ca7503f5) (w 0x38d434d411d86e6 0x26cc2d781e51ae6 0xe9c4cb880b042e 0x1d6c08e83a51896)))) (q (q (q (w 0x255c1cf83410392 0x1dbc54a856f062a 0x24047e0815d16ce 0x31dc4d2827b04e6) (w 0x7bc12d887d106a 0x4c40fd83ef0f8a 0x244407e87e10266 0x47416f8ad6823b)) (q (w 0x24c0fd808f1126 0x47604381330132 0x25ca0a3c21906b5 0xb7c63b80c7046e) (w 0x207c47e834915ae 0x23f43738291028e 0x21ec56f887d106a 0x5e2063c7e10642))) (q (q (w 0xa7414d88191afe 0x4cc098827304e2 0x16bc03041479222 0x15bc1d3839f1366) (w 0x31dc40c40619202 0x424030825d0782 0x1b9c1488147042e 0x201441a80c71896)) (q (w 0x96c190887f10fa 0x244407e87e10266 0x224c0df81fb0262 0x47404781a9034e) (w 0x186043813303f6 0x31e57583a70add 0x3f64808321082a 0x3f419081871a91)))))) (q (q (q (q (q (w 0x202a07ec3e7034e 0x10540c38aeb0462 0x19fc323411d87ce 0x20d425884911352) (w 0x2bb440c825b10fa 0x224c07e83c1023a 0x18412d8131011e 0x31a07ec1fb0266)) (q (w 0x2bfc81e81490b4a 0x96c0fd80611692 0x2d22030c0fd1202 0x169481e40c782ee) (w 0x19d414240fd95fe 0x224c56682f50d2a 0x7fc25884b31352 0x2bb4099813107ca))) (q (q (w 0x15d208ec1fb018e 0x9142bc85c902c2 0x224c17a86950caa 0xf9c25884b31352) (w 0x2bac43f874907ca 0x24040308133023a 0x7ec0638aed0262 0x1a5417a8892818f)) (q (w 0x2e9c25889a90966 0x2b5a08ec3c107e2 0x2a2c08885150a26 0x15e42d282f714de) (w 0xf9c2e2811d15fe 0x31c138806107c6 0x47609981fb0262 0x2d240a48d490371)))) (q (q (q (w 0x1d2408e8997030e 0x31c03083e710fe 0x96c33040c783f6 0x2064099844715ae) (w 0x244409881fb0782 0x1d24558411d818e 0x18408e890110fe 0x31f2098c0c71222)) (q (w 0x324c77b4133874e 0x16bc480887f0e92 0x54c40581331366 0x4c44cb811d1202) (w 0x7ec03080c71222 0x35744b4406184b6 0x4c67fe874c823b 0x15e42bf8d271315))) (q (q (w 0xa8422681c88267 0x2cb42b0801f0992 0x5445b78aa7147a 0x14fa0a3c87f100a) (w 0x18fc0dc415180b2 0x21fc3a48951160e 0x5de2bc844282a7 0x69e18b833107a5)) (q (w 0x6a604c84050929 0xa5a0e6c3411b1d 0x1a341d587110a2e 0x1e720f7c87f0e92) (w 0xd5c1d083a30482 0x2ada0fdc3d312a2 0xfc1a2420b85da 0x21b44cd4217824a))))) (q (q (q (q (w 0x22a42908a828463 0x21b42c38298846f 0xd043f142458de6 0x23d414c88ee84e7) (w 0x14cc0928e7c8533 0xa765b58a828537 0x8540048413173d 0x26005807f00fa)) (q (w 0x1b8412886ef06e1 0xfc10b8145019a 0x6fc0f08125037e 0xa6a0f0c1bf10ce) (w 0x2c2ed85370326 0x4fc08580088327 0x2adc01f8217028a 0x78467c81250326))) (q (q (w 0x260df80fb037e 0x68a07dc1d313e9 0x1bac37780fb1622 0x21c05282d5020e) (w 0xfc03f80c5019a 0x14bc15587fd156e 0x26004800b037e 0x4962e1819b03a1)) (q (w 0x2600580090a96 0x14940cf839f0315 0x6fc03b8ead02d2 0x19ba09fcab70ffa) (w 0xe9c1888b05034a 0x1bbc0d1419390e2 0x1bda0c9c2df0326 0x1ff426a816509e6)))) (q (q (q (w 0x1c5c2d28572833f 0x64c0cf81df02d2 0x8520c9c7fd0012 0x116c08581a5a0de) (w 0x169403b806300d2 0x6fc0cf871703be 0x2adc3fe854b0012 0x692031c19307ca)) (q (w 0x1dc034845b0b3e 0x2adc3fe854b037e 0x11c05b419f87ca 0x5d20d2c5a307a2) (w 0x322c0d2819d067a 0x67c0ef80ff09aa 0x1ff42a58009037e 0x5d638683e5156e))) (q (q (w 0x5d40b4816503bd 0x243fe819300c6 0x72c6b6803480c7 0xd6031859b037e) (w 0x170c20c80110841 0x18c00480350522 0x5a600a80aa806b 0x66c2ea852f03a1)) (q (w 0xd400a81690b36 0x1fda01ac1bf00c6 0x73c00b406380ea 0x5a6164810680eb) (w 0x6fc0e88845156d 0x64e6b0810682eb 0x3dd20cec0a9020d 0x67e0548b8f1e26))))))))) (q (q (q (q (q (q (q (q (w 0x379c19d80d51915 0xb7c0a086ef09a2 0x77c6b78109042a 0x3e447e68bd70a92) (w 0xb4416982f104b6 0x21c43fe8009037e 0x2d0c10c81750152 0x1284200819f0896)) (q (w 0x21ec41080a9093e 0x3abc07d899b02ea 0x88c71682de81ab 0x35408386ef0346) (w 0x3ec438872f0f6a 0x2dc0ef40d59d5e 0x3541f980471bca 0x240df8eaf0ffa))) (q (q (w 0x1764190404782ea 0x3922023c1bf008e 0x185c303825b0bba 0x2a6c6d380870802) (w 0x356111887b1042 0x14945b08f291229 0x1bbc0d1822301aa 0x6fc083872f0f36)) (q (w 0x85403f80fb10e2 0x5d419085330a52 0x356023852f0ffa 0xb7c38b8a6d0895) (w 0x82c0bc8013078a 0x149421f804505ea 0x295406280c90862 0x77c06a80a91ade)))) (q (q (q (w 0xd400481bf00e2 0x1fc4cd80fb0a2a 0xc842998529042a 0x11c29787fd02ea) (w 0x1b9c0cd85c2808f 0x11e0ba80470a96 0x1c62a586e70249 0x75c07d40d5836a)) (q (w 0x49606a899b0d72 0x1a12095c12b171d 0x4ac22541418d72 0x50432a84c7024a) (w 0x11c1ec886b0e2e 0x35443880351336 0xc2c21986f8824b 0x197414386a7098a))) (q (q (w 0x149418185df0cb6 0x1ae443c8a710f7a 0x21ac0a081251336 0xf6442c87171336) (w 0x1abc023850901f6 0x49606a8871006a 0x13a429182a70ff5 0x129c2568b410df2)) (q (w 0x4bc30d84b113e2 0x3ec1ec88591336 0x11c03880d50a12 0x2e3a038c0d508ee) (w 0x195426d812b87ea 0x14942ef84470c86 0x131c09684df075a 0x3ec43c87bd0d5e))))) (q (q (q (q (w 0x35409280710a12 0x41a01ac047006a 0xb542fd80871622 0x42409a80cd018a) (w 0xd416f404780ee 0x41a01ac6eb0dc2 0x9440a2407185ea 0x3ec0238045019a)) (q (w 0x4241dd8198808f 0x77c0b38d78818b 0x6fc03e83bf19d6 0x1ff42a580350012) (w 0xe6401a407d956e 0x4b617c8e4e824b 0xb7c29a86bf1335 0xd41e187170a96))) (q (q (w 0x19542b2412f8ffa 0x1ae40c5852508ba 0x516370899a826b 0x4b423b82df026a) (w 0x1f4007854b008a 0x4b60df87fd156e 0x1c5a093c12706d5 0x15e4118412d825a)) (q (w 0xc840df865100f6 0x1ee55b854b008a 0x8540d18411008d 0x1c5c093807b0216) (w 0xe7c1e1812f025a 0xb7c03e800f024a 0x1ff40b380c5156e 0xc840df80350a96)))) (q (q (q (w 0x1bac2bf8c7a808f 0x1ae409f886d0d5e 0x51423b82df0de6 0x11c02483d910b2) (w 0x1ec0858b2b042a 0xf0c38b812f025a 0xc8455b8125073e 0x314007800d05be)) (q (w 0xd42a587fd02ce 0x114707807d037e 0x6fc0b380c5001e 0x2adc3fe854b006a) (w 0x92c640400d80fa 0x58c0628013008a 0x240df800d03be 0x2adc3fe854b006a))) (q (q (w 0xc74081400d80fa 0x20a402282150026 0x2dc0b1812101fe 0x1dc03f81df0556) (w 0x2adc190807d001a 0x240df854b0ffa 0x2752004c0d5006a 0x12940f7400d8dd6)) (q (w 0x3450c400f96ce 0x1a2434b8a22801b 0xd616a86f90c32 0xd5c34f86030019) (w 0x21ec410872f0f6a 0x1bac50c400d8dea 0xbec25c879d0446 0x1af4345800d0482)))))) (q (q (q (q (q (w 0x1c7414780350dea 0x247c28b83d713aa 0xf6442c87c7140a 0x840118a80801b) (w 0x16c02e80ba8043 0x1161388106806b 0x2a2a023ce81020d 0x129411e404982ee)) (q (w 0x1ee482810680ef 0x41a03ec6d7020d 0x3a8c083407f9b76 0x31653289de816f) (w 0x541f280610ca5 0x3fe177844081ab 0xafa081c329104d 0x119a085c1f303e2))) (q (q (w 0xb3c08341218cca 0x49e16f80b4824b 0x26244a984ab03dd 0x1c42096c4a512fa) (w 0x4be508896d0b8e 0x20e42f6810d1409 0x4fe18881fa826b 0x8020a2c4b303f5)) (q (w 0x4b44bd41758012 0x111c0ab8328825b 0x1a344b08967052e 0x4d20bbc87f0e92) (w 0x12ac0bb800f0756 0x1294078812f0af6 0x264553868d0606 0x3c643f87490372)))) (q (q (q (w 0x2fea097c19b0169 0x1bb4678413583ca 0x904134838482ef 0x1dbc716811b0746) (w 0x2d9c534813112a2 0x25d41e589c112b2 0x1cbc3da89bb120e 0x25d46bd89c88263)) (q (w 0x2624547898a82f3 0x67e1298cc88333 0x1c420d1c4fd1045 0x23ca007c00f0a3a) (w 0x26220d2c8a9060e 0x13f40e841b590a6 0x3e0078b668397 0xe8c1d082e70241))) (q (q (w 0x8ac02d82be8243 0x24c04c8384839f 0x254453782e305ce 0x78633484da83bf) (w 0x2aa0f2c30f0ba1 0xc441ef41ef8dbe 0x8064c4896d11e6 0x25bc4978a15027d)) (q (w 0x48609083d2827f 0x12ac15085170b95 0x1f1c315420b894a 0x46c0dd421787b2) (w 0x7c482989228463 0x6fc77380788497 0x25d47e9897a84a3 0x10344ef425392f2))))) (q (q (q (q (w 0x64194883884e3 0x1a34037810d02ae 0x254c42484a5088e 0x25d44c4897b1306) (w 0x21fc3a4897911fe 0xa1e3418678821b 0x257c4ac8d9301e1 0x1ef4086905712ba)) (q (w 0x17d443f8879100a 0x1a043868105098e 0x8d43918e66821b 0x26244bd895300de) (w 0x4ac0f0429b92ea 0xa9e1d286d08257 0xe7c83481490add 0x7845fc872909ee))) (q (q (w 0x415c15388d70b4a 0x16d45f7825b0536 0x43408284c70cd2 0xa6e82b895283c3) (w 0x235a164c39f1959 0xb3e1ec87c70c56 0x1a9435b851b0e4d 0xb3c2d28ef90986)) (q (w 0xa6c82b895f159e 0x17940f0887b16ee 0x3a086c105021a 0x351c0f988e311ce) (w 0x8043a6876f042e 0xd4469a825301c6 0x21fc40283d90f8e 0x1df2007c72f0e96)))) (q (q (q (w 0x31dc68a8a910512 0x2124096895107a6 0x25d44c489831302 0xd444bc897d11fe) (w 0x21ec41083d90f8e 0x5ec08288790f7a 0x574078400f801e 0x512071c87f100a)) (q (w 0xd44071890f13c2 0x21ec56f83d90f8e 0x4c44db40f18622 0x279c04e806c825b) (w 0xd4407180f113ca 0x154c65e81fa80db 0x1b4062891313e2 0xd440078311025a))) (q (q (w 0x21fc3a483d90f8e 0x21e43de887b15be 0x1dc101400f820a 0xcc4353406d875e) (w 0x1b403bc3b90d7a 0x12468a828f0a2e 0x21244a883d30956 0x25d44c4897b1302)) (q (w 0x1f1c386897d11fe 0x21ec5bb882107b2 0x6cc08c801c81c7 0xe841d1821f044e) (w 0xf4c1ab85df0492 0x23ac47688d111ce 0x21ec56f83d90f8e 0x1c9a00ec2170622))))))) (q (q (q (q (q (q (w 0x130c35486b7031a 0x3c643d8b771df2 0x3c42d2801d11bd 0x17940718311042e) (w 0x98c43c87bd001e 0x1a043868105021a 0x34d47438560803b 0x187c2ae40e392f2)) (q (w 0x3f3409987930212 0xbd416188b50a76 0x5ec6ed801b05e6 0x354c3e3880101c6) (w 0x25ec82b8953016a 0x25e44be88ff1312 0x16d40918eab17de 0x19a454683c9087e))) (q (q (w 0x131c566845f1aee 0x2e5200dc01d020a 0x4aa071c581074a 0x182c1fc40f18cd2) (w 0x19a45468bef01e2 0x38c46b80b5098e 0x96c2da895f12ba 0x2b3422f843f17de)) (q (w 0x4aa071d057098e 0x1efc4028ca70af2 0x2fbc12d815d0712 0x131c5668669087e) (w 0x5546cd40f18622 0xe0c197821f044e 0x29e429d83570712 0x1f1c17982c31602)))) (q (q (q (w 0x27844f28d531bb6 0x38c18880f1121e 0x2b3412d845f0036 0x131c2da8bef1d56) (w 0x11b200dc01d020a 0x2a7457d841d0116 0x20c0838b65111e 0x38e4c4806f000a)) (q (w 0x25f4743814711b1 0x3c64bc897b11fe 0x1474078817b00ed 0xb54147829d0a2e) (w 0x254c4a88d1507a6 0x25f400e870d01c6 0x26044c1897b11fe 0x262439787d11092))) (q (q (w 0x6c43d8b771042 0x304c3654077820a 0x1954321843f01c7 0x254416a89770d2a) (w 0x21e43de80770bca 0x4144b989831092 0x14b203bc01b003a 0x7c05d864302ae)) (q (w 0x3344078cb6714d2 0x21e459680870f7a 0x57453485df0213 0x4144f68a1f144e) (w 0x20476e410d8d02 0xdfa040c00511ee 0x21c0538ef71952 0x41c43f87490102))))) (q (q (q (q (w 0x414086806f0106 0x1dc00d801d0e1a 0x329c23e80f08103 0x1ef466880a78c86) (w 0x29a443c8805010e 0x24f44ef89f710fe 0x42424140f18d02 0x25746c98967159e)) (q (w 0x1c3408280f10102 0x1dc00d801d0d02 0x3c680781068103 0x29a4652876f010e) (w 0x1cbc3a5831102ba 0x177c37a866a8213 0x3408489e51496 0xa7405a82190a2a))) (q (q (w 0x2ddc16a811106ae 0x25441248adf1042 0x414086831110f6 0x20400d801d0e1a) (w 0x2c9429f410d80ee 0x9a43e38123870a 0xf64010811904c2 0x29a45b3876f0d3a)) (q (w 0x27dc48989f113ea 0x20408689df018a 0x6c00e848d020a 0x2b04479402180ee) (w 0x1a5441782d50b4a 0x195482e8e7f1e62 0x2ec321825b17be 0x41d42b94081944e)))) (q (q (q (w 0x2d2086c149029e 0x3f4095c43f01c6 0x1694615871c8263 0x190c04086550402) (w 0x21e43a587bd0262 0x287c51385df0e5e 0x2d2040c5e5020a 0x41c5b288a3153a)) (q (w 0x4c64b3806f0106 0x2b3c28984c30701 0x6ec08886ef009e 0xff427f84a1010e) (w 0x2ddc43f87490292 0x2e1c037413390f6 0x75418a81cc828b 0x21d4199414787be))) (q (q (w 0x136c41783fd0d62 0x381c0a388d70b4a 0x9941348655020e 0x51456780bb0c86) (w 0x2a9c0dc801f010e 0x1d241ec87c70266 0x1bfc397874b10fe 0x4ac09880fd016a)) (q (w 0x38c2095c0fd0bca 0x10fc321864704d2 0x46405a865501c6 0x941208695001a) (w 0xe841d180490492 0x25441e9835705aa 0x2b7c3de812b0622 0xf6443d88790f8e)))))) (q (q (q (q (q (w 0x20407e85e5020a 0x7400d80770042 0x53c05188e48103 0x36cc08340a38292) (w 0x1a74716828505aa 0x415c4af81d912a2 0x1ef405181b9010e 0x21e43a48adf16ee)) (q (w 0x24f44fb887f10f6 0x1dc01080650102 0x6e082801d0036 0x3f7428b86bd0d15) (w 0x216400ec1b512a2 0x26244bd898507b2 0x6c082897d11fe 0x2d43778a368043))) (q (q (w 0x14c3b740778036 0xb5410c8c590372 0x254083895106ae 0x6c03b83510622) (w 0x21ec56f887f0e92 0xdec5c14053820a 0x1dbc4a886bd0512 0x2d4377895f18f6)) (q (w 0x27f44dc85530d1a 0x14c4ef80c513e2 0xf6442c87c70036 0x21ec56f887f0e92) (w 0x2e1c41e4053820a 0x1e3c552826c80ef 0x46402b83a3038e 0x1dc4b6876f0356)))) (q (q (q (w 0x29a400f8087016a 0x27b45168a5302ba 0x1d241ec87c71256 0x2bc17f407790fe) (w 0x2a542bd86a30d42 0x16402b8ca70ac6 0x21fc40283d910b2 0x114202cc87b1042)) (q (w 0x27c0ab87510fae 0x7c02c87950a7e 0x29a45b38b2d097e 0x25746c989690c36) (w 0x4144b2896111f6 0x5544f0873880b3 0xad4078408182ba 0x2040dc876f010e))) (q (q (w 0x8640f880250482 0xb5412483a10746 0xc444a883d306ae 0x1f1c03b905700b2) (w 0x2b7c43f874907b2 0x166246810510f6 0x1af417182e708b1 0x31ec4a8876f0f2a)) (q (w 0x29a405a86ef12be 0x3144f889fd13f2 0x2164029805913be 0x18f400d810507b2) (w 0x3f7c0dc40218042 0x1d2451c845f021a 0x14e4c489fd10fe 0x223a02cc01b1db1))))) (q (q (q (q (w 0x1641aa84bf1e06 0x6c01084c7130a 0x5641af4059820a 0x7ec1d1821f197a) (w 0x4741e982491c5a 0x2d4377809512d2 0x270c4918a091436 0x21fc3a483d90f8e)) (q (w 0x1de082887b15be 0xb9c08d83a10451 0x77c1e9835705c6 0x246c4b2831112a2) (w 0xf643e389bf1402 0x214a04fc87b15be 0x26ec4a883d30de2 0x27c30d8a3f0962))) (q (q (w 0x14c03b879520ae 0xf643e3801b0042 0x41402c887b1042 0x2a42d28b9c80ef) (w 0x96c1538f0900aa 0x1dc1aa845f0ca6 0x6c01084c700b2 0x37642984059820a)) (q (w 0x31ec4a886bd0d76 0x14c4f889131372 0x216400d89f90042 0x14e082805907b2) (w 0xa9c47285a500a9 0x14c22f865304b6 0x414263805912f6 0x3c4b440218042)))) (q (q (q (w 0x12c4010801b0e1a 0x3e0109057025a 0x23fc4c4801d1309 0x761ec885912fa) (w 0x1dbc13082690245 0x29a408d81190d3a 0x289c529896d02ba 0x1f1c508892b13da)) (q (w 0x14e43f874907b2 0x328202ac2ad12d1 0x259456784831556 0x14c02a887b1042) (w 0x3c2469057003a 0x16600d81050042 0x1dbc0dc82690a7d 0x46c08c800d0102))) (q (q (w 0xb9c42983a103e2 0xf4c1ab835905c6 0x16418889510f2a 0x740298055097e) (w 0x1f1c007848d20ae 0x2b7c43f874907b2 0x41400d802110f6 0xca42628296801f)) (q (w 0x1ac201847302ae 0x26e41388fa90366 0x27dc4ef887f100a 0xa43bc89f11226) (w 0x328453486870802 0x25ec4fe89f513f2 0x24f44ef80c513ee 0x1ef443d8821001e)))))))) (q (q (q (q (q (q (w 0x41400d802110f2 0x6cc1d1835e801f 0x177c124871d1a2a 0x270c50d8a2312d2) (w 0x21e43de887b1042 0x177c335401d820a 0x44428a800d00a7 0xd6402ac853016a)) (q (w 0x27c30d894f0622 0x2542e78a3b003a 0x2ddc4108adf20ae 0x41400d802110f6) (w 0xcb41498950803b 0x10fc23a856d0986 0x177c2d280bb0c8a 0x286c511804d1fca))) (q (q (w 0x21e43de870d1246 0x20c083820f0f2a 0x101a026c105107a 0xa417183390fa6) (w 0x25441e98fdd0a3a 0x6d421386871a2a 0x26144c0884912a6 0x25f447f89891306)) (q (w 0x20841ec88590f8e 0x2e1c05a402990f6 0x6e440a808700b3 0x130c2b8814902ca) (w 0x177c18885a50d56 0x287c513896d0402 0x21ec5bb887f0e92 0x1ae032872f0e96)))) (q (q (q (w 0xc444a887950241 0x286c500891b12ca 0x21ec56f83d90f8e 0x41c056805880ef) (w 0x194073809b0fee 0xe84048829480b3 0x41a040c21d0176 0x32842008f270f2a)) (q (w 0x1dc25f888d159e 0x20e082887b1042 0x20c18880550491 0x1ac03b80590c36) (w 0x74246804d0052 0x8443d8b771042 0x7600781050036 0x2cea014c4931371))) (q (q (w 0x210c75a82650102 0x1234032871907b2 0x6e410c80870052 0x27e40518ca10d0e) (w 0x25ec48989fd13ea 0x154400e893d13ee 0x20845bb87bd001e 0x21fc43d88790e92)) (q (w 0x3e082801b0042 0x1ae410581c10329 0x26244c5898112ea 0x2164406897d11fe) (w 0x6e082800f07b2 0x1bc11a87231e15 0x1f1c6bd8a34803b 0x55465e402187b2))))) (q (q (q (q (w 0x904111879d0e72 0xd5c1d083a3044e 0x2854497831107a6 0x25446bd8a2112de) (w 0x1a0400d905702f2 0x21fc3a483d90f8e 0x414007887b15be 0x25ec6bd89fe8037)) (q (w 0xf643e3801b0053 0x844c4401b801e 0x145c28e84a88043 0xf64435857f190a) (w 0xcdc3108608809b 0x195428e83d30df2 0x25e422f864d0332 0x262c4c086b9009a))) (q (q (w 0x18f4263897d11fe 0x1561ec88590f8e 0xe8c02b837b04a9 0x25bc1e983870742) (w 0x21c05a814512a2 0x2854497893516ce 0xf643e389ef1fd2 0x21ec56f887f0e92)) (q (w 0x35ec02cc72f0e96 0x1ce2035c3d90f8e 0xb841d0811b02aa 0xf4c7cb8387164a) (w 0x2854497896f027e 0x254432a825b0282 0xf74157864d0ca6 0x154035835508be)))) (q (q (q (w 0x21ac3e384c70042 0x1d2c43d8adf07b2 0x1f1c01481050e5e 0x6c340800f07b2) (w 0x186c35c85b68037 0x26244c2898b1302 0x19405981008043 0x16482c84e106aa)) (q (w 0x26cc51784b11392 0x120401084c7146a 0x3c00d81050042 0x186c1d384628043) (w 0x27d44fc89ff0d72 0x6c010897b13fa 0x10ca00dc00f020a 0x1be41da851708f2))) (q (q (w 0x325c1e981990043 0x21e43e888590f7a 0x212439786b907b2 0x26244c1898b1302) (w 0x744e4402991fe 0xb5c333401d83b6 0x2740aa837f1072 0x32444e44055831e)) (q (w 0x2ec23a843f00aa 0x7408390191d86 0x24bc340806f0032 0x1ef45108a290bbe) (w 0x1fe4265401d90f2 0x46427287410212 0x1a9c1d083a30432 0x345416a8a910d56)))))) (q (q (w 0x254418883d31c5a 0x20845bb801d12de 0x177c43d87d10f6a 0x28544978a290e5e) (w 0x6c0148a21146a 0xa42408105001e 0x76082800f0036 0x2dea02ac6ef13b9)) (q (w 0x214c10981110986 0x25bc1888a910d56 0x3c94650840100aa 0x28d45148a2f0bbe) (w 0x20841ec88591442 0x1f1c6bd887b16ee 0x414014801d07b2 0xdc01b001e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,1761313),(6,579392512634829883031310229536),(7,9335169517162406502432),(9,98967590600851),(11,657604719695413264),(13,9150593969138768289824),(16,34349325082318443007505154443561668482971942158370),(21,1139547611097399503),(23,4381532852081048213366829793575056),(24,1058469619772547207),(25,1753202),(26,58830448975883),(29,963884132261617799),(32,1753270),(33,65289410679054060817121415),(34,102815948431406),(35,842268248410013742),(36,1139477232688496672),(37,1116995523670302840),(38,2535600817008947181953231597821984),(39,119309226369078),(40,9150643509288452178040),(41,61484056442545548688442609629353795634),(42,16912932988),(47,1117019163707097185),(48,94018043199622),(49,72543850833281343355224119),(50,14698537099),(51,76473708761182569728442483),(54,16617317549040808164815876629517844509),(55,1035928528602734689),(56,132503030603822),(57,8892285518812213018793),(58,657604719695413281),(60,113811735674913),(61,11806790008317568991264),(62,1058448727105191982),(63,1085462629361762350),(69,1139547061341700301),(77,1080963973643624480),(83,60154584830033290340632107588577091616),(85,1013430325702000673),(87,113652235457531251960594505),(91,1058470170803527726),(92,1058448728514551943),(93,58830449360938),(94,68010158000120707742744718),(95,8892393606853006991505),(96,8892384605702140387535),(97,131955757015072),(99,986382336437338246),(104,436943330585811472800078864689718356033551),(105,20605366676720917908702815054700265506),(106,1058470170333364358),(116,544750443698991235197847158899),(123,131956496031856),(124,8892262988718240293006),(125,126458870415393),(127,8892366574258851537069),(129,1625818158386462726),(130,1892538),(131,1425454),(133,166029410197518),(135,134700644655253),(143,123707273224246),(146,96768432914478),(147,1523826),(148,10552519497145680920598),(151,1013416581269790865),(154,8892344060108602581137),(155,75264266383184937822576844),(156,117660429123741),(157,4612203994514123972650),(158,9150517408498885935224),(165,157239759601690),(168,193141315184890684246576979974),(169,102816282894368),(171,50032745381907),(175,139104396075057),(176,157240564908046),(180,792727004046802990),(184,1441281085924556832),(186,33),(187,231),(190,8597218666330316988586),(191,264949393471234821048244518918),(192,1139514622124163105),(193,8486434621845811880075),(194,1753143),(195,1013430326775996573),(197,4612231017211802509372),(198,1548320),(199,43433863675930),(201,1085481321059459118),(205,1013428126678753425),(206,113809185431598),(207,1053963823470993606),(208,15033663536),(209,5030617005654120920730732281987229),(210,9335169517707732418576),(211,96725355237781912846336018),(212,1504258905692782599),(215,14020088508102268911645),(216,1085489020795371696),(219,157232310468630),(220,157232310468622),(221,157232310435854),(222,157240565883023),(225,1787947744971800582),(227,1823976541990764550),(228,1841990940500246534),(229,1013416579323527201),(230,16321753051493542756696070),(231,50184320121860138040179832348880232454),(232,10201727009),(235,66528239034471),(236,16980517037),(238,896306371617738378730550288463),(242,1013430876129214617),(243,14563614824),(246,8855491060922825105507),(247,123709756555297),(252,873790146729820294),(254,873796743799586950),(255,124804368777350),(257,14905419600110310195234),(258,873791246241448070),(259,74961887160650264221007992),(260,873797843311214726),(261,1010265462141227400649450840096),(263,1080966169043001376),(266,116561924391106),(277,10847144912192706764806),(280,1288059732145324039),(282,824254950284402785),(283,9150233636087393361936),(284,1139534415615557826),(285,11437499269896189689875),(286,1824012830304206920),(289,7302553858654636807934968194465862),(290,47152719195987749615919164),(293,1360219032015683619),(296,1013430326574637089),(298,247604632505755320172889169930),(299,14315123814493904920648),(300,1139531115805499549),(302,1499250),(305,139104396075040),(309,10994520702001000833034),(311,10994736881380184383498),(313,1472695771055865862),(314,9335133493862006169661),(315,123623216840922668328001550),(319,9335137998015013806219),(320,1450016),(321,1053937981860438154),(323,579425459663894030720105799722),(326,60149737269758787654810196241998233606),(328,702641815480746017),(332,9298276037809067155484),(335,1139534413333717165),(336,1837523629186318408),(337,9298240006267967332527),(339,3959767069),(341,977399330331181209),(348,486447589735653418),(356,12685025312),(358,7933045819780329840787),(367,1761394),(372,925713),(373,1013429227600052418),(382,2039990),(384,16175136800),(385,1630431714076123171),(387,139103321694353),(390,123705259122711),(391,1013429226861772953),(395,11289668611578937106450),(399,102816485367922),(402,102816619585650),(403,102816350888050),(404,1751918947952836614),(405,819754100241612915),(411,563016481593196636),(417,1139547611097399374),(418,7969808679346279465096),(419,139102986379445),(420,139103321694361),(421,1824007879146037254),(433,309521583517174102103398023185),(436,108206498447123605403295782),(438,17531121683048928624328710),(441,123314123386406114666217497),(442,175925014822929),(446,1013409981917487127),(457,1139534415481421978),(468,1491058),(469,1751930493898776586),(476,2515266397298923014271456770277404),(480,129205704024239),(483,132506990600392),(484,9335137998014409965762),(487,139103053250593),(492,413),(493,9335137998014946959561),(496,1950154857059188758),(502,255045873156951779398740230154),(508,1139532215182966941),(509,98968060395688),(510,9335038907827223019674),(511,9335038905077705801922),(515,1468216364308684806),(516,9150666053128802877545),(522,139103322202307),(524,10470162465),(525,1035941177416278150),(528,1013430325701976209),(529,596758736424455115553405264077),(537,299613227610234533879222730786),(538,117578587760863920963895313),(539,8486322025807343861928),(540,1823983689890152463),(542,517972787999858726),(545,1139531660124684320),(548,139102986346675),(551,842273747646120104),(553,6899906535768945041562),(554,8670983143871089336523),(555,199018853261347),(562,1058470171944280203),(563,93702598165046504173453352),(564,995415378242396298),(565,1053955576194228362),(566,1053962173263995018),(567,9187491980132570366109),(568,579425459663898571705410470022),(572,199018786078797),(573,15089999657227509891106),(576,8389091360),(578,6490618679009670944675045944025094),(579,1139540460647653546),(580,623996742093032377855052742828),(581,8043622688235273388188),(589,8043591158639566749851),(599,981901281160478835),(606,98967590625448),(608,1117019165787865203),(611,15436898419),(613,1522266157712302098),(614,950359589014364275),(617,1134986279256711183),(619,891425031574052344718489354278),(620,1117027412326383731),(621,9335169523761758765171),(622,986399381619105906),(627,6899902034917157068915),(629,921139219441970303187357696050),(630,8154433776309922652310),(636,56826413437437135541125235),(637,8892375600152152965314),(638,123708078530713),(639,76472638732920062094139546),(641,123708548259985),(642,9298140877039728304144),(643,1085491218274787473),(644,123159127375905),(652,9298239943588489093232),(653,1548385),(655,222853085496281288740656267279),(658,128657893703713),(659,8302021240799134081227),(661,1013431426891710658),(664,1837530777085706319),(668,8670956122272788218050),(669,810744151738220686),(672,1139534413803233425),(673,9335169523759611019379),(674,11806974659751723786272),(675,8080516178031825715357),(677,15033630753),(678,626472622134709627167352127603),(679,70729023460508926341406892),(682,6936818044912748806259),(684,9298240003512141242456),(685,9298276037806315667544),(686,1558296054712647754),(687,9335137998015013806255),(688,1558296054712582170),(691,792729753027223687),(712,5132063720829219372387287820574835),(713,98967590600871),(715,7505115550093174195750185911320626),(718,130307833176253),(724,72844680538322124993282214),(725,9335169526510873321587),(726,1139534415481462988),(728,1085466478256726191),(729,113811198804001),(730,626472622171607639805522198643),(733,563013731606028348),(734,794684),(735,2332742054721878788405404268511246),(736,981886983817887818),(745,1067473522573025395),(752,194620672491619),(753,33067857343278268256500813882572209388418291269666),(754,9335169526510470668403),(755,623989486545600564960034553917),(756,143617366974359995321851920390),(757,2147696654),(762,9335137998015014060238),(763,851280397144834163),(764,72846082657523057020125360),(766,9298276019114752237646),(770,842273747041992818),(772,309515236545922659105659748386),(774,1013430876867494082),(775,579422134970316159343226077299),(776,5132029053672416166341365542256755),(777,6936818046562150465651),(778,1103481976277581939),(779,463901001343385614),(782,72544293987523164351414387),(785,6899902032168378056819),(786,1103501769634365555),(787,13282160193960348811304),(788,15053083657681976754216),(790,9334894774494520754291),(792,8080637785666051260531),(793,563016481593114706),(795,71032730817071915745009831),(796,626472622134709627167687671923),(797,1080966175620202557),(805,492770742851743850281249112283767907377248),(815,1612416773058781282),(817,1139545411805782232),(822,842273747042099354),(824,8670987630975357657242),(827,517973337956999210),(828,70730646877534465519370282),(829,1080994218401956012),(830,1135037413930541228),(835,108203325485551235583762470),(838,1288079526508888075),(840,8855279414832968810608),(844,8633913992795529773191),(854,623996742093032377856529334414),(855,123159932780577),(857,1117025214175879373),(858,26390426763278),(864,123709823328401),(866,238047421792273),(867,307042983687456028022492430370),(868,7600932336969656090639),(871,63779392602162),(874,9335043393282626437235),(876,9335115471219240435867),(877,2039994),(878,118211392626703),(882,132503030833198),(884,37783211994024354503131168),(897,511805451490984387251145705099331652354082),(900,7584194592),(901,896279554946818086),(903,626472621396740794924316057715),(907,138553498501153),(910,491552),(911,123709554925713),(913,1085463728604979335),(917,76473708738656327737770163),(919,432),(924,14315123789751604543522),(925,1396179110094749715),(928,15089887040847405711394),(929,114852565094406983399596124),(930,13651153631026661310514),(931,15053047625036465766440),(932,3514655),(940,8892123340291521175594),(950,3383583),(955,3547423),(956,13893156879),(960,3187043),(962,3186983),(964,3350823),(965,3186987),(968,3350827),(970,7583686688),(972,9298240005718076661856),(973,3547439),(974,2271877479334687806636249575604240),(977,3186995),(980,581900129672843494267743715462),(982,60487216347533177735584826015986638892),(984,8633913992795529773222),(986,3547447),(989,1085496716705767594),(990,3416427),(992,129207784038539),(993,9150404784419448447030),(1000,3547457),(1005,3318099),(1008,1035908187906162790),(1015,3514703),(1019,1080944184179867760),(1022,15033663521),(1024,3383643),(1026,3514715),(1031,1058470171138973835),(1034,1116972981198831736),(1040,3449191),(1048,76473708761182573486997692),(1049,76171477306278366437540040),(1050,3481963),(1054,9150666050926625734753),(1056,4026925088),(1060,8634112156672665083962),(1062,139104396075177),(1065,66528037503008),(1071,58639802126322834567553158),(1074,30239925411854),(1078,563016481593065532),(1079,136355885244595),(1082,1085463728806281351),(1083,896344759624742151614636867626),(1084,416),(1085,420),(1086,424),(1087,428),(1098,131956429406352),(1117,1504245711217672239),(1129,9150670554527394300072),(1153,7158178969948368552070),(1160,981864992377716826),(1174,175925820129309),(1176,1135006073687965820),(1182,8634112177563386011744),(1188,58639839069354977142194310),(1192,393248),(1229,136354475212833),(1230,481935743771099215),(1291,74962256181087482048905248),(1310,50583642456090),(1315,9298276025712023183453),(1316,9150621011627119288416),(1317,916146359274931756155043266610),(1322,113813010899089),(1323,29058531360),(1326,3449209),(1335,2147663886),(1337,8121122904),(1338,1597518),(1341,1080990364070625377),(1343,3481959),(1344,517972787932479526),(1345,8121024600),(1346,544999334170386520),(1352,3691397142),(1353,66195846811884692344004763),(1355,13892804747),(1358,118211392708743),(1359,1058448728514674830),(1360,11142297321521979711530),(1363,2147696662),(1367,2028471242300489109506482273075206),(1369,1010267275345448851108805279782),(1370,8080642292017880490119),(1371,15033565217),(1372,63779392733266),(1373,981898531575742554),(1374,132505983885488),(1375,1135039612953886941),(1379,1135028616763613340),(1380,517972787932512298),(1382,1139543212648317130),(1383,8634112154473641828406),(1386,1139513522008596634),(1389,6752269527285920596103),(1391,3449143),(1397,1134987379708313724),(1398,1008886590141939808),(1400,932341891634348167),(1402,1139531116141191322),(1403,139103322202272),(1404,3481903),(1406,10552519497145680920590),(1407,14765744323),(1411,3288653839),(1415,1058448728716075162),(1416,463901001410535438),(1419,3416445),(1420,26391433527334),(1425,1139531114798792861),(1426,175924612169745),(1431,1035945575462789254),(1435,871584748658467005220858331168),(1436,138550948626493),(1440,66528037625944),(1441,13208413754460270542886),(1443,563013732679901276),(1445,96218677321870),(1447,8634062628076712550547),(1448,9298086821201158496334),(1449,139103322202328),(1450,1008926173768187931),(1452,76473192009125538680750227),(1455,132505715417264),(1457,1135030266030686301),(1458,3154378769),(1461,16174678121),(1463,50029926785038),(1465,1080992567254663265),(1466,990912328639144083),(1467,3449203),(1472,16174678125),(1475,118211392684167),(1476,118761685803158),(1478,563013732343971872),(1479,1117025214578606280),(1481,1053941280395296874),(1484,136905372278929),(1485,2039910),(1491,1135037413930401964),(1493,8892118859784725340299),(1494,102816753819802),(1503,131951059410991),(1505,983142),(1506,136905372336297),(1507,2039922),(1512,2213825487468602064910),(1513,113810661818503),(1514,13651153631026661179442),(1521,13208332681418425950255),(1523,129207784136843),(1525,123709823819987),(1527,1139543212648317098),(1530,76169927396920719559032864),(1533,1085491218274975904),(1539,1139535512979595432),(1542,986406529451647123),(1545,118211393175753),(1553,842269349196734606),(1562,1139544861244612796),(1563,1085496717980688557),(1575,175930249314333),(1576,8633918497494601515146),(1577,13356005721448725102666),(1579,16174096433),(1583,113259563843727),(1584,9298212975317508284491),(1586,12765709902292852490266),(1592,10133700634),(1593,76473192009122789901680778),(1595,109412029908202684592807978),(1596,123709823385689),(1597,113648177709826071799431264),(1599,1080977172481187894),(1601,321),(1604,1135033560404377661),(1606,139103321694241),(1607,62569069307998211073687698),(1609,15101296673),(1610,118211392954503),(1611,175930249486368),(1613,130307229155533),(1616,13208413754460270772294),(1617,130305953980587),(1622,11878760480),(1623,14315123789751940145186),(1627,132506990485703),(1628,15101239456),(1629,1139531664017686696),(1630,1288072926284955665),(1631,12683968544),(1636,1053962173465329862),(1637,1135039612953886924),(1639,747805852612901954708832616486),(1640,13892698187),(1644,123709823361169),(1646,1053956123936522411),(1652,2332724719933924086383570313297926),(1656,1892534),(1658,1135039612953886923),(1666,9150638968851158327395),(1670,1639378441600868396),(1671,7158129430352400441490),(1672,1049465170840576134),(1673,1139544862318362829),(1674,13208413748962376736809),(1675,4381495706021261461097490666356870),(1678,14905446625006609326090),(1693,109412029912708484048838735),(1694,981898528690495634),(1697,21476286496),(1700,13087506465),(1701,14905419600110645796898),(1708,277331515939561726010775109666),(1711,93469629595694),(1713,113812943986874),(1714,14315231909132372639788),(1721,1139534415279661201),(1723,1085496717980852429),(1725,175930249535520),(1726,102816485294234),(1731,247610677356250354299502420008),(1732,107212048482320),(1733,1288055334098911249),(1734,1612416766616059942),(1739,1139531114798727325),(1743,9298194903193631940710),(1744,50033081049117),(1745,130306826453197),(1754,203417369329699),(1755,1058449279075868826),(1758,8486322025257252274310),(1762,896312544523829383),(1766,120960977551507),(1770,2454461274771351914339831692976134),(1773,139104396075184),(1776,71032730812578761746538634),(1780,109413622153383),(1781,932341891634348177),(1783,119857237680263),(1786,103366643761299),(1792,990912328974688403),(1798,1049465171377447046),(1800,873796744135131270),(1803,9335151511563211866284),(1808,1135039063399309484),(1816,29922832695026112912244742),(1820,1693422187489157224),(1824,9298244509316563935374),(1825,1035947225669755014),(1826,13651113095330943262770),(1828,129207784546474),(1829,113259361722383),(1830,43433863675926),(1837,21476384800),(1844,7158183480145401471146),(1851,986399381686542483),(1852,102816753819818),(1853,101716571013289),(1855,139104395583661),(1858,76171476923427309207920729),(1865,8634062630277010899082),(1867,1053955572166901857),(1868,981897978128900186),(1872,788223404620783751),(1876,96768768532615),(1880,8264983604474263158880),(1884,1139547610761617589),(1885,132506721837225),(1892,623996742093032377855321178280),(1898,9298167885994451165280),(1901,128104850071694),(1903,8634058125027780444298),(1910,927841582420713487),(1923,13208386729564038815782),(1924,129207314800782),(1927,927827294809759772),(1930,623996742093032377854448730280),(1931,1080962878159519856),(1934,594245071879327059109264850984),(1935,579425459663930110096941596806),(1939,113812742463633),(1944,1116991675178483832),(1945,1135024761962668147),(1948,1035945026109628550),(1952,981870491076845706),(1956,8855446074956612452486),(1958,1139540463198101692),(1963,1062978719843836079),(1964,124806650757288),(1975,1693419988130340967),(1978,1085463728873414798),(1991,120410617364555),(1994,66195846802871445708161179),(1995,1396179110363324438),(1996,1139513522210095258),(1997,409871001766641678),(1998,12765628837499559862301),(1999,927840490828922958),(2004,8265123242997524987979),(2008,1008905284121591904),(2013,1035926881885814886),(2014,9150620988537844391975),(2015,139103322177693),(2022,7932973744041330139274),(2028,108203104088588605979025455),(2030,113648177709826069249294394),(2044,981883686357368922),(2052,9298240005716868702286),(2057,1139543211708489904),(2062,1499256),(2065,1035941171577012321),(2066,1053955570086527073),(2067,940872213253382008009491488797),(2073,1117001568769474638),(2079,7158178974346951868550),(2084,9298212923639857995875),(2086,13208765039629923311714),(2087,74962293200719308108980422),(2090,16107626608),(2091,1523895),(2094,1085468127255675049),(2099,113261979508833),(2100,1139531116342124698),(2105,16644497528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c4bd848113fd 0x3efc479400f801e 0x16ac12d83c9054e 0x6e4d884c717de) (w 0x20fc42a87ad09d5 0x2ddc1d083a30e82 0x90421e401d90f6 0x254400e82470053)) (q (w 0x21e43de85df0e3a 0x3c340801b144e 0x41450f892b1422 0x69200dca351312) (w 0x1f1c4c482e9125a 0x28d400d8a2d07b2 0x1284234401b801e 0x1ca416183db196e))) (q (q (w 0x9f43348ddb1062 0xe7c0af8840803b 0x16d45f78acd003a 0x760078105098e) (w 0x12140e380890371 0x1e7421a81150226 0x1c7a02cc2030e72 0x2a0c035c8ab0a2a)) (q (w 0x22aa03bc62105ca 0x1dc02c8b65026a 0x13f4467895105aa 0x1a0459c83a10746) (w 0x26cc4978a151316 0x21fc3a483d90f8e 0xc347cb40778e3a 0x1de03b8a208103)))) (q (q (q (w 0x3c00d8105003a 0x17942cc81e4803b 0x20e27e808f15fa 0x2d4c11c8d63033d) (w 0x226045830f0ba2 0x1504447808312ea 0x2564b9887f0e92 0x188433b8d870c85)) (q (w 0x86434a8f070caa 0xabc4c1897d0f62 0x208446c83af013f 0x254414782d510f6) (w 0x153c197809e8147 0xee41988a90813f 0x27c4a98d15061a 0x208473f80a302f6))) (q (q (w 0x260447f897d10f6 0x254414782d51092 0x17942d64095812a 0x10f41588676813f) (w 0x1a5c34a86190caa 0x254404a810705aa 0x6c38e89811306 0x21e43de801d001e)) (q (w 0x22446f4095820a 0x23742a088850106 0x150444240838692 0x16431080288113) (w 0x23ac46888e7115a 0xfd4469402991da 0xb544d080a38bf2 0x8342d780a28167))))) (q (q (q (q (w 0x111c05340a38ce6 0x10544d289110bbe 0x28c008801514ea 0x83434a86730166) (w 0x16bc08f854f0d32 0x1f1c34080810052 0x21fc402874907b2 0x254416a887b15be)) (q (w 0x1d240418e7f055e 0x9942f1402990fe 0x234447380838bbe 0x20a051c8ed11d6) (w 0x228c4508887113a 0xb6405185af19b2 0x2544014810705b6 0x3c1d283a10746))) (q (q (w 0x1ef400e86810036 0x1c7404a810510f2 0x6c007810500ee 0x17042988150803b) (w 0x15e445a81150226 0x15046b9812915fa 0x223c3a08c350e4e 0x1adc35e86bb0a2a)) (q (w 0x2d0417482e305ce 0xe7c10789511fba 0x21fc3a483d910b2 0x23fc4be8973001e) (w 0x260400d801d130a 0x2282014c71d020a 0x268447582e9025e 0x415c46b40779436)))) (q (q (q (w 0x18845df80588107 0x35cc4918a091192 0x1adc28a8f6f0df2 0x20c2d787270886) (w 0x21643e3808100ee 0x2b7c43f874907b2 0xe841d2839f10f6 0x22202cc9510746)) (q (w 0x1de31d88dd05d2 0x16bc0f18c790885 0x1c741d2805900ee 0x3c082801d0036) (w 0xba403540298052 0x1c745178b390ab2 0xa4082801b001e 0x35ec4c4400f803a))) (q (q (w 0x1be200dc3d90f8e 0x1ae442c895118ae 0x3c00d800f07b2 0x26040eb8984803b) (w 0x7400d84810d72 0x41a007c00f020a 0x1624219401b85a2 0x3e0078126803b)) (q (w 0x27d446285411141 0x16664a81068053 0x1ab2035c0a5020d 0x352c4a840779c82) (w 0xf643e38c970872 0x20e6a583d48103 0x2a4453780dd0a3d 0x2564268f588113)))))) (q (q (q (q (q (w 0x2aa007c175001d 0x3c9c08340a39a92 0x29e17383d6814b 0x3a055c0990461) (w 0x224553400f8db6 0x128c6e28dbc8113 0x1a9c27284ca8167 0x1ae45e140b58d56)) (q (w 0x286c2bf8b4705be 0x2d0a062c9e51442 0x46c1138a6f0046 0x3e2011c87b1042) (w 0x9cc20340a98152 0x5fa071c11b0232 0xd7404b83130612 0x39e43d8adf14de))) (q (q (w 0x16c14481c71a39 0x46c0d686171622 0x4406a40f18232 0x13206ac3e90016) (w 0x2d44722404d8d72 0x3f625889bf138e 0x3a1459b41018b2e 0x3e3c05d410597ea)) (q (w 0x21ec5bb86ab0986 0x43611681068213 0x41a089c27b020d 0x2b408341158466) (w 0x4761178106815b 0x41a090c2cb020d 0xabc141412385e6 0x4a613c8106824f)))) (q (q (q (w 0x41a095c2c7020d 0xb0c083412d858a 0x2860508106825f 0x41a098c2f1020d) (w 0xb04083413385da 0x4fe5a58106826b 0x41a0a0cdeb020d 0xabc639414589ce)) (q (w 0x53e73f8106828f 0x41a0a8ce69020d 0x343c08341559d42 0x57673d810682b3) (w 0x41a0afcde1020d 0x29540834165953e 0x5ee7ba810682f3 0x41a0cacea9020d))) (q (q (w 0x3e5408341999db6 0x6966118106833f 0x41a0d5d05d020d 0x119408341ad9292) (w 0x6d63d481068367 0x41a0e0cbab020d 0xabc62841d590be 0x5f60be810683af)) (q (w 0x41a0edc2af19b9 0x36dc08341df8a76 0x78e587810683c3 0x2d620f2c671020d) (w 0x3d5c08341fb855e 0x83e2af81068403 0x41a109c80f020d 0x15140834217886e))))) (q (q (q (q (w 0x87e43a8106843b 0x41a113ca93020d 0x2ad408342298b52 0x8be6478106845b) (w 0x41a118c5b1020d 0xabc03342338ace 0x60e0c1810680cf 0x41a120c2a3020d)) (q (w 0x2e4083424995e2 0x14602881068173 0x41a103c207020d 0xf04083404b8096) (w 0x4f609e810684a7 0x41a07cc0f9020d 0x240c0834235846a 0x3fe07f810684c3))) (q (q (w 0x41a132c3e1020d 0x179c08342698c6e 0x9c675d810684db 0x41a139c5b3020d) (w 0xc408342798e46 0x2a605481068063 0x6a059c0b3020d 0x8646af410785aa)) (q (w 0x1acc29c85b884f7 0x9f62ec85d71972 0x1a9a0c2c6e10309 0x324a141c5f30bda) (w 0x2a2142c1bf08de 0xf242ec40a980e2 0xa1413942938b56 0xf940bc807484e7)))) (q (q (q (w 0x9cc0058011002a 0x9ce5b989f682f3 0x92a0f6c1ed1435 0x13ec689424b83e6) (w 0x96c3ac428587e6 0xb545e28217052b 0x363467a421792a2 0xa5e250849f0802)) (q (w 0x2ea14dc07117f5 0x1d1a14ec49f087e 0x136433142a388f6 0xab61cf8bd0854f) (w 0x2282157ccf5093d 0x8d413c42c18336 0x1bc576427980de 0x8f611e8d4a8587))) (q (q (w 0x188a162c379001d 0x8720b0c00f02c2 0x1ff400783d90f8e 0x44c26382411b2e) (w 0xb1e1d4821d801e 0x137405b80ad03fd 0x44c0c1845f0166 0x87412e40b3801e)) (q (w 0x97405941ff858e 0x3c22f80b7098e 0x2de03588948167 0x153210ec6151c2d) (w 0xf0c59185a50892 0x2b2445142c7801e 0x1264052843f14f6 0x13041fe84ff097e))))))) (q (q (q (q (q (q (w 0x18742b484da814b 0x105c056822d0946 0x385c2a680c70da6 0x4a4022838f02da) (w 0xebc363422d801e 0xb2e1d980bb08ea 0x7b468a867707a6 0x286c51688ef1446)) (q (w 0xf643e389691246 0x3752167c87d14fe 0x31ec011860108f2 0x27c44fb8a49127a) (w 0x2944af89fd13ea 0xff410a841f059e 0x1304163822d15ea 0x20d453f83d910b2))) (q (q (w 0x1234022870d10fa 0x29600781ff04b6 0x2bd4437861d0e59 0xf0c59185a520d2) (w 0xe5a168c00f02d6 0x177c0848305031a 0x10a169d023001e 0x168450b8fcd0556)) (q (w 0x130c26d83ff0af2 0x2ec3528655087e 0x21ec5bb85df0cee 0x1b4c087902304b6) (w 0x385c2a680c70d6e 0xb4c1c7816d0c72 0x1c3412d82c7059e 0x9d41e9410f801e)))) (q (q (q (w 0x9d642c87c718f6 0xf6413a810f0081 0x328c395410f84e6 0x96459185a520d2) (w 0x966007816b0786 0x1140ff80a5021d 0x962052c00f0252 0x7fc05287fd05a2)) (q (w 0xf643e3807a814b 0x365c087c00f0ffa 0x31a052c00f014a 0x10042518c0d015a) (w 0x177c05d8ca1087e 0x4a412d887d14fe 0x4ec51a4275801e 0x102471c42c7943e))) (q (q (w 0xf6442c8a271452 0x12ec304874285a3 0x27d451080a707a6 0xb1c13a891b1402) (w 0x96c1ec886b0f8e 0xed432d8f1c84eb 0x147433b8c971a2a 0x28bc0f683d30a2e)) (q (w 0x156c50d89f9145a 0x1304168827512d2 0x21f453f83d90f8e 0x24260427584b6) (w 0x12c443b427584ea 0x408c43e88350bbe 0x2ec248827685a7 0x270c51781ed0416))))) (q (q (q (q (w 0xb4c4b489231412 0x1cbc3bb83d9101a 0xb4e1638a2c84ef 0x1a1c04483530211) (w 0x25bc4e48a210bbe 0xb1443e8a7f0aa2 0x280405386088113 0x22409d87430316)) (q (w 0xf6443587c70976 0x7b428c8ab88113 0x3a4c2618db50112 0x2ddc13b829902d6) (w 0x3c16882d310f6 0x27d43cc86768113 0x62c0ba80888317 0x96c094827505a2))) (q (q (w 0x2403d4089801e 0x2241ec87c70982 0x22600780a503fe 0xe740a284cd1d25) (w 0x2b22052c00f1afa 0xbf4044427599a2 0xb6e2ef8a208113 0x3a0c5c18b13ed)) (q (w 0xc7400742e18636 0xbb618f800e85cf 0x3a177c3bd001d 0x44c00742f18776) (w 0x5be0b7800e8227 0x3a0b6c16d001d 0xe44007416b82d6 0xbd61c6800e85e7)))) (q (q (q (w 0x3a0b3c167001d 0xe54007416382c6 0xbee1cc800e85ef 0x3a17fc39b001d) (w 0xf0c007430b872e 0xc561ce800e8623 0xc5a137c2c504dd 0xb141354317858a)) (q (w 0xc66192800e84d7 0x3a022c045001d 0xc9c00741298252 0xc76191800e8637) (w 0x3a18fc38b001d 0xe3c0074321877e 0xc965d6800e8647 0x3a193cb75001d))) (q (q (w 0x514007432d9bea 0x51e0a3800e828b 0x3a199c2c506d9 0x13e4007415182a2) (w 0x57e0af800e866b 0x3a0b2c165001d 0x3ae40074047808e 0xcf66cb800e8677)) (q (w 0x3a1a0ce79001d 0x114c0074349889e 0xd7673b800e86ab 0x3a1afc2c5199d) (w 0x67c007436b9f32 0xdb616283b8833f 0x3a0d2c1a5001d 0x6b4007436f9d62)))))) (q (q (q (q (q (w 0x6d60da800e835b 0x3a0eac1d5001d 0x75c007407b80f6 0xdc6302800e83af) (w 0x3a1bcc48b001d 0x1554007437b8c26 0x7860f0800e86ff 0x3a0f1c1e3001d)) (q (w 0x2d3c00741e583ca 0xe0e2a3800e8703 0x3a0fdc1fb001d 0x1a440074385890e) (w 0x806100800e870f 0x3a107c20f001d 0x187400743898cda 0xe36700800e8717))) (q (q (w 0x3a1c7cc07001d 0x8a40074227844e 0xe46311800e8453 0x3a1cacc37001d) (w 0xa7c00743978c5a 0x5c60b8800e853f 0x3a0c0c181001d 0xb142f441838306)) (q (w 0x906120800e8733 0x3a01dc03b001d 0x14400740b98172 0x81e103800e80a3) (w 0x3a1cdcd7d001d 0x94c007404b8096 0x4f609e800e84a7 0x3a130c261001d)))) (q (q (q (w 0x3fc00740e981d2 0x61e0c3800e81ff 0x3a134c269001d 0x3034007439da07e) (w 0x1f603e800e8743 0x3a136c26d001d 0xb14146427f84fe 0xe8e56a800e851b)) (q (w 0x3a0d3c2c5034d 0xb14078400f82a6 0x4fe09f81de81e3 0x36406d8acf0d55) (w 0x11c09f41538232 0x2241d440478736 0x8ce09882328113 0xc2a162c0590075))) (q (q (w 0xe740b683a5831a 0xe9e09482c504c2 0x4a41d6c6ef0c1d 0xd9a1d9c83d000e) (w 0xc8c63883b98c72 0x1141d9814905e6 0xb1a1ddc83d022a 0xa6481289dd204e)) (q (w 0xeec1d9816b0dde 0x96c82a83d910d6 0x1bbc4e643b384ba 0x7fc1d383b30777) (w 0x5b418a41ff8112 0x4f4162839d0586 0x2dc6af43a780ca 0xe9c1dd883d022a))))) (q (q (q (q (w 0x224371808903fe 0x9d4513408982ea 0x130205bc04b143e 0x15ca0ffc0ad170e) (w 0x12f423581232026 0x4a408982ef0bca 0x25bc3e186a484eb 0x8dc44143b3959e)) (q (w 0x162c0368b25048e 0x32c1478f0f166e 0x50c2f681eb07ae 0x1adc1a68db50d4a) (w 0x19e439383470986 0x19542768513005a 0x1a540ca8b5f0036 0xf6440687c704b6))) (q (q (w 0x104c20f887b16ee 0x7fc2c884c10e3a 0x5b406381130646 0x52c044816b0252) (w 0x52439787770502 0x1b60a5821e805b 0x22407f802d097a 0x5b4063872f0eee)) (q (w 0x1b2016c1490252 0x3c52036c72f0eee 0x3fc016806d0502 0x4a40b680c70112) (w 0xb2a016c1130292 0x239433b8c4f1a2a 0x244c4fb893d0e3a 0xb44af89fd13ea)))) (q (q (q (w 0xf6443e87c714fe 0x22434083a502d6 0xb61d4811304b6 0x6c4289849701f1) (w 0xc9c74982310982 0x384407a82e706ba 0xbcc094808904c2 0x1b6089802d063e)) (q (w 0x24f408440cb83fe 0x1ac06440f993ee 0xa0402181eb166e 0x142c28880850af2) (w 0x96465d85e50b22 0xcfc106831f066a 0x1c3078e930656 0xf6440682f30252))) (q (q (w 0x341450f40438226 0x1ae48248a20810b 0x2ddc3558043010a 0x3a4c261887b0d9e) (w 0x3fc03680f90196 0x4a4089825b0112 0xea401682f3060a 0xe7c6568226805b)) (q (w 0x332021c2f7062a 0x9341e681970322 0x8c400983270242 0xe441cd8c5f01ea) (w 0x412036c07d03c2 0xf6428a880d005e 0x32f444d40c997ea 0x1cbc06487771372)))))))) (q (q (q (q (q (q (q (w 0x48c05c833f0982 0x7f4195837b00e2 0x5b417a819f0ad6 0x10c036814902d6) (w 0x131c10781b30ca6 0x2cc016808901fe 0x3261c78bee80db 0x9c2036c06d0751)) (q (w 0xc54118801302fa 0x32e07f83910736 0x67a066c2c9033d 0xb404480cb0502) (w 0x15cc2ce86928197 0x5f408e820500d2 0x4840ac8151024a 0xbb418d823107f6))) (q (q (w 0xb403680cb0086 0xbf40ba808901fe 0x8a42638268805b 0x10e08981e306e2) (w 0x82405c811506cd 0xbdc06483cd0682 0x5b40cf86e50692 0x6ac1c1804302de)) (q (w 0x2b244fb40438226 0x3734037843f13ea 0x48c00d90130096 0x10c1b58013021a) (w 0x96c0d6839d04ba 0x1b8c1d380c7008a 0x2732036c065058a 0x6c02580b980de)))) (q (q (q (w 0x3c52063c6e3058a 0x1bbc03680c7021a 0x1b8c02183a7008a 0x2102036c02d0112) (w 0x1b416a8071156e 0xb416281ad073e 0xd74307406d8112 0x1794094827508d6)) (q (w 0x31c1c48120818f 0x10c371814f0dde 0x12240868366818f 0xc741c080c99e2a) (w 0x11409486ef0c1e 0x32e06386e30086 0xc1449e874513fd 0x81c18a8121046a))) (q (q (w 0x21ec5bb80c70196 0xc2a065c0430dc6 0x1b940918349197e 0x32e12e80cb05aa) (w 0x31c26186330e2d 0x70403885df1d26 0x152c3fe8ab701f6 0x974065899b0a4a)) (q (w 0x22402186e300da 0x52c00d4043805a 0x5240ac8261022a 0x1cbc3bb816b0ffa) (w 0xb6016804302da 0xb54021816b0341 0xb0c40a402d805a 0x1b61cf82f68087))))) (q (q (q (q (w 0x13c43288531191 0x130428982cd0a2a 0x125c26680ed156e 0xe44043819d060a) (w 0x1f40f186530736 0x131c0898e4900a2 0x1c672d830a80a3 0xc7c044c2e70a99)) (q (w 0x14402280c7874a 0x2f4c12440cb84c2 0x67478f40ed815a 0x3b40658009156e) (w 0x32e0168051028a 0x32a07cc4170081 0xfe407441058502 0x4140df87fd0622))) (q (q (w 0x514065812f1dbe 0x43a028c02d00a2 0x14602882fb0622 0xc2c022808904c1) (w 0x514263815f031a 0x872044c02d00a2 0xc2c0228089000e 0x514263815f031a)) (q (w 0x1aba044c02d00a2 0x149428480fb18ee 0x21f441a825b0112 0x514263805102be) (w 0x1ff438e4051805a 0x14417d839f0622 0x1a1c1ab896480a3 0x14143a188aa8113)))) (q (q (q (w 0xfec17382608197 0x5042508131082e 0x22410c80cb033a 0xc2c1828597097e) (w 0xb4c26083d3073e 0x1cbc3da87d105a2 0x21f453f83d910d6 0x114016887b16ee)) (q (w 0x144120825b0316 0xc2401040e9898e 0x165c2ad81ed145e 0x248c50d89690a32) (w 0x21f441a83d910b2 0xb441e9887b16ee 0x25ba010c72f0fa2 0x3a207dc9650276))) (q (q (w 0x2ddc08040e982ea 0x29c1b6410190f6 0xcc40fa86570cb2 0x9dc1e980210202) (w 0x17c4169872f0fa2 0x74c080c2d1050e 0x90412d818b01d2 0x3a601684c700a2)) (q (w 0xc140ce827b0111 0xe7c25f82ff0196 0x1ed43e883d30042 0x29fc1ec886b0e5e) (w 0x904168820710fa 0x31ea065c1d3098e 0xf6442c80cb1daa 0xc1407e40cb840e)))))) (q (q (q (q (q (w 0xf4c010839f05fe 0x21ec5bb872f0fa2 0x131c12082d1040e 0xb4432580cb03a6) (w 0x21f441a80e90196 0xb426380510482 0xce16f803280a3 0xce4718405180a2)) (q (w 0x8c3468157014e 0x27d44fe895f0e3a 0x29e39787770fa2 0x37a47b781411141) (w 0x153470b820d0d6e 0x9847a080f30a26 0xb5428a80ed03aa 0x1140c1895110a6))) (q (q (w 0xf6425f88590646 0x3b2065c0410226 0xb3c4a8838705aa 0x1c34089825b0196) (w 0x1284007870a8197 0x32c0258a1f144e 0x44c02882f3005a 0x177c82684a0801f)) (q (w 0x1ddc0dc80c5010e 0x10443e8a7f0e5e 0x3c16882d30042 0x14412d8149005a) (w 0x164130400f8226 0x5d400780328043 0x8240968bd2801f 0xcb41bf8151045e)))) (q (q (q (w 0x3c0c1851b05ee 0x31dc4ac400f8066 0x270a062c96512ba 0x32e50d89e918ee) (w 0x44c13982870e12 0xb443e883504b6 0x2f9c0af40e9801e 0xcb410e82f681fb)) (q (w 0x3f407483970a36 0xb4028800f098e 0x41614583d481d3 0x15c0a983330512) (w 0x40455381b90236 0x2ddc07e80e918fe 0x1cbc43d87d10eee 0x1440a4802d098e))) (q (q (w 0x3e0e98033001e 0x10044a88b071685 0x29fc0dc80870942 0x524397887d0eee) (w 0x27e402889f513fa 0x14541a24033801e 0x3ec42508b410072 0x6740d2803f0466)) (q (w 0x152c3fe8ab706de 0x14401981bf13fa 0xce00789f513f2 0x31ec17180a70519) (w 0x216441a83d70d1a 0x8c0ab87d10eee 0x3ea439783d910fa 0x27f44fc895f13ee))))) (q (q (q (q (w 0x8e4dc89df13ea 0x180c043821902c9 0x21f43bb8a7f0372 0x8c07e85dd0e5e) (w 0x27e452489f50292 0x144007803302ea 0x5140af400f805a 0xbf4007402381fa)) (q (w 0x38c4138242801f 0x55c14640338756 0xfe80486788073 0x6ec0a4808700f9) (w 0xe1404a4051836e 0x2560898bef0cd2 0x1c4c37c858d0039 0xed41d88b1714ba))) (q (q (w 0x5c45c687c90f96 0x243c4f289ef0d72 0x144c24b807c803b 0x15742b084c30292) (w 0x133416640a7887e 0x78c1cd8391092e 0x2baa074c11300fa 0x5240b181b90dba)) (q (w 0xaac0538b6301d2 0x1440888117119e 0x1f1c020876d1002 0x3a608987bb02e2) (w 0x20040288111014d 0x21cc43580410eee 0x15fc37487130a2a 0x3a44b740518d72)))) (q (q (q (w 0x194c32a801d00a2 0x2540c184c70c9e 0x76089813d01fe 0xea2028c17d0d2d) (w 0xbf4016800f003a 0x16142c18432803b 0x2c5c52e87130df2 0x1f243e583b50762)) (q (w 0x1ae432a8171171a 0x244c4fa84c70c9e 0x277c07f809513fe 0xbf41d48113027a) (w 0x76016800f003a 0x3c00e8193156d 0x131c011401d8226 0xb400e83a90047))) (q (q (w 0xb5414a807a803b 0x279c39789510fa2 0x304c1e3409593ca 0x119a053c43f0caa) (w 0xa843c487410612 0x2804450844505ca 0x195433b84570c8e 0x147400685170d2a)) (q (w 0x1ed441a82d5051e 0x21f44a885bd0092 0xd2c0dc40e98e5e 0xd5c3c3811b160e) (w 0x1ed43bb846706b2 0x25405480e88203 0x2de12d80b704b6 0x2de05b8c8300f5))))))) (q (q (q (q (q (q (w 0x20d432280a70c91 0x96c03d40a790fa 0x2b3c39787d1014e 0xb426080b712ce) (w 0x29e1d4800f003a 0x1c043828285026d 0xea205bc48d0686 0x1a5412d86550cee)) (q (w 0x25443e882d500f6 0x29c4fa89f70e5e 0x3c00e802d016e 0x22641b18950814f) (w 0x27b448789e113de 0x2dbc497836c816f 0x21c2f986b90672 0x18640cc823f0df2))) (q (q (w 0xa3c074c6971e2a 0x43e4a883d305aa 0xf6442c872f0fa2 0x2de07f80a9016e) (w 0x214513825b0539 0x3c05b804b027a 0xea4016801d014e 0x128432f82ae816f)) (q (w 0x4b60c280b6823b 0x4b44b2821712cd 0x2f1c007801d016e 0xc1418540b7816e) (w 0x3b4074826c825b 0x1c744a883b505aa 0x27fc4ef80ff13fa 0x257c0c283d910b2)))) (q (q (q (w 0x7401680a7016e 0x3c0548ab7001e 0x289c0068048814f 0x96c34a8655050e) (w 0x3639787d100f6 0x96c46b831102a1 0x259c4ac80c51f3a 0x20140078095001a)) (q (w 0xb443e883510fe 0xea4140801d014e 0x82c68a847a801b 0x279c4f783d30bbe) (w 0x27b448789e113ca 0x1cbc3e8895d136e 0x21f453f83d9101a 0x1f4407f810e812b))) (q (q (w 0x2a61ec88590e5e 0x2ac34684c90519 0x271c5138085133a 0x1cbc3bb80a9148e) (w 0x2a604a887d106a 0x16ec145879104d5 0x1f0c062868d0416 0x259c4b6895912de)) (q (w 0x1ddc04a80a912c2 0x20d41ec880d0e5e 0xb4006800f10fa 0x361d4801d014e) (w 0xa3c1998b810571 0x2544055868d05aa 0x3ea439781570eee 0x277c4dc89f70e3a))))) (q (q (q (q (w 0x3c016800d12be 0xe2006c01d014e 0x28845148c610bbe 0x1ddc346887d106a) (w 0xbf4006400f8e5e 0x1bc09e400d82ea 0x1402f401d858a 0xe6089801d02be)) (q (w 0x131c01c83bb0019 0x3412e800d005a 0x4a402584708073 0xeec162801d00de) (w 0x76006802d0072 0x267202fd06720a9 0xca41508257098a 0x1a3425581570392))) (q (q (w 0x26d42238303094a 0x1ddc4e78e971d32 0x1bbc43e88350e5e 0x25603782790032) (w 0x29e0b381630411 0x81c03f8f31022a 0x96c47981ab1abe 0x271c5138c771f3a)) (q (w 0x20140258a1f13da 0x1fe43e883510fe 0x1fc13c8ab70129 0xe4006802d00be) (w 0x10147cd405f803a 0x55c346828d0132 0x24f47d489b902ea 0x17c4fa89df13ee)))) (q (q (q (w 0x1cbc43e8777106a 0x9740168039003a 0x3600686e3001a 0xa3200ec5df0239) (w 0xb622385df0352 0x144c043811114dd 0x149c295840b0942 0x3426a83a1071a)) (q (w 0xdfa01cc2610982 0x7fc01c839b031a 0x98426a8e928073 0x4c4039405f8226) (w 0x2c41c985951c42 0x79426a838d0026 0xe6c03e8e490402 0x51402f80a50722))) (q (q (w 0xe4263800d0982 0x166438785728027 0x4245ea82da80bf 0xf4c1cf830b060a) (w 0x1f1c12d82d105a6 0x34267805f07b2 0x3a4c43d8b770986 0x5141c881130c1e)) (q (w 0x1fe00980070072 0x10ec09781350079 0x14ac33e8abf0d2a 0x142c287807f0ba2) (w 0x133c02f80450a22 0x514089860f1d26 0xe400980070722 0x1a40234013801a)))))) (q (q (q (q (q (w 0x4e00983a88073 0x1c842e884550981 0x9041188050807b 0x194c100839b007a) (w 0x44c01181e303c2 0x14342e84023898e 0xf676f84a10472 0x31a023c31f0a99)) (q (w 0x3402280130046 0x3324205823880a3 0x8202fc5ab0c1a 0x8c260805f00a2) (w 0x1ca010c00d0026 0x12f411885131e72 0xe9417380f51c22 0x31c2d584c105d6))) (q (q (w 0x114006802304c2 0x17dc10e40518252 0xdc1324069874a 0x104c25785130222) (w 0xe9436a82390b4e 0x1a42d584c105d6 0x843978051000e 0x11400680130046)) (q (w 0x27bc09d89e68043 0xba4160403793ca 0x21f453f86871912 0x864083895080a3) (w 0xb4c1e9800d00a2 0x96c16883d90f8e 0x145430d805280a3 0x25440f885590202)))) (q (q (q (w 0xb4416980fb0112 0xb9c70884bd047e 0xdc02083a5060a 0x11412d826101ee) (w 0x1cbc3da80210252 0x21ec5bb887d14fe 0x14e009800d0046 0x14c05680f90941)) (q (w 0x38342118ba680d3 0x2b409786970d2a 0x8c0348077209e 0x84022800d0026) (w 0x1fe63b8d9e80d3 0x1a5c78a824f0035 0x20cc0f38c9a8113 0x186431a804b0d2a))) (q (q (w 0x3434b8f150112 0x8402280530502 0x12e009800d0046 0x32a01bc03713d1) (w 0xdc168828700fe 0x21f441a825b007e 0xcac03840538046 0x254416a8f15041a)) (q (w 0x1f1c025800700a6 0x114010806907b2 0x4e00680130046 0xea4009818d05f5) (w 0x25bc1db83d48027 0xe2a010c11f11ae 0x1664394822d0ba6 0x25a2011c3230226))))) (q (q (q (q (w 0x144a025c96701f6 0x1042978417017a 0x12c5538111061a 0x5b413080ad0046) (w 0x96c0098149001a 0x44c01e40238226 0x34260814b0252 0x21fc3a480130292)) (q (w 0x14403140238046 0x21c02084a1082e 0x4a40a4800d0372 0x44c025887f0e92) (w 0x8e009802304b6 0x17440978abd1065 0x413c06080770816 0x164130816d00be))) (q (q (w 0x44c00680230982 0x29cc04240238026 0x326c26185150d4a 0x1ca435b838b1b46) (w 0x21ec5bb85991c2e 0x228c09d88a0807b 0x1084028c4d3114a 0x6e45538cbd061a)) (q (w 0x12c01f887f0e92 0xa04044403d807a 0x21fc3a481b9010e 0xf4260809f00a7) (w 0x11412d8149001a 0x44c01180130646 0x1660798624807b 0xba02fc0c512cd)))) (q (q (q (w 0x15041a68059041a 0x14bc70b86390a9a 0x37bc20d84ec805f 0x14bc0cd86c10a06) (w 0xbc01f8cbd00a2 0x21fc3a480410372 0x2a9c02f830d0222 0xbe43e88350292)) (q (w 0x3cc1668d110601 0x14c6f781730b56 0x17c186802f09fa 0x20d401e8aa70082) (w 0x4a4191802310fa 0x3412d8113008a 0x1f1c03d80130292 0x4e0ba83a907b2))) (q (q (w 0x1d2011c1cb0831 0x6fc0d1402f82c6 0xa6c011403d8012 0x5ac0514023837e) (w 0x4e17e801280a3 0xbea029c39f0259 0x774498405984b6 0x3eec5c98f171f3e)) (q (w 0x5741b3405f9ff2 0xbbc7a08379021a 0x18e08982f70622 0x3941a08ac71a2d) (w 0x3d040b983790ba2 0x1a627e830f0a0e 0x64c09c81e904f9 0x9040d586ef00d2))))))))) (q (q (q (q (q (q (q (q (w 0x6d417b82a900c6 0x8047248213073a 0x2cc12e84c70dc6 0x44c009800d0062) (w 0xe7426387c080c7 0xc403e81e306e2 0x1a60898013001a 0x1b2416a82910d69)) (q (w 0x5ac0b6816f033e 0x44c009800d0062 0xc6034814900c6 0xc407e84c704b9) (w 0xc603480630026 0xb14031c18d0359 0x3412880698026 0xf403c40718026))) (q (q (w 0x34038806902f2 0x4a01ec0130062 0xd2418a40698dde 0x1d6371801280e3) (w 0x340f780630025 0x1c307825c80c7 0x1a4009812900c6 0x183a003c031007a)) (q (w 0xc5418e86310072 0xf4034800706e2 0xc62003c0130062 0x106201cc2e1008e) (w 0x1c74023c1810a82 0xe418583a3073e 0x1140188013001a 0xc2c0ba818c8073)))) (q (q (q (w 0xe74119889680c7 0xfc25a80630692 0x4a401c806904ba 0xc401e825b008a) (w 0x3201cc01320aa 0x482023c311008e 0x434023884105aa 0xbec18a839f0692)) (q (w 0x4c01c800d053e 0xd5412289dc808f 0xbec1cf8371021a 0x4c4099834880c7) (w 0x1ac050839c80f7 0x225c03d806302d2 0x272c18a89b5096a 0xe410380470dde))) (q (q (w 0x4c82a803d000e 0xe614f8070800f 0x1e00986e3000d 0x1cc2d382a70e4d) (w 0x8c418f83490d2a 0x8c2d583a505c2 0x4c006800704ba 0xc941b34047808a)) (q (w 0x4bc09a812303be 0x183c077831d0192 0x4c12e80691d26 0x3c52031c129008a) (w 0x1ae022810d026a 0x1a5432a828713a9 0xe9417082310dde 0x8c12d804700c6))))) (q (q (q (q (w 0x4c006800704ba 0x3b2201ec031007a 0xbec1cf884105aa 0xc401e81ab0072) (w 0x4c00680070046 0x972003c0130dc6 0x3d3433d86ef0ba6 0xc8c02280310026)) (q (w 0xee201cc00d000e 0x1bbc0758f1f0256 0xc400982c504c2 0xc8c1798129008a) (w 0x2a9a01ec039000e 0x5240888f41191a 0x26d44858ce8808f 0x8e42b08a3d083e))) (q (q (w 0x18e43f88050af2 0x289c50c85151509 0x195433d82871936 0x6e400f8aa680e3) (w 0xf3a00fc87f0e92 0x1ca4031801f03aa 0xee408a813500e2 0x1bbc4e589cf008e)) (q (w 0x4a412d8149007a 0x1adc009905505e6 0xc8c02280311c2e 0x97401c800d000e) (w 0x350c00d40398026 0xf60dc80870037 0x5b4130811500a2 0x1d240038149001a)))) (q (q (q (w 0x4c39787d110fe 0x18e1638a26808f 0x6740b184190371 0xb1478f8261010e) (w 0x1c0a480310026 0xedc12240718252 0x45400d40738532 0x3c039816304c2)) (q (w 0x5d40dc801f010e 0x18c0348071007e 0x1d243e88047006e 0x96c0a4887f0e5e) (w 0xc40099055000e 0x3e009825d0072 0xd3c369871b0bf1 0x164c130869501ca))) (q (q (w 0x43408a813506c2 0x1f440dc80870036 0x16ac43f872f0e92 0xc8c17980450292) (w 0x34007825d0046 0xf200dc013000e 0x1cbc3e8887f0e92 0x1ac00380230292)) (q (w 0xc4007800d0036 0x33417b400f8026 0x153200dc007001e 0x6a00fc2e105ea) (w 0xa7c00f8af7037e 0x4c0188007001a 0x5740de8366806f 0xdc24d810d027e)))))) (q (q (q (q (q (w 0x7c17b82ef0622 0x3c003887f0e92 0x34009829f0062 0x6a00fc01304ba) (w 0x6e003800d00a2 0x210416a814b0249 0x524036887f0e92 0xba01bc00f000e)) (q (w 0x2a5c78f8079033a 0x1c16280370012 0x2600d80310026 0x8140aa8adb03a1) (w 0x624178832100be 0x58c0df80310026 0xa6417b800702ce 0x6c0048037038a))) (q (q (w 0x21f441a801f001e 0x6e40438d5e8013 0x5241b2887f0e92 0x4c0048007001e) (w 0x26009825d02ea 0x24011818d05ed 0x562006c00d001e 0x34170831d0462)) (q (w 0x1c009800f0012 0x5bc3f0400780ea 0x33c4003400982da 0x822003c0070dda) (w 0x1a006c16d02de 0x3e003809b0f2a 0x1e5404d401382ea 0x29bc07881b88037)))) (q (q (q (w 0x8e1848356803f 0xe545f7884d0979 0x1be2017c013098e 0x147441386bd0c4e) (w 0x17402483ab1c62 0x45c32286470052 0x29bc0dc865502a6 0xb5c15a82b10a86)) (q (w 0xf4c4a88a19073e 0x88c110821b06ea 0x21fc3a481f11f7a 0x20d41ec88590f8e) (w 0x1c43d8b7710fa 0xd5c18984388063 0x247c5028d4b006f 0x34c25189068073))) (q (q (w 0x2ec20085ef087e 0xe42ef8a81087a 0x185c5508087013a 0x2b7c011887d15f2) (w 0x17bc0bf403990f6 0x54c08d82d9087a 0x1d245378b11003e 0x2b7c0118b7710fe)) (q (w 0x254201ec1f310f6 0xe401ec03d0566 0x5fc21c82be8073 0xd6c1898d4b0236) (w 0x3eec1ab8951047e 0xe448d8a011432 0x1a040ec80310046 0x2b7c43e8af90e1a))))) (q (q (q (q (w 0x150a018c00710f6 0x1f1c33b86551cb6 0xac452b403f87b2 0x1e940d386a6808b) (w 0xe0bf80030d7a 0x1cbc0228c570c05 0x259443e8a7f159e 0x25944b3803f14ae)) (q (w 0xc6003872f0062 0x2e4a017c013005e 0xb543ac88a31732 0xf430b8aa1011a) (w 0xf643e8af90446 0x1b1401fcb991141 0x1cbc0ec803d1f76 0x11d41948d64807b))) (q (q (w 0xafc33b80bb044a 0x40a023c87d15f2 0xac454084d7080a 0xd416c82d7008e) (w 0x393404e895101ae 0x2b3c4b38343031e 0xf447d8965009e 0x29fc379870d0d02)) (q (w 0x1c017826310fa 0xeac657402f8026 0x7c011835b0122 0x1d244978a1512a2) (w 0x88c43d8adf10fe 0x1d24085801e807b 0x7e43e8af910fe 0x88c1e9805306ad)))) (q (q (q (w 0xf643e3887b15be 0xeac1ad4049800e 0x241c0118951195e 0x27443d8adf1376) (w 0x10b415140518122 0xf4c11f870280a7 0x287c5108fbb0d72 0x2164024891b1402)) (q (w 0xbc34083d90f8e 0x1262638013072a 0xf4c37c80530df5 0x1be2029c7c710b2) (w 0x9ba02ec96d0bfe 0x1a9c02e82bf00b6 0x32bc3c587a3062e 0x6e452b80d705ae))) (q (q (w 0x258447d863d14de 0x216443f87490e5e 0x2ddc43e8af907b2 0x10fc0ab405b90f6) (w 0x176784895d093e 0x16c0438eed0102 0x1f0c1ec87c7192e 0x23ec4b0896512de)) (q (w 0x12601780070092 0x99c12f825501cd 0x177c5408d1501a6 0x29fc4978a151452) (w 0x2b7c111802310fa 0x17bc101405f90f6 0x177c7ec81c71a2a 0x54c08d826704be))))))) (q (q (q (q (q (q (w 0x29bc0858617003e 0x2ddc43e8a7f15f2 0x21ec56f82230046 0x21f453f829680c7) (w 0x99c0e48ab280d3 0x185c0a9811b048e 0x21ec5bb8a6f1622 0x21f453f82230c06)) (q (w 0x2042f786f880d7 0x2ddc1ec885902a6 0x7d403186b910f6 0x2b7c02f835b06ae) (w 0x40ca02fc22310f6 0x1ac2008087013a 0x24ac0428a2717c6 0x21f453f868100be))) (q (q (w 0x254416c805280bf 0x280450f8a210d72 0xf64340805f1236 0x11f45574063800e) (w 0xe64198886d0e2a 0x9c540406d81c2 0x6e401a806d044a 0x21ac43f874914de)) (q (w 0x2bc43d8b770d4e 0xf6442c887d14fe 0x21c03b8eec80db 0x25b43e1896700da) (w 0x25941d9896f159e 0x2ddc03188fb12c2 0x4c003804910f6 0x10942034013805e)))) (q (q (q (w 0xbe1118be30c06 0x4a01fc08d007d 0x177c035401385fa 0x21f457c810b003e) (w 0x21c11180688093 0xcc1ad4069800e 0x177c7ec8a81084a 0x1a44e089bb120e)) (q (w 0x88c024809d0122 0x21f453f86f30d02 0xce003887b15be 0x109412381c90c51) (w 0x2a0421e82bd004e 0x21c00e8eec80d3 0x4e0ba8012803b 0x286a035c25b0735))) (q (q (w 0x1e544b440718f2a 0x1d621280e280e7 0xaea03bc2231631 0x2d203cc87d15f2) (w 0x6e408c83530696 0x1f6c11082b514de 0x21ec5bb887f0e92 0x10e41d5823a80f7)) (q (w 0x2b7c03d82bf0122 0x178443e887b15f2 0x25446a58caf0f02 0x18f4009832f000e) (w 0x4c0358a011236 0x10043bc805080d7 0xb5c39d8e310c0e 0x25c048895105b2))))) (q (q (q (q (w 0x18f4009832f003e 0x2b7c43e8a7f0446 0x146003806b10f6 0x2572035c78f06bd) (w 0x21c776804d1e12 0xcbc010805b12be 0x1f1c4b0863d0d02 0x1f0c4b6800707b2)) (q (w 0x17421c402192de 0x16c6a580871dda 0x25bc17e87c30042 0x23ec0078013065e) (w 0x1c028896512c2 0x3bb465b84a08043 0xb5415d8831010e 0x19a46ed825b0676))) (q (q (w 0x2be401082ef17de 0x131c003805110fa 0xda010c00f0026 0x2e6c0314037856a) (w 0xf4a026c021001e 0x6e41d5814d06da 0xb6416b803714de 0x1c344a88d4b195e)) (q (w 0xcbc48d8a01009a 0x1f1c43f87490026 0x1c43d8adf07b2 0x177c082826e806f) (w 0x7243c687e5005e 0x1cec04b809d0386 0x2c4402b81f30446 0x29fc1ec87c700ee)))) (q (q (q (w 0xdc43d8adf10fa 0x2dac301402f800e 0x24416c82d71c62 0xcbc39d8049012e) (w 0x2b7c43e8a7f0d02 0xbc16a822310f6 0x3c00980630de6 0xbe00380370042)) (q (w 0xbc01cc70d0071 0x1c01080370446 0x97c0a983ec805f 0x1e415e8a6f04ce) (w 0x21ec5bb887d15f2 0x21f453f801c806f 0xb5c1f6401d92ce 0x1a0419786f300d2))) (q (q (w 0x1b2024c96111f6 0x1244b683b30f86 0x6e401b8153006a 0xcbc4b7801d14de) (w 0x21f457c887f0e92 0x258447d887b16ee 0x764b38acf12ca 0x100432480451501)) (q (w 0x3bb424f84a1087e 0x1cbc1978037010e 0x25944b0887d106a 0x181a01bc967159e) (w 0xd40e383ed004e 0x1d2453781b902a6 0x2ddc43e8a7f10fe 0x34c303404590f6)))))) (q (q (q (q (q (w 0x352c02282b50566 0x74386803705ae 0x25844b28acf12ce 0x21f453f802f11f6) (w 0xcbc003800f0042 0x17aa007c1750026 0x7600780138292 0x322421c80d10105)) (q (w 0x1f8405380cf11d6 0x3c244f28041153a 0x74043808d1142 0x2f9c340863d065e) (w 0x2884500891b098e 0x524003818f137e 0x1ae4029401d801e 0x4c01f8a1f07b2))) (q (q (w 0x288400e8fbb047e 0xe54340891b1402 0x4e0078007098e 0x17b41d58caf12a1) (w 0x12842008be303ee 0x24404382230046 0x21f453f863d003e 0x1c553887b15be)) (q (w 0x26ec4838080803b 0x2a9c08c801d1392 0x1c0c78013003e 0x4e31e800f0292) (w 0x31942bc860d12bd 0x257421f85610082 0x6e40438f09093e 0x25643a488051aee)))) (q (q (q (w 0x4c4b7818f10fe 0x3c0a484c7000e 0xed416e806a8027 0x92c38e809b0872) (w 0x21f457c863d007a 0x1d240dc8aa70232 0x1c111814910fe 0x1c009800f00e2)) (q (w 0x4e003801300e6 0x32dc250808700f1 0x11a428082d5042a 0x1c946ed856908fe) (w 0x2b3412d83230e52 0x1c5f7866904fe 0x1c009801b098e 0xc8c36c4013801e))) (q (q (w 0x17d45f78669159a 0x2f8c03a86028037 0x21f453f892303da 0x204510401d8446) (w 0x6e4003891b1402 0x7e0a4887f0e92 0x54c00f803300bd 0x21ec5bb8149154e)) (q (w 0x8600780070026 0x7c01087950039 0x2a9c0dc81530122 0x1d240078149031e) (w 0x4c43d8b7710fe 0x58c475401d800e 0x2aec3f085610b02 0x128454b8009087e))))) (q (q (q (q (w 0x22840148a9d093e 0x2a02004c149137e 0x88c01c401f81a6 0x10408b80870012) (w 0x2a9c6c5818f0372 0x201439787770292 0x3c00e800710fe 0x103c00640098026)) (q (w 0x127c177846d0b22 0xc454b808b0942 0x13c3ca89690056 0x6e4043818f12b2) (w 0x1cbc3bb800f0292 0x760048013000e 0x12c62982b706d1 0x1ef443d882112d2))) (q (q (w 0x259c4b28acf10f2 0x7408e896f010e 0x63c0dc8959010e 0x20840048acf12ca) (w 0x524397887b0eee 0x33c4003800f0026 0x3e0bf82be8013 0x22009c2590679)) (q (w 0xdcc0e6401d8dda 0x8606b815b0392 0x22011c6ef0011 0xebc1e940298dc6) (w 0x1c01180c28057 0xc60368ab8805f 0xd402382b100d1 0x1e6c08580d70bbe)))) (q (q (q (w 0x8ac00740338e5e 0x3e16c8caf0f0a 0x32bc0e38785039d 0xde08582d91a96) (w 0x22ec15f86410d4d 0x1e8c0138025062e 0xafa007ccaf001e 0x4012803984de)) (q (w 0x35c65780370f16 0x1fbc007400185ae 0x42c43d8b7710fe 0x3e04e872f0f36) (w 0x20406f80dd17a9 0x21ec5bb8aa714de 0x36406d86ce804b 0x21341a4830a806f))) (q (q (w 0x96c16a8bd1073e 0x1c5f7801b1bb6 0x1aec11e403d872a 0xf402a403f8d7a) (w 0xf600384c7013a 0x1167cf834906d5 0xbe42a18e4b0559 0x96c16a8045041a)) (q (w 0x2fbc00d86691bb6 0x241ca803d1392 0x742638029005e 0xb5c019401b800e) (w 0x39345138a1f14ae 0xce397809d031e 0x7ec03780050759 0x2a0201ec18f0292)))))))) (q (q (q (q (q (w 0x11c1f6817f080a 0xd401582d705b2 0x27d449e88e514ae 0x4c01e89f113ee) (w 0x1e6c04e810b0fa2 0x39340c780d70e5e 0x292c4f240138066 0xa0c52b803f0042)) (q (w 0x1400c8147060a 0xd4403784a50956 0x42c726887b16ee 0x524397879b013a) (w 0x16463b4005831e 0x27d45aa89df0622 0x1ef4009800513ee 0xcc0c7814910f2))) (q (q (w 0x16645f58610800b 0x4e2d5809f0726 0x3684450830711d5 0x2ae200cc9e516ca) (w 0x272c2ef85bf0aae 0x1c04e810b13aa 0x272a010c72f0f36 0x20fc68689d51a76)) (q (w 0xb6401086bd0e82 0x21e43de8a5705ae 0x1cbc3cd809d0216 0x1bbc4e78007031e) (w 0x52400280130032 0x1c3408033031e 0x2a042028002800b 0xb6401a80470562)))) (q (q (q (w 0x28a452b85df05ae 0xcc0028a21142a 0x39340c7810b01ae 0x1f443408351013a) (w 0x21ec5bb872f0f36 0x1af40bf4003800e 0x2a0418280270d4e 0x11c12d82b1062a)) (q (w 0x35c01a82d705b2 0x29bc0dc8a570292 0x2ddc43f87490e5e 0x7a002c5df10f6) (w 0x144a882b3056a 0x26ec48389c71382 0x2400d8003137e 0x74003802f0d02))) (q (q (w 0x325c00040038052 0x42c3e88a0114ae 0x356419b40018f36 0x2f5426583eb09c6) (w 0x32bc3ed87a3062e 0x295c16b82d91a96 0x1f4464b879b0216 0x1437789ce800b)) (q (w 0x27443d8b7706a2 0x39340c780d70e5e 0xfb43c580388027 0x42c52b82d7195e) (w 0x10141cc40198f36 0x17bc2f682830c02 0x325c009868d0032 0x42c06b8001203a))))) (q (q (q (q (w 0xd4404e8e4d031e 0x1f4443f87490d02 0x2ddc410872f0f36 0x631e800710f6) (w 0x6e400c815b0009 0x21ec5bb887f0e92 0xdc39787d1192e 0xdc0408005804a)) (q (w 0x241c4e385fd004a 0x18f400089bf1376 0x1c34003868106a2 0xfb41d8871c8003) (w 0x295c01a82d700d2 0x28445138a1f010a 0x1cbc3cd809d0216 0x4e726818f01ae))) (q (q (w 0x280450c800f14ad 0x39340c780d70e5e 0x142ef8030801f 0x1ae4397879b0216) (w 0xd41128398800b 0x17b450282831e0e 0x325c00780050bde 0x42c06b80130d72)) (q (w 0x1f4404e8e4d031e 0x2ddc410872f0f36 0xdc040400f90f6 0x17f40028013804a) (w 0x26fc4dd8907138e 0xc3868001001e 0xd440038029003a 0x601786810012)))) (q (q (q (w 0x1c032839d03ad 0x277479980128007 0x2fc5c7400f93b6 0x1bc4e6829300ce) (w 0xec003866913b6 0x2e44ed40138dde 0x2401490728033 0x274c00780048037)) (q (w 0x4c00d890b13ba 0xd4400386ef139e 0xa400e802f0d02 0xdda002c0090002) (w 0x44400b83670842 0x362c0fc82050086 0x5240b6800d154e 0x1c0328003073a))) (q (q (w 0x62001c87f0e92 0x34f417d400d8076 0x16742d781db065a 0xfcc2e882a51996) (w 0x2cbc72186970d1e 0xc006904f1c1a 0x7400280230076 0x40048007005e)) (w 0xc1750052 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589363),(22,60154341418833614508570172600891883530),(32,1753270),(48,94018043199622),(106,1925315),(147,1053936882281431087),(171,50032745381907),(176,86444911482981024987873294),(186,33),(187,231),(189,1085460978416599086),(195,123709756686493),(199,43433863675930),(215,14020088508102268911645),(235,1053940179675463727),(297,15772180526),(302,1499250),(367,1761394),(405,819754100241612915),(446,1013409981917487127),(456,819748601005752435),(522,139103322202307),(932,3514655),(970,7583686688),(990,3416427),(1015,3514703),(1019,1080944184179867760),(1084,416),(1087,428),(1335,2147663886),(1407,14765744323),(1419,3416445),(1476,118761685803158),(1732,107212048482320),(1956,8855446074956612452486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577496 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0xe441958211024d 0x416f400383ae 0x6000825d0082 0xf9c00040058016) (w 0x261f18000800f 0x2005c0110001 0xf94000400d802a 0x140068060801f)) (q (w 0x347a440118016 0x1e52009c0050016 0x354000401582ea 0x2c00a87f6802f) (w 0x6ba00ac00d000a 0x2bfc46e89b30af2 0x94c4d28187082a 0x2e22003c0070002))) (q (q (w 0x29bc088837d0a5e 0x41a881751322 0x55c01682de8033 0x21fc3f781751322) (w 0x269422388790f7a 0x64049800104a6 0x21e458b80071326 0x1bbc4c840078002)) (q (w 0x54009800712ae 0x5dc4d087f7131a 0x14005800d0002 0x4e0bd8d88800f) (w 0x5c16f86ef0005 0x5d44c8818f0292 0x4006800b131a 0x1bbc0b082de8007)))) (q (q (w 0x26440ba887f0e92 0x2e0008011001a 0x2634043808f0025 0x440028001000e) (w 0x3c24c80030016 0x12 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h15 h28 h31 h32 h40 h43 h55 h59 h61 h64 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z890 18),Z4141,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1746,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z293,Z3886,Z293,Z293⟩,Z1070,(R u98 Z1937 98),Z2859⟩,⟨⟨Z488,Z3986,Z488,Z488⟩,(R Z1233 u96 96),(R u98 Z2160 98),(R u123 Z3100 123)⟩,⟨⟨Z697,Z4059,Z697,Z697⟩,Z1464,Z2333,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3787,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z4157,Z934,Z934⟩,(R u40 (R u34 Z1800 34) 40),Z2656⟩,⟨⟨Z329,Z3912,Z329,Z329⟩,(R u82 Z1113 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2922⟩,⟨⟨Z542,Z4008,Z542,Z542⟩,Z1271,Z2242,Z3223⟩,⟨⟨Z722,Z4092,Z722,Z722⟩,(R u32 Z1501 32),Z2363,Z3550⟩⟩,⟨⟨⟨Z175,Z3823,Z175,Z175⟩,(R u18 Z971 18),Z1854,Z2719⟩,⟨⟨Z396,Z3932,Z396,Z396⟩,Z1156,(R u40 Z2034 40),Z2977⟩,⟨⟨Z614,Z4025,Z614,Z614⟩,(R u82 Z1323 82),Z2268,Z3328⟩,⟨⟨(R u15 Z778 15),Z4109,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1535,(R u63 (R u15 Z2398 15) 63),Z3596⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,Z1893,Z2767⟩,⟨⟨(R u1 Z426 1),(R Z3950 u43 43),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1196 32),(R u34 Z2119 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z643,Z4042,Z643,Z643⟩,(R u123 Z1376 123),(R Z2300 u61 61),Z3439⟩,⟨⟨Z814,Z4125,Z814,Z814⟩,(R u34 (R u1 Z1669 1) 34),Z2511,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z903 82),Z4145,(R u82 Z903 82),(R u82 Z903 82)⟩,(R Z1770 u43 43),(R u123 Z2622 123)⟩,⟨⟨(R u15 Z302 15),Z3899,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R u40 Z2878 40)⟩,⟨⟨Z497,Z3994,Z497,Z497⟩,Z1239,Z2198,Z3113⟩,⟨⟨Z703,Z4063,Z703,Z703⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,Z4161,Z940,Z940⟩,(R u40 (R u34 Z1811 34) 40),Z2673⟩,⟨⟨Z336,Z3916,Z336,Z336⟩,(R u82 Z1120 82),(R u40 Z2015 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z561 u79 79),Z4012,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1283,Z2253,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z729 15),Z4096,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1507,Z2368,Z3561⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,(R u82 Z997 82),Z1867,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z403 u104 104),Z3936,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1176 u95 95),Z2083,Z2992⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,(R u82 Z1331 82),Z2272,Z3337⟩,⟨⟨(R u15 Z782 15),Z4113,(R u15 Z782 15),(R u15 Z782 15)⟩,(R Z1547 u96 96),(R u40 Z2450 40),Z3615⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1043,Z1900,Z2781⟩,⟨⟨(R u65 Z441 65),Z3954,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1202 32),(R u34 Z2131 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z653,Z4046,Z653,Z653⟩,Z1423,Z2311,Z3456⟩,⟨⟨(R (R Z824 u79 79) u96 96),Z4129,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,(R u98 (R u65 Z1695 65) 98),Z2538,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z910 82),Z4149,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1780,Z2630⟩,⟨⟨(R u15 Z314 15),Z3904,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1088 18),(R u40 Z1962 40),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,Z1248,(R u123 Z2212 123),Z3195⟩,⟨⟨Z713,(R Z4082 u43 43),Z713,Z713⟩,Z1490,Z2345,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3803,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z950,Z4165,Z950,Z950⟩,(R u98 Z1827 98),Z2690⟩,⟨⟨(R Z348 u79 79),Z3922,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1130,(R u40 Z2019 40),Z2948⟩,⟨⟨(R Z588 u28 28),Z4016,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u18 Z1293 18),Z2257,Z3317⟩,⟨⟨(R u15 Z739 15),Z4100,(R u15 Z739 15),(R u15 Z739 15)⟩,(R u32 Z1513 32),Z2374,Z3577⟩⟩,⟨⟨⟨Z194,Z3837,Z194,Z194⟩,(R u82 Z1007 82),Z1875,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z408 1),Z3941,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1180 u95 95) u119 119),Z2094,Z3004⟩,⟨⟨(R u15 Z622 15),Z4033,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1341,Z2276,Z3384⟩,⟨⟨(R u15 Z786 15),(R Z4117 u43 43),(R u15 Z786 15),(R u15 Z786 15)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3619⟩⟩,⟨⟨⟨Z244,Z3876,Z244,Z244⟩,Z1051,(R u40 (R u34 Z1906 34) 40),Z2788⟩,⟨⟨(R u65 Z449 65),Z3958,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u34 Z2137 34),(R u123 Z3068 123)⟩,⟨⟨(R Z665 u79 79),Z4051,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1442 u96 96),(R (R Z2325 u111 111) u125 125),Z3463⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4133,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1731 98),(R u34 (R u18 Z2560 18) 34),Z3690⟩⟩⟩,⟨⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨Z917,Z4153,Z917,Z917⟩,Z1791,Z2647⟩,⟨⟨(R u15 Z318 15),Z3908,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1103 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u15 Z524 15),Z4003,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1260,Z2236,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z718,Z4088,Z718,Z718⟩,(R (R Z1497 u95 95) u125 125),Z2358,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,Z964,(R u98 Z1840 98),Z2695⟩,⟨⟨Z380,Z3928,Z380,Z380⟩,(R (R Z1151 u31 31) u55 55),(R u40 Z2026 40),Z2966⟩,⟨⟨Z598,Z4021,Z598,Z598⟩,(R u18 Z1306 18),Z2262,Z3323⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4105,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,Z1525,Z2380,Z3591⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,Z1886,Z2757⟩,⟨⟨(R u1 Z420 1),Z3945,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1187 32),Z2112,Z3016⟩,⟨⟨(R u15 Z632 15),Z4038,(R u15 Z632 15),(R u15 Z632 15)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2285,Z3422⟩,⟨⟨(R u32 Z791 32),(R Z4121 u43 43),(R u32 Z791 32),(R u32 Z791 32)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3635⟩⟩,⟨⟨⟨Z277,Z3882,Z277,Z277⟩,Z1063,(R u40 (R u34 Z1917 34) 40),Z2800⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,Z1227,(R u98 Z2152 98),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,⟨⟨(R Z670 u79 79),Z4055,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1447,Z2329,Z3488⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4137,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3735,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R Z900 u2 2) 18),Z4142,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1752,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R Z296 u66 66),Z3895,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1072,(R u98 Z1938 98),(R u40 Z2871 40)⟩,⟨⟨Z489,Z3990,Z489,Z489⟩,(R Z1234 u96 96),(R u98 Z2161 98),(R u123 Z3101 123)⟩,⟨⟨Z700,Z4060,Z700,Z700⟩,(R (R Z1469 u31 31) u61 61),Z2335,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3789,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z935,Z4158,Z935,Z935⟩,(R u34 Z1801 34),Z2664⟩,⟨⟨Z330,Z3913,Z330,Z330⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2932⟩,⟨⟨Z546,Z4009,Z546,Z546⟩,Z1273,(R Z2245 u43 43),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z723,Z4093,Z723,Z723⟩,(R u32 Z1502 32),Z2364,Z3553⟩⟩,⟨⟨⟨Z176,Z3826,Z176,Z176⟩,(R u18 Z974 18),Z1855,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z400,Z3933,Z400,Z400⟩,Z1158,Z2064,Z2978⟩,⟨⟨Z615,Z4026,Z615,Z615⟩,(R u82 Z1325 82),Z2269,Z3331⟩,⟨⟨(R u15 Z779 15),Z4110,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1536,(R u63 (R u15 Z2402 15) 63),Z3602⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1037,Z1894,Z2768⟩,⟨⟨(R u65 Z434 65),Z3951,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1197 32),(R u34 Z2122 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z650,Z4043,Z650,Z650⟩,Z1381,(R Z2302 u61 61),Z3445⟩,⟨⟨Z816,Z4126,Z816,Z816⟩,(R u98 (R u65 Z1689 65) 98),Z2513,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z906 82),Z4146,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1777,Z2624⟩,⟨⟨(R u15 Z305 15),Z3900,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u18 Z1081 18),(R Z1955 u104 104),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z498,(R Z3995 u43 43),Z498,Z498⟩,Z1242,(R u123 Z2199 123),(R Z3123 u128 128)⟩,⟨⟨Z704,Z4064,Z704,Z704⟩,Z1478,Z2342,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z4162,Z941,Z941⟩,(R u40 (R u34 Z1812 34) 40),Z2678⟩,⟨⟨Z342,Z3917,Z342,Z342⟩,(R u82 Z1121 82),(R u40 Z2016 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z563 u79 79),Z4013,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1285,Z2254,(R Z3228 u125 125)⟩,⟨⟨(R u15 Z731 15),Z4097,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1509,Z2369,Z3572⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,(R u82 Z998 82),Z1868,Z2736⟩,⟨⟨(R Z404 u104 104),Z3937,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1177 u95 95) u119 119),(R Z2086 u43 43),Z2997⟩,⟨⟨(R u15 Z619 15),Z4030,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u82 Z1332 82),Z2273,Z3339⟩,⟨⟨(R u32 (R u15 Z783 15) 32),(R Z4114 u43 43),(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,(R Z1548 u96 96),(R u40 Z2453 40),Z3616⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1044,Z1901,Z2782⟩,⟨⟨(R u65 Z443 65),Z3955,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,(R u34 Z2132 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z654,Z4047,Z654,Z654⟩,Z1428,Z2320,Z3458⟩,⟨⟨(R (R Z826 u79 79) u96 96),Z4130,(R (R Z826 u79 79) u96 96),(R (R Z826 u79 79) u96 96)⟩,(R u34 Z1723 34),Z2539,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z912 82),Z4150,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1781,(R u123 Z2635 123)⟩,⟨⟨(R u15 Z315 15),Z3905,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u18 Z1089 18),(R u40 Z1965 40),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R u15 Z513 15),Z3999,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1251,(R Z2218 u111 111),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z715,Z4084,Z715,Z715⟩,(R Z1494 u95 95),Z2354,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3805,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,Z4166,Z960,Z960⟩,(R u98 Z1828 98),Z2691⟩,⟨⟨Z353,Z3923,Z353,Z353⟩,Z1132,(R u40 Z2020 40),(R u123 Z2952 123)⟩,⟨⟨(R Z590 u28 28),Z4017,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u18 Z1296 18),Z2258,Z3318⟩,⟨⟨(R u15 Z742 15),Z4102,(R u15 Z742 15),(R u15 Z742 15)⟩,(R u32 Z1514 32),Z2375,Z3578⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1008 82),Z1880,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),Z3942,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1181 u95 95) u119 119),Z2096,Z3010⟩,⟨⟨Z628,Z4034,Z628,Z628⟩,Z1355,Z2277,Z3385⟩,⟨⟨(R u32 (R u15 Z787 15) 32),(R Z4118 u43 43),(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2483 u104 104) u111 111),Z3620⟩⟩,⟨⟨⟨Z262,Z3879,Z262,Z262⟩,Z1053,(R u34 Z1910 34),Z2793⟩,⟨⟨(R u65 Z450 65),Z3959,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,(R u98 Z2145 98),Z3071⟩,⟨⟨(R Z666 u79 79),Z4052,(R Z666 u79 79),(R Z666 u79 79)⟩,(R Z1443 u96 96),(R (R Z2326 u111 111) u125 125),Z3464⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4134,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,Z4154,Z922,Z922⟩,Z1795,Z2652⟩,⟨⟨Z319,Z3909,Z319,Z319⟩,(R u82 Z1107 82),(R (R Z2006 u104 104) u111 111),Z2912⟩,⟨⟨(R u15 Z529 15),Z4005,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1262,Z2239,Z3220⟩,⟨⟨Z719,Z4089,Z719,Z719⟩,(R Z1498 u125 125),Z2359,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,Z966,(R u98 Z1841 98),Z2697⟩,⟨⟨Z382,(R Z3929 u43 43),Z382,Z382⟩,(R (R Z1153 u31 31) u55 55),(R u40 Z2028 40),Z2968⟩,⟨⟨Z606,Z4022,Z606,Z606⟩,(R u82 Z1316 82),Z2265,Z3324⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4106,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,Z1532,(R u63 Z2385 63),Z3593⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3859,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,Z1887,Z2761⟩,⟨⟨(R u1 Z421 1),Z3947,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1190 32),Z2114,Z3017⟩,⟨⟨(R u15 Z633 15),(R Z4039 u43 43),(R u15 Z633 15),(R u15 Z633 15)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2294,Z3424⟩,⟨⟨(R u32 Z793 32),(R Z4122 u43 43),(R u32 Z793 32),(R u32 Z793 32)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2487 u104 104) u128 128),Z3637⟩⟩,⟨⟨⟨Z283,Z3883,Z283,Z283⟩,Z1064,(R u40 (R u34 Z1918 34) 40),Z2802⟩,⟨⟨(R Z483 u2 2),Z3983,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1229 u96 96),(R u98 Z2154 98),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,⟨⟨Z671,Z4056,Z671,Z671⟩,Z1452,Z2330,Z3489⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4138,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z901 82),Z4143,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1765,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R Z298 u66 66),Z3896,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1074,(R u98 Z1948 98),Z2872⟩,⟨⟨Z491,Z3992,Z491,Z491⟩,Z1235,(R u98 Z2163 98),(R u123 Z3105 123)⟩,⟨⟨Z701,Z4061,Z701,Z701⟩,(R (R Z1470 u31 31) u61 61),Z2337,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3792,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,Z4159,Z936,Z936⟩,(R u34 Z1802 34),Z2665⟩,⟨⟨Z332,Z3914,Z332,Z332⟩,(R u82 Z1115 82),(R u40 Z2013 40),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z547,Z4010,Z547,Z547⟩,Z1274,Z2250,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z725 15),Z4094,(R u15 Z725 15),(R u15 Z725 15)⟩,(R u32 Z1503 32),Z2365,Z3559⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,(R u18 Z982 18),Z1860,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z401 u104 104),Z3934,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1161,Z2070,Z2990⟩,⟨⟨Z616,Z4027,Z616,Z616⟩,(R u82 Z1328 82),Z2270,Z3333⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z4111,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,Z1545,Z2435,Z3613⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3864,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1038,Z1898,Z2776⟩,⟨⟨(R u65 Z437 65),Z3952,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1199 32),(R u34 Z2125 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z651,Z4044,Z651,Z651⟩,(R u123 Z1382 123),Z2307,Z3447⟩,⟨⟨Z818,Z4127,Z818,Z818⟩,(R u98 (R u65 Z1692 65) 98),Z2525,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z907 82),Z4147,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1778,(R u123 Z2628 123)⟩,⟨⟨(R u15 Z308 15),Z3901,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u18 Z1083 18),Z1958,Z2898⟩,⟨⟨(R Z509 u66 66),(R Z3996 u43 43),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1245,(R u123 Z2204 123),Z3177⟩,⟨⟨Z706,Z4080,Z706,Z706⟩,Z1479,Z2343,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z948,Z4163,Z948,Z948⟩,(R u34 Z1813 34),Z2679⟩,⟨⟨Z345,Z3918,Z345,Z345⟩,Z1126,(R u40 Z2017 40),(R u123 Z2941 123)⟩,⟨⟨(R Z564 u79 79),Z4014,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1287,Z2255,(R Z3229 u128 128)⟩,⟨⟨(R u15 Z735 15),Z4098,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1510,Z2370,Z3574⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3833,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z999 82),Z1872,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z405 u104 104),Z3938,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1178 u119 119),(R Z2088 u43 43),Z2998⟩,⟨⟨(R u15 Z620 15),Z4031,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u82 Z1334 82),Z2274,Z3341⟩,⟨⟨(R u15 Z784 15),(R Z4115 u43 43),(R u15 Z784 15),(R u15 Z784 15)⟩,(R Z1552 u96 96),(R Z2458 u64 64),Z3617⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1046,Z1903,Z2783⟩,⟨⟨(R u65 Z446 65),Z3956,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1211,(R u34 Z2134 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z663,Z4048,Z663,Z663⟩,Z1436,(R (R Z2323 u111 111) u125 125),Z3460⟩,⟨⟨(R (R Z827 u79 79) u96 96),Z4131,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z914 82),Z4151,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1789,(R u123 Z2640 123)⟩,⟨⟨Z316,Z3906,Z316,Z316⟩,(R u18 Z1094 18),(R Z1984 u55 55),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4000,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1254,Z2223,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z716,Z4085,Z716,Z716⟩,(R (R Z1495 u95 95) u125 125),Z2356,Z3538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3806,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z961,Z4167,Z961,Z961⟩,(R u98 Z1829 98),Z2692⟩,⟨⟨Z356,Z3924,Z356,Z356⟩,Z1135,(R u40 Z2021 40),(R Z2963 u125 125)⟩,⟨⟨Z593,Z4018,Z593,Z593⟩,(R u18 Z1297 18),Z2259,Z3319⟩,⟨⟨(R (R u15 Z745 15) u31 31),(R Z4103 u43 43),(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,(R u32 Z1515 32),Z2376,Z3579⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3849,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),Z1881,Z2753⟩,⟨⟨(R u1 Z414 1),Z3943,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,Z2103,Z3013⟩,⟨⟨(R u15 Z630 15),Z4036,(R u15 Z630 15),(R u15 Z630 15)⟩,(R (R Z1362 u28 28) u31 31),Z2281,Z3412⟩,⟨⟨(R u32 Z789 32),(R Z4119 u43 43),(R u32 Z789 32),(R u32 Z789 32)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2484 u111 111) u128 128),Z3632⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3880,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1057,(R u34 Z1911 34),Z2794⟩,⟨⟨(R u65 Z452 65),Z3960,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,(R u98 Z2148 98),Z3085⟩,⟨⟨(R Z667 u79 79),Z4053,(R Z667 u79 79),(R Z667 u79 79)⟩,(R Z1445 u96 96),(R Z2327 u125 125),Z3465⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4135,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z924,Z4155,Z924,Z924⟩,Z1796,Z2653⟩,⟨⟨(R u15 Z320 15),Z3910,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u82 Z1108 82),(R (R Z2007 u104 104) u119 119),Z2920⟩,⟨⟨(R Z536 u43 43),Z4006,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1267,Z2240,Z3221⟩,⟨⟨Z720,Z4090,Z720,Z720⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3546⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,Z967,(R Z1850 u104 104),Z2700⟩,⟨⟨Z384,Z3930,Z384,Z384⟩,(R (R Z1154 u31 31) u55 55),(R u40 Z2029 40),Z2969⟩,⟨⟨Z612,(R Z4023 u43 43),Z612,Z612⟩,(R u82 Z1319 82),Z2266,Z3325⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4107,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1533,(R u63 (R u15 Z2392 15) 63),Z3594⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1025,Z1888,Z2762⟩,⟨⟨(R u1 Z423 1),Z3948,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1191 32),Z2115,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u15 Z634 15),Z4040,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3432⟩,⟨⟨(R u32 Z794 32),(R Z4123 u43 43),(R u32 Z794 32),(R u32 Z794 32)⟩,(R u34 (R u1 Z1666 1) 34),Z2488,Z3639⟩⟩,⟨⟨⟨Z287,Z3884,Z287,Z287⟩,Z1065,(R u34 Z1922 34),Z2804⟩,⟨⟨(R Z484 u2 2),Z3984,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1230 u96 96),(R u98 Z2157 98),(R (R (R Z3096 u28 28) u59 59) u64 64)⟩,⟨⟨Z694,Z4057,Z694,Z694⟩,Z1453,Z2331,Z3491⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4139,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1742 98),Z2594,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z902 82),Z4144,(R u82 Z902 82),(R u82 Z902 82)⟩,(R Z1768 u43 43),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z300,Z3898,Z300,Z300⟩,Z1076,(R u98 Z1949 98),(R u40 Z2875 40)⟩,⟨⟨Z492,Z3993,Z492,Z492⟩,Z1236,Z2166,Z3111⟩,⟨⟨Z702,Z4062,Z702,Z702⟩,(R (R Z1471 u31 31) u61 61),Z2339,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z937,Z4160,Z937,Z937⟩,(R u40 (R u34 Z1810 34) 40),Z2670⟩,⟨⟨Z333,Z3915,Z333,Z333⟩,(R u82 Z1119 82),(R u40 Z2014 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z548,Z4011,Z548,Z548⟩,Z1280,Z2252,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z726 15),Z4095,(R u15 Z726 15),(R u15 Z726 15)⟩,(R u32 Z1504 32),Z2367,Z3560⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,(R u18 Z983 18),Z1866,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z402 u104 104),Z3935,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1167,Z2074,Z2991⟩,⟨⟨Z617,Z4028,Z617,Z617⟩,(R u82 Z1329 82),Z2271,Z3335⟩,⟨⟨(R u15 Z781 15),Z4112,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1546,(R u40 Z2446 40),Z3614⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1039,Z1899,Z2779⟩,⟨⟨(R u65 Z440 65),Z3953,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1200 32),(R u34 Z2126 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z652,Z4045,Z652,Z652⟩,(R Z1388 u95 95),Z2309,Z3452⟩,⟨⟨Z821,Z4128,Z821,Z821⟩,(R u98 (R u65 Z1694 65) 98),Z2537,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z909 82),Z4148,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1779,(R u123 Z2629 123)⟩,⟨⟨(R u15 Z309 15),Z3902,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u18 Z1087 18),(R u40 Z1959 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z3997,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1247,(R u123 Z2210 123),Z3194⟩,⟨⟨Z710,(R Z4081 u43 43),Z710,Z710⟩,Z1481,Z2344,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3801,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z949,Z4164,Z949,Z949⟩,(R u34 Z1815 34),Z2680⟩,⟨⟨(R Z347 u79 79),Z3920,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1129,(R u40 Z2018 40),(R u123 Z2942 123)⟩,⟨⟨Z565,Z4015,Z565,Z565⟩,Z1288,Z2256,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u15 Z737 15),Z4099,(R u15 Z737 15),(R u15 Z737 15)⟩,(R u32 Z1512 32),Z2371,Z3575⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3835,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1000 82),Z1874,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z406,Z3939,Z406,Z406⟩,(R (R Z1179 u95 95) u119 119),Z2091,Z3003⟩,⟨⟨(R u15 Z621 15),Z4032,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1337,Z2275,Z3372⟩,⟨⟨(R u32 (R u15 Z785 15) 32),(R Z4116 u43 43),(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2474,Z3618⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1048,Z1905,Z2787⟩,⟨⟨(R u65 Z447 65),Z3957,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1212,(R u34 Z2135 34),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z664,Z4049,Z664,Z664⟩,Z1440,(R Z2324 u111 111),Z3462⟩,⟨⟨Z830,Z4132,Z830,Z830⟩,(R u98 Z1730 98),(R u34 (R u18 Z2557 18) 34),Z3686⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3764,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),Z4152,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1790,(R Z2643 u119 119)⟩,⟨⟨(R u15 Z317 15),(R Z3907 u43 43),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1095 18),Z1997,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4002,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1256,Z2235,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z717,Z4086,Z717,Z717⟩,(R (R Z1496 u95 95) u125 125),Z2357,Z3539⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3809,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,(R u98 Z1839 98),Z2694⟩,⟨⟨(R u40 Z363 40),Z3927,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1141,(R u40 Z2025 40),Z2965⟩,⟨⟨Z596,Z4020,Z596,Z596⟩,(R u18 Z1305 18),Z2261,Z3321⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4104,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,(R u32 Z1516 32),Z2377,Z3589⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1011 82),Z1882,Z2755⟩,⟨⟨(R u1 Z417 1),Z3944,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1184 32),Z2109,Z3015⟩,⟨⟨(R u15 Z631 15),Z4037,(R u15 Z631 15),(R u15 Z631 15)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2283,Z3417⟩,⟨⟨Z790,(R Z4120 u43 43),Z790,Z790⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3633⟩⟩,⟨⟨⟨Z275,Z3881,Z275,Z275⟩,Z1058,(R u40 (R u34 Z1916 34) 40),Z2795⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,Z1224,(R u98 Z2151 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z668 u79 79),(R Z4054 u43 43),(R Z668 u79 79),(R Z668 u79 79)⟩,(R Z1446 u96 96),(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4136,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3784,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z926,Z4156,Z926,Z926⟩,Z1799,Z2655⟩,⟨⟨Z323,Z3911,Z323,Z323⟩,(R u82 Z1109 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2921⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,Z1268,Z2241,Z3222⟩,⟨⟨Z721,Z4091,Z721,Z721⟩,Z1500,Z2362,Z3547⟩⟩,⟨⟨⟨Z172,Z3817,Z172,Z172⟩,Z970,Z1852,Z2706⟩,⟨⟨Z387,Z3931,Z387,Z387⟩,(R (R Z1155 u31 31) u55 55),(R u40 Z2031 40),Z2972⟩,⟨⟨Z613,Z4024,Z613,Z613⟩,(R u82 Z1322 82),Z2267,Z3327⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,Z1534,(R u63 Z2396 63),Z3595⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1027,Z1892,Z2763⟩,⟨⟨(R u1 Z424 1),Z3949,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,Z2117,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z638,Z4041,Z638,Z638⟩,(R u123 Z1371 123),(R Z2299 u61 61),Z3437⟩,⟨⟨(R u32 Z796 32),Z4124,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u34 (R u1 Z1668 1) 34),Z2499,Z3641⟩⟩,⟨⟨⟨Z288,Z3885,Z288,Z288⟩,Z1069,(R u98 Z1936 98),Z2805⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,(R Z1232 u96 96),(R u98 Z2158 98),(R u123 Z3099 123)⟩,⟨⟨Z695,Z4058,Z695,Z695⟩,Z1455,Z2332,Z3493⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4140,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 (R Z1745 u66 66) 98),Z2598,Z3732⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
