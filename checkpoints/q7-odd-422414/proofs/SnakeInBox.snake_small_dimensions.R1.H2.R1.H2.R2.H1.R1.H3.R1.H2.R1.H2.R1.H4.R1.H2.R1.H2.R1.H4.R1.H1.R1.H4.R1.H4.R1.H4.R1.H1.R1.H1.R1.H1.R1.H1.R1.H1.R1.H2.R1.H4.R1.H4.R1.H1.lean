import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10939924496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 7315529805) (lf 132507057627309)) (node (node (lf 3154255887) (lf 15033720928) (lf 3154255887) (lf 3154255887)) (lf 16174686383) (lf 8929206034056162730178) (lf 16242131130)) (node (node (lf 118207768879251) (lf 1597546) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 123709622509721) (lf 3359023)) (node (lf 15100780697) (lf 12617973936) (lf 106994141370980030466244642) (lf 3318163))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 5436399631) (lf 1085497268139327664)) (node (node (lf 10035244958226898321416) (lf 13087653934) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 63225878437907) (lf 16443416787) (lf 8658034785)) (node (node (lf 10330573011789929414664) (lf 123159932829786) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136901614297269) (lf 1558296054712582170) (lf 3424567)) (node (lf 1466531) (lf 1745101) (lf 1612345848116068390) (lf 3178857))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 62128917192781) (lf 16309182643)) (node (node (lf 82814444134824463330082835) (lf 123157516910646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 119311441748167) (lf 3424519)) (node (node (lf 3959644171) (lf 15436914790) (lf 3959644171) (lf 3959644171)) (lf 32439015923739) (lf 6510321741) (lf 3195205)) (node (lf 56628540203047) (lf 1646665) (lf 66528037642313) (lf 3506545))) (node (node (node (lf 13624500363) (lf 131951865233436) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 99516339626131) (lf 12483117114) (lf 99516339626131) (lf 99516339626131)) (lf 16443220149) (lf 66526426882121) (lf 3473695)) (node (node (lf 1286173) (lf 133057014022256) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 1843297) (lf 3162451)) (node (lf 8486322021408760414342) (lf 1663051) (lf 59930565173323) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 58827831861259) (lf 14832738507) (lf 62129722695761)) (node (node (lf 122887) (lf 15436374118) (lf 122887) (lf 122887)) (lf 132503030833297) (lf 1744981) (lf 7852499005)) (node (node (lf 118209782145159) (lf 16241942642) (lf 118209782145159) (lf 118209782145159)) (lf 100617260679318) (lf 123709622493337) (lf 3506479)) (node (lf 1253521) (lf 811075) (lf 827491) (lf 3473761))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 183623811121166) (lf 63228563054643)) (node (node (lf 11879456911) (lf 11677769774) (lf 11879456911) (lf 11879456911)) (lf 102816619602099) (lf 16443482325) (lf 3195139)) (node (node (lf 14563877015) (lf 14630600794) (lf 14563877015) (lf 14563877015)) (lf 136901614297257) (lf 990912328639266970) (lf 3211577)) (node (lf 1417385) (lf 5839069255) (lf 128108608413863) (lf 3391851))) (node (node (node (lf 5033287691) (lf 95667980976156) (lf 5033287691) (lf 5033287691)) (lf 25841409253391) (lf 62128917192721) (lf 66528306159669)) (node (node (lf 10403111059) (lf 12214681654) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 118761685926086) (lf 3490065)) (node (node (lf 102814874558611) (lf 16108003440) (lf 102814874558611) (lf 102814874558611)) (lf 1414162721943142426) (lf 6241755165) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 5973352521) (lf 108807751488355205353373736) (lf 3424627))) (node (node (node (lf 42333143965709) (lf 11678277678) (lf 42333143965709) (lf 42333143965709)) (lf 26941189333009) (lf 50033618214931) (lf 13872528070709319761976)) (node (node (lf 1677910035) (lf 14362001475) (lf 1677910035) (lf 1677910035)) (lf 31339772796967) (lf 53332287332377) (lf 3195173)) (node (lf 10478164998020038606868) (lf 11658617006051033448476) (lf 1585337444088905808) (lf 3359063)) (node (lf 3825606697) (lf 7181393995) (lf 1630362445917470794) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 15906513101) (lf 13577380161131920359472)) (node (node (lf 79174434898054) (lf 16107462768) (lf 79174434898054) (lf 79174434898054)) (lf 8855234388183685070992) (lf 5704933397) (lf 1711438234930348092)) (node (node (lf 963870386017198214) (lf 123159664394326) (lf 963870386017198214) (lf 963870386017198214)) (lf 31339772715033) (lf 136903761928345) (lf 3244337)) (node (lf 123155772539024) (lf 1859779) (lf 1876195) (lf 3162467))) (node (node (node (lf 11208417415) (lf 117657945423896) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 7583965261) (lf 1666395090623021106)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (lf 133602810945683) (lf 48934106587207) (lf 3326211)) (node (node (lf 1946378251) (lf 15033213024) (lf 1946378251) (lf 1946378251)) (lf 136901614280857) (lf 6510321755) (lf 3473723)) (node (lf 1876141) (lf 5839052807) (lf 127558852591782) (lf 3260781))) (node (node (node (lf 80396297311661228071944203) (lf 13087506460) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1360112928808026126) (lf 132506252353737) (lf 8121131061)) (node (node (lf 14161240211) (lf 12482797626) (lf 14161240211) (lf 14161240211)) (lf 93091568025198314593337364) (lf 118211594469526) (lf 3424537)) (node (node (lf 120409073885339) (lf 16644874360) (lf 120409073885339) (lf 120409073885339)) (lf 12550824107) (lf 121510733455517) (lf 3244363)) (node (lf 100616656707719) (lf 14564270279) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 12483584058) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 102158438002440724053245970) (lf 136904835801273)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828646) (lf 66526963769369) (lf 3326245)) (node (lf 157231907782670) (lf 103916399665309) (lf 15101305049) (lf 3539287)) (node (lf 12416524455) (lf 99740291233316286277107722) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 1543626759) (lf 9664544784) (lf 1543626759) (lf 1543626759)) (lf 783720904639398026) (lf 15906480269) (lf 132506990739664)) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 7852433429) (lf 1056889)) (node (node (lf 48929945346057) (lf 14362165334) (lf 48929945346057) (lf 48929945346057)) (lf 66524279021593) (lf 51133398278171) (lf 3326259)) (node (lf 417827) (lf 1745091) (lf 1892455) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 15369175064) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 5436416017) (lf 134706483716307)) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 1540279456911474758) (lf 3482023)) (node (node (lf 50029725442067) (lf 131956428636256) (lf 50029725442067) (lf 50029725442067)) (lf 9150418326558640242840) (lf 51133398229021) (lf 3326269)) (node (lf 30239724216359) (lf 118210990497927) (lf 62129454243913) (lf 3408241))) (node (node (node (lf 10403045515) (lf 10469810204) (lf 10403045515) (lf 10403045515)) (lf 96768768688294) (lf 1008921229187940496) (lf 136905641074869)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 16443154611) (lf 48934106603545) (lf 3522845)) (node (node (lf 981870491076804746) (lf 136354877866086) (lf 981870491076804746) (lf 981870491076804746)) (lf 1548349) (lf 1008927827197329612) (lf 3440975)) (node (lf 127005338427527) (lf 15638077641) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 1140973575) (lf 14362632278) (lf 1140973575) (lf 1140973575)) (lf 132503030849709) (lf 118211795902611) (lf 136904768684216)) (node (node (lf 5838659591) (lf 1876163) (lf 5838659591) (lf 5838659591)) (lf 101717107957927) (lf 123709622509781) (lf 3162411)) (node (lf 19193315342) (lf 851282596235411612) (lf 1859683) (lf 3391835)) (node (lf 15637881001) (lf 5436448843) (lf 7315742765) (lf 3506559))))) (node (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 5436448781) (lf 131957302001836)) (node (node (lf 3154239499) (lf 1876003) (lf 3154239499) (lf 3154239499)) (lf 132503030849681) (lf 8043744303020015894674) (lf 8657936445)) (node (node (lf 100615582834823) (lf 16107044931) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135846) (lf 136903762043081) (lf 3408175)) (node (lf 1286289) (lf 581699) (lf 1035953273856082082) (lf 3375457))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 5033746447) (lf 1990771)) (node (node (lf 10035389090457605750796) (lf 117659421818926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92484965266054652776169490) (lf 14832836821) (lf 8657969249)) (node (node (lf 10330573028832560988180) (lf 14630559834) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12416639145) (lf 1558295504352788506) (lf 3473719)) (node (lf 1859747) (lf 1876181) (lf 1612345298024710182) (lf 3211625))) (node (node (node (lf 1006739467) (lf 136349643374616) (lf 1006739467) (lf 1006739467)) (lf 8707709976289488486540) (lf 62127843418129) (lf 1099011914909499570)) (node (node (lf 10134659219) (lf 12214640694) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 119311441748119) (lf 3391755)) (node (node (lf 6107127819) (lf 868453) (lf 6107127819) (lf 6107127819)) (lf 1414163272303001642) (lf 53332555702301) (lf 3227973)) (node (lf 56628003266567) (lf 5436416071) (lf 66528037642281) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 133051376877596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 47834460741651) (lf 13872528070710125199448)) (node (node (lf 954862087250813074) (lf 131953878499386) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154581) (lf 48934106505241) (lf 3490079)) (node (node (lf 51131384569883) (lf 136355548954736) (lf 51131384569883) (lf 51131384569883)) (lf 4094124061) (lf 53332555800657) (lf 3277139)) (node (lf 1384489) (lf 6107537483) (lf 59930565173291) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 13087408144) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 15906480331) (lf 13577380161132188991568)) (node (node (lf 385039) (lf 868387) (lf 385039) (lf 385039)) (lf 11879653521) (lf 5973385299) (lf 7315628093)) (node (node (lf 819738705199775878) (lf 16643981379) (lf 819738705199775878) (lf 819738705199775878)) (lf 1515577) (lf 136903762026649) (lf 3522863)) (node (lf 15100747921) (lf 1630403) (lf 860261) (lf 3490145))) (node (node (node (lf 10134610055) (lf 102264782405656) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 183623408467982) (lf 1666395641519816786)) (node (node (lf 14026940559) (lf 15369355310) (lf 14026940559) (lf 14026940559)) (lf 100617462112403) (lf 16443416725) (lf 3227907)) (node (node (lf 7969822186296669536392) (lf 131956025983066) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 1810525) (lf 3359035)) (node (lf 1482921) (lf 6912811079) (lf 127008828350631) (lf 3441003))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417126) (lf 132506252353741) (lf 7852679253)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 972895731106496662) (lf 3522833)) (node (node (lf 120407060603027) (lf 16241279077) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 123709890978005) (lf 3211591)) (node (lf 88859811120682653817520134) (lf 7047094345) (lf 136905372803303) (lf 3539315))) (node (node (node (lf 112709673787531) (lf 12214255651) (lf 112709673787531) (lf 112709673787531)) (lf 62125695688745) (lf 63227757748243) (lf 136905641238745)) (node (node (lf 1677910023) (lf 14362894422) (lf 1677910023) (lf 1677910023)) (lf 31339772796951) (lf 66526426865689) (lf 3227941)) (node (lf 10478164998020038606860) (lf 12685107381) (lf 1585337444088873040) (lf 3424599)) (node (lf 7046832169) (lf 6107521035) (lf 1630362445917470762) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 9664503824) (lf 1597587) (lf 1597587)) (lf 96218878664843) (lf 14027432077) (lf 132507057856721)) (node (node (lf 95667176464522) (lf 16241279011) (lf 95667176464522) (lf 95667176464522)) (lf 1466419) (lf 6241853525) (lf 1711438234393477180)) (node (node (lf 1253401) (lf 14362124374) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 8265118743802991411352) (lf 3162419)) (node (lf 1335331) (lf 11953940565911115726914) (lf 1908965) (lf 3309923))) (node (node (node (lf 13355901063) (lf 119856968712216) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 5436448785) (lf 16443662563)) (node (node (lf 1543675923) (lf 133052584837166) (lf 1543675923) (lf 1543675923)) (lf 102816619585683) (lf 48934106587159) (lf 3350935)) (node (node (lf 3959660571) (lf 15369764960) (lf 3959660571) (lf 3959660571)) (lf 16711622825) (lf 53332555816989) (lf 3506491)) (node (lf 1876149) (lf 6912794631) (lf 127008761233574) (lf 3309933))) (node (node (node (lf 9597722763) (lf 117658213859356) (lf 9597722763) (lf 9597722763)) (lf 97318524510375) (lf 132505178546321) (lf 112434528969722038816768052)) (node (node (lf 14161436819) (lf 13087752250) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 1777753) (lf 3244315)) (node (node (lf 120409073868947) (lf 15435907174) (lf 120409073868947) (lf 120409073868947)) (lf 12550824091) (lf 121510733389981) (lf 3342667)) (node (lf 127005875314855) (lf 15638012103) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 774704907479523466) (lf 1597475) (lf 774704907479523466) (lf 774704907479523466)) (lf 11215841098488869093392) (lf 102158438020455122562727954) (lf 136905574121688)) (node (node (lf 3691175955) (lf 15033983072) (lf 3691175955) (lf 3691175955)) (lf 1396146674501828630) (lf 66526426767385) (lf 3211559)) (node (lf 157231907782670) (lf 103916399599773) (lf 15101305041) (lf 3211609)) (node (lf 15637749927) (lf 112163810721930) (lf 7584194667) (lf 3408255)))) (node (node (node (node (lf 2617368583) (lf 131951059927056) (lf 2617368583) (lf 2617368583)) (lf 837764100167843978) (lf 8707854109071898132620) (lf 132506990739632)) (node (node (lf 44533509398543) (lf 100067235512366) (lf 44533509398543) (lf 44533509398543)) (lf 32439284424723) (lf 102762974726248130400632852) (lf 1056881)) (node (node (lf 31337759285257) (lf 131955757547606) (lf 31337759285257) (lf 31337759285257)) (lf 11511025036863824265240) (lf 51133398212635) (lf 3522869)) (node (lf 811043) (lf 1679561) (lf 57731273482311) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 7584096337) (lf 134706483585203)) (node (node (lf 3422773267) (lf 13087719478) (lf 3422773267) (lf 3422773267)) (lf 8929061901273753084066) (lf 1540279456911474710) (lf 3514795)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 6241869853) (lf 3350935)) (node (lf 56628003282983) (lf 127008023044231) (lf 62129454243881) (lf 3441009))) (node (node (node (lf 11476787339) (lf 15369207836) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 1080978823225868432) (lf 1103514964915290292)) (node (node (lf 29139004497941) (lf 12483076154) (lf 29139004497941) (lf 29139004497941)) (lf 12685090997) (lf 53332287348809) (lf 3359007)) (node (node (lf 981886983818403986) (lf 16107044970) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 1008927827197329564) (lf 3457359)) (node (lf 127005875298439) (lf 14027399305) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 1140973575) (lf 14630469667) (lf 1140973575) (lf 1140973575)) (lf 11879702697) (lf 133605361377491) (lf 1990875)) (node (node (lf 5838921751) (lf 15435874371) (lf 5838921751) (lf 5838921751)) (lf 101717107957911) (lf 136903762043093) (lf 3244331)) (node (lf 157231907782670) (lf 1548473) (lf 63229100089443) (lf 3473755)) (node (lf 1400875) (lf 6241755211) (lf 7584194637) (lf 3539327))))) (node (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 7315628109) (lf 130307430383788)) (node (node (lf 122891) (lf 1335397) (lf 122891) (lf 122891)) (lf 11879686289) (lf 8929188018558074372242) (lf 8657805373)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 101167352135830) (lf 136903762043033) (lf 3440943)) (node (lf 15100780689) (lf 614467) (lf 1089996469384528034) (lf 3408225))) (node (node (node (lf 79187223900077411688054791) (lf 10939990040) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3020251149) (lf 183623811153990) (lf 64329148555347)) (node (node (lf 10035389090457605750792) (lf 119858445107246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92487031301390908245950482) (lf 16443449557) (lf 3162371)) (node (node (lf 10330573028832560988168) (lf 15369715802) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12416639129) (lf 14832853203) (lf 3506487)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 128108608643271) (lf 3309929))) (node (node (node (lf 1812062219) (lf 10469269532) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 62128917192777) (lf 2007157)) (node (node (lf 12013707411) (lf 15369420854) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 119311441649815) (lf 3375377)) (node (node (lf 6107389979) (lf 1876074) (lf 6107389979) (lf 6107389979)) (lf 1414163272303001626) (lf 6510321693) (lf 3260741)) (node (lf 56628540137479) (lf 5973286983) (lf 108807456308923179341512744) (lf 3359091))) (node (node (node (lf 15944059559947) (lf 136349911810076) (lf 15944059559947) (lf 15944059559947)) (lf 26941189365777) (lf 63228026200147) (lf 13872528070710125199416)) (node (node (lf 954862087519248530) (lf 133053390143546) (lf 954862087519248530) (lf 954862087519248530)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3522847)) (node (node (lf 10478020865789331144716) (lf 136355683172466) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4094074909) (lf 12987084341976316444752) (lf 3342675)) (node (lf 3825541159) (lf 7181279307) (lf 59930564976683) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 117657408552976) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 13758980237) (lf 13577380161132188991536)) (node (node (lf 96216999387275) (lf 1335402) (lf 96216999387275) (lf 96216999387275)) (lf 16174686377) (lf 6241820755) (lf 1711438234930479196)) (node (node (lf 963853893275631750) (lf 16644595832) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772813337) (lf 136904298930377) (lf 3178801)) (node (lf 1843353) (lf 1663171) (lf 893029) (lf 3514795))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 1712209) (lf 1666395641519816754)) (node (node (lf 14027202705) (lf 126455514972206) (lf 14027202705) (lf 14027202705)) (lf 133602945179827) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 1269787) (lf 133055537627226) (lf 1269787) (lf 1269787)) (lf 12416622745) (lf 53332555817045) (lf 3391803)) (node (lf 1876137) (lf 47833655336967) (lf 127558852821190) (lf 3457387))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417102) (lf 123709085556881) (lf 7852679221)) (node (node (lf 14161207443) (lf 133053121708086) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 118761685926038) (lf 3424531)) (node (node (lf 102814874558603) (lf 16242221170) (lf 102814874558603) (lf 102814874558603)) (lf 12685107379) (lf 123709890977997) (lf 3342663)) (node (lf 100617059377319) (lf 7047159881) (lf 132506789404873) (lf 3309941))) (node (node (node (lf 95118293049483) (lf 12215148598) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688721) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 3691192343) (lf 14630469699) (lf 3691192343) (lf 3691192343)) (lf 31339772698647) (lf 66526963769417) (lf 3260709)) (node (lf 8117414155484147122316) (lf 12685107373) (lf 12987084341976316444752) (lf 3473751)) (node (lf 7046897705) (lf 7181262859) (lf 1630362445917274154) (lf 3539325)))) (node (node (node (node (lf 873787397950750854) (lf 15369109520) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082649227) (lf 15906611405) (lf 132507057856689)) (node (node (lf 95667176464518) (lf 16241680498) (lf 95667176464518) (lf 95667176464518)) (lf 32439284441139) (lf 5973385237) (lf 1711431637323710524)) (node (node (lf 48929945346069) (lf 15369683030) (lf 48929945346069) (lf 48929945346069)) (lf 66524279136281) (lf 9150593986187708924056) (lf 3277107)) (node (lf 319523) (lf 1646787) (lf 1941733) (lf 3342691))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 6510223433) (lf 16443662547)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 48934106488855) (lf 3416479)) (node (node (lf 6107144219) (lf 126458870415456) (lf 6107144219) (lf 6107144219)) (lf 16711622809) (lf 6241869909) (lf 3522875)) (node (lf 1026919682631073954) (lf 98531217821732469624815622) (lf 1908841) (lf 3285391))) (node (node (node (lf 10403029131) (lf 119857237147676) (lf 10403029131) (lf 10403029131)) (lf 97318524477583) (lf 132506252353681) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 117660227125306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 53332287348821) (lf 3391773)) (node (node (lf 120409073868939) (lf 131956831289446) (lf 120409073868939) (lf 120409073868939)) (lf 12550758555) (lf 123709890928797) (lf 3359055)) (node (lf 100617059360903) (lf 13490512009) (lf 136905372803273) (lf 3408249))) (node (node (node (lf 918820095555379338) (lf 1597603) (lf 918820095555379338) (lf 918820095555379338)) (lf 11216124826914660876304) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 5838659603) (lf 1876035) (lf 5838659603) (lf 5838659603)) (lf 1396146674501730326) (lf 103972048137830297584173128) (lf 3309863)) (node (lf 19193348118) (lf 12685058205) (lf 15101272273) (lf 3277145)) (node (lf 12416589993) (lf 119860392116362) (lf 62129722712109) (lf 3441023)))) (node (node (node (node (lf 4764852231) (lf 133050571571216) (lf 4764852231) (lf 4764852231)) (lf 837765199679471754) (lf 5436432455) (lf 132506990543024)) (node (node (lf 44531361882121) (lf 102266258800686) (lf 44531361882121) (lf 44531361882121)) (lf 63225878470707) (lf 14564368595) (lf 1056865)) (node (node (lf 48932092846089) (lf 133055269191766) (lf 48932092846089) (lf 48932092846089)) (lf 12416639157) (lf 1558296054712647754) (lf 3359031)) (node (lf 1368227) (lf 1745097) (lf 1612345848116297798) (lf 3506535))) (node (node (node (lf 900812294115631238) (lf 10201415704) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 6510223377) (lf 16309313747)) (node (node (lf 5570256915) (lf 117659958689846) (lf 5570256915) (lf 5570256915)) (lf 8929043885775664726162) (lf 1540279456911376406) (lf 3547567)) (node (node (lf 3959644179) (lf 136354475212896) (lf 3959644179) (lf 3959644179)) (lf 33539064487979) (lf 6510321749) (lf 3547567)) (node (lf 56628540153895) (lf 963880284776317062) (lf 66527500755017) (lf 3457393))) (node (node (node (lf 13624270987) (lf 126454307012636) (lf 13624270987) (lf 13624270987)) (lf 96768768688270) (lf 1728595) (lf 1117027413064843444)) (node (node (lf 46731190542357) (lf 15369453626) (lf 46731190542357) (lf 46731190542357)) (lf 12416622741) (lf 66526963769431) (lf 3408159)) (node (node (lf 981886983818403978) (lf 16241279082) (lf 981886983818403978) (lf 981886983818403978)) (lf 4094124085) (lf 1008927827197264028) (lf 3490127)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 3154255887) (lf 14631067738) (lf 3154255887) (lf 3154255887)) (lf 132503030849705) (lf 120410953375891) (lf 1990843)) (node (node (lf 84023517546404981246148614) (lf 15436636262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107859607) (lf 123709622509769) (lf 3309867)) (node (lf 10537345169) (lf 1548465) (lf 106993846205060452603936802) (lf 3490139)) (node (lf 32438747504683) (lf 7315497035) (lf 7584194605) (lf 83572547584016))))) (node (node (node (node (node (lf 1335431) (lf 102264245534736) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 7315496973) (lf 1974385)) (node (node (lf 3154239495) (lf 15435874339) (lf 3154239495) (lf 3154239495)) (lf 16174686381) (lf 8929206032956583854226) (lf 7852630109)) (node (node (lf 118209782145171) (lf 16241279043) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 136904298930389) (lf 3457327)) (node (lf 1843357) (lf 680003) (lf 1876069) (lf 3440993))) (node (node (node (lf 9597689991) (lf 95667712540696) (lf 9597689991) (lf 9597689991)) (lf 7315234859) (lf 183623811153934) (lf 64329148555315)) (node (node (lf 114908697059465) (lf 123156980039726) (lf 114908697059465) (lf 114908697059465)) (lf 92487031319405306755432466) (lf 14564368533) (lf 3187075)) (node (node (lf 10268893333) (lf 126458467762266) (lf 10268893333) (lf 10268893333)) (lf 16711622839) (lf 14698569931) (lf 3522871)) (node (lf 1482915) (lf 1630279) (lf 128108608643239) (lf 3342697))) (node (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 62127843385361) (lf 8121131123)) (node (node (lf 14161191059) (lf 126456051843126) (lf 14161191059) (lf 14161191059)) (lf 3557187605) (lf 118211661586583) (lf 3457297)) (node (node (lf 85232590957988797898440714) (lf 16107044965) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272302936090) (lf 6241820701) (lf 3293509)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 108807751456828358694338600) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 11677319203) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688749) (lf 63228026216531) (lf 13872528070710125068344)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 66526963769429) (lf 3178789)) (node (lf 10478164980977407000588) (lf 4094009373) (lf 1585337444088905816) (lf 3375445)) (node (lf 7046766631) (lf 58829979623499) (lf 58830516477995) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 119856431841296) (lf 1597579) (lf 1597579)) (lf 90068884532266470469812234) (lf 14832771277) (lf 13577380161132188794928)) (node (node (lf 96216999387271) (lf 16107044899) (lf 96216999387271) (lf 96216999387271)) (lf 16174686353) (lf 7852433491) (lf 1711438234930479164)) (node (node (lf 963870386017198226) (lf 119861129461846) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524279136309) (lf 136904298930329) (lf 3211569)) (node (lf 1843345) (lf 1728707) (lf 958565) (lf 3539297))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 6510223437) (lf 1666395641519685682)) (node (node (lf 7674638247921714299016) (lf 11677810734) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816485367955) (lf 1761367) (lf 3293443)) (node (node (lf 1946378259) (lf 136354072559706) (lf 1946378259) (lf 1946378259)) (lf 16711622837) (lf 53332555817037) (lf 3440955)) (node (lf 1482925) (lf 6912925767) (lf 127558852821158) (lf 3539307))) (node (node (node (lf 5033517067) (lf 10469531676) (lf 5033517067) (lf 5033517067)) (lf 1360113478899384334) (lf 132505178579089) (lf 8121131093)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 7852171285) (lf 118761685827734) (lf 3211543)) (node (node (lf 120407060603019) (lf 16643981413) (lf 120407060603019) (lf 120407060603019)) (lf 12685107371) (lf 123709890977949) (lf 3195211)) (node (lf 127005338443943) (lf 14027399367) (lf 132506789404841) (lf 3342709))) (node (node (node (lf 112710479093899) (lf 12482723875) (lf 112710479093899) (lf 112710479093899)) (lf 62125695672337) (lf 102157552558725185994768402) (lf 136905641107641)) (node (node (lf 5838675991) (lf 14631329882) (lf 5838675991) (lf 5838675991)) (lf 30239992635415) (lf 53332287234073) (lf 3309861)) (node (lf 1812127759) (lf 12685107357) (lf 123709890961617) (lf 3490135)) (node (lf 11879653543) (lf 58829979607051) (lf 1630361895557480490) (lf 3359103)))) (node (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 837765199746654370) (lf 14832738445) (lf 132506789224625)) (node (node (lf 95667109314694) (lf 16643981347) (lf 95667109314694) (lf 95667109314694)) (lf 63225610018867) (lf 7852499029) (lf 3129472)) (node (node (lf 31337759301641) (lf 126458199326806) (lf 31337759301641) (lf 31337759301641)) (lf 66524279119897) (lf 1794139) (lf 3309875)) (node (lf 352291) (lf 1679555) (lf 2007269) (lf 3408231))) (node (node (node (lf 13745036271623) (lf 10201374744) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 7583965257) (lf 16443662515)) (node (node (lf 3422740499) (lf 102266795671606) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 47834326425623) (lf 3449251)) (node (node (lf 32437539397651) (lf 15033253984) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 6241869901) (lf 3244349)) (node (lf 1368103) (lf 127008023060679) (lf 66528037642343) (lf 3375473))) (node (node (node (lf 11476770955) (lf 123155772080156) (lf 11476770955) (lf 11476770955)) (lf 792729753094504590) (lf 1080987069898653896) (lf 136905641320629)) (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 12148170901) (lf 66526426882133) (lf 3490077)) (node (node (lf 837755303000948874) (lf 133056342933606) (lf 837755303000948874) (lf 837755303000948874)) (lf 846779546229620890) (lf 123709890863261) (lf 3408207)) (node (lf 127005875364007) (lf 14564335817) (lf 136905372803241) (lf 3424633))) (node (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 11879702701) (lf 133605092925651) (lf 136905573990584)) (node (node (lf 3691175943) (lf 1597541) (lf 3691175943) (lf 3691175943)) (lf 1396146124410372118) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 19193348110) (lf 12684992669) (lf 123709823844560) (lf 3359067)) (node (lf 15637815465) (lf 1679437) (lf 7315742797) (lf 3473791)))) (node (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 5436432399) (lf 132506722107568)) (node (node (lf 44533509398537) (lf 11677491246) (lf 44533509398537) (lf 44533509398537)) (lf 63225610002451) (lf 14832804051) (lf 8658034801)) (node (node (lf 10330428896601853558792) (lf 136353804124246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101717107974297) (lf 1558296054712647706) (lf 3408183)) (node (lf 1400995) (lf 1876169) (lf 1612345848116297766) (lf 3539303))) (node (node (node (lf 900812294652502150) (lf 131951596797976) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 7583965201) (lf 16309313715)) (node (node (lf 5570453523) (lf 119858981978166) (lf 5570453523) (lf 5570453523)) (lf 8929061900174174208146) (lf 1540278906820018198) (lf 3383707)) (node (node (lf 6107127827) (lf 15435874405) (lf 6107127827) (lf 6107127827)) (lf 33539064422427) (lf 53332555767837) (lf 3178821)) (node (lf 30239724199943) (lf 1035937878814244998) (lf 66527500754985) (lf 3482023))) (node (node (node (lf 11476885643) (lf 10469851164) (lf 11476885643) (lf 11476885643)) (lf 96768768655502) (lf 50033618231379) (lf 2039929)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 53332287348761) (lf 3440927)) (node (node (lf 981886983751221386) (lf 16643981418) (lf 981886983751221386) (lf 981886983751221386)) (lf 33539064438813) (lf 995415378645057692) (lf 3539279)) (node (lf 8486285992611741450374) (lf 14564270217) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 139279) (lf 15033172003) (lf 139279) (lf 139279)) (lf 11879702673) (lf 133605092909203) (lf 1794235)) (node (node (lf 100615582834835) (lf 868419) (lf 100615582834835) (lf 100615582834835)) (lf 100617327796375) (lf 136904298930391) (lf 3326251)) (node (lf 1286297) (lf 1515697) (lf 106994141352965631956762658) (lf 3539291)) (node (lf 58827026571307) (lf 6241787981) (lf 110016382146554406048989228) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229a4b3c47b0991 0x16724b4c81104da 0x167a4b5c3830712 0xe924b6c1950336) (w 0x1fc436d496f87ae 0x24d42db893c8db7 0x25ce278883a92e3 0x258c49c84f1107d)) (q (w 0x25de0a2817492eb 0x25e63cc87d90dbd 0x25ce4ac89731269 0x1eea4bdc7d90fad) (w 0x23624bec7d70fb2 0x1fc4380497f828a 0x1f5c3ec87868e03 0x198a3ebc56b0f0f))) (q (q (w 0x51446f49818b6e 0x1b6c3c14983924e 0x1a5a4c3c179130b 0x1f4a35fc6bf0fde) (w 0x1fc43f749898fe2 0x263634b87831317 0x1fc4395498f8ad6 0x205a4c8c7830e57)) (q (w 0x1e6a4c9c9550892 0x265e2d189958d72 0x1a5c4c5c98b0fa5 0x1c764c4871c9333) (w 0x1b924c4c1f30bbd 0x1e3436446e58d7a 0x266e0e0824a8d93 0x1a5a4cec7010f6d)))) (q (q (q (w 0x1b8c35d899f8ff2 0x1a5c35e87fa9343 0x1c1c3df86e09347 0x269e0738304934b) (w 0x232a4d4c14502ed 0x9324d5c95503a6 0x1f7c38949ad840a 0x1c4e0d282a50dce)) (q (w 0x26be1e985a90bb9 0x1a3a4d8c2df0cb9 0x26ce34c865106ba 0x26d630f84110c35) (w 0x26de13585c30c19 0x26e61e783d7099d 0x26ee01a83b703bd 0x16dc334897d0c19))) (q (q (w 0x5da4dec6990be6 0x3b40bc49bf934a 0x270e16982b89383 0x19e24e2c1d70b5d) (w 0x1f9c3c249c78a0a 0x21e400a49c98fca 0x1e343c549cb91d6 0x273e3df875a939b)) (q (w 0x274634b84290fee 0x1c823aec78d0eb9 0x26142b447218d6e 0x52c0a7801493a7) (w 0x1dde3f8877693ab 0x1f9c39649d78f06 0x235a4edc6dd13b3 0x2756469887113aa))))) (q (q (q (q (w 0x21f6477887d0029 0x27540a88149029a 0x27563bb87e282a3 0x220644088f30029) (w 0x21c646988710029 0x1bc41c986b30e91 0x1fd63fa869693bb 0x9624d1c9a30e4d)) (q (w 0x1c1a4efc28103ae 0x2c0ad49e18d72 0x1c7417a415b82ba 0x278e35d872482bb) (w 0x1daa4f2c6e305ea 0x12f436f876b8fb2 0x1da63f8876893cf 0x1f0a4f4c7210dbd))) (q (q (w 0xbda4f5c6110d7a 0x278e14e86e313c6 0x21b645d886d0029 0x1a5c38387bf0fed) (w 0x1c2a4f7c24f13db 0x84c12e49f18d7a 0x27d60eb830893e7 0x230445e84dd119d)) (q (w 0x1da63b4878293ef 0x1b8a4fcc7e70fc9 0x141433b46bb8d76 0x27f60f981b493f7) (w 0x6d24ffc9e702e5 0xe4a43cc91510f2 0x1acc3784a018e7e 0x195c4fe46b3834a)))) (q (q (q (w 0x67433b86790b2e 0x93c38087828de3 0x6740d0830893fb 0xe2c1c784d09407) (w 0x281e1408380940b 0xd1438fc9d90e3d 0x1d563f887549413 0x1f9c3bc4a0b8f06)) (q (w 0x283e3cc85a0941b 0x1a644b182811169 0x273c3704a118d36 0x283a50ac4291427) (w 0x172c48b46b78d6e 0x1a6449e4a0f9236 0x1a6c41f4a178d3a 0x286e27f86789433))) (q (q (w 0x1c1c35c86e102f1 0x28764f381788e0f 0x56c0314a1f9146 0x16ca031c4090a9a) (w 0x520adc38b0722 0x52204c8691142 0x24da434ca051406 0xb5c0724a038af6)) (q (w 0x215c09a892081cb 0x288e383824e9443 0x17720efc19d03bd 0x289630e861b07b2) (w 0x289e16c8637057d 0x28a60e6827b04bd 0x28ae46f813310b9 0x1b8c3fcc78d0ff1)))))) (q (q (q (q (q (w 0x28b64d081788dc7 0x28be2c985970ce9 0x28c61eb83dd0c3d 0x22d2519c6b90f79) (w 0x248251ac8a309ba 0xd1a51bc8570a76 0xce251cc363040a 0x1f2251dc1a9035e)) (q (w 0x1fc43e247c98fb2 0x28f62f8861a8f8b 0x187c30d84110c09 0x132a51fc1ad03f2) (w 0x1812265c38b071e 0x27e43ea4a418b2a 0x290e3ef86a48fab 0x29160d280010dce))) (q (q (w 0x1f1a523c1ff040e 0x8141284a498fce 0x1f1c3f387969497 0x1f1e1ac868e8f2f) (w 0x1a9635386a50001 0x18ba353c9f90f71 0x1c7c17b47b98c8e 0x293614e871f8686)) (q (w 0x1c7617a871d0cd1 0x1c0a527c22f0435 0xe02528c72d0fce 0x6ac529c28d06f2) (w 0x81445a4a558352 0x1af439a4a5791ce 0x1cd61b188548d7b 0x168a52cc3630d21)))) (q (q (q (w 0x1cac3f14a5b8382 0x1ae635c872294bb 0x1eb23c3c7870cd1 0x8dc12e47ad8f7e) (w 0x1ae43cd4a5f8462 0x1e6e14e83448d73 0xe023d4c7e70f51 0x1cb41a34a618646)) (q (w 0xd0a35ac6b506b2 0x26741264a638d7a 0x29962f88618933b 0x1cfc3b0c7df0ec1) (w 0x29a62da859c94cf 0xc12535c5f30d25 0x17cc3074a6d8526 0x1e663ec879894df))) (q (q (w 0x1992538c54d0749 0xd4268415d82ba 0x7dc2ee4a738062 0xe9253ac6190c3a) (w 0xa4c1844a778a1a 0x19e416f865a94f3 0x152c5384a7b8ce6 0x29f6272866694e3)) (q (w 0x1ae62d086b905e9 0x29fe2da86450ce5 0x176a540c5b50cf1 0x2a0e339867703f2) (w 0x932542c7ad0bd9 0x2a263988a8793c2 0x77a385c9eb0e15 0xc244f5c30503e2))))) (q (q (q (q (w 0x20bc41280149517 0x4521873e904b 0xec01b873f8726 0x48c09280dd01b2) (w 0xa5414d8a449487 0x2a3e170865c951b 0x29ea548c4510749 0xc22549c6730b2e)) (q (w 0x16d433a4a95856a 0x2a5e17a859f0616 0x214a4eec9dd0349 0x160a54cc90f0276) (w 0xf441de45838b22 0x156c1d0855c9537 0x1576224856a8ab7 0x19da3e0c78d0f81))) (q (q (w 0x201254ec67303f2 0x97254fc89b00fa 0x26142b34aa184fe 0x5d2552c1751547) (w 0xd8c1a34aa781de 0xaae15583049553 0x199a555c7e70db9 0x191c333c6971316)) (q (w 0x2ab64c685669317 0x1474557ca0d0fe5 0x1a742988ab18d2e 0xf8c1f5873e9567) (w 0xf641e785b0956b 0x2ae64ed8346956f 0x133255dc133154e 0x27a40bc4abd89fe)))) (q (q (q (w 0x1812560c2f3157f 0xd043184605882a 0x282c2b24ac38bde 0x17a2562c43b084e) (w 0xf5401f4ac78be6 0x172c30f40298052 0x12f43b4856a87ab 0x1de655587788ed3)) (q (w 0x2aae0a2852112ee 0x2b26234845f0e7d 0x1efc565c7f70d2d 0x2b3e2da861e959b) (w 0x2a4253bc50714ed 0x4d42904a918896 0x8ec3024ad187d2 0xe92569c61f0c32))) (q (q (w 0x2b56518861b0c02 0x19a256bc13302e9 0x1f5e2db84f10fae 0x159a56cc5310a41) (w 0x5da56dc51f13ae 0x22c371c6970dc6 0x1e2e3e0878a95bb 0x11162dc84450c15)) (q (w 0xbca3e0c43b0ad1 0x2b343ad49a39346 0x5d2570c42b15bf 0x2b9609a8ae39342) (w 0x28b24f4c9e905e5 0x10ec3054ae780fe 0x279e4f3817495d3 0x159a575c4350ad5))))))) (q (q (q (q (q (q (w 0x14ac5564aed89e2 0x2bc60f781de95df 0x1f9c579c7f30d2d 0x1a3c57bc7e515eb) (w 0x1a5c3fc876e95f3 0x2ab257dc4bd0ff3 0x14c45564afd8a8a 0x1f943f387f295ff)) (q (w 0x1fce57b868c8fcb 0x2bea3a4c7490725 0x184c3394b0181f6 0x1dbe3c6876e9607) (w 0x1f9634b87e50d25 0x1fea582c42d0849 0x2c1e34b83490d7a 0x1c9a584c3bf0991))) (q (q (w 0xc544d147278e7a 0xd8c3f24b0b81e2 0x132401984cc961b 0x2c461b18344961f) (w 0x2c22589c72705ed 0x26140bb4b09961e 0x2c561948678930b 0x182c3decacd0f79)) (q (w 0x2c5e27f8a82959b 0x228a58cc4ff0aed 0x26644c04b1b899a 0xc1401881de963b) (w 0xebc25c4b1f8606 0x2c8e07d81749643 0x2c9620a84110aed 0x1672593c9990cd1)))) (q (q (q (w 0x1dac25d4b298b6e 0x2cb606683049657 0x174c2d781f10cf1 0x2cc60e985ae965f) (w 0x1a323a1c7430725 0xef2599c60b0d4e 0x2cd62d685af006a 0x26262d689890b65)) (q (w 0xd1c396caf50e59 0x2cde2e5867295eb 0x159259cc327060d 0x1e0c2b44b3b931a) (w 0x2cfe27f8b08967b 0x2cf25a0c1450691 0x1fbe34b87ef0fe2 0x7cc2ed47f18a62))) (q (q (w 0x200a5a2c6791687 0x200a5a3c43f030a 0x3bc4134b4980fe 0x134c28784bd1697) (w 0x2d3e0a28520969b 0x17223a3c7470725 0x2d462ce85a303ce 0x1fc2138a0b0ad1)) (q (w 0x1efc370817696a7 0x1fc2148b558eb6 0x299e533839296af 0xbca3bec78d0ef9) (w 0x2c744584b5981f6 0x6344134b5b915a 0x2c225aecb5b09ca 0x1cb41a24b5f89f2))))) (q (q (q (q (w 0x2d8e1ac838096c3 0x147a5b2cadf0849 0x1092557c697155e 0x172c30c4b67875e) (w 0x2dae0c7880296d3 0x4d45b6c07f02ed 0x1d6c1d3842896df 0x1fdc07387bf099e)) (q (w 0x1d6e03f8697145a 0x3923fbc3270ced 0x68c2c140e5818a 0xafe0d082be8b07) (w 0x120a0eec19d03b9 0x165c32d4483871e 0x16160d185848cb7 0xaf21dec38b0779))) (q (q (w 0xe3c24342bd8342 0x85e0cf8216890f 0x86210dc19f0435 0xe3c2404219833e) (w 0x12161c784848903 0x26ba0f0c19d03c1 0xe2c1df49af8b26 0xaee0d082ba877f)) (q (w 0x26c215cc1a10571 0x165c32e49b18b2e 0x8760cf821c8cbb 0xfd21f9c38d07e5) (w 0x164c2ed438d871a 0x176e2c985de87eb 0x17722efc5950c05 0x6844e145dd8b26)))) (q (q (q (w 0x270e0d08a268c07 0x2a6a513c19f149d 0x12a45474a4f8716 0x8360cb820c951f) (w 0x26024ddc19d1375 0x162c2e249818d3e 0xed61c183b48b8b 0x83a1f8c38507e1)) (q (w 0x162c2e3420f832e 0x17262c585c88b8f 0xa9a329c58f0ca5 0x66415242a78332) (w 0xa8e0cc82a2854b 0x17fa0e3c195038d 0xe1c23945ff8b1a 0x11be1c3846e88e7))) (q (q (w 0x82a238c38708e1 0x6540e5420b832e 0x7260ca81c88397 0x15f22bfc19b0afd) (w 0x66c2c0457d8336 0x26de34f89b68b03 0x1c4a2aec6a30ab9 0x1a8c56247138332)) (q (w 0x18e2ab80629537 0x2ad2523c197148d 0xe1c5644ab5870a 0x1f5e35087d6958b) (w 0x2357c6af0001 0x1aa400046b18d62 0x1aae35580008d53 0x92000c6ad0001)))))) (q (q (q (q (q (w 0x1b0c02840258d82 0x30636680c080a3 0x692356c6e70349 0x1bac0d246c18dd2) (w 0x1b3637681a48d87 0xb420d2c6ef0349 0x1d041c942d18e36 0xe4e3a283928dcf)) (q (w 0x1a5a24dc7670935 0x1f9c36a46978ff6 0x1463f380508dab 0x92368c7d90da1) (w 0x1f6406040258fb2 0x1b1e3df86c68183 0x1b2a36bc78d0dad 0x1cf436c46cb8e7a))) (q (q (w 0xb4639e82d08db3 0x1be2374c7df0f21 0x1f843a746eb8fbe 0x1aa63f086a88ddb) (w 0x1b9a360c7e10d81 0x1f4435546e78fc2 0x1b0e3e886c28d57 0x1ec2377c7d10e85)) (q (w 0x1ed400046f98f6a 0x1b363da86cc8003 0x1aba1c9c7b50725 0x1e043a346af8f02) (w 0x1bde39d86f68e37 0x1c6237fc73b0dfd 0x1cec39c47198e76 0x1ac639d86b08e73)))) (q (q (q (w 0x520cec19d0029 0x68c00a41a7834e 0x64e0c980148347 0x520cfc19f0029) (w 0x221400a41a18342 0x1cf644480148e77 0x523a0c8950029 0x211c00a47439122)) (q (w 0x1d1e44c80148e8b 0x523a7c88d0029 0x1c0da40159002 0x3600681b4800f) (w 0x6d2008c0110369 0xe242bf41b590ea 0x15f61c4857c8aff 0x15fa2c0c3890b01))) (q (q (w 0x16242be457f8b12 0x16062c485808afb 0x16123b3c3910b05 0x7cc4d745858b22) (w 0x1e362cb8a8e8f03 0x64a0d1c3910345 0x23dc39d419390e6 0x6d647c81b48e77)) (q (w 0x1d0239ec8fd0e79 0x24143a147419212 0x1d1642887448e87 0x1d3a3a3c90d0e8d) (w 0x202c00a474f9202 0x18e20b8062802b 0x1fc220bc69d15fd 0x135c38d47918d3a))))) (q (q (q (q (w 0xb9400847b189c2 0x12fc0b7842a8f6b 0x28343b589cf0a46 0x1efe57987f51596) (w 0x273c3e8c3e916cd 0x17cc30547d99596 0x1f8645785b70fbf 0x212409d836316c1)) (q (w 0x2a9a3f3c2930aaa 0x209c0c388490276 0x1f8421685770a12 0x1fee21687d08fc3) (w 0x8ec0d485dd0c3d 0x1fec400ca751482 0x28cc35d87e11162 0x1f9c565899f139e))) (q (q (w 0x228445583a5116a 0x228c44e88af114a 0x4ec58847e1915a 0x15dc2aa88490fcf) (w 0x2bcc4e789d90ff6 0x228c3f085071596 0x228445583a5115a 0x227414988af114a)) (q (w 0x190c45583a516be 0x1f8645085830cfa 0x4ec1b18a0905e5 0x1554451884901e2) (w 0x31406584ad099a 0xc2c44d8603104e 0x141c33b8327066a 0x22743f08699116a)))) (q (q (q (w 0x160c321867d0526 0x229445088ab074a 0x2b2c4e787fa8fc3 0x1a6445688a51146) (w 0x12a445a8b090aee 0xe943f084a50caa 0x1f8645788a11156 0x14ec405c1871091)) (q (w 0x1d5c1f48a0d0a3a 0x229445685770ff6 0x127424f845d115e 0xe943f084771146) (w 0x1d5e33d88a11156 0x1f8600680070341 0x6044138145154d 0x27643f3880a8ff7))) (q (q (w 0x19f4149889d15e6 0x229445085830c86 0x5141f485228b07 0x22bc4cf877d108f) (w 0x160c33e889d08ba 0xdfc30e4583914a 0x112c2bb8851882a 0x21d64558a830cee)) (q (w 0x2ac2442ca0d15e5 0x105430e488987d2 0x1a6443a88b4911b 0x2aaa43ac7570b06) (w 0x14ec077889187d2 0x19f444e81871092 0x13fc28788a3104e 0x160c34c88b510ea)))))))) (q (q (q (q (q (q (q (w 0x27722c1c8af114a 0x8940f488758792 0x18343328663092a 0x5a40b583470c16) (w 0x1b6435e8a3312f6 0x1a443f687eb0fd2 0xd8c09d85b70be6 0x103c56988491162)) (q (w 0x22a4455852b0aae 0x22bc1fb8867113e 0x2c245ae88a2892b 0x177424a85770896) (w 0x197444e81ab0582 0xe8445688a10cfa 0x125645a86450eae 0x2d6a3f6c44b16b5))) (q (q (w 0x16fc4ee489589a6 0xd8429a88998b7a 0x1f4c347868d0cc6 0x17c457986bf13f2) (w 0xb043f6889514ea 0x134c33e865d113a 0x22a445588b5092a 0xe844568867113e)) (q (w 0x1914452875707ee 0x1f6445144958b06 0x1f662bb842d1612 0xd8c3f6caf70d21) (w 0x1f6429585571092 0x22943ab88ad1142 0x22742c18645115e 0x14ec52c47d98cfa)))) (q (q (q (w 0x1f8c35d87fb1092 0x13fc45186bf133e 0x125433e889d0fb2 0x12562c18645114a) (w 0x1f6600280cd1515 0x12523fdc7bd0c1d 0xc1224ac5830c6a 0x1a6445a48958986)) (q (w 0x2a9c0738b1a935f 0x179434a4a0995ae 0x28344fc83470a42 0x28244134a5993b2) (w 0x296436e8571031a 0x155c424813b06c6 0x227432288af0a56 0xd8c52c86dc9413))) (q (q (w 0x21240a28aa70a76 0x228c0c68187104e 0x19f444e8a091632 0x26bc34d88b10896) (w 0x1d5e3228757115e 0x1d5a504c77902ed 0x22942c184950c6a 0x1a6c45844958cf6)) (q (w 0x4d459145838896 0x2a3e5aa842a8eaf 0x200c424807f026a 0x2b42558c18f030e) (w 0x2902564c99f0efa 0x2bfe30c861f0476 0x22c456387ad1595 0xe9c5b24b11915e))))) (q (q (q (q (w 0x22142904b1b8992 0x1554424813b16b7 0x2d761f4889d0a56 0x4ec34989d50a41) (w 0x26224eac3630a76 0x1d742bc8425074e 0x2d9e455899f1622 0x209c29d80ef1555)) (q (w 0x228c0c3818d1092 0x2dce32a8b3696e3 0x10b45b884771635 0xea439f4b1b8aee) (w 0x2d242134b758762 0x2dc25a4c42d08aa 0xfa45ae8b1b09f2 0x228445583a5115e))) (q (q (w 0x19ec452867d113a 0x2d7629d8ad09637 0x2b225a3cb471091 0x3342414b778a76) (w 0x2dee56f842696f3 0x3400880070811 0x1d7403f842696fb 0x1134401899f07d2)) (q (w 0x109a226c8af085a 0x2dfe03f8b5596aa 0x2d5603f843f16a9 0x209c4248135154d) (w 0x22ba5c0c18d030e 0x14ac5ad8b8387d2 0x22742ab88490276 0x2d9a5adcb1b0cfa)))) (q (q (q (w 0x1254216844b07d2 0x29b25b3c8af1636 0x226c30e834506fe 0x39c07688b10d7a) (w 0x2aac2f885f30efe 0x14ec1b189d50a42 0x209c0c38849028a 0x15dc5c18b710a02)) (q (w 0x22744578b5b16ce 0x113458d489b8cfa 0x29b62e58ad2889b 0x212445885f313a9) (w 0x22bc455855714da 0x275458c8b7093ab 0x227444d844d1706 0x113658d84950cfa))) (q (q (w 0x226e36f84e51655 0x1fea4eac30b16c5 0x7bc18147fb8be6 0x2cae4d08aa69637) (w 0x11345adc67b1149 0x2d8e1dd84d0889b 0x22d45b3c50716e5 0xe9434d86991162)) (q (w 0x113424a88ab1142 0x1a6453688b496e3 0x1254455869b1162 0x2e162268b710b06) (w 0x19d436e864514b1 0x2e040a2853b06c6 0x26d4451884906fe 0x22d42e584ff030e)))))) (q (q (q (q (q (w 0x229434d86991162 0x19f433d8577113a 0x11345b88583170a 0x2ad2226c8af092a) (w 0x147c290858388da 0xcbc1998b7c94b3 0x1de428f4b859156 0x6344138135154e)) (q (w 0x2e265068b5c970f 0x22ba5c5c9cf0855 0x22942aa884916ee 0x228445583a50a96) (w 0x2dae21f8b6a96ef 0xe025c6c2930c5d 0x39c2674b8f8616 0x2e4e59a88ac9723))) (q (q (w 0x119c5c080ef1135 0x277244dc18d104e 0x26cc2e085c30452 0x1f8c305860f0d1e) (w 0xb40ce4b958f6e 0x269e14989a6972f 0x3bc4cf876f0975 0x2ad25ccc82709a6)) (q (w 0x1e925cdc3b10752 0x4d43714b9d8e36 0x21245d0c07f173f 0x17fc38d87b29747) (w 0x2e8e0c38ba28f67 0x12e42f487ad0ed9 0x119c1f483af0af6 0x2e9e22d8576974b)))) (q (q (q (w 0x27fa5d4c4751611 0x2d224ffc3af00fe 0x2eae5b686e1139e 0x2d225d6c9a116d9) (w 0x200a5a4c99f0eba 0x2d925d5c4551756 0x1d6c4014b6587d2 0x228c2bb842d031e)) (q (w 0x22cc5bb88b51136 0x4cc5b64baf889a 0x61c40188491763 0x2ed63728bb3831e) (w 0x19fc44e8bb78d2e 0x2ebe5d78bb9914a 0x2eee2fe85fb13b9 0x2124595c1331655))) (q (q (w 0x229433f889d030e 0x142445188271136 0x22ac1d28baf09f2 0x113445988b51142) (w 0x226e1d789d08a13 0x116a4e8c0ef1459 0x141c5bb8577031e 0x142445088ab074a)) (q (w 0x2ef62e58b34975f 0x13325dfc45d0999 0xfa45a44bc185fa 0x141c2bb8baf115e) (w 0x2ddc45088ab074a 0x147a284cbb90a12 0x1f625a4c1350a76 0x2dbc40147d981a6))))) (q (q (q (q (w 0x202c34b818f0dca 0xe9c268480b914a 0x2dde01784d096df 0x2df25d7c74b0769) (w 0x299c2384b7d9156 0x2f0e00e83b49773 0x2cea5e2c0890e7d 0x7b42e24b3b8876)) (q (w 0x2df25e3c6670cc6 0xfa45a742898512 0x18440f486649793 0x16dc2be4bcb8b86) (w 0xb14165862d0cca 0x1c6c3c98bcb034a 0x1a3434885fd0bf6 0x27e451984ed09ce))) (q (q (w 0x2b2c59d87c912f6 0x10ec32387f515e6 0x2f3e2f9868c979b 0x27e42988647179a) (w 0x227c43388b515e6 0x11742644bcd9152 0x121a5e8c51d074e 0x2f4e26784c9019a)) (q (w 0x2b8c0bb801914b1 0x200c0be8849026a 0x219c4548569087a 0xedc2e685ac97ab) (w 0x13c45ea882697af 0x1df435d84ed09ce 0x2f5645a899f139a 0x1a345ecc5b514c9)))) (q (q (q (w 0x1fd44bd86470cc6 0x15942168af313f2 0x22d45ea899f139a 0x2f362988bcd1162) (w 0x1fba5eac3b70b59 0x1d8c2384bdb8876 0x10bc2908393027e 0x222457987ef141a)) (q (w 0x22bc44f88a907d2 0x2f3427684dd09ce 0xf6430d4bcd916a 0x2f0c2124bdd8c3a) (w 0x10742ce4bc3884e 0x2f86147861e97bf 0x10aa5e6cbcd1559 0x2f8e1d884bd0032))) (q (q (w 0x2d2a5e6c5311799 0x12f42a2884902fe 0x2d2e1d787f50ed6 0x2f961ff83fb0849) (w 0x109402480190d61 0x2d2c4514be78852 0x2e42394b4b946a 0x1d925f4c4b9097a)) (q (w 0x12f405c847317ce 0x2d6c4594beb8972 0x2fbe20583f297db 0x2fc63fa897b178d) (w 0x2fc25f9c67b1165 0x2bac5f8c6e70f46 0x2fb42a08bf58c8e 0x2f3445a889f1152))))))) (q (q (q (q (q (q (w 0x27345a58607146a 0x1a3a5a5c53d133e 0x6942fe860f0452 0x1e4c2be862d0586) (w 0x2f2c33185c10e36 0x25ec3e486471316 0x28cc57989f90fea 0x1a1c3314bed9596)) (q (w 0x8a41b44bf78c16 0x262c3478b950596 0x26cc1054b958c8e 0xfb411081a517f3) (w 0x2e542bf8b110bd6 0x22a445785f30c1e 0x1ea435f8867113e 0x2b2c5198af313f2))) (q (q (w 0x1cdc2db87931162 0x1704377871b0df6 0x150429e8bf70b86 0x25ec44f88a90a8a) (w 0x10ec5658a330fea 0x22d451a8b4b1162 0x18ac05f846e946b 0x53c2044b4b8c5a)) (q (w 0x227c4548bf497ef 0x1664303899f139a 0x2f3445288b517e6 0x200a5f9c53d0a82) (w 0x1514424843d0306 0x109402483f097eb 0x166c2bd8bfb8852 0x1d443b08bf51696)))) (q (q (q (w 0x198c2de86ef1402 0x1f2444f88a90c8e 0x267c3ae87f512f6 0x2fc42cdc53d0a82) (w 0x227c45484350876 0x2fc6323853d0a82 0x22d45f9859b1159 0x28d433d88b3095e)) (q (w 0x183a2cdcbcd114a 0x1bbc2f98737172a 0x22c44c085c117da 0x191c3318bf10b36) (w 0x150429e867b1166 0x219c44f88a90a8a 0x12bc5e688a5116a 0x1fd44bd86bf146a))) (q (q (w 0x2b2c5198af313f2 0x1cde0848b628b37 0x209c2a2817f1091 0x166e45a859b09e2) (w 0x28d620283fb0bd1 0x18725b1c59b1559 0x10b421e8803051e 0x1d845a585e11786)) (q (w 0x17dc3738a010e96 0x27e43ae868d0be2 0x1fd4579899f0f92 0x227c4548599115e) (w 0x191c27384dd09da 0x299c5a545e19166 0x1a34457857b0bee 0x1fd457987c913f2))))) (q (q (q (q (w 0x22cc32385e1115a 0x1374276889f1152 0x22942cd867b09ce 0x178645a8b63179a) (w 0x22bc533c647179d 0x22c457989f91166 0x19ec45a859b0bc2 0x4aa2cdcbcd114a)) (q (w 0xf4c2d740e581ca 0x21439f45e18b66 0x2e561dd84ce96c7 0x5d25e1c2d50579) (w 0x2edc4534bcd93a6 0x2ede33f889d0b36 0x15dc228844b0a11 0xe741e78bd297db))) (q (q (w 0xe6c2e68afe97e3 0x2fd60738bbe97e7 0x22925fec45d0c5d 0x63c4018bb71746) (w 0x2ff22cdc59b114e 0x61c2af4ba38526 0x1b745068b48976f 0x300615a830297ff)) (q (w 0x109a601c08502f5 0x15441d24c059426 0x2e742e345518aa6 0x7ac1e6853d0a82) (w 0x182c30785690ad6 0x2b2c4cf8a33139a 0x2e7619383808aa7 0x14a2603c6870bd1)))) (q (q (q (w 0xe842058a7b0982 0x2fcc30c8aff166a 0x13062c285cb0b5a 0x15a4604c9c90d25) (w 0x772605c54506c6 0x30362d785ad006a 0xc2418382d3057d 0x10ec53688b0981f)) (q (w 0x133a608c8ab085a 0x19da609c3b70a06 0xa2422c4c1589a6 0x305e30d861903ea) (w 0x306623580f5097d 0x2d8a60dc5d50749 0x10ac2308435085e 0x2f8c60c84b9084a))) (q (q (w 0x13ec1d244b9875e 0x17445ea4b638a06 0x2f8e0848b9497ab 0x30762d683d11669) (w 0x142e288850b0749 0x10ac26a80851789 0x10d41d78c190972 0x134c55644b9885e)) (q (w 0x2f162548a7a8a23 0x25ba60fc5cb166e 0x29ea4b7c4a3081e 0x19da610c39d0baa) (w 0xcd433c4c238cb6 0x303423a8bc0984b 0x29ec59a86790b5e 0x2f062e58c21165e)))))) (q (q (q (q (q (w 0x197c44f88a90aa5 0x4640bc4c278b32 0x16a41834c29814a 0x309e2f98c269857) (w 0x22845e088b10876 0x2fda616c59b1156 0x212421684c10296 0x2ab43c185450ad6)) (q (w 0x16b41dd88ab0d7e 0x166c45085850b96 0x134c2cd85cb183a 0x22bc4508585185a) (w 0x10ec2f985528983 0x22a42cc84c11162 0x22bc2cd865f113e 0x2ec04286a48983))) (q (q (w 0x1a3a2a9ca2d15c6 0x18b42f885eb067a 0xe8432c8645182e 0x22cc53d86730cf2) (w 0x2b0a19ec8ab1842 0x15ec5168ae30846 0x2bcc3d487f50f92 0x1324267845d01ce)) (q (w 0x16741d383af1146 0x19fc44e833d0b6a 0x1afc3f1857b0b36 0x1ea43fa87c90f32) (w 0x229c26088ad15e6 0x18b219ec8af1166 0x1acc105864d0532 0x2b0e43388a90dfe)))) (q (q (q (w 0x1d2429e864b0d19 0x183c11085bb1586 0xf9422285eb0c16 0x2c4421d85f307da) (w 0x15ec44f88a91162 0x1f2435f87e30f6e 0x22bc57987a90fea 0x10746038b4a9587)) (q (w 0x1e943b08b51075e 0x10bc29e871b1402 0x15ec2b58aad086a 0x1f243cc86bf0f06) (w 0x134c57987a90fea 0x22b45618607067a 0x197c44f88a90982 0x229c45288b30b36))) (q (q (w 0x12e4212433d915e 0x12e61d7876f0eba 0x7c0e386af0de9 0x2c0425e83ed03ce) (w 0x12e42ce85a31832 0x219c44f88a9075e 0x22c20e3c76f0af6 0x22ac6088bc1184e)) (q (w 0x22bc45085850b36 0x1c6c3d28b508983 0x71c1f284db09aa 0x227c45483af0972) (w 0x154a0e3c57b10ce 0xe9c1d984cf01ce 0xfdc21a859d1402 0xe942b4864b0b6a))))) (q (q (q (q (w 0x127c315863114f6 0x228c6108b0908ba 0x1e0c3cc87c9038e 0x1afc4cf87f50c0e) (w 0x1304456857b1586 0x227c45488ab1142 0x22cc2cd865f10ce 0x14ac288852b115e)) (q (w 0x71e45388a5067a 0x16d42ea860b1161 0xe741ec8a7a867b 0x182c5da87c28973) (w 0x14241d08a7b0b6a 0x17cc33f84b9113a 0x15dc458842d115e 0x71c2cd88ab17da))) (q (q (w 0x17cc19e44c1914a 0x29ec61088b116d6 0x142435f87b7115e 0x2294260854b0a9a) (w 0xcf6455859b038e 0x13063fa87c90c55 0x50460145118af6 0x11842358a010d4a)) (q (w 0x2d3425d83b10752 0x22a433f889d01de 0xfdc2698867113e 0x1dbc35d850f104e) (w 0x22844558a77133e 0xcf427f88a3114a 0x71e45981c70b36 0x28cc3468a7f0c15)))) (q (q (q (w 0xcf63c289f90f12 0x2b8a2a9c2e10cb5 0x10ec3f84a7f825a 0x1422561c8b10fe3) (w 0x196a284c39d0742 0x2cca5a6c3f50356 0x2c4421d85f30c4a 0x14c444483e91162)) (q (w 0x2dae45788b3038e 0xeac02585f70e7d 0x16742f785e90766 0x2dac2e588ad0af6) (w 0x1df43cc87a915b2 0x1fd4579846508da 0x227c4548889133e 0xfa4459859b10ce))) (q (q (w 0x16d40e38531115e 0x17cc60b88b096d7 0x191432c868d0be2 0x19cc33c839d0742) (w 0x22ac35f87e314f6 0x71c29888af0b36 0x2d1a5b5c8a716d6 0x18943464b478a76)) (q (w 0x1f8c3058b471112 0x22cc35f8b110f6e 0x17cc5b581c707d2 0x16d42e588af1162) (w 0x14242cd88ab14f6 0x2f4c451462596d6 0x2a4a588c3a7075e 0x1e64588859d0b6a))))))))) (q (q (q (q (q (q (q (q (w 0x1894456857b0fea 0x71c45788b30a2e 0x14265b585090b36 0x105a2c1c4650b05) (w 0x71c284862589a6 0x2dae61584d0968f 0x293a5dac42d0c3d 0x2d1c4534bed8066)) (q (w 0x2fde2338b20968f 0x300e2698417114d 0x228c233850f1731 0x14242cd8b4709fe) (w 0x2fda0e3c1c71166 0x10b430e45098ff2 0x2cbe5978c0c8ff3 0x5d25a3c3d717e5))) (q (q (w 0x39c2684b9981da 0x1f7e21d87de980f 0x300e0e38c0316b5 0x1594346842d14c9) (w 0x299629887830fc6 0x172c59b86450d7e 0x300c2cd8b3b1162 0x22ba608c8a70a62)) (q (w 0x1afc45887b70fbe 0x229c2cd85b50b96 0x10d41e28424982f 0x2b6424580bd1772) (w 0x22bc1f488890bee 0x1df433986450d1a 0x1afc4cf87e30eba 0x71c311889f1152)))) (q (q (q (w 0x229c2988c030b36 0x2c22608cc171822 0x3066457888908ba 0x3062561cac3114d) (w 0x166c4508ac30baa 0x228c45385311806 0x1fc44534ac39822 0x122c1e28bb88fe3)) (q (w 0xa22608c565084a 0x10f4310880303ea 0x2b6405e8c11085a 0x22bc1f488890bee) (w 0x1a342f887f11162 0x19cc33c86450cae 0x1f8c3ae877d1586 0x22a435f899f0f06))) (q (q (w 0x166c0e38623113e 0xa2645385311806 0x10bc022801b0e7d 0x10ac22f8469086a) (w 0xfa444487d115b2 0x267c3be875d0a62 0xebc2d088af075e 0x305c3fa88ad0f32)) (q (w 0x219c44f88a90b6a 0x19cc2cd47d1914e 0x12c4582459b9806 0x1a342f88a650c32) (w 0x17cc45885310fc6 0x1a3445783e91112 0x1f8c3ae859b0c8a 0x229c29886bf133e))))) (q (q (q (q (w 0x71c5ad82890fa2 0x166e1b683808513 0x18823e8c2b5163d 0x202c144462186fe) (w 0x19da0e3c1c70cf6 0x2e145be82898cb2 0x12841d247f1850e 0x175c2e581de9017)) (q (w 0x2b0e3c5860e94cb 0x1342582c6470d21 0x6f42cf4b5b88ba 0x3ec0bc45bf8b7e) (w 0x16d4131860c9807 0x194a608c6750702 0x13323e6c71b0f9a 0x190a60bc47f020e))) (q (q (w 0x3ec4bb4c1985f6 0x30ae38a82a2984f 0x1672616c4dd0ad5 0x127424343cb8796) (w 0x30c63e98662985f 0x1574619c78b0c21 0x119c25d4c358892 0x30e61498302986f)) (q (w 0x229a555c0ed1555 0x1b945c04c3b8d3a 0x13fc4518bf70ee2 0x125445988ad09a6) (w 0x1a6445a85d50b96 0x2e060e3869b1162 0x1fc45888b831561 0x175c452861d1702)))) (q (q (q (w 0x175461d8495115a 0x22c434c88b50b96 0x2e1a3f8c1c70d36 0x127c59f88a308ce) (w 0x61c29583a51092 0x1fc45c08577164a 0x172c2ea84951166 0x30ec45288ab1142)) (q (w 0x1a6445a869b1162 0x2e945c94495838e 0x228c45988af0b0a 0x134c28684ff0cae) (w 0x2e145be86790cea 0x187c2f88287051a 0x229445084950c32 0x22d434d88b11876))) (q (q (w 0x296224ac1c70d32 0x1b741d983ab141a 0x14ec09a8b6d16ae 0x219c45481871092) (w 0x22942e588ad0fe3 0x22845488489085a 0x200c34c88b51156 0x112c5b888b308aa)) (q (w 0x22c461d849508a2 0x2cba52cc1c70d36 0xc9c3f888ad0b0a 0x141c24488a10cf2) (w 0x22cc0e38699116a 0x11445b8880314b2 0x10b4548844b08aa 0x228434d88b1092a)))))) (q (q (q (q (q (w 0x71c61d88a51156 0x1fc61d78b56892b 0x2d72452c0ed1581 0x1a740e34a099412) (w 0x2ac62e585ac94b3 0x287c1d383af115a 0x1614401807f01de 0x11340c788a3104e)) (q (w 0x22d428684ff0a1e 0x228434d86991162 0x71c52c88a709a6 0x296633d8a7a943f) (w 0x1a6445888b50baa 0x152c2a683a50d36 0x228434e88a70aee 0x287c24a81c71156))) (q (q (w 0x280415086a49623 0xecc1f683e5068a 0x2eac45689d90756 0x4cc5e086dd16ae) (w 0x22bc2c283631766 0x227c454867f113a 0x200c244842d10ce 0x114422688b308aa)) (q (w 0x22c454881871092 0x2c4445588a10d36 0x1a744538a1f092a 0xccc33c42a1838e) (w 0x71c15089ae8757 0xa862548552838f 0x159a029c05300e5 0x129432d40739812)))) (q (q (q (w 0x1572424c675092b 0x19d2433c4491586 0x10ec308489d85c2 0x229e09d851e9143) (w 0x22a601880cd0339 0x972455c3630d25 0xfa429048ad83f6 0x26be21e8568915f)) (q (w 0x287e2e085c31775 0x1ac2561c4f11559 0x1aba588c13d0282 0xe92597c13f0286) (w 0x21b22aac5570aaa 0x155e4628011001a 0x20125b8c6470c55 0x1c2ab4b7d887a))) (q (q (w 0x2e06141825c8aaf 0x120a5c1c27904b9 0x289c1304b85893a 0x3bc50e4b8784be) (w 0x2e96141825e9727 0x1fe25d5c1cf0b5d 0x12745bc4bb38be2 0x2f061f485ee96f3)) (q (w 0xdd42abc8c50aad 0x7cc0f04bf786ee 0x30ee0e782589813 0x30f61b6836b0aad) (w 0x28e261fc5cb0b61 0x4d40bb4c418276 0x28e452e8a6a9887 0x6dc1274a5d86c6))))) (q (q (q (q (w 0x2f165e28672988b 0x2a0a623c29d0c59 0x18aa5a6ca7b169a 0x27c46224c498f2e) (w 0x132445484ce988b 0x16d40db871c9153 0x289238ec5ad0b66 0x18b2625c1a904f2)) (q (w 0x1c2c12747978f2e 0x29bc102899c8e17 0x313661784ce933b 0x1a3a627c0cb0341) (w 0xf441df4c518bf2 0x14a2629c4d1099a 0x75c1834c5587e6 0x67c0ce826098af))) (q (q (w 0x16cc0f981dc98b3 0x81449b4c5b8b5a 0xd0a62ec67f11b2 0x11244064a5194a2) (w 0x31861db83a498bf 0x6ac0f882bf0609 0x1342631cc0f03be 0x6ec5224c65989a)) (q (w 0x1e2c2b641bb8386 0x151452e456d94de 0x31a6136880698cf 0x18ba635ca2f12a1) (w 0x27c41254c6d9492 0x31c614e82f098df 0x31ce1c485891489 0x133a63ac2870b35)))) (q (q (q (w 0x93a63bc3dd07a6 0xdec33b4c798102 0x2946528825098f7 0x31f6016802f0b65) (w 0x31fe4bd86470cc9 0x30e2640c44912c1 0x1af41258343036e 0x1f543474c3993e2)) (q (w 0x320e0e089348fab 0x92a642c5cb0b5d 0xd0a125c263036e 0x29e21aec29506ba) (w 0x17cc3474a79836e 0x1aa437981ca990f 0x1940338a449913 0x4e406c81689917))) (q (q (w 0x32362bd862c8273 0x1842647c3af0851 0x27b41284c91887e 0x32560458a2c9927) (w 0x230264bc1c113dd 0x10fc4084c839906 0x326e57e88609933 0x218264ec0fb0975)) (q (w 0x159a64fc8e30266 0x3ec5604ca18a8a 0x328e34d860a9583 0x10aa652c43b084d) (w 0x2ba2653c955075e 0x1adc3ac4ae98d46 0x298e53186968d6f 0x32a610586af0df9))))))) (q (q (q (q (q (q (w 0x1d02655c27f1039 0x32b64a6800d000e 0x32be13d8277000d 0x32c613d82770fc1) (w 0x21c2659c2310435 0x32d646e800d000e 0x1c0cf819d04b1 0x24265bc1b5001a)) (q (w 0x1645cb4cb980b2 0x32d25cbc25d04b2 0x19f415e4cb58022 0x4465b4cbb86ae) (w 0x187c2088a40996f 0xd3c12c4cbd8c36 0x33062f083bc997f 0x330e0fa81f104b1))) (q (q (w 0x120a662c3a70b65 0x10ec2b54483899e 0x33261d08458998f 0x332e43284f11041) (w 0x333649784f11065 0x1772667c43f0fad 0x2a4430f4cd198ee 0xfcc294868099a7)) (q (w 0x2364299884c99ab 0x1acc3ca857e99af 0x336e1f4842499b3 0x314a66ec3e9084d) (w 0x2e2c3bd4cdf88fe 0x1a5c5c51d074e 0x15aa670c32f0666 0x151442a4ce3887a)))) (q (q (q (w 0x10f440f4ce58a62 0x33a6323895c99cf 0x3192675c6471039 0xebc3b44c658cfa) (w 0xd5c0658cba8ed3 0x33be2bd88c699db 0xf8e1f583e31589 0x157a1f5c27b0369)) (q (w 0x28da678c39b073a 0x2c3c0854a3799ca 0x76412f4cf3899a 0x16142d74cf598fa) (w 0xc412f4cf78cfa 0xf745a14cf98056 0x2d1267dc6750cee 0x33ec32d84a5073a))) (q (q (w 0xb2c1ff8874968b 0x1a34305822903d2 0x21d634d860d0d1e 0xc0a664c39d1991) (w 0x16c10d4cfd84a6 0x6a46618cff84be 0x18320f8c1f503e2 0x2a445f94d018b6e)) (q (w 0x186a5f9c39d072a 0xfa45bd4d038b96 0x341603b825c96f7 0x263a683ca910aed) (w 0xccc33a4d09885a 0x2bcc50688ae9a17 0x114e22983a49a1b 0xefa624cc490b39))))) (q (q (q (q (w 0x343e2438bd3000a 0x2b3634d85f31599 0x16ba688c2050bd5 0xc146044d138ba6) (w 0x277268ac005019a 0x166a68bc03b0072 0xc9c1814d19864e 0x15ec4cb8aca9a37)) (q (w 0x239c272882a932f 0x233c27288289a3b 0x348601a88a89a3f 0x20d2691c3270cf1) (w 0x24f2692c4dd09ca 0x349e692884309be 0x34a648884f11061 0xb6431d80d3057d))) (q (q (w 0x34ae1d785a08c77 0x34b61ce83a108b5 0x34be6938d29123d 0xc12698c2d90605) (w 0x1fdc2668d338c76 0x21a44e54d35864e 0x34e60ea810c9a6f 0x34ee26483d31611)) (q (w 0x34f649b84df1079 0x34fe42084df1275 0x350630e823f196d 0xafa6a1c05b04b1) (w 0x351618383030196 0x97a6a3c42d0aed 0xd341814d439a86 0x7cc12f4d499a8a)))) (q (q (q (w 0x175c65e4d4b83ee 0x13241e986789a9b 0x134c33c8d2e9a9f 0x354e21d88ca9aa3) (w 0xb926aac08b02f1 0x1a4406b82930c8a 0x27644fc8169068a 0x1ac206bc3630daa)) (q (w 0x16126abc7490106 0x130c5bc45858722 0x18162ca86048987 0x34a25a1c5931685) (w 0x1a6c5374b799a4a 0x1f8600887e094df 0x29aa582c6991609 0xf5c5f84a6b8d36))) (q (q (w 0x30861cf8c2097e3 0x1f02639c19b18e5 0x140c6a747c18d46 0x2ee61c38bb89a4b) (w 0x1f7a3e6c58f0f99 0x1a6c52e47df8d46 0x32a60cb8ca894bb 0x33ea633c6a318cd)) (q (w 0x6a46a64cfb945e 0x2c7634f8b1c9a53 0x2b524c5c6991315 0x1a6c5994ad58362) (w 0x2cee3518b3a9667 0x2eea5e5c69f1795 0x1a8c4334bbb8b1a 0x287e2c58a1e90cf)))))) (q (q (q (q (q (w 0x22620ddc1950375 0x1a6c2b648998b16 0xcf634d833c8adb 0x24e04980030129) (w 0x25608780050221 0x1112087c1b50fc1 0x19fc63241118d46 0x1f8634f8a66888b)) (q (w 0x302a533c1b11895 0x1a6c4ce4c0b8d3a 0x10f40408428933b 0x237465a4c4b875e) (w 0x2dde0158b7698cb 0x55e001800502ad 0x95a65ac6710c35 0x118c38d4cb39966))) (q (q (w 0x353e2bd859e9a9b 0x30226acca3b0701 0x159a6adc0350b52 0x1f6c6aec545139a) (w 0x357e21e87fe8fb7 0x9646a182350435 0x358e18e83809ac3 0x97a6b2c39b1481)) (q (w 0x24426b3c077036e 0x77a6b4c8531816 0x35246b5c2bf000a 0x165430d4d6d85aa) (w 0x2ac0484d6f8b26 0x75c0e68a249ae3 0x350c048825e9ae7 0x35de01583069aeb)))) (q (q (q (w 0x35942ee4d799aea 0x1e144fc8a6a9acb 0x35f60eb8cfa9af7 0x17c5cb4d7f860e) (w 0x16bc2f085da9b03 0x360e1d789108bb7 0x361636087290635 0xe741d0849f174d)) (q (w 0x361e29d8a6a974f 0x28043b083af17d1 0xdc03d80a497d3 0x36262c285ac80f7) (w 0xc126c5c5cb0ce9 0x25926c6c67505b2 0x31626c7c9570b6e 0x6d4657800d0022))) (q (q (w 0x1cf26c8c27704f6 0x9dc657800d0022 0x443a34d9384f6 0x36564a88007001a) (w 0x7d413b831d064e 0x330666085b29b2f 0x24426ccc5f310cd 0x366e49d8921186e)) (q (w 0x5626cec6471239 0x7341814d9f8192 0x368e1ac8a069b43 0x36960b983e91809) (w 0x369e1b6836b196d 0xd5a6d4c2871a31 0x36ae00580c90432 0xc12530c28d14c1))))) (q (q (q (q (w 0x119c3154dad820a 0xc5c06d82d09b5f 0x36c62db8c9085a3 0x6925ddc4471775) (w 0x7bc6004db386ce 0x191c4a647d18fa2 0x191c6564db592a2 0x1c00680110e8e)) (q (w 0x440d14db79b6a 0x36e62c88007001a 0x6726ddc2a9021d 0x6d40068dbd8022) (w 0x370613b859a9b7f 0x25826e1c4a10cb5 0x14ec4974dc58c8e 0x7346d34dc790ca))) (q (q (w 0x372e12983809b93 0xe026e6c647119d 0x22f26e7c33304f6 0x16dc3324d1f9a3e) (w 0x4c409786b09ba3 0x375607586b09ba7 0x29ba6ebc4490ad1 0x29ba353ca6b0d4e)) (q (w 0xaa41ab4dd99466 0xa2c6dd4ddb86e2 0xcf43e04ddd850a 0x377e2698d22867b) (w 0xc40e88dbb0609 0x378e3c58a6e9bc3 0x4326bbc02d1aed 0x196a6f2c4ff0a1e)))) (q (q (q (w 0x9826f3c2b50552 0x5346ed4de983aa 0x1e5e3cb859e9bb7 0xacc1ab80c90609) (w 0x37b6524862c9bd7 0xc126b2cd651979 0x75c1814def820e 0xc1c0e98dba9be3)) (q (w 0x2bdc5824df3860a 0x10b42144df58d32 0x159c4e48b049bef 0x37e64248d229393) (w 0x19143fb4dfb8bae 0x37fe13d8c3a9bfb 0x168a700c153172d 0xebc5f54e03875e))) (q (q (w 0x381632881a497d7 0x19d4703c4950cf1 0x382e19985d31c13 0x36e2706c29d05e5) (w 0x342e33a8d0b065e 0x125432d84a1161d 0x3400888249c1f 0x209641c80071072)) (q (w 0x4400680070e9d 0x26844d44e11928a 0x67a70ac07f1c27 0x26b270bc011000e) (w 0x4cc42a4e198102 0x38760bb89a91c37 0x249a70fc5cb1819 0xfa44904e218af6)))))))) (q (q (q (q (q (q (q (w 0x386e0a28e1a9c47 0x20c2712c1e11a85 0x1ae2713c0fb01da 0x81446446b98382) (w 0x103c22c4e29916e 0x38b635087ee9c57 0x24ec42086a11585 0x4400388809587)) (q (w 0x1a844c74e2f801a 0xc0048d209c63 0xb410d825c9a43 0x4d44264e338006) (w 0x38de55f82f49c6b 0x38e641580ef11a9 0x389c41480ef1179 0x704076883a9c77))) (q (q (w 0x2484716892e9c7b 0x9344d289a89c5b 0x390600680149c7f 0x1d62717c9331c5d) (w 0x1c39e47598e42 0x390e4a0800d0022 0x288a656c0111959 0x237c076807d0382)) (q (w 0xd1a722c82b100e 0x131460e4a899512 0x38fe03e8e3e9c8f 0x2562637cc6f0d2d) (w 0x259a724c8cf0382 0x261a725c3d307ba 0x393e3e08e4d8116 0x10aa728c69b1595)))) (q (q (q (w 0x3ec17a4e538116 0x395e0998b989cab 0x69272cc08b049d 0x396e2c781e5059a) (w 0x288a2e9c5d30755 0x1c643e74e5d8116 0xb2616482a50ca6 0x3052329c64d0349)) (q (w 0x29c01e47198c8a 0x164c33940a787b6 0xfa44a943db8b2e 0x1f3e2148427075e) (w 0x26b446481c112a5 0x17cc6884c15849e 0x398606584cc9cbf 0x398e34d843f0ff5))) (q (q (w 0x514732c07d02ed 0x38fe1028e3e9ccf 0x1c6a4ccc9990cc9 0x11043a44e698a7a) (w 0x39b62a088989cd7 0x39be2a0853d0e91 0x39a2575c4ed15d5 0x1e4c2bf4e698a82)) (q (w 0x16b41e78b349ce3 0x7e00f81c89ce7 0x39d62d78d4b0bb5 0x39de189830f0d65) (w 0x5d273ccd9d0cc9 0x36746234e7b81ce 0x1a2c2b44c47923a 0x31f41de468b8c1e))))) (q (q (q (q (w 0x17aa73ec5e10b66 0x14c42b44e7f8f5a 0x29ac2a288529d03 0x11c2741c35906de) (w 0x50435244718916 0x3a1e28786769d0b 0x344a744c43b131d 0x39c5164d13839e)) (q (w 0x3a3609988529d17 0x3a3e68182351979 0x3a462f98e7f1ca1 0x28f2749c8990b3d) (w 0x134c5b94a3d8b6a 0x3a5e21e87ee9d2b 0xbda74cc8530a8a 0x17942904e9b836e))) (q (q (w 0x7ec55045e58d26 0x3a760bf8e3a9543 0x25da74fc37710f1 0x1dc4564ea19d3a) (w 0x1cb4456c177068e 0x11243534ea39342 0xa0413f891b101a 0x1af445646a784c6)) (q (w 0x1a9c75148ad8dca 0x1a9e0a2869d0a62 0x2b8c751c18d1c75 0x514140891b0d36) (w 0x61c5ae88529d4b 0x244475288ad0efe 0x243c0a289190d4e 0x1a7434b46a78cf6)))) (q (q (q (w 0x22b40c38910915b 0xd8c4298ea10dca 0x235433d890f0d4e 0x1d2437f820c8d4f) (w 0x124c2a083cd0bfa 0x29bc308860f0686 0x28cc35e898f0fde 0x394434b84490282)) (q (w 0x244c474891116c2 0x6dc12b46ff8d36 0x38ec4e082f700ee 0xd0c0bf81fb1062) (w 0x1b9439386bd10a6 0x1a745b086970266 0x22f448e829d1222 0x5c603b8170915b))) (q (q (w 0x112451989cd0d15 0x1a6c4888e51133e 0x244434e89a28d17 0x6dc38f4ea18616) (w 0x1c7e12e825f03f6 0x214a74fc3751d3d 0x3a9e0998ea5830e 0xc543228675123d)) (q (w 0x383434785b50616 0x28cc39087e30c1a 0xd14398872f0e56 0x6344188e3b1d4e) (w 0x203434d85f30dfe 0x98c140827f1236 0x1bfe45e829d048a 0x63471d81710e3d)))))) (q (q (q (q (q (w 0x4cc1a287330d76 0x1bfc456818710a6 0x235445e891d053a 0x3a9c57141719232) (w 0x246c406869b0d16 0x1a2e131828104fe 0x1a2c1c081871d41 0xd8c429817f1c76)) (q (w 0x247414e817106b2 0x5c646a88bd0d4e 0xd1c345c9db02f5 0x1bfe2a287ee8d4f) (w 0x394238fc9110892 0xcbc33b472f9466 0x112474048ad8cae 0x1a6c38f4e818d36))) (q (q (w 0x3a8607b86a48e3f 0x2cc00c83c90e7d 0x1a4420180430932 0x5dc0ba85670ad2) (w 0x27343f1816b02d2 0x1ccc39586d70d76 0xd8c0998545068a 0x14c45e640438d3a)) (q (w 0x243a059c69d028a 0x12660a284038cf6 0x1b5e16a82d3140d 0x2b42754ccf90121) (w 0x3ab65b68eab8ef2 0x199a757c02d1811 0x19145fe4eb19a5e 0x3ace2ea8cd297fb)))) (q (q (q (w 0x374275ac29d16c1 0x1b945b64eb78d3e 0x3aee2b4878f1d73 0x5e275ec4490fdd) (w 0x129456a4ebf81ee 0x283c6c58cbd0cf2 0x3b0648b88eb1236 0x3b0e34b89f11cb1)) (q (w 0x246c5078b6719a5 0x3b1648b88eb122a 0x167c2d183c70b91 0x28c420a83a49d8f) (w 0x6e417844158c3a 0x60c4064ec98626 0x7041288ecb80fa 0x8ac6884ecd922e))) (q (q (w 0x1a943ca86ad0afe 0x9440df81b91622 0x3b342cc808b135a 0x4f4099814110a6) (w 0x21dc48988e9068e 0x2464102835d0c46 0x4f414d8b068457 0x27040bf88309d9b)) (q (w 0x214c34e899f0d76 0xd8c4298ecb06c6 0x5c445188bd0456 0x1ea434b86bd13e2) (w 0x2354488869d15e6 0x9440b782f68457 0x6fc0dc8c729d97 0xd0c0a083611d96))))) (q (q (q (q (w 0x27c41ae8ecd160e 0x3b3e34b86bd0e4e 0x3b3c768c2051231 0x8ac48e8c47053a) (w 0x22f448f87f50f92 0x1a7446a81711146 0x99c760422b9222 0x6e419a86a50d5a)) (q (w 0x20c413181c1037e 0x22c4e0824d04a2 0x21dc48988e90282 0x944177817a988f) (w 0x228c6238b070116 0x267c35d8ecd02e2 0x1a5c35e835d13e2 0x311e46a88bd0d3a))) (q (q (w 0x1832742c13d1d09 0x3b446234ec18be6 0x5c445188d51222 0x6e474286ac988f) (w 0xd747658361037e 0x1c9c4f88b070686 0x8aa1aec6970d7a 0x126457a422b988e)) (q (w 0x311e48f869911aa 0x311c766c3631d49 0x3a82623c22b11aa 0x3b446234ea181e6) (w 0x311e46a81711146 0x94413181c11d89 0x2bcc34d808b049a 0x1cc639889d913c2)))) (q (q (q (w 0x22f43988ecd068d 0x8ac6238ed10932 0x12660b888a311aa 0x1b744ec8ecd0689) (w 0x247414e8ea702ee 0x126445188bd0116 0x5c60b888d50456 0x1a42115c4ed0ac9)) (q (w 0x98c12644998a62 0x298e1028a628e63 0x18b2623cc1d166d 0x1e4c0d2857d0c92) (w 0x3a9e131824e8c93 0x3b1604380830d5d 0x1052450c6a31141 0x26840bd44158946))) (q (q (w 0x3b3e53189189d9b 0x932768c3351d0d 0x17941a34ed3934a 0x1dcc27b4ed593f2) (w 0x180460d44f78dce 0x114a3b9c61d0c3e 0xd0a229c773089e 0x33e46274c1b840a)) (q (w 0x75c62b83031a86 0x3b662bd8e909daf 0x3b6e67d82d91689 0x96276ec9a70689) (w 0x3a2276fcd430436 0x7e45984ee19a5e 0x3b8e040880c9663 0x17ba746ce8d11a9))))))) (q (q (q (q (q (q (w 0x3b1a772caf30f52 0xb6c1814ee78f4e 0x22c4d44ee985aa 0xe92776c6e51dd7) (w 0x7346a245d98bb2 0x6dc07383069ddf 0x3bce1288ef182f2 0x399a544c2051511)) (q (w 0x2a8e34e85311546 0xc9c2e58281163d 0x3bde32388629deb 0x24ba77cc4670f71) (w 0x10f44c74efb8a62 0x3bfe20b892e9dfb 0x38c2780c9870ad5 0x8cc0b64f03887a))) (q (q (w 0x3c1e03b8a2c9e0b 0x51e35586d3028d 0x1b4e0bc89a504a1 0x26961d7899712bd) (w 0x3c261c18387097d 0x2c8a785c25f038d 0x5b24f4c0fb13d2 0xebc52d4f0d80ae)) (q (w 0x214044814694b7 0x8fc11b8d029e1f 0x3c4e6d38a069e23 0x26bc2b384dd103d) (w 0x21946af8c2c935f 0x1fea4d7c9af0a8a 0x172c4654c2d8892 0x10ec40d4d5f918e)))) (q (q (q (w 0x10f440b4f15887a 0x134c6128f150b96 0x36ea78bc5690ace 0x10a278ccda90bae) (w 0x263c516875d096a 0x119c5a44f1b933e 0x2a9609a8aa49e3b 0x159c22484dd12c5)) (q (w 0x21c5974f1f8ad2 0x3c8e2548de69e43 0x24e2150c2a10ced 0xf742894f258d36) (w 0x3c9e33b86750946 0x379a3f6c5310fd9 0x172c6c58679094a 0x3cae0778d549e53))) (q (q (w 0x385e0da800d1c2d 0x147a796cdd30e91 0x562797c77d0966 0x355a798c011001a) (w 0x11b424583f9010e 0x1b9428f85211886 0x1a5c5568a0d0792 0x4d42998af30fde)) (q (w 0x267c7978ae29aaf 0x14cc5524f2f955a 0x32b64a68cac954b 0x2fba799cf15131d) (w 0x6741814bef80c2 0x3cde003800d1e6b 0x26964b289a512b1 0x1f0279cc0e71929))))) (q (q (q (q (w 0x203a619c43b1866 0x4d44954f3b8a62 0x17c43f94f3d90c2 0x310a79fc42d0c3a) (w 0x1d22755c5331d56 0xc1a29fc5430a7e 0x1b946214543988a 0x3d060a28f2e988b)) (q (w 0x37da7a1c14515c5 0x39c2a14df7874e 0x2d822a1ca2d0d2e 0x8145834b618526) (w 0x3d1e09986e29e8b 0x2bd27a4c1d31a89 0x162c3314f4b840a 0x172c33c4f4d8b1e))) (q (q (w 0x243c07d88be9e9f 0x3d4e09f873e9ea3 0x3d561c8838b0b59 0x1fbc50683f90a41) (w 0x2c7a7abc52f15e6 0x140ac4f599b76 0x355c48e41598006 0x244c43b890f10a6)) (q (w 0x447204f5b91d2 0x15144314e41800e 0xc002815e9ebb 0x3d7e0a288b682bf) (w 0x3cda7b0c1f31a89 0x68479a4f37821e 0x3d8e2988f409e6b 0x3f252bca5712bd)))) (q (q (q (w 0x65412840fd8d9e 0xe1454746cf832e 0x379c33b4f658706 0x8ae21a822a9ecf) (w 0x160e29085830a3d 0x1cf27b4c1c11a55 0x19e27b5c00f0026 0x443a24a6994d2)) (q (w 0x263a7b6c00d000e 0x1d0a7b7c4db086a 0x3dc600680070022 0x223c4a3890313b9) (w 0x2b3e56786629ee7 0x3dd630d823f1979 0x362a7bbc5311251 0x195c33a4f798cae))) (q (q (w 0x3df6230873e9ef7 0x2d027bfc9e11359 0x8fc30d4b41840a 0x50c1f785229f03) (w 0x3e161178e169f07 0x6240458f151e35 0x3e1e0e08d4e9e37 0x20327c4c13302ed)) (q (w 0x31143bf4e999d32 0x3e2e19a89c6988b 0x3e361f4813516a9 0x3e227c7c08b1829) (w 0x3e46470885f0116 0x235c7c9c08b1c39 0x3e5e1438db89f2b 0x3e6629989d31885)))))) (q (q (q (q (q (w 0x24ba7cdc6e502ed 0x239c4af88651882 0x3e7e0998a389f3b 0x3e527d0c8e710ca) (w 0x8144ad4fa39886 0x2044ce4fa591c6 0x398a7d3c8111932 0x20427d4c81112d2)) (q (w 0x31145ae4fab9cc6 0x6d40088f36988b 0x4140728dac9e6f 0x6ac0d7829081cb) (w 0x29461028a509f5b 0x215a634cc6911c5 0x38727d7c17f1762 0x3e8c42649a19342))) (q (q (w 0x1f027d8ce1d1f47 0x1c7c4064fb38a8a 0x3ede48d8fb590a6 0x9b440381330ffd) (w 0x3ebc4084fb9993e 0x1fc609987f09f5f 0x3cbe7a08e351e5d 0x335c2998e670ffd)) (q (w 0x335e4cf8f2f0d76 0x20aa7ddc0e715ad 0x21f27dec8331dd6 0x3efe008800d000e) (w 0xc127e0c449131d 0xa3c0c84b8d971a 0x25247b84fc38702 0x3f161d789549ee3)))) (q (q (q (w 0x3f1e4038eeb101d 0x93c2e181951911 0x24aa644c26d0c22 0x32227e4c8e31dd6) (w 0x51447347d78fae 0x24947df4c89925e 0x3f2e27888e69f7f 0x3ef66668fbd1dd6)) (q (w 0x1ff2778cef1049d 0x15a421e881f09e2 0x1b2c6144fcd8ace 0x2a641a24c298dca) (w 0x20547204a9991aa 0x3f3e4c68fcc9c83 0x2ab27d1c08b1f45 0x3f2c4154fd1946e))) (q (q (w 0x3f4e2a288649f97 0x5e27eac5310acd 0x15144304fd780fa 0x3bb6776878e9fb3) (w 0x3f5a7edc5311f99 0x1f43fe4fdd81de 0x20327efc177154e 0x3ecc41f4fe19cca)) (q (w 0x4540b44fb39042 0x239c5978e04822b 0x26a4075886f11a2 0x38162c7817902ee) (w 0x7bc0fb8c011bf1 0xc1a600c3230356 0x10ec4ba4fe39db6 0x3f962b085670ad2))))) (q (q (q (q (w 0x15b64b1856d12bd 0x35127f3c98b1959 0x36743484fe99dd2 0x1b7473d4feb923e) (w 0x3fb609980d7060a 0x3fbe0bb8779115d 0x32527f8cc6b021d 0x30746914ff381de)) (q (w 0xddc1ba8fbe9feb 0x24ac7a088e29fef 0x22c78a8f009ff3 0x24ac1368d989e03) (w 0x36662988f3b1eee 0x214a7fdc3af1725 0xa1c021838106ee 0x21dc474891311aa))) (q (q (w 0x12942664ffd90f2 0x134401a8c529fff 0x3a7c1c05001860e 0x10ec4ce8d6904c6) (w 0x246448d808b0be6 0x246a6b4c56111aa 0x267274fc5611dc2 0x3b8603e844904da)) (q (w 0xde41c0828b0321 0x2462801c1a90356 0x3bac36e8a0d115e 0x243c46a81450a62) (w 0x19d428183f4a00b 0x393a281c3270fee 0x8e40b650078a62 0xe02804c3770702)))) (q (q (q (w 0x8f614280af047a 0x3332805d0090321 0x1b6c3c1856b1fb6 0x60c0458f1502ee) (w 0x3e52806c16d025a 0x1b94807cfa31dda 0x3cec6668ce2a023 0x3e72671cfcd1fb6)) (q (w 0x1b6c4ec878315da 0x2bb62b08a370dba 0x3e8c7ca814515b5 0x158451b8aed1f7a) (w 0x13c456d4f9d8226 0x31946ca8531028a 0x261c6714adb9f7e 0x3f360c189878116))) (q (q (w 0x10a27edc30501ce 0x15b2809c08b1e2a 0x9b41c1804d0fae 0x3f1c21484271b32) (w 0x28cc7de81771f92 0x3ac4f886e50eaa 0x1e3c3c1878901d2 0x22c78a8ce3130e)) (q (w 0x22543fb456d8226 0x190a3c4c6350c82 0x16b23ebc6750b4e 0x348a44ac4c90cd6) (w 0x18cc44a84c50b52 0x1e241828d1b0fae 0xbfc26285b28c67 0x18dc3fb867516d6)))))))))) (q (q (q (q (q (w 0x18ce3c486330c7e 0x3f6c576808b1f61 0x2bb40bc47d78226 0x22564c381830116) (w 0xe025b5c11301ce 0x40326ccc2871f02 0x3f927c0c37700da 0x3ef651b8aed201e)) (q (w 0x128c0878d991f02 0x16a428a83a3094e 0x13442668869076e 0x190439b8b6b060e) (w 0x18cc3eb82ad056e 0x19ec80281130ac2 0x131c2d947d79fe6 0x16a44da4b6b85fa))) (q (q (w 0xa1c28a83a5099e 0x404a7e4c1b117ae 0x26243aa83a70306 0x15647f2839b0f06) (w 0x6747e48f810a56 0x6c45b5830903b6 0x18f47ce8adb01c6 0xe3c22e847f08ee)) (q (w 0x19ec80281130ac2 0x1f5c193831d1fe6 0x2256089889495b7 0x16ac28a84a50c85) (w 0xc2426884cd076e 0x4014089856115b6 0xc9c44a80e71fe6 0x338a56dc67b0fae)))) (q (q (q (w 0x60c096808b130a 0x1b61bb806d02da 0x28dc576900f0acd 0x129c251810f00da) (w 0x14542c9886909a6 0x17842d78737099a 0xadc31f864105f2 0xc9c44a80e715b6)) (q (w 0x44c2b087d7063a 0x1b67f9867b200a 0x114c4778eed11a5 0xddc51b81910ace) (w 0xa1c26984fb0702 0x18dc7f887f70a06 0xc9c5178b1f055a 0x44c2b082450cbe))) (q (q (w 0x1b47f9867b200a 0x2254073900088a7 0x40141228b1f0c82 0x114c0368ff30cf6) (w 0x28c40c1856c89f7 0x11dc7ce851506fe 0x2a2c6908a7308ba 0x158412282e70612)) (q (w 0x1b47f990050226 0x13ec44a80e70616 0x4042281c67b08a6 0x90411f878f02da) (w 0xa1c2168a250ad6 0x60c7de45e19002 0x128c08785e10ada 0x14541d183a1094e))))) (q (q (q (q (w 0x314c1dc84d302be 0x140c32084d1099a 0xc2c18e889501ce 0xb9c036845309f6) (w 0x19ec80281130ac2 0x3f34801406d9fe6 0x74c18380e70c66 0x19d21dcc3230ac2)) (q (w 0xc1c80081f30c76 0xa346944453860a 0xefc26484d31e02 0x39c08487891a4a) (w 0x1584801818308a6 0x400a229c3b90646 0x190480044a78306 0x129c4c380e7060a))) (q (q (w 0x1b419183b908a6 0x3fcc0898561200a 0x3b8440f406d8cf6 0x3f2c278897512be) (w 0x114e20785588773 0x201a27dc18310a5 0x5d403e880f028a 0x4240d1450382f2)) (q (w 0x19f4036456d820e 0x21f4803874280db 0x6441ba8d628bc3 0x3fd239bc1af0522) (w 0xc9c4758d690b96 0x2ac42628d228f13 0x4cc52e47d78b96 0x1f451648698a8a)))) (q (q (w 0x36524c2c80d112b 0x3e844af49879fce 0x2bb621d896095b7 0xee608985610771) (w 0x2dae2b5843b1fb1 0x134479384a90cb5 0x33c06280d32012 0x37e47f882bf0b52)) (w 0x3b6c32f87370322 0xc9c1838305145e 0xc9c6c68df89ad3 0x1ddb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,10847144907794660253719),(18,127242025229758921382625287),(20,109412682498185),(33,30226724455986043375861789),(40,126033247002113479417102347),(41,774704907479539853),(49,68010231737543660301041803),(54,8965941848929905008665),(57,4722852924961889910844),(61,10035389090458142646279),(73,11678122127),(74,117659959230615),(83,941344690694856838),(89,436899197003194390),(96,127242468005662085500534803),(107,8458230325794783869908324549107738),(114,534855084556336815274632355976),(126,118477903405421912725274630),(135,1026919683100868776),(136,13577312604388663763017),(138,703177750891737809656326856727),(156,85837127803408787347546131),(163,1825580289944514897476308764278790),(168,707150362641645626),(171,102265051635847),(172,119857237680263),(173,15503745190),(174,316949224343213723158590046230),(175,119859250946183),(184,117660227911766),(201,80273610948643),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,14905419600110310195234),(211,873797843311214726),(218,107214464712872),(221,2089335797133173826439968242941962),(227,1425454),(228,10847144907794660253702),(229,10847144912192706764806),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(248,102266997956777),(261,10994520702001000833034),(262,10994736874783114616842),(263,10994736881380184383498),(267,102266259734699),(268,95669055742090),(269,102266125508746),(270,102266259726474),(277,12987084355170791555145),(286,7674674292112097394824),(293,1360184405452513322),(324,1121515068766748853),(336,9187568541327712297144),(337,11289668611578937106450),(338,11289920813158069854226),(339,11289920815357093109778),(341,828762948898046099),(348,837769598330101906),(349,1089973376620331187),(350,1089971177462849682),(351,1089973376486105234),(356,36272091640008663909163026),(360,1072092648307097530813848461337),(414,75263601773416646682837072),(430,2596396037224723877487777549729826),(454,14631395466),(457,14794739153262386675778),(469,136904768684201),(474,12027736550504451858438),(476,614090801897562861199029559321),(478,117661167575174),(479,126457260597382),(485,13208332681419164295238),(490,1121528813870252208),(493,16711983320),(497,247615514129579596624601300998),(501,878300895263449260),(504,12175328519691929477130),(505,13691871370),(506,1080992019110232232),(513,133605024809046),(516,783706608773414958),(522,72846193342493847952310448),(523,6510305368),(546,968382784086392978),(550,1094498417932353582),(553,1008927827197329617),(567,12470404365078758055954),(568,12470512453119216607250),(569,12470512453668838203410),(576,1089990970954121427),(577,65894427117316265315844242),(578,1089988771796639890),(579,1089990970819895442),(586,134706416525492),(588,14020102020549747367996),(589,124523639479311455545344020),(595,8264979115718982434961),(604,9187568545176003158217),(608,576524531696156754),(609,119861331779735),(613,118761685803158),(635,2434136767347830231678982132613144),(637,117657475661852),(641,10552519497144875737110),(644,4722884453457749278807),(645,9187505488733100589209),(648,4722888963655520280658),(671,123314123386407213708361757),(673,6789226048228889583630),(680,8412710713539151020189),(681,134706416484541),(682,8412728729037172129949),(683,819754099772031030),(685,123160135155868),(686,1585329197751664657),(694,1022435325195247754),(702,194620672491619),(703,194621209362531),(704,194621209395299),(705,7017998479299053705291418459914246),(706,1982691),(717,102816686669997),(735,13208413748962376736809),(738,13282160193960348811304),(739,13282196222757367775272),(740,13282196226605859799080),(745,136904701575337),(748,72846377841457033391915177),(749,9150666051479267508390),(750,1117020816129196200),(751,16108069036),(752,594277110701222369187156320278),(754,7708172342584394489531290641326106),(767,13429734148749316948012),(769,837771247731761298),(770,15906611372),(784,1085497268139327673),(786,14563418203),(793,9187573050424830656695),(797,134704335896755),(804,549957784193497929607120731413282958934050),(809,122105824837159730362515490),(813,134706416484532),(814,136355885252788),(819,576527280542253112),(837,173174826385422),(843,3539072),(850,14351864145614343323654),(851,2213875024314650247182),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,1878104952422088730),(859,1508763056686546982),(860,31435871654542306642878486),(861,3514655),(862,3547451),(863,3383424),(864,14499591230488700059682),(865,14647165183078376472610),(867,3481873),(868,3514641),(869,3547409),(870,14794739135668052885538),(871,166029410197518),(872,3449113),(873,211692274780913678),(874,3416349),(875,132503299317935),(876,3547421),(877,3383583),(881,8590147598),(882,3547423),(883,14499591248083033849922),(884,3187043),(885,3186987),(886,3219787),(887,14647165200672710262850),(888,9187573042176412975271),(891,3350823),(892,3285357),(895,70375254392861),(896,3383599),(899,20334166030),(901,316946806048744545341571121166),(905,282280554095039643588122443794),(908,136901546647641),(909,14942313105852063088706),(910,4685796227187843842207020426387478),(911,8265105177470314979345),(912,3449143),(915,3547447),(917,3383611),(918,2580608),(919,3022961),(920,1360184397399408654),(922,981870486714032187),(923,594278925455204529364400275600),(924,3350845),(925,80273610948709),(926,1035908187906162790),(927,2028448957264014187361744988487686),(928,1089951383434608754),(929,1080944184179867760),(930,702641815480746012),(931,1116972981198831736),(932,15052993570294320398402),(935,80273610948714),(938,3383631),(939,1288079527045947421),(940,2744631),(941,972895725602603025),(942,3514703),(944,3187027),(947,1884387),(948,38689426693844865963917334),(949,3449175),(951,3514711),(953,616566985757421333402327842989),(955,3383643),(956,2842911),(958,3514715),(960,136355079839911),(963,13023977843318680387640),(964,41376907165037532231353239998772723759),(965,3023201),(966,136355885326525),(968,6510305360),(971,35063091988392191935791142),(972,3449191),(973,11585073225236054728730),(980,3416427),(982,3481963),(984,122408203798455938494070850),(985,2271899778577775247328590166507564),(986,4949472500775224442290482588057747),(988,1666398390298755122),(990,3022976),(991,4722776358269995270214),(992,193521630584924),(994,3383667),(995,1711471770840498284),(996,3449203),(998,297140974714950986839901093940),(999,12323460919185893883918),(1000,73450729886136926427553966),(1002,1697927436048367676),(1003,75264524642109967295766679),(1004,1035943925054292115),(1005,1697927434773135389),(1007,1657386792460812385),(1008,14020070494803673833564),(1010,70375992688700),(1011,1414180314733232157),(1014,576524530488139836),(1015,70375254491216),(1016,3800421136336173637649),(1017,70376529690716),(1018,3440768),(1019,136905573990583),(1020,132506990280785),(1021,576522881891696688),(1024,74962293182703809416757448),(1029,9039931532844889342146),(1042,810742502202212376),(1059,1558304301049856059),(1060,9187568547375093317812),(1064,1085489020191482041),(1075,4169450602750334599185),(1076,4169446099148761063453),(1078,819735405792378934),(1080,837749804301860922),(1082,4237642502641024136902981601790237691821367330),(1084,963869287847886934),(1086,981864992377716826),(1088,1008886590141939808),(1090,2842752),(1092,576519582350270546),(1094,1085489020191482032),(1096,481935743770910742),(1098,70371898474513),(1100,2454431560583041301546289728946210),(1101,576517382991380494),(1102,1121523863249158325),(1104,1657386792259428400),(1106,252231819058159630),(1107,12765561280206010277917),(1108,7969961822627082592394),(1109,14020102016151365050397),(1110,136905506881717),(1111,1558304301117038618),(1203,1094495120471548102),(1204,8264925050529462878257),(1205,196819561537603),(1206,196819561537571),(1207,1026942225639678146),(1208,9150621011627119288416),(1209,9150621011629736509529),(1210,9150666047626010296409),(1211,157236270161942),(1212,2941215),(1213,3449209),(1214,3088753),(1215,1008908577555570715),(1216,13872496542763753201752),(1217,1035947773545725979),(1218,7895855052268545368086),(1219,74962329850981186456453176),(1220,74962256293719262832951494),(1221,66528171720760),(1222,2891904),(1223,70375254458448),(1224,2892091),(1225,8855473062466563088465),(1226,3481959),(1227,4722884455657577693222),(1228,576527280542384184),(1229,11142297321521979711530),(1230,34156102367665457033764878),(1231,3506304),(1232,981870489264152590),(1233,576491542320398358),(1234,74962330076136975347933222),(1235,101167351095319),(1236,157236270161934),(1237,8855198355534348337206),(1238,11142315338119512449038),(1239,106394622413788642609471575),(1240,136355885252793),(1241,1711434386102509621),(1242,132506722082992),(1243,13577348635934796931113),(1244,118211527385238),(1245,7933005284633293947047),(1246,36574175489444981777039408),(1247,20334198798),(1248,157233853964302),(1249,134702658117778),(1250,1044962122311065775),(1251,1121523864993988761),(1252,38690090857701260938379324),(1253,963850593868234838),(1254,3514721),(1255,3481935),(1256,70374582853646),(1257,1292603468309823568),(1258,11811659833),(1259,2892123),(1260,3416379),(1261,2580767),(1262,2028448957264014187371642338213922),(1263,1085494516071653546),(1264,3481903),(1265,10588949044705714552854),(1266,1292563883072208918),(1267,396364600662245398),(1268,391843957598208026),(1269,69519986937908557633470598),(1270,2482304),(1271,576487143736918030),(1272,3547439),(1273,792729753295634571),(1274,1040432131183337622),(1275,9150593984536427307062),(1276,3416445),(1277,1121530462063755417),(1278,1589797059895279630),(1279,3800425643781877055505),(1280,14315123807345938333762),(1281,1008869545362612320),(1282,14430003350),(1283,132503769120943),(1284,481935189854076942),(1285,2892111),(1286,3416411),(1287,9187528005075795230806),(1288,136351321169966),(1289,2744607),(1290,157785287868430),(1291,16644833409),(1292,131951596937240),(1293,1121523865665331384),(1294,396364600662212622),(1295,299615645683329272013247643682),(1296,1008926173768187931),(1297,216198623187353614),(1298,74962293209726508034556072),(1299,102266461053066),(1300,100617059377294),(1301,1035930179346415643),(1302,8590114830),(1303,16711983288),(1304,132505715417264),(1305,3481969),(1306,1630361895557636173),(1307,123159933321309),(1308,11585037195888474431514),(1309,1116994424628682904),(1310,132502963200105),(1311,1085469226834428073),(1312,15906472108),(1313,3122240455364105195389349438561857214248787978),(1314,2028404384168011861222355525255174),(1315,2170465435547780508135207559380998),(1316,3416435),(1317,11142315338119445266446),(1318,34758831188952051322503190),(1319,119311374540934),(1320,32340979549720044529565710),(1321,72844643649338126756028572),(1322,1085469777127088284),(1323,1116994973847191595),(1324,9187523509179930837204),(1325,13208332681419566800943),(1326,34156102421708652494954522),(1327,103915594293390),(1328,132503769112745),(1329,4722848401019082522671),(1330,9187564044322335940742),(1331,9150670557827942441133),(1332,108208048306936699987705926),(1333,1711429987989159996),(1334,9187564043226448634064),(1335,1657386792460615728),(1336,8412728729038447247554),(1337,118211594215559),(1338,74962293209726508034818248),(1339,9187505493132019597506),(1340,100615380688935),(1341,9187568547375831777492),(1342,113643749955257344492765209),(1343,10402922518),(1344,136903694680169),(1345,75264635363109006095352008),(1346,1914089222441615402),(1347,1914056233065988110),(1348,32340979549718945017839630),(1349,8486326530506415587462),(1350,16616688732438838669006218255830958086),(1351,40686628061198),(1352,8892357587952331268290),(1353,1121529363693240532),(1354,1094477526070509718),(1355,7261870236196289693586831184281622),(1356,777492239024432028772729323570),(1357,4169401060405654667278),(1358,136905573990569),(1359,819750799357165583),(1360,96216999378987),(1361,3579078226248215158801),(1362,4722803382067185033238),(1363,157236001456153),(1364,1414162721406165018),(1365,3394610777814538313753),(1366,70375254491224),(1367,576511335945879578),(1368,1121528813870399686),(1369,53332421525578),(1370,247615514018863101733507317766),(1371,127007620407462),(1372,1292566082363932698),(1373,3210003717241516040217),(1374,1121520016703504534),(1375,20871036942),(1376,391843957598208014),(1377,8929233021562958790748),(1378,2028466291749516060052333485178886),(1379,1630365194696540234),(1380,576519582350270493),(1381,3473536),(1382,62129588469840),(1383,931003754997875986706373443672),(1384,1558304301117038621),(1385,1085495068847743184),(1386,72846340898429289400500397),(1387,157234122432534),(1388,1558298803491651610),(1389,11585672273262237646895),(1390,8590319642),(1391,2744448),(1392,70373710807054),(1393,8590147606),(1394,70374851321878),(1395,8590114833),(1396,1657386792527921249),(1397,1585337445699559497),(1398,1090003058870198353),(1399,121504625598552),(1400,1035925232752582790),(1401,3408000),(1402,576493741612023834),(1403,3121280),(1404,70376529690684),(1405,576509136654090262),(1406,70375254458397),(1407,132506722107596),(1408,576509136654090295),(1409,9187577559523492823249),(1410,1711434386572542012),(1411,576493191252230170),(1412,8486475169637500256450),(1413,4722911466257004249113),(1414,576520132105822237),(1415,118761685926023),(1416,15089733922307694616582),(1417,1950088878576943126),(1418,1121523865061089449),(1419,616567892894588977933727752392),(1420,1121520017039089872),(1421,828762948696940713),(1422,544999334170386520),(1423,8486331036855090659496),(1424,1540287703315832914),(1425,157236001693722),(1426,130307229155533),(1427,576527279736946744),(1428,13208413754460270772294),(1429,576508585018892313),(1430,950360688727310483),(1431,14942272563556993163270),(1432,1040455771153162409),(1433,4280153591239116816464),(1434,8560329705974331408578),(1435,1121530463808970968),(1436,136901479940246),(1437,62128917282904),(1438,1855553421731135568),(1439,75264118786712700272050370),(1440,11585037213481465954351),(1441,1080992019110232231),(1442,616567288431679170616388649127),(1443,132506655072457),(1444,190221619183645),(1445,916177787583101432530488442964),(1446,616567288431679170618536394952),(1447,1558296054712582203),(1448,7302553858654636807934968194465862),(1449,4722803382616404344849),(1450,62127373238289),(1451,43985162944529),(1452,1396163716999209010),(1453,118210788769875),(1454,190222692999197),(1455,69521536631065378811347138),(1456,806214706070511642),(1457,9187505488733838868674),(1458,576519582283071558),(1459,9187573055923462873301),(1460,1121528814205984976),(1461,106394327265874665083215960),(1462,19193348113),(1463,118211594076231),(1464,1666398390298886226),(1465,9187573055923462799573),(1466,2028456387322249135360833805762570),(1467,118211594018951),(1468,1008923974476701785),(1469,576519582283071502),(1470,819734303528853558),(1471,43985431379985),(1472,1085463728873414798),(1473,1085463729074946190),(1474,981904030141407378),(1475,837765749099577482),(1476,229255355785245),(1477,7342218522535402225678),(1478,111832427540413526741770322),(1479,12617908281),(1480,118761685827607),(1481,396364600662237198),(1482,1040450275608019079),(1483,7158129430352400441490),(1484,157233853972505),(1485,247615514129584100224161562642),(1486,136901815623856),(1487,70374851321870),(1488,70374851321873),(1489,1666447872617250931),(1490,1085463728604979342),(1491,8855450584058294853776),(1492,69521315274641193637052610),(1493,1044962122311000233),(1494,8590147601),(1495,14462706768234112671750),(1496,157234122432529),(1497,132502963200081),(1498,132506721845329),(1499,1013431426824700108),(1500,282280555275775397087943393298),(1501,2292182181531633852519286414000145),(1502,75264524642109967228797122),(1503,118761685434451),(1504,1630361895557619754),(1505,1089975025887764626),(1506,9187568547375831818456),(1507,7627077366491404415415201427030088),(1508,1558304301117038651),(1509,113652604392412726822567977),(1510,4722803382616403951638),(1511,14020102020550821240924),(1512,104580053358429769665429575),(1513,8929206035155875692742),(1514,1121523315976626377),(1515,1085494518957662409),(1516,132505110683753),(1517,70376328274012),(1518,132506990485680),(1519,13208337187768711651403),(1520,132506722107537),(1521,1040450275608289415),(1522,183624683593798),(1523,1012735900393173226457181380626),(1524,465525221536119557457142432084296097923138),(1525,465561775529117575924051373723523234676770),(1526,119311374540951),(1527,15906463915),(1528,1089990971021205705),(1529,1085494519091962057),(1530,118761684885527),(1531,851280396406726710),(1532,7708053498225039626522321135951882),(1533,100957481266341228285886534),(1534,1666466566462398514),(1535,157786026164253),(1536,1121499123834822825),(1537,157236001693710),(1538,157785287901198),(1539,118211594469399),(1540,1049465169229701254),(1541,486442091439153181),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,911199133549168778855748345964),(1545,1121523315238314134),(1546,91282385702865980080119822),(1547,1094493471136735379),(1548,73753441132041179422449815),(1549,11585037196439035723823),(1550,8560329705974532849858),(1551,75264561580636860640370904),(1552,1121529364297220297),(1553,9187568538578664751284),(1554,136904768684185),(1555,1288079527045980215),(1556,130869503854043088608698382),(1557,14757656497436332810258),(1558,4722875448457920118801),(1559,1089990971155439762),(1560,15200693644017212915800),(1561,4722875446808653037616),(1562,38689795660256485415714833),(1563,12618090910408166268950),(1564,1072111691360620170398830813226),(1565,1040428282691272873),(1566,851283146125410358),(1567,1121528813870170278),(1568,11585037213481465929757),(1569,157236269916174),(1570,58829979230222),(1571,616567892931491474929736138946),(1572,35063091988392191936053318),(1573,12322888965331752443921),(1574,73148055835491134084399250),(1575,873796744135131270),(1576,14020102020550418202669),(1577,1035946125889290374),(1578,8117553796213009236106),(1579,1040432681274695830),(1580,7158124910807975280774),(1581,8523413684433464967302),(1582,1008926719497068587),(1583,7895855044022946676817),(1584,69823878766432928203858114),(1585,599232499111764944048062873734),(1586,837768498281513018),(1587,34156102444226650631807002),(1588,8855274904080005603375),(1589,15369437304),(1590,1878064824006098994),(1591,576487143736950822),(1592,11437499272096421175334),(1593,29922832695026112912244742),(1594,132503702012077),(1595,128107534688406),(1596,1360113478899384337),(1597,136905573990589),(1598,127008760782983),(1599,15532735037343917735992),(1600,8929305058264664907793),(1601,8486511180284925698087),(1602,1121528813870399654),(1603,14020102020550821240892),(1604,1117012566838542363),(1605,16616688715103144019930474951534026758),(1606,13651113095330943262770),(1607,1504258906229702670),(1608,13577380161131920097297),(1609,576486593645559822),(1610,8590319638),(1611,4722830383871055749134),(1612,1008885488952279121),(1613,8855139787298715738200),(1614,1540279456911474743),(1615,1080966175620202523),(1616,1585337444088872989),(1617,1657386792527921232),(1618,1504264404458881038),(1619,100954161410866409458188302),(1620,163425616307353245215308726278),(1621,1089968428347703312),(1622,1089970077414260850),(1623,1026919682966675591),(1624,68915929865480813361356946),(1625,57128607958316401283940490),(1626,9187564045974489211056),(1627,8412526042313250930856),(1628,85221816000646),(1629,56826413423925238221193362),(1630,132506721845420),(1631,851283145722814630),(1632,1040455773099180166),(1633,101716571013289),(1634,127008760971335),(1635,1585337445162688600),(1636,123159598211216),(1637,9150287705671201398812),(1638,9150566928848098377817),(1639,36574175471427282584936465),(1640,9150634525731381903510),(1641,72846340947976033335263408),(1642,73148129599945581689782410),(1643,4543720312066008540204297651675183),(1644,282281160255261575416230772770),(1645,1504261105521393734),(1646,1504261105521393678),(1647,8966153565944704819334),(1648,1121521663957368967),(1649,106394622693016218626949217),(1650,119857237205085),(1651,1116971880478941265),(1652,133049028092010),(1653,1089950282781990928),(1654,56826413423925238221193367),(1655,8486321992267675230262),(1656,121510666248348),(1657,7969961829223346929810),(1658,1040455770549117063),(1659,1044962120163614886),(1660,96768768532615),(1661,9187577558973266985127),(1662,6789226075725338370219),(1663,6862981525173181964454),(1664,111225898316026438285582384),(1665,1121528814205984944),(1666,96768768688143),(1667,72846193360509896266252482),(1668,114907555831896),(1669,1121530463204958380),(1670,576519582350270490),(1671,599232500292505206097327055048),(1672,13355929156955920621615),(1673,1121523315976298665),(1674,70428415445186744212054163),(1675,16617053857904990317674203731435069449),(1676,1121499123834814637),(1677,136901480038566),(1678,9150422813659485626426),(1679,9150548930945954291766),(1680,118761685573767),(1681,136904768684215),(1682,1121514518809747640),(1683,1117015863091470423),(1684,136905372336297),(1685,1612345848116207654),(1686,131955691233424),(1687,1117015867252736089),(1688,1103483076057931942),(1689,9039854957905986379926),(1690,9187451444436852465814),(1691,6752183951195412414550),(1692,64684283645935392755212434),(1693,8597218685024632193218),(1694,1008889886528970839),(1695,8929233021562488823895),(1696,596756015381968140324941717672),(1697,96768768655499),(1698,8929061902373466046630),(1699,123709823844433),(1700,8929075413172348158118),(1701,128104850071694),(1702,1002761658176755697778466242579),(1703,13208386729564038815782),(1704,8560298174177856389209),(1705,1080963972637270070),(1706,19193520150),(1707,2596433185703174020308357112676381),(1708,9150431837357253959832),(1709,128106460790951),(1710,1932114615396401181),(1711,9187527987483609186358),(1712,1067455378080784550),(1713,103366375415984),(1714,74962293214230104172232872),(1715,96768767614991),(1716,338961451468460161550480105406048396034192),(1717,599232499111751435999570624679),(1718,4908912633630383511871285630451880),(1719,16175112368),(1720,114908562800774),(1721,614091105974070521880817033383),(1722,792729752825888902),(1723,101167351849095),(1724,55617340003333672558264463),(1725,1589832798050156604),(1726,75264635363083714307678375),(1727,75264635363083714307678358),(1728,7158129430351393734795),(1729,1008923971188162631),(1730,247605237042488134778759692312),(1731,14020034461607131578397),(1732,133056478109894),(1733,1121530463808970936),(1734,9187523484988258820246),(1735,9150675058121249792105),(1736,1026919682966675598),(1737,8486529193589360418918),(1738,1116991675178483832),(1739,833266548257185912),(1740,132506721910957),(1741,846824135148410040490903928854),(1742,1089988765688963158),(1743,981870491076845706),(1744,828762948696924329),(1745,132503500611645),(1746,3948013103322144882702),(1747,8412566580757278351528),(1748,1121528810917257389),(1749,56826413405907541311021203),(1750,968375087236792473),(1751,13651113095330339184727),(1752,111225898316026437949587473),(1753,122105197404640455812202525),(1754,136355684065397),(1755,9150675030637351862389),(1756,124806650757288),(1757,8412557571359201657000),(1758,564559297457987292910505246854),(1759,8412526040113757872262),(1760,102816686661805),(1761,134706416476340),(1762,1090003059340124272),(1763,1117012564825276509),(1764,68915745429567472613580967),(1765,846777896760860839),(1766,1116992770998689846),(1767,136901815558313),(1768,113643749955257346237980728),(1769,15089733908563463725062),(1770,123615100178949695544115210),(1771,12987084350772745043985),(1772,1914091971220734000),(1773,6899906541816393212043),(1774,8412557571359201697937),(1775,136904768413785),(1776,68915671629080378624761991),(1777,1589832798050058288),(1778,9187491977930661314694),(1779,1103498469489172659),(1780,824254950485901447),(1781,6936818046012461760659),(1782,1878064824006230066),(1783,968375087236792467),(1784,1040432681274720431),(1785,69823878640316744065187990),(1786,66528171753532),(1787,183632469221390),(1788,9187568547372878717108),(1789,75264561580611019096883369),(1790,136903694671989),(1791,127005338452137),(1792,66195846802871445708161179),(1793,1612345298024849446),(1794,5801383221123230849910526523416590),(1795,9187582063672540201140),(1796,1121529363692978356),(1797,1121529363625836713),(1798,11437499272096421175318),(1799,1103514964042612871),(1800,98967590600810),(1801,70374851567630),(1802,70374851567633),(1803,1026919682631098536),(1804,11142315338119512449041),(1805,119857236893723),(1806,1288149350664855566),(1807,75264524642109965081100456),(1808,8486484121854260568154),(1809,1008926170479853643),(1810,69519950035413760782459014),(1811,117657945169943),(1812,837769589873303595),(1813,1008927826593251472),(1814,9150593986729410773072),(1815,1008905284121591904),(1816,66526963761232),(1817,6862981525173181931655),(1818,837755298705260571),(1819,252231818252828686),(1820,963872585039691799),(1821,117659959230487),(1822,8486186851289478258711),(1823,3948013091778749390865),(1824,810742502202146832),(1825,1035926881885814886),(1826,569508638730345755353794609199),(1827,70126220951343372099403927),(1828,9150620988537844391975),(1829,1094502817254269129),(1830,23689814038),(1831,508960090381213718),(1832,3473521),(1833,183623408468015),(1834,1396163716999208998),(1835,1288061932712206361),(1836,166029477404710),(1837,14905496164052754554914),(1838,26391433494550),(1839,13355951674954057474095),(1840,972895731106341011),(1841,62129588011025),(1842,157233317101585),(1843,1288079525166833681),(1844,14942313113000029519938),(1845,1010193227901060127682560852034),(1846,20106703344300203978451324000880918562),(1847,15052993577442286829634),(1848,222109000056931),(1849,8560329705974331482306),(1850,74962256293718159898493070),(1851,123617129618052973334986786),(1852,931004057450475642616636162104),(1853,19194372122),(1854,1040455773099180175),(1855,1914089222441812010),(1856,1585329197751689233),(1857,940899114361949886706298396758),(1858,14351864159359312551942),(1859,1121530462734844057),(1860,70376328274008),(1861,10134487054),(1862,963872585308356635),(1863,9187564043776405405867),(1864,62129588420650),(1865,487304456093550977346198510397108112375842),(1866,9187573055923462774873),(1867,70375254491153),(1868,7895909104262985818198),(1869,1396207697397170198),(1870,117659959271447),(1871,74962256217116281148285014),(1872,14351864157160289263626),(1873,123709420912663),(1874,123709420126236),(1875,1360184397399375886),(1876,6494042126903344750730),(1877,481938492549734414),(1878,3948017612969287565329),(1879,1049465169229701263),(1880,614085967227338116651662868536),(1881,616566985757479882396976824496),(1882,4722884429816101527578),(1883,13872496542763753201720),(1884,29058351121),(1885,4722803382616403951633),(1886,576522881220706321),(1887,157233853874183),(1888,13577380161132121882672),(1889,70371965788198),(1890,14942159963120948363279),(1891,891425031574052344718489354278),(1892,11437526291494759424041),(1893,767614100285683728870908674075),(1894,70370489188366),(1895,64682254103208087754522671),(1896,136905574064281),(1897,1292559484488859662),(1898,69293027771476637598541722507666743322),(1899,8523269561548874842287),(1900,517976086736068650),(1901,616567288431679170616388640935),(1902,94907466065759236446699543),(1903,837766299459616934),(1904,4169446099148761063441),(1905,963849490866233359),(1906,576519582752784426),(1907,1010267275345448851108805279782),(1908,103916131229862),(1909,157236270161967),(1910,1121529363692970134),(1911,73146875104243433854066857),(1912,91284451747277604525563918),(1913,91284451747277604458414094),(1914,75264524651093524567433384),(1915,1089956879851757596),(1916,13651135613328006242354),(1917,1117012562409168989),(1918,70375254458385),(1919,1117012562409168984),(1920,72540862415685063356571670),(1921,66526963761169),(1922,66497856833793073716871316),(1923,9597616150),(1924,188022327369750),(1925,96768164479022),(1926,66497856824778177679360139),(1927,222849156487367541195838472207),(1928,1121528813870096557),(1929,72846193189353316532215976),(1930,131951059804241),(1931,871585048934530999472163135580),(1932,75264524651118264183087283),(1933,8855126276498826911791),(1934,1558308699096408093),(1935,871584749912737490003192111121),(1936,122407096840666035289022479),(1937,1103503417291497651),(1938,131956428775520),(1940,75264524642088524738650291),(1941,157236001628185),(1942,2028448957264014187361745726824454),(1943,56220806572745338796073047),(1944,68916815309192502525001883),(1945,1080943083996848216),(1946,7158165463545855164550),(1947,8412544060560386654376),(1948,10134487087),(1949,981863890114289680),(1950,1080983767806246939),(1951,8892123347438950645841),(1952,4722803382617142648891),(1953,70374851567638),(1954,4722848400468722704410),(1955,70372703838222),(1956,73148535320217816925634729),(1957,4722848401019082498074),(1958,1693423836756484184),(1959,1121528813870317752),(1960,981902378725490711),(1961,16617195854582279560451134473835200518),(1962,15571148995),(1963,576514084724908058),(1964,569521333742904006832356163752),(1965,599228873367202145806009942063),(1966,1089956879381831773),(1967,837769592356388891),(1968,73148609107194111763841193),(1969,576514084724990011),(1970,4496506894),(1971,75263602219316446341030067),(1972,13208337187767973240879),(1973,126456924520550),(1974,8412526040113757782044),(1975,70375254450249),(1976,1080962878159519856),(1977,594245071879327059109264850984),(1978,132506721951920),(1979,119853881761885),(1980,9187573055923462537397),(1981,1121529913448792245),(1982,156546505898354161178027518096747805097990),(1983,15680214380252062146574),(1985,1558304301049856011),(1986,1026919682966642856),(1987,108203104088588605979025455),(1988,157234122432526),(1989,136904768675993),(1990,508965587872096273),(1991,11142869348494382333999),(1992,1288131758479196207),(1993,1288149350664855599),(1994,10552519497145681395759),(1995,1085492316847087784),(1996,4722803382066648162318),(1997,29058351118),(1999,1414189110826229789),(2001,10552519497145681133615),(2002,1080966172666880043),(2003,554640663098802588404102332463),(2004,8264925050529462968416),(2005,8264789925497808879664),(2006,1080963428250927248),(2007,10552546500600698503227),(2008,10552519497145681043470),(2009,12987588777574201565208),(2010,8265105201113707978838),(2011,8855446079355330101334),(2012,72542412068313880431288347),(2013,157240296693789),(2015,981883686357368922),(2016,576522881220673553),(2017,8892339553210977190040),(2018,1080990361923018823),(2019,10552519497144875737104),(2020,2765620475205551811751204051491132168155103382),(2021,9150422813660022513722),(2023,9150269686876725846108),(2024,8265123215511143587928),(2025,1116978477548707933),(2026,1585337444088897624),(2027,157233317068817),(2028,1080949679992873053),(2030,1288077325338091537),(2031,10552222236475899895834),(2032,10552501459652729757722),(2033,5050919226832315765689456015073430),(2034,106394622792095409355104348),(2036,8929075414271926919334),(2037,940909392186893088302765359164),(2038,3813548622736005830078322310602781),(2039,481935743770640398),(2040,6789212565475876470904),(2041,70374583033881),(2043,981888633891168346),(2044,594277112176916846993019207767),(2045,463919145969459214),(2046,4888590609038706539568624537616434),(2047,1103500120501665942),(2048,8486470663287348846742),(2051,508960090314104854),(2052,8117396149881932038292),(2053,554663635309110194292663681168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b0a793c43d1039 0xafc16a8b9d04c6 0x6dc1228a65000a 0x2e74056841a9d87) (w 0x1ac0d782d50bbe 0x14945b182bf1a6e 0x134426780d30a4e 0x1a041938305140a)) (q (w 0x35a40ed85a90f12 0x16147768ec31db6 0xc9c5178305060e 0x1262035c561048a) (w 0xe041ac8ff71c0a 0x93c131826904ca 0x1b944fc8fb11f8e 0x338c3c7878513e2))) (q (q (w 0x27ba056c1130116 0xb546b1849984c6 0x22c18381b7060a 0x36641d1810e8a4f) (w 0x13345eb85a90a2a 0x1423e81df09a2 0x2b429382bf1ffa 0x3fcc0358561048a)) (q (w 0x6dc18282930226 0x1b42c28f39060e 0x13442d4861a815b 0x14069823f03be) (w 0xb5415f8ffd06f2 0x2b414781830702 0x91418283070526 0x2b67f9806d1e72)))) (q (q (q (w 0x247c697898b1239 0x128c1d08cd48a4f 0x134426683d10a2a 0xc2400580cf01a6) (w 0x13c44c34785981e 0x16a430f47899b2a 0xe8423a845909a2 0x15843c482871f92)) (q (w 0x16145eb8a050226 0x134c6848be099ab 0x11d426884cd0b52 0x44c2b087891f92) (w 0x1a0466a8a050b0a 0x44c18e87850616 0x127456a4cd58ac2 0xd45398287099e))) (q (q (w 0x33540ef8cd10f12 0xc742938785140a 0x158412280ad0616 0x3fcc0368f3900d6) (w 0x10c43240ad8226 0x239c4858897129e 0x43c22b823c95ab 0x26ec28a83a30742)) (q (w 0x25c26884cd0052 0xc1415f800b01a6 0x8f64c58960812f 0x273422bcb6b0acd) (w 0x60c1318e590e12 0x1cdc18282d50702 0x1cde2b08245063a 0x159c663823d1fa5))))) (q (q (q (q (w 0x2b41dc8f329377 0x3fcc0368f3900d6 0x60c56a43b98226 0x76c04b873709e2) (w 0xc141838293036e 0x2b41228e9f0ac2 0x3fcc0368f3900d6 0x13c47e940978226)) (q (w 0x60c4c68fe51376 0x3ce403580970616 0x2b403681131fe6 0x151427d40978772) (w 0x3b84556880d09f7 0x235448c8d2f1236 0x3b844b147378ac2 0x2dae473881f12be))) (q (q (w 0x335633385451ded 0x342677b898110b9 0x31bc4bd8fa50a8a 0x263456a85670fea) (w 0x134c1c0818304c6 0xd415f84cf05aa 0xa4c0db81df000a 0x35a61228305060e)) (q (w 0x33562b38cd51fa5 0x4cc7e98a5d12bd 0x3f2c27889751996 0xc2c0c1898d19aa) (w 0x1cdc04b83b91ad2 0x158479c806b015a 0x1ae0368ff30226 0x14f435284351401)))) (q (q (q (w 0xffc481888f128e 0x12c0bb40978876 0x3a244b140ad84a2 0x1aec4f880ac8773) (w 0x2b6041899f0d2e 0xc1c472830b1315 0x2b40bb81b70282 0x3ac35d80970106)) (q (w 0x267c4c78aad01d2 0x318a056c3b9192a 0x133c3ec8c0f006a 0x6ac7a443b9899a) (w 0x1e0c5da856a8e6f 0x20326b4c1790db6 0x318c3ec90011dfa 0x9140458d6901ce))) (q (q (w 0xa3425387371fe6 0x7cc0e885610226 0x1ac0d583231a8a 0x3ce40564d6980da) (w 0x1cdc6b481ad168a 0xc8c03681ab1a8a 0x1f6426640ad80d6 0x1f451680e718c6)) (q (w 0x7cc6a88d23103e 0x6ac1228d4503a2 0x129c26983230e6e 0x1ac05684f10646) (w 0x1ae03681130ac2 0x12941e887d70a25 0x362c55883051a46 0x2b61938f290b96)))))) (q (q (q (q (q (w 0x338a1e8c1831fa1 0x22c75544a7931a 0x19fc1e884a68faf 0x1ac0368585015a) (w 0x3d621e8c5610226 0x1f661938a2f1b52 0xc01a85151151 0x21e40ef839f0746)) (q (w 0xc1c1548dbb036a 0x14563ec8b1f18ea 0x35467e98183103d 0x35a64c78aad087a) (w 0xa1c6b48bb51c61 0xc74293878919a2 0x158479c85150616 0xf443ec8ff30226))) (q (q (w 0xf46036824500d6 0x149e6dd8ddd1a31 0x19fc51b8e4d0acd 0x15840738f010306) (w 0x203461a891a8f13 0x149c68c844504c6 0xc1c2da85a90566 0x28bc77683051be6)) (q (w 0x166a3c4c789064e 0xe025dacdbb1bba 0x1e3c1b789f11d4e 0x22c78a856b0322) (w 0x3a244a44c358ac2 0xc1c0db8c35176a 0x129a61ac305176b 0x26344dd4d698cfe)))) (q (q (q (w 0x30d41858d690306 0x1b403587891e72 0x1e261e881131fe6 0x258a4c6ce891ee1) (w 0x3f8c58f49bb847a 0x2c7a61ac327145e 0x26ea5dac245176a 0x30d45da830b1d12)) (q (w 0x1e24035806d0226 0xf4679c824507a2 0xfd41ce83dd1845 0xc9c58f82a91bf2) (w 0x206c67589808f13 0x25025dac81f1326 0x36546dd8db7163a 0x37ea611c2a91ee2))) (q (q (w 0x28da61ac3230356 0x15845568d698cfe 0xc8c146838106de 0x15146bd85669bf7) (w 0x25a6bdc95d10c6 0x263c55680e901d6 0xacc69b8041192a 0x3ce4183830503a2)) (q (w 0x1ac1e88dfb0646 0x60c25340979fe6 0x22c7558ccb0cfe 0x257c089867f199a) (w 0x15842c280ad09e2 0x1b404b806b0226 0xfe4026873e815b 0x133c1d3842b0852))))) (q (q (q (q (w 0x39c07480eb02ee 0x13a42698c950116 0x44c2b08d2f09de 0x13c44a788971216) (w 0x7464cf86bb0eba 0x1ac12280ad0fb2 0x401c48d40ad812e 0x16a45e943d1921e)) (q (w 0x36ec0068d1b0cb2 0xc9c33b8d23145e 0x6440a6816c894f 0xa1411c84a90956) (w 0x6bc1b68d190cb6 0x2f8c08385e1094e 0x1584073867f07a2 0x8e619384d30cee))) (q (q (w 0x3c8c6f384ab2015 0xc146f9852706a6 0xc9c51786770472 0x333211cc4d30ac2) (w 0xd4e72785310cfe 0x3334020847d1a6d 0x3f942a28531028e 0x1d54372878302ee)) (q (w 0x133c1d384290ebe 0x39c07480eb099a 0x2f8c045843b06a6 0x34bc485889712c6) (w 0x1b408985610472 0x13c4269806b0676 0x1060568ff3012e 0x2b4020878903a1)))) (q (q (q (w 0x25c035806d048a 0x1b461a81d08083 0xd4a056c041012e 0x174c6f9896301ce) (w 0xc8c0d681a909a6 0x2d146a483808473 0x6b41a9c1ab1802 0x2b411c81d10646)) (q (w 0x1ac04b84f10082 0x2352020c11300da 0x2d047c8406b9d9e 0x1aec35e8fa31f2a) (w 0x400423d899f0d2e 0x1ae182829300d6 0x340da80071b79 0x25e2da8b2680db))) (q (q (w 0x201a056c5b7164d 0x239c46f88e3199e 0x2c7c0f7838083a3 0xc9c31942398606) (w 0x11ee6ae873287a3 0xa34253c5cf1979 0x30d43ec45278352 0x201c43487fe8bc3)) (q (w 0x28e2666c5f310ce 0x5fc64f886108f6 0x3eea23dc8e312b6 0xa4c3c783050dca) (w 0x217c2a280430ace 0x23fc445894302fe 0x319c3ff4ccf91c2 0x33341368fb9100e))))))) (q (q (q (q (q (q (w 0xcc2628a4e98cf 0x1ff45518832999b 0x20826aec28f0cf6 0x3b8443487fd0306) (w 0xe046ae883f10d3 0x26441a34d5d907a 0x264629881450ace 0x26446dec67b1065)) (q (w 0x20f41028d5d06b2 0x3f424c8c0411056 0x26440bf85610cf6 0x251c02188609323) (w 0x35764718903111e 0x1ffa6fdce8d1fc1 0x39c6aa4e4d8086 0x213409a88d69c9f))) (q (q (w 0x348c7238eec9cb3 0x16ba723cab10b96 0x16d46cc8cbd0496 0x1a5c3e989f10cc6) (w 0x391c42186470d7e 0x20ac420883d040a 0x3bb2125c585105e 0x3a7e2e58d230252)) (q (w 0x1ffc42f8e191099 0x1a5c55689f10a8a 0x1b8e03e86e29c33 0x2ab270cc2631c31) (w 0x3bdc5674eab9fa6 0x263c3e98545085a 0x386475586bf155a 0x92c74f817f0312)))) (q (q (q (w 0x20f2125c9910082 0x21a6415883f10d2 0x333c23d818918cd 0x104125886902fe) (w 0x3fe07f82aa8497 0xe02155c5cb1a45 0x399c13186dd0d6a 0x11ee0a282051c7e)) (q (w 0x1ff40c187d71995 0x20ac41e883308f6 0x36b432084cc8d6b 0x335c49747d7820a) (w 0x23524c8c56109ba 0x2464406890f08f6 0x6240bf87d71322 0xaac020867b0d6a))) (q (q (w 0x3bca23dc24b09a6 0x3e7c66546b580fa 0x1af435a87fd0306 0x267c34b86bb13e2) (w 0x104415883d040a 0x1f5e12584d30556 0x133401e847501c9 0x26460828be317ae)) (q (w 0x28e2396c72d15b5 0x2354567c6dd13b2 0x37ec48c88531d1a 0x5fc4c8872d09ba) (w 0x161434087d70312 0x134c155847b0e6e 0x60c3fe447b8496 0x3eb41708b9c8e5b))))) (q (q (q (q (w 0x3f4c75e881e8faf 0xb5c095499192c6 0x235a633c2bf007a 0x3fe4494880f1dc2) (w 0x19ec2b08a371e5e 0x10423d886902fe 0x335e77088d4999f 0x333c5078919101a)) (q (w 0x134c3198d230b32 0x11ec43481890496 0x3ce409546338082 0x196c0ed84ab007a) (w 0x19dc12287d71a8a 0x174c4348d230ba2 0x10423d824b09a6 0x10443481890c66))) (q (q (w 0x3b843fe463388f6 0x333e415883f107a 0x24644068cd71235 0x5fc01e80e499af) (w 0x133c23b81d3076e 0x4145f184cd060e 0x2dac26e8ccf19ae 0x11ec4344eab89a6)) (q (w 0x10475581890082 0x3aae319847b0496 0x13341db80d318cd 0x4146d68be3099e) (w 0x2dac66784dd19ae 0x21a25b5c73709a6 0x18cc7558b6b0312 0x92e020824b08f6)))) (q (q (q (w 0x7dc23dc3791739 0x2d146a246338352 0x9b43084869945e 0x318a5b5c5b70892) (w 0x1334183803501a6 0x2f8e0828dad099e 0x3e22631c1052001 0x239c40f886500fa)) (q (w 0x2b5a633cdfb09ba 0x20dc4108043134e 0x35124d3c82d1046 0x2b3a667cb1f1ad6) (w 0x269e41089a70266 0x1aec4f886b50e59 0x8144d3899f0d2e 0x1ad6020882b107a))) (q (q (w 0x237c4a98ee1102d 0x17cc680472d92aa 0x20624d3c8191036 0x1ad2567c80714c6) (w 0x10c42e4d6b82fe 0x237c44388fb127e 0x318c31d86769d57 0x335a631cb1f0a0a)) (q (w 0x312c5674cd79ffa 0x1d741438b9d06b2 0x318c66b8f1b133e 0xab435a865f1fe2) (w 0x91458f82931d56 0x216a625c24b1ad6 0x161c44188f50086 0x318e149810f18ca)))))) (q (q (q (q (q (w 0x28b44d780e700d5 0xe041ac8acf00fa 0x1e0c1568c63050e 0x2c7c1498c4b0d7e) (w 0x1ae1258d6b048a 0x25ac4098e4d100d 0x35742db8b6b12da 0x1fd43db879900d6)) (q (w 0x3aac6258ad50d7e 0x35ac1228b1f0526 0x1f44d3406b8496 0x2b5435f8a2d0f6e) (w 0x39c09482931a46 0x7bc39683070606 0xe04131828d03ee 0x1cb60d581a906f2))) (q (q (w 0x35ac35a824b00d6 0x3232035c6b50312 0x2b3e4b0895b1b8a 0x321a5b5c5f319d1) (w 0x255c4a98c4b8c8e 0x3b0c1834c6392aa 0x19d46b181290522 0xb640d782d50fee)) (q (w 0x9143968b1f199e 0x35ac03586b50496 0x134c5f18c668523 0x333c16a8d631c32) (w 0x267c35d872d163e 0x1ad412582450522 0x1ad40c48d6b00d6 0xf9c05f8bb880d7)))) (q (q (q (w 0x28345a08ad90a3e 0x139c27686dd13b2 0x2a8c0a28e671e82 0x20f43fe8dbd0a62) (w 0xc9c42188370306 0x10403583251056 0x6dc3c2424b8c46 0x8144f880e704a2)) (q (w 0x20f434b8eb1145a 0x15840c187fd00fa 0x2104323882b0616 0x10419288430496) (w 0x3d2a125c06b064e 0x2084099883d06c6 0x1ac192882b0496 0x25dc42a406b8082))) (q (q (w 0x30b43fe424b95ae 0xdbc1c0818304c6 0x1614723883f064e 0x1ac41e867d105e) (w 0x1c643f942918082 0xa444108545155a 0x1614723883f0be6 0x20bc035883d0cfa)) (q (w 0x3eca148c3270082 0x1afc5ce878306de 0x19f42f087891802 0x10412288430522) (w 0x39c44a429180d6 0x3a7c0c48df3103e 0xc9433e8c6b18ea 0x1afc3c184568d6b))))) (q (q (q (q (w 0x28dc0c48f1688af 0x5fc2cc85610cfe 0x1c6603586bf0f06 0x2642396c5f30fe5) (w 0x1ad438c817f0312 0x1aa35ac06b0522 0xd4c3c447198cfa 0xc941228a2f0bc2)) (q (w 0x624673435380d6 0x1c641a98fd30fde 0xa4635a829102fe 0x1ff41a9c07d0a85) (w 0xdbc1c0818304c6 0xd647e1883e8d6b 0x21043238df50e5a 0x1ad441085450cfa))) (q (q (w 0xa440358561107a 0x10f421446b58082 0x1d7407384cf074e 0x3ac44cf8a2d09a6) (w 0x19f442086471316 0x197c2b087fd00fa 0x1ac35a830b0522 0x19fc41946b58082)) (q (w 0x208438c88411aae 0x20dc03586b50306 0x106020882d1046 0x6dc1c0808b1d4d) (w 0x4146d68307069a 0x2ab44f884dd1eb6 0x28dc148867d0d2e 0xc940bf85610cfe)))) (q (q (q (w 0x16ba020c06b0082 0x3a62035c1d303ee 0xa4635f8783135e 0x3db235ac9bf0499) (w 0x11247ec471990b6 0x1f4c556898f176a 0x13747db47858d7e 0x1e1632f85610f0a)) (q (w 0x294a4c8c36b0701 0x131428949af8352 0x2ac45a38eed094a 0x161415585cb1b16) (w 0x20fc26f891a937f 0x1ffc224886094a7 0x2d06535892a9547 0x2a8a5a3cd3d1231))) (q (q (w 0x19d25f1c98f15fa 0x31f2600cdf90fae 0x7444154c2d8c7e 0x1d1c056874283a3) (w 0x26fc2f04c678e7a 0x9c05349bf864e 0x29e0ca8e5a804f 0x2fca52cc3db14b1)) (q (w 0x25046c94bf3873e 0x335e1908d8c991b 0x382a673c0cb1b55 0x175c77a4ce98356) (w 0x340634f8d009a7b 0x8aa6abc5931e31 0x35bc512422b8d42 0x12e61cf84b8944b)))))))) (q (q (q (q (q (q (q (w 0x1eca5d3c49d174d 0xe7475947b38b1a 0x2a360cc8a8c9abb 0x1fb23b9c1b10ee5) (w 0xc9c6fc47ed8d3a 0x2d165178b449ad7 0x2baa6c6ca2f1db5 0xf5c25c46a18d42)) (q (w 0x12e60698d1487af 0x30ca575c3951ab9 0x1a6c3fd4c338d46 0x10566b784148ff7) (w 0x26fe4df8e9f0bc1 0x255268ac43d084d 0x2ed2567c963159e 0x17cc40c4bb58892))) (q (q (w 0x3576308860d0892 0x258c48d8dc514f9 0xbc6264a7d907e 0x8d470b4b7796ee) (w 0x205c7b78be8989b 0x263c1ff880d1012 0x20264cf876f155a 0x33440d583231ec1)) (q (w 0x364e2f9893697d3 0x194432783191775 0x198c334860d0c22 0x36ae7d389369777) (w 0x31046dec67b1241 0x3bc2620c6970d7a 0x914408896900fa 0x382e19281891bf3)))) (q (q (q (w 0x1b9470ccf2b1069 0x27843728e0b0d2e 0x382e0208acb0d2e 0x39c38b8ec502f1) (w 0xa4c16183050546 0xb9c260862d08d6 0x1fd43e486970dca 0x39c6cd4e478616)) (q (w 0x15ec49a8df30cfe 0x23c419d8c751c8e 0x24ec488887f1266 0xc2c3fa876b0082) (w 0x118414c88989b37 0x130431685f70bf2 0x1eb4323857b1a22 0x39363fa87c91596))) (q (q (w 0x6dc65e826318dd 0x393449a85af1b32 0x16d46cd88d9040a 0x199c3e9830b0cc6) (w 0x23c449b85850d7e 0x24ec323891110fe 0x12cc5c64d9b8082 0x1fd451687c901ce)) (q (w 0xc940c4881100fa 0x24f43238d9b1a5e 0x244449d8e0b1272 0x5fc42b44b38082) (w 0x2e360778133106a 0x206a151c3650545 0x27426cdc83f1fba 0x1ffc4108e0b80fa))))) (q (q (q (q (w 0x1f840b1868e9c9b 0x382c41e41638be6 0x39340b18e5b9032 0x1b943238d9b1fbe) (w 0x3a6635f86970fc6 0x3a7e40b8e0b1075 0x3a6440e8e0b1081 0xc6464580a09d33)) (q (w 0x45c07580e9062e 0x1afc4c2898b0d8a 0x203448d807d04da 0x244c4748853123a) (w 0x3a6674c883110ee 0x207c4218e0b123d 0x347274cce991c17 0x310c09988330cfe))) (q (q (w 0x1f434b86e51fbe 0x3a9e27288210ffa 0x3ac2218f2d1fc1 0x1a5c4c28c290dca) (w 0x13ac279807d04da 0x23a4429880d1236 0x3a9c41888771226 0x391a4c2ce0b1d32)) (q (w 0x130431683870332 0x93a614c7f50f92 0x32f425e826302de 0x16b46cc81b7074e) (w 0x396c2bd8e9f0b5e 0x1dac56589e10b0a 0x1a5c3728fdf0fea 0x3f7c099830b1852)))) (q (q (q (w 0x199c33185b51c9a 0x1a5c32387d30dca 0x21024c2c9850d7e 0x261675389851fe6) (w 0x3f8413281311489 0x1b2435d8c8b0142 0xc6407580e9022e 0x262c516899f062e)) (q (w 0x1f4474891310ee 0xa8c7f54117901a 0x1c5c23785490c5e 0x374c35787650e92) (w 0x3f8462181310266 0x1f8c3e484eb09e6 0x45c07580e90d76 0x28b44cf86bf0fea))) (q (q (w 0x214c48e880d00fa 0x21dc48988e91b3a 0x45e17389851062 0x45c4218ff3123d) (w 0x12cc0c3818f031a 0x2b8c33d8a20822f 0xc5e0c188108547 0x3bc51682a300fa)) (q (w 0x10408b8911106a 0xad409988d88547 0x39c35d830502ee 0x1f418cca2d133e) (w 0x6240bf881110ae 0x45c02082a3064a 0x1f433e88068547 0x12ce4cf86bb02f2)))))) (q (q (q (q (q (w 0x4cc259867d1c71 0x267c72686bb1fbe 0xa8c0c3818f031a 0x19f46fd44b3822e) (w 0x45c259899f0d76 0x45e151818f030e 0x4cc71c8895100d 0x37ec7ef8e4d0547)) (q (w 0x5da259c99f0d76 0x267c35d8a2d171a 0x1aec1518fde8d93 0x2362151c99f1c9a) (w 0x1f449c86c9137e 0xc9c12288111bf2 0x267c35d8acb13c2 0x62470c48958082))) (q (q (w 0x45c4cf86bb112a 0x1b2244ac0411222 0x2364488881100fa 0x261602088950cfa) (w 0x215c4dfc0ef15ad 0x26140c48183106a 0x19f446c899f0d76 0x225602088951222)) (q (w 0xc1a4c2c52b1a8d 0x1e240f98a459e72 0xc9c12285e11802 0xa8c44a8117031e) (w 0x22540c6818f030e 0x30a633f880e971b 0x366c2da8ec104da 0x300619382451802)))) (q (q (q (w 0x2ac42d780310779 0x2fcc6d485cb1be6 0x396c7ef81351802 0x267c51986bb1c9a) (w 0xc9c51785851596 0x45c0c6818f030e 0x61c1518b8d112a 0x45e44a818d031e)) (q (w 0x310c151c67f121d 0x267c35d8dfb171b 0x45c429880d00fa 0x45e44a818f030e) (w 0x19f40c781870965 0x45e44a818d022e 0x3e94259c26d1031 0x1ef46804895840a))) (q (q (w 0x3dfc72847bd8be6 0x3006472896112ba 0x37d2645cd1d11a9 0x14ec4264d9b8a76) (w 0x1742944df991ae 0x24ec51b8df49bf7 0x1f46214e0b927a 0x207449688631c33)) (q (w 0xdd41bb8d949c8f 0x209427288789c9b 0xdac6ca4987930e 0xdac6564e5b86da) (w 0x261c6ca4e9986da 0x35aa4c3c30b063a 0x249a74fc1ab03ee 0x3a9e25e8c37075e))))) (q (q (q (q (w 0x3362755c5f31a01 0x397c4db89b30b12 0x10fc6474cd98be6 0x267621f899c9d67) (w 0x1c4a75ecf0911d1 0x397c4d980bb0b12 0x17cc5318205068e 0x2de44b88b268177)) (q (w 0x2464272883c8e27 0x3b0613d81c69367 0x71c761c1cd1a91 0x45c76083810356) (w 0x25f44c04ecf8646 0x1f544c0497d9a02 0xd2c75483008fab 0x7345148d4304b2))) (q (q (w 0x3c7c2248de29d53 0x247c4b1895f103e 0x34e41824de3927a 0x34e667e8deb0606) (w 0x25f62f9864712f9 0x24ec49c8937126a 0x308e6118d389db7 0x98c6978f331db5)) (q (w 0x1edc7554edb84fe 0x1afc49c8937126a 0x98c76d817f0f0a 0x45c0e3838104fe) (w 0x219c0bf8d269db7 0x207c6f185f31fa6 0x24f448f896312be 0xe04131827f1db6)))) (q (q (q (w 0x2ed2693c117038e 0x1afc4c7823d0fa6 0x335211ecd2f0616 0x8f40c186bf0f06) (w 0x8f61928d2f0616 0x8f466ac98b1275 0x8f61928d2f0616 0x1f4c7e981831769)) (q (w 0x258c35f8aad131e 0xc94697823d127a 0x75c2ed423d9a4e 0x3b3c2c2823d176b) (w 0x236211ec117038e 0x2de2693c8d509ba 0x3c54148898f02fe 0x2de67458c568523))) (q (q (w 0x2502615c0011855 0xa4c6dd8acf1d56 0x308c4d982631a72 0x1afc3db827706fe) (w 0x363a611caf31492 0x20ea6f1cb271316 0x210276dc91709ca 0x3b866ce84e50c8e)) (q (w 0x378c76d85b70cca 0xe041858a7d94fa 0x3b3c35f87d31846 0x45c11e818d038e) (w 0x37046dd8d389847 0x341269cc9510702 0xdfc4c38a2d0422 0x247c42180ef1a72))))))) (q (q (q (q (q (q (w 0x3b3c08b81c71846 0x25f24c3c23d031a 0x239447188df09ca 0x25f6470882b11aa) (w 0x2c72611c36318c5 0x34246118d0116d6 0x26cc7558eda9a0b 0x327c5534d059a0a)) (q (w 0x3414553c91b107e 0x1edc3e987e30d76 0x25f64be86bf133e 0xc2c35f87d314f9) (w 0x29f64be82630702 0x2192682c13315c5 0x247c42188e71656 0x61c4c38a7d1a73))) (q (q (w 0x205a11ec23d031a 0x71a4c3ca2b175a 0x45c11e8585176a 0x35ec49d423d9d9e) (w 0x24e253ecb1d0c8e 0x318c6978a7d1936 0x199253ec6bf0fc6 0x17cc2a38b1d10ea)) (q (w 0x24dc4b88df50c8e 0x21fc49d893910ae 0x6243c2893111e2 0x1f4c3f18c6314fa) (w 0x38ba3c2c6bf0f6e 0xdd41bb8d2f131a 0x1e161ac878502fe 0x393449e8fd30fc9)))) (q (q (q (w 0x1e144b1895f0be6 0xa44717478586b2 0x75c7748d4890eb 0x45c0e38785131b) (w 0x1e1611e837b1d9e 0x1fa44bd89811c85 0x20942f984e50d1e 0x384443c8db71ee2)) (q (w 0x26061ac836b06da 0x17cc68e86470fa9 0x235447288e311be 0x26fc18d47d591c2) (w 0xb3413786c10e52 0x34240f48d9d19d6 0x1f4c6f18b1d1e9a 0x25b44cf86bb0d7e))) (q (q (w 0xb363fa87990b6e 0x2b5c2bd84b51651 0xc6e27288211082 0x26cc18d8d9d190d) (w 0x1e6435f87e3059a 0xb364cf86bb0fea 0x246c41f89bf10c1 0x1f8c35d8c63059a)) (q (w 0x25f43ea86bf133e 0x239a166c3591302 0x210c0778e5b1a0a 0xb36166891f10ca) (w 0xc6e0eb815b1dad 0x6340c782cd038e 0xdec1be8785030e 0x45c1738ecf047a))))) (q (q (q (q (w 0xb3650381c6847b 0x269448f4729864a 0x10b44c78cd48f0b 0x1f5659385b50c3e) (w 0x1f5448f89d11085 0x32dc11a825d00ee 0xc2c18e8a251ade 0x29840e38a070502)) (q (w 0x45c11e87291a5e 0x97c2c28e7c8fab 0x1f540e381d70502 0xc023eac23d022e) (w 0x96403b834b1d16 0x35bc6d381cd1452 0xdec11e8117038e 0x2892180c7d506fa))) (q (q (w 0x3f4c039497d9aca 0x3bdc3474073927a 0x260635f8afd0fc6 0x20d442b8abb11b1) (w 0x9740fd89811222 0x1b2446c49a58be2 0x269403b89811222 0x28942f880730be2)) (q (w 0x45c0e3837d06b2 0xdec1808a551a5e 0x28a2039c23d0faa 0xddc65b81cd1af2) (w 0x35bc039818306ea 0x45c0e3898d06fa 0x1ce11e87d506f6 0x2954512823f12f9)))) (q (q (q (w 0x2634039817f1303 0xdec1be8301038e 0x1ce11e81170faa 0x75417c8cb906ad) (w 0x32dc108825904ba 0x63c5308a071ac6 0x369a180c2811ade 0x63c180837b1d52)) (q (w 0x31f23eac2811ade 0x8d40488a670b0a 0x269612c825f1a86 0x255a04bc0970c3d) (w 0x224c483891d17d6 0x2b2c4c5876b139e 0x10b454884890fea 0x208204bcd6f012e))) (q (q (w 0x274668e84e506c6 0x2744429836311a9 0x2744770868e93a3 0x1e1404b86bf0fc6) (w 0x1a0428b8091001e 0x75c2f8823504ba 0x26940db8d7303aa 0x281c6b1830b196e)) (q (w 0x63c0c6818714c2 0x71c3ea82811ade 0x25e11e8073022e 0x25c1bd898d1301) (w 0x61c0e382810faa 0x1ce08b823d00e6 0x38ba04bcde31375 0x9dc13f827b17c6)))))) (q (q (q (q (q (w 0x25c45dd423d838e 0x204441a87b70fa6 0x1afc478887f1272 0x9fc33d8a37155a) (w 0x45c0398d2f038e 0x9ec43a478584c6 0x24aa3eac27f04ee 0x21d62db88e312ee)) (q (w 0x198c43a82911269 0x267c32287d30d76 0x19ec07082e50d7e 0xc140ea80e7021a) (w 0x1e143ea82ad0606 0x19f40e3827f06fe 0xa46697811700e6 0x24f44b18fc1103d))) (q (q (w 0x71c13f8d2f0522 0x2cac38c4291822e 0x1e166328879104a 0x2744348824b1bf1) (w 0x1f8c35d88750cc6 0x1afc4cf86450fa6 0x19ec06687670c86 0xc140ea80e7021a)) (q (w 0x261c3c282ad0606 0xdfc14881871a72 0x71c13b827f04f6 0xa4608b80730cfa) (w 0x38bc43c84dd0479 0x8f60e3827704f6 0x16dc30884491931 0x238c7f688608f0b)))) (q (q (q (w 0x1e163c289a68fab 0x1f543c2872d12a5 0x28dc32286bf0f6e 0xc14093867b05ca) (w 0xdfc131823d055a 0x1cc33e81c704fe 0xa440c6817f022e 0x21941568fec824f)) (q (w 0x24f44738d951fa6 0xa440bf818d024e 0x71c13b827b06fe 0x49e08b80730cfa) (w 0x2ed40eb863f0605 0x71c1bf827b024e 0x2132093c11700e6 0x16dc0c186690fb6))) (q (q (w 0x238c46c88df03a2 0x49e1be812683a3 0x21720e8c1d111cd 0x263c57e89930306) (w 0x2c9c2db8713047b 0x39b455642919a5e 0x24e4328864f043e 0x223c48189551ee2)) (q (w 0x34bc59386670522 0x2ab42ae8d508523 0xa4449e896305cb 0xa4669786bf0f06) (w 0x1c4e566898514d5 0x1e164d984d313a2 0x21723eac0ad0b6e 0x245c46f883b137e))))) (q (q (q (q (w 0x239c4df88648fb7 0x1f54412c91f1086 0x1f8c35d87db154e 0xa440c386bf133e) (w 0x358c18583250646 0x1cc093867d0702 0x236457e884c8523 0x2bf44df88348fab)) (q (w 0x215a43ac99f0d76 0x214a22bc87508ae 0x115e22b891115fa 0x1f5243ac4470e35) (w 0x1574403445788ae 0x157440447d591b2 0x202635f8783082e 0x1b244c2c09b1599))) (q (q (w 0x204441a89371776 0x60c3ea88091222 0x25ac4b6864f08ae 0x1edc3c185b7163a) (w 0x1f4c7a687f50f32 0x24aa22bcd2f0d7e 0x1f5649c84170cf6 0x24f211ec23d1269)) (q (w 0x1f5411e845705ca 0x1afc3c186231a5e 0x2eec04d817885cb 0x23844038e39159a) (w 0x26145dd44579056 0x26fc51687ff10be 0x1afc3e987b701de 0x5da3eac99f0d76)))) (q (q (q (w 0x3a345668bbb0136 0x1edc3ea8919101a 0x267c35d86bf0fa6 0x202604d8d008fab) (w 0x4cc2f98acd02ee 0x1f543fe8821107a 0x1afc3e987b708ae 0x25b44b5899f0d76)) (q (w 0x1e143fa87990b6e 0x1f6c55388250b6e 0x1aec1728187031e 0x19f435f899f0fc6) (w 0x17cc40442e580e6 0x215c49b8acd0632 0x8f45f185b71022 0x2b3218cc6bf0f6e))) (q (q (w 0x24dc36485f31012 0x6247da84dd1022 0x1afc3db818d02fe 0x137449a44578b6e) (w 0xc646938fb508ae 0xc660c6817f0312 0x246c49c84dd17c5 0x6340bf81890632)) (q (w 0x257c7e98a6a8633 0x1f8c18c893d12c6 0xb940bf818d0d7e 0x19f4148835906f6) (w 0x3a2c184429180e6 0x3b5c1918bb50c7e 0x75c12f815b00ee 0x45c0e381270522))))))))) (q (q (q (q (q (q (q (q (w 0x19ec6e3412780e6 0x260450342919156 0x38e425d42e58502 0x117470e831991aa) (w 0x1dac33386450c86 0x115e4cf86bb0fea 0x209422b8e1d1915 0x1dc3b3899f0d76)) (q (w 0x8d46b0825d05f2 0xc741918cb7144a 0xa046b782e50616 0x1e160f98ede88af) (w 0x24423eaccbd12fa 0x10b418c898f0d92 0x16d4321861f08ba 0x34bc7588b270c8a))) (q (q (w 0x24f218cc7f50ed6 0xc2c17c83191dfe 0xddc0c38a071a5e 0x1dc6b0876708ae) (w 0x1f54533823504ba 0x19f40e3867b0502 0xc660398127022e 0x97c67c8c2d0611)) (q (w 0x115e048828103ae 0x350c12f861d0156 0x71c14081d71ac2 0x49c08b83190cfa) (w 0xddc3ea431980e6 0x71c1408a0705ca 0xa0418d46c98cfa 0xc6419286c9038e)))) (q (q (q (w 0x1ce08b8073024e 0x24d449e87bd126d 0x1f440c41179272 0x18342f981278a86) (w 0x207a18cc6bf0f6e 0xd4c40b47bd86a6 0x1f6c1a989a68fb7 0x63c35f87b70f7a)) (q (w 0x71c08bc041022e 0x24da1a9c26306fe 0x1ef649d89391896 0x9b46758c871031) (w 0x1f474583049013 0x2024567881b0526 0x45c02087bd031e 0x2bcc52486bf0fc6))) (q (q (w 0x63c136881e9013 0xd64404893d12c6 0x45e02081170702 0x202632389711331) (w 0x5da412c93b1272 0x205c42e807d02c6 0x363c2db866112a6 0x18345b5866492e3)) (q (w 0x1f8c3e987b712e2 0x25c64cf86bb0d7e 0x1f42608bf51459 0x256c4aa881b0af6) (w 0x37424c0c9611b8a 0x25c4136881719d6 0x25c3e984d31302 0x20940c3818f0d7e))))) (q (q (q (q (w 0x398a412c30b0082 0x257c0c7881f04da 0x209449e897192c6 0x1041a98073022e) (w 0x202449e4825838e 0x2092404c93b1272 0x4d46d248258cfa 0x38447558f709303)) (q (w 0x261613d8263191a 0x94c1b58a7f06ad 0xaa4182830301ce 0x370435f87b7130a) (w 0x39c7838256931b 0x264e18183070696 0x38447b88db7190d 0xd641b58993039a))) (q (q (w 0x1afc3f1898d0702 0x39c53f498d9b82 0x36ec72d830506ae 0x396a4c9c95104f6) (w 0x264c1c0836b1d86 0x15ec2f985eb03f6 0x25944b1895912be 0x1ea44128dc1131a)) (q (w 0x9dc4c2498d95e6 0x19942db8e42930b 0x2e5a4c9cf711b6e 0x2814266835701a2) (w 0x261412c82fd05f2 0x25c26987b700e6 0xc8c4c9821106da 0x1f4c4c6830b063a)))) (q (q (q (w 0x2e424d2c8250d7e 0x3ac35549b3874e 0x1bec0bb8179016a 0x974027820b00ee) (w 0x87c1088ac70bd6 0x365c6ca857b0be6 0x258c4ac884312be 0x26944b288971216)) (q (w 0x1ea44c6831d0646 0xcec34b8af30dca 0x263633e8825048a 0x45e1a98117038d) (w 0x25042db857b0f2d 0x32b47b88db71b76 0x37040e68d951c22 0x6dc1548293104a))) (q (q (w 0x36b415a8105060e 0xd4e039898d064a 0x9ec7b8872f1309 0x25cc11e472f84ee) (w 0x34046ae8d92847b 0x1afc3db823d0b6e 0x237c611885c8f2f 0x238456b885e904b)) (q (w 0x61c4128d010be6 0x1edc34b86e50f2e 0x269a4c2c6bf0fc6 0x61c412898d9b62) (w 0x1afc3f187b70f2e 0x9fc1318293159e 0x1e5e1a98af31492 0x39c4c28ae71035)))))) (q (q (q (q (q (w 0x45c13f8797060a 0x207a3cbc35304c6 0x1e5c4b1895f1cc6 0x1e5e08b826304fe) (w 0xbfc0698b6f0b41 0xb546a282bf036e 0x2b5c1bb885e930b 0x2b324d2c8e11c22)) (q (w 0xdd442f49a78842 0x269c47089a515ae 0x6dc0e685a1145a 0x2614182830301ce) (w 0x1e6434b86e50b6e 0x6dc74949858fea 0xa642608303091a 0x17dc2fc857b0526))) (q (q (w 0x2b3c4718df50d1e 0x223c4818dc512b6 0x1e64631898512c2 0x2bcc3fa87e31492) (w 0x27724c2c3590d7e 0x6dc2cf85bb0b72 0x192c51a82011fd2 0x1a3c34985eb0c9a)) (q (w 0x15ec3f189950f5a 0x257c35f8e510be6 0x253c4b1895911ce 0x26144b288971216) (w 0xd4c08b838106b2 0x2634567498580e6 0x1edc3f18a49104a 0x98c0bf86bf15e6)))) (q (q (q (w 0x1e5c6d6829304fe 0xd4c0398985022e 0x2b540c6893c822f 0x36b4149811702fe) (w 0xd4c03989850f2e 0x1c4c1b18ef6822f 0x23942788809030e 0x1f8c323884112ba)) (q (w 0x1f4c332809709a6 0xd4c19285b70d7e 0x20923cbc1170616 0x1afc3f18973030e) (w 0x17dc2a487f29013 0xa640c3889910c2 0x238c4ba866509d6 0x37144ad883f159e))) (q (q (w 0x1e5c4b0888f1206 0x29244c9821f1012 0x1afc57980970fa6 0xc9418e830b06a6) (w 0x277204bc1170646 0x1a3c51a84970c9a 0x2d2a3cbc3631156 0x28040d287610c9a)) (q (w 0x13a43f78a351cd2 0x24f42ae8e810892 0x21940c1881f030e 0x225c2dd85b90f2e) (w 0x15ec2f9894f1216 0x1afc3f18783043e 0x2bcc5248e510f5a 0x16e45ef8acc8b73))))) (q (q (q (q (w 0x15ec4ca87ad0bd2 0x257c6ca8e510be6 0x258c4ac884311ce 0xc94191809712ca) (w 0x1cc2578117063a 0x19ec6fc409786a6 0x60c63441178d26 0xe041ac80bb022e)) (q (w 0x34044db826304ce 0xc6205dc6230be6 0x12cc0208937031e 0x2ec0208937031e) (w 0x1a5c35e85b705ce 0x1ea435f87e30f6e 0x111c13940bb95e6 0x1b0c0d287110e36))) (q (q (w 0x1c4c26980ad03d2 0xffc1bc8a37043e 0x29ac24b85b7159a 0xd6434786510b1e) (w 0x112479d43198be6 0x26c1378e04888f 0x20d4408892103c6 0x60c0c384471c5e)) (q (w 0x2b3418c817f06ee 0xd643478a6b0b6e 0x130c389426f8be6 0xdd41828643146e) (w 0x191433d826f055a 0xe041ac8a6b0d1e 0x16dc2f98d0104c6 0xc66073897684df)))) (q (q (q (w 0x111e56b81331db9 0x19ec18283191251 0x12ce470872f055a 0x1a5c35e86e5088d) (w 0x24dc278855c888f 0x60c0c3883d1032 0xd64223885f02fe 0x9bc47084b30702)) (q (w 0x25ac4b680bb038e 0x1e0c3db87e30f32 0x1a5c35f87f50dca 0x25c1a987670b6e) (w 0x33641b08c388177 0xc64493426f840a 0x3234156867b060a 0x188c131826f038e))) (q (q (w 0x2172137c6e5110e 0x14c429d8935030e 0xd64535867b124e 0x1eb43f1826f0702) (w 0x394434b86bf1466 0xd4c05d88df12a6 0x19ec49340bb812e 0x30e2137c8ab0a76)) (q (w 0x3b7456b4447840a 0xc1418c892a8967 0x238c39782ad0cf6 0xd8c0c388608633) (w 0x71c02084471272 0x1b944ad82630632 0x12ca18cc8e30d2e 0x1af43728861193e))))))) (q (q (q (q (q (q (w 0x24e2223c8e30d2e 0x61c4ba881b1e06 0xd64223817f0306 0xd4c05d83190702) (w 0x3f2c0e840bb812e 0x306426641d191b2 0x19ec46b8b4908ba 0x1ddc4bd86650c8a)) (q (w 0x340426987b70f76 0x17cc2db830b137a 0x193c2a3868c8633 0x110e2218874888f) (w 0x235c09a83e70a41 0x1a24279867b0e92 0x1ddc4bd86650cd2 0x110c30587b70f76))) (q (q (w 0x17cc1b281a50d66 0x9c443788d111b6 0x213422381170632 0x7440c78187100e) (w 0x20ac2f985b70616 0xc74632821f064a 0x25c3b380730646 0x69208bc3530176)) (q (w 0x63c40382710886 0x193c32884f111b2 0x183430586650cd2 0x1fac3f48a3312f6) (w 0x3194415821f022e 0xd4c46d88d110de 0xc8c192831d0616 0x45e2f985b70176)))) (q (q (q (w 0x1ff20e8cccb10ad 0x26a2138c4f10892 0x2484408809b8136 0x742138c18304e2) (w 0x7461388a371156 0xd8c42a809b0ffd 0x744389818f030e 0x19ec2698acd0be6)) (q (w 0x28cc37287e30c1a 0x394434b86bf015a 0xc2c04b85f3022e 0x26e2db80bb064a) (w 0x92c1b1853b0229 0x24a40c3885f028a 0x1b6427889370cf6 0x20f434b80ad0dca))) (q (q (w 0x25c1a9809b11c2 0x26e05d83250616 0x9bc42e81870479 0x254c2f986bf0fc6) (w 0x25c1a9809b11be 0x2bd204dc0bb064a 0x24ac29d813b0bca 0x1f8c4ad83630cf6)) (q (w 0x2b65798a0d0d7e 0x61c49c89751e65 0x238c05688610306 0xd4c05d83250136) (w 0xa44432409b812e 0x3a0433d892e815b 0x61c0c1893d103e 0x2b435f878312c6))))) (q (q (q (q (w 0x17cc47386bf0fc6 0x25c04d896312be 0x2db440d409786a6 0x2b60c78c9f0137) (w 0x3bba05dc3631be9 0x9dc1c041158356 0x12641c0411786ee 0xc1418381b7069a)) (q (w 0x71c0458c9501ce 0x1ef41b286b283a3 0x1edc3f18749136e 0x1afc27984eb0a92) (w 0x191c4c5821f0e5a 0x21fc41a8e2f0be6 0x215c49d893111e2 0x58c3ff423d926e))) (q (q (w 0x58e40e881919d6 0x9b412781b70bb5 0x1b943f1817702c6 0x161434b86bf13e2) (w 0x10411e818f0116 0xc8c192831d0616 0x74604b81d1038e 0x2db411ec67f1e79)) (q (w 0x63c40d86970dca 0x74445880411272 0xc8c0358ed683a3 0x7440eb8bb502b6) (w 0x1ef2035c0970b0a 0x215c46c836315ee 0x3e6c7dc854283a3 0x7440c7808b0d2e)))) (q (q (q (w 0xd8c705426f8082 0x71a138c85711b2 0x20f2137c06b04de 0x398c4c580a50232) (w 0x3ee40b18c01087e 0x1b9436587e302ee 0x46604586970d7e 0x32520b1c26d1339)) (q (w 0xc940e8818f0232 0x71c020826f0616 0xc8c39b411980d6 0x9be2c28bb483a3) (w 0x25c03581d10232 0x327c371881a8233 0x71c0208939031e 0x1ac0e8811904de))) (q (q (w 0x310449b406b812e 0x297433d8a368233 0x215c46c89370266 0xd8c099834483a3) (w 0x206c35d8e648523 0x24e451c818f0e66 0x238c430895b193e 0x31a473188e08633)) (q (w 0x26821a9c1c7100e 0x63c1a9867b0116 0x19f40e3804103a2 0x71c020831900d6) (w 0x176a0e8c06b0cfa 0xc0c76b863f04f6 0xc2218cc1d702b6 0x2ed46a1863f0ada)))))) (q (q (q (q (q (w 0x75c18c832306fe 0x25c039806b03a2 0x23844c088d680d7 0x3ea449c41d1909a) (w 0x60c0e38041126e 0x3eac49c4353830e 0xd4c0354377926e 0x24e44b48daa80d7)) (q (w 0x9ec76b435391b2 0x9be13783e78646 0x1ac04b81d702b6 0xdfc6a1856c8887) (w 0xc6631f83190612 0x56c1f38bb50886 0x25c039806b03ae 0x24f44b888b480d7))) (q (q (w 0x110e03588b50082 0x9ba0b1c07d02c5 0x25c221806b121a 0x75c1f385db0632) (w 0x25c035890d0886 0x15ec6f6406b80e6 0x24dc57982930c8e 0xc946d689351276)) (q (w 0x1cc0e381910082 0xc145d19000812f 0x29240458a2d01ce 0xb42137c64715e6) (w 0x9a452342d18ca2 0x257440e80eb05a2 0x241c4a5884110c6 0xa4c0db825104de)))) (q (q (q (w 0xe04182830706b2 0x5dc13180e7016a 0x6340458543145a 0x1a5c4f8899f0d76) (w 0x25e04b8073038e 0x2a2c05acd210611 0x133422e862f0526 0x9be323898b09a6)) (q (w 0x39c137867f1c8d 0x25c185808b145a 0x2bcc524899f0d76 0x9ba04bc073038e) (w 0x28b407385150616 0x24ec579807d1492 0x29840e380411022 0x25c0c3836f02fe))) (q (q (w 0x25e0358073095e 0x1332137ce4f0609 0xc2c4c584d31e72 0x18b422e829304de) (w 0x15ec35d8a490c56 0x24dc4cf8af30c8e 0x71c02089351276 0x25e0398097031e)) (q (w 0x199441a84eb1131 0x9bc18583251316 0x17bc1fe82930532 0x81468885f90c5a) (w 0x24ec49b86470af6 0x236449a88f110fe 0x1aec35f87d30082 0x2bcc52487a9133e))))) (q (q (q (q (w 0x15ec093426f838e 0x2bcc52486470c5a 0x218c14888e4824f 0xe0413187db024e) (w 0x2c7c667829305aa 0x71c34b86bd14aa 0x355407383b8824f 0x267c35d898b09a6)) (q (w 0x3e7c4ae42d1838e 0xb4418cc86311ca 0x1a5c35e81270616 0x9bc0c78187038e) (w 0x25e04b807300d6 0x4cc497867f11cd 0x1f435d81771886 0x63c432881f133e))) (q (q (w 0x22d4020893d030e 0x215a04bc097024f 0x24dc4908a371592 0x98c6b78df284df) (w 0x31d4516854301ce 0x16b46fb861e85a3 0xc2c1bf86650b6a 0x1d74723864705a2)) (q (w 0x1afc4cf87d30d76 0xee65c486dc85a3 0x9bc0c7808b05a1 0x25c02085850cfe) (w 0x10e41da426f80d6 0x1ac45bd8ae10e9a 0x3ac0bb81431c46 0x1f451686e501d2)))) (q (q (q (w 0x248440888350d2e 0x5fc478887f126e 0x10413781870306 0x1cc257867f038e) (w 0x2bd2137c0970b32 0x4cc46c827118ba 0x10446c885706c6 0x16a46cc4271838e)) (q (w 0xb5422e837909a2 0x98c14983810c5e 0x29242a18305060e 0xb4651680e715e6) (w 0x1334221c47519a5 0x19946b784d30b6a 0xb44185837f0cce 0x191c51680e7140a))) (q (q (w 0xc6435f87d30116 0x9c434b86bd0d02 0x71c035809700e6 0x9a40e5427184de) (w 0x1abc12682510dea 0x5dc490814118ba 0x27c407480eb1cce 0x267c34b8a2d0d76)) (q (w 0x20d403e887f11e2 0x60c0bf88d91022 0x71c0208271030e 0x25c2cc82e704de) (w 0x2fcc1d24097824e 0x215a093c54b0a9a 0x71c02088d90232 0x6ac19189ae8233)))))))) (q (q (q (q (q (w 0x213470c88068397 0x1aec7c9826991ae 0x19ec0c7826f933e 0x25c33e81c70232) (w 0x1aec7338dbc8233 0x60c46c8811133e 0x71c0208119030e 0x9a204bc0970cfa)) (q (w 0x235c42688e10772 0x17fc37c87148233 0x7f420382cf054a 0x5a409c86930d22) (w 0xa4429d834702d6 0x4e642f883d06c6 0x3bdc3f98bb30f21 0x38b2134c13510ca))) (q (q (w 0x24bc49686471e7e 0x9c41348a2084e3 0xd341824269946e 0xb3e08283250e52) (w 0x3344168c0771a95 0x332c073861f1886 0x105c571842d0d76 0x22ba18cc791133e)) (q (w 0xc6449b44078efa 0x9c413482cf1a1a 0x19fc1408245146e 0x9a60358073012e) (w 0xdec6d3834d1b41 0x2440a6835684e3 0x96412e81d505f2 0x28941348c4d0306)))) (q (q (q (w 0x298450383011ac6 0x25c1408d6f04e2 0x26e422c426980d6 0x2fa4055861e84e3) (w 0xc9417e825d0322 0x1f541728d61046a 0x9a414081cb144a 0xb3e0358073012e)) (q (w 0x28145f4844318a5 0xb946b081d505fa 0x72c5128d6f0d02 0x1ac04b82cf0502) (w 0x187a167c26900e6 0x358417e8be904e2 0x1f5453381170c02 0xc8c08a42718502))) (q (q (w 0x61c0c18270822b 0x25c0398269059e 0x3ffc321426980d6 0x187c4dc83a508ee) (w 0xbf417c8a0519a2 0xc8c53386011ac2 0x19f436487670faa 0x35bc122807304d2)) (q (w 0x1ce03580970502 0x115c2c28c7d0121 0xc74626861d0156 0x97c6a183e71dae) (w 0x1cc0eb825902b6 0x1ac04b82811ade 0x1ce58d8b1e80d7 0xe9c3188a790b45))))) (q (q (q (w 0x25e26684cf08ba 0x14cc3e089d7115d 0x6dc5c342698276 0x2b60c380ac84e3) (w 0x385a167cad710b9 0x7346a142e58422 0xc6604582508603 0xc9615a89eb1529)) (q (w 0x110e0cc819b0c61 0x962180c27d0601 0x2cb2223c27d039a 0x15146fa445781a6) (w 0x12ce2518b088933 0x3df2275c57b1781 0xac5c3446b88d6 0xc33d867f181e))) (w 0x7d417244f3800a 0xfac25f04c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,10847144907794660253719),(18,127242025229758921382625287),(19,114910240563337),(20,109412682498185),(32,100613904670767),(33,30226724455986043375861789),(40,126033247002113479417102347),(41,774704907479539853),(49,68010231737543660301041803),(53,16644497536),(54,1026919682631073959),(57,8486331036855090684078),(61,10035389090458142646279),(73,11678122127),(74,117659959230615),(75,7505377983709173572520184189345890),(77,1288161444487888922),(83,1819518574713471015),(86,1288161449924313200),(89,436899197003194390),(90,7969961814379671502983),(93,544998783004925981),(96,127242468005662085500534803),(107,8458230325794783869908324549107738),(114,534855084556336815274632355976),(126,118477903405421912725274630),(127,828762948898070675),(135,1026919683100868776),(136,13577312604388663763017),(138,1089973376687399081),(139,101166815223965),(140,8043618171439626534959),(147,72846304054487886520344770),(156,284378443695651270381714170694247011951739059566927898),(163,1825580289944514897476308764278790),(168,707150362641645626),(171,102265051635847),(172,119857237680263),(173,15503745190),(174,316949224343213723158590046230),(175,119859250946183),(177,508965585724760081),(184,117660227911766),(201,80273610948643),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,14905419600110310195234),(211,873797843311214726),(218,107214464712872),(221,2089335797133173826439968242941962),(227,1425454),(228,10847144907794660253702),(229,1085469777059979420),(232,65893320060398236202090510),(238,819750800968704134),(239,1035923583082487942),(240,1035927981128999046),(248,102266997956777),(250,68915671633582329186009230),(261,10994520702001000833034),(262,10994736874783114616842),(263,10994736881380184383498),(267,102266259734699),(268,95669055742090),(269,102266125508746),(270,102266259726474),(277,1585333595798208585),(284,8486349051803691532462),(286,1080966725376016411),(293,1288149350664855574),(308,4169446099150908645405),(311,8043618171439627108399),(312,837765747488931879),(324,1121515068766748853),(328,172627285393437),(336,9187568541327712297144),(337,117660294266966),(338,11289920813158069854226),(339,11289920815357093109778),(341,1121528813870317751),(348,837769598330101906),(349,1089973376620331187),(350,1089971177462849682),(351,1089973376486105234),(356,36272091640008663909163026),(358,132503769120814),(359,10552573523844911292438),(360,128104850071567),(384,1085468127255666827),(395,123155839189008),(396,166029410254886),(397,1040432681274704047),(402,73450729886136376067539078),(414,75263601773416646682837072),(425,72543814155987970228486191),(430,2596396037224723877487777549729826),(443,1080987065535692848),(454,14631395466),(457,14794739153262386675778),(469,136904768684201),(474,12027736550504451858438),(476,157787099979805),(478,117661167575174),(479,126457260597382),(485,13208332681419164295238),(488,1121529913381937335),(490,1121528813870252208),(491,136905439715529),(493,16711983320),(497,247615514129579596624601300998),(499,1040438178832834729),(501,878300895263449260),(504,12175328519691929477130),(505,13691871370),(506,1080992019110232232),(513,133605024809046),(515,1932103070188789786),(516,783706608773414958),(522,8892326058356624605360),(523,6510305368),(545,203417369329699),(546,968382784086392978),(547,1085468127255675049),(550,1094498417932353582),(553,1008927827197329617),(555,116010826260627),(565,19109680895795185690677187267669344262),(567,12470404365078758055954),(568,12470512453119216607250),(569,12470512453668838203410),(573,75262495284063785746530460),(576,1089990970954121427),(577,65894427117316265315844242),(578,1089988771796639890),(579,1089990970819895442),(586,134706416525492),(588,544998783340478493),(589,124523639479311455545344020),(595,1085494515601866921),(601,69521389057112789134934210),(604,8597218682273772396691),(608,576524531696156754),(609,119861331779735),(613,118761685803158),(629,13355960682153648021546),(633,986388935453491335),(635,2434136767347830231678982132613144),(637,963850041360621654),(641,10552519497144875737110),(644,4722884453457749278807),(645,9187505488733100589209),(648,4722888963655520280658),(659,16175128745),(671,123314123386407213708361757),(680,8412710713539151020189),(681,134706416484541),(682,8412728729037172129949),(683,819754099772031030),(685,123160135155868),(702,194620672491619),(703,194621209362531),(704,194621209395299),(705,7017998479299053705291418459914246),(706,1982691),(717,102816686669997),(735,13208413748962376736809),(738,13282160193960348811304),(739,13282196222757367775272),(740,13282196226605859799080),(745,136904701575337),(748,72846377841457033391915177),(749,9150666051479267508390),(750,1117020816129196200),(751,16108069036),(752,75264561580636308132782254),(754,7708172342584394489531290641326106),(769,837771247731761298),(770,15906611372),(784,1085497268139327673),(786,14563418203),(793,75264229291519162862346396),(797,134704335896755),(804,549957784193497929607120731413282958934050),(809,122105824837159730362515490),(813,134706416484532),(814,136355885252788),(819,576527280542253112),(837,173174826385422),(843,3539072),(848,193522167455817),(850,14351864145614343323654),(851,2213875024314650247182),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,216198623455821838),(859,1508763056686546982),(860,31435871654542306642878486),(861,3514655),(862,3547451),(863,3383424),(864,14499591230488700059682),(865,14647165183078376472610),(867,3481873),(870,14794739135668052885538),(871,166029410197518),(872,3449113),(873,211692274780913678),(874,3416349),(875,132503299317935),(877,3383583),(882,3547423),(883,14499591248083033849922),(884,3187043),(885,3186987),(886,3219787),(887,14647165200672710262850),(888,9187573042176412975271),(891,3350823),(895,70375254392861),(896,3383599),(899,20334166030),(901,316946806048744545341571121166),(908,810742502202245148),(909,14942313105852063088706),(910,4685796227187843842207020426387478),(911,8265105177470314979345),(912,3449143),(915,3547447),(917,3383611),(918,576524531562012764),(920,1360184397399408654),(922,981870486714032187),(923,8929264565456276480169),(924,3350845),(925,80273610948709),(926,1035908187906162790),(927,2028448957264014187361744988487686),(928,1089951383434608754),(929,1080944184179867760),(930,702641815480746012),(931,1116972981198831736),(932,15052993570294320398402),(935,80273610948714),(938,3383631),(939,1288079527045947421),(940,2744631),(941,972895725602603025),(942,3514703),(944,3187027),(947,1884387),(948,38689426693844865963917334),(949,3449175),(951,3514711),(953,75264524556531677361733805),(955,3383643),(956,2842911),(958,3514715),(960,136355079839911),(962,8597020504648110669993),(963,13023977843318680387640),(964,616567288431679148076333121704),(965,3023201),(966,136355885326525),(968,6510305360),(972,3449191),(973,11585073225236054728730),(980,3416427),(982,3481963),(984,122408203798455938494070850),(985,277331515939597768003812868140),(986,4949472500775224442290482588057747),(988,1666398390298755122),(991,4722776358269995270214),(992,193521630584924),(994,3383667),(995,1711471770840498284),(996,3449203),(998,297140974714950986839901093940),(999,12323460919185893883918),(1000,73450729886136926427553966),(1003,75264672256571311836741776),(1004,75264524637584925044097192),(1007,1657386792460812385),(1008,14020070494803673833564),(1010,70375992688700),(1011,1414180314733232157),(1014,63778184716348),(1015,70375254491216),(1016,3800421136336173637649),(1017,70376529690716),(1018,3440768),(1019,136905573990583),(1020,132506990280785),(1021,62129588273200),(1024,74962293182703809416757448),(1029,9039931532844889342146),(1059,1558304301049856059),(1060,9187568547375093317812),(1064,1085489020191482041),(1075,4169450602750334599185),(1076,616567288431679147526644490420),(1078,819735405792378934),(1080,837749804301860922),(1084,963869287847886934),(1086,981864992377716826),(1088,1008886590141939808),(1090,2842752),(1092,576519582350270546),(1094,1085489020191482032),(1096,481935743770910742),(1098,72542412014223955658661931),(1101,576517382991380494),(1102,1121523863249158325),(1104,1657386792259428400),(1106,252231819058159630),(1107,12765561280206010277917),(1108,7969961822627082592394),(1109,14020102016151365050397),(1110,136905506881717),(1111,1558304301117038618),(1203,1094495120471548102),(1204,8264925050529462878257),(1207,1026942225639678146),(1211,157236270161942),(1212,2941215),(1213,3449209),(1214,9150670554525783654568),(1215,1008908577555570715),(1216,3948013103322346209294),(1217,1035947773545725979),(1219,8486340029208656347238),(1220,74962256293719262832951494),(1221,66528171720760),(1223,70375254458448),(1224,102816686710960),(1226,3481959),(1227,4722884455657577693222),(1228,576527280542384184),(1229,11142297321521979711530),(1231,3506304),(1233,576491542320398358),(1236,157236270161934),(1237,8855198355534348337206),(1238,11142315338119512449038),(1240,136355885252793),(1241,118761684787223),(1242,132506722082992),(1243,13577348635934796931113),(1245,9150675063618673508408),(1247,1288077326143430681),(1248,157233853964302),(1249,134702658117778),(1250,1044962122311065775),(1251,1121523864993988761),(1252,38690090857701260938379324),(1253,963850593868234838),(1254,3514721),(1255,3481935),(1257,1292603468309823568),(1258,11811659833),(1260,3416379),(1261,2580767),(1263,1085494516071653546),(1264,3481903),(1265,10588949044705714552854),(1266,1292563883072208918),(1267,396364600662245398),(1268,391843957598208026),(1270,2482304),(1271,576487143736918030),(1272,3547439),(1273,792729753295634571),(1274,1040432131183337622),(1275,9150593984536427307062),(1276,3416445),(1277,1121530462063755417),(1278,1589797059895279630),(1279,3800425643781877055505),(1280,14315123807345938333762),(1281,1008869545362612320),(1282,14430003350),(1283,132503769120943),(1284,481935189854076942),(1285,2892111),(1286,3416411),(1287,9187528005075795230806),(1288,136351321169966),(1289,2744607),(1290,157785287868430),(1291,16644833409),(1292,131951596937240),(1293,1121523865665331384),(1294,396364600662212622),(1295,299615645683329272013247643682),(1296,1008926173768187931),(1297,216198623187353614),(1298,9150670557827942449320),(1299,102266461053066),(1300,100617059377294),(1301,1035930179346415643),(1302,8590114830),(1303,16711983288),(1304,132505715417264),(1305,3481969),(1306,1630361895557636173),(1307,123159933321309),(1308,11585037195888474431514),(1309,1116994424628682904),(1310,132502963200105),(1311,1085469226834428073),(1312,15906472108),(1313,3122240455364105195389349438561857214248787978),(1314,828762947891232815),(1315,2170465435547780508135207559380998),(1316,3416435),(1317,11142315338119445266446),(1318,34758831188952051322503190),(1319,119311374540934),(1320,32340979549720044529565710),(1321,8855401009271242760281),(1322,1085469777127088284),(1323,1116994973847191595),(1324,1121523865262686420),(1325,13208332681419566800943),(1326,34156102421708652494954522),(1327,103915594293390),(1329,4722848401019082522671),(1330,9187564044322335940742),(1332,108208048306936699987705926),(1333,1711429987989159996),(1334,9187564043226448634064),(1335,1657386792460615728),(1336,8412728729038447247554),(1337,118211594215559),(1338,74962293209726508034818248),(1339,9187505493132019597506),(1341,9187568547375831777492),(1344,136903694680169),(1345,75264635363109006095352008),(1346,1914089222441615402),(1347,1914056233065988110),(1348,32340979549718945017839630),(1350,2028404386284037923462673126735878),(1351,40686628061198),(1352,8892357587952331268290),(1353,1121529363693240532),(1355,7261870236196289693586831184281622),(1356,777492239024432028772729323570),(1357,4169401060405654667278),(1358,136905573990569),(1359,819750799357165583),(1360,96216999378987),(1361,8855139796093801996316),(1362,4722803382067185033238),(1364,1414162721406165018),(1365,3394610777814538313753),(1366,70375254491224),(1367,576511335945879578),(1368,1121528813870399686),(1369,53332421525578),(1370,247615514018863101733507317766),(1371,127007620407462),(1372,1292566082363932698),(1373,3210003717241516040217),(1374,1121520016703504534),(1375,20871036942),(1376,391843957598208014),(1377,8929233021562958790748),(1378,2028466291749516060052333485178886),(1379,1630365194696540234),(1381,3473536),(1382,62129588469840),(1383,111834788989416825252872242),(1384,1558304301117038621),(1385,1085495068847743184),(1387,157234122432534),(1388,1558298803491651610),(1389,11585672273262237646895),(1390,8590319642),(1391,2744448),(1392,70373710807054),(1393,8590147606),(1394,70374851321878),(1395,8590114833),(1396,1657386792527921249),(1397,9187564041576979701936),(1398,1090003058870198353),(1399,121504625598552),(1400,1035925232752582790),(1401,3408000),(1402,576493741612023834),(1403,3121280),(1404,70376529690684),(1405,576509136654090262),(1406,70375254458397),(1407,132506722107596),(1408,576509136654090295),(1409,9187577559523492823249),(1410,1711434386572542012),(1411,576493191252230170),(1412,8486475169637500256450),(1413,4722911466257004249113),(1414,576520132105822237),(1415,118761685926023),(1416,15089733922307694616582),(1417,1950088878576943126),(1418,1121523865061089449),(1419,616567892894588977933727752392),(1420,1121520017039089872),(1422,544999334170386520),(1423,8486331036855090659496),(1424,1540287703315832914),(1425,157236001693722),(1426,130307229155533),(1427,576527279736946744),(1431,14942272563556993163270),(1432,1040455771153162409),(1433,4280153591239116816464),(1434,8560329705974331408578),(1435,1121530463808970968),(1436,136901479940246),(1437,62128917282904),(1438,1855553421731135568),(1439,75264118786712700272050370),(1440,114856808282388700995469372),(1441,1080992019110232231),(1442,75264561576132708304060583),(1443,1008923974476578905),(1444,190221619183645),(1445,916177787583101432530488442964),(1446,616567288431679170618536394952),(1447,1558296054712582203),(1448,7302553858654636807934968194465862),(1449,4722803382616404344849),(1450,62127373238289),(1451,43985162944529),(1452,1396163716999209010),(1453,118210788769875),(1454,190222692999197),(1455,69521536631065378811347138),(1456,806214706070511642),(1457,9187505488733838868674),(1458,576519582283071558),(1459,9187573055923462873301),(1460,1121528814205984976),(1462,19193348113),(1464,1666398390298886226),(1465,9187573055923462799573),(1466,2028456387322249135360833805762570),(1467,73148055835457595490033799),(1468,8523224525002308059150),(1469,576519582283071502),(1470,819734303528853558),(1471,43985431379985),(1472,1085463728873414798),(1473,1085463729074946190),(1474,981904030141407378),(1475,837765749099577482),(1476,229255355785245),(1477,7342218522535402225678),(1478,10552501483292229607438),(1479,12617908281),(1481,396364600662237198),(1482,1040450275608019079),(1483,7158129430352400441490),(1484,157233853972505),(1485,247615514129584100224161562642),(1486,136901815623856),(1487,70374851321870),(1488,70374851321873),(1490,1085463728604979342),(1491,1080987619922960528),(1492,69521315274641193637052610),(1493,1044962122311000233),(1494,8590147601),(1495,14462706768234112671750),(1496,157234122432529),(1498,74962256293718160435437736),(1499,1013431426824700108),(1500,282280555275775397087943393298),(1502,75264524642109967228797122),(1503,118761685434451),(1504,1630361895557619754),(1505,1089975025887764626),(1506,9187568547375831818456),(1507,7627077366491404415415201427030088),(1508,1558304301117038651),(1509,113652604392412726822567977),(1510,4722803382616403951638),(1511,14020102020550821240924),(1512,104580053358429769665429575),(1513,8929206035155875692742),(1514,1121523315976626377),(1515,1085494518957662409),(1516,132505110683753),(1517,70376328274012),(1518,132506990485680),(1520,132506722107537),(1522,183624683593798),(1523,1012735900393173226457181380626),(1526,119311374540951),(1527,15906463915),(1528,1089990971021205705),(1529,132506655137993),(1530,118761684885527),(1531,851280396406726710),(1532,7708053498225039626522321135951882),(1533,100957481266341228285886534),(1534,1666466566462398514),(1535,157786026164253),(1537,157236001693710),(1538,157785287901198),(1539,118211594469399),(1540,1049465169229701254),(1541,486442091439153181),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,911199133549168778855748345964),(1545,1121523315238314134),(1546,91282385702865980080119822),(1547,1094493471136735379),(1549,11585037196439035723823),(1550,8560329705974532849858),(1551,75264561580636860640370904),(1552,1121529364297220297),(1554,136904768684185),(1555,1288079527045980215),(1556,102814001610768),(1557,1338782651207984607975840436797446),(1559,1089990971155439762),(1560,15200693644017212915800),(1561,508963939007823920),(1562,1121529364296949929),(1563,12618090910408166268950),(1565,1040428282691272873),(1566,851283146125410358),(1567,1121528813870170278),(1569,157236269916174),(1570,58829979230222),(1571,616567892931491474929736138946),(1572,35063091988392191936053318),(1574,1067478468093370536),(1575,873796744135131270),(1576,14020102020550418202669),(1577,1035946125889290374),(1578,8117553796213009236106),(1579,1040432681274695830),(1580,7158124910807975280774),(1581,8523413684433464967302),(1583,7895855044022946676817),(1584,69823878766432928203858114),(1586,837768498281513018),(1587,5030631862443092946351995080081464),(1588,8855274904080005603375),(1589,15369437304),(1590,1878064824006098994),(1591,576487143736950822),(1592,11437499272096421175334),(1593,29922832695026112912244742),(1594,132503702012077),(1595,128107534688406),(1596,1360113478899384337),(1597,136905573990589),(1598,127008760782983),(1599,15532735037343917735992),(1600,8929305058264664907793),(1601,8486511180284925698087),(1602,1121528813870399654),(1604,1117012566838542363),(1607,1504258906229702670),(1608,13577380161131920097297),(1609,576486593645559822),(1610,8590319638),(1611,4722830383871055749134),(1612,1008885488952279121),(1614,1540279456911474743),(1615,1080966175620202523),(1616,1585337444088872989),(1617,1657386792527921232),(1618,1504264404458881038),(1619,100954161410866409458188302),(1620,163425616307353245215308726278),(1621,1089968428347703312),(1622,1089970077414260850),(1623,1026919682966675591),(1624,68915929865480813361356946),(1625,57128607958316401283940490),(1626,9187564045974489211056),(1627,8412526042313250930856),(1629,56826413423925238221193362),(1630,132506721845420),(1631,851283145722814630),(1632,1040455773099180166),(1633,101716571013289),(1634,127008760971335),(1635,1585337445162688600),(1636,123159598211216),(1638,14564253847),(1639,599232499111769452597506064552),(1641,72846340947976033335263408),(1643,1121523862846480534),(1645,1504261105521393734),(1646,1504261105521393678),(1647,8966153565944704819334),(1648,1121521663957368967),(1649,106394622693016218626949217),(1650,119857237205085),(1651,6936818040514165268627),(1652,136905439895721),(1654,56826413423925238221193367),(1655,8486321992267675230262),(1656,121510666248348),(1657,7969961829223346929810),(1658,1040455770549117063),(1659,1044962120163614886),(1660,96768768532615),(1661,9187577558973266985127),(1662,6789226075725338370219),(1663,6862981525173181964454),(1665,1121528814205984944),(1667,72846193360509896266252482),(1669,1121530463204958380),(1670,576519582350270490),(1671,599232500292505206097327055048),(1672,13355929156955920621615),(1673,1121523315976298665),(1674,1504255606821888014),(1675,16617053857904990317674203731435069449),(1676,1121499123834814637),(1677,136901480038566),(1679,9150548930945954291766),(1680,118761685573767),(1681,136904768684215),(1682,1121514518809747640),(1684,136905372336297),(1685,1612345848116207654),(1686,131955691233424),(1688,1103483076057931942),(1689,9039854957905986379926),(1690,9187451444436852465814),(1691,6752183951195412414550),(1693,8597218685024632193218),(1694,9187564044322940010673),(1695,8929233021562488823895),(1696,596756015381968140324941717672),(1697,96768768655499),(1698,8929061902373466046630),(1699,123709823844433),(1701,128104850071694),(1702,1002761658176755697778466242579),(1703,13208386729564038815782),(1705,1080963972637270070),(1706,19193520150),(1707,9187564044323208487091),(1708,9150431837357253959832),(1709,128106460790951),(1711,9187527987483609186358),(1712,1067455378080784550),(1713,103366375415984),(1715,96768767614991),(1716,123157852946525),(1717,1121529363692970164),(1718,4908912633630383511871285630451880),(1719,16175112368),(1720,114908562800774),(1721,614091105974070521880817033383),(1722,792729752825888902),(1723,101167351849095),(1726,75264635363083714307678375),(1727,75264635363083714307678358),(1728,7158129430351393734795),(1729,1008923971188162631),(1730,247605237042488134778759692312),(1731,14020034461607131578397),(1732,133056478109894),(1733,1121530463808970936),(1734,75264561576132708304052391),(1735,9150675058121249792105),(1736,1026919682966675598),(1737,123152886505568),(1738,1116991675178483832),(1740,132506721910957),(1741,544998782937825309),(1742,1089988765688963158),(1743,981870491076845706),(1745,132503500611645),(1747,8412566580757278351528),(1748,1121528810917257389),(1751,13651113095330339184727),(1753,122105197404640455812202525),(1754,136355684065397),(1755,9150675030637351862389),(1756,124806650757288),(1757,8412557571359201657000),(1759,8412526040113757872262),(1760,102816686661805),(1761,134706416476340),(1762,1090003059340124272),(1763,1117012564825276509),(1764,68915745429567472613580967),(1765,846777896760860839),(1766,1116992770998689846),(1767,136901815558313),(1768,113643749955257346237980728),(1769,15089733908563463725062),(1770,123615100178949695544115210),(1771,12987084350772745043985),(1772,1914091971220734000),(1773,6899906541816393212043),(1774,8412557571359201697937),(1775,136904768413785),(1776,68915671629080378624761991),(1778,9187491977930661314694),(1779,1103498469489172659),(1780,824254950485901447),(1781,6936818046012461760659),(1783,968375087236792467),(1784,1040432681274720431),(1785,69823878640316744065187990),(1786,66528171753532),(1789,8117553796209653702795),(1790,136903694671989),(1791,127005338452137),(1792,66195846802871445708161179),(1793,1612345298024849446),(1795,9187582063672540201140),(1796,1121529363692978356),(1798,11437499272096421175318),(1799,1103514964042612871),(1800,98967590600810),(1801,70374851567630),(1802,70374851567633),(1803,1026919682631098536),(1805,119857236893723),(1806,1288149350664855566),(1807,75264524642109965081100456),(1808,8486484121854260568154),(1809,1008926170479853643),(1810,69519950035413760782459014),(1811,117657945169943),(1812,837769589873303595),(1813,1008927826593251472),(1815,1008905284121591904),(1816,66526963761232),(1817,6862981525173181931655),(1818,837755298705260571),(1819,252231818252828686),(1820,963872585039691799),(1821,117659959230487),(1822,8486186851289478258711),(1823,3948013091778749390865),(1824,810742502202146832),(1825,1035926881885814886),(1826,569508638730345755353794609199),(1828,9150620988537844391975),(1829,1094502817254269129),(1832,3473521),(1833,183623408468015),(1834,1396163716999208998),(1835,1288061932712206361),(1836,981886983817609243),(1837,1116996623987441784),(1838,26391433494550),(1839,13355951674954057474095),(1840,972895731106341011),(1841,62129588011025),(1842,157233317101585),(1844,14942313113000029519938),(1845,1010193227901060127682560852034),(1847,15052993577442286829634),(1848,222109000056931),(1849,8560329705974331482306),(1850,74962256293718159898493070),(1851,123617129618052973334986786),(1852,931004057450475642616636162104),(1853,19194372122),(1855,1914089222441812010),(1856,1585329197751689233),(1857,940899114361949886706298396758),(1858,14351864159359312551942),(1859,1121530462734844057),(1860,70376328274008),(1861,10134487054),(1862,963872585308356635),(1863,9187564043776405405867),(1864,62129588420650),(1866,9187573055923462774873),(1867,70375254491153),(1868,1089975026223218802),(1869,1396207697397170198),(1870,117659959271447),(1871,1121529360404586665),(1872,14351864157160289263626),(1873,123709420912663),(1874,123709420126236),(1875,103371644061172647422779414),(1878,3948017612969287565329),(1879,1049465169229701263),(1881,12322934004626560786446),(1882,4722884429816101527578),(1883,13872496542763753201720),(1884,29058351121),(1885,4722803382616403951633),(1886,188030850195478),(1887,157233853874183),(1888,11879653422),(1890,14942159963120948363279),(1891,891425031574052344718489354278),(1892,11437526291494759424041),(1893,767614100285683728870908674075),(1894,70370489188366),(1896,136905574064281),(1897,1292559484488859662),(1898,69293027771476637598541722507666743322),(1899,8523269561548874842287),(1900,517976086736068650),(1901,8486466127797655748697),(1903,837766299459616934),(1905,963849490866233359),(1906,576519582752784426),(1907,1010267275345448851108805279782),(1908,103916131229862),(1909,157236270161967),(1916,13651135613328006242354),(1917,1117012562409168989),(1918,70375254458385),(1922,66497856833793073716871316),(1925,96768164479022),(1926,66497856824778177679360139),(1927,222849156487367541195838472207),(1928,1121528813870096557),(1929,72846193189353316532215976),(1930,131951059804241),(1934,1558308699096408093),(1936,122407096840666035289022479),(1937,1103503417291497651),(1938,131956428775520),(1939,1089950282312065105),(1944,68916815309192502525001883),(1946,7158165463545855164550),(1947,8412544060560386654376),(1948,10134487087),(1949,981863890114289680),(1950,1080983767806246939),(1953,70374851567638),(1954,4722848400468722704410),(1955,70372703838222),(1957,4722848401019082498074),(1958,1693423836756484184),(1959,1121528813870317752),(1960,981902378725490711),(1961,16617195854582279560451134473835200518),(1962,15571148995),(1963,576514084724908058),(1966,1089956879381831773),(1967,837769592356388891),(1969,576514084724990011),(1970,4496506894),(1971,75263602219316446341030067),(1972,13208337187767973240879),(1973,126456924520550),(1976,1080962878159519856),(1977,594245071879327059109264850984),(1978,132506721951920),(1979,119853881761885),(1980,9187573055923462537397),(1981,1121529913448792245),(1985,1558304301049856011),(1986,1026919682966642856),(1987,108203104088588605979025455),(1988,157234122432526),(1989,136904768675993),(1990,508965587872096273),(1991,11142869348494382333999),(1995,1085492316847087784),(1996,4722803382066648162318),(2002,1080966172666880043),(2006,1080963428250927248),(2007,10552546500600698503227),(2013,157240296693789),(2015,981883686357368922),(2018,1080990361923018823),(2023,9150269686876725846108),(2026,1585337444088897624),(2027,157233317068817),(2030,1288077325338091537),(2032,10552501459652729757722),(2034,106394622792095409355104348),(2036,8929075414271926919334),(2039,481935743770640398),(2040,6789212565475876470904),(2045,463919145969459214),(2052,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ca172c1d509e5 0x145bb44f38b0a 0x346c6788b428a2b 0x322a1c1871a46) (w 0x351a2aecd9113e6 0x6dc6a1456d89a6 0xe3c1c584c88b47 0x116e1eb845a8b73)) (q (w 0x17fe57f85931001 0x1862072c32b01c9 0x1cda195c5930b2a 0x32462a460b9662) (w 0x324294463f8016 0x19462bd8c488c9f 0xe92344c0c919e5 0x13fc27e8951121a))) (q (q (w 0x1b2627f85b88d27 0x22d4473816312c5 0x3182365c95f103e 0x345a36cc9670b72) (w 0x1b8e091812501b6 0x34a237cc5cb1839 0x172c2d7871383de 0x11dc59f47299c3e)) (q (w 0x190a397c4ff16e6 0x132239bc49f0952 0x1a644444797879e 0x212c52e88ca8f77) (w 0x2d0449447bd9192 0x1f6e18a883c8fab 0x28343f5c51f0fa9 0x356c454480193f2)))) (q (q (q (w 0x209634c86649013 0x1b7c4ec897b15b6 0x190c322824b0dba 0x131c1df85a5189e) (w 0x16d433e8cf10066 0x2c9453a487581ce 0x127c31e855f0b66 0x18f61958cf10992)) (q (w 0x295c43a87db1191 0x22c70d86b5040a 0x69c080867d038e 0x1cdc26386430cba) (w 0x2b4c67883bf0b4a 0xcc62785730656 0xa3c08c44c784c6 0x157c592861d098e))) (q (q (w 0x313c1df85a50e6e 0x202431e8cf10066 0x71c2b9832b15a6 0x1eec3a344c78cfa) (w 0x29d45ca887d0e9e 0x11fc24f855f164a 0x33c429584cd08ba 0x358430e45a58656)) (q (w 0x2e1c04880a90f77 0x18f42d28033098e 0xcac56988090cfa 0xdfc33b40a98ae6) (w 0x2c2459286350c3a 0x2a43978a6d0abe 0x2a62b98cf10656 0x1b7406b8bad0ffd))))) (q (q (q (q (w 0x63c508824b1c36 0x19740d7821b04ba 0x190c39b878d1362 0x16ac26680e7189e) (w 0x34840ce83bf08fe 0x14ac1228b871152 0x9ba06bc67d19e2 0x71c0c786cb0d32)) (q (w 0x35e054867d01ae 0x238c5ae869b1109 0x9be46b88e1109a 0x131e017802b099d) (w 0x35c2d2c18f0122 0x35e054867d04de 0xd8c42a88af10bd 0x1b744ec8a0d068e))) (q (q (w 0x7ec2d5ce1b0496 0xdfc266825d01ce 0x20240ce867908fe 0x11fe33e8b871a42) (w 0x24a442f8a8d0fcd 0x7f41018f651286 0x1ad44d681bf0372 0x1b744ec8e1b049e)) (q (w 0x7f670e86e113c2 0x9442d582ef0691 0x27644f081fd112a 0x1ef470e86dd0dc2) (w 0x386c23f81c70116 0x80e2d2818f0cfa 0x62c3728b991055 0x2b4423fc8070efe)))) (q (q (q (w 0x213447181351f1a 0x80c45b88d711c2 0x19f429580a901ae 0x8bc14082168153) (w 0x157c59280630c3a 0x15cc0c68cf3093e 0x350a06bc67d0016 0x24c26782811ab6)) (q (w 0xc0c6818f0216 0xcac56980d70016 0x1cd206bc0a90ae6 0x80e50688010a3e) (w 0x1cac3be87e30fd5 0x1ffa117c3470e66 0x3874117836300fe 0x18c0fd82030dba))) (q (q (w 0x33cc22e849f0abe 0x19f4295818d031e 0x33ca031ce1b0016 0x1b740c6820308ba) (w 0x386c03180771c3a 0x71a031c00b0a56 0x4d423f42038116 0x21344718f8d16ba)) (q (w 0x18c45b88d711c2 0x18e33e80a901ae 0x133c32087810611 0x224443e40a9899a) (w 0x35e07381090e9e 0x133469b86410169 0x2d660b84af01ae 0x81434c81391251)))))) (q (q (q (q (q (w 0x35e70d81c714ae 0x35c18089df0bb9 0x7ec36a89d913f2 0x41412585ab0dba) (w 0x19f431180a901ce 0x2d630380b505ce 0x29b458486350fed 0x2d4082c5730656)) (q (w 0x15cc678832b15a6 0x258a05ac52b00c6 0x1ac09cc6990d36 0x1fdc31b8542845f) (w 0x18c05a822f07a2 0x41473d80a8816b 0x19f446e857315a6 0x1a346fe822e8153))) (q (q (w 0x2a447185f30d36 0x1dfc3bb86e50fc6 0x2384426813515a2 0x14ac03180b511ae) (w 0x18e0c38cf10cfa 0x2a649288911289 0x3d0c516807f101d 0x23140768838816b)) (q (w 0xc260a2851e820b 0x114a1e8c9770ef2 0x2f4466d44539992 0x11fe1f487550eee) (w 0x24dc41a8e231555 0x2b9a2a1cfcf1182 0x203c41985a581da 0x19da2a1c543117e)))) (q (q (q (w 0x127c31a855910a2 0x2b4c0318a6d1a76 0x1ac2a145ab8656 0x14ac0bf85ab142e) (w 0x60c03184530ab6 0x2cf2229c0630ab6 0x2f6c495447f88fe 0x1ddc22e83088a87)) (q (w 0x15a40738783099a 0x71a059c69d0166 0x3bac2f680771542 0x1b943d688111352) (w 0x5143bf877b16aa 0x24dc71185f3169e 0x3c522d5c9391242 0x156c295847f0306))) (q (q (w 0x150e34e852b0a86 0x24a44ad843b0165 0x114c29585ab0a86 0x10f423f40b380c6) (w 0x156c2958183100e 0x236434e88e111ae 0x18e33e80b300c6 0x2c32059c1391109)) (q (w 0x4e449588550be6 0x27e40fe80d688a7 0x1b7435a86d513b2 0x71c0458e1d1c36) (w 0x10542aa82630502 0x13fc28084fd0656 0x18c33e86230ade 0x3ae43bf40d78c0e))))) (q (q (q (q (w 0x60c5a781451022 0x156c49089371c46 0x114a06bc52b01ae 0x2ce70d80b3115e) (w 0x8bc46480ed1e85 0x2cc494883d0272 0x2a411781048167 0x140427e80b30aaa)) (q (w 0x35c2d5852b09fe 0x2bba054c0630a56 0x1a742b340b389a6 0x41603f89c081af) (w 0x18c054869d0165 0xf742aa81188153 0x2ce46e896f15a6 0x1a7468a8a0b0acd))) (q (q (w 0x71c03f80b311b2 0x10541478281100e 0x23744b784d30a56 0x18c47088d707d2) (w 0x9ba059c0a90cfa 0x46646e84fd0aaa 0x2a6c03f8183100d 0x238c08c855b11b2)) (q (w 0x235c47083e90166 0x14ac03184d30152 0xc5438e40638cfa 0x2a42ff8c668153) (w 0x20bc035886d062a 0x15bc27f85010d32 0x156434984d301ce 0x4c1cb85b9140a)))) (q (q (q (w 0xe541c58399001e 0x18e03183910012 0x22c51c89db1c39 0xe742ac40a99c36) (w 0x70464940b38736 0x7f621e8eba8233 0x24da137c40f1119 0x60c40243979a1a)) (q (w 0x10561ed8a82881f 0x24e2229c0ed1095 0x10ec495447f9b26 0x60c70a88108a87) (w 0x156e1f48ac68ab3 0x30322b7ceeb1241 0x16ae2c881ad0b26 0xd222eec9e502e9))) (q (q (w 0x3b42ee45ff93b6 0x114e22988208c7b 0x2d7a320c1351d59 0x310c2294693893e) (w 0x1ad609a8b9888a7 0x1b2e4218865119e 0x1c7669185d70fb1 0x14741f48b4910bd)) (q (w 0x256c79e8a088e57 0x4623bcc07f0e6b 0x10f45a9477b8116 0x1e367308cf28f03) (w 0x3252253c1a9094d 0x139c5dc47bd81da 0x133c22e8b8a8fb7 0x7642d947e7899a))))))) (q (q (q (q (q (q (w 0x8540cf43bb8776 0x1c3e38782728fd7 0x232a259c49f0965 0x232a400c9550382) (w 0x3c923bdc9550ef6 0x12a420a48098d3a 0x12a62698b3a882b 0x3552428c07f100d)) (q (w 0x20f40e080ed13ca 0xfa43c0487592a6 0x130e26183048f03 0x18c58484b31a1d) (w 0x362c2e58e068967 0x22360158de8910b 0x362244ac0ef13cd 0x27fc1d389570b96))) (q (q (w 0x63c40e807f1726 0x22660c6884101de 0xebc4ab8c1f0aed 0x1a52458c4d3129a) (w 0xb1c11287cd0f66 0x14ec5ae816902d6 0x2fc1c9876308e6 0x22c45ab84bf0866)) (q (w 0x2aec44c84e309b2 0x181c14883630266 0x1b54483894b0cbe 0x1b744fc8a0d13b2) (w 0x3bc0bc86df0ed6 0x207403f818d1082 0xef42d84225831e 0x255c0db85cb1842)))) (q (q (q (w 0x5c01b8b51004a 0x181c5ae83e30b02 0x1fc449894b0cbe 0x3bc25f8799095e) (w 0x19fc49642c78ed6 0x1e8c37482c70b03 0x10a421986e71402 0x138c26c88b10856)) (q (w 0x1fc483894b09a6 0x634420818f103a 0x138e09a8580858f 0x89447282c71132) (w 0x1b7c3708a0d139e 0x210407781790dba 0x63c40e807f031a 0xb1e53884b2844b))) (q (q (w 0x13fc58c8c21183e 0x894484894d123a 0x8940c38862844b 0x1f3612e81c6844b) (w 0x128469d87f11239 0xeae2eb83aa8fe3 0x19da144c32f0511 0x255c28389090fe2)) (q (w 0x2074216861b06f6 0x8fc0c3886308aa 0x32b41b688e51e22 0x2a4428383ab0512) (w 0xa1c484894d044a 0x141c1d58289195a 0x24244a682251522 0x11e467c810a8fe3))))) (q (q (q (q (w 0x24740e38b3f099e 0x24244ab83af0382 0x30fc1d388cd0a0e 0xbd421481b7074e) (w 0x1b7c3708721139e 0xc2c46680ed02f2 0x32b41438381173a 0x210422883ab0512)) (q (w 0x25345488507031a 0x8943f8842d1212 0x89422a881d00fe 0xccc42483aa844b) (w 0x1e7a23cc1ab0bae 0x1dbc25e47f19626 0x1d6421448498f3a 0x2041d780f105e6))) (q (q (w 0x250448a8839118a 0x10b422a8a91102a 0x18862ca86208eb3 0xb547f8836d0571) (w 0xa4c54c48998702 0x1dfc07386bd060a 0x14ec1b18b4907a2 0x243c193818710a6)) (q (w 0x18721e8c17111aa 0x2e742ba877f847e 0xab47f848b1850e 0x130e26186429283) (w 0x19d42eb88b11282 0x25ae33d865f064e 0x19ec3dd85030899 0xdf43da496d8cfa)))) (q (q (q (w 0x175c0c7896d050e 0x28bc33a84b91522 0x1dc437280c7071e 0x190c5c28e3b0976) (w 0x134c287876712d6 0x143433d867d07a2 0xdfc30f47b589fe 0x25be338896d8aea)) (q (w 0xa040e347b58f6a 0x19f433d850292e3 0x1b5c6a08a068a07 0x140c0e389738502) (w 0x38ec25d87710dca 0x19d42eb8575031e 0xf443da896f145e 0x19ec28784ff09a6))) (q (q (w 0xf463b3896b0cfa 0x1874158823f06f1 0xac633e88990702 0x3e3a281ce45116d) (w 0x140c12586e113c2 0x25cc22682b104c6 0x15d40c781871c76 0x25bc51786750bae)) (q (w 0x25ac1e8845d0c86 0x143c27f865f0ece 0xac633e867b0a1a 0xac42e5896d1b15) (w 0x2ac41c586f88563 0x113471f801487a3 0x38446328011001a 0xa3414080071f7e)))))) (q (q (q (q (q (w 0x366465e8263051e 0x165c286867b0cfa 0xac4337866b0cae 0x113614387728563) (w 0x5141d78b570029 0x3dac475818f085a 0x16e42bb88ef11a6 0x4c33d867d1562)) (q (w 0xe44004838b001e 0xac615883db1a0e 0x212c45f8b891191 0x165e0ba89e90dba) (w 0x19ae15885070aed 0x2174493853b1121 0x117425f83af12a6 0x165c3b582930c86))) (q (q (w 0x1d9c1258e1b0dbe 0x1be442881d08df3 0x38ec33d867d02e2 0x2d9c76887f7030e) (w 0xe6439786770616 0x19ac22a842d073a 0x89415885070caa 0x22c0db8f0a83a3)) (q (w 0x265464785a100ee 0xac61d7842d139e 0x231a335c5d515a5 0x237a37cc9171582) (w 0x19aa397c85d06c6 0x19ae1ed81d108a2 0x22dc425813b117d 0x165c37c83af0d72)))) (q (q (q (w 0x24412d81c70116 0x180c002800b03c2 0x5c471d830b0526 0x157c5ce83810e6e) (w 0x18741378c4d047e 0x1d9c33e81af050e 0x96e56985b514da 0x1c6470880a918c9)) (q (w 0xa0433b81c70cae 0x96c302861d06fe 0xf6c0c3818d031e 0x89433e81d10756) (w 0x2a40c68cf28153 0x340da8f351522 0xeac1ed80070022 0x19dc31a8655115a))) (q (q (w 0x9bc5db4007844a 0x19dc32a8007050e 0x190a003c22503a2 0x195424f87670f1a) (w 0x63c12d855f14da 0xeac1ed81870ae6 0x9bc0038327066a 0x2a60e88225050e)) (q (w 0x1cdc1d2837f04dd 0x2a46dc810f036a 0x19ac1d583db000e 0x19ec11281d1115a) (w 0x1e0e88571044a 0x2a63ec8d6d163d 0x5e20dacc0502f1 0x1db425f41d19426))))) (q (q (q (q (w 0x2aea112c2b1075e 0x96e46f8953040a 0x782158c83b10ba 0x1d640e3455f805a) (w 0xa04185829d183a 0x23746b5855709fe 0xf6c6b7832b145e 0x6c41d1859311f2)) (q (w 0x63423c867f0366 0xe8e00386230b0a 0x185c1bf85750cf1 0x22c3838c148b2f) (w 0x140e27f85031c76 0x3dac43681c11cb9 0x3c00985b91c76 0x30842bb8a710012))) (q (q (w 0x98c0c6867f0a06 0x188c1d18597051e 0x29c42bb4503800e 0x7460e88c8e8b2f) (w 0x20ec42e872f04b5 0x2ea40b88e3b03a2 0x15dc0c3842d0116 0x296a0e8ca711a0e)) (q (w 0x15ec14e81c10fe2 0x24047b5886d01e2 0x16e4475882f11a6 0x744004800f0026) (w 0xebc4248a5a83a3 0x3dac43680f10af6 0x3c009882f1202 0xebc50e425b8012)))) (q (q (q (w 0x22c71d83590562 0x334c33881870702 0x141c27f817104b6 0x140c57581d109a6) (w 0x16140c6867f0e52 0x71c1d180070c46 0x237c544895283a3 0x344212dc72f1456)) (q (w 0x27643d483430d06 0xac610289ad0e06 0x140e46a8ffb1055 0x20f2158c57b0561) (w 0x140c15889191ff6 0x98c0c3808b04b6 0x2c7c0548293173a 0x11e433f84d307a2))) (q (q (w 0x1c3118585031a 0x2a60e88327038e 0x1fdc58f82d9199d 0x2a212dc3270556) (w 0x19fc0e8825b09fe 0x2a6003862308f2 0x75404880591bf5 0x1fdc6a28a5f0942)) (q (w 0x35d20e8c327173a 0x2aec42e425b83c2 0x89441d872f11be 0x7ec23a8e3b02e2) (w 0x2c0c63d85b50486 0x14a422e84a10ce6 0xc0ab83f300ea 0xa2465b81d104b6)))))))) (q (q (q (q (q (q (q (w 0x15dc0c3818f0742 0x11e433f8a711a0e 0x2bac0038623031a 0x55e1d180a90502) (w 0x97c2168077191d 0x154c3fb41d18f76 0x1d740e881e1173a 0xebc2da859d0f3a)) (q (w 0x24047b58a7b0af6 0x241cc85b911d6 0x188c23c867f02ae 0xe8c0548281000e) (w 0x102c25c864e82af 0x18741828a41021a 0x38cc2ba857105aa 0x22c47f48cb7197a))) (q (q (w 0x11e433f8327173a 0x74627f8281031a 0x89614085750f75 0x247198a910899) (w 0x141c0e8822503c2 0x188c23c867f02ae 0x2a414083a3000e 0x133431f8cf282af)) (q (w 0x29c46698a7708ea 0x75c7aa89b5166a 0x2bac0ab85cb0b5e 0x16141d180a90502) (w 0x2a60038623031a 0x24459a800b19e5 0x96412e858503b2 0x2cdc6128c4d0942)))) (q (q (q (w 0x334c22a8a770512 0x340c7aa861f0822 0x35bc57585cb19d2 0x746108868082af) (w 0x7447198ce11e25 0x35bc0f0802d04ba 0x3c4a0abcd2902ae 0x74465b821b065e)) (q (w 0x34a40ab8d4304b2 0xcbc65b41579ade 0x3abc12e41d18666 0x188c0ab422584b2) (w 0x32ea1d1c0a9000e 0x90c03a800b00aa 0x112c34081af06da 0x61c054861d08aa))) (q (q (w 0x246202ac0070c46 0x243a03ac3e90f9e 0x1d4121c927191e 0x5e437089cf180a) (w 0x12841cc8b3f1c76 0x15d40458b0314f6 0x1c311842d0c26 0x22fa1e8c18d0152)) (q (w 0xfce493890f1ed2 0x119c4298b5d1231 0x14ac2bb440b8e56 0x28343cc83f30816) (w 0x38ec0bc86dd0dbe 0x2f4c2dc8692889b 0xefc045844d1632 0x71c05480070c46))))) (q (q (q (q (w 0x32ec34043bf831a 0x19c41df800502b2 0xe041e8861f0b6a 0x161470f8055047e) (w 0x188c0d781a9030e 0x35bc57580a9000e 0x15da02ac3a3038e 0x2a434041598542)) (q (w 0x38d2150c0070c46 0x21721dfc17512ee 0xf4623383af1692 0x11361938d330fed) (w 0x172c25084b31a0d 0xf6c2dc86790cee 0x10a225cc4ff1842 0x161470f4503939e))) (q (q (w 0x7041d181c68a0f 0x12e4185837f05ea 0x30842dc8927167e 0x3b427f80070c46) (w 0x2a40c68833117e 0x16140ab87288c07 0x13fc2e5867906fe 0x180c03f8abe82af)) (q (w 0x203c003862302ae 0x20cc45f80ed031e 0x1682301c0a9031a 0x21d4464461392f2) (w 0x114a0dac1b507d2 0x133c1d385030dc2 0x71c04581b501ce 0xc2c1bf842d0746)))) (q (q (q (w 0x2cfc25984b91632 0x6340c381570c06 0x188c61085b90152 0x3c4a0abc4ff000e) (w 0x348c6ab871d1a7a 0xf6c0ab83270556 0x1c31184ff08f2 0x281c67341578542)) (q (w 0x3784086801106d6 0x28bc6dd83051a36 0x114e1938da9186a 0x28343cc840b07e5) (w 0xfce0bc86dd0dbe 0x243c429853b0815 0x1b7c506876b1d4e 0x38ec04581790dba))) (q (q (w 0x61c2698007038e 0x114c23c85070152 0x188c0c682a102ae 0x22c1f9440b800e) (w 0x185c0e385770a56 0x141c20586790b6a 0x114c71d80a9030e 0x188c23c8157031a)) (q (w 0xfce1508381000e 0x102e3ab846717fd 0x30f443c8fbf0e32 0x61c23c83f306d6) (w 0x188c0ab84530152 0xa8463a818d000e 0x323c1e8892687e7 0x1b8450689cf0a06)))))) (q (q (q (q (q (w 0x18821e8c1790dba 0x12ce2c983db0aea 0x38ec1e881b5121d 0x3134681808b0ff2) (w 0xd5a0dac30b000e 0x6d402a810f1e62 0xcbc1bf837b0966 0x61c0e383f30666)) (q (w 0xa840ab84530152 0x1560c680070c46 0x114c02a82810745 0x1c31182a102ae) (w 0x1a6c7b84055831a 0x55e199832f0153 0x2184465840b1235 0x5e20dac69b1256))) (q (q (w 0x1de449542a180fe 0xe8e34d88611036 0x19fc34d81b512c1 0x6d602a867d030e) (w 0x10a21e8c02b0a29 0x13bc3a443f39366 0x1c4c67b440b89d2 0x3b5c0e344b38b96)) (q (w 0xa8225cc26304da 0x34c433b450381ce 0x140c18345078642 0x1c2c3e181b70dca) (w 0x183a28ac08b1922 0x1e0c3db8569080a 0x175440544418882 0x10a2301c6790cee)))) (q (q (q (w 0x14bc2b446218116 0x41c3a0464f885e 0x31dc1fa466b8212 0x906120816c8d07) (w 0x1ac2349c0991e4d 0x3b4c0bc46b981d2 0x362a383c07d0df3 0x432385c3211a62)) (q (w 0x1cfa389c0030016 0xf52246c48d017a 0x360211dcb690476 0x7ec57a471d8016) (w 0xfe1ef803e8e57 0x3aca1efc2290d65 0xacc0ce47379426 0x1d5e183830503aa))) (q (q (w 0x16ca3acc3e90a39 0x119c557476d83ae 0xa7409989e88ee3 0x148c1048ac48ee7) (w 0x14e44ec8a0d068e 0x3fbc36e83b10752 0x4d403f8b6d151e 0x15ec4af453987d2)) (q (w 0x1e3603f881a8ef3 0x1e7603f8a150541 0xcde19b83311c2d 0x71a3dac29d11c5) (w 0x172c7aa47cf84c2 0x15c030841a8fb3 0x12ec1f1842680c3 0xec41d4876b139e))))) (q (q (q (q (w 0x5e43ce86df0dc2 0x3bc3ce43e380fe 0x1fe668784808fe3 0x202e2e58f551669) (w 0x212600780130029 0x109a3f8c3af0fe1 0x14ac4e78577085a 0xfa40bb8fef0dc2)) (q (w 0x21d623384be90a3 0x92e12583bf11ad 0xfd21dfc7c90fe9 0x1dbc25f48918a1a) (w 0x1d603a84269133 0x3d4a458cc6d15e5 0x14dc29a85231f06 0x22241d883a9141a))) (q (q (w 0x14de1f487bf15e6 0x28a40e68d430121 0x163c2c484c091f3 0x65c0cd85ee92d7) (w 0x25ac1c185368bdf 0x1ea42f784670f7e 0x1ffa29bc3e915e6 0x108c25f45ef8542)) (q (w 0x2462211c52302f6 0x2fb433c47bf87d2 0x2a14565496b860e 0x25be298878092db) (w 0x234c47782690e89 0x4c48288f31202 0x227616d889c84d3 0x21e24b9c32f1ef5)))) (q (q (q (w 0xe024bac36b06da 0x1a6c57c4979865e 0x10ec3fd49858be6 0x203471d8ae6931b) (w 0x9742af82589327 0x167c4ca8aca8abf 0x5fc5c68852933b 0x1a5c51686e51c76)) (q (w 0x228c77181710d36 0x21c6e98e6a9343 0x2b8c3f783c909d2 0x214c2a28afd145a) (w 0x60c4188e3b0d46 0x26840c781891222 0x228c47488771226 0x268606982bc90ef))) (q (q (w 0x20324d2c3a7132d 0x38ec0c6871f0312 0x22f417a8e9d10a6 0x29ba38fc7f50e42) (w 0xe04131827f18be 0x269e18589191d06 0x20c442986b50545 0x269c488818d030e)) (q (w 0x28cc35d87e30e3e 0x22f4565899f0d7e 0xa8e34d817110ee 0x14c429d8ea51221) (w 0x246448f87e10e3f 0x1f8c33f890f123a 0x5c433e869b0d7e 0x84413b8258934f))))))) (q (q (q (q (q (q (w 0x1914608832f10f2 0x269c6e7871f0e5a 0x1afc48787b70be6 0x5c443b867f0d36) (w 0xa8e48c82a3036e 0x1914768818f1325 0xd64741868f1222 0xa8c48c85f30d36)) (q (w 0x1c7e34d8af702e2 0x1a3c29d84031b39 0x247c35f87e314d6 0x214c34d85f30e3e) (w 0x2464151835906de 0x4b40bb42a382e2 0x16d4739861e8807 0x172c4758c468e3f))) (q (q (w 0x30845de4877923e 0x19be48f88eb0cde 0x21dc3378c1d1e9d 0x246c48f85cb11d6) (w 0xa0448d466f8546 0x100c1ab48778546 0x97403b82f10526 0x1b943938259036e)) (q (w 0x281c18586650fba 0x5c434c88bd12ea 0x30ec38f82a31236 0xa04151891b11d6) (w 0x2662201c2a31236 0x16d44ba8a070616 0x84443b84a7197a 0x19bc34c8d9d0806)))) (q (q (q (w 0x100e151891b02e2 0x84465e85b51331 0x32f2337c2810d32 0x1c7e2af82250352) (w 0x126448847dd8502 0xd641b7818d10a6 0xc2c18a83811062 0x22f414087dd0cde)) (q (w 0x2474151891b02e2 0x25d41c044998806 0x24541088d2903a2 0x247c337c7dd0502) (w 0xa8c48d81710932 0x19bc0b844998806 0x191c48f82a31236 0x161448e84030932))) (q (q (w 0x126618a86668807 0x115448884fb0fdd 0x13ee21682a31236 0x109c33f87bf121d) (w 0x267c3ae880d0102 0x228c0b884fb085a 0x3b8c12644fb8806 0x247a126c263051e)) (q (w 0xc2c19786679cf2 0x19be43c89750702 0x247c1c08d9d0f8d 0x16d433785d703f2) (w 0x3f82337c5f10c2a 0xa7c48f87b9017a 0x6fc48b8a471c3e 0xb041278c970372))))) (q (q (q (q (w 0x93440688790102 0x98c143828f051a 0x246c45e88e91226 0x27c42c2891d0546) (w 0x1fd43e486970dca 0x199a05ec4031146 0xfa42f4857b141e 0x166c185867f121e)) (q (w 0x18742da85f10cde 0xa8c48d80bd0c3e 0x1f4c48c84fb123a 0x2b2c3d686bf0fc6) (w 0x15448840bd82e2 0x2f434c869d123e 0x25b205ec2a31236 0x3dc6e9424d87d2))) (q (q (w 0x2f2151c17702f2 0x281a05ec1710cfa 0x2ec44254171865a 0x100e0c78187100a) (w 0x2e424580490e7d 0x1df47ab88a7169e 0x267c35d81770032 0x2ab41e4813315c6)) (q (w 0x136c3a444fb8fde 0x10c43a4466789aa 0x1a7437f466f886e 0x1efe1d78afa8dff) (w 0x1e323e3c6470fe5 0x7a4050478d831e 0x3747b986e30072 0x5ac0b3836506ce)))) (q (q (q (w 0xe64a3888f1206 0x238a050cfad0701 0x24ac1b183658cfe 0x2184290816b0fbb) (w 0x8241b2416b830e 0x5ac29d892b12b6 0x61c43080650262 0x2834028818f1036)) (q (w 0x1940bb86dd0daa 0x63c40d878d0262 0x14649c818710c2 0x1961e483c31725) (w 0x246c26980ef0241 0x4820b5cb190aee 0x5a21b2c0ef09b2 0x151c06e85210fba))) (q (q (w 0x63441f818710c2 0x5dc36e8a0d0daa 0xecc4aa44d98f1a 0x19e406c85d10d62) (w 0x2741858a710242 0x148401c8a431256 0x13fc267852b01ce 0x223c48d84f51632)) (q (w 0x206c2168949120a 0x20fc0c38861031e 0x1b54028865f031a 0x1b7c36886dd141a) (w 0x1d240bb86e10d8e 0x2a3c1d383930eea 0x251c481813909b2 0x5aa3eec9390f1a)))))) (q (q (q (q (q (w 0x19e449585d114e2 0x134c258830b1692 0x25244828121023e 0x1a140b2411f81de) (w 0x36408f809d02ce 0x1f741d88ca70d4a 0x223c4818a01151e 0x63c40d842d128e)) (q (w 0x63441f818710c2 0x1b7450686d500a2 0x1b844e786df0da2 0x4e426c878d02ee) (w 0x148449540519272 0x246c58c852b14e2 0x252448283c100ca 0x5dc36e8a0d085a))) (q (q (w 0x194219805080cb 0x20fc0c7881b0f1a 0x14609c8939031a 0x19679e867f193d) (w 0x14649c818700a2 0x47e49c818700c9 0x19ec1f8857b12c1 0x10742ce8cf10a2e)) (q (w 0x5964aa83f90b6a 0x5ae1ce8a5919e1 0x61c0b585d102c9 0x5dc36f879900a2) (w 0x10b42bb878d023e 0x59649c81390a1a 0x5ae58c84ff058d 0xf0643085170e69)))) (q (q (q (w 0x134c1e085971255 0x2524482891b112a 0x36c7b943c19272 0x290c090806703ca) (w 0xe4c3ba84f50072 0x11940758037004a 0x18c28f89610b06 0x2c642958a711256)) (q (w 0x10e420e83c1095e 0x251c447890302ca 0x206c2168949120a 0x20fc0c38861031e) (w 0xfe409c865f031a 0x1b7450686d500a2 0x1b8436386df0da2 0x24e43c6811f02ee))) (q (q (w 0x174436c8a92804b 0x13fc1d18a710a9a 0x2741b2891b1632 0x122406e854702ce) (w 0x251c48184390dde 0x206c2168949120a 0x20fc0c38861031e 0x1b5402883f9031a)) (q (w 0x5dc36f86d10dba 0x1d4449c878d023e 0x19fc67840378272 0x238c48d8b1902d6) (w 0x5a404e836306ca 0x1bbc06e854702ce 0x24144a389030872 0x1b54430842d1292))))) (q (q (q (q (w 0x5dc36f86d10dba 0x206c3a880370f1a 0x63441f8187031e 0x47c02883f90272) (w 0xfb44ad40379272 0x9601b802500a2 0x1b744ec8a0d1da9 0x256c47183631352)) (q (w 0x2efc28f40378cfa 0x3c541f48b7e8073 0xc12028c81b12b6 0x25246dd8f7105b6) (w 0x246a033c36d039a 0x13943cc87c9012e 0x26ec41f87f509a6 0xc2c18f89630272))) (q (q (w 0x36ec7b883050642 0xefa04bc9611292 0xbe46c68acf0272 0x25c10883570526) (w 0x19f44b0895b0af6 0x19c0eb8955039a 0xe9c5ad891a812f 0x2764cb8771155e)) (q (w 0x1d0a06dc3270271 0x27206ec149029a 0x36c495895b0a76 0x25540db8deb02a6) (w 0x25c06e8861025a 0x19f40eb896103aa 0x972033c0670422 0x1d0c02c821104ee)))) (q (q (q (w 0x19e0ea809700ce 0xc144ad80db0139 0x24ac33e853b12c2 0x276096895502aa) (w 0x3dc404e831d0ead 0x252448280671b76 0x21840e681d7036e 0x19e0ea809701ba)) (q (w 0x3dc204bcdcb1bd5 0xb6c12c8cc3046e 0x19c59c822e813b 0xc741918f7080cf) (w 0x37402c8d9e81b7 0x7d404e888d06ae 0xbec17e89490cfe 0x36c10881af00ce))) (q (q (w 0x36e29b892a813b 0x1efc3cc84d314d1 0x3761d7857b0fea 0x3ae08381090e85) (w 0x35f404b82e11ee1 0x313c3a18303039a 0x8bc6e08067120a 0xd2c12b4097813a)) (q (w 0xaa46dd8cb11b9e 0x14018802b0606 0x25244828dc1012e 0x25e117809d00ce) (w 0x25244828cb104b1 0xaa404b82150016 0x5ca08fc09d0606 0x24ac40d83b900fe))))))))) (q (q (q (q (q (q (q (q (w 0x218413f895b025a 0x376c6b183570cfe 0x7346e08f7106d6 0x25c10a811f05fe) (w 0x19e03380e7013a 0xb7c4e18fbb0609 0x8ba04bc06711c6 0x348a04ec31d19f6)) (q (w 0x6342da871309fe 0x2b8c3cc88090b3e 0x25c18286df01ce 0x255418e809d1b1a) (w 0x25e117800b036e 0x3ac3cc8e031235 0x327c56b80970dbe 0x2b9c404818710c2))) (q (q (w 0x39c1c0827f1036 0x35f46c6830505c2 0x238c117832710d2 0x25544b0857b00ce) (w 0x217a04bc95b036e 0x4d442f409d8a76 0x47e0db89ee81d7 0x486495814511c5)) (q (w 0x2c1a0b2c23f0c09 0x2ffc35a4167853a 0x5ce4ed829082d3 0x30ea0fac29d1cae) (w 0x4cc345422f84fa 0xf741fa42f98522 0x12fc2458472863b 0x1c4b24323897a)))) (q (q (q (w 0xd2e34d869912c2 0x2b5a1b2c67b0985 0xe4e2cf879f0dca 0xe8e27f8e870219) (w 0xe021dcc8091459 0xbec0fb83bf869a 0x377404943c19a46 0xf04087859b1b82)) (q (w 0x24e17d8a2f0552 0x43426284f30f11 0x43c6e08c750252 0xbfc15482b3056a) (w 0x24c17d8a2f0056 0x12541d183b88783 0xbec03b80e70552 0xac04983c1186a))) (q (q (w 0x3d9a015c2b50566 0x38241fa839d07ba 0x43a049c2a9056a 0x111c12c83b984f2) (w 0x1b2408643c18552 0x1a74020441d831a 0x102420e8881088f 0x982204c2b30342)) (q (w 0xac17f840906a2 0x102639a892a86a3 0x24da20eca031269 0x37649d891101ba) (w 0x1a6c4c280eb15c5 0xefe17d83be81d7 0xefc74f84f30125 0x40c17f82b508a6))))) (q (q (q (q (w 0xbec1a880330212 0x40e1d788748067 0x1782084c2150781 0x42415482b5110a) (w 0xbfc01982fb145e 0xd4652989388213 0xcc10a82ff04c1 0x1284243402b8056)) (q (w 0xae01581c6877f 0xac07388091929 0x12541d1402b8212 0x43422d8b188783) (w 0x4240c683811bba 0x379c1d08f23145e 0xc01583c10cee 0xad415982a90066))) (q (q (w 0xefc33b402b85f6 0xe8c33b4033985e 0xae1a6802a8213 0xbee78a8c991271) (w 0xe8e19485d71c11 0xe8c1838df31b19 0xaa415a810f0652 0xa046b742a98056)) (q (w 0xca63238998856b 0x3cda1d1c0771e8d 0xf0632f832718d6 0x114e0738b610609) (w 0x1026430808b0811 0x10a222dca910c31 0x1fc4024473887e 0xc861908f788963)))) (q (q (q (w 0x144a261c7d91209 0xf542528a311522 0x12966b78d8b1e9e 0x369c10881d10701) (w 0x7346dd44d984ba 0x13d618383051b82 0x143665b81cd1dbd 0x3cf4430853b006d)) (q (w 0x288a01bc67b1256 0x2b5a28fc93912d2 0x28dc535417382e6 0x1ac27f8d348b07) (w 0x20847ee88528b2f 0x39c0b945e18ffe 0xc9c68d83070526 0x346c1ee8b428d0b))) (q (q (w 0xf7615688ad12e6 0x36fa345c6991b29 0xc1458f80311e22 0x1b567c485e08d93) (w 0x1b6612787090d76 0x1b560bc86d51c71 0x2b8a39aca1700d5 0x3a7c049445388a6)) (q (w 0xc9c5ce82390fa2 0xc0c0f98d6a8473 0xdb41a6836b1c5e 0xd3633e8735064e) (w 0xcc0868d251699 0x94c33f8deb1bca 0xdac6b183dd0cb2 0x35f40ea81d71b7e)))))) (q (q (q (q (q (w 0x13d40158303039a 0xc9c517818d1b82 0x346c01583068ea3 0x396a3abc3270057) (w 0x176466947718d32 0xe945188d068bb3 0x1e2626e85668eeb 0x281a3c6c5d70c3d)) (q (w 0x1654626479f8616 0x1f7603f881e8fa3 0x32821cfc39f15d5 0xc7c07f48318d3a) (w 0xc7e007871c81ff 0x3f5238ec6a31bad 0x1a8c66348758d3a 0x21e62dc88a890ef))) (q (q (w 0x29d2220c6a30881 0x16e4584432b8656 0x22561ed8bc4911b 0x18fa072c50501c9) (w 0xe3c30140cd819a 0x18fe34d872c8c07 0x2722396c69d15f9 0xe1c24648a38d32)) (q (w 0x11ae1c3846a891b 0x2d321b2c2ad06c9 0x16e416348a987b6 0x55e0ab8138858f) (w 0x2212259c7d90965 0x1a643e34885835e 0x1a8e3518e888f8f 0x23e21b2c65706c9)))) (q (q (q (w 0x172c65e48bd84f6 0x254c5a3876891d3 0x18e631c84c88ed3 0x2ae247cc36118a1) (w 0x22c487cf890266 0x25b634c806a922b 0x239c52b83631229 0x71c4b688650cfe)) (q (w 0x26fa48ac7350a9e 0x247c47383af0c26 0x6dc17e8c770cfe 0x63412c8a071086) (w 0x25644be823502ca 0x17645f98bdd0b6a 0x24344328a7119a6 0x35bc2a6854f0a96))) (q (q (w 0x1ac09c89150502 0x59603586990e6a 0xebc3f8856d1725 0x11d43ba454b80fe) (w 0x152c3008529123e 0x25644be831f00ba 0x9740eb8d730122 0x28440fd82e504b2)) (q (w 0x276456d8347116a 0xd8c7c481330dba 0x1fc33f88e70396 0x63c4218865103e) (w 0x4e40b2818d030e 0x24344a8873500d6 0x257a0b2c06b0d32 0x72e432892f16ba))))) (q (q (q (q (w 0x24bc6e3864112bd 0x59434c8865103e 0x1ac39a818f030e 0x59634c892e80d7) (w 0x90a172c699103d 0x1fc720407580ea 0xc7e34c88e68487 0x206a1e0c3c100d5)) (q (w 0x13fc58a454b8102 0x153664781f31236 0x1fc056823d02ed 0x19211ec18f1036) (w 0x26aa032c69b02c2 0x2e741b58f710a9a 0x71c12782631a32 0xb9c0158067036e))) (q (q (w 0x24aa2a6c06b064e 0x32422b83e30a52 0x13fc2b88de51236 0x251c035832709a6) (w 0x39c0c7881b111e 0x167c2f3895a87c7 0x9421381d712aa 0x71a22bc1b70d3a)) (q (w 0x19e42da84571f4a 0xa4c182803107c6 0xd8c3428291068e 0xf84032854d11c6) (w 0x1e644f089cf084e 0x1b7436f86e113b2 0x9440d807f047a 0xc9c404869d031e)))) (q (q (q (w 0x19634d816100d6 0x61c0b0c69b10c1 0x2032032c0651012 0x1efc4c343e395ce) (w 0x61c0c7806507c6 0xf8e03584ff09a6 0xc1c6c6863719f5 0xc9c1f180e7060a)) (q (w 0xf7431943e380d6 0x34b41ec88a907ea 0x115e03583270cf2 0x33c22a6c63300d5) (w 0xf742a683f50cf6 0x15dc03583270cf2 0xf8c0c7818708ae 0x39c69582ce88af))) (q (q (w 0xc140db86bb132a 0xb64283899f1596 0x16d43fb806510d2 0x115c03583270cf2) (w 0x165a167c3e3030e 0x61c74683e39d16 0x114a22bc07f175a 0x1536099845386c6)) (q (w 0xb3c19384570ffe 0x1ac032818f030e 0xf8e03283e2859f 0x38e446a87370541) (w 0x201c46f807f07c6 0xb3e0c7818d059e 0x21844718c9f08a5 0x1ac19382cf07c7))))))) (q (q (q (q (q (q (w 0xf8a167c18700ca 0x61c0358065064e 0x1f0c37282a087c7 0x12e407385b51922) (w 0x13fc2dc85970cf2 0xb3c032806b064e 0xc9c5bc445387c6 0x25ac2d8445780d6)) (q (w 0x145436c85b5036e 0x1fc22b81c704da 0x634032832708a6 0xb3c0c3818f00d6) (w 0x2382229c3e3087e 0x13fc36a86e11bb2 0x71c28a85b51a46 0x61c0c7818d00ca))) (q (q (w 0xf8c46984b9087e 0x1fc167806b064e 0xc9c229807f16f2 0xb3e167806500d6) (w 0xb3c3ff854d100d 0x63c0358065064e 0x311461442cf830e 0x1ffc401808b1032)) (q (w 0xac0eb8187031e 0xf8e0358327059e 0x348c3eb867d0929 0xc9c01581d70cea) (w 0x324411e445380d6 0x1c2438086bb0f6e 0x6dc0c38065049e 0x22c22985b507c6)))) (q (q (q (w 0xb3c01581d7038e 0x8f60c7806b064e 0x34645ce836b0781 0x98c11e43e380d6) (w 0xb3c01581d307c6 0x8e211ec06b064e 0x8f4167806b0ea2 0xdac33e8b4488a7)) (q (w 0xb3c015823d08a6 0x31e211ec06b064e 0x2c7a167c81112d2 0x6bc0d48b450c6e) (w 0x114e035832719f6 0x197c58f89411b19 0xde222bc06b064e 0x2e7433e88d90ab2))) (q (q (w 0x115c0d581ef168a 0x104035832708a6 0x114e032823d038e 0xc9c0d5867b1689) (w 0xa4442b445780d6 0x27844ec82cf0306 0xb3e46c8e5115e6 0x115c58f82930126)) (q (w 0xc9c0db84531242 0x71c020893900d6 0xc9c5228065047a 0x24e03281c700d6) (w 0x215c49b8163062d 0x2364073808b05f2 0x346c3ab83070526 0x10449c806b064e))))) (q (q (q (q (w 0x58e11e8065038e 0x24e414982b3059d 0x8f403281c70082 0x3ce418242b3836e) (w 0x58c0ed88810566 0xc9c0e380410126 0x24e11e806500d6 0x56c6278d77170d)) (q (w 0x75c6f88c570eae 0x19d20edc06b064e 0x45416c8507063a 0x24c0ed832710d2) (w 0x45603587571a36 0x32bc159ccb31739 0xc9c32f8c6b1aee 0x76c08a83dd0eae))) (q (q (w 0xaca167c06b0126 0xfaa159c06b0eae 0x60c3a2431784ee 0xc5c1598c0b0122) (w 0x1d0c3a7843b0be6 0xb3c79a888110e2 0xc1c065811507ba 0x1ac1938d1b0eae)) (q (w 0x32e049823d03b6 0x10ec3c1875500e9 0x3ac49041158f82 0x3cd401b8107022a) (w 0x28dc182826901ce 0x2d1408b86370cf6 0xf8c1ac82e10a1a 0x31ac03b8255173a)))) (q (q (q (w 0x7540e680650cbe 0xc9c0658cfb0c8a 0x1ac049823d03b6 0x3ae2f98c0a806f) (w 0x297c5ce41078876 0x1ac1ee83c104ee 0x24c0ed80cb039a 0x134c4544037806e)) (q (w 0x541ca85f310ce 0x67444087430e9e 0x4563b48918802b 0x24c0ed8037012d) (w 0x1fec08a40978196 0x37449a41159e2a 0x37bc07f8097022a 0x39c131827f002a))) (q (q (w 0xb8432c83050702 0x19401b8b451b1a 0x8f40ed832719f6 0x24c06581d500d6) (w 0xde56f8eb2802b 0x28b4073868319ad 0x1ac19388690356 0x5145bf409380ca)) (q (w 0x19ec04bc9211c46 0xdc4888093126e 0x236449a8c9900fe 0x8f403289391022) (w 0x37633d80928197 0x3bc41d40ff80fe 0x245c032817f145a 0x2d12077c0eb10ba)))))) (q (q (q (q (q (w 0xc1418382d90de2 0x45c269810d0fee 0x3ac429898f02fe 0xc9c07f80ef006e) (w 0x54005800300d6 0x32c02081c71e2a 0x2462075c07f00ca 0x3ac4a9803701ba)) (q (w 0x1d2075c07f00ca 0x1134629407595be 0xa8443b80e709a6 0x1d7c3aa86e50f06) (w 0x18ec6bf40ef80d6 0x1ac193830518a6 0x1f7a07fc0150006 0x134c7bb86790b6a))) (q (q (w 0x28cc3c188770e3a 0x39c0bc86e10db6 0xc9c075807501fe 0x1040e38f1500d6) (w 0x3ae03f80650196 0x32c495812100a1 0x226c48d405181d6 0x3ac02880dd12aa)) (q (w 0x1940658f1500fe 0x263c2da8dde80a3 0x3c5440c806b159a 0x14440d80650196) (w 0x23841f488d680a3 0x24c077867b194a 0x54001803711aa 0x237c47180650196)))) (q (q (q (w 0xde028880700fe 0x2d1428f80e70649 0x71c3eb80410116 0x54001823d00ca) (w 0xdc0158cfb036e 0x2cca028c06b064e 0x16d46198c9908fe 0x64451b81290cf2)) (q (w 0xf8c6ed82630cfe 0x13d46e081cd0782 0x31ac028821500ce 0x191411e80150cbe) (w 0xc9c01b802b19f6 0x1041a6403780d6 0x8f403281c70472 0x9fc1f1405180d6))) (q (q (w 0xc9c0158051039a 0x1572028c03700d6 0x31ac67d81cd05c2 0x2e7400a808d0cbe) (w 0xdc035832704fe 0x95c109837880cf 0x2e740c180671dd2 0x54035827f011a)) (q (w 0x215a033c051006e 0xa4c073818302e6 0x1ac1938d1b060e 0x60c23d409391b2) (w 0x77c57881ab0352 0x19c0e380410126 0x194035803700a2 0xde00a8003047a))))) (q (q (q (q (w 0x14603587570125 0x25042838ccd09e5 0xc6c1f382771962 0x31ac68d830702c6) (w 0x3c03583270cbe 0x5601b80150016 0x75c0e3804106a5 0x8f40328037002a)) (q (w 0x151c31382c880cf 0x397c535868f026e 0x1ea44fc8a391836 0xc62049c36313b2) (w 0x24dc10280930e06 0x19c0c1885708fe 0x1ac32f82e711b2 0x71c0208939036e))) (q (q (w 0x19401b801503ae 0x19fc4904067847a 0x24dc0458c450127 0x1940eb81c70082) (w 0x19c01b8015047a 0x1edc64c8a6e8197 0x93c42b87010306 0x24dc131808b0196)) (q (w 0x10449c806707c6 0x6dc0e981d7038e 0x19411e8037002a 0x39741318cbc802b) (w 0x6dc6f0824514ca 0xaa418280e70056 0x197c63580151b52 0x281a01bc06b064e)))) (q (q (q (w 0x197c63582811b92 0x1ac193802b002a 0xac01b81c68057 0x10678888e8806f) (w 0x299444e8d290d91 0x197c63583050062 0x1ac1938b9d002a 0x23640458a5080cb)) (q (w 0x9140328293126e 0x111c0358b9d06b2 0x3622032c037036e 0x34f41558321199a) (w 0x1ac193830500e6 0x54143828d0782 0x24d420e859e80cf 0x335c49d8d8b0b6a))) (q (q (w 0x19c17f894105b2 0x20412787050f32 0x914193865f1022 0xf041478263036e) (w 0x19400a8287051a 0x2502032c44700d6 0xc9c32f8287051a 0x3552033c01500d6)) (q (w 0xd6460d87330d76 0x346c1498067173a 0x2364193830701ce 0x111c032806b006e) (w 0x26b415889ec80cf 0xe043858263126a 0x19c7f48d451276 0x236468d8293064e)))))))) (q (q (q (q (q (w 0x1444088081006e 0x111c032806b002a 0xe4a028c447126e 0x39c1b2893b083a) (w 0x6dc42b85b50fee 0xdd444e82e1060a 0x236450386d71dd2 0xa0418d8767126a)) (q (w 0xdc02881c7002a 0x360a032c06b064e 0x6440998b5701ca 0x2ac0138cc91022) (w 0x8fc42b861d085a 0x1941e0811714be 0x281c46c89351a52 0x1440e382810636))) (q (q (w 0x1ac1938015006e 0x19e2a281fc80cb 0x2034429869d0266 0xebc35b8c8e80e7) (w 0x217434e80668197 0x2352033ca2b102e 0x39403380cb00e6 0x2ac0138cc90322)) (q (w 0x18742da81b7085a 0x8fc6cc807704b2 0x6a408b8a5f0462 0x71c140831b140e) (w 0x1ac193803700a2 0x1d12013c01500ca 0x20c442940679062 0x1b6c3c180671bde)))) (q (q (q (w 0x35dc03b806502f2 0x1ac193830501ce 0x144c1d08a4080cb 0x2ac30e8065095e) (w 0x134c0948191011a 0xb8418285d50fee 0x281c1bc86d7113a 0xdc02881c70502)) (q (w 0x9c00a806b064e 0xdd445e83c080cb 0x281c6bb80650306 0xc9c00a8051038e) (w 0x2ba032c02700d6 0x1c4c02b8b63089e 0xfc0c8821b001e 0xb8418287f70252))) (q (q (w 0x75470b86d706ea 0x19412f825d1452 0x281c32f8c6b004e 0xdc02881c70502) (w 0x9e0358327002a 0x15d454886550fed 0xafc1e0823f0c3a 0x9c32f8c6b0dae)) (q (w 0x54140802b140e 0x180a015c06b064e 0x4340b58b3f0896 0x2c01583051bca) (w 0xc6c45e8091001e 0x31ac140818f073e 0x9c0c680150cbe 0xae03583271aee))))) (q (q (q (q (w 0x71c03580551e71 0xde00a80270502 0x22c01b811f060d 0xc9c1318281038e) (w 0x54013806b00aa 0x540158b82806f 0x1ac01b8b9d0462 0x31ac6d482a8807f)) (q (w 0x1ac00a83270cbe 0x1443bf837880a3 0xdc5ce82d5030e 0x1960358015004e) (w 0x1942ba89c30fed 0xc9c52a8ccf056e 0x61c0288379007e 0xdc0358b9d05aa))) (q (q (w 0xde47888015004e 0x61c00a82d500a2 0x1ac01b8b9d004e 0x348c2ba861e80a3) (w 0x1ac01b8027002a 0x424005821a80cb 0xf0401582e104ba 0x1942eb8a6507c6)) (q (w 0xdc5ce8027002a 0x14418283030062 0x2c7a013c06b064e 0x10401381a9007e) (w 0x5401b8b9d00a2 0x267200ac06b064e 0x9e49a893b083a 0x21d2015c0971021)))) (q (q (q (w 0x3b445f40378f0e 0x62401e403f9066 0x7bc253403d8256 0x7dc61d405183ba) (w 0xc5449740659756 0x1ae07686d280cf 0xae49b802b11b1 0x24202ec05d0719)) (q (w 0x932039c0050016 0x2024490893708fe 0x32e0768a2c812f 0x2bd206ec53309f5) (w 0xf3c22c40e5828a 0x1e3c372810481d7 0x3be4218ce3103e 0x27ea06ac10101a9))) (q (q (w 0x9f41dc40ff8662 0x4361658db28213 0x45619584fd0aed 0x2f208fc50b1849) (w 0x1dc2154129802a 0x4de25184148257 0x1abc0b1c08902f1 0x4c6098812f1d42)) (q (w 0x1e320e6c43b11c5 0x10d473741d384fa 0x1f920eac5670ad6 0x28342f241db8be2) (w 0x1afc57980e50fc6 0xe5828a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,136905372737650),(6,1026919682631073931),(8,1026919682631073939),(10,183),(15,10847144907794660253719),(18,1080934836585889873),(19,73148498597835663718744102),(20,109412682498185),(21,8265123232004891738192),(25,9187568539678109270162),(27,38690090808161664970195000),(28,104580053358461655569883162),(30,534850550051423518200377278598),(31,981884784526180375),(32,1121528813870096560),(33,30226724455986043375861789),(40,8892371075109162901638),(41,774704907479539853),(42,136905372737665),(46,14631395471),(48,8707854109071897878667),(49,133605495619799),(50,1040455770481967273),(51,9150566894760553275417),(53,2029353540382831616014),(54,1026919682631073959),(57,9866182799),(58,8486484176281495273486),(61,10035389090458142646279),(73,123157852455002),(74,117659959230615),(75,1080987070501748778),(77,1288161444487888922),(78,85769021268059),(80,8855283933277748314256),(83,1819518574713471015),(84,1080962878159519873),(86,1288161449924313200),(89,123160135155913),(90,981863892194385942),(93,544998783004925981),(94,14362787926),(96,127242468005662085500534803),(101,70372435369998),(102,990912328236195987),(106,64987511238522682488291475),(107,193520556802136),(109,72543592533817869585965143),(110,316942876781625930257130602525),(114,4722848418613416132667),(117,1008921229187932304),(119,614084151551176400770830180407),(126,118477903405421912725274630),(127,1121530462063730841),(129,12618090917005437362198),(130,157233853964305),(131,508965588274995229),(132,8892357563211104788655),(134,122105197404643204591271965),(135,1026919683100868776),(136,13577312604388663763017),(138,614091105974079552172769075408),(139,101166815223965),(140,4722830383870988599310),(143,9187523509178924023961),(144,1080983769819512859),(147,72846304054487886520344770),(148,1753174),(149,183628039012422),(152,1002849010408950423331652476955),(155,9187559539076595622088),(156,16644964481),(163,1825580289944514897476308764278790),(168,707150362641645626),(171,131953811882113),(172,75264561508571018922795192),(173,15503745190),(174,316949224343213723158590046230),(175,119859250946183),(176,131951865372700),(177,19193315335),(178,136354072633434),(179,4722884429266077171738),(180,409872649758679065),(181,616563661211475943816483635394),(184,1085470876437438617),(185,32438948700182),(201,80273610948643),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,14905419600110310195234),(211,873797843311214726),(218,9187491976283810087041),(221,2089335797133173826439968242941962),(227,1425454),(228,10847144907794660253702),(229,1558381825143046264),(230,1080966171660525626),(232,9187505471139035340972),(233,1121528812326477993),(234,123323420685035801739460674),(237,130300718579772),(238,819750800968704134),(240,1035927981128999046),(248,102266997956777),(250,517946396431851545),(257,1425423),(261,10994520702001000833034),(262,10994736874783114616842),(263,10994736881380184383498),(267,102266259734699),(268,95669055742090),(269,102266125508746),(270,102266259726474),(274,8597218666330316988586),(277,1585333595798208585),(279,1085494515534741673),(285,1121528813870252205),(288,71636972226331059042861204),(289,810742502202146831),(293,1288149352678916118),(294,576520133112717354),(301,69519950035413760782499974),(311,132505983885488),(312,837765747488931879),(324,136903694917813),(328,172627285393437),(336,19193315345),(337,123623216890473809235386382),(338,11289920813158069854226),(339,11289920815357093109778),(346,16175112367),(348,837769598330101906),(349,1089973376620331187),(350,1089971177462849682),(355,69521647356570215791648968),(358,132503769120814),(360,128104850071567),(370,136349106577424),(380,265739867751890958),(381,131956428898385),(384,1085468127255666827),(388,1558296054712647739),(397,1040432681274704047),(399,136351925149754),(401,846853145309220564801958363154),(404,576527280475275320),(405,9150670557827942711496),(411,9187505471138766872729),(414,75263601773416646682837072),(421,133056007512178),(424,8855446079355061403737),(430,2596396037224723877487777549729826),(443,1080987065535692848),(459,8264717858556915441690),(465,78623671803933),(469,136905372663977),(474,12027736550504451858438),(477,1040455773166362759),(478,117661167575174),(479,1103514964244193426),(485,13208332681419164295238),(488,1089990971020664967),(490,1121528813870252208),(491,136905439715529),(493,16711983320),(495,123616354679158742884614178),(504,12175328519691929477130),(505,12323397936960361390094),(506,1080992019110232232),(513,1288153200700383286),(515,1932103070188789786),(516,1080983767806246959),(517,123314123386405014953541657),(519,100066094661648),(523,6510305368),(526,1035951067315855456),(529,856757880895007686586844528662),(544,1855545175393804336),(545,203417369329699),(546,968382784086392978),(557,72846488539944671661162690),(565,2332724718724998253256490438705158),(567,12470404365078758055954),(568,12470512453119216607250),(569,1504264402646474766),(572,136905439977641),(575,131956428611680),(576,1089990970954121427),(577,65894427117316265315844242),(578,1089988771796639890),(579,1089990970819895442),(582,2028471242300489109506482273075206),(588,4722911482202137485337),(589,124523639479311455545344020),(594,616566985868110797346587410584),(596,119304595710044),(600,100065222246415),(601,1121528813870080169),(608,576524531696156754),(609,136904701403248),(611,118761685377159),(613,118761685803158),(620,75264044828578176767950990),(625,1089973921811505179),(629,13355960682153648021546),(633,133056410730662),(635,2434136767347830231678982132613144),(641,19194372113),(643,1121515066753458342),(644,4722884453457749278807),(648,4722888963655520280658),(659,16175128745),(667,576523981403414615),(668,2170465443104858211367390416183313),(671,123314123386407213708361757),(673,1080983763846643793),(677,1080943082922696719),(680,8412710713539151020189),(681,134706416484541),(682,8412728729037172129949),(683,819754099772031030),(685,1630365194696540251),(687,8486322025807343861928),(695,10552546536331604877359),(702,194620672491619),(703,194621209362531),(704,133053457252442),(705,114856217986605281734123580),(706,1982691),(717,102816686669997),(721,96768768434215),(722,70372435370001),(725,127008962429102),(732,14497276099),(735,13208413748962376736809),(738,13282160193960348811304),(739,13282196222757367775272),(740,13282196226605859799080),(745,136904701575337),(749,9150666051479267508390),(750,252231818252861462),(751,16108069036),(752,86446092011554648097153052),(754,7708172342584394489531290641326106),(759,1288115264998834198),(767,1292565532004139034),(770,15906611372),(773,8929264587446643253417),(784,183623811121199),(786,14563418203),(796,9039999095636198351046),(798,252231818252861465),(799,63779258589276),(804,549957784193497929607120731413282958934050),(807,1585337444088897613),(808,35063092001903540909523014),(809,122105824837159730362515490),(813,134706416484532),(814,136355885252788),(819,123314123386405015691821122),(821,8929192506210756149362),(823,15053052125886106181698),(836,65289927304997658250379415),(837,1116991675178483841),(841,1089933788496666641),(843,3539072),(848,193522167455817),(849,7584096344),(850,14351864145614343323654),(851,2213875024314650247182),(852,14499438098204019736582),(853,14647012050793696149510),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,1288079524898250777),(860,123615100178949695544049670),(861,3514655),(862,3547451),(863,3383424),(864,14499591230488700059682),(865,14647165183078376472610),(867,3481873),(869,86447346507247450219020379),(870,14794739135668052885538),(871,166029410197518),(872,3449113),(873,211692274780913678),(875,132503299317935),(877,3383583),(881,25577393810344079191474197003519500690074068238353),(882,3547423),(883,14499591248083033849922),(884,3187043),(885,3186987),(886,3219787),(887,14647165200672710262850),(891,3350823),(892,216198623455789070),(895,6510215197),(899,216198623455789073),(903,14462468055461750177808),(908,810742502202245148),(909,14942313105852063088706),(910,1585329197751697425),(911,8892366571509669814442),(912,3449143),(915,3547447),(916,9187564043226314096814),(917,770185909051547674),(918,6510280733),(919,1035930179346415677),(920,1360184397399408654),(924,3350845),(925,80273610948709),(926,1035908187906162790),(927,2028448957264014187361744988487686),(928,1089951383434608754),(929,1080944184179867760),(931,1116972981198831736),(932,15052993570294320398402),(935,80273610948714),(938,3383631),(940,1558304301117038674),(941,972895725602603025),(942,3514703),(944,3187027),(947,1884387),(949,3449175),(950,1040455772025577647),(951,3514711),(952,1116996623987441793),(953,4243142982560129671197),(955,3383643),(956,1116958686003912803),(957,72544035498877165318299690),(958,3514715),(960,4722848421362262564881),(962,8597020504648110669993),(964,12987084355170791555159),(965,3023201),(968,6510305360),(971,972895731106586825),(972,3449191),(973,11585073225236054728730),(974,43985162911761),(975,132503769047097),(980,3416427),(982,3481963),(984,122408203798455938494070850),(985,277331515939597768003812868140),(986,8855274888140710928435),(988,1666398390298755122),(989,8892267494516890919078),(990,70372435550233),(991,576517383058546710),(992,193521630584924),(994,3383667),(995,66528171884636),(996,3449203),(998,96768432914478),(999,93469629595694),(1000,130304208887976),(1002,14020606479782770327612),(1004,136905372786883),(1005,20106885878558996460207921833785753618),(1006,136349106503695),(1007,1657386792460812385),(1008,14020070494803673833564),(1011,65289927034732198289293326),(1013,7158178969948368552070),(1014,63778184716348),(1015,70375254491216),(1016,463918595743883281),(1017,70376529690716),(1018,3440768),(1020,73148498570862451714842824),(1021,62129588273200),(1024,8855473083357954695207),(1028,16107962497),(1029,9187564043226314358984),(1042,1693419988130267192),(1059,1558304301049856059),(1060,107212048482320),(1064,8302007669518789459982),(1078,819735405792378934),(1080,837749804301860922),(1082,193520556793944),(1084,972895730300936330),(1086,981864992377716826),(1088,1008886590141939808),(1090,9187568552323835166893),(1092,576519582350270546),(1094,1035946675981140168),(1096,75264487757631218826027176),(1098,1121529363693281496),(1100,1932092074401251350),(1104,1657386792259428400),(1105,4464630033127347781692),(1106,252231819058159630),(1107,12765561280206010277917),(1109,14020102016151365050397),(1110,136905506881717),(1111,1558304301117038618),(1112,576524531696025650),(1148,14020102020550418194477),(1159,270248416054059022),(1203,1094495120471548102),(1207,576519582685814801),(1208,16174686254),(1209,136905507012789),(1211,157236270161942),(1212,136901815607472),(1213,3449209),(1214,9150670554525783654568),(1215,1008908577555570715),(1216,3948013103322346209294),(1217,1035947773545725979),(1218,63779258589244),(1220,74962256293719262832951494),(1221,66528171720760),(1222,62129588412464),(1223,70375254458448),(1224,102816686710960),(1226,3481959),(1227,4722884455657577693222),(1229,11142297321521979711530),(1231,3506304),(1232,1089987120515678387),(1233,576491542320398358),(1234,7342380665317805056038),(1238,11142315338119512449038),(1240,136355885252793),(1243,13577348635934796931113),(1247,1288077326143430681),(1248,157233853964302),(1250,1044962122311065775),(1251,1121523864993988761),(1253,963850593868234838),(1254,3514721),(1255,3481935),(1257,1292603468309823568),(1258,11811659833),(1260,3416379),(1261,2580767),(1264,3481903),(1265,10588949044705714552854),(1270,2482304),(1272,3547439),(1274,1040432131183337622),(1275,9150593984536427307062),(1276,3416445),(1277,1121530462063755417),(1278,1589797059895279630),(1280,14315123807345938333762),(1282,14430003350),(1283,132503769120943),(1286,3416411),(1291,16644833409),(1292,131951596937240),(1293,1121523865665331384),(1295,299615645683329272013247643682),(1296,1008926173768187931),(1297,216198623187353614),(1298,9150670557827942449320),(1299,102266461053066),(1301,1035930179346415643),(1302,8590114830),(1306,1630361895557636173),(1307,123159933321309),(1309,1116994424628682904),(1310,132502963200105),(1311,1085469226834428073),(1312,15906472108),(1315,2170465435547780508135207559380998),(1316,3416435),(1317,11142315338119445266446),(1318,34758831188952051322503190),(1319,119311374540934),(1322,1085469777127088284),(1324,1121523865262686420),(1327,103915594293390),(1329,4722848401019082522671),(1333,1711429987989159996),(1335,1657386792460615728),(1336,8412728729038447247554),(1337,118211594215559),(1339,9187505493132019597506),(1344,136903694680169),(1347,1914056233065988110),(1350,2028404386284037923462673126735878),(1351,40686628061198),(1352,8892357587952331268290),(1353,1121529363693240532),(1355,7261870236196289693586831184281622),(1358,136905573990569),(1359,819750799357165583),(1361,8855139796093801996316),(1362,4722803382067185033238),(1364,1414162721406165018),(1366,70375254491224),(1367,576511335945879578),(1369,53332421525578),(1370,247615514018863101733507317766),(1371,127007620407462),(1372,1292566082363932698),(1373,3210003717241516040217),(1374,1121520016703504534),(1377,8929233021562958790748),(1378,2028466291749516060052333485178886),(1379,1630365194696540234),(1381,3473536),(1382,62129588469840),(1383,111834788989416825252872242),(1387,157234122432534),(1388,1558298803491651610),(1389,11585672273262237646895),(1390,8590319642),(1392,70373710807054),(1393,8590147606),(1394,70374851321878),(1395,8590114833),(1396,1657386792527921249),(1398,1090003058870198353),(1401,3408000),(1402,576493741612023834),(1405,576509136654090262),(1407,132506722107596),(1408,576509136654090295),(1410,1711434386572542012),(1411,576493191252230170),(1413,4722911466257004249113),(1415,118761685926023),(1416,15089733922307694616582),(1419,616567892894588977933727752392),(1420,1121520017039089872),(1422,544999334170386520),(1424,1540287703315832914),(1425,157236001693722),(1426,130307229155533),(1427,576527279736946744),(1431,14942272563556993163270),(1435,1121530463808970968),(1437,62128917282904),(1443,1008923974476578905),(1444,190221619183645),(1445,916177787583101432530488442964),(1451,43985162944529),(1452,1396163716999209010),(1454,190222692999197),(1457,9187505488733838868674),(1458,576519582283071558),(1462,19193348113),(1464,1666398390298886226),(1465,9187573055923462799573),(1466,2028456387322249135360833805762570),(1469,576519582283071502),(1470,819734303528853558),(1472,1085463728873414798),(1473,1085463729074946190),(1475,837765749099577482),(1479,12617908281),(1482,1040450275608019079),(1483,7158129430352400441490),(1484,157233853972505),(1485,247615514129584100224161562642),(1487,70374851321870),(1488,70374851321873),(1490,1085463728604979342),(1491,1080987619922960528),(1494,8590147601),(1495,14462706768234112671750),(1496,157234122432529),(1498,74962256293718160435437736),(1504,1630361895557619754),(1505,1089975025887764626),(1507,7627077366491404415415201427030088),(1508,1558304301117038651),(1509,113652604392412726822567977),(1510,4722803382616403951638),(1511,14020102020550821240924),(1513,8929206035155875692742),(1514,1121523315976626377),(1515,1085494518957662409),(1516,132505110683753),(1520,132506722107537),(1522,183624683593798),(1523,1012735900393173226457181380626),(1527,15906463915),(1528,1089990971021205705),(1530,118761684885527),(1531,851280396406726710),(1532,7708053498225039626522321135951882),(1533,100957481266341228285886534),(1534,1666466566462398514),(1537,157236001693710),(1539,118211594469399),(1540,1049465169229701254),(1542,8560329705972183711912),(1543,8929061901822569136274),(1544,911199133549168778855748345964),(1545,1121523315238314134),(1551,75264561580636860640370904),(1552,1121529364297220297),(1554,136904768684185),(1555,1288079527045980215),(1557,1338782651207984607975840436797446),(1559,1089990971155439762),(1560,15200693644017212915800),(1563,12618090910408166268950),(1565,1040428282691272873),(1569,157236269916174),(1570,58829979230222),(1575,873796744135131270),(1577,1035946125889290374),(1580,7158124910807975280774),(1581,8523413684433464967302),(1586,837768498281513018),(1588,8855274904080005603375),(1589,15369437304),(1591,576487143736950822),(1592,11437499272096421175334),(1593,29922832695026112912244742),(1594,132503702012077),(1595,128107534688406),(1597,136905573990589),(1598,127008760782983),(1599,15532735037343917735992),(1600,8929305058264664907793),(1601,8486511180284925698087),(1602,1121528813870399654),(1604,1117012566838542363),(1608,13577380161131920097297),(1610,8590319638),(1611,4722830383871055749134),(1614,1540279456911474743),(1615,1080966175620202523),(1617,1657386792527921232),(1618,1504264404458881038),(1620,163425616307353245215308726278),(1621,1089968428347703312),(1622,1089970077414260850),(1626,9187564045974489211056),(1627,8412526042313250930856),(1629,56826413423925238221193362),(1630,132506721845420),(1631,851283145722814630),(1632,1040455773099180166),(1634,127008760971335),(1636,123159598211216),(1645,1504261105521393734),(1646,1504261105521393678),(1647,8966153565944704819334),(1649,106394622693016218626949217),(1650,119857237205085),(1652,136905439895721),(1654,56826413423925238221193367),(1655,8486321992267675230262),(1657,7969961829223346929810),(1658,1040455770549117063),(1659,1044962120163614886),(1662,6789226075725338370219),(1663,6862981525173181964454),(1665,1121528814205984944),(1667,72846193360509896266252482),(1669,1121530463204958380),(1673,1121523315976298665),(1674,1504255606821888014),(1679,9150548930945954291766),(1680,118761685573767),(1682,1121514518809747640),(1684,136905372336297),(1686,131955691233424),(1695,8929233021562488823895),(1697,96768768655499),(1701,128104850071694),(1702,1002761658176755697778466242579),(1703,13208386729564038815782),(1705,1080963972637270070),(1706,19193520150),(1708,9150431837357253959832),(1709,128106460790951),(1711,9187527987483609186358),(1712,1067455378080784550),(1715,96768767614991),(1716,123157852946525),(1719,16175112368),(1720,114908562800774),(1730,247605237042488134778759692312),(1731,14020034461607131578397),(1734,75264561576132708304052391),(1735,9150675058121249792105),(1741,544998782937825309),(1745,132503500611645),(1747,8412566580757278351528),(1751,13651113095330339184727),(1754,136355684065397),(1755,9150675030637351862389),(1756,124806650757288),(1760,102816686661805),(1761,134706416476340),(1762,1090003059340124272),(1766,1116992770998689846),(1767,136901815558313),(1768,113643749955257346237980728),(1770,123615100178949695544115210),(1784,1040432681274720431),(1786,66528171753532),(1791,127005338452137),(1792,66195846802871445708161179),(1796,1121529363692978356),(1798,11437499272096421175318),(1799,1103514964042612871),(1800,98967590600810),(1801,70374851567630),(1803,1026919682631098536),(1805,119857236893723),(1807,75264524642109965081100456),(1808,8486484121854260568154),(1809,1008926170479853643),(1810,69519950035413760782459014),(1811,117657945169943),(1812,837769589873303595),(1813,1008927826593251472),(1815,1008905284121591904),(1816,66526963761232),(1817,6862981525173181931655),(1819,252231818252828686),(1821,117659959230487),(1822,8486186851289478258711),(1825,1035926881885814886),(1828,9150620988537844391975),(1829,1094502817254269129),(1833,183623408468015),(1834,1396163716999208998),(1835,1288061932712206361),(1836,981886983817609243),(1838,26391433494550),(1839,13355951674954057474095),(1841,62129588011025),(1842,157233317101585),(1844,14942313113000029519938),(1847,15052993577442286829634),(1848,222109000056931),(1850,74962256293718159898493070),(1851,123617129618052973334986786),(1855,1914089222441812010),(1856,1585329197751689233),(1858,14351864159359312551942),(1859,1121530462734844057),(1863,9187564043776405405867),(1864,62129588420650),(1866,9187573055923462774873),(1867,70375254491153),(1868,1089975026223218802),(1869,1396207697397170198),(1872,14351864157160289263626),(1873,123709420912663),(1875,103371644061172647422779414),(1882,4722884429816101527578),(1883,13872496542763753201720),(1886,188030850195478),(1887,157233853874183),(1888,11879653422),(1890,14942159963120948363279),(1891,891425031574052344718489354278),(1892,11437526291494759424041),(1893,767614100285683728870908674075),(1894,70370489188366),(1900,517976086736068650),(1901,8486466127797655748697),(1903,837766299459616934),(1906,576519582752784426),(1907,1010267275345448851108805279782),(1916,13651135613328006242354),(1917,1117012562409168989),(1918,70375254458385),(1922,66497856833793073716871316),(1925,96768164479022),(1926,66497856824778177679360139),(1927,222849156487367541195838472207),(1928,1121528813870096557),(1934,1558308699096408093),(1936,122407096840666035289022479),(1939,1089950282312065105),(1944,68916815309192502525001883),(1949,981863890114289680),(1950,1080983767806246939),(1953,70374851567638),(1954,4722848400468722704410),(1957,4722848401019082498074),(1958,1693423836756484184),(1959,1121528813870317752),(1960,981902378725490711),(1963,576514084724908058),(1966,1089956879381831773),(1967,837769592356388891),(1969,576514084724990011),(1977,594245071879327059109264850984),(1978,132506721951920),(1979,119853881761885),(1985,1558304301049856011),(1986,1026919682966642856),(1987,108203104088588605979025455),(1988,157234122432526),(1989,136904768675993),(1990,508965587872096273),(1995,1085492316847087784),(1996,4722803382066648162318),(2002,1080966172666880043),(2006,1080963428250927248),(2007,10552546500600698503227),(2015,981883686357368922),(2018,1080990361923018823),(2027,157233317068817),(2034,106394622792095409355104348),(2052,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77e1ec861707e9 0x212c4028f8d1191 0xefc67941ef9196 0x98401783bd00e6) (w 0x17cc651402f8b66 0x8e670d8e5883fb 0x3ec35d8b6d1009 0x1e6a11ecae3133e)) (q (w 0x1b744ec8e0d13aa 0x2b5a12ac6df0e42 0x3d7c45f425793c6 0x9f66a581c684d3) (w 0x17a2143c07f1301 0x1540b0428d8f5a 0xaae00a884a8553 0x19ec03142b1862a))) (q (q (w 0xade0028cde8567 0x17a2158c2b11041 0x167a15fc3f90802 0xf52164c1ed03ca) (w 0x3e5a167cd030822 0x1a743f942ff8a4e 0x23842bd88de8607 0xc1e67788c8860b)) (q (w 0x83a18bc7a70b91 0xecc39f420f8dfa 0x11b42328bc10096 0x22bc21582bf0786) (w 0xfa466e88890af6 0x1df456587ad139e 0x36bc48942bf933e 0x163c2c489231296)))) (q (q (q (w 0x203c77c881e8633 0xc6048d42863b 0x157c118821b197a 0xc8650382811a52) (w 0x1f1a192cea11aa9 0x1afc3c185650c12 0x181c0c48aa2864f 0x183c16583de8663)) (q (w 0xb0c324434d8d1e 0xd342f985fd143e 0x17047378e690662 0x216458e866303da) (w 0x14f4323884f108a 0x1f8c3e987b70562 0x1a7c3fa87c90d7e 0x5473b884a8663))) (q (q (w 0x2f2c1a685fd06a7 0xcc427685631cde 0x1afc3db87d30fc6 0x1a7c427884510b2) (w 0xd841a943318c8e 0xd364228859109a 0x11ba1a9c98b10c9 0x212c3dc82f30172)) (q (w 0x8a43598015058a 0x2d2c2be89850ff6 0x1a5c3fa87270f92 0x1f4c3328dd10b86) (w 0x28043c987610d7e 0x13b42b18e6f1cd2 0x1504198835309ba 0x211442c85310a7a))))) (q (q (q (q (w 0x2194323869f109e 0xb14324433190ae 0x19946e885c3143e 0xd4e2fe86470d3e) (w 0xb2c1a6833b06d1 0x1d2438d873906a6 0x1f1c3e485fd0bf6 0x211442c87f51bea)) (q (w 0x191c31f869f109e 0x139c27686bf0fa6 0xcc442b88650d3e 0x1afc1938c308597) (w 0x1a7c42b83310596 0x634165c8650c8e 0x63c08287fe864f 0x208434f899f0d76))) (q (q (w 0xaac1658865064e 0x266c7628e70820b 0x15fa155c205135a 0x6943748ec50232) (w 0xaac133826b0d5a 0x2192155c2051cbe 0x1a7434c8857000e 0xc9e3ac885e8597)) (q (w 0xe941e7863917ad 0x2d8c5b98b3715fe 0x172c3ec8d6f059e 0x1b46dc8c848663) (w 0xd4e3cb888c869b 0x14e02e80530835 0x369a02ec42d17b1 0x3c44112436186fa)))) (q (q (q (w 0x172c19043658462 0x66c5e0888a86d3 0x1e0442f438d832e 0x161407585ac8727) (w 0x2e0c2af80ab0cfa 0x32f420881a90422 0x3ae00a861b0c3e 0x24403980591975)) (q (w 0xdb412c8b83005a 0x16600a81af0422 0x35bc1b08171196d 0x1ffc1c98856873f) (w 0x1a5c37282d11886 0x3ac0bf8a37073e 0x175c50b80590a2e 0x1660758059073e))) (q (q (w 0x233a01bc4f1006d 0x1e043fe40ef81de 0x14c40778037107a 0x169441a40ef8a2e) (w 0x3bc50b88111182 0xdbc503830b142e 0x3ac2da80150322 0x8440e8405980b2)) (q (w 0x172c1b0855f140e 0x35bc00a80591a52 0x31fc49d405981d6 0x28845cc867d0dbe) (w 0x285c4608835127a 0xdc194884081df 0x21940768ae4806f 0x3bc01b8843119e)))))) (q (q (q (q (q (w 0x540e88a170cfa 0x6240c185b51ade 0x145c075830b00b2 0x28ec2e58224806f) (w 0x62400a80370422 0x187201bc0eb00b2 0x285c05580ef83b6 0xd641b085d71a96)) (q (w 0x60c51b8037140e 0x35bc28b80eb00b2 0x25f40f98d42806f 0x16611282310436) (w 0x2ac28b87ef0055 0x8fc51b861d085a 0x285c28b811714be 0x24da015c037140e))) (q (q (w 0x28dc50b835901ca 0x28dc50b87ef0a2e 0x1fbc46c40e58a2e 0x145c51b8a1701ca) (w 0x39421680ee81cb 0xdd451b8a1706b2 0x149c6b7802b196e 0x5401b8f7500b2)) (q (w 0x3892015c517140e 0xd942af821b0006 0x3dd40158d290b96 0xae01b8015140e) (w 0x230441a81450c79 0x6dc216879111b2 0x187419a80370616 0x542e58225046a)))) (q (q (q (w 0x1660158d6f03a2 0x1164071826f02d9 0x140af81911992 0x1645c38d710156) (w 0x84c11a82330c3a 0x744197822506ca 0x145c2e585d5066a 0xac01b8d6f002a)) (q (w 0x5d403c8e848057 0x2fe4361405982f2 0x17ac2f48197009e 0x1c4437486eb0afe) (w 0x162c2db82730e1a 0x1eb44fc822903d6 0x2b2c57987fb159a 0x66c2f540e38be6))) (q (q (w 0x124409140e5832e 0x1fc66e40eb8dc6 0x48e12c81c681df 0x57e29a845f1111) (w 0x22ca0edcf990b01 0x233442080ed192a 0x1a6434b4233802a 0x2072137c6e512ca)) (q (w 0x22cc13781891cca 0x5fc271886284df 0x27f438e426f84de 0x11e44b0427384da) (w 0x15144ab81c104e6 0x544668e9919d2 0x325c466427380fa 0x161439442d1802a))))) (q (q (q (q (w 0x1f400a82d112ae 0x9cc1c082630d3a 0x62440e818d1276 0xcd4459817f10c6) (w 0x11240ed426f84de 0x24ec34e826f12c2 0x218c40e807d031a 0x8cc459817f0312)) (q (w 0x1a741a5893a83b7 0x23320edc1db0467 0x22c34e80150196 0x3e240bf88628197) (w 0x32c420899f0d76 0x76c472869d0116 0xd2c3de40cb9166 0x32c49d818d1082))) (q (q (w 0x32e4598015119a 0x263c29684350e91 0x2734327840b155a 0x2e429141db933e) (w 0x267c3be813f15c6 0xde140803684df 0x3e22139c2531979 0x972168c29113b6)) (q (w 0x4cc1b180cb0e56 0xca6472823310c6 0x4cc0658bad1955 0x239443182330652) (w 0x239443182330746 0xd2e21d86fe8653 0xd960a5814f0e81 0x1e12194c3610651)))) (q (q (q (w 0x3d421143938352 0xa04640439f88d2 0x102a1d1c0cb1956 0x3c142af43b98d72) (w 0x383c656835906ca 0xccc255891d130a 0x2a4c69f864505be 0x166461286730cf2)) (q (w 0x1584065865f0b8e 0x1e44496852b09a6 0x1e942da86ff10c6 0x263c1e680151cd2) (w 0x2b340f589070fde 0x257435f87b714de 0x11ca1dec94b0d3a 0x26141d380e300fe))) (q (q (w 0x25946c786610b5a 0x257456685b5077a 0x273c06582450b0a 0x38e34e898f1596) (w 0x24721dec5cb1d1d 0x16841d38879075e 0x8d4109861b0b6a 0x97412f81b709a6)) (q (w 0x7821e0c0cb00ee 0xf0471983cf802a 0x97412f83bd12ae 0x34a433f879900ee) (w 0x258406587f5131e 0x1fbc298892d01c6 0xf3c6a143c18d3a 0xf3e065821b0006))))))) (q (q (q (q (q (q (w 0x21e448e84b51459 0x1e640db85a1074e 0xf66269869d0fea 0x133c263866b04b5) (w 0x134c1d383af123a 0x10a405589570196 0x186c2da83d904be 0xf3c11a82130c3a)) (q (w 0x34a433f8acb139e 0x38c4b080cb131e 0x1a743f78531125a 0x157a12dc9570782) (w 0x32c694825b002a 0x90212dc0e312c2 0xd947ba8cbd0956 0x172c6818b37074a))) (q (q (w 0x308412d82cf19ea 0x14ac2698909129a 0x32c0718961131e 0x24b437f88630b0a) (w 0x38e34e87ef0a62 0x2594278817f1081 0x263c37f886301c6 0xb0450f40e38d3a)) (q (w 0x258465686110c1e 0x224c140827704f6 0x1edc13180cb120e 0x38c3f784930d7e) (w 0x9064b2869d131e 0x32b4308832f1501 0xa0413b827b12c2 0x134c35f87b70196)))) (q (q (q (w 0x38c131869d131e 0x60c19440e38482 0x89411a81d1140e 0x187c0e983d50c3a) (w 0x2bb400a80cb129a 0x38c1d1842d103a 0x2b0a065c0e30d26 0x15840c481831eba)) (q (w 0x38c79380cb12ca 0x38e00a88cc8197 0x2b9a120c7650645 0x210440e80ed0466) (w 0x32c49d818d031e 0xab408440cb81c6 0x1262071cdf10636 0x19fc45f410989a6))) (q (q (w 0x42600a81090467 0x1ff212dc1871041 0xe9c570818f00fe 0x1f4c33185b50b5a) (w 0x191c34c83e90d7e 0x19fc06585851066 0x13fc42184d30cfa 0x17c422d431b907a)) (q (w 0x261434785b5107e 0xc8e41788390cc6 0x191c194c67b0195 0x210c27c84d30646) (w 0x1afc3f187d309fe 0xd8c12d4323907a 0x1a6418d882b0646 0x311218dc4ff1086))))) (q (q (q (q (w 0x61c3fe882100fe 0xc6c191c833031e 0x191c4c2431b907a 0x10fc0c787fc86cb) (w 0x210c2db883d159a 0x20fc18d883b09fe 0x17d410085ea8747 0xa7414c8d848783)) (q (w 0x1f2447c82c90c5a 0x1afc3fa87e30f32 0x15ec34c898b0c8e 0x20ec41b88230196) (w 0x19ec19143cf9086 0x20f418d882b079e 0xa32191c4d309fe 0x2b2c2f8857b07d2))) (q (q (w 0x19fc19580cb1066 0x1a6441e883b0cfa 0x2a4418d84fd1086 0x20e441784f90746) (w 0x32a146c4ff0646 0xc8e323831b8cfa 0xc94356432b9086 0x325c08c8265040e)) (q (w 0x20dc41688230102 0x63c3fe80151052 0x1a6434b86e5104e 0xc3c189883b107a) (w 0x99600a88291086 0x1ab40d2813102ed 0x20846a585f900ee 0xdbc65b8f750d1e)))) (q (q (q (w 0x281c140835906d6 0xc4c1878c7504ca 0x20dc41688230616 0x1a5c372832b1072) (w 0x5441486bf0fc6 0x4c6421883d0d32 0xa047ba8d591979 0x26940654265802a)) (q (w 0xbd4073867d099e 0x16d413288270382 0x1c9c3e981310cca 0x5441486970d7e) (w 0x20f44218699051a 0x1ff2098c32b1076 0x61c0c788211762 0x210c34c86970dca))) (q (q (w 0x109a098c1311056 0xc9603f8b6d0a36 0x273c19288891079 0x20cc34b8acb0dca) (w 0x15423a87fd08ba 0x341c216845506a6 0xa3441788391632 0xacc61043258262)) (q (w 0xa3441c8325058e 0x259c03141318262 0xacc0938bd28567 0x49e2bb84c9093e) (w 0x1a640c78ba10ff9 0x20cc0318c1f1086 0xedc2aa8a711042 0x4c441c8577024e)))))) (q (q (q (q (q (w 0x20f2093c82f051a 0xa3409a807f10a2 0x96c09384550ffa 0x321417e8cf284b7) (w 0x1ff2159c4cd1e9e 0x1334073845515ce 0x2a4412d883308ea 0x20e4146882f024e)) (q (w 0x33415988430d32 0x1144538844b0b0a 0x96c4198475099a 0x20e441781271522) (w 0x20ca12dc131051a 0x1a6441e867b16ca 0x11dc42184c9074e 0x10b4548825b16e6))) (q (q (w 0x20bc41c8131024e 0x15ec2ad4127851a 0x20cc29d87c68263 0x17cc33e867f0196) (w 0x20fc0c38821107a 0x20ca12dc843024e 0x49c41f869b1742 0x63c3fe81871042)) (q (w 0x29c42818c768567 0x225434b86e50566 0xa3412d882f1072 0x1ff4093883f0d36) (w 0xa8212dc67d031e 0x1d6a159c07f07e6 0x10b4093883f0d36 0x96c0c787fd0aee)))) (q (q (q (w 0x1fc168425b851a 0x39c34d8ecc858f 0x4cc5ab83a7099e 0x20843fe843f00fe) (w 0x20fc1468187031e 0x49e12d882b024e 0x2802146c45d0f71 0xd7217ec52d0a5e)) (q (w 0xa6c1554325840a 0x27c43d6829d052a 0xa5634b8acb064a 0x232a14dc69d1069) (w 0x24ba078c83f01e2 0x12fc233883309ca 0x7a412742ab897a 0x1b7c39081b91caa))) (q (q (w 0x257a0f4c6e113c2 0x24dc4ad869900aa 0x2362195c69b0d3a 0xcac102835d8d3a) (w 0xf3e34c890c8747 0xf660d981ad0d15 0x3dcc2a384630935 0x294523811b0076)) (q (w 0x251c0ff86c500f6 0x206a03dc0811206 0xa5c52340818d36 0xbcc0dc81bf053e) (w 0x1a6c465411b85ea 0x1a7471743dd802a 0xf8e34d890487bf 0xe422e868919d9))))) (q (q (q (q (w 0x24ac79e853b02d2 0x28201cc83f0cfe 0x46c18d40a1865e 0x5e436f87210237) (w 0x474034807a82d3 0x98c32280a50146 0xc2c18683810cee 0xe405e81e902d2)) (q (w 0x1b8436d8a0d0d8e 0x152c07681790dba 0x251c481883f004a 0x2842b080150d36) (w 0x2041ee81fb048a 0x1a634d89468073 0x694523803b1a99 0x20fc012830d014a))) (q (q (w 0x1a6c01dc1ff032e 0x29dc51183f7037e 0xc2c1c08c6b04c6 0x1b1c75e84bb02d2) (w 0x1b7c37081e90ed6 0x197c2b0807d02f2 0x134c03483e307ba 0x38ec00a84ff017a)) (q (w 0x20400a803909fe 0x38ec076825a8073 0x1a5429d892a80f7 0x167c06585e30cf6) (w 0x1a6c40089551f0e 0x174c2da8645002a 0xcac27f86790cee 0x27e40c382a907ba)))) (q (q (q (w 0x5e436f87990dba 0x2860c7808100fa 0x20fc01287f112a9 0x2042b085d30d36) (w 0xf7403d80a1017a 0xdec1b5836d0152 0x63c154803906b2 0x2024195818d030e)) (q (w 0x11847b940a3802a 0x2fc52382a7075a 0x7fc3668715040a 0x91c01d40a5832e) (w 0xc3405282f7037e 0x7fc0cb883f01d6 0x12f464e83f70d36 0x3af405184d314ee))) (q (q (w 0x1dac36380a1017a 0x1b7c37086d10e42 0x6b40f1807b02f2 0xdb41bd836b0152) (w 0x1a403e803906b2 0xf74154808107c6 0x6342b0832b002a 0x4e4404818f030e)) (q (w 0xe434d8fa48073 0xe8c02a831e8073 0xee01c832b040a 0x1c8401d811b0655) (w 0x28603e81790dbe 0x3b1a051c67d0075 0x5472489590af6 0x11b433f8164814b)))))))) (q (q (q (q (q (q (q (w 0x291c06c812f0182 0x98c51181bf05d2 0x29429387710702 0x61c43280a30196) (w 0x1b7c3cc8607142e 0xc2c18a807d02f2 0x1acc3d380390076 0xc4419581ff061a)) (q (w 0x24d2051c1970142 0x1f6467b40a58d3a 0x6dc0e080a50b96 0xe041318a230183) (w 0x28c02a819106de 0xec01c80a10616 0x286089807d0132 0x28e02a869d11e1))) (q (q (w 0x3661c183851ca5 0x24c2075c6e1139e 0x253c02a811d8d3a 0x3ac01c80a10d32) (w 0x1b02050c07d02f2 0x3b1c17b87a30586 0x24d420e8c830592 0x19f406585850e52)) (q (w 0x65c12280150236 0x1c84303832b03fe 0x15408e865f0f32 0x210a0b4c69d0072) (w 0x285c0c681bf8d32 0x91e0c6825a83d3 0x3ac050816903d1 0xec03e81790dbe)))) (q (q (q (w 0xe40608a168143 0x3ae33e85848183 0x5a650b80150e52 0xa3c153c69d1021) (w 0xb2601c836b0702 0x1b0c38882751cb9 0xb0c16483df03c6 0x31d406082f505ee)) (q (w 0x181c19581ff032e 0xe401d80a1023a 0xc2c08d40c18e42 0x47419587210182) (w 0xe401d8a170146 0x3061b583de8077 0xee01d86df1aa9 0xec0c7805505c9))) (q (q (w 0x233a01dc0390142 0x5402a80a18d32 0x78e34e88c08237 0x32a08dc0150236) (w 0x11741d3867d0ca2 0x13342678645014a 0x14144fd81690b6a 0x1a7441a8335138e)) (q (w 0x39c1238169942e 0xec07d80bd01da 0x91419580390236 0x63441542c3802a) (w 0xec07682c30746 0xcac10280390236 0xee1b680c08073 0x78a060c69d126d))))) (q (q (q (q (w 0x3b4050411b802a 0x1540f482e50e0e 0x3b409341e3802a 0x1be417c8c688587) (w 0x3b40938e3a8593 0x61c0c782a90592 0xf7409c8015031a 0x28600a80a08593)) (q (w 0x172c39489730b09 0x3a5425e42e9802a 0x16c455b83a7074a 0x1a7442b42f9836e) (w 0x1dac17c8e548657 0x1ebc3d5830b0e4e 0x17ac05e8e3b094a 0xb3c2f88331023e))) (q (q (w 0x186c30f85790b0a 0x1f6417482ff0b56 0xba600a85cb0e52 0x2940e0808b0da5) (w 0xe40608a1705d2 0x46c14d80ed048a 0x4cc55c8e5685f3 0xdac1ba835d0656)) (q (w 0xd7217fc3590236 0x39c05e813302d2 0x1b4c6018e650656 0x1aec0c4817f054e) (w 0x44c04582510e12 0xba405281c105f2 0x540608a170236 0x1aa0b4c039048a)))) (q (q (q (w 0x28417281c100fa 0xe4035c05503d2 0x1a644ac42a782d2 0xbe63b8852705d3) (w 0x1540b443a380aa 0x4cc07686a6875b 0x61c0f4886500fa 0x2841ac80390d32)) (q (w 0xe8c1d6831f05ca 0x243a153c169054e 0x63c0b443a380fa 0x1a6456d42a7854e) (w 0xe9c04f8620875b 0x161426985b3024a 0x29041d6867d164a 0xe436981b705d2))) (q (q (w 0x1b7c36886dd13b2 0x3b40bc86e1139e 0x13ca04fc07d0142 0x1e741d383ad0cfa) (w 0x276404f861d085a 0x1b4c0bc81b70dba 0x284174807d01da 0xc2c51d82e500d6)) (q (w 0x63c02a81e903c6 0x541c0818d030e 0x1ae15381690072 0xa3c0b4826303c5) (w 0x257a035c03900d6 0x63419c409f8d32 0x238a092c0150702 0x5847c481698d36)))))) (q (q (q (q (q (w 0x256a0f1c809030e 0x1aec0f141e98d36 0x944369870900f6 0x20241ee8039002a) (w 0x1a6c49541e380d6 0x5434d80f0854f 0xeb603e808085d3 0x10221f3c1330bfd)) (q (w 0xd8c1d143eb84da 0xb24177870718d2 0x58404083dd0072 0x63c1d681e3030e) (w 0x78e0358809031a 0x1ec383867f07d5 0x63c0c3808103c6 0xf7401c8015031a))) (q (q (w 0x2a201cc06b1012 0x1ae0d981ad0362 0xe3c1ca84ff1119 0x9621f802480f7) (w 0xd120f1c1f502d1 0xe0214cc35b0532 0x392c53842c985a6 0x1a644a7406380c6)) (q (w 0xd6e0d883d8868b 0x23ca1d1c69d1241 0xcbc1ef43ad8d3a 0x4cc12a432f8666) (w 0xb0e1618e2687b3 0x29521ecc3d91cad 0x4e450b818703e2 0x9921f5c039038e)))) (q (q (q (w 0xe40e38139031a 0x7cc65f43f9942e 0x4e414081f9140e 0xfac01c81c707f2) (w 0x1a2c11f812483f3 0x71c09c8281142e 0x72a11fc1f90072 0xa7418a80cb0cf6)) (q (w 0x9640db82f705ea 0x71c09c828107d7 0x28340c381bf0072 0x5e436f87210dba) (w 0xb0c0c782e500fe 0xb2a1fcc0a1142e 0x1a9c1a18133053a 0x1b744ec81870272))) (q (q (w 0x63c172807f02f2 0xb2e0508a170586 0xc7c16581fb07d5 0x4e4140835906d6) (w 0x61c0df8039038e 0x1b7c39086dd141a 0x63c172807f02f2 0xfae0508a170586)) (q (w 0x27c2f5857918f9 0x350c0fd809112fa 0xbd40db825904be 0x6bc1f58a070616) (w 0x4e414085f1047e 0x1ea40fc8039038e 0x5e436f87210dba 0xb0c0c782e500fe))))) (q (q (q (q (w 0x280211fc0a1142e 0x11d435280bd0752 0x5940cc829f0046 0xf9445282f5095a) (w 0xb7c16e8cdd07da 0x281c04f80cb0616 0x8446d3867d196e 0x1c840df8345002a)) (q (w 0x15cc2ba81f90dbe 0x5e437089cf084e 0xf3c548848900fe 0x10b43ce838306b6) (w 0x4e4140823f0c3a 0x63c1728039038e 0x8e0508a170586 0xc2c17a81b719fd))) (q (q (w 0xd640928a07035e 0x7ec011831f0596 0x1fc0bc86df0e42 0x71c09c828103f2) (w 0xb0c0c782e50072 0x1e7a011c0a1142e 0x6dc18f82f505f2 0x1664011825907f2)) (q (w 0x1b7c390823f144a 0x63c172807f02f2 0xa040508a170586 0x7e401c81c70272) (w 0x92011ca17031a 0xa0413f80810d3a 0x1c7a012c039038e 0xe40e38281002a)))) (q (q (q (w 0xc2c0208380813f 0x5e436f872105ea 0xb3c08f829b01da 0x35bc011809f0b96) (w 0x97403b8259036e 0x46c01c81c70502 0x1060118055075a 0x71c00a83330abd)) (q (w 0x6d204fc0230072 0x6ac0d483791436 0x9742af802d1812 0x5404f838104b2) (w 0x61c0118039038e 0x1322016c0411012 0x31ec33c86351ab6 0x27e011801509fe))) (q (q (w 0xaa4034853903d1 0x6640c78081030e 0x2f433d82a706b2 0x5a414e80cb013e) (w 0xbdc61d806b06c2 0x1c8417a830b0702 0x97403b81790dbe 0xf740c682c3036e)) (q (w 0x5401180411012 0xe40e3802d04b2 0xaa412b8168805b 0xb0c034c187036a) (w 0x25cc0c684ff0196 0x202401180150cf2 0x9dc054815707ba 0x71c016827b0082))))))) (q (q (q (q (q (q (w 0x1a41ee409f8072 0x143c00a84ff1c76 0x1a602080231012 0x1b844e7802501dd) (w 0xa9c0b481e912ee 0x1a4065867b0cfa 0x202427f850f1c76 0x71c020827f0102)) (q (w 0x6dc00a802d0072 0x95c1ee40698046 0x19fc5e940a18082 0xaa40508169036a) (w 0x32c0c682c3030e 0x356c03488ad0512 0x202400a81b7013e 0x10413b80a907ba))) (q (q (w 0xe40e3802d04f6 0x174401740698046 0x19dc33c867f0b0a 0x540c681b509fe) (w 0x9dc0ab827f1012 0xe40e3802d0082 0x32c0f180690046 0xbe0208a1907ba)) (q (w 0x27e02081871011 0x27c0b0818d005d 0x14a017c0411012 0xf8c53b85710aea) (w 0x9fc33d85df00d6 0x22b40348261013e 0x9dc05480231012 0xe40e3802d04f6)))) (q (q (q (w 0x22b2017c041005e 0x202401189731122 0x9ec02082770152 0xbc01c81c7005a) (w 0x28640da81e280a7 0x8c00a84ff0a1e 0x27c0b083dd1012 0x1a602980cb0082)) (q (w 0x9dc0ab86790045 0x10401c81c7005a 0x7d40b040a180d2 0x286402980cb013e) (w 0x2f4a04fc04107ba 0x6d458c8d250a4a 0x540c6809f02d2 0x9dc0ab88090046))) (q (q (w 0xe740ef806900a6 0xb413d83f507a6 0x1040178039038e 0xf64065402d8142) (w 0x8c4c888ad02d2 0xa9a017c3dd01da 0x154c03f89810cf6 0x2c6433b842d1a5a)) (q (w 0xbc1bc81b503d2 0x61c1548a1901da 0x8c00a837d031a 0x55c0c7808107ba) (w 0x106404802d0462 0x6d433c806302b1 0x15cc50c802f06f2 0xdf40c681870552))))) (q (q (q (q (w 0xf8c4048023002a 0xb4118815700d6 0xf9c56b402f8082 0x10601681fb053a) (w 0x19fc1538025050d 0x5a40f4818f0102 0x3e1445680cb0082 0xaa41618dcf0702)) (q (w 0x20241ee818d030e 0xb4011806b005e 0x2aa2012c039038e 0xb0c56b86dd13b2) (w 0x7ec09983dd031a 0x202401181870552 0x940ab821102d2 0x9601c81c7005a))) (q (q (w 0xbe0de81c51519 0x190c1d1845d1f05 0xd24149802f0cf6 0x9544ec8a0d0196) (w 0x7ec0ba85dd0dba 0xd7410f811d0146 0x19b418580c10422 0x340c3b380a50c36)) (q (w 0xa6c0768281046a 0xb41188a07066a 0x15408d8039038e 0x353a029c023004a) (w 0x22944ca807704e2 0x84c706829d0e46 0xc2c060821106ba 0x340c052861b0b6a)))) (q (q (q (w 0xa6c0768281046a 0xb41188a07066a 0x15408d8039038e 0xca41d140638046) (w 0xd74029814500c6 0xb401c81c70422 0x14e011802500aa 0x19dc1d582e107bd)) (q (w 0x8c02a832f0702 0xe40e380250502 0x300c6b38a4c804b 0xa741a187330d76) (w 0x71c140802d03f6 0x15408d80fb0072 0x34a401d40638046 0x9602980248077))) (q (q (w 0xe40e382810075 0x281a01dc02300aa 0x71c1188235196a 0x9401680230072) (w 0x129401d832080a7 0xeb4029832f0702 0xe40e38015000e 0x5a2034c0230c46)) (q (w 0x61c0da81611576 0xb40fd838106b2 0x143c50c8015017a 0x20601180251012) (w 0x61c0b083631575 0x2040ab821102d2 0x71c404850f1432 0xb40fd80230072)))))) (q (q (q (q (q (w 0x27e00a80bd004a 0xd740998ab915ad 0xe0419583590076 0x46c197817f01f6) (w 0x27c003805300d2 0x188c01681fb0046 0x182003c015017a 0x15d40da821b0bbe)) (q (w 0xf8c0358a770ae2 0x5414082771012 0xb40118039038e 0xc82003c007004a) (w 0x14c198867d065e 0x1c27f88090502 0x8c01c81c7002a 0xbfc1ef4007804a))) (q (q (w 0x9428284790536 0xe0401681fb000e 0x8c02a8053065e 0x18403180bc80c3) (w 0xe041ac803b06ba 0x540298055065e 0xee00380cb0046 0x5a40c3877302c1)) (q (w 0x20418581570422 0x20241ee84ff017a 0xe40e380150076 0x32c012802d0046) (w 0x1040b0402d800e 0xf7400380cb030e 0x13fc05e850f05d2 0x5401180251012)))) (q (q (q (w 0xe40e3802d0502 0x71c016828102d2 0x202427f81b50072 0x8c012802d0502) (w 0x1e00a8039038e 0x9fc40f40238f7e 0x257c5bd892e804b 0x1a1c260402d800e)) (q (w 0x2b2c3d685e91112 0x2d9201cc00707d2 0x1bec1d986ef0796 0xfa4772820b1952) (w 0xee00387f50f32 0x14ac49e842d0229 0x11c4578ad9005a 0x119448f803b0096))) (q (q (w 0x17e401c846d08ce 0x17a44b185f10bee 0x3b943be87ad0262 0x24bc1f4899f1596) (w 0x32c4af867f0af6 0x253c48589590cfa 0xe600382450676 0xee047808d0e8d)) (q (w 0x1442020c1810585 0x1db44448959092e 0x19f4065858508ca 0x1a945008041119e) (w 0xe9c01088650286 0x24f42158c4316da 0x10f421989cf0d76 0x267c573826f0872))))) (q (q (q (q (w 0x253c485802d1596 0x257c49783e9112e 0x10633f8077000e 0xafc029c2b70195) (w 0x12dc48f83b50b32 0x225c4a7890b1112 0x273c215802101ce 0x15600383e91596)) (q (w 0x1541ff85351401 0x50c35286b10e9a 0x10ac0bb83c30042 0x267c51689cf0d76) (w 0x253c485802d1596 0x257c49783e9112e 0x207c01d80070162 0xb603b867f0082))) (q (q (w 0x238a01dc00715b9 0x267a020c8e1131a 0x36c4ad4055800e 0x1c5734061800e) (w 0x1a63b681c680c7 0x2182035c0071759 0x4fc1cf4081820a 0x18845cd8426811b)) (q (w 0x274c150408f8116 0x32a04fc007087a 0x195c06540a1855a 0x29632180ca8147) (w 0x1612054c6230cb5 0x188c15e40c18c46 0x3be311848681b7 0x19a208ac0070ad5)))) (q (q (q (w 0x1c331411b800e 0x47e3118480823b 0x1a32092c6230909 0x1c3064139800e) (w 0x566003868e82af 0x1a420b0c0070ad1 0x188c3404165800e 0x6d631182ba82d3)) (q (w 0x2ab20dfc0071459 0x1c4d141df800e 0x7a60038b0a83c7 0x2f4a0fcc0071601) (w 0x1c35f42138c46 0x9560038bc6847f 0x1fd212bc0070d2d 0x1c5794261800e))) (q (q (w 0xa1e0038aca84f7 0x2c1a144c0071111 0x1c571429b800e 0xaa631183d6854f) (w 0x1422156c62317e1 0x188c60742b7800e 0xaf6003898e8577 0x265a165c6231129)) (q (w 0x1c26042e5800e 0xbe60038c9085d3 0x2f3217fc0070fdd 0x188c6da431f800e) (w 0xcae3118dc48643 0x33a2197c6231b6d 0x1c3f943458c46 0xd760038ae086b7))))))))) (q (q (q (q (q (q (q (q (w 0x298a1bcc0070bc9 0x188c6c6439f800e 0xeae0038c6e8747 0x2a921d6c0071e99) (w 0x1c64b43c3800e 0xf3e0038c948797 0x2bd21ebc0071ead 0x1c7f243d9800e)) (q (w 0xf7e0038eb487bb 0x2b3a1f1c00719c5 0x1c59343e58c46 0xfae00388aa87cf) (w 0xf421f6c0071e85 0x188c30543d18c46 0x466003811887f3 0x2aba1ffc6231785))) (q (q (w 0x1c05a4409800e 0x1056003877a816b 0x221220dc62308f1 0x1c327441d8c46) (w 0x10ce31187f88847 0x370a21cc8ad0195 0x1c4f644478c46 0x59e00381668897)) (q (w 0x2e7a226c0070a6d 0x1c0ae444f800e 0x11460038ee482bb 0x372126c0070499) (w 0x1c60840dd800e 0x115e003878888a7 0x2bea22dc0071d99 0x1c7b1445f800e)))) (q (q (q (w 0x118e3118e0888c3 0x30ba019c6230065 0x188c01344658c46 0x1c4584027800e) (w 0xefe31183be88d3 0x1d2239c00711f1 0x1c4b74075800e 0x8f6003823c88ef)) (q (w 0x2f3a23cc0071e89 0x1c24c447b800e 0x12160038e128903 0x3d2a0eac00703a9) (w 0x1c1cb4487800e 0xafe00382be872f 0xc62244c0071d2d 0x1c0ed43198c46))) (q (q (w 0x124631189a083b7 0x3bf2198c3310195 0x1c0af4495800e 0x9be003826e82bf) (w 0x422065c0e30195 0x1c5b240e3800e 0xc9600383248213 0x13ca003c0070529)) (q (w 0x28dc1cb42958c46 0x3be5d380ee892f 0x1f8a24cc1a9147d 0x101c02a449b847e) (w 0x191c41244078a76 0xd8c1bc8346893f 0x3c3209dc13b0a76 0x934464434780be))))) (q (q (q (q (w 0xa1c2bd8e7e86f3 0x93471085ea8947 0x17c4252c2870f5a 0x302465e44a783f6) (w 0xc00a82811a86 0x86c10b85df0957 0x8d4253867f096f 0x10ce219888c894f)) (q (w 0x96c2bb84d30901 0x14c404e89370302 0x19fc49486470f8e 0x24dc312843284b7) (w 0x232412d895f02d6 0x24042f88595002a 0x129c33f89290c0a 0x290420883a10736))) (q (q (w 0xcdc33b439b846a 0x1374181895f0c8a 0x2c945a389371eee 0xe6c48c82b709a6) (w 0x165433f8a411252 0x129c4a985f1046a 0x14a41d081248607 0x2c11a86051482)) (q (w 0x8d425b412580be 0x141c5da43038606 0xaec26287d10c2a 0x27143b683f904be) (w 0x16c00580c103ae 0x33020ebc235042e 0x1ca4028895f04b6 0x94212dc0c11192)))) (q (q (q (w 0x5412d43378896 0x29042ef82150822 0x17c400181690c0a 0xda12dc303046a) (w 0x3840b6439b831e 0x97c1cd809081c3 0x3042d7861519ea 0x86410d85df1252)) (q (w 0xe6e181825b046a 0x1fa44bd879f1049 0x191c070809d0272 0x32f43e8895f0b6a) (w 0x73c0ec819d077a 0x177c20c839b04a6 0xd541a786051482 0x24a412d821b0432))) (q (q (w 0x240418182350be2 0x73e1858da281c3 0x1af412dcc710686 0x257c3dc87cb0e4e) (w 0xa046a183bd036e 0x1174464829d03f6 0x17c092852903ae 0x85c47086050bbe)) (q (w 0x8d4070867f0436 0xef202fc30317de 0x16ba070cc8504a6 0xa7412d427384e6) (w 0x20940e7815884b7 0x96c6e688cf039f 0x1c9c35e897b0fc6 0x96e12b8261047e)))))) (q (q (q (q (q (w 0x191c4bd87e3039d 0x96c4738261047e 0x16d430a8d43036e 0x4940eb80e104e6) (w 0x7ec2f881690bbe 0x85c18180c117de 0x93446b4125846a 0x358430a85ae839f)) (q (w 0x96e282810a83af 0x72a1a1c0fb05ed 0x388c2bb84d307ce 0xa41a380af07c6) (w 0xe04185832d05ba 0x1df44e687ad0bda 0x18543e88055050e 0x316c2d785b50b9e))) (q (q (w 0x7ec2f8872900a2 0xc02f83030182 0xd3c33f805b00ae 0x29042088605042a) (w 0x5411a81250bbe 0x146126892e8053 0xc2c130897b093e 0x17c0fd85f10702)) (q (w 0x18542da80e10cfe 0xc0c060821904e6 0xa410d834f0bbe 0x73c4704029846a) (w 0x16e126809c80af 0x217a02fc8a7064d 0x1ddc3f183eb049a 0x169c052845d00be)))) (q (q (q (w 0x5c4132805b1a86 0x17c402b84ab0502 0x26c419485df03f6 0xd1c1698a410742) (w 0xb6c10d860505ba 0x8d410b81f10fa2 0xf6202bc0290636 0x21541b1805b9c36)) (q (w 0xb741a3805711ae 0x7ec0f887d105b6 0x8d410d8605042e 0x15e014831b0652) (w 0x1f444be80a119f9 0x86c2ca83010196 0x8d42ef831b042e 0x39c26781288143))) (q (q (w 0x46c17a87b109a6 0x16d40db8d5b0f26 0x166413981d70afe 0x1eb42f585790956) (w 0x95c14387d30e4e 0x248c49488bf047e 0x86c0fd85f111da 0x29041fb85df042e)) (q (w 0x28418d8329046a 0x292057c02900ae 0xbd414980e70906 0x1914269837905e2) (w 0x95c412811b0e4e 0x356c2d3800b0652 0x16d430a8d43036e 0x177c10b81fb0be2))))) (q (q (q (q (w 0x29041d0831b0436 0xa402b80a1046a 0x32f202bc7d3015e 0xc6c10b80570502) (w 0x8fc01482350bbe 0x177c10b821b0956 0x15e014831b046a 0x934470809d00bd)) (q (w 0xb841ba80a508ba 0x30243e885a70dae 0x17c46a18cbd0726 0xc2ef821703f6) (w 0x1543be82350436 0x281c14080290636 0xc6c11a85df042e 0xa402b830b0142))) (q (q (w 0x5fc1ac805a80bf 0x22fc18a8833140e 0xc2c050805f11ae 0x85c19481fb00ae) (w 0x8d401485df0636 0x15c028895e80af 0xa419481fb0be2 0x3842e58d0a80a3)) (q (w 0x85c0e987d10146 0x177c0288a410822 0x12ac014831b046a 0x177c18d82170436) (w 0x237a014c029046a 0xb0a028c8e105ca 0x16dc6a74057831a 0x17e3b7805480b7)))) (q (q (q (w 0x238446f8f87116d 0x238c35188d8813b 0x232c35188c08143 0x2be14e84788147) (w 0x15242a3871b0219 0x7b423d83650b82 0xa0463a8cbc8197 0x230c46480cb1196)) (q (w 0x16d418588b910d6 0x8fc3e987e3023a 0x212c2698dcd1316 0x134c39640cb919e) (w 0x230408dc84b021b 0x32e06584ff024b 0x63c54f844f0465 0x32c425811b1182))) (q (q (w 0x15435d84028197 0x32e06581cb916e 0x212c065810d1181 0x2ee2a280ba8197) (w 0x22da086c50f1c75 0x1aec425867f15ae 0x1543b78c37117e 0x73e06580bd09a6)) (q (w 0x32c0e7810d0249 0x23241b288ca821b 0x73e0658ea2824b 0x20a44df80e3116d) (w 0x233c6e686bb1096 0x23040e78c37021a 0x134c02a876f0236 0x23040c680cb017a))))))) (q (q (q (q (q (q (w 0x38e0c380cb8236 0x3a42086c6e504ad 0x1ea413d411b9c52 0x4360868176839f) (w 0x74e36d87550565 0x10ca0ebc995050d 0x10b408441ed855a 0x85e03e83ca83e3)) (q (w 0x157a10cc0fb054d 0xbc2119c1a90422 0x22fa00fc2f3003e 0x95211ac8b7090a) (w 0x230c7348dcd0f4a 0x2df212ac8cf1172 0x230415e80cb0306 0x357a065c4d301c6))) (q (q (w 0x21b2071c5b50fbe 0x47a0a7c14b029e 0xb540da411f893a 0xb5620b88c084e7) (w 0x24f216dc43b05fd 0xa041ea42e19df6 0xc0624d8a6a85e7 0xc0e19484171249)) (q (w 0x2544278817f1071 0x216c18184d307b6 0x283411f87e30276 0x95c35e88dd04f6) (w 0xc0e4a28329124a 0x2ec41c817f10b5 0x23141858c6b062a 0xc5600a830311ba)))) (q (q (q (w 0x8043168e690ca5 0x17cc76c857b0222 0x23d44418587128a 0x237411f87b7053a) (w 0x6f413087c90606 0x164c0db85af1c86 0x6cc0d681b10b22 0xf6a0dec015118a)) (q (w 0x31c40de83278952 0x95c39388c5062a 0x6f646e80150606 0x6f44a883211d6d) (w 0x31c40db85af1c86 0x23142c98591062a 0xc0c46e823f0fa6 0x540d882570e4e))) (q (q (w 0x390a0dec1ad0366 0x71c6068815042e 0x35bc15a8263051e 0x164c2c881bd1292) (w 0x6c40d68015118a 0x10b43c841bd8366 0x24942ca85930c32 0xcba147c1bd0cfe)) (q (w 0xa3c4a4863f064e 0xc6c49289450a62 0x6c40d681bd0cfe 0x98c1e541bd8366) (w 0x85e1368216851f 0x23140c682c3037d 0xad60de8933002a 0x6cc15a818f0485))))) (q (q (q (q (w 0x6f449981b1035a 0x17e02f84ba835b 0x20620d8c89900a9 0xc2440741b39fae) (w 0x1e2c74041bd900e 0x42a121c44914de 0xad600a800302fe 0x2622181c1ad0749)) (q (w 0x6b45484309835a 0xc860d68b16862b 0x32008c1ad0021 0x6b45b1400d835a) (w 0xcb60d68550864f 0x369a087c1ad021d 0x6b4798432f835a 0xde60d68e16868f))) (q (q (w 0x5aa0e8c1ad03a1 0x6b426c416b835a 0x1b60d6806c8737 0xd821a6c1ad0699) (w 0x4ec49041ad835a 0x34a41de81e08277 0xbc17a4361802a 0xe9624b8920805f)) (q (w 0x98c13f82fb0ff5 0xf6e11f87b687ab 0xa9c3908141005d 0x8cc46c826103c6) (w 0x230449888f1126a 0x6dc71b402f843e 0xef45c1825900ee 0xcd441a80ed005e)))) (q (q (q (w 0x54460830b03a2 0x6b41b4402f8502 0x34a40178a071eea 0x2092017c281002a) (w 0xca4323802705da 0x1dc01b81791242 0x352c1c986bb12f6 0x25f402a82610b6a)) (q (w 0x5414088c11eea 0x892013c02f127a 0xa047ba80270462 0x4ea013ca07002a) (w 0x276450689f90652 0xb447c4829d0dba 0x236442b813b80ee 0x24dc6e0811714be))) (q (q (w 0x45e50380151182 0xf6209dc13b04b9 0x215c099813b03f6 0x6b471788d906ea) (w 0xa0446089370a4e 0x9c5038359002a 0xdc0494027822e 0x191c19489208127)) (q (w 0x3b42ee815d028a 0x16d40b881b7106a 0x230465e8e2f1dbe 0xc2c017893d002a) (w 0x9c140849906f6 0xca208bc09311b2 0xe9409988c107be 0x5fc42b83630266)))))) (q (q (q (q (q (w 0x24c46c81171476 0x9e0138015005e 0x3ada017c49912f9 0x24f4130897b0646) (w 0x24d4013893903a2 0xdfc119837f0616 0x35a41804093802a 0x24e41c0835906de)) (q (w 0x24e0498937004e 0x24c131827f06ed 0x60c17d4093804e 0xd9c11488570ff6) (w 0x1bd400f8297034a 0x23c443f83fb0e36 0x1c842cc82451262 0x24e400a88c104c2))) (q (q (w 0xa5c0a18c72822f 0x5dc49080f701e6 0x1dc33f82f505e2 0x88c12c825d036e) (w 0x45c56385ed03f6 0x20941e684930b86 0x191c3e383651316 0x1c844bd80550d76)) (q (w 0x230413d87a904c2 0xe041858939002a 0x1dc07681be822f 0xcd4199839b106a) (w 0x23041c08117127a 0x344c49e4117802a 0x45c1ac81ad06ca 0x24c49c89370182)))) (q (q (q (w 0xf5418d802708fe 0x24e01389371272 0x724356857b0781 0x383417b8311061a) (w 0x1aa43798329053a 0x20d4408805900f2 0x248442b817f0306 0x6fc56b8141027a)) (q (w 0x23c443f82a707da 0x236400a88c11262 0x98439080550d76 0x24dc49c827b0f52) (w 0x20d40c48fae80b3 0x15402c86bb01da 0x24c46c80151182 0x2b1a013c027048a))) (q (q (w 0xe245b84059839e 0x1d7406c4093870e 0x28dc09c40d980aa 0x5fc33f85f1031a) (w 0x20942da861b04ca 0x281c3e987e30616 0x227c3e28281065e 0x149c06c86470126)) (q (w 0xbca049c65f0636 0x19fc70f88ed03e2 0xb9c1c1831b0182 0x24e049890b0a4e) (w 0xe140e3820508a1 0x97206cc8d10712 0x11443ae81fb0256 0x24c06c828100aa))))) (q (q (q (q (w 0x23fc1c483850706 0x109402e85e88127 0x1e644e787ad0b3a 0xe141c18261050e) (w 0x23fc04988fb0712 0xe1402c88fe80bb 0x16602e89030712 0x16602c80151171)) (q (w 0x5da02ec6b10481 0x3752049c0850286 0x80a06cc05901d2 0x22ea074c07718b2) (w 0x12c75041179806 0x5d2095c0590076 0x4ee02c81791e42 0x57607b81c5152d))) (q (q (w 0x16f42ce83c50239 0x5d62f9833c823b 0x148c0228be50e7d 0x135c55a835d0a3a) (w 0x73e02c846709c2 0x7c62a283631145 0x10d40498ea105f9 0x15415e81df0d76)) (q (w 0xf14084420380b2 0x8c602c856305fa 0x1d74244851b1a29 0x10d45d7424180aa) (w 0x3dc213842b0d52 0x16402a81bf0eba 0xb460fd829a84cb 0x2182179c05916e9)))) (q (q (q (w 0x26a0fac8e303ea 0x24e439986bb0316 0x251c44780430522 0x20fc471829d10c2) (w 0x4b40a9814b03ea 0x5404dc8cb00b2 0x14e064805283eb 0x3f14042808900b9)) (q (w 0x3ec59186df0ed6 0x223c05880531236 0x54465812d0a2e 0x4b4086805903ea) (w 0x3244fa809a80a7 0x71a029c053019e 0xca4029805d8076 0x327c1534053825a))) (q (q (w 0x117c21082bc8137 0x238c1638860819f 0x2182086c17f1036 0x3ec149817d02e6) (w 0x232c4718293021a 0xa52086c91b002a 0xbdc4008677149e 0x9840f4872112c6)) (q (w 0xa4c00281c703ba 0x43407888cb107e 0x6d416981ab1236 0x125440d40f18652) (w 0x2b413f893906a2 0x3c402a86bb0702 0xca413981b505a6 0x452078c015021a)))))))) (q (q (q (q (q (q (w 0x9fc269893905f6 0x1aec1c084cd015a 0x2b611f80550f06 0xe047d2808b0e61) (w 0xa1c05689e1038e 0x5413981b505a6 0x2c0098c4f01e2 0x2b619480d3000a)) (q (w 0xbdc05381c50d5d 0x34e02c80fb16b2 0xca405682d90369 0x256a056c67f002a) (w 0x61c04d40f18af6 0x19fc00a88cb01f6 0x2f9417f409b9236 0x199c0e4842f075e))) (q (q (w 0x33c35786b10dea 0xa9c0df81410112 0x16402a875d079e 0x78c39082f703ca) (w 0x251c44780b104c2 0x238c14e809b1272 0x246c07d83290cfe 0x2c600a88ca8137)) (q (w 0x60c40d409b8136 0x3b472b82a110c2 0x232c02a86bb107e 0x2db40c4881a821b) (w 0x43406a80df193e 0x14c02a86bb002a 0x11f4056867f11c6 0xb0c03140538136)))) (q (q (q (w 0x60440d80151196 0x3cf4153409b830a 0xb0a056c0530136 0x113a056c0ad0316) (w 0x24ac056881b00fe 0x2c4029809b10c2 0x26e02c8a4680a7 0x2056c0590d55)) (q (w 0x164357400180b2 0x35602c86b08163 0x1d2206fc0591401 0x164373410d80b2) (w 0x5f602c86a482e7 0x2f9a0c0c0590d51 0x164597418580b2 0x6ae02c8b108317))) (q (q (w 0x6ea0dac0591951 0x1643d941bb80b2 0x77602c8e6e838b 0x3b12021c0590085) (w 0x16475041e980b2 0x9ce02c8a8c83eb 0x14fa148c0591d09 0x1640a3429580b2)) (q (w 0xb1e02c8f0e828f 0xa8a186c0590815 0x16427b42a380b2 0xc8e02c86668623) (w 0x37219ec0590cdd 0x1640ea40dd80b2 0xafe02c82be83ab 0x30aa0edc05903b5))))) (q (q (q (q (w 0x164003435180b2 0xbf602c82fc800f 0xc921b1c0590771 0x545fb405980b2) (w 0xad600582b4864b 0x103a1b3c0151d45 0x1ec0b54369802a 0x5ae7198ede80f7)) (q (w 0x7821bac08701a9 0xb8c22341a98352 0x17a411381b485c7 0x353a0dac3e91782) (w 0x4b401d41d783ae 0x33e06781be844f 0x1ab21bbc1f50d59 0x17cc126437b82fa))) (q (q (w 0xae4052865d0986 0x86c3a7887d035e 0xe3c0d181fb0652 0x4a2052c19f0732) (w 0xbdc07380fb140a 0x21c414e82610e42 0x67c1c585b3036e 0x5445d424d8346)) (q (w 0x9360cf824d0573 0x934052876d0439 0x2960cf838b0346 0x22c0ad81b7066d) (w 0x68c1c5876d038e 0x2920adc19f03f6 0x39c17b424d8cfe 0x272c3908629140a)))) (q (q (q (w 0x1134144826108a2 0x1d3c0db83e90636 0xe2c0d181fb0b66 0x56c43680a5033e) (w 0x93443e88810a62 0x16e4280810a8347 0xe0e4e58a05066f 0x93443e874f089a)) (q (w 0x67c052815b0636 0x13ac43e40a58346 0x1eb410e867f0e9e 0x29439e81fb050e) (w 0x56c18d821c82b7 0x272c15d811682b7 0x6fc0738a050cfe 0x240208bc0550d76))) (q (q (w 0x7ec14387ad09d6 0x21f4052873d033e 0xb9c07d83828347 0x51418d88d2843b) (w 0x87415c424d833e 0x21f40cf824d054e 0x134c265424d8346 0xa9461382031396)) (q (w 0x2dc16280010e2a 0xfb414d83d901ce 0x1aec18d8871028a 0x1cec0c981fb00aa) (w 0x934440819f10fa 0x64e04480850346 0x68e10d81a9170d 0x68a0c9c67f0325)))))) (q (q (w 0x2940ad8077002a 0x6dc08b415b8326 0x241430d85b503ae 0xa43a78a271db2) (w 0x1cf40cf81fb0652 0x45e33f815b014a 0xc6a0c9c3af06b9 0xfa40fd84510af6)) (w 0x21f43a780a50e7a 0x14c45e440a5822e 0x21c402a877d0e9e 0x68e08b887d014a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,34156102457737450050936866),(6,98967590600843),(8,98967590600851),(10,183),(15,767611684168065468537604784168),(17,56630755123222),(18,1116990026111975440),(19,15033819232),(20,1941675),(21,75264524651116064421568603),(22,1116995523670302840),(23,9150670554526387667116),(25,9187460449436949430387),(27,1085490668049391707),(28,1117019163975868536),(29,385050),(30,534850550051423518200377278598),(31,981884784526180375),(32,1080966171660337200),(33,3689785696344714002461),(40,8486340006663701348390),(41,131956496031856),(42,428),(43,15099944983),(44,32342455289248690274164770),(45,108203325485551235583762470),(46,1425434),(47,48384350765078),(48,1080983765054783575),(49,180241),(50,1040455770481967273),(51,9150566894760553275417),(52,1040455772025577518),(53,213009),(54,98967590600871),(57,9866182799),(58,1035947775424593934),(61,9187514500331140153544),(64,1117024659453141020),(70,12766687287315840819219),(71,6774572423133787505701353259548690),(73,19193880587),(74,117659959230615),(75,1080987070501748778),(77,264949393471234821048244518918),(78,886434588225968631786351575087),(79,53332488142865),(80,1080987068354199610),(81,1080987068085764150),(82,842267148361482374),(83,1819518574713471015),(84,134704402956403),(86,1787947744971800582),(87,4243233054552609906714),(88,1823976541990764550),(89,123160135155913),(90,119856431587350),(93,544998783340470301),(94,14362787926),(96,1859699),(101,119309226369078),(102,990912328236195987),(103,53332220239894),(105,51509958133631061579194132508990128138),(106,1841990940500246534),(107,193520556802136),(108,1841990940970115082),(109,819754100241612915),(110,3689785713937504026653),(111,1747451636638908488),(112,9187564043226314039467),(113,911199133143313345303431356470),(114,199018853261347),(116,873778601320824847),(117,1859771),(119,72543851193611646823170163),(120,1080927140004552803),(126,118477903405421912725274630),(127,1121530462063730841),(129,12618090917005437362198),(130,1116978477213294620),(131,508965588274995229),(132,58829979648070),(134,1837523629186318408),(135,98968060395688),(136,13577312604388663763017),(138,193520556769360),(139,986382336437338246),(140,463901001343385614),(141,56221765735888675242688559),(142,113652235457531251960594505),(143,981904030141407347),(144,1080983769819512859),(145,96768433111086),(146,8855256877040937697334),(147,123709487775768),(148,1753174),(149,14351814613166945746967),(152,13355960685452451438683),(155,9187559539076595622088),(156,208914994790492),(157,14943150779229098229782),(163,222846737750257574251306500102),(167,8080493645739030790198),(168,707150362641645626),(171,1657386792527921200),(172,208914994790460),(173,770195809891303439),(174,886458769066929894236673728519),(175,58829979705429),(176,193520556802128),(177,19193315335),(178,208914994659388),(179,517946396431958042),(180,14631256179),(181,837766299459616903),(184,1085470876437438617),(185,1769969634775760968),(186,75263601773416096927023184),(190,1751918947952836614),(192,1769933346462318598),(194,123624987840963526472687634),(197,1824007879146037254),(201,56630687907854),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,770195809891303521),(210,14905419600110310195234),(211,873797843311214726),(213,1842004685469474822),(214,103916399616168),(216,47834259308566),(217,1288108665379086358),(218,7342497225312351914061631659786246),(221,255045873156951779398740230154),(222,104580127014830262679388176),(223,180238),(226,33853944816845430664527916),(227,1425454),(228,10847144907794660253702),(229,123707541864502),(230,1080966171660525626),(231,3858483556694910338239653052797115670122872838),(232,1121498023853416620),(233,1860105407788875793),(234,1837662168725332056),(235,517972787999858726),(237,1837523630058856473),(238,1837523630058872904),(239,6510313560),(240,1035927981128999046),(241,30790016974870),(244,1823983689890152463),(246,69521278381153046150914163),(247,8855256896284337594422),(248,4464630033127079108637),(250,1751930493898776586),(252,48384350666807),(254,1657386792460812368),(257,30226724568591977314271255),(261,10994520702001000833034),(262,10994736874783114616842),(263,14905446625006609326090),(265,8043753311868605218931),(267,508963386433069073),(268,5838921754),(270,68009272241113058693799959),(274,8597218666330316988586),(275,1269807),(277,1585333595798208585),(279,1085494515534741673),(280,117269752556264099083411545),(281,8486344547104082747565),(282,981886985562406926),(284,119859250954267),(285,1121528813870252205),(286,100065222516762),(287,413),(288,436899193446080526),(289,4169446099150908555281),(291,123709488062488),(293,1288149352678916118),(298,511825889608644089368301604118825305440310),(299,432),(301,75263639126312641648279686),(304,420),(306,2069045965934727234570058742218762),(308,981886985562406939),(311,6107512851),(312,837765747488931879),(313,247605841542286926641138581510),(317,416),(318,128104447197230),(323,424),(324,58830046847058),(326,1666447868724928562),(327,797193762584780814),(328,1751932692922064902),(330,15052993577442286829597),(332,11585073224685896048666),(336,19193315345),(337,15090724712026692886542),(338,11289920813158069854226),(339,213014),(340,136903225057395),(341,846825948315481241548315213846),(342,981902930294153331),(344,702645112874147868),(345,12323713189493093302289),(346,10537328779),(347,517970588104065111),(348,1597494),(350,6510280784),(351,284758551601791844287768707086),(353,123705259122711),(355,27202970916779489044348943),(356,103366241181872),(357,1121523865396904051),(358,132503769120814),(359,1121528813870227632),(360,94012204007450),(362,1008906378196746294),(365,7584096348),(368,1117015867520909405),(369,134704335593587),(370,517972787932479526),(372,63779392733266),(377,247614305093047990154204168202),(380,1657386792259026961),(381,131956428898385),(382,14315123814493904920648),(383,6510313552),(384,62129588371516),(385,116561924391106),(386,1035930176594927674),(387,1035927977571672118),(388,9150666051479267770566),(390,15052993577442018426905),(392,297135835857889432578000748568),(394,1085491219483205826),(395,15053083657681976754216),(396,1666451723256750181),(397,1532018),(398,916150590515426508145647042576),(399,436899746758737942),(400,75264635363109005894017224),(401,15052993577442018517068),(402,103915124400182),(403,1121515618656944322),(404,1794162),(405,1080930438875078768),(406,995415927595483293),(407,851283145722814632),(408,9187564043225575850098),(411,68010010331576579214426246),(414,1837530777085706321),(417,1396163716932059174),(418,136904701190259),(419,8043591158639566749851),(421,7584096285),(422,9187564043223227007144),(424,143617366974359995321851920390),(425,1035946675981140177),(429,7785513052),(432,9187564012986053222534),(433,2028481147634191950828891317288966),(434,544998784414605372),(435,15101247511),(436,10536534032),(442,15089648340169805389834),(443,247604632505755320172889169930),(444,98967590625448),(445,247603725516224686323537100806),(454,24294154275),(459,1008859099263885338),(463,481918149437308975),(465,75264487744095128089059443),(469,26391433527334),(470,206716307021912),(474,12027736550504451858438),(477,1040455773166362759),(479,1103501769634365555),(481,436899197539819542),(485,463901001410535438),(487,385046),(488,981902925864427635),(491,53332421484570),(492,32989308600346),(493,369),(494,12987624852550708895836),(495,517946946456313882),(497,12987624840456081375329),(498,111834788980404120722473010),(502,6107389974),(504,12175328519691929477130),(505,12323397936960361390094),(506,1080992019110232232),(511,851280397144834163),(515,58829979230234),(516,50583642456090),(522,8855473083357954695210),(523,6510305368),(525,136905372278899),(526,9187564043223495450739),(529,193520556793933),(540,136903694655602),(544,1855545175393804336),(545,203417369329699),(546,968382784086392978),(547,134704335847539),(550,63229099991127),(551,6107144206),(552,58830449360938),(553,111230362982076266950041708),(555,1585333595798208599),(557,1745010702),(560,53332421566523),(561,1121523862913581171),(562,981904029939548275),(564,63779392602162),(565,2332724718724998253256490438705158),(567,12470404365078758055954),(568,12470512453119216607250),(569,1711431637256331309),(571,58830382391313),(572,481917599077490714),(573,1711431637659377756),(579,481918149437284378),(580,6510313489),(582,2028471242300489109506482273075206),(584,950359589014364275),(586,6510280721),(593,517973337956999210),(594,8486484121854327742506),(600,100065222246415),(601,1121528813870080169),(611,118761685377159),(629,13355960682153648021546),(659,16175128745),(673,1080983763846643793),(677,1080943082922696719),(683,819754099772031030),(687,8486322025807343861928),(695,10552546536331604877359),(703,194621209362531),(705,114856217986605281734123580),(717,102816686669997),(721,96768768434215),(732,14497276099),(735,13208413748962376736809),(738,13282160193960348811304),(745,136904701575337),(749,9150666051479267508390),(752,86446092011554648097153052),(759,1288115264998834198),(784,183623811121199),(848,193522167455817),(849,7584096344),(854,14315123789751604543522),(858,1288079524898250777),(861,3514655),(862,3547451),(869,86447346507247450219020379),(871,166029410197518),(875,132503299317935),(882,3547423),(885,3186987),(886,3219787),(891,3350823),(895,6510215197),(903,14462468055461750177808),(908,810742502202245148),(912,3449143),(915,3547447),(916,9187564043226314096814),(918,6510280733),(919,1035930179346415677),(929,1080944184179867760),(935,80273610948714),(938,3383631),(942,3514703),(944,3187027),(949,3449175),(951,3514711),(956,1116958686003912803),(958,3514715),(968,6510305360),(972,3449191),(973,11585073225236054728730),(980,3416427),(982,3481963),(986,8855274888140710928435),(989,8892267494516890919078),(992,193521630584924),(996,3449203),(998,96768432914478),(999,93469629595694),(1000,130304208887976),(1002,14020606479782770327612),(1005,20106885878558996460207921833785753618),(1006,136349106503695),(1007,1657386792460812385),(1008,14020070494803673833564),(1011,65289927034732198289293326),(1013,7158178969948368552070),(1014,63778184716348),(1029,9187564043226314358984),(1042,1693419988130267192),(1059,1558304301049856059),(1060,107212048482320),(1078,819735405792378934),(1080,837749804301860922),(1082,193520556793944),(1084,972895730300936330),(1086,981864992377716826),(1104,1657386792259428400),(1208,16174686254),(1211,157236270161942),(1212,136901815607472),(1214,9150670554525783654568),(1215,1008908577555570715),(1217,1035947773545725979),(1221,66528171720760),(1222,62129588412464),(1226,3481959),(1238,11142315338119512449038),(1243,13577348635934796931113),(1248,157233853964302),(1254,3514721),(1255,3481935),(1264,3481903),(1272,3547439),(1275,9150593984536427307062),(1277,1121530462063755417),(1282,14430003350),(1283,132503769120943),(1296,1008926173768187931),(1298,9150670557827942449320),(1301,1035930179346415643),(1306,1630361895557636173),(1307,123159933321309),(1309,1116994424628682904),(1310,132502963200105),(1316,3416435),(1317,11142315338119445266446),(1324,1121523865262686420),(1327,103915594293390),(1333,1711429987989159996),(1337,118211594215559),(1347,1914056233065988110),(1351,40686628061198),(1358,136905573990569),(1369,53332421525578),(1374,1121520016703504534),(1378,2028466291749516060052333485178886),(1379,1630365194696540234),(1387,157234122432534),(1396,1657386792527921249),(1410,1711434386572542012),(1415,118761685926023),(1420,1121520017039089872),(1424,1540287703315832914),(1425,157236001693722),(1435,1121530463808970968),(1437,62128917282904),(1443,1008923974476578905),(1444,190221619183645),(1454,190222692999197),(1462,19193348113),(1472,1085463728873414798),(1475,837765749099577482),(1479,12617908281),(1482,1040450275608019079),(1483,7158129430352400441490),(1484,157233853972505),(1490,1085463728604979342),(1514,1121523315976626377),(1520,132506722107537),(1522,183624683593798),(1530,118761684885527),(1533,100957481266341228285886534),(1534,1666466566462398514),(1537,157236001693710),(1539,118211594469399),(1540,1049465169229701254),(1542,8560329705972183711912),(1545,1121523315238314134),(1569,157236269916174),(1577,1035946125889290374),(1580,7158124910807975280774),(1586,837768498281513018),(1592,11437499272096421175334),(1595,128107534688406),(1598,127008760782983),(1604,1117012566838542363),(1614,1540279456911474743),(1618,1504264404458881038),(1629,56826413423925238221193362),(1630,132506721845420),(1632,1040455773099180166),(1634,127008760971335),(1645,1504261105521393734),(1646,1504261105521393678),(1650,119857237205085),(1654,56826413423925238221193367),(1657,7969961829223346929810),(1658,1040455770549117063),(1673,1121523315976298665),(1679,9150548930945954291766),(1680,118761685573767),(1684,136905372336297),(1697,96768768655499),(1701,128104850071694),(1703,13208386729564038815782),(1705,1080963972637270070),(1706,19193520150),(1711,9187527987483609186358),(1715,96768767614991),(1731,14020034461607131578397),(1741,544998782937825309),(1760,102816686661805),(1766,1116992770998689846),(1786,66528171753532),(1791,127005338452137),(1792,66195846802871445708161179),(1798,11437499272096421175318),(1800,98967590600810),(1809,1008926170479853643),(1813,1008927826593251472),(1816,66526963761232),(1821,117659959230487),(1822,8486186851289478258711),(1833,183623408468015),(1841,62129588011025),(1850,74962256293718159898493070),(1851,123617129618052973334986786),(1859,1121530462734844057),(1864,62129588420650),(1869,1396207697397170198),(1875,103371644061172647422779414),(1887,157233853874183),(1888,11879653422),(1892,11437526291494759424041),(1893,767614100285683728870908674075),(1900,517976086736068650),(1901,8486466127797655748697),(1907,1010267275345448851108805279782),(1925,96768164479022),(1928,1121528813870096557),(1934,1558308699096408093),(1949,981863890114289680),(1950,1080983767806246939),(1960,981902378725490711),(1979,119853881761885),(1987,108203104088588605979025455),(1988,157234122432526),(1989,136904768675993),(2006,1080963428250927248),(2015,981883686357368922),(2052,8117396149881932038292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b40a2821d02f5 0x1aec0528871002a 0x21f40d188f300aa 0x2960cf815b022e) (w 0x2cda08bc7b51195 0x32f20adc2cf064e 0xbc20bdc5cb083a 0xe0412c830b036e)) (q (w 0x1e6c1a4835903f6 0x67e14e87250e66 0x11b408683ef01a9 0x10241eb85210032) (w 0x1df409a844f054e 0xfec17f401980aa 0x1543ae842f084e 0x22409f817c8347))) (q (q (w 0x24c06c81bf054e 0xbf20d4c0550d76 0x109c00e83c502fa 0x24c09f851b084a) (w 0x3f60c080fc8437 0x87606f84e703bd 0x7d410184e701bd 0x93602a86bb0126)) (q (w 0x20d212cc0ed079d 0x14ec082429b824e 0xc0a082c65f1bea 0x3cec0de42bb876e) (w 0xd2604583ca837b 0x52e23e814b0a51 0x217a141c283038d 0x122c5a4835d82fe)))) (q (q (q (w 0xf24200877d0622 0x105c3c8805506b6 0x24a47bb81131286 0x191432f84af0652) (w 0x10221adc33513f6 0x14cc1c1c2a717ea 0x24a40bf885f026a 0x217a1c2c67f0a0a)) (q (w 0x40456b874f056a 0x11742668b0f01ce 0xe14470829d08d2 0x19141ad80550d76) (w 0x2324282833513f6 0xad43a7435b802a 0xa342668b0f0202 0x238414e827b1492))) (q (q (w 0x832080c0151192 0x2c435686fd1d92 0xa64023835f03ea 0x3dc079816707be) (w 0xa7456b8f890266 0xa34080885e851b 0x23244a1888b11c2 0x1af439386e5002a)) (q (w 0x4061ad895f04ae 0x100411687c10389 0x1fb409c84ed09ce 0x3ddc32384170f22) (w 0xd6c4af867f1252 0x40411f87e30f06 0x19fc01b89288203 0x5fc0f8885e8273))))) (q (q (q (q (w 0x404269835b12be 0x7c67bb81de838b 0x134c0e288e10cfe 0xca47bb41018202) (w 0xc6a0e2c10103be 0x5141c1422d8202 0x238419489291eee 0x4040e284d3045a)) (q (w 0x3ec1f689288203 0x5446481011232 0xdc16d895a838b 0x71c0e288e11eee) (w 0x246407d8561079e 0x24a400a88c90202 0xa74021835c806f 0x23244a1888b11c2))) (q (q (w 0x40601b867f002a 0xca20e2c0d50645 0x2e1a01bc0370202 0xe0018d21098e) (w 0x434080c0890355 0xc0c1fb81bf054e 0x11d452c810b18ee 0x24044a1888b19e6)) (q (w 0x2324076867f11c2 0x9c417b422d907a 0x95c0df872700ee 0x3b4116800b04e3) (w 0x238414e84ef09d2 0xc00a88c90652 0x20f4278895f0cfe 0x134c2b08037168e)))) (q (q (q (w 0x20640c1885e8017 0x2e00584950e5a 0x1f442af41f183e2 0xac19884390c36) (w 0xa04694813902d2 0xae4af8929002a 0x76c17f81a905f9 0x24a44a1888b0876)) (q (w 0x13c4015895b09de 0x134c01b8b47107a 0x2e2b0800b03e2 0x20f400a82591191) (w 0x2e00581c7006e 0xb92015c13f054d 0x114200ec01b003a 0x61201bc04b009a))) (q (q (w 0x71a07ac0f5096a 0x8440e3413984f2 0x2e005893682d3 0x2140bb804d0325) (w 0x2f9421a8b2108d6 0x3e4372876b139e 0x98414381df057a 0x8e1d7802304ae)) (q (w 0x6160e480b10de9 0x116a0c9c97f1241 0x1bcc0c080850282 0x383417b83130392) (w 0x60612b8727053a 0x75a0d4c2790465 0x7ec0db84a3147a 0x232422688be8393)))))) (q (q (q (q (q (w 0x22fc78e884a83e3 0x61c4254211830e 0x28e4fb80a2845b 0x232a119ca3705fd) (w 0x22dc42588c9020e 0x96606a833c820f 0x2b1213cc3ad129d 0x37445f428d8286)) (q (w 0x230c43588b71096 0xbfc20f852081bb 0x37606e88c08533 0x239c45b86a10499) (w 0x1544e6842311b6 0x5dc2988298849b 0xaca14cc0550d76 0x93446c42b389a6))) (q (q (w 0x8ac3ed8288849b 0x236c47388e108ae 0x4fc211853110ea 0x1c5a115c193028a) (w 0x2dc0f4c2a503d2 0x1df414c42a5858a 0x58214cc14500aa 0xaca16dc42f0a82)) (q (w 0x15415e86e50eba 0x22c52542b384ae 0xace21e82b28607 0xcf62c5858d15d1) (w 0x1a8408684e703a9 0x79c00f435b85b6 0x1bdc73b882518e2 0x191c239805906b6)))) (q (q (q (w 0x1640e3401f853a 0x6fc08082a683cf 0x3dc07980d48203 0xe5c490435d8202) (w 0xe16042817686bf 0xe1e10085f90bd5 0xe2621d821b0f81 0x14c420b84d30705)) (q (w 0x163c2c681588727 0x40c07c81ce872f 0x1aec15b83af011a 0x1543be876f0eba) (w 0x40e1ed833c81f3 0x5040d580d902c5 0x58e3c888d681b3 0xf141e681fd17f5))) (q (q (w 0x3afa0e7c6ed02e6 0x24c0be41fd8112 0x1aec11883b304de 0xaf408482ff07d2) (w 0x237c0e688e100aa 0x5e2084c8db10de 0x1d543c786e507e6 0x5141c942318f06)) (q (w 0x58e0e68162856f 0x12bc20b84711565 0x3ec19184bc8733 0x1d8c1cc8129075e) (w 0x24c0fe800101aa 0x1aec3b7826f0846 0x8fc02a83e90f06 0x21bc46f88b711c2))))) (q (q (q (q (w 0x111c266426f91b6 0x56e167815b064e 0x8a167c52b0a51 0x96c2dc40238646) (w 0x96e0048013140a 0x65c0cd8e911115 0x61c02b824a8337 0x212a191c0550d76)) (q (w 0x9a40c388c9080e 0x612191c323117e 0x4f40c2c1e5032a 0xa9c70682f7010a) (w 0x166402b83cf037e 0x7f41308721053a 0x201a0f2c0550d76 0x6fc03f8399831e))) (q (q (w 0xea0f2c1e500ae 0x22dc0c3884b0266 0xca400a83228737 0xa841cc41e583ca) (w 0x540f281ca8733 0x92c0c1880e8397 0x5d447141e592ee 0x31941428331039a)) (q (w 0x21320bac4390ba6 0x5d426983c30306 0x14c404f88070016 0x27e0e588d911ae) (w 0x11dc2828175100d 0x27c076800b1056 0x72c46c88d70a62 0x2d404c81e4813f)))) (q (q (q (w 0x6f204cc0550d76 0x248401f82b30312 0x54266845d108e 0x5d607380550efa) (w 0x141401f84171069 0x2c0ba81bd89a6 0x5404f809901da 0x108c0e2409f8396)) (q (w 0x235c06781fd0056 0x1e0c35d88db10de 0x15404c8193008a 0x3ec0df82a7047e) (w 0x27e0e5809f0252 0x8fc080878306b5 0x24841f6892310f6 0x27c0e583ed125e))) (q (q (w 0xa9c3c1822a8203 0x72c08088d7047e 0x9c0e34101813e 0xe120e2c56f02eb) (w 0x248c1ad835d0356 0x1e0c14c892f10f6 0x71402a86bb047e 0x71602a86bb01ee)) (q (w 0x8ae080809f0396 0x8ac437824d11ad 0x27c0e580150202 0x4060c48828813f) (w 0x230445f8299116d 0x72c00a809f0457 0xfc15b8834813f 0x18bc3228677066a))))))) (q (q (q (q (q (q (w 0x540de84cd08ba 0x3b407382610f92 0x26407d8129053a 0x20aa04cc09f0396) (w 0x35440381db0312 0x21bc46d802b0542 0x6f602a86bb0126 0x2e5401e80c70065)) (q (w 0x304c19a85d3099a 0x80c094882b09a6 0x6f407380fb01da 0x21bc46c88d703fa) (w 0x1aec0e5809911b6 0x602019c09f00aa 0x322409e887b0036 0xa9c1f68d5505ee))) (q (q (w 0x1c8402a86bb037e 0x16640e2829d04c2 0x266019809f0396 0xac0be82fd0439) (w 0x108c0fe8093049a 0x239c46c88d70d42 0xcc04c88db10de 0x8fc02a87830d76)) (q (w 0x8aa015c1cb002a 0x2f844024033802a 0x10b46a9843d0b96 0xac0194093802a) (w 0x79c49b402b8396 0xa74498887f004e 0x7a019c1cb11b2 0x9fc10687dd1026)))) (q (q (q (w 0x1dc056825d0df6 0x65c0fd8223008e 0x3cc0b383df02ee 0x1f8c3e9878301ee) (w 0x1c8402a86bb047e 0x37a00fc1c704c2 0xa442c784350c96 0xe9c221862f0852)) (q (w 0x1d7426684cf08ba 0x26613087c900aa 0x27e422817f1045 0x10d404f81ab03b9) (w 0x134c15e81df04f2 0x5bc09981a30132 0x3dc0738599003e 0x1f4c159829d01da))) (q (q (w 0x40c003401f847e 0x26b40dc822904ea 0x9941f8839f1496 0xa440a087530e1a) (w 0x1b3c01d81a30356 0x27c400f80998116 0x166414e82570566 0x3dc07980fb0a2e)) (q (w 0xa8c0bf884c803f 0x236c1ad80d5010a 0x1543c186bb10de 0x239c07b80f3047e) (w 0x3ec094801f1056 0x7e076802b0066 0x133426784750575 0x97c0c08024815b))))) (q (q (q (q (w 0x71c17b81b7032a 0x1dc03f8089027a 0x6fc15383cf0e42 0x962cc829d04c2) (w 0xbdc14f80d506b5 0x201c13f825f036e 0x21403f8089038e 0xf3c3c1872100ee)) (q (w 0x236c11f8261037e 0x7c01288e710de 0xca4015401f8066 0x133200fc01f004b) (w 0xcd428289fb17fa 0xce46c8835053a 0x31e0c1817f0ff9 0x20dc41180431041))) (q (q (w 0x1334171803c8087 0x10c19a850513f6 0xd1406083bb018e 0x2640e3403d9826) (w 0x145c2cc829d007a 0x1aec0fe825713e2 0xf609482b300aa 0x20ac021c189100d)) (q (w 0x4a401982b3007a 0x39c07d80f301da 0x9843e4802b0396 0x61417b4033803e) (w 0xf614e8e0d027a 0x5ec08b834b058d 0xbd417b830b053e 0x201c13f825f036e)))) (q (q (q (w 0x71c013803d10de 0xf3c1508077010a 0x7f401981bf054e 0x145c0e58599002a) (w 0x1c8402a86bb0056 0x7e012801f04c2 0x5405d81831095 0x5446782b3100a)) (q (w 0x115c3038254804b 0x9409480a313ee 0x1a843e988b70b32 0x72c460823f0f06) (w 0x9600f8015119e 0x1edc13f81d31009 0x357c2d487df1a86 0x544648a590b6a))) (q (q (w 0x38c46440338b32 0x18843aa87b714b2 0x11f44368033038e 0x133c26683a1074e) (w 0x22ec2cc8b95015a 0x432019c093002a 0x136c25a80f517ca 0xbfc15e875d09aa)) (q (w 0x39c019812900aa 0x32c43588c30056 0x72c46080250126 0xc7a04cc01f002a) (w 0x5b2051c1330a8a 0x30c0a580cd081a 0xc9419682b510da 0x2f54051884b029e)))))) (q (q (q (q (q (w 0x22dc45d80c10006 0x5406585d30126 0xed400b810a8007 0xc4423e874b0226) (w 0xf141fd84c902e6 0x124c3108427074e 0x1b840b08115139e 0x71c0458d550462)) (q (w 0x166425780330006 0x197c06588c30056 0x72c46080250126 0xe04c801f002a) (w 0x18c26f81011009 0x2640018129019e 0x5400f81cb1182 0x8e2001c02b0652))) (q (q (w 0xe2c184401782fe 0x123200fc391072a 0xea41d88c9d07f6 0x1543b781f91676) (w 0x329404784d5009a 0x15422d875d027e 0x46c465402581f6 0x162015c3071192)) (q (w 0x3b2c0ca81c1127e 0xac019c29d015e 0x27c41308721040a 0x2c001801504ae) (w 0x16649f80068057 0x23e135826704e5 0x24e0e3802b0651 0xfb423c82a5090d)))) (q (q (q (w 0x9a445f886b046a 0x71c015800b002a 0x248c003402b8126 0x1e0a2812110f6) (w 0x23c2c585890b3d 0x664130879900b2 0x24aa02cc2050756 0x16449c808f8726)) (q (w 0x4a407b82ef0106 0x2c8c153847902ee 0xac02a86bb000e 0x24c0e3800b0006) (w 0x29ac22e82ce800f 0xd0419f83e10c62 0x231c1838ed9158e 0x232c0058329025a))) (q (q (w 0x9843e4823f0fc6 0x54001827b0f52 0x12c40c181068057 0x5dc00a8007004e) (w 0xae02a86bb0056 0x14c426983830251 0x1c01382d508c2 0x5401588bf04d2)) (q (w 0x1660bf883a8057 0x24e00180839456 0x18c4316848f08dd 0x1d94049857b0133) (w 0x3ec07b80ed0356 0x4f40a282610f92 0x128a049c19b053a 0x18b405385f50402))))) (q (q (q (q (w 0x6c058803d0af6 0x24c0df8e0d05ee 0x1f2439082450336 0xa7409e814104c2) (w 0x1d8c0ae80008037 0x34c322848f08de 0x15ec1c386310c5a 0x6c4aa888f07ca)) (q (w 0x1f243cc8721053a 0xc13d87a904c2 0xca409e8141028a 0x6e01580070016) (w 0x1e0c01ec1dd0f81 0x792049c923047e 0x6ac07b81bf00f2 0x21ec2f981110126))) (q (q (w 0x51400d89830242 0x1edc00380270016 0xac02a86bb047e 0x164397401b8006) (w 0x43b180990af6 0xa740b381970412 0x1f2428b832907be 0xe4c493400184c2)) (q (w 0xf606a803c80b3 0xf402480470bd9 0x17cc1c981111246 0x1ea411f87b70f06) (w 0x15435d817704f6 0x3cc013800b0336 0x16404782a701ee 0x3cc07b80ed0002)))) (q (q (q (w 0x6c59182a70252 0x1aec00380270016 0x6001802b00aa 0x20a003c32904d1) (w 0x6ac3b280990af6 0x3ec07b80ed013e 0x514099829d0006 0x168c17b401b827a)) (q (w 0x1c843e4801b04e2 0x6e14e828104c2 0x972015c0010016 0x1aec0bb807705a2) (w 0xa0414e802b033e 0x364186402b8002 0x230c25881a3092a 0x15435d880510d6))) (q (q (w 0x4cc425817f1052 0x15435d8b6d002a 0xae00a802b100a 0xca409482b3101d) (w 0xca405a403d81f6 0xf60a2802b007a 0x541948017007d 0x34843388a24802f)) (q (w 0xd646048d4b140e 0x7ec01483d90c36 0x4a403b825d04be 0xa9c35d80fb02ee) (w 0xc140801500aa 0xf6000803d008f 0x1ac003c015000d 0x54015803d100a)))))))) (q (q (q (q (q (q (q (w 0x1dc1688b808057 0x6c0cf86bb02ee 0x128a00dc281053a 0x7245c0403d947a) (w 0x212c7c48077174a 0x231c02a86bb0306 0xa0400180150036 0x5ac1b088648037)) (q (w 0x60c0c48a5f0562 0x6dc17a830b140e 0x1c8403b8ba51702 0x5c1408261037e) (w 0x5e0238133028a 0x60c00a832901b9 0x4015801b002e 0x81401940178016))) (q (q (w 0x95c4f882610e42 0x464493401b8006 0x5141e7816f0652 0xec00182050036) (w 0xc0c0e3402b838e 0x8c1b180fc8067 0x4f40d583cf03aa 0x1e0c43588c30282)) (q (w 0x231c25183fd047e 0xec0018015040a 0x11444f880330386 0x71c102830704ae) (w 0x54001802b118e 0x8c01580068047 0xb140f48176800f 0x121c15386bb016e)))) (q (q (q (w 0x8c003805508f2 0x5c0e3802b10d6 0xbda003c0150016 0x98439081bf1ace) (w 0x9c00d81c6802f 0x1c00a88c10016 0x6c19481928037 0x11c460401b800e)) (q (w 0x400d8007002a 0xa52000c01b00ba 0x1f040a38429078a 0x236c08481cd0142) (w 0x1d7411f878311b2 0x3540b788e300aa 0xdc45b80f301ee 0x1e43788e1060a))) (q (q (w 0x73c11085bb0e1d 0x236c0208ed90fbe 0x1d7411f87b711c2 0x28d40e688e300aa) (w 0x2843e080630926 0x8fc3c188d90212 0xc14471827b0f52 0xc00088df11c2)) (q (w 0x40018015000e 0xca446b4007848a 0x21bc46d86a30712 0x1d7435d823f0f06) (w 0x236400388e300aa 0x1ac02140078002 0x1c15380ed1056 0x1e0008015116e))))) (q (q (q (q (w 0x26a00dc32902c5 0xbdc043829f052e 0x8e1308721037e 0x3b40948f8b1055) (w 0x239c76c802301f6 0x27402d85b50b76 0x9843cc88e111b6 0x237c00a88b70382)) (q (w 0x6c46c40238006 0x238c00381c70046 0x9bc46b40078002 0xc00a88d90652) (w 0x158c66e401b8002 0x236c0458203057e 0x1d7447088d910de 0x5446f88b700aa))) (q (q (w 0x8e00080030036 0x1c3413a82950911 0x4ac0f5814701aa 0x4641e5803703fe) (w 0xf1c011808b0076 0x236c0e0809d00a2 0x238446c88df10de 0x1c30382610f32)) (q (w 0x3dc001801b060a 0x5400088b701e6 0x1eec21686fe8047 0xa5402780d4804f) (w 0x17c417f84a30bd2 0x16d430f861b085a 0x6dc0288d4f078e 0xa040bf884d004e)))) (q (q (q (w 0x3cc4158023038e 0x21bc46d80f701da 0x238446c88b711be 0x9ec3d482610f32) (w 0x6c1828007002a 0x353a011c0010006 0x9740db81fb007a 0x22c0e3828104be)) (q (w 0x6c01181bf00ee 0x9843cc88e111be 0x600380030002 0x12c11080b1041d) (w 0x3dc0b781190796 0x134652400381e6 0x22da003c08502ee 0xe64000801500ae))) (q (q (w 0x6e00080550d76 0x17ba011c0570001 0xa7400b827f030e 0xa9c09980550d76) (w 0x200bc0230652 0x5c0004027830e 0x63c25840178036 0x9c00b884b1f12)) (q (w 0x5402a86bb0036 0x8c1e740178002 0x41cd8017038e 0xc8c00b81c7002a) (w 0x90a000c001002a 0x1e4445f401784da 0x8e13f81c68037 0x71a013c1d9038d)))))) (q (q (q (q (q (w 0x94c0e3402b842a 0xf613b81c68067 0x3032020ca5f038d 0x31640e34043848a) (w 0x12e5cb81c6808f 0x71a026cdc1038d 0xcbc0e3404f9702 0x16670081c680a3)) (q (w 0x3eb202ec6d7038d 0x9143944063848a 0x1e668981c680d7 0x71a041c3bb038d) (w 0x7440e3408f844a 0x2660b881c68127 0x71a04ec22f038d 0x6b40e3406580ca))) (q (q (w 0x28667a81c6813f 0x71a01cc039038d 0x1fac0e3402d805a 0x29e73a81c68147) (w 0x71a056c1a9038d 0x37fc0e340af81c2 0x163c2c4862c816b 0x30e07889548177)) (q (w 0x3b6a063c2a11031 0x3361558ea7075e 0x2067c33b0001 0xabc00040d38cfe) (w 0x3761b5800081b3 0x2070c3710001 0x54c00040e382aa 0x3d60a6800081e3)))) (q (q (q (w 0x207ec3550001 0x524000410186de 0x41e1ab80008207 0x2084c0cf0415) (w 0xd3c000410b8636 0x44e0b48000821b 0x2015c02b0001 0xdcc000411586da)) (q (w 0x46e0678150822f 0x2090c59b0001 0x33b40004129888a 0x4ce65d80008257) (w 0x2026c04d0001 0x3ac000405180a2 0x16602c800081d7 0x209ec0cf028d))) (q (q (w 0x27c00041418966 0x5160678350813f 0x20a3c2470001 0xb400040398072) (w 0x28e0518000805b 0x6d2000c0ad0001 0x33c00140ad819e 0x2e418386308007)) (q (w 0x18aa05bc0f3016e 0x25f205cc3071b9a 0x1de44ac40cf92e2 0x21e42328a728293) (w 0x141e88f0b006a 0x5366728b048297 0xf8a0a7ced9118d 0x6a0a8c17f0306))))) (q (q (q (q (w 0x7ec04b401b9aa6 0x2554275892a82a7 0x1f041c6821a82ab 0x95c372843b0d46) (w 0x1543ae823f0f06 0xcf40aec2870f5a 0x4220b1c23f0f6e 0x44411080df0dd6)) (q (w 0x3b642f9898d0a7a 0x24a416d87c1000e 0x1b94491892b124e 0x8fc3db878304ae) (w 0x2b206fc0550eba 0x58c061895b03fa 0x1b941c9813f0286 0x42614387ad04ae))) (q (q (w 0x119c601841f0a39 0x1e442988109017a 0x6c372877d01be 0x34c085825700aa) (w 0x534016401b82ea 0xb3413e83590202 0x25c4067802f197a 0x32f2016c23f0fc6)) (q (w 0xb32017c001011e 0x25c4694809300a2 0x6c000802c811f 0xb60ba810b01a6) (w 0x6c0168001011d 0x3d408181a68003 0x600a80008037 0x15c35a806705e9)))) (q (q (q (w 0x5e4227803e805b 0x24a201fc0550d76 0x205a033c9271db2 0x15c06382a10262) (w 0xa1c3d680550d76 0x37e0c381ee8127 0x14c033818f0126 0x34c00081fb0146)) (q (w 0x536161884a8213 0x63c65e809104f9 0x3c2a067c971019e 0x59e65e897d03e6) (w 0xac08980cf0211 0x19c49540cf8002 0xffc16480da80cf 0x426015814a81b7))) (q (q (w 0xb0c063809302a9 0x424011818d01be 0xa1c3d680550d76 0x254a049c1fb00ce) (w 0xc64226895f01f2 0x9843e48093017a 0x1eb40fd8067071a 0xfc0a64093850e)) (q (w 0xfe02a86bb02f2 0x6340c3816700ee 0x44c067809312e2 0x1f3a049c00101a6) (w 0x33e3e68ec103c2 0x1dc0c68187007d 0x332067c0cf01bf 0x63409480bd1c76))))))) (q (q (q (q (q (q (w 0x143e78031006a 0x24c01c80cf01be 0x34c00080550ede 0xbe4b8802e8063) (w 0x300c7a881350459 0x1aec05e81bf02ee 0x2d74425403580aa 0xe645f81871192)) (q (w 0x232a018c0310215 0x205a049c8c9029e 0xefa066c8191db2 0x49446740cf81a2) (w 0x217476c885e81bf 0x15c1538f3d026a 0x61c04780670126 0xc400081fb0226))) (q (q (w 0xdfc1d1810680cf 0x1dc3e687cf06fa 0xbc0c3818d007e 0x401880d300ce) (w 0xb0c258402f8216 0x15435d82a702ee 0x4b4000818f031a 0x12841904001805e)) (q (w 0x13fc156835303da 0xb2c1e98212805f 0xbc03d8b19073a 0xc74406402f89fe) (w 0x1fc21f80748063 0x600a8000807f 0xf740b0818905f5 0x5d4069815119ca)))) (q (q (q (w 0xbd2033c055139a 0x29c0db8033171e 0x95c39381bf00ee 0x434069803900ae) (w 0x1543be80c100ce 0x1b2033c10b0002 0x1942ed80dd022a 0x4033810701d6)) (q (w 0x5840a88a3680eb 0x32a03dc17505f6 0xb60a38cf3005a 0xd9c0308e63018d) (w 0x20401680bd0062 0x1ec0c6818701de 0xa4c06d82630046 0x1c9c02a89cd0d76))) (q (q (w 0xb613087c904ae 0x28ec0c6818900f5 0xb406c8011009a 0x1d40698055139a) (w 0x2d406085db036e 0xb608580670002 0x11540c1823302e9 0x104c0b6404d885a)) (q (w 0x1860c884591c56 0x1c9c25d82f51a3d 0x2f402a82570ede 0x12b443c845d06ce) (w 0x18418a85730aea 0x1cc78581b70b52 0x187405080a3009a 0xb7c16e80d30052))))) (q (q (q (q (w 0xe0404c85cd0616 0x25c41bc809f197a 0x44c01680010a4e 0x101a014c0c10056) (w 0x232445f884b026a 0x27404f81068057 0x1360148001005a 0xe0419c818900e5)) (q (w 0x36c04f805d0f9a 0x4016809d12e2 0xa6085804d0052 0x8640f8402d81fa) (w 0x32406884d0809b 0x12c402b807a80bb 0x1f3402a89cd0046 0x4b4153817700ee))) (q (q (w 0x1aec069802d0052 0x244023406180aa 0x20c11e80bc808f 0x38c02c8283008e) (w 0x184014812d01e2 0x1660608001005a 0x1742d480ab17c1 0x402587cd0246)) (q (w 0x17402680bc80bb 0x4b43e6804b00e6 0x164030802d0052 0x54085806112e2) (w 0xde408689788053 0x44c00080c100f2 0x8c17d402d8052 0x22844ad892b19b6)))) (q (q (q (w 0x8fc0a9875d0f6e 0x203a026c26300aa 0x8c0a387ff0d6a 0xac35d87b705f2) (w 0x61c1318055047e 0x3304069804d00a6 0x16bc2d985b5074e 0x304051802d0066)) (q (w 0x17cc0ab402d8002 0x6c423389291256 0x8fc3db81f101f6 0x2f413185b5074e) (w 0x2842d785b301a6 0x30400080270106 0x1dc01a402d805a 0x40409940338f9a))) (q (q (w 0x14ac0ef8174809b 0x134c038805382da 0xa4266832709fe 0xd0c0f84059822e) (w 0x6dc12b872700bb 0x31402c80bd1982 0x41c09582930922 0x1940268011022e)) (q (w 0x34c01680010182 0x4540068046809b 0x3cf2006c0510046 0x1f541cb8a2102ba) (w 0x44020807702ee 0x15435d8359001a 0x8e51b823f0fc6 0x35c020ca2106bd)))))) (q (q (q (q (q (w 0x4ac24884cd09a6 0x13451b8023020e 0xb400080c100ca 0x11e0698055139a) (w 0x19400681150021 0x2af2006c0010182 0x34083812b0922 0x360168029008e)) (q (w 0x41c01182370065 0x1340068cc100da 0x4060806501a6 0xa4c02e4011805a) (w 0x2f466081b70022 0x30412b800d0e4e 0x14a006c0d30002 0x68419384ff00de))) (q (q (w 0xa433b84d3020e 0x33040db805c8023 0x95c3938011017a 0x36416b82d905a6) (w 0x407081070526 0xb400680eb01a6 0x28dc0ef80408023 0x330471d8e9a8047)) (q (w 0x134c01184ff1d0e 0xa4c16c82d30cee 0x95c39380dd020e 0x3400880eb0056) (w 0xb4000802901a6 0xfa46628a8e801b 0x46c0ce874f01d2 0x4b4000810301ea)))) (q (q (q (w 0x1dc01e87cc8023 0xd1c02a86bb02ee 0x406080650022 0xb400680d3025a) (w 0xbfc1c985428023 0x3fa011ca3706be 0x8c55e8127019e 0x4b415380e701da)) (q (w 0x15435d8b23017a 0x4400d812d0056 0x36014800d01a6 0x9c3e780eb18f9) (w 0x42c000802d001a 0x4ac064804a801b 0x4e4154880b02b6 0x5041a6823b1e22))) (q (q (w 0x408580c1015e 0x40d7808e8003 0x600a8029001a 0x1292006c6cb125d) (w 0x464a985f301a6 0x24c20a808b0232 0x33200dc1fb0002 0x2a011c54b00fa)) (q (w 0x41449440278b06 0x85c40f402986ca 0x624006402d92b2 0x24aa019c10101a6) (w 0x20401980291b36 0x15435d83590202 0x28dc3f0403381a6 0x624006818f0016))))) (q (q (q (q (w 0x41c14983e50306 0x1f8c02a86bb0066 0x34c13087c9047e 0xa6014802c801b) (w 0xa42a58c431255 0xd6408080df0102 0xc2014c0550d76 0x1462983e5007e)) (q (w 0x4cc09582930922 0x340698029020e 0x6c00082610f92 0xbdc1248022800b) (w 0x38ec05e8211006a 0x3efc6c38718801b 0x63c01340239c22 0x20fa014c10106b2))) (q (q (w 0x232c79e8b990312 0xe02014c1010052 0x78a016c3330516 0x98439082f11c7a) (w 0x192c08880188063 0x1edc2f9847b01ca 0xa1c3d6823f0fc6 0x22fc460884b1196)) (q (w 0x2c51b8031118e 0xa14090830b031e 0x2ec0c1802d021e 0xa408381890526) (w 0x8fc3f180550d76 0x6606982610f92 0x111c54e84ff023d 0xb601780948053)))) (q (q (q (w 0x249c45f8217101d 0x17840d983010a76 0xa40168abd1c76 0x1f8c0118027031a) (w 0x40408a8359047e 0x2182011c0550d76 0x8c2a5892b1886 0x8e02a86bb0202)) (q (w 0xccc1c081f708c5 0xfd405486748053 0x40240c380b3026e 0x232400b88ca805b) (w 0x61c45f88c1100a 0x5fc016830b0062 0x11ec3228452802f 0x6340058a370be6))) (q (q (w 0x2af4006402d866a 0x984390877d0322 0xa3c4aa400d80aa 0xb4090854b1196) (w 0x43c00b800d066a 0xa4c24880c50052 0x8c08381330256 0x1edc3f180d30032)) (q (w 0x400d8005047e 0x6fc0018176800b 0x278402a86bb0d9e 0xc3c1784003850e) (w 0x162c0d2400d852e 0x15ec7c380b10b7e 0x2dc07b820703fe 0x6fc36781190006))))))))) (q (q (q (q (q (q (w 0x1f24143899513c2 0x98439081c1001a 0x66000808b002f 0x7ac10380d51dcd) (w 0xf2c08c80b701ee 0x167c13087c9037e 0x6e14389950382 0x225c0a4895f0116)) (q (w 0x6600086070032 0x1e943b0818b08dd 0x122c1e685c50f42 0xbbc4c5882508d2) (w 0x8fc3e981b905da 0x2092011c0f70c8e 0x94404d831303d6 0xa6011800d049e))) (q (q (w 0x300c0bb80b701ee 0x1f4c02a86bb037e 0x1c8414389e1047e 0x24fc44382610f92) (w 0x2564045864712a6 0x6630380010032 0x742fc804906f5 0x7608c84a308a2)) (q (w 0x37d40ac84050919 0xbe05f8145058a 0xbc0e1802105c9 0x1aec0df8177006e) (w 0x1f2431687e300aa 0xa1c4ca811d04c2 0x22c017c23f0fa6 0xc1c4678dcd1192)))) (q (q (q (w 0x21ac46188c70172 0x413087c90032 0x15ec00d4031800a 0xa1c4f086cf0006) (w 0x6e04d801c8007 0x197c303808b0005 0x19da00ec0010007 0x14142668447066a)) (q (w 0x39c07680bd1076 0x15435d81bf1806 0xc4000808b003a 0x34c45f401d800a) (w 0xba416281650a32 0x87c0dd864d0c5a 0x1f2411f87e31186 0x35418b403384c2))) (q (q (w 0x93c01083c703d6 0x155a010c2e503ae 0xdc01080330836 0x181c0df8177016e) (w 0x15435d886b0cbe 0x9843e4828713c2 0x22c4648307118e 0x140008031003a)) (q (w 0x20640c7800a800b 0x16c421401d9db2 0x3b4031800b0312 0x36417b80db00ae) (w 0x740fd81070526 0x1c841438995042e 0x760e080dd04c2 0x16fc14f80870035))))) (q (q (q (q (w 0x30c4ad83e5002e 0x74447894712c6 0x1f2414389950582 0x444aa401784c2) (w 0x7d409d89268023 0x81c0d286ad01a6 0x17cc4db801103fe 0x24fc4aa895312b2)) (q (w 0x1aec1608017110e 0x4611f87b700aa 0x3744bc82630691 0x4bc1ba830c802f) (w 0x1cb422089c1008a 0x20ec49a885d1732 0x5c443893f12aa 0x18c0c4818f0306))) (q (q (w 0x374008897904c6 0x4602a86bb047e 0xb4c31686771b99 0x7ec083829305b2) (w 0x9843e480dd0126 0x400883070196 0x2a1c1434011800a 0x6e06e8978802f)) (q (w 0x7fc10381b906ed 0x278400b824f037e 0xb04000808b050e 0x6a00ec93f110e) (w 0x6400e801b84c6 0x764a98011000a 0x7400880030031 0x2dc0dd40038002)))) (q (q (q (w 0x93c0df820703fe 0x1f2414389e1002e 0x3734017401184c2 0x4400d88cf0172) (w 0x9843e482c10116 0xc1c46388c310d6 0x1400080031192 0x20ca001c001044e)) (q (w 0x9a002c29b02c6 0x140bf802d06b2 0x1611f87e30f6e 0x1479e817f107d) (w 0x2f40bb80d300ae 0x3b402a86bb1806 0x16000808b037e 0xd2c0b180070279))) (q (q (w 0x1e02a875d0d76 0x81c213853504b1 0x388c49889210fc2 0x15c005893d012e) (w 0x1f8c3ae800701a6 0x95c4f886cf047e 0x5dc0df80f701e6 0x1e00080550d76)) (q (w 0x256c4b1832b0051 0x1f4c3938007128e 0x27c43678599047e 0x6fc07b80f304ae) (w 0x15435d81771806 0xc002808b0002 0x134c3f340058002 0xb8449e83e903be)))))) (q (q (q (q (q (w 0x2ec04d4007925e 0x944006831305d6 0x1c3238023104a 0x16d406980570016) (w 0x1c9c2cc85270086 0x9843e4823f0fa6 0x1b3c0bb806b0c0e 0x39c12b89f10002)) (q (w 0x2f40df80f701e6 0x30402a86bb1806 0x400180050116 0xac12083688007) (w 0xec04580d3117e 0x23040698038800b 0x402a877d000a 0xbca000c0150006))) (q (q (w 0x408540038862 0x2002c0090003 0xe2c0004007871e 0x2e00780008013) (w 0x2006c0130001 0x23dc000400f90e6 0x1400680a48023 0x96c00f40138016)) (q (w 0x24075800100d2 0x24342698e30802b 0x94475825b0b72 0x3c000843b05ce) (w 0x1d0c47982b90022 0x404580d311de 0x5e002800b001a 0x14006833709a1)))) (q (q (q (w 0x6600480070002 0x33740af80031ca5 0x4fc0a1890107d2 0x3ec02a845b0eba) (w 0x1d0c173801911d6 0x4008800f11de 0xae4002800d0016 0x4069808b002e)) (q (w 0xa24249805e8007 0x10c41d882f3051a 0x33742158143086e 0x1d7407d83e908b6) (w 0x1df43b786bb011a 0x46008800f00aa 0x3543ca844d0afd 0x440428089015a))) (q (q (w 0x1dbc3be87a9011a 0x23ac02a827b0d76 0x1a400a89011176 0x1d0c06988ef0006) (w 0x1400780010b32 0x3400580eb0012 0x23bc098810a8007 0x240413d87a901a6)) (q (w 0x400188fd0e86 0xe002800b001a 0x6fa005c04f1091 0x2400388eb180e) (w 0x1fc00540078002 0x14000800300ee 0x22c00340038026 0x26226810a800b))))) (q (w 0x34c47780011202 0x1a002c001000a 0x23ba001c0050006 0x240400180d30012) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h62 h79 h80 h95 h96 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3899,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,(R u34 Z1917 34),Z2795⟩,⟨⟨(R u39 Z310 39),Z4000,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u96 Z1217 96),Z2111,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨Z542,(R Z4094 u117 117),Z542,Z542⟩,(R Z1388 u95 95),Z2256,Z3536⟩,⟨(R u80 Z816 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2513,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R u39 Z1965 39),(R Z2911 u128 128)⟩,⟨⟨(R Z374 u16 16),Z4021,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1254,(R u98 Z2151 98),(R u63 Z3270 63)⟩,⟨⟨(R Z587 u16 16),Z4124,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1424,(R (R Z2300 u47 47) u61 61),Z3575⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,(R u82 Z1121 82),Z2025,(R u125 Z2957 125)⟩,⟨⟨Z429,Z4041,Z429,Z429⟩,Z1288,Z2198,Z3343⟩,⟨⟨(R u15 Z632 15),Z4142,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1464,(R u62 Z2343 62),Z3633⟩,⟨Z935,Z1799,Z2664,Z3831⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3957,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),Z2067,Z3085⟩,⟨⟨Z491,(R Z4060 u117 117),Z491,Z491⟩,(R u82 Z1332 82),Z2231,Z3464⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,(R u62 Z1509 62),Z2435,Z3697⟩,⟨Z967,Z1852,Z2706,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R u98 Z1936 98),Z2871⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4006,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1224,Z2117,(R u62 Z3196 62)⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,(R (R Z1393 u95 95) u123 123),Z2262,Z3542⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2932⟩,⟨⟨(R u80 Z387 80),Z4026,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1262,(R u98 Z2160 98),Z3319⟩,⟨⟨(R u80 Z598 80),(R Z4128 u117 117),(R u80 Z598 80),(R u80 Z598 80)⟩,Z1429,(R Z2324 u111 111),Z3582⟩,⟨(R u82 Z906 82),(R u39 Z1751 39),Z2630,Z3803⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3943,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1141,Z2031,Z2969⟩,⟨⟨(R u65 Z443 65),(R Z4045 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨⟨Z650,Z4146,Z650,Z650⟩,(R (R Z1473 u31 31) u61 61),(R u62 Z2349 62),Z3641⟩,⟨Z940,(R u34 Z1810 34),Z2673,Z3837⟩⟩,⟨⟨⟨Z262,Z3982,Z262,Z262⟩,Z1188,Z2077,(R Z3096 u59 59)⟩,⟨⟨(R u15 Z513 15),Z4081,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1343,Z2236,Z3489⟩,⟨(R Z694 u16 16),(R Z1521 u32 32),(R (R Z2459 u16 16) u47 47),Z3716⟩,⟨(R u18 Z981 18),(R u39 Z1866 39),(R (R Z2721 u55 55) u61 61),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u98 Z1943 98),(R Z2884 u55 55)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4010,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1231,(R u34 Z2126 34),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R Z563 u79 79),Z4115,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1402,Z2269,Z3547⟩,⟨(R u80 (R Z825 u79 79) 80),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3929,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),(R u39 Z2014 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,Z1271,Z2172,Z3327⟩,⟨⟨(R u15 Z620 15),Z4133,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1436,(R u62 Z2332 62),Z3594⟩,⟨(R u82 Z912 82),(R u39 Z1764 39),(R (R Z2645 u119 119) u123 123),Z3814⟩⟩,⟨⟨⟨Z218,Z3948,Z218,Z218⟩,(R (R Z1155 u31 31) u55 55),Z2054,(R u62 Z2978 62)⟩,⟨⟨(R u65 Z450 65),Z4051,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1311,(R (R Z2222 u111 111) u123 123),Z3434⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,(R u125 Z1491 125),Z2362,Z3665⟩,⟨Z951,(R u98 Z1827 98),Z2681,Z3854⟩⟩,⟨⟨⟨Z293,Z3986,Z293,Z293⟩,Z1201,Z2088,Z3117⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3496⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1532,(R u80 Z2474 80),Z3724⟩,⟨(R u82 Z998 82),Z1877,Z2753,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3913 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1072 u117 117),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,Z1242,(R u34 Z2137 34),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z574,(R Z4119 u117 117),Z574,Z574⟩,Z1414,Z2283,Z3561⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),Z2594,Z3787⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,(R u82 Z1114 82),(R u39 Z2018 39),Z2946⟩,⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,(R (R Z2191 u47 47) u59 59),Z3335⟩,⟨⟨Z625,Z4137,Z625,Z625⟩,Z1444,Z2338,Z3604⟩,⟨Z922,Z1781,Z2653,Z3827⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3953,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2059 u103 103),Z3007⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,(R u82 Z1323 82),Z2227,Z3458⟩,⟨⟨(R Z666 u79 79),Z4156,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1500,(R Z2376 u126 126),Z3683⟩,⟨Z962,(R u98 Z1837 98),Z2692,Z3861⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3996,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1212,Z2094,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4090,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1369,Z2250,Z3517⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z1551 u126 126),Z2488,Z3735⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),(R u62 Z2762 62),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3900,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u34 Z1918 34),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨(R u15 Z314 15),Z4002,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1218,Z2112,(R u62 Z3192 62)⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,(R (R Z1389 u95 95) u123 123),Z2257,Z3538⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 (R u1 Z1663 1) 34),(R Z2537 u117 117),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u39 Z1971 39),Z2912⟩,⟨⟨(R Z377 u16 16),Z4023,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1256,(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨⟨(R Z588 u16 16),Z4125,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1425 96),(R (R Z2302 u47 47) u61 61),Z3577⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3938,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1126,Z2027,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),Z2200,Z3363⟩,⟨⟨(R u15 Z633 15),(R Z4143 u117 117),(R u15 Z633 15),(R u15 Z633 15)⟩,(R (R Z1469 u31 31) u61 61),Z2344,Z3635⟩,⟨Z936,(R u34 Z1800 34),Z2665,Z3832⟩⟩,⟨⟨⟨Z244,Z3958,Z244,Z244⟩,Z1182,Z2068,(R Z3092 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4061,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1334 82),Z2232,Z3465⟩,⟨⟨Z681,Z4163,Z681,Z681⟩,(R u62 Z1510 62),Z2446,Z3703⟩,⟨Z970,(R u39 Z1854 39),Z2707,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3905,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,(R u98 Z1937 98),(R Z2880 u55 55)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4007 u117 117),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u96 Z1225 96),(R u34 Z2119 34),(R u62 Z3197 62)⟩,⟨⟨(R Z559 u79 79),Z4099,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1394,Z2265,Z3543⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z388 80),Z4027,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1264,(R u98 Z2163 98),Z3321⟩,⟨⟨Z615,Z4129,Z615,Z615⟩,Z1430,Z2329,Z3589⟩,⟨(R u82 Z907 82),(R u39 Z1752 39),Z2636,Z3805⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1151 u31 31) u55 55),Z2051,(R u62 Z2971 62)⟩,⟨⟨(R u65 Z446 65),Z4046,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),(R Z2218 u111 111),Z3399⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,Z1478,Z2356,Z3644⟩,⟨Z941,(R u34 Z1811 34),Z2678,Z3841⟩⟩,⟨⟨⟨Z277,Z3983,Z277,Z277⟩,Z1189,Z2080,Z3111⟩,⟨⟨(R u15 Z517 15),Z4082,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1344,Z2239,Z3491⟩,⟨(R Z695 u16 16),(R u96 Z1527 96),(R (R Z2460 u16 16) u47 47),Z3719⟩,⟨(R u18 Z983 18),(R u39 Z1867 39),(R (R Z2722 u55 55) u61 61),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1052,(R u98 Z1944 98),Z2897⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4011,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1235,(R u34 Z2128 34),(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,Z1403,Z2271,Z3553⟩,⟨Z830,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u39 Z2015 39),(R u125 Z2943 125)⟩,⟨⟨(R u1 Z408 1),Z4031,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1273,Z2174,Z3328⟩,⟨⟨(R u15 Z621 15),Z4134,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u96 Z1438 96),Z2333,Z3595⟩,⟨(R u82 Z914 82),(R u39 Z1765 39),(R (R Z2646 u119 119) u123 123),Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3950,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1156,Z2056,Z2989⟩,⟨⟨(R u65 Z452 65),Z4052,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2223,Z3445⟩,⟨⟨Z663,(R Z4153 u117 117),Z663,Z663⟩,(R u125 Z1492 125),Z2364,Z3670⟩,⟨Z952,(R u98 Z1828 98),Z2682,Z3858⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3990,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1203 u32 32),Z2089,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z524 15),Z4086,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3500⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1534,(R u80 Z2476 80),Z3726⟩,⟨(R u82 Z1000 82),(R (R Z1901 u103 103) u117 117),(R u62 Z2755 62),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3914,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1074 u117 117),Z1955,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z363,Z4017,Z363,Z363⟩,Z1247,Z2140,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,(R Z1415 u32 32),Z2285,Z3570⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2597,Z3789⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,(R u82 Z1115 82),(R u39 Z2019 39),Z2948⟩,⟨⟨(R u1 Z423 1),Z4037,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1283,(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,Z1447,(R u62 Z2339 62),Z3613⟩,⟨Z924,Z1792,Z2654,Z3828⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3954,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1178 u119 119),(R Z2060 u103 103),(R Z3016 u126 126)⟩,⟨⟨Z471,Z4057,Z471,Z471⟩,(R u82 Z1325 82),Z2228,Z3460⟩,⟨⟨(R Z667 u79 79),(R Z4158 u117 117),(R Z667 u79 79),(R Z667 u79 79)⟩,Z1506,(R Z2378 u126 126),Z3684⟩,⟨Z963,(R u98 Z1838 98),Z2696,Z3863⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3997,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u96 Z1213 96),Z2102,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u15 Z531 15),Z4091,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1370,Z2252,Z3521⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u96 (R u80 Z1644 80) 96),Z2499,Z3738⟩,⟨Z1023,(R u34 Z1910 34),(R u62 Z2767 62),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u34 Z1922 34),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4003,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u96 Z1222 96),Z2114,(R u62 Z3193 62)⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,(R (R Z1390 u95 95) u123 123),Z2259,Z3539⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1666 1) 34),(R Z2539 u117 117),Z3759⟩⟩,⟨⟨⟨Z113,Z3921,Z113,Z113⟩,(R u18 Z1082 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2920⟩,⟨⟨(R Z378 u16 16),Z4024,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1259,(R u98 Z2157 98),Z3317⟩,⟨⟨(R Z590 u16 16),Z4126,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u96 Z1426 96),(R u125 Z2308 125),Z3578⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),Z2623,Z3799⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3941,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2028,Z2965⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),Z2205,Z3392⟩,⟨⟨(R u15 Z634 15),(R Z4144 u117 117),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1470 u31 31) u61 61),(R u62 Z2345 62),Z3637⟩,⟨Z937,(R u34 Z1801 34),Z2670,Z3833⟩⟩,⟨⟨⟨Z249,Z3959,Z249,Z249⟩,Z1185,Z2070,(R Z3093 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4062,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1337,Z2233,Z3467⟩,⟨⟨(R Z692 u16 16),Z4165,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u62 Z1519 62),(R Z2456 u47 47),Z3706⟩,⟨(R u18 Z972 18),(R u39 Z1855 39),Z2710,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3907,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,(R u98 Z1938 98),(R Z2881 u55 55)⟩,⟨⟨Z329,(R Z4008 u117 117),Z329,Z329⟩,(R u96 Z1226 96),(R u34 Z2122 34),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R Z560 u79 79),Z4100,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1397,Z2266,Z3545⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3926,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),Z2011,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u80 Z399 80),Z4028,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1265,Z2166,Z3323⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R u96 Z1432 96),Z2330,Z3591⟩,⟨(R u82 Z909 82),Z1755,(R (R Z2641 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1153 u31 31) u55 55),Z2052,(R u62 Z2972 62)⟩,⟨⟨(R u65 Z447 65),Z4047,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3405⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,(R u125 Z1480 125),Z2357,Z3651⟩,⟨Z948,(R u34 Z1813 34),Z2679,Z3848⟩⟩,⟨⟨⟨Z281,Z3984,Z281,Z281⟩,Z1192,Z2083,Z3112⟩,⟨⟨(R u15 Z518 15),Z4083,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1349,Z2240,Z3493⟩,⟨Z722,(R u96 Z1528 96),(R Z2461 u16 16),Z3721⟩,⟨(R u18 Z985 18),(R u39 Z1868 39),(R (R Z2724 u55 55) u61 61),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3911,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1063,(R u98 Z1948 98),Z2898⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4012,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1236,(R u34 Z2132 34),(R u62 (R Z3202 u61 61) 62)⟩,⟨⟨Z569,Z4117,Z569,Z569⟩,Z1404,Z2275,Z3559⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),(R u98 (R u82 Z2586 82) 98),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u39 Z2016 39),(R u125 Z2944 125)⟩,⟨⟨(R u1 Z417 1),Z4032,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,Z2179,Z3331⟩,⟨⟨(R u15 Z622 15),Z4135,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u96 Z1439 96),(R u62 Z2335 62),Z3596⟩,⟨(R u82 (R Z916 u66 66) 82),Z1770,Z2647,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3951,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1161,Z2057,Z2994⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,(R u82 Z1319 82),Z2224,Z3452⟩,⟨⟨Z664,Z4154,Z664,Z664⟩,(R u125 Z1493 125),Z2368,Z3680⟩,⟨Z960,(R u98 Z1829 98),Z2690,Z3859⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3992,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1208 u32 32),Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z525 15),Z4088,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1366 u31 31) u59 59),Z2244,Z3505⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u96 Z1538 96),(R u80 Z2479 80),Z3729⟩,⟨(R u82 Z1007 82),(R (R Z1904 u103 103) u117 117),Z2757,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3915,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1075 u117 117),(R u39 Z1959 39),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z366,Z4018,Z366,Z366⟩,Z1248,(R u98 Z2145 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z585,Z4121,Z585,Z585⟩,(R u96 Z1421 96),(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3935 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R u39 Z2020 39),(R u125 Z2955 125)⟩,⟨⟨(R u1 Z424 1),Z4039,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1285,(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨⟨(R u15 Z630 15),Z4139,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1452,(R u62 Z2341 62),Z3620⟩,⟨Z926,(R Z1794 u103 103),Z2655,Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3955,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R Z3017 u126 126)⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,(R u82 Z1328 82),Z2229,Z3462⟩,⟨⟨(R Z668 u79 79),(R Z4159 u117 117),(R Z668 u79 79),(R Z668 u79 79)⟩,(R u62 Z1507 62),(R Z2379 u126 126),Z3686⟩,⟨Z964,(R u98 Z1839 98),Z2697,Z3864⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3998,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1215,Z2103,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z536,Z4092,Z536,Z536⟩,Z1375,Z2254,Z3524⟩,⟨(R u80 Z814 80),(R u96 (R u80 Z1646 80) 96),Z2511,Z3739⟩,⟨Z1025,(R u34 Z1911 34),(R u62 Z2768 62),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u34 Z1924 34),Z2859⟩,⟨⟨(R u15 Z317 15),Z4005,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u96 Z1223 96),Z2115,(R u62 Z3194 62)⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,(R (R Z1392 u95 95) u123 123),Z2261,Z3540⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 (R u1 Z1668 1) 34),Z2541,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3922,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1083 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2921⟩,⟨⟨Z386,Z4025,Z386,Z386⟩,Z1260,(R u98 Z2158 98),Z3318⟩,⟨⟨(R u80 Z592 80),Z4127,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u96 Z1427 96),(R u125 Z2319 125),Z3579⟩,⟨(R u82 Z903 82),Z1746,Z2624,Z3800⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3942,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,Z2030,(R u62 Z2966 62)⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1296 18),Z2211,Z3395⟩,⟨⟨Z643,Z4145,Z643,Z643⟩,(R (R Z1471 u31 31) u61 61),(R u62 Z2348 62),Z3639⟩,⟨Z938,(R u34 Z1802 34),Z2671,Z3835⟩⟩,⟨⟨⟨Z261,Z3981,Z261,Z261⟩,Z1186,Z2076,(R Z3094 u59 59)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1341,Z2235,Z3488⟩,⟨(R Z693 u16 16),(R u62 Z1520 62),(R (R Z2458 u16 16) u47 47),Z3707⟩,⟨(R u18 Z974 18),Z1860,Z2719,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3908,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1048,(R u98 Z1942 98),(R Z2883 u55 55)⟩,⟨⟨Z332,Z4009,Z332,Z332⟩,(R u96 Z1228 96),(R u34 Z2125 34),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R Z561 u79 79),Z4114,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1398,Z2268,Z3546⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3927,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R u39 Z2013 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z402,(R Z4029 u117 117),Z402,Z402⟩,Z1267,Z2170,Z3325⟩,⟨⟨(R u15 Z619 15),Z4131,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u96 Z1433 96),Z2331,Z3593⟩,⟨(R u82 Z910 82),(R u39 Z1763 39),(R (R Z2642 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3947,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1154 u31 31) u55 55),Z2053,(R u62 Z2977 62)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1308 18),(R (R Z2221 u111 111) u123 123),Z3424⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,(R u125 Z1482 125),Z2359,Z3663⟩,⟨Z950,(R u98 Z1826 98),Z2680,Z3849⟩⟩,⟨⟨⟨Z282,Z3985,Z282,Z282⟩,Z1198,Z2086,Z3113⟩,⟨⟨(R u15 Z519 15),Z4084,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1355,Z2241,Z3495⟩,⟨(R u15 Z735 15),(R u96 Z1529 96),Z2472,Z3722⟩,⟨(R u82 Z997 82),Z1872,(R (R Z2726 u55 55) u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R Z1071 u117 117),(R u98 Z1949 98),Z2904⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4013,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1239,(R u34 Z2134 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,Z1410,Z2276,Z3560⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),(R u98 (R u82 Z2587 82) 98),Z3786⟩⟩,⟨⟨⟨Z146,Z3932,Z146,Z146⟩,(R u82 Z1113 82),(R u39 Z2017 39),(R u125 Z2945 125)⟩,⟨⟨(R u1 Z420 1),Z4034,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,Z2185,Z3333⟩,⟨⟨Z624,(R Z4136 u117 117),Z624,Z624⟩,Z1440,(R u62 Z2337 62),Z3601⟩,⟨Z917,Z1780,Z2652,Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3952,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1176 u95 95),(R Z2058 u103 103),Z2995⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,(R u82 Z1322 82),Z2226,Z3456⟩,⟨⟨(R Z665 u79 79),Z4155,(R Z665 u79 79),(R Z665 u79 79)⟩,(R Z1494 u95 95),Z2370,Z3682⟩,⟨Z961,(R u98 Z1836 98),Z2691,Z3860⟩⟩,⟨⟨⟨Z300,Z3995,Z300,Z300⟩,(R u96 Z1210 96),Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4089,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1367 u31 31) u59 59),Z2247,Z3506⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u96 Z1540 96),(R (R Z2482 u111 111) u128 128),Z3733⟩,⟨(R u82 Z1009 82),Z1905,(R u62 Z2761 62),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u39 Z1962 39),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,Z1251,(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨⟨(R Z586 u16 16),Z4122,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1423,(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3936,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R u39 Z2021 39),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z426 1),Z4040,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1286,(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨⟨(R u15 Z631 15),Z4141,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1455,Z2342,Z3632⟩,⟨Z934,(R Z1795 u103 103),Z2656,Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3956 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1180 u95 95) u119 119),Z2065,Z3071⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R u82 Z1329 82),Z2230,Z3463⟩,⟨⟨(R Z670 u79 79),(R Z4160 u117 117),(R Z670 u79 79),(R Z670 u79 79)⟩,Z1508,(R Z2380 u126 126),Z3688⟩,⟨Z966,(R u98 Z1840 98),Z2699,Z3866⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z3999,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u96 Z1216 96),Z2106,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z541,(R Z4093 u117 117),Z541,Z541⟩,Z1381,Z2255,Z3525⟩,⟨(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z1649 80) 96),Z2512,Z3741⟩,⟨Z1027,(R u34 Z1916 34),Z2776,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
