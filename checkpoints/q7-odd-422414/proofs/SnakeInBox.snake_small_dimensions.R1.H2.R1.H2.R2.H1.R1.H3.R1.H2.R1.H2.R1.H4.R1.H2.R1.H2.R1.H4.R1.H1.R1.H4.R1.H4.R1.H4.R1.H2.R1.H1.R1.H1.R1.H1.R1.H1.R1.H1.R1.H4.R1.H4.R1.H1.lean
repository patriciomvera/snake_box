import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2569789 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 68723839311931) (lf 3440927) (lf 138555109113976)) (node (lf 1237015) (lf 893005) (lf 3359079) (lf 1237015)) (node (lf 417827) (lf 778327) (lf 133051108442136) (lf 417827)) (node (lf 12550856883) (lf 1695919) (lf 133053390143546) (lf 12550856883))) (node (node (lf 13356032135) (lf 4362575929) (lf 3244337) (lf 13356032135)) (node (lf 118209782145159) (lf 63228026200147) (lf 3277173) (lf 118209782145159)) (node (lf 7046832169) (lf 1612345848116297766) (lf 133051376877596) (lf 7046832169)) (node (lf 31339772796967) (lf 1099011914909499570) (lf 14630469699) (lf 31339772796967))) (node (node (lf 25839664226311) (lf 1671368) (lf 3350935) (lf 25839664226311)) (node (lf 6107127819) (lf 14430134471) (lf 3473791) (lf 6107127819)) (node (lf 7315365933) (lf 1925227) (lf 11677491246) (lf 7315365933)) (node (lf 66524279136297) (lf 1693423836756508728) (lf 119861129461846) (lf 66524279136297))) (node (node (lf 79724123619464) (lf 1908937) (lf 3424599) (lf 79724123619464)) (node (lf 221207) (lf 1558297154224209946) (lf 136349106503696) (lf 221207)) (node (lf 62125695688745) (lf 59930564993069) (lf 119858981978166) (lf 62125695688745)) (node (lf 33539064487963) (lf 8658034801) (lf 16241279077) (lf 33539064487963)))) (node (node (node (lf 9799024774) (lf 68723839311901) (lf 3195173) (lf 9799024774)) (node (lf 47830433718279) (lf 1695823) (lf 3539303) (lf 47830433718279)) (node (lf 30239724216359) (lf 106993846205060452603936802) (lf 95667980976156) (lf 30239724216359)) (node (lf 102816619585683) (lf 13577380161132188991536) (lf 113262583201856) (lf 102816619585683))) (node (node (lf 109960827576454) (lf 106115557171377) (lf 3359031) (lf 109960827576454)) (node (lf 1253401) (lf 133605361377491) (lf 3424633) (lf 1253401)) (node (lf 58827026571307) (lf 15638257831) (lf 12482723875) (lf 58827026571307)) (node (lf 1396146674501828630) (lf 68727329415253) (lf 16241279043) (lf 1396146674501828630))) (node (node (lf 3154239499) (lf 56630687899719) (lf 3178821) (lf 3154239499)) (node (lf 102814874558611) (lf 2040023) (lf 85771570872336) (lf 102814874558611)) (node (lf 1360113478899417126) (lf 1630362445917470794) (lf 11677769774) (lf 1360113478899417126)) (node (lf 66524279021593) (lf 1711438235534524524) (lf 131955757547606) (lf 66524279021593))) (node (node (lf 1812127763) (lf 50033081294923) (lf 3359067) (lf 1812127763)) (node (lf 6375530511) (lf 1794253) (lf 95667712540696) (lf 6375530511)) (node (lf 91882494649641645356941328) (lf 139104396091597) (lf 133053121708086) (lf 91882494649641645356941328)) (node (lf 1414163272303001626) (lf 3187075) (lf 133056342933606) (lf 1414163272303001626)))) (node (node (node (lf 4764852231) (lf 139101174472891) (lf 3326247) (lf 4764852231)) (node (lf 47832446984211) (lf 113813011087502) (lf 3285391) (lf 47832446984211)) (node (lf 56628540203047) (lf 15705358563) (lf 10469531676) (lf 56628540203047)) (node (lf 1548467) (lf 1666395641519816786) (lf 126456722931776) (lf 1548467))) (node (node (lf 5033287691) (lf 12953551024) (lf 3522871) (lf 5033287691)) (node (lf 1269787) (lf 133055269986450) (lf 3375485) (lf 1269787)) (node (lf 90068884532266470469812234) (lf 62129454243881) (lf 14630469667) (lf 90068884532266470469812234)) (node (lf 101167352135830) (lf 16712114419) (lf 119860592590926) (lf 101167352135830))) (node (node (lf 5301985295) (lf 56630687883271) (lf 3342661) (lf 5301985295)) (node (lf 981886983818403986) (lf 1646745) (lf 113259361976336) (lf 981886983818403986)) (node (lf 97318524510375) (lf 15906726115) (lf 133052584837166) (lf 97318524510375)) (node (lf 12416639129) (lf 16980549869) (lf 14630559834) (lf 12416639129))) (node (node (lf 5570453523) (lf 58829979607051) (lf 3490139) (lf 5570453523)) (node (lf 532509) (lf 2072781) (lf 10201096216) (lf 532509)) (node (lf 132504104607889) (lf 1974503) (lf 12482797626) (lf 132504104607889)) (node (lf 103916399583387) (lf 3416479) (lf 133056611369066) (lf 103916399583387)))) (node (node (node (lf 10134610055) (lf 16980123837) (lf 3440943) (lf 10134610055)) (node (lf 100615582834835) (lf 1513252360850833424) (lf 3482023) (lf 100615582834835)) (node (lf 127005875364007) (lf 958565) (lf 10469810204) (lf 127005875364007)) (node (lf 2007225) (lf 134706483585203) (lf 136352327729216) (lf 2007225))) (node (node (lf 7453250302387237781643) (lf 680003) (lf 3391803) (lf 7453250302387237781643)) (node (lf 50031738724379) (lf 1540282755446358086) (lf 3359103) (lf 50031738724379)) (node (lf 128654538793098) (lf 66528037642281) (lf 16912449571) (lf 128654538793098)) (node (lf 35737953558569) (lf 70926621122665) (lf 131955220676686) (lf 35737953558569))) (node (node (lf 1187857) (lf 598087) (lf 3490127) (lf 1187857)) (node (lf 10537361549) (lf 52232909840411) (lf 126453501706256) (lf 10537361549)) (node (lf 1450033) (lf 68727060930667) (lf 105565330604086) (lf 1450033)) (node (lf 16711688377) (lf 25636634718) (lf 133055537627226) (lf 16711688377))) (node (node (lf 12013756563) (lf 1053955576194228362) (lf 3162467) (lf 12013756563)) (node (lf 1946361873) (lf 6376087639) (lf 10201374744) (lf 1946361873)) (node (lf 63225878470707) (lf 1925327) (lf 12483076154) (lf 63225878470707)) (node (lf 103366643761306) (lf 3547567) (lf 136355548954736) (lf 103366643761306))))) (node (node (node (node (lf 1138823) (lf 68723570860077) (lf 3490079) (lf 1138823)) (node (lf 47830433718291) (lf 1679563) (lf 3424615) (lf 47830433718291)) (node (lf 811043) (lf 778319) (lf 136349643374616) (lf 811043)) (node (lf 12282388627) (lf 1080992568866095278) (lf 136351925076026) (lf 12282388627))) (node (node (lf 13745036271623) (lf 4362575921) (lf 3162419) (lf 13745036271623)) (node (lf 963853893275631750) (lf 63228026216531) (lf 3252619) (lf 963853893275631750)) (node (lf 7046897705) (lf 1612345848116068390) (lf 136349911810076) (lf 7046897705)) (node (lf 31339772796951) (lf 133605831098546) (lf 15435874371) (lf 31339772796951))) (node (node (lf 3154255887) (lf 1630279) (lf 3375425) (lf 3154255887)) (node (lf 6107389979) (lf 14430134423) (lf 3506559) (lf 6107389979)) (node (lf 1433647) (lf 59930565173291) (lf 113261375242286) (lf 1433647)) (node (lf 66524279136281) (lf 136905574121656) (lf 14362124374) (lf 66524279136281))) (node (node (lf 96766755192972) (lf 1646729) (lf 3473751) (lf 96766755192972)) (node (lf 221199) (lf 12765570287405265141786) (lf 138548129792016) (lf 221199)) (node (lf 62126769446959) (lf 68727060930637) (lf 126456051843126) (lf 62126769446959)) (node (lf 33539064422427) (lf 8658034753) (lf 16643981413) (lf 33539064422427)))) (node (node (node (lf 1105927) (lf 68723570745373) (lf 3227941) (lf 1105927)) (node (lf 47832447000599) (lf 43435743043599) (lf 3359083) (lf 47832447000599)) (node (lf 56628003282983) (lf 106994141352965631956762658) (lf 100066027552796) (lf 56628003282983)) (node (lf 133603213631667) (lf 132506990739632) (lf 117660629778496) (lf 133603213631667))) (node (node (lf 109961364447366) (lf 106115490054320) (lf 3408183) (lf 109961364447366)) (node (lf 10268876937) (lf 133605092909203) (lf 3449251) (lf 10268876937)) (node (lf 32438747488267) (lf 15504007335) (lf 12885426211) (lf 32438747488267)) (node (lf 1396146674501730326) (lf 68727597867093) (lf 16643981379) (lf 1396146674501730326))) (node (node (lf 5301723147) (lf 56630687948871) (lf 3227973) (lf 5301723147)) (node (lf 102814874558603) (lf 1761433) (lf 100065222246416) (lf 102814874558603)) (node (lf 1360113478899417102) (lf 1630362445917470762) (lf 126455514972206) (lf 1360113478899417102)) (node (lf 11511056563710617518104) (lf 14020102025498824900668) (lf 133055269191766) (lf 11511056563710617518104))) (node (node (lf 3422740499) (lf 58829979623499) (lf 3391835) (lf 3422740499)) (node (lf 1288081172219478030) (lf 2072795) (lf 100065759117336) (lf 1288081172219478030)) (node (lf 106114751783057) (lf 131957302051020) (lf 136351656640566) (lf 106114751783057)) (node (lf 1414163272302936090) (lf 3293443) (lf 136354877866086) (lf 1414163272302936090)))) (node (node (node (lf 4764917767) (lf 12685107357) (lf 3309867) (lf 4764917767)) (node (lf 3691175943) (lf 7583948877) (lf 3375473) (lf 3691175943)) (node (lf 56628540137479) (lf 827491) (lf 113260167282716) (lf 56628540137479)) (node (lf 2007219) (lf 1666395641519816754) (lf 128655746220096) (lf 2007219))) (node (node (lf 2885902347) (lf 12953518256) (lf 3211577) (lf 2885902347)) (node (lf 3959660571) (lf 133055538421906) (lf 3391869) (lf 3959660571)) (node (lf 102816082649227) (lf 66527500755017) (lf 15435874339) (lf 102816082649227)) (node (lf 101167352037526) (lf 16980549875) (lf 13825253454) (lf 101167352037526))) (node (node (lf 113809185431691) (lf 118211393151111) (lf 3260747) (lf 113809185431691)) (node (lf 981886983818403978) (lf 2039961) (lf 117657408552976) (lf 981886983818403978)) (node (lf 11879702699) (lf 15906726059) (lf 136351119769646) (lf 11879702699)) (node (lf 106115288719513) (lf 16980484285) (lf 126458467762266) (lf 106115288719513))) (node (node (lf 10403111059) (lf 99739700883462732043010058) (lf 3539291) (lf 10403111059)) (node (lf 204817) (lf 1679517) (lf 113259898847256) (lf 204817)) (node (lf 131953275027600) (lf 1974479) (lf 113262180548666) (lf 131953275027600)) (node (lf 102816351084699) (lf 3449251) (lf 136355146301546) (lf 102816351084699)))) (node (node (node (lf 11208351879) (lf 139101174472861) (lf 3457327) (lf 11208351879)) (node (lf 100615582834823) (lf 1728595) (lf 3391859) (lf 100615582834823)) (node (lf 126455515504774) (lf 1892455) (lf 126454307012636) (lf 126455515504774)) (node (lf 1548437) (lf 134156727894226) (lf 138551351017536) (lf 1548437))) (node (node (lf 86321394720907) (lf 811075) (lf 3473723) (lf 86321394720907)) (node (lf 3959644179) (lf 1540282755446358038) (lf 3383707) (lf 3959644179)) (node (lf 3288703019) (lf 136905372803303) (lf 100067235512366) (lf 3288703019)) (node (lf 35737953558553) (lf 1693423836756607080) (lf 133054732320846) (lf 35737953558553))) (node (node (lf 401425) (lf 7047028807) (lf 3244369) (lf 401425)) (node (lf 10537312397) (lf 50033349713947) (lf 128652524994576) (lf 10537312397)) (node (lf 35737416622125) (lf 62129722712109) (lf 12214362166) (lf 35737416622125)) (node (lf 136902151184537) (lf 8658067577) (lf 136354072559706) (lf 136902151184537))) (node (node (lf 14161240211) (lf 1053962173263995018) (lf 3260771) (lf 14161240211)) (node (lf 4362313753) (lf 6376087631) (lf 126454038577176) (lf 4362313753)) (node (lf 63225610002451) (lf 1925295) (lf 126456320278586) (lf 63225610002451)) (node (lf 102816283967642) (lf 3383707) (lf 138554572243056) (lf 102816283967642))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 3522847) (lf 1204359)) (node (lf 3691192343) (lf 1941709) (lf 3457383) (lf 3691192343)) (node (lf 1315106069726691362) (lf 1859683) (lf 138548666662936) (lf 1315106069726691362)) (node (lf 16308953267) (lf 1974385) (lf 138550948364346) (lf 16308953267))) (node (node (lf 84122371432583) (lf 4362543153) (lf 3277107) (lf 84122371432583)) (node (lf 963870386017198226) (lf 50033618214931) (lf 3375481) (lf 963870386017198226)) (node (lf 1400875) (lf 1612345298024710182) (lf 138548935098396) (lf 1400875)) (node (lf 30239992635415) (lf 2007157) (lf 15704342595) (lf 30239992635415))) (node (node (lf 5301739535) (lf 47834058006599) (lf 3522881) (lf 5301739535)) (node (lf 50031738707987) (lf 118211594469526) (lf 3539327) (lf 50031738707987)) (node (lf 26941189349415) (lf 59930564976683) (lf 117659421818926) (lf 26941189349415)) (node (lf 66524816023593) (lf 70926889558125) (lf 126458199326806) (lf 66524816023593))) (node (node (lf 96766755192968) (lf 15638012041) (lf 3490135) (lf 96766755192968)) (node (lf 1812127759) (lf 120410684874907) (lf 85772107743256) (lf 1812127759)) (node (lf 62125695688721) (lf 68727060930605) (lf 128655075131446) (lf 62125695688721)) (node (lf 32439015923739) (lf 8657969217) (lf 128658296356966) (lf 32439015923739)))) (node (node (node (lf 1543626759) (lf 12953559227) (lf 3309861) (lf 1543626759)) (node (lf 3691175955) (lf 52232104534031) (lf 3391851) (lf 3691175955)) (node (lf 56628540153895) (lf 106994141370980030466244642) (lf 102265050841116) (lf 56628540153895)) (node (lf 133602945163411) (lf 1990771) (lf 119859653066816) (lf 133602945163411))) (node (node (lf 1812062219) (lf 106115490054320) (lf 3424567) (lf 1812062219)) (node (lf 12416393353) (lf 133055538446547) (lf 3187075) (lf 12416393353)) (node (lf 58827831894059) (lf 1908841) (lf 13825064995) (lf 58827831894059)) (node (lf 1396146124410372118) (lf 13724936101522781798484) (lf 16912449603) (lf 1396146124410372118))) (node (node (lf 3154239495) (lf 47834057990151) (lf 3260741) (lf 3154239495)) (node (lf 120409073885339) (lf 14430052505) (lf 102264245534736) (lf 120409073885339)) (node (lf 1360113478899384334) (lf 1630362445917274154) (lf 128654538260526) (lf 1360113478899384334)) (node (lf 11511308769138242289688) (lf 1711438235534524476) (lf 136353804124246) (lf 11511308769138242289688))) (node (node (lf 5570224147) (lf 58829979639883) (lf 3440987) (lf 5570224147)) (node (lf 237593) (lf 1794205) (lf 102264782405656) (lf 237593)) (node (lf 132504104607919) (lf 138554371817676) (lf 138550679928886) (lf 132504104607919)) (node (lf 1414162721943142426) (lf 3326211) (lf 138553901154406) (lf 1414162721943142426)))) (node (node (node (lf 79187223900077411688054791) (lf 16980091067) (lf 3359023) (lf 79187223900077411688054791)) (node (lf 5838659591) (lf 7583948873) (lf 3441009) (lf 5838659591)) (node (lf 88858040197222780681601030) (lf 860261) (lf 117658213859356) (lf 88858040197222780681601030)) (node (lf 1548473) (lf 1666395641519685682) (lf 131954281152576) (lf 1548473))) (node (node (lf 11476885643) (lf 581699) (lf 3309881) (lf 11476885643)) (node (lf 6107144219) (lf 1761367) (lf 3416479) (lf 6107144219)) (node (lf 129205167055019) (lf 66527500754985) (lf 15704342563) (lf 129205167055019)) (node (lf 100617260679318) (lf 16980582645) (lf 126457662455886) (lf 100617260679318))) (node (node (lf 113809185431687) (lf 1035945575462789254) (lf 3342667) (lf 113809185431687)) (node (lf 1286173) (lf 136353804779672) (lf 119856431841296) (lf 1286173)) (node (lf 11879702695) (lf 15772442795) (lf 138550143057966) (lf 11879702695)) (node (lf 136902151184567) (lf 139104597409980) (lf 128657491050586) (lf 136902151184567))) (node (node (lf 12013723795) (lf 99740291179273090748661770) (lf 3318163) (lf 12013723795)) (node (lf 532505) (lf 2072733) (lf 117657945423896) (lf 532505)) (node (lf 1466419) (lf 1974447) (lf 117660227125306) (lf 1466419)) (node (lf 103366643826858) (lf 3482023) (lf 138554169589866) (lf 103366643826858)))) (node (node (node (lf 11208417415) (lf 1581121) (lf 3506479) (lf 11208417415)) (node (lf 118209782161559) (lf 50033618231379) (lf 3424627) (lf 118209782161559)) (node (lf 3825541159) (lf 57731273482279) (lf 128653330300956) (lf 3825541159)) (node (lf 2007229) (lf 134156727894194) (lf 13825065027) (lf 2007229))) (node (node (lf 112709673787531) (lf 11953940565911115726914) (lf 3506491) (lf 112709673787531)) (node (lf 6107127827) (lf 1540282755446259734) (lf 3408255) (lf 6107127827)) (node (lf 4094009387) (lf 131957033582792) (lf 102266258800686) (lf 4094009387)) (node (lf 66524816023607) (lf 13872528070710125199416) (lf 136353267253326) (lf 66524816023607))) (node (node (lf 97316511015053) (lf 860233) (lf 3277139) (lf 97316511015053)) (node (lf 12684861581) (lf 1558297154224275530) (lf 131951059927056) (lf 12684861581)) (node (lf 62125695688749) (lf 68726792478797) (lf 113261912113206) (lf 62125695688749)) (node (lf 1531963) (lf 8658067569) (lf 138553095848026) (lf 1531963))) (node (node (lf 14161436819) (lf 1679437) (lf 3309923) (lf 14161436819)) (node (lf 319523) (lf 778331) (lf 128653061865496) (lf 319523)) (node (lf 11289920813158002606098) (lf 1892559) (lf 128655343566906) (lf 11289920813158002606098)) (node (lf 1548349) (lf 3522823) (lf 136355683172466) (lf 1548349))))) (node (node (node (node (lf 1204363) (lf 68723839311917) (lf 3178789) (lf 1204363)) (node (lf 5838675991) (lf 1679501) (lf 3506535) (lf 5838675991)) (node (lf 1368103) (lf 63229100089443) (lf 10469269532) (lf 1368103)) (node (lf 16308986035) (lf 7584194665) (lf 12885450816) (lf 16308986035))) (node (node (lf 110511187435657) (lf 11806492703664571351088) (lf 3309875) (lf 110511187435657)) (node (lf 963870386017198214) (lf 102158438020455122562727954) (lf 3408249) (lf 963870386017198214)) (node (lf 32438747504683) (lf 128108608643239) (lf 11677319203) (lf 32438747504683)) (node (lf 1396146674501828646) (lf 68727597867123) (lf 16107044931) (lf 1396146674501828646))) (node (node (lf 43433863553039) (lf 56630151028807) (lf 3547567) (lf 43433863553039)) (node (lf 50031738707979) (lf 1761481) (lf 83572547584016) (lf 50031738707979)) (node (lf 25841409253391) (lf 58830516477995) (lf 119858445107246) (lf 25841409253391)) (node (lf 66524816023577) (lf 68727329366077) (lf 128657222615126) (lf 66524816023577))) (node (node (lf 96766755176584) (lf 1663051) (lf 3539287) (lf 96766755176584)) (node (lf 6375563279) (lf 120410617757850) (lf 10200834072) (lf 6375563279)) (node (lf 62126769446953) (lf 139104396091627) (lf 131953610063926) (lf 62126769446953)) (node (lf 1414163272303001642) (lf 3162371) (lf 131956831289446) (lf 1414163272303001642)))) (node (node (node (lf 2617368583) (lf 106115557187741) (lf 3326245) (lf 2617368583)) (node (lf 5838659603) (lf 12322848423038629232654) (lf 3457387) (lf 5838659603)) (node (lf 30239724199943) (lf 133606435250403) (lf 105563585773596) (lf 30239724199943)) (node (lf 1515699) (lf 64329148424243) (lf 12885729344) (lf 1515699))) (node (node (lf 2885804043) (lf 12953551032) (lf 3506487) (lf 2885804043)) (node (lf 828746454143238280) (lf 119861130453138) (lf 3219847) (lf 828746454143238280)) (node (lf 58827026554891) (lf 66528037642343) (lf 14362001443) (lf 58827026554891)) (node (lf 101167352135846) (lf 139104933028083) (lf 117661569302606) (lf 101167352135846))) (node (node (lf 5301723143) (lf 56630151012359) (lf 3293509) (lf 5301723143)) (node (lf 120409073868939) (lf 2040009) (lf 105562780467216) (lf 120409073868939)) (node (lf 1360112928808026126) (lf 1630361895557480490) (lf 131953073193006) (lf 1360112928808026126)) (node (lf 12953526455) (lf 1711438235534458940) (lf 138552827412566) (lf 12953526455))) (node (node (lf 3422773267) (lf 50033081278475) (lf 3473755) (lf 3422773267)) (node (lf 237585) (lf 16980336797) (lf 105563317338136) (lf 237585)) (node (lf 132503030849681) (lf 1974507) (lf 105565599039546) (lf 132503030849681)) (node (lf 103916399648939) (lf 3350935) (lf 131957099724906) (lf 103916399648939)))) (node (node (node (lf 9597689991) (lf 12953559197) (lf 3408175) (lf 9597689991)) (node (lf 5838921751) (lf 7583948817) (lf 3457393) (lf 5838921751)) (node (lf 100617059360903) (lf 893029) (lf 119857237147676) (lf 100617059360903)) (node (lf 1515669) (lf 1666395090623021106) (lf 133053792796736) (lf 1515669))) (node (node (lf 13624500363) (lf 614467) (lf 3359035) (lf 13624500363)) (node (lf 50029725442059) (lf 47834326425623) (lf 3441021) (lf 50029725442059)) (node (lf 128655344124075) (lf 66528037642313) (lf 16107044899) (lf 128655344124075)) (node (lf 1515577) (lf 2039929) (lf 128656685744206) (lf 1515577))) (node (node (lf 113811198713999) (lf 1646665) (lf 3457359) (lf 113811198713999)) (node (lf 4093878299) (lf 1794139) (lf 9664503824) (lf 4093878299)) (node (lf 11745452199) (lf 1941613) (lf 102266795671606) (lf 11745452199)) (node (lf 12953526425) (lf 1056863) (lf 131956025983066) (lf 12953526425))) (node (node (lf 14161207443) (lf 113813212455051) (lf 3514795) (lf 14161207443)) (node (lf 532497) (lf 138553096503452) (lf 119856968712216) (lf 532497)) (node (lf 32439284424723) (lf 1925351) (lf 119859250413626) (lf 32439284424723)) (node (lf 103366643826842) (lf 3514795) (lf 133057014022256) (lf 103366643826842)))) (node (node (node (lf 13355901063) (lf 35738222010417) (lf 3522863) (lf 13355901063)) (node (lf 118209782145171) (lf 63227757764691) (lf 3506547) (lf 118209782145171)) (node (lf 3825606697) (lf 1612345848116297798) (lf 131951865233436) (lf 3825606697)) (node (lf 1499191) (lf 134156727763122) (lf 14362001475) (lf 1499191))) (node (node (lf 1171471) (lf 1679561) (lf 3522875) (lf 1171471)) (node (lf 3959644171) (lf 12617996332616565440534) (lf 3441023) (lf 3959644171)) (node (lf 7315234859) (lf 136355080093896) (lf 105564793733166) (lf 7315234859)) (node (lf 31339772715033) (lf 1693423836756607032) (lf 138552290541646) (lf 31339772715033))) (node (node (lf 97316511015049) (lf 1646791) (lf 3408215) (lf 97316511015049)) (node (lf 846763051944411276) (lf 1558297154224275482) (lf 133050571571216) (lf 846763051944411276)) (node (lf 35737416622121) (lf 68726792478765) (lf 117659958689846) (lf 35737416622121)) (node (lf 33539064487979) (lf 8658067521) (lf 16107044965) (lf 33539064487979))) (node (node (lf 7748434236364146507923) (lf 630859) (lf 3342691) (lf 7748434236364146507923)) (node (lf 352291) (lf 6376054863) (lf 131951596797976) (lf 352291)) (node (lf 11289920815357025861650) (lf 1892527) (lf 131953878499386) (lf 11289920815357025861650)) (node (lf 35738222026781) (lf 3408159) (lf 138554706460786) (lf 35738222026781))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180e07e81030641 0x1062240c4bb0901 0x181e24186058956 0x1112304c4bb0885) (w 0x2c40fb444587f2 0x183625584a88c17 0x125625484ab0929 0x1052166c2cd0481)) (q (w 0xcbc1dd44a98976 0x174c061857a8c1f 0xfec25c83d88c23 0x185625d84a48c27) (w 0x129230bc4bb0971 0xcbc307831f0902 0x186e25d84368c33 0x41422784750819))) (q (q (w 0xfd4242461d847a 0x1292310c3250c3f 0x188e1ec86178c2e 0x182420a46258c1e) (w 0x182630a8428882b 0x522202c3f90809 0x62c0fa46158222 0x18a626183d88c4f)) (q (w 0x108a315c12d0295 0x4140be8407095a 0x18b610082268847 0x18be0b083390711) (w 0x12561e084950711 0x18c61ed8359065e 0x112a305c1fd0c15 0x126422b444b8946)))) (q (q (q (w 0x116623b845888af 0x221f9c3f30859 0x11a2319c0c90196 0xfdc21e44698976) (w 0x18de25a84388c6b 0x12c231ac63508e1 0xfbc228446988d2 0x18ee25f83d88c73)) (q (w 0xb4431ec2f10481 0x19061fa841a8c7f 0x346069800701a1 0x34e2c483810a7d) (w 0x16ba321c3010b9d 0xc042c546458602 0x191618186448c8f 0x10ba324c4bb0851))) (q (q (w 0x12ac230464b87ee 0x193e1f984008c9b 0x106c328c4990981 0x194e0a6841b87b2) (w 0x173220fc3f9083d 0x19562c5855f037a 0x100a32bc4b50965 0xfdc20e465987ee)) (q (w 0x103a1fbc403029a 0x7d21f7c10507de 0x18dc2154403806a 0x196e0d681e9081f) (w 0x117c32ec4b508d5 0xf7c1ed85988cbf 0x198e1f185cc8cc3 0x19961f083e50b31))))) (q (q (q (q (w 0x13fa216c6050859 0x1512302c50507ba 0x6440d746678602 0xe20aac1550cd3) (w 0xe614182e901a2 0x1702334c1190cd1 0x165a335c30105fa 0x1552336c58d0546)) (q (w 0x176a104c5090412 0xcbc191466f85fa 0x19ce18085cc8ce3 0x19d62bd80b30a35) (w 0x7d2261c4770985 0x19e610686778302 0x19ee04c81890361 0x122a24bc3f5092d))) (q (q (w 0x19f6252848b8976 0x19fe102812d03d5 0x174a24ec4ab0939 0xf02340c5610222) (w 0x6540fb4683894a 0x10b40a74685831e 0x1a2625683e68d0f 0x1a2e0828001080e)) (q (w 0x126a346c129025e 0xf9c000449b896a 0x10a40d443e787d2 0xfa6252817507f6) (w 0xf02214c3a70729 0x105a304c1ab0c12 0x6f4281468f896a 0x4b42a941bb8376)))) (q (q (q (w 0x4440a746918b06 0xfe61fc843e8d27 0xc9221fc3a70799 0x186c25846958222) (w 0x1a661ab83ca8d2f 0xf02341c32f0d05 0x103c0f3469b865e 0x126624c848e8d3b)) (q (w 0x123234fc12d0699 0xfe40f346a1896a 0x1236347848c8d47 0x1a6a347c111034d) (w 0xd641e7469b87ae 0x1a9e0e185988d4b 0x120a354c2fd0b19 0xdf408d46ab8956))) (q (q (w 0x1abe17482408d5b 0x1ac600d80210521 0xb12359c2c70481 0xb3c120425384a6) (w 0x1acc17486a88d6b 0xc741a546478c8e 0x105c24783890292 0xfec1f883f50926)) (q (w 0x7ac21b84390876 0x4b41eb820506b2 0xfd617486b287e3 0xfee2c883070b25) (w 0x52a21bc4990699 0x46c0da44398c82 0x8cc0ca8230891f 0x112235bc1730d53)))))) (q (q (q (q (q (w 0x112611e80010d12 0x1a260c78191045d 0x1ae61bf837b0621 0xe7235dc1770d15) (w 0x1adc0c886bd8d72 0x135414b85d68d7f 0x1b0e0c581b48d83 0x9ee1bc828304f5)) (q (w 0x1512362c18b03f5 0x151a363c54305fe 0x22364c54505f2 0xb9a365c09f0142) (w 0x62c1d146cd8506 0x60e0c181b08d9f 0x1b461ec8617077d 0x197425e46d3874e))) (q (q (w 0x1b5e1ec82dd0dab 0x1b66134826f0891 0xd221b6c28506d9 0x112c22d46db86b2) (w 0x112214cc299047a 0xae4047844b853a 0xa94225445b857a 0x1b7616882408897)) (q (w 0x1b7e13680b505c1 0x1b860c9819d03e9 0x1b8e26380ef09c9 0x19c03180170055) (w 0xe4423b849e8057 0x64c1d146e588e2 0x6141ce46e78736 0x192e32584648dd3)))) (q (q (q (w 0x12f41ec46eb8352 0x1bbe25984b50ddb 0x130e1ec84c308c9 0x1bbc1e446f1857a) (w 0x12cc25a84bc8de7 0x1146228823c8967 0x1212378c0970de1 0x121618f83d90ca2)) (q (w 0x1192328c54f065e 0x12cc1e7446588ee 0xfe426244b387b2 0x1bde1ec81ed0deb) (w 0x1314218c4470861 0x70c37cc3d90352 0x81425946fb8116 0x1bfe10281e88dfb))) (q (q (w 0x46a380c4310359 0x1c0e0d781b1003a 0x1b9a260c4c107b1 0x188c1e04705861e) (w 0xc7a383c1c30c47 0x130c15c4709865e 0x1ba61d886e88e17 0xf74386c63d0aa9)) (q (w 0x1c4617485468e1f 0x116c36c80c105c1 0xaf4152829d012a 0x12f425a846b0572) (w 0xa5425f84ab08c2 0x9f42a485270a82 0xf642a5824b0a9e 0x1b1c120854f0e1e))))) (q (q (q (q (w 0xb242a283790a86 0xb8222dc2410e22 0xbc42aa44618186 0x113e227823c8e27) (w 0xf0238ac2fd07b1 0x185e0e187150c2e 0xc7c1d283050735 0x12ac25284830c1e)) (q (w 0xf8425c84bf0976 0x154c1f083d9065e 0x104238bc54b0a9e 0x72408a823d0c72) (w 0x183c1e083210756 0x12ec25584a50906 0x185c38a84b9097e 0xf842a485270a82))) (q (q (w 0x1b9c1828553065e 0xbec38b8247049e 0x13a4388854b0a9e 0x9f41bc85430596) (w 0x1212123c45b0482 0xbe41bc85430496 0x153c2a9832f07c2 0x116c37383050a96)) (q (w 0x90438882470a8a 0x11c2123c36f0e1a 0x33c173424f88ee 0x116e37a83d8819f) (w 0x152a238c6250a9d 0x11c42a544778ca2 0x116e22d81e888e3 0xb7a23bc24b08ed)))) (q (q (q (w 0x2e4241c3d90daa 0x12ae10781f6890b 0xb7a123c705048d 0x12d423584b9816a) (w 0xa6c235c3d9097a 0xbec12082f30a12 0x91c1bc85430a8e 0x12ee2388552896b)) (q (w 0x12f60d8801d035d 0x1514363824b0e15 0x91c14d84b50552 0x1c3c1bc85430a96) (w 0x183a25ac36f0a9e 0xc641d644bf87c2 0x9d611b8274875b 0x4c2139c23704e5))) (q (q (w 0x4040bf413181fe 0x5f6080817c82ff 0xa9a08ac0fd0229 0x40c18542a78472) (w 0xc2608183088617 0x18ba186c1030619 0xf8430c460f87c2 0x108e08084228c33)) (q (w 0xe2317c2290cd1 0x3fc346403985e6 0x194611b86d88c73 0x2225c2390895) (w 0xfb400043eb87d6 0x561fe80148003 0x4121f6c4070209 0x102c08243fd8812))))))) (q (q (q (q (q (q (w 0x4162068104880f 0xf6211ec44d0479 0x111c00a43d9898a 0x10262568478802b) (w 0x101a1fec4af07f9 0x124423d44078946 0x103624884528817 0xfaa11ec4910479)) (q (w 0x11d422743eb88ea 0x10462208410888f 0xc2a000c4410001 0x8ec184430b8476) (w 0xc3611d830c8613 0xc22185c3130615 0xc4c18643098626 0x11061ef862c861b))) (q (q (w 0xe20aac22902a9 0xc043784039850e 0x113e0ce86be889b 0x12d2229c1990361) (w 0x2e437f447586ee 0x11d4188839a88f3 0x87e10f83bc88f7 0x11e4248c2f30a11)) (q (w 0x1be2251c6ed0c6e 0x151a256c1c3010a 0x12b429d44af85fa 0x1c4a256c1750316) (w 0x12bc256853d0946 0x5d42a382cb09d2 0xc441ce807d055e 0x154c23d824108ea)))) (q (q (q (w 0x12b632e86ec8947 0x14ea25ac26d0dad 0x119415d808b091e 0x1403b807d0c52) (w 0x151436482af09d2 0x11ec14d82c905a6 0xf6c386447b8946 0xabc03e839c8947)) (q (w 0x128c2a982c9098b 0x11d4188847b0736 0x128e18886e688f7 0xcd430e462d88ea) (w 0xbf430946698666 0x142410283cd0962 0x4e2346c54705e6 0x7dc0fa86bf806a))) (q (q (w 0x123a364c19d0d8f 0x7ea247c00500ee 0x182c16f46d58272 0x1bb4258865d079a) (w 0x78c1a6460b8c26 0xe6423a86c88daf 0x15521ccc47b0c5a 0xe6429e863d0d1a)) (q (w 0xe6623d83a50482 0x9042a983db0e25 0xfac213462d8762 0x11ec31683988d1b) (w 0x21c15d43998d5e 0xdf42a1447b8986 0x1b6c24c84c08c5b 0xfba364c54d0a9e))))) (q (q (q (q (w 0x91422446d9840e 0x12b436f46f1849a 0x1bfe03b82ae8deb 0x1242382c6bf03ed) (w 0xf3a248c54d0dea 0x6dc32b822f03fa 0x14ec04586f90dda 0x90237ac1750316)) (q (w 0xe6431684750922 0x12460eb822e88eb 0x1242316c29b073d 0x914225470b842e) (w 0x153c1ac84b2848b 0x11d438844b38a9a 0x4e436244758482 0x11d417484ae8d8b))) (q (q (w 0xdc42a744758482 0xe6623a83990e1e 0xb7a23ac6ef0799 0x6dc117470f88d2) (w 0x11ae151846a8e23 0xc7c16e824f090d 0xf32243c26d0496 0x1c3e10280b90e1e)) (q (w 0xb7a23ac20508e9 0x11e61e68479071e 0xe52389c38f0799 0x1bb4305849b02ea) (w 0x11ee23d84e88c17 0xae41a4849908c5 0xa8c136824b060e 0x12fc33e86da88c7)))) (q (q (q (w 0x11c225fc3a7060e 0x187233ec3a706ee 0x8ca38ac36506c6 0x7f4117417382e6) (w 0x11e605c84788e2f 0x1b7a03ec07d091d 0x123e376854d0cba 0xb7238cc49d08d9)) (q (w 0x56411846e58dca 0x1c3c305853c8e37 0x182e1798509074e 0x71c1e687170a7d) (w 0x1bb43698657036e 0x151416584e9074e 0x1544120860b0546 0x151c38685530732))) (q (q (w 0x1c361ac83c88c17 0xa3a387c1710461 0x1c7612682bd001a 0xe721d6c3ad0775) (w 0x1b4153471f8766 0x8f2036c2b9057a 0xa6c22e824704ae 0x15042a482b900da)) (q (w 0xa6c1cd406d8aa2 0x5c411942478576 0x11761d3870c854f 0x1c360fd819103f1) (w 0xe9c17684750a11 0x11d62aa85510aa6 0xe5416f81e10799 0x1bb424e865d0cae)))))) (q (q (q (q (q (w 0x11d42a382a30c76 0x15542a883a70a8a 0x11020f0c53d0aa6 0x79a23ac167038a) (w 0xe7418f81750686 0x152c188824b066a 0xeac22883ef06e2 0xf341af835d074a)) (q (w 0xfe43558657079e 0x15341ec863b0dda 0x149c2a0854906de 0xe6412b85450aa6) (w 0x7841768509040a 0x152a1a1c53d0aaa 0xc341bb835d88ee 0xd8c1d5844708fa))) (q (q (w 0x1bb432b83cf079a 0xd0c2a784b30682 0x15241768509040a 0x15142aa85530a82) (w 0xe6412b838d0a7a 0x114c1ce434383c2 0xa6c1b884a288a7 0x7841a18547096a)) (q (w 0xae223bc36f0a9a 0xc14251c6e70536 0xddc2a5835d0496 0x19340f085450aa6) (w 0xb820f0c4770c76 0x12cc13683590dae 0x14f42aa81e10a9a 0x1a8432e83430a8e)))) (q (q (q (w 0x78623b854f0dda 0xd0e11781b70da1 0xf340fe82090a7e 0x154c2a883a705da) (w 0x82637686570aaa 0x8242a382a30969 0x15442a2836f0a9a 0x11de12582b88413)) (q (w 0x152c188824b0945 0x18ec326854506e2 0x1532104c20906de 0x15542a7845d0cfa) (w 0x8242a886ed0cae 0x3ec28444a38aa6 0xd0c0fe83cc8a7b 0x1b1a1a1c6ed0cae))) (q (q (w 0x12cc1ac81fd0dea 0x1b2259c54f0a9a 0xddc2a5824b0526 0x14fc1a183ab0966) (w 0x154c16884e90a7a 0x19340f085450aaa 0xe34104854f0c76 0xbb416b84a30732)) (q (w 0x1b24204830a80db 0x1534103826d07da 0x152c38a8377079e 0x1b4419783390756) (w 0xb4427481c70782 0x154c29385410a92 0x195c31d860d0aaa 0x95c1c6854f0dda))))) (q (q (q (q (w 0x152a103c53f0732 0x13a419784b306ee 0x18342a782d10782 0x8bc0db83990c76) (w 0x15542a98207041e 0xbdc10481e10a8a 0x151c2518399047e 0x59c113406d80da)) (q (w 0xf341d58715038a 0xb1c3054167879e 0xb1c036824105d2 0xb1c2a2406d80da) (w 0xbac284854708d6 0x1544036863d05ea 0x14241b7848e838b 0x1b4175854705ea))) (q (q (w 0x224208811483c3 0xaf423f81c90386 0x92c18683c10646 0xddc2a5835d065e) (w 0x7141c685530682 0x18ec30686ab0c9a 0x2dc22540898a9e 0x12d438e82e10526)) (q (w 0x13a4044854d04da 0x115c16382d10a8a 0x1bb4260864d0cba 0x95c29385490c76) (w 0xbac2a382f50a12 0x153c03681c50732 0x62c0d7406d83c2 0x6d40c781b28113)))) (q (q (q (w 0x4560ed822e816f 0x71631d849d0721 0x151c0e4c2e90d69 0xa8c23b41db80da) (w 0xa8c169847a83c3 0x1b4103c2c90a8a 0x7820edc1db0aa2 0x62c0fb42098986)) (q (w 0xd76262839a8687 0xe62208c18b0e05 0x1b40ed846b859e 0x76e102847880db) (w 0xc8223bc0e105bd 0x8ba086c335021a 0xa0c120447983aa 0x123e1d2835c88f7))) (q (q (w 0x18a41d28465048d 0x17c014424788e2 0x17e232849e8053 0xebe1d283af0975) (w 0xae224fc2a30575 0xe9c23844a38546 0x12ee30986828967 0x1122261c63503d5)) (q (w 0x4c12483a90106 0xa8c25183910576 0xb24169854509d2 0x9ac29385410a92) (w 0x1b24232849d04e2 0x154418386290c76 0xde42a6837d0a96 0x1554036854306e6)))))))) (q (q (q (q (q (q (q (w 0x153a041c54708d6 0x1bb432b837308ba 0xde42a680830aa6 0x9c62aa806d0a86) (w 0xdcc163848f08e1 0x150c1bc837d0622 0xe64041855300da 0x154a041c2710aa2)) (q (w 0x154404181c90966 0x150c1b9855506fa 0x21c123408380da 0xb442a9854509d2) (w 0xdf418882cf058e 0x1b42a1837906e6 0x18f4041c0830732 0x9c60ba81ae848f))) (q (q (w 0xa8c0e183970a76 0xb1c168854509d2 0xf0408381b7048e 0x1834183832f0642) (w 0x15342a586ab093a 0x154c1bc837d0c76 0x1b42a1854f040e 0x18f2103c5470aa2)) (q (w 0xdcc1034247859e 0xd72103c06d0a86 0xde41be8311075e 0x20c0368543058e) (w 0x150c1b982070732 0x1b604182eb00da 0x1b92041c3b307a9 0xa8c2318307078a)))) (q (q (q (w 0xb241cc85450aa2 0x9b41ed8553059e 0xdc41b7854b0a9a 0x81e03683dd0a9e) (w 0xebe10382470aa9 0xa8c24383b90dc9 0xd721dcc26d060e 0xee42a883c58766)) (q (w 0xc4431e82c70a8a 0xdc41b7854b0a9a 0xebc2a983e10a9e 0x150c03682070aaa) (w 0xfe40f542078a8e 0xee61b9854e875f 0x1b42aa820707ba 0xf841dc4449848e))) (q (q (w 0x81c03684490aa6 0xf6c0e48552840f 0xee417585548773 0x8ba036c20700da) (w 0xee60ec82078432 0x8ba224c217045d 0x76411744638332 0x11c60ce83c288d7)) (q (w 0xb7a243c3ab0e29 0x1dc004448f8172 0x4cc0fc44b3803a 0x14260e3856a898b) (w 0x1c52293c205079d 0x229dc3370672 0xfaa29ec0bb017e 0x90229fc0bd0182))))) (q (q (q (q (w 0x57c082454385e6 0x3340fc415f82b6 0x151e0c381f483f3 0xaa2a4c2f30db9) (w 0x1a92015c06704ca 0x996102867f0d2e 0xe4a2a5c1070299 0x1d4004454d82f2)) (q (w 0x154e1af83ca8a9f 0xd322aac1330e19 0x2da246c14b091a 0x5e41ca40b78236) (w 0x182e20f8148872b 0x52231ac179034d 0xc4c345467d882a 0x19240d346838476))) (q (q (w 0xac406746978886 0x79c0838270819f 0x9c620f83f90292 0x133212ac25f04a9) (w 0x134212fc573052e 0x53a021c0510086 0x44432942b18836 0x1b2604b82ba8ca7)) (q (w 0x1b236bc2c906b9 0x72436b468f8d1e 0x1a8e35183d88daf 0x165a372c0510b11) (w 0xe7237ac4df02d6 0x92c2c547158332 0x6540fa47218b22 0x97c2bf4723831e)))) (q (q (q (w 0xfbc23f830a84bf 0x1c9e17986b28e4b 0x9e617386cd04f1 0xc42366c1170369) (w 0x1572394c36f06e2 0xc1c2b1472b8496 0x1cbe106822e8e5b 0x9a613782690895)) (q (w 0x4d41b5c28506d5 0x1cc60cc872307aa 0x1cce1068723045d 0x147a316c3a50c59) (w 0xbda39ac4c9052e 0xdac1ea423f847e 0x1cde108823086d7 0x1cc61068731045d))) (q (q (w 0xcf234bc697044d 0xe2239cc3c304c2 0x1cf60b1873b865e 0xcfe1c58371067d) (w 0x7aa39fc26d05c1 0x12a430d814b005a 0x4b41a5402d825a 0x1d060ea81ae8953)) (q (w 0x188618386210981 0xe5a3a1c26d0be9 0x17e151849f00be 0x1182161c2c30dfd) (w 0xf6c21f446185fa 0x1a961ee86a4887f 0x127a364c3010d91 0x284366449f85f2)))))) (q (q (q (q (q (w 0x1b7e17d86de8d9b 0x78225cc2fd0971 0x40c34141e185f6 0x1bfe1f0873c8d07) (w 0x992104c2fb0411 0xf84312426587ba 0x1b4e1ed86d28c4b 0x14ea17fc2ff0e39)) (q (w 0xc5c243453b862a 0x19a618a8668890f 0x2960528005014d 0x1172053c2f90945) (w 0xbec25a445d87c2 0x12d61ed86168947 0xc3230bc3070641 0x92c2f6471d88fe))) (q (q (w 0x46439c473d8b7e 0xff421981ca8e73 0x17b419786008397 0x10ce195839c87fb) (w 0x1d162f4832f0bf9 0x173a3a3c26d05c5 0xd3a3a4c5cb074e 0x1cc0fb474b84da)) (q (w 0x83438286788e9b 0x1c1604e81b08cf3 0xe423a7c18b0e29 0x82c08243918546) (w 0x17ec1d385f68ea3 0x5460a8822c8ea7 0xe8a3aac3070e11 0xaa41cd475780f6)))) (q (q (q (w 0xe6e03981fa8553 0x62c044801d0361 0x1d6e0c481f48eb3 0x10fa3aec09f0361) (w 0xf32377c3db0dde 0x93c25882df0c5a 0x1822316c6290c26 0x6a2304c1c30116)) (q (w 0xc0427a475f82f2 0xbf427b476187ea 0x105411347618ec2 0x4442ae44158296) (w 0x2cc28b47638b6a 0x1d9e059851c8ecb 0x13d23b2c0c30ec9 0x15923b4c097010a))) (q (q (w 0x157a3b5c557025a 0x1db63b484eb010e 0x1302305c60b07b1 0x25c0d5476f87ba) (w 0x19f633e82268ee3 0x1a43b9c1770359 0xc6408e81048eeb 0x1de602483ea8eef)) (q (w 0x18d21cac2a30729 0x129421883bd063a 0x179218ec61307b2 0x53431585650222) (w 0x17d422085928ef7 0xf941f185f88efb 0x1e061ac84a88eff 0x8c23c1c0f509f5))))) (q (q (q (q (w 0x62c1cf478582d6 0x1ae41aa81388f0f 0x130e26182e08f13 0xfba392c3a70e49) (w 0xf1c1c4478b8382 0x1d242a643bd877a 0x12641a5454d8b96 0x1e3605f83e68697)) (q (w 0x1dba3c7c0b30a29 0xf623c8c3590696 0xe9436843af875e 0x152428a4793873a) (w 0x1e5607a84f501e2 0xabc1d147978b16 0xf3c1a282e08f33 0x1e6e1768514868b))) (q (q (w 0x654119479d8166 0x13d438585148f3f 0x5ac26980f301de 0x30c3ce85c08f43) (w 0x1e5c3d086a88f3b 0x1e8e04983e68f43 0x19aa3d2c18f045d 0xbac33547a785da)) (q (w 0x1eae0bc845a8f53 0x17223d6c0ed0a29 0x1ec62e287af86e2 0x10c40bb877508b5) (w 0xc34086477587b2 0xf9c1f583ed08fa 0xa1c015838a8f67 0x1a740d3402b850a)))) (q (q (q (w 0x1ed60e0868a8d3b 0x79407580930f65 0x69c04987b483cb 0x4443ba81e5035a) (w 0xf6421886290cb2 0x49c095863b0d56 0x1c6e38d814883cb 0x1ece0e08109034d)) (q (w 0x1c6e0fe812d0e35 0x1ed605d81770ded 0x6b238dc1090e35 0x1a0a3dbc14f01ca) (w 0x80c3db810f0212 0x1ed437b81e7017e 0xf641fc8431083e 0x2340498682817f))) (q (q (w 0x44418e81ad0382 0x7060bc83d90862 0x1e2c1f781090c69 0xd040e0830908fe) (w 0xf64218852f0b86 0x5e405f81270256 0x70609685c6817f 0xfb418681210641)) (q (w 0x13400083e708fe 0x4440a4814f0092 0x53c0d280ea8243 0xfb405d878c834b) (w 0x1edc101810f0212 0x10c420f86f703ce 0x191218ec3d907f2 0x18dc376868386f2))))))) (q (q (q (q (q (q (w 0x1e362e785cd07b6 0x171c35283730b91 0x12c437686450f1a 0x1e740f5861b0c6e) (w 0x173c2e683db0aea 0x1ede38a822e8f1b 0xd0409085c5061e 0x151429785c30b3e)) (q (w 0x1e3410181fd071a 0xf6420f855f0f6a 0x1bdc0ba863b0d56 0x1e842e785cd07b6) (w 0x4862ba87970f3a 0x124026871b0d75 0x107c09085c7034a 0x18a41ec86f70cb2))) (q (q (w 0x157c29785c30b3e 0xf6c3ce87a10a8a 0x173c3c682030b9a 0x14543d387970aea) (w 0x173c2ba878d040a 0x68c18787928243 0x167c0f280eb0b8a 0x171c1c6852f0b86)) (q (w 0x5d43148659025a 0x16ba0d1c3db08b6 0x68c0d2c05106f2 0x4b42e3879d0abe) (w 0x79604687a28347 0x79407581470359 0x68c0ef87b307da 0x18a41ec86590862)))) (q (q (q (w 0x157c29785c30b3e 0x49c09583db0f3a 0x48409685c70d06 0x1e842e785450b9a) (w 0x4443d841218aea 0x16ba0f2c14f0347 0x79438dc05106e6 0x190437683dd0b92)) (q (w 0x1db23c6c43b0c6e 0x19643c9c0eb05a6 0x1ad23d3c41d0f47 0x81428a87b185e6) (w 0x1e742af878d03d6 0x1ed60e4866a8f1b 0x42435d478d8f1a 0x1ee6093812b021e))) (q (q (w 0x1ee40a681590d51 0x157c29785c30b3e 0x7a43d1843c8f77 0x1e9c3dd443d8f3a) (w 0x1db221ec79d087a 0xf740d14115822a 0x19641f98629035a 0x77c08a80eb0802)) (q (w 0x1e742af843d03fa 0x173c3cb81210f1a 0x1a0c3d085450aea 0x1e3409685c7034a) (w 0x1e842e785450242 0x12c421f41218aea 0x68e0bc81e70c36 0x68e0d182050f35))))) (q (q (q (q (w 0x19aa0efc2e90db9 0x167c1ed831d0346 0x5e42e7852f0b86 0x19040f241a38b96) (w 0x7b438d855f0876 0x157c0bc85c90f3a 0xf743da831c83cb 0x167c0d185cd03ca)) (q (w 0x5e42e7852f0b86 0x15320d1c55f0b96 0x172c31d80bf093a 0x1a0c3a485cf07b6) (w 0x454388875e817f 0xfcc0f481fd0abe 0x1e4c1ff84010c6e 0x6942e581790f3a))) (q (q (w 0x171c2af80bf0b9a 0x1ed42a281a3025a 0x4b42e380bf0b9a 0x157c2ba81210346) (w 0x2fe3cb87a10a8a 0x43208ac12d0d45 0x5dc35d80010e3a 0x4861b785c8821b)) (q (w 0xbbc2e041a382c6 0x86c3c741a5818e 0x3940d581b7045a 0x7ac0a4814f02b2) (w 0x48210dc11103cb 0x4c1918121865e 0xc3409083208027 0x4c0d5878b08fe)))) (q (q (q (w 0x86c0958127021a 0x14bc2e1859f0b8e 0x4b40f241218222 0x49c009868a83cb) (w 0x79c3d981ad0256 0x44429785c30b3e 0x86c0bc81208437 0x10c435581e50b8e)) (q (w 0x18ec3ba8637083e 0x48608886ed07b2 0xc2c254835b0f5d 0x6941f586bb08fa) (w 0xddc0f585c70f1e 0x170c2cf81770f72 0x43c2e2838d0a5e 0xd9c04141a58212))) (q (q (w 0x1343bc41e58432 0xbbe185847d0437 0x120408680130355 0x110c09581270c92) (w 0x171c0d182270cfa 0xf8c29785c30b3e 0x167c10d40138222 0x3840d5410d8a5e)) (q (w 0x106431b83f303d6 0x57c0868693082e 0x5dc009812d0cfa 0x4441f1852f0b86) (w 0x1a740d181c08027 0x5e4009410d8d2e 0x4e08883e3021a 0x57e0ff82f50a29)))))) (q (q (q (q (q (w 0x58c3d740138026 0x171c096867d0383 0x4c2e283e306ee 0x2fc2e6858b0caa) (w 0x15d42af87a10a8a 0xb64146827283ff 0xc2c254834f06c2 0xfac000847d08aa)) (q (w 0xb430981eb0d76 0x1054221861b0916 0x7040bb8179044e 0x4243dc83770b8e) (w 0x170c2cf81ff021e 0x4c2e283e30a5e 0x2fc2e6858b0caa 0x15d42af87a10a8a))) (q (q (w 0x4ac093868a805b 0x6a40f481e700d2 0x89c22186490c36 0x170c2cf85c70346) (w 0x434084810f0a5e 0x704113406987c6 0x4b40f3861b0886 0x17141f1802d00d2)) (q (w 0x17342c586550026 0x157c3d08545017e 0x15d42c5815f0aea 0x1e740f54013817e) (w 0x6aa016c4170c6e 0x18dc21881eb01ca 0x1712034c6ed07b2 0xc3c38f40e586ee)))) (q (q (q (w 0x157c2e581210b8a 0x5e40ba85c70f52 0x103c0d541098abe 0x1a407380e903d6) (w 0x1a6096802d029e 0x1bb431b86a10349 0x1ea408881790b96 0x1a62af810900d2)) (q (w 0x4b4016871b029d 0x4441b885c4805b 0x17240f285c7005a 0x5e42e5806907c2) (w 0x18fc3b6402d8abe 0x13d417a87ac80d3 0x173401681fd0922 0xb410c8710805b))) (q (q (w 0x2fc3d085450aea 0x864248402d8026 0x1a603481a881cf 0x4ac09387b30d15) (w 0x1bdc2188093011a 0x171a049c3d90df2 0x18dc0f6812d06de 0x3a4215806881d3)) (q (w 0x1ea404983e10b92 0x14bc2e1859f0f3a 0x1a62a285cd0abe 0x17340e180e709e9) (w 0x15d4009802d00d2 0x4e05f87a10abe 0x4e0098247017d 0xf52016c12d03cd))))) (q (q (q (q (w 0xe5a034c199032a 0x1e3c2ba4093860e 0x3a61da836a817f 0x4260c88195035d) (w 0xf8c197821f0e75 0x486136869e821b 0x53e00981cf0f2d 0x1c0a0afc7970892)) (q (w 0x68e0ea833b02da 0x53e3cb814f040d 0x5fa0d2c1bd0a15 0x706080806f0d1a) (w 0x5fe223842702fd 0x13aa0f2c24b0d29 0x13ba0ffc1bb0a12 0x17ca0ddc1bb0d4e))) (q (q (w 0x175a10fc5f906ce 0x116a139c51f016a 0x2e4289428d82ea 0xc541dd42d98b62) (w 0x6dc0d943238632 0x78c0a5433b820e 0xd8634885f286b7 0xc921cbc6870359)) (q (w 0x61c0fb43d58496 0x16dc1ac85b887ff 0x6960d285228803 0x174429885a10c39) (w 0x10561d883c2881f 0x109e1518477093d 0x16da215c1110c2d 0x1c5c1e6443b80a2)))) (q (q (q (w 0x17d41dc85f2887b 0x11de028876288ab 0xe72240c21906d5 0x2cc33f448b833a) (w 0x142610684908953 0x22297c0510ae5 0x12f60d884bd0132 0x1492298c1cf045d)) (q (w 0x1536282854581da 0x1b0a200c4010b7d 0x30c2ee40198032 0x1b4c2fb46178b0a) (w 0x4b42fa461b8bf6 0x60433c461d8b0a 0x186e30d85f88cab 0x19e628680b50aed))) (q (q (w 0x1c0a0c1c0990305 0xd64379467d8322 0x1a0e35285d68cff 0x145c28e81210a25) (w 0x1a2e07e87768d0f 0x1c9203ac0750e99 0xbe4213468d8206 0x59e1f28166884f)) (q (w 0x1a3217dc2fb0e7d 0xbe402f468d8632 0x17e43a983be80bf 0xd461a8831085f3) (w 0x12aa103c1cf040d 0x73c39744ab819a 0x1a4e11f82d48d23 0x7f42e786ef0b99))))))))) (q (q (q (q (q (q (q (q (w 0x1a5e05c85248d2b 0x176c2c182a30909 0x1a760fe86ee890b 0xff2242c4850a45) (w 0x140a1fec6230da6 0x3cc27b469f81e6 0x3b429046a389aa 0x3cc26446a78a02)) (q (w 0x138c07785248d77 0x137c07785208e23 0x1c6e07984de8e2f 0x1c7e29882170d25) (w 0x1bbc2c2848f0a49 0x1bbc2ee47258546 0x197438581fd0e4a 0x152424247258dda))) (q (q (w 0x74c11786950e4a 0x9d2242c6910e3e 0x1094206823d052a 0xa74038836302fa) (w 0x148425c852705c2 0x116c096812b0a92 0x17dc2ec80c3075e 0x17842e585810bfe)) (q (w 0x8bc0fe84850b52 0x1c7c0e98691033e 0x1bb432e86130962 0x4ae076851e80e3) (w 0x15120bec20f03f1 0x14c434e8505042e 0x3b410b8522833f 0x67e0cf85030a62)))) (q (q (q (w 0x140407682ed0a41 0x1c20cfc071033e 0x1aea038c19f03be 0x85c0cfc6e301da) (w 0x1aa4298807102e2 0x1c44377871683f3 0x74c11781fd054e 0x7e4385807103f2)) (q (w 0x85c0778522847b 0xa9c117823d09c2 0x1c603881f903a6 0x42438183290785) (w 0x11e40a18191033a 0xf0a038c07103aa 0x7540c8819d0346 0x127c12585d28347))) (q (q (w 0x3cc27f41f9857a 0x1c61038070847b 0x67408484330e05 0x1c42988229030a) (w 0x3b427640718286 0x1c603886a884eb 0x1d12194c1890011 0x1a9a1b1c62307fa)) (q (w 0xff6312854d074e 0x1036038837500d9 0x146a212c62f0a61 0x4ac1fe848581da) (w 0x1b4212816b0dc6 0x3e427043fd80e2 0x5ac1fe85230a06 0x8bc10b807100da))))) (q (q (q (q (w 0x55411740f9839e 0x1c403681d302ab 0xd8c30d40f981f2 0x3e607c86a883a7) (w 0x1b41b1c16d0d51 0x3e603880f907fb 0x8c432b81fd0d49 0x18c41e08159094e)) (q (w 0x73c2244425865e 0x8bc0b5844e8c37 0x3e4038806d0466 0x4ac27f4071839e) (w 0x1c6206807081f3 0x4ae28180ed0a45 0x8cc0aa867d045d 0x4b41384155839e))) (q (q (w 0x1036076850484e3 0x53213ac2750a19 0xf6420f82710876 0xddc036837d04ea) (w 0x42408381910e0a 0x8cc0fe81590e5e 0x73c0aa8071045e 0x1c630d815506fe)) (q (w 0x14842c084a90be1 0x9c60ac854a82ab 0x9d638781710f3d 0x3b4286443b833e) (w 0x12a61038070889f 0x7da2a5c11b0d85 0x1d1c2c445f18652 0x24a317c5930b1a)))) (q (q (q (w 0x18842c940938546 0xe8a318c5910b2e 0xefa03ec18d00fa 0x13142f84695838e) (w 0x17c63908588898b 0x1d2a03cc0790ead 0x171a34ec589060e 0x99428a45c78602)) (q (w 0xc0405f85750b92 0x2fe17582ed0c86 0x99617e83030b61 0x171c3338373017d) (w 0x19141c0864506f2 0x19141c086548607 0xc043ca43038606 0x1d62181c3030c8e))) (q (q (w 0xde418145758e9e 0x3d427943038c8a 0xc0e1fa83028cab 0x19aa172c2e50521) (w 0x1d941f846bb8606 0x145c2ee84d502ca 0xbf42eb85d50aee 0xfc617e85d282cb)) (q (w 0x1aec05081850369 0x1c1617e85dc8dc7 0xc371827b0d61 0x1412982b30606) (w 0x1aec050830304ca 0x94c0ef80a284a7 0x1f6188838100fa 0x94c333854b017d)))))) (q (q (q (q (q (w 0x191403e85c70702 0x1f61fa864506f2 0x1b9a05fc2fd0bad 0xde4132427b8586) (w 0x1f413d42b38622 0x19ba13dc07d0566 0xe9418282430c32 0xe7c1d182c50592)) (q (w 0x592155c18d0556 0x152c31e84af05e6 0xb04148838100a6 0x24163824104ee) (w 0x9ec1f880bf0556 0x596129807d0cd6 0xde40b281850745 0x1f4132807d0566))) (q (q (w 0x172425f85ca80fb 0xbac32183010b8a 0x1cc03b82e704ce 0x1b7435a80a30ce6) (w 0x1712039c66b05d2 0xc042e441658602 0x33e00380ce84ef 0x94c1c08073016d)) (q (w 0xde42e3807d0c8a 0x18341dd40738c8a 0x2de19783d7096e 0x1762129c3f500e5) (w 0xbf42ea427b85fa 0xe9c05b845c8557 0xace163863c816f 0x2dc38242c180e6)))) (q (q (q (w 0x2fc1f8866f0582 0x94c155807d04f6 0x9941bc80730592 0x1914039c37304a6) (w 0x1f41fa826480fb 0x992039c37d00e6 0x157a039c0730606 0x1d2203ec0730602)) (q (w 0xbf42b040b78602 0xdcc13b425380e6 0x129c32b83c906b2 0xde40e185c7077e) (w 0x1f41eb86dd0ec2 0xba432282eb0c86 0xbac05b827b87ea 0x1ad433940b787ea))) (q (q (w 0x2de1fa82e9016e 0xba40e186dd0ec1 0xe72160c3f500fa 0x594188869b07d2) (w 0xe941b9827706fa 0x1b7413d876d06f2 0xba4322807d00e6 0xfd433982c1016e)) (q (w 0x992039c2e90d6a 0x191a03ec07306e6 0x70c24a842502c6 0xf5c1ac82cb0ec2) (w 0x2fc19782530cd6 0x1c1205bc0730cde 0xfc425780b70566 0x99403e837d0702))))) (q (q (q (q (w 0xde403982ab0cd6 0x19ac164807304ca 0x1f6309807380e6 0x17ea05bc1bb0ab1) (w 0x177205fc3e107b6 0x5962fa85bf05f6 0x17520ddc6970bb9 0x70c27e42538d06)) (q (w 0xf6c1ee85f884cb 0x3dc07884c884ef 0x1cc06182de84f7 0xb0602284e28557) (w 0x11aa161c0730c51 0x1cc25642c5842e 0x143c07684ee85cf 0xc0607a84e485fb))) (q (q (w 0x4b41ed8205075d 0x16fc2de851305b2 0x130a181c0730b6e 0xf2603980b9040a) (w 0x148c27287070a15 0x9b41e443d780e6 0x145c1ac86fc8793 0xfa603982770bae)) (q (w 0xd3417d81e30d49 0x184c24c824f0962 0xd641ee876f0c52 0x18b20f1c26d00e6) (w 0x804146c073051a 0x444158434d8186 0x78c28e42b180e6 0x2e414641e38a3e)))) (q (q (q (w 0x11a417d428d840a 0x2fc30043f18d4a 0x163407d8516884b 0xa34287446989ee) (w 0x3c418044958cc2 0x19841a684948603 0x1c9c16584690592 0x9dc14681e2869b)) (q (w 0xdc41f441e386e2 0xddc18181e30baa 0x1cc1bf806d0592 0x144c1ed828c83c7) (w 0x1a1a181c5b10b7a 0x19a4036851d06be 0x147c1d5837506de 0x12940e1832f077e))) (q (q (w 0x139428583d70d42 0x148c28d85070a22 0x12a414686ed0c26 0xf242f943d780e6) (w 0xdd41b783610a46 0x7741eb827707b6 0xd7c2ea43038606 0xccc2eb840f06de)) (q (w 0xf0425d83ab066a 0x12940e18527079a 0x1bb430985610cae 0x174c1ed82050952) (w 0xc0c2ed84f70a2e 0x1c9c35981e304fa 0x1cc16482cb069a 0xc0e13686da83c7))))))) (q (q (q (q (q (q (w 0x1eda07dc0fb0a49 0x7b418281fd02ea 0x1b430e834f03d6 0x17d40dd81dd06ea) (w 0x2fc37641dd80e6 0x19741fc849903ba 0x594136847308de 0x18042ee85bf0bea)) (q (w 0x15b20eec0730376 0x17ec25484bb0386 0xddc1b785ed017e 0x141407d859b03ba) (w 0xb2416587270c02 0x16f20eec07303c6 0x16320f1c58907c6 0x16520f6c5db07c6))) (q (q (w 0x89a19ac6650efe 0xf842f7434d82c6 0xf842eb43d78be6 0xf842f343e98bb6) (w 0xacc0ee44698bd6 0x18041f1859a83bb 0xc0417e44738cc2 0x144c251851c85fb)) (q (w 0x1494078859a892b 0x12b616582fc894f 0x1bb432e84b90929 0x5c40cf449580e6) (w 0xbdc14282cb067e 0x1092257c4ad047e 0x3b4279442584ee 0x3b428e44b78a26)))) (q (q (q (w 0x3e425b830309fa 0x12fe03986ed0d42 0x16fc29286df0be9 0x1b9c18284be8987) (w 0x197426184950536 0xb2c03984250dda 0xa542074305895e 0xeac30782530416)) (q (w 0x19fc13e84930962 0xe6417b83590c26 0x8fc1b8837f0bae 0x176c1ed85d50a2e) (w 0xcfa105c0730bba 0xe64028865302b2 0xf6c038856106ea 0xa142e985dd0bb6))) (q (q (w 0xc142d8820b05ee 0x103e039823f095a 0x94c26a81fd0f09 0xe0c30984b1052e) (w 0xf6c105840f0bae 0xc142d885dd0bb6 0x13b2105c073095a 0x94e28680ed0596)) (q (w 0xccc03583ab02fd 0x188c34786d10356 0x179c2b381c30222 0x17e42ef85a709fe) (w 0x5fe03983d90862 0x121c2238751079d 0x146c19b83390756 0x188c36885a30a66))))) (q (q (q (q (w 0x129419184b10976 0x1cba14bc0730c26 0xe340bf8297036e 0xb2c095854d06f6) (w 0x8fc1cc827d03ba 0x109403882f706f6 0xdbc0ee825300e6 0x4ae1058377095a)) (q (w 0x144a0bfc0ed09ed 0x12e428e41dd8972 0x1cc16e81dd04da 0x4ae164812a8417) (w 0x132a11fc0510561 0x1562129c4d90222 0xa5e37285910562 0x4aa17bc0730835))) (q (q (w 0x4442b3412b8e4e 0x8fc2b343058bce 0xacc095423f8bce 0xcce039863a8257) (w 0x16321ccc0f10ab1 0x120a207c51701e2 0xd4313441b80e6 0x27c00440358686)) (q (w 0xae204fc1b50d9a 0x1cc07542b980e6 0xb8603982e081d7 0xb7216fc07305bd) (w 0x1cc15e42dd80e6 0xafe03982be857b 0xb8a15dc0730575 0x1cc14742e380e6)))) (q (q (q (w 0x111e03986d2851f 0x1bea241c0730df1 0x1cc368449580e6 0xf6603983d8895f) (w 0x130225fc0730dd9 0x1cc37b44c180e6 0x76e03981da8987 0x123a036c07300d9)) (q (w 0x1cc310448f80e6 0x71603981c48997 0x1bca293c0730c49 0x1cc377454d80e6) (w 0x116e039845a8b8b 0xd122e3c0730f21 0x1cc08a434580e6 0xc76039831c822b))) (q (q (w 0x194a2efc0730c15 0x1cc1d7460b80e6 0x184e03987aa875f 0x12ea0e9c07303a5) (w 0x1cc33f44bb80e6 0x7e603981f88c33 0x188a1fec07307f9 0x1cc254462180e6)) (q (w 0x1c603980708953 0x18ba311c0730c61 0x2c4171407380e6 0xb1416986a68c4b) (w 0x18a612385fe858b 0xb16162859707be 0x13d2316c4650579 0x1bac15d462f81e6)))))) (q (q (q (q (q (w 0x13bc1ef85048c63 0x13bc07984ce8c77 0x1ca41d8835c8c87 0x19160e482c9058a) (w 0x16bc2d882a303b9 0x191e1bf833c83bb 0x16ea329c5490a41 0x28a330c05106fa)) (q (w 0x182051c003000e 0x8a406f40d981b2 0x98c06c405d80ba 0x3040e040d98a86) (w 0x24075800b0186 0xb0c241807f0cb2 0x17a42a88661031e 0x12ec01d80db02d6))) (q (q (w 0x1764156806100ca 0x3642a182ed04c6 0xf842548569014a 0x1acc2e580870b52) (w 0xbcc35a85fd0a02 0x98c16a400b836e 0x2c2fb817100ca 0x2e17986b50d66)) (q (w 0xbd41b7836d0715 0xee0b882d504c2 0x29603380dd0461 0x17432c80b101d5) (w 0x98c05281970586 0x14042e5808705aa 0x17dc1f0800b007e 0x1ad42fe86b30076)))) (q (q (q (w 0x10141ec400b85e6 0x112202ec0eb0077 0x2e280871b0016 0xf841ee86290bf9) (w 0x2e00586a6814b 0xcfc0b880ef09bd 0x1b742a182850a42 0x36600582d105a6)) (q (w 0x66c05780170051 0x49401c8008802f 0xab406883af00fe 0x137c00b802505d2) (w 0xf7416586dd05a2 0x17fc05780b301de 0x6440cd85810a42 0x7f410682170432))) (q (q (w 0x17dc0058233045e 0x5e00581d701b2 0x16ea014c1d70015 0x3ac0aa805106f2) (w 0x17fc059865907f2 0x8642c082c307b2 0x1bd40528551041a 0x17dc10e852101de)) (q (w 0x8bc00b808101b2 0x2c38580290466 0x111425881668017 0xf7c10083d900fa) (w 0x165c0788652802f 0x3d428040298016 0x2e00585970052 0x163201cc2d300e1))))) (q (q (q (q (w 0x6241cd4071893e 0x2be07984ee814b 0xca206cc65d05c5 0x36e0d981b1022e) (w 0xaf206ec2a30835 0xa8c17140df8c96 0x65e07784ce82ab 0x147a0cdc0f10a45)) (q (w 0x3d428241b381e2 0x3ec3d884728383 0x166c23982d30c76 0x3b43d8850e81f7) (w 0xf7c23982d30c76 0xf8c2fe40fb81f6 0xf8c2c942638b2e 0x91c19a43298be6))) (q (q (w 0xe6e07d8373066b 0x33a1efc6630b15 0x98a01bc139006e 0x1ad42f540cf858a) (w 0x7aa131c59107c6 0x2da09fc141027e 0x197416e40b783fe 0x9b40f082a308be)) (q (w 0x98c1ef82eb03da 0xe6c0f180fb0d66 0xbc41b783710652 0x3ea067c0cf01f6) (w 0x18c2067c0cf048e 0xc441e2414182f2 0xbac159836f06e2 0x3ec19a80fb019e)))) (q (q (q (w 0x3ee07a8594819f 0x6b20f0c2f305f9 0x1c6416f41e382f2 0xde01b813683db) (w 0x1dec2bd860b0aad 0x7fe15182be826f 0xaea131c249063d 0x119416142c5810e)) (q (w 0xb7e07784d085bb 0x1622179c3dd0b7d 0x76406743298caa 0xf7410385be866b) (w 0xf1623282be8737 0x144a1efc0cf0585 0xadc14743e381e2 0x128a15bc45901d6))) (q (q (w 0x14407544498546 0x3ac14582be88e7 0x9d43cb44d185c6 0x3b401c84f48a03) (w 0x173c1ee85150026 0x14040af814f0b92 0x39201cc6910027 0xbd42e784b5065e)) (q (w 0x17042e684f50b92 0x33406587230272 0x157c07685150d0a 0x13d428086a902d6) (w 0x83411781d903ae 0x1302009c0390026 0x4c3cb4039886e 0x3dc385858a8027)))))))) (q (q (q (q (q (q (q (w 0x1452065c01309a6 0x4c26980cb01de 0x4e00984d30c5e 0x1052065c19508e1) (w 0x126426040e583b2 0x53e03e84a48273 0x1afa0afc1c3095d 0x1a4391868506ce)) (q (w 0xe6136803883af 0xdbc394848b0d8d 0x19b40394367830e 0x11b432686c8882b) (w 0x18b416144378546 0xe9c2a6446d8496 0x122e0b586a888e3 0x12d60c081950361))) (q (q (w 0x1652269c0f10b29 0x45c26244f58366 0x74407c44c5896a 0x12d40c0840301b6) (w 0x36e08b84c50c66 0x16520a8c1510eb5 0x6d2201c4dd01ee 0x3ea06dc0db0302)) (q (w 0x12d60e884ff039e 0x83426944c5835e 0x131408b86330a3e 0x7ee33b818103f6) (w 0x1f410a84a505f1 0x12d425e84ff038e 0x165406781ef0bf2 0x1b3a0f7c1fb0266)))) (q (q (q (w 0x22408c84b30622 0x7ba08cc133026a 0x36c25a8119041a 0x3ec27f411983f6) (w 0x7be0c081ae826b 0x54409a42f9896a 0xbe408b80090132 0x36c25a81330232)) (q (w 0x11242eb411783f6 0x16e423685e68233 0x36c040838106fe 0x33c06d86cb0b92) (w 0x1ce40ce815083f7 0x36c2a78009035e 0x7ba0a8c4b5022e 0x12d406d8151003a))) (q (q (w 0x33c25f40db83f6 0xbe4370873882a3 0x12d408b80db0266 0x45e09c834e81b7) (w 0x4e628e80f10b25 0x14320f7c2d108f5 0x5320fdc51708c2 0xbe608382f785ee)) (q (w 0x103c01484270025 0x12fc161865d08ca 0x96c2254029819e 0x188422686c9021e) (w 0x143404481a50a16 0x41c161846501e2 0xccc306832301fa 0x3ac04b855884b7))))) (q (q (q (q (w 0x143c2b780b50112 0x3c412d85228113 0x18ac083812f0112 0x107c202814d0296) (w 0x1662044c0cf07b2 0x22409c419b8336 0xb2c044c40f0026 0xde4014806d05a6)) (q (w 0xb2c2a481df02b2 0xe0401f86dd04fa 0xdf4188835c84b7 0x6641bc82cb0052) (w 0xa62a481df04b6 0xa441be802504a9 0xa1c014806180c2 0xa60f782cb0dba))) (q (q (w 0xf6420f8509026d 0x1094254806d06f2 0x18401f837d05a6 0x5c416586dd050e) (w 0x5641c081ef0052 0x30c2bf40298c7e 0xf4c1b640618bae 0x7be38083d8826f)) (q (w 0x52212ac1790985 0x3d4263425b82c6 0x8ec1a485a486bb 0x144147436d846e) (w 0x16d404985ae87a7 0x24e2d885bb0b6e 0x162a0ffc24b03fd 0x18b41ef407180e2)))) (q (q (q (w 0x7e60fc85b08967 0xaf20b5c16b0465 0x67423c42bd8116 0x12d625481d50e72) (w 0x64c1e182610c8d 0x12d4254874103aa 0x7600e86ac8327 0x12a41e1c10908f1)) (q (w 0x64423c401d803a 0x12a40ea81b1096b 0xb6406e401d803a 0x16ec2d782e90b62) (w 0x1ad419386e90592 0x12d4381861b0196 0x742b984790786 0x7625481d50326))) (q (q (w 0x1c0a0c9c39b0b71 0x64c0ea816b06fa 0x81c2124193803a 0xb6425a819285b3) (w 0xbcc2dc4193803a 0x137431f823c85e7 0x18fc34f423d884a 0x109411e83e109c2)) (q (w 0x5ca11ec193003a 0xc9e11e81d50326 0xc9c1bd83b50901 0xe040b94327847a) (w 0x8f40ea832705e6 0x8ba00ec01d0326 0x720b9c1cf0212 0xf6c2de419386e6)))))) (q (q (q (q (q (w 0x8ca179c4a9047b 0x68e0ea84790346 0x7410385bf05e6 0xd9a00ec6910326) (w 0x7c361419386ea 0x6c00c401f8042 0x6e03a80088033 0x29403b87890d9d)) (q (w 0x6541a14007800e 0x152a010c18b0362 0x8403c86b90656 0x62c0028007036a) (w 0xc441aa8722800b 0x62c0da81b10656 0x1b3c1728798800f 0x6c4003871480eb))) (q (q (w 0xf8c2c440078316 0x1af4219811a814b 0x4260c5819d0212 0x1b1208dc01d0651) (w 0xde41be831100ea 0xc002818b0236 0x34a001c019003e 0xc0a183810caa)) (q (w 0x74084809b0142 0x1e2438a4003800e 0xd4313801b0eb2 0xe0c580070006) (w 0x1613d81970a1d 0x60a003c2d9019d 0x1a44067401983a2 0x7e1ee86188037)))) (q (q (q (w 0x74a03ac3e10779 0xcd4212409b817e 0x2fe10680ce8143 0x188a069c3e10975) (w 0xf6c2384109819e 0x60e06782968237 0x154a04dc3b70135 0x10840b441978406)) (q (w 0x8a41c54169880e 0xdc409b82610cfa 0x90429884a9084a 0x10941ba82eb05d2) (w 0x10941b784a905d6 0x177209bc4a905d6 0x13820dac5db07b6 0x1a0e8c4e307b6))) (q (q (w 0x12a400e805107fa 0x160c1ed8584800f 0x6ec1ed852283a7 0xbe20ddc1b50172) (w 0x654119817302b2 0x65629883fd000e 0x20408383f701d5 0x73c00381730362)) (q (w 0x6441fe86a902b2 0x6c0e981bb0a62 0x186c1038137032a 0xa3407784cc8037) (w 0x9dc00e87350d82 0x186c09b86910036 0x13340ed84de8323 0x195c360873501de))))) (q (q (q (q (w 0x64425f86370cba 0x1a4409b801d0c36 0x4de245801b04ee 0x1c354827102e5) (w 0x9dc003c4c10c82 0x4de09b806d0036 0x81c00d8425000d 0x148c1f0851e800f)) (q (w 0x646245806c8037 0x81c3884007800e 0x1e30d8007026e 0x4de2bf83e10b05) (w 0xf7400382d30819 0xb4c07c4195840e 0x35600380d5032a 0x65629283dd0a3d))) (q (q (w 0x35606a82070c36 0x1ce403680510039 0x11e40ea819d02e6 0x1ce403682f7000e) (w 0x11e40b98107033a 0x1c0ea823302b2 0x68c003401d81aa 0x185c0b24007803a)) (q (w 0x16c40618572803b 0x5ce3a185dc81ab 0x159c2ca81bd0bf1 0x6ee02885b88347) (w 0x158a0e7c24b0571 0xec436b41d5812e 0x1b2439581d483b7 0x16220eac2bb0572)))) (q (q (q (w 0x81e067859108da 0xbf2114c00702a1 0x92c3aa424185a6 0x9de3b2867884e3) (w 0xa5e26d80ef0a39 0xb6606782e70829 0x69215bc659056d 0x4b41d741a581e2)) (q (w 0xb9e24284fa85cb 0x712179c0ed0a15 0x3d428142f78612 0x1a5427b42f98b32) (w 0xc9e067858d0bb6 0x147c29185270a35 0x115c260432b81e2 0xf7c15b80d8866b))) (q (q (w 0x366028826d02a2 0x17542e082710ba5 0x1c28742718bb6 0x71e0e181c70a16) (w 0x44e12881130649 0xa8c24f865f091d 0x71e0e384e48687 0x13721aac1d90e5d)) (q (w 0x4b41f8806d06ea 0xd9e1e482050172 0xd22048c0910ee5 0xc8213fc27f0502) (w 0x110208ec123023a 0x4542ef84430342 0x456100812d00fa 0x6862be83070af5))))))) (q (q (q (q (q (q (w 0xa3a140c72d0ac9 0x1aac0f2434988b2 0xa3c1588333068e 0x10aa19ac24b066a) (w 0x8341ff4347865e 0xebe10685468737 0x2be2678549015d 0x3d407b8549098d)) (q (w 0xaaa057c005015e 0xb8a155c2a3086e 0xe442e143b18186 0xc6418985d10bc2) (w 0x9401480648627 0x119415d402580aa 0x1ec03b802080ab 0x1de0c586cf0f32))) (q (q (w 0xbf203dc0070959 0x7b21c8c00705a2 0x5d40c4842904ee 0x19c05681b08313) (w 0x2640c686dd050e 0x1c17e80050052 0x1fc33d80d0831b 0xa8c05580ad0312)) (q (w 0xab40cd840f00ce 0x1b7416986af050e 0x26403d80130722 0xbf431f84a70052) (w 0x6340058007000a 0x18c01e86dc80f7 0x9400480530052 0x1c00282fd00f6)))) (q (q (q (w 0x1ee14386dc807b 0x1bfc14a810b090d 0xcac28f824b0ce2 0x141c1bb836f0a36) (w 0x130430f84970a22 0xf4c17f824480ff 0x82c17d826d0182 0x1194127807f0a3a)) (q (w 0x143c06783df08b2 0x66c28985070a32 0x127a03fc2fd05a6 0x2c0ef851705ba) (w 0x2241bb851a8133 0x58c056803f01a6 0x18c0cd81a504fa 0xb4c36e806d00ce))) (q (q (w 0xad40ef838100f6 0xf4180827b0052 0x25c04c8513043a 0xc041f2803d0a16) (w 0xeac257403d8a26 0x110c11386d908a2 0x124c1c4833700fa 0xba4166406380fa)) (q (w 0xa8414f85170a2a 0xfbc23f8309038a 0x146408d83650a76 0x7c1f085110a0e) (w 0xeec09181c7074e 0xe9c29383e1077e 0x19e29183e1029e 0x4b4315861505dd))))) (q (q (q (q (w 0x86c158830a80f7 0x5841f681050812 0x4b43c0807b02ba 0x226151814080f7) (w 0x26626a83670991 0x194423e83a905ed 0x2ae137826d07d6 0x3fc081874b0a69)) (q (w 0x34614e84a2815b 0x1342085c1c30355 0x8ba047c2a5011e 0x3aa065c1d90196) (w 0x35c21f411b8186 0x5061bc84f28247 0x13ba0a7c37309e5 0xe0403681630466))) (q (q (w 0x34c1c481b702b2 0x53c27f832f06b2 0x14141ed807d0926 0x13ec27e84f30566) (w 0x13cc1be82c90a06 0xa2409541418282 0x149a0a7c3f50282 0x57631e8505074e)) (q (w 0xb1c0a785030016 0x13fa0a7c2c909f6 0xddc0a7816186de 0x4a4346801e829f) (w 0xd6430783030072 0x130424c807d0926 0x1abc27b401f87c2 0x18f4282401f803e)))) (q (q (q (w 0x13fc27484fd003e 0xc6c1bf83710a06 0xb241638141029e 0xe6154812a803f) (w 0xa242938189874a 0x140c0a783110282 0x13fc00f84fb0592 0x13fc163815c831b)) (q (w 0x63400582c90a06 0xf320aec01f09f6 0x5e40e5818d8402 0x12740cb811d0726) (w 0x1f419984b10d56 0x14141ed8447074e 0x139c00583070c7a 0x65e28184fb09f2))) (q (q (w 0x6320d2c37500d9 0xf6c21e418d87b6 0x6dc0c684ef0a06 0xf6c03e84b1095e) (w 0x624164850309da 0x65c18882890a0a 0x13f40a0801f09da 0x18f416482c7029e)) (q (w 0x8940a64189858e 0x5d40d78051020e 0x104400583070726 0x12bc20f849d036e) (w 0x13ec27483d90666 0x140c28283db09fa 0x12ba083c37509de 0x14141ed8107016e)))))) (q (q (q (q (q (w 0x11c30541078a06 0x13ac0ac816d09d2 0x7f434c418d800e 0x131c0c6822d0716) (w 0x6dc1dd82a7065a 0x1f425784a50962 0x7c27d8141020e 0xf6c0a7818902ba)) (q (w 0xb2428182b30a0a 0xe9c01c800a820f 0xacc2828107074a 0xa240a7801f0622) (w 0x7e16485030282 0xc0a01cc38100d9 0x4b418e4107860e 0x5e40bb807a8283))) (q (q (w 0x13040a0841f0932 0x5b4398407b87b2 0x53e35b81418e6e 0x8440a781d7045d) (w 0xd4c1b541418282 0x8bc0cc80690e46 0x50610881410e1e 0x53e27f808b0acd)) (q (w 0x3ac05982f50a39 0x91c1b983d682bb 0x4a0bbc0510b6e 0x814164865b0116) (w 0x4443d8851d0172 0x17541b884fd0bca 0x11540bc81c905a6 0x1c2b283b70c8a)))) (q (q (q (w 0x5720c4c5ef019e 0x5dc042875f0c9e 0x70c06780070aca 0x57606780070aca) (w 0x44412580df0355 0x22c1b885e501bf 0xdcc15985b70026 0x33c00385650386)) (q (w 0x5dc31f84fc82ef 0x6241b083db0c3a 0x5de2f781430afa 0x17ca0c6c141019d) (w 0x6342fa83db06aa 0x17d20bbc0cf02ee 0xe141ee83d7048e 0xbd4227417782ee))) (q (q (w 0x4b417886dd09da 0x636067814102ee 0x65e0928733019d 0x159a0d7c23d0b7d) (w 0x33c003856d07ba 0x10bc232849e8363 0x94400a8488838f 0x133402080230226)) (q (w 0x6fc0bd82a70c72 0x71c0d581ad036e 0x15c42bc80cf0116 0x13b200ac111025a) (w 0x7242bb801505a6 0x4b42bd81d30c8a 0x541648012802b 0x15fc32283710342))))) (q (q (w 0x1dac30e81d307ba 0x33c003818d032e 0x7a00ac177025a 0xf842b54023810a) (w 0x10606780070ace 0x44e28283db0a05 0x5de30a86070855 0x6362b683db0ad5)) (w 0x3e40cbc3dd0a09 0xd0c19501da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(1,133603213631566),(2,12886179984),(3,1581239),(5,1982578),(9,1753174),(10,128651517878315),(11,2535600816101809942243409511538722),(12,12282175635),(13,1117024659453255708),(14,104581381609640746624172156),(15,14429650968),(16,1094477526070411414),(17,118207700983831),(18,113809722318983),(20,113811332997265),(21,1085480221950541969),(22,11585037196439035723823),(26,1094478076094898315),(27,8929278094399113642155),(28,1695790),(29,2351232),(30,5755893105589263802396),(32,136355549028406),(33,113259361722383),(42,235851083300886),(46,70370489188366),(47,4243192539750297124886),(48,1080983769819512859),(49,11693407059937574635498351071363698453276128509986),(51,9150287690829002579996),(52,16980476089),(54,1425454),(56,103371201321342812893478934),(57,856725237389638869256136818714),(58,7627097172625338603273428251639856),(59,8966135553199758074039),(60,133605830647955),(61,21270183513565901759080624585122897954),(62,3383424),(63,4178651794480048754223060177248284),(65,139104530301116),(68,34759975013187610843996182),(71,856757880895007686586643202067),(72,11437373171306787553299),(73,7505090787060779112545627602010162),(76,539789010548616072404778049552),(77,9298249016216269037624),(79,7932924208295196278922),(80,138554572742785),(81,117657945956491),(82,113262583840846),(83,1540294300586926150),(85,95792390568091402064855578647472985836203183930753030),(86,1630431714076123171),(87,1573008),(91,1116998272919207993),(95,12685107329),(101,16712007873),(103,1572993),(104,4722848418063392088143),(105,66528037625912),(106,981897980947316763),(108,58032387354609374378450970),(109,1080966727188471920),(110,576523980329639962),(111,31133049944360687289884694),(114,136905507012801),(115,16980123801),(116,1139547611030438076),(117,157231907782670),(124,131951865561200),(125,131954281152537),(130,1819509227992186914),(131,896306371617738378730550288463),(132,73148646198845033249505318),(133,11437526291493953937430),(134,7627097171416228316220263823319101),(137,1135043455740813336),(138,316950432936816305724792897583),(139,576519582752784426),(140,594277110037035987648226451535),(141,1288079525166628878),(142,1612345298024603689),(144,109411771653779054783848495),(145,14020088512500851777563),(149,133605294268622),(152,10994736881380184383498),(154,131954281480304),(155,1117024661466521658),(156,128655746629738),(159,1414190210337841178),(160,16980123835),(167,8855256894083166822423),(168,3408064),(170,12765664862997775466522),(174,5132029024654580487837171184951321),(175,576527280541982745),(176,129202817728536),(178,104581381609640746623664154),(179,517282369375258677201055497822108406743074),(180,277328794306819489315275685904),(181,106115221545105),(185,9298212975317508284491),(187,284758551638698822890219233322),(190,986394433816969373),(191,119856968712221),(193,69520835551190734189486122),(196,75264265928263093891588143),(198,1135043457754079286),(200,12953198638),(201,16309428411),(202,1135039057962737692),(203,1134990677639045144),(205,136352328024184),(207,10470228112),(208,1135039057962926209),(209,9150666030035837517881),(210,1974318),(215,1135043459364692046),(216,138554572283958),(217,131951865233473),(218,1135043460169998426),(221,1080977167783157775),(224,138548666662977),(226,576524531696156754),(228,2040027),(231,1540287703248683087),(232,1135043455203942416),(234,12618608887593540706386),(237,16712098018),(238,104580127140965141401460814),(239,1794201),(240,13758890136),(241,11437499272096353927190),(242,108202661326189092844003375),(247,576490992228941846),(252,846820508149536170097108508694),(253,12766128785990827458588),(255,103367400792108542871592982),(259,8486430120988587327510),(260,4722884453457749270607),(261,12766200854579981803602),(269,14942159963120948363279),(271,9335169524304802873450),(276,3408055),(287,594280738806801738289658585130),(288,16711680156),(290,16617195862012035674647215093927985158),(291,2072825),(295,3514715),(297,8486322008206566809616),(298,4722884429266077171738),(301,11142342363015744405542),(303,1080977172750008378),(305,13208337187768711700553),(306,8633760840166997958711),(308,2028466291749516073564784185065478),(312,59487983428382150590640564383324520527),(313,1080983767806246939),(314,16174817425),(315,119859250954267),(316,8634062630277010899082),(319,199018786078797),(320,8634112154473641828406),(326,8965694149300729634845),(327,1504245711217672206),(331,128653330612330),(332,30226244894692669781458960),(341,517963990765625399),(344,4722830383870988599310),(345,2072791),(347,129660504260980009196535822),(348,188022327492678),(349,188022327492630),(350,1540278906014588953),(351,1540278906820018198),(352,1134986279256711183),(353,3506304),(354,188022327492633),(364,599233709218279772077454524442),(367,113259361976349),(368,190221619118106),(369,1558295504352788506),(370,4722848401019082498074),(371,126454307422310),(377,100066027552793),(380,136352327991416),(381,1558304301049831450),(382,12886179992),(383,12619077196526933065735),(385,109412398870107956041179215),(386,8855473083357954695207),(388,194620672491619),(389,194621209362531),(390,194621209395299),(393,1666464917665529957),(401,206716776947813),(403,113648177610725984444514394),(404,113262583808078),(409,3440768),(410,316944992623153177490748727310),(413,100615380738087),(415,1117025214578360496),(417,4243161012352003055638),(418,7708172342585058639871938595741722),(419,886401642377635721902182293551),(420,1932087675817869326),(421,1914089222441812010),(422,96718788444595699669467183),(424,15906685155),(426,16711688379),(429,91276150149420264703877134),(430,83572547919888),(433,16174817455),(437,1139544862251368636),(438,199027308986435),(458,111829918476942290041921591),(459,16624574905800796888285198),(460,105565330522141),(461,133603616317594),(470,931043344366755122988932989012),(471,133603616317610),(472,1558295504352788539),(476,16980582593),(482,1932092074401251350),(489,1504245711217672239),(490,13208332681419566997542),(492,3539072),(499,14351864145614343323654),(500,1117024663614005338),(501,14942159955973048975366),(502,1747451633954258978),(505,3449143),(508,3547451),(509,8634112159971199967296),(510,16174817326),(511,133603280773274),(512,9298240005716868702286),(513,131954281414768),(514,3547423),(517,3285347),(519,119859653607514),(525,70374851756058),(527,3547439),(529,34458075451054093767082002),(530,138555110064257),(531,1558433495276806231),(532,13651153631026661179442),(533,108203104088588605979025455),(534,2548015),(536,3547447),(540,1914056233065988110),(541,132504104435864),(546,3547457),(547,68727597850680),(548,4722884455656772526159),(549,2028466291749516060052333485178886),(550,70374583222327),(553,1094498966547349654),(555,3481935),(556,3514703),(557,576493741612089370),(558,14020088512500852465771),(560,190221619118139),(561,16443252924),(562,3514711),(564,1117024664419311718),(565,16711688380),(566,576517382991372310),(569,1288072927291588630),(570,96718677800186443045756969),(571,8486430115488344629263),(573,1663176),(577,576491542320398358),(581,12953444497),(582,32644945066119525420056590),(584,12953551001),(586,4722911466257004249113),(588,3481963),(589,3416435),(590,3449203),(591,1540294300586926102),(595,138551351279740),(597,986394433817034909),(599,70376865300536),(601,105558955311126),(603,113260167888974),(604,190221619183645),(607,3408000),(608,3473536),(613,4722884455657577693222),(634,131954281513072),(644,12953542809),(663,927843781712404495),(669,309521583996843522005056110626),(670,15089733922307694616582),(671,14942272563556993163270),(673,1638557),(674,138548935098393),(676,1286297),(678,70377133736044),(682,102816082509963),(698,1094498966815826055),(738,68727597850684),(739,563012083009732650),(751,576487143736950822),(760,8486466157489234174016),(769,196819561537571),(770,1135039057694302232),(772,38690090808156164995727385),(773,4722830383871055749134),(774,3449209),(776,1035947773545725979),(777,4722884429816101527578),(778,11142297321521979711530),(779,1135026965348057115),(783,3481959),(786,1558330689328922698),(787,1094478076094898346),(789,11142315338119512449038),(794,11437499272096421175334),(795,3416379),(796,264949393987743655112111964166),(798,2072776),(799,2072729),(800,3481903),(801,105563317993536),(802,136905371951218),(804,3383607),(806,3449175),(808,2028466290842674116885172300431366),(810,113259898847297),(811,3416445),(812,3514655),(814,3416411),(826,1035930179346415643),(832,8486484158686758821927),(834,12550873242),(836,1581235),(837,1819518574713471015),(841,9298276025718331900056),(846,7342742365850772844723108072390698),(848,3416427),(849,119856969154650),(850,1711436585461702716),(852,1581232),(853,3449191),(857,1761484),(858,2040012),(860,1859759),(867,1053945679448522926),(868,188022327492663),(870,968374537145409671),(874,8633918497494601515146),(877,13356005721448725102666),(878,1671321),(883,16309305554),(888,16617114724944771795730637837180223498),(900,13208413754460270772294),(901,12953297049),(902,12550750362),(905,114852675792885822152736819),(906,133605830893746),(910,224308023345251),(915,1761437),(916,1974499),(919,12953542840),(926,9298194954321929101383),(933,13355924648408021327914),(942,968375087236792467),(945,8486430115490425069607),(947,1053928081825685531),(948,117657945169943),(950,117659959230487),(952,1396163716999208998),(958,792357796103220073476047437872),(961,126454038577217),(963,1099011913835569335),(964,15235113098),(978,12953551027),(984,2039965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569789,get4 s2569789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x33c050c0a1045d 0x71e34480ce837f 0x6320e5c231019d 0x2a0c6c0cf000e) (w 0xf6c2f541d38e2a 0x1aa406741d78bda 0x85c077851a83db 0x33c1b881d9045e)) (q (w 0x1c1b882530423 0x89e06781ed02e2 0x8bc10b80ef0a15 0x94c113811103b2) (w 0x1c1b881ed02e2 0xdcc2ae4227819e 0x7241a7856104da 0x33c00385650502))) (q (q (w 0x1cbc2be422d8c8a 0x62606781d90312 0x5dc19680cb019d 0x84426c40cb8c8a) (w 0x1a8411681890196 0xdc41138149082e 0x7b40b88159070a 0x17ca065c015019e)) (q (w 0x4a0a4c5f507b6 0xc1c125800b0256 0xb5c136874b051e 0xc1c1d1800a82ef) (w 0x4c0e781e50536 0x5dc0da82e90d66 0x11641b981af008e 0x1074350864d0d56)))) (q (q (q (w 0x75c30a84170832 0x540ac81c70622 0x7b40b881d1031a 0xdc40658149019e) (w 0x1ca41e8839c8197 0x5c416f41498716 0x15cc1a1800b0292 0x98400981410116)) (q (w 0x16c428984f30566 0x18f436e83730aba 0xbc40e380cf000e 0x52606582f505d6) (w 0xbd40bbc6dd033d 0x20c1b480cf02e2 0x13f20c4c1cb0196 0xee41c2821f02ba))) (q (q (w 0x1a8a0aec0cf0196 0x1a8436e815d0242 0x54021814b082e 0xd5c00581490512) (w 0x5640c480cb06d2 0x48606781cb02e2 0x133413680470919 0xbac090857d0aee)) (q (w 0x72c0ac81710d8e 0x540a180cf06ae 0x560a480cb038e 0x33c0658069045d) (w 0x33c0658219002a 0xdac23180ce802b 0x540df4047802a 0xf742eb4047808e))))) (q (q (q (q (w 0x10943d881a080d3 0x22c0cb40cb802a 0x6c40678007029e 0x109416980ca8243) (w 0x33c0238219002a 0x33c05f80a0802b 0x15fc1ee8584808f 0x1a603485dc8143)) (q (w 0x31409383eb0d15 0x79c1ca810f018e 0x126c0fe81ad03d2 0x8ec117843107f2) (w 0x6dc233845f0206 0x33c044849f00be 0x17e09081b102f2 0x76c167830f0679))) (q (q (w 0x17c00580cf01ca 0x28202fc069002a 0xb24009805f008e 0x52023c1c9048e) (w 0x11e023805f86de 0x1aa40b880f303a1 0x11c08980cf084a 0x226076801a80d3)) (q (w 0x582050c3e109fd 0x54023850307c2 0x10bc14d8054817f 0x6dc0c781ab0742) (w 0xd440678013045e 0x2c1d9808306ee 0x50404581370686 0xfa400d86b30026)))) (q (q (q (w 0x5417882eb05ea 0x11c02080bf0432 0x6e067806900be 0x104088837708d1) (w 0x11c02f80150036 0x6e0508502802b 0x17c00a863f0849 0x11e373800a8083)) (q (w 0x5600a82d30081 0x222020c0510235 0x5b4073801b05ea 0x33c00a806d0396) (w 0x8e01187688037 0x8bc06781d90035 0x6e0678219019e 0x33a02ac39d0015))) (q (q (w 0x1b400d842506c6 0x3b40ca405f802a 0xb4c30280cf042e 0x5b4235801b00be) (w 0x17c067801500da 0x6e01d801583da 0x163201dc1df05f9 0x18fc2cd803b051a)) (q (w 0x17e00a850f05fa 0x116c20d84b10e25 0x77c2c6801500fa 0x18fc2cd82050166) (w 0x17c005850f05fa 0xce41e3806280bf 0x88c1108075095e 0x1f424983330c1a)))))) (q (q (q (q (q (w 0x12c414a8167002a 0x146401e807d0886 0x3c40d985070a22 0xc4225403d802a) (w 0x113402e82590022 0xe943c38559012e 0x5414d858f0a56 0x153429d83ba80c7)) (q (w 0x183432e82e100c6 0x106c19984bf053a 0x17c2ca80b50ade 0xf4287852b0b0e) (w 0x129c13e81df081e 0x4c0cd863f0dba 0x5412082fd0596 0xbfc122828e807b))) (q (q (w 0xbec13680e30182 0x193405281390416 0x197426084570666 0x1b2031c015097e) (w 0xcfc014816f00fe 0xb4c36e827d050a 0x1494207801305a2 0x3c431f81df0596)) (q (w 0x1a6002803d05fa 0xcfc014836f00c5 0xb4c36e827d050a 0x4c2c7852b05a2) (w 0xf40ef840f0596 0x1603482fd000a 0xd3201ec05f0add 0x4642f7405f802a)))) (q (q (q (w 0x3dc1ae4063802a 0x40407e839680d3 0xe9c0e2407581fe 0x7a203fc0150546) (w 0xb8a041c0c30402 0x23a044c0c104de 0x51c0f7408f817a 0x28600a825502f2)) (q (w 0x2a059c1850015 0xe7c00540bd830e 0x316187800a817f 0xf02063c015077d) (w 0x541e740cb802a 0x39600a8388819f 0x2a089c0150795 0x5424141198316))) (q (q (w 0x48600a84948237 0x1f209bc0150899 0x54257407d802a 0x52600a83d8828f) (w 0x12fa0a7c0150665 0x54161415d802a 0x59e00a84c082c3 0x8220b6c0150759)) (q (w 0x54265416f802a 0x61e00a81c4830b 0x18220c4c6270015 0x541a2418b802a) (w 0x656229800a831b 0xc8a0cbc0150bbd 0x54305419b802a 0x6be00a86128343))))) (q (q (q (q (w 0x42204dc38d0135 0x15d40054109871a 0x1e603c800a8363 0xac2095c12b0015) (w 0xd400541b5802a 0x6fe1ff800a806b 0xa320e2c0150835 0x8fa0e3c00b002a)) (q (w 0x5406e41cb802a 0xde1c6803681bb 0x11220e7c01508d9 0x5408b41d1802a) (w 0x17600a805c822f 0x2a001c0030015 0xe3404941938326 0x86010800a8127))) (q (q (w 0x2a0ebc38d05b1 0x540af41db83b6 0x7961cd800a82bf 0xb920f6c3af0015) (w 0x5419a41ef802a 0x82e1c683128413 0x452055c0150155 0x1dc0054115802a)) (q (w 0x34600a80d080ef 0x2a00ac01500f5 0xfcc0a74005800a 0x164434e858c8017) (w 0x84632e815c80f7 0x2e4102818d03d5 0x6360bc811a8173 0x7ae0b383070695)))) (q (q (q (w 0x1562102c5b50b6e 0x8662c885930856 0x53a075c04f01d5 0xbca10fc49f0c9a) (w 0x88631f84eb05ea 0x155c00980dd038d 0xb2c110856d0a12 0x13ac0ef8561016a)) (q (w 0x142c1cc850b01da 0x150a111c549038f 0x5d405f4027804e 0x88c07a84ea844f) (w 0x884223856c845b 0x8bc0ec856b036e 0x8b42ac81c7042e 0xb1414d80be83b3))) (q (q (w 0x1c9c009816108ca 0x8bc0cc818f03b2 0x13ac07a8559042e 0x6fa0e3c1c70446) (w 0x187c0b341bf841e 0x286050805c83b3 0x85e28b82ab0a19 0x3b4276834309ed)) (q (w 0x1c1108023042e 0xbac17e81410026 0x18fc17a82f10d66 0xc243458392842f) (w 0x88e1d282268443 0x111a113c25d04c5 0x87c2ee85db0386 0xf140b0422d8116))))))) (q (q (q (q (q (q (w 0x1a9432b815c8463 0x8fe1ac81ea847b 0x42a122c45702cd 0xe9c0c3408b8116) (w 0x45a085c2390476 0x8ec11b806d025a 0xdbc2d2412d8ae2 0x91612283d2830f)) (q (w 0x91e11c82370761 0x167411b82350489 0x4440ec832484a7 0x76212ac54103b3) (w 0x9520ecc23b046a 0x8d41b885a306ea 0x1ec412042558476 0x168c1be82528483))) (q (q (w 0x91a0ecc54103b2 0xdb2123c161049e 0x126418f838706f6 0x8d40a781670d56) (w 0x169c2d181d90476 0x7660ec837f04aa 0x8dc36d82eb0b59 0x156a129c5a50476)) (q (w 0x94c35081d90452 0xdec1ba82298b4e 0xde4122859c84a7 0x94c11a8541046e) (w 0x94c0c9812c848b 0x91411482450b4a 0x91612385708453 0x64c1ba812d030d)))) (q (q (q (w 0x156c0038240825b 0x1894010418783b2 0x8c40ae80810cba 0x156c11c8237046a) (w 0x64e11485a103b2 0x1b6c2d180c50b49 0x11bc30f84990e12 0x840ca80b105c6)) (q (w 0x8e411d8237046a 0x156c08c812d0b4e 0x16b40c385ab03b2 0x13c2062c2290b42) (w 0x167c062809d01ea 0x156c00385870326 0x8a4095409d83b2 0xd43c440c58512))) (q (q (w 0x31403b82150312 0x7642ad809d0452 0x9140ec855b0006 0x16aa01ac2290b42) (w 0xacc2d6810b0592 0x119415c4035806a 0x167c11c823502c2 0x84c0c44035806a)) (q (w 0x3160eb858a813b 0x1e0a034c0690c85 0x1c9c2a2410b839e 0x172404b821e8233) (w 0x4b619780ca8257 0x3f408183d50a65 0x62601a86f0830f 0xbb40c9c1df01f1))))) (q (q (q (q (w 0x75e0fe81e6832b 0x88a0ecc1110115 0xb140af81210536 0x1c9c3d885c90bf2) (w 0x1722090c16108ca 0x152427f415f8596 0x192090c1210453 0x3ea013c029004e)) (q (w 0x13fc0908567000e 0x6427f40298a92 0x66003859501ea 0x6542eb82cb0255) (w 0x19601480190ace 0x642b38023043d 0x6542eb802900ca 0x6439385c88033))) (q (q (w 0xa60dd805c8033 0x16e2032c01909e9 0x90c14882e10516 0x58409b803f049e) (w 0x25c168847b00ba 0x57c03280070ace 0x65400c82730bae 0x18e200cc01901f2)) (q (w 0xd41f54065806a 0x601a800081f7 0x14fa090c03507cd 0xd429e412b806a) (w 0x65601a821a82bf 0xa6200bc035002d 0xd405541bb806a 0x5601a80148157)))) (q (q (q (w 0x46a01ac2110971 0x5da0a3c1470446 0x77c276417785d2 0x6b2108c50d01da) (w 0x2c40df421b82f6 0x19741bb801d02ca 0x1c2b6815d045a 0x21c2df81cf0bda)) (q (w 0xdf42f6401d8b9e 0x741b985fb01a6 0x1c2b681c305da 0x3d43d8859b0c02) (w 0x1b7428281190a8a 0x31c1c781a8803b 0x6c23940c7837a 0x79c01981e88037))) (q (q (w 0x6cc07a82288067 0x4fc06741658b2a 0x70c27940cf8406 0x4841f6413f8b7a) (w 0x92c1a481608243 0x1634061856e8353 0x6640c780be8367 0x34e0e180d2817f)) (q (w 0x63635c818d008d 0x122c0c7c727033d 0x185421681aa8333 0x192425280ca837b) (w 0x146c088832f0356 0x3b4042852306ee 0x1c9c00f8007038e 0x1b1a065c19900da)))))) (q (q (q (q (q (w 0x8f4286817503fa 0x18f408c80150236 0x146428381c7010a 0x1474003819900da) (w 0x1c9c065801f01da 0x71c16485230386 0x1c9c16380ed000e 0xac359401f803e)) (q (w 0x1c9c00f80f902e2 0x19c28f401f831e 0x7f4248402b8a4a 0x3bc27084e30b8a) (w 0x7e165801e810b 0xb2c00f872705f9 0x3c0088184803f 0x6cc06e858c801f))) (q (q (w 0x3e624f85da8197 0x42e194810b040d 0x176c2f981d10b79 0x438e82268233) (w 0x31c15d417184d2 0x31e30683f30c9a 0x3e20c7c21f03f1 0x1c4063c64d018e)) (q (w 0x25c0f140718c9a 0x58423280a681f3 0x2e00587708333 0x70e186800108fd) (w 0x1062e980410af5 0x17520cdc19b0bc5 0x152427b41e3802a 0x103c0fcc0f503d3)))) (q (q (q (w 0x152405241fd8b1a 0x152427642038652 0x3ec12680a6840f 0x23c044830908fa) (w 0x119412781d100fe 0x5240b08585080a 0x15cc2c184ed0c7e 0x37203fc2a30a52)) (q (w 0x4c07a807f0186 0x103a03fc31b003e 0x1fe07a807f03d2 0x1fa029c0530011) (w 0x32c009407f86fa 0x1fe03f801f0113 0x29e18a831701c9 0x3d403f82070009))) (q (q (w 0x88e2a482f88197 0x1df2113c54909f9 0x18fc0a680810676 0x16dc27e805108e6) (w 0x18fc2df408181ea 0x3640f783290402 0xdfc03681630102 0x111420f840502ca)) (q (w 0x32c06183770292 0x7a400f801306e2 0x20607a807f000a 0x7be07a82270009) (w 0x58c02881150b7d 0x7bc17a837f00da 0x32c061805d02ca 0x71c04b807f000a))))) (q (q (q (q (w 0x2041bb801f0026 0x1fc00281e906e2 0xc0a040c37d01ea 0xbd423f859b0616) (w 0xadc027804b0002 0xddc2c9807304da 0x119412786a1011e 0x5240b08151080a)) (q (w 0x1fc002831b0b12 0x16540d9858d0a56 0x7c009808106e2 0x12e15e84ee8003) (w 0x104a000c37d0001 0xdec036404f81f6 0x1fe176803a80e7 0x14da040c37f00d9))) (q (q (w 0xaa065c0fd04b6 0xbac078811585da 0x7bc176803c83df 0x120f7c00106e2) (w 0x600081ef05da 0x44a0f7c63f09f5 0x16f2089c319062e 0x4c2f585db02de)) (q (w 0x15243c14201803e 0x8b6078851b0453 0x8c613b80f5040d 0x8c611880c303f9) (w 0x7f400f80dd0025 0xa740b640dd8462 0x128403e84a5038a 0x5b600f80130816)))) (q (q (q (w 0x37400280010451 0x37411180048453 0x6a416d82be8447 0x30c10341a98496) (w 0x8c606e800501ea 0x73c137809502e1 0x584127818705f6 0x4c152814f0d56)) (q (w 0xdcc1014171803e 0x714170819b02e2 0x584127807d094a 0x13b431f8584846b) (w 0xbec0b6830c846f 0x1cf43848161049e 0x59419782f50b7e 0x1aac002801f0026))) (q (q (w 0x8d40b2416d829e 0x406e82290462 0xb840b881c48473 0x19520b8c161049e) (w 0x8c400281710a92 0x8ee00080dd0452 0xc6418b810d0225 0x5b411c823b021b)) (q (w 0x1f425884a50926 0x8a41118231046a 0x89a089c00101ba 0x1b40b1862b06f2) (w 0x1414013803f00ae 0x59411b82f509c6 0x107c00280f501ee 0x8a411882350292)))))))) (q (q (q (q (q (q (q (w 0x15e089800101ba 0x640128053004d 0x6600281350806 0x33c12481370845) (w 0x81c23a8083002e 0x12c422181c5054a 0x180c0a483f900fa 0x4c0a786ab065e)) (q (w 0x64086801f01ea 0x8c411a811300ae 0x8a406e80050446 0x1f425884a50926) (w 0x1407a81e90002 0x5c200bc07f01ba 0x4c2c681b302de 0x5c2c485910b1e))) (q (q (w 0xf41768001003e 0x5c0444019802e 0xde400c4025803e 0xd6402d80e4804f) (w 0x1a4267863f0b36 0xa7413581ba80a7 0x150c0e282e104ae 0x14c02c8161049e)) (q (w 0x165419780270b26 0x1f42498025046a 0x7c009858d0366 0x164401e85990b1e) (w 0x641448001002e 0x600b803d05da 0x40c29a85c70a71 0x2e4289401781fe)))) (q (q (q (w 0x9942f940198b6e 0x197431b8018804b 0x75c11540198cae 0x1432013c159028a) (w 0x3cc07784ed0e16 0x3ec23f8220807b 0x79c05d815f024e 0x5e40d7802d0066)) (q (w 0x5241fc814f093a 0xd6a016c10f01fa 0x9c01680a101c6 0x6dc0a483f9083e) (w 0x3e40bc80970236 0x7c009814f07e6 0x78a013c007038e 0x18430b80750ba2))) (q (q (w 0x4c04b80e30186 0x542df402d803e 0xa423980170b66 0x58432c8097005a) (w 0x1d9a019c01f0026 0x7400b8473002a 0xbb40c984b70336 0x7240ef82e905d6)) (q (w 0x1f4252806d012e 0x7c00981610cb2 0x561be8007038e 0xb401984730b6d) (w 0x4c0b08659012e 0x11cc25b4017803e 0x18fc17a801d84ee 0x19641be8015002e))))) (q (q (q (q (w 0x71c04b806d02c2 0xdfc003801f0026 0x161200ac37106ee 0x143417580d70d4a) (w 0xa74364402d85da 0x30414983d30312 0xb42bb808f04da 0x1b41be857308e6)) (q (w 0x15f42948579012e 0x196403e84b1002a 0x584127846508b2 0x1c0e3801f0026) (w 0xf424584cc805b 0xddc00a857f005a 0x44407c401586e2 0x7c00981c7004e))) (q (q (w 0x40c0e14027800e 0x47419781cc805b 0x65401684350642 0x14b43b181ab0122) (w 0x1c10e80290b6a 0x11cc0a786ab07e6 0x12402681610cb2 0x192014c09700ba)) (q (w 0x4fc096402d82f6 0xce2dc85b50b7a 0x25c2bd81cf0ae5 0x1c00f81c70026) (w 0x9c039403d802a 0xde40a48431007a 0x11cc1768674807b 0x77c0e48033039e)))) (q (q (q (w 0x19640e38013012e 0x7c03e84a502c2 0xde40398015000e 0x135c328404986de) (w 0x7142308045053a 0x61c12b805d01d6 0xcc16a80c3011e 0x7c00980970d46)) (q (w 0x58412784650cb2 0x53c355807d094a 0xcc0e7804080a7 0x58432c80970a92) (w 0x14ba019c07d094a 0x9dc054805d0052 0x4c04b8341003a 0x1964024803d038e))) (q (q (w 0x1c00f837902c2 0x1ec40194029802a 0x71c00980290067 0x1c00f83790092) (w 0xa61b78073002a 0x844013c027008d 0x71c364829b05da 0xe04036801f0026)) (q (w 0x524218816108ca 0x5400380290622 0xf42458382807b 0xbb40bb80150052) (w 0x77c176843a807b 0x34c2c1403d807a 0x1062bd857f09da 0x1041c0802700d9)))))) (q (q (q (q (q (w 0x119421886c90536 0x1c9c00981610292 0xc440e387b10a92 0x9e0148015000e) (w 0xb840fd86dd02fd 0x90c14882670506 0x9dc02e803f026e 0x4c0e38097007a)) (q (w 0x1c00f8161049e 0x6dc0c64027804e 0x754020816b0536 0x15243d8803300da) (w 0x5842328027007a 0x7c0098097002a 0x14a019c007038e 0xcc12f870b0f62))) (q (q (w 0x5401e8007038e 0x5c2974033804e 0x25c02e848b00da 0x71c00f82770026) (w 0x64200bc029000e 0x9c00b863f003a 0x4c04b81610cb2 0x71c00f803d0066)) (q (w 0x642df4017800e 0x26416040198b62 0x97c0738019008a 0x17400b819f052e) (w 0x4c0e3809702ba 0x9c0198277003e 0x5e01e80070052 0x38c30881a901a9)))) (q (q (q (w 0x69200cc01f0026 0x6402e801d8086 0xdcc0b084650d46 0x71c2a4802304ea) (w 0x5c01e8007002a 0x17413a801c802b 0x7c00981c7012e 0x9dc00b800706e6)) (q (w 0x76200ac03d002a 0x62a00bc4670862 0xcbc27f4019865e 0x4cc036401d83b2) (w 0x9e0ab806c8047 0x1b2014c15300d9 0x155403640338d72 0xfe366806c807b))) (q (q (w 0x1b2020c1430da9 0x50c01b4043813e 0x1160a186c6806f 0x4a023c0db00d9) (w 0x111c2f94013803e 0x17d40e481df004a 0x600a8000804b 0x12a024c5490009)) (q (w 0x1ac027404b8be2 0x3407f813d0262 0x18d40d381ab005e 0x17c08881a10c2a) (w 0x78435a400d82c6 0x16340838592805f 0x16442cd85950b12 0x14e3d88138809f))))) (q (q (q (q (w 0x185202bc0ff0195 0xbf202dc12902b6 0x90202fc2f50c7e 0x63a000c001002a) (w 0x180200ac16108ca 0x2030c5eb047e 0x1c34000406982fa 0x1b60c0800080d7)) (q (w 0x2041c0bd0001 0x8540004089841a 0x26610980008123 0x204fc0cd0001) (w 0x83c00040a183e6 0x2e606480008153 0x205dc1f50001 0x8c00040bd83ee))) (q (q (w 0x30e0f880008047 0x2064c6850001 0x6c4000403d807a 0x10602080008197) (w 0x2022c0450001 0xc0004047808e 0x8601080008007 0x2066c1e50001)) (q (w 0x12ac00040cf83da 0x1de03b800081a7 0x206ac1410001 0x6fc00040db86aa) (w 0x604e800081bb 0x2762d882710bad 0x812071c2a300e6 0x1ec2c940e58802)))) (q (q (q (w 0x177411f85d480f7 0x22424840e78ba6 0x39e07385d681d7 0x15605d819d00a9) (w 0x1aa202fc0d500bd 0x752014c06b0052 0x4c01e82790536 0x1cc01c816108ca)) (q (w 0x1ec04b80c6807b 0x12640a781c70026 0xa4039803902ce 0x4940354029807a) (w 0x67a014c029007b 0x27c0158191010a 0x5401480d507fa 0xe40e38013012e))) (q (q (w 0x21604f803a80f7 0x69404280e303a9 0x119430f802900f6 0x4c00f816102ce) (w 0x152408540298072 0x71c00980970026 0xe4066807b800a 0x74c11740cd8052)) (q (w 0xc4406780a10186 0x1ec066802900e6 0x1792014c0390052 0x39c07281ff03a2) (w 0x1db401c801480f7 0x4c01481c905a6 0xcc0ed40c3803e 0x1fa014c0290186))))))) (q (q (q (q (q (q (w 0x30e0148033800e 0xa403680910179 0x5cc0b780aa817b 0x38404a82e3052a) (w 0x1194009807b0546 0x12640568161049e 0x82c07380e502ce 0x4c047814f093a)) (q (w 0x119432c80e501ce 0x1dc03dc161049e 0xc4409280bd003e 0xa402380730072) (w 0x1392047c06b0186 0x3c416782d30a86 0x694047409581ea 0xfc3ae8008811f))) (q (q (w 0x1dc0138042807f 0xc4401482eb042e 0x23c050802300e6 0x10e03085f2804f) (w 0xa401f81b70135 0xfe04780a10046 0x10c01f803900f5 0xa402381250186)) (q (w 0x22013c02700e6 0xa401380cb00f2 0x23c01180730622 0x24405d4009834a) (w 0x8e014800900da 0x3c401580990175 0x1c0618039009e 0x59c24c80230012)))) (q (q (q (w 0x5ca013c0730052 0x38c0aa82010852 0x4c042809d0126 0x9c0ba8039003e) (w 0x53c127861f093a 0xa4003816102ce 0x8c039808f0162 0x8c05980548047)) (q (w 0x2403983110052 0x2540624009834a 0x1c00f80390392 0x23c05880730052) (w 0x1cc18881db0012 0x1622004c0810012 0x8e2c9858d03a2 0x9e18281a30ee1))) (q (q (w 0x58c12d84770295 0xa40e585b88053 0xde40c181670c82 0xd1c2c940298012) (w 0xe62c885990ab2 0x16640ec863f09dd 0x240a783f30b22 0x3431f80b6807f)) (q (w 0x71c00480f503de 0x110c32083f3007e 0x4c03e8167029e 0x1ec428d400d838e) (w 0xb201fc0090222 0x61419881ad04a2 0x164c10c8111047e 0xb62c8858f0b36))))) (q (q (q (q (w 0x5ec026806500a5 0x96c0d6814d0372 0x3c4053803f0ee2 0x2404b802d02c6) (w 0x1f424981c70026 0xfcc0b3861f0c82 0xc4090403f829e 0x7ac08b800f06be)) (q (w 0x5a2007c065036a 0x89408f813b0b1e 0x1642018c1a1036a 0x1640184043845a) (w 0x6840ac8233015e 0x65a018c1b7070a 0x10e40b340478222 0x13e046821a809b))) (q (q (w 0x8ba01ec03d008d 0x10a023c0890192 0x71c0048047007a 0xc4008800e80ab) (w 0xfec08485930b36 0x89408f81010b1e 0x4443b8804f035a 0xfcc00980970086)) (q (w 0xdbc0238009029e 0x3e10b81c700aa 0x1ac09280470051 0x18fc3c14011801e) (w 0x19a014c0d50b22 0x3c43c1803f0a92 0x11c2f685910bce 0x71a018c00f0022)))) (q (q (q (w 0xf60188009007a 0x1dc4112802d0b29 0x187c0e38013012e 0xf40a783f302ce) (w 0x71c02380310222 0xb6004800f0022 0x414128804f01f5 0x4bc02b83150662)) (q (w 0x96c215805b030a 0x444013800d0072 0x24406a802901d2 0x190430f83f3005a) (w 0x3c0088167029e 0x360048013038e 0x16642c9845d0b29 0x463d8803a801f))) (q (q (w 0x1e92013c7b1081d 0x1412014c0d30152 0x77c281402d83be 0x53c04b80708063) (w 0xbac007859a8073 0x1a2007c07d0962 0x77c25b4037806e 0xb4018812308e6)) (q (w 0x35401b802b01da 0x25c00f81c9001e 0x12c40b08659038e 0x24009837700fa) (w 0xb60118012801f 0xc62ee80b50a49 0xde28e81d10a2d 0x2d406b86a50ba9)))))) (q (q (q (q (q (w 0x18c2398031006e 0x93c32c801f03ba 0x4c03e84b102c2 0xb406a87b10063) (w 0x4c1bb81c7012e 0x112016c00f0012 0x8bc0db811b02ea 0xe406a80310152)) (q (w 0x25c00f800f005a 0xddc0048013038e 0x3c10e8010801f 0x3c07882eb022a) (w 0x4404a80c68023 0x71c04b814f001e 0x12da007c3710026 0x25c04f81df0036))) (q (q (w 0x2c40048013038e 0x25c007800d002a 0xcc007c013038e 0x4c1bb80228023) (w 0x56008800f000e 0x14c0e887b10149 0x4c003802706ee 0xaa011c00f0022)) (q (w 0x9e07882fd0c7e 0x4c19381d109f9 0x702016c3a70a92 0xddc08c802d0a92) (w 0x3d4009807d094a 0x1c011802705ea 0xb60078011002a 0x9c01685490651)))) (q (q (q (w 0x3c00a80070046 0x6640fe401586e2 0x10c101824b0022 0x4c0078007002a) (w 0x10aa008c37d001f 0x3b427d8503003a 0x724012802b03be 0x5240a784310d56)) (q (w 0x440068379013e 0x1fc00380d5038e 0x3600780130012 0x103c01582a30069) (w 0x90402f800d0026 0x7607584f6802b 0x109a011c1f90b19 0x4c0b0824f08ca))) (q (q (w 0x5600680150046 0x1a042ed808b0039 0x87c00381c70026 0x1c0e3809701b6) (w 0x440a48431002a 0xdcc0098009001a 0x58c026400d801e 0x164400b804a801f)) (q (w 0x37c3c1401189de 0x1ec405b82f90022 0x140e383290eda 0x241bb801f0026) (w 0x21c2594011801a 0x7c1bb84ef0be2 0x3c27f40158026 0x24001805101ea))))) (q (q (q (q (w 0x540068001024a 0x34008836f000a 0x119414d82c48003 0x342778161028e) (w 0x624185827e801f 0x4ac060828f08fa 0x13dc08780d104da 0x1a8403782ed0ee2)) (q (w 0x17408d84590862 0x5840a481510412 0x3c07a84f909fa 0x14405b82f900ea) (w 0x71c194876d0f62 0x3400f8013000a 0x102002c0090002 0x2cc00480210146))) (q (q (w 0x21c00d400f801a 0xc00484ef0b16 0x7c00780b1001a 0x13da008c001000a) (w 0x3d404284fd01b2 0x3400180090026 0x1400f800f0162 0x62000c0110002)) (q (w 0x16542c885990222 0x2002c4ef0ab2 0xdcc002400f86fa 0xc0098009001e) (w 0xbc00680010512 0x1e0c088800a800b 0x71c0098009001e 0xa24001802f016e)))) (q (q (q (w 0x6002800d0002 0x6dc0de400381b6 0x33c1178159024a 0x1db400680890d52) (w 0x1c0e38111003e 0xa417380090002 0x1a4a002c00106ee 0x4001801f01aa)) (q (w 0xabc05f4003800a 0x2a406e822f0172 0x7c00680050006 0x22402240038002) (w 0x400680090106 0x3402480018006 0x101d6 0x0))) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h90 h95 h97 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2569789 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1504,Z3463,Z4167⟩,⟨Z512,(R u40 (R u34 Z1917 34) 40),Z3784,Z512⟩,⟨(R u18 (R u1 Z838 1) 18),(R u63 (R u15 Z2401 15) 63),Z3937,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 Z1262 90),(R u127 (R u119 Z2852 119) 127),Z4062,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z130 65),(R u16 Z1618 16),Z3547,(R u65 Z130 65)⟩,⟨Z558,Z2070,Z3847,Z558⟩,⟨(R u18 Z983 18),(R (R Z2616 u55 55) u59 59),Z3958,(R u18 Z983 18)⟩,⟨Z1343,(R Z2963 u125 125),Z4083,Z1343⟩⟩,⟨⟨Z306,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z3613,Z306⟩,⟨(R u15 Z633 15),(R u108 Z2198 108),Z3884,(R u15 Z633 15)⟩,⟨(R u18 Z1094 18),Z2700,Z4020,(R u18 Z1094 18)⟩,⟨Z1403,(R (R Z3096 u44 44) u59 59),Z4114,Z1403⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u108 (R u98 Z1839 98) 108),Z3719,(R (R Z401 u80 80) u104 104)⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R Z2300 u46 46) u61 61),Z3916,(R u16 (R u15 Z725 15) 16)⟩,⟨Z1189,Z2763,Z4040,Z1189⟩,⟨Z1453,(R u63 Z3269 63),Z4147,Z1453⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1516,Z3489,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z521,Z1958,Z3792,Z521⟩,⟨Z922,Z2511,Z3943,Z922⟩,⟨Z1273,(R Z2881 u55 55),Z4067,Z1273⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1643,Z3572,(R (R Z190 u66 66) u84 84)⟩,⟨Z565,Z2102,Z3860,Z565⟩,⟨Z1027,(R u119 Z2627 119),Z3985,Z1027⟩,⟨(R (R Z1364 u31 31) u59 59),Z2971,Z4097,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z314 15),Z1754,Z3632,(R u15 Z314 15)⟩,⟨Z650,(R u112 (R u108 Z2255 108) 112),Z3896,Z650⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),Z4026,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1414,(R (R Z3198 u46 46) u61 61),Z4120,Z1414⟩⟩,⟨⟨(R u1 Z417 1),Z1854,Z3733,(R u1 Z417 1)⟩,⟨(R u15 Z742 15),(R u112 (R u110 Z2357 110) 112),Z3922,(R u15 Z742 15)⟩,⟨Z1208,Z2793,Z4047,Z1208⟩,⟨(R (R Z1470 u31 31) u61 61),Z3318,Z4155,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1530,Z3506,(R u1 Z101 1)⟩,⟨Z528,(R (R Z2006 u104 104) u111 111),Z3823,Z528⟩,⟨Z935,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3947,Z935⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2933 u59 59) u61 61),Z4073,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3579,(R u1 Z207 1)⟩,⟨Z618,(R (R Z2114 u97 97) u106 106),Z3873,Z618⟩,⟨Z1048,Z2654,Z3997,Z1048⟩,⟨(R (R Z1390 u95 95) u123 123),(R u90 Z2995 90),Z4104,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z320 15),Z1766,Z3641,(R u15 Z320 15)⟩,⟨(R Z667 u79 79),(R u112 (R u108 Z2267 108) 112),Z3906,(R Z667 u79 79)⟩,⟨Z1156,(R u119 Z2727 119),Z4031,Z1156⟩,⟨(R u90 Z1423 90),(R u110 Z3220 110),Z4125,(R u90 Z1423 90)⟩⟩,⟨⟨(R u1 Z426 1),Z1872,Z3739,(R u1 Z426 1)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u112 (R u110 Z2369 110) 112),Z3926,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1228,(R u127 (R u119 Z2837 119) 127),Z4051,Z1228⟩,⟨Z1481,Z3331,Z4159,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 Z1539 90),Z3539,(R u65 Z125 65)⟩,⟨Z541,(R (R u40 Z2033 40) u48 48),Z3830,Z541⟩,⟨Z961,(R u34 (R u18 Z2561 18) 34),Z3953,Z961⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2948,Z4077,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1668 1) 34),Z3591,Z244⟩,⟨Z628,(R (R Z2191 u44 44) u59 59),Z3880,Z628⟩,⟨(R (R Z1072 u81 81) u86 86),Z2665,Z4015,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1399,Z3082,Z4110,Z1399⟩⟩,⟨⟨Z353,(R u40 (R u34 Z1800 34) 40),Z3686,Z353⟩,⟨(R u110 Z706 110),Z2291,Z3912,(R u110 Z706 110)⟩,⟨Z1182,Z2755,Z4035,Z1182⟩,⟨(R u90 Z1433 90),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4130,(R u90 Z1433 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1901 u97 97),Z3765,(R u65 Z449 65)⟩,⟨(R u16 Z788 16),(R u63 Z2394 63),Z3932,(R u16 Z788 16)⟩,⟨Z1248,(R u127 (R u119 Z2846 119) 127),Z4057,Z1248⟩,⟨(R (R Z1497 u95 95) u125 125),Z3339,Z4163,(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1509,Z3465,(R u65 Z24 65)⟩,⟨Z516,(R u110 (R u98 Z1936 98) 110),Z3787,Z516⟩,⟨(R u18 (R u1 Z840 1) 18),(R u63 (R u15 Z2402 15) 63),Z3938,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1264 90),(R u119 Z2855 119),Z4063,(R u90 Z1264 90)⟩⟩,⟨⟨Z146,(R u16 Z1620 16),Z3553,Z146⟩,⟨(R Z560 u79 79),Z2076,Z3854,(R Z560 u79 79)⟩,⟨(R u18 Z985 18),(R (R Z2619 u55 55) u59 59),Z3959,(R u18 Z985 18)⟩,⟨Z1344,(R (R Z2964 u123 123) u125 125),Z4091,Z1344⟩⟩,⟨⟨(R u15 Z308 15),Z1746,Z3614,(R u15 Z308 15)⟩,⟨(R u15 Z634 15),(R u108 Z2200 108),Z3885,(R u15 Z634 15)⟩,⟨Z1129,Z2707,Z4022,Z1129⟩,⟨Z1404,(R (R Z3119 u123 123) u128 128),Z4116,Z1404⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u108 (R u98 Z1840 98) 108),Z3721,(R (R Z403 u80 80) u104 104)⟩,⟨(R u16 (R u15 Z726 15) 16),(R Z2302 u61 61),Z3917,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1191,Z2767,Z4044,Z1191⟩,⟨Z1455,(R u63 Z3271 63),Z4149,Z1455⟩⟩⟩,⟨⟨⟨Z88,Z1520,Z3491,Z88⟩,⟨Z522,Z1971,Z3801,Z522⟩,⟨Z924,Z2512,Z3944,Z924⟩,⟨Z1274,(R (R Z2911 u104 104) u128 128),Z4068,Z1274⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1653 u80 80) u95 95),Z3574,(R (R Z191 u66 66) u84 84)⟩,⟨(R u108 Z606 108),Z2106,Z3861,(R u108 Z606 108)⟩,⟨Z1037,(R u119 Z2633 119),Z3987,Z1037⟩,⟨(R (R Z1366 u31 31) u59 59),Z2977,Z4099,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z315 15),Z1763,Z3635,(R u15 Z315 15)⟩,⟨Z652,(R u112 (R u108 Z2256 108) 112),Z3901,Z652⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),Z4028,(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1415 u26 26),(R Z3199 u61 61),Z4121,(R Z1415 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),Z1860,Z3735,(R u1 Z420 1)⟩,⟨(R (R u15 Z750 15) u31 31),(R u112 (R u110 Z2358 110) 112),Z3923,(R (R u15 Z750 15) u31 31)⟩,⟨Z1216,(R (R Z2802 u86 86) u114 114),Z4048,Z1216⟩,⟨(R (R Z1471 u31 31) u61 61),Z3325,Z4156,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 Z1532 90),Z3524,(R u1 Z103 1)⟩,⟨(R u15 Z529 15),(R u40 Z2014 40),Z3826,(R u15 Z529 15)⟩,⟨Z937,(R u34 (R u18 Z2551 18) 34),Z3949,Z937⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2934 u59 59) u61 61),Z4074,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3582,(R u1 Z211 1)⟩,⟨(R u15 Z621 15),(R (R Z2115 u97 97) u106 106),Z3874,(R u15 Z621 15)⟩,⟨Z1063,Z2655,Z4005,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),(R u90 Z2998 90),Z4106,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z330,Z1790,Z3666,Z330⟩,⟨(R Z668 u79 79),(R u112 (R u108 Z2268 108) 112),Z3907,(R Z668 u79 79)⟩,⟨(R u119 Z1159 119),(R u119 Z2730 119),Z4032,(R u119 Z1159 119)⟩,⟨Z1426,(R u110 Z3223 110),Z4127,Z1426⟩⟩,⟨⟨(R u65 Z443 65),Z1874,Z3741,(R u65 Z443 65)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u112 (R u110 Z2370 110) 112),Z3928,(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u127 (R u119 Z2840 119) 127),Z4053,(R (R Z1231 u84 84) u86 86)⟩,⟨Z1490,Z3333,Z4160,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1542,Z3540,(R u65 Z126 65)⟩,⟨Z546,Z2064,Z3835,Z546⟩,⟨(R (R Z966 u81 81) u84 84),Z2594,Z3955,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2959 u123 123) u125 125),Z4078,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1669 1) 34),Z3594,Z275⟩,⟨(R u15 Z630 15),(R (R Z2193 u44 44) u59 59),Z3881,(R u15 Z630 15)⟩,⟨(R u18 Z1077 18),Z2678,Z4017,(R u18 Z1077 18)⟩,⟨Z1400,(R (R Z3092 u44 44) u59 59),Z4111,Z1400⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R u34 Z1802 34),Z3691,(R u40 (R u16 Z373 16) 40)⟩,⟨(R u110 Z715 110),Z2294,Z3913,(R u110 Z715 110)⟩,⟨Z1184,Z2757,Z4036,Z1184⟩,⟨Z1439,(R u63 Z3265 63),Z4131,Z1439⟩⟩,⟨⟨(R u65 Z450 65),(R Z1903 u97 97),Z3771,(R u65 Z450 65)⟩,⟨(R u16 Z789 16),(R u63 Z2396 63),Z3934,(R u16 Z789 16)⟩,⟨Z1251,(R u127 (R u119 Z2847 119) 127),Z4059,Z1251⟩,⟨(R (R Z1499 u95 95) u125 125),Z3341,Z4164,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,Z3467,(R u65 Z25 65)⟩,⟨(R u15 Z518 15),(R u110 (R u98 Z1948 98) 110),Z3789,(R u15 Z518 15)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2488,Z3939,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 Z1265 90),Z2859,Z4064,(R u90 Z1265 90)⟩⟩,⟨⟨Z172,(R u16 Z1623 16),Z3559,Z172⟩,⟨(R Z561 u79 79),Z2077,Z3858,(R Z561 u79 79)⟩,⟨Z1023,(R (R Z2620 u55 55) u59 59),Z3960,Z1023⟩,⟨Z1355,Z2965,Z4093,Z1355⟩⟩,⟨⟨(R u15 Z309 15),Z1751,Z3619,(R u15 Z309 15)⟩,⟨Z637,(R (R Z2222 u111 111) u123 123),Z3886,Z637⟩,⟨Z1130,Z2710,Z4023,Z1130⟩,⟨Z1412,Z3188,Z4118,Z1412⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u98 Z1841 98),Z3722,(R (R Z404 u80 80) u104 104)⟩,⟨(R u15 Z735 15),Z2320,Z3918,(R u15 Z735 15)⟩,⟨Z1192,Z2768,Z4045,Z1192⟩,⟨Z1464,(R u63 Z3273 63),Z4153,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 Z1527 90),Z3495,(R u1 Z99 1)⟩,⟨(R u15 Z524 15),Z1973,Z3803,(R u15 Z524 15)⟩,⟨Z926,Z2513,Z3945,Z926⟩,⟨Z1277,Z2912,Z4069,Z1277⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1654 u95 95) u128 128),Z3575,(R u1 Z205 1)⟩,⟨(R u108 Z611 108),(R (R Z2111 u97 97) u106 106),Z3866,(R u108 Z611 108)⟩,⟨Z1038,Z2647,Z3993,Z1038⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2990 u26 26),Z4101,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z317 15),Z1764,Z3637,(R u15 Z317 15)⟩,⟨Z654,(R u108 Z2258 108),Z3902,Z654⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2724 u55 55) u61 61),Z4029,(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1420 u26 26),(R (R Z3200 u46 46) u61 61),Z4122,(R Z1420 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),Z1866,Z3737,(R u1 Z421 1)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u112 (R u110 Z2359 110) 112),Z3924,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1217,(R (R Z2804 u86 86) u114 114),Z4049,Z1217⟩,⟨(R (R Z1473 u31 31) u61 61),Z3327,Z4157,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z113,(R u90 Z1533 90),Z3536,Z113⟩,⟨(R u15 Z530 15),(R u40 Z2017 40),Z3828,(R u15 Z530 15)⟩,⟨Z938,(R u34 (R u18 Z2557 18) 34),Z3950,Z938⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z2935 u59 59) u61 61),Z4075,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),Z3586,(R u65 Z237 65)⟩,⟨(R u15 Z622 15),Z2170,Z3875,(R u15 Z622 15)⟩,⟨Z1064,Z2656,Z4007,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),(R u90 Z3004 90),Z4108,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z333,(R Z1796 u97 97),Z3670,Z333⟩,⟨Z671,(R u108 (R Z2273 u106 106) 108),Z3908,Z671⟩,⟨(R u119 Z1162 119),(R u119 Z2739 119),Z4033,(R u119 Z1162 119)⟩,⟨Z1427,(R (R Z3225 u125 125) u128 128),Z4128,Z1427⟩⟩,⟨⟨(R u65 Z446 65),Z1875,Z3756,(R u65 Z446 65)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u112 (R u110 Z2371 110) 112),Z3929,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1235,(R u127 (R u119 Z2841 119) 127),Z4054,Z1235⟩,⟨(R (R Z1495 u95 95) u125 125),Z3335,Z4161,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1606,Z3542,(R u65 Z128 65)⟩,⟨Z548,Z2065,Z3837,Z548⟩,⟨(R u18 Z972 18),Z2598,Z3956,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2960 u123 123) u125 125),Z4079,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z277,(R u34 (R Z1729 u2 2) 34),Z3595,Z277⟩,⟨(R u15 Z631 15),(R (R Z2195 u44 44) u59 59),Z3882,(R u15 Z631 15)⟩,⟨(R u18 Z1081 18),(R (R Z2696 u84 84) u114 114),Z4018,(R u18 Z1081 18)⟩,⟨Z1401,(R Z3093 u59 59),Z4112,Z1401⟩⟩,⟨⟨Z382,(R u40 (R u34 Z1811 34) 40),Z3703,Z382⟩,⟨(R u110 Z717 110),(R (R Z2297 u46 46) u61 61),Z3914,(R u110 Z717 110)⟩,⟨Z1186,Z2761,Z4038,Z1186⟩,⟨Z1447,(R u63 Z3266 63),Z4132,Z1447⟩⟩,⟨⟨(R u65 Z452 65),Z1905,Z3773,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u63 (R u15 Z2398 15) 63),Z3935,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1259 u26 26),(R u127 (R u119 Z2849 119) 127),Z4060,(R Z1259 u26 26)⟩,⟨Z1500,Z3349,Z4165,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1515,Z3488,(R u65 Z28 65)⟩,⟨(R u15 Z519 15),(R u110 (R u98 Z1949 98) 110),Z3791,(R u15 Z519 15)⟩,⟨Z917,Z2499,Z3941,Z917⟩,⟨(R u90 Z1268 90),(R u40 Z2871 40),Z4065,(R u90 Z1268 90)⟩⟩,⟨⟨Z185,(R Z1628 u31 31),Z3560,Z185⟩,⟨(R Z563 u79 79),Z2089,Z3859,(R Z563 u79 79)⟩,⟨Z1025,Z2624,Z3981,Z1025⟩,⟨(R (R Z1363 u31 31) u59 59),Z2966,Z4095,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z310,Z1752,Z3620,Z310⟩,⟨Z638,(R u112 (R u108 Z2254 108) 112),Z3895,Z638⟩,⟨Z1141,Z2719,Z4024,Z1141⟩,⟨Z1413,Z3195,Z4119,Z1413⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z1852,Z3724,(R (R Z405 u80 80) u104 104)⟩,⟨(R u15 Z739 15),(R (R Z2328 u111 111) u125 125),Z3920,(R u15 Z739 15)⟩,⟨Z1200,Z2781,Z4046,Z1200⟩,⟨(R (R Z1469 u31 31) u61 61),Z3317,Z4154,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1529,Z3496,(R u1 Z100 1)⟩,⟨(R u15 Z525 15),(R Z1984 u55 55),Z3806,(R u15 Z525 15)⟩,⟨Z934,Z2525,Z3946,Z934⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2922,Z4071,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3578,(R u1 Z206 1)⟩,⟨(R Z612 u80 80),(R (R Z2112 u97 97) u106 106),Z3868,(R Z612 u80 80)⟩,⟨Z1039,Z2652,Z3995,Z1039⟩,⟨(R (R Z1389 u95 95) u123 123),Z2992,Z4103,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z318 15),Z1765,Z3639,(R u15 Z318 15)⟩,⟨Z664,(R u112 (R u108 Z2266 108) 112),Z3903,Z664⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),Z4030,(R (R Z1155 u31 31) u55 55)⟩,⟨(R u90 Z1421 90),(R (R Z3201 u46 46) u61 61),Z4123,(R u90 Z1421 90)⟩⟩,⟨⟨(R u1 Z423 1),Z1867,Z3738,(R u1 Z423 1)⟩,⟨(R u16 (R u15 Z779 15) 16),(R u110 Z2365 110),Z3925,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1218,(R u127 (R u119 Z2834 119) 127),Z4050,Z1218⟩,⟨Z1478,Z3328,Z4158,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 Z1538 90),Z3538,(R u65 Z115 65)⟩,⟨(R u15 Z531 15),(R u40 Z2021 40),Z3829,(R u15 Z531 15)⟩,⟨Z960,(R u34 (R u18 Z2560 18) 34),Z3951,Z960⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2938 u59 59) u61 61),Z4076,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z3589,(R u65 Z239 65)⟩,⟨Z627,Z2185,Z3876,Z627⟩,⟨(R (R Z1071 u81 81) u86 86),Z2664,Z4009,(R (R Z1071 u81 81) u86 86)⟩,⟨Z1394,Z3071,Z4109,Z1394⟩⟩,⟨⟨Z336,Z1799,Z3684,Z336⟩,⟨(R u16 Z674 16),Z2276,Z3910,(R u16 Z674 16)⟩,⟨(R u119 Z1168 119),Z2753,Z4034,(R u119 Z1168 119)⟩,⟨(R u90 Z1432 90),(R u63 Z3235 63),Z4129,(R u90 Z1432 90)⟩⟩,⟨⟨(R u65 Z447 65),Z1882,Z3763,(R u65 Z447 65)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u110 (R Z2380 u106 106) 110),Z3930,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1247,(R u127 (R u119 Z2843 119) 127),Z4055,Z1247⟩,⟨(R (R Z1496 u95 95) u125 125),Z3337,Z4162,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1617,Z3543,(R u65 Z129 65)⟩,⟨Z554,Z2067,Z3840,Z554⟩,⟨(R u18 Z981 18),(R (R Z2615 u55 55) u59 59),Z3957,(R u18 Z981 18)⟩,⟨Z1341,(R (R Z2961 u123 123) u125 125),Z4081,Z1341⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z3596,Z300⟩,⟨(R u15 Z632 15),(R Z2196 u59 59),Z3883,(R u15 Z632 15)⟩,⟨(R u18 Z1083 18),(R (R Z2697 u84 84) u114 114),Z4019,(R u18 Z1083 18)⟩,⟨Z1402,(R (R Z3094 u44 44) u59 59),Z4113,Z1402⟩⟩,⟨⟨Z385,(R u108 (R u98 Z1827 98) 108),Z3718,Z385⟩,⟨(R Z718 u80 80),(R (R Z2299 u46 46) u61 61),Z3915,(R Z718 u80 80)⟩,⟨Z1187,Z2762,Z4039,Z1187⟩,⟨Z1452,(R u63 Z3268 63),Z4145,Z1452⟩⟩,⟨⟨Z455,(R u40 (R u34 Z1906 34) 40),Z3774,Z455⟩,⟨(R u18 (R u1 Z836 1) 18),(R u63 Z2399 63),Z3936,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1260 u26 26),(R u127 (R u119 Z2850 119) 127),Z4061,(R Z1260 u26 26)⟩,⟨Z1503,Z3462,Z4166,Z1503⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
