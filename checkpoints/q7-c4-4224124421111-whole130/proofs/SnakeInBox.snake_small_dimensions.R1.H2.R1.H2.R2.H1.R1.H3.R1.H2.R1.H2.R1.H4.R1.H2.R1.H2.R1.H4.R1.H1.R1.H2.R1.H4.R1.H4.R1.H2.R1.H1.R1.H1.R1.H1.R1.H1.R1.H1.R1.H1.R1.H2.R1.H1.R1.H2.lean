import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569485 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695688745) (lf 5973401685) (lf 8657969217)) (node (lf 1543675923) (lf 100617260679318) (lf 5973352481) (lf 3547567)) (node (lf 6107127827) (lf 1468229558448218118) (lf 1630361895557480490) (lf 3342709)) (node (lf 96218610196615) (lf 131955422724240) (lf 134706483716307) (lf 126456051843126))) (node (node (lf 13356032135) (lf 132504104607913) (lf 1117012018962530504) (lf 3244303)) (node (lf 117108525670547) (lf 66524816023593) (lf 57731273482279) (lf 3162451)) (node (lf 1286173) (lf 13490512009) (lf 68726792478797) (lf 3539327)) (node (lf 3825606697) (lf 120410819158163) (lf 13724936101522781667380) (lf 119859653066816))) (node (node (lf 2885902347) (lf 11289920815357093109778) (lf 999920078253801626) (lf 3309861)) (node (lf 47832446984199) (lf 12953542837) (lf 1071984270166999206) (lf 3440993)) (node (lf 1318945) (lf 128656552321162) (lf 16175194343) (lf 85772107743256)) (node (lf 58827026554891) (lf 16443416787) (lf 66527500640313) (lf 126458199326806))) (node (node (lf 139271) (lf 3825639445) (lf 121510733455517) (lf 3522871)) (node (lf 119307817394327) (lf 1441222253865271344) (lf 132506789404841) (lf 3539307)) (node (lf 88521156264080) (lf 15906611405) (lf 132507057856721) (lf 1277980)) (node (lf 26941189349415) (lf 122610110882003) (lf 139104664527069) (lf 138553901154406)))) (node (node (node (lf 9799024774) (lf 35737416605713) (lf 8120901717) (lf 3195139)) (node (lf 5570256915) (lf 12282282134) (lf 1585337443484827680) (lf 3260741)) (node (lf 50031738707987) (lf 117661167575174) (lf 131407411962027) (lf 3449251)) (node (lf 127004935774343) (lf 63228026200147) (lf 134156727894226) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 1080969475564880040) (lf 51133398278171) (lf 3277083)) (node (lf 954862087519248530) (lf 94300641436780481642561560) (lf 1612345848116068390) (lf 3342675)) (node (lf 10537361557) (lf 14564270217) (lf 62129722466349) (lf 100065222246416)) (node (lf 11342766217) (lf 133605361344659) (lf 136905641320629) (lf 133053792796736))) (node (node (lf 13624254603) (lf 133603213615283) (lf 6241869909) (lf 3244331)) (node (lf 100615582834823) (lf 16980074677) (lf 1908841) (lf 3309923)) (node (lf 2214797329) (lf 6241787981) (lf 16040911023) (lf 1245208)) (node (lf 129205167055019) (lf 16443482325) (lf 13872528070709319761976) (lf 136353804124246))) (node (node (lf 1215997189231296518) (lf 16443154611) (lf 139103053717661) (lf 3309881)) (node (lf 7969714099905612644488) (lf 12953452704) (lf 136905372803241) (lf 3285391)) (node (lf 1482921) (lf 1712209) (lf 1085498367919390896) (lf 128653330300956)) (node (lf 1360113478899417126) (lf 122610110881943) (lf 139104597410012) (lf 138554169589866)))) (node (node (node (lf 581639) (lf 62126769446929) (lf 8120901657) (lf 3326211)) (node (lf 10403111059) (lf 35737953558569) (lf 194621209362531) (lf 3211591)) (node (lf 102814874558603) (lf 5436416071) (lf 1071986469458690218) (lf 3391869)) (node (lf 127005875298439) (lf 63227757748243) (lf 2007157) (lf 119859250413626))) (node (node (lf 900803498022609030) (lf 63225610018867) (lf 1558295504352788506) (lf 3359007)) (node (lf 3691192343) (lf 172627285393434) (lf 128108608643239) (lf 3539287)) (node (lf 14832378013) (lf 58829979607051) (lf 132507057873101) (lf 117657408552976)) (node (lf 15637749897) (lf 5973385299) (lf 139104933028021) (lf 1785946))) (node (node (lf 909820593553113227) (lf 133602945163411) (lf 68725718605853) (lf 3359023)) (node (lf 118209782145159) (lf 16980123805) (lf 66527500755017) (lf 3506535)) (node (lf 270353) (lf 7315496973) (lf 62129722695729) (lf 128653061865496)) (node (lf 128654538793098) (lf 1761367) (lf 16712106200) (lf 131956025983066))) (node (node (lf 114910844559501) (lf 31339772796967) (lf 1135028616763703452) (lf 3522875)) (node (lf 972865490711117960) (lf 1745097) (lf 1080992019110232232) (lf 3506545)) (node (lf 56628003282983) (lf 5436416017) (lf 64329148555347) (lf 138548935098396)) (node (lf 1071953480082866342) (lf 118211661586583) (lf 8658067577) (lf 136355683172466)))) (node (node (node (lf 11208302727) (lf 106114751783057) (lf 119311441666201) (lf 3514795)) (node (lf 14161240211) (lf 66524279136281) (lf 16242229475) (lf 3260747)) (node (lf 120409073868939) (lf 7047094345) (lf 1941613) (lf 3408255)) (node (lf 1035927981531652230) (lf 12470512453668838203410) (lf 68727329415221) (lf 136351925076026))) (node (node (lf 106507) (lf 63225878470707) (lf 122610245066907) (lf 3178789)) (node (lf 47832446984211) (lf 12550824091) (lf 131407143526567) (lf 3342685)) (node (lf 270363) (lf 120410282221707) (lf 131957302051020) (lf 131951059927056)) (node (lf 58827026571307) (lf 7852499029) (lf 1135043461982617780) (lf 1982578))) (node (node (lf 112710479126669) (lf 1089973376486105234) (lf 6241755165) (lf 3277107)) (node (lf 1253401) (lf 138550948823196) (lf 13282196222757367775272) (lf 3309929)) (node (lf 88521223381137) (lf 13758980237) (lf 13577380161132188991536) (lf 138548666662936)) (node (lf 3288702989) (lf 1540279456911474758) (lf 14020102025498824900700) (lf 128658296356966))) (node (node (lf 936845489248239752) (lf 1396146674501828630) (lf 14967062742) (lf 3440961)) (node (lf 3959660571) (lf 56630687899719) (lf 59930565173323) (lf 3506547)) (node (lf 56628003266567) (lf 132505178546321) (lf 1666395641519816786) (lf 105565330604086)) (node (lf 1450033) (lf 972895731106496662) (lf 8658034801) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 35737416622097) (lf 5973401673) (lf 1056833)) (node (lf 3422740499) (lf 12282380454) (lf 1585337443753328720) (lf 3178821)) (node (lf 3959644171) (lf 127008023060679) (lf 131407546245323) (lf 3252619)) (node (lf 127005338443943) (lf 1728595) (lf 134706483716275) (lf 128655075131446))) (node (node (lf 891803995751907463) (lf 132503030800529) (lf 977398781112287384) (lf 3178773)) (node (lf 99516339658901) (lf 66524816023577) (lf 56631493189671) (lf 3227987)) (node (lf 10478164982626875818004) (lf 14564335817) (lf 68726792478765) (lf 83572547584016)) (node (lf 7046832169) (lf 133605361377491) (lf 13724936103172250435636) (lf 126456722931776))) (node (node (lf 5033385995) (lf 102816619602099) (lf 990912328639266970) (lf 3326245)) (node (lf 84023517546404981246148614) (lf 12953542813) (lf 1044962122311188646) (lf 3490145)) (node (lf 2214830105) (lf 5436448843) (lf 16175194287) (lf 100065759117336)) (node (lf 10994520702001000833034) (lf 14295916693) (lf 13872528070710125199448) (lf 128657222615126))) (node (node (lf 385041) (lf 7852204085) (lf 139103053766861) (lf 3178809)) (node (lf 119307280507017) (lf 1441222253865271328) (lf 136904835915977) (lf 3178861)) (node (lf 105563922071704) (lf 14832738445) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 3288719403) (lf 119311441748167) (lf 16980549869) (lf 131957099724906)))) (node (node (node (lf 1105927) (lf 62126769446957) (lf 5973385241) (lf 3227907)) (node (lf 5570453523) (lf 100617260679318) (lf 1859683) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 126457260597382) (lf 131407411765419) (lf 3187075)) (node (lf 100617059360903) (lf 63227623530515) (lf 134156727894194) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 1080969475564830864) (lf 1558296054712647754) (lf 3375389)) (node (lf 1237015) (lf 1531963) (lf 1612345298024710182) (lf 3359063)) (node (lf 14832345243) (lf 15638012041) (lf 13429734148749316948012) (lf 102264245534736)) (node (lf 15637749927) (lf 981902380739747986) (lf 139104664576213) (lf 136352327729216))) (node (node (lf 11476885643) (lf 133602810945683) (lf 6241869901) (lf 3260715)) (node (lf 118207768879239) (lf 16980074653) (lf 66528037642343) (lf 3342691)) (node (lf 4362346521) (lf 7315529805) (lf 1080995317913796782) (lf 117657945423896)) (node (lf 129204361715851) (lf 14832803989) (lf 136905641238745) (lf 138552827412566))) (node (node (lf 1187857) (lf 1482901) (lf 139103053652125) (lf 3359035)) (node (lf 972865490711134356) (lf 630857) (lf 132506789159081) (lf 3375473)) (node (lf 1474728) (lf 7583965261) (lf 1085498367650955440) (lf 131951865233436)) (node (lf 97318524510375) (lf 119311441649815) (lf 3129472) (lf 133057014022256)))) (node (node (node (lf 4764917767) (lf 106114751783081) (lf 136903762043093) (lf 3350935)) (node (lf 12013723795) (lf 35737953558553) (lf 194621209395299) (lf 3342663)) (node (lf 120407060603019) (lf 5973286983) (lf 1071986469458493610) (lf 3416479)) (node (lf 819750800968704134) (lf 63228026183699) (lf 68727597867123) (lf 126456320278586))) (node (node (lf 900812294115631238) (lf 63225878454323) (lf 122610379350227) (lf 3408159)) (node (lf 5838675991) (lf 172627285327898) (lf 131407277777095) (lf 3359067)) (node (lf 10537312397) (lf 1486237360156401674) (lf 139104127639757) (lf 119856431841296)) (node (lf 1044931881915957384) (lf 6241820755) (lf 136905641074869) (lf 1884262))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 8389369941) (lf 3457327)) (node (lf 819738705199775878) (lf 16980025501) (lf 66527500754985) (lf 3178857)) (node (lf 532513) (lf 14027432139) (lf 62129722499121) (lf 131951596797976)) (node (lf 128655344099466) (lf 48934106587207) (lf 16712007896) (lf 133055537627226))) (node (node (lf 97317584773257) (lf 31339772796951) (lf 1135028616763637916) (lf 3350935)) (node (lf 1269787) (lf 1745101) (lf 1117020816129196200) (lf 3539313)) (node (lf 56628540153895) (lf 7583965201) (lf 64329148555315) (lf 1425454)) (node (lf 130853696299178) (lf 122609976533143) (lf 8658067569) (lf 138554706460786)))) (node (node (node (lf 13355786375) (lf 132504104607919) (lf 136903762043033) (lf 3547567)) (node (lf 14161436819) (lf 35737953542169) (lf 16242262243) (lf 3342667)) (node (lf 837755303000948874) (lf 14027399367) (lf 68727060930667) (lf 3441023)) (node (lf 1384489) (lf 120410953392339) (lf 68727597867093) (lf 138550948364346))) (node (node (lf 221195) (lf 63225610002451) (lf 999920078253867210) (lf 3195173)) (node (lf 3691175943) (lf 12550758555) (lf 127008828350631) (lf 3318163)) (node (lf 270359) (lf 129206375243915) (lf 138554371817676) (lf 133050571571216)) (node (lf 58827831877675) (lf 7852433429) (lf 2039929) (lf 2031736))) (node (node (lf 85771571798154) (lf 1482805) (lf 8389369885) (lf 3309875)) (node (lf 84122774184073) (lf 138551351476380) (lf 13282196226605859799080) (lf 3342697)) (node (lf 106113677893785) (lf 14832771277) (lf 13577380161132188794928) (lf 100066027552796)) (node (lf 7315267629) (lf 1540279456911474710) (lf 1711438235534524524) (lf 131956831289446))) (node (node (lf 936845490254913676) (lf 1396146674501730326) (lf 6241853521) (lf 3473729)) (node (lf 6107144219) (lf 56629748359175) (lf 1630362445917470794) (lf 3178869)) (node (lf 56628540137479) (lf 131955422757064) (lf 1666395641519816754) (lf 1490998)) (node (lf 35737416622125) (lf 999917878962077846) (lf 1056889) (lf 35737416622125))))) (node (node (node (node (lf 1204359) (lf 62126769446959) (lf 8120901719) (lf 3162371)) (node (lf 5570224147) (lf 12282380438) (lf 1585337443753328672) (lf 3195205)) (node (lf 6107127819) (lf 118210990497927) (lf 130307900334283) (lf 3375481)) (node (lf 100616656707719) (lf 50033618231379) (lf 134706483585203) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 132504104607889) (lf 1117012018828214424) (lf 3162391)) (node (lf 117108525703317) (lf 94298575369917379513745432) (lf 1612345848116297798) (lf 3277139)) (node (lf 10478164982626875817996) (lf 15638077641) (lf 68727060930637) (lf 85771570872336)) (node (lf 7046897705) (lf 120410953375891) (lf 139104933028083) (lf 128655746220096))) (node (node (lf 10403029131) (lf 100617462112403) (lf 999919527894007962) (lf 3211559)) (node (lf 100615582834835) (lf 16980123835) (lf 1071984270166769830) (lf 3514795)) (node (lf 4362346525) (lf 6241755211) (lf 16040943847) (lf 102264782405656)) (node (lf 10994736874783114616842) (lf 14832836821) (lf 13872528070710125199416) (lf 131955757547606))) (node (node (lf 385035) (lf 1482931) (lf 121510733389981) (lf 3211577)) (node (lf 119307817394313) (lf 1441222253865205792) (lf 136904835915945) (lf 3244397)) (node (lf 105563922071696) (lf 15906480269) (lf 1085498367919587504) (lf 119857237147676)) (node (lf 3288719399) (lf 119311441748119) (lf 16980549853) (lf 133056611369066)))) (node (node (node (lf 188423) (lf 35737416572945) (lf 8120901705) (lf 3260675)) (node (lf 10134659219) (lf 35737953558581) (lf 63229100089443) (lf 3342661)) (node (lf 102814874558611) (lf 126458200121478) (lf 129207851638955) (lf 3219847)) (node (lf 127005875364007) (lf 63228026216531) (lf 134156727763122) (lf 1523770))) (node (node (lf 110512261177481) (lf 1466419) (lf 1558296054712647706) (lf 3391773)) (node (lf 1677910035) (lf 32439015923739) (lf 131407277777123) (lf 3424599)) (node (lf 10805813397) (lf 8560262142083443769480) (lf 13429788193594314162220) (lf 105562780467216)) (node (lf 11879653513) (lf 1089988771796639890) (lf 139104664576181) (lf 138551351017536))) (node (node (lf 13624369291) (lf 102816619585683) (lf 8389369947) (lf 3309867)) (node (lf 118209782161559) (lf 12953493661) (lf 62129454243913) (lf 3424615)) (node (lf 270361) (lf 5436448781) (lf 1974385) (lf 119856968712216)) (node (lf 129205167022219) (lf 16443416725) (lf 136905574121688) (lf 126458467762266))) (node (node (lf 5436219409) (lf 2007221) (lf 1135028616763703500) (lf 3391803)) (node (lf 972861642219094152) (lf 178126521466952) (lf 136904835670185) (lf 3457393)) (node (lf 1368103) (lf 5436448785) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 131403519221927) (lf 122609976631495) (lf 1958111) (lf 136355548954736)))) (node (node (node (lf 4765048839) (lf 97318524493969) (lf 119311441764505) (lf 3449251)) (node (lf 14161207443) (lf 66524816023607) (lf 133606435250403) (lf 3195211)) (node (lf 120409073885339) (lf 7047028807) (lf 1062978719843958954) (lf 3359103)) (node (lf 1035923583082487942) (lf 12470404365078758055954) (lf 66528306159669) (lf 128655343566906))) (node (node (lf 900812294652502150) (lf 63225475784723) (lf 121510733439179) (lf 3490079)) (node (lf 3691175955) (lf 1414162721943142426) (lf 131407277777063) (lf 3391835)) (node (lf 14832345237) (lf 1486246156249423882) (lf 139104396091597) (lf 126453501706256)) (node (lf 1400875) (lf 7852433491) (lf 1117027414004367540) (lf 1917034))) (node (node (lf 112709673787531) (lf 837769598330101906) (lf 6241820701) (lf 3522863)) (node (lf 963853893275631750) (lf 105565599989916) (lf 66528037642313) (lf 3211625)) (node (lf 4362346525) (lf 14832738507) (lf 62129454063665) (lf 133051108442136)) (node (lf 3288703019) (lf 48934106587159) (lf 2072701) (lf 136354072559706))) (node (node (lf 792721505079361672) (lf 31339772698647) (lf 1135028616360984732) (lf 3375425)) (node (lf 1946378259) (lf 14228750536) (lf 1117024664621220008) (lf 3391859)) (node (lf 30239724199943) (lf 12396716465226405969936) (lf 64329148424243) (lf 138550143057966)) (node (lf 130853696299174) (lf 999917878962176198) (lf 1056893) (lf 138555109113976)))) (node (node (node (lf 11208417415) (lf 132503030849681) (lf 136903762026649) (lf 3383707)) (node (lf 10182981059645284720658) (lf 66524816023605) (lf 1892455) (lf 3211601)) (node (lf 981886983818403986) (lf 14564270279) (lf 62129722712141) (lf 3473791)) (node (lf 3825541159) (lf 133605092925651) (lf 68727597867061) (lf 1572928))) (node (node (lf 352267) (lf 11289668611578937106450) (lf 8191345281055680184474) (lf 3227941)) (node (lf 5838659591) (lf 102816351084699) (lf 131407143297191) (lf 3375457)) (node (lf 221207) (lf 129207314768011) (lf 138554573168844) (lf 136349106503696)) (node (lf 32438747488267) (lf 14564368595) (lf 66528306077785) (lf 2064508))) (node (node (lf 112160656171146) (lf 3825639475) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 119307280507029) (lf 1581121) (lf 136905372803303) (lf 3391851)) (node (lf 106113677893777) (lf 15906513101) (lf 13577380161131920359472) (lf 102265050841116)) (node (lf 7315234829) (lf 1540279456911376406) (lf 1711438235534524508) (lf 133056342933606))) (node (node (lf 936845490254913672) (lf 1396146124410372118) (lf 6241853473) (lf 3506497)) (node (lf 50031738724379) (lf 56630687883271) (lf 1630362445917470762) (lf 3277173)) (node (lf 10847144907794660253702) (lf 114912656949392) (lf 1666395641519685682) (lf 117659958689846)) (node (lf 62125695688749) (lf 999917328870719638) (lf 8658034753) (lf 62125695688749))))) (node (node (node (node (lf 1204363) (lf 62125695688721) (lf 5973401625) (lf 3187075)) (node (lf 3422773267) (lf 100617260679318) (lf 1585337443753263136) (lf 3227973)) (node (lf 6107389979) (lf 127008023044231) (lf 130307900334251) (lf 3424633)) (node (lf 127005875314855) (lf 63227757764691) (lf 133605898215603) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 864788446912512144) (lf 1794139) (lf 3244315)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 1612345848116297766) (lf 3293523)) (node (lf 10805813403) (lf 15638143177) (lf 68727060930605) (lf 95667175669776)) (node (lf 11879653543) (lf 133605092909203) (lf 136905641320661) (lf 131954281152576))) (node (node (lf 11476770955) (lf 133602945179827) (lf 1810525) (lf 3309863)) (node (lf 118207768879251) (lf 12550840477) (lf 1071983720075411622) (lf 3539297)) (node (lf 270365) (lf 7315497035) (lf 16040943791) (lf 105563317338136)) (node (lf 102816082649227) (lf 16443449557) (lf 13872528070710125068344) (lf 133055269191766))) (node (node (lf 385031) (lf 12148170901) (lf 139103053766813) (lf 3277113)) (node (lf 720660063086346376) (lf 11806492703664302850080) (lf 136905372803273) (lf 3342701)) (node (lf 160532187676712) (lf 8707854109071898132620) (lf 8892402629997261095088) (lf 126454307012636)) (node (lf 3154468903) (lf 122610110881991) (lf 16980484317) (lf 136355146301546)))) (node (node (node (lf 319495) (lf 62126769446953) (lf 5973286937) (lf 3293443)) (node (lf 12013707411) (lf 66524279136309) (lf 194620672491619) (lf 3162439)) (node (lf 120407060603027) (lf 1646665) (lf 1071986469458690250) (lf 3375485)) (node (lf 127005338427527) (lf 50033618214931) (lf 133605831098546) (lf 117660227125306))) (node (node (lf 110512261243017) (lf 32439284441139) (lf 1558296054712582170) (lf 3490077)) (node (lf 1677910023) (lf 172627285393450) (lf 128108608643271) (lf 3490135)) (node (lf 121506840682645) (lf 1663051) (lf 139104396091627) (lf 1179664)) (node (lf 15637815465) (lf 1089990970819895442) (lf 139104933028053) (lf 1753174))) (node (node (lf 13624500363) (lf 133603213631667) (lf 6241869853) (lf 3326251)) (node (lf 118209782145171) (lf 16980123829) (lf 62129454243881) (lf 3457383)) (node (lf 4362346513) (lf 7315628109) (lf 62129722695761) (lf 126454038577176)) (node (lf 102266259726474) (lf 9003002018649834406036) (lf 16712106216) (lf 128657491050586))) (node (node (lf 97316510998665) (lf 1499191) (lf 995415378645057692) (lf 3506491)) (node (lf 972865490711134344) (lf 1679561) (lf 1117024664621465768) (lf 3482023)) (node (lf 30239724216359) (lf 7583965257) (lf 1990771) (lf 136349911810076)) (node (lf 96768768688294) (lf 122609976631447) (lf 1949918) (lf 138554572243056)))) (node (node (node (lf 10134560903) (lf 132503030849705) (lf 136903762043081) (lf 3482023)) (node (lf 12013756563) (lf 66524279136297) (lf 15705358563) (lf 3244363)) (node (lf 120409073868947) (lf 5973352521) (lf 1071985919098699946) (lf 3383707)) (node (lf 1035927981128999046) (lf 12470512451469814947858) (lf 68727329415253) (lf 131953878499386))) (node (node (lf 1138699) (lf 32439284424723) (lf 121510733373595) (lf 3522847)) (node (lf 5838659603) (lf 12550824107) (lf 128108608413863) (lf 3490139)) (node (lf 8117288054694580748428) (lf 129207314784459) (lf 138554573168874) (lf 128652524994576)) (node (lf 32438747504683) (lf 5973385237) (lf 1135041812513849524) (lf 1966192))) (node (node (lf 112710479093899) (lf 1089971177462849682) (lf 8389369933) (lf 3162419)) (node (lf 963870385950048390) (lf 138551351525556) (lf 66528037642281) (lf 3228009)) (node (lf 4362346521) (lf 15906480331) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 7315234859) (lf 47834326425623) (lf 68727329366109) (lf 138553095848026))) (node (node (lf 936836693155217544) (lf 1396146674501828646) (lf 14967070935) (lf 3408193)) (node (lf 1946378251) (lf 1630279) (lf 1925227) (lf 3424627)) (node (lf 56628540203047) (lf 132505178579089) (lf 63228563054643) (lf 102266795671606)) (node (lf 130853629149350) (lf 999917878962176150) (lf 8658067521) (lf 130853629149350)))) (node (node (node (lf 13355901063) (lf 106114751733905) (lf 136903761928345) (lf 3162383)) (node (lf 86321931657363) (lf 35737953443865) (lf 57731273482311) (lf 3260753)) (node (lf 981886983818403978) (lf 15638012103) (lf 62129722712109) (lf 3506559)) (node (lf 7046766631) (lf 133605361361107) (lf 13724918087124272185396) (lf 117660629778496))) (node (node (lf 614411) (lf 11289920813158069854226) (lf 999920078253867162) (lf 3260709)) (node (lf 5838921751) (lf 102816283967642) (lf 1071984270166999238) (lf 3408225)) (node (lf 157232310468630) (lf 119860459298954) (lf 16175194347) (lf 138548129792016)) (node (lf 58827831894059) (lf 14832804051) (lf 66528305946681) (lf 119861129461846))) (node (node (lf 139275) (lf 7852171315) (lf 139103053766869) (lf 3424567)) (node (lf 88520954929289) (lf 35737953509409) (lf 132506789404873) (lf 3457387)) (node (lf 106113677861009) (lf 14027432077) (lf 132507192107217) (lf 105563585773596)) (node (lf 1433647) (lf 1540278906820018198) (lf 1711438235534458972) (lf 136354877866086))) (node (node (lf 7674638256168252833928) (lf 100617327796375) (lf 6241787937) (lf 3522881)) (node (lf 3959644179) (lf 1468220762355195910) (lf 1630362445917274154) (lf 3309941)) (node (lf 100617059377319) (lf 131955422757008) (lf 1666395090623021106) (lf 119858981978166)) (node (lf 35737416622121) (lf 1777753) (lf 1056881) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd23fbc3a307e9 0x18c39a47f98646 0x18c638b86308ff7 0x1d3a3fec13f0cea) (w 0x1c5c33a47ff8822 0x1fb420887529003 0x2016083813e9007 0x201e3ea879902a6)) (q (w 0x1f7a33fc61b0cfd 0x1c2438347ff8ffe 0x12fa405c6791013 0x106417a480d892a) (w 0x194638b8650901f 0x1c1e38387090d81 0x54c24448118912 0x205626585c29027))) (q (q (w 0x205e3e681070f25 0x17aa40cc6310d79 0x1c5230ec61d0e2a 0x207635e881b8e2e) (w 0x2086244881f8bd6 0x1902335c7170cd5 0x208e0b3868b0d76 0x185c367482585da)) (q (w 0x1c12413c4ab0d9f 0x20a62f5881b9036 0x6ac27a482b902a 0x20be1a987f8905b) (w 0x7da418c61b0c6d 0x5dc0f448338392 0x20de0c58288906b 0x81417348398192)))) (q (q (q (w 0x1f44227876a9077 0x20fe38f85ea907b 0x21062f5861b0e41 0x2ac14246378c6e) (w 0x211606583fa9087 0xb9c24485c10ab9 0x170633a86bd0dd6 0x195a423c2530011)) (q (w 0x59c11f86390e16 0x195e14a8276847f 0xc2a00cc0190069 0x19ac33a48498636) (w 0x54c17182af1097 0x14bc2b1484d8bea 0x214620d85d2909f 0x1e6a429c5a50b19))) (q (q (w 0x1e2a42ac7ad0586 0x215642a82d10596 0x215e38887130d7d 0x1b0a42cc4e70b99) (w 0x217633e885b8d8a 0x884174485f890e 0x185630a865e90c3 0x19da32fc819090d)) (q (w 0x22431c7110e26 0x1aca432c10f0226 0x219e35e86b38e2e 0x19b2434c6190cdd) (w 0x21a435b466d8e26 0x21ae432879090d3 0x21ac08681110011 0x1c6e38d85ea90d7))))) (q (q (q (q (w 0x203a420c8410cc1 0x185c329480f882a 0x47c003811c8ca7 0x47e38b865c823b) (w 0x19d232ec80b0b8d 0x8b4158486d823e 0x1ab638486ac90df 0x1952355c7170d55)) (q (w 0x118c17a46558c36 0x21c635586bc8e2f 0x18d2439c7130e21 0x106c2e846198c32) (w 0x21d60d5816a8c6b 0x59c332870d0c75 0x1996109816a8c77 0x190a43bc68305d9))) (q (q (w 0x208a309c1670c26 0x7da130c2ed04c2 0x16942e84643838e 0x174c2d488749047) (w 0x217417248798ba2 0x21f61d283f690f7 0x162a43fc1c90a25 0x6340fa48818b4a)) (q (w 0x1ad638986b49107 0x1dd63ba821b0fdd 0x22162fc86010f55 0x221e30185fb0f55) (w 0x9ac1e581350151 0xf2e1328282826b 0x19920f6c66503da 0x7da444c18d0796)))) (q (q (q (w 0x200438a488b831a 0x12a238ac5eb05ca 0x18ec15348018996 0x22362f68642854f) (w 0x4da447c2670151 0x71c0f9489188ca 0x159419284f29127 0x84c0fa48958ad2)) (q (w 0x3e43b3489782fe 0x1b1438f48998f26 0x17fc2fd87ec8e3f 0x31412682849137) (w 0xc8c193856a913b 0x228630b86ec913f 0xaca451c35d0a79 0x7e40fa48a5837e))) (q (q (w 0x1bde38486f6914f 0xb8a454c04700e9 0x1f32455c5dd10c6 0xb8a456c77f02ee) (w 0x1c2c30248af8cea 0x59c00086391163 0x22d60dc81c11167 0x1bd245bc4110b8d)) (q (w 0xa543d246f58e26 0x181400048b98fce 0x164c2be46058c0e 0xa4c14a87568c0f) (w 0x22f642582b29177 0x19c245fc16905b1 0x164c2ee461b8c36 0x22de14c88b68ce3)))))) (q (q (q (q (q (w 0x1c3a460c1770955 0x231615888c38cd6 0x231e025804d0a2d 0x15942b4832506f9) (w 0x232e29785109193 0x17a230bc6170cf5 0x6d40fb48cd8b22 0x7ca468c16d119f)) (q (w 0x185c37648d38392 0x235629785e88c2f 0x10ec38bc45f0e2d 0x15e428c88cc91af) (w 0x236608b843e919b 0x7ca36fc6ef0dbd 0x9b42da48db834e 0x8e415848dd8bd2))) (q (q (w 0x1b7638986dc91bf 0x1d2470c3c10759 0x8540fa48e3843e 0x239e246850091cb) (w 0x9da474c61b055d 0x1c2c35048eb82ee 0x1ef2476c6830d43 0xc7c0d948ef8b26)) (q (w 0x146c2ef48f18642 0x23d60da82be91e7 0x111247bc2990f55 0x146c2ad48f98746) (w 0x1b3638486cc91f7 0x1c2600e802107f9 0x13ca47ec3c505e9 0x23fe2b18569035e)))) (q (q (q (w 0x24061e3832905e9 0x1e92481c22d0515 0x13ea482c7a3091a 0x16442e64907919a) (w 0x72c0fb49098992 0x445886829217 0x151c24b468385da 0x8dc45948b18a92)) (q (w 0x9b42dc490d845e 0x162a488c5e5121f 0x93c14549138916 0x245e26485ce922b) (w 0x93c15f4919894e 0x24761e385e89237 0x247e3df80fd0ec5 0xbd2490c4ed0b99))) (q (q (w 0x180c3d6402d805a 0xc7418449238bea 0x21ee43d8484924b 0x11c623882f308e5) (w 0x1bc2239c3730911 0xe8c1fb46f18d8a 0x118c19b8440924f 0x211640788449253)) (q (w 0x10fc495c3c90b11 0x105c2e6492d873e 0xc741fb492f89da 0x344004493187fa) (w 0x7744124933819e 0xa7415083bb06a2 0x48c09285dd0bbe 0x19d4315870f05c6))))) (q (q (q (q (w 0x4fc40c848483bb 0x11141aa843e86a3 0x24d6059813e8c57 0xa1249bc24f0b1d) (w 0x206c2e34939848a 0x206e2c985c78bd6 0x1c6249dc81f0909 0x17ac215893d8d6a)) (q (w 0x77249fc5f5089a 0x7762fe814501f6 0x10fc21d804d0681 0x250e2fb82e29283) (w 0x16d613485850b69 0x19762fe865d05c5 0x15fa4a2c3610a75 0x170a4a3c501055a))) (q (q (w 0x15924a4c4c90b22 0x146c27d494b8442 0x253e26e856a929b 0xe161c783850d05) (w 0x1bbc1c7c71d0bd5 0x1c764a285628ddf 0x4fa4a2c8190911 0x20442e4495181f2)) (q (w 0x10ba408c4cb0822 0x236c0fb4953889a 0x10b4433848491b7 0x1844339869a90cf) (w 0x143a19ac001066a 0x1bc4361469b8a66 0x1bc6127858a8d87 0x2556266836f0aad)))) (q (q (q (w 0x4fa420c84104f1 0x251409f49578c6e 0x2566227893a928b 0x246a4adc05300a1) (w 0x1384260495d839a 0x87c174495f830e 0x258e223893a92c3 0x17aa4b2c1a70329)) (q (w 0x1c4438989678e32 0x1aba4b5c5db12d3 0xf7438fc5eb0e3e 0x25be31b880492db) (w 0xfe24b8c45b1275 0x25a42ec49738616 0xa224bbc44d12eb 0x113449d4979830a))) (q (q (w 0x1c44389871892f7 0x1a3634682ec8e23 0x1aba38cc0bf12d9 0x1c442ef46af8d8a) (w 0x73442347118bd6 0x95400381ce92fb 0x260630d872092ff 0x250a4c1c5eb056a)) (q (w 0x19824c2c6c70cfe 0x7c1fb46618d02 0x55c49d468187ea 0x2626330827c930f) (w 0x262e340830b07e9 0x2636010801f0511 0x155c376c6ef0dd9 0x263e00e81948ddf))))))) (q (q (q (q (q (q (w 0x260a4c8c283050a 0x5a44c74993820e 0x17ba4c7c283050a 0x2fc09f49958a7e) (w 0x20a641485c8932f 0xf6a4ccc4cb0949 0x17ba360c6c10d5a 0x13942e9499b8a8a)) (q (w 0x267e2d4816a933b 0x162a4d0c1cf0a2d 0xbb24d1c5a9048e 0x8418446878d0e) (w 0x269e25f89a58982 0x20b625f882d098d 0x17a24d4c4dd0b99 0x41c15a49ab8b4a))) (q (q (w 0x26be1f48878935b 0x174c4d8c1ab09e1 0x26d62c885dc9367 0x26de2d482470b19) (w 0x10924dcc107085d 0x26ee1fa83fd019a 0x10ea345c68b05d9 0x9a42dc49bd866e)) (q (w 0x170a4dfc5890b1e 0xddc2b447078e0e 0x12ac0cf84da9383 0x23b4176419f894a) (w 0x1ade36286b691db 0x17aa4e1c1190889 0x2fc13c49819302 0x271e29f88fe938b)))) (q (q (q (w 0x17a2052c0a5079d 0x261424249c988be 0x143c027833e930b 0x260415849cb8a22) (w 0x17ac40e8486939b 0x10b24e7c44d103b 0x73a49ec5eb127a 0x13742b149d1856e)) (q (w 0x27560b684a693a7 0xa0a4ebc29305cd 0x624ecc285003a 0x23c44740198352) (w 0x23e623b88f8911f 0x2052488c3c91221 0x180c40948158bf2 0x22de2fd88b69027))) (q (q (w 0x11ca4bcc0c912f1 0x180c43d44738bfe 0x276e2fb871490f7 0x1702408c5fb1021) (w 0x52440245c18bfa 0x183e30780008293 0x2308c6110001 0x182c00046098c12)) (q (w 0x630680008c17 0x59a306c63902cd 0x18fc0b346398c7a 0x59e32081668c7b) (w 0xbb231fc68505d9 0x1c842f542ed8d12 0x18b6389862c8bd7 0x1a3a317c6c50c5d))))) (q (q (q (q (w 0x1c2c30f46418e16 0x189638586248c3f 0x1822342c70d0d29 0x1c3431f46098e1a) (w 0x1a2638186a28c7f 0x182a347c7030dad 0x1c0c31c460b8e06 0x1a1e38186868c73)) (q (w 0x1a62325c6e90c95 0x1ba434f46958dd2 0x637480008d33 0xbb231ec6e90c79) (w 0x1aec35342ed8dd2 0x183e35d860e8d3f 0x193a345c6bb0d15 0x19cc308464f8ce6))) (q (q (w 0x16d61e085b48c23 0xb82339c5471215 0x17d44bd46a38bee 0x1aee2fa89ce8d4f) (w 0x259a362c0fd0561 0xd842b446d78d6a 0xeac04d858a8dd3 0x134426988248e07)) (q (w 0x1c3604a82848e17 0x264389c1d1057d 0x187433a4721800e 0x25ee33f82e49217) (w 0x156a4e7c6ed0ab5 0x183c32d49dd8c2e 0x1c7e38f83da93bf 0x24aa4f0c53511fd)))) (q (q (q (w 0xf042c7492b877e 0x15042f749e38b16 0x279e29d856293cb 0xeaa4d4c5a71351) (w 0x64414449e9812a 0x27764ee82e493d7 0x17224f6c90b05cd 0x16324f7c2e71016)) (q (w 0x27ce11689f18706 0x10ba489c22d1225 0x137438e49f58dae 0x273e28d89ce8e3b) (w 0x10fa4fbc1a70505 0x27ee07989f98706 0x74448d49fd87b6 0x280618383fc93ff))) (q (q (w 0xb8a501c9690bb9 0x2ac4ab490b9216 0x210e1168842940b 0x2092503c5910af1) (w 0x4fa504c5270a4a 0x14e42f44a0b81e6 0x17a2507c5af141b 0xe0c1fb4a118b5e)) (q (w 0x17742c885d09427 0x1c3604d870c942b 0x143a50bc2f707f9 0x55443d4a1986aa) (w 0xe5e47683969437 0x23b6234846b05e9 0x2962d5839d0149 0xa22373c6130dcd)))))) (q (q (q (q (q (w 0xf1448e4a1d830e 0x287e0ab82e2923b 0x12fa295c6e50a55 0x2886181854109be) (w 0x288e18f831b0ac5 0x28962b483250ac9 0x143a406c5451019 0x7e438a4a27892a)) (q (w 0x172413185a09453 0x16ac1ce85888b43 0x16862d085c29457 0x162a516c0cd07f5) (w 0x2141cc4a2f8b5a 0xe52518c3d907ba 0x28ce2bd85790116 0x28d629883370a1d))) (q (q (w 0x5aa51bc4770bdd 0x8941744a39859a 0x213a51ec15d1477 0x344500484f8a7e) (w 0xd3c1a284fa9403 0x28fe30986da868b 0x1212520c30307e9 0x44c47c485d90ba)) (q (w 0x46419e84409487 0x46419e8442948b 0x292644780ec948f 0x292e263831f0981) (w 0x272a4c7c98f0b71 0x293624a8a2706aa 0x95a527c30707f5 0xfd2528c2bf04ca)))) (q (q (q (w 0x197c09f4a239446 0xc8c193884e8cbf 0x14fc2978a2314a7 0x110404c83ac9447) (w 0x295e2df85dc94ab 0x1c820eec45103b9 0x14942ab47218136 0x150426f89e68a4b)) (q (w 0x2ac50949e785de 0x296e1c1857c94b3 0xd042204a5d845a 0xeb4003809914bf) (w 0x93c1414a619282 0x3c404680a894c7 0x118417a408d81de 0xd8429e4a6588ca))) (q (q (w 0x18e432481c494cf 0x29a601081928c93 0x241a535c5350bd1 0x10fc2208383065e) (w 0x130453484be920f 0x1c762a0871c94d3 0x24ec536c3ff0ba1 0x105c20982f494df)) (q (w 0x29ce02581ce94e3 0x269a527c0d1149d 0xbd253ac4bf063a 0x24ea20ec41f083a) (w 0xd6c3fc4a7787fe 0x139c2e947f9878a 0x29ee2db85d094f3 0xbd252aca550875))))) (q (q (q (q (w 0x43c21f4a7d8a66 0x2a062d885ce94ff 0x145234dc3370d35 0xcdc49485330576) (w 0x1262541c69b0bda 0x1bdc2bc4a858a8a 0x2a262468a878e36 0xa241e084b707f1)) (q (w 0x2a2e06685d30ba2 0x174a546c26d0b6d 0xa40774a8f89d2 0x2a4e1f384be9523) (w 0x26aa54ac5a90ba1 0x152c2f74a978e2e 0x2a6e058813e9533 0x2a761b083570875))) (q (q (w 0x27aa54fc4631355 0x2a7453849eb8192 0x2652550c3a308ee 0x9242c64aa387c2) (w 0x2a8454f4aa58b52 0x14d44d54a9f94e2 0x2a861cf871705ea 0x2642381c7030b11)) (q (w 0xc0694aa7849e 0x2aae0d784f09553 0x1742556c53105e9 0x97c2d14aaf8b5e) (w 0xbd212fc5790afe 0x284417a4a0f941e 0x29942204a118e2e 0xf6400983009563)))) (q (q (q (w 0x584174401387b6 0x2ace31f86908603 0x11ba55ac2cf02d5 0x83c3094ab785e2) (w 0x5cc2534ab98416 0x97411f417389a6 0x2af617b84a49577 0x2afe34586ff0b3d)) (q (w 0x2572560c35511f9 0x33c1fb4ac38232 0x169c2c44ac5874e 0x1112564c39d158f) (w 0xbd2565c3a9022e 0x24762978a53123a 0x108617782f30841 0x159a566c0bf1009))) (q (q (w 0x99412a45678a32 0x2b462c8858c959f 0x1632569c253057d 0xbdc1ee424b8496) (w 0x2b5e34586fe95ab 0xeba53fc3a914fd 0xc9c4164ad9877a 0x1c1c2444adb897e)) (q (w 0xbcc29a88dc8e0f 0x2b7e27285ce95bb 0x12242e4855505cd 0x187442d88090cea) (w 0xf6a2aac83f0e36 0xe341ec4ae1871a 0x2b962c9865c95c7 0xa0a434c8690565)))))))) (q (q (q (q (q (q (q (w 0x16c42e84ae7845a 0x2bae330827a95d3 0x173c576c3c70b6d 0x16742cd8a0895df) (w 0x2bce07e842c95e3 0x2bd600e80950011 0x113c3c482cb0eb5 0xedc1304af7889a)) (q (w 0x48c0d081d9069a 0x116c4c241d9824a 0xede151878684c3 0xb924c2c1c9057d) (w 0x7ca42fc44d10be 0x10443c34af9836a 0x1814311809c95f7 0x135426b8a08813b))) (q (q (w 0x188e043823e89af 0x2bf607f81030c21 0x177257fc29d05c5 0x1832580c2e304c6) (w 0x183a581c1fb03fe 0x286a582c101020a 0x7fc0b34a1b889e 0x99415f4b0783f6)) (q (w 0x15e62c985789613 0x1622585c50703e5 0x1592586c3c7077a 0x12545864b0b9616) (w 0x2c460b280e6961f 0x204a358c97b0d61 0x74c0fb4b1390e2 0x2c5e10e81f4962b)))) (q (q (q (w 0xcfa4f4c3bd13d1 0xcfe28b851106ae 0x20fa56bcad70b41 0x132c4f74b198c06) (w 0x14f451349ef840a 0x2c6e19382f4944f 0x12542a28b0f14ea 0x9242d4858a963b)) (q (w 0x2c860c181f0963f 0x23fa591c2c102d5 0x1af42424b2586c2 0x229446188f2964f) (w 0x2cae38b843e9653 0x2cb61fa8af507f5 0x2245ec8bd05c9 0x9a412a4b2f8126))) (q (q (w 0x176a598c58f0b12 0xc741854b338a46 0xe9459ac3fd07ee 0x2ce61d1858e966f) (w 0xe8c2c482690b1d 0x2cec12a858e9677 0x71c5284b3d8746 0x2d062a181f2967f)) (q (w 0x64a5a1c18d0511 0x64e25f84c70356 0xc0c17a4b458606 0x5a412c8284968f) (w 0xbfa5a4c289032a 0x1bd42be4ab39566 0x2d3632a81e89697 0x275a5a7c23904ed))))) (q (q (q (q (w 0xcbc28049d7840a 0x7860f082ae96a3 0x2a325a9c0790e5d 0xd8428a4a8d8bca) (w 0x11025aac3370882 0x2d5e4e183ad077e 0x7a4157816d15cd 0x1302573c6550c36)) (q (w 0x8bc1574b5989ba 0x2d7614688b296b7 0x240a556c89f1559 0x146c2ed490382da) (w 0x2d86246857a96bf 0x95258dcb1b0b9d 0x99428a8b63856e 0x2c6c29985e906aa))) (q (q (w 0x16942c585890136 0x2d962d285d1161a 0x2d9e28883570a2d 0x1ec25b4c0630e5d) (w 0x2d8a5b5c7bd0d4e 0x26c19384f102d2 0xb6a5b1c58b0b12 0x2daa5b6c13705d2)) (q (w 0xd841b28b6d0282 0x2db6011800896d7 0x29c5b585150676 0x1c0c20d83e507c6) (w 0x26c41ff8b6516aa 0x13c40b481af0362 0x2d9c2f6858b0136 0x1624586832705ea)))) (q (q (q (w 0xf8e05f83da814f 0x26c0b482b904a9 0x13c45b180a70b16 0x1cb2053c3270b12) (w 0x23ac3b94b5582a2 0x29e05385ce96c7 0x2dae3c680f90ec1 0x2dbe3cb80f90ed5)) (q (w 0x5aa5b8c45b0909 0xf8453a84e504ca 0x162c2c4899b0a8a 0x28d458d40a7814e) (w 0x265429f83e10e06 0x29e2c48b0d014e 0x174253ac6010fdd 0x2da43b940a7814e))) (q (q (w 0x1564102879c9637 0x2d9c29e851096e7 0x23a647485ea96eb 0x19360e1860f0c99) (w 0xa2a5bbc18b03ed 0x7ca5bcc18b0192 0xd7429d4b7b8a8e 0x2dfe2b2856b16fb)) (q (w 0x1eda5c0ca4b0611 0x113c3b84b8386e6 0x22c42c54b85889a 0x1dbc2088740970f) (w 0x1f54208874c9713 0x2e36227875c9717 0x2cd25c7c52f0ac9 0x18ac1a04b91874e)))))) (q (q (q (q (q (w 0x62c1454b93888a 0x2e562a3833e8517 0x1f5a5cbc5450989 0x2e665c2876508b6) (w 0x1f925cdc8ef0f71 0x150424b4b9d8b26 0x12343c04b9f8a7e 0x1f41af805c9743)) (q (w 0x6040fa435f80ea 0x2e560e48b949747 0x27c2419c5471065 0x1a0406949f18b22) (w 0x63c0fa4ba587ee 0x8540c081ee974f 0xc942b0837a9753 0xc9c4d8456186ba))) (q (q (w 0x26ca4d8c5cf0ba2 0x26c42db83c705e2 0x2eae2f985da9367 0xdfe1bf82ef0701) (w 0xdf21c0c60313d9 0x132c2ac4bad85e6 0x23525d8c205175f 0x15042b24bb384da)) (q (w 0x13408d4bb589ba 0x261e3018986976f 0x2da25dcc3e90511 0xbd25ddc2f506ee) (w 0x45421f4bbd86f2 0x17cc28d86ee977f 0x2f060df84fc8ddf 0x2f0e193831d1019)))) (q (q (q (w 0x60c26081af03e9 0x162c12380a6978b 0x1bb63768558978f 0x2f262fa85fb0fe9) (w 0x55c301829313d9 0x1234413838e9797 0x27d607e89f4904f 0x1d5a0f6c1ed0bdd)) (q (w 0x1d2a5e6c405080e 0x84c1744bcf8822 0x161404d825897a3 0x2f3c3e44bd384d2) (w 0x101c3d74bcf979a 0xa0a5ebc74917ab 0x15244454bd984d2 0x2f6e2a485ee9117))) (q (q (w 0x2f761fa831f1315 0xa24141809304b1 0x2f860da81ee97bf 0x3ba5f1c5470bdd) (w 0x7ca5f2c0270196 0xf1c5564be78396 0x2ab62e98b7f0b9e 0x6bc5f4c1ab03e9)) (q (w 0x2fb62748b7e97d7 0x174a54dc1431535 0x2f3a5f7c3f5063e 0x5aa5f8c3ff0ba6) (w 0x2fd624b8bf38306 0x2fde223843f1731 0x3bc01083210065 0x8840b54bf987f6))))) (q (q (q (q (w 0x16ce2d982f497f7 0x3c25fec21f02d5 0x1943084bff8146 0x10745ff4c018d1a) (w 0xbbc179842297ff 0x27a61f289e89807 0x1fda546c3c91519 0x14fc51a47f788ee)) (q (w 0x21fe2a3887e946b 0x2d524e9c54113a5 0x57c4b04b5582a6 0x27262d589c8980b) (w 0x23ea603c5f705c9 0x17c433848fb8be6 0x23ce2f988f29813 0x2e3a590c5491641))) (q (q (w 0x3441454b8f8a7e 0x29620a80a48517 0x2ec257fc5f115fd 0x151c5f34bb18bf2) (w 0x30363018a1e9817 0x2ca25f7c41717dd 0x6ac1444b298be6 0x20ae2fc882a981f)) (q (w 0x2a2a40dc5f11035 0x17dc4554a8b8826 0x2c062fb8b009157 0x1c1a5b9c5ff16e5) (w 0x17c44b547078bf6 0x25562ff89549823 0x289a052c4690149 0x1c59f4a278a8a)))) (q (q (q (w 0x275e30089d6967f 0x217a526c5451499 0x17dc474485f8c06 0x27be30089ee9827) (w 0x3056305862100d1 0x162a60bc1470ee1 0x46a60cc9e30b72 0x10fa08dc003000a)) (q (w 0x12544d24c1b888e 0x2fac0b549a5901a 0x307e24684a6983b 0x14ea610c8971569) (w 0x150c2f7453b85de 0x30960bf816a9847 0x5b40fa4c2783ea 0x96400281949853))) (q (q (w 0x30b618583fa9857 0x150c0c6817f1129 0x13ca618c1f5185f 0x6344d844f38a76) (w 0x30ce04c858e8a77 0x13d261ac53b0511 0x1fd227ac4c11496 0x73a61bc7e10996)) (q (w 0x30e6288850f009e 0x162a26cca3f09b1 0x13742e74a3f8972 0x30f617c83849877) (w 0x30fe2e782690509 0x31063ee84cb0fe1 0x1f2a5c0cb81098d 0xd2621c7c70b26))))))) (q (q (q (q (q (q (w 0xd9402e40358656 0x311e0668284988b 0x298c60c8187092d 0x69c5314c49849e) (w 0x90c0b54c4b954e 0x313e1e085b6989b 0x31463f785930fd5 0x11463b784510fa9)) (q (w 0x7ca629c4cb0b89 0x7245bd4c558cca 0x315e1d1858896f7 0x184262cc3a30d01) (w 0x184207bc0f701ea 0x4542204c5b815e 0x317e2c88c5698bb 0xafa630c33d1385))) (q (q (w 0x2a1428a4c63989a 0x87c6264a858a26 0x319e04882be98cb 0x93c531801d0509) (w 0x31ae626828498d3 0x1a32636c01d030a 0xc7447e4c6f9572 0x174247ec3f707fa)) (q (w 0xc8c2e94c71878a 0x90c2db4325864a 0x151c28b4c73849e 0x31de0bf81f498eb) (w 0xa12279c4f316fd 0xe0c60d4c79819e 0xa240c38c4c9837 0x61c5c04c7b850a)))) (q (q (q (w 0x17c44b48c0898fb 0x10b44f885dc98ff 0x187435b870f13e3 0x215c6044c81907e) (w 0x2bbc2e94857890a 0x9e2604c4e915df 0x9b43784c838472 0x12c02788f8990b)) (q (w 0x32260bf8288990f 0x1dea645c4770f61 0xa0a646c7b302ee 0x3e43b24c8f848a) (w 0xc945dd87729923 0x16bc4a5856d0a86 0x88427485cf0bc6 0x16942e7494b956a))) (q (q (w 0x32460838c909777 0x232a649c54114d1 0x137464948cb8a7e 0x2fc058874a9927) (w 0x32562fd881c8e97 0x1d7264bc5fb1041 0x2cc3be4c9981f6 0x1d3a3a5c74b0e86)) (q (w 0x17aa3bec1770162 0x5dc3ef4b4d969a 0x15042604c9b8f0e 0x18ac47e843e993b) (w 0x1fda64fc4770746 0x1fda18fc31f064e 0x2f72650c31b0646 0x2b0449587f7095e))))) (q (q (q (q (w 0x18ac47c831f05ea 0x2b061d18477087e 0x9ea651c5f3071d 0x72446d4ca5817e) (w 0x129c2c88912994f 0x185436685c50cae 0x81417249139012 0x287e1498a1e9953)) (q (w 0x9f2655cc6d0511 0x1040e24cad846e 0x14f20e2c2af0562 0x98c0b34caf86ca) (w 0x32c0044cb1833a 0x16445364cb3818e 0x32de2ee8485196b 0x1fb265cc0f91399))) (q (q (w 0x2f0265dc6010bfa 0x6b41144cbd8a36 0x27b265fc07b00ee 0x151c5394cc1852a) (w 0x29ce28785151506 0x742541c24f0b19 0x1cc20e8c8b10a12 0x114c3454cc380c6)) (q (w 0x30361518c0c998b 0x1c02292c36b0a49 0x8540b54cc79572 0x115c229868c9993) (w 0x98c663859e9997 0x145e19e8516998f 0x1242662c4571989 0xa3c30944918d92)))) (q (q (q (w 0x2ac09f4ccd852e 0x2d460da8b50999f 0x13f2668cba30011 0x11342434cd38dbe) (w 0x10242068a0899ab 0x336622d876299af 0x18743878a571275 0x110252bc61d115e)) (q (w 0xaca5a8c2bf16a2 0x40c30249819302 0x14ae31c852a99b7 0x328a31cc0f90ec5) (w 0x5aa66ec51b19a6 0x54c4854cdf842e 0x1c2e38584a699c3 0x5aa671c3530ad1))) (q (q (w 0x7e40f94ce589d2 0x14c419b851299cf 0x163c4f183aa99d3 0x21cc35a89f099d7) (w 0x33b60ad82e893e3 0xb62677c18303e9 0xb343324cf184da 0x7ba67acced19e7)) (q (w 0x116c40e4cf782da 0x335267dc37319f3 0x33ea66ac5f306e6 0x2ec3024cfb8be6) (w 0x3418b868299fb 0xd3401c83bb0102 0x4fc24284870bba 0x216c38781250246)))))) (q (q (q (q (q (w 0x19bc335862f0c32 0x17d407c845b0562 0x41c226865e8103 0xe5c216434d8bea) (w 0x33fe1b58c6e8777 0x1c5a680c5fd1981 0x10cc2c64d03944a 0x2fd65fa81f48867)) (q (w 0x1c52682c44f15e5 0xed42d14d078c06 0x13a420e85d28b47 0x296a685c5351a13) (w 0x17b45fa4a5b8b22 0x343e11c89cc9a1b 0x2072688c5f918a5 0x8144ed4d13889e))) (q (q (w 0x12ac18a84da9a2b 0xd8417a44db894e 0x9da68bc569113e 0x9f20b7c29702de) (w 0x3fc66d4d19827a 0x33f268dc60d19b7 0x6fc4744cfd816a 0x26264c485ea9a3b)) (q (w 0x15fa68fc22d1a39 0x2d922d1c57b0b46 0x16542bd4d21892a 0x348e3648167091e) (w 0x349603380650c1d 0x952693c1b703d1 0x14fc2b44d298136 0x345a696c52f1a57)))) (q (q (q (w 0x34940b34d17878a 0x34c668e87c29a5f 0x2e5e5cb849b0985 0x27c6226810713e1) (w 0x2c1a699c60319c1 0x21bc4f84d35998a 0xddc5de486f820e 0x2ef60df82ae93e3)) (q (w 0x5aa69bc2471321 0x21c55d4d398446 0x28a255dc2b3055e 0x26d45374d3b8c06) (w 0x8cc0e249b58c06 0x33720e2c64f1572 0x1c3c4da464f891a 0x9a44d949b58c3a))) (q (q (w 0x210c1584d3d9362 0x3506246857e9a7f 0x350e0fa818d092d 0x2aaa508ca351421) (w 0x2aae4118bbb064e 0x16c427883270ba1 0x91c5174a819502 0x35160b684a8945f)) (q (w 0x1e3a373c6e70a59 0x81438a46398c72 0x35261028d069a8f 0x352e4b386dd0a01) (w 0x1b6c26d4d4d891a 0x34945834d4f8c26 0x354e093843e9aa3 0xb5a6aac17f17bd))))) (q (q (q (q (w 0x2ab42b24d578146 0x277e4ef8240955b 0x35663fa844d0fa9 0x242a6adc11f115d) (w 0x1eec3bd879d052a 0x84438a4d5d8282 0x35764918d5c9abf 0x11e26b0c4050f75)) (q (w 0x71c0044d6387a2 0x7d40f9818b1acb 0x359e44e8b690ee6 0x5aa6b4c0630ee5) (w 0x69c3214d6b858e 0x2274163816b0012 0x359c6b486439072 0x7d40bf8d6a9acf))) (q (q (w 0x5946b38d5c9ad3 0x22be31888ae9abb 0x902614cc291949 0x1964572865d0b3a) (w 0xec00780870002 0x2fc4cb8ca504f2 0x1ca414a88af1ab6 0x1cfc49181410556)) (q (w 0x1c9a120c4050e5a 0x1c9e6b4865d96d2 0x59439386430cb9 0x9066ae873d0482) (w 0x1d6a321cd610909 0x101414a865d92e2 0x19745148c288e4f 0x248c39384051ab6)))) (q (q (q (w 0x9040ac87bb0f7a 0x10144b8465d8282 0x1c9e3d687ab0ebe 0x2b9630586270215) (w 0x5d403280870d4e 0x9846528279027e 0xa5405f88af1ab6 0xaac3de84050ef6)) (q (w 0x1c9c32e87730f76 0x9040ac89230282 0x18c40558a0a82eb 0x313433a8285057e) (w 0x7cc0bf81f905ca 0x20e400481c703ee 0x2c1a130c89d1246 0x25c43b042798c1e))) (q (q (w 0x19763de84051246 0x7fc0fd8b01054d 0x276c67086750e1e 0x9bc49180d90c3a) (w 0x1dbc22d82610ee6 0x5040ac865d0fea 0x248c0a081750e4e 0x2720bac24102b2)) (q (w 0x48c2ce859b0072 0x19dc31688ab024a 0x13a43c240399286 0x276394821102d6) (w 0xa34091ccc502cd 0x32da04ec1db013a 0x18c435e863310e6 0x1224036872e824b))))))))) (q (q (q (q (q (q (q (q (w 0x187433a86bd05ca 0x176c0d0809c8483 0x187433a870f05ca 0x100c2e885d30b22) (w 0x33844da824107fe 0x9060fa8772813b 0x9860fc816d03ca 0x272153c08713bd)) (q (w 0x248c0ba8159058e 0xffc593409d8282 0x1c9e134816a8c5b 0x1ef2106c20d05cd) (w 0x6ac626409d813a 0x17442e780e10512 0x22be4bc816a9157 0x2c6a4efc44d0bb9))) (q (q (w 0x31340d581af03e2 0x22ac57685d3056e 0x22ae0ac824f0486 0xb1c07088750ba5) (w 0x5d445582850506 0xa34583409d813a 0x2ab62748aac9157 0x35943b94b278446)) (q (w 0x32de146860c9853 0x5044da845b0ec1 0x2760ba809d1246 0x17420bac45b1369) (w 0x13b42e94d5d883a 0x2743de4d6585ea 0x359e12182da813b 0x5aa04ec09d0f39)))) (q (q (q (w 0x35b60d58d6984da 0xf6a6b7c0630e7d 0x17d43de4d718112 0x1d8422d87bc9ae7) (w 0x190e40f86431aeb 0x29dc2e94d778282 0x35d40a08b2317d6 0x29de0af815b1636)) (q (w 0x2fb2556c2211559 0x1dcc3ba8b2311a6 0x17d42ff87ef1ade 0xca3bac15f14ee) (w 0x2f246bb48d38656 0x1cba3bac15b0eea 0x19943b94a779706 0x2763ba809c9adf))) (q (q (w 0xd42321cbc90c85 0x1394262435181f6 0x35de1e48c728eeb 0x1ec26bcc0630e79) (w 0x35f62428d7b889a 0x173c1e283270845 0x11345014d7f8ba2 0x22ec1db87429407)) (q (w 0x22ec47b8746876f 0x23de10a8c769177 0x95c447809301d9 0xa42e888230b5e) (w 0x16943814d8195d2 0x2ba46c0816a8e07 0x1adc1ea842c9b03 0x29a60d38a6887ab))))) (q (q (q (q (w 0xd0c0328cfd10ed 0xc5c216842f0762 0x259c40e893b0d6a 0x360e07d844f12ae) (w 0xec41a180671801 0xc5c216842f0726 0x259c40e893b0d6a 0x1da4600c0fb089e)) (q (w 0x10144ac4d858fca 0x17b41308cc09b0f 0x20fc1ea89569983 0x113c1a843d59276) (w 0x1abc21483da86a3 0x10a641f893b12ae 0x1bca6c4c2cb02c9 0x173c264855912f6))) (q (q (w 0x1bce10285a50a32 0x6bc29c836500f1 0x3942e7856109d2 0x16941248d8102d6) (w 0x26c221456182b2 0x179c29c825706ae 0x360229cc2c90572 0x14e429a897b883a)) (q (w 0x17b404e81590ac2 0x14e4299897a8a73 0x2741e8847902b2 0x118c4bd45398bda) (w 0x28a40d945619356 0x17b424d81930332 0x110c2e58337000a 0x5ac20e87170bd2)))) (q (q (q (w 0x360420f80e5124a 0x95c00281170136 0x50429c82c90ac2 0xf4423c8d8902b2) (w 0x2dca072c5ed013a 0xb9433d88a1122e 0x14d46ae4199840a 0x1dcc2f181990f6e)) (q (w 0x17b404e81410a32 0x169421989aa8333 0x13a411185648867 0x15860b585398bda) (w 0xffc56a49258f6e 0x1ecc4ce84e5098a 0x6d40f4816d02ee 0x2fc4cb80f3057e))) (q (q (w 0x1aac2f6877b02d6 0xb9433a86310ca2 0x6641648925040a 0x1dcc6c4814101ca) (w 0x3963ce85ed013a 0x14e20ccca771041 0xb240b545399a16 0x1e9c4bdc5390ca3)) (q (w 0x362456ac6030bfe 0x3962f6809d01ca 0x342e39e82950e51 0xa546ad8cc104f5) (w 0x33063bd87bb017e 0x33026aec4eb0ad5 0x394443879d0282 0x3306470844281cb)))))) (q (q (q (q (q (w 0x173c07088750511 0x360616485e30ba2 0x24926c4c33d0a25 0x3622492c2c91a8e) (w 0x36044924d478bda 0x32aa492c7730282 0x24943ce4cab8192 0x27407282cb02ca)) (q (w 0xb2c0b28ad50bda 0x22492c5ed013a 0x27640044ad58192 0x1b026c0c1190572) (w 0xda449b84890706 0x7340238079092e 0x2420281a7030e 0x2ac06f87bb02d6))) (q (q (w 0x298c6348285057e 0x37e44e8141049e 0xa741a484550e15 0x325c49d86cd03f6) (w 0x123438d871519c2 0x145c360c7b90f6a 0x31ec0b684990f66 0x1b026c5c5ed0512)) (q (w 0x31f438a87b304c2 0xf6a360c5ed0936 0x1edc1c182050d62 0x351c2f3852f148e) (w 0x246c580ab0d82 0x1d840b5840512f2 0xb2444e83d10f76 0x17b404e82b70d63)))) (q (q (q (w 0x7343604a478282 0x1d840b58009080a 0xafc360c3d10f76 0x360406f8a4713b2) (w 0xb2c3b981410592 0x1e7444e85ed013a 0x24941658165110e 0x3946b185ed013a)) (q (w 0x1dec6c18760813b 0x280c3de40df9916 0x11dc3d740e59916 0x1cfc2268732924b) (w 0x31f61e6888e948f 0x106c2e8859101c9 0x274492892308f2 0x19c05a803881cb))) (q (q (w 0x250c33a8631027e 0x1eec3b0829501f6 0x322c3de877b0f3a 0x5643d784771732) (w 0x50406c80e516d2 0x37a01cc773013a 0x1ebc06fc1590282 0x2496574816a81cb)) (q (w 0x1e9c20d8d478a72 0x39430185ff0f3e 0x116422a868c81cb 0x1ebc44380de88b3) (w 0x1dcc01c8b1b01ca 0x2743d74039813a 0x12dc1d783f8813b 0x3b401281951516))))) (q (q (q (q (w 0x174414481ab18fa 0x106c0668851049e 0x56404e8477188e 0x37e01c889d1636) (w 0x1ee4072c24f0509 0x322c3b08c01096f 0x56406687730282 0xe404e80df110e)) (q (w 0x41c1ea40399636 0x37e5b58956813b 0x34fc4a843d5817e 0xb9433a86310cd6) (w 0x358e11689cc9517 0x2a2e3b08b6b1515 0x36060f18b6b1301 0x6bc1134a8b9516))) (q (q (w 0x360e0c38bde844f 0x26026c5c3111461 0x78c4c04d8d837e 0x1ed26c7c10713b6) (w 0x1c526c8c7b71a5a 0x1e3458d81591b02 0xe601c87730282 0xe22b2c1a70ac9)) (q (w 0xaca01cc79d0c06 0x19f433782e503c6 0x364e6b18c469b03 0x341a6cac4dd0ba5) (w 0x21b46524d9782a6 0x2b940438d1890db 0x180c2f589570cc2 0x19403382ab02a6)))) (q (q (q (w 0x365c4558ca49b33 0x22ae30185eb0cc2 0x349445582610e29 0x180c2f6895701ea) (w 0xb9a07ac0bf02a6 0x21b60a9860310da 0x22ae5818cfd04f5 0x1ad46cdc343085d)) (q (w 0x36762258967103a 0x366433f826105c9 0x54c30185ed0bd6 0x1ebc0908427017e) (w 0x180c0ba87bc9b33 0x1d820bac76102a6 0x1dcc3bd8d9901ea 0x1d207ac4790f5e))) (q (q (w 0x1d8a6ccc029034e 0x367e3e387bf1802 0x5aa6d0cc4d1321 0x14c1638a631b32) (w 0x20841b4807e9b33 0x17442e783ff035e 0x16dc1e680f09b47 0x35ac0148da315da)) (q (w 0x32ac00480531b32 0x2bb644e82c70c06 0x1fa457c2c7115d 0xa441083691452) (w 0x22bc00480531ad6 0x227457687bb080a 0x22be16587af0c06 0x2bb608c81170011))))))) (q (q (q (q (q (q (w 0x30ec071822900e9 0x5a42e88c6b1322 0x90c13682bf008e 0x93c37984329b33) (w 0xce466044338c06 0x6bc38b837b0b9e 0x1bce03b8075064a 0x15420e8aaf0119)) (q (w 0x5ac01484330de6 0x36640ba897b0f6e 0x32ac44e800915da 0x2c6c07a8479115e) (w 0x15601c877302a6 0x298c15f81a71151 0x1b04358408d849e 0xb240b58029011a))) (q (q (w 0x2402a87bb0cba 0x32ac5768603113a 0x2c6c07a87af115e 0x11e401c877302a6) (w 0xac2d985d080ab 0x1dda046cbff083a 0x3fc5ae40f5820e 0x7ec0ff806700ca)) (q (w 0x2fc4ed895719c2 0x1dcc3c6877b0f7a 0x1543d781530c06 0x10ce276816a82eb) (w 0x174c2e885af05ea 0x1ac61028d968cbb 0xb4c0b585390f6e 0x5d63b9817516d2)))) (q (q (q (w 0x3c229ccd57026d 0xa402c86c1883a 0x1bce04f816b026e 0x17b42b482270ac5) (w 0x23604682d6844f 0x39a3bbc9790011 0x25e4012816b0146 0x44c08780090192)) (q (w 0x23423280590a72 0x15401c84791636 0x2ba432e408d82ea 0x6ac5ef4539883a) (w 0x5ac32ec5d31046 0x9640d58bba9153 0x4dc06e82850512 0x5ac4bc800900ae))) (q (q (w 0x2194379846b1152 0x2da4169816b12f2 0x23423c84670a72 0x5d402a87730072) (w 0x2360d482888073 0x54c30183d50ef5 0x5d601c80550f5e 0xe40ba8a8b0f19)) (q (w 0x1540a986030ee6 0x5d605b89568073 0x176c18885931461 0x2c1c28c869f198a) (w 0xda4229829d0ad2 0x295c67086af0e1e 0x17b458c861d1042 0x7e420281530c06))))) (q (q (q (q (w 0x26040438d2487ab 0x364458381bf1a3a 0x20846708369053a 0x7e420281530c06) (w 0x1edc1ea87bd040a 0x1eec6cb8205084e 0x1ebc01c84790f1a 0x26d201cc77300aa)) (q (w 0x1560a98603089a 0x1cbc02a8d470f79 0x365c10282030f6e 0xe420d8c8b0ee6) (w 0xa5467040558f76 0x31aa29cc60307ab 0xb2c3de46f39522 0x10b43b0844d1153))) (q (q (w 0x1ee44ab80851802 0x2c1c1278b050c1e 0x338435b829d188e 0x322c0a986031632) (w 0x1dec6cb806700ca 0xe43b980550a72 0x25ee1238c46915f 0xf5630183d50ef5)) (q (w 0x1e3408386031b25 0x22bc02a83d51916 0x2c140ba40398072 0x3ba02ac0671a4a) (w 0x17dc6c7401d803a 0xf5663985d082eb 0xcfa457c02901cd 0x5b45a6433f8bda)))) (q (q (q (w 0x17b429889c0936b 0x1ed428d87b69383 0x2a2e6b587609463 0x2d763bd82950f75) (w 0x2c9a0aac1550e29 0xe342bf4b278bda 0x180c0aa4bff8472 0x112c224868c82ab)) (q (w 0x1fa422687ce98e7 0x33062f68c389957 0x78611c81e1169d 0x2d3e2c48d290b15) (w 0x3ba670c5a91875 0x21543af408d811a 0x351e5578d6490ab 0xaa201cc0390f39))) (q (q (w 0x111c221463b8c76 0x16a42e74d57865e 0x364e1c184429b1f 0x1a0a6cbc97d16cd) (w 0x6fc4c94d99870e 0x264e116824f0f16 0xf726d1c5830b9d 0x168261ec3db187a)) (q (w 0x112437f868d09a2 0x1a9c49d80550c22 0x19461e813b016e 0x1874382840500ce) (w 0x366a02ac71b0d5a 0x112c49d84830272 0x259c35e86b500aa 0x1d7a02ac4050c3a)))))) (q (q (q (q (q (w 0x6fc4d645a1828e 0x26b6227875e8dff 0x366e08283310861 0x5aa6d2c15f16d1) (w 0x87c5b44da7835e 0x36ae0a3875c9b53 0x307a6d4cda905d1 0x17fc3db4dad82ee)) (q (w 0x36c61128b689b5f 0x27d26d9c1470ec1 0x2ff417449f5889e 0x56c6dbc2cd1b6b) (w 0x36ee64587ae9b73 0xba26dec5fb0f75 0x369401c87731b62 0x2da26d8c0390ee6))) (q (q (w 0x5443924bfd97fa 0x9b42c54dbf828e 0x3aa6e1c2651b83 0x22926e2c3ef07c2) (w 0x22963cc876f01f2 0x1fba6e3c1510e55 0x2ff26e4c5ff0bea 0x1f8a5fec2e9059a)) (q (w 0xfe26e5c797037e 0x29246234dcd87fe 0x57c51d4a49819a 0x37464b08b229b9f) (w 0x3343d74dd382be 0x375e6e98b689bab 0xe46ecc2cf1b69 0x25426edc77316d2)))) (q (q (q (w 0x2ff43b04ddd828e 0x2fc41f86191bba 0x259c30d886e97fb 0x41c68787b90bd6) (w 0x1ef45fe87af1916 0x36c46e4878d0ef6 0x36946ed80390ee6 0x1dca5fec0390ee6)) (q (w 0x2ff65fe80391bae 0x37a6d2cc0516d1 0xa140558dc91b66 0x2ad40b582cd04ca) (w 0x2c8c6d8803917fa 0xe43b98da50072 0x2ff619e80088073 0x1d1a6d2c3731041))) (q (q (w 0x26726d8c153029a 0x10a2549c5ed1526 0x1c8a214c4070166 0x51c3a04dd780c6) (w 0x2cc06f4ddb829a 0x1ebc0ef80390e92 0x10443dd4ddf858a 0x322a6f1c7491bc3)) (q (w 0x378c6ef876112b2 0x27324acc1df0072 0xa14116878d16d6 0xb3c55a865d07d2) (w 0x376c6ef8959058a 0x1e624acc1df0072 0x378c2424ddf8822 0x1e7416889589bcb))))) (q (q (q (q (w 0x1e3c48f82b092b3 0x1d6420887f4923f 0x37a65cc893a9bcf 0x378a6efcddf0e89) (w 0x2e2a6f5c1df0072 0x1f2a6f6cbcf08ee 0x33665cc847719b2 0x24d63a48b6b1269)) (q (w 0x12126f7c45b0edd 0x11343de4df19aea 0x37c26fac4851be7 0x11346f34df797ae) (w 0x37bc3fa4df99bca 0x37d66fc8df49bdf 0x14f42218c390681 0xbcc1de80070122))) (q (q (w 0x108c23c80d51afe 0x12c461d84e307d2 0x26444ec85d10b9e 0x99413683cb050a) (w 0x77c01c816b0bda 0xe46f68df08683 0x37ac24244b183be 0xb3440f84b1170a)) (q (w 0xd06591834102d6 0xe41a08a391bb5 0x574174434183be 0x303a4ecc21f0963) (w 0x303e2e885cf07d2 0xd046f5c9d916d1 0x6bc5318aee9be3 0x37da6fcc169034e)))) (q (q (q (w 0x37c40ef8039103e 0x37ee3d88df788ee 0x37f65c281250f79 0x4fc6ffc0fb0ec1) (w 0x6ac14480ab1bfa 0x2e1424283ff0ba6 0x37f61a08dfb1be2 0x1afc43985dd0f79)) (q (w 0x11e460785911bfa 0x37c46fd8427170a 0x207c6f246bf8682 0xe46fb8b99103f) (w 0x1afe35f8df103be 0x303e0a8814d0e45 0x1afc6f8cddb13b2 0xd060ef80390682))) (q (q (w 0x2f7a35fca310f79 0x28c42ef4df78796 0x310c2ee4dfb8f7a 0x1e726fec7cb0f92) (w 0x5aa1a0c9590682 0x27f24accb9f1346 0x2cc38d89570d5a 0x5344b1814d13fb)) (q (w 0xb6451e8b689c03 0x2c342768422947b 0x27fa701cbbb1046 0x24456989370a12) (w 0xa1406a80070e1a 0x27fe1278c690bde 0x3802702c2d101bd 0xb741a08e01880e)))))))) (q (q (q (q (q (q (q (w 0x381e0a684290f62 0xd2440483b915ad 0x1c6c265882b06de 0x30e256bcc971276) (w 0x5aa61cc53f0a5e 0x382e4c88e09848e 0x266c7054e0d93ca 0xff40108b349c1f)) (q (w 0x20646f24e118512 0x10ec0798447027e 0xa0c25c858e9033 0x12b62568da29c27) (w 0x38562e984b30fed 0x12f614484bd07f9 0x9fc1f5c3eb0985 0x12b462b8e150b96))) (q (q (w 0x1112261c3a31c26 0x382470948199032 0x17bc2a587af0746 0x385616e834103be) (w 0x26fa70bcb6b027d 0x383c70a4e19961a 0xb741a08e071c1a 0x5a451e4e0d83be)) (q (w 0x383e70387ae947b 0xc2c318862d0fed 0x3cc2238bef027e 0x2ff447c843b1032) (w 0x384405580d1019e 0x2daa316c3a31336 0x20c409f8b6913b2 0x10fc2238de50d8e)))) (q (q (q (w 0x130c40c8b2f009a 0x280425e8e130156 0xe8c0ef85ef0a96 0x383c16e83410c5a) (w 0x53406c8e0d147a 0x1e3440287b08987 0x382e0ef8e0a947b 0x383616e83411336)) (q (w 0x174a4acc9590bdd 0xa1414189e9096a 0xf9425a82889c1f 0x383c5e985d10b9e) (w 0x383e2f789590a96 0x12ce2e984b307e9 0x162425985cb07d5 0x12f4709827f095a))) (q (q (w 0x17bc70789590a96 0x1f5c5c58d7c87d7 0x370460c44ad9bea 0xfac70482830972) (w 0x38340ef8e070f5e 0xb741a085ef0986 0x37ac45f43eb9c16 0x87c25888be8967)) (q (w 0xfae25983ea8963 0x12e63cd81070fad 0x12f66ef8ddd1711 0x1caa261c35b08d9) (w 0x4fc0318733020e 0x20c4505891a92b3 0x121449b86c70a12 0x17bc05583ff07ca))))) (q (q (q (q (w 0x25744188a0a9afb 0x174c6f280090d8e 0x33c1618b991afa 0x2a9c4ff862d0356) (w 0x2ac6348a631336 0x27a2505c24f050a 0x174c49b89ff0746 0x6ac6248285092e)) (q (w 0xb045918283030e 0x77c1f5824f1416 0x53406c82dd0682 0xb741a0899a87d7) (w 0x116c07c8b2893ff 0x229645287e69417 0x2ca616e834113c9 0x2ac0a68a3901bd))) (q (q (w 0x1fd4040876e9afb 0x9941424deb8f32 0x35f66be816b1beb 0x38263cd81bf0fd1) (w 0xdac1b7840b0d19 0xa240108b489c17 0x5a46c14e0d8e1a 0x12ce2598d7c9b07)) (q (w 0x171a6bec1df1b41 0x12d45774e0f9736 0x313414185ef0582 0x385659184b2896b) (w 0x13c4178832714f5 0x29ee4c8824315de 0x24ea70dc1691811 0x5341618e1d9aea)))) (q (q (q (w 0x26743dd44b38966 0x2f745eb4e1f87fe 0x17442db83c107fe 0xffc16e83410ba6) (w 0x385470f8de102d2 0x3641f584b30822 0x12ce05580de87d7 0x1ed22dbcd310f1d)) (q (w 0x186c3c687b10dfe 0x16dc70883a30bd6 0xa1411682dd0682 0x1bfe1d18e108b6f) (w 0x265416884b30b6d 0xb741a085ef0a82 0xb3c12c44b3858a 0x34c60558e048b6f))) (q (q (w 0xb4421f8e11123d 0xb3c12c870d012e 0x186c6988285045a 0x2ca449d85eb088e) (w 0xfac25982dd0682 0xfac162814d1c0e 0x12cc4a58de28967 0x2ad2259c3eb01b2)) (q (w 0x2cba48fcbbb09ca 0x384c40c843f009a 0x206606880ab0746 0x34c63d883510ec1) (w 0x1af424284471032 0x1ebc1688e170c62 0xd042f7891f0156 0x61c0b5481985ba)))))) (q (q (q (q (q (w 0xa141448247123f 0x41c3d848199032 0x36440c4de18f1a 0x20661f58e07029a) (w 0x34c42f7862d0a95 0xd040ef87af05a2 0x1622316c0ab05ba 0x38162d2882313d2)) (q (w 0x381c0a680d90c59 0x18b640c83eb0966 0xb741a086ff0f5d 0x384e31b8a3c8dff) (w 0x2dbc41e88670fa1 0x1d8419a89f49c2b 0x325c1b5878d0f62 0x2b405787bb1c2a))) (q (q (w 0x2401b82d11c26 0x2f4c4d8816b030a 0x1bfc3d78e110706 0x5340ef854b09ee) (w 0xd042f784b31c0e 0xa2440c83eb05ba 0x18b41428251048e 0x18b62d289b0815f)) (q (w 0x378a37fc4cb1051 0x36405783ff1046 0xb4469840af87d6 0x2bc6c18ab49033) (w 0x11403c49f587d6 0x69c0048bfd0882 0x16dc14189910352 0x1214244844706d2)))) (q (q (q (w 0xb4470b86310d7a 0x3440678b691032 0xb741a081df0156 0x384438685b69033) (w 0xb741a08819050a 0xb741a081df1532 0x1412c45b78f5e 0x2f7c0d581951322)) (q (w 0x378c2e985d10b62 0x3640ef85b707fe 0x12cc1f58e07029a 0x1e42057c9f5015e) (w 0xb1405744b3971a 0x13845bf40af87d6 0x7f40b343eb8442 0x16de08382b08b63))) (q (q (w 0x1d2240cce1b1b41 0x28e470e49f5815e 0x2f4e2588dd6971b 0x2f4c16c815b1b51) (w 0x2e360578b8d02d2 0x26d25e9ca391b7d 0x1da43ae83cb037e 0x347c39549b585b2)) (q (w 0x61c10f82830e6e 0xba40fc89b51472 0x2e340a0814702a2 0x26d616e83411336) (w 0x1fb43f38a0b0edd 0x30ec1368aee971b 0x28e43a04d1f89ba 0x1d643a987511416))))) (q (q (q (q (w 0x31449c4d318e8a 0x2fe60668bf89273 0x964019826701d9 0x3ac1e1888e84cf) (w 0x36860668c4707ee 0x26742e88a3919e1 0x2922678c9b507fe 0x2fe4181815b0066)) (q (w 0xa241fd839d030e 0x330c0668a4f07ee 0xffc6bc84051bae 0x34c62588d3097f3) (w 0x2ca44ff8cf117f2 0xb741a080af136a 0x1fd45c687989b53 0x1f2c505878e971b))) (q (q (w 0x10143e187c50ec6 0x36e4505cda1171a 0xd045fc8da902be 0x26d41ff80af05ba) (w 0x2e3667889ff1652 0xfdc181809b04cd 0x3346238a4f07f6 0x35e46eb84051986)) (q (w 0x28e2133cd8307fe 0x34c40af8a0b1b06 0x27fc6788b8d04ce 0xd044da83ff1652) (w 0x2922133c0af05ba 0xfdc144839d0352 0x149c4aa49b5819a 0xa94333863d05da)))) (q (q (q (w 0x2054414859b0b3a 0x1bac26585250e0a 0x210c6ee42a58c3a 0xbb66ed87410102) (w 0x186417684b11471 0x2bc3a28759107e 0x34dc16c40af96d2 0x77c6dc82e9043e)) (q (w 0x2da4057815f04ce 0x26446158bde85db 0x57c16689610963 0x264413284b08ccf) (w 0x2bc1768667117e 0x2be5b4826703be 0x1cdc39c851b175d 0x1f8c6288b6084cf))) (q (q (w 0x146c5ce42ed8fd6 0x1f642c98b5e8963 0x199e3ed87e10fba 0x3762421cdcf16d1) (w 0x27d45b489ff82be 0x35e2057c0af1417 0x20143b24a4f9b9e 0x12344834b2992a2)) (q (w 0x298c0c38b22920f 0x2d7c68f8a4e96bf 0xd0425a80ae949f 0x38741ff899d05ba) (w 0x1f4225ac0af0586 0x2e363f5876b1802 0x23ca5cec51b12e9 0x1c3c1618bf99bde))))))) (q (q (q (q (q (q (w 0x1fd43f687e70c3a 0x2d7c4cd8a4f096a 0xb741a080af13ea 0x3842e987ba896b) (w 0x312c14281ab05d2 0x77c1278a63154e 0x293e05789f5096a 0xdcc38785dd0e7d)) (q (w 0x10fc5c6881d0c3a 0x16444708d7717ee 0x57c07080cd0ba2 0xba414182890572) (w 0x29ec0b48df91366 0xd040ef8819113a 0x206605782c305ba 0x20640318dd30e79))) (q (q (w 0x12d44fa80af149e 0x20661618dda896b 0xba41608df902d5 0x26cc161876e9367) (w 0x2bc25a8141028e 0x293e1c88ae4896b 0x375453dc91f0511 0xb0c1608e1d080a)) (q (w 0x35f405784b513ea 0x210c4fa4aa7815e 0x20741e18bf69087 0x3b453b888f0572) (w 0xa2404681a902be 0xffc2028dd5050a 0x2bc4fa82c31c3a 0x2a9c16e8341096a)))) (q (q (q (w 0x734004408d9086 0x2341618dbe896b 0x2340a08dd1015e 0x1f12046ca0b015e) (w 0x1daa057c753080e 0x1f42392c72506e6 0x25c4392484391e6 0x36943f747259042)) (q (w 0x1d8a392c7250e7e 0x24ea4fac741080e 0x6c401a4a0b9bb6 0x2a9e23b8c58806b) (w 0x2a4a4afc54112bd 0x15144d24a9389ca 0x20ee300883a934b 0x220a292c5f30a49))) (q (q (w 0x17e45d748838a92 0x2e362f681f496bf 0x2025d7c94b1c35 0x17d45014081828e) (w 0x2fde0b48c489407 0x492556c94b1559 0x17d44ef41258bea 0x19760b4865c93bf)) (q (w 0xd424e7c5f3139d 0x14cc5394351828e 0x21be2fa886e94e7 0x2eb2600c1471801) (w 0x2e6c40a4bad85e2 0x1f6a40ac7b70f66 0x297a176c7ed05da 0x2e4c1d683bf05e6))))) (q (q (q (q (w 0x30ae2bb850094bf 0x10fc21d8251176d 0x2cc4a84bb78b1e 0x31664508b5e9893) (w 0x2542661c383177d 0x77c2a541438286 0x1d9c07e87cc99e3 0x34c610987729a3f)) (q (w 0xa0c69bc2b703dd 0x6342a484f49af3 0x1e3e202878e89eb 0x35f62a381c916e9) (w 0x31263a98c490ed5 0x1dca279c4f31129 0x86c1744da1811a 0x31243cb4da58ee6))) (q (q (w 0x50470e4c498f8a 0x1cc44fe87229b53 0x1af449d8473148e 0x36a40ae81310c3a) (w 0x1f424fecbcf0282 0x1f143a986a71c02 0x2f3c4fe81410fde 0x36a60a0872493fb)) (q (w 0x10143b18cfb0e61 0x33ee20287ca8e63 0x57c0a08da90e62 0x1014392473182b6) (w 0x57c0a087310f8a 0x2fe43f3472582b6 0x1c3c39287f50fda 0x2f8c4fe815b0c3a)))) (q (q (q (w 0xba2392c08d0ee6 0x2b5c3f0473199e6 0x1c940f682e893fb 0x13ca392c08d0ee6) (w 0x86c2a18b7f17d2 0x1c944ca808d0ee6 0xa0a279c72513ca 0x54559472593aa)) (q (w 0xb043324015894e 0xb046128d7893ab 0x36824eacda113aa 0x7b46d04be997c6) (w 0x26c50b84a883db 0x2f7c12c816d04fe 0x166c559425984ca 0x1bbc2ed83490622))) (q (q (w 0x166e008851b11e6 0x5ac4a882cd0ed1 0x5fc254859b0f2a 0xa1414180ab02da) (w 0x20c41e884cb04b2 0x1b3430e870f0bd6 0x5b4385459b8e36 0x8cc54382830766)) (q (w 0x1484291848d045a 0xbb43cb8c7f0bb6 0x166c3f58c510fc6 0x1c3c37a86cd0cce) (w 0x166e30e89670e36 0x1c6c36682590e49 0x1fa43f08c37091a 0x209212cc7f30fde)))))) (q (q (q (q (q (w 0x5b425384cf099a 0x165c1a281bb1bee 0x176c2ef84fd0b32 0x123438786cf0dbe) (w 0x1f9c30e8ca30a36 0x1fc43f687df0f32 0xba40a082590b36 0x7b427989d51b42)) (q (w 0x5c60b8882483db 0x291a12ccb9911e5 0x1bbc12c815d06e6 0x164462b88f30996) (w 0x2d7c0fc82e90bb6 0x52212cc4f30a36 0x1f5c3ac81498156 0x2cec4bd873f050a))) (q (q (w 0x125c3328219048e 0x8b465c44cd8f36 0x379c56b44cf988e 0x50c07c8d3e8b37) (w 0x20c426787590287 0x166a267c5eb0c36 0x504267877102b6 0x15bc3cd84cd05d2)) (q (w 0x1d42266c5eb1062 0x99c14287cf0292 0x8641238b3b12f6 0x1e5424b81f90cca) (w 0x186c418814284cf 0x8b404041438bd6 0x2060a18751188e 0x1d4439b841108e5)))) (q (q (q (w 0x2043b4815b02ba 0x1e5413382e90282 0x2343b984cd04b2 0x20c435e86eb0e1e) (w 0x125c27985eb0c3a 0x2b9a040c1ed13aa 0x11343e64143837e 0x23cc2ed859118ae)) (q (w 0x1f6428d861d0e1e 0x125c27980810fc2 0x50c3b9408183da 0x1f440a487528287) (w 0x2cec4bd8739050a 0x125c3328219048e 0x17ac4188da10f2e 0x20740af8a768293))) (q (q (w 0x1fbc4b8845b1006 0x325a12cc76b0282 0x57440187391706 0xba40a0825902b6) (w 0x275427980810292 0x317c228408183da 0x354a0a4c5df0bb6 0x1f5440e83a3088e)) (q (w 0x57439e8cd506e6 0x187435e87ed0282 0x1cc40fc814284b3 0x1e642f5825905d2) (w 0x13cc30e870f0292 0x1fd43f687e70a36 0x275424b81ed0102 0x27cc579408197d2))))) (q (q (q (q (w 0x50e33586b30562 0x2eaa0a4c1691aa9 0xe8c21d41ed9412 0x99e07c82b084b3) (w 0x204228cbdb1b41 0x133652082f48103 0x26fa267c3ff1425 0x13ce1d18bb71256)) (q (w 0x2060408c231b41 0x27dc4c8459b858a 0x1c2e0da82ae8ccf 0x368404081491569) (w 0x57c0cc47258b36 0x1fb420287c48e63 0x50416889348f8b 0x504398883f0c32))) (q (q (w 0x1f2456b87c08e63 0x15bc0a085d50e62 0x5740af8c488e63 0x208441f8a770c32) (w 0x1e62398c1410e62 0x2f84157478f8f1e 0x8b43c785eb0c36 0x5ac109817f0506)) (q (w 0x2f8c24b8a2f0e62 0x36842cd80810e4a 0x1f265e8816a8e63 0x20439882cf1b42) (w 0x1eec56b87b28e63 0x504392856f0baa 0xe8c5db47f18102 0x111c53b815d107a)))) (q (q (q (w 0x1c943f8893b1042 0x2f8c24b859b0282 0x1f222cdcda10e62 0x36842cd87f1859e) (w 0x5b4400459b8102 0x20f61fd828905ee 0x240c2554991819a 0xfec1c182f70afe)) (q (w 0x26d40b5490387ee 0x26446f149b582b6 0x26461ff871b0d9a 0x26d61ff89b50ffd) (w 0x28bc4da89910f75 0x1cc45f184970e4a 0x1c962cd80811b42 0x209c0b58a2f0fd5))) (q (q (w 0xa2417b816d02fe 0x1f8c40180cd07f6 0x26461ff84970fb6 0x166c4c887250fe1) (w 0x2046d0873117c6 0x36842a18c208b37 0x20622880810b36 0x240a228c24d18f1)) (q (w 0x33c43e459b891a 0x1cc615189ee8e4b 0x30623f8c1a90329 0x93c4ae8497190a) (w 0x1e74606874890fb 0x2646040861d0cea 0x20524dac51b1755 0x1c5240ac61d0e0a)))))))))) (q (q (q (q (q (q (w 0x24ec4eaccc5160e 0xfdc52e828493df 0x1e7c2c989f7819a 0x3524509c7ad0f52) (w 0x1bd43b9840507fe 0x31fc61b4a1792ce 0x2906102855d1882 0x284e20283ff1425)) (q (w 0x285c23e84811481 0x284c30e86eb0ee6 0x120604089670dea 0x31443f589f70f89) (w 0x26444b386f50902 0x26d2240c81507fe 0x1eb43d487a50b26 0x1f746378b5e936b))) (q (q (w 0x16f42c984b10a4a 0x3042258c40d0812 0x285e3e189f78a36 0x311a4fbc9f70fc9) (w 0xe0c4fb857d045a 0x12c450b80cd07ee 0x19d420283ff15fe 0x259c37a861d0dd6)) (q (w 0x166e066859a8963 0x1f843f98cfb0fd2 0x2045f189b50962 0x1bd430e870f07fe) (w 0x12c638d86cd12ce 0x187438781531369 0x12c604084b117c6 0xfdc3f183831511)))) (q (q (q (w 0x1fac3e28be3019a 0x120425887db18a2 0x12064c8881507fe 0x51c43e81110ebd) (w 0x37a2258c1530012 0x2443e81110232 0x22742588dd5080a 0x2644040848101ca)) (q (w 0x1f162df82e28963 0x2043f5cd490f39 0x1dcc040879d02a6 0x146c0d08c58902b) (w 0x1e9415286ff1946 0x48a152c7a30f5a 0xdbc107820b15fe 0x24ec64b89db0cea))) (q (q (w 0xa940a989fd0c3a 0x364137881517c6 0x2044c884810ade 0x564029807a8247) (w 0x7e453f800914ee 0x111c1b4876b0fa2 0x325c4b886a713b6 0x1e9c3f781531276)) (q (w 0x12044c880810246 0x5e4084860480f7 0x1494400842d10ee 0x20fc45086cf0d6e) (w 0x132c6518037089a 0x1eb43c580090f42 0x10243b986b10f46 0xbdc1c18ac5081a))))) (q (q (q (q (w 0x3341fb83a307f6 0x1ec1ff84050f5e 0x2044c884b10902 0x20040b682888213) (w 0x1f6422688f28247 0x1c3c36681230f9a 0xfec17b861d0e36 0x10143d780cd07fe)) (q (w 0xe8c0848be30f7a 0x10143d780cd07ee 0x2644240807b07fe 0x76c1a381708213) (w 0x16742ef84a90d46 0x1c3c36685bd0b7e 0x187438d8a030cea 0x10342048773127e))) (q (q (w 0x12920b8c44d0fb6 0x1b342de85df09f2 0x187438d8a030e1e 0x5c45f187e3127e) (w 0x1fbc3ed87d1089a 0xe8c17b81090f4e 0x3341fb83fb0706 0x1ec1ff84050f5e)) (q (w 0x1ee04089910902 0x1bc467585e50881 0x257415f8497009e 0x5ac0bf8a628213) (w 0x93c08441718592 0x30043aa4109800e 0x1f720bcc7410e9a 0x83e3b387cd1802)))) (q (q (q (w 0x2922152c24d0011 0xbe3288717005e 0x12063c9896f0f99 0x39a258c1530f39) (w 0x1eba292c09f02b2 0x16761ff840507ee 0x1e2358cd490ee5 0x1eba44ec9650fe2)) (q (w 0x20543db496587b6 0x264651481ee902b 0xa224dac27f03dd 0x7e44da89f7984a) (w 0xb243ce81c70e2a 0x26d604081c7057e 0xdbc224861f10ed 0x325c49d847300d2))) (q (q (w 0x1c52239c61d0d7a 0xa741dc868d1572 0x120230fc6ff1056 0x187c3e68473001a) (w 0x325c49d836b06de 0x2ac06684bc88e7 0x377c4028b8a897b 0xac24fec0ab019a)) (q (w 0x367443b86050106 0x1f342408107001a 0xfec17b81230f26 0x102420687af13fa) (w 0xdc23983ff080a 0x17ac30d883f0c32 0x1eca239c71b0d9a 0x24ec1b5836f0c3e)))))) (q (q (w 0x12344a34481992e 0xe0c1d187510eaa 0x110421f832f067a 0x12f46ef846712ae) (w 0x20fc30c80ab019a 0x285e4b386f50dba 0xffc38d86cd107a 0x1ecc20287af0822)) (w 0x2043ce84730902 0x239c9b503be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,103375185313602399407587400),(10,7261360160768925175141195842125895),(12,109962371203209),(14,7969745628951496163463),(22,954875282531164297),(23,42041318321503398634057158637879787673),(26,128103306305670),(28,14966702233),(42,38690090853200959778775087),(61,5111781310923742174502445749633145),(64,1117014766332076160),(70,106115154051119),(78,4722780864068981317664),(82,9335146994218279608473),(83,9187577560622870315190),(87,1080981568514555993),(111,837755301188075542),(114,133603213631638),(122,837769592356388891),(123,224852074258438),(132,5132051338104391258155297012924555),(141,102265051635847),(142,119859250954395),(143,3383607),(145,108205613039446760975294534),(146,1292669990642352160),(154,14832279698),(161,1022612225890252600466632581146),(164,1089973376687399081),(170,4362469405),(179,222104838832168),(183,11437526291494759424041),(184,1139544308938367151),(185,13208413748962376736809),(186,4612095881731566329888),(188,73148055569746315778056216),(201,71939609680754869359984774),(204,1080943083996774432),(207,891425031574052344718489616454),(226,67963150245879735727764341935806201900),(232,131406874632330),(236,47189460052425859838996917693020610586),(238,124523971651310819905904669),(240,777520040665255826518918438959),(246,940872213068905544127873450024),(262,96718788228417968478093329),(263,73148498570829460727971887),(275,72846488499401277683646608),(287,34456378341592113233592338),(288,130853696225326),(293,1099011913835520147),(300,8966117539901095993546),(303,921139219441970303187357958226),(304,15972311079),(307,172627285393437),(316,19646963250823611354791942),(325,968374537145409671),(338,842273747645841542),(339,34456525915544701768908806),(374,7505115550093248009750285254524978),(384,869291495575978128),(399,1094502817254269129),(402,16711819465),(410,3911052058430999183366),(415,8670987650769452613770),(416,1004403330808021039),(418,1630361895557636173),(422,4612095889977903415318),(424,576510785988304918),(431,6493974575657780330632),(447,16107839632),(448,35737886392352),(450,27506272503542194532073478),(455,3473536),(459,34457559077345613054541842),(475,1116992773347090489),(477,57491423240200901257642513571950837778),(485,12282405030),(490,76171514087164425658622131),(497,1540279456911474743),(501,76171219038350535688724649),(526,136903761952921),(528,136354006221005),(532,576510785921220633),(537,136904835670196),(552,118210050842771),(556,224306613780509),(568,138553297944732),(569,2821381865941917425247316611199725384502222880),(584,222109000056931),(598,106394770402113081545064480),(600,1572897),(601,981886983817895994),(602,1058448728246075526),(603,102816619348082),(604,1135026965348057115),(606,708176663804991346092713107545),(609,1135028616763703505),(614,69823657410009293121011916),(615,999917324843294803),(619,37783396483989687744757812),(620,36271648864101102147436584),(621,891425031574052344718489354278),(633,41875712506513727203578876721913847964),(634,74962256293718160435437736),(651,8781708649257690808459),(658,5792966772361025167496),(661,33853944816841031007174696),(668,8120705079),(669,9187577558970112794791),(682,38690090848689112069111840),(688,9187564045974891823249),(690,8892402629997260775591),(691,8892402627796626964589),(700,13651153631026661310546),(717,61484056457401133789705076231845535847),(718,999914576064487513),(720,105563585773601),(721,921139219441970303187357696050),(728,14905478146905801613352),(729,1121531011081502901),(730,136355885244595),(731,172629432950834),(736,124523824041323385426673696),(739,576527280542253112),(757,3539072),(770,213856219643910),(771,13651153631026661179442),(772,216055242899462),(773,218254266155014),(774,213308745809960),(775,222652312666118),(776,224851335921670),(777,224853617901608),(778,3449143),(779,3023169),(780,3514655),(781,3547451),(782,3383424),(783,21270102383926277968423985673801310240),(785,34456378341592113233592347),(786,3186967),(789,999919527894032538),(790,9335174031211019157671),(791,3514653),(792,3383583),(794,136905573982361),(795,2351232),(796,963872585308356635),(797,36270136028414079079350296),(798,220455571390504),(799,216059672625224),(800,3187015),(801,1135043456008904736),(804,32038452888361113923944458),(805,3285291),(806,17531121683048928624328710),(807,4612203994514123972650),(808,16980074664),(809,3481903),(810,3547439),(811,11437526296992653131814),(814,9335174016363987919017),(815,4722780858017976107030),(816,3547447),(818,106114953126063),(819,1035928531555983534),(821,3383611),(822,3416379),(824,14020102025499160502364),(825,129204361674891),(831,3547457),(832,999917878962176135),(833,3099395317538511470598),(834,3219787),(835,218258695880776),(836,3252563),(837,222656742391880),(838,224306009833544),(839,3252585),(842,3285323),(844,3285329),(845,9335124487216131956941),(847,3318099),(848,3187027),(849,1441220604597829680),(851,68725584363552),(853,3383639),(854,3449175),(855,3514711),(856,95665095450656),(857,3383643),(858,3416411),(859,3514715),(861,68725584298016),(863,138554573144173),(864,9187397371002539376776),(865,3023201),(866,1414180314733232157),(870,3449191),(871,3481959),(875,2842752),(878,3416427),(879,3481963),(883,37480832969660159670714408),(884,8892402621749313249456),(886,576522881959002160),(887,563012083009781840),(888,1099011914909311159),(889,65288894165720245814345873),(890,3416435),(891,3449203),(895,4722911480553876947000),(897,76473745663672971553325268),(899,4464634540574997348384),(900,999917328870465671),(901,172634801659954),(902,14161469587),(904,70377133670492),(905,8633918497494601515146),(906,70373106647072),(907,139103053766856),(908,576509136654090295),(909,3440768),(910,76171514199766513923891408),(911,576509136654188566),(912,1053958323832209555),(914,8191340775807120760979),(915,16443138216),(920,299615645461891771488432029721),(933,117659959230487),(954,9187550532425552830630),(955,824251650810200202),(958,8486186851289478258711),(967,1117010367815032890),(994,96718788480653085936984096),(996,106114953109664),(1013,105560699953184),(1016,1035923583015133318),(1019,1094495120471548102),(1020,14832836817),(1021,126453501706287),(1022,176473763954710),(1023,1117019161626460249),(1024,13208413754460270542886),(1025,1117024659184681049),(1026,1288079525166710806),(1027,86447346669393527330840598),(1028,3449209),(1029,3088705),(1030,1094503917638443206),(1031,119311441690777),(1032,36574175471417936736157721),(1033,193519952724033),(1034,9150666046528579551360),(1035,1035947773545725979),(1036,106115422683169),(1037,563016481593032760),(1038,70374918848544),(1039,1116976279062282272),(1040,70374650413088),(1041,139104933011672),(1042,3099395317540793450536),(1043,4722884455657577693222),(1044,576527279736946744),(1045,544999334170386520),(1046,74962256325246109491986630),(1047,119311240405195),(1048,3547423),(1049,129205167055014),(1050,11142297321521979711530),(1051,100617059221639),(1052,100617059246215),(1053,11806425149669892284448),(1054,7261652348774667903998045014859879),(1055,3506304),(1056,576491542320398358),(1057,114856808282398597606768730),(1058,8191322754810400415879),(1059,1094477525801844870),(1060,126457864577158),(1061,2629947),(1062,4611978784842518511658),(1063,1139543212648366288),(1064,136904768675993),(1065,1139547611231568050),(1066,864759302471499804),(1067,38690238458685343983665184),(1068,1121530463808848073),(1069,3514721),(1070,1445725855304843296),(1071,4612095889978306199584),(1072,132504104542368),(1073,3121473),(1074,120407060603014),(1075,38689020838453646253621274),(1076,190769227186202),(1077,707150362641645626),(1078,3210026233591258021926),(1079,15385998821355812511803),(1080,2892119),(1081,3416445),(1082,15637840039),(1083,213310893555784),(1084,136905506881703),(1085,414379548592177184),(1086,623996742166801316111747072139),(1087,1062978718233223343),(1088,1139547611231699122),(1089,127005875372207),(1090,136352327802993),(1091,16644571265),(1092,1040437629077037231),(1093,127005875364010),(1094,1004405532986228875),(1095,116560246309013),(1096,66196252509633430609363084),(1097,1071959527463968907),(1098,74962293218737005958398120),(1099,1071962826468614313),(1100,1035930179346415643),(1101,16644964481),(1102,69520909257093994834395270),(1103,1085498366644265136),(1104,3481969),(1105,138554573168849),(1106,94909827478753528008081455),(1107,130853629116465),(1108,12550643836),(1109,6287707926264115781526423093952522),(1110,8486484158686758821927),(1111,6235720156976914792593),(1112,16040878255),(1113,1918659564040838266886),(1114,32340684347767820887670790),(1115,1693419988129865753),(1116,9150639008432972570679),(1117,1116998270905163831),(1118,38688024570136484945068058),(1119,138550948733084),(1120,13208332681418425950255),(1121,3121467),(1122,209460924923930),(1123,1071985919098314891),(1124,8892402629995381784720),(1125,1139543212648317098),(1126,111834973357709642949214290),(1127,130853629116459),(1128,130853628108839),(1129,1049431081818857606),(1130,1139544862318485724),(1131,9335052420824927125704),(1132,8191345281055680061587),(1133,130853629149353),(1134,9335169527061367455956),(1135,1414193508872806426),(1136,1103514963975757970),(1137,7121204408759574691976),(1138,1071952929924366481),(1139,13355960682153647882282),(1140,70372704010282),(1141,11437445227251558137903),(1142,139103053611165),(1143,138546586230899),(1144,905332938320978086),(1145,1711436585461702748),(1146,102816283836459),(1147,1071957328373555345),(1148,1094495120404332698),(1149,13577366650333239574576),(1150,8191349782456284315798),(1151,74962293218737005958660296),(1152,134704738697353),(1153,61484056457401133789705074582578061410),(1154,8634112159971199967296),(1155,61484137663793644405439341881795108967),(1156,136903694131305),(1157,70373106712608),(1158,17833685210871661313736710),(1159,138555110105300),(1160,16645005533),(1161,69955552220664109067963232467118645286),(1162,1094477526070509718),(1163,16712106089),(1164,13208990287230585815078),(1165,1094477526070542490),(1166,1139543212648243404),(1167,127005875404967),(1168,1121530462131003561),(1169,16913006721),(1170,139104932790440),(1171,8966117539351138853014),(1172,9335110969269954388122),(1173,133605831188693),(1174,8966135555399117086874),(1175,1121530462063894697),(1176,999917328870744214),(1177,118209782145162),(1178,10552375365464662663200),(1179,1094498968359362743),(1180,100617461899411),(1181,70374918914080),(1182,576511335945879578),(1183,68725584314442),(1184,8634076146574324023500),(1185,1441220604597829664),(1186,4722762843619466625046),(1187,7505387856700126030729720984199195),(1188,13873055053439984148568),(1189,139104932995265),(1190,13356005721448725102666),(1191,9187564047074940551344),(1192,1288061931168702486),(1193,1558314196654440474),(1194,1657386792527913033),(1195,70370891874326),(1196,86446239720610822038487062),(1197,7453250304037310570635),(1198,8966176068551893532811),(1199,1085494518957400233),(1200,106114214789265),(1201,121504625524768),(1202,1540348726211133462),(1203,3408000),(1204,3121280),(1205,70377133736044),(1206,576509136654090262),(1207,576510784042172438),(1208,576529477686001693),(1209,69521204589670402100478086),(1210,576529479565672540),(1211,576529479565672539),(1212,100616656593031),(1213,1094492919233421465),(1214,8966176068551625236614),(1215,6863008549520195043499),(1216,70372703944730),(1217,576493191252230170),(1218,1058448728716075162),(1219,50583440990233),(1220,576490992228941846),(1221,8486502191785355919560),(1222,13356163207),(1223,623996742240588306150480822446),(1224,6457126129003051622432),(1225,4929100957977402257311998371430447),(1226,16175161566),(1227,1288077325875019802),(1228,13208413754460270772294),(1229,15772475614),(1230,136904701575337),(1231,136905641320616),(1232,71939757254709658328088714),(1233,1121529913046130869),(1234,8966176093294126874824),(1235,8781695141208057888968),(1236,9187573055923462799573),(1237,1139547611231781084),(1238,864776896603971648),(1239,9187573046026784006295),(1240,1121530463741853863),(1241,9298280515572252205216),(1243,1121529911972389045),(1244,1558296054712582203),(1245,614085362801592058547415859383),(1246,8670969634721743126733),(1247,9298276039463033012434),(1248,8892389112049741201553),(1249,8191340772507713495179),(1250,1396163716999209010),(1251,74962293209729256948105416),(1252,1139544312226996437),(1253,8781713157805590659276),(1254,70372704010266),(1255,563012083009585200),(1256,98417969029258),(1257,1121528814205984976),(1258,316950432420339000156650594336),(1259,96718234826095207838384153),(1260,106114214764689),(1261,68723839205408),(1262,38689795678261536532856864),(1263,208915598835803),(1264,626472622171621152804904214728),(1265,133605831123122),(1266,16175128798),(1267,9298244509318174605513),(1268,119861331779735),(1269,127005875183751),(1270,576496490189815840),(1271,316950432235871559419555078176),(1272,132505379938449),(1273,134156726722611),(1274,963856092365529116),(1275,100617394970774),(1276,999920078253408339),(1277,999920078252826651),(1278,5801383230798253396584395101118496),(1279,139101174177937),(1280,8523395679382683443335),(1281,8389558363),(1282,83021718093850),(1283,1666466560019808338),(1284,37783101318056363772248104),(1285,702645113344196696),(1286,9335151511563212128460),(1287,76473745650166570851860680),(1288,626472924403067052012930293960),(1289,61481906571502560824234543372699377728),(1290,14020647011082321240156),(1291,1551071083268958695626849930842923606645372151265172389912),(1292,8781713157805590683853),(1293,409875948964806685),(1294,127005875314838),(1295,1441222253865263129),(1296,1085494518957662409),(1297,76473450479736795956920521),(1298,1085498367919333552),(1299,76171292834334579537576138),(1300,97315369525280),(1301,1139544311555875029),(1302,8191327264457341984921),(1303,1139544311555612853),(1304,131957099831405),(1305,916177787583101432530488442964),(1306,1085496717980950733),(1307,15973703895),(1308,12953387165),(1309,132504104468625),(1310,1288149352677900310),(1311,9003105614086855344295),(1313,8966104026352293486731),(1314,8670969634721742938251),(1317,1071983720075436198),(1318,8966180598543021744346),(1319,2332699959924212464562009437978630),(1320,8929066404872709161106),(1321,1139543212648243401),(1322,73148203431966121018425546),(1323,4722929499349694554144),(1324,999917878961135639),(1325,1666466566462398514),(1327,599233709365912283561411625098),(1328,599233709365916789913845137612),(1329,133603213631654),(1330,121510733349021),(1331,138554573168861),(1332,589329584920792334981152489639),(1333,1139544862318362829),(1334,16712106073),(1335,1121530456224530464),(1336,136903762043084),(1337,76473229078273864857370779),(1338,1135039056150757441),(1339,16107307089),(1340,136905372664009),(1341,127005875404950),(1342,1139541013624946888),(1344,9335174029561080225960),(1345,1099011913835569335),(1346,1090000867967975594),(1347,576524531696156754),(1348,4722888963655520280658),(1349,12550733852),(1350,16443654365),(1351,136905372663977),(1352,7969754636150751019153),(1353,9187519004481060266153),(1354,136905506881717),(1355,9335174031210750632136),(1356,1080992568866226350),(1357,1288059731944095769),(1358,1067475172176052429),(1359,9335174031209609765079),(1360,76473745663681217957617864),(1361,1085496717376938195),(1362,1121529911972421813),(1363,1094495120471548039),(1364,819738705199775883),(1365,9335174031211019157681),(1366,1121528814339891369),(1367,139104932790485),(1368,8191340768109532520602),(1370,16980123816),(1371,995415378108162204),(1372,1842034374364004401),(1373,777460801234050365134383431720),(1374,1612398074985767010),(1375,36272091640008665385730100),(1376,1094502817254269082),(1377,8966176086144348250251),(1378,8966117537701804040339),(1379,1121529913046376658),(1380,1121529913046393045),(1381,8966117539350199099539),(1382,10551947485560669921312),(1383,102266796662930),(1384,133604757094517),(1385,1094477525197996179),(1386,824242854582960266),(1387,316950131222090942203143323680),(1388,1089990971155439762),(1389,74962256325246109492125894),(1390,9335169527061703000269),(1391,136905574113449),(1392,12618090910408166268950),(1393,12618090910408166268998),(1394,27202970889757340920266758),(1396,139104932790453),(1397,1950089428668301334),(1398,120409073868934),(1399,1135044011537268916),(1400,37783396502006285545832488),(1401,12765561280206010277917),(1402,116009685147786),(1403,842273192118280246),(1404,130853696299051),(1405,1116992769119141913),(1406,224854087524358),(1407,11806479223652350337056),(1408,114859759342597481028821024),(1409,1747432393037717551),(1410,222657211752454),(1411,1819489987075645487),(1412,102816485294234),(1413,72846562340433964538658991),(1414,133605831155925),(1415,1094503917571219669),(1416,58034195414786414059061384),(1417,188572150399041),(1418,8781704123664878059658),(1419,1085498363825406097),(1420,3506241),(1421,1425552),(1422,8966176092743431536844),(1423,1121529913046163637),(1424,1040428282691272873),(1425,12953542824),(1426,614091106047866526267778638024),(1427,9298280541962947076241),(1428,10552519480646496944150),(1429,9335052420824927109274),(1430,8191327264457341853834),(1431,98416425255046),(1432,8966135548799832473746),(1433,14020102025498824892461),(1434,8486502191235264069766),(1435,69521425968616430548181126),(1436,1094498968963571890),(1437,1094498968963571893),(1438,73450582456316567458594962),(1439,8929066404873044705419),(1440,132502963740842),(1441,127005875363990),(1442,589329282504820461436558229638),(1443,1040449725651321031),(1444,599232499111764944048062873734),(1445,1878064824006098994),(1446,576487143736950822),(1447,9003105606937009897652),(1448,7342781988398347997290846757937250),(1449,936845488912662544),(1450,12886081569),(1451,4908892835657731691631724427624587),(1452,9187564047074940698790),(1453,1414162722278776874),(1454,136351656190009),(1456,13651113095330943262770),(1457,11437765008663691845682),(1458,9335174031210683580598),(1459,1071985919098724522),(1460,1179695),(1461,12483526683),(1462,7305658333200297050248),(1463,1080966175620202523),(1464,12987084357369210339357),(1465,13577668391508340703279),(1466,9298240007917839073450),(1467,1071957328373563527),(1468,824256600088977543),(1469,129205167063215),(1470,138554371817681),(1471,9298244511517399384240),(1472,8781690634858845749382),(1474,138548934844507),(1475,1099011915781652655),(1476,1116978479696125980),(1477,1117012564556595289),(1478,122607359090854),(1479,1139543212648366256),(1480,73450730043779953600913542),(1481,8634076146023963771018),(1482,8670987648018593210506),(1483,1089998668676251814),(1484,138553096110173),(1485,138554706436213),(1486,4722929496602325114972),(1487,16175194339),(1488,8486321992267675230262),(1489,1071953480082858119),(1490,67103352950441142543122578),(1491,1071983716719779975),(1492,788223404620783751),(1494,14295900304),(1495,1121529364297031849),(1496,111225640025577860217970735),(1497,1139543212648267957),(1498,1121528814205984944),(1500,1004422028345139366),(1501,139104933011688),(1502,1414189110826254383),(1503,8191345281055680061597),(1504,13355929156955920621615),(1505,1094503917571219657),(1506,1071983720075223209),(1507,9187577560622870315189),(1508,16913465473),(1509,35737819283481),(1510,136349643120727),(1511,136353804386393),(1512,106114617516192),(1513,106114147549217),(1514,14362026009),(1515,14362542169),(1516,134702456807590),(1517,15503966383),(1518,8597218688323234226386),(1520,96768768655403),(1521,15772401839),(1522,7969961806681882173575),(1523,1071985915743035531),(1525,130857521504425),(1526,76171514199768713148104873),(1527,1121518367436062921),(1528,127557711364185),(1529,127005674037415),(1530,8781704146205202055343),(1531,76171477315285562806427817),(1533,132504104632497),(1534,1058466322579603590),(1535,111829881506892948957519927),(1537,119311374590104),(1538,106114214731921),(1539,1441220604597764128),(1540,9298280542513910939817),(1541,129204428857483),(1542,175929981149209),(1543,10201727009),(1545,562985691509047338),(1546,207175479537516550),(1547,138548935098401),(1548,9298276039463032750258),(1549,999919524135018579),(1550,130857521545391),(1551,13208386729564038815782),(1553,16175055023),(1554,100617394970791),(1555,1071957328709157039),(1556,842267148361449518),(1557,109412029908191688335450154),(1558,69521425955105635021537414),(1559,74962293209700666021634215),(1560,74962293218737002804281519),(1561,1094498966211616915),(1562,9187577558970112794774),(1563,9298276032309361516649),(1564,9335137998015013798062),(1565,136905574195431),(1566,6936839127603273488371326264623110),(1567,1121523862846480534),(1569,9298249001915302977622),(1570,130302598029450),(1571,118209782366361),(1573,8966153550553756868782),(1574,102816619585704),(1575,1135041812513841332),(1577,113643749955257346237980728),(1578,1071962826267287722),(1579,1099011914909573335),(1581,1841985993033531402),(1582,8191345281055143190685),(1584,8670969634171383144587),(1585,842273747042107546),(1586,7121285486199533084817),(1587,842270998262898835),(1588,133603213631623),(1589,102816619495574),(1590,102816619487367),(1591,34155253799430815851380785),(1592,136905574031573),(1593,224306613936200),(1594,1058470170803429546),(1595,1071957328440713385),(1596,118209782366355),(1597,127006143864982),(1598,134702188167317),(1599,68727597850716),(1600,73448811159008440918695962),(1601,11437499272096421175318),(1603,1094495120404078731),(1604,100617059377302),(1605,14967038042),(1606,126456051392551),(1607,100617462005907),(1608,119857236893723),(1609,75264524642109965081100456),(1610,66526628151328),(1611,66526359715872),(1612,837755298705260571),(1613,9150620988537844391975),(1614,1085495069049110694),(1615,1094495120403939478),(1616,1094495120404390089),(1618,1396163716999208998),(1619,1071985916481233065),(1620,11806492730053185888288),(1621,1135035763588415581),(1622,11437247068317056942099),(1623,138554573168781),(1624,1819518574713471015),(1625,118207768879242),(1626,16711065689),(1627,14314966166514163875880),(1629,136355549028417),(1630,109412398870107956040917039),(1631,72543223887199210361200780),(1632,8707921672963121168558),(1633,8191345281054136311891),(1634,222659493994568),(1635,297140974715081595626671513649),(1636,98967926202513),(1637,224308761436232),(1638,1842038771873669164),(1639,157240296472602),(1640,8781442908838773801098),(1641,1914089222441812010),(1642,12987070839973459787793),(1643,37783396483989686670753832),(1644,1135029712113606742),(1645,213858971246598),(1646,563012083009732650),(1647,132503232192687),(1648,1121529914053157045),(1649,8892402629995449114800),(1650,136905372803252),(1651,130853629149233),(1652,8892402629446632841386),(1653,8966135553199758000274),(1654,106114684526745),(1655,1071983716719780009),(1656,1080995317913796655),(1658,106114617417881),(1659,96768768688167),(1660,576529477149130781),(1661,1135024762164027481),(1662,213858702778378),(1663,34155253821948813988233265),(1664,544971292731113504),(1665,76473450493255291823153328),(1666,1558295504352665629),(1667,4362469408),(1668,1121528812057993369),(1669,9150404794861318774800),(1670,8634098666219110793391),(1671,576523978181894170),(1672,13872496542763753201720),(1673,576510785451458589),(1674,563012080190742560),(1675,8892402621749917253808),(1676,1396146124410372123),(1677,2176950012070290743302),(1678,576519580135342127),(1679,8486484144393913065499),(1680,9335174031210683621558),(1681,8195009592078595304595239553302568),(1682,27179474962),(1683,11142099159290017587238),(1684,950361788171845811),(1685,1085497268340654256),(1686,1139543212648169648),(1687,234213022099636242),(1688,106114751733806),(1689,532536),(1690,37782363281649782474809391),(1691,842271548421562534),(1692,132503232192657),(1693,11878801440),(1694,76171514204273412018692263),(1696,13651108587333000773682),(1697,8781704146205403381935),(1698,1612380482799722566),(1699,1139547609419579561),(1700,62126769430560),(1701,576519582752784426),(1702,4722884455657577725994),(1703,7261399777570449922909246547361830),(1704,292762566370123794),(1707,986403777450582091),(1708,1135043460169924701),(1709,1400689857218936864),(1710,8892402614602017669289),(1711,576522879072731153),(1712,16643727447),(1713,98414881103898),(1714,1121515068699803817),(1715,9298023807094688735388),(1716,2007208),(1717,12550733981),(1718,16443580583),(1719,106114953125934),(1720,12617969311015109836819),(1721,2064513),(1722,16912711773),(1723,9298262516566905512115),(1725,14630756445),(1726,9298240006267967332527),(1727,1121530462466654360),(1728,129359785358014605865254938),(1729,1089998115900416169),(1730,599233706930532178887803527200),(1731,4722911468458174840861),(1732,8781713157805120503947),(1733,6937420966373134871370592548429897),(1734,576519580135317530),(1735,136905507012789),(1736,1139525066746101866),(1737,990912328102002771),(1738,136905372786904),(1739,601710798849949524908637053062),(1740,284752506234715910802440798214),(1741,1558304301049856011),(1742,576510785250131994),(1743,599228873367202145805271425056),(1744,106115154428032),(1745,1121529913449144499),(1746,132504104468526),(1747,15637840049),(1749,102265050841121),(1750,108203104088588605979025455),(1751,1966209),(1752,12886147105),(1753,1277985),(1754,106114952986769),(1755,106113610784913),(1756,106113409425553),(1757,14966014038),(1758,2031745),(1759,10470162465),(1760,133605830860978),(1761,16309305525),(1762,8228216246803560079508),(1763,102264245534753),(1764,16913399937),(1765,8855491099955487432747),(1766,968389381894357081),(1767,132504104411281),(1773,10470228001),(1774,157234122432534),(1775,1116994972370542650),(1776,14631256091),(1777,16644243545),(1778,12987624804170586619936),(1779,1135043455740772441),(1781,76171477058537498595442720),(1782,1117015313335664729),(1784,106114214723617),(1785,16912195675),(1786,12282405014),(1787,133053390708902),(1789,14020660535082456449116),(1790,940910601334199779887437021270),(1791,10469728283),(1793,76473745663672971284521112),(1794,9335174031210079535255),(1796,9298212957725321977899),(1797,1837530776347484185),(1798,599232500034174211926862971030),(1799,9298248954636302745656),(1800,8486502191235264340118),(1801,981886981938348054),(1803,1288131758478589974),(1804,9298276039463033053394),(1806,1134992876594987040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569485,get4 s2569485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12062a381cb0a2d 0x1ee40a847300f5 0x48e38d86cd0245 0x24ec1b5836f0c3d) (w 0xbdc0914473992e 0x10143d78a0507f6 0x1e743d9847307fe 0x1ee03d80f30102)) (q (w 0x22091c39d0b19 0x33c41e451788a2 0xffc20287af0012 0x1c6c366879d08e6) (w 0x1ee03d80810f66 0x11ce0e4824d057d 0x24ec30fc9ad0f41 0x3431280c2902b))) (q (q (w 0x1efc6ce895710ee 0x16860a985a08187 0x1e8a312c467087d 0x204258483d82a6) (w 0x264203dc07b135b 0x26460e3865102fe 0x1a34310837100d1 0x3405b86110c16)) (q (w 0x1b60368714936b 0x1ee3dd807b0f6d 0xdbc1d8825d18dd 0xb8c49d8d9d139a) (w 0x55407e8d131a0a 0x1adc30e8675089e 0x2141cb40fd907e 0x24ec267842c9483)))) (q (q (q (w 0x21f2267c83f0d6e 0x2ac2674a478212 0x25c14244cf92ae 0xef46164a498122) (w 0x1d821d7c3af05e2 0x101449d8a5d889e 0x359c15f4a7f9b3e 0x1dca559c1cd1196)) (q (w 0x361c3af4a7f94fe 0x26445cc4ae78f3e 0x7744c88cfa96bf 0x24ec202840d0ec6) (w 0x29fc573861d16be 0x31ca0eeca470102 0x2b8c242861105f2 0x101457080bd016e))) (q (q (w 0x1abc3d187a90f3e 0xbe43414a7f90b6 0x2b8457180bd016e 0x1124357805515cf) (w 0x20fc42d84850896 0x2dc188868280ab 0x1f745708ae3017a 0x112464b86af00aa)) (q (w 0x20fc42d84850896 0x15416587ca80ab 0x1c3c6fe40558d4e 0xb2c67d844d0c3a) (w 0xdc3b98055080a 0x1eb437c857880ab 0xb2c53f838d091a 0x1e8c3d4879f0f4a))))) (q (q (q (q (w 0x1be64c887f28af3 0x1f2a3eec9910fc1 0x1be43ee8ae71322 0x24ec35384490896) (w 0x1be641f86af006e 0x33ec621851912ed 0x337c4c881f5185e 0x15e42a186f9080a)) (q (w 0x1ec0408055058e 0x1ef202aca47006e 0x11346fe45798d4e 0x1c3c2bc840519f6) (w 0x1540e688cb0c3a 0x291c24c807b03ba 0x166c3b640558f62 0xffc20880fb02f2))) (q (q (w 0x1bdc52e893b099e 0x1c6c1078d850d9a 0x2d7c3af41798ee6 0x166c3b441dd889e) (w 0x3ec3a087670eda 0x24ec26783ff0822 0x1c6c36686f703ba 0x2acc0bc84991566)) (q (w 0x126402a807b0102 0x77635388a882f3 0x123448180cd1bc5 0xffc38d86f70d9a) (w 0x32ac33887e8841f 0xb2c30e870f041e 0x3340ac86f2841f 0x19c639d87550af3)))) (q (q (q (w 0x83c3ff85790e69 0xffc20880630ce2 0x5e402a877303ba 0x150c61281f680ab) (w 0x1540e382c700f6 0x284c3a3405582f2 0xa403c41798822 0x1ec4ca805483bb)) (q (w 0x2ac6ff895680ab 0x15443e82cb01ca 0x93438940558f62 0xe346a041f78012) (w 0x265402a81f6841f 0x15603d8c2300f6 0x1e920fbc4730011 0x11ce3d187a9104e))) (q (q (w 0x2bfc2e184d113dd 0x19d438d88090b26 0x2ac70945798c3a 0xebe1d78b348ce3) (w 0x832379c99500f5 0x1b439f420d8542 0x1b63538c970f5a 0xf6c18880110709)) (q (w 0x1e921c2c7af07ba 0x34743da46f99326 0x1e343388285045a 0xbd202ac0550ee6) (w 0x34e45b4467193c2 0x1ec61180548e83 0x23544a4884e80ab 0x325c404844706d2)))))) (q (q (q (q (q (w 0x1523eec71b1276 0x85c63b40558de6 0x944386858e9293 0x7c24c9c0091323) (w 0x150c4a449e182fe 0x31fc2068d349293 0x19d42bc89db15fe 0x1a7c6c54a138c3a)) (q (w 0x114c57f8b0713de 0x1014410893b13b6 0x20fc357861d0cea 0xa840fd8622948f) (w 0x1c5468e82b3053a 0x1f743e781bf1216 0x17ac30d8a470fae 0x188e202856f0f22))) (q (q (w 0x188c52ecc230ee5 0x188e3d0826f0f5e 0x2c1c2df8cc50bb9 0x19d44ed8aff05c6) (w 0x29fe206861d0e1e 0x330a559c9950f49 0x24ec543875f088e 0x1e942468b5f92e2)) (q (w 0x2e0e04087a90f46 0x170c1c1849f07b1 0x111c38286af177e 0x187441f8b5f0ebe) (w 0x164c3cf89711276 0x2e0c29f8a370f52 0x164c3d1805500f6 0x1e925afc0810f52)))) (q (q (q (w 0xe0c4ca87a31512 0x1e7c3a380cd07ee 0x2d7c1ff84050822 0x2043d487ad0b26) (w 0x15e43e54a8980f6 0x1f2e1ed87c10f8e 0x2e6c2e1831913dd 0xb8c14e87051042)) (q (w 0x1ef44f7c61d0cea 0x28a40f94b5f8ee6 0x1c5ab804f1453 0x13242b34b838a86) (w 0x23d22b3c5c30bb6 0x1f9400484ff049a 0x7e42b385930bae 0xda4382870f0dba))) (q (q (w 0x208430e89670e2a 0x2a24220832f1276 0x258c02a807b0a86 0x111c36e8b508fcb) (w 0x24ec4b3824d091a 0x243f087f30fd2 0x1ec5af8b830fca 0x159a3f2ca8900aa)) (q (w 0x1c1438781f91736 0x208430e871506d2 0x1ec3f287bd0a7e 0x35043f445679512) (w 0x8b44f787e10fe6 0x11041c1804f057e 0x1c6c22386f7087e 0x15428b87731276))))) (q (q (q (q (w 0x28a23f2c5671512 0xe9400488f5838e 0x150c49d8447087e 0x2a2402a807b0fca) (w 0x159e03d89950ace 0x310c57f89d50bb9 0x19d4206840519f6 0x1ee23f2c61d0e1e)) (q (w 0x13c15f822d0afa 0x111c21f84410706 0x1c6c37b870f0bba 0x166c6f349d58c3a) (w 0x27543f087f30fd2 0x1f9428b82e30b7e 0x1c6c33a86cd0dee 0x2a2402a87730c3a))) (q (q (w 0x2a1a2cdc56707fe 0x31fc246844713f2 0x1f043e38c430f86 0x150c47a49d599f6) (w 0x1b3437b890291eb 0x23d40044903891a 0x1ec2cd89d50e4a 0x10141ff8a8900aa)) (q (w 0x28dc3f2459b8ace 0x1ec2cd853f0ee6 0x159e02a8a890ace 0x7dc0e4833d18e9) (w 0x15424c859b0ace 0x1b7448387a483ef 0x259c3ee84470dee 0x1e8c3d4893b0e36)))) (q (q (q (w 0x15fc2468d908acf 0xafc11687b30f72 0x1d522cdc383009e 0x166a0eec73b03ba) (w 0x1c84004871503f2 0xda437b843f0882 0x24ec410871b088e 0x1540fb85670a9a)) (q (w 0x1ec3ee808100f6 0x240c38d459b83ee 0x1e7c3a38ab3019a 0x1f761ff87a30f52) (w 0x12341b48d2d0f85 0x1a8422c8a33103a 0x16fc14e8b030c26 0x7fc33a86f705c6))) (q (q (w 0x187438d81f903f6 0x1f043e387630e2a 0x102420284270596 0x311c3a84459881a) (w 0x2a1c2be848d045a 0x187433a82e30b7e 0x1ffa3e1c71b0dee 0x119c3dc87c3005e)) (q (w 0x11142208383077e 0xbe4ca841107fe 0x15f446e855f03b9 0x10fc1c1839b0ca2) (w 0xda42b641dd8bde 0x10d42f3881d17ba 0x80c2df81dd088e 0x8b438a82e303f2))))))) (q (q (q (q (q (q (w 0xbc0278049057e 0x187438d86750dee 0x1dcc3ee84590a2e 0x166c1ff84050822) (w 0x1ec0fb80550102 0x7762f38d02805f 0xbe03d8c23005d 0x1ebc0fbc3a50011)) (q (w 0x127c3d283d9067a 0x11041c18a87091a 0x24ec2e18447087e 0x1abc30e87050b26) (w 0x1ea43d68179107e 0x5e63d1871b0dee 0x1abc3e580ab1691 0x80e1c18773107e))) (q (q (w 0x1d5221ac2a31c1d 0x10d43ac874f1426 0x1c1018b49019a 0xbc3b9805502f2) (w 0x35343f442038102 0x34d221ac5791c12 0x11663f08c0715fe 0x116421a8a470fe5)) (q (w 0x24ec3d783d90622 0x20fc35786751042 0xcbc10181f70c3a 0x111c21f84410706) (w 0x5e43b984271276 0x7de02a8081005e 0xc4422c85790f71 0x10fc1c183d90f7a)))) (q (q (q (w 0x208433a86af088e 0x1ebc30e883f1276 0xe945fe42038ee6 0x80c4b1843f0882) (w 0x20402a817903ee 0x80e3e285dc83ef 0x2a1c1fd85bd1579 0x1fa43ac848d019a)) (q (w 0x111c10187e10fe6 0xffc22284410706 0x1b3430e870f0cea 0x239c3f442038e36) (w 0x29fc3f087f31c12 0x259c36e8203065e 0x80e20287af0822 0x1ebc3928bfd0889))) (q (q (w 0x17621ecc3ff080a 0x1ef438786750f8a 0x143c2208519088e 0x2419e861d0a7e) (w 0x10143d787250406 0x1dcc24c81f707fe 0x1ec02a802f02f2 0x5e603d8c230102)) (q (w 0x13c0f981f913b5 0x241c3a841f78a86 0x2592101c74f0eaa 0x2d2221ac0ab019a) (w 0xa8c10184350e1a 0x111c21f890b0706 0x1abc02a85671276 0x1b7438d86f7107e))))) (q (q (q (q (w 0x5e424c8c3912ce 0x80e040802f00f6 0x2d240668a170ffd 0x10d61ff87250012) (w 0x10fc2ce84670979 0x1eba22cc4050f5e 0x80c2028411086a 0x308c02a8179005e)) (q (w 0xc84076402f80f6 0x21f40044179863a 0x1ef4523879c8407 0xc763b987af084e) (w 0x243de81f70f39 0xe8c18e808100f6 0x20421f84410752 0x7de02a802f0ade))) (q (q (w 0x80c1d489111505 0x125c23089be8407 0xe8c1fb83d9097a 0xffc20286190f5e) (w 0xbc101893b107e 0x7de0fb844700aa 0x26543898c870211 0x2da2101c24f1236)) (q (w 0xc763b98289113a 0xf6c05584410092 0xe8c41f86af0f5e 0xda4004843f0706) (w 0xe8c3d784051042 0x154017843f0752 0x1ebc1d184588093 0x20fc49d8619080a)))) (q (q (q (w 0x1ec1018049088e 0x308c02a802f03ee 0xb4196402f80f6 0x464004404989d6) (w 0x7de0898e1c80ab 0x1d9a101c1d5047d 0x113c3b6876315ce 0xccc280423f8892)) (q (w 0x26d430588b50d2e 0x255c22a80bd016e 0x1f3c3b287bf091a 0x1abc11f87cd0fa6) (w 0xd244b386dd107e 0xeba11fc93b1042 0xa7411f83af940a 0x44440a890b0542))) (q (q (w 0x20400480f3006e 0x231c004423f805e 0xbc03d823f0a7e 0x8fe0178a490932) (w 0x255c35b80850859 0x1d8c41f80c3089e 0x4441d780c38f7e 0xbc079826f0012)) (q (w 0x10342048411080a 0xfdc06143af847e 0xebc0488099021a 0xffc01780f304de) (w 0x10342048411080a 0x30e0178aed047e 0x308c0798a051691 0x1ec061802f1492)))))) (q (q (q (q (q (w 0x13ac625856c8187 0x2082086c36705ea 0x4341b4823f9bc6 0x178c142816b019a) (w 0x9b44888c1902e2 0xeac004804d008a 0x24dc37889e30132 0x30c017807b049e)) (q (w 0x2ac18e4099892e 0x2401b8045070a 0xda435680f31b3a 0x101438d86231042) (w 0x2046118a490f5e 0x264061802f00f6 0x8b444e8286821b 0x38244c1806d140a))) (q (q (w 0x1a9c1b480450f36 0x1dcc07988210012 0x203c3f880f0808b 0x4a409382890e92) (w 0x242c2f482a30a6a 0xa1459a86f90b6a 0x24ec223811d140a 0x11403d877301e6)) (q (w 0x20401780990f62 0x1e32022c10d0186 0x20c44fe82851ac6 0xbc079810d0bd6) (w 0x264a022c0450132 0x125c0618045000e 0x30ca022c07b1846 0x154017406d812e)))) (q (q (q (w 0x7dc0044055808a 0x44c16a4097880a 0x11404b8a2f0012 0x125c0618081005e) (w 0x1d1a02ac0550f5e 0x24ec2088b8902aa 0x32842b680cd03f2 0x1c5c2f088fd063e)) (q (w 0x10ec279844708c6 0x24dc004804d0226 0x20402a83a318ae 0x125c022806d00f6) (w 0x26b4379802f0186 0x11619c8ab0805f 0x11b202aca9102d5 0xe446cc40979256))) (q (q (w 0x30e01787ba8133 0x327a086c66d10dd 0x71c15f411d819e 0x48e2d581228253) (w 0x9440aac3a70b1d 0x1c08c8b5683ef 0xc760678b3684a3 0x110218fc3390875)) (q (w 0x250219cc3390232 0x3244159431f863e 0xeae5a387f6870b 0x137464e81a717d9) (w 0x14bc4e543af9926 0x10d645d877887b3 0x7d221dc8430f9d 0x41c21644558976))))) (q (q (q (q (w 0x1e9225dc6d708b3 0x54c3d044bd82a6 0x145e6b18c8089e7 0x157e50f80b10ff9) (w 0x159e17782f108d9 0x145a2bccc070f39 0x25a28bc447020e 0x25e526849506c2)) (q (w 0x15f64b388731429 0x11622cdc35b0dd1 0x130a2cec10710d2 0x145a261c71d1352) (w 0xd844e345178bea 0x24c4b945b586b6 0x145c3d845bd800a 0xe9c12a45178f7a))) (q (q (w 0x1d240a68de48b7f 0x17cc2fb87a68bc3 0x173425785888c47 0x73e0e78512895f) (w 0x1e9a36bcdb11275 0x2112374c8851976 0x2e2c49d4305860a 0x1be64c387488de7)) (q (w 0x1c363d88d050ec1 0x41c44384b1099d 0x1c4c6c687ce8e27 0x19c42a187731922) (w 0x28ac23782ef06b6 0x145c22389e5092e 0x3f43db4671910e 0x221c3ce87610962)))) (q (q (q (w 0x163a07ec6710f62 0x19c61fb8b310126 0x19c2389c8070f39 0xfdc26680cd092e) (w 0x216c6f284590706 0xaac4b3883f0d6a 0x145c234846b088e 0x1ec407e88870962)) (q (w 0xe5c042895081fb 0x367418b83b10ec2 0x216c22c8487090a 0x259c41f86b50c32) (w 0x15bc2238469820e 0x27da338c3d1110e 0x1162392c97b019a 0x367435a84091482))) (q (q (w 0xc3c4b38e131276 0xf443dd88ed020e 0xaac28b856f088e 0x5aa338c671110e) (w 0x1d410a875585a6 0x31c065800900a6 0x1ad422c838307f2 0x16840a0830312ce)) (q (w 0x221c6d8802b0072 0x31c07447bf96aa 0x33402a40e9813e 0x16242d680e91662) (w 0x259c35a84590706 0x23b401587bf092e 0xaac28b84471b62 0x16845aa8141110e)))))))) (q (q (q (q (q (q (q (w 0x1563d880fd0ce2 0x3f6297853f1449 0x12541b08a2b08dd 0xbbc55b4671949a) (w 0x111c1e884688f7f 0x21419a47c38ade 0x26e46ce803f001a 0x1adc083896f08b2)) (q (w 0x111c44384f7107e 0x1c3202ac7b100aa 0x1523e2c83f0d6e 0x180c3d340558962) (w 0x208c02a47c78bfe 0x185c5b940558a2e 0x15bc23446179076 0x36f404047cb8f62))) (q (q (w 0x162c16782550fbb 0x279424b8589074e 0x1f9628b80550556 0xfdc2c680c704a9) (w 0x2ad401480f08fe3 0x1fc41d383bf0152 0x1f2c0a08dbf1bb6 0x204155844707a2)) (q (w 0x1543f282cf1136 0x16fc2c447cb8a2e 0x2f6c2f78497170e 0x1f9625d87b08b7f) (w 0xbbc2c484cd092d 0x36f43f244cd85e2 0x23b42668383088e 0x133648887cb0a2e)))) (q (q (q (w 0x262c1c1889b0f89 0x13344ca87bf0ce2 0x145c02a82d10a2e 0x24c22a83f8899b) (w 0x24ac091826504aa 0x17b410d859b08de 0x1f166ed846888ab 0x115401c8dbd0f62)) (q (w 0xaac2b7844707a2 0x2cc42de858e88ab 0x1efc1558455092e 0xe46de881e88ab) (w 0x166c112821b1b7e 0x111c22a83bf08de 0x133428b85ed00aa 0xb3c2de825488ab))) (q (q (w 0x16d423783bf0246 0x15415584550ce2 0x5aa22ac7bf0a2e 0x27fc6df47cb980a) (w 0x1ec444d87c508d2 0x1f0e6ed87c288d3 0xf44223856f08d1 0xb4402a84550a2e)) (q (w 0x178222ac51700aa 0x11a644d861d0d7a 0x166c2378d431255 0x2322f0c5ed0436) (w 0x17843e2c7731b7a 0x1f9630c8b288bc3 0x16dc3ea85fb0119 0x2ac3b987e50cde))))) (q (q (q (q (w 0x6ac0a08289171a 0x2ad41168b8f10c2 0x11bc5d68123044a 0x19c42da852f138e) (w 0x48e3df85170bc2 0x1f0a112c3410ee5 0x1154091889b0e4a 0xb7411284cd00aa)) (q (w 0x15422a81231136 0x15416887b1099a 0x15628b88230a2e 0xffc091c5a11275) (w 0x8962238055110e 0x11563df86710b69 0x1b5a266c6f90f39 0x11ac1ff8447101e))) (q (q (w 0x89402a8517110e 0x1f8c1028a1a844b 0x16222f0c7a50ed2 0x1ad422c83830bca) (w 0x279424b844712ce 0x345a337cdbd0a2e 0x19bc2f680390436 0xd6c3df8425044a)) (q (w 0x19be02a83c508de 0x1b5e44d8db31275 0x1541ff84470cde 0x896112851705a2) (w 0x111c23784550dad 0x1541e283ff0a2e 0x203c2344455844a 0x89422a846b123a)))) (q (q (q (w 0x89602a8517088e 0xffc22381471275 0x8943b287d50bf6 0x534379445580aa) (w 0x203c3a687d50bf6 0x154223845508d6 0xb52112c2250a2e 0x274c24b888104ca)) (q (w 0xd841ad85170556 0x15411283c508de 0x1b1c30d838488ab 0x16842424385837e) (w 0xe142f044698f8e 0x16dc4f9842c88d7 0x1acc363861b020e 0xe0c38645e18d7a))) (q (q (w 0x1dcc5ed84970b12 0x11a435e86b308d6 0x8942d283ff08aa 0x1156223851700aa) (w 0x178424b89d308d1 0xffc22a83e10b12 0xf14237836106b6 0x145c02a82250b4a)) (q (w 0xe142424455888e 0xe166d787b51bb6 0x2f6c24b8e051869 0x16944a582cf0b7e) (w 0x5ac56f849688d7 0x1dcc23583e10b12 0x11544a582cf070a 0x106c1ff82ab088e)))))) (q (q (q (q (q (w 0x15411285170b4a 0x105c28b88ed0f62 0x16321c2c055044a 0x13a40b582651546) (w 0x1d8222ac5a5109e 0x11a20a1cc910286 0x16941ff84550bc2 0x376c6d7848488ab)) (q (w 0x11544a581430d7a 0x1ec420d85a507fe 0xf14223846f06b6 0xe1402a82250a2e) (w 0x154112841711da 0x93c4c740558a2e 0x25a46fd41438de2 0xe1665f8b68844b))) (q (q (w 0x1e1c22ac0fb1535 0x32a2234c7570ede 0x17cc2ec446b90c6 0x109228bca310f6e) (w 0x10962b383c50e3a 0x1e32266cde30999 0x2d7469945bf80aa 0x178620483968bb3)) (q (w 0x5aa2ecc5d90f39 0x11c42ec82c717ee 0xd6c212466f8b7e 0x130c1e2841b08da) (w 0x54c3c544258cde 0x11b41ad8b248987 0x125c49585430ace 0x50c2ec466f884a)))) (q (q (q (w 0x154337878d092e 0x50e21284971256 0x2c7c2368cdf0b35 0x125c49585430b7e) (w 0xa9a2cdc143084a 0x13e42558d190022 0x2c044c58383127e 0x185436683ff0bbe)) (q (w 0x133c49d88730cea 0x1944b3861d0e36 0x1ed43d9877b191a 0x15bc49187bd0f3a) (w 0x2f2c3a444cf8ee6 0x7e43ce84f98ef6 0x133c2f680390ad2 0xd6c2b38055088e))) (q (q (w 0x125c495846d06c2 0x36c2267c59b084a 0x12c4267459b8072 0x17664f48284899f) (w 0x1764337ca8f02d5 0x2c7c267824f126e 0x109424b81430b7e 0xb0c2df41438f62)) (q (w 0x50e2388143084b 0x2452267c9110de1 0x1b5e541818707de 0x5aa37cc4e502d5) (w 0x28c427e470d933a 0x174238ec7bd0f6a 0x60c3ba47258b02 0x63c26347758a92))))) (q (q (q (q (w 0x275a0c7c549060e 0x1dec3a4815710ba 0xa0a3e1c79d0f6e 0x1f0a3f2c24f030e) (w 0x23ca3f8c3ff0836 0x2a4c0b5446b88d6 0x93c2ec89368fe7 0x188c53a87ac8ffb)) (q (w 0xb0c0a18447044a 0x50e23880550f1a 0x21fa112cce71a01 0x892311c36106aa) (w 0x1eec3ce877b0962 0x2a0c2c6824918aa 0x188c23683bf0792 0x16fc0a181c90a8e))) (q (q (w 0x1ffe14a8912844b 0x201e1df83c51315 0x159c40385b508d9 0x9da40ac143012e) (w 0x1c6c30a88410efa 0x1d0c57d89868efb 0x23aa3a1c3b70efa 0x1d0c3d18779086a)) (q (w 0x8b43a1c71b0c2a 0x11b41df83c90b1a 0x1dcc40a80390b6a 0x2f242b38225088e) (w 0x11c41618143012e 0x142460c477d8b7e 0x205609582bf058e 0x9c5f2812f01d9)))) (q (q (q (w 0x7344be816b1966 0x9244c585870a2a 0x1f6c41e8554825f 0x1dcc13b8b631936) (w 0x18540978b5d07fe 0x1dcc11687430e36 0x1dec2f78815088e 0xd841aa879d1792)) (q (w 0x16fc238880708da 0x1df40a180970ace 0xe4266412f844a 0xb0c1128447025e) (w 0x2a0a097c4710b7e 0xe121dfc3bf0792 0x11c409887730b6a 0x11b41b1835b0ace))) (q (q (w 0xb0c0a18097077e 0x11c42df8225025e 0x32341028b4c825f 0x8960da879d0f6e) (w 0x262c2e885810a2a 0x5dc3c243639246 0x1fc41b143858fb6 0xd8e3b98923088e)) (q (w 0xd8a266c7251315 0xd541b0812f132a 0x201c23685bf0c46 0x10940a18567012e) (w 0xf242e8436388e2 0x188c1e4c46d14e2 0x248c2be87bc8b0f 0x1584113457d888e))))))) (q (q (q (q (q (q (w 0x1fe41f08361154a 0x1e342c3857d14e2 0x1540a1812f06c6 0x144c1128772844f) (w 0xf241b083550c46 0x154491878d044e 0x17b40a18097025e 0x156238842506c6)) (q (w 0x2b1406884b50a29 0x246a112c0e5099a 0x8943fe85090256 0xd842b384710bde) (w 0x1541df846d06aa 0x25e0a1812f012e 0x144c63484510969 0xd5404b85ed025f))) (q (q (w 0x16fc1df846d06c2 0x1d1202ac0550286 0x2d41dd4097829a 0x367418b84090d6a) (w 0x325449d896712ae 0x1ec43dd876101f6 0x111c443856f07a2 0x1520a1c77b0b42)) (q (w 0xb2c2df42258ce2 0x1b820a1c0550286 0x88c5b442279062 0xeee44d881e86c7) (w 0x1542df82c50285 0x2aac31681ee8287 0x2f6c2f78b87056e 0x50c2d285bf1846)))) (q (q (q (w 0x1f1c3e143c980aa 0x5ac2748bba884b 0x11b62728bba88a3 0xb2422886511532) (w 0xf2402a81430b7e 0x162423684968793 0xb240b585d107c2 0x50c2df83c90b4a)) (q (w 0xffc21243c980aa 0x14fc2748562884b 0x5ac2e8841b084a 0x11bc2f382c906b6) (w 0x2f8c3b987bf100e 0x8942d285bf088e 0x89602a81430792 0x17441adc3e110a5))) (q (q (w 0x179c1aa8513056e 0x31c42f685a508de 0x16942df83c9044a 0x16fc16280550286) (w 0x1542df82cb00aa 0x179451f8a628287 0x16fc2f7824f00aa 0x125c26742258286)) (q (w 0x50c2df82250793 0x5ac2f286d6844b 0x15411283c90592 0x1ea112c1430b7e) (w 0x19c437480e501a2 0x16fc1128055132a 0x1542df82cb0286 0xd841aa812e8793))))) (q (q (q (q (w 0x17b40a183bf08de 0x8942df83c90596 0x16fc02a82c500aa 0x2a0c2ec8822825f) (w 0x4bc2df85a5049e 0x1eea02ac0550286 0x7cc3b9412f9736 0x8962d385d08287)) (q (w 0xefe09f88051931 0x13c21e4cbaf1645 0x103c346442597b6 0x220c3b9440b8816) (w 0x11461728ca903f2 0x31e2237cbd90ba1 0xd3c2ad4245848a 0xdac35e86eb090e))) (q (q (w 0x12d622388f2869f 0xc72266c0ad0c21 0x1c06a431d88ee 0x22434144cf8006) (w 0x6740f443b38766 0x144e2a0894e8a13 0x101441f885b0905 0x1fe407845158bf6)) (q (w 0xd745424137826e 0x15862a38ca68ab7 0x242a2b3c1bf1305 0x17b463b457d8bfa) (w 0x16d635583da8b0f 0x2e4a2dfc24d18cd 0x11022ecc117012a 0x42467582db0262)))) (q (q (q (w 0x131a084c24f092e 0x2a7c41145e7831a 0x1abc57146239c0a 0x41c07d88548ce3) (w 0x10c61c684308d57 0x1b5e10b82231635 0x1e72370c2170ee5 0xedc21a46e98c06)) (q (w 0x1c9611c827c886b 0x28422e6cbdd0b99 0xe841e747438a5e 0x1e423bec26b0012) (w 0x187a1dfcb29077e 0xd4c4e547bf9a66 0x2a3c49247c38a1e 0x15ec37b871a8f8f))) (q (q (w 0x157e0a5855e8fe3 0x1fe64d3831b097d 0x1e723fec2f90949 0x12ec3c6480796ba) (w 0x234415a44bb8f62 0x205635783de856b 0x1632421cb4b12cd 0x225a422c26d04ca)) (q (w 0x2c840b548538bda 0x1134242485599be 0x13842a0856a90bb 0x21a601c842290c7) (w 0x21be28d85f312d5 0x21f6129889319a1 0x121a12bc09b04ad 0xcdc43f488586e6)))))) (q (q (q (q (q (w 0x9c426d487f8a66 0xa6614c85c6910f 0x370244bcbeb1645 0x2dfa44ec249173e) (w 0xfc34148bb8a86 0x2bcc4dc80850762 0x20fc00686b71b3a 0x24ec18b80f912ae)) (q (w 0x6ec45948d1903a 0x255c159803d001a 0x1a32473c9670cda 0x2b82346c4010806) (w 0x21c6203848910e2 0x65a475c5f519f1 0x164c4ba419791b6 0xdb41b8887691db))) (q (q (w 0x5160a282e291eb 0x1e5a47ec6e912cd 0x260a481c7d1020e 0x8140f449078472) (w 0x244648e87c683d3 0xe62489cd5b1905 0xe661ee83df0762 0x1c442ed83b90b3d)) (q (w 0x1e21efc61d0e1e 0xb617a802d0646 0x32da191c13d0561 0xc8c4ab884119b6) (w 0x1ba42f5861b121a 0x1c845c9432385ba 0x25ba2cfc007022e 0x6bc42747218162)))) (q (q (q (w 0x57c03f484f9a5a 0x17419b8a84922b 0xc9c1ea4923988a 0x93c57784f105e2) (w 0x12343f843d58486 0x21a61f488688fe3 0x2dda091c6e90245 0x24962f682a5056e)) (q (w 0x1de03b82cb00b9 0x87c03b82cb02c5 0xc9417781b31636 0xc9c577816b064e) (w 0x249400b827f049e 0x1de12182a50192 0x90c03b84330ba5 0x17b445187c280ef))) (q (q (w 0x1ecc10787ae864b 0x83e3d887b90f6a 0x303c6d88c6505d1 0xbe41d944338282) (w 0xd14032857f07ba 0x255c36e86f50d5a 0x1ba447e871b1276 0x1ef45eb848d058a)) (q (w 0x36ec3dc87b30f6a 0x2c055822d084e 0xa9406880c90866 0xa940688479049e) (w 0xa9406884789147 0x1ab46b88ae4927f 0x2f5c4b8871b00ca 0x109c6dd8d7312ae))))) (q (q (q (q (w 0xaac45185d5127e 0x324219800b0156 0xf6a451c2a501a2 0x255c3568065149e) (w 0x24fe2fa89710e36 0x6bc031892316a5 0x16bc2e782b70596 0x1d0c0b582f506f6)) (q (w 0x2f5c49f87bd0d36 0xaac2138dbb0f72 0x5c00580ab0486 0x32421980770bda) (w 0xa9412780d10932 0xa9406884791146 0x1f04214874e802f 0x5c3b940778f9a))) (q (q (w 0x35dc6bf4017924a 0x5c37c8b968853 0x7c13f8243049e 0xef42e84017854a) (w 0x255a1d6cc4f075a 0x3cc21980ab1b92 0x93412183ad087e 0x3240688429049e)) (q (w 0x255a3a1c017054a 0x3cc3a183c90dd2 0x93c21483ad087e 0x3440558243049a) (w 0x5c15280c90866 0x238428185e8875b 0x35fa214c43f0882 0x10a615c84290bca)))) (q (q (q (w 0xeb421482b914bd 0x324126824f0bde 0xeb6152801701a2 0x1ab449d8c1b07b5) (w 0x21c43cf44298e36 0x8143d487a10e8e 0x2fc405784c90aba 0x83a057c6e90912)) (q (w 0x1ba4107c71b0dee 0x1941b58c3c8a07 0x1edc5eb87b10f5e 0x216c2818995015e) (w 0x1c6c41f88a10d5a 0x1de3748077071e 0x1dc5cb84e51899 0xeb406484330016))) (q (q (w 0xa94068801f002e 0x8b412780ab04fe 0x17bc2a4820e803f 0x1ba400f87731066) (w 0xa94068827f045a 0x5e12783ad002e 0x23200fc6651a6d 0x2be16280779b92)) (q (w 0x1dcc107cdaf0119 0x7c12783c9054b 0x5e121827f002e 0x2bba1d6c3530ab5) (w 0x1fc439a450399ca 0x88c03187370e76 0x15b22adc94b0dd2 0x2404018853506ee))))))))) (q (q (q (q (q (q (q (q (w 0xc60d9832901c6 0xc410b855b0ee5 0x13a454785cf0b22 0x90c127822d02d6) (w 0xc600b800304fe 0xc4194c54116b1 0xc613f824f0936 0x126419d891d1b29)) (q (w 0x734465852f150a 0xc600b824f0062 0xdde538841d01a9 0x93c12180310a05) (w 0x1f4c5b087ce8063 0x1db45b087688a07 0x1f32281c50301f6 0x1bd4281876701f6))) (q (q (w 0x140e37488fd12ae 0x156e37487150f39 0x7bc0fc8243003e 0x1cee13f8017038e) (w 0x9fc121801f0ee5 0x7bc0d783d4803f 0x90c1278aef1116 0x5c0e3803104fe)) (q (w 0xb2c2d0873a83df 0x7e00f877303de 0x131a0f7c3e51385 0x17b45c0827f87e6) (w 0x11c40f7825087ab 0x152c27286511ad6 0xd844348a850bde 0xddc1e2832706aa)))) (q (q (q (w 0xc54685d10b9e 0xe423b80d483df 0x17443288c4e81ab 0x10fc2a58377133a) (w 0x3542f78339148a 0x2bc16d40d58006 0x90c018801f015f 0xbd419d8a8484a3)) (q (w 0x178c4ce84ed0a96 0x17bc12886510b5e 0x77c0188017049e 0x174c2e882b7003e) (w 0x1264288850286c3 0xb1432885e3133a 0xe421980af0b22 0x3542e883610bda))) (q (q (w 0x93412181df03de 0x5c00f82b70572 0xc4116824f0156 0x1d841a887b0815f) (w 0xffc12882c50dd2 0x7bc06a80ab015e 0x7c0ef82b9056e 0x93412180170062)) (q (w 0x1fac3db40af849e 0x152c1d6837a81ab 0xe402985ef00fe 0x3540a0843316aa) (w 0x13b427281b1035e 0xb0c1658c6315de 0xadc15c8243015e 0x5c018801f03be))))) (q (q (q (q (w 0x7345ba4017849e 0x31ec69e401f8bda 0x14e37483408063 0x5ac60480310511) (w 0xc600b8243049e 0x1fe3b98bc90119 0x17b40b5821313c1 0x2f2415b8da10486)) (q (w 0x2be1628031058a 0xb20e6c2c11849 0x133c0b082ef00ba 0xfa42d382c30846) (w 0x69c57785d30b9e 0x26cc59181690356 0xa0c0e68039050a 0x1fa016c2c5015e))) (q (q (w 0xa0c01681cd058a 0x28dc02a402d815e 0x214c0b5407f8bda 0x36fa0b0c2cf015f) (w 0x50417481ef8432 0x9365e88a390487 0xd463b982518282 0x311a1b0c8d10ec5)) (q (w 0x1b143b643c584ca 0xa12219c22d048e 0x20c430d8433199e 0x121443386c7071a) (w 0xd860838361080a 0xd82219c2470509 0x1eec5e482cd078a 0x2f2440f436182c2)))) (q (q (q (w 0x2bc1b08161078b 0x5846f9877306a2 0x586016878d0ee6 0x1edc2658a770ab9) (w 0x226c3d9838f1142 0x86410d81f90f76 0x1af45b8876086c3 0x11c62028e170c62)) (q (w 0x1ef2267c63912ad 0x2f240a084cf08e2 0xb3c166802d0f76 0x492238cdf50156) (w 0x133c49a87bd1aea 0x11c42e880e11ae6 0x5046fa80ab005a 0x38613682cd059e))) (q (q (w 0x1f5c3e98ded10ad 0x17443dd81611792 0xfa40668cd9108a 0x3841e8847707de) (w 0x77c16782cd04da 0xd82070c1411bea 0xf2c13688891362 0x77c0708da505d2)) (q (w 0x2ab403b40af815e 0x2bc0b587730bda 0x1dc4a5820e80ef 0xa1203bc0af0ee6) (w 0x1f12070c0ab1ac6 0x23203bc077015e 0xb3c05787731ae6 0x252c6b9407780ee)))))) (q (q (q (q (q (w 0x113404e40af9b7a 0xf1c44f8422824b 0x5862a08c3b1b2a 0x83e18883150aad) (w 0x1c9a1b0c2c51365 0xa241428c3502fe 0x35a429d43c78102 0x1092211c08102fe)) (q (w 0x11bc13485cf064e 0x20414182130cca 0x1ebc5eb842884d3 0xd343d8843f0746) (w 0x56c093813114ee 0x1e343de82d902ba 0xe0c38f41278282 0x16943d783ff0b12))) (q (q (w 0x125c09386231046 0x220c1e58df717c6 0x204211826905d2 0x36bc6d083c70156) (w 0x2065e48080824f 0x49c3b980af0119 0x9a62ba89de811b 0x232070c0e112ad)) (q (w 0x23603b81271846 0x7341414127858a 0x49c04082a50062 0xa22040c08d005a) (w 0x10a2093c283002e 0xf9457687af015e 0x17b45cf893713d2 0x2ac63683610282)))) (q (q (q (w 0xffc4a58031050a 0x234040812710f2 0xc401685ee8063 0x20404683c9011a) (w 0xb6046802d0fba 0x2fc457684290f5d 0x2a3c05589e907ca 0x1eec634828509d2)) (q (w 0x1ba430e8675181a 0x2e7c49b889d02d6 0x1e740ab80d9049e 0x1d2018c5ef005a) (w 0x11c027872f0212 0x6a408c891b00c6 0x298c333800919d6 0xc43a48979188e))) (q (q (w 0x1dcc44e899102d6 0x265461189e5173e 0xc6127802d0bde 0x16fc04a81d1126d) (w 0x652023c0e5000e 0x9b41e58b87147e 0x11c004408182d2 0x298c316807a811b)) (q (w 0x1ba4046811105b6 0x17bc0408031005a 0x71c2a5408d849e 0x23448d800912ba) (w 0xc62f78031008e 0x20401887e502d5 0xc663485ef049e 0x1e943d187f10f51))))) (q (q (q (q (w 0x85c0fa40818dd2 0x4264f88b68811b 0x12120abcbeb0ba5 0x6141404195880a) (w 0x61409341cd8192 0x16ac1cf858c830b 0x1de03b86e883a3 0x162212cc47704b1)) (q (w 0x2bc37442a58b4a 0xb6e2fa8b70815f 0x2b72193c54107d5 0x1418e434d88c6) (w 0xd863008ca8863b 0x22121e3c549174d 0x17d442e43c98bfe 0xfae29f8ce88797))) (q (q (w 0xc12017c5fb005d 0x17fc1a7430585de 0x108e00385d8869f 0x29ca106c5fd0419) (w 0x17cc2354425866e 0x26e04d85bc88d7 0x37ea238c5f71225 0x17cc5ce44cf9b92)) (q (w 0x14ee2fa89708a07 0x185a024c2f10091 0x1804228454b85ba 0x15d6136877c88a3) (w 0x295a2aac6030aa9 0x17f43ff45af8c06 0xb7437482e48b7b 0xbe2dd802e8b7f)))) (q (q (q (w 0xf62239c6e908e5 0x17c447643d98a7e 0x17c62fb87108bb3 0xeba024c3790091) (w 0x106c55343798a82 0x2ed45be8512875f 0x17de27284968be7 0x16d633a83ff0b69)) (q (w 0x8a094c1190251 0x5fc3b94027804e 0x12be2d384ae8bfb 0x33ba2ffcbeb171d) (w 0x2e52300c5ed042e 0x14f44e54603803e 0x15a46d385628a7b 0x1ef22b1c5310f86))) (q (q (w 0x2f2423b87b112ee 0x16242c88a2b1592 0x11dc4e58519073a 0x1dfa30bc5ed05e6) (w 0x1e22311c74d0162 0x18b63fa8759116e 0x1d343ea88b70efd 0x6c0764639889a)) (q (w 0x2232333c0cb07f2 0x65e0e385ed032e 0x26c01c86670012 0x2f2431c85dc8d8b) (w 0x18e431647118c5a 0x18b65e4861d0e0a 0x1c1438786c50e21 0x2b245e48b310c3a))))))) (q (q (q (q (q (q (w 0xe742c483cd0b22 0x278c04d8a2b08ee 0x171a31ccb0d05e2 0x37b43d085c78546) (w 0x171c3d646c58e9a 0x1b1422687591bce 0x187435e8de51ab2 0x2c522e3cbc91b62)) (q (w 0xfe418580210006 0x93c2e38039019a 0xbc42f68639005a 0x16444f18ac9161a) (w 0x11dc30b839d0b12 0x33453d45c79456 0x23443b846398b8e 0x16bc362c7d70f36))) (q (q (w 0x2e64388cdeb0f3a 0x3ac019814102b2 0x24c58a818301da 0x63c31c8b31000e) (w 0x2c3417885ed0072 0x2b245e489e3045a 0x185c1ce8589079a 0xce2e38a2b08ee)) (q (w 0x2b245e4862d103d 0x11dc1ce85890b22 0xf360198db11456 0x18e63a282a30f31) (w 0x36c45158ac90789 0x6fc42643c58066 0x11343a687910546 0x1c7e65580530f7a)))) (q (q (q (w 0x63c0c683d51685 0x356438f877307ab 0x11dc01983cd078a 0x278c1168ac91456) (w 0x207a019c5c70c2e 0x18b40b58bc91be2 0x11dc2c485911592 0xe74019802d1456)) (q (w 0x5ac0e98b20878b 0x1c1e280390cca 0xe74019802d1662 0x2232019c5c70c2e) (w 0x171c0c7884717e6 0x36c20c7c9e30066 0x18b440f81d39032 0xcc127818f0072))) (q (q (w 0x2b242c48bc90b22 0x11dc1ce8a2b13c6 0x131c5f981928067 0xcc2f689bf07da) (w 0x2f140b5418f849e 0xf362f68d96878b 0x5ac27085650981 0x2d122e3c5ed0a6a)) (q (w 0xf340b582f50ac2 0xf3612780330bda 0x16141818adb07f1 0x1fc2f68a0d05ea) (w 0x104414c877a8c2f 0x164414cc7490f76 0xbbc41683ed0b12 0x34c2f6889b0c2e))))) (q (q (q (q (w 0xbd230bc253049e 0xf3430b8a210b8e 0x63e3f9818f0066 0x17b40c783c50071) (w 0x131c0c4816a831f 0x6262f6818f060e 0xfb425f8875098d 0x17b40c4818f8b1e)) (q (w 0x63e2f6818e8313 0xfb412a891f098d 0x63c0c485ed074e 0x61c13f828884ab) (w 0xa6213fc5ed02d6 0x6c407682999136 0x16942c8816b09c2 0x17b426383e70982))) (q (q (w 0x9fc5988093011e 0x9542c4818f0312 0x5ac27085648313 0x63e51082f50a6a) (w 0x5ac0c180390531 0x17b42d28189031e 0x9fc2c485910066 0x1fcc4df418984aa)) (q (w 0x62601982550312 0xfbc1d383ed16d9 0xb6400f82b70b1e 0x17b45ba85cb10f2) (w 0x29e053816b0362 0x63e0a082e91b61 0x1e402c8caf1395 0x6c40d780a716d2)))) (q (q (q (w 0x17b43b9832502d6 0x55405440a788ee 0x3074053415598fa 0xd6428740a78bda) (w 0x66212ac5ed06ca 0x6620c7c18f00f2 0x9540c78215181e 0xffc538816b064a)) (q (w 0x11dc6e485d310a2 0x7d40d6816a831f 0x21440c784170032 0x25fa00cc5ed0ba6) (w 0x174c1f0858f056e 0x29c00c85ed16ea 0x180c4e8833e8033 0x30642dc8b4f003e))) (q (q (w 0x6601984770032 0x244c7818502d5 0x7e00f824f0de2 0x7c053c02d05ad) (w 0xcc0c4801903ee 0x61605589f6803f 0x7c23b860305ad 0x2da200cc019005a)) (q (w 0x94c2c7401f8092 0xfb400f4049874e 0x29c42e9401f87c2 0x63c00f89be831f) (w 0xcc17a84eb0ee6 0x6423b856302d6 0x227c2e9418f8bda 0x2d3c17a85b909d6)))))) (q (q (q (q (q (w 0x63c2b082170066 0x11dc00c856302d6 0x63c10b8c770bda 0x662f6801902d6) (w 0x1ef20c7c1a70511 0x5d63c687b102ea 0x29c49b83ef01c9 0x3965cc881c814f)) (q (w 0x223a0ccc7210e91 0x6b407680ef025a 0x26fc1f083ef02d6 0x2142129c0331832) (w 0x1aea129c2531b4e 0x9563d8872f02a2 0xe42f6825303e9 0x17b4046816a84a7))) (q (q (w 0x9fe2f688e4811b 0x9ec14cc25d054d 0x2c44ab82a784fa 0x1940338749029a) (w 0x15bc2fa85eb0cc2 0x2ab45e442d782ee 0x1eca183c6e91b92 0x1dec16bc7bd05ae)) (q (w 0x5ac15588e50ee6 0x17b40c480a704a6 0x29dc12a87bc864b 0x1dec16b8773011a) (w 0x29c23b8189064a 0xc1a046c2530556 0x35ec3de42538bda 0x259c43984cf04ab)))) (q (q (q (w 0x69c5bf82d79b92 0x2340b585ed0356 0x32aa046c01908ee 0x259c439851710de) (w 0x372423b87b70f7a 0x17b436b8bec860f 0x16442dc830702d6 0x64053808d169e)) (q (w 0x12c447340198066 0xe0c682876105a2 0x8b411782370b1e 0x1e344b386b5139a) (w 0x66c3bd8de11b7a 0x5ac23b87b10f6a 0x23600c8b4f0b4a 0x17b42b481090ee5))) (q (q (w 0xbd400f816a814f 0x14d43b985e30b12 0xcc2f68c27014e 0x27c46ae401f8032) (w 0x232053c5ed05ea 0x1b5c0b5401f803e 0x36c46a4401f803e 0x1fb46068752811b)) (q (w 0x14c2f5867f011a 0x1e82046c02d00ee 0x1c5430c878b100a 0x63c60780ab107e) (w 0x1dcc613821503f2 0xb403b85ed011a 0xe40668c8880ef 0x7c23b8076811b))))) (q (q (q (q (w 0xf8432e4077811a 0x6403b82a5031f 0x54c3d5407782d6 0x1e9c14a87ec860f) (w 0x314c3dd43258f0a 0x201c3db833f8f66 0x62438d88090b22 0x1dc5a785a51136)) (q (w 0x23421acc01f0032 0xb443b0844f028e 0x226c1ac87b10f1a 0x7c03b8b4f0b4a) (w 0x234200fc01908ee 0x1d840a08077889e 0x201c0b582d117a2 0x378c4048039067e))) (q (q (w 0x1edc3dd882b0e36 0x226c3d887b30f1a 0x62400c8b4f0b22 0x158c1ec435988ee) (w 0x14c5d887b686cb 0x2ac3758c890ee6 0xf16016896f0c3a 0x1e2c31c8ddf0dfd)) (q (w 0x226c3d883c50f2e 0xa8c40843c5805a 0x36c41e287b2879b 0x5ac04687bb005a) (w 0x11dc1b289cb0a32 0x34464443c58bda 0x330419d816b0012 0x7dc1e285330a1e)))) (q (q (q (w 0x7c1b2818906b2 0x7de2f684770032 0xa945b2818f02d5 0x7e00c801f03ee) (w 0x169415283e10ba1 0x34cc3ce418f8032 0xa40b241f7886a 0x2a40fb80ed01d6)) (q (w 0xcc37882c50596 0x63c00f80490032 0x60401340a987de 0x17b446d81c70012) (w 0xfb41f7801f0092 0xb140fb40278072 0x63c00f833b8032 0x2a42c28285004e))) (q (q (w 0x4242b5402787de 0x163c423801e8153 0x62401c80cb032e 0x42600f8027126e) (w 0x24dc084818f0675 0xcea084c01f004e 0x63c00f8027126e 0x5e4333830a832f)) (q (w 0xfe40cb82cb02aa 0xcc01385890212 0x9e00f80190312 0x7cc0d682151621) (w 0xb2c0aa82c507d2 0x16242f682b70066 0x7c01383e10b1e 0xb140fb80390032)))))))) (q (q (q (q (q (q (w 0x7c49b818f0032 0x660b5802707c2 0x7e41086bb1bd9 0x1f52013c1990f19) (w 0x4343c640338a72 0x5561468ab88213 0x250a084c10911f9 0x157c3a44179852a)) (q (w 0x6263bd8de10f3a 0x9c3bd418f8dd2 0x17b447b40278f62 0x17b45d1419782d6) (w 0x9fc0b54199842a 0xd6606385248677 0x66400481f705aa 0xcec0d58bbb0352))) (q (q (w 0x5ac10a8c0b032e 0x7de0b5821516f6 0x6a423b8359031d 0xffc091418f82d6) (w 0x2e64177830b07f2 0xc6c1bd412388ee 0x174407807907f2 0xd7c0b180c70246)) (q (w 0x2dec0fa81a9031e 0xe9c0cb84950bda 0x302c00c81990012 0x1760fb816b042a) (w 0x48e69585071681 0xffc25c8a0507f1 0x3a20b1c8210d76 0x5046d88029101e)))) (q (q (q (w 0x31c2d3843481d3 0x1e841fc83cf1286 0x20840b183ff0fae 0xe9c0b5807f01d2) (w 0x11dc30e86750142 0x29c178830b0dd2 0x2860b58199042a 0x392074c4130449)) (q (w 0x2446d889850142 0x11dc04d83f9018e 0x7dc00483a70dd2 0xda40cc82f10616) (w 0x1744e080a70246 0x302c0cb8019092a 0x2082048c16b042a 0x2441ff84151b62))) (q (q (w 0x2704053812306d2 0x85400c86e900ba 0x24bc53e405d82d6 0x1fc2d289ab01d2) (w 0x16f433c409182d6 0x342c0b684cb05c6 0x7c4394873d0e6a 0x1edc4ee81f90422)) (q (w 0x1464283879d0dd2 0x314a04dc4950bd2 0x1ce468582e31016 0xcfa050c73d0e6a) (w 0xb9433c8809100e 0x2843db86e90422 0x26c2c8879d0dd2 0x125403f85ed0122))))) (q (q (q (q (w 0x26e02e8b550032 0x1745aa86bb0f79 0x26e23b809b0f62 0x217c3de8091047d) (w 0x368a050c2110dd2 0x5fc2c38283035e 0x1d341e687d4814f 0xf3439140e58f9a)) (q (w 0x394050873d0e6a 0x2d5400c849508ee 0x1fb44018c968143 0x1e7453b8b550142) (w 0x29dc04d808d014e 0x17602e801902d6 0x2c2a04dc2170b0d 0x85c2f68b8d0356))) (q (q (w 0x17600c816b00ba 0x1ba4410801f1bcd 0x28601c8db1003f 0x16ac5b489f1109d) (w 0x5ac03f80a111aa 0x2a2050c05d0ee6 0x1743b985ed0e82 0x2840b580e909d2)) (q (w 0x1ef46f186a68143 0x11dc6d880a78f62 0x213c02e803909d2 0x2a60b580a106d2) (w 0xda405483630ad5 0x1dcc0b585ed0142 0xa4c48540a180ba 0x36c4374877b0e92)))) (q (q (q (w 0x378c39840a98f3a 0x1ecc3db87490f76 0x17401c80a881cb 0x14c6d880e48247) (w 0x17444d88bb881cb 0xa144d7828282c7 0x58e00c81630b06 0x1743b9803901c9)) (q (w 0x1254050812302c6 0x287424b405d8032 0x2860b5801900ba 0x152c3a482a30f75) (w 0x5d42f485190f6e 0x298c3b9858300a6 0x13840d781f50506 0xfcc4ce84c50992))) (q (q (w 0x61c6d880a107d2 0x1fc23b85ed011a 0x6402e849702d6 0x1dd41f385d280a7) (w 0x11dc0c4408d89ca 0x27b2050c0530dd2 0x1ba43ce8807114e 0x48e4728b5481cb)) (q (w 0xe40c1808d01ca 0x125c0b585ed0142 0x286029801900ba 0x3960c185ed0245) (w 0x17424b81831719 0x592091c01902d6 0xf9c07780ed025a 0x6b410a84c507e6)))))) (q (q (q (q (w 0x60c2f68123035e 0x6402e849702d6 0xeec4f6861e8247 0x7c16584350dd2) (w 0x284029847703f2 0x5ac02e849701ca 0x7d453b81230032 0x17424b81830bda)) (q (w 0x9fa00fc01902d6 0x17424b80a18306 0x23400f801902d6 0x6402e849702d6) (w 0x1e7410284f8803f 0x7c01c87730f6e 0x3a411f401f80a6 0x88c2b5836913e2))) (q (q (w 0x1dcc6d880630e5e 0x7c27086010072 0x17b4374805d092e 0x208200fc16b0032) (w 0x36f43a48de3029a 0x1804431803906d2 0x5ac5568221092e 0x14e00f85ed0032)) (q (w 0x17630e86bd0959 0x11dc02e814105d1 0x7c2f68aad0442 0xc0202ec16b04a6) (w 0x235416885ab13e2 0x88403f805d109e 0x176029801f02d6 0x14c01c85ed0bfd)))) (q (q (q (w 0x7c0b5822100ba 0x2342b088be811b 0x14c02e803919ea 0xb62029c01f02d6) (w 0x5ac00f8cf50ac2 0x642f68bf50072 0x5ac00f80390426 0x12ac68f82b280bb)) (q (w 0x2074366861b0966 0x23c40b6871b0bd6 0x203c1fc82f505ee 0x17a41b385810b56) (w 0x141c2868cb300b6 0x1fc23b81b50396 0xdfc67a8dbf0916 0x14c44d8c0514ee))) (q (w 0xb1468684950122 0x5ac01c821300ba 0x84c0f9801f0032 0x7c0b585ed0072) (w 0x11dc6ed802680b7 0xb4029889b00b6 0x7c04882d1003e 0x2ec01f058a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,103375185313602399407587400),(10,7261360160768925175141195842125895),(11,1121499123834839191),(12,1094498969232007348),(14,7969745628951496163463),(15,1094497319427506356),(19,8043618185733815140384),(22,1581239),(23,1035949972367917177),(24,133605562474679),(25,1117012560395640887),(26,128103306305670),(28,14966702233),(34,67103463585864089290883211),(35,1094506113641406611),(36,1094498968694907027),(41,1094507215569215668),(42,133605495619799),(45,1094497319427408025),(46,9335147005214067450036),(54,133605830647955),(59,576510784042172445),(61,74962256289212361784475776),(64,73148646198845036336513074),(75,102264782405665),(76,34759827421229969580310534),(77,1085490118025142441),(78,4722780864068981317664),(80,1040454121214517393),(82,9335146994218279608473),(83,1135043460170186784),(84,12886392984),(87,1974401),(97,9150621010532305518720),(106,131954280620064),(111,837755301188075542),(112,824229104512663578),(122,837769592356388891),(123,224852074258438),(126,1139543212648112304),(132,1094480275050569819),(134,1878134643665625147),(141,102265051635847),(142,8966104026351018393747),(143,3383607),(146,4722929482856684544032),(147,136901748514982),(148,986391134678147211),(151,138555110080629),(154,14832279698),(155,517507299247044817684809220232),(161,130853696258094),(162,1441222253865271325),(164,1089973376687399081),(170,15089945594790259646513),(171,1121527163595907241),(176,9187564043225508741272),(179,222104838832168),(183,11437526291494759424041),(184,1139544308938367151),(185,13208413748962376736809),(188,11806479223652350353440),(194,100617394970647),(201,71939609680754869359984774),(202,12987084355170455969824),(203,1004403334298591377),(204,1004398935513636999),(207,891425031574052344718489616454),(226,67963150245879735727764341935806201900),(230,824256599686324359),(231,71939794188730202393526410),(232,1139544311086096562),(233,12550602785),(236,47189460052425859838996917693020610586),(238,9335137999663945965744),(240,777520040665255826518918438959),(244,11142342363015744405542),(246,940872213068905544127873450024),(247,869292046606893089),(257,282266651374322594358569009170),(262,11806461178465904492561),(263,13577380161132188737607),(274,136905506881749),(275,2973983),(288,130853696225326),(289,106114617409569),(290,118209782390931),(293,1099011913835520147),(294,106114617442337),(296,12953444385),(297,138553431761025),(298,16913219677),(299,1089987120515678387),(300,1094495670428688586),(303,921139219441970303187357958226),(304,15972311079),(307,172627285393437),(308,14020088509200706723891),(316,19646963250823611354791942),(325,968374537145409671),(332,34456525938062699905761286),(338,1139547611231699154),(339,6287829244992428595538186706436102),(346,94909458278089849699622938),(363,138554573144282),(365,1585335794216992797),(374,7505115550093248009750285254524978),(386,999917328266371207),(387,136352327729185),(398,1035948325248360595),(399,8634076146574324023435),(401,160950038792278780001248165894),(402,9150666030035837517881),(403,9298244509318174482601),(404,1121528813870399654),(410,3911052058430999183366),(412,8191345281055344517259),(416,1004403330808021039),(418,1630361895557636173),(422,9335169527061702992077),(423,1855545174051389472),(424,12952387617),(428,7932807100959110078600),(429,76473745663671322218782898),(432,1441214007527989280),(433,132503030800431),(434,76473450493254742402875572),(443,9187455941986816770182),(444,623997044324487282064853745838),(447,16107839632),(448,35737886392352),(450,8855473083357954695207),(455,3473536),(459,34457559077345613054541842),(460,846853145309220564801958363154),(469,73450766923757856256327884),(470,1090000316467355818),(471,9187573043827760636039),(473,28110587807869520008265734),(475,1116992773347090489),(477,1117024659184517152),(479,10552519497145680920598),(483,127005405601927),(484,1585329197415661585),(485,1585335794418778144),(490,8523413698179574980783),(492,9335137998015014060236),(495,112434824153659314663161908),(497,1540279456911474743),(501,1085496717511073962),(517,224306345377817),(526,136903761952921),(528,136354006221005),(529,8634076146022420242579),(530,9335110971468977643675),(532,549711571813506426841721995286),(536,12765664862997775466522),(537,133602945179798),(538,1116998272919207993),(541,114856808354507320143347802),(552,11806956639300933394464),(554,1288079524898250777),(556,1558296054712647739),(564,86447346507247450219020379),(565,37783101309053562094215200),(566,1139547611231740073),(567,1121515066753458342),(568,309519768837001462063827255318),(569,73148646198845033249505318),(576,1058470171944280203),(584,222109000056931),(599,75264598429080764441837767),(600,1572897),(601,981886983817895994),(602,1711489362825191531),(603,102816619348082),(604,1135026965348057115),(605,981886981938839634),(606,128655746220065),(609,105565598990369),(614,1841985993033465862),(619,37783396483989687744757812),(620,36271648864101102147436584),(621,891425031574052344718489354278),(633,119859653066785),(634,74962256293718160435437736),(641,563013732679901276),(644,11142090152090762821673),(649,1121528813870252208),(650,66526628208720),(658,5792966772361025167496),(661,33853944816841031007174696),(669,68725382578205),(670,76171182144862937690095820),(682,4464621020978478514208),(685,12885295136),(689,72846562340430665400033460),(691,4722848400468722704410),(698,66499000725603519040667782),(700,1441257442263826464),(702,66524816015392),(717,122608432824353),(718,414381199000559658),(719,8634076146022420430995),(720,12886179873),(721,921139219441970303187357696050),(727,563016480049340448),(728,14905478146905801613352),(729,1121531011081502901),(730,1445774783236685846),(731,172629432950834),(735,175926222913568),(736,124523824041323385426673696),(742,75264635318068610969821394),(748,563016481593196636),(752,299615947176828843780154654738),(755,8781690634857772146863),(757,3539072),(760,68726725247041),(761,9298280541963685781680),(763,1121524965713928361),(766,100616656707630),(768,1085494518756008105),(770,213856219643910),(771,13651153631026661179442),(772,216055242899462),(773,218254266155014),(774,213308745809960),(775,222652312666118),(776,224851335921670),(777,224853617901608),(778,3449143),(780,3514655),(781,3547451),(782,3383424),(783,981890282352779328),(785,981884784526180375),(786,9335052420824926757018),(789,999919527894032538),(791,3514653),(792,3383583),(794,136905573982361),(795,2351232),(797,36270136028414079079350296),(798,220455571390504),(799,216059672625224),(800,3187015),(801,1135043456008904736),(804,32038452888361113923944458),(805,3285291),(806,17531121683048928624328710),(807,4612203994514123972650),(808,16980074664),(809,3481903),(810,3547439),(811,11437526296992653131814),(815,4722780858017976107030),(816,3547447),(818,106114953126063),(821,3383611),(822,3416379),(823,136905372663988),(824,15827824379233628250182),(825,129204361674891),(831,3547457),(832,999917878962176135),(833,3099395317538511470598),(834,3219787),(835,218258695880776),(836,3252563),(837,222656742391880),(838,224306345467980),(839,3252585),(842,3285323),(844,3285329),(845,9335124487216131956941),(847,3318099),(848,3187027),(849,1441220604597829680),(851,68725584363552),(853,864759304283488283),(854,3449175),(855,3514711),(856,95665095450656),(857,3383643),(859,3514715),(861,68725584298016),(863,138554573144173),(864,9187397371002539376776),(865,3023201),(866,623987673119892083178069524512),(870,3449191),(871,3481959),(878,3416427),(879,3481963),(880,132503030800430),(883,37480832969660159670714408),(884,1572993),(886,576522881959002160),(887,563012083009781840),(888,1099011914909311159),(889,74961444281140664475533344),(890,3416435),(891,3449203),(892,136904835915956),(897,76473745663672971553325268),(899,4464634540574997348384),(900,999917328870465671),(901,172634801659954),(902,136904701575348),(904,41875712444606448041393790710295445536),(905,86447346669396830295359510),(907,139103053766856),(908,576509136654090295),(909,3440768),(910,13356577748428912345130),(912,4722776342875020197913),(914,11437499272096353927190),(915,16443138216),(933,117659959230487),(938,16979919005),(955,824251650810200202),(967,1117010367815032890),(991,981890282352779320),(995,139104932995288),(996,106114953109664),(997,106114952929425),(1013,105560699953184),(1019,1094495120471548102),(1020,8781695141208057888977),(1021,126453501706287),(1022,13208337187768711700553),(1024,13208413754460270542886),(1026,1288079525166710806),(1027,136352328237113),(1030,1094503917638443206),(1031,119311441690777),(1033,193519952724033),(1034,1932092074401251350),(1035,1035947773545725979),(1036,106115422683169),(1037,563016481593032760),(1038,70374918848544),(1039,1116976279062282272),(1040,70374650413088),(1041,139104933011672),(1042,3099395317540793450536),(1043,4722884455657577693222),(1044,576527279736946744),(1045,544999334170386520),(1047,119311240405195),(1048,3547423),(1050,11142297321521979711530),(1051,100617059221639),(1052,100617059246215),(1053,11806425149669892284448),(1054,126456722931745),(1055,3506304),(1056,576491542320398358),(1057,576524531696025650),(1058,16309174453),(1059,1094477525801844870),(1060,126457864577158),(1061,2629947),(1064,136904768675993),(1066,1085494515870326954),(1068,1121530463808848073),(1069,3514721),(1072,132504104542368),(1073,1085494517749383337),(1074,120407060603014),(1077,707150362641645626),(1078,3210026233591258021926),(1079,68727262290027),(1081,3416445),(1083,213310893555784),(1085,414379548592177184),(1086,73451025034039356531531945),(1087,9335110967619747274927),(1088,1139547611231699122),(1089,127005875372207),(1091,59822521210098784730594229708680224808),(1093,127005875364010),(1094,1004405532986228875),(1096,66196252509633430609363084),(1097,1071959527463968907),(1098,74962293218737005958398120),(1099,1071984817372356783),(1100,1035930179346415643),(1101,16644964481),(1104,3481969),(1106,94909827478753528008081455),(1107,130853629116465),(1108,12550643836),(1109,6287707926264115781526423093952522),(1110,8486484158686758821927),(1111,6235720156976914792593),(1112,16040878255),(1113,1918659564040838266886),(1114,32340684347767820887670790),(1116,9150639008432972570679),(1117,9298244509318241452207),(1118,38688024570136484945068058),(1120,13208332681418425950255),(1121,3121467),(1122,209460924923930),(1123,1071985919098314891),(1124,8892402629995381784720),(1125,1139543212648317098),(1126,111834973357709642949214290),(1127,130853629116459),(1129,1049431081818857606),(1130,1139544862318485724),(1131,9335052420824927125704),(1132,8191345281055680061587),(1134,9335169527061367455956),(1135,1414193508872806426),(1137,7121204408759574691976),(1139,316944990999682051575329800210),(1140,70372704010282),(1141,68724845707293),(1143,138546586230899),(1145,1711436585461702748),(1146,213310893596689),(1147,1071957328373555345),(1148,1094495120404332698),(1149,13577366650333239574576),(1150,3408064),(1151,74962293218737005958660296),(1153,1080983769819512859),(1154,8634112159971199967296),(1155,4722884429266077171738),(1156,136903694131305),(1157,70373106712608),(1158,17833685210871661313736710),(1159,138555110105300),(1160,1139547611097555148),(1162,62871263855890825760309384),(1163,16712106089),(1164,13208990287230585815078),(1166,1139543212648243404),(1168,1121530462131003561),(1171,8966117539351138853014),(1172,9335110969269954388122),(1173,133605831188693),(1174,8966135555399117086874),(1176,999917328870744214),(1177,118209782145162),(1180,100617461899411),(1181,70374918914080),(1182,576511335945879578),(1184,8634076146574324023500),(1185,1441220604597829664),(1186,4722762843619466625046),(1187,7505387856700126030729720984199195),(1188,132503433502889),(1190,13356005721448725102666),(1192,1288061931168702486),(1193,1558314196654440474),(1194,1657386792527913033),(1195,70370891874326),(1196,86446239720610822038487062),(1197,7453250304037310570635),(1199,1085494518957400233),(1200,106114214789265),(1202,1540348726211133462),(1203,3408000),(1206,576509136654090262),(1207,576510784042172438),(1210,576529479565672540),(1212,100616656593031),(1216,70372703944730),(1218,1058448728716075162),(1220,576490992228941846),(1221,8486502191785355919560),(1222,13356163207),(1226,16175161566),(1227,1288077325875019802),(1228,13208413754460270772294),(1229,15772475614),(1230,136904701575337),(1231,136905641320616),(1232,71939757254709658328088714),(1233,1121529913046130869),(1234,8966176093294126874824),(1237,1139547611231781084),(1240,1121530463741853863),(1243,1121529911972389045),(1245,614085362801592058547415859383),(1246,8670969634721743126733),(1247,9298276039463033012434),(1249,8191340772507713495179),(1250,1396163716999209010),(1252,1139544312226996437),(1254,70372704010266),(1255,563012083009585200),(1257,1121528814205984976),(1260,106114214764689),(1261,68723839205408),(1265,133605831123122),(1266,16175128798),(1267,9298244509318174605513),(1269,127005875183751),(1272,132505379938449),(1274,963856092365529116),(1275,100617394970774),(1277,999920078252826651),(1279,139101174177937),(1280,8523395679382683443335),(1281,8389558363),(1283,1666466560019808338),(1284,37783101318056363772248104),(1285,702645113344196696),(1286,9335151511563212128460),(1287,76473745650166570851860680),(1290,14020647011082321240156),(1292,8781713157805590683853),(1293,409875948964806685),(1295,1441222253865263129),(1296,1085494518957662409),(1297,76473450479736795956920521),(1299,76171292834334579537576138),(1302,8191327264457341984921),(1304,131957099831405),(1305,916177787583101432530488442964),(1306,1085496717980950733),(1308,12953387165),(1309,132504104468625),(1310,1288149352677900310),(1312,34457559077345613054541847),(1313,8966104026352293486731),(1317,1071983720075436198),(1320,8929066404872709161106),(1321,1139543212648243401),(1322,73148203431966121018425546),(1324,999917878961135639),(1325,1666466566462398514),(1326,16175054894),(1327,599233709365912283561411625098),(1328,599233709365916789913845137612),(1330,121510733349021),(1331,138554573168861),(1332,589329584920792334981152489639),(1333,1139544862318362829),(1334,16712106073),(1335,1121530456224530464),(1336,136903762043084),(1339,16107307089),(1340,136905372664009),(1344,9335174029561080225960),(1347,576524531696156754),(1349,12550733852),(1350,16443654365),(1351,136905372663977),(1354,136905506881717),(1355,9335174031210750632136),(1357,1288059731944095769),(1358,1067475172176052429),(1359,9335174031209609765079),(1360,76473745663681217957617864),(1363,1094495120471548039),(1364,819738705199775883),(1367,139104932790485),(1368,8191340768109532520602),(1370,16980123816),(1372,1842034374364004401),(1373,777460801234050365134383431720),(1375,36272091640008665385730100),(1376,1094502817254269082),(1377,8966176086144348250251),(1379,1121529913046376658),(1381,8966117539350199099539),(1382,10551947485560669921312),(1383,102266796662930),(1384,133604757094517),(1385,1094477525197996179),(1386,824242854582960266),(1387,316950131222090942203143323680),(1388,1089990971155439762),(1391,136905574113449),(1392,12618090910408166268950),(1393,12618090910408166268998),(1394,27202970889757340920266758),(1396,139104932790453),(1397,1950089428668301334),(1400,37783396502006285545832488),(1402,116009685147786),(1403,842273192118280246),(1404,130853696299051),(1406,224854087524358),(1407,11806479223652350337056),(1409,1747432393037717551),(1410,222657211752454),(1411,1819489987075645487),(1412,102816485294234),(1414,133605831155925),(1415,1094503917571219669),(1417,188572150399041),(1418,8781704123664878059658),(1419,1085498363825406097),(1420,3506241),(1421,1425552),(1422,8966176092743431536844),(1423,1121529913046163637),(1427,9298280541962947076241),(1429,9335052420824927109274),(1430,8191327264457341853834),(1431,98416425255046),(1432,8966135548799832473746),(1433,14020102025498824892461),(1434,8486502191235264069766),(1436,1094498968963571890),(1437,1094498968963571893),(1438,73450582456316567458594962),(1439,8929066404873044705419),(1441,127005875363990),(1446,576487143736950822),(1447,9003105606937009897652),(1450,12886081569),(1453,1414162722278776874),(1454,136351656190009),(1456,13651113095330943262770),(1459,1071985919098724522),(1460,1179695),(1461,12483526683),(1463,1080966175620202523),(1468,824256600088977543),(1472,8781690634858845749382),(1474,138548934844507),(1475,1099011915781652655),(1479,1139543212648366256),(1480,73450730043779953600913542),(1481,8634076146023963771018),(1482,8670987648018593210506),(1483,1089998668676251814),(1484,138553096110173),(1488,8486321992267675230262),(1490,67103352950441142543122578),(1492,788223404620783751),(1497,1139543212648267957),(1498,1121528814205984944),(1501,139104933011688),(1502,1414189110826254383),(1504,13355929156955920621615),(1505,1094503917571219657),(1507,9187577560622870315189),(1509,35737819283481),(1510,136349643120727),(1511,136353804386393),(1512,106114617516192),(1513,106114147549217),(1514,14362026009),(1515,14362542169),(1517,15503966383),(1518,8597218688323234226386),(1520,96768768655403),(1521,15772401839),(1523,1071985915743035531),(1526,76171514199768713148104873),(1527,1121518367436062921),(1533,132504104632497),(1534,1058466322579603590),(1535,111829881506892948957519927),(1537,119311374590104),(1538,106114214731921),(1539,1441220604597764128),(1541,129204428857483),(1543,10201727009),(1545,562985691509047338),(1546,207175479537516550),(1547,138548935098401),(1550,130857521545391),(1551,13208386729564038815782),(1553,16175055023),(1556,842267148361449518),(1557,109412029908191688335450154),(1560,74962293218737002804281519),(1563,9298276032309361516649),(1564,9335137998015013798062),(1567,1121523862846480534),(1574,102816619585704),(1575,1135041812513841332),(1577,113643749955257346237980728),(1579,1099011914909573335),(1581,1841985993033531402),(1582,8191345281055143190685),(1584,8670969634171383144587),(1589,102816619495574),(1590,102816619487367),(1594,1058470170803429546),(1597,127006143864982),(1599,68727597850716),(1601,11437499272096421175318),(1604,100617059377302),(1605,14967038042),(1606,126456051392551),(1607,100617462005907),(1608,119857236893723),(1609,75264524642109965081100456),(1611,66526359715872),(1613,9150620988537844391975),(1615,1094495120403939478),(1618,1396163716999208998),(1622,11437247068317056942099),(1624,1819518574713471015),(1626,16711065689),(1630,109412398870107956040917039),(1634,222659493994568),(1635,297140974715081595626671513649),(1636,98967926202513),(1637,224308761436232),(1638,1842038771873669164),(1641,1914089222441812010),(1642,12987070839973459787793),(1643,37783396483989686670753832),(1645,213858971246598),(1646,563012083009732650),(1648,1121529914053157045),(1649,8892402629995449114800),(1654,106114684526745),(1656,1080995317913796655),(1658,106114617417881),(1659,96768768688167),(1661,1135024762164027481),(1662,213858702778378),(1663,34155253821948813988233265),(1664,544971292731113504),(1667,4362469408),(1668,1121528812057993369),(1669,9150404794861318774800),(1671,576523978181894170),(1672,13872496542763753201720),(1674,563012080190742560),(1676,1396146124410372123),(1677,2176950012070290743302),(1678,576519580135342127),(1680,9335174031210683621558),(1681,8195009592078595304595239553302568),(1682,27179474962),(1683,11142099159290017587238),(1684,950361788171845811),(1685,1085497268340654256),(1686,1139543212648169648),(1687,234213022099636242),(1688,106114751733806),(1689,532536),(1692,132503232192657),(1693,11878801440),(1698,1612380482799722566),(1699,1139547609419579561),(1700,62126769430560),(1701,576519582752784426),(1702,4722884455657577725994),(1703,7261399777570449922909246547361830),(1704,292762566370123794),(1707,986403777450582091),(1711,576522879072731153),(1712,16643727447),(1714,1121515068699803817),(1716,2007208),(1718,16443580583),(1719,106114953125934),(1722,16912711773),(1726,9298240006267967332527),(1727,1121530462466654360),(1728,129359785358014605865254938),(1729,1089998115900416169),(1732,8781713157805120503947),(1733,6937420966373134871370592548429897),(1734,576519580135317530),(1735,136905507012789),(1737,990912328102002771),(1738,136905372786904),(1741,1558304301049856011),(1742,576510785250131994),(1749,102265050841121),(1750,108203104088588605979025455),(1751,1966209),(1752,12886147105),(1754,106114952986769),(1755,106113610784913),(1756,106113409425553),(1757,14966014038),(1759,10470162465),(1761,16309305525),(1762,8228216246803560079508),(1763,102264245534753),(1765,8855491099955487432747),(1766,968389381894357081),(1767,132504104411281),(1773,10470228001),(1774,157234122432534),(1776,14631256091),(1778,12987624804170586619936),(1779,1135043455740772441),(1793,76473745663672971284521112),(1796,9298212957725321977899),(1797,1837530776347484185),(1798,599232500034174211926862971030),(1800,8486502191235264340118),(1801,981886981938348054),(1804,9298276039463033053394),(1806,1134992876594987040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a03fc2c5003d 0xb446ed846d1136 0x11dc02e849700fe 0x7c016816b0032) (w 0x1d2200cc05b00a6 0x4343a2401f829a 0x16c0a681d312ce 0x9e0b5801904a6)) (q (w 0xffc2e885911405 0x1134013881f0d4e 0x5ac00c825300b6 0x6423b87b10f7a) (w 0x9941ad8ae88033 0xf8442240278032 0x16e00c8053952a 0x5a402d8ab50fe9))) (q (q (w 0x16e2fd85f50032 0x1ef202ec21905d1 0x6203fc019059e 0x534053408d84da) (w 0x11dc02985d50e92 0x2902029c07f0032 0x4f46ce842d0762 0x20fc35b8619077e)) (q (w 0x246353881d062e 0x2e642b783d11916 0x6416682c10baa 0x90c03f805b08ee) (w 0x640298039059a 0x16341358dc480a7 0x1fe00c826500b7 0x24636280910f61)))) (q (q (q (w 0xf4403f85ad1732 0x1ba400c84770ade 0x16a053c0530b42 0x640538249011a) (w 0xfbc13580ec80b7 0x211400c408d87c2 0x1cc00c808d014f 0x59403f405b80b6)) (q (w 0x64136805300b6 0x1ec42ce878c80b7 0x12cc648898080e7 0xe0c0f981b500e6) (w 0x17b4132858d0592 0x14c374801908ee 0x1ec2039c05b0072 0x7cc0e386c50212))) (q (q (w 0x1ba424b83c70012 0x24203fcb990b42 0x15bc1e881f30392 0x14c2d086e90bda) (w 0x1cc5cc805b0072 0xe9c125408d88ee 0x23403f40918032 0xe402984770bda)) (q (w 0x16e048807300b6 0x162c11682490e21 0x1684374801900b6 0x11dc0398b9900a6) (w 0x16e00c826d0c6a 0x250c23484110e8d 0x24ec33a86191bce 0x10d4374861d107e))))) (q (q (q (q (w 0x14c2d086e90de6 0x1ce23b8b9900b6 0x1bcc69986ab1279 0xe0c3df84350dd2) (w 0x17542d682650b1a 0x6423b843500e6 0x16e02d80530b42 0x14c2d086e914dd)) (q (w 0x9c5cc80190b52 0x1dfa013c47700b6 0x4243de40338066 0xb4c02984770f62) (w 0x16e00c8249004e 0x367449e80b50bc1 0x255c3d8877b0f76 0x1ce49d881d062e))) (q (q (w 0x1fe01382c70031 0x6401382d304a9 0x18d43a6408d88ee 0x1e840198a1f0b52) (w 0x6402986e90efe 0xe0c25d403388ee 0x41c03940918b1a 0x1ba42b785a90f1a)) (q (w 0x19d4019808d0122 0x16c37483d10c3a 0x1fc23b801900a6 0x28c6e280a68067) (w 0x9c01981411b62 0xa12013c01900a6 0x64013824707de 0x156200cc019108a)))) (q (q (q (w 0xb346df40278d7e 0x14e32086d28067 0x16e49c88390011 0x2d52039c33d1485) (w 0x2f1a03fc14117a2 0x13246a2408d8b52 0x29e046816a8123 0x1922072c3e30ef5)) (q (w 0xac4157804103aa 0x3b618b81d881d3 0xffc2028aa70f5d 0x3ec083875c8213) (w 0x1dea091cc910f22 0x58e4ab812d817e 0xc9207ac0f50efd 0x59637482e306c2))) (q (q (w 0x2e4200ac0150949 0x31aa0bac0050032 0x349c30641899912 0x63e14682911606) (w 0x13ea05cc0b91959 0x129a0d4c3430696 0x144a0d7c1a5033a 0x1b20eccbb506ba)) (q (w 0x28d42b141f7892a 0x8fe193816a8443 0x1e4a121c5f512e9 0x1e0a125c795091a) (w 0x101441042539742 0x9fe0df883484d7 0xf6216cc34d1239 0xb9629f852f1432)))))) (q (q (q (q (q (w 0xca45da81a71925 0x6c60d888d2834f 0xc065878bc305e9 0x23ca185c5431861) (w 0x154c2f8431b88b6 0x1a02193c9db103a 0xa840f643299c32 0x97469141ed853a)) (q (w 0x176c28d852709ae 0x170c0d284d5198a 0x1c1422985931056 0x1c6c37b861d0e1e) (w 0x33343ad433b8bf2 0x176c3af8527005a 0xcec2068ccb03da 0x164c2fc861d0e1e))) (q (q (w 0x206c3b7433b88a6 0x28cc437848e867f 0x1c14629871b0dee 0x21dc36486a10c3a) (w 0xcfc202840d198a 0x2e1422984570676 0x1dbc2c985d50bf2 0xcec63f876e8677)) (q (w 0x20d469284908677 0x804697433f837e 0xcfe65e833f03fa 0xbc4209839d1315) (w 0xe9c567435b8032 0xd762d282a50b16 0x29c417a84af07e9 0x15242f3435f8032)))) (q (q (q (w 0x175444b88ba86f7 0x1c041ef43a78a86 0x18466d43b19572 0x335c38343c5827e) (w 0x31721e3c5510aa6 0x18bc07643cd88ce 0x14ec475890b01db 0x2c5a1e7c45b107e)) (q (w 0x86c1d343d98a86 0x274c0f583ac874f 0x23520ecc53103b2 0xd2c55f41dd83ba) (w 0xeb6266840a83d7 0x2ae443782631215 0x1a2c204893a87bf 0xdc41b68167198a))) (q (q (w 0x19d457f820d0412 0x63401742098c3a 0xdb60fa820d8316 0xdc616e86e91215) (w 0x251a1f0c02d0f39 0x12d422043ed865e 0x15fa1f7c94d065e 0x181434382350716)) (q (w 0x14b437386e30dca 0x440ed81a30aa2 0x307c5a68315007e 0x259c37a838f0d9e) (w 0x8d62468d4b068e 0x1dca1c5c59310dd 0x53c4ed43f38a86 0x3ec3a643f58422))))) (q (q (q (q (w 0x1124225887687f3 0x29c411282f48823 0x8bc11b833e844b 0x347432a86df0472) (w 0xeaa19fc5eb071e 0x10b6232846114e2 0x210a21acb390f71 0x116e11c890713f6)) (q (w 0xb34232c9d902d5 0x43608687b888d3 0x1222236c02d0ef5 0x363c24d44918bf6) (w 0xde601684dd06f2 0xaba256c58f0f71 0x15dc25644af921a 0x36ba259c3830916))) (q (q (w 0x29a426040af815e 0x12ee23b8994896b 0x24a2260c0551355 0x29c46a34425884a) (w 0x131e5a787b8898b 0x13364cb80af0c6d 0x2532267c0af0bd5 0x1ee226ac8f31aae)) (q (w 0x5d43dc44d795a6 0x1e941c587a682eb 0x33245aa44e18f5a 0x21f40b544eb8cca) (w 0x13ae12485ed09d6 0x36c46ed84650e45 0x5340a884eb0072 0x25456842498492)))) (q (q (q (w 0x1e9c004852510de 0xa40cc8b271126 0x12f43d6816b042a 0x17b45aa85a102a6) (w 0xb1c2d042498492 0xb0c0f742498492 0x74c0a0824905d2 0xe440c859a83a7)) (q (w 0x11a460741d383a6 0x36c401c81ef9bb6 0x54c1f042498072 0x2d5403f8bd2858f) (w 0x146c376407f8492 0x54c25e87ad0f4e 0x16a42e784c9015e 0x1740fc821d1992))) (q (q (w 0x11960a0824900fe 0x17441c183ff07b5 0x1ab44cf84eb8b12 0x17cc5f684970e36) (w 0x2be227cc0af0bda 0x83c26c45078bda 0x1bbc38c81a3093e 0x140c23f847d139e)) (q (w 0x122c27585911666 0x1bac2838b5b19ba 0x1874357866d10e6 0x1e9c41f851b11fa) (w 0x1eb43c580bf09f2 0x11940a984bd0ef2 0x74c00c87af0b76 0x92403f805d058e))))))) (q (q (q (q (q (q (w 0x14aa03fc0af0282 0xcec3b541a383b6 0x8e414680e883a7 0x79c4c440e98342) (w 0x83e05789070472 0x1ee2046c4950119 0x91c3dc42498746 0xb1e2d487b8848f)) (q (w 0x1ee219dc5ad0f71 0x16343dc43a38b12 0x11f624a87b888cb 0x126a24ac8470f71) (w 0x16043dc449b8ade 0xb9e05782e689b3 0x1222170c0af05c1 0x2bc2424489815e))) (q (q (w 0x13ae2d287b8890b 0x172227cc5ab0f71 0x2bc2e14503815e 0x143605785c48a0f) (w 0x1ee21cec39d0f71 0xea43dc439f873e 0x145e05785568753 0x1562292c0af0bbd)) (q (w 0x2bc2ed4527815e 0x121e05784868a57 0x1772241c0af0905 0x93c3dc452d815e) (w 0xb8e05782e2849f 0x1ee229cc0af0ab9 0x15bc24c453b91f2 0x1526057893a8933)))) (q (q (q (w 0x1ee22a5c92d0f71 0x2bc4204557937e 0x15764d587b88ab3 0x1ee22afc0af1289) (w 0x2bc38c4561936e 0x15962b788dc8ac7 0x18722bbc80d0f71 0x2943dc4581815e)) (q (w 0x160e057871a814b 0x20fa2c2c0af12cd 0x2bc1c74587815e 0x162649587b8871f) (w 0x1ee22c5c9e30f71 0x2bc4ab458d9392 0x166e3fb87b88b1f 0x1ee22cec56f14c1))) (q (q (w 0x15bc52a45a5953e 0x16a655087b88b4f 0x1ee22d5ca950f71 0x2c343dc45ad9596) (w 0x170e59e87b88b7b 0x20822e2cb3b0f71 0x289c3dc45c7815e 0x172e58f87b88b93)) (q (w 0x2a322edc56f167d 0x2c743dc45dd8ade 0x178605788268bbf 0x1ee22f3c0af150d) (w 0x2e1c3dc45eb9102 0x17e64d287b88beb 0x1ee22fdcaa70f71 0x2bc40e45ff98ae))))) (q (q (q (q (w 0x1836057865e8c07 0x1ee230bc6f10f71 0x2cc43dc461d9776 0x18be54b87b88c5b) (w 0x1ee231bc0af1399 0x327c3dc46399582 0x197e0578d1c8cbb 0x1ee2332c8230f71)) (q (w 0x34843dc46679346 0x1a0605788e88cf3 0x2d3235ac0af1a99 0x2bc04e46c5815e) (w 0x1b260578d80813b 0x260236bc0af1b39 0x2bc6f246e3815e 0xd0605783408dcb))) (q (q (w 0x343a374cdc30f71 0x2bc56b46ed815e 0x1bce2b78e0c8de3 0x1ee2176c56f05d9) (w 0x2bc41446ff9c06 0x37e05780de8e03 0x522383c0af1415 0x15bc23941498ade)) (q (w 0x1ee057807a88e7 0xd32388c0af12dd 0x5c43dc434d8ade 0x30e05780c282e3) (w 0x360a08ec11d0f71 0x1b43dc47158ade 0x15602a87b880db 0x1ee212cc2590f71)))) (q (q (q (w 0x2bc49e43ab8756 0x1c6e0578e128e33 0x2e5a097c56f025d 0x15bc52f471f8ade) (w 0x1c0e38187b88e47 0x313a152c2a50f71 0x2bc0a247298ade 0x1cc60578906828b)) (q (w 0x1c8239ac0af11cd 0x2bc6a54721815e 0x1cee42287b88e73 0x65203bc0af00ed) (w 0x2bc2144195815e 0x1cf6057896c8853 0x1ee2092c0af0249 0x33843dc40318062))) (q (q (w 0x38605780e08e83 0x2942040c56f0101 0x15bc56c47438ade 0xebe1d787b88e8b) (w 0x1ee23a6c0af1c39 0x2bc4214047808e 0x7460e887b88ebb 0x1ee23b1c0af1665)) (q (w 0x2bc0b1476d958e 0x1dd60578d5e82c7 0x1ee22b3c0af0acd 0x4243dc40198032) (w 0x1ce03987b88213 0x9a024c0490f71 0x29c3dc4027815e 0xd761ae87b8814f)))))) (q (q (q (q (q (w 0x1ee23bec0af1b19 0xc043dc41f783ee 0xc9e05783268603 0x1ee21afc35f0f71) (w 0x249c3dc47919586 0x95e2b782568f3f 0xec2194c3290f71 0x2bc1e743b1815e)) (q (w 0xd6e1ad87b8879f 0xb620ecc56f03b1 0x2bc45e42d98ade 0xf7e05783de8adf) (w 0x9aa104c0af0411 0x2bc11a426b815e 0x1ea60578a14846b 0xcfa112c2250f71))) (q (q (w 0x10b43dc433f815e 0x2be057845a885b 0x1ee222dc4c10f71 0x1fc3dc44338866) (w 0x23604687b880ff 0x2242260cd0b0e59 0x6d4398472d82b2 0x1efe2c0870e8f73)) (q (w 0x334a3e0c2491725 0x1f523e1c38f091a 0x15cc29547c5880a 0x1f3e461852a8ae7) (w 0x2a023e9c4cb183d 0xdbc67f47d582d2 0x1e946d687788fbb 0x51c3b447e58f46)))) (q (q (q (w 0x1fc611c85668ed3 0x2b84356c6ad0b05 0x41401f84308fe7 0x152418884110c0a) (w 0x1fcc05b80bd192e 0xba2082c5870d6e 0x4cc03a443197f6 0x1fde19b82588fe7)) (q (w 0x364a3ffc6cf071d 0x221c2d1480381e6 0x18f430986fd0db6 0xdc2404c28d0522) (w 0x1df43b9480b852a 0x168451d8dbe901b 0x204625882d10282 0x83a3b2c1470ec9))) (q (q (w 0x168209dc13b0272 0x20666df801f13fe 0x81433d88a10a4d 0x24c32e467b86c2) (w 0x1b62e1843500da 0x18bc2758a5310b1 0xee42f345c38a5e 0xc643fe4387870e)) (q (w 0x4e1c680128633 0x245c081cb0935 0x206e14a82e28ffb 0x23ca40ac8150b0d) (w 0x10142aa47bf8f7e 0x34441b481d852a 0x208628c8526903f 0xf6a411ccfb0fe9))))) (q (q (q (q (w 0x1b0c66a48279626 0x371a361c37311f6 0x1dec0bb827d0472 0x161c30c87fb12b2) (w 0x11923fdc5830c2a 0xb41688acf121e 0x1d410f8a389053 0xb4429b407580ae)) (q (w 0x111c241436786ce 0x1fec3b98c7506ce 0xb424c858710b6 0x19ca241ca7706fe) (w 0x5ac5b487730306 0x120c0958367059a 0x13402b83ff1052 0xdfc088804b0226))) (q (q (w 0x105420d815b00ea 0x2f4458d404b901e 0x56c166816b009b 0x1d410f891480eb) (w 0x12c09b82cd02d6 0x374071880f00ae 0x56c06b80ab07ca 0x12e016800301a6)) (q (w 0x34c0ad81ad05d1 0x3c451c802d0006 0xb400180d302b6 0x56c026404b8096) (w 0x28e4016800301a6 0x36c51c813311c6 0xc069815b0096 0x56c430404b805a)))) (q (q (q (w 0xc069804b1472 0x164c411404b805a 0x88202bc50d0a06 0xee466340758a7e) (w 0x21bc3df83711a0e 0x376636812681b7 0x8fa071c2750701 0x3a4603411186f2)) (q (w 0x119c40c412b9286 0x4de22f8a0e8267 0x60e33f88a705cd 0x316a0d6c4751281) (w 0x1a543144221815a 0xd1c021810b0666 0x11e211fc7c30e72 0x53c1c042758032))) (q (q (w 0xe6c17a414f8422 0xba61d983da859b 0x9f4652803b0531 0xa664188661132e) (w 0xd9e37f85f70c39 0x1b9a1bcc5bd0e05 0xdfe0ed820503fe 0x59200cc0191335)) (q (w 0x24620b2c5810cea 0xc4c28343b982f6 0x2eca189c4d1094a 0x55c0b542e585ca) (w 0xffc01c85ab0bda 0x1056202849087cb 0x99a22fc26b0f75 0x2ac3bd8285045a)))))))) (q (q (q (q (q (q (q (w 0x20c430d8ddd132e 0x1e343b08b6b099e 0x120e6df84770f5e 0x176a02ec15f00b9) (w 0x12462f68b95118e 0x1daa172c2e506c9 0x68455d4365828e 0x19fc30d85bf05c6)) (q (w 0x32c40bd860e894b 0x134605f89c504fa 0x11c229bcd510d89 0x52e14980b10296) (w 0x7c2238c48d0fc5 0x11c2f741f18e16 0x16f6055858e808f 0xfda02fc05f06e9))) (q (q (w 0x2bac26745f7818e 0xe163c28773070a 0x1e7a373c1530f4d 0x1c02546ff88ee) (w 0x1c0e23b87c08097 0x102a03bc14700ed 0x121e40984870896 0x9f2385c0f90dc5)) (q (w 0x92421f479f8476 0x1fee024806c8f83 0x1eb22abc4970aad 0x1ffc60f481982a6) (w 0x60e0c184ce8fff 0xece18883490765 0x20a615780410561 0x20b631b82730b1d)))) (q (q (q (w 0x8ae0e5895b0455 0x17a1e5c40b0795 0x104431f86050d3a 0x18b202fc4490896) (w 0x8d43e1444b88fa 0xf3e1e78d06846b 0x2f9a316c1cb1b11 0x76424d463f8bda)) (q (w 0xf9c538871f097e 0x11dc13a85ed1b2a 0xad432b41d989ba 0x19ac3dd877b0472) (w 0x2d74173411f823e 0x24ca08fc11f0cea 0x212c40d42b58ce6 0xb2c3b042e791be))) (q (q (w 0xf446dd8255089e 0x3b468343e788ee 0x2c642a486031a66 0x1d8425fc0fb01db) (w 0x36ec16282cb0f3a 0x52339c3e707a2 0x146426482430b2e 0x160c36685690ad6)) (q (w 0xc5c36f81a91a76 0x1aec2a4838f06d2 0x17b40ec87b3091a 0xf9c3da847704ea) (w 0x19cc3de83a70f3a 0x1eea121c3d11b76 0x19cc3de824318fe 0x90e23b827507ce))))) (q (q (q (q (w 0x280c2c885d1025d 0xe9e3de86a707fe 0x232c24c82c910a9 0x9d412183a70392) (w 0x90e1e88dbb08ee 0x1e740fc81d9023d 0x1d240da8cf503e6 0x2d0c3bd87210e62)) (q (w 0x1d846f082750bda 0x11dc38880ab00ee 0x90c3c683d11b76 0xfc1c98334823f) (w 0x1ef412a89530e32 0x12620ecc5870d6e 0x340ec82e5023e 0x17b427b87110dae))) (q (q (w 0x1e341e88dbb04ea 0x47e23b82431bc2 0x1dc0ecc7550ec1 0x90c3c683d11b76) (w 0x7cc3dc877a866b 0x7ce2f682171912 0xcc41c483930d05 0x1a9c4a98719062e)) (q (w 0x1b5c3de82550d76 0x7cc19a85870d6e 0x9d438880ab001a 0x37843c683d11b76) (w 0x47c3da84770486 0x126c15a8b42823f 0x11dc13a8499031a 0x2082121c3d503e7)))) (q (q (q (w 0x72c31f851103f2 0x17b426587d30f6a 0x1ef412a8326856b 0xad43dd87d5062f) (w 0x62c0b582450012 0x11dc13a816d02fe 0x1b342c086eb0f6e 0xb43ce811f0b06)) (q (w 0x5fe12187b303e6 0x2cbc2c7888d1bc1 0xa2414180ab01a2 0x1e720bfc47702fe) (w 0x90e14981f38586 0x2c422a827b0ec2 0x133c33085870c32 0x21446b68634856b))) (q (q (w 0x1dec6dd82b50e92 0xad61e8817f02da 0x186c3c68de111bd 0x206c3ce4331899e) (w 0x1dec19ac5810cea 0xfc60a43898f76 0x113c1c9c3c9085e 0x77c1c482c30ec2)) (q (w 0x161c35b86bd0f6e 0x9d42c08331056a 0xf446dd811f08ee 0x5fc3bd80b50176) (w 0xb0c40d84e0874f 0x3ec4c287610596 0xe9c2c743d581e6 0xcc415a87bb07aa)))))) (q (q (q (q (q (w 0x5fc3bd85810cea 0x9d41e88dbb023e 0x3ec1c942b588ee 0x1c9a1c9c761089e) (w 0x201c42886350356 0x2c43a483930586 0x9f413b80bb016a 0x5b419882b5045a)) (q (w 0xf446dd847704ea 0x160435e87b703be 0x133c33085870d6e 0x6ae0bf877b023e) (w 0x2a2a071c26101c5 0x1ed43ff87b3133a 0x16442bd848b0922 0x214431a841b0992))) (q (q (w 0x38c0c18273100e 0xe4c09082c30f3a 0x9d42f680bb016a 0x77c1e88dbb08ee) (w 0x1adc2c086bd0f6e 0x47c2c186f70b0e 0x38e0d5817f0ef6 0x1d840fc82c30ab5)) (q (w 0x38c2c780fb03ea 0x6ac1e88dbb0bda 0x47e5e581f281c7 0x11543b081f503f2) (w 0x36ec2f680e30e92 0x1dec2c3861907a2 0x1cc2071c1ab02fe 0x38c3c68de1119e)))) (q (q (q (w 0x17b40bf877b0356 0x1dea071c47704ea 0x1eda0bfc72101c2 0x60e0fc82050a26) (w 0x1d243c68de102fd 0x11dc1e88dbb0072 0xfa42e8417f81c6 0x49c0c38c7b1ad2)) (q (w 0x1b5c1d6418782fe 0x19c03285490b1e 0x6ae3b0844f01f6 0x1b5c11083cb1151) (w 0xb2c12a41f38b1e 0x15c429687bc8443 0x1edc0cf842b0f8e 0x102c17f836b0686))) (q (q (w 0x8842a483ff081e 0x184436c8693090e 0x1940f98101160a 0x1c3c35e85bb00ce) (w 0x1b342c386b70b02 0x61c3d981ab0b06 0xf446dd847704ea 0xd040bf80390e92)) (q (w 0x15f2080c0e30ee6 0xd0408087bb0546 0x38c01c87490ee6 0x9ec0f2811e8203) (w 0x6ac12184cf0cc2 0x5fc080877b0162 0x38c3b980390e92 0x218a071c3d11b76))))) (q (q (q (q (w 0x41c3c541018446 0x1814208411f8f42 0x61e10c8bd282ff 0x50412684b101c5) (w 0xe20d5c03901c6 0x7c07141f384a2 0x4ec3bd40e38356 0x6f4486413b805a)) (q (w 0x186c15886e3036e 0x182434841ab899e 0x74e0e987708433 0x22107c20f0f19) (w 0x39a025c0cb0096 0xa41ac804b0fe6 0x28e40a0801f043e 0x39e09d87728097))) (q (q (w 0x7a10fc7cb003d 0x4343b242219b9e 0x74c23285850492 0x18d460b81471b56) (w 0x87c167826d04ca 0xb040258221003e 0xce019801f843e 0x3bc1fd801b0361)) (q (w 0xcc0b5404b81c6 0x7c0a0804c8067 0x29943fb401f8066 0x7e00f84b08067) (w 0x136071893105e9 0xff2086c41b0cc9 0x38c51641b181c6 0x8861ec8772843f)))) (q (q (q (w 0x5d2121c17b1829 0x14cc2ae40c7818e 0x145c23f8524849b 0x175c28b427395e2) (w 0x141c139836f0a2a 0x21cc3758705052e 0x10142c285810e02 0x12f40a08db684e7)) (q (w 0x9d40a8873684eb 0x16ac38642758ed2 0x163c52c8718856b 0xc44244433181c6) (w 0x115c665868d07ba 0xd0e07984288683 0xb6e31886bd05b5 0xd6600780110bc1))) (q (q (w 0x67c27d82eb0665 0x70c26a82fd03ae 0x1a543de88ef072a 0xb2c344868f0c96) (w 0x2b9408586270c52 0x1ec40798121047e 0x1b742c0870f0f1a 0xed41c185830d9a)) (q (w 0x12342bf80890af6 0x1eea085c5850dea 0x51c0ca854914da 0x110c22284471b76) (w 0x1932090c7b1065e 0x48427d81d706b2 0x1b742c3885b01e6 0x16442bf80890706))))))) (q (q (q (q (q (q (w 0x12342c286f50af6 0xf72085c10b0ec2 0x1a1c05e82fd0806 0x111434b8dbb0c16) (w 0x1ce41a3832f0666 0x1ec4079810b0f86 0xed41c185870d5e 0x12342bf80890af6)) (q (w 0x1ce2085c5850dea 0x182a020c0410086 0xd1c199869706b2 0xafc0da87c30e72) (w 0x104085822d010e 0x1063c680f3091a 0x3592021c1a10a11 0x38c23c410b90fe))) (q (q (w 0x70e07187ae8243 0x75e3a480e317a9 0x12ca11fc26d0ba1 0x90a175c815045a) (w 0x1d62121c10301fe 0x41433843a78d4e 0xd2417441059632 0x1abc18880110076)) (q (w 0x161c39e858f0a92 0xecc2e342e98b8e 0x163c01d80110a92 0xece2c386af07b6) (w 0x75c0e180b305d1 0xf2e1cf876c83af 0xc4400986410821 0x15242e386af15c6)))) (q (q (q (w 0x24461f40138b0e 0x7bc6d881d687ab 0x18120ebc74903ae 0x3143fe41ef9b36) (w 0x17b444589eb1686 0xe40c681d701c6 0x35840e143d983ae 0xf7609682e887b7)) (q (w 0xf6e0e183db07b2 0xf9e0be860f0c8d 0x267411fc23f02d5 0x1eba1edc3db07fe) (w 0x4b41ed80e305d2 0xf6607183d90f5e 0xf62074c0e91905 0x200c41343d98962))) (q (q (w 0x1c5427a43db8abe 0x5ac0628c8887d3 0x20e40eb805b0012 0xba2205c48103ae) (w 0x4f4207c7bb080a 0x70c205842b82c6 0xf6424c80e308f2 0x1eba205c1d70072)) (q (w 0x26c0b5447788be 0x1c9204dc1d700b6 0x16cc0b5447f817e 0x342420e85d114f2) (w 0x11e42058a3503ae 0x121e1ec849901c6 0x75c02d814902d5 0x1cbc3ba87b68913))))) (q (q (q (q (w 0x11fa248c4870f3a 0x1ecc3bd89970486 0x77c248806b0f1a 0x19842c386190f5e) (w 0x11e42408489099e 0xe41ec849901c6 0x42c0b5406b83ae 0x2d9c164841d155e)) (q (w 0x121c03581c91afa 0x38c2f684790816 0xf6424c81d70072 0x2dc05e860480d7) (w 0xe1c43b803705d2 0x16c20281950632 0x5ac3dd848d0352 0x1ebc3d987b508be))) (q (q (w 0x1af40eb80390292 0x1b342c286dd0b02 0xf6403580e30b06 0x174c048846e8217) (w 0x2ac1ea82888123 0x1b3404883ff05d2 0x281c2e840918b06 0x1a0a0d4c3ff07a6)) (q (w 0x152405b8345070e 0x123401b81a905d2 0xbe417e87b50012 0x5ac49c87b30122) (w 0x52441c87af0216 0x1bd436e81d70072 0xf6403580e30b0a 0x5c09480088123)))) (q (q (q (w 0xba423c84050f76 0x62405580c50192 0x70c07181d70072 0x10ac3d740178122) (w 0x1eec547823e8123 0x38c3d783ff080a 0x38c1ee87ae8217 0x1ef2085c10b002e)) (q (w 0x2f40f741899996 0xe3404e8411016e 0x1e3c3e287130fce 0x6a63d78403080a) (w 0x98401d834f0131 0x265c23f817b0afe 0x1dec3c6848d0472 0xf7420187b70f6a))) (q (q (w 0x18642c085ed0f66 0x19842c286f50b0e 0x1ac1ec810b099e 0x26607180170f5e) (w 0x1ed43bd8041132d 0x77c09084270f66 0x161c30c81d70072 0x5c3d7806b07b2)) (q (w 0x5e04c82ab01c6 0x1062f68157047d 0x2662b1806b87fe 0x4aa00bc4b1002d) (w 0x161433685810cea 0x1e24566879a8217 0x3454085412b8fae 0x87431f809a82af)))))) (q (q (q (q (q (w 0x70e02e84828137 0x75a0f7c15b0f91 0x265c3bd423f99ea 0x7ce0f981d68487) (w 0xf741ff80410855 0x1ebc0eb803903e6 0x5e0718017005a 0x5c0c682470505)) (q (w 0xa0e00b874084c3 0x1ba2139c4cb04e5 0x29dc2e342f9802e 0xe1e4038370869f) (w 0x13321e9c79d0b42 0xe4130877b16d6 0x16840eb80e30f5e 0x28401c43d582d6))) (q (q (w 0x120c1ea80a183ae 0x38c04843d58242 0x133c33f857887b3 0x5b44038ca48817) (w 0x17b420581f903ea 0x1dec3de81d70072 0x38c3d784cf0cc2 0x98416984b103eb)) (q (w 0x9861ea81d70072 0x16439684390e75 0x1074169807f069e 0x2342d5828307fe) (w 0xf54051812104c2 0x2360b5801703ae 0x1ebc4a48a7708bd 0x2840eb803901c6)))) (q (q (q (w 0x2845aa80e30122 0xffc1a740a3811a 0x2d54051899d0c02 0x75c01c808d0142) (w 0x14bc10e8894811b 0x16d42df40a18bda 0xbd4038806f065a 0x10e429981f900a2)) (q (w 0x18b460581cb0706 0x744232830d067a 0xcec41c80090156 0x17b449c8433048e) (w 0x75c01c801701c6 0x284277816b0242 0xe424185a10f3a 0x38c3d7812103ae))) (q (q (w 0x22028c755011a 0x75c01c82151816 0x29dc6b083da80df 0x119c038cb550f3a) (w 0x3145fe806f0906 0x32244bc89490156 0x4840eb803900a2 0x302a028c0e30f5e)) (q (w 0x75c01c805b1a76 0x2862d0879d02d6 0x28e071840f0f5d 0x5c21980ab16aa) (w 0x8ac60541d182d6 0x16c41c8865067a 0x5ac09081d70072 0xe405081d10136))))) (q (q (q (q (w 0x299c038409b83ae 0x245fe806f0c5a 0x25e44a480ab018a 0x17b4028809b1912) (w 0x1ebc09081d70072 0x30745c7405181c6 0x75c01c85ed042e 0x48424182d302d6)) (q (w 0xb8c10884c080df 0x10543dd40718b7e 0x1e7204dc67d10b6 0x1ebc3db809b00e2) (w 0x29dc5aa805101c6 0x1441e9406f80de 0x26e0b582d300e3 0x3c2050c1950f75))) (q (q (w 0x5c2c6807d105e 0xa401c82150242 0x131a03ec1d702b2 0x1f400b85e30a0a) (w 0x43c04f83a90886 0x5c10a8c0b0012 0x75c01c806f0332 0x14404d816908ce)) (q (w 0x7d2037c12100e2 0x146258806f00a2 0x107c20e85330c5d 0x1be00b81d70cca) (w 0xffc3db85ab0cdd 0x1cbc00b82e907ea 0x1bc3de80e30f5e 0x1be028879d0242)))) (q (q (q (w 0x72c2e783eb09e1 0x16c163841f083a 0xe400b81690b56 0x65c02dc1d70242) (w 0xe2038c1d70072 0x26e0eb807d93ee 0x2d5404d80ab00dd 0x144046805b00e2)) (q (w 0x75c1f282e880b7 0x1ebc02d812d00a2 0x146258801701c6 0x28c055843300f9) (w 0xf64258801703ae 0x23dc0b5405b8962 0x19940c4860280df 0x100c0308afd11ea))) (q (q (w 0x163c1e283ff0802 0x161c30c801705d2 0x1e340cb872f030a 0x125c33380e30f5e) (w 0x16c00b808d00a2 0x1dea038c1d70072 0x39417483d70ac6 0x1ebc00b81d707ca)) (q (w 0x38c03885870d5e 0x199c0cb407180b6 0x1f60eb8039002e 0x5c27582f9098d) (w 0x1c45aa807d00fe 0x234028849700b6 0x31425b4051802e 0x93c0948b790012))))))))) (q (q (q (q (q (q (q (q (w 0x4840eb8039002e 0x75c0208038802f 0xe41d980988083 0x38c3d780bf03ae) (w 0x5c3bd804107fe 0x5e258805100b6 0x4840eb81c30071 0xb143214041802e)) (q (w 0x75c01c823f0082 0x14600b80e30f5e 0x5c0eb8cf50071 0x1ac3a640418082) (w 0x10416280510586 0x7cc00b81d70072 0x18443654017802e 0x2c0a020c4930073))) (q (q (w 0x2ac5a1405195fe 0x1ae00b89e480b7 0x2f8a02dc05b0b1d 0x5c6114071802e) (w 0x1eba03fc77300fb 0x35a00cc0bf0032 0x3c40758025012a 0x25600b8994811b)) (q (w 0x1dea04cc0171335 0x378404dc7bb05ce 0x1ef204fc79d0f1a 0x1e743dd877b02f2) (w 0x1ac4083805a8147 0xc5c3db40c58f6e 0x1e3406287b081c7 0x41c04d40c580d6)))) (q (q (q (w 0x26e3d880c50f1a 0x31610883730b81 0x26e3ce81530135 0x2f6a075c06b0f6d) (w 0x112434540f1802e 0x16c358410f82ce 0x366c60a41219bc2 0x2d41cb86b70f6a)) (q (w 0x161c0a7800d0032 0x10243c687110dae 0x201c40e8555081a 0x37843dd877b02ca) (w 0x1ac04d80eb0242 0x1e740a9879d0f62 0x7741e08b2a8137 0x5c1a680fd05ea))) (q (q (w 0x336c02889da81d7 0xe02028c0670f7a 0x1c43b940fd900e 0x53e41c87488243) (w 0x33120b4c0170bdd 0x2c0c58386a11b16 0x16bc14e86af08a6 0x9ac6998b1913b6)) (q (w 0x14bc2b24179880a 0xe7c0fb844a830b 0x62600b847d0a96 0x1dcc4528c7f0f79) (w 0x341c30d81f91106 0x2dac0764195899e 0x28a076c4470ec2 0x87a0cbc5810cea))))) (q (q (q (q (w 0x66618186e50832 0x1af40cc80a10f5d 0x119c53281970b02 0x54c223809b01da) (w 0x7ec01b88b281db 0x341c0c8800903fe 0x2ac05b80bd050e 0xb5406f825b04ca)) (q (w 0x26c1cd83a10f5e 0x167451082f481bf 0x308c4a0877301be 0x26424d809b069a) (w 0x35d40ca40df802e 0x37e076809901be 0x2c520c8c3f10511 0x64421e888b009e))) (q (q (w 0x144371404f81e6 0x160433a87b5037e 0xdec0c6804e80a3 0x1eec028877300b6) (w 0x257c06f87550a82 0x26404d80ed0936 0x2634184404f802e 0x1eec028877306f6)) (q (w 0x126c4af8755009e 0x13e04c80df0f1a 0x288426f87f913cd 0x257c06f8755009e) (w 0x13e2a080990936 0x1e1c3b7823904cd 0xb344a040518f32 0x126c5108017069a)))) (q (q (q (w 0x636403857c81bf 0x13c267861b00a2 0x26c06f80a280a3 0x13c2c0867501da) (w 0x56404640df8132 0x5ac0fc886306fa 0xb4c1b88d07076e 0x167417883c3077a)) (q (w 0x28c00b834d1282 0x160433a805101be 0x3b404c809b009e 0x1466a487b6809f) (w 0x126c1f4808d8ee6 0x34ca027c04f0132 0x1e740a9804f100e 0x28e0dd82ae809f))) (q (q (w 0x3cc1978c2b0acd 0xe0c0df8b2b11ae 0x20b40a240df802e 0x3b62c0867501f2) (w 0x163c22380f30f81 0x14b20a2c0170a92 0x1c3c30185f103d6 0x1d8c30941598b02)) (q (w 0x56422b8341157e 0xa3421484030802 0x1c3c35780f30522 0x161c2c783710d7a) (w 0x56600b80bf0b02 0x1ed45b5805b1019 0x6463c6805b8132 0x1af406684470dc9)))))) (q (q (q (q (q (w 0x21942c0865d0f82 0x26c1248a010322 0x1cba066c017009e 0x5ac03183690202) (w 0x1dcc02d82d308be 0x1e3406687af00fa 0x16c0bc87bc80b7 0x26c213807d0ee6)) (q (w 0x1eec06687af009e 0x16e18f8008809f 0x13c04dc0f10119 0x3360788772809f) (w 0x1eba027c153009d 0x202c3bd41018cba 0x54c02787bb0323 0x5c1a1858e809f))) (q (q (w 0x13e027879c832b 0x1ef20ccccdb1605 0x72e3db81c39a2a 0xba0e8c53f05c9) (w 0x5c06141d7903e 0x30c41b86f28187 0x77600b83fb07ee 0x143a287090511)) (q (w 0x2ac0ee80170186 0x7762c38619147a 0x186417488050f89 0xc440bf41eb8b0e) (w 0x161c3578ae300ca 0x1dcc3d885c70a92 0x6a4061883702ff 0x2ac2c386b70c32)))) (q (q (q (w 0x1ebc0f580b7017a 0x13c24c81d1009e 0x1e343bd804f03ba 0x14bc69d830a8187) (w 0x6a602784991872 0xf0431280f30dc5 0x1d6c233818511aa 0x6d43c681a90e16)) (q (w 0x30c02784991196 0x2dac3be4185802e 0x6143c68a5d0f6a 0x23343e141a9802e) (w 0x1ed43d981bf091a 0x25041c185830dee 0x119c03e8773002e 0xd340c2878d0352))) (q (q (w 0xb52061c04f0186 0x27c421b811b0aea 0x14bc69680eb1192 0x1e620c2c2d90a7e) (w 0x3f20d4c0c31016 0x1094137818503f2 0x74461c862d0186 0x126429f852f0a1e)) (q (w 0x2ba07ec017009e 0x3f423388d50b22 0x232c0e881b50352 0x5c061804f0932) (w 0x27e137809e815f 0x206c45c848d0fbd 0x25041c1857f06e2 0x160c37b85810cea))))) (q (q (q (q (w 0x119c3b040fd802e 0x1e3411c80ed01fa 0x30c057809f069a 0x2f843b9409f809e) (w 0x30e1c183ec815f 0x7e407eccf70ee5 0x6a600b81d6830b 0x101417480b3029d)) (q (w 0x5c01781a90f5e 0x53e40d877a8167 0x1edc6a487730166 0x160433a809f0f76) (w 0x206c3c0409f809e 0x14aa059c5810cea 0x115c0d141d78346 0x2bfc296852b0542))) (q (q (w 0x1ef4097894313b6 0x19d42a684f70f76 0x68e04f85810e1e 0x21cc2db826908b1) (w 0x19d433b866b0d66 0x10340f6850c83bb 0x20ac382870f0812 0x1e4c26585930b02)) (q (w 0x7ae3cc87970f36 0x14ac0d4855308ed 0x276c68a870f0ee6 0x1eec2c987b70b02) (w 0x27c0d1804f0f7a 0x20ac20681ec8353 0x2cc3878453064a 0x164c2c085af06e2)))) (q (q (q (w 0x13c3de87bb0352 0xdd2059c1a3013e 0x176430185210412 0x196c34c8cc51a0e) (w 0x206c11e41a38cb2 0xc4c2bd808b0346 0x1c1436686f715fe 0x16042c1854d0cfe)) (q (w 0x7ac26785930bce 0x1e543cd87930496 0x27c3de408b8f32 0x6ec29184fc8347) (w 0xa7415081d68353 0x16bc1b8870f08ae 0xdb20ebc58113b6 0x1df20f5c0170a86))) (q (q (w 0x75c0f587731a36 0xa74150852b03b6 0x276c1b8870f03f2 0x1534017800b0b02) (w 0xc4c412400b802e 0xa843b182530f02 0x115c2298295053a 0x75c382870f0d9a)) (q (w 0x16042c185af06e2 0x1eec2c9800b0b26 0x2cc045854d0346 0x379a005c04f013e) (w 0x68e1ff8823043e 0x1d6401280c90045 0xbc0d185030546 0x8e00b8c370fea))))))) (q (q (q (q (q (q (w 0x15c05583831b99 0xa542ac857f0aaa 0xbdc01187890472 0x1f4c4cc873f02da) (w 0x1fbc2468c37018a 0x1c143f087f50fd2 0x160c37b86cd0b02 0x146c4aa8cca8047)) (q (w 0x1f9c3f688f307be 0x160438786eb0fbe 0x15e1e387e2804b 0x1f6c412848d0625) (w 0x114c0ed80570716 0x2bfc2d7852b08ae 0x250c0d080250b26 0x1c3c366802313b6))) (q (q (w 0x16042c186750e0a 0x27c027808b0016 0x47a005c79d0166 0x8e00b80f30882) (w 0x18dc04182330e69 0x30c01140258b1e 0x3e43af84670c4a 0x1bdc3c580f3023e)) (q (w 0x5c47e86dd0b06 0x15e0fc80ae8047 0x2592045c5930a55 0x10fc3e0813d0706) (w 0xbc0848485088e 0x1abc2c086bd01e6 0x19d40a780170b0e 0x27e005804f0b02)))) (q (q (q (w 0x1eea039c0730011 0xa2204fcde1013e 0xba057c017041a 0x1974059c01701a2) (w 0x235426c8c388187 0x2bc0648748818b 0x2fc08040c98546 0xc42441018156)) (q (w 0xbd41a989bb039e 0x235451184f911fe 0x308c29f852f018a 0x1ed2062c01700aa) (w 0xc6402f411f8efa 0x1ecc3d8809d082a 0x1af436680bd016e 0x1ebc2c085830b1e))) (q (q (w 0x47c0e880c50916 0x5c61187730a9a 0x17e027800b0322 0x482062c3610f6d) (w 0x2ac057405180a2 0x14408f87730b1e 0x27c3c687bb00be 0x3842028c7bd070e)) (q (w 0x341a02fc0170492 0x15f414e80af960e 0x17c3d780b71a4a 0x1dcc2c780ab0f76) (w 0x16a02fc0171846 0x5c03d405b802e 0x1ecc37887b680f7 0x17c3dd807b0212))))) (q (q (q (q (w 0x14404f800b009e 0x4260a7879880bf 0x9640268337092d 0x119c052824900da) (w 0x2c43b787af0eae 0x2ac3c380ed017e 0x160433a8109031a 0x14402f809f0b1e)) (q (w 0x203a052c04f0016 0x1bfc49884970066 0x1ebc3ac824900da 0x3b405f80b10ee2) (w 0x2ac052879b0f12 0x2c027805f0b1e 0xce00b8051013e 0x1463c3882d06e1))) (q (q (w 0x17e6f080e10f19 0x29601985d5032e 0x113435383ff0661 0x2bfc69280ae8213) (w 0x155a057c5810cea 0x1dbc0048461067a 0x14ec3e080d10186 0x3cc124811d0cba)) (q (w 0x3243b940c3802e 0x5c1b8802f02f2 0x30c3dd87af084e 0x2c02785d501f2) (w 0x13e019878d014a 0x29614e80830405 0x163c31b86e30342 0x9bc3dd89db06e2)))) (q (q (q (w 0xcc005878d009e 0x1b8c052858e809f 0x27c028882d0c6e 0x1e344ed83710342) (w 0x2e0058033009e 0x1e72019cd9b19f9 0xd2428b400b8016 0x54c005404f8a3a)) (q (w 0xb1c2e7400b8f3a 0x14e4108872e80a3 0x1edc26485810dd6 0x2c0358a770ba6) (w 0xffc035834e813f 0x2ba437c409f813e 0x11ec00940a58016 0x12743d8878d013a))) (q (q (w 0xd403c40138f5e 0x5ac12287451402 0x286c3b080590452 0xda43d8818314e2) (w 0x1dcc20d83ff09ca 0x1ac00b800b01e2 0x1d2201ac0a5013e 0x1dec3c687b10e42)) (q (w 0x294005841b006a 0x1dec5a1817e806b 0x2ac05f80bd016e 0xffc01a87af05d2) (w 0x10442424035814a 0x201405683ad0c0a 0x194033863110b6 0x1e343a486750cfa)))))) (q (q (q (q (q (w 0x174a04fc36f1076 0x43a01ac00b006a 0xa6c2b7887b036e 0x37843a4809f053e) (w 0xdac1b782050f1a 0x1dcc1ff87b10f6e 0xd420d806b01e2 0xffc1ee40358016)) (q (w 0x4e01a8012813f 0x31201acae90e19 0xffc40986c70cfe 0xd601a80f10ee6) (w 0x1e346f086ed0ef5 0x1ac0098034814b 0x77422840138016 0x1edc3c687bd04aa))) (q (q (w 0x1ac00980a50f62 0x1dcc48b867a8027 0x13ac22d8bdb0a32 0x113c0ec4035802e) (w 0x1edc01a87af013a 0x13ac56f87b10f1a 0x27668a8772806b 0x1ac009803501c5)) (q (w 0x6bc01240138016 0x160c24686cd06e2 0x892012c7b30f6a 0x34ac2b5853109ce) (w 0x33c0ba40358a7e 0x1bbc484886e815b 0x9345388664816f 0x30e1bc8664817b)))) (q (q (q (w 0x1ef2052c05f0149 0x33e08680c98212 0x41c02a80bd0191 0x1ebc096871080ab) (w 0x2943d8878d00aa 0x32202ac05f0016 0x1e34083849706ba 0x1864061812a817b)) (q (w 0x2f43d781250b0e 0x2943d884970f1a 0x17c009800b00aa 0x1565ed808c8027) (w 0x199202fc06b0135 0x105c1d5408d8b4a 0x11204dc2ef05e2 0x262a022c0170226))) (q (q (w 0x29600b839b0826 0x281a05ec41714f1 0x1c5c535848d01be 0x30e420b8a710f6a) (w 0x30e3b9878d0f8e 0x304c37182330331 0x3263de89db03c6 0x1f43b980670186)) (q (w 0x1bdc3c687b30932 0x2c47e86dd0b06 0x9409e82e881bf 0x2c3e38c3907fe) (w 0x19c064878d0932 0x37c3d7807d0ee6 0x5aa012c78d0026 0x2c0a480c98faa))))) (q (q (q (q (w 0x38407f8c1481bf 0xd6406f87bd07ea 0x2401b84810f6a 0x1ecc24c81df103e) (w 0x1ac418e87b70f1a 0xde01287b70026 0x1bec1c1840104bd 0x4f466d862505d2)) (q (w 0x1bdc3c680f316d6 0x37e00b85d50b06 0x1ed4246835901c2 0x1e343d985bb00e2) (w 0x4c02f80370f5e 0xd640e240e38016 0x3fc09e8c150682 0xc9c070820b0206))) (q (q (w 0x38c3de89db07ea 0x1ecc2c086bd03be 0x186c2c386af0f1a 0x1ebc01287b7099e) (w 0x1edc358805f006e 0x125a012c05f004a 0x1ba01bc2a500e2 0x2fbc532406f8a8e)) (q (w 0xd6c21f862b08ea 0x38600b8249006e 0x164407987cf0561 0x12b41d1843f045a) (w 0xddc2e940e3802e 0x197431c862b01a2 0x34605680170492 0x6fc0fc80350f69)))) (q (q (q (w 0x19b433a82b30b7e 0xd63c686330c62 0x6c02c8d3900f1 0x2cd41fe804d0236) (w 0x27c401a813f0156 0x34407980630e5e 0x15841ad807d0ee6 0x173200dc0170492)) (q (w 0x5c12484eb0b4a 0x3cc070809c806b 0x1832026c0350f7a 0x1cc53b80ab1aea) (w 0x92440f806f166a 0x14b202cc017015a 0x16441168447118a 0x28c42ff84ad01c6))) (q (q (w 0xd43de8249092e 0x4fc0558e1080df 0x1643b986c90c32 0x1edc01a804d00de) (w 0x2c12485610036 0xd9a00dc0170f1a 0xa942d4816b083e 0x170c3e384970cce)) (q (w 0x78c252404d8016 0x1343de89db03f6 0x1e34137807d0ee6 0x4c012801b099e) (w 0x1143bb404d80be 0x28340b582ef1806 0x99c3b084670cca 0x17bc1d485f5045a)))))))) (q (q (q (q (q (q (w 0x1f54275803700e2 0x1e3400586b1002e 0x151c57c40378f6e 0x7e41058773094a) (w 0x36c4ed8d150f6a 0x1343db80370f7a 0x1e3400d84cf0c36 0x4c2dd805f004a)) (q (w 0x1eca00dc00b04de 0x160c37b807d0186 0x27c3e340258932 0x23f436e80250f5e) (w 0x2c009801b00d6 0xde08587e8804b 0x15ec3a485910c69 0x1ef424682390296))) (q (q (w 0x28d43da87b30ef6 0x2f4052878d05ea 0x13624c85830dee 0x304c0b68c8d00ad) (w 0x1ef411c847f13b6 0x1343d7878d0ef6 0x1ac2c18615004a 0x9600d80130016)) (q (w 0x152026caaf05e9 0x281a02ac017004a 0x5c4c585d10706 0x2ba4262816a80af) (w 0x16600b842514e2 0xe0c5068a9d0bd1 0x17e2bd857f0b22 0x119c02c87b5091a)))) (q (q (q (w 0x3b411c87b30ec2 0x1bdc012877b0f1a 0x126400d80130b06 0x16600b800b00aa) (w 0x1a3407485290a4d 0x323424684a11166 0x184406f87b30f6e 0x3fc0ce800f051a)) (q (w 0x265c23f83710076 0xf743c6877b017e 0x185430d80590f5e 0x160c26786eb0c32) (w 0x16ec02a85810b0e 0x9400d80130016 0x16600d877a80ab 0xa3420d87dd016d))) (q (q (w 0x276c4a184530e92 0x1edc0a58157064e 0x160433a878d0f7a 0x2c02a802500b2) (w 0x1dd40078c1480b3 0x1edc23f81cb01fe 0x1dec4cb803b0f1a 0x161c2c186190c2a)) (q (w 0x9400d80590f5e 0x1dd460a405580aa 0x1edc06d87b480b3 0x23423e806b0f7a) (w 0x6c00985bb00da 0xd02037c00b00aa 0xdc44ed832702aa 0x1abc33287bd0f6e))))) (q (q (q (q (w 0x16042c383ff0d7a 0x1ac3bd80bf032a 0x6c009806f0f5e 0xf9a037c00b00aa) (w 0x11a43994073833a 0x188a03cc805077e 0x1f61ff841b074e 0x2763d780bf0e35)) (q (w 0x4243b082d10f79 0x1e343d88de100ee 0x276016877b013a 0xe204fc0171379) (w 0x1a042bd848f037a 0x1bdc11c812f0cbe 0x349469140398b06 0x1bdc39887f1036e))) (q (q (w 0x8e42c1861502de 0x2941688b6a814b 0x2ec07887730072 0x1e343dd849d016a) (w 0x5f41688038814b 0xa5c00786090c8a 0x9f401d80ff16d6 0x1854052858f0ab2)) (q (w 0x1eec3c682390b06 0x2f6c4064039893a 0x1974079878d0f6a 0x2ac00c80bf0f5e) (w 0x6600b809d0072 0xeaa052c4050329 0x1f0431583ff08c2 0x2943d78249028a)))) (q (q (q (w 0x5c2c780f316d6 0x27401c80190f76 0x18d452d83f68033 0x1cc13e40398836) (w 0x1ce11c8c8301fe 0x2c43d780390e91 0x1e3411c80ab017e 0x79c1574039802e)) (q (w 0x9f401d800f00e6 0x1e3411c80390b1e 0x133c30a86f70c36 0xe600c849d0b06) (w 0x1ebc3a4841b0dfd 0x2b605580bf0162 0x6fc09f82270e39 0x18ac3da80f30222))) (q (q (w 0x26c1af848b08fa 0xb4124806d011a 0x5c3c68bdb0ee6 0x6541ff82b4811b) (w 0xe4056808d0f5e 0x66236809d0032 0xc0201cc2ef0089 0x4e410740458842)) (q (w 0x1ebc016877b017e 0x62046c019003e 0x236046877304a2 0x4ec3b9821b03e1) (w 0x185430d847f02da 0x7c3d78583099e 0x26e016877b0472 0x1dcc04ec1390ef9)))))) (q (q (q (q (q (w 0x2de00c8275015b 0x8b42568af501dd 0x292c015816d04fa 0xcf419b85df05ea) (w 0x2682015c47d0a8a 0x1d2401585c90072 0x2da40a3814d0ec2 0x15143b980bf0282)) (q (w 0x1ebc2c1861508fa 0xcac00e402b803e 0xbdc5e785770326 0x12b41c1881507c6) (w 0x292c0b6827d045a 0x19e434d804505ea 0x160c35786150056 0x1dec05f81410b0e))) (q (q (w 0x151423e801f0f5e 0x23405b80190312 0x1c225401d805a 0x1c6419783831342) (w 0x15143de825512a6 0x1ec42c386b708fa 0x4e40a3876105a2 0x23405b8019005a)) (q (w 0x5b40f84007803a 0x186c2c1861504fa 0x2f6c003401d899e 0x1caa003c06b002e) (w 0x36ac04b81511b72 0x3462003c019000e 0x8e43f88019991a 0x1ed42c1861508da)))) (q (q (q (w 0x1f82015c02d000e 0x243413e4039867e 0x9fc0bb820103fa 0xaa201cc1030072) (w 0x2d6c3348045880e 0x349421480a50086 0xb416e8039070a 0x160c30a87b5037e)) (q (w 0x2fc267861b0caa 0x19c4cb80ff01e6 0x5c3b985870c32 0x8040fe890c8073) (w 0x5dc13e8b6f011b 0xe4168876704fe 0x265c4a8810300ce 0x1ebc3da846d017e))) (q (q (w 0x18643b9802b00da 0x19542c186150b0e 0x1c0168497099e 0xae3b987b5013a) (w 0x1ed401680f50ef9 0x1f4201cc02b0ee6 0x23204bc7ef0212 0x9fc0bb8d1900ce)) (q (w 0x185440b81031206 0x1df426786550b06 0x1dcc3da80070072 0x12c428402b8056) (w 0x1f7c02e841b0073 0x1d3c28d815b0116 0x1c3c00387e11132 0xe52025c7af0b02))))) (q (q (q (q (w 0x12342bf857b076a 0x2c457e86a90096 0x1bdc05580bf0176 0x8e407f81070b06) (w 0x147c0dd87c28097 0x1cc246857b1962 0x320c13e800f0c1e 0x1bdc30a81df0096)) (q (w 0x8e407f81030b06 0x1a941dc80008097 0x13442c883b5072a 0x12340d4857f0af6) (w 0x12c3ed87ef05da 0x1bdc36686150472 0x1c2c286dd0b06 0x607f8103020e))) (q (q (w 0x1f7c0ad85ab0f91 0x12e00388990e9e 0xcbc22084470a49 0x1b742c0870f09fe) (w 0x1ce00b851b0b0a 0xab40dd84d110dd 0x40c2c1861500e6 0x1ed43de80f301fe)) (q (w 0xffc203804b0f6e 0x1ebc05f80a50852 0x125c016800100da 0x1c236802b0f6a) (w 0x10ea000c01701e6 0x12e2c0870f1996 0x2bf405d806100f1 0x12e428d89550096)))) (q (q (q (w 0x41c00088171206 0x18642c086eb0f6a 0x6003846d0b0e 0x1ebc01686ed00d9) (w 0x1f3408487e08097 0x332c1e4806880c3 0x1a630586110c42 0x1a401f803d09fd)) (q (w 0x1bac35e851b12aa 0x1ce2c286dd0b02 0xb403e805d0071 0xcc43b40398156) (w 0x1bc42068409072e 0x1dc40ad80390fea 0x1f5c3ac86d700ee 0x77c3da86ed00e6))) (q (w 0x161c30c89970d6e 0x163c05880bb016a 0x1ebc0258061012e 0xac24b8001132e) (w 0x1c23685870c32 0x1c16888988003 0x67 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76171182126825446750773280),(3,15503728826),(5,16644571322),(9,981890284365815840),(10,886396504000112936418603008072),(11,223),(12,93700237342093039540494363),(13,864793395317973024),(14,71937580309146755731439638),(15,1761313),(17,626455695180450689506892840987),(18,8892195436918758449184),(19,111230473644551594700505136),(21,8855491103808745226299),(22,1581239),(23,1035949972367917177),(24,122058341539954),(25,1139516821079900187),(26,9335174024062784168050),(27,5111746610819134821233990375424032),(32,4206335084793312657414),(33,1360118426701742121),(34,772510855572578023888373841960),(35,999901933895573618),(36,1017931725836279922),(37,559615093566896714467257016346),(38,1139547609419579592),(39,13577312603838975025229),(40,136904768397426),(41,2957639),(42,864793390754570272),(43,916150893189927583728305856610),(44,34154552688026032680288262),(45,8634067138824708964486),(47,61481926848964032203193604000145227826),(48,76170813119898467512352794),(52,7139717699650020276741221847744518),(53,1974503),(54,8338914727845095194738),(55,1040437079521632288),(56,1925295),(57,309519165923816309825344782342),(58,1085496717980836020),(61,1117024664419754118),(63,1974318),(64,70730646814484620961644594),(70,279792282563706816537764642822),(72,136353804632096),(74,1974507),(76,1925351),(77,8892402606349908140065),(79,1058466873409683661),(80,1585403414450987040),(81,1414189110826254381),(82,986354844686352406),(83,1121525514999496818),(84,12886392984),(86,95664692748321),(87,4612230989719582015506),(89,1035946124077359225),(92,11437373171306787553299),(98,1441283826516353056),(99,1035946122064060530),(100,1139547611030405288),(102,1892398),(103,75263565060075782490292250),(106,131954280620064),(109,37783359595007339110342688),(110,136901748514951),(114,1540331134025130066),(115,869290393312124961),(117,5132063720829920506301818831323251),(123,224852074258438),(126,96768432128039),(128,986372988440338455),(130,36574249204355436173074464),(144,1925166),(145,119859250954267),(147,136901748514982),(148,986391134678147211),(151,138555109056627),(153,139103053766689),(154,14832279698),(155,626472924366164547869290889416),(161,130853696258094),(172,4442157224481518095933847078625312),(176,9187564043225508741272),(177,100061396860954),(178,74962256118053577792282656),(179,222104838832168),(180,238),(184,1139513522344288370),(185,13208413748962376736809),(194,93461777072167),(195,869292046606991393),(199,960732746783178471124440047654),(202,986336702744494102),(207,891425031574052344718489616454),(211,75264524664630714949877934),(212,13356005718149585920045),(213,2176963524518440288262),(214,623992510151619887963641053340),(215,1612345298024603689),(216,118211594469526),(225,1134969232866795552),(230,824256599686324359),(232,1139543212648317146),(233,9298276037809067155484),(240,777520040665255826518918438959),(244,11142342363015744405542),(247,869293695874343065),(262,999899734335611001),(268,179771359182854),(272,132502292406318),(282,307043890308155370335036063782),(288,130853696225326),(289,1288129554824822810),(292,120410953375858),(293,8634112156672665083962),(295,102816619585650),(296,12953444385),(297,8634112154473641828406),(298,16913219677),(299,950359589014364275),(313,37783396483986388001677345),(314,15704342561),(316,19646963250823611354791942),(319,91277847448039477437923375),(325,968374537145409671),(332,8782565635006407006921444038983686),(338,1139547610090717298),(339,6287829244992428595538186706436102),(363,138554573144282),(365,1292601818437910557),(368,175926222979120),(372,48384350355478),(373,445904196563525654),(386,999917328266371207),(387,136352327729185),(397,1711436585461702685),(399,8634076146574324023435),(401,160950038792278780001248165894),(403,563012082002829344),(404,623996741539576004203577925746),(408,7969961764346053001242),(410,105561236889632),(412,8191345281055344517259),(418,1630361895557636173),(423,131951059730464),(424,12952387617),(428,63229100089351),(433,132503030800431),(434,131951865233441),(440,4362534944),(447,37480722140570882396266543),(448,35737886392352),(452,136352328237088),(455,424),(457,7140264882144849811363715824631814),(460,846853145309220564801958363154),(462,118211795902578),(471,9187464955233519591538),(472,309521281802300122541683277873),(477,1117024659184517152),(484,1585329197415661585),(485,1121520566727778418),(486,9335052420824390131869),(487,562985689696935962),(494,100061464420384),(496,1499200),(503,7708211985079540732558256110395490),(505,16175194158),(508,981868283596857368),(526,136903761952921),(529,8634076146022420242579),(532,67103463356118930945212438),(534,75264155662188648540119154),(536,132504104632480),(538,1017933926738837618),(554,1288079524898250777),(565,37783101309053562094215200),(566,1581110),(568,8855491060922825105507),(569,70730646814484068185931814),(574,129208120270962),(575,11437499287489785290790),(578,193520221224992),(586,842271545871089778),(588,15436898419),(589,15705333875),(599,777444178356398158001060528134),(600,1572897),(602,71939646596776408078753966),(605,132506923524311),(606,128655746220065),(607,414381197859487773),(609,105565598990369),(615,432),(616,6287836686234260446678971253407754),(619,842266599142613106),(621,891425031574052344718489354278),(629,139104933027954),(633,119859653066785),(658,208915598770268),(667,2398310942604207112210),(670,76171182144862937690095820),(676,6174736416),(677,8338928240844812271730),(684,30790016974870),(685,12885295136),(697,14020088509201847705651),(704,413),(705,420),(706,416),(707,428),(708,124259646742642),(709,124259109585010),(711,2147696662),(717,986407080079966322),(719,8634076146022420430995),(720,12886179873),(721,921139219441970303187357696050),(723,67103500542410331765948531),(724,76473745654661923538010226),(726,8191340768108660023410),(728,14905478146905801613352),(734,10133700634),(735,175926222913568),(738,1017933926738862194),(739,5906235424),(741,1121520564580032626),(749,6899902034917157068915),(750,16443482227),(752,517972787932479526),(755,63779392733266),(757,1139547610090455154),(761,9298280541963685781680),(762,1099009712664731762),(763,8191327264458147045523),(764,8671014676764995158130),(765,986407080079450226),(766,100616656707630),(767,1099002568590942322),(769,6174670880),(770,213856219643910),(771,13651153631026661179442),(776,224851335921670),(778,3449143),(779,1099002566443196530),(780,3514655),(781,3547451),(782,139104932921458),(783,981890282352779328),(789,999919527894032538),(797,36270136028414079079350296),(798,220455571390504),(804,32038452888361113923944458),(806,17531121683048928624328710),(807,4612203994514123972650),(808,16980074664),(809,3481903),(810,3547439),(811,11437526296992653131814),(814,986406526230118514),(815,58827831918639),(816,3547447),(818,139104932790386),(828,9335174026812368273522),(831,3547457),(834,3219787),(837,222656742391880),(847,3318099),(849,1441220604597829680),(851,68725584363552),(853,864759304283488283),(854,343),(855,3514711),(858,517972787932512298),(859,3514715),(863,138554573144173),(864,9187397371002539376776),(865,37783101309053011197427729),(866,26391433527334),(870,3449191),(871,3481959),(878,3416427),(879,3481963),(880,132503030800430),(883,131954281152545),(886,63225878470682),(891,3449203),(895,986407080079573106),(897,8634062633022300176498),(899,85772108267608),(900,999917328870465671),(907,139103053766856),(910,13356577748428912345130),(912,409860005374984217),(913,579423041849184339849221587059),(916,1135041810433212531),(924,58830449360938),(929,6899902032168378056819),(930,981904029939548275),(933,117659959230487),(934,138548934803488),(942,63779392602162),(958,58827831894042),(968,8670956105778502656114),(975,11437499269896189689875),(980,1711504762094985308),(991,68727060914268),(992,8191345281056015335538),(993,517973337956999210),(995,139104932995288),(997,106114952929425),(1001,108203325485551235583762470),(1010,7261682063566002567025611843829807),(1013,105560699953184),(1021,8338914727844826472562),(1024,13208413754460270542886),(1027,136352328237113),(1028,4126125166683064173642484422395012804478689324),(1031,119311441690777),(1032,16980516897),(1034,47834259308566),(1035,1035947773545725979),(1036,138551351017505),(1037,1441218405574565920),(1041,1135043459901522009),(1044,172627285393419),(1046,265743717787500570),(1048,3547423),(1050,11142297321521979711530),(1054,126456722931745),(1069,3514721),(1077,707150362641645626),(1078,3210026233591258021926),(1081,3416445),(1109,6287707926264115781526423093952522),(1110,8486484158686758821927),(1111,6235720156976914792593),(1112,16040878255),(1113,1918659564040838266886),(1114,32340684347767820887670790),(1120,13208332681418425950255),(1125,1139543212648317098),(1131,9335052420824927125704),(1132,8191345281055680061587),(1141,68724845707293),(1143,138546586230899),(1153,1080983769819512859),(1154,8634112159971199967296),(1156,136903694131305),(1159,138555110105300),(1160,1139547611097555148),(1168,1121530462131003561),(1185,1441220604597829664),(1194,1657386792527913033),(1200,106114214789265),(1226,16175161566),(1227,1288077325875019802),(1228,13208413754460270772294),(1230,136904701575337),(1240,1121530463741853863),(1249,8191340772507713495179),(1250,1396163716999209010),(1260,106114214764689),(1261,68723839205408),(1274,963856092365529116),(1284,37783101318056363772248104),(1336,136903762043084),(1339,16107307089),(1357,1288059731944095769),(1364,819738705199775883),(1368,8191340768109532520602),(1386,824242854582960266),(1391,136905574113449),(1403,842273192118280246),(1406,224854087524358),(1409,1747432393037717551),(1411,1819489987075645487),(1412,102816485294234),(1429,9335052420824927109274),(1430,8191327264457341853834),(1434,8486502191235264069766),(1450,12886081569),(1456,13651113095330943262770),(1459,1071985919098724522),(1460,1179695),(1463,1080966175620202523),(1481,8634076146023963771018),(1484,138553096110173),(1490,67103352950441142543122578),(1492,788223404620783751),(1502,1414189110826254383),(1504,13355929156955920621615),(1510,136349643120727),(1511,136353804386393),(1512,106114617516192),(1515,14362542169),(1518,8597218688323234226386),(1535,111829881506892948957519927),(1538,106114214731921),(1545,562985691509047338),(1546,207175479537516550),(1547,138548935098401),(1551,13208386729564038815782),(1553,16175055023),(1556,842267148361449518),(1574,102816619585704),(1584,8670969634171383144587),(1601,11437499272096421175318),(1606,126456051392551),(1607,100617462005907),(1609,75264524642109965081100456),(1613,9150620988537844391975),(1618,1396163716999208998),(1626,16711065689),(1645,213858971246598),(1649,8892402629995449114800),(1654,106114684526745),(1656,1080995317913796655),(1662,213858702778378),(1664,544971292731113504),(1667,4362469408),(1672,13872496542763753201720),(1677,2176950012070290743302),(1682,27179474962),(1684,950361788171845811),(1687,234213022099636242),(1688,106114751733806),(1692,132503232192657),(1700,62126769430560),(1703,7261399777570449922909246547361830),(1704,292762566370123794),(1712,16643727447),(1719,106114953125934),(1722,16912711773),(1727,1121530462466654360),(1750,108203104088588605979025455),(1752,12886147105),(1754,106114952986769),(1759,10470162465),(1765,8855491099955487432747),(1773,10470228001),(1776,14631256091),(1796,9298212957725321977899),(1797,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569485 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd2c2a784d10029 0x140427d86030376 0x10fc187832f088e 0xe0c1da8b2b088a) (w 0x8e4246857f0af6 0x160c37b86cd0c2a 0x5600b85850dba 0x11741a2849f009d)) (q (w 0x1aa435c83c90732 0x1bac35e8afd182a 0x1b742c386af0b02 0x3fc08180f90b0a) (w 0xbac2554039820e 0x18540bd82fd04fa 0xe2027c5830d9a 0x2fc214804f0802))) (q (q (w 0xb400a806d0f5e 0x3cc07f81030baa 0xb445b74015802e 0x77c24b8033002a) (w 0xb440914015800e 0x7bc3a44015802a 0x1af40ef87b10726 0x1edc2c386b70b02)) (q (w 0x2ec058804b059e 0x544cb858f016a 0x11b42c386190002 0xac3da8007092e) (w 0x4128802a8003 0x200200ac0710003 0x160c366817b0022 0xce646827c8057)))) (q (q (q (w 0x160c30a82390031 0xb400380150ee6 0x23441a40198dda 0x1ecc3db8039855a) (w 0x40c08080670066 0x19542c1861501e6 0x203c3a4404b899e 0xffc2a48447013e)) (q (w 0x2c43d786ff0492 0x12c2c789970156 0xe2025c5870c32 0x22b409e827d00ce) (w 0x41c08188171206 0x19542c18615005a 0x1d2201cc007099e 0x1eea027c7b1019e))) (q (q (w 0x323402784a70996 0x160c36687b30f6e 0x2c403287af0082 0x163c4cb80b50176) (w 0xb400c804b0072 0x18643b9800109ee 0x11b400380150b0e 0x7410981868033)) (q (w 0x2fc2a3802d0ef6 0x1dec11c801f0f5e 0xaa201cc0e7005a 0x19a425381af0996) (w 0x2e41178d250082 0x1ecc646827d04f6 0x185401682dd0f6e 0x19403385830d9a))))) (q (q (q (q (w 0xe400a8773017e 0x1c00084f7029a 0x643bd801f0f5e 0x9cc3d74001805a) (w 0x308c0004015803e 0x8e432f4019802e 0x29433180448073 0x336c0d087af032a)) (q (w 0x9fc036822f04f6 0x1ecc6f08033191a 0x160c30a802d05ba 0x4f403384cf0caa) (w 0x125c3be80070072 0x642368773000e 0x5c00089950f6a 0x11601c87728033))) (q (q (w 0x42a1821b0039 0x1dec00f87af017e 0x1ed4022802d0032 0x76016877b0472) (w 0x6400e853f0135 0x94405640018002 0x6200ec0190f6a 0x6bc0d540458272)) (q (w 0x323405c827b0082 0x1b3430a802d0f66 0x2fc03380650b06 0xb43bd801f0f5e) (w 0x13dc1288773008a 0x640038001003a 0x86417f40018f1a 0x1e05f80bb016a)))) (q (q (q (w 0x19c11d82311169 0x662c1861504fa 0xec0bb8067054d 0x764188661027e) (w 0x28201dc2070d85 0xe942fb404184aa 0x23bc5b04045802e 0x17a025c7b30f76)) (q (w 0x34a4152405d802e 0x1b43d7405f8bd6 0x1de00b83fa80e3 0x111203cc0170881) (w 0x5c1fb407d802e 0x23600b87088117 0x152a04bc0170c55 0x5c2d6409b802e))) (q (q (w 0x28600b88d8813b 0x235a056c0171385 0x5c59640b7802e 0x30e00b8ba4817b) (w 0x2f72067c0171669 0x5c5c940d1802e 0x38600b8c6081bf 0xba071c0171561)) (q (w 0x5c18f402f802e 0x3a600b833881cf 0x1c8a076c0170609 0x5c21140f1802e) (w 0x3e600b859e81eb 0x169a018c0170061 0x5c1944107802e 0x42e00b83ee8213)))))) (q (q (q (q (q (w 0x6b2086c0170419 0x5c1e6410f802e 0x11e00b80468223 0x1dca00bc0170f81) (w 0x62c3b941138392 0x4760c087728237 0x1dca08fc1c70ee5 0x22c43b94123842a)) (q (w 0x4ae2ed8772824b 0x1dca096cba90ee5 0xa2c3b941398bea 0x5160ef8c928277) (w 0x3e20a4cbd10ee5 0x4a43b940f983be 0x52e0ef81a68253 0x1dca0a6c1df0969))) (q (q (w 0x4343b9414f82e2 0x54600f87ae821b 0x2a026c4e30099 0x43ce400b8002) (w 0x4843db8d4902ab 0x56e00084b082af 0x3c68d415782ae 0x1d72007c47f132e)) (q (w 0xbdc1c184a91212 0x9f405580770116 0x160c36684cf0cc2 0x402a878a82db) (w 0x402a815482df 0x194033832282e3 0x5e620d816c82eb 0x1e2a0abc09502ad)))) (q (q (q (w 0x130a012c001004a 0x784351417d8002 0x5fe33f86610c36 0x13620e804d0ba5) (w 0x5be00084c302dd 0x11209bc2f1026d 0x8c37640458836 0x55c00087a5120a)) (q (w 0x8e0b7800100aa 0x198426881030dd9 0x6a411c8151099e 0xe442bd85850dba) (w 0x160c37b848d0afe 0x17202ac1510472 0x13cc02a88190266 0x5f4246823917fe))) (q (q (w 0x5c40a884bd107a 0x55c2c186f70002 0x17623887da80ab 0x50a02ac0cd00a9) (w 0x276c60981f9036a 0x50e01c87a48267 0x55c02a80010f16 0x5bc6a4879682df)) (q (w 0x197c3f1417180aa 0x1540b882391a92 0x9d20b7c16f02ae 0x1e340ab82390cbe) (w 0x17a02ac16f00aa 0x9bc02fc5eb04ca 0x4940b4416f80aa 0x36a092c00b02de))))) (q (q (q (q (w 0x43c5800b0b76 0x1e5c0ab879500aa 0x1e2a0b8c1250f36 0x5c43cb80011a92) (w 0x4037417182fa 0x125c000879d00df 0x606005816f02ae 0xdfc17082710d89)) (q (w 0xd1c5de822f0f3a 0x19d430d86dd1782 0x160426785850e72 0x4940c08275037e) (w 0x1754005816f0916 0x4960b881570002 0xbec254416f8f7a 0x28242a887d902f6))) (q (q (w 0x36c2298649095e 0x186c193820b0762 0x276c2c186cd099e 0x19d44a18291051a) (w 0x564038417b8b02 0x40c0bd87e31206 0x9bc0b78943105a 0x2c2dd817100aa)) (q (w 0x160433a849702aa 0x1560aa806f02ae 0x1540aa81250385 0x8dc138853680df) (w 0x304c1b8822f00e3 0x5c403787ef1b96 0x55c02a8155024a 0x1be03f805582b6)))) (q (q (q (w 0x40e0dc81fb1069 0x26740268a7102c1 0x52c0a2814d0a6a 0x1872026c4dd0a82) (w 0x49626e804d0936 0x186c24680a31011 0x1bdc11c86cd099e 0x20a430241458b06)) (q (w 0x5e43d780c10172 0xe413e8751031e 0x186c330865502ee 0x2e61498239099e) (w 0x9bc24b802300bd 0x1bc092800b02ae 0x2c02a815704de 0x1bf4051863c8047))) (q (q (w 0x241413185a3035e 0x186c3d280810f46 0x160c37b86cd099e 0x28e0be802280df) (w 0x54426786611389 0x30605182390046 0x30403781451079 0x153400080a30472)) (q (w 0x2c2dd85d500aa 0x17c011815704ea 0x2c0ab826f092e 0x152011c05500d6) (w 0x106c0454025804a 0x2ac05887af0e8e 0x17e11c8c83138a 0x1a7c2c780ff0729))))))) (q (q (q (q (q (q (w 0x3c0b380b10e42 0xe0c02f81af0c76 0x165c2cc81a90afe 0x2043d189050f5a) (w 0x133c33088310f4a 0x16ec2c286dd0d9a 0x3e2c186f70472 0xdc409981450fc1)) (q (w 0x16ec2a6800f006e 0x2c012823907e6 0x40ab80550046 0xa341488d4e801f) (w 0x1e4c0bb810306e2 0x43ca878b0496 0x133c32a80550a9a 0x960ab85830d9a))) (q (q (w 0x1fa43ec80b902fd 0x3c01281430072 0x4267800b0b76 0x3e0ad81570046) (w 0x338a012c0230f79 0x139c03c82f506ae 0xffc3d485d3088e 0x26c08087af05d2)) (q (w 0x9bc000801300da 0x1541f9870f092e 0x3cc4ed81f9001e 0x160433a8943105a) (w 0x2c012878d02ae 0x7fc0ba400b82aa 0x38243f088350206 0x8c26786550fd2)))) (q (q (q (w 0x554005878d02ae 0x6fc038865e801f 0x250c146800b0f6a 0x55c2c08675001e) (w 0x425881550f1a 0x2c03580548017 0x3e17981368017 0x552005c00b0ef5)) (q (w 0x56c000800b0036 0x2e08682208003 0x2009c2ab0001 0xb2c000401b858a) (w 0x9600d83888047 0x6c01280230b41 0x1b7c246871c804b 0xde3da87b3071e))) (q (q (w 0xb0c0004039836a 0x1f4c0c2802680ab 0x1b3c2c086eb0996 0x1eec3db87b3071e) (w 0x48401280390f6a 0x1ef432787b2804b 0x6c3db81b5004f 0x37a01cc1210f6a)) (q (w 0x2c2415f812b04ae 0x2d4034405f8002 0x1d9a034c00d0ef6 0x1a44aa836f11d6) (w 0x1af4013803d0a36 0x1ef43db85810dd6 0x6c02f80f30b1e 0x1ed41a8803900aa))))) (q (q (q (q (w 0xb0400040398242 0x1b6164800080d3 0x2037c1130001 0x4640004071892a) (w 0x26e08b80008117 0x2051c1150001 0xae400040ab857a 0x30615f80008173)) (q (w 0x207fc24f0001 0xadc000410d823e 0x45615d80008227 0x208bc01310d5) (w 0x2bdc000409d813a 0x28605080008233 0x208fc4d70001 0x172c00040ad815a))) (q (q (w 0x4ae009864c824b 0x2099cc4d0001 0x185c00040e181c2 0x3a60748000826f) (w 0x207ac0f50001 0xc400040f981f2 0x4a609480008063 0x2093c1270001)) (q (w 0x12400041438e86 0x5163c880008093 0x20a5cb090001 0x30a4000414d829e) (w 0x37606e8000829f 0xa62088c1110001 0x194400041558026 0x6023800082af)))) (q (q (q (w 0x1ed2009c0130039 0x29c4490401d8242 0x1e423187170bca 0xa341c04047822a) (w 0x1e743bd855302ce 0x100c20086030d16 0x1ebc08383dd088e 0x1b40b5819b008e)) (q (w 0x1ce428e851f065e 0x1ecc0da848d0f86 0x484007801d0072 0x1eda007c7b7004a) (w 0x6d400e800f004e 0xcbc0888818801f 0x168441e86b50c9e 0x6d400786e704ea))) (q (q (w 0x1e72007c0390242 0x123439c803f00b2 0x3cc2c780b5001a 0x763bd87b300be) (w 0x15fa023c1d50ab5 0x2d4041808504a6 0xf4023812a80b3 0x343da801d008f)) (q (w 0x17c079858f00b2 0x160c37b80230b42 0x106c0768056803b 0x265c05887af0ea6) (w 0x743c2805d0012 0x1bdc26788310b1e 0x26c04580f30b06 0x7601185a100be)))))) (q (q (q (q (q (w 0x743da8047004d 0x3cc2c78059001a 0x362c186f700be 0x1e9c3f783cf0ed5) (w 0x17c07980a3001a 0x9401c800f003a 0x1234085400d8242 0x168441e88190146)) (q (w 0x7400686e704ea 0x1b7c0128039001e 0x4842c0838f0e1e 0x10d40558702801b) (w 0x2fc05287ba801f 0x3c00ec7af0ef6 0x48424b800d021a 0xe608985ea804f))) (q (q (w 0x1ed408584a30f65 0x1edc3de801102aa 0x3cc06f8383102a 0x160438780bf132e) (w 0xe3c36f84cf1062 0x43400787af0ef6 0x48401384970072 0x424004400f801a)) (q (w 0x201a013c2490ff6 0x1ecc3dd8d110036 0xd42c885810e0a 0xd624b87b70bfe) (w 0xe0c07283ff0cc9 0x742c382a50d5e 0x48424b80350f5e 0x1624073401d801a)))) (q (q (q (w 0x17fc12480270b72 0xc8436040358b8a 0x29c417a81310b36 0xc0698135021e) (w 0x1c0c32e8017012e 0xffc3a640478492 0x22c03885fb00af 0xd41e580470146)) (q (w 0x48424b87fb086a 0x9f201ac01d001a 0x17633080bf01fa 0x17e1168d6f0ef6) (w 0x1e60fc85bf0f39 0x1e243c180db0ef1 0x17c03c805d0f0a 0x1762dd80c1045a))) (q (q (w 0x17407981630f5d 0x133c2c086750f5e 0x7401a8091024a 0x340908497001e) (w 0x1014676876e801f 0x5ac0728d31179a 0x43406f80690706 0x51c3568151022a)) (q (w 0x3c258800f0242 0x1dbc00a8766803b 0x1540a38365182e 0xa542ac40158036) (w 0x30405f822d0f3a 0x5418385a10146 0x3c3bd8151003a 0x13b408e81b2803b))))) (q (q (q (q (w 0xcbc04e80e30012 0x146c1c786df09fe 0x1b9c05181230052 0x20642d08db116aa) (w 0x4340b580390292 0x49413a8141036a 0x3a420e80ee806b 0x4b4223807101ae)) (q (w 0x47c0b587bf0052 0x28c01188190182 0x16846d88b550dce 0x74092803506a2) (w 0x3c0a0801f04ea 0x360908497001a 0x8b42bf848d0f65 0x3c406f813b0706))) (q (q (w 0x1bdc03d8005021a 0x16f4140400f8b06 0x1ed400780f30156 0x484018807b0236) (w 0x2f3c1a7400f801a 0x1ec09d81cd025a 0x1ed418d8822803b 0x740ab81d30e9a)) (q (w 0x1edc060813b0146 0x7603d85810e1e 0x1eec07880b30511 0x1408d801d0172) (w 0x3c018807b0006 0x49a007c121001a 0x9b44d8401d8bfa 0x3740a7816b191e)))) (q (q (q (w 0x7e006800f003a 0x4a404d80dd0011 0x34007801f0182 0x34007801d0266) (w 0x1fc006802d0962 0x2f43a2808c801b 0x3e00282410042 0x163c01f80b51829)) (q (w 0xac35583c9085e 0x1de43d087a30c3e 0x161c35b85810d7a 0x1d6c08c84be803f) (w 0x8c00f881b0efe 0x6c267867f0baa 0x7e3dd800d0f6e 0x4e2010c01b0962))) (q (q (w 0xe740b48113121e 0x1ebc024814f0212 0x1af424b80250082 0x34010806f0b02) (w 0x1a40a4816a804b 0x94014c1410962 0x180c6028a76804b 0x1545cc816b0776)) (q (w 0x940a58021001a 0x863dd877b066a 0x1546df87cb1bb5 0x9401084b10296) (w 0x2d403987bc8043 0x1843da858f0176 0x7c3bd80410f5e 0x4842c086bd0f6e)))))))) (q (q (q (q (q (q (q (w 0x7e01080f3001a 0x7c3bd80150961 0x7e0118760802b 0x7a010c7b101f6) (w 0x1d2420d8331089e 0x7c058877a803f 0x20c4010813f0f62 0x84121401f899e)) (q (w 0x133c418801f0f5e 0x67a00ac00d002a 0x7e67e80070da6 0x3400a812105ad) (w 0x6c200ac07f0052 0x8605980770e8a 0x1e743d78d610209 0x12344cc82f70042))) (q (q (w 0x1edc1c786cf005a 0x1eec3d9807b000a 0xb425887b50f62 0x1ebc20281048043) (w 0x4ca011c7b10f3a 0xfcc09d800f0dc2 0xb401780230006 0x843dd800b16aa)) (q (w 0x48400a802d001a 0x162c0a6890e8007 0x125c00180ff026e 0x322001c0150242) (w 0x48400682d7003a 0x179a001c0150006 0x12341c686a7196a 0x1ecc3da87af0f7a)))) (q (q (q (w 0x33403f80028017 0x376c6ba83ba8007 0x5ac5b48c0500aa 0xfe2006c01b0006) (w 0xba42c789f5080e 0x30144b0874b0282 0x1742007c7af13b2 0x5603e872900ae)) (q (w 0x34200ec3ff0e0d 0x742e885d30e52 0x142c00a800f1732 0x30144b0814102d2) (w 0xc0b58b6913b2 0x6c01b800d0036 0x57c4574015836a 0x2842ee8d7e803b))) (q (q (w 0x33c5b4801d001e 0x1412b808f0126 0x340a180c102d6 0x7a2002c003002a) (w 0x361c78653191a 0x3e118828d04ed 0x1400ac0d50005 0x10c69285b0803b)) (q (w 0x5dc1c786530d8a 0x840da80c08043 0x9f4116823b0462 0x18543d18177194a) (w 0x5440a980bf0b06 0x7437380030ef6 0x7604a8005800a 0x22d411885950101))))) (q (q (q (q (w 0x8d400c80590176 0x1f940bb84d30bc2 0x1e8c3d587790f4a 0x160c37b838f0d9e) (w 0x8e0f28d008043 0x3492012c0031936 0x1f9c58386570476 0xae11a85e08053)) (q (w 0xe3c32988350052 0xa62c18615001e 0xa601481e31a0d 0x195c680823b1aa1) (w 0x9400780290fbe 0xc2c186150baa 0x175400e80210ef6 0x2442010c0030036))) (q (q (w 0x33f4369402580ea 0x66c00c81c109b6 0x5dc460816b046a 0x1e8c3bc87a5120a) (w 0xe3c36785d50a9a 0x5dc01587b48033 0x123408188088053 0xa40f187b50702)) (q (w 0x1b3c32985bb0a9a 0x1ecc2c186f7071e 0x9400c877b0baa 0xc00d80210b76) (w 0x340200cc0050932 0x1e74403800f1156 0x3e03285830c2a 0x86118828f04ed)))) (q (q (q (w 0x1f0c36281db1a5d 0x123411d8173116a 0x8403387b50096 0x1bdc30a838f0d9e) (w 0x1eec00181770b06 0xfc45940218f66 0x1f0c39c83590a46 0x9400888b4804b)) (q (w 0x74010877a8023 0x29c40b640298032 0x5dc13e80bf0f5e 0xbe00185830c2a) (w 0xc5417f81a51949 0x5dc46084a709b6 0x6bc45a8024806b 0x9ec13e808704ba))) (q (q (w 0x178418a801f0b1e 0x1ed43de848d1b5a 0x15340bb806700ca 0x18541c786cf0b76) (w 0x743d980030b06 0x1dec00280290032 0x50421884b08033 0x1a4002c019000a)) (q (w 0x760da814a8033 0x6d43db800d0f39 0x6400180050296 0x1e18a8006801b) (w 0x1eb200fc1770d89 0x1b6c2df80350ae6 0xbc11d86110d26 0x6d42888b670a32)))))) (q (q (q (q (q (w 0x1c3c33a8499003e 0x18541c786cf0b02 0xc03280670b06 0x8ec01940258b76) (w 0x2c1c5818d2519fa 0x1412d80250f3a 0x64006853f0a9a 0x1ecc03285830c2a)) (q (w 0x2d43cf40258006 0x9400787ba8053 0xc3d981770032 0x7600e801e8033) (w 0x1dec002806d0031 0x1a42df87a48033 0x1a4c36d8035091a 0x153401480670c22))) (q (q (w 0x7c01e85bb02ee 0x1b3c2c08675000a 0x1ecc2c18615071e 0x3400c80210006) (w 0x19413c879c8033 0x185412d802900ce 0x6403481770b06 0x1b400187b3000a)) (q (w 0x20f200cc77b000a 0x1dec0018069003a 0x1eb200ec0050032 0x241423987a50022) (w 0x329401482df0342 0x18540a8883d02ee 0x25403480030b06 0x1dec002825b003a)))) (q (q (q (w 0x3400c88110032 0x1cbc3e58748800b 0x18c2c780690162 0x1dec001800501e6) (w 0x34062879c801b 0xc04a85810cea 0x4608a88ca801b 0x1ed46d680070bc1)) (q (w 0xe3c36787b302ee 0x3cc00680650b1e 0x163bd8003000a 0x1e743dd8023001d) (w 0x140018015009a 0x2643bd801b0936 0x1a46da4007800a 0x3dc70588ea801b))) (q (q (w 0x1d243b0874d1536 0x1e74006815f02ba 0x19c3db87bd1a92 0x161c30c800716d2) (w 0x1dec002806b0006 0x1faa003c3e1000b 0x1edc0028003005a 0x566788168801f)) (q (w 0x15b200cc06b001d 0x13a411185cf0bc6 0x1cbc1b4806d02d6 0x1f1c1ff80630b8e) (w 0xbfa00ec003001e 0x307c26d831500a6 0x123403381e50bc2 0x7e2c186cd03fe))))) (q (q (q (q (w 0x148419986850da9 0x7943e1873909b6 0xf44005806503c6 0x1b3468381ff003e) (w 0x1ed43de8583091a 0x16ec2a683e10f66 0xc00c801d012a 0x181a002c00f000a)) (q (w 0x163c0578089010e 0x1d72005c5830dee 0x2c0578083010a 0x3ac1b181568017) (w 0x14fc3de801103a2 0x6424c8005001e 0x794015400f8006 0x1ecc3da8d0703c6))) (q (q (w 0x1c00c8003001e 0x1eec097800a801f 0x14003800f0baa 0x1a40b540058006) (w 0x5040068b68800f 0x12005c003000a 0x32002c00b0962 0x1546df400b8282)) (q (w 0x54001400b8016 0x460028030801f 0x5600181650f39 0x197438180f51551) (w 0x7600880a88033 0x5ac17784e50bf1 0x11f409285450a7a 0x6e00d801c803f)))) (q (q (q (w 0x1426780130f65 0x8604c80138006 0xb43bd87490162 0x2c40094023803a) (w 0xffc16d40258e92 0x28c061813f0ec2 0x6407c824901e6 0x7401680050006)) (q (w 0x6600d87bd0046 0x115431988730a49 0x1cbc006815d0ec2 0xc3d882550076) (w 0x2f5c0ca400d8f7a 0x7400680190f5e 0x8c00d87b50162 0x8c00d86bf0f6e))) (q (q (w 0x1dec3a481690a82 0x1dec012801d005a 0x74005801d005a 0x11407080088017) (w 0x1400583af0492 0x66646886c801b 0x343d780bf0041 0x456a400d8ef6)) (q (w 0x2c07f8285028a 0x3600680050003 0x92407085fb0011 0x216c242401b800a) (w 0x6c417b88c10da2 0x9c004848b0196 0xcdc04f80b7088e 0x6c1ff880f0832))))))) (q (q (q (q (w 0x92406380e10f66 0xc006800b000a 0x201c00c40098132 0x1ebc001879d040a) (w 0x3404c80090f6e 0x2fc00940098ef6 0x2425d800d8f5e 0x14000877b0132)) (q (w 0x106c4ce80a68003 0x7c002847d0016 0x2600080050cf2 0x364009813d009d) (w 0x1dec009c00b000a 0x64006877a8033 0x4400a80090002 0x5aa000c4b1012a))) (q (q (w 0x1b4004c4eb15be 0x10b400b4015800a 0x16a200bc0a3000a 0x2c1528665083e) (w 0x11ac3de4019800a 0xc3db87b51aea 0x341a00dc06b002a 0x133c033815503ca)) (q (w 0x28c0808003000a 0x6c00b87af000a 0x2b41aa8474802f 0x11421a807100b6) (w 0xf2c00583af0492 0x5c007401b800a 0x6c08b8046801f 0x109c00583af008a)))) (q (q (q (w 0x3400284970796 0x5c24b800f0032 0x17ca007c0010f3a 0x1426e80511a72) (w 0x3e007877a802f 0x1ef412a846b0f69 0x400a80030f6e 0x2200ac00f0f3a)) (q (w 0x1600284dd00a2 0x54002801716d1 0x4c000c0010006 0x1dec000800d001e) (w 0x19d440d87ba8003 0x1dec000879d0b02 0x1a000c4b10022 0x2da40058001180a))) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h31 h39 h48 h55 h59 h61 h79 h86 h92 h94 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2569485 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1189,(R u48 Z2224 48),(R u63 Z3273 63)⟩,⟨(R u1 Z408 1),(R (R Z1388 u92 92) u95 95),(R u48 Z2453 48),Z3620⟩,⟨(R u15 Z631 15),(R (R Z1769 u33 33) u39 39),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z949,(R (R Z2062 u103 103) u112 112),Z2946,Z4044⟩⟩,⟨⟨(R u65 Z130 65),Z1226,(R Z2270 u112 112),Z3385⟩,⟨Z492,Z1412,Z2598,Z3697⟩,⟨Z671,(R u98 Z1829 98),Z2761,Z3886⟩,⟨(R u18 Z981 18),Z2097,(R Z2990 u50 50),Z4069⟩⟩,⟨⟨(R u1 Z211 1),(R Z1260 u17 17),(R Z2326 u125 125),Z3495⟩,⟨Z532,(R u94 Z1527 94),(R Z2642 u123 123),Z3760⟩,⟨Z777,(R (R Z1901 u97 97) u103 103),(R u127 Z2837 127),Z3918⟩,⟨Z1039,(R u98 Z2151 98),Z3091,Z4118⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R u18 Z1302 18),Z2362,Z3579⟩,⟨Z598,(R (R Z1628 u30 30) u31 31),Z2680,Z3809⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1948 98),Z2897,(R (R Z3949 u39 39) u103 103)⟩,⟨Z1130,Z2197,Z3220,Z4157⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1196,(R u48 Z2235 48),Z3319⟩,⟨(R u1 Z424 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 (R Z2460 u47 47) 48),Z3637⟩,⟨Z637,(R (R Z1794 u97 97) u103 103),Z2739,Z3861⟩,⟨Z953,Z2070,(R (R Z2959 u123 123) u125 125),Z4049⟩⟩,⟨⟨Z184,(R Z1230 u86 86),Z2283,Z3446⟩,⟨(R Z510 u66 66),Z1420,(R (R Z2619 u55 55) u59 59),Z3706⟩,⟨(R u94 Z703 94),(R u98 Z1840 98),Z2769,Z3901⟩,⟨(R u82 Z999 82),Z2109,Z2995,Z4076⟩⟩,⟨⟨(R u65 Z227 65),Z1268,(R u48 Z2330 48),Z3521⟩,⟨Z546,(R u94 Z1533 94),Z2647,Z3773⟩,⟨(R u15 Z782 15),(R u34 Z1916 34),(R u127 Z2850 127),(R (R Z3928 u39 39) u103 103)⟩,⟨Z1064,(R u98 Z2160 98),(R Z3096 u59 59),Z4122⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u82 Z1323 82),Z2374,Z3586⟩,⟨Z613,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2691,Z3823⟩,⟨(R u82 Z907 82),Z2011,(R Z2909 u128 128),Z3956⟩,⟨(R (R Z1151 u31 31) u55 55),Z2203,(R (R Z3224 u125 125) u128 128),Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1202,(R u48 Z2242 48),Z3327⟩,⟨(R u65 Z443 65),Z1399,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3644⟩,⟨Z652,(R u34 Z1800 34),(R Z2748 u125 125),Z3874⟩,⟨Z963,Z2080,Z2965,Z4055⟩⟩,⟨⟨(R Z189 u66 66),Z1239,(R (R Z2302 u47 47) u61 61),Z3460⟩,⟨(R u15 Z518 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2624,Z3724⟩,⟨(R u94 Z713 94),Z1872,Z2782,Z3907⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3004,(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨(R Z244 u71 71),Z1277,Z2339,Z3536⟩,⟨Z558,(R u94 Z1542 94),Z2655,Z3791⟩,⟨(R u48 (R u15 Z786 15) 48),(R u34 Z1924 34),Z2872,Z3935⟩,⟨(R (R Z1072 u81 81) u86 86),Z2170,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4129⟩⟩,⟨⟨Z395,Z1343,(R Z2378 u112 112),Z3596⟩,⟨(R Z617 u92 92),(R u98 Z1736 98),(R Z2696 u114 114),Z3831⟩,⟨Z924,(R u48 Z2029 48),Z2920,Z3960⟩,⟨(R Z1177 u95 95),Z2211,(R u63 Z3265 63),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1216,Z2258,Z3337⟩,⟨(R u65 Z450 65),Z1404,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3666⟩,⟨Z664,(R u34 Z1811 34),Z2753,Z3882⟩,⟨(R Z969 u81 81),(R Z2089 u33 33),Z2972,Z4063⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1248,Z2315,Z3488⟩,⟨Z528,(R u94 Z1479 94),Z2633,Z3749⟩,⟨(R u15 (R u7 Z726 7) 15),Z1887,(R (R Z2802 u86 86) u114 114),Z3914⟩,⟨Z1027,(R u34 Z2134 34),(R Z3017 u114 114),(R (R Z4111 u39 39) u103 103)⟩⟩,⟨⟨Z288,(R Z1286 u81 81),(R u48 Z2344 48),Z3559⟩,⟨Z565,(R u94 (R Z1551 u86 86) 94),(R Z2671 u50 50),Z3799⟩,⟨Z814,(R u98 Z1938 98),(R Z2881 u55 55),Z3939⟩,⟨(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),(R Z3198 u61 61),Z4153⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1364 u31 31) u59 59),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3616⟩,⟨(R u15 Z621 15),Z1754,Z2706,Z3840⟩,⟨Z936,Z2056,(R (R Z2933 u59 59) u61 61),Z4035⟩,⟨Z1182,(R Z2220 u123 123),(R u63 Z3269 63),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1190,(R u48 Z2228 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u1 Z420 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 (R Z2456 u47 47) 48),Z3632⟩,⟨(R u15 Z632 15),Z1780,Z2729,Z3854⟩,⟨Z950,Z2064,Z2947,Z4045⟩⟩,⟨⟨(R Z139 u71 71),Z1227,(R Z2271 u112 112),Z3412⟩,⟨Z497,Z1413,Z2610,Z3701⟩,⟨(R Z694 u30 30),(R u98 Z1836 98),Z2762,Z3895⟩,⟨(R u18 Z983 18),Z2102,(R Z2991 u50 50),Z4073⟩⟩,⟨⟨(R u1 Z212 1),Z1262,(R Z2327 u125 125),Z3496⟩,⟨Z536,(R u94 Z1529 94),(R Z2644 u123 123),Z3762⟩,⟨(R u15 Z778 15),(R u34 Z1906 34),(R u127 Z2841 127),Z3923⟩,⟨(R Z1044 u17 17),(R u98 Z2152 98),(R Z3092 u59 59),Z4119⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u18 Z1303 18),Z2363,Z3581⟩,⟨Z600,(R (R Z1629 u30 30) u31 31),Z2681,Z3810⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1949 98),(R Z2906 u128 128),Z3950⟩,⟨(R u7 Z1132 7),Z2198,(R u94 Z3221 94),Z4158⟩⟩⟩,⟨⟨⟨Z88,Z1197,(R u48 Z2236 48),Z3321⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),Z2488,Z3639⟩,⟨Z643,(R (R Z1795 u97 97) u103 103),Z2742,Z3866⟩,⟨Z960,Z2074,(R (R Z2960 u123 123) u125 125),Z4050⟩⟩,⟨⟨Z185,(R Z1234 u86 86),(R (R Z2297 u47 47) u61 61),Z3451⟩,⟨Z512,Z1447,(R (R Z2620 u55 55) u59 59),Z3716⟩,⟨(R u94 Z707 94),(R u98 Z1841 98),(R Z2776 u50 50),Z3902⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z2997,Z4077⟩⟩,⟨⟨(R u65 Z237 65),Z1271,(R u48 Z2331 48),Z3522⟩,⟨Z547,(R u94 Z1536 94),Z2652,Z3774⟩,⟨(R u15 Z783 15),(R u34 Z1917 34),(R Z2855 u103 103),Z3929⟩,⟨Z1065,(R u98 Z2161 98),Z3111,Z4123⟩⟩,⟨⟨Z353,(R u94 (R u82 Z1331 82) 94),Z2375,Z3589⟩,⟨(R Z614 u92 92),(R u34 Z1719 34),Z2692,Z3826⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u114 114),(R u48 Z2025 48),(R Z2910 u128 128),Z3957⟩,⟨Z1156,Z2205,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1213,Z2252,Z3328⟩,⟨(R u65 Z446 65),Z1400,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3651⟩,⟨Z653,(R u34 Z1801 34),(R Z2750 u125 125),Z3875⟩,⟨(R Z964 u81 81),Z2083,Z2966,Z4059⟩⟩,⟨⟨(R Z190 u66 66),Z1242,Z2303,Z3462⟩,⟨(R u15 Z519 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2626,Z3733⟩,⟨(R u94 Z714 94),(R (R Z1874 u33 33) u39 39),Z2787,Z3908⟩,⟨(R Z1021 u92 92),(R u34 Z2122 34),Z3007,(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨Z275,Z1280,(R u48 Z2341 48),Z3540⟩,⟨(R Z559 u79 79),(R u94 Z1545 94),Z2656,Z3793⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1932 98),Z2875,Z3936⟩,⟨(R (R Z1074 u81 81) u86 86),Z2172,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4130⟩⟩,⟨⟨Z396,Z1344,(R Z2379 u112 112),Z3613⟩,⟨Z618,(R u98 Z1739 98),(R Z2697 u114 114),Z3832⟩,⟨Z926,(R u48 Z2031 48),Z2921,(R (R Z4022 u39 39) u103 103)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2214,(R u63 Z3266 63),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1217,Z2259,Z3339⟩,⟨(R u65 Z452 65),Z1406,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3670⟩,⟨(R Z665 u79 79),(R u98 Z1826 98),Z2755,Z3883⟩,⟨Z970,Z2091,Z2977,Z4064⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1251,(R Z2323 u125 125),Z3489⟩,⟨(R u15 Z529 15),(R u94 Z1481 94),Z2636,Z3756⟩,⟨(R u15 (R u7 Z729 7) 15),Z1888,(R (R Z2804 u86 86) u114 114),Z3915⟩,⟨Z1032,(R u34 Z2137 34),Z3071,(R (R Z4112 u39 39) u103 103)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1288,(R u48 Z2345 48),Z3560⟩,⟨Z593,(R u94 (R Z1552 u86 86) 94),(R Z2673 u50 50),Z3800⟩,⟨Z815,(R u98 Z1942 98),(R Z2883 u55 55),Z3944⟩,⟨(R u18 Z1089 18),(R (R Z2193 u47 47) u59 59),(R (R Z3199 u30 30) u61 61),Z4154⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1366 u31 31) u59 59),(R u48 Z2446 48),Z3617⟩,⟨(R u15 Z622 15),Z1756,(R (R Z2721 u55 55) u61 61),Z3842⟩,⟨Z937,(R (R Z2058 u103 103) u112 112),(R (R Z2934 u59 59) u61 61),(R (R Z4038 u39 39) u103 103)⟩,⟨Z1184,(R Z2221 u123 123),(R u63 (R u48 Z3270 48) 63),Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1191,(R u48 Z2229 48),Z3317⟩,⟨(R u1 Z421 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 (R Z2458 u47 47) 48),Z3633⟩,⟨(R u15 Z633 15),Z1781,Z2732,Z3858⟩,⟨Z951,Z2065,Z2948,Z4046⟩⟩,⟨⟨Z172,Z1228,(R Z2275 u112 112),Z3422⟩,⟨Z498,Z1415,(R (R Z2615 u55 55) u59 59),Z3703⟩,⟨(R Z695 u30 30),(R u98 Z1837 98),Z2767,Z3896⟩,⟨(R u18 Z985 18),Z2103,Z2992,Z4074⟩⟩,⟨⟨(R u65 Z225 65),Z1264,(R Z2328 u125 125),Z3500⟩,⟨Z541,(R u94 Z1530 94),(R Z2645 u123 123),Z3763⟩,⟨(R u15 Z780 15),(R u34 Z1910 34),(R u127 Z2843 127),Z3924⟩,⟨(R Z1046 u17 17),(R u98 Z2154 98),(R Z3093 u59 59),Z4120⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R u94 (R u82 Z1319 82) 94),Z2364,Z3582⟩,⟨Z609,(R (R Z1630 u30 30) u31 31),Z2682,Z3813⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1950 98),(R Z2907 u128 128),Z3951⟩,⟨(R u7 Z1135 7),Z2200,(R u94 Z3222 94),Z4159⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1199,(R u48 Z2240 48),Z3323⟩,⟨(R u65 Z434 65),Z1395,Z2499,Z3641⟩,⟨Z650,(R (R Z1798 u97 97) u103 103),Z2745,Z3868⟩,⟨Z961,Z2076,(R (R Z2961 u123 123) u125 125),(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨Z186,Z1235,(R (R Z2299 u47 47) u61 61),Z3452⟩,⟨(R u15 Z513 15),Z1464,Z2621,Z3719⟩,⟨(R u94 Z709 94),Z1850,(R Z2779 u50 50),Z3903⟩,⟨(R u82 Z1008 82),(R Z2114 u97 97),Z2998,Z4078⟩⟩,⟨⟨(R u65 Z238 65),Z1273,(R u48 Z2332 48),Z3524⟩,⟨Z548,(R u94 Z1538 94),Z2653,Z3787⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 Z1918 34),Z2859,Z3930⟩,⟨Z1069,(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128),Z4127⟩⟩,⟨⟨(R u7 Z363 7),(R u94 (R u82 Z1332 82) 94),(R Z2376 u112 112),Z3591⟩,⟨(R Z615 u92 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3829⟩,⟨Z917,(R u48 Z2026 48),(R Z2911 u128 128),Z3958⟩,⟨Z1162,Z2207,(R u127 Z3260 127),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1214,Z2253,Z3333⟩,⟨(R u65 Z447 65),Z1401,Z2525,Z3663⟩,⟨Z654,(R u34 Z1802 34),(R Z2751 u125 125),Z3880⟩,⟨(R Z966 u81 81),(R Z2086 u33 33),Z2969,Z4060⟩⟩,⟨⟨(R Z191 u66 66),Z1245,Z2307,Z3465⟩,⟨(R u15 Z524 15),(R (R Z1473 u31 31) u61 61),Z2627,Z3735⟩,⟨(R u94 Z716 94),(R (R Z1875 u33 33) u39 39),Z2793,Z3912⟩,⟨Z1023,(R u34 Z2125 34),(R Z3015 u114 114),(R (R Z4109 u39 39) u103 103)⟩⟩,⟨⟨Z277,(R Z1282 u81 81),(R u48 Z2342 48),Z3543⟩,⟨(R Z560 u79 79),(R u94 (R Z1547 u86 86) 94),Z2664,Z3794⟩,⟨(R u48 Z793 48),(R u98 Z1936 98),Z2878,Z3937⟩,⟨(R u18 Z1077 18),Z2174,Z3177,Z4131⟩⟩,⟨⟨(R Z400 u71 71),Z1349,(R Z2381 u112 112),Z3614⟩,⟨(R u15 Z619 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3835⟩,⟨Z934,(R Z2034 u39 39),Z2922,Z4033⟩,⟨(R (R Z1180 u71 71) u95 95),(R Z2217 u123 123),(R u63 (R u48 Z3267 48) 63),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1218,Z2265,Z3341⟩,⟨(R Z483 u2 2),Z1407,Z2594,Z3690⟩,⟨(R Z667 u79 79),(R u98 Z1827 98),Z2756,Z3884⟩,⟨(R u18 Z972 18),Z2093,Z2978,(R (R Z4067 u39 39) u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1256 u17 17),Z2324,Z3491⟩,⟨(R u15 Z530 15),Z1490,Z2639,Z3758⟩,⟨(R u15 (R u7 Z735 7) 15),Z1898,(R (R Z2805 u86 86) u114 114),Z3916⟩,⟨Z1037,(R u98 Z2145 98),Z3085,(R (R Z4113 u39 39) u103 103)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u18 Z1290 18),Z2354,Z3572⟩,⟨Z595,Z1606,Z2678,Z3803⟩,⟨Z817,(R u98 Z1943 98),(R Z2884 u55 55),Z3945⟩,⟨(R u18 Z1095 18),(R (R Z2195 u47 47) u59 59),(R (R Z3200 u30 30) u61 61),Z4155⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1367 u31 31) u59 59),(R u48 Z2448 48),Z3618⟩,⟨Z628,Z1766,(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨(R Z940 u17 17),(R (R Z2059 u103 103) u112 112),(R (R Z2935 u59 59) u61 61),Z4039⟩,⟨Z1186,(R Z2222 u123 123),(R u63 Z3271 63),Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1192,(R u48 Z2230 48),Z3318⟩,⟨(R u1 Z423 1),(R (R Z1391 u92 92) u123 123),(R u48 (R Z2459 u47 47) 48),Z3635⟩,⟨(R u15 Z634 15),Z1792,Z2733,Z3860⟩,⟨Z952,Z2067,Z2958,Z4048⟩⟩,⟨⟨Z175,(R Z1229 u86 86),Z2276,Z3445⟩,⟨(R Z509 u66 66),Z1418,(R (R Z2616 u55 55) u59 59),Z3704⟩,⟨(R u94 Z700 94),(R u98 Z1839 98),Z2768,Z3900⟩,⟨(R u82 Z997 82),Z2106,Z2994,Z4075⟩⟩,⟨⟨(R u65 Z226 65),Z1265,Z2329,Z3505⟩,⟨Z542,(R u94 Z1532 94),(R Z2646 u123 123),Z3764⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z1911 34),(R u127 Z2847 127),Z3925⟩,⟨Z1063,(R u98 Z2157 98),(R Z3094 u59 59),Z4121⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u82 Z1322 82),Z2365,Z3585⟩,⟨(R Z612 u92 92),(R Z1631 u31 31),Z2690,Z3817⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1955,Z2908,Z3955⟩,⟨(R u7 Z1141 7),Z2201,(R u94 Z3223 94),Z4160⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1200,(R u48 Z2241 48),Z3325⟩,⟨(R u65 Z440 65),Z1398,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3642⟩,⟨Z651,Z1799,(R Z2747 u125 125),Z3873⟩,⟨Z962,Z2077,(R (R Z2964 u123 123) u125 125),Z4054⟩⟩,⟨⟨Z187,Z1236,(R (R Z2300 u47 47) u61 61),Z3456⟩,⟨(R u15 Z517 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2623,Z3722⟩,⟨Z710,Z1852,Z2781,(R (R Z3906 u39 39) u103 103)⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),Z3003,(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1274,(R u48 Z2333 48),Z3525⟩,⟨Z554,(R u94 Z1539 94),Z2654,Z3789⟩,⟨(R u15 Z785 15),(R u34 Z1922 34),Z2871,Z3934⟩,⟨(R (R Z1070 u81 81) u86 86),Z2166,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4128⟩⟩,⟨⟨Z391,Z1341,(R Z2377 u112 112),Z3595⟩,⟨(R Z616 u92 92),(R u98 Z1735 98),(R Z2695 u114 114),Z3830⟩,⟨Z922,(R u48 Z2028 48),Z2912,Z3959⟩,⟨(R (R Z1176 u71 71) u95 95),Z2209,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1215,Z2257,Z3335⟩,⟨(R u65 Z449 65),Z1403,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3665⟩,⟨Z663,(R u34 Z1810 34),(R Z2752 u125 125),Z3881⟩,⟨(R Z967 u81 81),(R Z2088 u33 33),Z2971,Z4061⟩⟩,⟨⟨Z194,Z1247,Z2311,Z3467⟩,⟨(R u15 Z525 15),(R u94 Z1478 94),Z2630,Z3739⟩,⟨Z719,Z1886,(R (R Z2801 u86 86) u114 114),Z3913⟩,⟨Z1025,(R u34 Z2132 34),(R Z3016 u114 114),(R (R Z4110 u39 39) u103 103)⟩⟩,⟨⟨Z282,(R Z1285 u81 81),(R u48 Z2343 48),Z3553⟩,⟨(R Z564 u79 79),(R u94 (R Z1548 u86 86) 94),Z2665,Z3795⟩,⟨(R u48 Z796 48),(R u98 Z1937 98),(R Z2880 u55 55),Z3938⟩,⟨(R u18 Z1083 18),Z2185,Z3194,Z4132⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1363 u31 31) u59 59),(R u127 Z2420 127),Z3615⟩,⟨(R u15 Z620 15),Z1746,Z2700,Z3837⟩,⟨Z935,Z2053,Z2932,Z4034⟩,⟨(R (R Z1181 u71 71) u95 95),(R Z2219 u123 123),(R u63 Z3268 63),(R (R Z1181 u71 71) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1225,Z2269,Z3382⟩,⟨Z486,Z1411,Z2597,Z3692⟩,⟨(R Z668 u79 79),(R u98 Z1828 98),Z2757,Z3885⟩,⟨(R u18 Z974 18),Z2096,(R Z2989 u50 50),Z4068⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1259 u17 17),(R Z2325 u125 125),Z3493⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3759⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1900 u97 97) u103 103),(R u127 Z2834 127),Z3917⟩,⟨Z1038,(R u98 Z2148 98),Z3087,Z4114⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R u18 Z1297 18),Z2361,Z3575⟩,⟨Z596,Z1623,Z2679,Z3806⟩,⟨Z820,(R u98 Z1944 98),Z2888,Z3946⟩,⟨Z1129,(R (R Z2196 u47 47) u59 59),(R (R Z3201 u30 30) u61 61),Z4156⟩⟩,⟨⟨Z405,Z1381,(R u48 Z2450 48),Z3619⟩,⟨(R u15 Z630 15),(R (R Z1768 u33 33) u39 39),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z948,(R (R Z2061 u103 103) u112 112),(R (R Z2938 u59 59) u61 61),Z4040⟩,⟨Z1187,Z2223,(R u63 (R u48 Z3272 48) 63),Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
