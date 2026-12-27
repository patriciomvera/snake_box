import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 2113554) (lf 1958119) (lf 2113554) (lf 2113554)) (node (lf 15503646887) (lf 3482023) (lf 15503646887) (lf 15503646887)) (node (lf 103366643826842) (lf 3539327) (lf 103366643826842) (lf 103366643826842)) (lf 136903761928345)) (node (node (lf 12013707411) (lf 134156727894194) (lf 12013707411) (lf 12013707411)) (node (lf 1941645) (lf 3309867) (lf 1941645) (lf 1941645)) (node (lf 16980091067) (lf 126456722931776) (lf 16980091067) (lf 16980091067)) (lf 14967087313)) (node (node (lf 221203) (lf 13872528070710125199416) (lf 221203) (lf 221203)) (node (lf 133053390676114) (lf 3547567) (lf 133053390676114) (lf 133053390676114)) (node (lf 5973286983) (lf 138554572243056) (lf 5973286983) (lf 5973286983)) (lf 1908841)) (node (node (lf 1318945) (lf 139104597278908) (lf 1318945) (lf 1318945)) (node (lf 66524816023605) (lf 3424627) (lf 66524816023605) (lf 66524816023605)) (lf 1728595) (lf 1062978719843958954))) (node (node (node (lf 10268778631) (lf 13577380161132188991536) (lf 10268778631) (lf 10268778631)) (node (lf 19999309867) (lf 3359007) (lf 19999309867) (lf 19999309867)) (node (lf 35738222026805) (lf 1277980) (lf 35738222026805) (lf 35738222026805)) (lf 1810525)) (node (node (lf 86321931657363) (lf 68727597867123) (lf 86321931657363) (lf 86321931657363)) (node (lf 1949866) (lf 3424567) (lf 1949866) (lf 1949866)) (node (lf 35738222010417) (lf 1884262) (lf 35738222010417) (lf 35738222010417)) (lf 122060556402848)) (node (node (lf 85772310036618) (lf 136905574121656) (lf 85772310036618) (lf 85772310036618)) (node (lf 31339772796967) (lf 3490139) (lf 31339772796967) (lf 31339772796967)) (lf 15638143177) (lf 66527500754985)) (node (node (lf 10805813401) (lf 1949918) (lf 10805813401) (lf 10805813401)) (node (lf 136902151184567) (lf 3424633) (lf 136902151184567) (lf 136902151184567)) (lf 14564368595) (lf 68727060930637))) (node (node (node (lf 13624369291) (lf 132506990739664) (lf 13624369291) (lf 13624369291)) (node (lf 15772115115) (lf 3522847) (lf 15772115115) (lf 15772115115)) (node (lf 35738221977629) (lf 1490998) (lf 35738221977629) (lf 35738221977629)) (lf 16980353237)) (node (node (lf 3691192343) (lf 139104933028083) (lf 3691192343) (lf 3691192343)) (node (lf 1466419) (lf 3391803) (lf 1466419) (lf 1466419)) (node (lf 11806492703664302850080) (lf 2031736) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 1859683)) (node (node (lf 121506572181645) (lf 14020102025498824900668) (lf 121506572181645) (lf 121506572181645)) (node (lf 1396146124410372118) (lf 3457383) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 15906480331) (lf 131957033582792)) (node (node (lf 12953329821) (lf 8658034801) (lf 12953329821) (lf 12953329821)) (node (lf 33539064487979) (lf 3391869) (lf 33539064487979) (lf 33539064487979)) (lf 16443482325) (lf 16980484331))) (node (node (node (lf 114359947853960) (lf 1666395090623021106) (lf 114359947853960) (lf 114359947853960)) (node (lf 1548459) (lf 3309861) (lf 1548459) (lf 1548459)) (node (lf 12953559227) (lf 131953878499386) (lf 12953559227) (lf 12953559227)) (lf 16980353181)) (node (node (lf 7969822190145161560200) (lf 136355885498580) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816619585683) (lf 3277117) (lf 102816619585683) (lf 102816619585683)) (node (lf 178126521466952) (lf 136355146301546) (lf 178126521466952) (lf 178126521466952)) (lf 16242229475)) (node (node (lf 8117414157133615939724) (lf 139104664395965) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35737953558581) (lf 3375473) (lf 35737953558581) (lf 35737953558581)) (lf 1712333) (lf 1630362445917274154)) (node (node (lf 19596214312) (lf 3187075) (lf 19596214312) (lf 19596214312)) (node (lf 1414163272302936090) (lf 3408255) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 136903762026649) (lf 16175194343)))) (node (node (node (node (lf 1204359) (lf 1974385) (lf 1204359) (lf 1204359)) (node (lf 126456052375686) (lf 3514795) (lf 126456052375686) (lf 126456052375686)) (node (lf 103366643761306) (lf 1245208) (lf 103366643761306) (lf 103366643761306)) (lf 190221686292506)) (node (node (lf 12013756563) (lf 134156727763122) (lf 12013756563) (lf 12013756563)) (node (lf 129754989936780) (lf 3162419) (lf 129754989936780) (lf 129754989936780)) (node (lf 12953559197) (lf 128655746220096) (lf 12953559197) (lf 12953559197)) (lf 14967054545)) (node (node (lf 483355) (lf 13872528070710125068344) (lf 483355) (lf 483355)) (node (lf 3825639475) (lf 3293509) (lf 3825639475) (lf 3825639475)) (node (lf 14027399367) (lf 136355683172466) (lf 14027399367) (lf 14027399367)) (lf 66528037642343)) (node (node (lf 2214830105) (lf 139104060407996) (lf 2214830105) (lf 2214830105)) (node (lf 66524816023593) (lf 3342709) (lf 66524816023593) (lf 66524816023593)) (lf 7718199315) (lf 1071985919098699946))) (node (node (node (lf 13490135177) (lf 132507124990184) (lf 13490135177) (lf 13490135177)) (node (lf 1532075) (lf 3408159) (lf 1532075) (lf 1532075)) (node (lf 35738222026781) (lf 131951865233436) (lf 35738222026781) (lf 35738222026781)) (lf 8389369941)) (node (node (lf 117108525703317) (lf 68727597867093) (lf 117108525703317) (lf 117108525703317)) (node (lf 1949862) (lf 3506487) (lf 1949862) (lf 1949862)) (node (lf 11806492703664571351088) (lf 1917034) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 122060556337312)) (node (node (lf 1286173) (lf 136905573990584) (lf 1286173) (lf 1286173)) (node (lf 1396146674501828646) (lf 3318163) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 876619) (lf 136905372803303)) (node (node (lf 106113677893785) (lf 8658067577) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184537) (lf 3449251) (lf 136902151184537) (lf 136902151184537)) (lf 14832804051) (lf 139104396091627))) (node (node (node (lf 1286285) (lf 1990771) (lf 1286285) (lf 1286285)) (node (lf 12550758539) (lf 3178789) (lf 12550758539) (lf 12550758539)) (node (lf 68723839311925) (lf 131953610063926) (lf 68723839311925) (lf 68723839311925)) (lf 14832803997)) (node (node (lf 3691175955) (lf 136905641320661) (lf 3691175955) (lf 3691175955)) (node (lf 32439284441139) (lf 3440955) (lf 32439284441139) (lf 32439284441139)) (node (lf 12953551032) (lf 2064508) (lf 12953551032) (lf 12953551032)) (lf 63229100089443)) (node (node (lf 6936696433977169445004) (lf 14020102025498824769596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 101717107957927) (lf 3391851) (lf 101717107957927) (lf 101717107957927)) (lf 14832771277) (lf 136355080093896)) (node (node (lf 1319065) (lf 8658034753) (lf 1319065) (lf 1319065)) (node (lf 33539064487963) (lf 3416479) (lf 33539064487963) (lf 33539064487963)) (lf 1777753) (lf 16980517101))) (node (node (node (lf 5570224147) (lf 134706483716275) (lf 5570224147) (lf 5570224147)) (node (lf 1400973) (lf 3326245) (lf 1400973) (lf 1400973)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (lf 139103053717661)) (node (node (lf 1269787) (lf 138554908754132) (lf 1269787) (lf 1269787)) (node (lf 133603213631667) (lf 3375425) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 138554169589866) (lf 1745097) (lf 1745097)) (lf 1612345848116297798)) (node (node (lf 8117414155484147122316) (lf 139104127525053) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953558569) (lf 3457393) (lf 35737953558569) (lf 35737953558569)) (lf 16174948553) (lf 1630361895557480490)) (node (node (lf 1368103) (lf 3293443) (lf 1368103) (lf 1368103)) (node (lf 1414162721943142426) (lf 3441023) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16711885001) (lf 1974511)))) (node (node (node (node (lf 9799024774) (lf 62129722695729) (lf 9799024774) (lf 9799024774)) (node (lf 1400875) (lf 3547567) (lf 1400875) (lf 1400875)) (node (lf 102816283967642) (lf 131951596797976) (lf 102816283967642) (lf 102816283967642)) (lf 190221686226970)) (node (node (lf 14161240211) (lf 133605831098546) (lf 14161240211) (lf 14161240211)) (node (lf 1392806) (lf 3359031) (lf 1392806) (lf 1392806)) (node (lf 16980123837) (lf 131954281152576) (lf 16980123837) (lf 16980123837)) (lf 14832836817)) (node (node (lf 102814874558611) (lf 13872528070709319761976) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074931) (lf 3342661) (lf 4094074931) (lf 4094074931)) (node (lf 14564335817) (lf 138555109113976) (lf 14564335817) (lf 14564335817)) (lf 62129454243881)) (node (node (lf 4362346525) (lf 3129472) (lf 4362346525) (lf 4362346525)) (node (lf 66524816023577) (lf 3252619) (lf 66524816023577) (lf 66524816023577)) (lf 14228807826) (lf 1941613))) (node (node (node (lf 10403029131) (lf 132507124990160) (lf 10403029131) (lf 10403029131)) (node (lf 1925291) (lf 3440927) (lf 1925291) (lf 1925291)) (node (lf 68723839311931) (lf 136349911810076) (lf 68723839311931) (lf 68723839311931)) (lf 8389369933)) (node (node (lf 116558702747794) (lf 68727597867061) (lf 116558702747794) (lf 116558702747794)) (node (lf 15973302438) (lf 3522871) (lf 15973302438) (lf 15973302438)) (node (lf 11806492703664571351072) (lf 1966192) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 122060287901856)) (node (node (lf 86322065875085) (lf 136904768684216) (lf 86322065875085) (lf 86322065875085)) (node (lf 1396146674501828630) (lf 3514795) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 13691871370) (lf 132506789404873)) (node (node (lf 12953329821) (lf 8658067569) (lf 12953329821) (lf 12953329821)) (node (lf 136351858475160) (lf 3187075) (lf 136351858475160) (lf 136351858475160)) (lf 16443416787) (lf 132507057873101))) (node (node (node (lf 13758603405) (lf 1666395641519816754) (lf 13758603405) (lf 13758603405)) (node (lf 15772115115) (lf 3227941) (lf 15772115115) (lf 15772115115)) (node (lf 68723839311901) (lf 138550679928886) (lf 68723839311901) (lf 68723839311901)) (lf 16980353229)) (node (node (lf 7969714099905612644488) (lf 139104664576213) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 63225878470707) (lf 3506491) (lf 63225878470707) (lf 63225878470707)) (node (lf 12953551008) (lf 133056342933606) (lf 12953551008) (lf 12953551008)) (lf 133606435250403)) (node (node (lf 8117288054694580748428) (lf 14020102025498287898684) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 101167352135830) (lf 3457387) (lf 101167352135830) (lf 101167352135830)) (lf 1712209) (lf 1925227)) (node (node (lf 12953329817) (lf 8657969217) (lf 12953329817) (lf 12953329817)) (node (lf 1414163272303001642) (lf 3359103) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 16711885013) (lf 16980484301))) (node (node (node (lf 5570453523) (lf 134706483585203) (lf 5570453523) (lf 5570453523)) (node (lf 1941675) (lf 3162407) (lf 1941675) (lf 1941675)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (lf 139103053652125)) (node (node (lf 3959660571) (lf 138555110105300) (lf 3959660571) (lf 3959660571)) (node (lf 102266796662930) (lf 3440961) (lf 102266796662930) (lf 102266796662930)) (node (lf 1745101) (lf 133057014022256) (lf 1745101) (lf 1745101)) (lf 1612345848116297766)) (node (node (lf 2214813719) (lf 139104597410012) (lf 2214813719) (lf 2214813719)) (node (lf 35737953558553) (lf 3482023) (lf 35737953558553) (lf 35737953558553)) (lf 1712329) (lf 1071986469458690218)) (node (node (lf 161631833489447) (lf 3350935) (lf 161631833489447) (lf 161631833489447)) (node (lf 102816351084699) (lf 3473791) (lf 102816351084699) (lf 102816351084699)) (lf 14564270233) (lf 16040943847)))) (node (node (node (node (lf 11208417415) (lf 13577380161132188991568) (lf 11208417415) (lf 11208417415)) (node (lf 19998916651) (lf 3383707) (lf 19998916651) (lf 19998916651)) (node (lf 1548349) (lf 138548666662936) (lf 1548349) (lf 1548349)) (lf 190221015138330)) (node (node (lf 14161436819) (lf 2007157) (lf 14161436819) (lf 14161436819)) (node (lf 15973302438) (lf 3408183) (lf 15973302438) (lf 15973302438)) (node (lf 16980091037) (lf 138551351017536) (lf 16980091037) (lf 16980091037)) (lf 122060556402896)) (node (node (lf 102814874558603) (lf 136905574121688) (lf 102814874558603) (lf 102814874558603)) (node (lf 1499191) (lf 3391835) (lf 1499191) (lf 1499191)) (lf 15638077641) (lf 66527500755017)) (node (node (lf 4362346521) (lf 1958111) (lf 4362346521) (lf 4362346521)) (node (lf 106115288719513) (lf 3375481) (lf 106115288719513) (lf 106115288719513)) (lf 7852433491) (lf 68727060930667))) (node (node (node (lf 11476885643) (lf 132507124957392) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 3490079) (lf 12550758539) (lf 12550758539)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (lf 8389369885)) (node (node (lf 1237015) (lf 13724936103172250435636) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 3359035) (lf 62126769446953) (lf 62126769446953)) (node (lf 11806492703664571285536) (lf 1982578) (lf 11806492703664571285536) (lf 11806492703664571285536)) (lf 120960776274080)) (node (node (lf 121506572230797) (lf 2072701) (lf 121506572230797) (lf 121506572230797)) (node (lf 1396146674501730326) (lf 3424615) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241787981) (lf 136905372803273)) (node (node (lf 1319069) (lf 8658067521) (lf 1319069) (lf 1319069)) (node (lf 1531963) (lf 3375485) (lf 1531963) (lf 1531963)) (lf 16443449557) (lf 16175177963))) (node (node (node (lf 114359947853960) (lf 1666395641519685682) (lf 114359947853960) (lf 114359947853960)) (node (lf 129205167022219) (lf 3260709) (lf 129205167022219) (lf 129205167022219)) (node (lf 11658900734477227950108) (lf 1523770) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 14832738461)) (node (node (lf 7969822190145161576584) (lf 139104933028053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11289920813158069854226) (lf 3522875) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12953518240) (lf 138553901154406) (lf 12953518240) (lf 12953518240)) (lf 15705358563)) (node (node (lf 8117414157133615939732) (lf 139104664527037) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 3285391) (lf 1515577) (lf 1515577)) (lf 16174948557) (lf 1630362445917470794)) (node (node (lf 1581217) (lf 3162371) (lf 1581217) (lf 1581217)) (node (lf 1414163272303001626) (lf 3383707) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 14564368537) (lf 16175194347))) (node (node (node (lf 10134659219) (lf 134156727894226) (lf 10134659219) (lf 10134659219)) (node (lf 1941693) (lf 3244331) (lf 1941693) (lf 1941693)) (node (lf 12685107357) (lf 1572928) (lf 12685107357) (lf 12685107357)) (lf 14967087321)) (node (node (lf 3959660571) (lf 2039929) (lf 3959660571) (lf 3959660571)) (node (lf 133053390700723) (lf 3522881) (lf 133053390700723) (lf 133053390700723)) (node (lf 14228750536) (lf 136355548954736) (lf 14228750536) (lf 14228750536)) (lf 1071984270166999238)) (node (node (lf 157232310468630) (lf 139104597409980) (lf 157232310468630) (lf 157232310468630)) (node (lf 66524816023607) (lf 3391859) (lf 66524816023607) (lf 66524816023607)) (lf 1974481) (lf 1071986469458493610)) (node (node (lf 12282290311) (lf 3449251) (lf 12282290311) (lf 12282290311)) (node (lf 103366643826858) (lf 3506559) (lf 103366643826858) (lf 103366643826858)) (lf 16711884953) (lf 1958123)))))
set_option maxRecDepth 65536 in
private def p2441957 : Prog := (q (q (q (q (q (q (q (q (w 0xaea144c2f70511 0x10c02f434785ee 0xafe14282be8693 0xaf4174c2eb05d1) (w 0x6fe0da81be857b 0xa1e14382f504c9 0xaba1a5c2f705e9 0xb2c14c42af85ee)) (q (w 0xb0e09c80790586 0xb9a168c28105a1 0xd36132834b8696 0x9921a7c0950159) (w 0xa1418042ff85fe 0xa46148835184ca 0x2dc14982ed0545 0x43409540b780f2))) (q (q (w 0xd4e15782ba8547 0xaa21aac1cf048d 0xbcc158435784fe 0xbee17d82648563) (w 0x4fa1a8c3510559 0xa921acc1950322 0xaf412142a585ee 0x33c14182aa857b)) (q (w 0xd5c14642f7851e 0xc4406f833086b7 0xbcc17840df863e 0xa0e141828e86bb) (w 0x9f603c827d0535 0x882147c2b1054d 0x6d40ee429b8462 0xd7e04080aa854f)))) (q (q (q (w 0x2b2163c2f3058d 0xd1c17a43618102 0x74a17ac265025e 0x74e106820b028e) (w 0xb82140c28105b5 0x82a170c2b305d6 0x22c054434783ca 0xd4e1a980f686c7)) (q (w 0x4ba16fc2f305bd 0x9dc000412f8576 0xa3c068427784f2 0xa1415b40d181ea) (w 0xa16114825284f3 0x8e2147c1eb04b9 0x89c130423982de 0xb5616e82d4856f))) (q (q (w 0xb4a1b2c0990151 0xaa406542d385e6 0x79c12a427f84fe 0xb3e17582ce8553) (w 0x9320bdc17b027d 0x74412342eb8382 0xda616a81d886cf 0xdae10081ff036d)) (q (w 0x4fa12cc2590479 0x2ec082415b82b6 0xfe01f830886db 0xa9a1b7c171043d) (w 0x2ec11242a783fa 0x9941a5824286e3 0x27c12e42438452 0x9bc08a812c8697))))) (q (q (q (q (w 0x9cc15e812c86e7 0xdd60f381d6857b 0xb7417ec2fd04c9 0x5f40bb813e85bb) (w 0x5d60ba817a86ef 0x17a0abc15702b5 0xd44066415b807a 0xa46148805e82f7)) (q (w 0xd4602f835b0199 0xbcc17cc2f904c9 0xb1409c42f185e2 0xb160aa81a68273) (w 0xc02179c0730359 0x99407d835b84f2 0xab616082ac81f7 0xb0610382dd05b5))) (q (q (w 0x6ea16dc34d0489 0xd2c13041bb8386 0xde602180f885bb 0x5a1bdc23104b9) (w 0x744126437d8012 0xb2616682c886ff 0x3dc166c35b04c9 0xe0606e813086b7)) (q (w 0x20b8c17104b1 0xa4c03c400184f6 0x9ee14a807884b3 0x1e2149c29700f1) (w 0xc0413240798532 0xa56176829c84cb 0xa4a13dc2e504f5 0xb2c000429385ae)))) (q (q (q (w 0xa5e13782a28003 0x3da14cc02702c9 0x4a4120429d8562 0xa6614c82208547) (w 0x71e0e381c90585 0x9408280990201 0xb2e14382ba8393 0xdba14ec29d0515)) (q (w 0x5b4112416b82d6 0x7e4134416d8442 0xb5e020800083f3 0x6aa091c1230269) (w 0x1be0cb815900de 0x88a172c2cb0261 0xb2c096422382c2 0xc0605a835085db))) (q (q (w 0xd4617c82c7030d 0x4d20f4c1e90585 0x8dc16e42c38232 0xec058810086df) (w 0x66c0ce813e8707 0x67602181868337 0x82e10681470415 0x40a0dfc1fd037d)) (q (w 0x6721c2c097008e 0x9c0e4419d8296 0x38c057812a8393 0x94c116822b03d2) (w 0x7c01640e384aa 0x4b200fc0370072 0x5e409f402d81ae 0x3ac09b40378302)))))) (q (q (q (q (q (w 0x7c409082628073 0x4ae0fe81b881d7 0x3520bcc061002d 0xc402f402d805a) (w 0x40605d81008303 0x97a0a9c1530419 0xa6410f41b983e6 0xa660f7820c84bf)) (q (w 0x9f21b7c36f027d 0x8ac0f44387815e 0x24c08141e9845a 0xa5e16582968127) (w 0x2a212ac10f04a9 0xe2e07c8389810a 0x65e0cb8193027d 0x4be143810b025d))) (q (q (w 0x5a60b78169043d 0x3fa00ec01d016d 0x2a205bc1030046 0x2f4112438d813a) (w 0xe460fd80a8871f 0x32a10bc2df042d 0x7d413140cb816a 0x7740a881e283eb)) (q (w 0x5a60b4825e82a3 0x7be0fb81ef03b9 0x78c08180110299 0x2440a881dd013e) (w 0x87c1108027017a 0xd9c09d825e82a3 0x2440f7815103fa 0x87c0138169017a)))) (q (q (q (w 0x415041518442 0x8040414087810e 0xe00180a9014a 0x20e110816d0479) (w 0x29a0b4c1ff0151 0xdac11041e383f6 0x7de0ab820e83df 0x88a0fec1ff069d)) (q (w 0x5cc0d4421f844e 0x5640ae813e8447 0x8f600380aa82b3 0x924125814903a1) (w 0x5bc09d837e8293 0x29a0a4c1490476 0x8220b7c267013a 0x8dc0ab41d18386))) (q (q (w 0x6160a581848477 0xb0613681e70581 0x7360f681cd027d 0x9e10e80270181) (w 0xd82060c14b0675 0x804134421d8402 0xd860ff8268869f 0x602046c08d0151)) (q (w 0x9ac142418180c6 0xaa613682a8850b 0x9a2121c26b0485 0x2040e9437f83f6) (w 0x94112439383f6 0xe561b28134804b 0xe5e19b81c30689 0xd0a1ccc19904c1))))) (q (q (q (q (w 0xcca19ac3350386 0x76a114c32f0452 0x22c1c843438296 0xe7605d80828737) (w 0xae21cfc18f0619 0x4402442938526 0x5a2008c0b70206 0x47c0814095812a)) (q (w 0x77c09581e082d3 0x77e05d80fe8257 0x122056c08b0159 0x51412641e18332) (w 0xbc41424145828e 0x87c129428584d6 0xa1c16482ef0306 0x2d4066418385fe))) (q (q (w 0x2de04580b6843f 0x972124c2310491 0x84411d8247034a 0xc60188302834b) (w 0x9b417e42118622 0x374033812c8477 0x22604480f48573 0xa5a07ac03d06b5)) (q (w 0x1dc09a429784de 0xccc1cc83088743 0xc021ccc10d0216 0x5ba180c3110422) (w 0xd34120416f8102 0xabc05a8088869b 0x1160228004855f 0x1f60e1807d0379)))) (q (q (q (w 0x38c09c814f040d 0x8ac0a0838703d2 0x6ec1208245045a 0xb4415f835d05d2) (w 0x99417c82fb0502 0x70c08680af0476 0xbe4158837881c7 0x5060bf824a8273)) (q (w 0xc7c086826f0271 0xbc41284139810a 0x4e609c8316829f 0x7340df8143041d) (w 0x6d40f6816d027e 0x71c0de413f854e 0x1ec059818d0316 0x10c0f1835b0306))) (q (q (w 0x8840d882fd05a2 0x7fc09f83290662 0xd1a059c26f021a 0xbbc12082510382) (w 0x2cc113828705ce 0xcc40ff810d04de 0x9bc07182968167 0x20c0d881b50652)) (q (w 0xcc406f80b3065a 0x2ce18f824f0622 0x38e0ff815f0531 0x4e00580130031) (w 0xc241b38247028e 0xc0c030806502fe 0xa1c15d82b9025a 0x6ba00cc26f021a))))))) (q (q (q (q (q (q (w 0x1840c4815902fe 0xae409682530606 0x8cc14382bb05de 0x4341378019044e) (w 0x6f406480888033 0x77413d81b1053e 0x9e4168825103ca 0xa1c13282fd05de)) (q (w 0x36406d810d04de 0x92c12682270382 0x35c06e830302fe 0x7fc19480e30032) (w 0x89c0a740198656 0xa9c0da81e502a2 0x9bc18880b30032 0x66195831f021a))) (q (q (w 0xcc00082a1055d 0x5ea000c2a5043e 0xaec096835b00ba 0x434137800100bb) (w 0xc4419780b5063e 0x85417080888003 0x77413d81b1053e 0xa1c177825103ca)) (q (w 0xc0c0bf824b044e 0x37c06d80d901ba 0x434137800101ae 0xcbc05a832b063e) (w 0xcac0ff80190622 0x6a40c981588003 0x660378377035a 0xb1c11281610339)))) (q (q (q (w 0x7540db826f05f2 0x804054406f863e 0x2ce00c83088113 0x1ba064c14b06e9) (w 0xd6a000c0010112 0x434137806f8086 0xc4418f832f016a 0x176143805c8113)) (q (w 0xc5c09c80010111 0x18403280b28003 0x592044c0670606 0xd42059c22502da) (w 0xcac13681610296 0xdac0ff832d044a 0x38e021826903f6 0x38c13383650741))) (q (q (w 0x1ae035812281c7 0x209cc2cd0715 0x29a071c31701c6 0x1c409140a780f6) (w 0x84403a8038827f 0xad419882830692 0x10c03780f704d6 0xc0406b81328287)) (q (w 0x41c087830900d6 0xc4405a80430286 0x50e03d80a48267 0x4ce18b8133065d) (w 0x2ac042807b01a1 0x38c09940d18152 0xdac04141338002 0xf4135835a8107))))) (q (q (q (q (w 0x1ac01c83090662 0x51e09a8107062e 0xc0c031813f0611 0x38c19780b5028e) (w 0xc5c188813300c2 0x2c403740018002 0xc7c086826f0002 0xa7402f40e3862e)) (q (w 0x4d408381338086 0xc5c03580710422 0x1c607180010162 0x4d405e80990005) (w 0x38c099821100ea 0xc5c0388309021e 0x332001c0010162 0x1ae188806b0422))) (q (q (w 0xc2403181470605 0x3dc159835700d6 0x4dc08380d70086 0xc5c0018061026a) (w 0x607180010162 0x7cc131820b0335 0x409383328007 0xe0fd800280d7)) (q (w 0xd32038c0010666 0x80419480bd8386 0x8c4198809d0152 0x9841968263044e) (w 0x8c406f80010666 0x9d4000833304c2 0x664054c31f065a 0x4199806b00e2)))) (q (q (q (w 0x4ce085813881c7 0x4fe000834b0665 0x95c0a3c1570419 0xccc0fd813f046a) (w 0xf409c413f8002 0x7ac0a9828e829f 0x72c12581b7006e 0x37c12482310536)) (q (w 0x82c1ac403781ae 0xccc0fd813f04b6 0x4cc18f413f8002 0x4ce18b8309007a) (w 0xcc406f82230579 0x7bc14d822702e2 0x9d4099826706d6 0x4199813f065a))) (q (q (w 0x38c184831f0216 0x6e2099c073062e 0xbb413983310462 0xccc18f81fb006e) (w 0x37c05e40378002 0xa6c19482270662 0x53c1b5820103de 0x4cc01b832d04ea)) (q (w 0xc5c07183090216 0xde18f80010666 0xc4418180dd05d9 0xa44079817a817b) (w 0xcc413980bd01c7 0x66403582610462 0x84418880dd0666 0x418f80370606)))))) (q (q (q (q (q (w 0x1ec0f1406b862e 0x3e4067832d010a 0xd5c15d82b904ea 0xa2c14682890562) (w 0x42c01e818101ba 0xc0c108806b0612 0xc7c1888317006e 0x38c16582b8806f)) (q (w 0xc4418180dd0422 0x2f60b3822e80d7 0x1ba071c12704c1 0x3ce188832f016a) (w 0x9d419681270005 0x4199831f01e6 0xe2407d40f3862e 0x80419440f98086))) (q (q (w 0x3e2093c1b304d2 0x4ce093832b03fe 0x854099826701f1 0x98411382f905be) (w 0x41c188832f016a 0x9d4001832c81f3 0xc7c000833301f2 0xdc0798107062e)) (q (w 0xcbc05a80f48007 0x3e618f810b0622 0x1cc099c15f035d 0x9d4198832d02fe) (w 0xc2407c813f84e6 0xc5c01b831f0006 0xc5c06f805c8007 0x3e6058831f0622)))) (q (q (q (w 0x3cc07c823101c5 0x38e00080030666 0x2c407180f50611 0xc7c09f83170006) (w 0x84050805a81c7 0x86c013838f0046 0x2fc010c26104c6 0x38c083810b0612)) (q (w 0x419983170006 0xdc1974003863e 0xc4418b80b1016a 0xcc40f9837a804f) (w 0xcb40fd80d080b7 0xc44108806b04ea 0xccc010803680d7 0x1ac0858309020e))) (q (q (w 0x40138003063e 0xa0c1a44021862e 0x84197821f0556 0xc181821101ba) (w 0xe18f8311062e 0x9da010c03d06a5 0x9640ad80338066 0x36407b82b50506)) (q (w 0xc7c188812d01b6 0x73c0fb4037807a 0xcb41ac819103f6 0xdc13982750662) (w 0xc7c0cc83090042 0xde0cc83088043 0xc18f80210216 0x41998317004e))))) (q (q (q (q (w 0x10c13381388007 0x16c19640218112 0xcbc010827304ea 0x6641888317016a) (w 0x419980650612 0xc42010c31f0006 0xc5c18f802100ba 0x8dc0ac81ae8043)) (q (w 0x37c0a0802782fe 0x5fc099405b81ae 0x9cc13a8331065a 0x41c03880a880bb) (w 0x66402d805d0042 0x19c18180650612 0xccc0018061063e 0x29c06540218002))) (q (q (w 0x99407d82ad010a 0x174010832f016a 0x99c0cc804300b6 0x19404483030612) (w 0xc5c001806100ce 0xc7c00083330622 0x6ac0bb81588007 0x8c413040218352)) (q (w 0x17609c831680b7 0xccc035c1250741 0x862000c0030002 0xdba001c215017a) (w 0x1c609d813d02d6 0x16a050c19904c5 0xde083810b006e 0x76a02dc39303c5)))) (q (q (q (w 0x29e0d982f905a6 0xbe415880430715 0xccc086826f0153 0x7205ac31f062e) (w 0x69200ec0f70186 0x6cc0de81c103e6 0x2f603d80810652 0xc0a580f1014d)) (q (w 0x6f40e2827d05c6 0x2f4194832d0366 0xb3c055807b0102 0x93c17c82fb05be) (w 0x4195832f047e 0x9cc02e4003862e 0xc5c021831f0662 0x764042839080bb))) (q (q (w 0xcac0a582f905a6 0x742040c1e503d6 0x2f613981c30546 0xcb405e816f0651) (w 0xb9c16c80010102 0x89c1988273050e 0x66413181e50732 0xc7c18b810b0612)) (q (w 0x9a402e8107016a 0x206054831680bb 0x1c6118807104bd 0x66413181f10005) (w 0x42c08480370612 0xc7c18b8081020e 0xd52001c05d016a 0xde12e8359033e)))))))) (q (q (q (q (q (q (q (w 0x7cc01b8237028d 0xc7c0018275065a 0xe02e8269016a 0xaec058802f0059) (w 0x4143806f0522 0xc5c021810d04de 0x282016c333063e 0x41c184803783ca)) (q (w 0xbd416c812f0412 0x80419482870386 0x7ec196833104e6 0xc5c0168003063e) (w 0xc2401b81d68087 0xbd409782d3020e 0xcbc0a5812705f2 0xcb4038832b04ea))) (q (q (w 0x99c0fd836b03fe 0xc18f83170086 0x740c34037805a 0x6403e803f0366) (w 0xc0c12c8073052a 0x31c09680e501c2 0xdc05782670002 0xbfc164826504f2)) (q (w 0xc5c00182fb059e 0xada00ec31f04e6 0x4a418482410332 0xb9c00e81070216) (w 0xcac0e1814b0576 0x7fc1968329050e 0xb400181fb0402 0xcc41398037062e)))) (q (q (q (w 0x50c0de401d863e 0xb3c04281d7040a 0xbe417d80a705a6 0x9d4197814b024e) (w 0xcb403883290656 0x7ec1b5820103fe 0xc7c01b801d04ce 0x8200ec02d0006)) (q (w 0x99c044402180e6 0xe00e831f0006 0xe0c066401d8246 0xde03d80aa805b) (w 0x5a01fc293022d 0x11c0224043802a 0x40c04d8052808b 0x47c0494053823e))) (q (q (w 0x15600a805480bb 0xccc198822904a5 0x76036801c80df 0xcfc1a082430679) (w 0x1c60e182da80db 0xa02ec04700b9 0x8041af401d803a 0x66034801880fb)) (q (w 0x4aa040c1890589 0x90c1cb4085829a 0x18c185409385b6 0x28607481368137) (w 0xcd2053c0b90009 0x74a049c2db0126 0xc5a054c1fb071a 0x1b2055c309021e))))) (q (q (q (q (w 0xbc4037406d8126 0x1b40b981a90312 0x35c09a8331020e 0x1b61a78077026e) (w 0x4d404f809900b5 0x20a02dc07700da 0xaa2036c2690176 0x5cc05582c10102)) (q (w 0x1c40e1832b0666 0x1c603b813680df 0xc340f3839f04a9 0xca2040c31b0672) (w 0x20403880d700de 0x1b414382ef06c2 0x35c037408180b6 0x2041a2833700e2))) (q (q (w 0x1b414382ef06c2 0xcb403b812300b6 0x1b604d830480b7 0x2a402dc07d00b5) (w 0x23202dc05b03f2 0x1ac02d406f83fe 0x8e011802480b7 0xcb419981150551)) (q (w 0xd02012c3090656 0xcfa038c27104d6 0xd1203ec26b04da 0x574179407180e2) (w 0x17e17b805e8103 0x40a038c07d00e1 0x3c0ef407d8116 0x7cc106400f8202)))) (q (q (q (w 0x23617582088107 0x6ba027c04f002d 0x4aa049c07306ee 0x99c05640118022) (w 0x99c0af80828137 0xccc18f8275065a 0xcb2041c31f04de 0x61204fc31f04ea)) (q (w 0x20c1bf40a98592 0x2c00f4083813e 0x724059400b86b2 0x7d200fc0bb06e2) (w 0x22c07f409f8242 0x2ce0f082628157 0xbe205ac1850655 0x18c18140b9842e))) (q (q (w 0x74184813701ce 0x7603080030002 0x7600e80610585 0x2f600e8065063d) (w 0xdda05fc36905f9 0xa02ac19f00aa 0xc0c002802900a6 0xc2400e831f00ce)) (q (w 0xc02e8061017a 0x1600e80bd0612 0x564002800902f1 0xc7c03383030056) (w 0xa605e8309003a 0xa400a80510125 0x2f4184802b02b2 0x7418f80670606)))))) (q (q (q (q (q (w 0xd4003809a8053 0x14004802900aa 0x18404480670606 0xc2400e831f0006) (w 0x1c0564005817a 0x99c03081a3006a 0x19c18180090112 0xc240028045063e)) (q (w 0x1e00e8003017a 0x18400380430125 0xc7c03383030012 0x2f41848005008a) (w 0x13a003c01d0006 0x18400380298342 0x19c18180090112 0xc240028045063e))) (q (q (w 0x1e00e8003017a 0xac0268159002d 0x19c1818009000e 0xc0308005008a) (w 0x2f4184801d063e 0x1a408f8058800b 0xddc00a8019033e 0x1c1be8044800f)) (q (w 0x1a40d18377002a 0xd2003c0190002 0x6bc0ac802b047a 0x2400c826700d2) (w 0x1a402280090052 0x68400940098032 0x4e00c8069032e 0x15c0d7802b02b1)))) (q (q (q (w 0x1c004811f0026 0x202003c00100d2 0x26010835902fa 0x2009c083050d) (w 0x4a40464015812a 0x79c125822704a2 0x35c04180150656 0xbbc16c831f01be)) (q (w 0x37c0bf83330026 0xc7c18880dd0606 0x8dc00580268027 0x35c005c0730496) (w 0x374181801302fe 0x1c06f831f0622 0xc7c18880dd0606 0xbec062827e8027))) (q (q (w 0x4b409880af007e 0x1402582870576 0x33a00ac24f01de 0x96417d83570066) (w 0x4b40988111015e 0x5418480050576 0xc44041831f0026 0x5604182870002)) (q (w 0xc2406780070421 0xaec1328373055a 0x4c00a8333050e 0xc440028083063e) (w 0xbbc0c782a88027 0xccc184826d050e 0x56083811d0236 0x5e00980010656))))) (q (q (q (q (w 0x5c09a80770025 0x4e00080950026 0x4c03d81fd0001 0x660558000802f) (w 0x400c80fd0149 0x5ea00cc01300f6 0x6403e401d8422 0x5c19580150002)) (q (w 0x63c01240158002 0x5fc0058333002f 0x37418180070612 0x4b4005c0d701be) (w 0x80c1888005020e 0xbbc15d81d5063e 0x7200cc0150106 0xa4200ec03f018a))) (q (q (w 0x44c03c821105ae 0x1418180dd025a 0xc7c05780830622 0x5c1844021802a) (w 0x5418f8203000e 0x841c040078666 0xc4400280070606 0x75400a831f0106)) (q (w 0x1e19982ef0576 0xc7c101800b0621 0x99c01b400b802a 0x602004c0130012) (w 0x41888211005a 0x2400e80090606 0x2c172812d015e 0xab400c8007049e)))) (q (q (q (w 0x1417f82650506 0x20c00080ef0622 0xaec0ea8015063e 0x54041828705de) (w 0x1c0fe832a800f 0x1e000801300f6 0x1c196839b0001 0x1e0a580be8003)) (q (w 0xbe2004c1370105 0x65404f400b8106 0x4604b80108027 0x1c200ac08f0145) (w 0x2641b6401780d6 0xdac01140198202 0x5c04140198032 0x461c28010802f))) (q (q (w 0x4d400b81fb06c9 0x99c1ca401780ee 0x5e03b801700b6 0x76187826d0615) (w 0x5e03b80a1002d 0xd8c001c0030002 0x1c195402184ce 0x51406980a4800f)) (q (w 0x841b78175034e 0x98c04e80ff0026 0x21c00340238242 0x81c19a80b902c6) (w 0xbf4140821d065a 0x89c07780170106 0x27407f80b103ca 0x48413181f301d6))))))) (q (q (q (q (q (w 0x8c11c81a702aa 0x212003c02105ba 0x4c0f880910022 0x3400a40118242) (w 0x22c08180490242 0x1c0cc8121016e 0x2c16380b4801b 0x274081803b0312)) (q (w 0x4840038011001a 0x841a74007802e 0x6404e80b28017 0x9a40ef800f0202) (w 0x1e0108121000e 0x104148801b030d 0x322006c2ff0592 0x9b4189400f8366))) (q (q (w 0x460418017062a 0x18c036826d060d 0x9b418e4013803a 0x3b400440158632) (w 0x20a004c083002e 0x6604181250742 0x2604180770011 0x20c00480750729)) (q (w 0x2600c807103f6 0x5401e814300bd 0x48c08c801d0026 0x4d401c80d70062) (w 0x440048083026e 0x20c03b80190722 0x2604183a10132 0x1fc052401184ca)))) (q (q (q (w 0x5605d832e8027 0xbfa00cc0090259 0x2417e401b8012 0x8e0048290803b) (w 0xcba012c2130291 0xdb41974027873a 0x7e00f832e8053 0x6a004c0090019)) (q (w 0x8a006c18f0152 0xa00dc0d5005e 0x21c1a14023823e 0xa140c783088057) (w 0x86010837e805b 0xc9c192800f0645 0x3bc001400f8642 0xc60238002805f))) (q (q (w 0xa019c0ff0005 0x41400140358206 0x5600a8002806f 0xa01cc08b0005) (w 0x9c001403d82d2 0xa60148002804f 0xa003c0070005 0x29c001401f803e)) (q (w 0xae017802a8007 0xaa017c1070065 0xcec06081b30012 0x2600e82d5066e) (w 0x2012c0d30049 0xb4199402b800e 0xd40838029007a 0x401c83310056))))) (q (q (q (w 0x1c01280a4805b 0xe40148037000f 0x960108001005a 0xafc00c80d70035) (w 0x9401d802f0022 0xb54015800f0072 0x400b806f003a 0xc2401180328023)) (q (w 0x5c007801100ca 0x7416a802b0072 0xcaa007c06f0002 0xc41848009001a) (w 0xe401d80130006 0x1bc015800f004a 0xac01380050002 0x8403781b70002))) (w 0x6dc007801e8007 0x52002c00100de 0xc01c8005000e 0x580210002)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2441957 : (runProg 5 (evenMask 217) (s2441957,get4 s2441957 0) p2441957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h43 h55 h59 h61 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u39 := (R (R (R Z4103 u43 43) u103 103) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u72 := (R (R (R Z3907 u8 8) u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u88 := (R u87 (R u86 (R u72 Z1211 72) 86) 87)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R u127 (R u87 Z2850 87) 127),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u87 Z961 87),Z3335,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3886,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2269⟩,⟨⟨(R u65 Z440 65),(R (R Z2960 u123 123) u125 125),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z3524,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u86 Z1535 86),Z4073,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u112 Z2463 112)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z3093 u59 59),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3620,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u34 Z1801 34),Z4164,(R u34 Z1801 34),(R u34 Z1801 34)⟩,Z2647⟩,⟨⟨Z777,(R (R Z3226 u125 125) u128 128),Z777,Z777⟩,⟨Z1407,Z3837,Z1407,Z1407⟩,Z2064,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z2881 u55 55),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23),Z3460,(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23),(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23)⟩,⟨Z1501,(R (R Z3950 u43 43) u107 107),Z1501,Z1501⟩,Z2329⟩,⟨⟨Z486,Z2966,Z486,Z486⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),Z3575,(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨Z1617,(R (R Z4118 u43 43) u107 107),Z1617,Z1617⟩,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R (R Z3119 u123 123) u128 128),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1343,Z3739,Z1343,Z1343⟩,(R u98 Z1839 98),Z2656⟩,⟨⟨(R u72 Z814 72),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1427,Z3860,Z1427,Z1427⟩,(R u98 Z2145 98),Z2767⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2911 u88 88) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),Z3467,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1512,(R (R Z4039 u43 43) u107 107),Z1512,Z1512⟩,(R u112 Z2367 112)⟩,⟨⟨(R u15 Z518 15),Z2992,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1235,Z3591,Z1235,Z1235⟩,⟨(R Z1631 u31 31),(R (R Z4122 u43 43) u107 107),(R Z1631 u31 31),(R Z1631 u31 31)⟩,Z2488⟩,⟨⟨Z715,(R Z3199 u61 61),Z715,Z715⟩,⟨(R (R Z1367 u31 31) u59 59),Z3789,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,(R u98 Z1937 98),(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R u112 Z819 112),(R u63 Z3269 63),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1452,Z3874,Z1452,Z1452⟩,(R u98 Z2160 98),(R u86 Z2788 86)⟩⟩,⟨⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z2938 u59 59) u61 61),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z3495,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u86 Z1528 86),Z4061,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u112 Z2371 112)⟩,⟨⟨Z617,(R (R Z3015 u90 90) u114 114),Z617,Z617⟩,⟨Z1273,Z3602,Z1273,Z1273⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4160,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z721,Z3222,Z721,Z721⟩,⟨Z1395,Z3826,Z1395,Z1395⟩,(R u112 (R u72 Z2052 72) 112),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z3318,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3882,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2265,(R u127 Z2837 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z3337,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3929 u43 43) u107 107),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R (R u45 Z2299 45) u47 47) u61 61)⟩,⟨⟨(R u65 Z449 65),(R (R Z2961 u123 123) u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z3553,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u86 Z1540 86),Z4074,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u112 Z2466 112)⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R Z3094 u59 59),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u18 Z1290 18),Z3639,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u98 Z1826 98),Z4165,(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2652⟩,⟨⟨(R u15 Z778 15),(R (R Z3227 u125 125) u128 128),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1412,Z3849,Z1412,Z1412⟩,(R u45 Z2083 45),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z2907 u88 88) u128 128),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 (R u86 Z1051 86) 87),Z3462,(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,⟨Z1503,Z3957,Z1503,Z1503⟩,(R u45 Z2335 45)⟩,⟨⟨Z498,Z2977,Z498,Z498⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),Z3578,(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨(R Z1628 u31 31),(R (R Z4119 u43 43) u107 107),(R Z1628 u31 31),(R Z1628 u31 31)⟩,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z671,(R (R Z3120 u123 123) u128 128),Z671,Z671⟩,⟨(R (R Z1363 u31 31) u59 59),Z3756,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R u45 (R u39 Z1866 39) 45),Z2678⟩,⟨⟨Z815,(R u63 Z3265 63),Z815,Z815⟩,⟨Z1439,Z3861,Z1439,Z1439⟩,(R u98 Z2148 98),Z2781⟩⟩,⟨⟨⟨(R u86 (R u72 Z287 72) 86),Z2912,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨(R u87 Z1063 87),Z3488,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1513,Z4046,Z1513,Z1513⟩,(R u112 Z2368 112)⟩,⟨⟨(R u15 Z524 15),Z2994,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1236,Z3593,Z1236,Z1236⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z4123 u43 43) u107 107),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩,Z2499⟩,⟨⟨Z718,(R Z3200 u61 61),Z718,Z718⟩,⟨Z1369,Z3803,Z1369,Z1369⟩,(R u98 Z1942 98),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨(R u112 (R u72 Z821 72) 112),(R u63 Z3271 63),(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨Z1453,Z3875,Z1453,Z1453⟩,Z2223,(R u86 Z2794 86)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z2947,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z3496,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1529,Z4063,Z1529,Z1529⟩,Z2374⟩,⟨⟨Z618,(R (R Z3016 u90 90) u114 114),Z618,Z618⟩,⟨Z1274,Z3614,Z1274,Z1274⟩,⟨(R u98 Z1736 98),Z4161,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z722,Z3223,Z722,Z722⟩,⟨Z1399,Z3829,Z1399,Z1399⟩,(R u112 Z2054 112),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z917,Z3325,Z917,Z917⟩,⟨(R (R Z1473 u31 31) u61 61),Z3883,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R u112 Z2266 112),(R u127 (R u87 Z2841 87) 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2872,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1023,Z3339,Z1023,Z1023⟩,⟨(R (R Z1499 u95 95) u125 125),Z3936,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R (R u45 Z2300 45) u47 47) u61 61)⟩,⟨⟨(R u65 Z450 65),(R (R Z2964 u123 123) u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),Z3572,(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨(R u86 Z1541 86),Z4075,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u112 Z2472 112)⟩,⟨⟨Z650,(R Z3096 u59 59),Z650,Z650⟩,⟨(R u18 Z1293 18),Z3641,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u98 Z1836 98),Z4167,(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2654⟩,⟨⟨(R u15 Z780 15),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1413,Z3854,Z1413,Z1413⟩,(R (R (R Z2112 u97 97) u107 107) u109 109),Z2753⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z2909 u88 88) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 (R u86 Z1053 86) 87),Z3463,(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,⟨Z1504,Z3959,Z1504,Z1504⟩,(R u45 Z2337 45)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2978,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),Z3579,(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R Z1629 u31 31),(R (R Z4120 u43 43) u107 107),(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z702,(R (R Z3122 u123 123) u128 128),Z702,Z702⟩,⟨(R (R Z1364 u31 31) u59 59),Z3763,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2679⟩,⟨⟨(R u72 Z817 72),(R u63 Z3266 63),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3866,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u98 Z2151 98),Z2782⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z2934 u59 59) u61 61),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u87 Z1064 87),Z3491,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1516,Z4049,Z1516,Z1516⟩,(R u112 Z2369 112)⟩,⟨⟨Z613,Z2997,Z613,Z613⟩,⟨Z1248,Z3595,Z1248,Z1248⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),Z4155,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩,Z2525⟩,⟨⟨Z719,(R Z3201 u61 61),Z719,Z719⟩,⟨(R (R Z1390 u95 95) u123 123),Z3806,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z2011,Z2700⟩,⟨⟨(R u112 Z822 112),(R u63 Z3273 63),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3880,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u112 Z2261 112),(R u86 Z2799 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z2948,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z3498,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1530,Z4064,Z1530,Z1530⟩,Z2375⟩,⟨⟨(R u15 Z621 15),(R (R Z3017 u90 90) u114 114),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3616,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u98 Z1739 98),Z4162,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u15 Z725 15),(R (R Z3224 u125 125) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1400,Z3830,Z1400,Z1400⟩,(R u112 (R u72 Z2055 72) 112),(R Z2748 u125 125)⟩,⟨⟨(R (R (R Z938 u3 3) u17 17) u23 23),Z3328,(R (R (R Z938 u3 3) u17 17) u23 23),(R (R (R Z938 u3 3) u17 17) u23 23)⟩,⟨Z1490,Z3884,Z1490,Z1490⟩,(R u112 Z2267 112),(R u127 Z2843 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R Z2880 u55 55),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23),Z3341,(R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23),(R (R (R (R Z1044 u5 5) u17 17) u22 22) u23 23)⟩,⟨Z1500,Z3939,Z1500,Z1500⟩,(R (R (R u45 Z2302 45) u47 47) u61 61)⟩,⟨⟨(R u65 Z452 65),Z2965,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z3574,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u86 Z1546 86),Z4078,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z652,(R (R Z3118 u123 123) u128 128),Z652,Z652⟩,⟨Z1341,Z3735,Z1341,Z1341⟩,(R u98 Z1837 98),Z2655⟩,⟨⟨(R u15 Z783 15),(R u127 Z3260 127),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1426,Z3858,Z1426,Z1426⟩,(R u34 Z2125 34),Z2755⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z2910 u88 88) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),Z3465,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1510,Z3960,Z1510,Z1510⟩,(R u45 Z2339 45)⟩,⟨⟨Z512,(R Z2991 u50 50),Z512,Z512⟩,⟨Z1200,Z3589,Z1200,Z1200⟩,⟨(R Z1630 u31 31),(R (R Z4121 u43 43) u107 107),(R Z1630 u31 31),(R Z1630 u31 31)⟩,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z706,Z3177,Z706,Z706⟩,⟨(R (R Z1366 u31 31) u59 59),Z3787,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R u34 Z1916 34),Z2690⟩,⟨⟨(R u112 (R u72 Z818 72) 112),(R u63 Z3268 63),(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨Z1447,Z3873,Z1447,Z1447⟩,(R u98 Z2157 98),(R u86 Z2783 86)⟩⟩,⟨⟨⟨(R u72 (R Z401 u71 71) 72),(R (R Z2935 u59 59) u61 61),(R u72 (R Z401 u71 71) 72),(R u72 (R Z401 u71 71) 72)⟩,⟨Z1069,Z3493,Z1069,Z1069⟩,⟨(R Z1525 u22 22),(R (R Z4054 u43 43) u107 107),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u112 Z2370 112)⟩,⟨⟨Z616,Z3003,Z616,Z616⟩,⟨(R Z1259 u17 17),Z3596,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),Z4157,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z720,Z3221,Z720,Z720⟩,⟨Z1394,Z3823,Z1394,Z1394⟩,(R u112 Z2051 112),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u112 (R u72 Z823 72) 112),Z3317,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3881,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u112 Z2262 112),(R u127 Z2834 127)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z2959 u123 123) u125 125),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z3521,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u86 Z1534 86),(R (R Z4068 u43 43) u107 107),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u112 Z2462 112)⟩,⟨⟨(R u45 Z628 45),Z3071,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1283 u81 81) u90 90),Z3619,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4163,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R Z2641 u123 123)⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z3225 u125 125) u128 128),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1401,Z3835,Z1401,Z1401⟩,(R u112 (R u72 Z2057 72) 112),(R Z2750 u125 125)⟩,⟨⟨(R u87 Z960 87),Z3333,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3885,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u112 Z2268 112),(R u127 (R u87 Z2847 87) 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441957 ok2441957)
