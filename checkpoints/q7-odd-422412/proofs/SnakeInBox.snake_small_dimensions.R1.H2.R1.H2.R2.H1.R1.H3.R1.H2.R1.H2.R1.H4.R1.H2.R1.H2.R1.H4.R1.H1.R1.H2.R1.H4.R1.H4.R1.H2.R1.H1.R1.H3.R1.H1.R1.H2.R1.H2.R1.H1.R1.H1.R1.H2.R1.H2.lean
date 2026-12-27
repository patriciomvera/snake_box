import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 827422) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 5436448843) (lf 64329148424243)) (node (node (lf 936845489248239752) (lf 14362001475) (lf 936845489248239752) (lf 936845489248239752)) (lf 92484965266054652776169490) (lf 133605092909203) (lf 3522845)) (node (lf 1269787) (lf 101717040857256) (lf 51133398212635) (lf 3260753)) (node (lf 417827) (lf 1876181) (lf 893029) (lf 3473791))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 14832738445) (lf 958517)) (node (node (lf 12013707411) (lf 15369617486) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 6241820693) (lf 3309867)) (node (lf 120409073885339) (lf 103366643761306) (lf 6241869901) (lf 3375457)) (node (lf 1026919682631073954) (lf 127008023060679) (lf 127558852821190) (lf 9664503824))) (node (node (node (lf 106507) (lf 13087653934) (lf 106507) (lf 106507)) (lf 3288719403) (lf 5436465229) (lf 208914994790460)) (node (node (lf 30238650343447) (lf 15436914790) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 12617996333166656798742) (lf 3522871)) (node (lf 121506572181645) (lf 103916399599773) (lf 121510263619740) (lf 3359083)) (node (lf 127004935774343) (lf 5436416009) (lf 1630362445917470794) (lf 119856968712216))) (node (node (node (lf 5301985297) (lf 15369420854) (lf 5301985297) (lf 5301985297)) (lf 11215841098488869093392) (lf 63228026200147) (lf 3547567)) (node (lf 118209782145171) (lf 101167352037526) (lf 5973401625) (lf 3260741)) (node (lf 2214846489) (lf 1630403) (lf 1585318752055656480) (lf 3424633)) (node (lf 3825541129) (lf 58829979623499) (lf 7315497005) (lf 119857237147676)))) (node (node (node (node (lf 1335431) (lf 16241279006) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 6241787981) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 1876035) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 8929188018558074372242) (lf 3490079)) (node (lf 32437673615379) (lf 33539064487963) (lf 12765570287405265141786) (lf 3342675)) (node (lf 1466531) (lf 56630151028807) (lf 1941733) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 1876003) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 44535523139655) (lf 7852597305)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 16443416787) (lf 3522863)) (node (lf 119859250954395) (lf 4094124085) (lf 6241869901) (lf 3514795)) (node (lf 56628540153895) (lf 118211393151111) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 97318524510375) (lf 5436416017) (lf 3162371)) (node (node (lf 47830836371475) (lf 133056342933606) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 119311441649815) (lf 3506491)) (node (lf 8117414157133615939732) (lf 4094107681) (lf 778271) (lf 3309933)) (node (lf 127005875298439) (lf 14027399367) (lf 1630361895557480490) (lf 128653061865496))) (node (node (node (lf 3154370567) (lf 12482797626) (lf 3154370567) (lf 3154370567)) (lf 11879702697) (lf 63228026183699) (lf 3178773)) (node (lf 1253401) (lf 3825655849) (lf 5973385241) (lf 3211591)) (node (lf 2214830105) (lf 630857) (lf 1859683) (lf 3187075)) (node (lf 11342766217) (lf 99739700883462732043010058) (lf 130307900154029) (lf 128653330300956)))) (node (node (node (node (lf 106663500726406) (lf 12215148598) (lf 106663500726406) (lf 106663500726406)) (lf 1053937981860438178) (lf 14027432139) (lf 134156727894194)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 133602810945683) (lf 5973385299) (lf 3227941)) (node (lf 50031738740763) (lf 11584825526706189451290) (lf 120960977617098) (lf 3490135)) (node (lf 1384611) (lf 56630151012359) (lf 57731273482279) (lf 95667175669776))) (node (node (node (lf 84122371432583) (lf 15436374118) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 12322848423588720623686) (lf 206715971502136)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 14564368533) (lf 3277107)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 761933) (lf 3309923)) (node (lf 56628540137479) (lf 8486430125394151096454) (lf 15638257865) (lf 10939990040))) (node (node (node (lf 112710479126669) (lf 133052584837166) (lf 112710479126669) (lf 112710479126669)) (lf 11812593830) (lf 14027448521) (lf 3260675)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 118761685926038) (lf 3408193)) (node (lf 18144022454295) (lf 175925887434784) (lf 6376054863) (lf 3359091)) (node (lf 1384489) (lf 14564335817) (lf 129207851638955) (lf 10940022812))) (node (node (node (lf 9961593105863934033926) (lf 119859250413626) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1466419) (lf 120410953392339) (lf 3293463)) (node (lf 119307280507029) (lf 3825655833) (lf 119311441764505) (lf 3244363)) (node (lf 270353) (lf 1646787) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 12416524425) (lf 129206509478091) (lf 1941713) (lf 11677319198)))) (node (node (node (node (lf 188423) (lf 1335363) (lf 188423) (lf 188423)) (lf 3288703019) (lf 14832771277) (lf 958579)) (node (node (lf 5570256915) (lf 16241942642) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 6241853525) (lf 3162407)) (node (lf 85232590831888008332066826) (lf 102816351084699) (lf 990912328639266970) (lf 3440987)) (node (lf 1876137) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 13087408144))) (node (node (node (lf 110512261243017) (lf 16241680498) (lf 110512261243017) (lf 110512261243017)) (lf 15906218125) (lf 13960339658) (lf 7852630077)) (node (node (lf 99516339658901) (lf 126458467762266) (lf 99516339658901) (lf 99516339658901)) (lf 16443154611) (lf 48934106587159) (lf 3408183)) (node (lf 103914386186381) (lf 4094009373) (lf 121510733389981) (lf 3506535)) (node (lf 96218610196615) (lf 5973286983) (lf 1925227) (lf 10201096216))) (node (node (node (lf 2080514055) (lf 113261912113206) (lf 2080514055) (lf 2080514055)) (lf 3288719401) (lf 14027399313) (lf 3350935)) (node (lf 118207768879251) (lf 828762948696850582) (lf 5973401685) (lf 3547567)) (node (lf 10551960966121102983190) (lf 581699) (lf 6241853473) (lf 3539315)) (node (lf 7046766631) (lf 15638012041) (lf 129207784521898) (lf 10469531676))) (node (node (node (lf 114910844559501) (lf 128655343566906) (lf 114910844559501) (lf 114910844559501)) (lf 32439284424723) (lf 120410819158163) (lf 3244315)) (node (lf 7969822190145161576596) (lf 466985) (lf 119311374549144) (lf 3457359)) (node (lf 10805772432) (lf 1745097) (lf 8929278099347788546210) (lf 3359103)) (node (lf 1400875) (lf 1053955576194228418) (lf 15638077617) (lf 1597470))))) (node (node (node (node (node (lf 155659) (lf 1875998) (lf 155659) (lf 155659)) (lf 90067113590792198824411146) (lf 6241755211) (lf 63228563054643)) (node (node (lf 936845490254913676) (lf 14362894422) (lf 936845490254913676) (lf 936845490254913676)) (lf 92487031301390908245950482) (lf 133605361344659) (lf 3359007)) (node (lf 32437673631771) (lf 101716906541208) (lf 12765570287955625001034) (lf 3162451)) (node (lf 811043) (lf 1026937276964864194) (lf 958565) (lf 3506559))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 15906480269) (lf 134706483601589)) (node (node (lf 14161191059) (lf 126457662455886) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 7852433429) (lf 3326251)) (node (lf 120409073868947) (lf 846779546229620890) (lf 761947) (lf 3408225)) (node (lf 1368103) (lf 118210990497927) (lf 127558852821158) (lf 15369109520))) (node (node (node (lf 221195) (lf 113261375242286) (lf 221195) (lf 221195)) (lf 3288719399) (lf 5436465225) (lf 208914994659388)) (node (node (lf 47830836387863) (lf 15705350250) (lf 47830836387863) (lf 47830836387863)) (lf 16443220149) (lf 12617996332616565440534) (lf 3359035)) (node (lf 121508719730829) (lf 103916332548268) (lf 778331) (lf 3391851)) (node (lf 100617059360903) (lf 7047159881) (lf 1630362445917470762) (lf 10201374744))) (node (node (node (lf 3154370571) (lf 126456051843126) (lf 3154370571) (lf 3154370571)) (lf 97318524526737) (lf 63228026216531) (lf 3383707)) (node (lf 118209782145159) (lf 100617260679318) (lf 5973401673) (lf 3293509)) (node (lf 2214846481) (lf 1663171) (lf 1585318752055590944) (lf 3449251)) (node (lf 7046897705) (lf 58829979639883) (lf 13429720636300764741676) (lf 10469810204)))) (node (node (node (node (lf 1597575) (lf 11677319203) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 7315529805) (lf 1666395090623021106)) (node (node (lf 1543675923) (lf 1597541) (lf 1543675923) (lf 1543675923)) (lf 133602945179827) (lf 8929206032956583854226) (lf 3522847)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 121510733439179) (lf 3359063)) (node (lf 1859747) (lf 56630687899719) (lf 2007269) (lf 9663922192))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 5436465227) (lf 7852466233)) (node (node (lf 12013756563) (lf 14362124374) (lf 12013756563) (lf 12013756563)) (lf 3825639445) (lf 14295916693) (lf 3211569)) (node (lf 119859250946194) (lf 4094124077) (lf 6241869853) (lf 3539297)) (node (lf 30239724199943) (lf 127007486173319) (lf 7047274569) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 15369355310) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 12396576851988690042896) (lf 3187075)) (node (node (lf 30238650327047) (lf 133056611369066) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 118211661586583) (lf 3522875)) (node (lf 8117414157133615939724) (lf 4094042145) (lf 6376087639) (lf 3342701)) (node (lf 6715398561535624495238) (lf 14564270279) (lf 130307900334283) (lf 133051108442136))) (node (node (node (lf 5301854215) (lf 13087752250) (lf 5301854215) (lf 5301854215)) (lf 11879702673) (lf 102157552558725185994768402) (lf 3277077)) (node (lf 31338296188951) (lf 3825655833) (lf 729161) (lf 3342663)) (node (lf 270365) (lf 696393) (lf 63229100089443) (lf 3219847)) (node (lf 15637749927) (lf 99740291179273090748661770) (lf 1067481769849749676) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 1053944578930204834) (lf 14832738507) (lf 134156727763122)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 6241820755) (lf 3260709)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 990912328639266970) (lf 3539287)) (node (lf 1482915) (lf 56630687883271) (lf 57731273252903) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 15704342563) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 114912858300615) (lf 206715971371064)) (node (node (lf 10182981059645553156114) (lf 133055269191766) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622771) (lf 16443482325) (lf 3309875)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 6241755165) (lf 3342691)) (node (lf 88858040197222780681601030) (lf 8486466154191170060422) (lf 15638257833) (lf 95667712540696))) (node (node (node (lf 112161729937549) (lf 102266795671606) (lf 112161729937549) (lf 112161729937549)) (lf 11745444006) (lf 114912858284177) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 1396146124410372118) (lf 118761685827734) (lf 3440961)) (node (lf 2214846491) (lf 175925887369248) (lf 6376054815) (lf 3391859)) (node (lf 3288670247) (lf 14027399305) (lf 129758144512202) (lf 95667980976156))) (node (node (node (lf 1187857) (lf 12483076154) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 133605092925651) (lf 3375385)) (node (lf 119309428007061) (lf 3825639449) (lf 119311441666201) (lf 3342667)) (node (lf 88521223381137) (lf 1679555) (lf 133606435250403) (lf 3441021)) (node (lf 15637881001) (lf 129207314784459) (lf 1941681) (lf 12214255646)))) (node (node (node (node (lf 319495) (lf 1597603) (lf 319495) (lf 319495)) (lf 4094009387) (lf 15906513101) (lf 7852679253)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 6863008549520194945170) (lf 7852466261) (lf 3260711)) (node (lf 85232590957988797898440714) (lf 846779546229620890) (lf 120410617757850) (lf 3490139)) (node (lf 1482925) (lf 118211393167559) (lf 1612345298024710182) (lf 113259361976336))) (node (node (node (lf 900803498022609030) (lf 100067235512366) (lf 900803498022609030) (lf 900803498022609030)) (lf 8707709976289488486540) (lf 13960339654) (lf 7852499005)) (node (node (lf 117108525703317) (lf 128657491050586) (lf 117108525703317) (lf 117108525703317)) (lf 12685090997) (lf 47834326425623) (lf 3424567)) (node (lf 121506572230797) (lf 499757) (lf 121510666338508) (lf 3211625)) (node (lf 127005338443943) (lf 7047028807) (lf 59930565173323) (lf 13087473688))) (node (node (node (lf 5301739527) (lf 117659958689846) (lf 5301739527) (lf 5301739527)) (lf 3288719377) (lf 1728595) (lf 3449251)) (node (lf 100615582834823) (lf 101167352135846) (lf 5973401685) (lf 3178821)) (node (lf 1318945) (lf 614467) (lf 6241787937) (lf 3252619)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 1941613) (lf 13087506460))) (node (node (node (lf 114910844690577) (lf 133053390143546) (lf 114910844690577) (lf 114910844690577)) (lf 63225878470707) (lf 133604958691475) (lf 3293467)) (node (lf 7969822186296669536392) (lf 466969) (lf 119311240331416) (lf 3490127)) (node (lf 1335331) (lf 1876169) (lf 1876069) (lf 3383707)) (node (lf 58827026571307) (lf 1053962173263995074) (lf 1712305) (lf 13825064990))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874334) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 7315497035) (lf 1666395641519816786)) (node (node (lf 936845490254913672) (lf 14630469699) (lf 936845490254913672) (lf 936845490254913672)) (lf 92487031319405306755432466) (lf 8929206034056162730178) (lf 3408159)) (node (lf 50029859676187) (lf 1531963) (lf 12765570287955625000986) (lf 3277139)) (node (lf 1368227) (lf 1630279) (lf 1876195) (lf 3539327))) (node (node (node (lf 11208302727) (lf 14630469667) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 8707854109071898132620) (lf 134705476960436)) (node (node (lf 10403111059) (lf 128656685744206) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 14564368595) (lf 3359023)) (node (lf 102265051635858) (lf 102816283967642) (lf 6241869853) (lf 3440993)) (node (lf 30239724216359) (lf 127007083520135) (lf 127558852591782) (lf 126453501706256))) (node (node (node (lf 352267) (lf 117659421818926) (lf 352267) (lf 352267)) (lf 3154468903) (lf 5436465169) (lf 208914457788476)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 119311441748167) (lf 3391803)) (node (lf 6936696433977169445004) (lf 103915929829532) (lf 778327) (lf 3457387)) (node (lf 127005875364007) (lf 7047028745) (lf 1630362445917274154) (lf 15369175064))) (node (node (node (lf 5301854219) (lf 128655075131446) (lf 5301854219) (lf 5301854219)) (lf 11879702701) (lf 50033618214931) (lf 3244303)) (node (lf 819738705199775878) (lf 1515577) (lf 5973401625) (lf 3342661)) (node (lf 2214846481) (lf 1728707) (lf 1585318751787155488) (lf 3506553)) (node (lf 11879653543) (lf 50033081278475) (lf 15906726093) (lf 15369207836)))) (node (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 5436448781) (lf 133605898215603)) (node (node (lf 1812111379) (lf 1876163) (lf 1812111379) (lf 1812111379)) (lf 102816485367955) (lf 8929206034056095482002) (lf 3178789)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 121510733373595) (lf 3408215)) (node (lf 434217) (lf 56630687948871) (lf 1892455) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 5436465223) (lf 7047159865)) (node (node (lf 14161240211) (lf 15369683030) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 14832836821) (lf 3244337)) (node (lf 1286173) (lf 4094124061) (lf 761941) (lf 3162467)) (node (lf 56628540203047) (lf 127008023044231) (lf 7047274537) (lf 10200793112))) (node (node (node (lf 5033517067) (lf 126455514972206) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 14027448525) (lf 3195139)) (node (lf 47830836371463) (lf 1396146674501828646) (lf 118761685926086) (lf 3350935)) (node (lf 8117414155484147122316) (lf 3825606689) (lf 6376087631) (lf 3285391)) (node (lf 8486285992611741450374) (lf 15638012103) (lf 130307900334251) (lf 10469228572))) (node (node (node (lf 5301985287) (lf 113262180548666) (lf 5301985287) (lf 5301985287)) (lf 11879686289) (lf 102158438002440724053245970) (lf 3211543)) (node (lf 84628054252200188107210772) (lf 466999) (lf 5973286937) (lf 3424585)) (node (lf 2214797329) (lf 696397) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 12416589993) (lf 99740291233316286277107722) (lf 1941737) (lf 286750)))) (node (node (node (node (lf 73735) (lf 12483584058) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 15906480331) (lf 133605831098546)) (node (node (lf 5570224147) (lf 15705071722) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 7852433491) (lf 3309861)) (node (lf 50031738707979) (lf 103916399648939) (lf 120960977617050) (lf 3359067)) (node (lf 1417385) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 102264245534736))) (node (node (node (lf 92919001391241) (lf 15704809578) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 114363102478534) (lf 206715166064696)) (node (node (lf 86321931657363) (lf 14630559834) (lf 86321931657363) (lf 86321931657363)) (lf 12685058227) (lf 16443416725) (lf 3326259)) (node (lf 103914654638235) (lf 4094124061) (lf 761885) (lf 3424615)) (node (lf 88859811120682653817520134) (lf 1646665) (lf 15638012073) (lf 100065759117336))) (node (node (node (lf 112161730035853) (lf 12214362166) (lf 112161730035853) (lf 112161730035853)) (lf 1450033) (lf 14027448465) (lf 3293443)) (node (lf 84023517546404981246148614) (lf 101717107957927) (lf 118211594469526) (lf 3506497)) (node (lf 2214846487) (lf 175925618933792) (lf 6375989279) (lf 3424627)) (node (lf 3825541159) (lf 15638143177) (lf 129758144512170) (lf 100066027552796))) (node (node (node (lf 5436088337) (lf 15369453626) (lf 5436088337) (lf 5436088337)) (lf 63225610018867) (lf 118211795902611) (lf 3490073)) (node (lf 6789122479188201341064) (lf 466997) (lf 119311374647496) (lf 3359055)) (node (lf 10805805208) (lf 1745091) (lf 8634112179769926238370) (lf 3506557)) (node (lf 15637749897) (lf 129207314800843) (lf 1908945) (lf 12482723870)))) (node (node (node (node (lf 581639) (lf 13825064995) (lf 581639) (lf 581639)) (lf 7315234859) (lf 14027432077) (lf 7852679221)) (node (node (lf 10134659219) (lf 119860592590926) (lf 10134659219) (lf 10134659219)) (lf 8929043885775664726162) (lf 5973385237) (lf 3309863)) (node (lf 102814874558611) (lf 103366643826858) (lf 1810525) (lf 3539291)) (node (lf 1876141) (lf 127007486189767) (lf 128108608413863) (lf 117657408552976))) (node (node (node (lf 900812294115631238) (lf 102266258800686) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 13893189830) (lf 7315628093)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 12617996333166656897094) (lf 3473719)) (node (lf 121508719730843) (lf 499741) (lf 121510666338460) (lf 3309929)) (node (lf 100616656707719) (lf 5973352521) (lf 59930565173291) (lf 113259898847256))) (node (node (node (lf 3154370577) (lf 119858981978166) (lf 3154370577) (lf 3154370577)) (lf 3288702993) (lf 50033618231379) (lf 3482023)) (node (lf 118207768879239) (lf 101167352135830) (lf 5973401673) (lf 3195205)) (node (lf 2214846493) (lf 680003) (lf 5973352481) (lf 3375481)) (node (lf 3288670217) (lf 1663051) (lf 7315742797) (lf 113260167282716))) (node (node (node (lf 792721505079361672) (lf 13825065027) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225610002451) (lf 133605361377491) (lf 3391773)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 1794139) (lf 3178833)) (node (lf 319523) (lf 1745101) (lf 827491) (lf 3408255)) (node (lf 58827831877675) (lf 1053962173398212802) (lf 129757943038128) (lf 14362001438))))) (node (node (node (node (node (lf 1204359) (lf 15704342558) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 5167996941) (lf 1666395641519816754)) (node (node (lf 7674638256168252833928) (lf 14631329882) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 8043744303020015894674) (lf 3440927)) (node (lf 50031738724379) (lf 33539064487979) (lf 12765570287955624935450) (lf 3293523)) (node (lf 1400995) (lf 47834058006599) (lf 1908965) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 14631067738) (lf 13355786375) (lf 13355786375)) (lf 7315234829) (lf 1695823) (lf 7852597337)) (node (node (lf 12013723795) (lf 133054732320846) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 14832804051) (lf 3457327)) (node (lf 119857237680274) (lf 1548349) (lf 6241869909) (lf 3490145)) (node (lf 56628003282983) (lf 127008023109831) (lf 127008761233574) (lf 128652524994576))) (node (node (node (lf 614411) (lf 119858445107246) (lf 614411) (lf 614411)) (lf 1360113478899417126) (lf 5436448785) (lf 3129438)) (node (node (lf 30238650327059) (lf 16242221170) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796967) (lf 119311441748119) (lf 3440955)) (node (lf 8117288054694580748428) (lf 4094107697) (lf 778319) (lf 3244397)) (node (lf 127005338427527) (lf 99135754527527676485877768) (lf 13355929156955920744490) (lf 126454038577176))) (node (node (node (lf 5301985291) (lf 133053121708086) (lf 5301985291) (lf 5301985291)) (lf 97318524493969) (lf 63227757748243) (lf 3490065)) (node (lf 963853893275631750) (lf 3825655861) (lf 729173) (lf 3162439)) (node (lf 270367) (lf 1859779) (lf 1585317652275527712) (lf 3539321)) (node (lf 12416524455) (lf 58829979607051) (lf 15906726061) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 7315628109) (lf 134156727894226)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 133603213615283) (lf 1744981) (lf 3195173)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 120410684874907) (lf 3424599)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 57731273482311) (lf 10939924496))) (node (node (node (lf 891803995751907463) (lf 15435874339) (lf 891803995751907463) (lf 891803995751907463)) (lf 15906218155) (lf 5302214727) (lf 206715971502168)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 16443449557) (lf 3162419)) (node (lf 33537319477275) (lf 499771) (lf 6241820701) (lf 3228003)) (node (lf 56628003266567) (lf 7896134315035445444742) (lf 13282128667113555558440) (lf 10200834072))) (node (node (node (lf 95118293082253) (lf 128654538260526) (lf 95118293082253) (lf 95118293082253)) (lf 11812593834) (lf 114912858316945) (lf 3227907)) (node (lf 47832447049751) (lf 1396146674501828630) (lf 972895731106496662) (lf 3375425)) (node (lf 8117414157133615890572) (lf 175925887434800) (lf 6376087583) (lf 3482023)) (node (lf 8486322021408760414342) (lf 13490512009) (lf 130307900137643) (lf 10469269532))) (node (node (node (lf 5301985311) (lf 117660227125306) (lf 5301985311) (lf 5301985311)) (lf 11879653521) (lf 102158438020455122562727954) (lf 3277079)) (node (lf 84628054252200188107210760) (lf 3825655849) (lf 729113) (lf 3162443)) (node (lf 270361) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 11879653513) (lf 120410416455883) (lf 15906709681) (lf 1335326)))) (node (node (node (node (lf 2617319431) (lf 1597475) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 13758980237) (lf 2007157)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 5704933397) (lf 3326245)) (node (lf 85231410240267290920763402) (lf 103916399583387) (lf 120960977551514) (lf 3391835)) (node (lf 1482921) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 16241279011) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 114363102478534) (lf 7852630109)) (node (node (lf 117108257235091) (lf 15369715802) (lf 117108257235091) (lf 117108257235091)) (lf 12148170901) (lf 1761367) (lf 3359031)) (node (lf 121506840682651) (lf 499765) (lf 121510733455517) (lf 3457383)) (node (lf 100617059377319) (lf 5436416071) (lf 1049465172316979368) (lf 102264782405656))) (node (node (node (lf 2080514059) (lf 13087719478) (lf 2080514059) (lf 2080514059)) (lf 3288719405) (lf 14027432081) (lf 3326211)) (node (lf 100615582834835) (lf 101717107957911) (lf 1777753) (lf 3522881)) (node (lf 2080595991) (lf 1597507) (lf 6241853521) (lf 3506547)) (node (lf 2751782921) (lf 14564270217) (lf 129758144315562) (lf 102265050841116))) (node (node (node (lf 82209907429036952849055752) (lf 126456320278586) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 63225878454323) (lf 133605361361107) (lf 3522841)) (node (lf 7969714099905612644488) (lf 3825541145) (lf 119311374647448) (lf 3408207)) (node (lf 10805805200) (lf 1679561) (lf 8929260084949279064226) (lf 3539325)) (node (lf 8560118009301034123400) (lf 981897982156300482) (lf 1908913) (lf 548894)))) (node (node (node (node (lf 4764917767) (lf 13825761358) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 15906611405) (lf 958549)) (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 7852499029) (lf 3244331)) (node (lf 120407060603027) (lf 103366643826842) (lf 6241869909) (lf 3318163)) (node (lf 1876149) (lf 113812943986823) (lf 127008828350631) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189349415) (lf 1712209) (lf 208914994790492)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 16443187381) (lf 12617996333166656897046) (lf 3506487)) (node (lf 121508719763613) (lf 103916399665309) (lf 121510666272924) (lf 3342697)) (node (lf 127005875314855) (lf 7047094345) (lf 58830516477995) (lf 117657945423896))) (node (node (node (lf 5301854225) (lf 12214640694) (lf 5301854225) (lf 5301854225)) (lf 3288670225) (lf 63227757764691) (lf 3514795)) (node (lf 118209782161559) (lf 828762948696850582) (lf 729175) (lf 3227973)) (node (lf 2214846489) (lf 811075) (lf 1585318752055656528) (lf 3408249)) (node (lf 7046832169) (lf 50033081294923) (lf 7315742765) (lf 117658213859356))) (node (node (node (lf 936836693155217544) (lf 13826023502) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225878437907) (lf 120410953375891) (lf 3490077)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 51133398278171) (lf 3211601)) (node (lf 352291) (lf 1876173) (lf 860261) (lf 3441023)) (node (lf 58827831894059) (lf 1679437) (lf 1990771) (lf 14630469662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0a466c47d0999 0x10fc21c48cf87a2 0x1a0e3bd868291a3 0x13bc3e348d38d9e) (w 0x235e3bd86ce91ab 0x10e246cc11102b1 0x198436b48db889e 0x1d8246ec3550daf)) (q (w 0x238636988df8ec6 0xe0a471c5730b41 0x1dec35248e589e6 0x1d843b187248d4b) (w 0x18cc474c56511cf 0x59c2a4856491d7 0x23be341872091db 0x23c633187790c8d))) (q (q (w 0x1c82479c77b0eb9 0x23bc47648f58ef6 0x1c843bd877891ef 0x159447dc64711f3) (w 0x1b0e3bd86c291fb 0x1c7c34a48ff8e42 0xdbc480c18f0dc6 0x18cc478875c9207)) (q (w 0x241e32e8736920b 0x23dc0ac49098b36 0x23ce47986b691ef 0x10f2485c3f50a21) (w 0xb9416e490d870a 0x24461d4843c921f 0x233a489c47d0a21 0x245e21d89158822)))) (q (q (q (w 0xe0a48cc4110875 0xb72227c44f08a6 0xb8a229c0d7052e 0x246e14b86150b3e) (w 0x199a345c6610d15 0x83412946678e52 0x91a48fc1c3123b 0xa5416e4921835a)) (q (w 0x249621f843a9247 0x191a493c2950639 0x1a2432f89298f06 0x24b61c2843a9257) (w 0x2f416e492f897a 0x166c0d182e29263 0x24d606e84d29267 0xb6a48bc9170879))) (q (q (w 0x24de0df85a503e6 0x24e62a185490ffd 0x4249dc1c70b49 0x1aba49ec1890532) (w 0xa0c34686af8ed2 0xbb4166493f831e 0x1344257860e9283 0x16742db494388e6)) (q (w 0xcbc1a74945879a 0x252615f8624928f 0x252e1e483d109a5 0xf241d8844d0705) (w 0x253e132824e929b 0x1b3a4a8c2b30535 0x7142d149538d86 0x1dbc3b8872292ab))))) (q (q (q (q (w 0x220c411801092af 0x256e331876c92b3 0x1c9a4aec2ff01e9 0x258636a895f8e52) (w 0x1bea4b1c74f0df1 0x196c35d46fb8e52 0x1aee47785628cb7 0x25963b787710da1)) (q (w 0x424b3c54b0ffd 0x1dec38a4969823e 0x1b224b6c72112d7 0x1dc4362496f8cbe) (w 0x25be4b7871a92e3 0x21ac40a896910e1 0x221c413801092d3 0x25a4090811d104f))) (q (q (w 0x21ac40a801092d3 0x25ce1d38434902b 0x23924bac77f0c8d 0x197435348e589e2) (w 0x1fec2a9889a92ef 0x15542a887fc92f3 0x20b4008497992f2 0xd8c1b28510905b)) (q (w 0x25f63bd86b692f7 0x1b3a470c8e10c65 0x9c4186497f92fa 0x15f42c085c09303) (w 0x26163b1870e9307 0x1dec38549878d0e 0x1a1a4c5c75d1313 0x2044008498d8cb6)))) (q (q (q (w 0x1d3c3c0481190ae 0x1aa2353c6470d4e 0xbb442d46a98cc2 0x26460e282e2931f) (w 0x1c824c9c4df10b5 0x1dc43b749959312 0x197e32f8688932f 0x1a4c14286530d61)) (q (w 0x22b441181a08ca7 0x1a4e36d836e8d13 0x19660c786590d2d 0xaae1b782ab1201) (w 0x161434bc58b0c21 0x24064b083529047 0xb8a4ccc47f09a1 0x13524cdc1850312))) (q (q (w 0x175a4cec36106ca 0x2ac008499f841a 0x268e4b886b89343 0x9424d2c5730ba9) (w 0x1dec37a49a7838a 0x1c5a4d4c7210deb 0x26b638689ab8ee2 0x10ea4d7c5730c29)) (q (w 0xe6c21d49b1874e 0x6ec2d985a49367 0x26de1b083b2936b 0x22a24b3c9670ff9) (w 0x259e4b385530a9e 0x22e24dcc1c504a5 0x235c3bc49bb88c6 0xcf446bc64706a6)))))) (q (q (q (q (q (w 0x26fe19e87d2937b 0x27061b083670b4d 0x270e40688410021 0x266e4ce899b0021) (w 0x207e43f881f0021 0x27162a285490ff9 0x20244e3c56b100d 0x272e2a488029393)) (q (w 0x183a4e6c5490fdd 0x13424e7c5850b16 0x274e27889d188ea 0x1e0a0e6c1850399) (w 0xa4c16e47838e52 0x137c42249d581ae 0x8ac11b85d693af 0x1d063bd874093b3))) (q (q (w 0xd524edc3ab0875 0x95412849dd84b6 0x1d563b1875493bf 0x1b3c4f0c77b0ea1) (w 0x27961d4843a93c7 0x133e1b08365099d 0x2596321896506a1 0x5ac29a89e7867a)) (q (w 0x1d464ad875093d3 0xf6a2b3c8e70acd 0x1d7431a495b83e6 0x27b6361875c93d7) (w 0xc7a2f5c5890bd5 0x93a4f7c2b30576 0x1b3c1a849f1840e 0xd444a9830c93e7)))) (q (q (q (w 0x27de3b4864893eb 0x27e60c780050d1a 0x18c24fdc1fb0402 0x186c31949fd8b52) (w 0x27fe27786328c37 0x1d4a500c327063d 0xf5c01e47538ee2 0x192c32480049407)) (q (w 0x198c35b82ce8c93 0x10ea325c75d04e2 0x18643044a058056 0xb444798634940f) (w 0x84e11482129413 0x20ea505c953061d 0xbc43d64a0d85da 0x28462288382941f))) (q (q (w 0x1b2a509c27b0625 0xcd432146618cc2 0xfd42e946cb8a6a 0x27fe17889fe942b) (w 0x27fa50bc3f51221 0x166a2b3c4ef0ace 0x16142bb4a19835a 0x1b0c3b645778316)) (q (w 0x197632e86bc9437 0xd5235ec3f50879 0x15243fd4a1d85da 0x24e41fa8a1f8a8e) (w 0x288e0fc82529443 0x1eb2512c20d049d 0x15243f94a278a92 0x28ae13d860a9453))))) (q (q (q (q (w 0x28b6091847f0a35 0x273400885490ff1 0x28be2a487f0939b 0x201a518c1230a29) (w 0x1d3c3a24a338a92 0x8ac118824e8e8b 0x7960f2824e946b 0x166c166865d0e6d)) (q (w 0x1cde13d830c8cbb 0x1d0a51bc1ff0b89 0x114421d47438ee2 0x28ee330830a9473) (w 0x28f61b183650a35 0x1b6c381c7690e05 0x1bbe3b486ee947f 0x7da520c3f50a35))) (q (q (w 0xc92521c3cf079a 0xafc1814a4583f2 0x292623e851a948f 0x10f2525c7630e69) (w 0xb426a4a4d874e 0x12b41c14a4f8052 0x10644a584d114a3 0x294e1cd84349297)) (q (w 0x135252ac02d09a5 0x9c41714a578752 0x296e3b8870c94b3 0x10f24d1c9a3059d) (w 0x79c0e64a5d86c2 0xb8c530c2dd14bf 0x1eec3d8801094c7 0x29761b18a5c8f63)))) (q (q (q (w 0x268e509827b1345 0x198e331876d0c89 0xdbc00289f70db5 0x9cc13c89f893ef) (w 0x299616186249427 0x18420c8c1910021 0xa541714a678ad2 0x29ae14a832494d3)) (q (w 0x29b642185511089 0x29be422854b108d 0x210a2bac5850ae9 0x24042b04a718a8e) (w 0x14f41be853e9203 0x14fe23e84d08a7b 0x183a539c8e51269 0x11dc28a8a758966))) (q (q (w 0x29e61fa843494ef 0x29ee26a83cb09a1 0x63a53ec05d0f25 0x38c00846538ca6) (w 0x12bc3124a7f81c2 0x1452540c61309a2 0x1852541c51b0826 0x167c2bb4a85852a)) (q (w 0x2a2614482dc950f 0x2412545c7710d09 0x23ec2b04a8d8c32 0x2a464d5877c951f) (w 0x148c549c6470a06 0xf944fb4a958a86 0xfe428843e587be 0x2a6619e8350952f))))))) (q (q (q (q (q (q (w 0x1c52470c8e106a1 0x18ba331c5030cc6 0x168430785a90c2e 0x9c1e7803e9537) (w 0x2a2e5458716953b 0x1176232845d13ed 0x11961f181050a0d 0x2a7e2b083490c65)) (q (w 0x2a8615c82c30639 0xfda551c10302b1 0x2a961b1838308e2 0x141a553c3a709a9) (w 0x7941294aa98a46 0x175411485fc83cb 0x1df43234aab8bce 0x2abe1ee8438955b))) (q (q (w 0x2ac6282896d0ac1 0x1fc2559c2950c21 0x179c0d04ab582ce 0x10c255cc623156f) (w 0xb3a55dc5651352 0x16cc2d14abd931a 0x1592560c1bf157f 0x13bc2b04ac38886)) (q (w 0x2b1e2918a8e958b 0x1e0e32387830e21 0x24ac46c4ac98982 0x2b2e39185609257) (w 0xb82566c535151d 0x1df2567c1bd05fe 0x191c3bec76f0ee2 0x148c569c63f15a3)))) (q (q (q (w 0x1b941b74ad58c2e 0x56c07c87b28dcb 0x158426082e501d6 0x1d7c391870d0c66) (w 0x148c31f876f0ee2 0x3ae30b84af096a 0x68256bc5230ac1 0x2f417085e7037a)) (q (w 0x1c3c31984c105ca 0x1dfc3bd87630eba 0x185c31186470ef2 0x130256cc84b101a) (w 0x18fc05e876f14b6 0x296e30b852301d6 0x7060d081c1157d 0x2ae255fc02d0b45))) (q (q (w 0x188c0e08ab9832a 0x134256dc5730c1e 0x210440684af14fe 0x2b7606f87b294ff) (w 0x184c56fc2970021 0x29fe420880d14fe 0x42570c167158d 0x2b962688ae3814e)) (q (w 0x2b9e2ed854315a9 0xb3c2b088f50d6d 0x23d63f880c102c2 0xbc42a182710a46) (w 0x20ec26b84f10f66 0x191a574cae70c26 0x10fc2b14aeb8f02 0x1adc3bd84390e42))))) (q (q (q (q (w 0x20ec5068167059e 0x134405e87f10a46 0x184c138854315d2 0x1ade4238a7f15ce) (w 0x148c2af89570c7d 0xcbc41e4a7f8c2e 0x1adc1d9843c95cf 0x5bc56343b39082)) (q (w 0x135c27887b30a9a 0x1ca438846b7899a 0x2b260678ac88e23 0x153441d8ae98fe2) (w 0x1df43224aed871a 0xa5441e832f0c8e 0x296c309852315da 0x1df62ed854d071a))) (q (q (w 0xec435b884513ae 0x211c1d988431082 0x19843c243b3909a 0x2682189c6470626) (w 0x12cc309880d1082 0xece1d9851b0a22 0x3ac2c984bb05a5 0x29c31785031076)) (q (w 0x1d7c35c8715052e 0x1db43b8877b0022 0x2034291863f0ede 0x185c1ee85db1082) (w 0x172c307861504e2 0x2ab2075c847109a 0x275c07546b78ee2 0x1452075c84514de)))) (q (q (q (w 0x12cc57280eb1342 0x20343078615095e 0x3ae1d985cb1082 0xece39586d71531) (w 0x1e14360c6d90d81 0x1fc238ac647059e 0x1ecc2918a8f02c2 0x38c26884f10ebf)) (q (w 0x133401584d095cb 0x20ec17888f495db 0x148c27887b315ca 0x2bb4257861304e2) (w 0x23d657684d70a86 0x210c1c2843f0869 0x176c3be8a5b14fe 0x5bc547477d909a))) (q (q (w 0x2ada572c7b314ff 0x203457280db159e 0x211c53785231096 0x29bc3be86130516) (w 0x211c07588f5108a 0x2ade47d855e8efb 0x2bbe21c8ae5887e 0x2bbc421838d15d1)) (q (w 0x29bc3be883b0a46 0x3ac42388f5108a 0x23d44eb477d909a 0x1df6423877d01d6) (w 0x12bc5768a6f15a9 0x211c3be85cb0c1e 0x19123bec0eb0bb6 0x158439387290eea)))))) (q (q (q (q (q (w 0x1f4c2ed89bf02d6 0xcd418647758a8a 0x21144eb877491eb 0x147429b84ad15da) (w 0x1dd63be80eb0a22 0x1fc44df816711c1 0x2034506829b0242 0x21141c689d715b2)) (q (w 0x1c30b8623109a 0x210c2578aed14da 0xfd4307861514ee 0x3ac3be87750b96) (w 0x6fc169883a81d7 0x6842d985a30346 0x1dbc3b886b90bce 0x212c40685230c7e))) (q (q (w 0x185c26880bd0bb6 0x185413884af0c46 0x1ae607585730c1e 0x16841c289d714b5) (w 0x29bc55c81a10b66 0x176c42386b9108a 0x183c311880d1096 0x29da35cc0eb0ae6)) (q (w 0x2b6c30a86b91342 0x212c40680eb0ae6 0xec426640eb9082 0xac17046b995da) (w 0x17941c1476f805a 0x212c42080eb0eeb 0x1df601481cc81d7 0x1df24d0c2db05ba)))) (q (q (q (w 0x1df616d82dd032e 0x40409781490fa5 0x1414097c15b064e 0x1db438c8ad70c8a) (w 0x1c3c3bd87630e42 0x210c1c684bd0e16 0x21144eb85f10872 0x148c23984ab094e)) (q (w 0x210442585e50706 0x2134075845b0bb6 0x10ec4214a5b8a86 0x17c425e8385071a) (w 0x1c5c3b8870d13ae 0x11cc42285230a06 0x296c1ee84150706 0x116c420884b0a86))) (q (q (w 0x562386c84d01d6 0x11dc3ba4717819e 0x2104425870d108e 0x1da436d470d81d6) (w 0x12fa36dc36f0e5a 0xb723bac725130a 0xac1714a5b8152 0x2ae610785d894df)) (q (w 0xeba36fc6df06dd 0x2b562d085a3005a 0x1b1256bc3ab0b4d 0x1b1618786b78d6e) (w 0x4256cc2c3063d 0xfdc55c4adb93b6 0x2b542d981a1051e 0x17c456d4ab98ae6))))) (q (q (q (q (w 0x184455c8841101a 0x11ec23b84730952 0x20342f385e50706 0x15cc07588411096) (w 0x10fc55740eb8e1a 0x2ae630b86428e1b 0x13ea56dc1110a0d 0x2ba626684d501be)) (q (w 0x1442371c6e306dd 0x153c3234aef87e6 0x185415c862495e3 0x239c3174af38c1e) (w 0x2bde226843895eb 0x3643d94af987e2 0x2bee26b84ef09a2 0x212c4208af90705))) (q (q (w 0x2bf655a8a8e95f3 0x210435c8aff89ae 0x275c2a18afc9603 0x150c2918af91602) (w 0x26a64d4856295f3 0x144428e89111601 0xe0c57c884707e6 0x2a02580c84b1082)) (q (w 0x2ac052820f0336 0x29c45804a818246 0x203454080111222 0xfcc07585d71506) (w 0x211c42588410706 0x28fc1b74a7195f2 0x125c540c46f147f 0x12f426085ab0116)))) (q (q (q (w 0x1a0438585950262 0x1ca436c877b0e72 0xe34393872b0e42 0x29b44eb88430ac2) (w 0x5ac53888450872 0x14e420c87d3067a 0x2a0c28881010a3a 0xffc2ff8849107e)) (q (w 0x211c1f985d30ad2 0x212c420838315f2 0x20ea24bc84d01d6 0x1ca438d4681859e) (w 0xc64189883c8e17 0x146c0fc81010e37 0xb3a393c2710bae 0x23fc2af4739819e))) (q (q (w 0x10e40fc843f0616 0xecc2b048ff8bae 0x29b61fb85d28767 0x1584554812f0c85) (w 0x148c39287190ee6 0x4bc386855e825f 0x2b843f8470d8e4a 0x1adc186477393ae)) (q (w 0x13445768ae28d6f 0x29c63098841101a 0x29c426b88e50ebd 0x125c1be88411096) (w 0x2bec008475f8ee6 0x2b72570c841101a 0x1c3256eca0d05f6 0x2b7431987610ec6)))))))) (q (q (q (q (q (q (q (w 0x1ae42688aed15c2 0x185c25784b50966 0x125c42085230ebe 0x1104540470d8ee6) (w 0x165421880950b56 0x1cd437c84c1097a 0x1e043b1874f0e1e 0x1be6323838d0efe)) (q (w 0x212441f872707ba 0x1c3e423848f0bfe 0x26fc18c88ff1079 0x147429b85d70a36) (w 0x1c3c421890b07ea 0x184c2b4827113ae 0x213424b80eb0c1e 0x1c3e422870d108e))) (q (q (w 0x17fc424883f0df1 0x21341ee8497091e 0x7e438d46f98e1a 0x15a430a85d504e2) (w 0x40442189d70df2 0x12cc28885151216 0x211c24b80eb0e1e 0x1ae237cc8450e1a)) (q (w 0x2b9c1a8470f9216 0x1dec3e986cf0242 0x191c54787790a6a 0x14543d982fb02de) (w 0x1ae426b84ad11ca 0x1c6e1be88411096 0x1c6c48584ad14e1 0x125c38688470df2)))) (q (q (q (w 0x12bc259870e8e37 0x1c3442386f90e36 0x125e51784971082 0x148c57888f90ac5) (w 0x191c54885048df3 0x1c3e1c684308e1b 0x1c6e18a822b041d 0x2b544eb85a90c5d)) (q (w 0xcbc18847279082 0x1d843b186c70623 0x4441e8aed0e4e 0x29dc08080ab0632) (w 0x185c0fc8841101a 0x183c257861504e2 0x1b1e1be884107ee 0x18cc1d58adf1419))) (q (q (w 0x4bc3b187611536 0x1854420880d13ae 0x4be2a1860f0c2e 0x4bc393c3a70999) (w 0x12cc36383f5108e 0x183c4d284af096a 0x3ac2b985d307ba 0x15cc4258af3092e)) (q (w 0xd9c2bb412f892e 0x15de1b08a86892f 0xa7a2bac18b0ae9 0x6140e5429f8312) (w 0x121e1b284868397 0xeba2bcc18b0af1 0x62414e43af86c2 0x122e1b2848a853b))))) (q (q (q (q (w 0x842107c187041d 0xd8c1fb4211830e 0x12161b2848487ef 0x1232244c3650911) (w 0x6140e7448d86ca 0x1b1e2c38944839f 0xa6a1d8c3610761 0x162c4a4429b8312)) (q (w 0x18962c586248e6b 0xfea10ac1870429 0xd8c1fc43fb86c6 0xff61b183fc87f3) (w 0x16da3a7c3631229 0x6244a845b78b0e 0x84e0c382128ebf 0x1c6a3b0c4b314c9))) (q (q (w 0x5fc102471b8312 0x16be2bf85ae840b 0xfb21ccc3590731 0xd6c1f543ed86b6) (w 0xfa61ad83e887d7 0xa0a142c1810509 0x60414042838302 0x6ce0be81b28503)) (q (w 0x11ba2f1c5810bc5 0xd74235446f86ba 0x11b61ae846c88d7 0x6d2101c17f0405) (w 0xd641cb41b582fa 0xe561ac8394872f 0x15b22b7c1830add 0x60c2b8456d8306)))) (q (q (q (w 0x1dce06c89d28ae3 0x2b3a3bcc54f11b1 0x150c554477b81b6 0x1e061b0894c8eff) (w 0x252a406c181127d 0x5fc4fd48d9933a 0xf961ad83e491f3 0x2b1a47fc5471575)) (q (w 0xd7422e49158a86 0x23de2a488f688bb 0x1be249fc5431561 0x240e046f98a92) (w 0x195632a80048383 0x1232bc6570009 0x193c002464d8c9a 0x1632880048c9f))) (q (q (w 0x63a328c68d031d 0x1a440c7468d8d1e 0x63e34a818e8d1f 0xdba348c6dd06dd) (w 0x1bb41e3436f8dc2 0x191e3c28646878f 0xf1a33ec7710cf9 0x1ca433a43c78ec6)) (q (w 0x19fe394867e8ceb 0x1cb233bc6d90ced 0x1da437346958ed2 0x1a663b486988db3) (w 0x1a32326c76b0c99 0x1dac348468d8ed6 0x1b763ad872e8d23 0x1a3a327c75b0c9d)))))) (q (q (q (q (q (w 0x1d6c36f468f8eb6 0x1a6e3a6869a8dbf 0x12370c74d0e01 0x1d341b740058e9a) (w 0x19c638f867086df 0x1c1a33dc71f0cf5 0x1c7c32a46e78e3e 0x1b8e38f86e28cab)) (q (w 0x1ad2351c6cd0d45 0x1b3432b46b58d9a 0x6160c280108caf 0x420c9c1930021) (w 0x5ec008418b8316 0x61e0c3801082f7 0x420c4c1890021 0x20ac00846cd9032))) (q (q (w 0x1c063f780108ddb 0x42383c8310021 0x1f44008471f9072 0x1cb641a80108e53) (w 0x682008c78f0021 0x340d040098012 0x68640d81a0801b 0x15b22b7c35f0add)) (q (w 0xd7c2b8456d86be 0x15be2be856e8ae3 0x15c22b6c57d0ad9 0x223441645718afa) (w 0x1d361b385748e5f 0x1b1a2bcc5850af1 0x162c3b046c783d6 0x62e1b3818a8eb7)))) (q (q (q (w 0x1b320bdc81702f5 0x222c37646cd86ae 0x68644681a08ddb 0x1c1a380c7f90e01) (w 0x226438f47079122 0x1ca63ed87288e3f 0x42396c8950e59 0x154c38b40118f32)) (q (w 0x1d862a98ac88e2f 0x10d20e0c5890381 0x55c2614763870a 0x25d44d589850a12) (w 0x72414d4769955a 0x6241d684868ed7 0xf8c3874771815e 0x1e1608388f48e1f))) (q (q (w 0x62216bc2d70ebd 0xcb41a8475f8012 0x1e4402f88428f1f 0x16b448147d18fe2) (w 0x297c17147ef8b56 0x1c0548a62902f 0xc7c11582109033 0x20ae056881b864a)) (q (w 0x1aca416c8f10d9d 0x262c25f48318caa 0xfbc21c48358c66 0x222e36082ce9073) (w 0x1852448c4a714e9 0x195a47ac6110952 0xcec32c49458192 0x252e41683549293))))) (q (q (q (q (w 0xb824a6c0af090d 0x26c442149518392 0x26fe22d86129317 0x20a4e9c27114cd) (w 0x286c18749fb84aa 0x2996138890e9437 0x1f4c19781211079 0x1452533ca9906a2)) (q (w 0x29d60808a7188b6 0x562540c3ad09a9 0xd42543c9290cbe 0x31441a4a918dae) (w 0x2aa64168350906b 0x140c30285bb0c7d 0x9c44984ab1932e 0x20d617888349263))) (q (q (w 0x2aee2f186e30e91 0x1cec2d74ac7844a 0xfd428b4ac98d1a 0x2b7e05289c2959f) (w 0x1fc2570c4d115da 0x243425e4ae3950e 0xb7405e8ae2921b 0x1b3c53382e5141a)) (q (w 0x1452506c10111e2 0x2b7e2688aed15be 0x270a571c50f0871 0x1bac1cb4af193b6) (w 0x40438b46eb8cae 0x2c0622d84d095f3 0x2c0e082852b0a09 0xc7a40cc0af1031)))) (q (q (q (w 0x11b2582c10104e2 0xf8c5494b07947e 0xe6600e83989527 0x18bc584c1e30b5d) (w 0x54c3f84b0b920a 0x26ac4af85070ac6 0x54e1f18aad1252 0x116c2e983dd0a05)) (q (w 0xe62586c12f0ae6 0x155c34884310dd2 0x5bc1a84b0f89d6 0x2c4e4cb863e9623) (w 0x122a58ac61915a5 0x2c5e26984cd0152 0x18fc32182250bc5 0x2c6e3a385e29633))) (q (q (w 0x18fc3218441158d 0x212455a86190ac6 0x13ac5568997107e 0x16c42d04b1d89ce) (w 0x1ac32b4b1f8742 0x202c41f87f1021e 0x11a40a984410dca 0x2c741f18a930a0e)) (q (w 0x20fc42484eb09ce 0x2c76494895f0e16 0x2a7e30c8a9f0c85 0x257c46f8997163a) (w 0x148c4948975155a 0x42c382846c963b 0x1104283836f0fe2 0x2a4c55681531356))))))) (q (q (q (q (q (q (w 0x54e41f884907c6 0x11b2590c573163d 0xcec0c74b238132 0x3ae59080ea964b) (w 0x15bc23686e70e61 0x2ca617e82dc964f 0x2c8e3bf8b230a05 0x16521ccc3990861)) (q (w 0x1cc459185710852 0x11041b786e30e0a 0x257c31f85630c4e 0x24a452589ab132e) (w 0x3ac4268975155a 0x214441f88490bb6 0x137c2738153109e 0x9541aa40eb89d6))) (q (q (w 0x16542d4862d0bfa 0x213421f8b2b8852 0x26ac4af8b0d0ac6 0x24a454a86d71496) (w 0x116c3238975155a 0xeb449a4b0d825e 0x1cc42b88b0c926b 0x11cc1c183ff0dc6)) (q (w 0x21244258841025e 0x54c4278851107e 0x3ac27584df09ce 0x1c145958b22961b) (w 0x158c21f844106de 0x1b5c52589ab12be 0x191c4ba8aad1252 0x2c84536884d0ad2)))) (q (q (q (w 0x213c0758b0d06ee 0x20fc424884102a6 0x13ac42884fd084e 0x275c55a84e709be) (w 0x2bca075cafd163a 0x15cc2e941538ae6 0x3ae29180ea961b 0x159258ec3a109a5)) (q (w 0x19432b4b23956a 0xb2c0d94b2b8dca 0x166431a81d7002a 0xdbc22185ab078e) (w 0x292c41f88490d36 0x1b8c59241b391be 0x19040f185ab0552 0x11bc30c8a8d0c5e))) (q (q (w 0x176c29881b30e0a 0x237c405883f1092 0x2542498aad132e 0x25d44c284bd0982) (w 0x100c21841d7871a 0x6432b42cb8812 0xd4a1e3c431008e 0x17f412a82f5164a)) (q (w 0x1b941e3843f0ab6 0x78c2d485ab0dc6 0x11bc30c8a8d0c5e 0x75c16581b30e0a) (w 0x12f42608493012a 0x1b5c4c288df0df6 0xe3432389751252 0x3ac405883f1092))))) (q (q (q (q (w 0x11ba0d9c9d7108a 0x75e25e84c1012a 0x1c220aac1550fe1 0x130404a846f078e) (w 0x10bc2e043c7897a 0x116c54d8573109e 0x2ab43a1897511be 0xf1a217c38510a2)) (q (w 0x2c2a34dc443070e 0x12fa384c97511be 0x1c2431b842f02aa 0x15bc0eb842d0aca) (w 0x1a4c39d87310e06 0x213442486910dc6 0x24a437d869b12be 0x20fc4058975130a))) (q (q (w 0x1cec384442f8a62 0x554260469b8d22 0x1a6c22183870aca 0x212421785310c32) (w 0x275c42280eb107e 0x257c4ba89850366 0x18ca0aac52d1252 0x1cec0d9c62f1612)) (q (w 0x47c4e1442f8d22 0xb2416e883a8e13 0xb9405e860904e2 0x181404d846a8e77) (w 0x2c84097446b8c0e 0x23945704a9b88fa 0x2104288851507e6 0xfcc2e94b099096)))) (q (q (q (w 0x11fc4e14b0b8bca 0x2c8a596c511164b 0x212430c869b0886 0x1634494895f107e) (w 0x2c8e06e84d48d37 0x270c597c4fb075a 0xddc1be811f15c2 0x11f454d8a970a2a)) (q (w 0x109c420869b10a2 0x3ac42381550a3a 0x14d43e9852d0a62 0x190411183528d37) (w 0x156c17a818f0676 0xfb254dc80b1092 0x15ac1f6c431008e 0x1c0c54d846b0b1e))) (q (q (w 0x1b7c37186930de2 0x186431785ad0b56 0x1b5c41f8849151a 0x25d446f87550c8e) (w 0x24a437d8aad132e 0x1fa54dc52d0a62 0x5cc4728b31882e 0x135405f80270f66)) (q (w 0x56403280bd0cae 0x10fc221855b0dca 0x20fc424884b1082 0x1f4c29685311016) (w 0x1eca599c0130a6a 0x10c40b083851646 0x17c3c88b330aca 0x47c3f889c315c2)))))) (q (q (q (q (q (w 0x144428a83dd0202 0x14d43e9851d08fa 0x1a6c54d884c95c3 0x257c5708851096e) (w 0x191c34589290df6 0x1a6e075884702aa 0x2cb2540c0e31501 0x213458783dd126a)) (q (w 0x139c25b883f1092 0x147426b84ef0f66 0x2c245398b24926b 0x2a6e1f9884b1082) (w 0x134c54d80dd1659 0x15ac42783ed070a 0x1b7c3788557126a 0x13ac273883f1092))) (q (q (w 0x147426b84ef0f66 0x1bec2358531108e 0x1c0c4ba89290eaa 0x212429886190d26) (w 0x139c27584b7107e 0x103c20185c08dbf 0x3ac36f8154926b 0x11f456f46df8d36)) (q (w 0x2b7c36f885095bf 0x14740aa869b09ae 0x2a7a0aac0eb108e 0x24a446f899712be) (w 0x12fa34dc975155a 0xd2432146df8e76 0x1cee5568997120a 0x1582570c15515f9)))) (q (q (q (w 0x2c3e3218b0992ae 0x2c8e1a889610ac1 0x2bee57d8aed1385 0x1d442354b2589ae) (w 0x1d24381856d1632 0x1d4637186930e62 0x1fc422c81650f21 0xe44af83db0ac6)) (q (w 0x181406f81cb0eae 0x15a453984d30b4a 0xe0c58f83a10b62 0x11c43a883ff0882) (w 0x21042dc8b2508b6 0x135c41f88491096 0x211c27384df09d6 0x163430c84ef0f66))) (q (q (w 0x283418f8ae68073 0x2c9422d860904e2 0xc9c4ba87550c32 0x11ac2dd83990aba) (w 0x1a4434986e90e06 0x1bec31f86430bba 0x2ab44948755132e 0x163401c884f12ea)) (q (w 0x13ac423883f1092 0x214430c84e709be 0x270c1d18a9a8073 0x2c9423f850b154a) (w 0xfcc27787b31096 0x18fc2ed84270ba6 0x28fc23543998c32 0x213c2b585dd07b7))))) (q (q (q (q (w 0x1d544cb863f0732 0x213424b8975155a 0x212442886190072 0x137c2758847107e) (w 0x11f457d403989ce 0x275c26b81550072 0xe657080eb108e 0x168a075c03503ed)) (q (w 0x15820aac5a7079a 0x1cd43be43998eea 0xb0c31246e98c4a 0x2c342098a6c8ea3) (w 0xeb426947758ae6 0x1aee35d8158941b 0x270a54dc6cf06a9 0x2c2552c0dd01b2))) (q (q (w 0x2b42444ae1816a 0x2b443214ae78a2e 0x2c66197864095f7 0x145430981011301) (w 0x2cb619788d6964b 0x190a599c38d0979 0x2bc4154b358c56 0x2cde05e8b009057)) (q (w 0xb6a59cc3f90a2d 0x14c43724b3b852a 0x14e429b8382967b 0x1a3c34f8204967f) (w 0x23ee47d85628d3f 0x168c2d0802d0395 0xb84159829e9683 0x12943a74b4385c6)))) (q (q (q (w 0x119c06484c2968b 0x2d262f285d2968f 0x233e2568419119d 0xd42573cae70a21) (w 0x47c28a4b4b865e 0x2d3e1978352969b 0xc7419080ab0539 0x25d43aa860496a3)) (q (w 0xb8a5aac56b16a7 0xd407e4b578526 0x1e0c2318b3296b3 0xa54105831c8f07) (w 0x2d6e24186149667 0x14425aec3271521 0x25425afc41f082a 0x10641c1495181b6))) (q (q (w 0x2d8e14a831e96c3 0x1f25b2c6db0ae1 0x25343084b67809e 0x1a54328494d8c1e) (w 0xf743b14b698ae2 0x26244b584bd0a06 0x2dae1fa84388ec7 0x12fc28281510fe1)) (q (w 0x16820a8c7110e16 0x12944854b6d874e 0x24a40a88a8e96df 0x2b9e1f78ae682a3) (w 0x83a0a8c46302a1 0x74c4814b71845e 0x98434686aa96e7 0x140c1ee843c8d1b))))))))) (q (q (q (q (q (q (q (q (w 0x174a355c4cd08b6 0x1c844b586ab0866 0x10fc01c88430ac6 0x1c8c2ed8b128d57) (w 0x1aae21f85630d56 0x1c8e34986ef07d5 0x12a625984a91215 0x1c8a573c37d15cd)) (q (w 0x10fc47d47238096 0x2dd659f85169627 0xe5a4c5c0391315 0x7e25f84bd003e) (w 0xe5e1bc839b162d 0x2dba355c6190d55 0x116c4864b6f895a 0x2a943d9490d9216))) (q (q (w 0x2dde26b84ef09a6 0xe9c4c5843f156e 0x2d224c5c0391086 0x27944e14ab787e2) (w 0x2adc1c187730d56 0x135c27783970f66 0x2ad44c58497151e 0x210c4258841108e)) (q (w 0x2daa1cbc8510072 0x262c24b85d30be2 0xe4421839707ea 0x242c5718516872f) (w 0x255c32146ab87ea 0x5445b5884692af 0x211401c884310a2 0x24361fa890c82a3)))) (q (q (q (w 0x2a7a0a8cae502a1 0x262e390875d0eda 0x5461cb89d702a1 0x190a05bc0b70161) (w 0x17d44d843978c32 0x239c2b04a9f96da 0x2a7c4eb8afc91cf 0x21042bc80391086)) (q (w 0x2a942684a9f82a2 0x1ecc30c860508b6 0x1d5434d84d709de 0x275c4c5469b92ea) (w 0x21342b588f10d36 0x21440a8884f153e 0x16b40d4859682a3 0x262e1fa88d08d37))) (q (q (w 0x20323b1c4630ec5 0xe6c0974a9f8546 0x2b8e21f89b0954b 0x2452572c41314a1) (w 0x3842684afd82ce 0x2a942664b498902 0x120c091851a954b 0x236e1f888da96f3)) (q (w 0xfc421a4b7b8706 0x28462268a1096fb 0x2bdc1c14b7f8872 0x2a94239884b1082) (w 0x294e2288a52954b 0x1caa57bc48109a1 0x11cc0974b8191ba 0x4be42588410706))))) (q (q (q (q (w 0x2e0e1bb837d09e9 0x17f25c2c0cf0ef1 0x11cc5084b878bb6 0x212c42087271362) (w 0x2a941f8812e9713 0x4bc22889b2825f 0x2b741388680825f 0x134430a80bd01be)) (q (w 0x1a0424089c28d03 0x13bc21f87b313ca 0x21042ba85610ac6 0x23c439089750cb6) (w 0xe44218b89025e 0x275c547412f956a 0x54457f8ab5025e 0x54622a843a825f))) (q (q (w 0x182a340c6b10501 0x137c2b247b384e2 0x18bc21f88e89367 0x2a961d38b7691d3) (w 0x243256ec3ab0879 0x10fc2b287211312 0x210c097851d0d56 0x21144eb890d8072)) (q (w 0x1134228838308e2 0x212c42086ab1216 0x4bc29188470a3a 0x23a2355c0391086) (w 0x2db42d489b10c32 0x11ac1df8a3e91d3 0x1d4c2b286190c5e 0x23c455687210eba)))) (q (q (q (w 0x2124474884d0ad6 0x148c298852d107e 0x210c422884f025e 0x13ac1ed48e98072) (w 0x15ac55687530c32 0x21144748aa5109a 0x14c4296883f1092 0xe4421812f0a46)) (q (w 0xefc21743db909e 0x1d742b2842f8c5e 0x1c2428a48e98e42 0x1b7c1d5870988b6) (w 0x18bc31985a90b42 0xeac38484bc8dbf 0x159421f843b070a 0x147436f876512be))) (q (q (w 0x148c42385350fa6 0x27844c480391086 0x14c42c6861911d2 0x212441f812f0a5a) (w 0x1aac420857907b6 0xefc34946df90a2 0x12ec02285950c92 0x14540808a87019a)) (q (w 0x181c302809b08b6 0xf742e485c10c6e 0x292c2b2843f0872 0x25d439087430ea6) (w 0x21342b588f1155a 0x202c41f88490dbe 0x211c298852d0a3a 0xe4421812f0a46)))))) (q (q (q (q (q (w 0x21042bc83db109e 0x12dc4eb88510d56 0x2104355857907b6 0x23da1edc7f110a2) (w 0xea452b80bd124a 0x40408f87f11386 0x2b7c23e84d70a2a 0x210c29a87d30a3a)) (q (w 0x148c42383db0072 0x72456b44bb825e 0x1b7e2418b4c8d57 0x1c260e483ab0b49) (w 0x270c1c183ab1471 0x145c28a83ef08ee 0x2bc2424c84b1082 0x14d43e983db0dbe))) (q (q (w 0x4bc28e8523108e 0xa0a426c0391086 0x299c358830d0546 0x198402b8005065e) (w 0x1cac06780c90dae 0x11542b288f70f22 0x1fc4009884d087e 0x404090883d1386)) (q (w 0x17fc405883f1092 0xf6c36f84bb108a 0x14d43e980391086 0x4bc28e8523108e) (w 0x9c4022831280af 0xe0c38288f5000a 0xe141cf809503ae 0x20f43f8843b02b2)))) (q (q (q (w 0x116c28a81010242 0xfbc4e18013125e 0x1c442b2843f0872 0x23c449487210cbe) (w 0x210402b890d0aea 0x14b4405883f1096 0x1b7c25d88450bfe 0x1f4c01c884307b6)) (q (w 0x147429188470a6a 0xe625d89d7025e 0x1c9a02bc4a50915 0x4be1d384d30152) (w 0xf6e05680a5154d 0x23da25dcaf50ac9 0x118c25f4791887e 0xe655a80389017))) (q (q (w 0x238241ec4630979 0x24f418f48418c32 0x140c4d684c29087 0x212e4b7830e9093) (w 0x1b92426c27105b5 0xb42427c2810d6a 0x2a40c248e98d82 0x71c2ba490d8052)) (q (w 0x2b72497c20d04a2 0xea4269496f87ea 0x103424e82aa9387 0x4cc09881db0442) (w 0xaae0b387f28443 0x14d41d9449d922a 0xcf429a89008767 0x275e10683249203))))) (q (q (q (q (w 0x176251fc4ef1229 0x20b44a34a678ae6 0x2ad60fc824e954b 0x203256fc06f10b1) (w 0xbec5914af1812e 0x1bc41d4af589de 0x424086865695ff 0xbd419b83509647)) (q (w 0xd441568642969b 0x96432842ad866e 0x282c5a74b7784ae 0x43c32a4a0b865e) (w 0x9640c74b898216 0xad41924b8b84ae 0x344084b8d8642 0x18643024b8f90c2))) (q (q (w 0x2e3e0048b8e9723 0x2e4e25784a50c1d 0xe5a5cac05f10b1 0x9ac1274b97865e) (w 0x2e6e10683209733 0x15da5cec5731725 0x84c12945778bfe 0x18644ab421384a2)) (q (w 0x145c056851092af 0x2e861358250973f 0xfea5d1c1bb0b45 0x25b42814ba58822) (w 0x10541fb4ba78ac2 0x13e25d4c5d90baa 0x2e3a27bc4f706f2 0xa6418f44f990c2)))) (q (q (q (w 0x2eae0f581ce971f 0x215c408893d16b5 0x2ebe0dd824c975b 0x2ec619080ab0639) (w 0x51c0a4823500a5 0x2ece052881080a7 0x286a5dac439143d 0x28ba50dc64303f2)) (q (w 0x19740d181ad0426 0x49405284d5070a 0x24e428789c5025a 0xc145108a330ad6) (w 0x94c517465d84f6 0x2f44d181f903fe 0x47c4e68a4f14ae 0x143c080865d0f9a))) (q (q (w 0xfbc4728a2705e2 0x272c4e28939143e 0x288451985490ff2 0x14d449285668cbb) (w 0x27341d481690c32 0x1fd40908a310f9a 0x289c287850d0cba 0x24e450f83ef11ca)) (q (w 0x15243fc89cb138a 0x1d9c05e888a82d3 0x185c4e689ff14ae 0x185430782710156) (w 0x16342ba81691012 0x289c178850f1442 0x24e450f83ef11ca 0x15243fc89cb138a))))))) (q (q (q (q (q (q (w 0x18d4325861282d3 0x245c2bc85a9095e 0x273452785a70b4a 0x2a9c1ed83a7017a) (w 0x289c1788169100a 0x28841f7850f11ca 0x24e450f89c51396 0x5a626b85490ff2)) (q (w 0x10e22b3c32706a5 0x115450f464b91b2 0x144c05289cc8cbb 0x249632e8bb49117) (w 0x24e24d1c3350f99 0xea421b4a2f8a22 0x9542d485fc9467 0x1b0c3b686ca976b))) (q (q (w 0x7e4309830f0c2e 0x27a2365c5d7092e 0x28a430c82dd05ca 0x1f345dbc1691012) (w 0x2ac08f84d10c2a 0xe9c2ba847f014a 0x27343fc843b1442 0x24944e2865d13ca)) (q (w 0x27a25dcca1f1272 0x384514861905e2 0x2cfc25687cd09a2 0x20243b98a270a2a) (w 0x15d41f7838314ee 0xe6c5dc83a71442 0x27944e6847f0876 0x271450f89250cba)))) (q (q (q (w 0x19764e589390ff2 0x271407080e31399 0x13540b48a29124b 0x1f320b4c9c5099a) (w 0x10ec50f49e9867a 0x2714488888a9773 0x1452445c939143e 0x2ee4467888b02d2)) (q (w 0x271426684d51272 0x28ba445c7f91396 0x222c4e584c90c96 0x146a325ca1f138a) (w 0x273432584d1014a 0x287c44583a91272 0xbc44f3464b938a 0x20244928a290c32))) (q (q (w 0x12b444887cd09a2 0x16342ba851d167e 0xe0c3b98a2702da 0x1fe44e5839b07de) (w 0xea449c864b139a 0x1e2c50f89c51116 0x23d45db465d8cba 0x29405587cd09a2)) (q (w 0x15d432e8515023e 0xe6c1f783830b1a 0x192c4e687f91396 0x271444583a91272) (w 0x131448b4575943e 0x197622884348c97 0x11fc445c3a91399 0x287c4e289390aea))))) (q (q (q (q (w 0x28bc5088bb8945f 0x11c43fc8a1f1396 0x15d64e289390aea 0x222e50f888b1389) (w 0x29e420d8a530705 0x11c424b85d31116 0x27144e5847f08fa 0x222e5108939143e)) (q (w 0x242c53c88cf0999 0x2d7c36585d2945f 0x1fd425683350706 0x29409180ab09a2) (w 0xe6c59f87cd139a 0x244428d8101145e 0x15d4510888b1216 0x24e450f89c51396))) (q (q (w 0x1bc22bac58d0ff2 0x2c7c1c146cb8d1e 0x272c51083ef0af2 0x287c2ba88050ff2) (w 0x24e44e2847108fa 0x15d452688048de3 0x2434269488b943e 0xbc447449cd899a)) (q (w 0x24943178a290ece 0x2a9c30c8a27017a 0x273426b86f111ca 0x16842d385a90346) (w 0x1fe44e588090af2 0x27142ba8805074e 0x287c49c83ef1442 0x1454256891685e3)))) (q (q (q (w 0xbc423e88cd02d2 0xe9c3fc89391396 0x271450f8575100a 0x28220b4c9c51116) (w 0x16842d385a90346 0x15d6256851485e3 0x5a2378c255169d 0x8fc2e141698a92)) (q (w 0x15d62ba83829117 0x2d82474c0a70311 0x249628d8517094e 0x24e621e84390792) (w 0x185430782b90535 0x10f45d2843a938b 0x10ec5a284d29397 0xea452b843d1413))) (q (q (w 0x28862ef8640943f 0xec2513c6cf1695 0x28a626a84d10796 0x11f430a4a2f88fe) (w 0x183c15c861494a7 0x86c4fc4b1f88fa 0x2c7c14d8614968b 0x2a0c2ba4b6188fa)) (q (w 0x2e9612a824e8aeb 0x70c1094bb786aa 0x2eee0e282e09773 0x2ef60c3818504a5) (w 0x16842d381eb0395 0x295c25284d28397 0x2dc42e94bbf8752 0xe9c2d34b718bb2)))))) (q (q (q (q (q (w 0x2f0e1e780f69783 0x17625e2c3a70395 0xa7c16e4bc787ea 0x2d0c0e6819703ce) (w 0x6bc0d389f89793 0x2f363a986089797 0xb325e7c6a9048d 0x2db44604bd184f6)) (q (w 0x2a9a5e9c5850b0e 0x28261d38a4d1412 0x27e2325c4a50c95 0x16925eac35f0afa) (w 0xe842ba4bd7874e 0x15d64ce84d509a2 0x2d3a5ecc4d709a5 0x129c2444bdb84b6))) (q (q (w 0x2f7e054861297bb 0xc2a51cc39f1471 0x10ea139c2730662 0x68c52c4331804e) (w 0x2f8630b88e094b3 0x17625f1c31905c5 0x1e2a5f2c5d5082a 0x1e6a030c06100de)) (q (w 0x18603087fb00ba 0x1f725f3c0cf097d 0x2fa643687fb0206 0x17525f5c5350ac1) (w 0x28ec3234bed8bce 0x1a825f7c32f1477 0x1c7a350c2030caa 0x20525f8c8c70012)))) (q (q (q (w 0x9325f9c8750012 0x245fac187030a 0x345f94bf78342 0x2fde0068bf697e7) (w 0x3440180090e01 0x36c1714bf99006 0x23d439a4bfb8386 0x79c1284bfd8c22)) (q (w 0x239c3194bff83da 0x28d651a832091cf 0xba600c0af0a35 0x5541d74c038756) (w 0xf641e785a4980b 0x30262b985a6980f 0x184a605c2bb0639 0x79c1264c0d815a))) (q (q (w 0x81c51a4c0f83da 0x302e1598c0a946b 0x9425b2c5ab16c9 0x13bc3d54c118386) (w 0x305627787c09827 0x305e32c87330add 0x28a260cc3e30861 0x2a0c1fc4c1b8902)) (q (w 0x70c1714c1d8a36 0x3086291893e983f 0x308e4f7829d063d 0x309629185350fc1) (w 0x2162613c619114d 0x15ac4314c29871a 0x6e60dc82509857 0x2fe2616c1c704a5))))) (q (q (q (q (w 0x8345d44c2f8372 0x30c610685d89753 0x26fa619c0291239 0x30345c749bf8c2e) (w 0x134457680e4981b 0x30de0e38250986b 0x1fe41038c2f030d 0xa41284c2f849e)) (q (w 0x9a41328bf89873 0x30f61048bec9877 0x30fe136826f17f1 0x2dca620c03701ed) (w 0x5a453f4b738802 0x31161f185069887 0x237222cc4590705 0x48428a48dd84aa))) (q (q (w 0x6d40c68282988f 0x25c32a869d0d66 0x91c185830f0036 0xd3c36786a50d86) (w 0x10c187418d83fe 0xd3c0c686cf0d86 0x7fc2e1418d83fe 0x312629187fe8d4b)) (q (w 0x238a5bec44d16f9 0x2bca625c3d50796 0x31362b98b9d1006 0x1c8a627c1bb16e1) (w 0x140c28284db09c6 0x1db44c4896b097a 0x5343e6852b0c7e 0x120c05687ff12ce)))) (q (q (q (w 0x116c3fe88010fee 0x253430b86250586 0x2bcc38084830146 0x2c342ed841f0846) (w 0x200c1be83ff07e2 0x136e21385730b72 0x168a271c47b0e01 0x24f45fc85b3189e)) (q (w 0x1fe458685d9045e 0x27b431747238ae6 0x2d043e685a90f0a 0x1c6c0ca822d029a) (w 0x1c6e3fa8271041e 0x30ec5fc85b30bf9 0x1c6e2e7871b187a 0x168c36081a31281))) (q (q (w 0x2fe431f85b30eee 0x1c6c2ea8bed0bb6 0x1fcc138852309be 0x1c0449e82970156) (w 0x12d43ff87230866 0x183c48586170c46 0xe0c44888f509c6 0xeac1ce87fd09b6)) (q (w 0x15cc40187f9074e 0x283c3184433870a 0x23c4626875d01f6 0x185c21987fb0a9a) (w 0x1ffa26dc5730c1e 0x7d41d784db0aea 0x168c0aa85a903e6 0x200c5fc820f0376)))))))) (q (q (q (q (q (q (q (w 0x2bca26dc4330ae6 0xebc2ba83f706fa 0x6541048b41079a 0x28405387f309b6) (w 0x2bc14882970156 0x10cc2b98803000e 0x138e0f982e089b7 0xfdc1be877115e5)) (q (w 0x1fe421988030e37 0x5344d147718ae6 0xc4c4b881010616 0x2fe4116822b155a) (w 0x188c25a829b09c6 0xe0c44884770c1e 0x2b544bc877107e6 0xeb41d2802d0056))) (q (q (w 0x1fe43fa84db0e02 0x7e421985731006 0x29dc1c1414d84e2 0x15cc40187f907e6) (w 0x24f418c83a50e36 0x15cc40187f9029a 0x1c243414d8866 0x120438044b5875e)) (q (w 0xfcc25a44db875a 0x120c38044e38706 0xddc1d28a6d0e37 0x185447a84db09c6) (w 0x200c3fc85cf029a 0xfda0a6c4330ae6 0xde41d28af30e36 0x5345f284331006)))) (q (q (q (w 0x15d41d744e38ae6 0x15d600380ab014e 0x15d43808bed0381 0x10cc23b860f0c46) (w 0x138c1c188f50baa 0x1fe4401814d17ca 0x5345f283f70ae6 0x1c8a0a6c4330ae6)) (q (w 0x23d4239860f0c46 0x2ff416e44e38ae6 0x136c2718af28aeb 0x5342b98803075a) (w 0x15cc25a8af289b7 0xa3c128820e896b 0x2c3411781c10bde 0x12d42b988f50bb2))) (q (q (w 0x136c56a83af0b3a 0x10cc2b988030ff2 0x188c0e044b5829a 0xe0a0e0c4770c1e) (w 0x1fe41d781c11616 0x2c3411784331006 0x12d42b9814d0bb2 0x954040414d89b6)) (q (w 0x2bca0e0c24700c2 0xb743f944b58906 0x3ec3d684e5106a 0x116c057890d0146) (w 0x253430b8af30e6a 0x1ff44bc8701096a 0xe841d283cf02aa 0x1fe40a683790796))))) (q (q (q (q (w 0x28e21985731006 0xe0a0a6c37d07ed 0x83a1d2c5e50b62 0x2bc1478701038e) (w 0xe92219c60f0c22 0x8bc5fc84330c46 0x169c0f588030ff2 0xe9605188e30ae6)) (q (w 0x1a9a25ac6af0ca1 0x105c3fd81c10a9a 0x16c41c18ab70822 0x143c3ff88030ff2) (w 0x72c1078025063e 0x7e40d188e30fe2 0xb7416183a5161a 0x200c3118af3121a))) (q (q (w 0x10cc15c82bf0ff2 0x15cc05185a70336 0x136e29185028383 0x1c6446f82ed0c61) (w 0x12043ff896709b6 0x7040e387010e36 0x116c48682dd0fe6 0x188c15c82bf15e6)) (q (w 0x1fe40cd84330c2e 0x16a42b985a71006 0x2c341ee80a311c6 0x1dac38041c1874a) (w 0x1892219c0af074b 0x10cc26dc61111ea 0x7ac0e08bf90416 0x28c47185730b4e)))) (q (q (q (w 0x1c14b81ca8867 0x18521d2c5a7074a 0x82410583a50866 0x169c0f581c117f2) (w 0x70605188e30ae6 0x175405185ed11c5 0x252a051c5730382 0x2baa0e0c16f05d6)) (q (w 0x1ed21d2c56b1212 0x13bc3df443389ca 0x17b627787ac89c7 0x2562271c4df09c5) (w 0x13843e545ef9336 0x1a9e3a686148c47 0xb8416d80a7053d 0x1c6e0fc824a8e33))) (q (q (w 0x3f2391c4df0ff9 0x20223b5c03301ba 0x6ec5fb47718146 0xc7a3c2c5850e9a) (w 0x145461247f191d2 0x1a8c37948358a3a 0x59c0b8878a9213 0x148c39d8914929b)) (q (w 0x259e5ca87928e77 0x24322bcc3670af1 0xd8c572490d86ca 0x268e2a78ada92f3) (w 0x2f9a3afc00d0ebd 0x152c40549ed8aa6 0x283e0718c1e9017 0x1c3a232c54d08c9)))))) (q (q (q (q (q (w 0x153c581470f8a9a 0x154e2a98b4694db 0x2f5256ac5491251 0x2c5394adb8306) (w 0x2a5e4bd8a9694e7 0x2c1a572c9cf15e5 0x15343c14af386ba 0x249651e89248f07)) (q (w 0x192a350c17f0d41 0x5ac480464b86ca 0x21262a588489203 0x1fba581c17d1795) (w 0x15543b447ef8afe 0xfde1fb85d28aab 0x20f23afc1a10ebd 0xa6460647698a96))) (q (q (w 0x2a4e2a68a92907b 0x24ba57ac16f15e9 0x152c3b1492f8016 0x193c33280708a97) (w 0x199643a8bf280e3 0x14523b1c1c31685 0x2afc1d74b078a3a 0x24e255fc8e30ae6)) (q (w 0x16745d54b4787ea 0x11143ee459d805a 0xa5c1714b958f12 0x2f2e02780829757) (w 0xb6a5eac20f0ba9 0x345de4be791d2 0x301660285a697e7 0x1722606c6191165)))) (q (q (q (w 0x81c4a74c1f87c6 0x30ee0528126929f 0x17aa626c2090499 0x108c02a4c4f882a) (w 0x944363843a8847 0x314e052831e98a3 0xb723e8c0610fa1 0xa545fe4c5581be)) (q (w 0x136c0df874c98af 0x181262cc2951676 0x1864463460588c6 0x3430c8bf098b7) (w 0x340c54c5d98b6 0x1d7a62fc5850012 0x340c24c61850e 0x2ec4093832098c7))) (q (q (w 0x10ce219885a98cb 0x30060918c01063d 0x2bb2633c47d0c1d 0x48428b4c6988fa) (w 0xc841a08c6098d7 0xa416e4c6d864a 0xb72637c2951676 0x31c601481bd18c2)) (q (w 0x2cf2639cc390e01 0xf2c5284b3d8cb2 0x31d626884d5133a 0xb7263bc1b704a1) (w 0x71416d4c7981c2 0x2c1e22d8b0698f7 0x190a63ecad1072d 0x1db44dfc505137e))))) (q (q (q (q (w 0x31fe49488f10e16 0xb824abc9570ac1 0xe343fd4c8181c6 0xf1e1c683c69907) (w 0x28e40480a3100d 0x317a642c27b059d 0x2aca643cc0b181e 0x20ac3094ad995b2)) (q (w 0x3400481869057 0x34004881e9913 0xa2416d4c8b9142 0x44408187e0991b) (w 0x1c6e0d1871a991f 0x324606780c10f7d 0x5a43db84ef151d 0x41c08887cc9927))) (q (q (w 0x1ed4061885a820f 0x3043e34c919922 0x243834c95835a 0x2fc264bc8c1001a) (w 0x1744034bf1801a 0x1743ff4c998f4e 0x2f3e5e786469937 0x202264dcc9b0f3d)) (q (w 0x145264ec7a900ba 0x327e23e8a8318ea 0xf361e683d51199 0x32861e483d11199) (w 0x12cc63488e90c25 0x29241e6838312f2 0x14545418a3d193e 0x33c16843cd88fa)))) (q (q (q (w 0x91c0228b449947 0x329647484d0968b 0x25042cb861713a5 0x237c32d8a4b0c62) (w 0xc942e88a8493a7 0x329e0918b790906 0x32a619081f9048d 0x17f2655c3f30bad)) (q (w 0x17cc2ea4cad88aa 0x32c663882e0995f 0x61a5efc8e917bd 0x14ea659c0d901ba) (w 0x32d60a4814500a2 0x2b924a5c2ed1295 0x32de1b3836506ea 0x134265cc2950c25))) (q (q (w 0x32f60578cbb814e 0x32fe3ce805d0ff9 0x226a660c16911e1 0xa8456d4cc38872) (w 0x96412b804709b6 0x91c049801904e2 0x263c0d682d11282 0x136a662c56910b6)) (q (w 0x21ba3becbfd0efa 0x1df4138829517de 0x191c35486c1198a 0x8f42df856902d2) (w 0x1df62b588b30b1a 0x176c2dd85d31161 0x25022ddc3dd0ad2 0x26a42184cc58d82))))))) (q (q (q (q (q (q (w 0x32b42fe889b087e 0x59c56985db0b76 0x2d322ddc1690ffa 0x14c42ac87ef105a) (w 0x220431385bb09ce 0x163c2d481691042 0x18e43158aa88b1f 0x1d263a485e28b77)) (q (w 0x1b8c2b8840b1629 0x158c328818f0d2a 0x257c32386d7169a 0x26a627584e71252) (w 0x26a258ac1670ff9 0x13ac58a8b4d167a 0x2084455888109ce 0x331e0b486470dae))) (q (q (w 0x33260b48b15151d 0x1a5431786190ae1 0x2412665c6510fde 0x14b466582f50c42) (w 0x237c6638cc90a62 0x220412c825712ea 0x331e0b488211156 0x10e462885cf1959)) (q (w 0x21ba2e7c455049e 0xcbc30b8c0d1566 0x1b5c46f83510c62 0x31460b4864712ea) (w 0x3032664c7fd02ce 0x18c413886170c22 0x25d436088df1282 0x216a666c1690c8e)))) (q (q (q (w 0x74c17c8ccd1992 0x18845b44cc98b5a 0x28944374b698c32 0x88c5b44ccf865e) (w 0x1902668c6430c8a 0x63c3158cd38446 0x15643718b4d06a2 0x1b5c4cb8cd10a62)) (q (w 0x13ac2738647155a 0x208445588811992 0x331c4228ccf02d2 0x33562b488b104aa) (w 0x2c4266bc52d0dc5 0x2a345b24b1185f6 0x110c36d4b658c6a 0x173c30c889b0ae2))) (q (q (w 0x974111879d0c82 0xbd41a68ccb11fa 0x3344298852d16ca 0x2ab44ba899711be) (w 0x208445588811992 0x331c4228ccf02d2 0x33542b488b104aa 0x14c42f086448b9f)) (q (w 0x2da42b887310dc6 0x178627584e70c32 0xd4c2f085590c85 0x21bc0b88b2c8bc3) (w 0x32bc135820d0f3a 0x2d9658a83528db7 0x5a466786470dae 0x5a445885690db6))))) (q (q (q (q (w 0x249c60646db8b9e 0xd3c31881f9064e 0x237c42d886f048e 0x333455289770dae) (w 0x5a4575864712ea 0x15a40d385ad05f2 0x69e36d88450b9e 0xd243ce858f0c61)) (q (w 0x1b8c29889a902e2 0xcdc19d8b69031e 0x1b5c4cb88df0bc2 0x22043238aad12ea) (w 0x173c0b488211156 0x163e27584e7034e 0x26a24a4c3371291 0x1b8c31885310692))) (q (q (w 0x91c5b4818f0b22 0x17840fc83370676 0x139c275858f195e 0x15a441088ab1102) (w 0x25dc0d385cf1162 0x265c32386d715d6 0x5a44ba88df155a 0x32a22c7c6db108a)) (q (w 0x18bc45485910242 0xcec4378b690e76 0x1f7c5b28327065e 0x1b5c46f858f1202) (w 0x2bac323897512ee 0x22ac36d8845034e 0x69e2e781691042 0x8342c7ccaf049d)))) (q (q (q (w 0x178631c86308b9f 0x2bca36dc0db1961 0x2acc606473b8c3e 0x7e42e249a98c2e) (w 0x2da6166885a954b 0x2d92654cb1506a9 0x27544ac4b65865e 0x1efc5b2886f18de)) (q (w 0x32a4172898f05f6 0x331e58a8350995f 0x2dcc6664cc9865e 0x18ec42d85c511f6) (w 0x314427384eb0b76 0x22ac44086350c62 0x237c57587451042 0xd4410f8b4d12ea))) (q (q (w 0x16ee0b486470dae 0x176c31e8b130bf9 0x14c43f74b1382d2 0x23f447d84e716e7) (w 0x10fc2228cc298a3 0x2c4c2e283dd18a2 0x16b434786ad04c2 0x93c0fc85bb0b52)) (q (w 0x2c545a68351043e 0x20844558881047a 0x1b5c12a8aeb0e8a 0x33322ddc1690c8e) (w 0x18c44d4885b035a 0x31460b4897511be 0xc74493827116d1 0x2c4c3be85c503f2)))))) (q (q (q (q (q (w 0x164466383270696 0x16ec4228c510b52 0x2bac3a28cc910de 0x1b5c65782550d82) (w 0x15ac45981690c8e 0xc3a2c8c569034e 0x16f41118bef15e2 0x7fc22482608b77)) (q (w 0x1a3c0c786ad0dc6 0x15941388bef0432 0x187c31585310c22 0x16ec32086450c2e) (w 0x257c32386610ad2 0xbb455689971252 0xd3417a834705f2 0x248c4868a8484c3))) (q (q (w 0x263c130886f1676 0x1b5c657859105ca 0x22ac44081690c8e 0x15ac45985691042) (w 0x243449141a7834e 0x14b437242619676 0x148c45445918a62 0x1ab62758ac28b77)) (q (w 0x20b23bec53119ad 0x248e5b2890d82d2 0x25540e285f704a1 0x248e491886e9587) (w 0x2562578c1a51281 0x216c3df89d512a2 0xcec32c82e905ee 0x32a41728353066e)))) (q (q (q (w 0x243458a88211156 0x15b439988af1246 0x13ac2d742e9834e 0x269c4c747bf8c62) (w 0x22bc4228b1506a2 0xba4486832f04aa 0x2c545a64b69834e 0x20844558b6916ee)) (q (w 0xba40d3856d0d2a 0x7144c74b69921a 0x834667824d06a2 0x2c545a68b77108a) (w 0x22ac4868b6910de 0x1a5445888af1042 0xba412a81a70ada 0x2da62ff871885d3))) (q (q (w 0x31460d389a7115d 0x305e30c8621182d 0xd4256bc1c715ad 0x211458a8c51131e) (w 0x18842b7869516ee 0x69c41088ab0c32 0x31ec4c74c5184aa 0x32be58a835105ca)) (q (w 0x23b4661c3bf0c5d 0x2e2c3be87fd09d6 0x2084455888104ee 0x1ccc1508658998f) (w 0x331c459856f09b6 0x9c4657884504b2 0x23c45f787210eba 0x190432185bd0446))))) (q (q (q (w 0x22bc2b488211156 0x31440b482e9034e 0x2434437832f16ca 0x1592568c16915a2) (w 0x190c3be84eb1986 0x23c4390875d0eda 0x263c4d388451716 0x2d341a8825518a2)) (q (w 0x22040b48b1506a6 0x69c45788211156 0x15a45614b65921a 0x6d2628c1a7115e) (w 0x16ea657c2470036 0x16f41908ad30242 0x191c3548caf03f2 0x194434c8c51108a))) (q (w 0x263c17682f91352 0x208445581691952 0xcec19e87df0ad2 0x2b445b28327066e) (w 0xba60d382e9121a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073939),(8,80274013601808),(15,6937391252185562137352696987500616),(28,11677712430),(41,66498447071048940483936400),(43,1089990971155439762),(48,13825605679),(56,193138595101796551330933850118),(81,127001244287006),(91,64383048328715367900954771),(117,70124486732194071539032209),(131,85768014356507),(151,1040450275608486035),(166,119861063303371),(168,13893157009),(169,8966176092744169717970),(170,127008761258150),(180,95),(189,9798991907),(194,106663836270726),(195,106664104706182),(196,106664641577094),(197,15234908294),(198,155186539809360768382819225098628385595426),(199,14905419600110310195234),(200,106663970488454),(201,106664775794822),(208,107214464712872),(211,117654657196118),(217,13873572903073956429896),(218,10847144912192706764806),(220,96768768680071),(224,51680737886233),(229,8523413684433464967302),(230,1035923583082487942),(231,1035927981128999046),(235,6937420966373282454330931436748870),(242,11745444009),(257,10994520702001000833034),(258,10994736874783114616842),(263,102266259734699),(264,128654538801323),(265,128655344132262),(266,128655344124075),(272,212523165492200682788326650029407069528578917757329434),(304,1094490720478625975),(313,1414162722278776874),(320,11289668611578937106450),(321,11289920813158069854226),(322,11289920815357093109778),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(341,12214255649),(342,1711543786435682336),(357,12322848430735546228806),(363,837771247530205330),(372,117654388654128),(376,69823804902827260046139414),(392,1414162721943142426),(393,423370803921633306),(408,114363101945991),(439,14794739153262386675778),(458,12027664488512367419398),(459,208914927550524),(460,28413151358217949630693398),(466,4243233078744483151910),(471,963883583378350214),(472,1035941177416278150),(473,423386747242807325),(483,31243321877582079523831428445331070963849705832482),(486,8966167083895043580058),(493,1040449725315375251),(498,2028466290842674116885172300431366),(500,12175256455500821782538),(501,12175328513094859710474),(502,6775141880085588885621298107613254),(507,8707921672962785788108),(508,128656686547147),(509,128657491853515),(510,128657491869899),(529,130303671894157),(535,7626473243893440432978681079103554),(537,963870386016690230),(551,8412670175645416308881),(553,1094475876802961555),(556,8412670175645214982289),(558,2028466291749516060052333485178886),(562,104576031414278396255133725),(565,916177787583101432530488442964),(566,12470512451469814947858),(567,12470512453668838203410),(578,1089990970954121427),(579,981902380739747986),(580,1089988771796639890),(581,1089990970819895442),(582,1089990970954113170),(587,16242229475),(590,100061665755190),(596,1103511116020621519),(602,11326751249810657181730),(605,4280113051144815247392),(615,118761685803158),(621,133605830852786),(625,14362542169),(635,14564376728),(636,819754099772031030),(670,14832844956),(671,1094495120471548054),(677,1022601344229814078840305811543),(681,12618090908207934595091),(682,27506272499040244306853919),(691,175934544412704),(694,194620672491619),(695,194621209362531),(696,194621209395299),(698,1094498966547349654),(699,124807925784691),(700,16242262243),(711,129207784300714),(712,1837523629790265410),(718,128106460790951),(727,1621353597059530792),(731,128108541313192),(743,129207784399023),(752,1693413390254841912),(753,1639370194860736556),(757,130307833036972),(758,10201276446),(759,824241204979875926),(770,13651113095330339184727),(781,1693416687716180024),(785,1089954680358510679),(786,16443408564),(803,3539038),(804,14351864145614343323654),(805,1026940026482221263),(806,14499438098204019736582),(807,14647012050793696149510),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,113813011112134),(815,3514655),(816,3547451),(817,32644465531862044113453116),(818,837768498281513018),(819,3514641),(824,3318039),(826,3514649),(827,3547417),(829,3318043),(830,3416349),(831,3514653),(832,14757656497436332810258),(833,3383583),(836,963869287847886934),(837,3547423),(838,247603725700719154157431570448),(839,14647165183078376472610),(840,14499591248083033849922),(841,14315123807345938333762),(842,3187043),(843,133606032556210),(844,3186983),(845,1612345298024587305),(847,2150183021712667094620374800023562),(848,163425616307353245215308726278),(849,3350827),(850,13355929156955920621615),(851,1094503367748239538),(852,3547439),(853,1040455772629557383),(854,1585318751183118368),(855,3186995),(858,3350835),(859,423371354281492506),(860,69521204589670402503540930),(861,28413151322158912619364374),(862,129207314800838),(864,3547447),(865,3383611),(866,423371354281426970),(867,15637995687),(869,12212194965348715659298),(870,9798991939),(875,3547457),(876,3187015),(877,68915671629080378624647303),(878,3252579),(879,1094495670428213395),(880,3285329),(881,14942313105852063088706),(882,15052993570294320398402),(883,3318099),(884,9039940540592490430638),(885,2068998919981883390543564107759622),(886,9798991973),(887,3187019),(888,175933739196448),(890,3383631),(892,50033148035103),(893,3514703),(896,9798991902),(897,3187027),(899,126453636186214),(900,1044962121035997319),(901,3514715),(902,423388948615282714),(903,100949254004974105169363023),(904,3514711),(906,423369154989801494),(907,10551929453568162258970),(908,8929061902373466046630),(909,96768767647783),(911,133050705952882),(913,14362026014),(915,1040450275608510671),(916,85771705958428),(918,128652659441770),(919,15369126022),(922,16443408569),(923,11585073225236054728730),(924,11437373169657520209951),(925,289712427268374171202571796498),(928,3383659),(929,3416427),(930,3481963),(932,1819514179955556396),(934,15705358563),(935,1026940026280878283),(936,16443408573),(937,3416435),(938,3449203),(941,16443482301),(943,1026919683100868776),(944,396364600662482975),(945,73146875099735434166681735),(948,12618090910408166268998),(949,65289927187896921448718471),(951,109413756493959),(952,129208119345182),(953,118211795427475),(954,601710194387062244390360170690),(956,10551947470165694996502),(957,100616656593031),(958,1824012830908153922),(959,190221619118106),(960,8486529211183694143622),(961,4243215057748501389391),(962,70730536080009972552138919),(967,1441184320109936669),(968,7711135357172067811350),(984,83572682702872),(985,1666430276136091730),(991,113652309221981851140685864),(1000,13825851536),(1015,259998541189180248672323338274),(1016,7158183480143924879494),(1029,12618090910408166268950),(1030,282280554095039643588122443794),(1032,100065357119542),(1034,102264380375098),(1035,69520060747405050101547142),(1036,1035943925054292115),(1037,1053945129088696474),(1039,113259496652878),(1041,16309330098),(1043,119856566419546),(1045,73753441168057331587858579),(1046,2629726),(1048,11326598117525976858630),(1050,115459191160925),(1052,120410483581133),(1054,1099011912359174291),(1056,517962339686219808),(1057,8965991421517195591814),(1060,27808651550416138681237526),(1061,1562782060006162458),(1062,101167352037427),(1063,16617053857906804222975521130776256530),(1093,109411771653782901061181479),(1096,133605831188693),(1126,1094495120471548102),(1127,1026942225639678146),(1128,13893189713),(1129,2629919),(1130,126454038577241),(1131,51681073430560),(1132,8412710711340798976150),(1133,129206509478033),(1134,238056146141216),(1135,3449209),(1136,522465939313590304),(1137,1094503917638443206),(1138,8412692696941886718105),(1139,4280068014049029718048),(1140,106664641618054),(1141,4280068011849469591584),(1142,193519952723999),(1143,2892063),(1144,3383390),(1145,3088695),(1146,133605831123122),(1147,3246987262537337356310),(1148,2170465435547780508135207559380998),(1149,51683221176352),(1150,51682952740896),(1151,3246987288378746650656),(1152,51682952478749),(1153,2028448957264014187371642338213922),(1154,63777983365176),(1155,3481959),(1156,2711851),(1157,1058466873409683663),(1158,321),(1159,100617260548153),(1160,118211393175687),(1161,1094495670428688586),(1162,6107627552),(1163,8412692695292820635842),(1164,113813212455110),(1165,73450766883216111613165715),(1166,129205167055014),(1167,1058448729051619463),(1168,11142297321521979711530),(1169,117660227125296),(1170,8412701700842472407194),(1171,1094478076094898346),(1172,3506270),(1173,3468397745861227175958),(1174,13960339527),(1175,8375664079363223412871),(1176,101167351095319),(1177,108205613165563492789141574),(1178,1630361895557636173),(1179,1040440377856114857),(1180,8412701699742960730266),(1181,1044962120431952007),(1182,1094481374629748870),(1183,3394610785512663023642),(1184,170427993702438),(1185,1094498968695120022),(1186,1012661248707141040212998701062),(1187,175925820325936),(1188,1842027227269890082),(1189,51680737886240),(1190,1179681),(1191,12550791341),(1192,1040432681274515591),(1193,2629947),(1194,1044962122311065775),(1195,4243174525901610647584),(1196,117657543163990),(1197,65289669010057027776749704),(1198,55314591967526261657600136),(1199,3514721),(1200,2892097),(1201,3481935),(1202,522468138336845856),(1203,927841588460568607),(1204,707150362641645626),(1205,3383643),(1206,2892123),(1207,1058472920723611783),(1208,3416379),(1209,1040449725382910154),(1210,3440734),(1211,3481903),(1212,1026942225639629000),(1213,14765744323),(1214,3383607),(1215,2629943),(1216,1414228693312036890),(1217,199018786103370),(1218,3449175),(1219,2810143),(1220,3383639),(1221,129207314800721),(1222,2547999),(1223,117659958689849),(1224,1040432131183337622),(1225,117659958714422),(1226,2892119),(1227,3416445),(1228,986407080079573139),(1229,968374535266123910),(1230,14430003350),(1231,1062978718233223343),(1232,8486331036855090659496),(1233,12765561280205473407007),(1234,1094504467595583658),(1235,127005875372207),(1237,3416411),(1238,2842967),(1239,1094503917571162290),(1240,127008023118031),(1241,1585318751720046624),(1242,127006881996969),(1243,1035945575462789254),(1244,127005875364010),(1245,8486484121853924925523),(1246,51680267993117),(1247,7708172377343631250118097261527066),(1248,15503745190),(1249,972895730904776839),(1250,8966135548799832473746),(1251,1053905541636317214),(1252,1089999759597133854),(1253,128657491878086),(1254,972895730301157543),(1255,16309330130),(1256,972895731307430035),(1257,127248408100490533333819430),(1258,842274297670213779),(1259,1058448728716075162),(1260,129206173802669),(1261,127007553347719),(1262,1441182670238515217),(1263,11745411121),(1264,3383667),(1265,3039553),(1266,118211460325511),(1267,522468138068213789),(1268,10469482526),(1269,226506375364664),(1270,12617969311018801094687),(1271,102816753819802),(1272,102816149790893),(1273,226503422312480),(1274,2213875032012842336282),(1275,2028448957264014187361744988487686),(1276,2028404384168011861222355525255174),(1277,936836693155217457),(1278,206723823337528),(1279,206715971100697),(1280,102816283836477),(1281,977373487780929670),(1282,114363102060679),(1283,203417369329714),(1284,1040456872678252694),(1285,265738769112760346),(1286,1040450275608019079),(1287,968374537145409671),(1288,1026937277300465858),(1289,16616688732438838669006218255830958086),(1290,1062978719844098255),(1291,1058466323385409671),(1292,13208332681418425950255),(1293,6309308941347003523098),(1294,175925551824928),(1295,1026938926433222791),(1296,1711431637256339501),(1297,11745411115),(1298,129205167063215),(1299,226503355203616),(1300,8486470663288824971398),(1301,13651108582383788974135),(1302,986406529451647123),(1303,69521315270132641979064454),(1304,990912328639144083),(1305,968388282987135111),(1306,102816082665626),(1307,13355929156954310008879),(1308,13893181575),(1309,423371354281492522),(1310,14698438810),(1311,6107168793),(1312,1058466323049865370),(1313,7416487435123968778406),(1314,102816283836459),(1315,134702590918808),(1316,1094495120404332698),(1317,3449191),(1318,127008023109834),(1319,118211594215559),(1320,8412710712439907877058),(1321,1094498968963571890),(1322,972895728220422279),(1323,968389382498336903),(1324,100615380688935),(1325,950360688727310483),(1326,1695939),(1327,1035929630799093894),(1328,69519986937908557633470598),(1329,8486326530506415587462),(1330,100615380738099),(1331,1094503917571096746),(1332,1094477526070509718),(1333,1094477526070542490),(1334,1558295504352436253),(1335,896316943107408007),(1336,120960977158227),(1337,8412683683694915035271),(1338,120960976576539),(1339,1094498968963555482),(1340,1058466322915647686),(1341,118211594494102),(1342,819734300642893855),(1343,51683221241881),(1344,1040449725516931207),(1345,120410617782426),(1346,1094498968359362743),(1347,423355959239458838),(1348,828762948898046099),(1349,2842911),(1350,63228227551288),(1351,51683221241888),(1352,238048294404128),(1353,481935743771099215),(1354,6107578442),(1355,8634067138824709456076),(1356,175925618802717),(1357,226503153811488),(1358,109412682498185),(1359,282280554205729115229634494482),(1360,134702725243050),(1361,86441664356061815668711446),(1362,1630397080600928330),(1363,1040449725517127830),(1364,51681073496096),(1365,1058473470949195949),(1366,3407966),(1367,13960339531),(1368,69293514628531661270652851772896010322),(1369,1099011914909311159),(1370,11812593707),(1371,129207784562893),(1372,208923651702844),(1373,269902968788159846498022473772),(1374,1292563883072307222),(1375,73450914556265487358607560),(1376,127008761110697),(1377,127008761110703),(1378,1585318752055197721),(1379,269902968788159846498022473789),(1380,259998239548003133278107533346),(1381,1873549128207368224),(1382,51682952347677),(1383,1058466873409659034),(1384,117660227231830),(1385,63778922938460),(1386,3506207),(1387,1040455772629491847),(1388,73450582312183786861117594),(1389,29922832695026112912244742),(1390,127007486197895),(1391,927841582420713503),(1392,63475173277808086433841299),(1393,127008023109713),(1394,133605831114962),(1395,8929215044004330725581),(1396,7933054830278254051511),(1397,3473502),(1398,118761685926023),(1399,1058466873409683661),(1400,1396146124410445865),(1401,282280555275775397087943393298),(1402,51683221012505),(1403,1094493471136465043),(1404,10552235715936553009183),(1405,63777983397948),(1406,6107627551),(1407,819750794995089439),(1408,118761685434451),(1409,2089335797133173826439968242941962),(1410,103366642786331),(1411,120406858768467),(1412,1715923141249400864),(1413,129207784661197),(1414,1094504467595583690),(1415,4280068014049029750816),(1416,21475328025),(1417,1044931877888565280),(1418,14362001441),(1419,8929206035155875692742),(1420,208914994790459),(1421,1783485382936592428),(1422,1040450275608436886),(1423,1094498968963571893),(1424,1094503917571203273),(1425,123615100291544634567647238),(1426,777500098112323837167787278395),(1427,34458149440711615975153682),(1428,824258249557745814),(1429,16617053865335653605904364094353457158),(1430,51681006321696),(1431,69823472938063306996383879),(1432,7674768884197953249416),(1433,8966176069101918019757),(1434,1711418441908846649),(1435,118761684885527),(1436,8634067138824441004186),(1437,1094477526137757862),(1438,2028471242602572963445848871862306),(1439,8412710713539151020189),(1440,8560329705972183711912),(1441,8929061901822569136274),(1442,3367548648892260790728930442054176270729756678),(1443,8670996655768946098330),(1444,1094493471136735379),(1445,175925820325920),(1446,21475270688),(1447,175925820260384),(1448,8929070911221921120426),(1449,522480785271013458),(1450,4280162597888548651090),(1451,842273746773524627),(1452,65288783422205408773849233),(1453,1094498968963268755),(1454,238056951447584),(1455,130306826453197),(1456,73450582456316567458594962),(1457,1094478076094898330),(1458,117654388654140),(1459,6494033124652764766344),(1460,6863017558368784269427),(1461,129207314809039),(1462,1044962122311327951),(1463,1058466323519676623),(1464,1058470170803519662),(1465,259998541521257670796114231330),(1466,68916852301775236653883546),(1467,14315123789751940145186),(1468,1094495119531794579),(1469,71032804572534009448906897),(1470,129206509478086),(1471,1026937277166207170),(1472,194067560792096),(1473,14564376781),(1474,86441553801713007995387935),(1475,127557308907629),(1476,122407096840658888262115334),(1477,14905419600110645796898),(1478,102816485294234),(1479,1094478076094660755),(1480,203417369460818),(1481,133605831155925),(1482,927827294809628700),(1483,208914927550523),(1484,11745443985),(1485,1058449279075868826),(1486,1094503917571219669),(1487,120960977551507),(1488,11745411217),(1489,1044962122311000233),(1490,11745443889),(1491,28413151371729298268962848),(1492,8670987648019868377263),(1493,1094475325906272403),(1494,73450582456301174026977334),(1495,1040428282691272873),(1496,103366643761299),(1497,819740354467119158),(1498,129756331581489),(1499,1441248099434954784),(1500,1053944579668435079),(1501,1040432681274695830),(1502,106664373141638),(1503,968391031765778567),(1504,1040455773166624934),(1505,65289410746611903719719060),(1506,69823804979453883109982342),(1507,1058470171944542378),(1508,599232499111764944048062873734),(1509,7674638263316085186705),(1510,1878064824006098994),(1511,423364756406353958),(1512,11437499272096421175334),(1513,125908511481958),(1514,8707921672960638042284),(1515,1044962121573064870),(1516,118210788769881),(1517,1441184319505956881),(1518,1089992620221554834),(1519,9003105589342474756230),(1520,1103430291244384288),(1521,6899906536318566621334),(1522,129207784546474),(1523,7158165463547197448326),(1524,927843788289327131),(1525,1585318751786762269),(1526,129207784284330),(1527,51681006338090),(1528,8929251051358054056050),(1529,68915929865478614002499718),(1530,873795096478367878),(1531,8412526042313250930856),(1532,98967590600734),(1533,824256600088977543),(1534,133605830893746),(1535,12416573609),(1536,986399381686542483),(1537,8523328098446211088519),(1538,8523413693231168536710),(1539,127007083249801),(1540,1094503917571063974),(1541,102816753819818),(1542,133055269216342),(1543,101716571013289),(1544,100617126535303),(1545,85772108242972),(1546,119856968712281),(1547,35364843809933331624427554),(1548,100949253964441708053258310),(1549,73450730012249808406995078),(1550,1053962723422486682),(1551,13355924648408021327914),(1552,409875950105526298),(1553,73146948904731627220058258),(1554,14631010397),(1555,133054732345422),(1556,7600878270131204579382),(1557,8486321992267675230262),(1558,127005338452103),(1559,6899893028269067485214),(1560,1058470170803527855),(1561,1058448728514551943),(1562,7969961829223346929810),(1563,127005405601927),(1564,96768768532615),(1565,119857237680279),(1566,129207784300717),(1567,98967925956638),(1568,65289410570967669760229521),(1569,6174736409),(1570,104576031423286146071388186),(1571,990912328639144093),(1572,14630494238),(1573,1094503917571219657),(1574,1058442681200779430),(1575,130307833028780),(1577,846779546229465235),(1578,968375087236792473),(1579,1094498966815842487),(1580,73450877460089516103991465),(1581,16242221173),(1582,1089970077414260853),(1583,124806650757288),(1584,8412557571359201657000),(1585,68915929865476964466614406),(1586,981888085410529436),(1587,1099011914909573335),(1588,1094495120471548039),(1589,990912328102273181),(1590,68915671624569631903293594),(1591,1094477526137757831),(1592,68915671629080378624761991),(1593,792729751819272222),(1594,8412710711340798935190),(1595,100617126535337),(1596,968375087236792467),(1597,1040432681274720431),(1598,63228227584060),(1599,73448811005867911578877978),(1600,968375087236694151),(1601,927798153926205470),(1602,11437499272096421175318),(1603,8375664084311025746090),(1604,8412589094906856038568),(1605,927840490828922958),(1606,828762948898177171),(1607,981870484633411611),(1608,963870386016215063),(1609,837753099749113888),(1610,69518842685763405895426071),(1611,1035926881885814886),(1612,128652524994607),(1613,119856431841327),(1614,133050571571247),(1615,8966144560948835467414),(1616,1094495120404390089),(1617,11437373169657520111647),(1618,7969961829224152457350),(1619,73450914497694500866375827),(1620,1441269534274551856),(1621,1062978719374221482),(1622,1062977069301235857),(1623,747804643539490373091471999016),(1624,68915671629080378624622727),(1625,968380583989420183),(1626,539805937133561809179447034001),(1627,1990851),(1628,1099011913835569335),(1629,972895731106341011),(1630,118761685672083),(1631,117657408553007),(1632,413),(1633,1693417237471961161),(1634,238047958810662),(1639,8670933581732514545725),(1641,1711431634102132781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7a2ddc5b31745 0x25622dec11d051a 0x16ec34485bd186e 0x22bc2b4824f040e) (w 0x1cfc3df49a9834e 0x305c32c875d120a 0x26a4422825911e2 0xba412a834702d2)) (q (w 0xcdc19e833b0fbe 0x22ac5688b65064e 0x25620d3c1a71042 0xba6308860f015e) (w 0x2bca3dfc0930509 0x48456749a98132 0x194434c8cae959f 0x22a456787de95a3))) (q (q (w 0x2b3e28e85230a6a 0xfb25b2c4b50501 0x2b3c2c8889b0772 0x15942b185230a62) (w 0x1bcc45888ab1102 0x2e8e2e5843887db 0x2eea628c4831461 0x1f7a663c1c517ce)) (q (w 0xc9c19e831f023a 0x332e3a285c29993 0x1642666c3f5173d 0x11dc5bf4cd18cae) (w 0xcec04d8b6496ff 0xd4c5a6860705f2 0x252c36787531952 0x22ac5a988f1155a)))) (q (q (q (w 0x2d960b481a71042 0xb946648c6f12b1 0x216c6548353052a 0x5a4478894b0d9e) (w 0x2d92654c923162a 0x22cc4918b15060a 0x2132491cca9181a 0x242a426c1c505ca)) (q (w 0x148c45483f516fe 0x2d9644188ad0a3a 0x23f4320843f170d 0x165c2d4862d0c52) (w 0x269c45782510346 0x1db44838351131e 0x69c4788aeb0d9e 0xcbc491825502d2))) (q (q (w 0x2ae2316cb1510de 0x2cd45474ab996ca 0xe525bfc8f10eda 0x165c2ca8369035e) (w 0x1b643a585a90bc6 0x176c5bb8659195a 0x2d9432186450c42 0x69c41088ab115e)) (q (w 0x1e7412b825904aa 0x6be21388b104b6 0x15cc4ed8ab905d1 0x1e741978455035e) (w 0x23c43b6884504b6 0x248c3168aeb120e 0x6be458886f02d2 0x1ab432c859116fd))))) (q (q (q (q (w 0x23c43908b4d06a2 0xc3c02583e885d3 0x14c40d781ff0b92 0x2dfc44d86ef0a46) (w 0x2d341a882e916ee 0x2bac3308745162a 0x22ac440890d0c8e 0xcbc0b481a71042)) (q (w 0x211412b825910de 0x2dda0d7c9230c5a 0x181c23582770e06 0x31f43a985230a5a) (w 0x6bc4598c0d155a 0x21bc197862d108a 0x5a40d388211156 0x33244ac41af9246))) (q (q (w 0x27ca1cac883127a 0xba2316c8f116fe 0x311a174c8f10d9e 0x1f7c172898f04c2) (w 0x148c29a83511152 0x23c431686cf0a3a 0x9860d78b1502d2 0x138c01381730109)) (q (w 0x5a45678a8f0876 0xcf43ef8395162a 0x211412d879d035e 0x248c1308255199e) (w 0x1b8c2738a8e872b 0x226c35684410efa 0x258c1f6843f072a 0x22044788aeb0e42)))) (q (q (q (w 0x2e2c0d78b1502d2 0x333c42282590cb2 0x22ac49182551162 0x98419b88210676) (w 0xfb622a8b6a872b 0x1d7431c89fd1625 0xb32316c16911e2 0x211442d8271047e)) (q (w 0x7e41278927063a 0x1b043a2862d0b86 0xd1c1ca864715d6 0x5a40d38261064e) (w 0x6bc58a892304aa 0x22a462387de84c3 0x1474291853508b6 0x5a40d38b5318fa))) (q (q (w 0x9844598c0d035e 0x18c40ef818e834f 0x13ac3ae8ad30efa 0xd1c48288f10c5a) (w 0x30340d383370676 0x248c12a8b1504c2 0x5a441088ab1102 0x6be0e28212834f)) (q (w 0x2c6a130c10d0c91 0x59c55443478d1e 0x9544a343958a92 0x1bbe2f28caa8d1f) (w 0x272a3a5c0370705 0x23d42434845805a 0x7e45d244878c2a 0x220e22288fa90b7)))))) (q (q (q (q (q (w 0x248e4cb89ab137d 0x19220ddc1bb04a1 0xef44fb498f8196 0x104251808b0032) (w 0x15842b18643081a 0x1db4099813102b2 0x1b0c33f865f12be 0x40c29a830d0d92)) (q (w 0x982020c549066a 0x31c4c7408b8212 0x986275855e8263 0xd3a206c1ff1475) (w 0x143c2ec46c98d9e 0x1a403186548a1f 0x26fe057829a931f 0x63a4f9cc910ff9))) (q (q (w 0x44449149fd931e 0x1df45c54a3b8a46 0x4444c08a3a9573 0x28ee10485d69303) (w 0x2a7a22bc45708b1 0x1166187830b012e 0x2a3a54fc0d712b1 0x1d0c2e44acf8a3a)) (q (w 0xb6a589c56b155a 0x2e2a58dc2b50576 0xa5c5ad4b65931e 0x2abe55785c496b7) (w 0x50607f814100fd 0x1f525bfc6190fd5 0x20c41424ba585da 0x32ae31d86329953)))) (q (q (q (w 0x1b3c664c75d06a2 0x287612d8a1c999f 0xd1266ac4df0ac1 0x335e18f83250456) (w 0x46e32786790235 0x130a66cc06f0fb9 0xe266dc35906ba 0x9540d1824304a2)) (q (w 0x60404b8ca899bb 0x337e12f83549953 0x2af60678abd0e2d 0x175a670c5230c85) (w 0x98c12745e98bd2 0x33961c68a1899c7 0x339e032806b0235 0x1f32674c5a70fcd))) (q (q (w 0x82c2f44ceb80de 0x14d45ca89b28bd3 0x1bc45349b399aa 0x2bee2918afa99ab) (w 0x1ed2676cadf0fe5 0x46a677c2ed05f6 0x3143d6411b904a 0x31da678c4b71922)) (q (w 0x6846444c7784ce 0x33ce02e87a89913 0x12e638584b90a09 0x33d6136826f0ebd) (w 0x2a3c49484b9150d 0x1c4427f84be8973 0x33de4948a8f150e 0x2fc267cc9cf118d))))) (q (q (q (q (w 0x61416d4bf1918e 0x33f60378bf899f7 0x1be267fc5230f3d 0x14bc3724d01888a) (w 0xbe44a4452f8a66 0x340e19e8c7c8a67 0x1fd225cc1110971 0x21b2682c86d00de)) (q (w 0x7e45f64d0780de 0x342e13886b69a13 0x75a38cc1bf0e31 0x9043624d0d876e) (w 0x343e088832f165a 0x34462c1857f0c5d 0x2aa63f982ed1551 0x344e45480cf10b9))) (q (q (w 0x2b1a68ac10b13ed 0x18fe31f86430816 0x2b1e1b383610b41 0x1fa5e5c26d1795) (w 0x10042834d1780a2 0x148455688fb1356 0x36c0e48c029a33 0x1c0934c038062)) (q (w 0x3476091881e9a37 0x1d7a68fc9490b21 0x44442942b98572 0x348e05c80f49a43) (w 0x33ea692c11f103d 0xbfc5ac4cfb8312 0x35633680d496b3 0x19b617e828b18a9)))) (q (q (q (w 0x1a665bb86990369 0x13c10585e70475 0x349e13d86b68477 0x2643278679022d) (w 0x5ac0b88788822f 0x19e606b87008c9f 0x18d2130c44304c1 0x2a52694c2ed09be)) (q (w 0xe342cd4d2b88c6 0xd0419f8bf89a5b 0x34c617688589a5f 0x1ca227cc2ed09f1) (w 0x240a699c009001a 0x34d645a8825110a 0x8d61a18235028d 0x34de1b3836316e1))) (q (q (w 0x119269cc45f13ed 0xf9c28444658a4a 0x8a464443e7821e 0x34ee26f89048a4b) (w 0x11b228cc3dd0a31 0x5bc3d6446d8e06 0x30c67b4d3d82ce 0x2441340c389c2)) (q (w 0x13bc3de44e1801a 0x138645b84e099ef 0x33dc22284ef0f0d 0x2c3269fc5610ac6) (w 0x1eda6a0ca67045e 0x5b43d64d4389de 0x5843c3416582ca 0x190a0b2c1650f16))))))) (q (q (q (q (q (q (w 0x1bc4514787981a 0x351e5c98ae49a8b 0x13ea6a4c59f09a9 0x38c0c54d4b87ae) (w 0x11143d44d4d81c2 0x30945474d4f914e 0x2d0c0168bc89aa3 0x65c38c4bc99032)) (q (w 0x354e1d384d28e33 0x318e0d0800918c5 0x13ea4f5c8f113d5 0x355626884d50796) (w 0x293448bc363122d 0x1d3462b4a4d874e 0x245c21e4d579666 0x3566388880a922f))) (q (q (w 0xb82544c0d71511 0xb40e64d5b81be 0x357e1fa8b709abb 0x34ca6b0c1870bb1) (w 0x14d45ca4d338fca 0x8e611c84229ac7 0x16f21e6c5870799 0xb146784423867e)) (q (w 0x30662a68c188b7b 0x314a1f3c54f07cd 0xa1c56c454f814e 0x1ab62a386ac95b3) (w 0x2f7a629c299194d 0x9b411d4bdf800e 0x2aee2c08aba8477 0x20aa60bc183182d)))) (q (q (q (w 0x16041a3482b8532 0x46e442811a868f 0x1aea5baca3d16e9 0x57402045498a92) (w 0x1aee0c08a128083 0x26ca509c19718b1 0x150c4c045458a8a 0x26ce2b9860e9303)) (q (w 0x9825efc00f17bd 0xd0411d42618a8e 0x151e2a68c448477 0x2bea2a6c583182d) (w 0x5ac1d945438a86 0xf1e2a883c68767 0x1224253837d1671 0x8bc6444551983a))) (q (q (w 0x8a61148210845f 0x2ac64d587531561 0x177c22f82770fdd 0x1a945a986070bba) (w 0x2bac3a286190ad6 0x2012352c9750eaa 0x1744024afb9906 0x305e6ac89289673)) (q (w 0x622622ccdb1101 0x137c4374c598526 0x1a06002868090df 0x1914320853516fd) (w 0x329e56687d69907 0x2ba61b0837515d1 0x2c02678c1b70495 0x137c3444d5989ae))))) (q (q (q (q (w 0x21b402f87949acb 0x182c52c859a9acf 0x1344269845b070a 0x35a61498c7894b3) (w 0x2ba26b5c2071911 0x31e21b8c37106ca 0x3844cc4ae9852e 0x7360f481cc9333)) (q (w 0x35b63a68ad909b5 0x298614a8a6114d1 0xa4c6b7c0e114c5 0x275452f8b569ae3) (w 0x2e2c46b4a5f81ae 0x2a3c2c8877d1292 0x17be06f85ee9ae7 0x33ea6bac1670e01))) (q (q (w 0x35de65b818b18ae 0x2c262918b0919c1 0x35e61a8832f10f5 0x35ee17180af1685) (w 0x20243fe8c170ffd 0xc7c1498186982f 0x37c54f4d7d8642 0x35fe1938394953f)) (q (w 0xe6240cc8190a29 0x146c28b845b0a3a 0x2d40b980f48733 0x137c26881a69b03) (w 0x2a7c3d84d8389ae 0x1de460a4d85814a 0x2f406f87ad1a86 0x17be2f787b09b0f)))) (q (q (q (w 0x8346c4c2930649 0x64c07483029b17 0xdc42f78cfb0322 0x59c3e64191896e) (w 0x59c60b416b82d6 0x59c3fd4c1789be 0x363e0b388049b1b 0x280e07c8a0301e9)) (q (w 0x36460b5811d1ae9 0x14126c9c3271af9 0x24a43858a8f1ab2 0xaf407983029ab3) (w 0x2d2417180b1036e 0x38414b848115d2 0x2a1c05e8d5881e7 0x1adc05e8a6495d3))) (q (q (w 0x298a532ca87072a 0x24b43b44d958156 0x277641689dc925b 0x365e0c081830c15) (w 0x181c234840b109d 0x303419b8ab115a6 0x25d43aa8aad0f0e 0x22ac44088f10eda)) (q (w 0x137c0d344699166 0x150a558c9150f0f 0x30946814d998c56 0x35c40c84d038fc2) (w 0x15ac23488fa9b37 0x22bc45988b10a46 0x245426f84e709d6 0x366c18282c508d3)))))) (q (q (q (q (q (w 0x148c31f88fa9b3b 0x22044558c0d1b3f 0x245426f84e709d6 0x36742dc88f10eda) (w 0xd8c0c44d9d9b36 0x362c10683250bb2 0xc1424b84691b17 0xd426cecd9d058a)) (q (w 0x35a4172882d1b26 0x20b66ce83710322 0xa54192820d1ad9 0x185c26f8b089ad3) (w 0x366c6bb8bdf034e 0xc7c1938d6914c2 0x35ca416c82d052a 0x2d3431782f90b56))) (q (q (w 0x25d446f8619151a 0x137c6b6c8f10d9e 0x22144238d9b1152 0x22f445c8825116a) (w 0x16ac4274d93905a 0x2d34296862f0c0e 0xb1454789350c32 0x22445a8885060a)) (q (w 0x25d43aa88df0ad6 0x2ab43a188f10d9e 0x2a7c52c484f9172 0x135c26f8c151152) (w 0x25d45258755109e 0x364c6c588bb0ad6 0x209c45c8497117a 0xbec1ca484f905a)))) (q (q (q (w 0x297c19387c10ffe 0x209c4278d69171e 0xbe466f482d905a 0x6041898812909f) (w 0x137c48a493582fe 0x235c299835494b3 0xf8437286e31716 0x23c43678b4d152a)) (q (w 0x21a4409887907c3 0x14ce27584e710e6 0x44440381ff17dd 0x201a66fc5231ab2) (w 0x14ca6acc7fb1526 0x298c22d827119be 0x2ac42778d871b06 0x20b401c89290cbe))) (q (q (w 0x2f246c14533922a 0x13bc0d38d8709a6 0x197c48a84d709be 0x136a531c82d1252) (w 0x2f260c581930312 0x2f2414b8d6f1561 0x20b42998a631a6e 0x9942f385fc8a67)) (q (w 0xe9417e88790cca 0x21dc43d8d430f02 0x367a332c38510ea 0x289a3c0c8f10eda) (w 0x1b1c33282e511e2 0x35ec63c81a3036e 0x360c2698475015e 0x644070891509ae))))) (q (q (q (q (w 0x1996299882d1562 0x199455880f30321 0x88c3f740f38a66 0x2cb45a6862f0c82) (w 0x1b3c2968619065e 0x1024478876d0eba 0x2214299c8fd151e 0x22f443888b9104a)) (q (w 0x289e1348cf08ccb 0x2d3463e84eb1571 0x1b3c1978d6d165a 0xbe469a4a6391e2) (w 0x88c27384eb0a62 0x2d3463e83510c82 0x18641978b2d0a66 0x1db43678825110a))) (q (q (w 0x2ac645e88b911e2 0x31e641680f310e2 0x2e2c6b986e71a19 0x2cb42968b4d04b2) (w 0x1b3c26f88fd151e 0x337e494871111e2 0x209a678c3b70b31 0x2c4417287c108a6)) (q (w 0xcbc47886cf06a2 0x20b40798c7910e2 0x225c41b82e881e7 0x1c7a174c619184e) (w 0x1c1c0bd86cd1ada 0x19042d48b86905b 0xa4c5224b878c5e 0x18dc465871f0b8a)))) (q (q (q (w 0x1d0c12a8b870c32 0x235c21f875d0eda 0x2a3c47e88f1155a 0x35f4193851707ba) (w 0x291656780f3147a 0x20b263cca3d1af9 0x147440c482d8dda 0xba240cc619161e)) (q (w 0x96428b8b8707ea 0x1d743b6825504ae 0x23c446b851d087e 0x20644628a8f11fa) (w 0x31e41938039105a 0x3cc24b8a451b16 0x190c55c88d685d3 0x22ac6068b4d064e))) (q (q (w 0x137c63c88211102 0x23c43b686cf09d6 0xba407980391b36 0x14745388b529033) (w 0x30344588c7d0ad6 0x642410c8af1166 0xc9c41088af9332 0x135c0798a3d1afa)) (q (w 0x2062174c2e909be 0xba624b82e91b16 0x206650381811ad9 0x21dc5a78b4d1571) (w 0x20dc66f4821905e 0xedc410881910f6 0x2a3c0d384bd06b2 0x24a438886cf11fa)))))))) (q (q (q (q (q (q (q (w 0x1d7468889750eaa 0x11fc416481991e2 0x147428a845b1032 0xba401c84fd151e) (w 0x37c3d8481981e6 0x69c4cc84ef1b06 0x1c7a3d8c4d709be 0x1bb40bd86cd14c6)) (q (w 0x69c4cc8707102a 0xe440c84d709be 0x235a40cc0f305d2 0x16444a4865919a6) (w 0x116c5a9818306be 0x18bc6888515077e 0x1db428e82f505f2 0x2a3c47e8a8d0eba))) (q (q (w 0x296a410c61911e2 0x33c43be482d815e 0x7f4126818f0346 0x18a41ee85c503f2) (w 0x2e1c28b82f90c6e 0x147421f8b4d06a2 0x1d743b68a4b0e86 0x2a3c47e82550d9e)) (q (w 0x2cb44788975155a 0x225c41b88cb065e 0x208443d88c9118a 0x11e43a58d808c6f) (w 0xfd438f8d4f0152 0x145428b87cb05ca 0x14743f58b1106a2 0x2a3c47e8acd0d9e)))) (q (q (q (w 0xcbc4638a3d11e2 0x125c585882110f6 0x3cc17488190c6e 0x69c26b88ae85d3) (w 0xba607982e909be 0x15d231bca110875 0x12fc05e818b0312 0x69c51e89290e22)) (q (w 0x120c23e81a709be 0x3cc174851508b6 0x69c23e87b08e97 0x3cc1748a8f09be) (w 0x10d2079c74b0a3a 0x4746a842e99422 0x22f44b48d028e97 0x642234c30508d2))) (q (q (w 0x3cc16284690e96 0x11a46c284d08f63 0x137c26b80f3058a 0x1232234c7b109de) (w 0x13bc23480ad0bde 0x11a607987b109be 0x11a623489150cc9 0x17bc6c280ad1b05)) (q (w 0x123626f84ef034e 0x31f2234c0f308d2 0x1ca438f833d0a6a 0x1fa22f7c1210246) (w 0xcbc36281ff159a 0x5ec2994665994e 0x205438f86cd0e0e 0x235c42d86c48a67))))) (q (q (q (q (w 0x199401c8ca7065e 0x17bc0808533023e 0xcbc17283948ccb 0x205438082df0f63) (w 0x26646c28189030a 0x137c27781a706e2 0x11a42f7866509ae 0x173c6cd446981e6)) (q (w 0x25642318c208b9f 0x4043a588270e3e 0x220445587808bdf 0x139c27588a9181a) (w 0x16e42e785ef09be 0x173e079849708d2 0xcf429a84df12ad 0x1ca40c8871f12b2))) (q (q (w 0x3cc2e781210246 0x245455889688b9f 0x4a607985cf0252 0x4a22f7c2191019) (w 0x3582094c0f3091a 0xd1c641448d92f6 0xd4410c82a305f2 0xcbc36288d70d6e)) (q (w 0x329c367876d0812 0x24d44788a8f11fa 0x404299811f0b72 0x360c0c3850e8a67) (w 0x69c6c283711332 0x14cc26b84df09de 0x3cc23485cf0252 0x6444ac4129892e)))) (q (q (q (w 0x2ac056861486e3 0x1c041978a6488d3 0x11a46bb8101102a 0x143e09480f30e9a) (w 0x2946c1890f1209 0x2ac05686130c2e 0x35dc69b8bc88a67 0x3cc29981290a1e)) (q (w 0x10fc2fe45338252 0x9942f388eb0b9f 0x6dc1bc8c5f0b6e 0x185c17282bf0e6a) (w 0x184c16e82e31b06 0x2ac05280ad08d2 0x143c2998cb71792 0x1fea079c0f30252))) (q (q (w 0x3124094c8070a8e 0x137c58a450f8ffe 0x18642318b548a67 0x1cb438f83710e0e) (w 0x1e0c3fd4371904e 0x59c3ff88051012 0x1d2e30c8b528ccb 0x10ec4db83cb1785)) (q (w 0x2d426f866508aa 0x25340b58b1501ae 0x3cc0ad83711a7a 0x12945ac8c8886e3) (w 0x2c419f84850702 0x8ec1498d7d064a 0x121605a80d7001e 0x1fd430c832f0a85)))))) (q (q (q (q (q (w 0x1e060b387ff1012 0x56c1b88d75090a 0x3cc0b5894d1a7a 0x35d46b8878086e3) (w 0x3da1b8c0f306e2 0x26dc1e583cf013e 0x2f422a843b1aea 0x69c60b84df0cca)) (q (w 0x12164a68d3d02b6 0x121406f8d951ae9 0xdc607983711a7a 0x121669e8a5f1ae9) (w 0x3ca332c1510ff5 0x45428448199aea 0x115421a800507ba 0x1fd406987fb0cde))) (q (q (w 0xe340b387ff0fda 0x12fc1ac83850726 0x12040d384df097a 0x35c05a80b108b6) (w 0x26ac40c8089052e 0x12144ba8aad130a 0x25340b58d8f01d2 0xdc407982c51a7a)) (q (w 0xb7c0e680f4822b 0x2ac052809f102e 0x56c08a8d3d1032 0x297c69e411581e6) (w 0x2aec10b8bd4839b 0x201c29685310bb6 0x16ac3528c7d0c82 0x1fdc30c862f065e)))) (q (q (q (w 0x23c43b6875d0fda 0xdc626f87f50072 0x147451483ef0a25 0x31f423f899911ca) (w 0x1fd41b8832f034e 0x7340b388031012 0x125c40c800f01ae 0x3cc08a8d8f1a7a)) (q (w 0xa5c06b8ae0839b 0x34f40e68d750906 0x736079811502d6 0x7341b8c11f1ae9) (w 0x456079811502d6 0x14ea0e6c56b183d 0x27243a543939122 0x2c422d81671012))) (q (q (w 0x35c6c78d8b0526 0x5ac69e8d75016a 0x4543c08435892e 0x16dc2fe448581e6) (w 0x51c29d83770832 0x32d41a1804f046e 0xb7423d81b705fa 0x35a414b80b105c6)) (q (w 0x35d406b80b5090a 0x34f44a6816b04d6 0x8de08a80f302b6 0x157c3bf84010fdd) (w 0x1c844d586210c3e 0x23c4556890513d6 0x1fb45fc82170a46 0xbf40b387ff0fee))))) (q (q (q (q (w 0xb8c16e81b705ca 0x2ac05280ad1b06 0x40469e8d8f1aea 0x8de08a80f3046e) (w 0x10d21a1c1671005 0x10d607981151ad2 0x31f4320821d16e5 0xcbc5f782f508be)) (q (w 0x186469d862f0c12 0x1db43ae87ed0fee 0x11ee4ba875511e2 0x69c5c384551451) (w 0x9c430c847b065e 0x2d406b826b0162 0x2024478876d0eba 0x5ac6ba81670fea))) (q (q (w 0x10d408a8d3d129a 0x199221ac0f31b1e 0x69c25e8385071a 0x261421a845b08fe) (w 0x363c6ba816712ea 0x10d60798237129a 0x10d426b89990a65 0x10d607982371aea)) (q (w 0x10d424182970161 0x34f46ba80d7016a 0xdc4079823702d6 0x3ce079823702d6) (w 0x260211bc4671a71 0x327a21ac971065e 0x315c637447b81c2 0x94c0f68d6a890b)))) (q (q (q (w 0xcf43eb453384a2 0x2efc2458a568ccb 0xd8426646a5800e 0x384517474b86ca) (w 0x27340c58bc08f03 0x28c2097c3a7025e 0x16f44f9481788fe 0x9d613a89408b7b)) (q (w 0x1fc042823300a9 0xd9400789c480ab 0x5a4554423386ce 0x20866ac87fe9033) (w 0x216e0b481110a09 0x2bd2457c7791516 0x243e0b487ad065e 0x1ffa49ac32f1031))) (q (q (w 0x59c403498182ce 0x26de0b48a8e9333 0x27260b48d0b18fd 0x14ea4f9c1691659) (w 0x2a4a517c37706f2 0x9ac4d34a4588b6 0xe544cb8b3494b7 0x297e0b48aad151e)) (q (w 0x298e13085dd15e5 0x1dd42b9841f0725 0x37c5808a948727 0x201c487893507c6) (w 0x4444e447758ff6 0x1dd61978775121f 0x44c30f8a630c89 0x27242a1899712be))))))) (q (q (q (q (q (q (w 0x17fc55689291042 0x298e0b488071002 0x1dd46c6832f096e 0x1474197890f0a3a) (w 0x444425885a8eeb 0x165431489469097 0xf9455d83910446 0x44c30f864504c2)) (q (w 0x1b5c4cb895f1496 0x25d44e48543152a 0x20143238aad1252 0x20043fb87ed0ff6) (w 0xe460b4832f1096 0x174c2eb856903f2 0x14ec1ff841f0826 0xe4c35c845b094e))) (q (q (w 0x28bc28e87750b72 0x26041978a5e87cb 0x14741f287758ffe 0x212e19789c887cb) (w 0x6a4168490f8222 0x243c3fd4a6585de 0xb5e05382d6921f 0x3382531c32f14c5)) (q (w 0x363452f4a718eda 0x298a545c32f0ff6 0x12dc425c84b0222 0x1dd41c9851d1516) (w 0x243c44e47758a3a 0x298e4c08a8e921f 0x135c25b890f1096 0x10d4565484b82d2)))) (q (q (q (w 0x5a428e87fb1b1a 0x9845798390886b 0x257c08985830c3e 0x17fc49489c90a86) (w 0x7e425b832f02d2 0x16e42e985d70ad2 0xffc26b851d086a 0x212c5318413083e)) (q (w 0x12b429d84d70a3a 0x44e0b4877507ca 0x1f221c8c3a314e5 0x24a4549895f158a) (w 0x305454743e582d2 0x161c5a0443582d2 0x29fa3bac5850332 0x212e0b487c1182a))) (q (q (w 0x243e05a80d901ed 0x230a4e4cc430f79 0x273e45089cf148a 0x29161b983750a75) (w 0xa5437441138226 0x295453046e99566 0x9544d34a5594d2 0x1fd4680879494c3)) (q (w 0x81c3af4a6390da 0x32ec61a4a7f851e 0x32cc506893c9517 0x5e45318321063e) (w 0x30e45064a6382b6 0x2aa44218c929553 0x1474531817304d6 0x4dc09f815b0226))))) (q (q (q (q (w 0x26d40044a638a7a 0x210c103828f075a 0x22dc4388321063e 0x4dc09f811314c6) (w 0x33dc4e449b58a7a 0x2aa60b488fa94c7 0x2a2c531845b07c9 0x5cc682831f052a)) (q (w 0x56c089851d0fa2 0xe429e8137027e 0x1e7a531c169136a 0x10d4176817313ba) (w 0x298c4388b6310ba 0x44c28e89b50072 0x14f409b813f02b6 0x56c567413782d2))) (q (q (w 0x4de0b4813709ae 0x151c021805b022d 0x158c390896b0a06 0x16e0b483e3088a) (w 0x1104579810b0a8d 0x2a4c27384eb0e16 0x5a448a8ad511f6 0x147425b87f5022f)) (q (w 0x10d643c88730bfe 0x10d44dac1670fe9 0x240a21ac11310da 0x97c27384eb088e) (w 0x245447d83370676 0x21643cd8a5f1296 0x227c43e881d0ff6 0x16c3c5479b82d2)))) (q (q (q (w 0x298e40387f70fda 0x17c3d387a1022d 0x45e25b879b14c6 0x1e6e1908a7f063d) (w 0x4b42ff851d022d 0x35da531c1130a7a 0x71450782e301c2 0x298e21a8a63052a)) (q (w 0x29fe42181b90f35 0x143c4d4c4e71351 0x20a287c8011042 0xc9c52f413b8276) (w 0x26ac287813b14fe 0x273c21f84410886 0x17fc48a88fb155a 0x2fd209dc1690a3a))) (q (q (w 0x297c69749cf823a 0x210c193851d0376 0x29fe1358c37139e 0x298e29e843514c6) (w 0xd040dd834317ed 0x30dc4e78843067e 0x10d4531894d04d6 0x220c3cf44358a7a)) (q (w 0x29fc0b4889d0a3a 0x44c21a88711302 0x220e3e884358a7a 0x44c21a8d050071) (w 0x42c2364a6382d2 0xcdc57483e116ee 0xe544a584e709d6 0x1fec6988859151e)))))) (q (q (q (q (q (w 0x227c43e881d114a 0x5a401c85ff096e 0x2ab44d5850e87c3 0x2aa42208443151e) (w 0x139c579446d82d2 0x29fe02782108a1f 0x12dc1f0806f08d9 0x147421a80390bfe)) (q (w 0x38c534446d82d2 0x4740c34a8b8392 0x1f2558c92716c6 0x3224509826f03e2) (w 0xcfc0a18341064a 0x208c5458ab1027a 0x4dc29e846d052a 0x34d209bca631106))) (q (q (w 0x11044cb86cf055a 0x96412b84e709d6 0x2a3c47d8aad11e2 0x50e0b4885d1296) (w 0x2ac41938a5f0ffd 0x211c43881431516 0x44c28e8137113a 0x35d209bc4350a7a)) (q (w 0x34f42688aed01b2 0x24141ff873a8287 0x2640a184d711ca 0x1c8422d854704c2) (w 0x2ab44788a931356 0x201c40087f305da 0x5a469e84b702ce 0x36342ff851d0eea)))) (q (q (q (w 0x206a0a1c435026e 0xa545458ab1027a 0x10d409b89b50286 0x4dc4c081130a7a) (w 0x21b45498878826f 0x6e20a1c51d027b 0x1e6c08b828f19ea 0xc9c6b4831f1086)) (q (w 0x1fec5748a5f0202 0xab60b4812d0bfe 0xf940b9826b0275 0x4b42ff84b7022e) (w 0x14ec1bf8143055a 0x2b9422d81130a7a 0x147409b874d1122 0x45c2428190822f))) (q (q (w 0x2b9422d84810286 0x4dc3a688910226 0x4ee0b38820822f 0x2b9422d851d022e) (w 0x45e09b874d1122 0x116c410806f07c1 0x5a401c874d15ca 0x4f409d874d0dd2)) (q (w 0x1474572845b022e 0x4dc3a688910226 0x4ee0048bf2822f 0x5cc09ec26b0105) (w 0x260447d84450f3e 0x14ec42584190842 0x12d20a1c1690a3a 0x190c14285ad044a))))) (q (q (q (q (w 0x185c150863115a6 0x9c4049861109b6 0x1d7432d894105a2 0x25d417681ad132e) (w 0x1ba442e8aad11e2 0x17fc28e8143108e 0x21c441288b51122 0x45c44e81691172)) (q (w 0x14f408981370e9a 0x4de08e818a822f 0x169a0a1c3ad1275 0xc720c8c3ad038e) (w 0x210c49e811d030e 0x1ffc0378846855b 0x15c40e9859687c3 0x18ac34a894906aa))) (q (q (w 0x1fbc31f86930dca 0x2d34220833b09ce 0x23ec3568a5f151e 0x265c4af86cf1496) (w 0x24a4478897502ce 0xe4c43b87f5155a 0x45c2dc85ff0a3a 0x21a4439886d1026)) (q (w 0x267a1f2c1690226 0x1ae221ac41f0826 0x14ec236c4a7095a 0x28bc1c98435096b) (w 0x274a34ac3e5022e 0x20c4a6473b85da 0x20e1a7835104aa 0x20c172876b19dd)))) (q (q (q (w 0xc9c19f813f18be 0x14145e48101063e 0x1ae422d84810c1a 0x1b3c55689ab0a3a) (w 0x363a041c16911e2 0x9545e7894b035a 0xbb44f585a90bfa 0x20c26b849d02d2)) (q (w 0x17a42eb85d303f2 0x106420f84210826 0xf9429e846d0a76 0xe4c34a8039145e) (w 0x2012041c169022e 0x317a09fc1ad192a 0x29a427d81bd0cda 0x17a46cd8d4d14aa))) (q (q (w 0x11b429d86e90826 0x20c08b8393145e 0xf82041c3e50d2a 0xe4c25a8871086a) (w 0x44c44e8117145e 0x1b743a340838106 0x45e0b4870c8227 0x20a1c9c1e70a65)) (q (w 0x5a44734083948a 0xb9413889f487c3 0xf960e28bbb05c6 0x12f20acc16902b1) (w 0x5a42b2441f82d2 0x10d60b485608843 0x141224ec1690a0d 0x5a428144b582d2))))))))) (q (q (q (q (q (q (q (q (w 0x140e0b48562897b 0x1302282c1690abd 0x5a426144c182d2 0x12fe0b484be8987) (w 0x10c2283c1690a11 0x5a44de443182d2 0x14ee0b486628a13 0x2a8a29ec1691519)) (q (w 0x5a438a455f82d2 0x158e0b489048ac3 0x25d22b2c1690c8d 0x5a455645e982d2) (w 0x198e0b489288c8f 0xc4a34ac16915d5 0x5a40eb431382d2 0x1ae60b48a8683af))) (q (q (w 0x2bd2165c1690595 0x5a401c46dd82d2 0x7e0b4801e8073 0x2fba374c16911f9) (w 0x5a4480470d82d2 0xe960b483a48e2b 0x12ea3a3c16916a5 0x5a447544bb82d2)) (q (w 0x7060b481c08ed7 0x31f23bac16915a5 0x5a435b484382d2 0x211e0b4894a8d6f) (w 0x235a206c1690819 0x5a4491484b82d2 0x235e0b48b129107 0x12e2473c169179d)))) (q (q (q (w 0x5a41d944b982d2 0x23ae0b48cdc8767 0x1b12478c1691a31 0x5a466d46c582d2) (w 0x23f60b48d3e91f7 0x30a480c1691a1d 0x5a469340c382d2 0x248e0b48bea920b)) (q (w 0x2b32494c16913d5 0x5a4622494b82d2 0x255e0b4895692eb 0x3ca08ac1690229) (w 0x5a44ee40f382d2 0x26f60b48b08933f 0x24aa4e9c169161d 0x5a41cc492b82d2))) (q (q (w 0x5a60b48ba68733 0x13024eec70b0cc5 0x16f43f949eb8e22 0x94401c45bd9922) (w 0x28be037803893eb 0x130a522c0d915ed 0x1bc3fc4987930e 0x26ac25a4a5590fe)) (q (w 0x17401c4a638d0a 0x2a2e1068c64950f 0x1caa546c3ef12e5 0x13b43724a8f96ba) (w 0x258421044ed89d2 0x3844e84aa386aa 0x14ee193853a93a3 0x140a4e1c0e31385))))) (q (q (q (q (w 0x31b2556c4410a42 0x10dc4534ab98242 0x124c04c89f6886f 0x91e0ea8246958b) (w 0x1286250808d13ed 0x3aa4fbc47f154d 0x3ae0df85b305fe 0x5620dfc24715a1)) (q (w 0x23605f80ed011a 0x141205fc1671011 0x91e26f866312be 0x21a2d9c8cf01fd) (w 0x53a043c0f7119e 0x265c323407980f2 0x2b2e19786c4829f 0xfa364ccc10d91))) (q (q (w 0x9544254acd87ae 0xf441e58a78959f 0xd440e9894887a3 0x148c25e4ad386aa) (w 0x48c0548c1c95d3 0x70c149818495d7 0x169a57ac2e105ba 0x1c443b44b01838a)) (q (w 0x2c3e23185069613 0xc3a11cc2390101 0x4210ec225043a 0x330454d4b13801e) (w 0x2c5623184b49537 0x2cb62e9841107ed 0x328a59ac7550bd1 0x8345db4b5392fe)))) (q (q (q (w 0xfac484820496ab 0x141c10d804d0806 0x1c2c188830d10b6 0x182c3ac87570cc2) (w 0x824671404d8222 0x82606786b8840b 0x3452188cbcd0c8d 0x14a4293850707ce)) (q (w 0x2a4c1c783871356 0xe1e1f185550c8e 0xe3e2c1857d0e8d 0xf9e0bf81830b91) (w 0x15541c78359070d 0x191c3a183e708c6 0x2a442b2438787c6 0xfae5aa8038871f))) (q (q (w 0x2572201c0310109 0x10d2019c03301b6 0x234c0ac45278a46 0x155605a81468a53) (w 0xa7242dc7450d29 0x24c3294909815e 0x2a46152865292bb 0x198a564c1df1591)) (q (w 0x148c5544b5d8df6 0x2e9e1f18506970f 0xfa25e1c14f0c89 0x7f44fc4bcd8802) (w 0x1ae418780450032 0x1b92187c64712e2 0x1c3a26cc4d909ba 0x14d4554470f96ba)))))) (q (q (q (q (q (w 0x27ae4f58662979f 0xabc4fc4beb871a 0x3b40ee8015043e 0x2360778355011a) (w 0x1dd20eec32f1785 0x112434942af8c32 0xf2c4bc4775888e 0xd424fcc4390876)) (q (w 0x14a41a8408d811a 0x2f0e38886628a53 0x216c2e44bef883e 0x2fce30c860690b7) (w 0x2eba5fac27b0625 0x25fc5a54baf84d2 0x1704449497f990a 0x22ca5fbc35b06be))) (q (q (w 0x231c05e80cf1412 0x2cc62088b30981b 0x2a7a60bc1731881 0xf5c5284a9f81b6) (w 0x51207cc0f501f2 0xbf42704a51823a 0x23bc0ac4c3585fe 0x1e603d807891df)) (q (w 0x93403dc2650ebd 0x21fa620c287144e 0x2c1c25f4c43887a 0x2c1e2f48985136e) (w 0x8b6040822d0421 0x12e2622c20d0ba9 0x1cd441644b98a46 0x2acc542848711ea)))) (q (q (q (w 0x27bc6444c65852a 0x246421e4c6d83ce 0x31e66ae843a9233 0x24c635c89310d6d) (w 0x136c2428d1d15b1 0x2a2467d4c7d852a 0x34745b18cb70576 0x317c17f8a1298ff)) (q (w 0x29ac5b1822b18fe 0x31f40798d1d0ae6 0x1f741a08d5698ff 0xb8c1d98c5f0392) (w 0x320e06d82e505fa 0x31f463f877b18de 0x31f644d84df052a 0x1dec6378c830909))) (q (q (w 0xd045584c7f852a 0xbfc1d98c5f0fba 0x36344db4c8385ca 0x2274291889b09be) (w 0x116c20f4c7d98fa 0x24dc4c48cb9070a 0x238464586cf0c2e 0xc9c1a0833f1622)) (q (w 0x32dc14a80f31562 0xbec1d987dd02de 0x226c26f8c7d0f7a 0x29ac2e88398926f) (w 0x1d34061889d0242 0x2f401585a50ff6 0x5bc0de81f314d2 0x308444e40c398de))))) (q (q (q (q (w 0x32e4080812108b6 0x30c18182bf13de 0x1f7449b8c6f090a 0x1ef40b782fb0766) (w 0x30e44d84df18fa 0x227463f85231391 0x293c4e6847d09ae 0xa5407182e3005a)) (q (w 0x311a49bc0c3196e 0x1474291889d08fa 0x1f7455883270dba 0x1b7627782fb0766) (w 0xb8c641859f17b1 0x19b462a80df09b6 0x24dc07986dd0f7a 0x30e65b82950186))) (q (q (w 0x135c3c38b491aed 0xb9430b83e08dbb 0xb74612816b1972 0x48c2348137015a) (w 0x24de6bb8295014a 0x2f7c1728d3d17c1 0x7144c88b3b01ae 0x27265b18327052a)) (q (w 0x206c629857318c9 0x272614a84b71392 0xe9c24080e109a9 0x2d244e481a69693) (w 0x3cc36e8d77126e 0x5b60b686e88dbb 0xeac2d285f513b5 0x34bc49349378392)))) (q (q (q (w 0x34f40b585d10ef6 0x25340b384550872 0xb40158a689393 0x1084547892697b3) (w 0x10f421f85d1151f 0x36c07184e30876 0x2f865ec8c6f05ca 0x69c2e884df151d)) (q (w 0x31e450f843d087e 0x2f8417181bd0386 0xb9414a88231392 0x121449b874d18de) (w 0x30c36ec6dd17b2 0x272648386948187 0x1a5a547c327071d 0x29ac1158c6d18be))) (q (q (w 0x8ae15d81e7052a 0x61c0c583651509 0xb8c1158b628d2f 0x6ea115c29505ba) (w 0x85c4fe41bb84d2 0x2a1626f843493fb 0xb625b1c4df0841 0x2f8606d81bd05fe)) (q (w 0x1d32117c589045d 0x3086529847d1a92 0x2fb233cc0db0cf1 0xbf45444bed8416) (w 0x1e0600387809513 0x2732075c26f01d5 0xddc1c8426f8e96 0x11b61bc846c8723))))))) (q (q (q (q (q (q (w 0x1a7a09dc1a10275 0x15fc56441a182fe 0x27361ae8ac48d3f 0x2b4a11bc35d046d) (w 0xdec1c84ac582fa 0xe461ba846c86f7 0xf8202dc05f00b5 0xbb43f9446d89be)) (q (w 0x2b4e12b869e9593 0xd444b0c9611509 0x31fe4758ca298fb 0x2882641c0c70509) (w 0x185c2b143338666 0x321642188089443 0x322e3748d63136d 0x32463e080c110b9))) (q (q (w 0x21b211ac2350291 0x32563fd889d0222 0x18525d3c111174d 0x4a2653c4810532) (w 0x32d63ff8c4913ba 0x214a65dc2a31951 0x257c3314cd385da 0x3376257862499b7)) (q (w 0xec266fc2ed1695 0x3646c04a439486 0x243e472890e99c3 0x1992671c0d90161) (w 0x1fbc34f4665865e 0x1ee134807a99e3 0x146a680c38d083d 0x176228dc51717ba)))) (q (q (q (w 0x2012117c5d3045e 0x27e25eec863019e 0x62c30a49f9919e 0x134428a88e9014a) (w 0x2f72681c47d15da 0x12fc20f89ed1852 0x164257dc41f15f6 0x2f7621a84210886)) (q (w 0x1eb20d0c2190341 0xef41104c2985f6 0x342e10889268443 0x6001800101a5) (w 0xe131826717f1 0x28418a8c0f01e9 0x31246424263814e 0x233c3c28a3109b6))) (q (q (w 0x1fe4401808504a2 0xc6178035032a 0xd46c080ff0152 0x30bc08e89d7016a) (w 0x30bc13183930006 0xc0b580351006 0x52207fc32702b6 0x47405a81e70b66)) (q (w 0x1fe44018c2f04a2 0x3fc0018035010a 0xe69e815b02d6 0xa07fc54d0b85) (w 0x1b042b24003832e 0xe4e1358a2484c7 0x273c20184551969 0x9ac3fc81010242))))) (q (q (q (q (w 0xa3463980f88807 0xc7c4f7814900a2 0x2e41358403028a 0x34f43fc880302b6) (w 0xc0b58d2f0726 0x3e44a78bf881f3 0x2d452840038006 0xe4e0188b6681f3)) (q (w 0xa5c2408b490d4d 0x16762ce843a8807 0x3da2a3c9dd0a8d 0x1f5a15ec0fd057a) (w 0x323c4388105020e 0x16ce5318158820f 0x259a353c32d0fb9 0x1b123c2c6b9019e))) (q (q (w 0x2840a349dd83fe 0x2172050c29f0156 0x13943d64a519a42 0x23b426e852e94c7) (w 0x1c60d4b498a06 0x303e17d87aa97f3 0x1006200840b0b81 0x78e0f181d50b2d)) (q (w 0x306e14b80a51321 0x1342617c57308d1 0x3292639c47309e2 0x11cc1ba88f51726) (w 0x1b3c1638946990b 0x7fc660840d11ce 0x15ac43b42c7865e 0x30ac4324c8f90f2)))) (q (q (q (w 0x329626f86e89857 0xe0a65ac1ff1241 0x12821e8cb6f07a2 0x312c1c14d0d8782) (w 0x148c1234b9d973a 0x5b6222816c9897 0x2a6a687c1110a0d 0x14cc4f781210c9e)) (q (w 0x3456128825505ca 0x1f1c551c2fb1545 0x235c55187c88f8f 0xf744a684df0f8e) (w 0xac502843d087e 0x7e414382d901b6 0x1aac128825504a6 0x109c061891f0af2))) (q (q (w 0xac16c47c78386 0x30c28d843d0632 0x1f260e18253084e 0x81c3e382690275) (w 0x1f1e0e1825104a6 0x2a6c17d86db0f95 0x81c68a87c7017e 0x70c128825504a6)) (q (w 0x1f2236dc4270186 0x58c1ee8a9b05ca 0x2304461880311ae 0x94c0fc87a3118e) (w 0x1aac0e1825104aa 0x109c061891f0af2 0x1f1c36d81a68f8f 0x89436583e88db7)))))) (q (q (q (q (q (w 0x1f9a365c581080a 0x15f42b581bf0672 0x5f40ea86cb0b86 0x159435488e7008e) (w 0x75615486950e8a 0xfa43d2840700ed 0x1bcc0f181e1179a 0x160c233865711f2)) (q (w 0xc7413886070c16 0x5fc0fc85bf0402 0x1d4c34a890703aa 0xc9c54d82a90c8e) (w 0x193c64e835b1096 0xc7423387b280ef 0x235c0f181f911f2 0x1d4c34a89070ad6))) (q (q (w 0xaa459c81d58c8e 0x78642583271536 0x7860f0805d0fed 0x7843cb81d50f49) (w 0x2a6c1548cbf193a 0x1dc4c1884b064e 0x13f40908cbf0c9e 0x327203bc6950e8a)) (q (w 0x16041af81bf03aa 0x171442d8217197e 0xc9c19081f90422 0xb1454d884b0552) (w 0xf9c2b286a90072 0xf744a686950e8a 0x4c16280770a36 0x15e435586630cce)))) (q (q (q (w 0x109c06186db0072 0x1ae4031894480ef 0x193c3c4878b1692 0x10e40808121087e) (w 0x1e5c3d080130a36 0x1fba0dfc79d0f1a 0x123c4a685dd169a 0x165c2d485fd1422)) (q (w 0x235c2e0823f0bb6 0x1e942b581bf07ba 0x1e8c3cb878d0f52 0x1dc12a825b04ae) (w 0x1b5c331895f0016 0x1a543a289070aca 0x1b6c01c85790d56 0xe464c84270186))) (q (q (w 0x1740df40778db6 0xfd401c866312be 0x1f3412d8508837f 0x48432781bf0f16) (w 0xe403b83f50a36 0x1de21380c30db6 0xb40158be30bb1 0x25bc35e851b092e)) (q (w 0x6fe21380c307ea 0x206c042828719e9 0x59c09080310006 0x56c1a1816b1a7a) (w 0x75603b8455037e 0x94419082290459 0x2a6c1c78255064e 0x9c01582e105ca))))) (q (q (q (q (w 0x6fc090843b005a 0x7860ea807708aa 0x2a6c12a82390bf9 0xb843bd82e50b6e) (w 0x154016802b02ea 0x1aac51c88390876 0x109c06183310af2 0x78e19e87e680ab)) (q (w 0xe2108c2e50edd 0x78402a422d9822 0x1c0df845503aa 0x16da02ac00700ee) (w 0x1de49b81f31472 0x22d446286051155 0x107a0dfc5830afa 0x17d421d41d589be))) (q (q (w 0x318203bc0770ede 0x31c401182db03ee 0x34ac45b41e19962 0x17ec5f681e1118e) (w 0x10ec21e83fb07ba 0x125c02a876f1232 0x1dc21380c3126e 0x148c2364077834e)) (q (w 0x1e8c45b8c5b02e2 0x272c1438a6e83c3 0x7de0e1891f0a66 0x253452c899f0f3d) (w 0x30c0f081f70072 0x69c03b82e5084e 0x7cc630407780aa 0x7862c382e105c6)))) (q (q (q (w 0x87c12c861d1a69 0x24a424f83bf0812 0x1ba41c78a9b0ac6 0x149a0f9c8bd136e) (w 0x257c26f8769017e 0x10ec1c286630e22 0x7ca0fbc07708aa 0x7dc4c084df0422)) (q (w 0x15403b84550876 0x7ce36e8039034e 0x7cc0e18ba100ed 0x318417e82d880ef) (w 0x95447341f38a4a 0x2bf2108c1f903ef 0xcbc186423989ae 0x2d2c4698778850f))) (q (q (w 0xce600387628663 0x28ca1f3c6d717b5 0x2c539844f1662 0x56c1a180310752) (w 0x348a1f4c0db177e 0x12b403c440785fa 0x1fc22780bb01ee 0x1e65b3804f0462)) (q (w 0xbc05d839f09e9 0x240de803316b2 0x5ac1a1840700f2 0x56c4a6803107d2) (w 0x295a017c0db0016 0xbc69e403381c6 0x1e646e8250805f 0x17640c581231b11)))))))) (q (q (q (q (q (q (q (w 0x2a40528a40873f 0x123e6ae84d287d3 0x70c10382650499 0x165e21d87dc8a67) (w 0x1f322dfcbc30985 0x20d2302c1010e2e 0xe3a333cc2508fa 0x2f7c57b46cb8cca)) (q (w 0x1b764ee80388db7 0x1bce1c78d99136d 0x135c3b1caed034d 0x24f421a8a8508b6) (w 0x25ac441895f096a 0xd4436786d10daa 0x12d608087db02d6 0x9443cec5f70b45))) (q (q (w 0x29dc57247b3838e 0x158a3e3c4690906 0x20b45d247c989be 0x1f243ef488385ca) (w 0x2bc30886170902 0x19944de47c99106 0x32143ef816b09be 0x185c14c82910c4a)) (q (w 0x1f843e4860f0c2a 0x1642148c0070f8e 0x107c4a083b7158a 0x20d418f845b04e2) (w 0x181426f87d90fc6 0x1b5c34586c11312 0x1dac3b3875d064e 0x2e94236863311c2)))) (q (q (q (w 0x1ca40b584850faa 0x1fa2302c4df0522 0x1dae206870d1a12 0x9c414580391a66) (w 0xb843bd85750386 0xb946078ba501b6 0x18143eb866511c2 0x137c148872902d6)) (q (w 0x70c3b580388aeb 0x36c3bd82e11a66 0x1f5c33282e5181e 0xedc0488cd08c0b) (w 0x12fc54284210092 0x257c186830b083e 0x1b3c36a86c31312 0xa2c30246c389be))) (q (q (w 0x19943618b4b174a 0x1f643e787e30fae 0xa44394816b0026 0x183c22d861104e2) (w 0x33a2302c5750c2e 0x34a40d18593070a 0x262446f8941083e 0x137c36786d312fa)) (q (w 0x164c1dd869e8d87 0x237c4a0841f1a52 0x1c8439286c11312 0xcec31d84350e56) (w 0x2e94361835106aa 0x116c30284850faa 0x1884308860f04e2 0x1f3c26f85750c2e))))) (q (q (q (q (w 0x15d6148872902d6 0x5a4048804b0c91 0x11f43f08c25127e 0x2f4328894315ca) (w 0x1f8c4a082cf03a6 0x5ac00987d90f9e 0xcec19b8575034e 0x19942428ba50faa)) (q (w 0x10d2048c2910e52 0x25f44af875d1956 0x2e940b580910d7e 0xa443948665090a) (w 0x17a4562873a8123 0x1f9c1ff87ef0dca 0xdec6398a0d0706 0x304c27584e701ba))) (q (q (w 0x1f8c3ed87e509ae 0x2bb22c9c7d90f9e 0x2e0429346059a8e 0x1f8422d816b0122) (w 0x15d40d3860508fa 0x1ca43328485174a 0x24342c940918522 0x2440258ca88b27)) (q (w 0x2e942c9893f02d2 0x199419d84850faa 0x17fc3ec832f066e 0x309422d816b0026) (w 0x1ca4302847d0fc2 0x1bcc2ba81a70522 0x11f43f0816b184a 0x69c14887290c0a)))) (q (q (q (w 0x12bc6a540918aea 0x133426a80d917be 0x135406c8acc8523 0x7a407981ce8aeb) (w 0x1dcc5bd41e9804a 0xf3c54e83b1007a 0xf42ba84cc807b 0xa462408290807b)) (q (w 0x24422a8ba31959 0xe0c2f285fc899b 0x133401d87731422 0x7d414883cf1486) (w 0x120401e81f103de 0x1d343ed87e50e52 0x1f8201dc1e90122 0x135426b847d122a))) (q (q (w 0x9c011816b09a6 0x26da01dc03b007b 0x184c055816b0cce 0x135c5d285630c2e) (w 0x7be24084d11236 0x2f7c5d28c131441 0xa440f780e101b2 0xee01d803d0e52)) (q (w 0xf617282e11749 0xf40b58a690d95 0x7d6012802303df 0x9442fd843b1915) (w 0xa463ef84df1742 0x1af43ee89c919c9 0xa443e989150fc2 0x16343a681f50faa)))))) (q (q (q (q (q (w 0x5ac3ef84df004e 0x9404885690076 0x16942d4892883eb 0x137c01e81f50fce) (w 0x1f7c01380250046 0x5ac5a540238076 0x1b3c30b882b0fae 0x8c3948cc10ac6)) (q (w 0x7d601d87df09be 0x1b5c3608c7f06a9 0x1f7c26f86328523 0x35c0f8803e899b) (w 0x1d9c14887d505b6 0x2f7c30b816b099a 0x1ca401d87df014e 0x1d9a01fc7cd0046))) (q (q (w 0x1f7c0b584cd0522 0x5ac14844cd8f9a 0x137c4f645758f9a 0x184c22d85750e26) (w 0x133430b87df0f9a 0x20d454244cd8076 0x1ce435f895f02d6 0x133413880ab015e)) (q (w 0x1f3401f8bab0faa 0x8c394803b0fbe 0xc9419384b4807f 0x7da25ac2991762) (w 0x17343e985fd035a 0x309425a81f9041a 0xddc2a08c510fc2 0x1f9c1ec83d306f2)))) (q (q (q (w 0x1f5439480910e9a 0x8c01f8c0701e6 0x193c01b87aa83ef 0x165c5f5838f018a) (w 0x3cc3ea81f70cca 0x1f9c1e983cf09be 0x1f7c011803f180e 0x328c3e6403f8076)) (q (w 0x1f7c0d185e90cb6 0x7a40e287d50076 0x7a42b981f5007e 0x2e9201dc091007e) (w 0xec1728c0f08a6 0x1ca2011c0230e52 0x303c5d2895108a6 0x36c394403b85ca))) (q (q (w 0x304c52281a6807f 0x1352062c4d709be 0x20d20f4c4811236 0x19944db86b70202) (w 0x183414a8d830fae 0x7d60b5809104e2 0xb943658ceb0185 0x70c3e981f505ba)) (q (w 0x28120f7c16b03de 0x1bc3c487dd08aa 0x95454d41f580ba 0x1f340fa87d31872) (w 0x5ac0f780db181e 0x1f7c30b846c83df 0x35345ef883502d6 0x2444c88c1b0152))))) (q (q (q (q (w 0x3cc01d8729052e 0x5ac36541f583de 0x7d42b186171056 0x3cc06285730076) (w 0xee04881ef0e52 0x14746128c510cc9 0x184c30b83e111c2 0xec5d280c5015a)) (q (w 0x7e42e387e883df 0x144418e83dd0ba2 0x309431e83270e82 0xf84470875d0a3a) (w 0x2e9404885690c66 0x7d630986170076 0x7de26b84df0ec5 0x7dc47081f50cc9))) (q (q (w 0xec5d286130c2e 0xa4438989ec879f 0x1f84612893e87a7 0x1f341e987de87b3) (w 0x2e943ea83d908fa 0xf4e22d81010076 0x11f43f08c25022d 0x116c1e984df034e)) (q (w 0x4040f78729079e 0x280436541ef82d6 0x5ac01d8ba5071e 0xa443e641ef83de) (w 0x1f5441a84350e56 0x360c0b5803b174a 0xf3e04881ef0c1a 0xf3c0808abd0f99)))) (q (q (q (w 0x5ac01d8ba50faa 0x2121e7c1ef04e2 0x10fc5ca817519ea 0x1b2c47f88e5051e) (w 0xeb43ee874d07e6 0x2ac1ee872914ae 0x147461288350a22 0x2e9401187db0fca)) (q (w 0x13446c1816b0076 0xf3c0d384d5070a 0x26dc04881ef0c1a 0x5ac0f7860d1b06) (w 0x333c4db40238122 0x9c4167816b12fa 0x2f401d8ba50faa 0x1b5c66440918046))) (q (q (w 0x7d20bac7131312 0xc9c332831f07a6 0x12fc3ef41ef8122 0x2f4612817508fa) (w 0x185c309845b0046 0xec5d281ef11c2 0x1b544af84350122 0xec5d281ef06a2)) (q (w 0x24606e87288077 0x137c60980c5034e 0x8e011816b0076 0x199201dc0d90121) (w 0x220c4b28327063e 0x11fc0568b7f184a 0x2463948cbd0046 0x18b43188b73055d))))))) (q (q (q (w 0xcec19b82550eba 0xf41c78a9b1982 0x283401687e716fe 0xec6c184d30122) (w 0x137c60984e7034e 0x8c3f587d90f9e 0x1faa01dc16b09ae 0xf601d80230a7a)) (q (w 0x1f6c4ea803f15e9 0x24606d8338807f 0x1ca406b8bbb01e5 0x303c5d2803f0122) (w 0xf6011803d05ca 0x3cc38c89fd1a65 0x1f8c39480891512 0xb943e687d90f9e))) (q (q (w 0x2e9417c82f5181e 0x31e466c403f8046 0x1dec5a186e9087e 0xfc003895101b6) (w 0x1f4c3e6803b0046 0xfe5d28c0f05ca 0x10fc63c8bdd0fb9 0x1f6433186e912be)) (q (w 0x2544170877b0076 0x36c65882170cb2 0x1f9460789d50e52 0x2e94172803d007e) (w 0xbd43e787e305f2 0xec01187eb0a7a 0x2382d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(1,842269347316768798),(2,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073939),(8,80274013601808),(15,846849518089030855946956030024),(17,1277980),(23,113811735502881),(25,968389382498607239),(28,1425454),(32,30225580726323327115976733),(38,19109802617489906538005272892369387551),(41,66498447071048940483936400),(42,8080637788417045225607),(43,1089990971155439762),(45,17780290650635751623875466738102665233),(48,13825605679),(56,193138595101796551330933850118),(59,963884132261617799),(60,1950154857059385376),(61,1026919683100909743),(65,1094496220117393614),(67,310374242490502703344517289643383903584392),(69,117570471193471488694116358),(70,29233222134314316329596796922178171858345584148490),(72,8929061901823173140615),(80,599229476797202399425694245004),(81,127001244287006),(91,64383048328715367900954771),(95,16241279009),(97,133603213631566),(106,118477903405421912725274630),(117,1040432130579177617),(121,15436537990),(124,56826413324833400894414988),(127,896303953507817708089764036648),(131,981886983817388059),(137,2990435),(138,126456119541894),(139,50583642456090),(141,539769060099315557196938428422),(148,104580717400684026562592794),(151,8523368657784717983878),(152,117570471175457090184601610),(155,1022419930287661190),(157,1026919682832433320),(158,936844940499099788),(159,8486186851289478258711),(160,4482947375374922190413203466494088),(161,1044962121572802695),(166,119861063303371),(167,381),(168,13893157009),(169,8966176092744169717970),(170,127008761258150),(172,1288047087694594070),(178,10201727009),(180,3394610785512663367712),(181,1277985),(182,48383813427217),(186,1544785805384810528),(189,9798991907),(194,106663836270726),(195,106664104706182),(196,106664641577094),(197,15234908294),(198,155186539809360768382819225098628385595426),(199,14905419600110310195234),(200,1040455773166362759),(201,106664775794822),(208,262473513392673069347169959946),(211,1753174),(215,1053969318881452207),(217,13873572903073956429896),(218,10847144912192706764806),(220,96768768680071),(221,15503581353),(223,1666464917665529957),(224,3691380761),(229,8523413684433464967302),(230,109412029908202684592807978),(231,1035927981128999046),(234,188022327492678),(235,846853145309220565352855535686),(238,7248511035),(240,8597025012095827361942),(241,126454307012669),(242,11745444009),(244,8966158069546546806931),(249,37886791143605540932545076570524688534),(251,14093967449),(257,10994520702001000833034),(258,129204361732241),(260,391843406298734618),(263,102266259734699),(264,97318255058982),(265,128655344132262),(266,128655344124075),(270,1414190210337841178),(272,25942769225122153660669548427196984680334556897306),(276,128654740144299),(277,1094477526070411414),(278,100617126207534),(279,1058470170803470504),(281,133603750527158),(282,66497783078335928956305556),(283,2332724718724998253256490438705158),(284,14563368991),(285,1058448728380383377),(291,6174728272),(304,193520221151305),(305,311),(311,118761685827751),(313,1414162722278776874),(314,1396179110094872614),(320,11289668611578937106450),(321,11289920813158069854226),(322,11289920815357093109778),(323,172627285393434),(328,15975272211790069760031),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(341,12214255649),(342,8965991421517195616390),(343,7718404188),(348,1103507265045233832),(350,7969808679346279465096),(355,481917599413043247),(357,1504253408134668358),(363,102266997989527),(372,8412670174545569169602),(376,69823804902827260046139414),(391,1193225992035504769351963476334033625973735442),(392,63779392602162),(393,32438948806682),(408,3357573164581626568726),(409,1711431637256331309),(412,8929061901823173116039),(417,1876001),(419,32947139636544433371283490),(439,14794739153262386675778),(440,986374640459890721),(445,118210990121095),(451,4243233072146943696927),(455,4026990624),(456,1035949424760234190),(457,53199119357155449502834823),(458,4026990623),(459,208914927550524),(460,66196141802109452939427862),(463,71032472486093690145947782),(466,517972787932479526),(471,963883583378350214),(472,1035941177416278150),(473,5906038813),(483,3813882065134531181969828853543102339344777250),(486,1094502817254269082),(488,71032804604064704868483266),(493,1040449725315375251),(496,522468140215894048),(498,571983612963129055019895357466),(499,1950091077398822929),(500,1058466322848080019),(501,11806974655894640771104),(502,129207314800785),(507,8707921672962785788108),(508,128656686547147),(509,128657491853515),(510,128657491869899),(512,1630361895557537869),(513,8966171580347039801491),(515,55315034689386229911437448),(518,481918149437308975),(527,1540279456911474758),(528,193519952724000),(529,102816485187731),(535,7626473243893440432978681079103554),(536,1504246261309063238),(537,963870386016690230),(538,193520221224992),(539,8929160991461878939726),(551,8412670175645416308881),(555,1026937277300359313),(556,52174511276858908223245567086349860904),(558,2028466291749516060052333485178886),(562,12765628834200219279389),(564,133605830647955),(565,916177787583101432530488442964),(566,522468140148785184),(567,12470512453668838203410),(573,73450656243292862095245459),(578,1094498966815826055),(579,8966135553199758000274),(580,1089988771796639890),(581,1089990970819895442),(582,71032730821593108833255558),(583,69521204589650608743833750),(587,16242229475),(590,1558296054712582170),(592,16617236399593237087901235419493253126),(596,1103511116020621519),(604,409875398806208543),(605,522474737285857312),(606,1558296054712647754),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(615,118761685803158),(620,15052993573043837698114),(621,133605830852786),(624,981883686357368922),(625,14362542169),(630,15052993573043099418649),(635,14564376728),(636,819754099772031033),(641,193520221159456),(642,193520221225040),(643,1558295504352788506),(644,3221487645),(647,282280555386464868729455443986),(652,990912328638873675),(653,8929210537655118545042),(658,1026919682966642856),(659,193520154116128),(660,2213861508018545573910),(663,15052993575241854238749),(665,842273747377692807),(669,6973355699205608980554),(670,7718240312),(671,1094495120471548054),(673,7785373756),(674,12987435655186334015520),(675,481935743771074586),(676,3394561215127013769238),(677,1022601344229814078840305811543),(678,526977238139502632),(679,103366643605651),(680,73148646149317541103878290),(681,12618090908207934595091),(682,66496823744058005826723980),(687,10551803340134145040406),(688,30790016974870),(689,7785349176),(690,432),(691,175934544412704),(694,194620672491619),(695,194621209362531),(696,194621209395299),(699,124807925784691),(700,16242262243),(711,129207784300714),(712,1837523629790265410),(718,1049453076279640231),(727,1621353597059530792),(729,27808651527870649867649046),(731,128108541313192),(733,127008761045161),(734,117659959230487),(735,47834259308566),(743,129757942775889),(752,1693413390254841912),(753,1639370194860736556),(756,420),(757,130307833036972),(758,10201276446),(759,2312442299146564760276648040136722),(770,1094498968695095431),(781,1693416687716180024),(785,1089954680358510679),(786,16443408564),(790,792693461895020576),(795,1026937277166174402),(799,7707602883516972952303497768403010),(803,416),(804,14351864145614343323654),(805,1026940026482221263),(806,14499438098204019736582),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,3449143),(814,113813011112134),(815,3514655),(816,3547451),(817,428),(818,12483526717),(822,1094492919233421465),(824,3318039),(826,3514649),(827,3547417),(828,100615582834718),(829,3318043),(830,3416349),(831,3514653),(832,1338782651207984607975840436797446),(833,3383583),(836,963869287847886934),(837,3547423),(838,247603725700719154157431570448),(839,175933739196472),(840,14499591248083033849922),(841,14315123807345938333762),(842,424),(843,8965959893569951121542),(844,16949685320931284633034605010952142854),(845,1612345298024587305),(847,31738066224962816346259490),(848,163425616307353245215308726278),(849,3350827),(850,8929206034605582499975),(851,927827290380279867),(852,3547439),(853,1040455772629557383),(854,193519348686880),(855,3186995),(858,3350835),(859,32989308665882),(860,17594266632214),(861,2028404386284037923462673126735878),(862,129207314800838),(864,3547447),(866,32989308600346),(867,15637995687),(868,4026990640),(870,9798991939),(875,3547457),(876,3187015),(877,1099011914238451859),(878,783685163061567514),(879,1094495670428213395),(880,3285329),(881,14942313105852063088706),(882,15052993570294320398402),(883,3318099),(884,5906235424),(885,2068998919981883390543564107759622),(886,9798991973),(887,129207314784426),(888,175933739196448),(890,3383631),(892,50033148035103),(893,3514703),(896,9798991902),(897,3187027),(899,126453636186214),(900,1044962121035997319),(901,3514715),(902,3959832618),(903,3948067152569081397327),(904,3514711),(906,5905973277),(907,10551929453568162258970),(908,8929264565456276480169),(909,96768767647783),(911,133050705952882),(913,14362026014),(915,1040450275608510671),(916,85771705958428),(918,128652659441770),(919,15369126022),(922,16443408569),(923,11585073225236054728730),(924,11437373169657520209951),(925,15533252941954410799142),(929,3416427),(930,3481963),(931,63779392733266),(932,1819514179955556396),(933,14497276099),(934,15705358563),(935,1026940026280878283),(936,16443408573),(937,3416435),(938,3449203),(941,16443482301),(943,1026919683100868776),(944,396364600662482975),(948,12618090910408166268998),(951,109413756493959),(952,129208119345182),(953,118211795427475),(954,14315123807346273828881),(956,10551947470165694996502),(957,100616656593031),(958,1824012830908153922),(959,190221619118106),(960,8486488680436113793171),(961,4243215057748501389391),(962,62266394973562410019053594),(963,1753177),(967,1441184320109936669),(968,7711135357172067811350),(973,73450656103665879947215002),(974,127008761061542),(984,12415623199),(985,127008761045127),(991,11289920815357093109783),(1000,13825851536),(1015,259998541189180248672323338274),(1016,7158183480143924879494),(1029,12618090910408166268950),(1030,282280554095039643588122443794),(1032,100065357119542),(1034,102264380375098),(1035,990912328974688403),(1036,100059584921630),(1037,1053945129088696474),(1039,113259496652878),(1040,8634058124470709272606),(1041,16309330098),(1043,119856566419546),(1046,116010826260627),(1048,11326598117525976858630),(1052,120410483581133),(1054,1099011912359174291),(1056,517962339686219808),(1057,7718273084),(1058,1053962173465026695),(1059,3691380768),(1060,27808651550416138681237526),(1061,4026925088),(1062,1040432130981044275),(1063,175924612169745),(1069,58830449360938),(1079,117660227149882),(1093,109411771653782901061181479),(1096,133605831188693),(1111,27808651527885493341773846),(1126,1094495120471548102),(1127,1026942225639678146),(1128,13893189713),(1130,126454038577241),(1132,8412710711340798976150),(1133,129206509478033),(1135,3449209),(1136,522465939313590304),(1137,1094503917638443206),(1138,8412692696941886718105),(1139,26391433527334),(1140,106664641618054),(1141,401447),(1142,193519952723999),(1143,1589788262728417302),(1144,50032946708506),(1145,3088695),(1146,133605831123122),(1147,3246987262537337356310),(1148,2170465435547780508135207559380998),(1149,188022327369750),(1150,12987435652987310800928),(1151,3246987288378746650656),(1152,409860004838113311),(1153,2028448957264014187371642338213922),(1154,517946946456313882),(1155,3481959),(1156,1089987120515678387),(1157,1058466873409683663),(1159,4624921765511848427887129443590280),(1160,118211393175687),(1161,1094495670428688586),(1162,6107627552),(1163,1026940026280861894),(1164,13893214406),(1166,129205167055014),(1168,11142297321521979711530),(1169,193519952330781),(1170,8412701700842472407194),(1171,1094478076094898346),(1172,6980042808),(1173,409860003831472150),(1174,103370832354893808502767703),(1175,8375664079363223412871),(1176,55617339480852335115362330),(1177,108205613165563492789141574),(1178,100059517812766),(1180,8412701699742960730266),(1181,1044962120431952007),(1182,1094481374629748870),(1183,3394610785512663023642),(1184,170427993702438),(1187,175925820325936),(1188,1842027227269890082),(1189,5905842205),(1190,1179681),(1191,12550791341),(1193,2629947),(1194,1044962122311065775),(1195,517964540588556320),(1196,117657543163990),(1197,65289669010057027776749704),(1198,2312442300355490579888528234397719),(1199,3514721),(1200,176477790986272),(1201,3481935),(1202,522468138336845856),(1203,927841588460568607),(1204,707150362641645626),(1205,3383643),(1206,2892123),(1207,1058472920723611783),(1208,3416379),(1209,1040449725382910154),(1210,188030850195478),(1211,3481903),(1212,1026942225639629000),(1213,14765744323),(1214,3383607),(1215,4243016880121228558358),(1216,14630469665),(1218,3449175),(1219,1292580927314640918),(1220,3383639),(1221,129207314800721),(1222,2547999),(1223,14942159963120948469778),(1224,1040432131183337622),(1225,117659958714422),(1226,2892119),(1227,3416445),(1228,15704342561),(1229,968374535266123910),(1230,14430003350),(1231,30789479956497),(1232,8486331036855090659496),(1233,12765561280205473407007),(1234,1094504467595583658),(1235,127005875372207),(1236,282280555386464868729455443995),(1237,3416411),(1238,2842967),(1239,1094503917571162290),(1240,127008023118031),(1241,1099011915513651410),(1242,12482723873),(1243,6174736416),(1244,127005875364010),(1245,8486484121853924925523),(1246,522467590460112928),(1247,950361788171845811),(1248,15503745190),(1249,972895730905047175),(1250,8966135548799832473746),(1251,1053905541636317214),(1253,128657491878086),(1254,2028471242300489109506482273075206),(1255,58639802126322834567553158),(1256,972895731307700371),(1257,522468140215926816),(1258,842274297670213779),(1259,1058448728716075162),(1260,129206173802669),(1261,127007553347719),(1262,481918149437284378),(1263,11745411121),(1264,3383667),(1265,3039553),(1266,118211460325511),(1267,522468138068213789),(1268,10469482526),(1269,48384350666774),(1270,12617969311018801094687),(1271,102816753819802),(1272,102816149790893),(1273,3959816224),(1274,11812519982),(1275,8523382168583599734931),(1276,1026942225639661762),(1277,936836693155217457),(1279,206715971100697),(1281,455612715245090992391564951686),(1282,114363102060679),(1283,203417369329714),(1284,1040456872678252694),(1285,265738769112760346),(1286,1040450275608019079),(1287,968374537145409671),(1288,1026937277300465858),(1289,8966171564952333508777),(1290,1062978719844098255),(1291,1058466323385409671),(1292,13208332681418425950255),(1293,6309308941347003523098),(1294,1441182120482701329),(1295,1026938926433222791),(1297,11745411115),(1298,129205167063215),(1299,100617059385513),(1300,8486470663288824971398),(1301,13651108582383788974135),(1302,986406529451647123),(1303,11677589535),(1304,990912328639144083),(1306,102816082665626),(1307,13355929156954310008879),(1308,13893181575),(1309,1062978718233125037),(1310,14698438810),(1311,6107168793),(1312,1058466323049865370),(1315,134702590918808),(1316,1094495120404332698),(1317,3449191),(1318,8523422702080295076047),(1319,118211594215559),(1320,8043618185727237677083),(1321,1094498968963571890),(1322,13826023471),(1323,968389382498336903),(1324,6107619360),(1325,127005875363985),(1326,1695939),(1327,50581561671711),(1328,127005875363889),(1329,83568857112606),(1330,1396172513025007638),(1331,1094503917571096746),(1332,1094477526070509718),(1333,1094477526070542490),(1334,1558295504352436253),(1336,226507180695612),(1338,120960976576539),(1339,1094498968963555482),(1340,1058466322915647686),(1341,118211594494102),(1342,819734300642893855),(1343,8633859946850014077069),(1344,1040449725516931207),(1345,120410617782426),(1346,193520221216800),(1347,11677196305),(1348,100617461899411),(1349,8670951602728899829916),(1350,8523382168583667310797),(1351,12684034080),(1352,2312442301262406305528384630046738),(1353,481935743771099215),(1354,6107578442),(1355,8634067138824709456076),(1356,175925618802717),(1357,3758489632),(1359,100615582834774),(1360,134702725243050),(1362,1630397080600928330),(1363,1040449725517127830),(1364,6174670880),(1365,1058473470949195949),(1366,1585317101915709472),(1367,13356379571894910541866),(1368,73449401725068868234485894),(1369,1099011914909311159),(1370,11812593707),(1371,129207784562893),(1372,68916852234211894783967389),(1373,32947139672586426409041964),(1375,73450914556265487358607560),(1376,127008761110697),(1377,127008761110703),(1379,15571148995),(1380,12214280222),(1381,3959767066),(1383,11878760480),(1384,411078048925814595148352666896638757109794),(1385,31738066224962816346284066),(1386,3506207),(1387,1040455772629491847),(1388,8966135536155247419546),(1389,29922832695026112912244742),(1390,127007486197895),(1391,927841582420713503),(1392,63475173277808086433841299),(1393,127008023109713),(1394,133605831114962),(1395,8929215044004330725581),(1396,190221619183690),(1397,8634062628076712550547),(1398,118761685926023),(1399,1058466873409683661),(1400,1396146124410445865),(1401,282280555275775397087943393298),(1404,10552235715936553009183),(1405,103371644007166285533864018),(1407,819750794995089439),(1408,1040455772025577647),(1409,2089335797133173826439968242941962),(1410,103366642786331),(1411,8080367507011749019670),(1412,15827824379233628250182),(1413,129207784661197),(1414,1094504467595583690),(1415,12765664862997775466522),(1416,21475328025),(1417,107212048482320),(1418,12765664863547799822362),(1419,8929206035155875692742),(1420,208914994790459),(1421,103916131229862),(1422,1040450275608436886),(1423,1094498968963571893),(1424,1094503917571203273),(1425,123615100291544634567647238),(1426,777500098112323837167787278395),(1427,34458149440711615975153682),(1428,824258249557745814),(1429,16617053865335653605904364094353457158),(1430,8707921672962785812686),(1431,69823472938063306996383879),(1432,923349534779777160),(1433,8966176069101918019757),(1434,371),(1435,118761684885527),(1437,1094477526137757862),(1438,2028471242602572963445848871862306),(1439,8412710713539151020189),(1440,8560329705972183711912),(1441,8929061901822569136274),(1442,3367548648892260790728930442054176270729756678),(1443,8670996655768946098330),(1445,175925820325920),(1446,21475270688),(1447,175925820260384),(1448,8929070911221921120426),(1449,11843201539279130247199),(1450,11806974655902626807840),(1451,842273746773524627),(1453,1094498968963309715),(1454,335),(1455,130306826453197),(1456,73450582456316567458594962),(1457,193519885615136),(1458,247607957051781782249547227154),(1459,6494033124652764766344),(1460,6863017558368784269427),(1461,129207314809039),(1462,1044962122311327951),(1463,1058466323519676623),(1464,1058470170803519662),(1466,8412701696994047139994),(1467,14315123789751940145186),(1468,1094495119531794579),(1470,129206509478086),(1473,14564376781),(1474,86441553801713007995387935),(1475,6107562016),(1476,122407096840658888262115334),(1477,14905419600110645796898),(1478,102816485294234),(1479,1094478076094660755),(1480,203417369460818),(1481,133605831155925),(1483,208914927550523),(1484,11745443985),(1485,1058449279075868826),(1486,73450914551760238665105602),(1487,120960977551507),(1488,11745411217),(1491,104576031409769848825667615),(1492,8670987648019868377263),(1494,73450582456301174026977334),(1495,127005338452137),(1496,103366643761299),(1497,819740354467119158),(1498,129756331581489),(1499,1441248099434954784),(1500,1053944579668435079),(1501,1040432681274695830),(1502,106664373141638),(1504,1040455773166624934),(1505,343),(1506,69823804979453883109982342),(1507,1058470171944542378),(1508,133603683090566),(1509,936843840987570321),(1511,5368971293),(1512,11437499272096421175334),(1513,125908511481958),(1514,8707921672960638042284),(1515,1044962121573064870),(1516,1094484123408851079),(1518,123323420558928413895180320),(1519,134156727279763),(1520,824256599686324359),(1522,129207784546474),(1523,7158165463547197448326),(1524,927843788289327131),(1525,463919145969901590),(1526,129207784399021),(1527,48384350765126),(1528,1089970077414260850),(1529,203417369460786),(1530,517946396431958042),(1531,199027308986435),(1532,8966153565948462940307),(1533,824256600088977543),(1534,133605830893746),(1535,12416573609),(1536,986399381686542483),(1537,8523328107792261324935),(1538,8523413693231168536710),(1540,1094503917571063974),(1541,102816753819818),(1542,73148535414754917602287639),(1544,100617126535303),(1545,85772108242972),(1546,119856968712281),(1547,65289410557456870878118033),(1548,12322906976431257542726),(1549,8966158051953823932563),(1550,1053962723422486682),(1551,13355924648408021327914),(1552,73450877604221746274427030),(1553,73146948904731627220058258),(1554,14631010397),(1555,133054732345422),(1556,10201014302),(1557,8634112154473641828406),(1558,127005338452103),(1559,1094503917570711699),(1560,1058470170803527855),(1561,1058448728514551943),(1562,8043613682685285965914),(1563,127005405601927),(1564,96768768532615),(1565,119857237680279),(1566,129207784300717),(1567,98967925956638),(1568,68915671624574580175487142),(1569,111063963557966),(1570,1062978719843836079),(1571,990912328639144093),(1572,14630494238),(1573,6107619408),(1574,1058442681200779430),(1575,130307833028780),(1576,1094495670428459155),(1577,8966176086144348250259),(1578,968375087236792473),(1579,1094498966815842487),(1580,873801144329461894),(1582,1089970077414260853),(1583,124806650757288),(1584,8412557571359201657000),(1585,1026919682631073959),(1586,8966135553199758074039),(1587,1099011914909573335),(1588,1094495120471548039),(1589,990912328102273181),(1590,68915671633577930871070874),(1591,1094477526137757831),(1593,1094492921246458006),(1594,8412710711340798935190),(1595,100617059377297),(1597,1040432681274720431),(1598,414378998500884512),(1600,968375087236694151),(1601,757653760568581784290281644055),(1602,1094498968695120006),(1603,8375664084311025746090),(1604,1026919682631098536),(1606,828762948898177171),(1607,8634112156672665083962),(1608,8043600154838469697559),(1609,837753099749113888),(1610,981897980947316763),(1611,1035926881885814886),(1613,119856431841327),(1615,8966144560948835467414),(1616,1094495120404390089),(1617,11437373169657520111647),(1618,5839126560),(1619,1094498968694907027),(1620,282270278373146871828672757766),(1623,747804643539490373091471999016),(1625,968380583989420183),(1626,91277847448039477437923375),(1627,1990851),(1628,1099011913835569335),(1629,282270278373169389826809610246),(1630,118761685672083),(1632,413),(1633,1693417237471961161),(1634,238047958810662),(1635,8523269561548874834054),(1637,1914089222441812010),(1638,1058466873409659027),(1641,102266795671609),(1642,1089984367172116511),(1643,842272098311438490),(1645,353),(1646,16443449524),(1647,175925820317728),(1648,64986551913254707258335368),(1649,64987511238522682488291475),(1651,1825612478804273427332050008104978),(1654,113261911916591),(1655,12215058489),(1656,2129861005282272539491378930221090),(1657,1089950282311655455),(1658,1026919683100909713),(1659,113259898937422),(1660,15369650290),(1661,873799495061749894),(1662,810742502201614383),(1663,119856431865872),(1664,12618036865563303231567),(1665,8966108532151884112066),(1666,113262180384815),(1667,927843781712404511),(1669,73450877464594764998754476),(1670,136128400686889749762659555718424179056646),(1671,12765556771658043711519),(1672,25233760344),(1673,8043744286519219970071),(1675,7674768860558251925640),(1677,119857237680263),(1679,30226576909058900492615714),(1682,8080601732130087682126),(1684,206715166056503),(1686,13208332681419566997542),(1687,851283145185796126),(1688,113261912113209),(1694,1245217),(1696,1094503917571096749),(1698,1035941170838364191),(1702,124808999657623),(1703,1089984369185931345),(1705,1040450275608486038),(1706,968390482211307670),(1709,968375087236694169),(1711,8670987648569691291822),(1712,8670987639222969712774),(1714,963869287847886937),(1715,927843787483856927),(1722,9798991905),(1723,1094477526070345862),(1724,11807006180546168946720),(1725,8929174493463661822102),(1726,7158183480145871061126),(1727,12684034079),(1729,14094090329),(1733,71032730672954528108855430),(1734,13825064993),(1735,15435874337),(1736,102814740168737),(1739,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2442f8855061d 0x97c151817f0126 0xe3c36286b70d72 0x10ea01dc32f13e6) (w 0xf61d38b6d0bf2 0x2f045e28029143d 0x1c8437a8430807f 0x7be4b684bc818b)) (q (w 0x5fc0c18c1f1065 0x56402c808a82ff 0x97e26f892283eb 0x2aba1e7c42d0dd1) (w 0x33c21e9c6950e8a 0xac410f849f077e 0xe3c54d85631252 0x336c21a84210812))) (q (q (w 0xbec0b78897106e 0x1b920b7c7cb09de 0x26dc374851f0886 0x198c4af8aad09da) (w 0x96417b8a9a87b3 0x52c53f832085ef 0x502216c1730242 0x26dc227803709ae)) (q (w 0x10b428e8537167e 0x5060908173168e 0x42c35c80950a0d 0x22ca216c6630e16) (w 0x1c7c4f2844f89be 0x232a229c4550112 0x5045b5887b146e 0x148420787eb117a)))) (q (q (q (w 0x231444b86930a5e 0x5bc4288899118e 0x2a6c17286950e8a 0x13ac05f884b064e) (w 0x126422986490cae 0x198c4af85030dd2 0x18c22a843907ba 0x20dc05f889700d2)) (q (w 0x3cc433414190a2 0x22cc1d383a905da 0x257c05f8557150a 0x148c0eb440f8cc6) (w 0x198c4af84350e22 0x8942e24499817e 0x16541228b030ae2 0x22cc1d388c90b32))) (q (q (w 0x112c1b583bf0932 0x1c1420784350812 0x192400287310dfa 0x198c4af8073131e) (w 0x1a543a285e91496 0xe1421c83dd084e 0x212c15484550876 0x225c03480631536)) (q (w 0x21444628837017e 0x32426041418282 0x114c38f89e51166 0x198c38881410112) (w 0x50622a843b070a 0x11bc38280630009 0x148c4288897106e 0x107c06480cd0926))))) (q (q (q (q (w 0x10ec1c287110982 0x2fc331895f086a 0x1c7c3b98382844b 0x148c45e83ef0553) (w 0x89445983a90736 0x2fc44c88c7086a 0x10ec21c866312be 0xaa2112c45502de)) (q (w 0x226446383a90736 0x10e41f7844f02de 0x2fc2154c4550876 0xc401a871f0846) (w 0x1fac0b98bcb010a 0x268c24e887b020a 0x89415488bd0a46 0x10e41ee814104aa))) (q (q (w 0x1154331870b02de 0x1dfa0a0c85119aa 0x504679416f87ba 0x19fc110414190a2) (w 0x198c4a58bcf071e 0x50440442218a6a 0x23a42b3831a8283 0x93c12982550052)) (q (w 0x330435c86cf0202 0x89605e81411132 0x11740b980590f51 0x124457981470c46) (w 0x177454a8413082e 0x10e41e983dd07f6 0x10c46588c5106e 0x245437c83bd087e)))) (q (q (q (w 0x1ae445e81050fd6 0x117428742a9817e 0x229c0358aad1526 0x245429183bd0552) (w 0x231441b88bd0df2 0x10c66087211196 0x112a154c0bf0d72 0x1a4432b86ff00b2)) (q (w 0xef42ee849b0dca 0x26dc55485c50c86 0x1fc428e83dd064e 0x2bac51884271272) (w 0x231444b88370552 0x7e44658899118e 0x2a40528089044a 0x33043b6871f013a))) (q (q (w 0x1ae402186950e8a 0x16605f8809017a 0x10fc502826b1a9d 0x27605f81411552) (w 0x15bc22183891831 0x1924398885b0d26 0x2e2428f8501114e 0x22f44e5810b0a42)) (q (w 0x232c4628897106e 0x212a154c6630df6 0x145c1ee85c50c7a 0x404021851d0552) (w 0x1a5435c809d0e8a 0x4c0158c3904aa 0x232c05e814100b2 0x2fc404822503f2)))))) (q (q (q (q (q (w 0x23a405289d680b3 0x226402c8c330e3e 0x19441840598282 0xb3445382a5050a) (w 0x32c06388eb181a 0x1b0444b88370d72 0x47c38f409d8aca 0xaa61598990844b)) (q (w 0x2fc0a08b551af1 0x269c60880f28637 0xc6a1c4c86706d7 0x11fc38f431b85da) (w 0x50461b82250a2a 0xe3a112c4df1166 0x103e4a483d385da 0x219c17281b71ab5))) (q (q (w 0x7444a4840f071e 0x2fc0a088c5106e 0x27c463041b79166 0x3cc06f833917f6) (w 0x2d2c64182cc889f 0x103c1768a650352 0x2fc4628837169a 0x330436785e90cb6)) (q (w 0x23240db844f10ce 0x16443598809044a 0x13ac45987cb0efa 0x1fac45e84df09de) (w 0x231444b8bcf0a46 0x14743748141118e 0x3ca0dbc0bf1552 0x134c5dd82e1005a)))) (q (q (q (w 0x219c17280df044b 0x135c0a088471536 0x137c45981b704aa 0x2fc37484ef0f96) (w 0x22cc1128866836f 0x50426b84df108e 0x21ec02c8a9b05ca 0x2fc66086cf169e)) (q (w 0xc8455288ca80b3 0x31ac09083dd1736 0x26dc45e851d0c7a 0x1fac43d8059122a) (w 0x1b3c0a0833d169e 0xc9c34a87451982 0x1a7a02cc0bf1096 0x10a421b4225877e))) (q (q (w 0x10de1ee843f070a 0xef427382b11205 0xd444948631043e 0x330436785e911be) (w 0x1b8c27389b68563 0x1124223818f0efa 0x1b3c5a6884f04ba 0x714079425d9982)) (q (w 0x27446443bd8386 0x20240ef8599160a 0x21ec193821f0d1a 0xbb44a08b4b06a2) (w 0x9440d183bd10ce 0x17a4525865b047a 0x1b3c5a6814104aa 0x6dc02c825d1982))))) (q (q (q (q (w 0x20dc44b88c5017e 0x171402286a0813b 0xb4406580c70c72 0x77c0e988090c62) (w 0x2d2c1a8821f0d1a 0x20dc18d82ed1196 0x50411e88c5112e 0x1d142f4865b11be)) (q (w 0x1b3c05f8b4d0d2a 0x27421b83891982 0x231444b883704ba 0x9540db80bf0282) (w 0x1674128405980b2 0x5061ce865c813b 0x2b2a0dbc231190d 0x6dc18e42318202))) (q (q (w 0x6de0e2824d18f6 0x31ec4d3828b00f5 0xc6e27289ea849b 0x2c921c4ca470c25) (w 0x14f405f861708fa 0x198436b8b4b0ac6 0x306205fc32f0aca 0x13fc188443796ba)) (q (w 0x186413d8843120a 0x2f4438d830a889f 0x114e13d86c10cc2 0x127222ecc0900b1) (w 0x1a4a248c4310ab6 0x141224cc51f0a42 0x8fc18540c5818a 0x77224dc27b17a2)))) (q (q (q (w 0x294c02c44b58bb6 0x2fd453a8310899b 0x2e7468144e584f6 0xd9c1b18c3089ff) (w 0xae62c582b88a03 0xc2a282c61500b1 0x12bc3a8430b8d76 0x147e5fc80588a23)) (q (w 0x184447a8751171d 0x10d22abc29908d2 0x240443645679b06 0x1fd22b8c06f113a) (w 0x88c1a34575928e 0x165e30c87468b27 0x444143459d88c6 0x169619f8c5e850f))) (q (q (w 0x2d422e2c2651899 0x269402c45c78bfe 0x11f623e80588b9b 0x16214fc5ff053d) (w 0xa3c02c428b8516 0x17e63088058851f 0x162306c61300b1 0x24f402c45738ae6)) (q (w 0x15e62ff85788c1f 0x122a14ec5ff0539 0x11cc02c448b8bfe 0x11de23b805888e7) (w 0x162244c5ff0911 0x120402c44838906 0xa5614a80588903 0x16214cc29900b1))))))) (q (q (q (q (q (q (w 0x292402c4297852e 0x125e2ff84968c23 0x162309ca7700b1 0x29a402c461595ca) (w 0x54e0a980588c47 0x16231ec5ff162d 0x238c02c464f9642 0x199e44880588cbb)) (q (w 0x16233fc8f500b1 0x233402c4691961a 0x1aee5bc80588d43 0x162361cb9300b1) (w 0x2d8402c46cb8dbe 0x1bce58f80588dbf 0x16237ac5ff1685 0x2e3c02c46f9975a))) (q (q (w 0x1bfe2ff8c228dfb 0x16238dc83d00b1 0x315c02c471f97fa 0x136e26d80588e83) (w 0x1623b1cabf00b1 0x319c02c476798d2 0x1ea663780588ed7 0x1623e3c5ff18b9)) (q (w 0x249c02c47c99566 0x1f3e59d80588f97 0x1623e9ca1300b1 0x32e402c47db996e) (w 0x1f8e4e280588fbf 0x1623f2cad900b1 0x14fc02c47e99666 0xf361e680588a7f)))) (q (q (q (w 0x1623f5cca100b1 0x314c02c47f1993e 0x20ae5ef80589013 0x162243c48700b1) (w 0x314402c483194ce 0x19b63368058906b 0x16241bcd4100b1 0x17fc38c483d9366)) (q (w 0x21465ad80588e33 0x162433c5ff1af5 0x17fc352487b9792 0x121624280588d4b) (w 0x162441cd7700b1 0x11a402c447b88f6 0x20e041805888d3 0x162156c2ad00b1))) (q (q (w 0x2ac402c48919226 0x1e6e3cd8058912f 0x16239dc73b00b1 0x17fc61342338466) (w 0x229e53580589133 0x1622a8c5ff0aa1 0x17fc57348ab935e 0x30e06180589167)) (q (w 0x16234bc69700b1 0x17fc02b422b8456 0x22f6610805880af 0x162411c82300b1) (w 0x17fc28d48c597b2 0x231e68180588a37 0x282464cd0b00b1 0x100c02c40a18bfe))))) (q (q (q (q (w 0x232e65380588807 0x162466cc2f00b1 0x2e7402c41e983d2 0x6fe2ff81be91a7) (w 0x24219cc5ff0671 0x1b6c02c40918bfe 0x235e64280588db7 0x16246ecc7300b1)) (q (w 0x17fc48448e39836 0x181630280588bff 0x162475cc6500b1 0xe2402c424d849a) (w 0x13fe27f80588713 0x7da02cc55700b1 0x15c527455788b6 0x1bf40c3832091eb))) (q (q (w 0x151e29585468643 0x2a6a37ec47d1839 0x15ac665490399de 0x33142b249058d2a) (w 0x243643384d09213 0x135c4a5815d0fe5 0x33bc29e415d8faa 0x8de03282369227)) (q (w 0x244a405cbc31015 0x2ed4317491389ae 0xc9c30c81671096 0x105c660814b0eba) (w 0x14e45ba8411082a 0x215c43088e509e6 0x244c0ae812109ae 0x3d4172853c8297)))) (q (q (q (w 0x122427a80b507ae 0x147405e8c47094a 0x48426b89b7160e 0x244c0b381a702ba) (w 0x11c58740f58296 0x1264324810f0297 0x33437489b7076e 0x198c385880b0192)) (q (w 0x217411c87f287af 0x3d63f980f50473 0x164432082230cb1 0xbe4314832f13e6) (w 0x2154407885f05ea 0x26dc660876d10a6 0x18ba244c3bf09ae 0x2d2c24484a58c32))) (q (q (w 0x33043ae86cf10a6 0x1c840b388ed09ae 0x3d43f984d71982 0x1226055860c81eb) (w 0xc0227acced1075 0x9c430643018576 0x23b6677808c8c53 0x246e1558cef1695)) (q (w 0xaac48fc32f071d 0x313c2fe492790a6 0x27622a8439013a 0x35d22e7c5cf0861) (w 0x3c48749378016 0x11a405387f0921f 0x202053c6df099a 0x2184222879319ea)))))) (q (q (q (q (q (w 0x1fcc47789228dbf 0x311c28a87d50202 0x11f426a80bd0556 0x218405386a109ae) (w 0x199c23e861491df 0x105c36f88fe8ccf 0x1b0c3a7838310b2 0xe8c1d4802709ae)) (q (w 0xf741c286f90ece 0x29c333889111de 0x215c15584cd0de6 0x2cbc3a6466790c2) (w 0x199c1bb837d07e6 0x1b0e23e87671122 0x15cc54b879113b5 0x216236fc5150202))) (q (q (w 0x1d341fa8c3315fe 0x199c15580bd0dbe 0x11f43f984d71122 0x13d236fc7670d86) (w 0x1b7c52b8a97123a 0x13d623e8a4f0d86 0xfcc4728cef017d 0x215c26a83ad0e9a)) (q (w 0x2244333847d10c2 0x13d4429876709ae 0xaac35c87f2817f 0x145408080bf017a) (w 0x84c41d40bf88fa 0xfbc1f988bd19da 0x18341e584af0706 0x29405584d50a7e)))) (q (q (q (w 0x145405f8811106a 0x11f443088571122 0xf2e30b8628817f 0x214c19a89d3061a) (w 0x31d429c87d50556 0x4043f98159017a 0x1cac330868b08fa 0x135c1558861086a)) (q (w 0x246a186c0bf0a3a 0x214c1868a8311ca 0x10d439586d708fa 0x135c155885710c2) (w 0x23b2186c0bf0a3a 0x2f43da81590086 0x143420987f111ca 0x1b5c42a880f10be))) (q (q (w 0x10d439586770d16 0x135c155885710c2 0x13d63f980bf0a3a 0x1e4c6768ba11075) (w 0x1aec0c5805f149e 0x216418687f309ea 0x27e2186c66708fa 0xc3405f885710c2)) (q (w 0x1d345d98a40861b 0x1d9c333847d0e4e 0x18fa27ac30d0a7e 0x1db4281843509d2) (w 0x215442f8cc10e42 0x16e405f851d0556 0x1a842b983b1076a 0x62c06c87b509ea))))) (q (q (q (q (w 0x23a430686170cce 0xc343b3853f10ae 0x157c3f943b588fa 0xaac32187770d16) (w 0xcd429f80bd0a3a 0x1d341d08b3f0faa 0x218418686a10cce 0x1fca19ac857017e)) (q (w 0x185c30682710082 0x203c42f8853066a 0x2cfc3ea847d10aa 0x1a84333874d0742) (w 0x215c05f8861061a 0x2bac4084041876a 0x14fc3b383b50082 0x2caa020c4f5061a))) (q (q (w 0x14b405fc0c9019a 0x2a1435684210812 0xaac42a880f10be 0x1d8a186c041034e) (w 0x18bc30a85a906f2 0x107c22d883d0c2e 0x1c84392898911be 0x69c2b98993061a)) (q (w 0x2fa186c4270082 0x217c65286ad0882 0x69c1558855101e 0x2fe331895f0082) (w 0x2fc54284931a01 0x1040d382ab1326 0x2fe331895f0e22 0x218a19ac2e51695)))) (q (q (q (w 0x72a05fc30d017e 0x1f8c15c8007187a 0xe0c23b867f107a 0x19740f58b0b0b62) (w 0xe34431857308ba 0x218442b80bf070a 0x6ca05fc041034e 0x237c21741b38e7a)) (q (w 0x17a437484090a5a 0x217c2c68619136e 0xc3626b82ab10aa 0xde622f849f0e8d) (w 0xe2e1df838b0b29 0x119c3f783330501 0x1d1c303862f0546 0x1b8c30c853d0d66))) (q (q (w 0x218c61583790716 0x102442a880f10be 0x135c15586e9136e 0x17a43aa8a4b11be) (w 0xde64328647132e 0x217c2968619085d 0xe2e20484d710aa 0x6ca1d0c463003d)) (q (w 0x215442f877d0c32 0x215c47289128367 0xf441bc43b590c2 0x1e4c2228859061a) (w 0x69c27b80f502e6 0x5744308857076a 0x135c15586e90472 0x11ac2b5838a81eb)))))))) (q (q (q (q (q (q (q (w 0x18bc1df836f0e0a 0xffc42f86e911be 0x14b42f4875510aa 0x135c48a8619136e) (w 0x3d45c184b70556 0x574585886482bb 0xdbc382846b0ad2 0x237c3aa862f077e)) (q (w 0x17a4374885d0a5a 0x186425b8915136e 0x215442f84d71706 0x3d607a83ff0556) (w 0x1594367868f08a5 0xd420aec32f1982 0x44c2f1423985da 0x111421041138ada))) (q (q (w 0xde64b08238861b 0x17e21c5c5ad0c61 0xb9449843b584e2 0x107e39c880287ff) (w 0x10be2c485851429 0x2422229c06f1005 0xe45a08c97035a 0x67c0cc85870b0a)) (q (w 0x107a22fc861033a 0x208c13884f904c6 0x67c0ce876b0d12 0x162c3e488610332) (w 0xd2442142638b0a 0x7dc28e853d136e 0x175418c81870a2a 0x181c22d856b1186)))) (q (q (q (w 0x16142f48755140e 0x67c3e3888d0b12 0xa4c1388199033a 0x72416a8cfa83ef) (w 0xa4c0fb88c10b46 0x98c44685870b0a 0x37c260868883ef 0xbec16e87c5017a)) (q (w 0x67c0cc853d05ca 0xb562f48985033a 0x35945b684531141 0x6642c2819f05aa) (w 0xb8c2478587033a 0x359427787c501be 0x6640cf82d509ae 0x359220fc039033a))) (q (q (w 0x14f406d84d709a6 0x268408a82e50606 0x67c20f83850b42 0x161c0ce81990b0a) (w 0xb6a0fbc26303ee 0x1f1216dc2e5077a 0x137c27784d1153e 0xb6c29e84d71aca)) (q (w 0x1d5422d860704e2 0x230c2b585e90e8e 0x7dc4aa8c45192e 0x16242c385850f8e) (w 0x67c0ce819904c6 0x1a7c316890483ef 0x2a6c0fc833b04aa 0xd0c5db8351169a))))) (q (q (q (q (w 0x237c36784eb0c62 0x20a42f48cc10a7a 0x161462288c304c6 0x13e413187c70b12) (w 0x6740fb8199033e 0xf742e788a085b7 0x1754117842f0422 0x134c1c283a51186)) (q (w 0x135c6b282d1017a 0x14f40d6865b12c6 0x2d0464b85e90d2a 0x161427c82db0072) (w 0x7dc43085890b0e 0x67c0ce819904c6 0x1e8c0b88a9a83ef 0x2e1a108c25504d6))) (q (q (w 0x8442fe843f0686 0x16240fb88b70b0e 0x67c0cc82c509f2 0x32044564211833a) (w 0xb942ce83bd01e6 0x8be2c2858712aa 0x14f407985570e8d 0x67c0cc819d0f8e)) (q (w 0x255464b856b045e 0x3114461821110c2 0x6642c485870b0a 0x7dc45b819f033a) (w 0x2f4c67e88a08423 0x67c0cc853d1aca 0x2aa2117c039033a 0x18c43f783430816)))) (q (q (q (w 0x139c19d833711be 0x14f442182af0bd2 0x222441487c7045e 0x6640fb88b70a46) (w 0x8be108819f033a 0x36c1a4895f0acd 0x163408a88430cc6 0x72439741158a46)) (q (w 0x122c08a88c10b46 0x13e417d87c513aa 0x6642c383810b0a 0xb9445b819d033e) (w 0x4560fb8211045e 0x228455483fb11a1 0x311446183431526 0x1f24138845b08be))) (q (q (w 0x148c08a882319f2 0x162c2c281f7116e 0x1c3208ac58906fe 0xef408a88751446) (w 0x33e413880af0536 0x7de08a819f1046 0x9c44308bfb01e5 0x14742c6870d09ca)) (q (w 0x1f142a188b71086 0xcbc66086cf1622 0x8be5dc80f28423 0x15ac303827b10c2) (w 0x8440fc85d51186 0x7dc3e385e90eaa 0x45443a85890b0a 0x16340cf819d0332)))))) (q (q (q (q (q (w 0x22dc22d851883ef 0x150c28e874710b6 0x17e43e388430ad6 0x7fc4ee82710202) (w 0xe45ea88c3081a 0x16242c5858503ee 0x66408a8875065e 0x2cf20fbc19f033a)) (q (w 0x210c13b84e709d6 0x96412b85f905aa 0x161420688e704e2 0x2224414857b0b16) (w 0x2d0446181ff065e 0x21d42c4803917aa 0x68c0ce8199022a 0x23042d083850b46))) (q (q (w 0x8462c2858703ee 0x67c41189bf19f1 0x255443084f902ba 0x16140fb88c10422) (w 0x66408a88750b0e 0xce208ac19f033a 0x38c352415d81c6 0x6765e184be8333)) (q (w 0x2f43fe819f89be 0x7bc28141f788b6 0x131c4e1870083df 0x420fbc1f70152) (w 0x131c4e1821180ba 0x2ef2131c0a903ee 0x2a426389c306ca 0x98e0a882630072)))) (q (q (q (w 0x17a44c284e3097d 0x98c22d80bd034e 0x1740a8801084c7 0x98c06d8bbd0072) (w 0x460fb80a906ca 0x2f422d85bf034d 0x4600884cb070a 0x198c3888787097d)) (q (w 0x5460d3845b017a 0x7ba0fbccff0a05 0x281421e843f07ba 0xd9431b41ef8056) (w 0x54423982638996 0x148c0f7429b822a 0x41c2a441ef9936 0x1fd4175897e85ab))) (q (q (w 0x309416a87f30f5a 0x30cc095817900a6 0x2a40728165017a 0x4ac0f780388257) (w 0x3940b289e5087e 0xdf4054801108b6 0xa6c31e84a70956 0x4ae0a884c70996)) (q (w 0x4bc0c384970b1d 0x4bc1088038825f 0x4ac06e870106ca 0x544263829b0152) (w 0x176c1ee853a8257 0x20542ea85d90646 0x148c2d988af0202 0x1c040c588e9104e))))) (q (q (q (q (w 0xd9405e80dd1966 0x4be0a880a908b6 0x4ac0b2c45513c9 0x2a4008812f01ca) (w 0x3746ba401182a2 0x2a40a880111a7a 0x460a884cb0d7a 0x4540a8847104c5)) (q (w 0x4426589ca8153 0x245a008c1510152 0x2a608a84c909e2 0x2392072c1150705) (w 0x45446c412b822a 0x54608a8916825f 0x320a9c11502a5 0x454004400d822a))) (q (q (w 0x7be08a88ce8013 0x287a108c115167d 0x4545044263822a 0xb5608a89248537) (w 0x1d7a16dc1151271 0x45432542eb822a 0xd0e08a8a108607 0x31821bfc11512f1)) (q (w 0x45463a4381822a 0xfee08a87f08707 0x293220fc1151911 0x454174442f822a) (w 0x10f608a847a85d3 0x33d2229c1150f35 0x45422b445f822a 0x21e08a808688af)))) (q (q (q (w 0x2ae209dc1150275 0x4542924467822a 0x123e08a8c6288f7 0x31b224fc1151881) (w 0x45403d44a7822a 0x12ae08a8b4680f7 0xfa263c11511a5 0x4540f9403f822a)) (q (w 0xf4608a83d083e7 0x932264c11509fd 0x454487424d822a 0x29e08a80a689cb) (w 0x3ba08ac2b30e3d 0x13a620480ed1a1a 0x13d61ae835f1721 0xd7c1ad8ab510b5))) (q (q (w 0x1c9c0088d5289ef 0x10c403a884689f3 0xd6c1ac86630df6 0x13dc12a826b0f2e) (w 0x13de03787f680eb 0x1d643e80750072 0x68c5eb81d51101 0x159438886c11282)) (q (w 0x13fe1ae83590cc6 0x143603d8c370d99 0x8fc2d485e1069d 0x25045fb82ed09fe) (w 0x1b3c3ae86c10e86 0x33042b2864710b6 0x1d42dc835f06b6 0x13e4440434f8072))))))) (q (q (q (q (q (q (w 0xa64286834e89ff 0xc7214cc271051e 0x7e43fb82ed1afe 0xa641ad835f10b6) (w 0x30dc2fd89da8533 0x14363ad860c869f 0x18cc26b84df09fd 0x186427a89e10eba)) (q (w 0xa6614c807505da 0x1c4447d80cf0fed 0xd7c13d860b0eae 0xc241a844ff86ba) (w 0xbb439c81670e2e 0x1c4c36b868b0d82 0x1fdc28cc0cf11f6 0x4aa292c29910d2))) (q (q (w 0x13e41d383571232 0x40c02987d88a77 0x115447b81790202 0x10ec25684b1087e) (w 0x135c1d381511232 0x1ee40af80c109f2 0x21a429288810a76 0x14e3fb80750532)) (q (w 0xae203aca2510d1 0x20f44558c3d0b76 0x21a20a8c47d0ae6 0x22120afcb551696) (w 0x278427a815115d2 0xbb40af86cf12d6 0x14c449835d06b6 0x289466f886882a3)))) (q (q (q (w 0x17c36b879704d6 0x220406788fb0e26 0x14c449816702a2 0x13e428c888082a3) (w 0x15cc55b84c682f3 0xae65b782e88533 0x220444283a707ea 0xa6413d84ff009a)) (q (w 0xd741af835702f2 0x21f411e80531126 0x224c03a804d82a2 0x278c0af407580a6) (w 0x17cc2e682ed09ea 0x58c0298893041a 0x1d603a826b0f2e 0x13603a804d10d1))) (q (q (w 0x1d61ae835f1455 0x33c28389ad12e9 0x13e444288810222 0xd5c1ad82991abe) (w 0x15cc182804d06ba 0x21f20a8c0531126 0x20fc0a8815f80de 0xd6c6874151809a)) (q (w 0x2cd403a416386ba 0xd5c255407582a2 0x13220a8c0531126 0x2c2c3b580e50966) (w 0xae20bcc5730c9e 0xa661fa84f9074e 0x544091896f0d99 0x14c449806f10fa))))) (q (q (q (q (w 0x1d4434804d107e 0x33c291884880eb 0x22141ae835b06b2 0x148c0b4415180ea) (w 0xd6c0958d3d02d3 0x2df426b835d06ae 0x54444083a709f2 0x1d444280531126)) (q (w 0x1fdc026883f02be 0xd741af8596809b 0x1d654a888480a7 0x14fc3b380d90d99) (w 0x13bc3dc8a95110a 0x5461ae835b09ae 0x31422f84450f2d 0x21f41928b8d0bfa))) (q (q (w 0x1fac30a85d10b96 0x14dc1e686111482 0x311c090851d0422 0x11f41ab835b06b2) (w 0xcbc1ca87f6818b 0x2a5444280c510d2 0xecc3ec835d06b6 0x181430740c582a2)) (q (w 0x54623e84cd014e 0x3143a68a95110a 0xae61ae835706b6 0xae444084df17dd) (w 0xd741ac82ed00a6 0x1fda026c04d058a 0xd640ea405382c6 0x1c2c029416386ba)))) (q (q (q (w 0x120c52040538cc6 0x2cd430541d5919a 0x1ee417d80c48573 0xd5c46383f30256) (w 0x117c04040c59122 0x9c20884170f2e 0xfe426686f300be 0xcc3a684d510fa)) (q (w 0x13442a8a8101c6 0x31423e88910fee 0x3840f487808103 0x20436683258806) (w 0x2060268855018a 0x316026832510a9 0x188c1c185390249 0x1b3452780e307f6))) (q (q (w 0x20423e804d10aa 0x1bbc1968a1a824b 0x40443487d90c2e 0x47c062860d0706) (w 0xa5c070843d0246 0x2154040851d024a 0x2a12040c47d009a 0x179c51d40c5932a)) (q (w 0x17645138c5e824b 0x2f0c0b14125824a 0x20604081639102 0x22141ae835b1529) (w 0x321c3a040818102 0xd741af82b8864b 0xf3613882b98102 0x22041fcc0e301e5)))))) (q (q (q (q (q (w 0x21541ae83590b7e 0x24ca201c0bd009a 0xae42f482711496 0xd7c1ac888f0806) (w 0x1e5a15cc04d10aa 0x1fdc02e8b6b08aa 0x2902029c053110a 0x2f400881590202)) (q (w 0x57c02988688023 0x7bc4b940538fee 0x2764253435f89f2 0x35f41cf8b57105a) (w 0x145c1af80550a36 0x215404083571482 0x1da02ac3f5009a 0x15409186cd0532))) (q (q (w 0x21541ab84f710fa 0x1d402982b9009a 0x1b32029c35d06b6 0x2154071805581c2) (w 0x16fc4404075809a 0x2f41ae835900ea 0xd642df405380a6 0x154440407586ba)) (q (w 0x215435580bd00ea 0x14c2bc82b9009a 0xa6c15c40538102 0x1fdc0af805302c6) (w 0x11145d0879680a7 0x2d741ad83590862 0x14c41f82b9038a 0x264202ac04d10aa)))) (q (q (q (w 0xae4029883f079a 0x2f02040c04d10aa 0x2f403a88811a9a 0x71402a887d0102) (w 0x13442a8053107e 0x48c0c2404d8572 0x14e0e185011b16 0x114a02ac3f101c9)) (q (w 0x1dc03040758b4a 0xe4311807d1a9a 0x1d040de81ed03e2 0x1f63d48009064a) (w 0xd0403e811d1105 0x1f2c09a8139067e 0x11c41c8851480fb 0x4d628583828103))) (q (q (w 0x4e640f8a5d1ac1 0x2da0afc3f50c21 0x12b46aa40b788ea 0x273425f416389a2) (w 0x328c0218cba837b 0x1a2c360871705a6 0x3c49b41f1809a 0x13e41ea8b6c8573)) (q (w 0xd5e07089f6864b 0x267407284c71639 0x2174176892886b3 0x2cc44a6416982d2) (w 0x1a441ee816902b6 0x11f432e85a90bca 0x13540e4802508b6 0xeb426b84c708ba))))) (q (q (q (q (w 0x54a012c99d141a 0x54e2b9848111ae 0x131c1ac847309a1 0x54c0c34169933a) (w 0x5a45f28025133a 0x2f414d41698ae6 0x7c21adc1a706b3 0x159454d80690486)) (q (w 0x7437541f1819e 0x16fc26e80430216 0x134231880b0d72 0x16541dc862e86bb) (w 0x34b441743838b56 0xe3a0bec17d0306 0x4c424c439187fe 0x1ba44db844300ca))) (q (q (w 0x17ac2fe43b9809a 0x2da20cac19504d2 0x26340ac43cd991a 0xeb422e43d5859e) (w 0x171a012c0250052 0x1d22014c3410416 0x101402382270caa 0x4cc32280950032)) (q (w 0x265c0ac8a6d093a 0x1b44341896b0cfa 0x4ce026852b0d9e 0x2daa113c2410d89) (w 0x1d341e8890b0832 0x3c266853f0a3e 0x90605680ab014a 0xd4c1a881db08b1)))) (q (q (q (w 0x1dd21d6c6d70cc2 0x16ba0fac04d03ea 0xf3c4f543ff8e7e 0x1345b288e6879f) (w 0x101626b87608807 0x1c5c34187210a4d 0x105e02688f88823 0x1952002c04d0009)) (q (w 0x13432b4431809a 0xdbe026836e887b 0x1a4a22cc04d0dc5 0x134372445f809a) (w 0x12c6026864888eb 0x2e22259c04d0c99 0x13459144c7809a 0x137602687ee8993))) (q (q (w 0x2aea0c6c04d0319 0x1343be44f5809a 0x13fe0268b4489ef 0x16421e3c04d078d) (w 0x1344c7450b809a 0x4c602681308a2f 0x14ba045c04d0115 0x13431f4519809a)) (q (w 0x14960268ca88a37 0x16a295c04d19cd 0x134276405b809a 0x128602684a089db) (w 0x232187c04d061d 0x13426c408d809a 0x1c6026807089b3 0xf62297c04d17b9))))))))) (q (q (q (q (q (q (q (q (w 0x13434043d9809a 0x88602682208a6f 0x972158c04d0561 0x13468f425d809a) (w 0xc2e026830a8a77 0xf5a24cc04d0931 0x13427443d7809a 0x13a63df82d0809b)) (q (w 0xe203ec07d114d 0xf2c2b0454993be 0x3840f443cb8ac6 0xa60cd802881c3) (w 0x15e27c8057154d 0x10f20cdc3390071 0x16fa0f4c0190192 0x261c38b433988b6))) (q (q (w 0x2b2463e4557819e 0x219466f88788abf 0x161613e82d28af7 0x2e7c0c58ccd0919) (w 0x161e0e28078891b 0x117a2c4c47d0a29 0xb3c30d827d0962 0x2c613880b08b17)) (q (w 0x2732109c2130071 0xb3a2c7c3b70812 0x164617686330c02 0x2a6c19d82f90ca1) (w 0x33043678b4d1096 0x98e07182628b2b 0xb2635b82c90d71 0xf0400a85210941)))) (q (q (q (w 0x3bc07684350842 0x10c35f867512be 0x3040b082cf07aa 0x54087804c8783) (w 0x3bc0ac84350842 0x58433a865f12be 0x180449f40158182 0xdbc142810f0a42)) (q (w 0x19a433586af0962 0x5c04784a30166 0x58407780ed078a 0x162c2924017854e) (w 0x43c00d8521077e 0x1cac0ac84350842 0x5c33986770d06 0x27fc31a82d1054e))) (q (q (w 0xf0400a87650d7e 0x5627781610182 0x123200bc4b10ca1 0x15cc3f1404d87ea) (w 0x2b2429e83c6811f 0x1d8437d87110fda 0xe3426f8c4b0cc6 0x3b610681ca8167)) (q (w 0x1fe2077c233030d 0x26740d34161819e 0x196c16980bd02c2 0x68c40a827b0bd2) (w 0x62c0c383610b4e 0x2c045b8821482c3 0xd840c5816110ae 0x83a0b0c18706c6))))) (q (q (q (q (w 0x3bc5808215106e 0xd8c1b0818b02c2 0x1bc62140ef830e 0xd84580803906c6) (w 0x5860c387010316 0x169c10381eb091d 0x83e1b081cb158e 0x28f44bd81210a81)) (q (w 0x61c077837306ea 0x8ce1478504842b 0x180c4ce80bd05a5 0x17a442d89590cb6) (w 0xf8c11983871526 0x1cb40d18a5d103e 0x7e4076820f0b4e 0x61c1b083650316))) (q (q (w 0x148c0b0881101de 0x61c3fc8215104e 0xe452e8a5481db 0x297443f40ef830e) (w 0x444565420f830e 0x73444a820d102a 0x61c0fc86950e8a 0x3b4383820f01de)) (q (w 0x3c40a44215904e 0x1d2c5148319062a 0x3c61b280830a0a 0x256406784d917d5) (w 0xf643dd817301e2 0x11942168729087a 0x1404408872d07c6 0x62c376817b0d2e)))) (q (q (q (w 0x257c556870b084e 0x1c1c0c380ef0cc6 0x3b6413820f01da 0xee44ac84d7099d) (w 0x143588283170a 0x1b1405e8093054a 0x2054088892b0626 0x7e4331865f01da)) (q (w 0x209c10786ed02f6 0x1943cc8215030e 0x61c107805f00d6 0x61a076c1870ff2) (w 0x212a076c0ed126e 0x1ca4077c33d0442 0x61c49b86ed02f6 0x3c44b48a3c81e3))) (q (q (w 0x61c076830509fa 0x3c40808a3c81e3 0x28f2078c18701da 0x7e40c380ed0462) (w 0xe2076c0f1102a 0xaa45dd40f19776 0x1cdc4a98238842b 0x8c651280388443)) (q (w 0x117a119c69f0c61 0x269c01c42a98db2 0x352189c2551716 0x1de403580d58966) (w 0x148c157406b80ca 0xee4273845e86cb 0x1a321b9c0650262 0x2504194832b03a6)))))) (q (q (q (q (q (w 0xaf21bac239108e 0x183215ec0dd0062 0x13e2159c2bf0566 0x14fa054c29b0152) (w 0x2d7c095429b8256 0x122215fc53f08fa 0x62426d43b98902 0x345c09543c18316)) (q (w 0xc40b5800b02b6 0x256a1e2cd3d129a 0x13c07280090746 0x2ec03f800b00a2) (w 0xf1415e80f701fa 0x5ac4a680dd0062 0x34f203fc15b1a7a 0x11ea07ec94d0062))) (q (q (w 0xaf6128825303da 0x56c07b80bb08ad 0x5ac07e807f0016 0x2ee69e80dd129a) (w 0x253407bc4f108ad 0x1fc0058d3d0176 0x11fc08f851280ff 0x2ee0b5807f1aea)) (q (w 0x305a07ec07f1ae9 0x36405a82110256 0x2ec29c80fd001e 0x2ee4a6816b1a7a) (w 0x14e4108803709c9 0x52415a8234806f 0x2d423f8ce3006e 0x34f403f815b1aea)))) (q (q (q (w 0xdc41b1894d02d6 0xde03f816b0176 0x210a05dc4d709f1 0x2e6401c4235865e) (w 0x2e9c62484bc856b 0x30641f186f71356 0x10742aa848a86c7 0x35d21b8c37d0832)) (q (w 0x56c1b880e513a2 0xdc669e816b00fe 0x5a41b880ad1ae9 0x26d421f83631332) (w 0xe146c680371302 0xf2403f83b106c2 0x131422d8d3d01be 0x260421f843686c7))) (q (q (w 0xdc61c28d8d006e 0xb8c37a82890141 0x26640b48b2d0b3e 0x4ac20e841b06e2) (w 0x37c1b184d1025e 0xdc0b58d3d02b6 0xf2403f83b106c2 0x253407b8d3c8143)) (q (w 0xe5a097c36101ef 0x19843b682871892 0x1864304875913c2 0x13440b4845b04f6) (w 0xcbc2274289865e 0xa2406c84cb011e 0xdc4c089b51a7a 0xf2403f83b10556))))) (q (q (q (q (w 0x2662047c0a1025e 0x260421f808f086e 0x23e1c28d8d006e 0xe2050cba10071) (w 0x364269412f8496 0x34f404780f701fa 0x11544a6408f8572 0x1b6c6ba408f811e)) (q (w 0x1fc42185430c2e 0x59c4c08c49065e 0x3ca07bc037136a 0x27ec65a424b80fe) (w 0x92c15588db1332 0x56c01c85650d52 0x3940288d8f136a 0x253415c84f309e2))) (q (q (w 0x4f407b816b011e 0x13c4072805102b6 0x23c4a682b909e6 0x3de69e80f702d6) (w 0x18f209ec6191631 0xfdc1bb837d0762 0x4f42ed849700fe 0xdc07b8cc10eda)) (q (w 0xc1c2a1424b936a 0x26642b581cd0c0e 0x186432387530e86 0x9ac1368bd48513) (w 0x135c31785a90bfa 0x253424b808f0496 0x4f414485db0c32 0x363c660875d0eda)))) (q (q (q (w 0xdc4c080f71b1a 0x196423a424b936a 0xa2606c851e84db 0x3dc69e824b01fa) (w 0xd7c11a808281ef 0xdc07289b50826 0x147407b8773001e 0x8d62798c168107)) (q (w 0x141c2e08493164d 0x191c3858743093a 0xf8c21285db0cc6 0x1634466899907fa) (w 0x36344c081010112 0x191c4cb813c8497 0x1c2c24843078bb6 0x10941ee86630df6))) (q (q (w 0x36341c2824b060e 0xf6c4da898109aa 0x1440a38101015a 0x12dc11a80e50106) (w 0x3c047803702b6 0x2d407b877301b2 0xe201bc16b129a 0xdc07e408384d6)) (q (w 0xcfc0a240379a7a 0x3e46ba408f8172 0x1fc0ad804f0682 0x25340b58d3d006e) (w 0x33840f68086809f 0x23c0a3800d006a 0x35d408e80d9016a 0x34f401b807f02b6))))))) (q (q (q (q (q (q (w 0x13c15c894d02d6 0x3414680b6810f 0x2d460b803501ca 0x4ac272811d01b2) (w 0x13c04380511aea 0x34f40b5894d0572 0xd601b807f02b6 0x135201bc51d1085)) (q (w 0x2ee2027c4d30606 0x2cdc08b407f80ee 0xedc21040878d72 0x14c428584d90982) (w 0x2de0808b06811f 0x2e622c873d0b5d 0xe9207bc10b0d71 0x216a00dc01b003a))) (q (q (w 0x1f82024c0490096 0x131c5c5404b8e2a 0x3f6132803881f3 0xe208bc2070071) (w 0xb941c741458a66 0x81e51a803883db 0x26dc2b1863b071d 0x2edc01c423585f6)) (q (w 0x1d41a084528497 0x26142c884be80eb 0x2c22132c8df0cb6 0x6f2181cad507ae) (w 0xedc00e80430812 0x27ac35c89b70e22 0x209445a86e90cc6 0x20742c741bd9016)))) (q (q (q (w 0xf3c4db86e9113e 0x12fc35c8043003a 0x1c4426086630e22 0x1b6424c43078cc6) (w 0x1c443b483b70742 0xd7e33189b70dd2 0x20143fd87830ffd 0x1c0c22f43618ffa)) (q (w 0xb2c296844303ae 0x26dc374898512c6 0x34021b1c5e90d2a 0x258c1658443046e) (w 0x26dc37480cd130a 0xe345f585e90d2a 0xb2e6188038846f 0x7145dd82150579))) (q (q (w 0x18d44798bd0842b 0x21bc48a43718b52 0x137c293437790e2 0x204c437823686fb) (w 0x69c3fa886d10e6 0x23c40f484d8846f 0x21720f4c35f06ba 0x7a21c3c865070e)) (q (w 0x198c3858a510296 0x118c32387531b2e 0x52c067835c8297 0x191c3a981bf1b2e) (w 0x27320a5c1a708c6 0xb4421083b70042 0x25f44af84c113da 0x1b540ba8531021a))))) (q (q (q (q (w 0x337c1bc85290d9e 0x280a010c2ed065e 0xbb4432417582ee 0x2b820f4c85b1536) (w 0x120c14b80d7023e 0x33c05f885886bb 0x8626f8020817f 0xeb2183c4df060d)) (q (w 0x2d345bb43a184ae 0x93e12780388747 0xeb6554842b0939 0xf1635c80bd0429) (w 0x324c26b80df1219 0x4441bb8523122a 0x27ca1e3c3c5038a 0xf1e1e3887114c2))) (q (q (w 0x21cc42986ad06e5 0xdce331895f155a 0x1ab4119c33b0465 0x8e430c8b4d1536) (w 0x444528881319a6 0x159436b866312be 0xeb21e4ccc10eba 0x16341e483ad8a46)) (q (w 0xf261e386471356 0x217413d805f06e9 0xf2441288b510e2 0x159436086d7078e) (w 0x8740894375847a 0x141c1ef813d0b3a 0x26d42318111174e 0xdd401a81a71302)))) (q (q (q (w 0x265c4d589710b1a 0x139c23a41138c8e 0x44e0898a2e86eb 0x15cc0b482d70e3d) (w 0x5a43d983ae82d3 0x7141268b0102aa 0x54c40a41558ae6 0x44429387b310de)) (q (w 0x44c2b9866312be 0x54e32389ab075a 0x2a14130850f1525 0x148c293887310f2) (w 0xeb4088810b155a 0x191c4d5811302a6 0x44e517866312be 0x4443bf842b1895))) (q (q (w 0xd40d386471356 0xc4a089c113136a 0x1ab45a6885d09ee 0x257c36b823914be) (w 0x198c2b289f3065e 0x209445a898110e2 0x217c0d041138226 0x5a605e83e482a7)) (q (w 0x25c4198884d050d 0x8820d0c7790d0a 0x5a40d04221865e 0x21020b4c111065e) (w 0x6863e08c1505f6 0x24463d83cd0311 0x6840e28887186a 0x21c40e285c5065e)))))) (q (q (q (q (q (w 0xf142b880388123 0x69a0c4c113192a 0x148c4db80bb8176 0x624331895f06fa) (w 0x21b466f88588313 0xb5e669853c850f 0x135c16b83591255 0x1b5c143814b09f2)) (q (w 0x44c2c681890aca 0xc4e36b83528297 0x5a648081690071 0xe3a1acc1851781) (w 0x21b419781691a62 0x16c432e41698226 0xa5c33f80e5073a 0x1aac55b87db10f6))) (q (q (w 0xe9c4e5437d8ae6 0xebe4378526875b 0xd0c17484150bf9 0x13c409582550b52) (w 0x237c3db83550c6a 0x1cac39280150dae 0x21cc26b85270766 0x564298cd31026)) (q (w 0x33bc55380bd0661 0x11341a1812b08e6 0xe9c00a84f91362 0x6240b4814b09f2) (w 0x34a40ef8652802b 0x237c19d83550e72 0x42c31086d70d82 0x11b4395872506f2)))) (q (q (q (w 0x21bc1d785230822 0x334c4098873034e 0x52e0c4814b10a6 0x540a584b9034d) (w 0x2b0a00ac16914ba 0x682048c0910af2 0x2f9c170414b8152 0x2a2455584e082d3)) (q (w 0x5a42bb86c7104e 0x221c21d83ab0e32 0x137c42082e50342 0x21c4197814b034e) (w 0x1e7c1f3872a82d3 0x5a421f845516c6 0xcbc0a581a70072 0x145c5c5414b90e2))) (q (q (w 0x10344f9827f04ee 0x24401c814b1176 0x21c419788b5104a 0x324237801e8123) (w 0x117c0fa86d90e06 0x2a1422384490a5a 0x22d441284df16c6 0x1b3c34183ad034e)) (q (w 0x161c1a887130e56 0x296c126879f05ca 0xdf4438832f0b1a 0x27ca0a5c89d0122) (w 0xe40ff85650742 0x2441be88bb0296 0x227445a82c5065e 0x24600a88710226))))) (q (q (q (q (w 0x2db426b81a306e1 0x10820a5c4f91782 0x5a627c84d715c6 0x5a40d38d130041) (w 0x217466f86d512be 0x22d444e88710122 0x59c0898015104a 0x9ac5e5809c802b)) (q (w 0xf1401c402188aa 0x13e4437409180de 0x13e40d3411389ae 0xe20b4c4d709be) (w 0x10c43594189842a 0x7d668280388343 0x24ea10ac0d71321 0xf3407685f70ede))) (q (q (w 0x1e417289b904a2 0x1e63e88565038a 0x94622085310a05 0x196413bc4ed0a5d) (w 0x7d213fc25105e6 0xe8c4f941f594b6 0x1a444f881d0116 0x22e2b286d700de)) (q (w 0x22c197822713e5 0x1e40fa8a5b0072 0x22e2b6846a80f3 0xbb4110815712fd) (w 0x1e46b3896703eb 0x13ac19b8232844f 0x330416b838f0eba 0x211c30c8cd31026)))) (q (q (q (w 0x1e42c6823390a6 0x1cc4382808a85d3 0x6cc27b836f09be 0xe5c12886ad0a5a) (w 0x27844cb88df12be 0x1b3c36886d30daa 0x1902045c61910be 0x76c3468223029e)) (q (w 0x22c5a68b4f1696 0x217c407832f0c32 0x7d42dc84fd0b1a 0x89c03982e900de) (w 0x2732045c01500f2 0x32c50384eb0a62 0x27844208965021a 0x9ec197822112fe))) (q (q (w 0x216469888990d9e 0x22c44f881d050e 0x28ba045c07905d2 0xf3a0a7c08b02aa) (w 0x69c0a780bf09be 0x22c00a87db02f2 0x13dc1db81d6817f 0x14b45bb8b8b0e06)) (q (w 0x27cc52f82f50e22 0xcbc652839515aa 0x227c40e814f89be 0x7a110c4fd03eb) (w 0x116c1df84090552 0x20f431a8b63150a 0x187c4c488df12be 0x1b3c36986d50c2e)))))))) (q (q (q (q (q (q (w 0xcbc2c68b4b11c2 0x55401c401f89be 0x69c00f8d310442 0x227c43f801502f2) (w 0x7e04580bf10da 0x2902045c1010955 0x264443386f50156 0x16a425d40ab838a)) (q (w 0x2dac246843f0e12 0x19944ab40bf87ea 0x186405f851d0422 0xa640d384df017f) (w 0x5452e83f50282 0x1a1c57c4141803e 0x69c06782650732 0x21ac08988530532))) (q (q (w 0x3c09c415587ea 0x109c14c8a1706ce 0x137c4ab413987ea 0x123428e832f0443) (w 0xfd409c81a715ba 0x7c00a814102aa 0x50606782648273 0x357c56b81d5041d)) (q (w 0xfd409c85731062 0x7e00a801f084e 0x7a09cc51d172d 0x1db428d401f82ce) (w 0x14c430c8cc1048e 0x2a120aac36906da 0x83e66081d58e42 0xe2113cb010071)))) (q (q (q (w 0xbe4346427b835e 0x2d34199885f101e 0x1bc30c8cdf1696 0x33043b686cf00be) (w 0xa1c2bd823313e6 0x1e466086cf0b1a 0x88c27a4079803e 0x1e2174c52d0553)) (q (w 0x139c297407982ce 0xbce12886ad08ea 0x145c27f869d0369 0x2e20dac84b00d2) (w 0x14b431782f9077e 0x1ba420486190a7a 0x16344398113136e 0x61205cccc10eba))) (q (q (w 0x6163558bc106ae 0x18bc32083bf0551 0xcbc30c89f30a5a 0x1024660876d0eba) (w 0x6d434c84028553 0x6d60ff82f905ea 0xcc60da81810e19 0x154c4f580cd1696)) (q (w 0xe421d81ff070a 0x344421f82a9035e 0x163426f8ca5150a 0x1c842b286a90dae) (w 0x198c3888cc10eba 0x6140d380b9058a 0x7c2bc807914ba 0x187411240b9802a))))) (q (q (q (q (w 0x8e42b18929043e 0x214c66986e9108e 0x44e2c688130226 0x13e407a82ed0295) (w 0x6ce66181b28297 0x2a1426f81410c32 0x1c842f4858d194a 0x52c0d38cc10eba)) (q (w 0x1b5c05c81130af2 0x1e603c801f0aca 0x39420684790161 0x51c1ce832700a2) (w 0x1db409c843b0292 0x6bc06b80391982 0x266415c89b502b6 0x35d408f8d3d016a))) (q (q (w 0x5ac4a6845513b6 0x1e60b3807880a3 0x11f40c28d4d154d 0xa5c10a83888163) (w 0x9340c58bff0906 0x10fc50240b59772 0x199429a8a5e8173 0x25a437e41138fae)) (q (w 0x47e27e847d1502 0x21bc0488157079d 0x1e4089811f034e 0x47e00f886d002a) (w 0xacc4e080e10781 0x11f4540824d038a 0xfec06f87aa81c3 0xe3c080810305f6)))) (q (q (q (w 0x1e400a86650122 0xf1436e4091823e 0x2444528be90d4e 0x10d2048c11f003e) (w 0x1c8406f851d19ee 0x349466083fb0b12 0x244070803900de 0x1e400a847d1502)) (q (w 0x38652d80388123 0x932081c32f0729 0x1bc0fa41398f62 0x5427e81390072) (w 0x2440d3811f00f2 0x13a44a0409182ce 0x1a3417981d30d6a 0xcdc10f895f0cb6))) (q (q (w 0xe5456a85e900be 0x21b44098873108e 0x1e40488cd310a6 0xbb4081411f847a) (w 0x132418741038082 0x2d34285880f05f2 0x324066832f1696 0x34441e78443019e)) (q (w 0x1b3c3ae82870af6 0x2441078ca51982 0x40c00f81a709be 0x1e400a811f0207) (w 0xfec0d3411f8122 0xe40818d068273 0x24403c8015023e 0x2a1c3ca409182ce)))))) (q (q (q (q (q (w 0x1edc40a8c0300fe 0x147408982350d96 0x2c40d384df136e 0x2dc35c407f94ba) (w 0x40e419814e816f 0xe408181ff0661 0xb142c682e5049a 0x3345a585650d52)) (q (w 0x1d7468880b70192 0x137c27e8cc10d9e 0x214408a83c08207 0x2d65dc824d016a) (w 0x69c00f810300fd 0x24400a8a5d0162 0xd746ba407f80f2 0x1fc69e816b005e))) (q (q (w 0x1fe00a809100f2 0xbb455380bd0795 0x13e4020847d09ae 0x1e4c0b980208163) (w 0x97c12e80390faa 0x203c49389f3036a 0x32406685bd10a6 0x2dc6528d11019e)) (q (w 0x15ec05881a709be 0x1b3c390875d0d52 0x7c2c68cc10aca 0x1fc048801500f2) (w 0x23dc05c818a802b 0x13e426b810107b6 0x137c05b4079817a 0x52048c0cf00ff)))) (q (q (q (w 0xcbc1d0401582ce 0x32940d340b193e6 0x2e613180f2816f 0x28bc081c15d01e5) (w 0x69c21f8ca48227 0x125c6af810316d6 0xe4135836a8207 0x334c1c5840e822b)) (q (w 0x1864179811310a6 0x204c43b886d046e 0x33043ae872110e6 0x164c3204113802a) (w 0x190c1748640823f 0x1864128832f13e6 0x1db439085b90d5a 0x14c42c941419982))) (q (q (w 0x2d34321864105f2 0x22641978b4b13e6 0x1b3c2dc8141103a 0x44e0898cc10eda) (w 0x245427384eb0a35 0x33043b68523170e 0xabc2d6853a8283 0x176c27582390c62)) (q (w 0x174c16b885319a6 0x50443883f50206 0x21cc40988770c32 0x1d7436785b9092e) (w 0x20941a341039982 0x150c17c85310446 0x2d2c5a68a5f0c82 0x1b3c30c832f13e6))))) (q (w 0x4f20a3ccc10eda 0x51c1fa85d30bb6 0x1db42dc84970206 0x40e08980151982) (w 0x89c0db0335 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10256632915856673923083),(1,842269347316768798),(2,1805962143481282566),(4,98967590600839),(6,98967590600851),(8,86446867058562757462065183),(10,15503671327),(11,247603725516224686323537100806),(13,63229100089351),(15,129208119935007),(16,70729798219253672662245521),(17,1277980),(18,1058472920454586482),(20,8670811987840976789619),(23,113811735502881),(25,968389382498607239),(26,1761313),(27,14832001084),(28,1425454),(29,55010072661427373574668305),(30,1040455773166624945),(31,8523413693780991590574),(32,986406528108871734),(36,58830448975883),(37,981870486714253360),(38,1058466873409659014),(39,118211393142934),(40,579425761932246965162141966369),(41,71032730817071915745009831),(42,8670924591577570017474),(43,69823509831548701609443443),(44,124257364500594),(45,2170445636063934488356869393055761),(48,13825605679),(53,389298149470488493894053819065873750753298),(56,23575750736072334194589702),(58,68613440133636077340803186),(59,963884132261617799),(60,571996912623141099249317707807),(61,98968060436655),(62,842273747042017394),(63,986336149297684502),(64,8486488680436583743642),(65,11879456814),(67,65289926773522866186215450),(69,1058466322848432155),(70,3568508561317665567574710873074544053856681994),(71,1010265470147019749198259290134),(72,986336150841196575),(78,70729798219254223424815249),(80,11141259310),(81,127001244287006),(83,8338914727845095194738),(84,127008023109785),(85,4766938251352618809032218267271283),(88,1072090532096612891804014297120),(89,55009925213604164055719991),(90,579425761932188418366986641522),(91,14361952288),(92,126458267295927),(93,127007485272150),(95,319903810806420715930831353895185747214368),(97,102816619053134),(98,188572418891808),(106,212942008510136900825406062598),(112,127005875118126),(114,116561924391106),(117,1040432130579177617),(118,11476811910),(119,450378656582443034),(120,1040432681274490926),(121,15436537990),(122,119309226369078),(123,409845160357314579),(124,2028466281170160629202035841130502),(126,11879686190),(127,896303953507817708089764036648),(129,1058448174731231263),(131,981886983817388059),(137,6863013038273462165550),(138,12282109998),(139,102815948431406),(141,539769060099315557196938428422),(143,7707602883516087364455177300279330),(146,8670879542385613070506),(148,104580717400684026562592794),(149,977399330331181209),(151,96768433111086),(152,14351814606019314769930),(153,6510915953565790865366986745159706),(154,8154447287109207810198),(155,1022419930287661190),(156,986372990856740950),(157,98967791960232),(159,8486186851289478258711),(160,522475837602881568),(161,1044962121572802695),(162,842273747243163694),(166,119861063303371),(167,2312442310028188444921167184396319),(168,8338914727845632065650),(169,3691661007475349764659511394893834),(170,517972237975478349),(172,1288047087694594070),(175,8670956121173276180594),(176,1040432130713337990),(177,995413729242972310),(178,118211392708743),(180,15503843417),(181,1277985),(182,48383813427217),(183,190229135450138),(186,455612715097517039801888538758),(188,8671010166568365080690),(189,9798991907),(190,1612415116274950179),(191,1630431714076123171),(195,106664104706182),(196,127005875159086),(197,15234908294),(198,18943669410320545996094440448819847202),(199,14905419600110310195234),(200,1040455773166362759),(201,106664775794822),(202,8634121175972521042089),(204,8043748803868984664179),(206,48384350765078),(207,5839142934),(208,1382623778508455942),(211,1753174),(217,7626636656210419937203724216836150),(219,69823841746828046554751146),(220,96768768680071),(221,15503581353),(222,65890700316498841330507798),(223,1666451723256750181),(224,3691380761),(229,8523413684433464967302),(230,109412029908202684592807978),(231,1035927981128999046),(234,226505570050080),(235,846853145309220565352855535686),(238,7248511035),(240,8597025012095827361942),(241,126454307012669),(242,11745444009),(244,70728875503692085631205408),(246,12415631392),(247,121510599205058),(248,282276625233717865230715060255),(249,3793263735438554786575352534868118),(251,12987489691780497276944),(257,10994520702001000833034),(258,129204361732241),(259,102815948292142),(260,391843406298734618),(263,6174728224),(264,995415927595483293),(265,128655344058414),(270,1414190210337841178),(272,517964540521447456),(275,1040455772025577518),(276,128654740144299),(277,842273745968218226),(278,100617126207534),(279,1053968769125638319),(280,129205167063086),(281,6863008513780898807840),(282,5905842201),(284,175925887426592),(285,1058448728380383377),(288,8486488680432690946162),(291,6174728272),(293,1441245343005392928),(294,1040432681274695794),(295,11812552750),(296,193519348719648),(302,3689713633252044177425),(303,193519885221917),(304,193520221151305),(305,118211393020039),(306,15532676472404940611606),(310,247613398103517349159771635746),(311,118761685827751),(313,1414162722278776874),(314,1396179110094872614),(315,123323420558923465891250201),(317,1053969318881452078),(319,7139655792371633129678117485674521),(320,11289668611578937106450),(321,11289920813158069854226),(322,11289920815357093109778),(323,11806844050964147191840),(324,8486470661086244921458),(325,100617462112370),(327,102816485367922),(328,15975272211790069760031),(330,102816619585650),(331,100617327632498),(332,8671010166568365187266),(333,66196621642693629302718578),(334,819754100241612915),(335,837768498751094899),(341,12214255649),(342,7158183480144126066802),(343,7718404188),(344,2109618211271182804669458450497568),(346,11409694766),(350,101716906598566),(351,71636935454451646166384754),(355,481917599413043247),(356,18136064266755552825303066),(357,1058470170803527726),(362,986403230916870298),(363,837769593967280186),(365,986402131405193370),(373,98968060395688),(376,69823804902827260046139414),(377,1837662168725184544),(379,25841274978329),(384,103916265455784),(385,284756435538831614969550995487),(387,927789354141868054),(389,52174227224088951577941800193437548550),(390,1585315452647899153),(392,63779392602162),(393,238048294338592),(397,47833453633558),(400,7158183480143924740210),(402,1040455773166624969),(409,1711431637256331309),(410,175934276067360),(412,116004315774998),(417,116562259992770),(419,32947139636544433371283490),(423,127007485976711),(428,69823804979453883915059334),(429,127007485247511),(431,284757040333796326963105349664),(432,69521278372140892583297054),(433,282280555423367366275353853984),(434,7718404187),(437,12282364079),(441,3772978823959487820298184087035927),(442,1837523629521862728),(443,981902378993664032),(445,118210990121095),(447,121510599155912),(448,842273747646120104),(449,13873563895874768879689),(451,579421831557859770564293869599),(455,4026990624),(456,6751778579393078878234),(457,53199119357155449502834823),(459,208914927550524),(463,71032472486093690145947782),(466,517972787932479526),(470,1053969321029198031),(472,1035941177416278150),(473,5906038813),(474,134155586125875),(476,1098996516981465202),(478,12282355879),(488,8670956122272788218050),(489,4026982432),(493,1040449725315375251),(496,522468140215894048),(500,1058466322848080019),(501,11806974655894640771104),(502,129207314800785),(508,126458267099287),(509,986406526230118514),(511,1837526379173314600),(512,1630361895557537869),(514,977328952593276959),(515,55315034689386229911437448),(518,481918149437308975),(519,15089887042496404668448),(523,264949393471234821048244518918),(527,98967590625448),(529,102816485187731),(534,409868250168680467),(535,1040450825364340943),(536,1823976541990764550),(537,963870386016690230),(542,1841990940500246534),(553,6936818041063652671602),(555,116562259886225),(558,1058472919313989746),(563,8080516178031825715357),(564,124255217016946),(566,522468140148785184),(570,1837523629186318408),(571,120410819158130),(574,120410953375858),(576,118211661160562),(577,120410684416114),(578,1017916332404957298),(579,8338910223695174844530),(583,98967590600871),(587,15436898419),(588,1747451637243011144),(589,6369444173129812637842476311650351),(590,1558296054712582170),(591,6899906540717217235110),(594,206715904393304),(595,6899915544067912818842),(596,1103511116020621519),(597,1058466322848432282),(600,1751918947952836614),(602,15905554491),(604,409875398806208543),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(614,1017933926738837618),(621,124256894992498),(622,31738103172507353634668578),(625,14362542169),(634,4021867635813772754988),(635,222657816272968),(636,127008090284239),(642,124258908258418),(644,3221487645),(645,224307083714632),(646,995410979054829682),(647,282280555386464868729455443986),(648,16443449533),(651,1823983689890258962),(652,1837523629790265373),(658,34456525915544701768908806),(659,193520154116128),(661,222853085496281290389990891538),(667,143617366974359995321851920390),(669,3689767689093768347682),(670,7718240312),(671,986407080079573106),(673,7785373756),(674,12987435655186334015520),(675,481935193209544730),(676,11140472878),(677,1022601344229814078840305811543),(678,526977238139502632),(679,103366643605651),(680,70730241085243671794827379),(681,12618090908207934595091),(683,26297162157928485549760538),(687,6715029221828777476126),(688,30790016974870),(689,7785349176),(690,432),(691,1585382527622414368),(695,194621209362531),(697,129208120270962),(698,1441254139098431518),(699,124807925784691),(700,15705333875),(701,11806970151753713795104),(706,11437499269896189689875),(708,990912328974418034),(714,1747451634222645280),(715,7718322258),(731,128108541313192),(733,127008761045161),(734,117659959230487),(735,47834259308566),(756,420),(757,130307833036972),(758,10201276446),(759,2312442299146564760276648040136722),(764,134155586650226),(767,950359589014364275),(774,134154512908402),(775,873801144060657778),(777,1017933926604423282),(778,124259042738290),(785,842273746773524594),(786,16443408564),(803,416),(808,14315123789751604543522),(809,2312442300355490579888528234397714),(812,15089887040847405711394),(813,3449143),(814,1058473471284658290),(815,3514655),(816,3547451),(817,428),(822,968374537346556018),(824,3318039),(828,100615582834718),(829,3318043),(831,124259109585010),(833,3383583),(837,3547423),(838,247603725700719154157431570448),(842,424),(843,6899906536317224271986),(845,1612345298024587305),(847,31738066224962816346259490),(849,3350827),(852,3547439),(853,1040455772629557383),(854,193519348686880),(855,3186995),(858,3350835),(859,32989308665882),(860,17594266632214),(864,3547447),(866,32989308600346),(868,4026990640),(875,3547457),(880,3285329),(883,3318099),(884,5906235424),(886,9798991973),(887,129207314784426),(888,175933739196448),(894,8634062633025789968498),(895,56826413437437135541125235),(896,9798991902),(899,126453636186214),(900,1044962121035997319),(901,3514715),(902,3959832618),(903,3948067152569081397327),(904,3514711),(906,5905973277),(907,10551929453568162258970),(909,1098981675721973874),(913,14362026014),(922,16443408569),(924,11437373169657520209951),(925,15532671977602480005158),(928,1017916332539568242),(929,3416427),(930,3481963),(931,63779392733266),(934,15705358563),(936,16443408573),(938,3449203),(944,396364600662482975),(952,129208119345182),(957,100616656593031),(960,8486488680436113793171),(962,62266394973562410019053594),(967,1441184320109936669),(974,127008761061542),(980,842274297670066290),(985,127008761045127),(997,846779546565165170),(999,842274297670320242),(1001,8633918500793740501106),(1005,1597554),(1007,1098993770350174322),(1010,8338770595064497520754),(1012,8670816494190054449266),(1028,8670956105778502721650),(1030,282280554095039643588122443794),(1034,102264380375098),(1035,990912328974688403),(1036,100059584921630),(1037,1053945129088696474),(1040,8634058124470709272606),(1045,134150553231474),(1046,116010826260627),(1050,990912327095312498),(1052,120410483581133),(1057,7718273084),(1058,1053962173465026695),(1059,3691380768),(1061,4026925088),(1063,175924612169745),(1069,58830449360938),(1079,117660227149882),(1085,106662426886258),(1093,109411771653782901061181479),(1096,990912328974811250),(1099,58639839069354975934070898),(1107,842273747041992818),(1113,8117553798412234236019),(1118,70730241089731879131857010),(1122,896319142465953906),(1124,70729097265501268822294642),(1125,1017931725836279922),(1130,126454038577241),(1134,968391028141899890),(1137,8523220017003292156018),(1139,26391433527334),(1140,106664641618054),(1141,8338910223695779127410),(1146,65894464024291018871464051),(1150,12987435652987310800928),(1153,100065759068192),(1154,517973337956999210),(1155,3481959),(1157,1058466873409683663),(1160,118211393175687),(1162,6107627552),(1167,3959881760),(1168,11142297321521979711530),(1172,6980042808),(1174,103370832354893808502767703),(1175,8375664079363223412871),(1178,100059517812766),(1181,1044962120431952007),(1184,170427993702438),(1187,175925820325936),(1188,1842027227269890082),(1189,5905842205),(1190,1179681),(1191,12550791341),(1195,517964540588556320),(1198,2312442300355490579888528234397719),(1199,3514721),(1202,522468138336845856),(1205,3383643),(1211,3481903),(1216,14630469665),(1218,3449175),(1221,129207314800721),(1224,1040432131183337622),(1225,117659958714422),(1228,15704342561),(1229,968374535266123910),(1231,30789479956497),(1236,282280555386464868729455443995),(1240,127008023118031),(1242,12482723873),(1243,6174736416),(1244,127005875364010),(1245,8486484121853924925523),(1246,522467590460112928),(1248,15503745190),(1249,972895730905047175),(1251,1053905541636317214),(1255,58639802126322834567553158),(1259,1058448728716075162),(1261,127007553347719),(1262,481918149437284378),(1266,118211460325511),(1267,522468138068213789),(1268,10469482526),(1271,102816753819802),(1273,3959816224),(1274,11812519982),(1281,455612715245090992391564951686),(1282,114363102060679),(1283,203417369329714),(1285,265738769112760346),(1287,968374537145409671),(1291,1058466323385409671),(1292,13208332681418425950255),(1294,1441182120482701329),(1299,100617059385513),(1302,986406529451647123),(1304,990912328639144083),(1308,13893181575),(1311,6107168793),(1317,3449191),(1320,8043618185727237677083),(1322,13826023471),(1324,6107619360),(1326,1695939),(1327,50581561671711),(1329,83568857112606),(1330,1396172513025007638),(1336,226507180695612),(1340,1058466322915647686),(1341,118211594494102),(1342,819734300642893855),(1345,120410617782426),(1346,193520221216800),(1348,100617461899411),(1349,8670951602728899829916),(1350,8523382168583667310797),(1351,12684034080),(1352,2312442301262406305528384630046738),(1353,481935743771099215),(1354,6107578442),(1356,175925618802717),(1357,3758489632),(1359,100615582834774),(1360,134702725243050),(1363,1040449725517127830),(1364,6174670880),(1366,1585317101915709472),(1371,129207784562893),(1376,127008761110697),(1380,12214280222),(1383,11878760480),(1384,411078048925814595148352666896638757109794),(1385,31738066224962816346284066),(1387,1040455772629491847),(1389,29922832695026112912244742),(1390,127007486197895),(1391,927841582420713503),(1392,63475173277808086433841299),(1398,118761685926023),(1399,1058466873409683661),(1400,1396146124410445865),(1405,103371644007166285533864018),(1411,8080367507011749019670),(1417,107212048482320),(1418,12765664863547799822362),(1421,103916131229862),(1428,824258249557745814),(1445,175925820325920),(1446,21475270688),(1449,11843201539279130247199),(1451,842273746773524627),(1457,193519885615136),(1459,6494033124652764766344),(1461,129207314809039),(1462,1044962122311327951),(1467,14315123789751940145186),(1470,129206509478086),(1475,6107562016),(1477,14905419600110645796898),(1478,102816485294234),(1480,203417369460818),(1492,8670987648019868377263),(1495,127005338452137),(1496,103366643761299),(1500,1053944579668435079),(1502,106664373141638),(1505,343),(1507,1058470171944542378),(1514,8707921672960638042284),(1520,824256599686324359),(1525,463919145969901590),(1526,129207784399021),(1529,203417369460786),(1536,986399381686542483),(1538,8523413693231168536710),(1541,102816753819818),(1545,85772108242972),(1550,1053962723422486682),(1554,14631010397),(1556,10201014302),(1557,8634112154473641828406),(1558,127005338452103),(1561,1058448728514551943),(1563,127005405601927),(1564,96768768532615),(1565,119857237680279),(1567,98967925956638),(1571,990912328639144093),(1572,14630494238),(1573,6107619408),(1578,968375087236792473),(1580,873801144329461894),(1583,124806650757288),(1595,100617059377297),(1607,8634112156672665083962),(1608,8043600154838469697559),(1609,837753099749113888),(1610,981897980947316763),(1611,1035926881885814886),(1617,11437373169657520111647),(1618,5839126560),(1623,747804643539490373091471999016),(1630,118761685672083),(1632,413),(1635,8523269561548874834054),(1641,102266795671609),(1643,842272098311438490),(1646,16443449524),(1647,175925820317728),(1654,113261911916591),(1655,12215058489),(1663,119856431865872),(1664,12618036865563303231567),(1666,113262180384815),(1672,25233760344),(1677,119857237680263),(1684,206715166056503),(1687,851283145185796126),(1688,113261912113209),(1694,1245217),(1698,1035941170838364191),(1722,9798991905),(1726,7158183480145871061126),(1734,13825064993),(1735,15435874337),(1736,102814740168737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa42ee825d0895 0x13dc1798595055e 0x1acc35a86af0dc2 0x1004554413d8d62) (w 0xcec29d84e709ba 0x8e434d82d70c62 0x4f414082c505da 0x2d341c186070136)) (q (w 0x1d7452587550e86 0x17a432386d712be 0x186433187471982 0x21e443b8c8f0aca) (w 0x170a09ec8731026 0x47a0a3c1fd0bbe 0x1db429882f505f2 0x33044f98a5f071e))) (q (q (w 0x8bc01c411f865e 0x52e419811e8293 0x4340848181002d 0xdac01c89dd081a) (w 0x19042c082230296 0x1db412a82f505f2 0x4c66089f3071e 0x9b20aec32f01e6)) (q (w 0x218c42f880f0706 0xbd417c83331856 0x292c298852d05da 0xe3c0a5875d0eda) (w 0xcbc66085e914be 0x4f430c815d0c32 0x1452081c0150206 0x181c22d8309006e)))) (q (q (q (w 0x17a43aa86190e8e 0x270c079413d8202 0x5760d489408297 0xb820c2c157160d) (w 0xa2c15e419b877a 0xfea0d7ca0f05c2 0x36c3de41b587f2 0x74e17282fb0336)) (q (w 0x4e605e80cf0271 0xe407181c3035d 0x66c1de82bc81c7 0x66c14582e28337) (w 0xa2c594419b877a 0x9040198814835f 0x2ee401c403388fa 0x8564c58b6283eb))) (q (q (w 0x3cc17980130879 0x42c112c721043f 0x204c4388cc1021e 0x3304112422f90e6) (w 0x4340848825116a 0x2452112c22f0222 0x32520a5c14b09ae 0xe2112c2250172)) (q (w 0x1ae403780bd0336 0x8be19783908337 0x5408182250335 0x21c40a5886c8337) (w 0x54112819b045e 0x299431382b08297 0x24545c3814104a2 0x17a432d872106e6))))) (q (q (q (q (w 0x204c43982ed108e 0x1b3c5288cdf10e2 0x337c43b85b91982 0x66e66086cf14a2) (w 0x120406c8cbd15c1 0x135c21f89e510f6 0x148c48a8b871926 0x21c408381010fb6)) (q (w 0x294466f819b192a 0x21c2083ccc10d9e 0x54a0cdc81306e6 0x2d2c66f86c505f2) (w 0x1940cd832f13e6 0x1b3c5a685b900de 0x40c08386b91982 0x2e1a0a9c0150296))) (q (q (w 0x3941f88439087e 0x214c06087b711ba 0x2f4027839b10e2 0x24c02280d48337) (w 0x1adc36282fb101e 0x66c1978b4b19be 0x1ae400c8153050e 0x52c66086cf020e)) (q (w 0x40c00a84b70fb6 0x41e19d884a81ab 0x954079814f0459 0x44441288b513e6) (w 0x3540d383770223 0xdda0a9c103002a 0x54e06a8153045e 0x1ce408781b10a49)))) (q (q (q (w 0x214c66987171946 0x40c00a887710e2 0x1b1406485ee8337 0x294442f86b90d6e) (w 0x27cc5a58cdf05f2 0x2d340a9819b065e 0x17a4367865f0cb6 0x3540d38cc10cc6)) (q (w 0x4441c840d58206 0x52c0d38377065e 0xb3a088c103002a 0x19420a5ca651522) (w 0x32c098852502ba 0x43e087810b0296 0x148c48a84d7010d 0x8e419d810f010f))) (q (q (w 0x21c44298cd3169a 0x196c439881310ee 0x5466086cf0bd2 0x2942087c1030222) (w 0x1ac42e414b99be 0x24c022801900e2 0x1b144ee82c90302 0x52c01d86b90d6e)) (q (w 0xcbc5a58cef01d2 0x198c32f84b7021e 0x35466086cf0af6 0x2d340cd403b8222) (w 0x1c5c25c885c808b 0xec0d380450296 0x17a4367865f0cb6 0xee0888cc10cc6)))))) (q (q (q (q (q (w 0x69c080886f0309 0x40c01d8101036a 0x34140714045802a 0x29ec26a80330762) (w 0x87a019c47d07f6 0x21cc10a886d00ca 0x32466087211026 0x1ae405e8033034e)) (q (w 0x12c45c5859480d7 0x1b3c5a680630a2e 0x1ac0a480719982 0x6401981a70192) (w 0x40c02286b9017a 0x5440988730076 0x1165c583528067 0x47a035c1010369))) (q (q (w 0x1c3410c818f0b06 0x1421886b10506 0x76c0be8307019a 0xbd42f48a4b13e6) (w 0xe206ac32f071e 0x2074079814f03a6 0xe3c16280d5113e 0x13f42dc84ab065e)) (q (w 0x356084810d0202 0x185422d8157033d 0x1f6c06a874d0c26 0x1ae03581a70202) (w 0x3562c185810c81 0xec081801500d5 0x354406406b8066 0x1db417a80930432)))) (q (q (q (w 0x1ae435b86c503b6 0xb144f98cc1071e 0x40c019806b065e 0x158404b852a8067) (w 0x204c2a0812d00d7 0x20443680bd10a6 0x1624541874d02be 0x5423e80a707f6)) (q (w 0x334c081803b09fa 0x2a42040c1010066 0x196c19d809714ca 0x33c2f4838f0ac2) (w 0x21cc0818081034e 0x214c00a88771026 0x1ae4040c03319a6 0x224429c87d681c7))) (q (q (w 0x135c09583f30766 0x2f4060853f0f6e 0x54053874d01c6 0x214c435803b0206) (w 0x69a00ac03319a6 0x214c04080150412 0x337c02040158066 0x612040ccc10d9e)) (q (w 0x1b3c0808cdf1326 0x5404081a71982 0xce081803b0066 0x1ae417a80930bdd) (w 0xcc16486b70d8a 0xe3c0ed876d01aa 0x5419789f31982 0xe6c02a40158206))))) (q (q (q (q (w 0x23741a1804f0872 0x185c1dc4033817a 0x21ec176851d12ca 0x285c02088910fb6) (w 0x5201dc3f502be 0x31dc09d401582ce 0x1ac35c4055840a 0x2060c5835880d7)) (q (w 0x1e42c484ad085d 0x1e623e8aa709f2 0x29e06c80dd0101 0x227206cc0871171) (w 0xa8c29240e3810e 0x6b403482d305a2 0x1a2c36081590086 0x426377829a8207))) (q (q (w 0x257c4db8a850175 0x18640a040bb8cc6 0xfbc20c8890821b 0x264c4db410f951a) (w 0x47e2da80e48223 0xe34398856f10b5 0x2a141b184f70852 0x257c3568ca509be)) (q (w 0x13e446a414b8cc6 0x5b43ee414f89ae 0x54e3d587891826 0x54e0a9853511f9) (w 0xe20a7c14f09c5 0x70c01c4159841a 0x57e0e3803882bb 0xe20b6c93b0071)))) (q (q (q (w 0x94c01c417d84d2 0x63e0e28038830b 0xe20cdc2670071 0x79401c419f8492) (w 0x6d649780388363 0x72a0e1cbbd0071 0x2ea401c41c5847a 0x72e5078038838f)) (q (w 0xe20e9cc390071 0x6e401c41db9372 0x7962dd80388373 0xe2102c23d17a9) (w 0x273c01c420d944e 0x87e22980388433 0xe2112c23d1035 0x30dc01c41918322))) (q (q (w 0x50e0a18038845f 0xe209dc13b0071 0x275c01c42379516 0x9264c880388483) (w 0x8a20ddc1bb0071 0x2ebc01c4229847a 0x99e616803884a7 0xe2134c49f0071)) (q (w 0x331c01c40038006 0x9b611e88c884d7 0xfa03dc07b0071 0x238c01c403f847a) (w 0xa063d98038847b 0xe2141cc330071 0x93401c41b7836e 0xa1e1de8038849b))))))) (q (q (q (q (q (q (w 0xe2145cad70071 0x27401c429b929e 0xa8e1a78038813b 0xe2092c1250071) (w 0x1d401c405380a6 0x6560ca803880eb 0xe2154c2bd0071 0x2ac01c405580aa)) (q (w 0x2d605a80388157 0x69a010c0210071 0x156429e4039806a 0x1fd41978843071e) (w 0xabe00a82c51592 0x257c01d8215034d 0xcbc5648b4b0daa 0x253201dc0150fea))) (q (q (w 0x13d201dc03b07da 0x88c30f85ab0816 0x150c625892903ba 0xe426f832f0d92) (w 0xec3ff8c49126a 0x1fd456488050b72 0x12d42fe403b802a 0x1254059843f0ab6)) (q (w 0x137c68085a90ac6 0x1c4401c82551a52 0x198c1c786c90eba 0xabc01d87fb1982) (w 0x1fd44028ac9065e 0x27d201dc015058a 0xc9c4254215805a 0xabe176891e8447)))) (q (q (q (w 0xac619d82570d91 0x1fd2159c48315c1 0xb1400a8ac9123e 0xaf626f835e8573) (w 0x251a164c4df0a79 0x1b5c36086610936 0xb1411942cf865e 0x8ce157803b0b1a)) (q (w 0x8cc01c82ed0591 0xabe16785648467 0x1dc20f3c1e7091d 0x7e01d801f0466) (w 0x16fa01dc4d7136d 0x6ac1684233870a 0xe7407241ab81a2 0x7ec12b8920859f))) (q (q (w 0xb4e00a87f483f7 0xb4419b825912b9 0x1b3c1a88a9b059a 0xb5e2b286c11982) (w 0x2cc2ef855b03b9 0x158c310861f0d1a 0x137c4a38d8d03be 0x200401080731a52)) (q (w 0x25346c78ac90fda 0x1d7436782c502d6 0x266401c815b1982 0xb4c00a82b9003e) (w 0x6402184b080e7 0x277413c8b7705a2 0xb1c3868273035a 0x2b243f68801065e))))) (q (q (q (q (w 0x198436082c51b1e 0xb4c03981ff0aca 0xae400f8999002a 0x1c342b483b48087) (w 0x188434681fd028e 0x77c29e86330c2e 0x1d740b88d2909be 0xe432387431982)) (q (w 0x201c3f688010aea 0x5416289b51592 0xae400f8cc10d9e 0x24a40ef88e680e7) (w 0x75a059c2ef034a 0x2e2c34f86e70776 0x25241ff414784ae 0x75e4da82b882e3))) (q (q (w 0x15bc02481ab0615 0x3540c086590e66 0x9cc12b825913ba 0xabc163832f0e1a) (w 0x163417681d703fe 0x1b04660876d0086 0x1cc01c85650cc2 0x7e15c801f1332)) (q (w 0x5400f81490fe5 0x3c406d826a8087 0x9aa024c2e51852 0x253469e805505fa) (w 0x9ec0c789c1005e 0x1fca02ac01f0556 0x1ffa039c01f002a 0x7e448a8a0b0116)))) (q (q (q (w 0x8b40c284df04aa 0x2e40798287034e 0x543fc87f500e6 0x19e407340438086) (w 0xfd40558add07d2 0x10c0c789c10532 0x31244b2408b80e6 0x18640458049065e)) (q (w 0x540c789c10fea 0x63c10980730086 0x149a024c0730086 0xa5c124867914c6) (w 0x1b544af87ff0e02 0x93417287f51696 0x2d41d681a703ea 0x543b8818f1382))) (q (q (w 0x10e02180730092 0xaac024c02f01e5 0x15400f804300e7 0xcd417040438086) (w 0x10fc502843b005a 0x1b3c05c81a7194a 0x7c3f980f31982 0x7c03980150fea)) (q (w 0x1ffc28e804c80ab 0x5a4197891512ae 0x5402a87f50ee2 0x16c405f8c48809b) (w 0x5a4384832f12ae 0x1fd402a8771009a 0x5400f87f30ff2 0x23c0008118809b)))))) (q (q (q (q (q (w 0x25c32c86710cf6 0x277412b82591716 0x1c34293894b169a 0x69c19789f3046a) (w 0x257c367843f1362 0x330405d86e90e22 0x7fc40087ed0cc6 0x10c3fa804d100e)) (q (w 0x5402a8169003e 0x13649687fe8003 0x1864197854b14e1 0xfb40b487ff1892) (w 0xe43fa894d08aa 0x5402a87710002 0xe4028804c80e7 0x1fcc03986630e22))) (q (q (w 0x44a68455003e 0x13600a805502d2 0x14638086790565 0x203417c82590ae9) (w 0x150c0ee82a70bbe 0x13402887ff1892 0x27741388101012e 0x5ac017832f0e1a)) (q (w 0x1fd40ff88011a7a 0x1cc4038cc10d9e 0x7c3f980010086 0x20b402b4001802a) (w 0x1592017caa705ca 0x68c47340438162 0x1460008060809b 0x15606d815d05c1)))) (q (q (q (w 0xc416f8407053d 0x56c00381c901b6 0x2202bc01f0556 0xa7c61f8be116ce) (w 0xc406d8407000e 0x2e2a039c01f0fe6 0x2d34197839709ee 0x1cc079408b93e6)) (q (w 0x1ce00a801f0fe6 0x115c65288dd034d 0x30fc0398085087e 0x3cc01880db080e) (w 0xc600f80150fe6 0x7c00a80e10fe5 0x1db4356808a80e7 0x198c660895f0d9e))) (q (q (w 0x20043f687f500e6 0x5401880010ff6 0x1fd400f804280e7 0x3840ff80151002) (w 0xc43fa80730146 0xc600f80150fe6 0xc4021cc29123d 0x10a018c0150fea)) (q (w 0x543fa803102e6 0x44c33682a88063 0x3cc65281a700aa 0x5400f87f3050e) (w 0x1e2c00087fb088a 0x15600a80310087 0x1b3c02a8c291695 0x14400a87f51982))))) (q (q (q (q (w 0x37c0c440518062 0x27d202ac01f0fe6 0x2d8c39586d70de2 0x1fd42228055034e) (w 0xc43c580010ff6 0x7c00a87f3031e 0x15241aa407380a2 0x21600f87f3031e)) (q (w 0x257c045c5ed0619 0x1cc61480850daa 0xc43c580010ff6 0xc4030801500a2) (w 0x45402140318002 0x30a400a801f0fe6 0x543fa832d071e 0x15422280b68087))) (q (q (w 0x7c3f980e10f16 0x1f3402180010ff6 0x1e2a028c0150062 0x7c3f980e10116) (w 0x257c02180010ff6 0x144614878f0daa 0x5401887cd0fea 0x26dc22083748087)) (q (w 0x196435685191552 0x257c17a82f904ae 0x1fb4331838f1096 0x1fec3fa832d1002) (w 0xc43e68001002a 0x2532018c0150086 0x7c00a87f3022a 0x19c00240438062)))) (q (q (q (w 0x340404a80d30cde 0x7c3318beb0e22 0x3cc26f80130072 0x1fec3f6801f0fe6) (w 0x10c01880390002 0x34f40748015100a 0x13460240058062 0x44cc857903fe)) (q (w 0x15a409e404d806a 0x176c10b821d040a 0x5543208c49068e 0x1342dc86191086) (w 0xd3417a82f900ae 0x1fb43fa82c905ca 0x33043b680391002 0x25340b585650cc2))) (q (q (w 0xd24164404d802a 0x2032026c039009a 0xa9c04b825704b2 0x14620689dd031a) (w 0xd2c56881d911cd 0x24a4028832b0652 0x7fc2b286a90ac6 0x1a7404b843080a3)) (q (w 0x10344ee806700da 0xd341a482f9195e 0x13405181ff00a2 0x1fb43fa801f09be) (w 0x1aa42c680391002 0x400a87fb0aca 0x34f400280430062 0x94413b40018062)))))))) (q (q (q (q (q (q (q (w 0x7e2228ca4800b 0x1f72018c8a50f4e 0x264c48a40439296 0x400a87f8809b) (w 0x200ac3050003 0xa3c0004051851a 0x15e19f800080ab 0x2030c20b0001)) (q (w 0x183c000407382b2 0x22e0918000810b 0x2047c1210001 0x47400040ab8632) (w 0x2d618e80008163 0x205bc3230001 0x5414240bb863e 0x34e00a8202817f))) (q (q (w 0x206ac2950001 0xa4c00040e1822e 0x3a618a800081cf 0x2078c3410001) (w 0x188c0004113862e 0x4665508000822f 0x208ec1b50001 0x2ec400041219462)) (q (w 0x4f637f80008247 0x20a4c1c70001 0x81c00041558e36 0x5a6623800082b3) (w 0x20b9cb570001 0x302c000418993de 0x6ae3a08000831b 0x20dac3810001)))) (q (q (q (w 0x1f2c00041c78a9e 0x7663e7800083af 0x20eec7d30001 0x1f7c00041df9802) (w 0x7f63f2800083eb 0x20ffc7e90001 0x202400042038846 0x81e41a8000840b)) (q (w 0x208dc0150235 0x34bc000420b8476 0x85e24280008427 0x210ecd7d0001) (w 0xab400042359b22 0x4de09b80008477 0x210cc2190001 0x87c0004249912e))) (q (q (w 0x9ae66b8000843f 0x202dc01500b5 0x229c0004225844a 0x8de11b800084e7) (w 0x2120c2410001 0x8c4000427988ce 0x9ee1f580008463 0x2142c8170001)) (q (w 0x9a400040c38186 0xa36253800084d3 0x2147c6970001 0x54329422b8456) (w 0xa5616580008527 0x214bcbed0001 0xc000429f918a 0x9b613680008007))))) (q (q (q (q (w 0x2153c8cb0001 0xe7c00041e183c2 0xabe00a8536855b 0x20f9c1f30001) (w 0x1dc00042b391d6 0x5160a2800080ef 0x2141c2830001 0x6dc000405980b2)) (q (w 0xae65c68000836f 0x2162c7a90001 0xc84000429b8536 0x14e0298000858f) (w 0x2165cc590001 0x1f4000407580ea 0xb4e516800080fb 0x20f8c01503e1))) (q (q (w 0x5403540018052 0x1ae00a8a908053 0xb5a081c0150205 0x6c409d4015802a) (w 0x254615860a8363 0x6c216bc0c70126 0x1f520acc2b902b2 0x66c0dc42df84be)) (q (w 0x217c07787d48337 0x98c03b42e1901e 0x16d40ca426381e6 0xa14541821108a2) (w 0x11e408f421188fe 0x10fc09088b3032a 0x69c5428ca50a3a 0xa6c02b800d0422)))) (q (q (q (w 0x3304390818700e6 0x73c2a4884a823f 0xc9c08f826b032e 0x1474554411f8176) (w 0x11c421d8515087e 0x5f40dc41958752 0x1c8411c82de839f 0x15c0d38cc10d9e)) (q (w 0x3940ca81cf0012 0x47c51c82db07de 0x2605d83270536 0x47e0d384df15f5) (w 0x8e20e7cc2b1721 0x73c66086cf064e 0x307422d85e90eaa 0x2603980bb0012))) (q (q (w 0x3be3f6880101dd 0x211a108c7170046 0x854269426b84aa 0x8560e9894b09ae) (w 0x8540d3871701dd 0x1a2c170826b0046 0x23c04580ed0aca 0x392004c0090202)) (q (w 0x3be1a18a391072 0x3b40778bc3023d 0x141422d848308ee 0x1cc3a68009099a) (w 0x48428e820e8013 0x2a0c09a81a7015e 0x23a405781df0242 0x2407480ab030e)))))) (q (q (q (q (q (w 0xfbc0ca80e4815f 0x101461540e585b6 0xd540f480fb1592 0x9541c280271206) (w 0x10fc50285fd0876 0x7e466086cf194a 0x4f407281a700e6 0xf740cb85b7056e)) (q (w 0xa740748a390bd6 0xb6c1f78073000e 0xa6c00480ab015e 0x116c30c8310804f) (w 0x9c40398027183a 0x6e2013c0090156 0x21402a821f00f6 0x2405580e9004e))) (q (q (w 0x93c13582e08013 0x240ac8101011e 0x9e15a894c8013 0x20c04e407b80e6) (w 0x30741c68338813b 0xc067809d1b1a 0x5ac4a68d8f011e 0x2401c82ab00f6)) (q (w 0x84417040098536 0x14a03dc5650d16 0x9041398269092e 0x57416c405380e6) (w 0xd140c681930506 0x93c07e81b5016a 0x83413c80530116 0x98c004405380e6)))) (q (q (q (w 0x3961168186815f 0x7b441640ef8f02 0x1544003821d064e 0x3be0298c1d01de) (w 0x3be0778287025d 0x3ee06a81fd09b5 0x5f40da82230175 0x3ec077825501fa)) (q (w 0x165a077c0530e9a 0x363c2b58c1d08b6 0x2bc07d80ef1332 0x14e00480530e9a) (w 0x14c04580e5049d 0x2a7c0f940af8012 0x330439081530a8a 0x39419380b481cb))) (q (q (w 0x20c0be81b5159e 0x23c0b580af01fa 0x14c079815d04c6 0x21144fa40098012) (w 0xb447a826e80a7 0x2ea016c00713ea 0x73442c40af84e2 0x1fca05ac86310ba)) (q (w 0x1b5c13d40e5908e 0x92a077c56505da 0x24540a086d70c56 0x3bc42f885d0aca) (w 0x9c00480730b72 0x142c55440ef80e6 0x213c12e89490706 0x211c11c856b0c32))))) (q (q (q (q (w 0x22d445c88bb0f3e 0x1d742b286d7104a 0x3ee34a89071982 0x2ec2ff85230acd) (w 0x330439082190406 0xc9c0e3884704aa 0x47e2b286d70472 0x47c090c33d0045)) (q (w 0x8e412a8053030e 0x3ec2b286d7108e 0x92a07dc29b013a 0x159436b80fb05da) (w 0x196207dc00901de 0x11d436b8b4d109e 0x15942ef84eb09ce 0xd9448a8b87088e))) (q (q (w 0x217c432885d0f26 0xa6c04e80fb101e 0x69a07dc00901de 0x61c61282a7150a) (w 0x95419380530476 0xbb442382390496 0x330439085650dae 0x3ec00480ef0e9a)) (q (w 0x1b5c427894880a7 0x13ac2738a5f08ea 0x148c5c384470aca 0x1fcc42e8793122a) (w 0x274029880f10be 0x253400480ef0536 0x14e077829b013a 0x15ac179869b1291)))) (q (q (q (w 0x22d445c88bb0472 0x1b5c42e889d104a 0x241c66087210aca 0x47c0c340fb8d2a) (w 0x92c0d38121005a 0x211c11c82550522 0x3ec2b286d705da 0x86c35180d2823f)) (q (w 0x2d403282f30a86 0x217c43288590c32 0x330439080fb023e 0x103a05ac6950e8a) (w 0x1fec4e382f30d36 0x1fcc3f68801100a 0x241c6608721016a 0x3bc02980090d2a))) (q (q (w 0x6a405f8940816b 0xa44a486b5018e 0x8e41798b4d1532 0x209445a88b905da) (w 0x159436086d7113a 0x87a014ccc10e42 0x21c43d81010372 0x245426f81a7054e)) (q (w 0x211c11c8255064e 0xa42b286d70e9a 0x2a5426f850e8053 0x2ab43568915085a) (w 0x219442e885907c6 0x3304390802910be 0x98455689a88053 0x208409489b7150a))))))) (q (q (q (q (q (q (w 0x20043ff8c490ff6 0x1c8438580b50052 0x14c0048cc10cc6 0x15743b0402981de) (w 0x36343878003071a 0x26646c78981129a 0x14c01480390556 0x522001c00901de)) (q (w 0xc004849704c6 0x1cd40a681248053 0x2b416e81f50576 0x109c68d887b1876) (w 0x35413981d700fa 0x2403980290186 0x98c00140298006 0xc601888b080a7))) (q (q (w 0x22743cf801f1151 0x2d626f8302803f 0x2a4a069c81d1136 0x12c423a849908c2) (w 0x194356842d087a 0x34c1f1817f155a 0x1c840df8031003e 0x1d5434a87451982)) (q (w 0x5f40da401f8bd2 0xb60a281cb005a 0xb400f872306c1 0x4e07981150026) (w 0x4a00fc0b10325 0xc0048115129a 0x3ca009c0530052 0x4c06a82b30396)))) (q (q (q (w 0xc00480290e9a 0x15c078841e8007 0x1d442fc400984f2 0x2a643e6401381d2) (w 0xcf41c740299592 0x107a016cac90f9a 0xc607081870336 0x6c200cc0190d71)) (q (w 0x120c60e40538326 0xb4c1bf828480cb 0x2d4a069c4f9064a 0xeca077c23905da) (w 0x68c0778ac909be 0x107c101802313ea 0x3c619380e10376 0x1f544c9853512ad))) (q (q (w 0xc0cf879c81f7 0x80c07880fa822b 0xc9c07081bb083e 0x61c0698115034e) (w 0xc03985790516 0x3c603983ac81a7 0x80c08acc250441 0xc9c07081bb083e)) (q (w 0x2ec06980f1034e 0x15e4001828b030e 0x137c02540d380e6 0x61c02880d28097) (w 0xc0dd841f0516 0x34e039857901c2 0xc0c381910aa1 0x3ba08fc0730af2))))) (q (q (q (q (w 0x3ec2bc8c050346 0x107c02b83271032 0x384039857903ca 0x47c003847f034e) (w 0x1cc0698003183a 0x3be0dd841e81a7 0x216207dcc251085 0x15c07d411f870e)) (q (w 0x107c05d832701a6 0xc039857903ca 0x4142a340d381c2 0x219442c885d0faa) (w 0x16c3c540fb8fe6 0x144140818680b7 0xc2bc81e5083e 0x14603980d301c2))) (q (q (w 0x6ec0c38203083d 0x5ac4a68083045e 0x14600180e100a2 0x69a069c115034d) (w 0x2d642f880f016a 0x1832028c05102b1 0x41624084f90a22 0x456241850d040d)) (q (w 0x16f40a780c5097d 0x1834415845b1406 0xb0c1608c2502ee 0x38420f830100ea) (w 0x16340dd81a700b2 0xa8c0708073013a 0xb1c0428115020a 0xc02882a3030e)))) (q (q (q (w 0x17dc119816c80b3 0x252a04ec0cf023a 0x1d4011809d1326 0x69c05d83271032) (w 0x11dc0c380130376 0x307437e806508b6 0x2ec03980590006 0xf4c07d401380a2)) (q (w 0x1d402b80ee80eb 0xc05d83270026 0x4e02c80e100e6 0xc07481bb043d) (w 0x26041f1885a80b3 0x136c6c680650ad2 0x253402b80210062 0x4c0ad816b1332))) (q (q (w 0x7e403980590176 0xb2009c15900a2 0xa2c05081a70f0a 0x22c0c3815f0322) (w 0x4c0808003011e 0x992010c0730af2 0x1c5c067868709be 0xb405a885c805b)) (q (w 0x27a42af402d834e 0x69c0588c25005a 0xc14580f1030e 0x1cc2bc80130202) (w 0xec268402d8042 0x29405880ad184a 0x4c0018191030e 0xc601080730af2)))))) (q (q (q (q (q (w 0x11b201dc209023d 0x186401d8ac91892 0x840168031034e 0x8603980130202) (w 0x2c4041822f030d 0xc010816b129a 0x1a0c0ea40218026 0xcf44de402d8e2e)) (q (w 0x279a018c85d1326 0x185c018802d1592 0x5540118c25034e 0x61c11d808b07b6) (w 0x4c08981010546 0x472016c0030042 0xc614081430bee 0x61c018807b034d))) (q (q (w 0x4c080808f0116 0xc411d403b8006 0xc01080130226 0x65c05081748063) (w 0x33742cf873509f6 0x29ec26884d5095e 0x11a4056809f02aa 0xc468d81271876)) (q (w 0xc01080130226 0x312402d40318076 0x1fb405187ff0ff6 0x8ec0af80a10f0a) (w 0x4c0898101025a 0xec0018021005a 0x69c03d8031034e 0xb600981010062)))) (q (q (q (w 0x8ec0af80a11299 0x44c010802d02d6 0xa52010c0130006 0xb61fa808b0316) (w 0xc605280ad09a9 0xee00183db0101 0x99c00080b100a5 0xc9c06940018006)) (q (w 0xec000823700a3 0x840098267005a 0x17dc0b640018006 0xee13381c2805b) (w 0x8400980538116 0x15dc0c240598006 0x52409b81270062 0x12c6128b148063))) (q (q (w 0x1c7419383128097 0x954093804b0246 0x4dc01881a70462 0x402c81490202) (w 0x8413380210026 0x14c00140018006 0x12e010824e8063 0x7c0288123024d)) (q (w 0x12c07e81b1007a 0x8400982670062 0xc600085790006 0xea01ec84701f5) (w 0x12c12a803d0162 0xc000803100b2 0x8401380210026 0x183405681c28003))))) (q (q (q (q (w 0x3f409d80550232 0x400182530096 0xa000c0130042 0x6010800104ce) (w 0x63c0ec81890551 0x2c6c0e381928027 0x89c20f81e10056 0x3842bc8ac10b46)) (q (w 0xc000818f00e6 0x86001800103b6 0x58414f802d03a5 0x6ac0db8013047a) (w 0x8406a824d022e 0x60018001031e 0xe26b806f0085 0x196c166813f0ac1))) (q (q (w 0x9c405b40138bd2 0x9e12188468043 0x1c2010c1f90041 0x16642cd857f0306) (w 0x2f4063804f070a 0x1a40d68695120e 0x196c0d682ed05a2 0xb42015c0010bd2)) (q (w 0x9d44238b770262 0x196c698889f103a 0xb6031806f0bd2 0xac0d382ed1945) (w 0x6b42f4865b005a 0xf0c0b8402b8002 0x74429e86310063 0x325c30c82ed0472)))) (q (q (q (w 0x1d74015882f117e 0x125c14b8cc10d9e 0x18c401886328057 0xbb4367875d0472) (w 0x196c05789408063 0x6b41c785e9064e 0x401588051592 0x10e41ee842c8057)) (q (w 0x1c4255845510ba 0x1743c9806919da 0xac407885f0fe6 0x15fc318402b8002) (w 0x1d7416b82ed00e2 0x18642f487551982 0xb44166818100d2 0x6b42f4865b05da))) (q (q (w 0x211c12c80308077 0xec41788bf0c32 0x5a01dc0011982 0x216c00d85df008e) (w 0x7420b4017920a 0x181c13a827d002e 0x271c0d6869b1432 0x20044028619100e)) (q (w 0x1a54483803b0fda 0x5e2f487550cb6 0x142c421401b8002 0x18c157843d054a) (w 0x181c1c1809b00d2 0x1fcc0e78c2b0c32 0x6c407885f10c6 0x17a43ae89070eaa))))))))) (q (q (q (q (q (q (q (w 0x40158cc10d2a 0x10fc22a81f6803b 0xee255802b8876 0x33c0d682ed05a1) (w 0x17a432d80390556 0xf600e8d8f0002 0x10e01c8ac90591 0xae200ec01d007a)) (q (w 0x6b4473403d83f2 0x9646608030808f 0x20bc0008619108e 0x31c2c2404b917e) (w 0xe1401d802c809f 0x95c0278adb0b36 0x18c02e884704b2 0x6b400e82a100d2))) (q (q (w 0x1a54483866312be 0x402585e90cb6 0xf601e8046809f 0xa44a08057015d) (w 0x1b3c0d6801d009e 0x12c2f4865b1982 0x12ac42e40298002 0x217c2dc8ced021a)) (q (w 0x6c014c0290002 0x172412283a48037 0x10e421d83dd070a 0x1d146768a7d08aa) (w 0x30ac3f988630d2a 0x4014801b10ca 0x401e8d8e8037 0x7600e801b0556)))) (q (q (q (w 0x6c01c834d0591 0x26ec2ab401b803a 0x145c0998044803b 0x7c04487e703c6) (w 0x740d381650e0e 0x2dac21d88b9070a 0xa8402e87a508aa 0x228c45f882f0b72)) (q (w 0x6c080800100de 0x7e30c8030803b 0x10e44b5816f1171 0x1e9422a801f16d6) (w 0x7464b81d100ba 0xa5c41788bf1146 0x404000806f092e 0x1e84038401d8036))) (q (q (w 0x1c2014c05d0f1a 0x1c201ec89f103a 0xe1450c81830afa 0x6401484550876) (w 0x1ae40638695120e 0x64063803d0002 0x4037801d0d72 0x127200ec01b0202)) (q (w 0xa61ee87ff1892 0x6c08085d9178e 0xa421c403d892e 0x96c3c5845516d6) (w 0x401e81f9008e 0xa6402801b0202 0x2e2c166827d0861 0x19c03680e51592))))) (q (q (q (q (w 0x196c13a80290ff6 0x6b433185e90e16 0x743f68801100a 0x5bc42e401d8002) (w 0x1c2c22a8b6b0872 0x17433188590f26 0x400e87f300de 0x5c00ec01b0202)) (q (w 0x203c03840178002 0x1ae400c82d710be 0x17a43aa80170fe6 0x400d801d0202) (w 0x1ae438b835a802f 0xb200dc5650d16 0x90c168401d804e 0x240c014c6c1004f))) (q (q (w 0x2016c2ed0aca 0x96400f403d99da 0x330440087ed01ca 0x7c00e8000803f) (w 0x7600b858d0002 0x1165bb82e71531 0x7400080a90059 0x137c0de402d802e)) (q (w 0x1142844047834e 0x118c412811b0962 0x6fc0d385530986 0xec255802d070a) (w 0x1b5c3aa810102ae 0x17a400d871112be 0x5c00e86630aca 0x402e806900c6)))) (q (q (q (w 0xfc04881a68037 0x11a016c0010af2 0xfc01681a7019e 0x5c00e801b0af2) (w 0x1634000801f0002 0x7601e801b802e 0x264c65281b31509 0x1c843ae8619034e)) (q (w 0x3d400e84f91982 0x5e00b858d0036 0x3e200dc06f0001 0x252413b401d969a) (w 0x257c128827f071e 0x25241a8401f8cc6 0x1412b825904fe 0x281a002c6cf0e42))) (q (q (w 0x1a40388099012e 0xb62f487550d72 0xee04980950621 0xec022c06900e1) (w 0x207444f8001005a 0xbca023c01b0c32 0x95c12c804b8cb2 0x12a027c8010fda)) (q (w 0x212c54d833b05f2 0x257c36b8b4d009e 0x20043f686630aca 0x11e02380010ff6) (w 0x12e00082cb0449 0x1864016803b00e1 0x2f4017403b80d2 0xa64000802d0a7a)))))) (q (q (q (q (q (w 0x2fca017c4f909ae 0xbc028c1810306 0x1d7427c84d71a22 0xbe2f487551982) (w 0xb74171808b0519 0xab4165806101da 0x1c2008c3f50022 0xb4029c0c9019a)) (q (w 0x69c00881bf00a2 0x17a432f8755005e 0x29e2008c0010cc6 0x1c2403b81990bea) (w 0x1292008c0110756 0x13e426b8cc10eba 0x15e4016cb6d0b52 0x324038402f8022))) (q (q (w 0x1ae400c817b0dda 0x12c0d381010116 0x6fc01d40198002 0x642f4875500a2) (w 0x15e43558001005e 0x4602380170022 0x3cc4e183d10331 0xbe03b80f28033)) (q (w 0x6624b8ab70032 0x5c02380110171 0x11c00b8011005e 0x5cc14682dc8023) (w 0x184076808b07d2 0xbe1fa82cb055a 0x31240958c2907c1 0x13e414c8b7d09ae)))) (q (q (q (w 0xbc3ff403b874e 0xec3fe807714b2 0x11c00b80110c32 0x6600b80470032) (w 0x642bc802d008d 0x12c0458700805b 0xbc15e87fe805f 0x1634355802d0ffa)) (q (w 0x5c4008047084e 0x98c00880190af2 0x1542008c017008e 0x2ec07381b500c2) (w 0x23c075800904f2 0x2601a816b1a7a 0x82c6ba8a890019 0x42006cd3d02d6))) (q (q (w 0x2b2429e401782ce 0x1ffc30c85428033 0x14f456483490012 0x10a004c03909be) (w 0x12a016c011002e 0x8d401680eb001a 0x5c004845513b6 0x260088d3d129a)) (q (w 0xd2422d803702d1 0x137c29e83611a02 0x1c440b580350ff6 0x5c00488050cc6) (w 0x62006c0110072 0x2400684df0092 0x2600b80110072 0x30a006c3f505a5))))) (q (q (q (q (w 0x1592008c0090036 0x95c00a40178206 0xb60fc807c8033 0x6c3de81c110b1) (w 0x21641218014805f 0x33bc00d889f103a 0x4004802f04ae 0x140e0401b9a7a)) (q (w 0x1fcc40087ed1982 0x34f400d87ad0ff6 0x41c00f401b8002 0x20043d682f7000a) (w 0x466080110fda 0x34f400d80090186 0x6e0b886c8800b 0x109c0618079007d))) (q (q (w 0x21a00fc0090002 0x7c002402f82ae 0x240f88000803f 0xe3c1dd8170806b) (w 0x10cc49482f70636 0xd4407885f0f6a 0x400f81a70b7a 0x1421380c319de)) (q (w 0xaa00fc58d0012 0xe9c660899f0e42 0x19fc167402b8002 0x30c0008085038a) (w 0xbaa01bc009084e 0x197422e805503d6 0xdc00383ab090e 0x1a2c031808c800f)))) (q (q (q (w 0x1ed421986cf0ce6 0x33042b2880f10be 0xac0d385bd03e2 0x30c6778001003e) (w 0x7e0048005084e 0x5431c854d1115 0x191c12b80310e86 0x39440c82f71982)) (q (w 0x20043d687f30146 0x42c6801f0fda 0x1421380c319de 0x244443d40158012) (w 0x1400483f5001a 0x15940148a9a801b 0x3dc022401f8002 0x7c407885f10ba))) (q (q (w 0x30c6778001001a 0x360048005084e 0x2f423e81631215 0xa40178c908053) (w 0x1421380c3001a 0x28fc42e400d8012 0x2a6c12182d10f6a 0x30c2b286c10002)) (q (w 0x1aa014c009084e 0x31c00987c30f5e 0x4e00480010182 0x32440098a3f0f69) (w 0xe3c12b82590052 0x343a681511536 0x30c00a8cef0002 0x360048005084e))))))) (q (q (q (q (q (q (w 0x674034809900e1 0x203c42f84330d72 0x340d385bd006a 0x109c0618cef0002) (w 0x392006c009000a 0x440087ed0032 0x6b4009c7f30012 0x343f98019900a)) (q (w 0x30c0008cef002a 0x34f40048005084e 0x1bc08188a2800b 0x3600080090aca) (w 0x5600480170001 0x3200bc00902f1 0xa667681a7019e 0xa441c287130981))) (q (q (w 0x33c17684df05e2 0x243b880090ae6 0x46768017034e 0x17f412a8714802f) (w 0x7bc31281970b6e 0x2ac57780230c1a 0x42426b812b011e 0xdec1fd88dd057e)) (q (w 0xa2443d80dd15da 0xa4002800908fa 0x62011c0170002 0x5c01187f31592) (w 0x2ac30640178002 0xb5423b84a90bae 0x10e422883430be2 0x5e004801707ea)))) (q (q (q (w 0xbf462f8a8f03fd 0xb143bd821705ca 0x2400b820510f6 0x55c0714017800a) (w 0xa6026885c8047 0x15cc01282a710f5 0x296444e40258012 0x401281a700de)) (q (w 0x2adc0034025802e 0x15cc14b8025007e 0x1e00b80090002 0x25042bf818100d5) (w 0x3514012c1ad0e76 0x196c063825704b2 0x17a40068847071e 0x2b7c004800105da))) (q (q (w 0x7a006c0070002 0x2400282ed0066 0x21c0858044803f 0x203c42f885d0057) (w 0x3400b8001003e 0x5452c88b8801b 0x69c0148015819e 0x1e00b8007001a)) (q (w 0x1fcc56487710031 0x1e0048001000e 0x13c1aa400d8022 0x1b3c39086210c56) (w 0x1ffc6608141136e 0x30c00688011892 0x240008017000e 0x360b380078b72))))) (q (q (q (q (w 0xb4404982b10525 0x196c2d686211282 0x137c2f489290ac6 0x1dc440281ad1592) (w 0xaac00687ed1002 0x1c01c80090002 0x35c06d828e801b 0x79a00bc0050012)) (q (w 0x5c08b82dd035e 0x2406a807d00c2 0x1c0b5800d000a 0x34c40138846800f) (w 0x362f4865b00de 0x4e429f808f0005 0x4004800d017a 0x13e4087812a8007))) (q (q (w 0xe00280090006 0x69c00bc2ed03e1 0xe00480010006 0x69c00cc05300fd) (w 0xc407885f0082 0x8a001c0090002 0xc000800d00de 0x1b3c50e8cfe801b)) (q (w 0x21ec0b28cc1136e 0x135c0538aa70902 0x14000800d09f2 0x2006c0030012) (w 0x340d38009002e 0x14054803c801b 0x3442e85230222 0x217c00c40038006)))) (q (q (q (w 0x5440d38091101e 0x1c000874d0012 0x7406c400d8006 0x1b3c45f882f1172) (w 0x9400040179982 0x32c00b865b0012 0x95c12c8027018e 0x69c17688470472)) (q (w 0x196c66086cf002a 0xc000800d0bd2 0x245401589928007 0xc407885f10ba) (w 0x3fa001c001001a 0x95c3a180310c72 0x33040d281ad047e 0x4c07288190c8e))) (q (q (w 0x1fcc00088010fda 0xc00388071592 0x37c45e81168007 0x3600480d5000a) (w 0x1d340e483b91335 0x45c11588dd0e6a 0x19b406f8c5509b6 0x4e00480d5000a)) (q (w 0x1f32008c0110005 0x1c8412f814b005a 0x13f400687fd1982 0x201c40080090186) (w 0x137c00987fc801b 0x4400687ff122a 0x59c001c0070006 0x2bc401080b2801b)))))) (q (q (q (q (w 0x18ec12383bf02e2 0x23c0a386c9064e 0x24a4004800109fa 0x187c2f489850cb6) (w 0x4626f85630c42 0x2fc10080d10341 0x2bc405982d10126 0x196c0048001034a)) (q (w 0x2b4c00d40138bd2 0x444c08c4b077e 0x4c494880102d6 0x2b2426f85630c42) (w 0x4155800d0fda 0xc01c80071332 0xb4404982928023 0x440d681fb1282))) (q (q (w 0x196c4bb86210026 0x137c2f486950ac6 0x343f688011592 0x266401c80090556) (w 0x3600380010006 0x1400482ff03b9 0x92411483928023 0x1f4002800104da)) (q (w 0x4400640058012 0x84c0024011800e 0x34061801100de 0xc0ad816b129a) (w 0x600380090002 0x3c00040038016 0x2c4a002c00301da 0x1fe402f8a55056a)))) (w 0xc000800510fe 0xc52e80008007 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h31 h32 h48 h55 h56 h59 h60 h61 h62 h69 h79 h95 h96 h112 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3973 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,(R u34 Z1906 34),Z2922⟩,⟨⟨(R Z402 u71 71),Z4081,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1256,Z2106,Z3458⟩,⟨Z618,(R (R Z1442 u96 96) u124 124),Z2285,Z3692⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3995,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R u62 (R u60 Z2978 60) 62)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u34 Z2135 34),Z3524⟩,⟨Z654,(R (R Z1497 u95 95) u125 125),(R u48 Z2331 48),Z3758⟩,⟨(R u82 (R Z916 u66 66) 82),Z1780,(R (R Z2641 u119 119) u123 123),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4021,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1132 7),(R u48 Z2013 48),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,(R u82 Z1331 82),(R Z2195 u59 59),Z3579⟩,⟨Z715,Z1534,(R (R Z2381 u112 112) u126 126),Z3801⟩,⟨Z953,(R u34 Z1812 34),(R (R Z2721 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4043,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1205 u56 56),Z2070,Z3339⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),(R u48 Z2230 48),Z3637⟩,⟨(R u48 Z784 48),(R u98 (R u65 Z1689 65) 98),(R (R u48 Z2458 48) u64 64),Z3860⟩,⟨(R u18 Z984 18),Z1860,(R u62 Z2773 62),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3978 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,Z1264,Z2114,Z3465⟩,⟨Z630,Z1453,(R Z2302 u61 61),Z3706⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,(R u98 (R u82 Z2586 82) 98),Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z1959,(R u60 Z3086 60)⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3543⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1501 32),(R u62 Z2337 62),Z3763⟩,⟨Z926,Z1790,Z2647,Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1156,(R u48 Z2029 48),Z3317⟩,⟨⟨Z525,Z4155,Z525,Z525⟩,Z1344,Z2205,Z3595⟩,⟨Z720,(R u32 Z1618 32),(R u63 (R u48 Z2392 48) 63),Z3816⟩,⟨Z963,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4051,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u120 Z1215 120),Z2083,Z3412⟩,⟨Z565,(R u32 Z1399 32),(R u48 Z2236 48),Z3644⟩,⟨(R u48 Z790 48),(R u34 Z1719 34),Z2488,Z3866⟩,⟨(R u82 Z999 82),Z1874,Z2789,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3984,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R Z1072 u69 69),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4092,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1271,(R u34 Z2119 34),Z3491⟩,⟨Z634,(R Z1472 u61 61),(R (R Z2323 u111 111) u125 125),Z3722⟩,⟨(R u82 Z901 82),Z1765,Z2598,Z3900⟩⟩,⟨⟨⟨Z172,Z4006,Z172,Z172⟩,(R u82 Z1113 82),(R Z1979 u55 55),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3559⟩,⟨Z694,(R u62 Z1507 62),(R u62 (R u48 Z2343 48) 62),Z3773⟩,⟨Z937,Z1795,(R u120 Z2679 120),Z3921⟩⟩,⟨⟨⟨Z288,Z4031,Z288,Z288⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u120 Z2043 120),Z3323⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z725,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z2399 63),Z3833⟩,⟨Z970,(R u98 Z1836 98),Z2745,Z3942⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4055,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1235,Z2091,Z3428⟩,⟨Z595,(R u60 Z1404 60),Z2253,Z3665⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1730 98),Z2513,Z3875⟩,⟨(R u82 Z1010 82),Z1881,(R u128 (R u120 Z2899 120) 128),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R u62 (R u60 Z2966 60) 62)⟩,⟨⟨(R u1 Z424 1),Z4098,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,(R u34 Z2128 34),Z3498⟩,⟨Z640,Z1490,(R Z2327 u125 125),Z3737⟩,⟨(R u82 Z909 82),Z1770,(R (R Z2619 u55 55) u59 59),Z3905⟩⟩,⟨⟨⟨Z187,Z4012,Z187,Z187⟩,(R u82 Z1121 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u62 Z3195 62)⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,(R u82 Z1323 82),Z2174,Z3574⟩,⟨Z705,(R u32 Z1514 32),Z2364,Z3791⟩,⟨Z949,(R u34 Z1801 34),Z2700,Z3926⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4038,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u32 Z1187 32),(R u120 Z2056 120),Z3328⟩,⟨Z542,(R Z1388 u95 95),(R u48 Z2224 48),Z3620⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1663 1) 34),(R u48 Z2448 48),Z3841⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3947⟩⟩,⟨⟨⟨Z395,Z4060,Z395,Z395⟩,Z1247,Z2097,Z3445⟩,⟨Z614,(R u60 (R u32 Z1412 32) 60),(R (R Z2274 u112 112) u124 124),Z3684⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1736 98),Z2539,Z3880⟩,⟨Z1023,(R Z1901 u69 69),(R u120 Z2904 120),(R Z3968 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3974 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1044,(R u34 Z1910 34),Z2932⟩,⟨⟨(R Z403 u71 71),Z4082,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1259,Z2109,Z3460⟩,⟨Z621,(R (R Z1446 u96 96) u124 124),(R Z2297 u61 61),Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z3001⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R u34 Z2137 34),Z3525⟩,⟨Z663,(R Z1498 u125 125),(R u62 (R u48 Z2332 48) 62),Z3759⟩,⟨Z917,Z1781,(R (R Z2642 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1135 7),(R u48 Z2016 48),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z519,Z4144,Z519,Z519⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3589⟩,⟨Z717,(R (R Z1548 u96 96) u126 126),(R u63 (R u48 Z2385 48) 63),Z3803⟩,⟨Z960,(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4044,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1211,Z2076,Z3341⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),(R u60 Z2231 60),Z3639⟩,⟨(R u32 Z785 32),(R u98 (R u65 Z1692 65) 98),(R (R u48 Z2459 48) u64 64),Z3861⟩,⟨(R u18 Z985 18),Z1866,(R Z2776 u56 56),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3981,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1058,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4089,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1265,Z2115,Z3467⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),Z2307,Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),Z1754,(R u98 (R u82 Z2587 82) 98),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),(R u7 Z1962 7),(R u60 Z3087 60)⟩,⟨⟨(R u65 Z449 65),Z4116,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1302 18),(R u98 Z2152 98),Z3546⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1502 32),(R u62 Z2339 62),Z3764⟩,⟨Z934,Z1791,(R u60 Z2655 60),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4027,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1176 u71 71) u95 95),(R Z2034 u56 56),Z3318⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,Z1349,Z2211,Z3596⟩,⟨Z721,(R u32 Z1620 32),(R u63 Z2394 63),Z3817⟩,⟨Z964,(R u98 Z1827 98),Z2732,Z3937⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4052,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u120 Z1218 120),Z2086,Z3417⟩,⟨Z571,(R u32 Z1400 32),(R u60 (R u48 Z2240 48) 60),Z3651⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1720 34),Z2499,Z3868⟩,⟨(R u82 Z1000 82),Z1875,(R Z2804 u126 126),Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R Z1074 u69 69),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R u34 Z2122 34),Z3493⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3724⟩,⟨(R u82 Z903 82),Z1766,Z2604,Z3901⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,(R u82 Z1114 82),Z1985,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4121,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1316 82),(R u98 Z2160 98),Z3560⟩,⟨Z695,(R u62 Z1509 62),(R u48 Z2344 48),Z3774⟩,⟨Z938,Z1796,(R u120 Z2680 120),Z3922⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4034,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2044,Z3324⟩,⟨Z533,(R (R Z1367 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨(R u7 Z726 7),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2401 63),Z3835⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125),Z3943⟩⟩,⟨⟨⟨Z353,Z4057,Z353,Z353⟩,Z1236,Z2093,Z3432⟩,⟨Z607,(R u32 Z1406 32),Z2258,Z3670⟩,⟨Z814,(R u98 Z1731 98),Z2525,Z3876⟩,⟨(R u82 Z1011 82),Z1886,(R u128 (R u120 Z2900 120) 128),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R u60 Z2968 60)⟩,⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1282,(R u34 Z2131 34),Z3503⟩,⟨Z643,(R Z1494 u95 95),(R (R Z2328 u111 111) u125 125),Z3739⟩,⟨(R u82 Z910 82),Z1777,(R (R Z2620 u55 55) u59 59),Z3906⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4017,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1126,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u62 Z3196 62)⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,(R u82 Z1325 82),Z2185,Z3575⟩,⟨Z706,(R u62 (R u32 Z1515 32) 62),(R (R Z2376 u112 112) u126 126),Z3794⟩,⟨Z950,(R u34 Z1802 34),Z2706,Z3927⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4039,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u32 Z1190 32),Z2064,Z3333⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R u60 Z2226 60),Z3632⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u48 Z2450 48),Z3854⟩,⟨(R u18 Z981 18),Z1850,Z2753,Z3948⟩⟩,⟨⟨⟨Z399,Z4062,Z399,Z399⟩,Z1248,Z2100,Z3447⟩,⟨Z615,(R u60 (R u32 Z1413 32) 60),(R (R Z2275 u112 112) u124 124),Z3686⟩,⟨Z830,(R u98 Z1737 98),Z2541,Z3881⟩,⟨Z1027,(R Z1903 u69 69),(R u128 (R u120 Z2905 120) 128),(R Z3969 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3975 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z404 u71 71),Z4083,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1260,Z2111,Z3462⟩,⟨Z622,Z1447,(R Z2299 u61 61),Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R u98 (R u82 Z2577 82) 98),Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1094 18),Z1955,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R u65 Z443 65),Z4109,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3536⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1499 u95 95) u125 125),(R u48 Z2333 48),Z3760⟩,⟨Z922,Z1782,(R (R Z2645 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4023,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1141 7),(R u48 Z2020 48),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1341,Z2198,Z3591⟩,⟨Z718,(R (R Z1552 u96 96) u126 126),(R u63 (R u48 Z2388 48) 63),Z3806⟩,⟨Z961,(R u34 Z1815 34),(R (R Z2724 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4045,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 Z1212 120),Z2077,Z3385⟩,⟨(R Z559 u79 79),Z1394,(R u60 Z2233 60),Z3641⟩,⟨(R u48 Z786 48),(R u98 (R u65 Z1694 65) 98),(R (R u48 Z2460 48) u64 64),Z3863⟩,⟨(R u82 Z997 82),Z1867,(R u120 Z2782 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,(R u34 Z1918 34),Z2958⟩,⟨⟨(R u1 Z411 1),Z4090,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1267,Z2116,Z3488⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2311,Z3718⟩,⟨(R u18 Z891 18),Z1763,Z2594,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),(R u7 Z1965 7),(R u60 Z3091 60)⟩,⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),(R u98 Z2154 98),Z3547⟩,⟨Z671,(R u32 Z1503 32),(R u62 (R u48 Z2341 48) 62),Z3765⟩,⟨Z935,Z1792,(R u60 Z2656 60),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R u120 Z2040 120),Z3319⟩,⟨Z530,(R (R Z1363 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨Z722,(R u32 Z1623 32),(R u63 Z2396 63),Z3823⟩,⟨Z966,(R u98 Z1828 98),Z2733,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4053,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u120 Z1224 120),Z2088,Z3424⟩,⟨Z588,(R u60 (R u32 Z1401 32) 60),(R u48 Z2241 48),Z3654⟩,⟨(R u48 Z795 48),(R u34 Z1723 34),Z2511,Z3873⟩,⟨(R u82 Z1007 82),Z1877,(R u128 (R u120 Z2896 120) 128),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4094,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R u34 Z2125 34),Z3495⟩,⟨Z638,Z1478,(R (R Z2325 u111 111) u125 125),Z3733⟩,⟨(R u82 Z906 82),Z1768,(R (R Z2615 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3561⟩,⟨Z700,(R u62 Z1510 62),(R u62 (R u48 Z2345 48) 62),Z3787⟩,⟨Z941,Z1799,(R u120 Z2692 120),Z3923⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4036,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1182,(R u120 Z2047 120),Z3325⟩,⟨Z536,Z1369,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨(R u7 Z729 7),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2402 63),Z3837⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4058,(R u7 Z362 7),(R u7 Z362 7)⟩,Z1239,Z2094,Z3437⟩,⟨Z612,(R u60 (R u32 Z1407 32) 60),(R (R Z2270 u112 112) u124 124),Z3680⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1732 98),Z2537,Z3878⟩,⟨(R u82 Z1012 82),Z1892,(R u128 (R u120 Z2902 120) 128),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R u60 Z2969 60)⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1285,(R u34 Z2132 34),Z3505⟩,⟨Z650,(R (R Z1495 u95 95) u125 125),Z2329,Z3741⟩,⟨(R u82 Z912 82),Z1778,Z2630,Z3907⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4018,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 Z3197 62)⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,(R u82 Z1328 82),(R Z2191 u59 59),Z3577⟩,⟨Z707,(R u62 (R u32 Z1516 32) 62),(R (R Z2378 u112 112) u126 126),Z3799⟩,⟨Z951,(R u34 Z1810 34),Z2707,Z3928⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4040,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u32 Z1196 32),Z2065,Z3335⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),(R u48 Z2228 48),Z3633⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1668 1) 34),(R u48 Z2453 48),Z3858⟩,⟨(R u18 Z982 18),Z1852,(R u62 Z2761 62),Z3949⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4079,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1251,Z2102,Z3452⟩,⟨Z616,Z1423,Z2276,Z3689⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z1032,(R Z1904 u69 69),(R u120 (R Z2908 u119 119) 120),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3976 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u34 Z1912 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,Z1262,Z2112,Z3463⟩,⟨Z628,Z1452,(R Z2300 u61 61),Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,(R u98 (R u82 Z2583 82) 98),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1095 18),Z1958,(R u60 Z3085 60)⟩,⟨⟨(R u65 Z446 65),Z4111,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3540⟩,⟨(R (R Z666 u69 69) u79 79),Z1500,(R u62 Z2335 62),Z3762⟩,⟨Z924,Z1789,(R (R Z2646 u119 119) u123 123),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4024,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2026 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z524,Z4148,Z524,Z524⟩,Z1343,Z2200,Z3593⟩,⟨Z719,(R u32 Z1617 32),(R u63 (R u48 Z2390 48) 63),Z3813⟩,⟨Z962,Z1824,(R Z2725 u61 61),Z3934⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4047,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1214,Z2080,Z3397⟩,⟨(R Z560 u79 79),(R u32 Z1395 32),(R u60 (R u48 Z2235 48) 60),Z3642⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 (R u65 Z1695 65) 98),(R (R u48 Z2461 48) u64 64),Z3864⟩,⟨(R u82 Z998 82),Z1872,(R u120 Z2783 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3983,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1070 u69 69),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4091,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1268,Z2117,Z3489⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2320,Z3719⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,Z2597,Z3899⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4005,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1109 82),(R u7 Z1971 7),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),(R u98 Z2157 98),Z3553⟩,⟨Z674,(R u62 (R u32 Z1504 32) 62),(R u48 Z2342 48),Z3769⟩,⟨Z936,Z1794,(R Z2670 u56 56),Z3920⟩⟩,⟨⟨⟨Z287,Z4029,Z287,Z287⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2041,Z3321⟩,⟨Z531,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3614⟩,⟨Z723,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u63 Z2398 63),Z3830⟩,⟨Z967,(R u98 Z1829 98),Z2736,Z3941⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4054,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u120 Z1227 120),Z2089,Z3427⟩,⟨Z590,(R u60 Z1403 60),(R u60 (R u48 Z2242 48) 60),Z3661⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R Z1729 u2 2) 34),Z2512,Z3874⟩,⟨(R u82 Z1008 82),Z1880,(R u120 Z2898 120),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R u98 Z1938 98),Z2965⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,(R u34 Z2126 34),Z3496⟩,⟨Z639,Z1481,(R (R Z2326 u111 111) u125 125),Z3735⟩,⟨(R u82 Z907 82),Z1769,(R (R Z2616 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨Z185,Z4011,Z185,Z185⟩,(R u82 Z1120 82),(R (R Z2006 u71 71) u111 111),(R u62 Z3194 62)⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,(R u82 Z1322 82),Z2170,Z3572⟩,⟨Z701,(R u62 (R u32 Z1513 32) 62),Z2362,Z3789⟩,⟨Z948,(R u34 Z1800 34),(R Z2697 u124 124),Z3924⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4037,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u32 Z1184 32),(R u120 Z2053 120),Z3327⟩,⟨Z541,Z1370,Z2223,Z3619⟩,⟨(R u7 Z735 7),Z1659,(R u48 Z2446 48),Z3840⟩,⟨(R u18 Z973 18),(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3945⟩⟩,⟨⟨⟨Z379,Z4059,Z379,Z379⟩,Z1242,Z2096,Z3439⟩,⟨Z613,(R u32 Z1411 32),(R (R Z2272 u112 112) u124 124),Z3682⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1735 98),Z2538,Z3879⟩,⟨Z1021,(R Z1900 u69 69),(R u128 (R u120 Z2903 120) 128),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3994,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u62 (R u60 Z2977 60) 62)⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,(R u34 Z2134 34),Z3521⟩,⟨Z651,(R (R Z1496 u95 95) u125 125),(R u48 Z2330 48),Z3756⟩,⟨(R u82 Z914 82),Z1779,Z2636,Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1130,Z2011,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3578⟩,⟨Z713,Z1532,(R (R Z2379 u112 112) u126 126),Z3800⟩,⟨Z952,(R u34 Z1811 34),Z2719,Z3929⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4042,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u32 Z1199 32),Z2067,Z3337⟩,⟨Z548,(R Z1391 u123 123),(R u60 (R u48 Z2229 48) 60),Z3635⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1669 1) 34),(R (R u48 Z2456 48) u64 64),Z3859⟩,⟨(R u18 Z983 18),Z1854,(R u62 Z2762 62),Z3950⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4080,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1254,Z2103,Z3456⟩,⟨Z617,Z1428,Z2283,Z3690⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨Z1038,Z1905,Z2912,(R Z3971 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
