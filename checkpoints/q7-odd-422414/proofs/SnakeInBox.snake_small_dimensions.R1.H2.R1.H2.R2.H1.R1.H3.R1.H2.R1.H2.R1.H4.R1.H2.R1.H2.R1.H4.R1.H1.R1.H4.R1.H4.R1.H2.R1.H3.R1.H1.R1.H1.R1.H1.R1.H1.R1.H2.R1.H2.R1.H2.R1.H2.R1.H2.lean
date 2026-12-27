import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 12684992653) (lf 6241820755) (lf 3522871)) (node (lf 927820697673220230) (lf 1396146674501828646) (lf 123709890928797) (lf 3375473)) (node (lf 10537361555) (lf 12684992669) (lf 9150666052578913616040) (lf 10940022812)) (node (lf 811043) (lf 6241787981) (lf 66528306077753) (lf 15435874371))) (node (node (lf 13355786375) (lf 7583703057) (lf 2040021) (lf 3178821)) (node (lf 10403111059) (lf 3825655833) (lf 15101305041) (lf 3375481)) (node (lf 1286173) (lf 1679561) (lf 16175177963) (lf 12482723875)) (node (lf 1026919682631073954) (lf 52232104534031) (lf 15839494332) (lf 15369715802))) (node (node (lf 2885902347) (lf 63225878470707) (lf 1794139) (lf 3490139)) (node (lf 30238247673863) (lf 833265998702641304) (lf 1876195) (lf 83572547584016)) (node (lf 10403111055) (lf 15503777927) (lf 62129722695729) (lf 16107462768)) (node (lf 7046897705) (lf 53331750412305) (lf 3350935) (lf 15705350250))) (node (node (lf 95118293082253) (lf 3825639475) (lf 120410617757850) (lf 3457383)) (node (lf 31337759285257) (lf 103366643761306) (lf 1908841) (lf 10200834072)) (node (lf 6509830169) (lf 50033081278475) (lf 134156727894226) (lf 136351656640566)) (node (lf 7181000715) (lf 132505178546321) (lf 3326245) (lf 136355683172466)))) (node (node (node (lf 1335431) (lf 3288686631) (lf 14832804051) (lf 3473723)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 14832803997) (lf 3506545)) (node (lf 102814874558611) (lf 1441184869865881632) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 1859747) (lf 15906480331) (lf 1693419988130267192) (lf 16643981379))) (node (node (lf 11208417415) (lf 7583703081) (lf 1843353) (lf 3342661)) (node (lf 14161240211) (lf 66524279136281) (lf 1859683) (lf 3506553)) (node (lf 103914654638235) (lf 1876173) (lf 16175177933) (lf 13825064995)) (node (lf 3691307015) (lf 12322848423588720590862) (lf 8658034801) (lf 133055537627226))) (node (node (lf 11476770955) (lf 92487031319405306755432466) (lf 52232909840411) (lf 3375457)) (node (lf 12282175639) (lf 33539064487979) (lf 1892455) (lf 102264245534736)) (node (lf 10738679950) (lf 7047028807) (lf 16175177961) (lf 16644333688)) (node (lf 15637749927) (lf 62128917192721) (lf 3514795) (lf 16242221170))) (node (node (lf 1140973579) (lf 7852204085) (lf 53332555816989) (lf 3309929)) (node (lf 12416393365) (lf 4094124085) (lf 66527500755017) (lf 10201096216)) (node (lf 15100813469) (lf 129206509478091) (lf 2007157) (lf 123157785346106)) (node (lf 837764100167843978) (lf 1728595) (lf 3408175) (lf 837764100167843978)))) (node (node (node (lf 89070240874630) (lf 166029477363726) (lf 1745045) (lf 3350935)) (node (lf 1204243) (lf 101167352135830) (lf 6510338127) (lf 3424627)) (node (lf 12550627475) (lf 1441222253261226016) (lf 15906726059) (lf 15369207836)) (node (lf 1417379) (lf 15906611405) (lf 16712114361) (lf 15369617486))) (node (node (lf 13745036271623) (lf 97318323159184) (lf 16711950549) (lf 3359055)) (node (lf 29139004497941) (lf 8120639529) (lf 133606435250403) (lf 3416479)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 1974507) (lf 15033720928)) (node (lf 100616656707719) (lf 13893165199) (lf 1056881) (lf 126458870415456))) (node (node (lf 13624270987) (lf 133603213615283) (lf 12765570287955624935450) (lf 3514795)) (node (lf 12282159251) (lf 1414162721943142426) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 18143888220177) (lf 1712329) (lf 1085497268139327664) (lf 119858981978166)) (node (lf 15637881001) (lf 114912858284177) (lf 3424537) (lf 131956831289446))) (node (node (lf 9961593089371192508422) (lf 16443154611) (lf 123709890978005) (lf 3441003)) (node (lf 1269787) (lf 33539064438813) (lf 108807456308923179341512744) (lf 10201374744)) (node (lf 88521223381137) (lf 129207314800843) (lf 16712114419) (lf 128655343566906)) (node (lf 4094009387) (lf 14698586323) (lf 3522863) (lf 4094009387)))) (node (node (node (lf 4764852231) (lf 401453) (lf 1728663) (lf 3473729)) (node (lf 5570453523) (lf 1515577) (lf 12987084341976450695200) (lf 3277173)) (node (lf 14698373275) (lf 811075) (lf 1941613) (lf 133051376877596)) (node (lf 1876137) (lf 1695823) (lf 15906611389) (lf 133054732320846))) (node (node (lf 900812294652502150) (lf 63225610018867) (lf 15101141145) (lf 3490127)) (node (lf 954862087250813074) (lf 101717107875993) (lf 827491) (lf 3441023)) (node (lf 8117414157133615890572) (lf 15503794375) (lf 1925327) (lf 15436374118)) (node (lf 1384489) (lf 62127843434573) (lf 3195139) (lf 136354475212896))) (node (node (lf 15944059559947) (lf 133603213598867) (lf 120410684874907) (lf 3342691)) (node (lf 1237127) (lf 102816351084699) (lf 15504007367) (lf 131951059927056)) (node (lf 53328528777233) (lf 1663051) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 7181017131) (lf 123709085556881) (lf 3195173) (lf 133056611369066))) (node (node (lf 113809185431687) (lf 16443220149) (lf 14832853205) (lf 3178861)) (node (lf 50029725442059) (lf 12685107381) (lf 136905372803273) (lf 131951596797976)) (node (lf 1335331) (lf 1053962173263995018) (lf 16712114389) (lf 13825065027)) (node (lf 7315365933) (lf 16309182611) (lf 3359031) (lf 7315365933))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906349229) (lf 7852433491) (lf 3359035)) (node (lf 1187857) (lf 1396146674501828630) (lf 15101305037) (lf 3441009)) (node (lf 10537361547) (lf 851282596235411612) (lf 1925227) (lf 100066027552796)) (node (lf 1368227) (lf 7315529805) (lf 1693423836756607080) (lf 15704342595))) (node (node (lf 10134610055) (lf 3288702993) (lf 1745049) (lf 3195205)) (node (lf 12013723795) (lf 8120639543) (lf 15101304993) (lf 3424633)) (node (lf 85835946946058649289785356) (lf 1745097) (lf 15906726093) (lf 12483584058)) (node (lf 1368103) (lf 52232104501263) (lf 134156258083004) (lf 126458467762266))) (node (node (lf 5033385995) (lf 63225610002451) (lf 52233044189259) (lf 3539291)) (node (lf 10268893331) (lf 1116994424628740264) (lf 1908965) (lf 85771570872336)) (node (lf 87971266216078) (lf 1035941177416278150) (lf 13577380161132188991536) (lf 16241279011)) (node (lf 11879653543) (lf 62127843434513) (lf 3416479) (lf 16107044965))) (node (node (lf 112710479126669) (lf 4094074931) (lf 1810525) (lf 3506535)) (node (lf 10330428900450345598996) (lf 846779546229620890) (lf 66528037642343) (lf 10939990040)) (node (lf 6509830161) (lf 58829979607051) (lf 134156727894194) (lf 12482797626)) (node (lf 102815948431499) (lf 132506252353681) (lf 3309863) (lf 102815948431499)))) (node (node (node (lf 1204363) (lf 3288686607) (lf 16443416787) (lf 3506491)) (node (lf 7674638256168252850316) (lf 101717107957911) (lf 14832738461) (lf 3539313)) (node (lf 102814874558603) (lf 1441222253529727024) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 434217) (lf 14832771277) (lf 1693423836756508728) (lf 119860592590926))) (node (node (lf 13355901063) (lf 7583703057) (lf 2040009) (lf 3211591)) (node (lf 14161436819) (lf 3825639449) (lf 63229100089443) (lf 3539321)) (node (lf 121506840682651) (lf 1876181) (lf 16175177901) (lf 13825761358)) (node (lf 6912663591) (lf 12322848423038629232654) (lf 8658034785) (lf 136354072559706))) (node (node (lf 13624254603) (lf 102816619602099) (lf 50033349713947) (lf 3440993)) (node (lf 1253527) (lf 1414163272303001642) (lf 57731273482279) (lf 9664225296)) (node (lf 10738647182) (lf 7047094345) (lf 16175177937) (lf 102266795671606)) (node (lf 12416589993) (lf 123709085573325) (lf 3547567) (lf 16643981413))) (node (node (lf 5301739535) (lf 7852236853) (lf 53332555767837) (lf 3342697)) (node (lf 12416458905) (lf 4094124077) (lf 66527500754985) (lf 113259898847256)) (node (lf 10805780625) (lf 113813212455051) (lf 66528306159701) (lf 12483076154)) (node (lf 1053936882281627786) (lf 63228026200147) (lf 3440943) (lf 1053936882281627786)))) (node (node (node (lf 1105927) (lf 166029477330958) (lf 16443482325) (lf 3375425)) (node (lf 3422740499) (lf 828762948696850582) (lf 6376087631) (lf 3473779)) (node (lf 14698111123) (lf 581699) (lf 130307900137643) (lf 126454307012636)) (node (lf 1482915) (lf 14832738445) (lf 16712016057) (lf 126457662455886))) (node (node (lf 40133852274697) (lf 131953275011240) (lf 15101239449) (lf 3408207)) (node (lf 46731190542357) (lf 8120639513) (lf 1053968771944571042) (lf 3359103)) (node (lf 8117414157133615939732) (lf 56630151012359) (lf 1974503) (lf 1335397)) (node (lf 127005875314855) (lf 936862535504150670) (lf 1056865) (lf 128657893703776))) (node (node (lf 11476885643) (lf 102816619585683) (lf 12765570287405265141786) (lf 3539297)) (node (lf 1237139) (lf 103916399648939) (lf 1612345848116068390) (lf 15369109520)) (node (lf 2214830105) (lf 1908937) (lf 1990771) (lf 123157516910646)) (node (lf 15637749897) (lf 132506252353743) (lf 3375389) (lf 133056342933606))) (node (node (lf 9731956875) (lf 12685090997) (lf 123709890977997) (lf 3457387)) (node (lf 32437539397651) (lf 4094074909) (lf 108807751456828358694338600) (lf 15369175064)) (node (lf 123705863938193) (lf 120410416439435) (lf 136905641320629) (lf 131953878499386)) (node (lf 7315234859) (lf 16309199059) (lf 3162419) (lf 7315234859)))) (node (node (node (lf 4764917767) (lf 401449) (lf 1630359) (lf 3506497)) (node (lf 10134659219) (lf 3825655861) (lf 106390194929471084095471648) (lf 3309941)) (node (lf 120409073868947) (lf 598083) (lf 62129722712109) (lf 136349911810076)) (node (lf 1482925) (lf 44535523139655) (lf 16376496348) (lf 136353267253326))) (node (node (lf 900812294652559497) (lf 63225878454323) (lf 16711950489) (lf 3539279)) (node (lf 954862087519273109) (lf 136901614297257) (lf 860261) (lf 3473791)) (node (lf 10805797015) (lf 13490512007) (lf 1892559) (lf 15704342563)) (node (lf 3288670247) (lf 53331750412361) (lf 3260675) (lf 15435874405))) (node (node (lf 24740957921293) (lf 6863008549520194945170) (lf 120960977617098) (lf 3359079)) (node (lf 1499287) (lf 846779546229620890) (lf 15504007335) (lf 133050571571216)) (node (lf 6509830173) (lf 50033081294923) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 58827831877675) (lf 132505178579089) (lf 3227941) (lf 136355146301546))) (node (node (lf 13892722831) (lf 16443154581) (lf 14832853197) (lf 3244397)) (node (lf 50031738724379) (lf 12685107373) (lf 136905372803241) (lf 133051108442136)) (node (lf 319523) (lf 1679437) (lf 16712114357) (lf 14630469699)) (node (lf 90673421238059478307651596) (lf 133605361344659) (lf 3408183) (lf 90673421238059478307651596))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 7852499029) (lf 3391803)) (node (lf 9346855575561) (lf 1396146674501730326) (lf 123709890863261) (lf 3457393)) (node (lf 12550643867) (lf 4094107697) (lf 59930565173291) (lf 102265050841116)) (node (lf 1400995) (lf 14027432139) (lf 13872528070710125199416) (lf 16107044931))) (node (node (lf 11208351879) (lf 7583703085) (lf 1843401) (lf 3227973)) (node (lf 14161207443) (lf 31339772715033) (lf 15101206689) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 15906726061) (lf 548899)) (node (lf 3691323431) (lf 12322848423588720623686) (lf 1056863) (lf 128657491050586))) (node (node (lf 9597722763) (lf 63225878437907) (lf 51133398278219) (lf 3244381)) (node (lf 100615582834835) (lf 1116994424494424216) (lf 1941733) (lf 10939924496)) (node (lf 87971266216078) (lf 1646665) (lf 13577380161132188794928) (lf 16241680498)) (node (lf 12416524455) (lf 62128917192777) (lf 3449251) (lf 16108003440))) (node (node (lf 112711552868493) (lf 7852171315) (lf 53332555817045) (lf 3539303)) (node (lf 10330428900450345598984) (lf 102816283967642) (lf 62129454243913) (lf 100065759117336)) (node (lf 10805813401) (lf 99739700883462732043010058) (lf 134156727763122) (lf 113262180548666)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 3391789) (lf 129205167038635)))) (node (node (node (lf 1335435) (lf 2886000655) (lf 1810645) (lf 3522875)) (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 8265136760400524181660) (lf 3359091)) (node (lf 120407060603019) (lf 1441222253529727008) (lf 1630362445917274154) (lf 123155772080156)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 16712114409) (lf 123159127523406))) (node (node (lf 13356032135) (lf 132503030833297) (lf 1646745) (lf 3375433)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 121508719763613) (lf 125358554317000) (lf 15906480301) (lf 14631067738)) (node (lf 6912532487) (lf 113813078204559) (lf 1056889) (lf 15033213024))) (node (node (lf 10403045515) (lf 100617462112403) (lf 12765570287955625001034) (lf 3473761)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 57731273252903) (lf 113259361976336)) (node (lf 10335993998) (lf 12101532530700077023240) (lf 16175177905) (lf 12214362166)) (node (lf 15637815465) (lf 114912858316945) (lf 3383707) (lf 16644874360))) (node (node (lf 5301723147) (lf 12416622771) (lf 53332555702301) (lf 3359083)) (node (lf 12416393353) (lf 4094124061) (lf 66528037642313) (lf 119856968712216)) (node (lf 15100813465) (lf 129207314784459) (lf 66528306159669) (lf 15369453626)) (node (lf 1053944578863022218) (lf 63227623530515) (lf 3457327) (lf 1053944578863022218)))) (node (node (node (lf 1543626759) (lf 166029074677774) (lf 14832803989) (lf 3408193)) (node (lf 3422773267) (lf 101167352037526) (lf 1843297) (lf 3506547)) (node (lf 12550627467) (lf 614467) (lf 15772442795) (lf 128653330300956)) (node (lf 1417385) (lf 15906480269) (lf 136905574121656) (lf 128656685744206))) (node (node (lf 92919001391241) (lf 1466419) (lf 16711852185) (lf 3440975)) (node (lf 86321931657363) (lf 101717107974297) (lf 1089997568963535010) (lf 3383707)) (node (lf 8117414157133615939724) (lf 12027628456416746422278) (lf 1974479) (lf 1876131)) (node (lf 127005875298439) (lf 1712209) (lf 3162371) (lf 131956428636256))) (node (node (lf 13624369291) (lf 133603213631667) (lf 121510733439179) (lf 3162467)) (node (lf 12282159251) (lf 103916399648923) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 53328528777241) (lf 1646729) (lf 1666395641519816786) (lf 12214640694)) (node (lf 1400875) (lf 123709085573265) (lf 3391773) (lf 136354877866086))) (node (node (lf 113809185431691) (lf 16443187381) (lf 15101305051) (lf 3506539)) (node (lf 50029725442067) (lf 4094009373) (lf 108807751488355205353373736) (lf 126454038577176)) (node (lf 123705863905425) (lf 129207314768011) (lf 16443662549) (lf 133053390143546)) (node (lf 4094042157) (lf 16309248211) (lf 3277107) (lf 4094042157)))) (node (node (node (lf 9597689991) (lf 401425) (lf 14094483606) (lf 3522881)) (node (lf 10403094675) (lf 31339772813337) (lf 12987084341976450596896) (lf 3342709)) (node (lf 120409073868939) (lf 696387) (lf 13429720636300764741676) (lf 12214255651)) (node (lf 1876141) (lf 52232104534087) (lf 16376496316) (lf 123159932829786))) (node (node (lf 1812062219) (lf 63225475784723) (lf 16711753881) (lf 3359067)) (node (lf 1237015) (lf 136901614297241) (lf 893029) (lf 3506559)) (node (lf 10805797007) (lf 15503843527) (lf 131957100691662) (lf 15704809578)) (node (lf 3825541159) (lf 62127843434569) (lf 3293443) (lf 15436914790))) (node (node (lf 95117487743115) (lf 8929043885775664726162) (lf 120960977617050) (lf 3408231)) (node (lf 12282159239) (lf 103366643826858) (lf 15503777959) (lf 136349106503696)) (node (lf 2214797329) (lf 58829174317131) (lf 134706483585203) (lf 131953610063926)) (node (lf 3959775243) (lf 132506252353737) (lf 3260709) (lf 133057014022256))) (node (node (lf 13892706443) (lf 1499191) (lf 14832853149) (lf 3342701)) (node (lf 50031738707987) (lf 12685107357) (lf 8855486620552901755048) (lf 136349643374616)) (node (lf 352291) (lf 5436448843) (lf 9150688575524852891828) (lf 15033172035)) (node (lf 12684992683) (lf 1089990970819895442) (lf 3424567) (lf 12684992683))))) (node (node (node (node (lf 1204359) (lf 8707709976289488486540) (lf 1745107) (lf 3440955)) (node (lf 44531361898509) (lf 1396146124410372118) (lf 15101304989) (lf 3482023)) (node (lf 14698127515) (lf 4094107681) (lf 59930564976683) (lf 10469531676)) (node (lf 1466531) (lf 14832738507) (lf 1693423836756607032) (lf 16241279043))) (node (node (lf 13355835527) (lf 3288670225) (lf 2040033) (lf 3293509)) (node (lf 12013756563) (lf 66524279136297) (lf 123709823778976) (lf 3473785)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 130307900154029) (lf 1335363)) (node (lf 6912548903) (lf 12322848423588720623630) (lf 25636634718) (lf 131956025983066))) (node (node (lf 10403029131) (lf 92487031301390908245950482) (lf 51133398212635) (lf 3318163)) (node (lf 10268893319) (lf 1531963) (lf 2007269) (lf 100065222246416)) (node (lf 10738679958) (lf 5436416071) (lf 13577380161131920359472) (lf 16643981347)) (node (lf 11342766217) (lf 53331750363153) (lf 3482023) (lf 16241279077))) (node (node (lf 1171471) (lf 4094107701) (lf 53332555817037) (lf 3211625)) (node (lf 10330428900450345582600) (lf 1548349) (lf 62129454243881) (lf 102264782405656)) (node (lf 10805813393) (lf 120410416455883) (lf 133605831098546) (lf 119859250413626)) (node (lf 129205167022219) (lf 8855378520966094717072) (lf 3359023) (lf 129205167022219)))) (node (node (node (lf 1335443) (lf 166029477363750) (lf 2007253) (lf 3277117)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 6510338139) (lf 3391859)) (node (lf 120409073885339) (lf 1441222253529661472) (lf 1630361895557480490) (lf 10469810204)) (node (lf 1384611) (lf 14027432077) (lf 136905641238713) (lf 13825253454))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 2039961) (lf 3244363)) (node (lf 15944596496403) (lf 3825541145) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 121508719730837) (lf 1630279) (lf 8855504637150434525356) (lf 15033172003)) (node (lf 88859811120682653817520134) (lf 13893197967) (lf 8657969249) (lf 15369764960))) (node (node (lf 11476787339) (lf 133602945179827) (lf 12765570287955625000986) (lf 3490145)) (node (lf 12282175639) (lf 1414163272302936090) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 1318945) (lf 1646791) (lf 16175145137) (lf 113261912113206)) (node (lf 12416524425) (lf 123709085573321) (lf 3211535) (lf 128658296356966))) (node (node (lf 5301723143) (lf 12685058227) (lf 12839352759550854397980) (lf 3391851)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 66528037642281) (lf 123155503644696)) (node (lf 15100813457) (lf 120410282221707) (lf 13724918087123332661300) (lf 126456320278586)) (node (lf 1417261) (lf 63228026183699) (lf 3506479) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 1728711) (lf 3440961)) (node (lf 5570256915) (lf 100617260679318) (lf 12987084341976450695248) (lf 3539315)) (node (lf 14698111115) (lf 680003) (lf 1062978719843958954) (lf 131951865233436)) (node (lf 1482921) (lf 8707854109071898132620) (lf 16443482301) (lf 131955220676686))) (node (node (lf 110511187435657) (lf 32439284441139) (lf 16711950537) (lf 3457359)) (node (lf 99516339658901) (lf 136901614297269) (lf 1089999767986790562) (lf 3408255)) (node (lf 8117414155484147122316) (lf 13893181639) (lf 1925351) (lf 15435874339)) (node (lf 1035920284480454790) (lf 53331750412365) (lf 3187075) (lf 133055940280416))) (node (node (lf 13624500363) (lf 133602945163411) (lf 121510733439131) (lf 3309923)) (node (lf 12282159239) (lf 103916399583387) (lf 15638257891) (lf 128652524994576)) (node (lf 2214830097) (lf 15638012041) (lf 1666395641519816754) (lf 15369420854)) (node (lf 3959791659) (lf 132506252353741) (lf 3178789) (lf 131957099724906))) (node (node (lf 9731956871) (lf 12685058197) (lf 123709890977949) (lf 3539307)) (node (lf 32437539397643) (lf 11658617006051033448476) (lf 136904835915945) (lf 128653061865496)) (node (lf 1008894837687255184) (lf 1053955576194228362) (lf 16443662517) (lf 136351925076026)) (node (lf 7315267629) (lf 14698569875) (lf 3309875) (lf 7315267629)))) (node (node (node (lf 11208302727) (lf 925745) (lf 1843413) (lf 3547567)) (node (lf 12013707411) (lf 3825655849) (lf 12987084341976316379168) (lf 3252619)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 13429734148748914294828) (lf 12215148598)) (node (lf 1876149) (lf 43435743043599) (lf 16376365244) (lf 14630559834))) (node (node (lf 5033287691) (lf 32439284424723) (lf 1117015867118911640) (lf 3391835)) (node (lf 30238247673875) (lf 136901614182553) (lf 958565) (lf 3539327)) (node (lf 10805764239) (lf 13893165191) (lf 1974385) (lf 16107044899)) (node (lf 7046832169) (lf 62128917192783) (lf 3326211) (lf 15704342629))) (node (node (lf 112710479093899) (lf 8929061900174174208146) (lf 120960977551514) (lf 3424615)) (node (lf 1253401) (lf 103366643826842) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 53328528744465) (lf 58829979639883) (lf 133605898215603) (lf 133053121708086)) (node (lf 7181131819) (lf 123709085524113) (lf 3309861) (lf 136355548954736))) (node (node (lf 13892706439) (lf 31339772796967) (lf 15101305045) (lf 3285391)) (node (lf 50031738707979) (lf 12685058205) (lf 9150634525732254580904) (lf 10469269532)) (node (lf 417827) (lf 7315497035) (lf 2039929) (lf 827459)) (node (lf 12685025453) (lf 1744981) (lf 3473719) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8e1df84910749 0x1f961898319099d 0x151a3f3c3510659 0x1ad432d47e9843e) (w 0x1fb635285ea8fd7 0x1fbe3d884e30f71 0x18723f8c6b50c25 0x1a94351461d8b96)) (q (w 0x1a0a3fac6170fe7 0x151c3fbc6a30d4a 0x1fee11583108ff3 0xcb23fec351087d) (w 0x1ad42f347ff885a 0x1a8c352864a9003 0x200e27185828d47 0x17362e686b30b4d))) (q (q (w 0x1922402c6b50d41 0x1ad435948078d6a 0x202e2d386491013 0x1fac350480d893a) (w 0x180e35a8602901f 0x20463e883c90da9 0x63431386470bbd 0x171c3304813863e)) (q (w 0xa4240bc4d5102b 0x20243504819838a 0x179a40dc5a71013 0x20142fc45e78fe2) (w 0x207614c8290900b 0x1f9a40fc3f508b5 0x1ad434047e7870a 0xcb2411c6b31043)))) (q (q (q (w 0x159a1e8c3cd07a2 0x1a7c33d4825814e 0x83a28ec51d0bb6 0x1fe440148278356) (w 0x1fe6271822b0792 0x1c5a414c21f0621 0x169a415c7a708d2 0xbb438b46bd8d7a)) (q (w 0x20be0d18296905b 0x8423f4c4e30fd1 0x192424e483183be 0x61c12c80109067) (w 0x175c35685f2906b 0x5322f9c18d048e 0xa8c140483781b6 0x20ee00f80389073))) (q (q (w 0x96a32dc8210cb5 0x180c309483d84da 0x129c20387e6907f 0xb7a420c45f08ba) (w 0x32c0a3484385fa 0x211e065814a908b 0x193a424c16d1089 0x213630d884b8ca2)) (q (w 0x18e231bc6870c6d 0x17be2f786398ca2 0x18f2427c5c50bf9 0x2146324863d8d6a) (w 0x18122e4c5c90c15 0x172432048538d62 0x21562d987688b93 0x4242bc5b30f39))))) (q (q (q (q (w 0x1cc4008472d8e5a 0x1c8e39180108e63 0x171435cc6b90b4d 0x120c1e584a690b3) (w 0x216e21c8433065a 0x2176241847f0659 0x217e23d836708bd 0x1e2a3ffc4230ffd)) (q (w 0x2102430c72d00fa 0x171c2f6486388ea 0x219e30c821310cb 0x131426383030b39) (w 0x1e32434c19d033e 0xcb2435c73100fa 0x1cd4008486d8796 0x123c3d04735865a))) (q (q (w 0x1ad42fc486f8f5e 0x21c63fa85868bf3 0xa14439c5f90c25 0x1314263859a90eb) (w 0x129c22d87e710ef 0x172c34547e788ea 0x1c7c00848798a8e 0x17b434386ba90f7)) (q (w 0x21f610985ed8b4e 0xcb243fc5cb0be1 0xa8c3dc488188f6 0xa42442c7531107) (w 0x1f40a4488781d6 0x188418f4889822a 0x1314263859c9117 0x6342e085e0911b)))) (q (q (q (w 0x178606181468b83 0x131c2b1488f8222 0xb92449c4c11123 0x123c3964895809e) (w 0x213418748978e62 0x226e08c814c9133 0x22760c18187052d 0x46408a81110e59)) (q (w 0x147628e818c913f 0x158a450c8530bf5 0x219c18748a38ae2 0x229e0898146914b) (w 0x1924454c6b50c61 0x18fe358863e9157 0x22b62d985ad0f71 0x116a3f6c7ed0bf9))) (q (q (w 0x1fc435948af86e6 0x1c4a3f8c5a7061e 0x1dd2458c76f05da 0x151a459c71905da) (w 0x2274008465b8cb6 0x1cae3958010913b 0x158245ac4ab0f65 0x6da45bc4c1098e)) (q (w 0x131c2ca41b78306 0x94c14848b98986 0x171c34248bb818a 0x19b635a866c917b) (w 0xc4245fc1df059d 0x219c18848c1843a 0x1182461c5a5043a 0x1a42462c35907d2)))))) (q (q (q (q (q (w 0x232630388c78d4a 0x51a346c6b50d19 0x232e06586b582ca 0x1b3a466c1cb0461) (w 0x1e2c03d81ab1186 0x233e0338491091e 0x1e8a468c07f0021 0x230a469c7510356)) (q (w 0x1a842c548c38356 0x9b413982de91ab 0x2366309830c91af 0x236e186883f0599) (w 0x77c10a87ed0501 0x124c3ce47ed8482 0x1ab42da48dd8f1a 0x63400185d711bf))) (q (q (w 0x238e0ec81e111c3 0x1b22472c56b0b0d 0x1b3a473c76500f6 0x23a608c889f00ee) (w 0x1a3a475c07f10d5 0x201414048ed8d62 0x23be0ef8214900b 0xc3a478c2a30fb5)) (q (w 0xa32479c2110bce 0xa47ac1a3046a 0x19722dac5b70b6a 0x228414345b790a6) (w 0x23e6089873091ef 0x181447dc6b10bd1 0xa8415186fc91fb 0x20fe41f82ce91ff)))) (q (q (q (w 0x77c3bb4901861a 0x1edc24887989207 0x1d4c248874e920b 0x1ee4248879a920f) (w 0x242e08c845c9213 0x237424784910f15 0x243612082d091bb 0x1832487c1ab0429)) (q (w 0x2f40a645cb8b96 0x24460d584d48c1b 0x12d60c484c10969 0x17fa489c07f0295) (w 0xb943b449158b8e 0x1cc248bc2350482 0xa8c188491981b2 0x247611085469237))) (q (q (w 0x162a48fc5a50792 0x2084318492189c6 0x171e2e386188c63 0x236a410c5690b35) (w 0x1a1246dc5a505da 0xb9c2cf45c78b8e 0x228414046858ad2 0x248e12088da9143)) (q (w 0x2202492c2410ab5 0x249e22d888188f2 0x44c23080a5028d 0x24ae207857c9253) (w 0xc34496c8730505 0x1fb60d587ec925f 0x2082347c8fb0d1d 0x24c62aa88fb8a32))))) (q (q (q (q (w 0x24ce23185690b3d 0x19ca49ac11b08b9 0x1a1e30486738d0e 0x24de2d082790b35) (w 0x135414089150cc1 0x166c13c857c8cc3 0x16dc48649158b42 0x904166493989aa)) (q (w 0x24f60ef850c9277 0x17ec49fc6b10cdd 0x1cc4248872a9283 0xb3c343850a9287) (w 0xb9c30282ce8d0f 0x14642d046058b86 0x1a443528670928b 0x251e2aa85090d23))) (q (q (w 0x23424a4c5cb0595 0x1c7e38f890700fa 0x23463b284910ed1 0x1fc435848f10c1) (w 0xa02430c8dd0732 0x123c3b4494b8356 0x44c088894d8ece 0x1ec424787a2929f)) (q (w 0x1ecc24787a492a3 0x255620985a092a7 0x255e3d884910f25 0x1fea4acc2a31211) (w 0x87436c47fb8b4a 0x1694490495b843e 0xcdc20f832c92bb 0xe7426a4337883a)))) (q (q (q (w 0x1714337865f0a1e 0x8542f485eb0b86 0x11821cec4ab03be 0x1a9432f45c387ea) (w 0x197e40c81b68b8b 0x522337c4730659 0xb420e481980a6 0x1034196495f8052)) (q (w 0x258e1c5835112c3 0x2596012802d0765 0x5324b3c68f0ab5 0x103c19649698226) (w 0x107c212832c92d7 0x25be0ff830292db 0x129a4b8c33f0839 0x10dc196497382d2))) (q (q (w 0x25de0ca82c492eb 0xcb2407c80f09a1 0x11c433749798812 0x19be1b383b288e3) (w 0x1432498c9310a11 0xf3c436497b8ce6 0x17c643c85f0879f 0xa5a436c1c5036d)) (q (w 0x1b8c00848798cbe 0x1e4424987a08dc7 0xc46f862092fb 0xcc0188621863e) (w 0x38c07280b3015e 0x196c268403182a2 0x1eaa019c4e30356 0xca071c79b0926))))))) (q (q (q (q (q (q (w 0x63c00840338b4a 0x1cb4249872a81cb 0x196e1ee832c831f 0x1d3a46fc0730291) (w 0x1bb24bfc7510926 0x158a4c0c6eb0926 0x95414b49838952 0x261e12a82e4930b)) (q (w 0x129a4c4c2170aa1 0xb9c2d0498b86a2 0x263e207859a931b 0x152e1eb854b065a) (w 0x256c29a821d0d99 0x110c22481269323 0x16942a2850d010e 0x264e0b78148810f))) (q (q (w 0x1304259499580e6 0x1e5424887b28967 0x226644c8498932f 0x166a4ccc3c90939) (w 0xfd422e499b8aba 0x1a263288688933b 0x267e23d836d08bd 0x167a4d0c4130ac1)) (q (w 0xd3c20e49a388ea 0xa0c4398310934b 0xe2c1c9808890e7 0x11841c3845c934f) (w 0x26ae12a85669353 0x1f7a126c24d0521 0x16cc2d687b5084e 0x169c4048586935b)))) (q (q (q (w 0x26be40584989013 0x11344d8c63f0d6d 0xd8431049b38b4e 0x80c2cd435b86b6) (w 0x116c02a837686c3 0x15742be49b588ba 0x21c418649b784e2 0x10cc19648718b5a)) (q (w 0x10c44ba49b98872 0x196e1eb865a8863 0x23c045801d0071 0x22e19e841c8073) (w 0x193a19ec16b0295 0x9542b1464f8d12 0x25d608381488d13 0x17f24ddc2350ac9))) (q (q (w 0x50a2fec28310b2 0xe920a1c07302d6 0x26ea42cc49d1156 0xeec24e49bb8ad2) (w 0x1ade35b85a6937b 0x26fe0d882b90529 0x532314c629063d 0x53c0a349c180fa)) (q (w 0x1acc40384969387 0x201e0f388348d67 0xb444e2c5cb0d7d 0x187c30049c78b4e) (w 0x187e0b089ae8c03 0x2726016802b0529 0x200a4e5c3bf0a89 0xa40db481b9036))))) (q (q (q (q (w 0x169a4e6c28f0522 0x138c26748239046 0x27460e58294939f 0x166a312c625063d) (w 0x11cc22d49d38ae2 0x72427e49d586da 0x1074067843e93af 0x189e313831e93b3)) (q (w 0x1902359c6b30b4d 0x27142d346418ca2 0x11fc2cd4651859a 0x126a4edc575138b) (w 0x26c4227480b9016 0x166a4d8c0fb0b4e 0x1340a549dd90ba 0x120c19649df828e))) (q (q (w 0x278e150831093c3 0x12ca41dc1c71075 0x61c12f44b38312 0x15f6263857c84bf) (w 0x97225bc189096d 0x6140f4425d830e 0x7ae0c281ea83d3 0x7b212dc18704b5)) (q (w 0x131429741ed830a 0x13f626184fc8a5f 0x13fa280c4c30a01 0x61c41e44ff8986) (w 0x24ae263892a907b 0x26b24dbc4c7136d 0x16a440149ad8b62 0x13c625d84f09007)))) (q (q (q (w 0x13ca1b2c31506c9 0x12ec27a44f38976 0x15be25f856e89eb 0x91a124c17f0491) (w 0x12f428f424782fe 0x6be0bd81ae8a3f 0x12ba19ac3130669 0x60425644af8302)) (q (w 0x26fe06689be895b 0x17ca4ccc5af1331 0x16b43fc45f382fe 0x238e0be88e28ff3) (w 0x152a1adc31506b5 0x16cc44c454b8942 0x216624888589133 0xa419c5ad1065))) (q (q (w 0x16fc00145bd8b7a 0x16e62dc80028b7f 0x632001c5bb0005 0x17640c645bb8bae) (w 0x17662ed818c8baf 0x6322edc5dd0319 0x17940fd418d8bbe 0xc7e311831e83f7)) (q (w 0x169a1a6c62d0699 0x1aec2d345dd8d7e 0x175635885d48b4f 0x17420fdc6b103f5) (w 0x1ab432a45d18d4a 0x16e635785b88bbf 0xc7a2ebc6af0bad 0x1a7c2ec431f8d5e)))))) (q (q (q (q (q (w 0x179634f86248bb3 0x176a001c67f0005 0x191c2de45db8cfe 0x188e32386268b7b) (w 0x422dfc6110b7d 0x64c00841838306 0x6260c480108327 0x420bcc1790021)) (q (w 0x61c0084185830a 0x6460c88010830f 0x42308c7270021 0x1ce400846258e66) (w 0x18b63a280108c4f 0x42323c7410021 0x1d2400846558e02 0x1a7e39e80108cff))) (q (q (w 0x682008c6c50021 0x340d040098012 0x3e00781a0801b 0x12b20d0c319095d) (w 0x12e40d044ad8632 0x12b625c84ac8343 0x26da257c4c1096d 0x16a43f4440b8816)) (q (w 0xf761ee854a896f 0x6da25bc3b5096d 0x9414b401f803e 0x3400481868a97) (w 0x1ab6176830c8d4b 0x204a357c35f1365 0x7aa275c4e909d6 0x29443c46b180a6)))) (q (q (q (w 0x7f40f546bb800e 0x2a435fc2e505be 0x173430946c58016 0x1c9e2e385448e03) (w 0xa52399c4190521 0x10244d047398346 0x1d0611585448e7b 0x1d162cf82030a5d)) (q (w 0x41416f4749938a 0x35c06881888fd3 0x26ce25485669343 0x4d404d82770171) (w 0x196204dc1470262 0x129a2dfc1a10b7e 0x26de24283d902e6 0xc3a4e2c04f03d5))) (q (q (w 0x6fc2e047278e4e 0x279e380831093cb 0xc443fac7f50b15 0x8d41f4856493d3) (w 0xb7429686b093d7 0x47a4f6c5a105be 0xfa44d949ef800e 0x8d44c149b3846a)) (q (w 0x27c606882909307 0x8d440e49f384ae 0x27d60e1828e903b 0x27de07883e908b9) (w 0x10724fcc38508b5 0xd0420e49fb87f2 0xd6e1f7835a93fb 0x167a4ffc7010619))))) (q (q (q (q (w 0x15a42aa4a0185fa 0x19a631186689407 0x13c62eb866709e1 0x211a2ebc0770295) (w 0x35c0a5466782da 0x281628c85a2908f 0x15e43a2c7450b35 0x28262bc859a940f)) (q (w 0x282e18885c70a8d 0x15f235dc0ab0d75 0x22f425b4a0d84f2 0x4d404e80b8941f) (w 0x9c20e409d8272 0x166c50685a08173 0x28460ad8898941b 0x1aca509c5330965))) (q (q (w 0x122c19646b3877e 0x170433e44898912 0x263e206898e942b 0x5841864a17941a) (w 0x286e06581449433 0x287620783f30ac1 0x158a50fc3b51311 0x14c44da4a218aee)) (q (w 0x2896158818c9447 0x188a513c38906ed 0x19142374a298776 0x3744fe446f8bca) (w 0x27f62e0866a8c8b 0xc34515c84d0931 0x28be08c8146945b 0x28c608e837508bd)))) (q (q (q (w 0x28ce2b2859705bd 0x972508c2ed1421 0xb9451ac2e104de 0x28e611a8282946f) (w 0xb8251dc83505c9 0xc4251ec1e70216 0x29c1484a3f8c26 0x290e32d84a69483)) (q (w 0x682522c0ab0d89 0x107c5214a478bbe 0x292e212885c9493 0x2472526c5291229) (w 0x954147491d8786 0x2024342830c949f 0x294e2e0869c94a3 0x126a52ac3bf1015))) (q (q (w 0x14a42cd4a5782b6 0xfa41ac893094b3 0x97a498c45d08be 0x296e14b829504da) (w 0x295a52ec0d7036a 0x295e1df86bd1096 0xcb252fc463135d 0x7a2530c42b0842)) (q (w 0x10d41964a6380a6 0xadc2ca4435887a 0xbe42cf443d8af6 0xb5c28b4a658af6) (w 0xdb44cf85230b42 0xb84053825c94cf 0x14dc25a4a6985ba 0x1552536ca6714d7)))))))) (q (q (q (q (q (q (q (w 0xa5a537c6b9118e 0x29ce06a8a7184a6 0x149453ac3010b41 0xd6e1f5835a94ef) (w 0x159a53cc0f1028d 0x8b42a843fb87f6 0x29f628c859c94f7 0x29fe1c8838908b5)) (q (w 0x2982540c47b13a5 0xcb2541c3f514fe 0x95416f4a858716 0x29845418a80950f) (w 0x167417e848c9503 0x1672541c57113a6 0x14a44e94a898a56 0x208c2a34a8b865a))) (q (q (w 0x2a3e12a89cc951b 0x2a4603d81670291 0x5220e6c1cd09f9 0x9942b74a9380f6) (w 0xcb254ac5550ab6 0x28241964a07940e 0x148c5064a099102 0x3540454a97865a)) (q (w 0x1a8e35184989533 0x123218fc31f0c55 0x8a42e0462b8646 0x9842f94225844a) (w 0x17ce1c3896084c3 0x2a6e12a865f1309 0x25e254ec25905c9 0x188c34d4979870e)))) (q (q (q (w 0x2a7e20383fc8d37 0x2a8605480a10115 0x2a8e19385291419 0xcb234dc69b1529) (w 0xaec2ca4aa5871a 0xc9c2974aa789ee 0x2aae32785469553 0x51a556c3c91332)) (q (w 0x17241674aaf81a2 0x2a5e42e8a968b93 0x2982558c235051d 0x258c2cd4ab38a52) (w 0x129c21b885c956b 0x2ae6294896c956f 0xb3a33ac6390ce9 0xf2c2184abb8b96))) (q (q (w 0x2afe555849c957b 0x52a560c0c90295 0x3ec2274ac380f6 0x2b1e06c814c958b) (w 0x1182564c10110f5 0xeb61fb841d075a 0x2b22565c2b30ec1 0x79c1724ac98206)) (q (w 0x2b3e069814c959b 0x16ea516c2b31459 0xcb2568c2190436 0x2842569c4850902) (w 0xaac1864ad588d2 0x86c0c64ad785d2 0x3443d4ad98432 0xb8256dc757001e))))) (q (q (q (q (w 0xe244b6410f821e 0x2b6e0048ada95bb 0x53256fc2fd05c1 0x167a570c1130186) (w 0x5a40a44ae384de 0x21442264ae5820a 0x44443d48518932 0x22ac1d34ae7822a)) (q (w 0x2b6e3ab8ada95d3 0x27a610f84e313d1 0x23c0e983570071 0x9442b985628073) (w 0x221421786ee84a3 0x73c01d43578542 0xb9c187403b81da 0x1a5c41085548ae7))) (q (q (w 0x172c17382ce9043 0x280a410c8210b42 0xb9c338859f118e 0xeca343c6870a16) (w 0x1172501c33f00f2 0x23b44984aeb9102 0x9c412e4aed927e 0x17662ec862e95df)) (q (w 0x1682317c38d1041 0x8c0c345738ae6 0x18142d04af18146 0x21fc10846058bd2) (w 0x17c62f8821295e7 0x230a57ac5690b39 0x14e43d94af78542 0x2bee1c283e495f3)))) (q (q (q (w 0x2bf620e834f15d5 0xc3a4b4c0d312d1 0xa844974aff907e 0xa84439492f8b4a) (w 0x2c0643a831090e7 0x2462581ca9f12e1 0x52c0a4894f022a 0x28c0c349198ed2)) (q (w 0x117c2048a84960b 0x9c412d4b0788c2 0xa42584c5670ac2 0xfe441242bd857a) (w 0x2c2e2b387b6904b 0xbb415088750619 0x45c4a148758b4a 0x25a40a5814901b2))) (q (q (w 0x34c4534b0d91ba 0x2c3e1a78342914f 0x2c4e1fb8b11883a 0x1edc58ac3f50acd) (w 0x159a58bc2350482 0x2c661fa856104e2 0xfd458c825b0acd 0x8d414c88da9637)) (q (w 0x10fa46dc297052a 0x103c2c8833b01d6 0x97c1fa8561083a 0x2c7606c8297052a) (w 0x250a439c5a510e5 0x2c7e46e81170226 0xb8411a82e7125d 0x9b458e492f85ca)))))) (q (q (q (q (q (w 0x5da58ec297052a 0x159c3d44b2181d6 0x2c961508b009647 0x2c9e06c80d30e59) (w 0x2182594c53b11b9 0x10bc3d54b2b8152 0x2cb615082a30dda 0x40c3b388750e15)) (q (w 0x32c593889f0dda 0x233c0a58149017a 0x1b3c20d8ac2919f 0x2b0e19f88cf02c6) (w 0x233c593c1610dd9 0x1072467c0d90196 0x233c0a581471656 0x23740d58b2d1586))) (q (q (w 0x233e59489510f3a 0x1fc561c0a710f1 0x36c0a5814710c2 0xb3a595cb2911ba) (w 0x233c3a84b2d91fa 0x77c3d948cf9656 0x21d60a988749657 0x1d4c08181ab0e1a)) (q (w 0x32c06d87310dde 0x52448c80bd01b2 0x233c24788610296 0x1d4a48ccb2912a2) (w 0x84c0d181ab052e 0xbb418786131002 0x1b44386821d02ae 0x1ec4a78101014e)))) (q (q (q (w 0x34c0a5814700ce 0x169459489511232 0x233e467848f11ba 0x24661768157061d) (w 0x25c21abc3570ea5 0x5743fd4b29880e 0x23e608b88f8965f 0xe6455788eb0291)) (q (w 0x211e03f884691d7 0x23ae46788eb11f2 0xb941b88b2b0ed1 0x200410881d508c2) (w 0xa840ae83110c26 0x30c05180a50dde 0x1d4c46785a5028e 0x1fc435806711d6))) (q (q (w 0x1ec368821d0732 0x2cae254850e90d7 0x1ec2435c86b0291 0x23ac3a981ab0a76) (w 0x31c43a86ee9663 0x1c3403f814b017a 0x46408388f90ed2 0x2cc44758753119e)) (q (w 0x7742de486b90d6 0x172c18582cf15b2 0x199411f82370c3a 0x6ac2d284d50cc2) (w 0x2c5c45082cc846f 0x255c0d582370952 0x1074197834106ae 0x241c39787ad0efa))))) (q (q (q (q (w 0xa5c483423f8026 0x180c16682350482 0x2464330c9050c26 0x1b4420e821d07ea) (w 0x1dc012802705da 0x2c7c0a087690e1a 0x16940788119020e 0x241448b887290eb)) (q (w 0x1b442e1821d02ba 0x250c0398051009e 0x32c06989070dde 0x51c05e80db01b2) (w 0x233c4358b0d10ea 0x90447b890c90d7 0x2286069814690eb 0x19540ef82ed11e5))) (q (q (w 0x23ae08c81070e46 0x36c3718af70e3d 0x58c47581470196 0x1694008869f0c4e) (w 0x1f4033886b119e 0x2644494807f00f6 0x1ec29c853b075e 0x23ae4358491119e)) (q (w 0x8d412082e50ec9 0x26442e18873120a 0x1cc028804f02c2 0x32c395871f0dd6) (w 0x51c05e802301b6 0x21ac24888eb114e 0xfd4330471f919e 0xbb44c8841d061e)))) (q (q (q (w 0x1dc012802702b6 0x50458f87650e12 0x1c7c0788119020e 0x124446785a511d6) (w 0x34c371414190d6 0xd0411b89568cc3 0x2c6c20e84a9065e 0x4c491890507ea)) (q (w 0x52a11bc2ed120e 0xcbc26a471f8282 0x21ce08b814890d7 0x2c6c0ef88750c59) (w 0x3c408c81ab0e46 0x14ec0a4869f0c4e 0x21cc43d81890a72 0x2c3406c80db017a))) (q (q (w 0x1c7e0a088cf0e3e 0x1c7c08980d30289 0x24e20a0c8cf0282 0x1a7c38fc1df0956) (w 0x156a43ac1ab0a72 0x181c20e88c707d2 0x12ac43a890d065e 0x14ec34f862703be)) (q (w 0x227443d82410a72 0x1c8c44e8b1b0c5a 0x46408b81130312 0x6ac38f487581e2) (w 0x71412f82908e3f 0x233e52d81b7032e 0x1c7c1978a9f0839 0x1e944a888cf0ea2))))))) (q (q (q (q (q (q (w 0x3c42a985390a76 0x225c08a848f0ece 0x23ae0a0813b10ea 0x1b3c1108605041d) (w 0xd44196838d079a 0x10741d983f312c6 0x21bc0a0813b01e2 0xbb4167460583be)) (q (w 0x87c10748f783be 0x23dc3048865122f 0x1e9c4a881df0356 0x14e429a853b0f4a) (w 0x40c385848f01e2 0x4ec43a848f0ece 0x236a491c1150282 0x4ec07888db829e))) (q (q (w 0x23dc2db84d29253 0x3c40a089290346 0x15c420b856089a7 0xcbc26984e30f56) (w 0x134e24789510f4e 0xcb414b838d1335 0x18144b183510346 0x134c50e841d0766)) (q (w 0x14ec3d284b30f4e 0x248c3a885390a6a 0x1c2c3b388eb0f52 0x154081886f091e) (w 0x4ec43a8897022a 0x221c3fe44d38282 0xe342cd89d30aba 0xfcc4b18351065a)))) (q (q (q (w 0x50409d841d0766 0x15c440187b88b6f 0x1ed420b85610ad2 0x132428184b30b6e) (w 0x8d416886070fe6 0x233c43c80f103be 0x1da4264805510de 0x21d444b811509a6)) (q (w 0x16122dbc1410276 0x15c43dc88830fde 0x1edc2d285630ad2 0x1fcc1688235121a) (w 0x83c2f485eb10a6 0x12cc2db87530356 0x1da4078850303be 0x4ec43a8897022a))) (q (q (w 0x134c3da821f0282 0x134e2698af90992 0x16de0d681a711c1 0x14ec4a8853509a5) (w 0x134e0a0813b10ea 0x140c38f84b31615 0x3c43a98af912a2 0x4ec20e832f10f2)) (q (w 0x14e43d245eb8282 0x12cc5914605891e 0x1d4430285030e3e 0x107419785eb091e) (w 0x29c054895110f2 0x21d42698aa1129e 0x134e0a0813b01e2 0x15a42b887f90f55))))) (q (q (q (q (w 0x4a409586cf0b3e 0x1d422f5c48f02ce 0x15a4151856304aa 0x10bc3d587f913d2) (w 0x53c2d2808302ee 0x1232041c48f0282 0x18162cf859d0722 0x27a238fc56305aa)) (q (w 0x5ac37687f98566 0x53c2d280830d9e 0x15c43d5848f0282 0x25442f5811f0e3e) (w 0x14d429d84b30f4e 0x1c00283fd0a72 0x4ec26989711652 0x1dd2041c48f0282))) (q (q (w 0x17ae0ef85050aaa 0x1d7c16788c90aa9 0x83c0d584cb0e96 0xcd4235831e90df) (w 0x6ac42584d5093e 0x1d8c3a587050d2a 0x21bc0ef85050bd6 0x12ec2d28865102a)) (q (w 0x1dd42558554863f 0x1a4c2f582cf066b 0x1514272831f0c12 0xc7e11085a5123e) (w 0xb3c10781ab0e95 0xcd224fc5cb10fe 0x1a04346849f03be 0xc7e110831f0d16)))) (q (q (q (w 0x90416688c90ab1 0xcd63ad87710fb2 0x9042aa88c90599 0x1b6c36486c70956) (w 0x97c1488335063e 0xb9c13c85690b22 0xe342d0859b122a 0x21dc196837b079a)) (q (w 0xc7e1da85390732 0xc7a19ac2210d91 0x4c00380f1029e 0x41c08c83e91652) (w 0xecc1a8845707ea 0xcfc4b8808308b2 0xc7e0a0813b09a6 0x231c3ac82410ab1))) (q (q (w 0xb3c12f86070522 0xb9c2b482790b22 0xe342d0859b122a 0x1dbc3e7832d03be) (w 0x3c418f87bd0fa6 0x4641f48b29000e 0x14ec29c845707ea 0x20c22c83b306a2)) (q (w 0x4ec269833f12e2 0x12ac31742798282 0x1f743b9832d03be 0x9e43e287d70fa2) (w 0x14d429d83b306a2 0xfd422c84570a72 0x2ca407880830232 0x134c19f897107d2)))))) (q (q (q (q (q (w 0x1ee2041c1410276 0x1bbc2cf85710ff2 0x594094812b07fa 0x5040a785a5020e) (w 0xd4455288208257 0x115c3db83b30956 0x4ac08f83f508b2 0x14078876903be)) (q (w 0x25c41f48b29000e 0x1ed429c87b3067e 0x1ebc29d87b10a6a 0x20c26981410276) (w 0xde41c385728257 0x150c1da85190766 0x1a9c30e88bd0a8e 0x1ee43f788030d56))) (q (q (w 0x169438f85690ae2 0x87c3d88141029e 0x4641fe81050232 0x14ec25987b50256) (w 0x25c404185390a6a 0x14003833f1652 0x20e0a0813b09a6 0x1f32095c5a51601)) (q (w 0x87c59242799172 0x1064230431f8356 0x21ec24fc373079b 0x1d440a680d301b2) (w 0x20c41b8753091e 0x1416476855889a7 0x127a019c2210065 0x21fc10745738106)))) (q (q (q (w 0x1b4424786ce8bd7 0x134c05e831e8c0f 0x18260a085a5029e 0x1824377848f0dd9) (w 0x1b8a2b9c0cb0ae6 0x32c06c8573063e 0x53c2d280bd01a6 0xa0218fc4d30282)) (q (w 0xc7c0a644d38482 0x14ec3de431f8106 0x14ec24f86268ae7 0x20c0a6896901b2) (w 0x87c4f14609863e 0x1d4c24787508c5f 0x182429d89508d2b 0x123c3d3431f863e))) (q (q (w 0x179c10746098f6a 0x1edc24787a88bcf 0xc6425c88e08d57 0xc7c29a86088ff3) (w 0x14d424f864690df 0x20c18f80d301b2 0x20e041814d10de 0xc7e3c884910f5d)) (q (w 0x90448283f5047d 0xc3c3098603059a 0x5040a785a505da 0x4643b48b1f01e2) (w 0x9f446e81070e1a 0x8fe041814d043e 0x127e29985310965 0x6ac1ce8b1b1209))))) (q (q (q (q (w 0x14cc4cb89570966 0x1e343b488dd0a62 0x237408c806b04fa 0xa84480486f8f1a) (w 0x1b440b586ef05da 0x5040a785a510de 0x1c3408c876901e2 0x265a437c8dd020e)) (q (w 0x21bc43ac1df0a62 0x4643b4823f0f6a 0x8fe04188dd029a 0x237408c88750ed1) (w 0x143c49f865c90df 0x12ac1d183a109aa 0x257c1fa8905073a 0x2c741cec8dd0346))) (q (q (w 0x255c29889970966 0x1da40a0886f0a66 0x237458f81190f1a 0xe8e46d81408743) (w 0x197613782710b3d 0x27a4484486f84be 0x5040a785a5056e 0x149c2cd48758532)) (q (w 0x241628a610b22 0x21bc14880eb10ea 0x6c43da831f0282 0x6d44af83f512ae) (w 0x149e46e87690746 0x149c4cb81df0739 0x6d44af895708ae 0x8fc48383a10746)))) (q (q (q (w 0x3c43b4878d0e1a 0x5340838119163e 0x168211fc08311ba 0x7a60f4851103fa) (w 0x21d4148840b15c5 0x1494291800914c2 0x6c418f81e90a2e 0x12d429e879712ae)) (q (w 0xe8c0da895f07ea 0x7a646e84910eca 0x12ac34385191041 0x7a4298899703be) (w 0x116422b83f5120a 0x6d44af895707d2 0x45c58f80f10746 0x124438481190eca))) (q (q (w 0x23740a68107047e 0x20144ae41e98106 0x8da1cec90912b2 0x1e3c0a0814f12b2) (w 0x41c38487290ef2 0x8fc248876501e2 0x7a448388dd0232 0xe86041814d163e)) (q (w 0x5040a782a1046d 0x10bc375890711ba 0x1d9438481e90742 0x12443c787790e52) (w 0x2c7c08c8107047e 0x20c46e814d01e2 0x7a604188dd12d2 0x8d42b285690b0d))))))))) (q (q (q (q (q (q (q (q (w 0x169448489590506 0x20c06d8907017a 0x18043f98a6103d2 0x12a428786770ce2) (w 0x26a406d831f1636 0x265c0ef82c706b2 0x50409d846106ea 0x7a406980d91286)) (q (w 0x1bba11bc08311ba 0x298211fc6eb0922 0xe8e04183a1863e 0x14641738af50b0d) (w 0x214c350850d0596 0x17fc2fd85f90ce6 0xe8c48489590506 0x77c11b89050482))) (q (q (w 0x36c48380bd0b4a 0xdd44cb83591352 0x250c0a0813b08c2 0x23740f480d301b2) (w 0x136425942378106 0x8dc49788d086eb 0x23740a7846100ae 0x241c0a0813b017a)) (q (w 0x34c06c894301b6 0x20c0f480cb047e 0x1e5a041c1e90832 0x156a0f4c7b50922) (w 0x24fc476850f118a 0x8de255890f0bd2 0x8fe20e8027161d 0xe8e467802514b5)))) (q (q (q (w 0x265c298839d03d1 0x6ac03389590fda 0xe8c483824112ae 0x8fc1fa890507ee) (w 0x23740418141027e 0x77c11b439d91a2 0x29844cf8997046f 0xe8c4838241073a)) (q (w 0xc7c09e806711a2 0xfd448283f712ae 0x20c0a0813f047e 0x1244368439d91ba) (w 0x1dc1878991043a 0x14430a82e71286 0x14a422f8aed0b42 0x4f40a785a508f6))) (q (q (w 0xb8225ac14111ba 0x12ac25a45278b2e 0xe844cf89970a7a 0x24141fb8957027a) (w 0x50409f823f07ea 0x14f21d0c8dd0106 0x4f44cf847b1546 0x50409f823f07ea)) (q (w 0x12d61d088dd0106 0x1ffc22f847d02ed 0x1403b83770d0f 0xc7c0a08083027a) (w 0x16723c7c4b511ba 0xb8416f85110816 0x15ac2b688128a23 0x69c25e81f30706))))) (q (q (q (q (w 0x1f942a185470ab2 0x1a3445e82350426 0x186417288010fd6 0xc3c0be81d50c26) (w 0x1444173821f11e6 0x16940f484e30a7a 0x255c09e8067029e 0xe741fa890507d2)) (q (w 0xcb41a283a11212 0x8fc1f8831f096a 0x504041813f11ba 0x11f43ff817683d3) (w 0x1cc028868683e7 0xfdc09e878f1286 0xc7c25a81e90a62 0x20c09f88dd047e))) (q (q (w 0xce457541e98282 0x11ec0f94339883a 0x14422f8073063e 0x50404188dd027a) (w 0x28342c6859a83e7 0xcb4440845f0712 0x9425784df06a6 0xfdc4a18537004e)) (q (w 0x7cc19c83f507e2 0x4f446e831f03d2 0x7a60a08083027e 0x6ac12089670425) (w 0x1b142558695129a 0x2ac11086ab10f2 0x181c4a9895107f2 0x1ec033860910c2)))) (q (q (q (w 0xfa429d853500fe 0x4fc0f483b1083a 0x8da0f9c1410106 0xb9439142378482) (w 0x21ec34f8627046e 0x18b444e8187030a 0xebc0f985c3075a 0x4f403385390a76)) (q (w 0x1fc03e8141027e 0x117a041c08303d2 0x2ac209fc10708fa 0x172c10782cb0346) (w 0x35c582414190fe 0x158a0f4c295051e 0x6ac3d841f38966 0xc7e29685a0846f))) (q (q (w 0x76402d851b03f5 0x12ac3d241fb85ea 0x16402d88e085eb 0x3d4057812480b3) (w 0x3d6255855680b7 0x96a1cec5710d11 0xe1c137851705a6 0xe1e291859b0b3a)) (q (w 0x167422a82d30a2d 0xe1c53042d38b36 0x15c42b185610156 0x2a0c21482c08743) (w 0x131413c825b05a6 0x28741d0819f0332 0x158405583870afe 0x20a13cc5710ac6)))))) (q (q (q (q (q (w 0xf0c2a342d3884e 0xe862f68214870f 0x1d4a1d7c1ab10f9 0x2ba424e4237846e) (w 0x117a22ac5af077e 0x158225ac36d08e6 0x4140a3460787ea 0x1a1e0e585948c13)) (q (w 0x18b2346c9490bb9 0x1a563e4800d0012 0x1782355c11905c9 0x10241fe45e18226) (w 0x4440a646c588ae 0x3ac0a5478f8186 0x1a8e35185868fcb 0x1fb614b80a7155d))) (q (q (w 0x175a402c27305b9 0xbec534482182d6 0x21864aa857c90a7 0x118c437c3f708b9) (w 0x2016136880490eb 0x21f61e083c90f2d 0x1cc2441c8610b39 0x221e3b481150222)) (q (w 0x8fa44bc16d0295 0x3243f248c58c8a 0xa5c01287e49193 0x14c08882d9030a) (w 0x10ac01d42d98192 0x11a4382403b805e 0x22a41d347e58ed2 0xc6060803091a3)))) (q (q (q (w 0x228246dc35f074d 0xe3c09c48dd8202 0x2c42470c485094e 0x44445048eb87f2) (w 0x23de54f895e9143 0x240623089a906ed 0x2272482c0db1139 0x241e06d807300ee)) (q (w 0x532484c11905c1 0x2040a6490d804e 0x243606c890c921f 0x4540a4804f05c1) (w 0x52457882de923f 0x24a62b8859c9247 0x248a497c4ab0eb1 0xe44297491f923e))) (q (q (w 0x24e617c82dc9247 0x248e2ce89230b3d 0xf661ec83df0659 0x275a1efc4131509) (w 0xf924a1c59506a6 0xefc24d4949864e 0x253e2718542929b 0xbf40874951843e)) (q (w 0x16741ef85a0821f 0x254e23489ae87bf 0x25562a8853309fd 0x255e2bd82f90b39) (w 0x20c30fc5b30c3d 0x2acc2a84959892a 0x25a60ad89ae92cf 0xcb24cbc35f08a1))))) (q (q (q (q (w 0xbfc2cf499b87c2 0x7441a9850093c7 0x62c12345018b26 0x16f42f185f7035e) (w 0xb2c1678017012a 0x2004301820f0422 0x62e0ef830b0c26 0x180c108803d059d)) (q (w 0xc2c0c586131002 0x77c285418b83be 0x91e1fc8566835f 0x5842d982a113cd) (w 0x12ac40b85a68bc7 0x1fb606887ec8bef 0x157440bc0ab04bd 0xc9c1f34a0d84e2))) (q (q (w 0x28c12f4a698646 0x168a541c295051e 0x14be193847f0a5e 0x2272542c3211371) (w 0x20dc08a8aa58222 0xefc3a74ab181b6 0x11dc4204ae38eba 0x2ba6239896c9083)) (q (w 0x2bb606180c710f5 0xe5403183030b41 0x1b1605486c495e3 0x2bb24ebc4c313ad) (w 0x3c3524aed8192 0x208606388208d4b 0x25323fcc1810ff1 0x16a44a8494d8b5e)))) (q (q (q (w 0x28662d98a1892a3 0x250a52ec00714b9 0x8c46249439172 0x206e2d4881a918b) (w 0x28b2359c5af0d65 0x5ec2db4a2d8b56 0x13ae25d84ea8b6f 0x2532578c06515e1)) (q (w 0x11ec533494d8922 0x123e2478ad494cf 0x18ba22ac49108a9 0x1244359462f8b62) (w 0x1abe24986ae8d67 0x29b2516c1611459 0x16c44f44a6d88f6 0x2b561c98af093d3))) (q (q (w 0x2e2578c2ed0fe1 0x19c30640b98046 0x2bd625584d08c1b 0x5344f7c00513dd) (w 0x1b0c1e0870895ef 0x2c06137829095f3 0x6da585c0a704bd 0xa52586c25f000e)) (q (w 0x4045574b0f8046 0xa441388b0a962f 0x29045574271829a 0x40c0a44b0b81a2) (w 0x2c7e0648146963b 0x1e32279c9fd09e5 0x1f82591c6d10786 0x1f6a598c7d309c6))))))) (q (q (q (q (q (q (w 0x19fa599c7cf09c6 0x1f34004800d001e 0x29060688a40966b 0xb7a59bc35f0a1d) (w 0x33c1484b398142 0x2cf629585a09677 0x218629588611511 0x293a59fc48512d9)) (q (w 0x622547ca8f0386 0x1304004800d001e 0x2d0e12586a49683 0x345a2c00f0305) (w 0x1b6c1e18798968f 0x183e2ed860e9693 0x1625a5c4e30b09 0x49c09280af0162))) (q (q (w 0x2be535851680b3 0xa42093c25505b9 0x29ae12a8a4f0052 0xa40d88b430521) (w 0x102c362859e8053 0x10741a789608d8b 0x2d3617382dc92c3 0x248c4418aa90af9)) (q (w 0x2aa60128b0e8afb 0xa42587c25313e1 0x2d3e12982db0142 0xa4414a81b31685) (w 0xa0e120828296a3 0x2d4e15b82bb1681 0x170a5aac2f905bd 0x8425abc05300ae)))) (q (q (q (w 0x10940414b2d965a 0x20c379885d16b3 0x198606c866096b7 0x1bcc006800f0dc5) (w 0x15925aec6f30012 0xd842cf4b5f948a 0x3c004818486c3 0x34004872a96c3)) (q (w 0x1d3a5b1c791001e 0x155a5b2c7930356 0x1a4625581af0d22 0x1a3c1074b678482) (w 0x15c42ca468f8aae 0x1e341af879c96d3 0x6bc4a0828096d7 0x250612084ab0356))) (q (q (w 0x13d41bf84030cd1 0x156c2ab8349037e 0x83c26884d50a1e 0x219425581df1282) (w 0x23b42ff8673102a 0x6ac12082810bf6 0x17fe03587988bf7 0x19a63a581df0eb5)) (q (w 0x26ba4a0c5ab1015 0x20c3b48b6d8b56 0x20c5b687b696df 0x1cc4234872c96db) (w 0x243984b718caa 0x1b025b9c00d001e 0x20320acc15902aa 0x236c3a74b758b56))))) (q (q (q (q (w 0x3400848db8eb6 0x2de606d814a96ef 0x189a5b9c7af16e5 0x1ef4006800f0012) (w 0x1a56007869496f7 0x17be10885ef074d 0x1f522f5c5eb0bb9 0x2bf25bec7610356)) (q (w 0xd4c2f94afd87ea 0x17ce1fa845d0b86 0x20e426885691305 0x1fcc42785c50b0a) (w 0x7960f281268b0b 0x1f3a4c1c21f061d 0x84c418875b0356 0x8ce0e5823296ff))) (q (q (w 0x2e062d885ad0fbd 0x298a4f3c2a313cd 0x1592531c51714ce 0x14540f54a6784aa) (w 0x25de0cd89769707 0x28622e4c5c908a1 0xacc50c4b858c3a 0x247e48f8146970f)) (q (w 0x2a0a5c4c0511139 0x4145484b8b8aa6 0x2e36339850a9523 0x17725c7c10311bd) (w 0x100c2b74abb9576 0x104620881388807 0x15be253843307b1 0x16ea5c8c5710b3d)))) (q (q (q (w 0x11a440542f185e2 0x13541a484f49727 0xe42a84b9589a2 0xa9c0d282808073) (w 0x1a360ef868c854f 0x10c25cbc0670425 0x156a242c4a7090a 0x12b4201c5570806)) (q (w 0x16ec2e085df0d3a 0x12b42b685568bbf 0x129a256c657031a 0x137a32bc16f07c6) (w 0x266a5ccc537095e 0x77c165499b87b6 0xb2c04a82609737 0xd4c0e64095859e))) (q (q (w 0xd4c24441cd96d2 0x13f2130cb691722 0xa4a21ec43d06a6 0x93c51042938346) (w 0x285650a851e89fb 0x147a5cec37f0a3d 0x2e525cfc37f0cfa 0x24f25d0c5c10cd6)) (q (w 0x15ec541493d86be 0x5d60ba856e9747 0x1c0a2b7c1df1659 0x89c1884b2d8546) (w 0x183c17b4227853e 0x1b341df86d885ef 0xf043c5460f90fa 0x23fc56586e490fb)))))) (q (q (q (q (q (w 0x2e9610f87f09597 0x16825b0c00d16c1 0x12241968ba78a52 0x8b411786a49753) (w 0x1b6429086d69757 0x1a563e48694975b 0x1b1a59ec2fb1679 0x8745d7c6dd0546)) (q (w 0x289a5d8c30f061a 0x272a289c0570a26 0x60c14749cb843e 0x272c327894c944f) (w 0xefc555894c8c9f 0x1c0638088c09557 0x2ece4a6884d1051 0x11b6236846b0c51))) (q (q (w 0xc5c3bd86af0f05 0x1e2c07d8708976b 0x12fc25d8582976f 0xac4175818c8b07) (w 0x23043f88623055a 0xa6414a4bb9878e 0x2eee10983110346 0x182c187820b059d)) (q (w 0x6cc5274bbd8c36 0x18fc1be8450977f 0x2f0623386b71016 0x2d560068b4316a9) (w 0x2dde004800f16ed 0x289a5e1c0b701dd 0x240c3ed4a27830e 0x79617d81e49207)))) (q (q (q (w 0x2f1615a824f1675 0x2f1e2d6821f13cd 0x19425d2c5b11749 0x2f42fe4bc98482) (w 0x58c3614bcb846a 0x6d40c44bcd82b6 0xeec24b4bcf8966 0x11441ad844e97a3)) (q (w 0x113e4a2850c86b7 0x14362d981630fe1 0x1e6a596cb2d0e35 0x2cd25e9c74f0546) (w 0x19525eacadb0546 0x2f5e0068009001e 0xafe15f84f70b29 0x2f664ad81430c8d))) (q (q (w 0x16825edc1030285 0x3c3234bdd88fa 0x1c225efc00d0012 0x56c5784be182b6) (w 0x1e144094be38b66 0x7a5f2c73f0f86 0x3fc2de401f838e 0x6ac57a40fd81fa)) (q (w 0x1f5c5a587da81ff 0x20c43ca41c78f9e 0x77c3eb4b4b8eca 0xcd43b94be78ee6) (w 0x2fa60b086f8866b 0x3c00680090e59 0x2f7e3e28bde801f 0x3a5f5c3bf1019))))) (q (q (q (q (w 0x1b4c5bb400f8f42 0x1b7c0af86c296ef 0x1ac367415982b2 0x8841094bed8f16) (w 0x2fb63d386cf17da 0x2fbe37581550e11 0x2fc637c81550e2d 0x26125f9c6a51145)) (q (w 0xb45884bf58046 0x10725fbc295083a 0x28342ca4bf989ba 0x2ff6193843e97f7) (w 0x2ffe3cc83c10db5 0x3006352800910f1 0x3600680091689 0x10fa46ac5cd11a9))) (q (q (w 0x250a5a2c41d069e 0xde44b24c038ae2 0x301e27188d4980b 0x9323f2c7e50ecd) (w 0x208c1c3424d818a 0x138c54648238442 0x27345868a82951b 0x2ab61108aac961b)) (q (w 0x1e9a498c4ab1261 0x2f5a604c71712a6 0x47c41b4bd78e22 0xfd40db80051552) (w 0x27cc06d8bf7052a 0x27ce06d8146836f 0x21ca605c373144d 0x6d40f4487380e6)))) (q (q (q (w 0x35c2eb4c0d944e 0x2de64838b78981f 0x26bc5f886b317dd 0x3046554889c97df) (w 0x137a609cb6f0eed 0x2a8444e4c158abe 0x2e2550c04d0102 0x44c5574c1787ea)) (q (w 0x306e02880809833 0x36c0a38aa10295 0x307e58b8b78983b 0x308636e806b0f35) (w 0x19822ffc5ff0db5 0x130c2f946618196 0x24762d8891c8be7 0x2ce25c7c167171d))) (q (q (w 0x16c44144b398146 0x26f624889bc9053 0x2f424a7c5a9129d 0x11fc3a44bd18b56) (w 0x2c061398b008e93 0x2182279c4bb09e5 0x9645af48618336 0x285625e8a1496bf)) (q (w 0x1625d9c5b31765 0x12c42b0405982a2 0x2a161928a8482a3 0x2f424dec5ab1379) (w 0x124c4cb44918922 0x15d62ba8748932f 0x272a3a4c5af1555 0x16b44f349cb8b62)))))))) (q (q (q (q (q (q (q (w 0x193e2d8864e93cf 0xd6a531c52314c5 0xc8c4a4435b8926 0xe441c585509293) (w 0x46447b8ab09557 0x2a7c05c48f7827a 0x204e2b5881297a3 0x2c42611cc0b08bd)) (q (w 0x2fda57bc23f15ee 0x1c5240bc291102e 0x2c2c6084c2581f6 0x36c0a3814b009a) (w 0x309e27085509823 0x1d92614c5370f61 0x1b5a615c6c90786 0x30b60ef8be70442))) (q (q (w 0x1cc2617cb0b1819 0x8d416d4c31971e 0x104624084109867 0x1e8a240c4331485) (w 0x129a61ac71301f6 0x1fdc4014c3788ea 0x94c0c347f7929e 0x30ee16a845e9873)) (q (w 0x2a0e54181c31619 0x18f416689eb1589 0x27544b649eb8c06 0xa5a61fc3f5187b) (w 0x2a6260ac501182a 0x77c4e34a9987f2 0x27364fa89cc9883 0x1eaa4faca7d129d)))) (q (q (q (w 0x3ec4cb4a7d88d2 0x31161af85ee9887 0x3542b2840f1689 0x27a2623c3f904ae) (w 0x191c3718c498566 0x18744144c4b8c4e 0x1b9a626c49d0ca6 0x59c5574c4f82c2)) (q (w 0x2c2c43687ec98a3 0x94c06a887898a7 0x22ec4368a7098ab 0x5ac447486d818a) (w 0x1c5c0828b1e9177 0x33c44e4c5782b6 0xa5c0558a5a98b3 0x31765c7864698b7))) (q (q (w 0x197e129865f14e1 0x29c617082fb16a9 0x2d5262fc0730299 0x1b020f1ca7103c6) (w 0x138c4f48aad0566 0x20441598c4c94e3 0x5340398a710dea 0x28144a84a7181b6)) (q (w 0x2d5662a8c4a955b 0x4545aa4a7194e2 0x2b7c0bb4a7194e2 0x5340a38073009e) (w 0x2d56082891e95bf 0x58436f8c4b85fa 0x29c6538814f02b6 0xb7c0ea82e711e5))))) (q (q (q (q (w 0x33c53848f385ca 0x75439c85ea989b 0x23ec4a8473985c2 0x118c3f988bd1006) (w 0xc3c44c86170c32 0x27a414c873905ce 0xb9c39c4803843e 0x1ef40f182b90fe2)) (q (w 0x29c4626821f1006 0xb7c129889c9007 0x22644368b7091f7 0x125447d82e705fa) (w 0x61247dc0cf043e 0x313617082df04a6 0x27a414c886d144d 0x29141b8879290db))) (q (q (w 0x21b424e8627077e 0x118c425845d08be 0xb9c18788990c36 0x87c40188fb189a) (w 0x118c556480394e2 0x206c4d786810ad2 0x454401486d8b9a 0x2a960678aa491f7)) (q (w 0x2a92436c2e710d9 0x200e538880311f6 0x200c0a78b1f14e1 0x444082865491f7) (w 0x23ec552c11514e3 0x2b7a401c80302b6 0x143247dc49501b6 0x2f6436c873905ce)))) (q (q (q (w 0x78c15c800b0286 0x23ec06788030f8a 0x14362f3830e8287 0x200c0a18c550c8d) (w 0x42c08e8c088287 0x46c0848c088217 0x200c0a1810b0c8e 0x53c62b8be88213)) (q (w 0x2e92084c8030212 0x1734419410b90da 0x1cc03e860f0287 0x154c46745e7829a) (w 0x200e1df81428e73 0x1b022f3c0db0bcd 0x58c0b08b1f11be 0x50a2f3c5e7029e))) (q (q (w 0x2e920a1cc511022 0x189c0a188119162 0x50e2f381090216 0x2abc436cb1f0dc5) (w 0x179c0a1814f02c2 0x188c51288288287 0xbac1748465078a 0x26bc5ba8bc10c26)) (q (w 0x3c43d185cd174a 0x1dbc3dd87810e6e 0x179e08481430216 0x42c2f3810d1021) (w 0x21e2086c1090286 0x189c2f3c0a70142 0x42e08681430216 0x1b7a086c1131209)))))) (q (q (q (q (q (w 0x52c408c1030192 0x42c0b0815b029e 0x1b8a47dc143009a 0xb32512c0a10192) (w 0x172c473821311ea 0xa6418383bf10fe 0x87c6038a8d0bba 0x1c4a183c06702c6)) (q (w 0x52c18386270202 0x28940ad814f01e2 0x50c08588fb02c2 0x256c5dc410b8212) (w 0x20ac2328b8f0db2 0x1cfc5ba89af0702 0x173430987c30f0a 0x14441b41438f4e))) (q (q (w 0x26bc0a1846308be 0xc1e08581090ee6 0xc1c08b81430ee5 0x2302084c1090216) (w 0x59436c86f90566 0x184c6048aaf18a2 0x5ac37c41438b9a 0x50c43a89ae860f)) (q (w 0x40441541438c8e 0x191c0a189af0226 0x3172084c10b0212 0x58c38b86d9162e) (w 0x42c084814f02b6 0x42e62c86e28213 0x3940c980df0589 0x21b206fc10b144e)))) (q (q (q (w 0xbac275410b82c2 0xacc5c38ad711aa 0x2c3a0a1c5cd0c26 0x146c529486d8532) (w 0x1f6c255850b0806 0x9540ea81e70fc2 0xb7c1708267046a 0x24fc47682e71052)) (q (w 0x173435b8ba50c26 0x78c0dc87cb0e8e 0x21d63ef87d50f9a 0x21d643a8c550cfd) (w 0x239e2e686491331 0x239c36e816711bd 0x87c3bb8be30e36 0x23d608488750fbe))) (q (q (w 0x1c6c4738c510db9 0x239e10f877717c6 0x19fa437c47d10dd 0x1f7c43a88f511ce) (w 0x95c1fd48758212 0x11a4081871a87f7 0x42443a87ab135e 0x19fa473c875022e)) (q (w 0x21d408488e70bce 0x44408a867e8bcf 0x2c5c5c7867e90eb 0x56c0b1871b0dba) (w 0x42608485e7029e 0x8fa2f3c165163d 0x36c03e8a9b153e 0x222473c00b106e))))) (q (q (q (q (w 0x2a7c5884035806a 0x239c62a80de91eb 0x28962f386f691f7 0x271c1738447089d) (w 0x111e23181df0d1a 0x27fc3f882ad15b1 0x26f42cf862305ce 0x21e458887650816)) (q (w 0x1d8c39080db0a6a 0x160c35e884b0212 0x119423186b90fe6 0x2892227c9af08ce) (w 0x1cec3c187150286 0x36c43c8235088e 0x11942348467089e 0x23ec35b893f135e))) (q (q (w 0x21e411a84468287 0x50c3b787cf01b6 0x23ec35b893f135e 0x111e29881088287) (w 0x14d458841438286 0x113e08480d50d76 0x1cee12b86bb0acd 0x36c4674a2581be)) (q (w 0x184c528444f889e 0xc142f54a518b9a 0xa5411a81a30d1a 0x33c14c81df1676) (w 0x1e9452882b30dda 0x1d9c4d784630a62 0x23ec0a18a538212 0x23ee0c386be8287)))) (q (q (q (w 0xd636d80350df5 0x15640c083191025 0xcb41a280350ab6 0x85c10c821d07e2) (w 0xb9417382350fe2 0x14402b804b05c2 0xac415988fb03c6 0x160c1f48a45055a)) (q (w 0x117c551887714a2 0xed435088c708ba 0x173435c84630702 0x4240a189af101a) (w 0x1bda01ac1090a62 0x12e37a86fb1262 0x12c06786bb119d 0x118c22e8a510566))) (q (q (w 0x1ae44638143135e 0x42429886b7127e 0x297c0a1899d006a 0xd408a80de806b) (w 0x118c4368a508097 0x21aa025c04b135e 0x12c22741438fd6 0x60643e86ce8097)) (q (w 0x21e2086c1170219 0x12c12a89ab0832 0x310438a43458966 0x21e408182350fca) (w 0x12cc07880db144a 0x294c24a89af08d2 0xd160258035068a 0x61c02a8a5f08b5))))))) (q (q (q (q (q (q (w 0xd1441283f5162a 0x111c01a804b0966 0x58c0b086c0806b 0x53c06488df0097) (w 0x53c55781470216 0x29c21a2c0350217 0x2042223c11502b6 0x1340a5815b02c2)) (q (w 0x2b0c44e444f829e 0xd1401a844f01b6 0xd160ad8654806b 0x3112227c4ab166d) (w 0x240c3cd8c210782 0x239c29885350fb6 0x1eac08486dd043a 0x20da3f2c0350cfe))) (q (q (w 0x19fc3f2881180e6 0xa6414947e5806a 0x84429889028527 0x254c38d4813843a) (w 0x197c40986dd02ce 0x42c08485dd10fe 0x5340338aaf0f56 0x197e01a87e501a2)) (q (w 0x1f96484804f106d 0x1fc410e88110db9 0x21ae33f87e505ce 0x308438d8373027d) (w 0x1b7410e881317c6 0x177443f88110eee 0x197c085810910d6 0x8fa085c0350cfe)))) (q (q (q (w 0x204c36e807b07ee 0x42462a85dd10fe 0x3440a680670cbe 0xb32085c0350216) (w 0x186c305830d103a 0x20c0b78c0e859b 0x197e0b4814a8c17 0x1c0028083023e)) (q (w 0x180c11a8b9a9023 0xc3c0d18613052e 0xbb40ef85a50a1a 0x77c41f89188a1b) (w 0x7a44bb83029027 0x29fc2d087e70252 0x10944b684711202 0x22dc4af8429083e))) (q (q (w 0xfd458c89711356 0x37416980050106 0x20fe4b680828fcf 0x20dc25284590765) (w 0xcfc4b8807f1226 0x14f4435c0dd0106 0x205e162881690db 0x67c43ecaa3107d)) (q (w 0x20dc44b8457102e 0x296c1d181b112be 0x1f9c06e82d3000e 0x21b404185350966) (w 0xddc1c485508fcf 0x1294162845f03a2 0x25dc46688d70946 0x51c0a6816d1552))))) (q (q (q (q (w 0x14d430587e70232 0xb4c002808310da 0x140414a47e781ba 0xfd425784df0a66) (w 0x1f9c0da86450682 0x22dc41f47e781ba 0x205e04183f513aa 0x242414c82e70615)) (q (w 0x68c0ea8a5b052a 0x187443f82130422 0x138c035891d0d16 0x1ef43e286d30f22) (w 0xb4c00385a50f9a 0x1f9c40b895b10d6 0x2a5a435c60b01ba 0x21ac41f8321064e))) (q (q (w 0x1f9c40b82d30106 0x1f9c29b87e70a62 0x138c3fa87fa8fcf 0x30023fac2b30b4a) (w 0x26144bb8a210362 0x20dc4088a6b04aa 0xb4c041807f0852 0x20da40bc0dd0fce)) (q (w 0x204606e87e71022 0x21ae3d184930f25 0x205e25988170a79 0x14f4436c0071605) (w 0x2f42473c7e701ba 0x205c4734931800e 0x21b43448810902f 0x205c263897d00fe)))) (q (q (q (w 0x205e06e87e70966 0x239e190852313b9 0x254e3d384930f2d 0x52c4c0814f1891) (w 0x38c06e8083112e 0x239a4cec7e705a6 0x9405c82970816 0x254c1698083133a)) (q (w 0x1f9c06e883f0a72 0x205c3f3853910d6 0x267429c897c933b 0x2240bc8170fce) (w 0x1a244bb81b10aee 0x204444b8a6b130a 0x267606e82d30106 0x132c3d281af0ecd))) (q (q (w 0x2d2c109858b0926 0x185c400866d0fe6 0x132e2d283110c26 0x26444eac4930d9d) (w 0x129c0a784cb043a 0x7442a885190722 0x21ac0718c01119a 0x261414c80670c16)) (q (w 0x2aa42148977049e 0x12cc4ce8025052e 0x37441f83d70a6a 0x205c3f382d30106) (w 0x132e29a897c849f 0x20fc1eb85290aa1 0x92c35281d10396 0x5b40f4829712ee)))))) (q (q (q (q (q (w 0x20dc0a5881111ee 0x14265824f1262 0x3743f382d3000e 0x205c2988083102e) (w 0x1460a8c0c849f 0xff41a081b501ba 0x1c3f38083083e 0x93c299824f0c8a)) (q (w 0xb4e08b89c0849f 0xa2c605847508b5 0x159c1fd824f0106 0x11cc457428b87ea) (w 0x20c1458337030e 0x159c1fd88b7049e 0x11d422e428b87ea 0xa2c06d8b108997))) (q (q (w 0x12ca145c3f5049e 0x22dc041828b187a 0x106445b428b87ea 0xfcc19b460b92da) (w 0x91a1e7c3cb079e 0xc0c491424784ae 0xeca3f3c85d033a 0x1f441b8055082e)) (q (w 0x36c1278247113a 0x205e25280829023 0x1ddc3ed850d0e35 0x22c4159818a907f) (w 0x1e0437a87cf0ede 0x143438b418b8e6e 0x62c3fb87730fae 0x128c1cb8519107e)))) (q (q (q (w 0x158419b8569084e 0x14e4408895b116e 0x11c0a7816f102e 0x52c44b80550206) (w 0x227403e88371562 0x93c13e85a5048e 0x62e04180db0aa6 0x62e0c585390965)) (q (w 0x20c2138c4901c5 0x277c0a7816d1302 0x22744a9886b0106 0x93c06d8b1107f2) (w 0x1afa0c5c28b0316 0x106422d428b84a6 0x117c08e88ce866f 0x2c1278373066e))) (q (q (w 0x227219bc08308ea 0x43419b8837075a 0xcde0c5824f01b6 0x53422f83f71711) (w 0xeb606d810d1622 0x93c0418475066e 0xec40538836866f 0x93c35d841d10f2)) (q (w 0x36c127889d01b6 0x1f455888ce8763 0x93c06d83b10016 0x1aec47a43b18316) (w 0xcdc1d880db1622 0x14d40c5c24f0316 0xec606a8b12866f 0xdbe1b7811d08bd))))) (q (q (q (q (w 0x93c04184750759 0x102c52c450d866e 0x93c06d8b1110f2 0x1434213897d12da) (w 0x62e041818b066e 0x1aec0c784a313bd 0x93c06d8b110106 0x62e0c5850d066e)) (q (w 0x12bc0c489a113f5 0xcde29d818a831f 0x20a286c3f71269 0x306c22f47f788ea) (w 0x20c06d814702de 0x93c19b810d106e 0x36c08681470946 0x23ca251c24f0106))) (q (q (w 0x2ac412a80671542 0x36c0c5824f0b4a 0x2046041816f029e 0x167c2968b010605) (w 0x36c40888178b36 0x15a44be896d02d2 0xc4430b87f30b0e 0x16940a7816f12b6)) (q (w 0x129c21489810566 0x128c041842701c6 0x7640c64811866e 0x20fe3bc87950c46) (w 0x21ae24983c30d9d 0x21ac394883f0421 0x19c5a488e50ada 0x205c28c8ab10a8a)))) (q (q (q (w 0x13bc2768811142e 0x161c2c585830ad2 0x186440087f3117a 0x256c18886130c2e) (w 0x254c12785a50a6e 0x5bc0b4814f01b6 0x25f40c5896d06f6 0x38c21489810566)) (q (w 0xcdc25184a7084e 0x15b441f48118106 0x17fc0be849311ca 0x161c109820f17da) (w 0x162c27684ef0b06 0x1b3240bc9530b4a 0x45444a48af93aa 0x20a44acab104aa))) (q (q (w 0xcdc251897d1496 0x124c38543379022 0x14cc0c544938e12 0xe3450b4337866e) (w 0x3072408c42712da 0x20c20f84a507b2 0x25f40c58337049e 0x15cc4b6424f8946)) (q (w 0x1324041824f0796 0x26d20c5c3370316 0xf2c4b6424f93f2 0x15a41738870866f) (w 0xfd445b8c3c8947 0x10943e6832c894b 0x8c44aa4871884e 0x21f40cc819d098a)))))))))) (q (q (q (q (w 0x8c604184a702de 0x21f620c813b15d5 0x1d2c03582ed0add 0x1d3c381875b0d8e) (w 0x134c61585448adf 0x84c10785ff17ce 0x150c3ef48cd8b4a 0x68c26f84e10b16)) (q (w 0x17e43f988bd119a 0x184c30b86191002 0x256c2b788ff0622 0x53c0c585a50a7a) (w 0x12bc041816f02d2 0x117c20b80f10232 0x245428c838914fe 0x20c20f842912da))) (q (q (w 0x20c253823110ee 0x10741ba8b088463 0x2bac43e81190226 0x62c11883f5116e) (w 0x842118c083094e 0x1e2c3ca883f010e 0x21ac0bd88e50ada 0xb9c2a288171692)) (q (w 0x15a448a859f0a32 0x161c2c184ef09da 0x17543f988bd0b16 0x185c30c88010cda) (w 0x8ac3fd86130c2a 0x107c2d28a4d12a6 0x5a424980e3029e 0x25fc47f816f115e)))) (w 0xdec25384290316 0x20c118897d12da 0x10f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073959),(7,981883686357368922),(8,657604719695413264),(15,15436406921),(20,68915671629080378624761991),(24,3122240453370060352856836095339397995703648263),(25,299615645461936823979594932241),(26,614087779472288341232139903070),(28,596758433233548811791408177292),(29,616553988218233288327626342535),(37,83572548182049),(44,3166841946425577600608726120151796729356886022),(45,703177750965524787600633831443),(65,1835103),(67,614091408131702434192162357343),(69,127007687565462),(74,52174511276858908223245567086349860904),(77,66498742218954119836795020),(78,544757697290793403921059741836),(87,1090000867967975594),(92,14094033031),(111,1116993322700849286),(113,1117012568180719711),(114,92918531571846),(122,13651113095330943262770),(126,122407096840672632358789126),(127,13208386729564038815799),(132,614090803521052000414520320094),(133,614087779472378416523691958366),(134,120408805433478),(135,120409073991837),(147,1094478076094898346),(149,28714054498908068703895574),(159,14698496157),(160,130873009199294454394388522),(161,1860096054423994406),(168,1099011915513651410),(172,702645114417979425),(186,1026944424863801489),(188,80273610948643),(192,8043708236831950323793),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,1499231),(198,14905419600110310195234),(199,8634098652475416461446),(200,95117554827398),(201,99515601338502),(208,194621209362531),(215,1630362445917470779),(219,601708379928218983844898209948),(227,7626800101776696917023053826572344),(230,9187573055373639614641),(241,8412557571358463312011),(242,1094503914618151085),(244,101167352037514),(245,128654404575370),(246,128655344099466),(249,1099011915446534322),(253,126034686140897301249630225),(274,15089945614031377539106),(275,11806492698165737947153),(280,614088989763549867270318129247),(281,131953811923116),(283,1035951071812124711),(287,1035943376841785487),(291,133605830877331),(292,11289920815357093109778),(294,828762948898070675),(295,8634067138824709480654),(296,1121529913046163637),(301,837769598330101906),(302,1089971177462849682),(303,1089973376486105234),(304,9187573048773751275677),(312,74055635513298410416554126),(316,1121529913650462902),(321,11437499272096421175318),(325,8633918500242038349962),(329,824256598410469415),(339,1396182408629731369),(350,1121496924475826326),(351,1121530463137374361),(358,1059731987519132600452870570010),(361,120410416005259),(364,6899915550115226673305),(376,960671695881713977011655163933),(378,8634058074443668545626),(379,247606446115881701997610811420),(387,1080952430986657816),(399,120960037912749),(410,1080966174814453809),(411,125359426773199),(412,8523422703179470684310),(414,84122707042446),(418,5756041752418271895585),(422,15200585535083281694728),(427,123157516910649),(429,57491443542417847953778846112267059206),(432,16376365229),(434,12175256455500821782538),(439,990912328303599755),(451,111225898279992691517685777),(462,1121529913046163639),(464,576512432168812558),(465,73148498426729117535846543),(470,8486493186234764419206),(471,4722830405312002261006),(472,8486488675486767669382),(486,120410080493719),(487,8966144564246968131734),(488,1026937277300465809),(492,1026944424327389329),(494,132506453811409),(495,1062974870412394684),(509,1094498968963309715),(513,112443752355270242096021554),(517,136355885244595),(520,8301994203254759858316),(536,136904500322508),(538,136904500150425),(542,9187559539074045223080),(547,842258351462817825),(551,109412029908202684592807978),(554,4169401053257889218574),(566,123314123386407213708361757),(567,247616118703174372530829410332),(568,1026944424931451080),(576,8892357587952867737753),(578,9187505493131415257245),(580,125359158263965),(583,436899195593818141),(584,12987052816778924777545),(585,981897978934190108),(591,1974499),(593,1103485820675227680),(594,133606435201243),(598,549957784193497929607120731413282958934050),(601,15705358563),(602,1058469622188712090),(603,1657439569958543463),(613,123709756686490),(617,11437499272096421175334),(629,2454431560583041301546289728946210),(632,2271889873848535090615370251567138),(633,297137347494716228791800496162),(634,13282196226605859799080),(638,133605830877365),(639,1117020816129196200),(640,16108036281),(642,1878064824006098994),(646,120960977428627),(648,9150643522483464396954),(649,130305953980587),(654,269902968788123804504984715298),(655,1639371844329504812),(659,1103503417291391130),(663,73753330487613782400401580),(677,824256598411174023),(697,15369625702),(698,8966198612391372693708),(702,74962330121231250302075052),(705,206716776947813),(706,8539496120686536751460354921783334),(723,28455207006),(730,14351864145614343323654),(731,255045873673483131460744527882),(732,14499438098204019736582),(733,14315123789751604543522),(734,14942159955973048975366),(735,282281160218219458583758716934),(736,15089887040847405711394),(737,133605361270938),(738,3449191),(739,3023169),(740,232760536037143348928926007322),(741,3547451),(742,27717009502),(744,3449113),(746,3416349),(747,87970997739655),(748,12212194965348715659298),(749,14794739135668052885538),(750,28992077918),(751,503637843795665278203456558679590902759458),(752,120407261913235),(753,436900844592824345),(754,14647165200672710262850),(755,100615851294873),(757,576512432571498534),(758,20335034462),(759,28412708595820634847920142),(760,38689795660247136882442254),(761,133606300934298),(763,38689869460746878073749542),(764,3383607),(765,19940752691209069401735408180678557751),(766,4722789852024635015190),(767,1089984369185931279),(768,3547447),(769,3383611),(770,9003020034147788226716),(771,134156727894235),(772,102815075901590),(773,133605763940503),(774,10334953487),(775,1080977169931051089),(776,80273610948675),(782,3547457),(783,53332622934041),(784,2028448957264014187361744988487686),(785,14942313105852063088706),(786,80273610948709),(787,1035908187906162790),(788,15052993570294320398402),(789,8265136760399987286172),(790,1089951383434608754),(791,1441214006856777753),(792,3023183),(795,3481935),(796,3514703),(798,3383643),(799,3416411),(800,3514715),(802,127007687368839),(803,1080944184179867760),(807,4169450602750603288608),(808,4722789854223926706202),(810,702641815480746012),(811,132506252443793),(813,1085492869623087313),(814,14765433011),(815,123705595445390),(816,10134568984),(819,15100747918),(820,1053944579600334891),(822,3383659),(823,8080610766820489085070),(825,3481963),(826,2974031),(831,1116972981198831736),(834,14764908605),(835,1121530463204548777),(836,1099011914909311159),(838,4722848419710847377458),(839,35063091961341453757923366),(840,35063092006408789804146738),(842,1089970077414260850),(845,61479228978961233119319965065135325250),(847,1053922586415644778),(849,316949224343182218854402555936),(850,1026919683100868776),(853,120409074057386),(854,11806492700365767835677),(855,4722848418613416312911),(856,128654404575387),(857,62128917282895),(858,86321998798998),(859,27918336094),(860,28186771550),(861,126457998663827),(862,28723642462),(863,1053945129088532618),(866,9150675047680855924891),(881,684627416971264024),(896,576512433108287505),(911,4949509650462674209729580088131739),(913,837749804301860922),(915,38689795678261536197312544),(917,927821796849270862),(918,981864992377716826),(920,1008886590141939808),(921,116010826260658),(922,7822338331537795268742),(924,69520097640877802478682227),(925,1094501168456327315),(926,133605831188693),(928,13577380161132188794897),(930,1099010266179010764),(932,34155991763780352463994912),(967,102814606057614),(1009,12322934001327489499206),(1010,8080520683831348641931),(1011,4949502225240327043669538207334556),(1012,103366643826845),(1013,3383655),(1014,100616455323795),(1015,9150621011627119288416),(1016,576512433376854048),(1017,3449209),(1018,36574175471426181462695953),(1019,14832853087),(1020,29922832695026112912244742),(1021,11806425166162566578193),(1022,1117015867118985368),(1023,15302492313),(1024,3383599),(1025,38690090848694061817782304),(1026,102816753819818),(1027,8966176068551625236614),(1028,576527280542302264),(1029,4722803383716721328160),(1030,576514084926259232),(1031,1697914241036337190),(1032,1089996469250523345),(1033,316944991036607069317985681425),(1034,3481959),(1036,94018982756491),(1037,544999334170386526),(1038,100615380738099),(1039,133605428519114),(1040,10268844167),(1041,4722875446808451604497),(1042,133605830647955),(1043,1360143716006101034),(1044,175929444204576),(1045,8855419025868775497821),(1046,1080949679992578107),(1047,100617260548135),(1048,1360145915297792014),(1049,15200662105624205197344),(1050,1094477525801844870),(1051,12282183822),(1052,1396182408629731366),(1053,109962371203209),(1054,837771247731761298),(1056,8412728727934975844506),(1057,102816283861146),(1058,10738679961),(1059,113811735707783),(1060,15100756121),(1061,3514721),(1062,2892097),(1063,3449143),(1064,316941969976585272188058812448),(1065,8929066404873380405418),(1066,123157785616442),(1067,123159933100122),(1068,38689205256349839109177376),(1069,1026944423991443609),(1070,125359426871496),(1071,120410416455834),(1072,1117025764669620397),(1073,1026944424796749978),(1074,3481903),(1075,176474837794830),(1076,15369453724),(1077,8043428996612488831055),(1078,1089990970483851399),(1079,120407060594835),(1080,123709286875256),(1081,120407261847691),(1082,1116995522328051832),(1083,1876188),(1084,1035928531555762310),(1085,819735405792378934),(1087,3547439),(1088,125359158419656),(1089,1117025764334076084),(1090,1117015865104793657),(1091,1008891537675518010),(1092,113812004143243),(1093,14315123807345938333762),(1094,1876156),(1095,102815075868819),(1096,133606032556210),(1097,16309330098),(1098,1094477526070288518),(1099,123705327009934),(1100,3579091739246187642912),(1101,120409073827982),(1102,824241204979908742),(1103,102814740168794),(1104,12550668435),(1105,136905506963634),(1106,4722636725238116909070),(1107,14698152083),(1108,3383631),(1109,2892111),(1110,16644833409),(1111,981897978128883728),(1112,1035930179346415677),(1113,1089973374874959933),(1114,8634085096041432768608),(1115,16309330130),(1116,16711983288),(1117,102814606057617),(1118,3481969),(1119,1414189110893436954),(1120,1441222253261094929),(1121,31133344988682523913625614),(1122,945869183727558791),(1123,3449203),(1124,101717107744910),(1125,10537353369),(1128,15237433987234829778958),(1129,1035947773277192231),(1130,576527279736995896),(1131,102816753819802),(1132,1855553419247812640),(1133,6774904225824438227951665614864398),(1134,10738704531),(1135,87971266175115),(1136,8301958174457740894356),(1137,264949393987766173110248816646),(1138,13872528070710057934904),(1139,1099007516997329101),(1140,842258352066740240),(1141,8966153560996902494342),(1142,3416435),(1143,1360145915297710094),(1144,1117021357562339383),(1146,73148498570856949995421830),(1147,73146911993219184277545106),(1148,1008926723457204320),(1149,8633918484298582802566),(1150,2580783),(1151,136349642858551),(1152,8634062630277010899082),(1153,1117021362931564587),(1154,100615112966278),(1155,100615113023631),(1156,120409141239978),(1157,120960977617083),(1158,13355925639),(1159,7600752195183987212422),(1160,1612345298024710199),(1161,113810192121991),(1163,166033839439910),(1164,11806492700365230940177),(1165,11806492734450561318944),(1166,1657386792259280913),(1167,103366643679386),(1168,13872528070709923864632),(1169,1099010266178748588),(1170,13651108582383788974135),(1171,1026941125658230984),(1172,136905507045564),(1173,136355885498548),(1174,1445686270402904086),(1175,8486321992267675230262),(1176,133055537864839),(1177,12617424989),(1179,15839494325),(1180,102816485359786),(1181,11585073225236054728730),(1182,13355929156955451023419),(1183,3416427),(1184,4464548966684787605536),(1185,9187577558973266985127),(1186,14765490285),(1187,35063092006408789468790858),(1188,1008923428546789520),(1189,1396172513092231218),(1190,12987016787981905813536),(1191,13577348635934797389872),(1192,1657391190910009447),(1193,1080983771161690207),(1194,74962293209714411527602344),(1195,136905036882101),(1196,6510313497),(1197,16107307057),(1198,13872496541113814605880),(1199,14094229639),(1200,1026942225169875094),(1201,15302631633),(1202,936862535503896711),(1203,9187564043776204341424),(1204,576514084926357533),(1205,134705476894920),(1206,15302664396),(1207,851282596235452572),(1208,115462613680263),(1209,123709823778973),(1210,120407261945998),(1211,136351858401432),(1212,1026942225236975816),(1213,1914089222441615402),(1214,125908712800351),(1215,981897980679020598),(1216,981897978665754648),(1217,1441222257086529568),(1218,1094477526070509718),(1219,1094477526070542490),(1220,1085497268139327537),(1221,123709823721632),(1222,15839494205),(1223,1933525),(1225,123705394077838),(1226,123705394077835),(1227,12765628834750780792858),(1228,12987016787982039646225),(1229,1085492868750647441),(1231,129207314784410),(1233,134155519877308),(1234,14094508182),(1235,8154384215269987958920),(1236,120410617782426),(1237,1094498968359362743),(1238,1966209),(1239,576514084926357536),(1240,38689094629935189986861085),(1241,133597307232307),(1242,8634067138824709456076),(1243,123708816728209),(1244,125359426732185),(1245,133604756594739),(1246,12987052816778052313120),(1247,100616656593031),(1248,113809789468811),(1249,10335993889),(1250,128654404575375),(1251,4722789853673566847002),(1252,109413756493959),(1253,1657386792527863887),(1254,1035929081647349937),(1255,13208413754460270772294),(1256,824256049930616982),(1257,136905507045596),(1259,1080992019110232231),(1260,74961665912330613857763511),(1261,133606502310101),(1262,1099008066753142984),(1263,10738647179),(1264,1026944424931393736),(1265,134155184021661),(1266,123616539322239865447612450),(1267,544987235649716256),(1268,544997684231471136),(1269,68626344792006845190309010120823250970),(1270,8634067131126651510962),(1271,981886983818403975),(1272,101167352135827),(1273,12282232986),(1274,111230178262397112317435952),(1275,120960976576539),(1278,13318999609771288756258),(1279,576512433376919584),(1280,134155184070813),(1281,936862535503716487),(1282,134155184078957),(1283,75264487762133718606119112),(1284,9187541523578440220872),(1285,38689795660247137419395104),(1286,134704335896755),(1287,1914144748718661735),(1288,3579091739246120534045),(1289,16175153379),(1290,33853944681719847509622818),(1291,136355684122844),(1292,1441205211099496473),(1293,87971266240654),(1294,16309305557),(1295,1085497268138287153),(1296,133605830860978),(1297,8892321555856643178700),(1299,828762946549137542),(1300,1002761658545695085601533558850),(1301,11843386209406458495008),(1302,4464548966684787441689),(1303,120409073909910),(1304,1058466873409495179),(1305,8966113030801762697370),(1306,73146911988722182323912850),(1307,8929066404872709161106),(1308,1396214294534086678),(1309,8965959886421984624774),(1310,1058449279075721355),(1311,1855553418979311648),(1312,101167351947411),(1313,8892357587952868163744),(1314,128657021952147),(1315,213862662848611),(1316,1085492869623152800),(1317,15302664413),(1319,1094477526137757862),(1320,8117143919711268306976),(1322,38689795628729639025369120),(1323,38689795628729639025369117),(1324,134156593627341),(1325,8929061901822569136274),(1326,1089998115900416135),(1328,16711975116),(1329,71032730817081812624703643),(1330,136903963140277),(1331,1099011913835569335),(1332,1080981022584717456),(1333,1094477526137757831),(1334,1090000317138444475),(1335,4722888963654916227154),(1337,102816619479187),(1338,129757137445021),(1339,129207381631133),(1340,10738647067),(1341,8892393620597372199057),(1342,9150566911255912357917),(1344,136905506980059),(1345,73148498426729669506531505),(1346,15101141145),(1347,1094478076094898330),(1348,134156593365165),(1349,75264598474123358255087816),(1350,38690090848697360352673840),(1351,8966153550553824026801),(1352,113812004118673),(1353,113810192154769),(1354,112443752355270242096283730),(1355,74962330098709956113629384),(1356,1094501716937072787),(1357,8966153550553756647558),(1358,1094477525197996179),(1359,133055538421906),(1361,1117025764669882573),(1362,102814740168732),(1363,1121530463137489065),(1364,101167351849095),(1365,1085495068377850032),(1367,100616052621459),(1368,102816619282566),(1369,136905372836068),(1370,134156258148561),(1371,1121521666642018464),(1372,132507057815777),(1373,4722789854223926640666),(1374,1121521666642026703),(1375,316946806048821131826218532896),(1376,100616052613262),(1378,104575551798932480008347677),(1379,10335928455),(1380,819741454247182390),(1381,136351656902713),(1382,1058448728715903115),(1383,10335969422),(1384,1747451634491203618),(1385,1026944424931295389),(1386,923340190273118349),(1387,11806492700365566509081),(1388,1819509228529131554),(1389,819754099772031030),(1390,130307430555851),(1391,8264983602824794521739),(1392,120406792102030),(1393,8855364996965891448886),(1394,123707608768654),(1395,842273196279382070),(1396,125359426871515),(1397,1026941125658214554),(1398,84122774093878),(1399,1103514961828012178),(1400,4722789853673432547357),(1401,238047488983054),(1402,13208386729564038815782),(1403,69521278354126498839101590),(1404,7600761199081552486428),(1405,8265082710607321956496),(1406,1094500068474699926),(1407,38687840102695747849551898),(1410,98416425255046),(1411,8412701700842472407194),(1412,8966135548799832473746),(1413,101167351988371),(1414,73148498426729669506531496),(1415,102816686727315),(1416,1035943376841785478),(1418,133605831172274),(1419,100616052646035),(1421,8966135553747634798738),(1422,87971467477131),(1424,1008908032162365584),(1425,8265069165717538734161),(1426,38687655585709916623675414),(1427,981868288160776225),(1428,117111881121927),(1429,1630427866859126826),(1430,1116992773615460380),(1431,11806425166162566520849),(1432,9150675058121249792105),(1433,9150639029324163661929),(1434,1116991675178483832),(1435,13355924648408021327914),(1436,103366643605651),(1437,101167352135833),(1438,132505916629165),(1439,125359426871453),(1440,124806650757288),(1441,8412557571359201657000),(1442,9150593983438795243670),(1443,8412526040113757872262),(1446,102816283967549),(1447,6936818046012461760659),(1448,69823878640316744065187990),(1449,1121521114201645228),(1450,103366643679389),(1451,133605361016971),(1452,1646687),(1453,121506236194840),(1454,810742502202212376),(1455,1099011915446182035),(1456,1026919682631098536),(1457,927840490828922958),(1458,1035941176207327271),(1459,35063092006408789804146743),(1460,136905507012792),(1461,8265123242997524987979),(1462,8929233004520058617888),(1463,8264979081079198007328),(1464,67707889381477186628796509),(1465,1008905284121591904),(1466,544988887534665760),(1467,810742502202146832),(1468,100616052555921),(1469,1035926881885814886),(1470,1117019163639873575),(1471,91282533493058972573630478),(1472,16644964481),(1473,124806113878154),(1474,1950111968992362521),(1475,1441218407722090521),(1477,6863017558368784269427),(1478,1914089222441812010),(1479,10537279627),(1480,136905506914492),(1481,38689205319406831364472861),(1482,891425031574052344718489354278),(1483,166035852754982),(1484,1089998668676251814),(1485,1414189110893436978),(1486,1639371844329496620),(1487,1837530227933798444),(1488,487304290122605574901487157182466651111458),(1489,75264672265580160560324774),(1490,62128715694112),(1491,132505916776636),(1492,8892357580804700209309),(1493,8892357563211104788625),(1494,1067432284041068560),(1495,1116992772810154000),(1496,96723215973965199523151904),(1497,4169401060405050540064),(1498,8634058081589755764803),(1499,8043708243427744768027),(1501,792372905794208221731896950798),(1502,129359785335496606721720335),(1503,8966158054153451397289),(1505,55617266144289887205113992),(1506,133602945179801),(1507,544997683627483168),(1508,38689869402176441069002778),(1509,6604614492306805293111),(1510,85771571437601),(1511,8634098644228005576842),(1513,1117005969499996217),(1514,9150404814659709632569),(1515,810742502202245148),(1517,707149264204210315),(1518,129757070459037),(1519,1080962878159519856),(1520,927827291655487521),(1521,436900844861259805),(1522,594245071879327059109264850984),(1523,1080992565912535083),(1524,1080947480969617441),(1525,4722875442960160907296),(1527,594273484292761453870071922780),(1528,8855139800492855271457),(1529,75264598415575460902961320),(1530,8965959893569615552647),(1531,8486448143090188738710),(1532,127007687237782),(1533,9187523499831867146419),(1534,1117015866649149592),(1535,8929151952371149709393),(1537,9187573055373639614631),(1538,579421832517504857890245132423),(1539,4722911480553876996152),(1542,1040432681274458250),(1543,100616052547719),(1544,12349530272),(1545,9150593969137224466464),(1547,133605360787591),(1548,120408805474451),(1551,100616052646033),(1552,1117005966950203407),(1553,544759813611972031365770264710),(1554,8633778846318163615771),(1555,1085497266528452713),(1556,129207649484896),(1558,72544183090852946040463403),(1559,1040432681274572938),(1560,8264848490437457002592),(1561,846779545692618803),(1562,8486484144393913065499),(1563,123709756670112),(1564,842273747645841542),(1565,8117553791813956362419),(1567,1094503917369958619),(1569,104576031414278396255363101),(1571,9150679558426973110419),(1572,544997684231274521),(1573,12550668445),(1574,6936818045460759527558),(1575,837753100084658209),(1576,824245053807550609),(1577,1035928530347778182),(1578,1035930730914537606),(1581,8929174493463661822102),(1583,84672462856331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16821bac1ab1071 0x53c2948a590946 0x1422257c083094e 0x1014221888b148e) (w 0x600080308887 0x112407c85bf0a11 0x110c02d800100b2 0x1de4394878b0f2a)) (q (w 0x1464173854510d6 0x13b42b489dd0b3e 0x162c2c3858309de 0x1fcc2e888bd12ba) (w 0x185c30c866d0baa 0x8ac3fd86130c2a 0x21c2a984af12a6 0x22bc47f896d06f6))) (q (q (w 0x25f407184931302 0x5a40b7823112fe 0x62c2d284a7029e 0x247a018c0830852) (w 0x55c36040598232 0x21e06c85d680b7 0x107c43b8c3f152d 0x239a07cc0830062)) (q (w 0x185c3f985870ad2 0x22bc2988953165e 0xc42d284a702de 0x2604154897d12da) (w 0x62c4bf80830852 0x2172018c0f901c6 0xc43fb808312fa 0x3e611c88388063)))) (q (q (q (w 0x8c60a9815d0d85 0x8d430985f906e9 0x1b4c3e285630ff6 0x14d426387570ae6) (w 0x5b40b78acb10ba 0x12cc041818b029e 0xb5430581468887 0x14d42b187e71246)) (q (w 0x131c0ce87cd0886 0x217429d819f0982 0xc40418483090e 0x1d741ba87d08887) (w 0x1fc03e88fa8893 0x105c12d83b305aa 0x158c1c4826f07f2 0x62c4ee859f0ac2))) (q (q (w 0x21dc29d84b312da 0x21409144938106 0x92407880b101ce 0xb742fa814d05ce) (w 0x75448181df0006 0x1a405e8093046a 0x4ac140820f00ce 0x1f545be80011186)) (q (w 0x1f2c38d86fd0dba 0x71c3b087470f12 0x174424985690b0e 0x20042fc85d50fe6) (w 0xc4430986150c2e 0x14d44b6837b12b6 0x5bc56588770a76 0x129c214814f02d2))))) (q (q (q (q (w 0x20c2d285530886 0xeca001c0310316 0x230403386130286 0x1d742d281ab1186) (w 0xe2450b40698316 0x1b643e884ab00d2 0x5bc0a787dd0fae 0x632034c083094e)) (q (w 0x23942b6862303f6 0x1b543e984ed09de 0x162c38987810e6e 0x1fcc2c3895d0b06) (w 0x256c18886150c2e 0x31243e740858b4a 0x238a042c0850dee 0x134405f823909ce))) (q (q (w 0x12ac592820f0502 0x1b743ea8b7d0002 0x1f6c3f086fd0e36 0x1d843a387890f96) (w 0x20042fc87eb0ba2 0xc443098617010a 0x14d4565806912b6 0x5a40b7853b06f6)) (q (w 0x129c214896d029e 0x62c04185a510ba 0x1b4a000c0030062 0x5b40b786f30fea) (w 0x162a034c083029e 0x2d6c15481ab101e 0x138c03484a70852 0x14d43de87c50956)))) (q (q (q (w 0x1d5c3e087c90a76 0x169400180010f9a 0x6018818b0106 0x1be2001c05b0dbd) (w 0x202dc6d902ba 0xb3a000c0310a72 0x2d640004031976e 0x1a60ae80108003)) (q (w 0x67c0cc82c11171 0x1b1c48e875c810b 0x109c00040bf8e9e 0x57425140018106) (w 0xe3445783df13ba 0x420f896d07b2 0x25fc154808312fa 0x2602071c0e30316))) (q (q (w 0x38e04180e30852 0x38a073c4290105 0x41a88083084e 0x1bcc0ae87f481c7) (w 0x21c42b987c50da6 0xf4c1e5841f12da 0x39c071800107aa 0x45432340e78106)) (q (w 0xed401941238222 0xfd440840338002 0x20c23a8877049e 0x20a095c0e70002) (w 0x50e0958001066e 0x14ec3de84ab0065 0x1f1436986070d2a 0x6743e687570f82)))))) (q (q (q (q (q (w 0x67c2608199098e 0x4ac1e983d50286 0x39c000818b0106 0xcb2019c083084e) (w 0xd4423840e78f8a 0x50e08a89948257 0x5320c5c419028d 0x7ee06c81c780fe)) (q (w 0x604188110001 0x20c01984a501c5 0x11d443b80008493 0x6124808301c6) (w 0x600085390065 0x1732001c2310005 0x55c36f40338002 0x38e1f486ae8107))) (q (q (w 0x9263c681630d99 0x1b5a127c1630d9d 0x59c36842c182c6 0xcde0b086f6859f) (w 0x11321e9c0d91609 0x77c5cd850f1366 0x19b431e860306be 0xb043d943d58002)) (q (w 0x1bbc0ae86d08583 0x6ac1d0404b8096 0x440543a18002 0x1e2c1df87a68887) (w 0x1abc56287148927 0x435b863f0002 0x15444b7859c8947 0x12be271891c894b)))) (q (q (q (w 0x1eaa276c5ad0f35 0x26bc3ce44ef8b5a 0x187c375456f8002 0x1e7430f86ec8ae7) (w 0xcdc3d945a58002 0x16fe621870c866f 0x77c07d82ed0b91 0x43d9870d16d6)) (q (w 0x1c2c0ad879c8b9b 0x15be593856e8ba3 0x175658480a30acd 0x18aa2ebc3bf1281) (w 0x26c438645f58642 0x56c38546038002 0x185610f830a8c17 0x1ed42d88b231415))) (q (q (w 0xfa42998af68c33 0x22b44d78be10946 0x10fc06584630b9a 0x21a4525840d0bea) (w 0x1c2a251c001058e 0x14c4251879d12d2 0x118c4348a4b115a 0x2caa251c001058e)) (q (w 0xfa42b4856103be 0x1adc3578809127e 0x43d98b6b0f1a 0x1ee43ff86ef0566) (w 0x22b424584630f5e 0x1baa30fc4a3090e 0x17544b0462b92b2 0x1abc28783e90952))))) (q (q (q (q (w 0xcdc0ef862b06be 0x118c4d782c70ffe 0xcde00086b7127e 0x1e4445b80e30f81) (w 0x311c5bc804a81c7 0x1ffc4d7814f066e 0x423188ad01c6 0x128c30f84870916)) (q (w 0x1e843ff85a4866f 0x121c2458531066e 0x1e3219bc4630946 0x292c31f87b30b7e) (w 0x423180e30d6e 0x16964348a4a8947 0x2f84359815b0e2d 0x123a2dfc001135e))) (q (q (w 0x175638a87d7043e 0x2e0423185bf0945 0x26ec32844a3866e 0x3ec17683e91036) (w 0x1c343da86030f62 0x16fc0008b810f72 0x2e0423184a30a6e 0x128e16385a5066e)) (q (w 0x1c2c3d3821f1421 0x118c2d284a30f3a 0x128e0008337058e 0x36c11a85fd0ea5) (w 0x15a44b08565017a 0x118c357880907d2 0x43d9878d0f5e 0x180e3dc86ef0566)))) (q (q (q (w 0x180c29b8c070f61 0x1ed43ff86ef0566 0xcdc5c087af0f72 0x4251848b090e) (w 0x2fa435985728c07 0x38c4d787ff0ae7 0x15cc4d7461f8002 0x1f122b9c0011702)) (q (w 0x15cc3ff87910d66 0x122c19b84630c06 0x1ffc2b745738946 0x122c2b987a10f3a) (w 0xcdc5c084a3090e 0x2b2c188433788c6 0x3ec0ef85c88947 0x109c3d9870d16d6))) (q (q (w 0x13ec0db456f8002 0x129412d8593036f 0x228c2b0826f07f2 0x181416385330966) (w 0x12341c8838b0ae2 0x129619b8427081a 0x19242e583d50061 0x2fa2018c1df0ca6)) (q (w 0x126424b8be1077e 0x17521eac0010b66 0x10bc25283d50062 0x103430282e70ade) (w 0x118c19b84270ae2 0x125e07d89ea8063 0x2da41638533036d 0x286415087510532))))))) (q (q (q (q (q (q (w 0x215c24c86530c3a 0x1e74231870b02aa 0x15c4206860505ce 0xcdc21786ed084e) (w 0x87c3d341b78002 0x118c0dbc899036e 0x15c4206860505ce 0x10bc376870b02aa)) (q (w 0xcdc21380310f3a 0x2e1432140318002 0xa641af82e7089a 0x1f04379888d07d2) (w 0x1e843c888b71172 0x118c01884890f5e 0xcdc215842f084e 0x13941a640318002))) (q (q (w 0x38431483bd0662 0x26b4187830d044a 0x2c405985310f6a 0x27ac30985d3024a) (w 0x1c343d880fb02a6 0x1df4397878d0dde 0x10bc2b884270f5a 0x125a058c00105ce)) (q (w 0x58444c40b38002 0x1b7c38b80e1843e 0x14c41ea86490166 0xb9c21785710162) (w 0xb9c0db40b18002 0x10bc376870b02aa 0x12341bd80b10f3a 0x14dc2b8840d0c0a)))) (q (q (q (w 0xcdc21384630062 0xb9c07040b18002 0x1ebc379888d01ce 0x2c424584890a62) (w 0x109c217842b0062 0x4231840d066e 0x2c600087f08063 0x2ce0008acb13fd)) (q (w 0x55c37181430d81 0x265411840e182a6 0x38436f8655022a 0x52c03b800281c3) (w 0x38645080e101b2 0x184a092c2a10dd9 0x22720a1c06b11a2 0x1b1a0dbc0db112a))) (q (q (w 0x1e32118c6d50356 0x42f643378c56 0xf5641a86be869b 0x125e0da80dd1309) (w 0x252a252c6af0f65 0x159c4278357046a 0x1d4c25283e90d72 0x129600084b30f62)) (q (w 0x1862272c1051195 0x28ac317456f86ae 0x1e5c3a786eb02c2 0xa3a2b9c0010f1a) (w 0xa3e12a8b530366 0x2b1a2c9c21f0e91 0x313c5b745d3820a 0xa8c2c245d58ed2))))) (q (q (q (q (w 0x10242098a668b0b 0x6140968b388813 0x4142e98149029a 0x1f440d5875c825b) (w 0xc43b68a4a8827 0x1da40ad8c128ba7 0x180e24587fe8bdb 0x1ddc2ea85ed0e0a)) (q (w 0x2e122f6c76d08c6 0x1b9c32982e70542 0x103421784990c0a 0x1da4382815b08c6) (w 0x15c442a874b0002 0x18ae2458a608c33 0x174c3b685ed0c32 0x9ac17b45d38062))) (q (q (w 0x1f342d680e28bdb 0x435c40e38f42 0x118c0718a4a8c33 0x18f63ab8a4a81c7) (w 0x159c30080bd1471 0x1abc1f485dd12c2 0x279a336c00108c6 0x44d746b38002)) (q (w 0x2f1a3a4c78d0e53 0x1e343cd879717c2 0x16fc3da47918002 0x44568bc70f43) (w 0x2f2c0a347e788c6 0x18fc4cb80f11466 0x118c35783e90d6e 0x56c3d947eb8002)))) (q (q (q (w 0x1f9c0a787eb0e2a 0x1ee23f3c8ad0546 0x438d87df14ae 0x1e740ad8bb28fe3) (w 0xa8c3f3870b0f4e 0x1e4445684630fe2 0x1e4629980e30ba6 0x56c29985d70eb9)) (q (w 0x1d3c3b087030ea6 0x407184630f22 0x85c61385848baf 0x2d945f089e70d72) (w 0x1e343cd874f0f26 0xc4235cc001115a 0x1e4600082a31456 0x52a3f3c4630e51))) (q (q (w 0xfa447f80cb047e 0x1fae23186af0fd6 0x1fac3f8c15b0e29 0x118c25287e7029e) (w 0x2a7447d44a5915a 0x23a44e2807700e6 0x1b3c0e98195134e 0x85c10e855112aa)) (q (w 0x1eac3ce815b0f22 0x1ae42e984a50e16 0x12341c583910bea 0x22b423184b3143a) (w 0x1ca2252c5d701c6 0x1294381875302b6 0x12960718463115a 0x22b43c68be10e91)))))) (q (q (q (q (q (w 0x221460387b48d73 0x445687b90f62 0x1d2645687290e17 0x22b43f587f10e15) (w 0x1ae43a485d1029e 0x174c07185d7094a 0x295c3ae45d188c6 0x1ae42e887030ea6)) (q (w 0x38c4568463094a 0x161430b40e38002 0x1d3c5b28829094b 0xc422e8c79309c6) (w 0x2f540d584e3094a 0x6743de87cd043e 0x2174073819f0332 0x2e04212847f0906))) (q (q (w 0x18f407185370a62 0xb5442286f2894b 0x1c44446856302a6 0x292c0a784c1098e) (w 0x1e5a252c5d3094a 0x17463cd8bd30ba2 0x175e45684630f41 0x1fbc30b81ab0b09)) (q (w 0xa8c5d988290f62 0xcf6065833c8c7b 0x21fc10980671842 0x2ecc4a688ff0ca6) (w 0x87c31e87b916fa 0x22b42e884630bae 0x1d7427185928baf 0x175c3b087530eb2)))) (q (q (q (w 0x14dc23185310ba2 0x164e25288ad01c6 0x1ed22e8cbe10f19 0x51a2ebc71702b6) (w 0x1b440658821110e 0x1c340a981570dde 0x6ac381463d829e 0xcf427180670be2)) (q (w 0xefc38d87130dbe 0x18f40ad8161179a 0x14c42e885d7043e 0x38c29b80310b26) (w 0x1e5a071c4a5115a 0x43cd8bc70a66 0x1ee45e387b4894b 0x187c3d345938002))) (q (q (w 0x1f7a2f8c2a31766 0x14cc2c985f114aa 0x22b42458463094a 0x129600080e3090e) (w 0x1d4c29988030eb9 0x22b4252874f0ec2 0x129600080e3090e 0x164e3ce866d0f65)) (q (w 0x164a19bc7ff066d 0x22b423188ff135e 0xcdc3ff80010966 0x2234243848b08c6) (w 0x129407185d305fa 0xcdc4d78752866f 0x38c24388ad08c6 0x2e409643378002))))) (q (q (q (q (w 0xb7c51e88070a22 0xcdc17e810505c2 0x2d52096c0e30ba6 0x174c17e812d029e) (w 0xcc32440e381c6 0x7360e581cc825b 0x1a94072807702ed 0xbec0a68adf028e)) (q (w 0x158438f86050832 0x127c20688a304a2 0x38c2e980850ae2 0xcde03b80e484a3) (w 0x8cc0e7808900e6 0x8ce26b8b4116d2 0x10640a68adf066d 0x228c2b0871f0d4a))) (q (q (w 0xbe404281770466 0xcde2b8860505f6 0x12963c685b30ae5 0x256c0acc1591131) (w 0x50c46045118002 0x2c8c5b589ad0096 0x14443d987b50da2 0x8cc5b48299094a)) (q (w 0x50e000853d09ae 0x50c2b0871f0315 0x2d7c128853d066e 0xbec17c82e708c6) (w 0xe4c1c585710c0a 0x109c2e9840d091a 0x2d045f9414381c6 0x38c21781428317)))) (q (q (q (w 0x8ce21380e28287 0x256c0ac804b0add 0x1dc51d42518002 0x23c4d38073027a) (w 0x13840e98251066f 0x74e1c9838b08c6 0x6ac4d6804b1149 0x5644ad87530f62)) (q (w 0x10640a5815980ce 0x40bb895b0aca 0xb540ac814884a3 0xb9c4ad817704a2) (w 0x2da40e783370002 0x14c40e6851503a6 0xe4c1c582e708c6 0xbec5a0842f091a))) (q (q (w 0x14dc206860505f2 0x50c13c85d30466 0x29820a1c0e30ae2 0x50c24582fd111a) (w 0x1ca2071c5d301c6 0x118c0ad87770b5a 0xc438285a50ed2 0x1ddc21685d48287)) (q (w 0x1db40a184870912 0x292a0a1c03108c6 0x292a0acc689098e 0x50c07181590982) (w 0x29ac16c897682b3 0x49c02980df03d6 0x91c3448597150e 0x14c09341cd893e)))))))) (q (q (q (q (q (q (q (w 0x125c0db4053950e 0x73429e80e30286 0x2c420dbc0e30286 0x314123818f09b2) (w 0x1c0058c4707f2 0x3160718159036e 0x2cec15c80091535 0xca421f80cf178a)) (q (w 0x5642fa8537091a 0x3140f2840904aa 0x2a1a062c0e30286 0x50c06282fd020a) (w 0x18744c140c581c6 0x18143b9865305ce 0x118c20685330932 0x56c42a80c50ae2))) (q (q (w 0x401887690e0a 0x15841f48850819f 0x1c140ad80cf0966 0x1dc41af857108c6) (w 0x21543b487650ece 0x401880c5084e 0xc43b680c50c56 0x1dcc10f8898819f)) (q (w 0x103430282e70a62 0x1c142d2876902b6 0x33c018857108c6 0x18aa067c001018a) (w 0x31401880cf0eda 0xbec1478b408063 0x125c0c4805305f2 0x15c453383f9073a)))) (q (q (q (w 0x7945a98732819f 0x95453380cf0966 0x3140188571073a 0x4351403181c6) (w 0x33e000849c818b 0x1142071c0010931 0x422641438002 0x63e000849a82b3)) (q (w 0x20ca0dbc00108a5 0x41d341cd8002 0x8ce00083a883a7 0xeaa123c0010749) (w 0x444c42518002 0xa3e000899884f3 0x202219bc0010bf9 0x42ee438b8002))) (q (q (w 0xe7600086b68727 0x169a1d2c0010d79 0x44e343a78002 0xeae0008a2c8753) (w 0x17da204c0011019 0x4537444d8002 0x114e00085e288a3 0x206a24bc00115e1)) (q (w 0x446d44998002 0x127600085ee8937 0x1722252c0010ca1 0x45ba44d78002) (w 0x15be000868c8a23 0x17aa2b9c0011725 0x41d745938002 0x165e0008aba875f))))) (q (q (q (q (w 0x2f1a2d2c00117c5 0x45d245a78002 0x174e0008bc88b93 0x208a2eac001180d) (w 0x446a45dd8002 0x17ae0008bee8bc7 0xd22f7c001157d 0x438040358002)) (q (w 0x42600081088be3 0x2a322fbc00117d5 0x452845fd8002 0x6000810a8c3f) (w 0x2a2a085c3dd156d 0x23f45cd43dd90ee 0x3ec26b463d9062 0xd7c0ef849c89af))) (q (q (w 0xedc233818e8ca3 0x1a3642580ce8cdb 0x1a8e00386bb1621 0x1a960828167028d) (w 0x2512279c1c109e5 0x2eea35bc46305ce 0x18b235cc61d10fe 0x208435dc1470202)) (q (w 0x1cc31646bd97b6 0x1af436d470180ee 0x1bec0ad871902c6 0x1bec065814f02c2) (w 0x30c31646bd82c2 0x14dc3e940c7818e 0x84c1c38233099a 0x1e6436d82210bfe)))) (q (q (q (w 0xe1e08a8acc8443 0x2172385c38d015d 0x1edc3e4871f8872 0x1f240ba47338d7a) (w 0x1d2639986bd0f6e 0x1b6c0ab88cb0e31 0x8843ec47918e92 0x1a0443286371062)) (q (w 0x1f742ff8033074e 0x1f841eb83cb0b5a 0x129c1da843b1372 0x1ccc35e87b70f92) (w 0x1e4410e81050eea 0x1b6c0a781570e32 0x121c32b42218e92 0x1af43db821f0fba))) (q (q (w 0x54c38c815d0db6 0xb6a1e5c2210df6 0xb9c50242db83aa 0x184c340830b0a8a) (w 0x16c43f080330566 0xed41ec840f0862 0x121c32b84a70fba 0x1edc4db814f0f92)) (q (w 0x1c640ae86db0d7a 0xf2c11086fb02a6 0xf2e29180ae8443 0xf2a35ec1df0751) (w 0x5a430443cb86d2 0x1cce08c845e8c13 0x23da2a5c54b10f1 0x284172474994d6)))))) (q (q (q (q (q (w 0x18c40e9479184a6 0x1e8615d82908c63 0x36408887490529 0x7fc100808e8e93) (w 0x1f4e2d98b728f7b 0x1f9e2d985b10f69 0x1ecc3db85fb0ea5 0x16cc3d6877d0f62)) (q (w 0x6640ce87d28bf7 0x16cc3d947eb833e 0x167417d87d28fdf 0x14d43f347f592ae) (w 0x14d45c047f7884e 0x16b43bb47f78fee 0x200e27d87f48ff7 0x1d4a403c5b30f61))) (q (q (w 0x16cc3db48098b66 0x20362d687da9017 0x1f4a407c5ad1669 0x17ee2fd82bb056e) (w 0x1e963d28b9b1849 0x173240bc4271701 0x1fdc530848b0b66 0x118c42b87eb115a)) (q (w 0x1fdc2d9878c8b9b 0x208e2d987ac9037 0x2ac3e982bb1079 0x22b4451856104da) (w 0x15fc2ca82990bf6 0x14c4299853f115a 0x17ee42a87e7093e 0x1a1e45686870fe9)))) (q (q (q (w 0x22b23fac1ff0bf5 0x15242fd48338856 0x1f9c440859b06c2 0x173452c45fb8fd6) (w 0x1fac45685fb14c2 0x17ee42a87e70a62 0x154411a89cd1011 0x202c2948b670d22)) (q (w 0x15c42c68591065a 0x21542fd85690af2 0x14cc40387eb115a 0x20cc3f385310fde) (w 0x1bc19886208bf7 0x83c10984d503c2 0x19c41f5887f0b8a 0xd7c28489470cee))) (q (q (w 0x46435f46718956 0x19c442b888106de 0x5fc12185b30efa 0x1fbc411881b0fd6) (w 0x6ac10b837b0a62 0x19c63f38533100e 0x84c26a839f0a11 0x1a4c43f88150ce6)) (q (w 0x6ac33885570d2e 0x12ac40d89cd1012 0x14c43f78533100e 0x16821cfc2170fce) (w 0xd7c42b88811876 0x1a4c339850906b2 0x15441cf82350aae 0xcb440585290956))))) (q (q (q (q (w 0x15e42b8858d0b22 0x206c3f588ad0ad2 0x14c43f78533100e 0xe7e2fd88330fce) (w 0x1f9c2a7854d0d0d 0x22b440185508a9b 0x153455986718fce 0x1fac45685fb073e)) (q (w 0x173442a439f8fce 0x166c338832d08f6 0x22b42a8858d06a6 0x263c3f385310fd6) (w 0x16722e6c39f0a32 0x1f9c2a7854d0fea 0x6ac120868e8a9b 0x153c54188088a9f))) (q (q (w 0x12ac10b885503be 0x1b422a7c8071016 0x8442fdc06b0b66 0x2eac2ab869710fe) (w 0x206c3f587e7046a 0x10ac4934671842e 0x15541ac885707d2 0x24fc476850f166e)) (q (w 0x20240d5820f0bd2 0x206c3f58671139a 0x16442bd8569042e 0x15342b8880b0956) (w 0x22b41cf85190b9a 0x14c43f78533100e 0xdec53046718fce 0x1fac2ab8239142a)))) (q (q (q (w 0x201c40584ab0a7e 0x6e440481d902fa 0x19c40ea88530fa6 0x15a42b885910a9e) (w 0x1f9c29985310fde 0x14642e6854d0af6 0x84a33bc8ad073e 0x19dc34b887f0bf6)) (q (w 0x214c0d587d3045e 0x85c403881b1012 0x15ec2b885910a9e 0x14642a68569115a) (w 0x14c43f785cd073e 0x19c40ea87e70a66 0x17ee2fd881a8a9f 0x68c338c0db0529))) (q (q (w 0x21fc2fd82130cef 0x8d45d585570d2e 0x202c255854f139a 0x15a42bd85710b22) (w 0x14642e682170a9a 0x14c440387ef073e 0x1fac3f388ad0a66 0x1536210899a873f)) (q (w 0xe7c3f387eb115a 0x1ccc45f88548a9f 0x12ac2aa86970b96 0xfa407882e70ad2) (w 0x2c1c1ef859b0fde 0x2bec3f5853108b6 0xf7440583e5071a 0x22b43f387f71292))))))) (q (q (q (q (q (q (w 0x74c33a850e88b7 0x1fbc255835f03be 0x206c3f388550a62 0x8e460888088b9b) (w 0x155c0be81d9142a 0x24fc476850f0a12 0x12ac1af81d30c66 0x16440dc85310fde)) (q (w 0x166c3e981770ad2 0x173417c82fb05fa 0x116c42b842f0b42 0xe344058533100e) (w 0x25241f283dd06f6 0x14fc45687f70a9e 0x258c1da881b0fce 0x6e61cf83510fd6))) (q (q (w 0x22b40dc854d0bf5 0x6e63f5839f0fce 0xf5c438439f883e 0xf761cf81b90b5a) (w 0x6e21f2c6b30db9 0x674407445b92da 0x2a8a2a6c19f0332 0x16b43b0454f8906)) (q (w 0x15342a7845a8b9b 0x219c184445b8372 0x116a2fdc2a10356 0xc0a22dc1b9084e) (w 0x252c3b0467592e6 0x1a1e3f9884f0b12 0xc2432b821d0db9 0x17e435083098b12)))) (q (q (q (w 0x53c34386171296 0x166c2b483dd094e 0x173456585a105ce 0xe5a2c4c1b9084e) (w 0x1afc172804900ae 0x159c1f481b701e2 0x13843208589046a 0x13b41af84b3065a)) (q (w 0x7240e88a4f0fee 0x6542a6839f0cea 0x24dc1a984c909fe 0x6e41ee8427101a) (w 0xc22024c45b0b42 0x2b2c024861b0d52 0x129c0a78675149e 0xb9c2cd8569126e))) (q (q (w 0x7440ca84e10b42 0xf7426484ff0392 0x6e422d842706a6 0xb5409483028093) (w 0x1242778b150be6 0x168449b83dd094e 0x132427f81950966 0xd4c0dc845b084e)) (q (w 0x1f52024c1b90852 0x12429981298b5a 0x1fea024c1b9084e 0x273454782350c7a) (w 0x10a437e41d1842e 0x30840e885cd0bf6 0x203c11781cb0b5a 0x14cc10b81ff0252))))) (q (q (q (q (w 0x168417380490aa2 0x129c0a787f7126e 0x116c213880d07ba 0x109c2a68ab90372) (w 0x153452585310372 0x129a024c1b9084e 0x205a094c16f07b2 0x265a024c1b90092)) (q (w 0x88c2e041b988c6 0x88e2958a7483a3 0x20443c80a70299 0xc26068800b000e) (w 0x78a1cfc033147d 0xebc3a543dd822a 0xe7a22dcb7f0ede 0x1ab438644ed8092))) (q (q (w 0x2362277c0490ed2 0x1626024854d8066 0x12418645cd85ce 0x1c06b8a5a8bf3) (w 0x185e07d88be8bf7 0xe9a31ec2b30dd5 0x14141ce4675917a 0xdc61b884608a0b)) (q (w 0xb0a343c97b074d 0x4c2161c59104ea 0x19cc1d34131816a 0x1a460b6885a8d1f) (w 0x5d2349c11910c5 0xefc06746978e3e 0x66c2bd89228d53 0x13c60df84f08af7)))) (q (q (q (w 0x1a1a38fc27f1729 0x1ac416e468786be 0x266c2a846b185be 0x1f9e0a780b08fa7) (w 0x84c10a8c2d0669 0x1fae5258a16866b 0x1d842d489210eb1 0xef41dc86288fdf)) (q (w 0xef602480b08773 0x1fde0ab87f585da 0x117a3fdcac9028d 0xbec5ef480388ea) (w 0x85c1cf480785f2 0x202e024839c9013 0x1a3c287480d91da 0x203e15187768d1f))) (q (q (w 0x205e1c381e71469 0xcf21d4c2410751 0x171c4e5481b80f6 0x1f640ef85928b8f) (w 0x18c42a248238eea 0x46c52289008c63 0x171c4c148338016 0x20d619087fe8b8f)) (q (w 0xb8241ec1691315 0x2a5a41fc2fd020a 0x1fa2219c4330872 0x2ce40a647e985fa) (w 0x106e20d8b9890a3 0x10c242ac8b50f61 0x2af455b4431936e 0x120c17d831e90af)))))) (q (q (q (q (q (w 0x1c2e1c2870a863f 0xe9207ac0f50e29 0xb9c058485b8092 0x2c8c3da48638092) (w 0x256c058460f8c1e 0x1408e8c2290cf 0x21ae10f839e90d3 0x8ca43ec2bb177d)) (q (w 0xd2c279488b8786 0x71446b8b6089e7 0x22960128bf49133 0x22b63c881fd1671) (w 0x7f444c8b411121 0x9cc0e28255130e 0x22b45c189aa84e7 0x2960058791014a))) (q (q (w 0xa4414b8273150d 0x136c54d427384aa 0x29414b8273104a 0x2d02052c255000e) (w 0x12cc28a880503ca 0xa5c14881c509b6 0xbec00444db84aa 0x7142b18275098e)) (q (w 0x145612a82970522 0x49c2c882d90589 0xa5c0e282730a2a 0x954148856304ea) (w 0x2d1c17d8052824f 0x71405281270306 0x158c13a84c7052e 0x36c12a829109b6)))) (q (q (q (w 0x2960cd885280a7 0xa2a093cb211551 0x102c17241838236 0x117c1b780570e8a) (w 0xb6608e847508ba 0x13dc0d9841b16a1 0x1b5a172c2bb032a 0x87c10e87d70fa6)) (q (w 0x106e4348a268817 0x31320c1c00b0305 0xae414644db8fca 0x19c2066c0cd0362) (w 0x2f9a146c1b10576 0x107c43842b9843e 0x15862b885608a2b 0x9322bac3270ae9))) (q (q (w 0x1c62a424d856a 0x1f4e23d8aa28f23 0xec2402c10118a1 0x16c44c143b1800e) (w 0x21a6243897290a7 0xd2354c5af0d51 0x1444a40358b56 0xa2e005828a90e3)) (q (w 0x298a1efc88d07bd 0x16bc2f7489186da 0x22560038c528bdf 0x312070c14f01c1) (w 0x12ec27840c58b56 0x16ae2d985c689e3 0x282a219c43b0865 0x16a42fe45b18b62))))) (q (q (q (q (w 0x171e08a87e48b67 0xb922fec00b102d 0x85c20542e590fa 0x16fe02485be8817) (w 0x187a2c2c5ad0b09 0x12418745ad8b5a 0xd62bf80348c3f 0x17523f2c3251069)) (q (w 0x1d2460845d58b52 0x16be2d785f68e93 0x20422fbc0d50d45 0x1f0420544a18942) (w 0x1a8e08386b48817 0x134235ac21909e1 0x2b7422f48118976 0x25b23f5c4750fd6))) (q (q (w 0x3ec386481790ee 0xf5c2038a22906b 0xf5e61b88771486 0x13143e480310b35) (w 0x80c01c487d898e 0x18fc0dc40398402 0x20c41da85e9094e 0x1ac36c41b98ca2)) (q (w 0x17a650689428403 0x1dda44ccc4f0ed1 0xe2a456c6e70566 0x70c4e842a98552) (w 0x203e407874a8387 0x22be3ae82a30fbd 0x1e6c3dc85af0fbd 0x2e4410189d2916b)))) (q (q (q (w 0x22de11580b08407 0x1e5c3758c490f35 0x15dc4f148bf8f26 0x13ae27584f08aef) (w 0x230e43b8a5912d9 0x1b42466c167181d 0x233e5e6870d02ae 0x234614c80db0521)) (q (w 0x25aa46aca6b1535 0x25b246bc4871316 0x12cc2b348d9936e 0x95e12b83f91532) (w 0x236e3ad891b0fb5 0x2172473c35f03a5 0x1c22474c4870e22 0x77c3ca48f385da))) (q (q (w 0x23de0ef85968f2b 0x23f63ee891d0db5 0x25b23a0c3c30e81 0x1ee248ac31f033a) (w 0x56c37e86dd0d2e 0x246e3e6815302ae 0x247e07d82ed0b2d 0x24863dc81630db9)) (q (w 0x602475c00711d5 0x1ca42048af908d2 0x249e15986de8303 0xdf61be83830a11) (w 0x13460e081bd09a1 0x1fe249ac4b11049 0x56c37740c18182 0x54c38647f98dbe))))))))) (q (q (q (q (q (q (q (q (w 0x1dba4a0c7f902c2 0x1d6a4a2c7710956 0x77c413492f925e 0x25265698972928f) (w 0x2cdc02083330c41 0xdf41a383ef07d6 0x1abc255899704a2 0x19cc31b835f11ce)) (q (w 0xcce1d28641074e 0x102213cc15b04f1 0x211a0afc3c102be 0x19d42a34347829e) (w 0x7e42ec836486fb 0xa521b2c4bd06fe 0xecc01583eb92ca 0xfbc01183ea87df))) (q (q (w 0xfae4ad839e8047 0xd9c1c489d3153d 0x275c5fd438992f2 0x14ec00281e90522) (w 0x14e40f941e98a6a 0x7a401d85910512 0xcfc029853b00fe 0xee21580dd12e2)) (q (w 0x14d406e8c030529 0xf2436941e98a76 0x21b41b3832d01ce 0x2ca41da802303d2) (w 0x102429a842b01ba 0xa641f540238092 0x8e29a80490046 0x87c1da866f01cd)))) (q (q (q (w 0x21b4215839f0812 0x12406e833f1652 0x1e601180790a6a 0x280c30d83b50d19) (w 0xca43e283791052 0x25e410140e7800a 0x39c00483d11406 0x2ca421583f50a72)) (q (w 0xaec03c80dd12e2 0x14d40248299056e 0x17a414840238046 0x14ec06e8971052a) (w 0x8c45c40798a6a 0xbec23d85a081cf 0x21b40148a610a5a 0x1e4535867101ba))) (q (q (w 0x280a011c02301ce 0x25c400383d10712 0x298421580dd1652 0x1e621380230f5e) (w 0x25c4003803b153d 0x114201dc07901ba 0x12ac43389630d0a 0xfd41b387b70766)) (q (w 0x12429c87b30076 0xcfc29d87b10a6a 0x109c01187af14c2 0x1e406e897107d2) (w 0xee02483928047 0x8e1a3807f0045 0x168a03cc2b51785 0x39e1808139040a))))) (q (q (q (q (w 0x25c20f4c21f0bdd 0xd8418141f381ba 0x213435442058b3e 0x1ae41c942899052) (w 0x2c242938606856b 0x5121a3c3f508ba 0x19fa1bcc10300e6 0x183a1c4c1030202)) (q (w 0x59c1bc43ef884e 0x2f407889c28a4f 0x176608a862c8a5b 0xd362ff834d0421) (w 0x235c20880610a5d 0x121c25389b707b2 0x10462ec814880c3 0x14be44787011042))) (q (q (w 0x18b22f4c1071195 0x11c424045ef8bc2 0x1244354481950a 0x19be15981610c43) (w 0x13aa096c0490259 0x9ac0fa84050696 0x15341cf838b0bc6 0x4b407180cf0702)) (q (w 0x58402487870e86 0x13aa096c66f0566 0x7d4202834b076e 0xe2c2f1840904d6) (w 0x1d0c2a68b6d073e 0x58424a80490f0e 0x1bea1dbc6fb0566 0x124394412d825a)))) (q (q (q (w 0x19be4ac86fa89d7 0x2e9a33ac3050129 0x1a16024854d05ce 0x86c34282a10ce9) (w 0xe4c2e587c70432 0x1a163ec81df0092 0xc3c1738ba91165 0x1084530842b0d0a)) (q (w 0x1241c9861d0f92 0x2e8c2cf4421858e 0x1d7c17382990346 0x114c18783111046) (w 0x1241c9861d02c2 0x10843f04685858e 0x13ec4b3442182c2 0x85c5328b3d0d2a))) (q (q (w 0x10843ba87e10f92 0x5840248409076a 0x75448444fb88c6 0xa6433881a30b26) (w 0xc3c188875f05ce 0x10843ba84fb08a6 0x1bec0b0866f08c6 0x1241c9861d025a)) (q (w 0x2d3c20d44218a62 0x1e642c9802303aa 0x1adc33889cb0346 0x22f4173821f08c6) (w 0x1e6220dc049074e 0x1dd434285af0a72 0x114c14c875f0836 0x1f7410f886b0b92)))))) (q (q (q (q (q (w 0x1bec0b080490842 0x19bc231812d0fc2 0x1e641048686825b 0xbdc13185350502) (w 0x114c2a682190436 0x14843ec83930c02 0xb1c17e85a10a32 0x1c6423187c70e86)) (q (w 0xa8443587dd08d2 0x1022104c04902c2 0xba456c86230776 0xa840b084530a9a) (w 0x21ac29a87dc8837 0x1e6402482a10843 0x119c10487750836 0x1f1c3c3874308ca))) (q (q (w 0x1ea44ac804902c2 0x245a104c12d0df6 0x18a42e081f10cee 0x11942338865078a) (w 0x102414c82af0556 0x21ac2e48729074e 0x1e1c3a185350fba 0x1ea40b080490f8e)) (q (w 0x8243af812d0df6 0x15442c78a888837 0xed420444fb8a56 0x1a5410b82e709f6) (w 0xadc15d83111432 0xcc30981610532 0x2e9c53042bb8092 0x1243e4872908c6)))) (q (q (q (w 0x14fc1db82e70fc2 0x1bec20d879902c2 0x10242328a288a43 0xc341558ad90e52) (w 0x1f1c3c387430a42 0x212c33680330c26 0x1ea437d8161074a 0x12420d8799025a)) (q (w 0x7c433b820e861b 0x11941dd86288a43 0x212c33687290812 0x1484058458f874a) (w 0x1241d388650432 0xaac18683108a43 0xcc30987430b82 0x14843c387c70b1e))) (q (q (w 0x1f843d480490576 0x106c3cc853f076e 0x58409682090ebe 0xabc1cf412d8df6) (w 0x16bc3ee42098436 0x106c3cc8209025a 0x4b637d81610092 0x17c2157c3c90811)) (q (w 0x36c35c42bb8092 0xaec150875f0726 0x87402485390bfe 0xc3637d86db02ba) (w 0x124298886b0fb9 0x14c43ee439f8442 0x52408a88b30b92 0x303c21887010c5a))))) (q (q (q (q (w 0x1d7c3f0816f1616 0xe7c14c82a10566 0x1edc11087c9061a 0x22ca186c6fb025a) (w 0x25433a834d0862 0x1f243e3877503be 0x12410483930b96 0x1f84150875f0a42)) (q (w 0xa6418687d90566 0x1bec09687b70442 0x2d3c6078410812b 0x19c2ff81d502de) (w 0x2c4109820f05ce 0x1241c9887f0442 0x19c40d1812d0f6e 0xa843af8299012a))) (q (q (w 0x1c0404640958df6 0x14cc0b7801f112a 0x8743ee86db07c6 0x19c404a8217043e) (w 0x1bec14c82a10ebe 0x1c0200fc12d0f6e 0x3c40a3814901a6 0x5bc32b8463132e)) (q (w 0x230443586db0fba 0x18741108399003e 0x1f641d286410726 0x4b43db8049061a) (w 0x1241108420812b 0xe7e0b78856869b 0xb821d2c7c910ad 0x1ac40ea82530bb2)))) (q (q (q (w 0x19c40d18915041e 0xb9c1d281691166 0xe7c36d821d0162 0xacc3af87e10046) (w 0x1e641a682990542 0x8843e487a9012a 0x21fc37d812d0f6e 0x256024830d0726)) (q (w 0x1dd4173811909b5 0x1c6410e84970162 0x1240b781690db6 0x25409687b70442) (w 0x1f84150875f0046 0xe9437d834d0566 0x1bec1a682b30fc2 0x22ca107c12d0f6e))) (q (q (w 0x5bc32b805908ee 0x153436d87dd05ce 0x83c00f88c110d6 0x4b43db8221012a) (w 0x7e02483930c3a 0x1f2446086970db5 0x1240198613003e 0x153c4dc40958442)) (q (w 0x2cc2096c01f0f92 0x1e6402688fd185e 0x1a440b688451582 0x1f7400f87c90d2e) (w 0x1f84151875f025a 0xa6402483a7117a 0x25600f843b012a 0x5ac5c780c70d75))))))) (q (q (q (q (q (q (w 0x17ba063c01f1042 0x7c0b5882110e6 0x83e10e87f6825b 0x4b436d821d0161) (w 0x1c6430b8774825b 0x5ac06385cb0a5e 0x14c436d87d90726 0x1ea400f8049043a)) (q (w 0x2c411085c90fba 0x12409682210092 0x88420440b18442 0x4b602480950f6e) (w 0x1f74096853517fd 0x22ca096c6db055e 0x7c0b580c70a5e 0x1edc110812d0162))) (q (q (w 0x147200fc049012a 0x144c2d040958706 0x31e02485968163 0xe9a096c15b0ae5) (w 0x16042a642218092 0x256c41842af8092 0x8f41f6855a861b 0x19e433d85b50bca)) (q (w 0x6fc2a0851f142a 0xd2401f801903ee 0x21fc57a82150b26 0x23b41d388150726) (w 0x12ac347837f073a 0xd362a98a96847b 0x277428c821f0a85 0x126401985690d02)))) (q (q (q (w 0x1be427185a9084a 0x1bf437986eb0a6a 0xad21c1c6f5084e 0x14ec1c142b58092) (w 0x1a044a843838dd6 0x1bf42d485190066 0x1a0c25b84a6873b 0x6ac4f48585029e)) (q (w 0x1bf427186e51596 0x1a9c50784a6873f 0x16a44f4858b029e 0x53c60843a589c6) (w 0xe4c30e898d061e 0x87c1cf83a50532 0x109c37e85a9073a 0x30fc1c183990062))) (q (q (w 0x2a5a1c9c6f50de6 0x107c21283930de6 0x14c437c4393884e 0xc3a1c9c5370726) (w 0x187417382fd0106 0x74c28c863b0b42 0x87c1e1806b0c62 0x20c09486c08107)) (q (w 0x20e2d486f306be 0x4643308afd0fd5 0x217404186ed05b2 0x1be437b86fd083e) (w 0x1bcc1c183930a66 0x2baa041c427084a 0x109421387eb07ea 0x1be43a086c085b3))))) (q (q (q (q (w 0x1b7c28c852911b2 0x23dc17382ed0b42 0x1bdc4b680330d02 0xe4c04186e70706) (w 0xb64078842508e2 0x14cc37c42d98de6 0x1bf416c85a9061f 0x1ac36042d9884e)) (q (w 0x1bcc1da83d9093a 0xbb407d8812873b 0x252409486df0d82 0x77c10f839d0de6) (w 0xd7c04186e7083e 0x1bdc1c182d90dda 0x1094379885d0726 0x812041c30f0092))) (q (q (w 0x1a2427e86c1136e 0x1a045658569123a 0x217401985e30932 0xe0c379896d084a) (w 0x138c2d483930966 0x1bd421386fd0df2 0x8943f342058106 0x128431482e7094e)) (q (w 0xcc442e831f1246 0x9a42b4856b139e 0x18642f184990b8a 0x109437886e90dc2) (w 0xe0c379896d06f6 0x1bf437c84e30b52 0x81400f84ab084e 0xe4c37b80830dea)))) (q (q (q (w 0x146c0ed850a844b 0x273c19886290b82 0x9a4268856b0ce6 0x178c24c83a70b8a) (w 0x12ac11286e70c32 0x16a42718205003e 0x1bc437486e10df2 0x1bdc379896d06f6)) (q (w 0x20c37a83830726 0x2a8a0edc4270dfa 0x896379820590ba 0x159c20c82911595) (w 0x15bc1c582350532 0x16842b4804905ce 0x89442e85291186 0x1bdc4b684250dce))) (q (q (w 0x1bf404183930966 0x89637981db084e 0xa644d5841911a9 0x15a4024838b1596) (w 0x109442e82051186 0x20c1c984b312da 0x1bcc0ed84270dfa 0xc144fa4083844a)) (q (w 0x12405941db85ce 0xce02480328167 0x24f2095c12b0061 0x237437142258a32) (w 0x1fe4134cb8f010e 0x7a16cc14f0096 0x27dc282430f962a 0x8ca18fc2410752)))))) (q (q (q (q (q (w 0x292c52443318c76 0x14d423a83d68707 0xe7611f814c8727 0x3a1cfc60d050d) (w 0x11c2007cb63166e 0x274a1d2c03106a6 0x22444cf43a78062 0xf5e2b1801e876f)) (q (w 0x18521f6c8eb003d 0x1241be44118092 0x106e59987d686fb 0x1086118806b16c9) (w 0x1ca2100c2010f2d 0x125e02482a91266 0x97a1fac3f5003d 0x159400f425f8aa6))) (q (q (w 0x1286258801e893b 0xc42258c55f003d 0x12418543118092 0x9762a9825c8617) (w 0x33a1fec55307f9 0x12407140cf8092 0x12de2b8801e81c7 0x162a26dc0490b0d)) (q (w 0xfcc00f44fd8092 0xfe61fc801e87e7 0x1512289c55d003d 0x1242a1451d8092) (w 0x63e024818e8a3f 0x7a12ac255003d 0x1242a3425984b2 0x14be2e1801e8a43)))) (q (q (q (w 0x23922a0c5531255 0x26ac00f45438092 0x151e02488588a8b 0x7a19bc049066d) (w 0x261400f454d93a6 0x157e4ed801e8abb 0x7a2b1c575003d 0x1241c54565943a)) (q (w 0x159e02486188717 0x29722b8c73d003d 0x2a0400f45738aa6 0x16162a98a6c8aeb) (w 0x2a8a2c3c553142d 0x12456b458b8aa6 0x16a658d801e8b2f 0x10222e1c55314b5))) (q (q (w 0x12448c44098092 0xe8e2a983a28bb3 0x1142226c0490899 0x228c00f44518092) (w 0x17be303801e8bcb 0x2182221c0490885 0x1a2400f45f18aa6 0x181e527801e8bff)) (q (w 0x9c2306c929003d 0x288400f42718aa6 0x185e2a988828c2b 0x1b122bec5530af9) (w 0x2da400f46198aa6 0x18b6584801e8c47 0x1292318cb57003d 0x17cc00f44a58092))))) (q (q (q (q (w 0x18ee57e801e8be7 0x15ba057c553015d 0x2e4400f456f8092 0x986130801e8cdb) (w 0x2ed22c9c0490b25 0x1245de466f8092 0x160e02485828ceb 0xeba33bc0491181)) (q (w 0x12411343af8092 0x174e02485d2844f 0x177233cc5531619 0x54400f45dd8092) (w 0x19ee61f801e82a3 0x17aa2f1c0490bc5 0x1cec00f45eb8092 0x42602481088d07))) (q (q (w 0xb321fdc3fb003d 0x154c3e942cd8092 0x1a1e2a989308d0b 0x21b2344c55318b5) (w 0xf3c00f468d8aa6 0x1a562a988f4879f 0x7a000c0490001 0x209400f46a790e2)) (q (w 0xc6018801e8d5f 0x128a1d0c0490741 0x207c00f44a38092 0x7960f2801e8d6f) (w 0x17ea1eac3d5003d 0x154c2a745fb8aa6 0xf2e2a983ca8a9f 0x1ae235dc5531731)))) (q (q (q (w 0x12422d46b98092 0x15862b0801e88b7 0xea2362c55315dd 0x12435643a98092) (w 0x1b6e0248bb08d5b 0x17f2347c0490d1d 0x14c00f45fd8aa6 0x1b8e2a98a9e80a7)) (q (w 0x7a376c5530fd5 0x154c385427384e6 0x1c062a98a368df7 0x1412219c5530865) (w 0x229400f45058092 0x1c66449801e8e17 0x7a052c5530149 0x1240c042038406))) (q (q (w 0x62e0c5801e8303 0x219a2bbc577003d 0x12448f47298092 0x1cf602488b68e77) (w 0x1d02393c0490e4d 0x12435e47418092 0xaa602482a88d7b 0x7a12bc257003d)) (q (w 0x12446d474391aa 0x1dd602488088ebf 0x23da104c0490411 0x24d400f47878092) (w 0xfae02483ea8f33 0x163a199c0490665 0x1240af458f8092 0xd1e1a3801e82bf)))))))) (q (q (q (q (q (q (q (w 0x2bfa3d4cc17003d 0x12409647b78092 0x8f6024823c825b 0x7a102c5530409) (w 0x12418f412b8256 0xc7e1d2801e8093 0x84a00fc3a7003d 0x20b43b943a5843e)) (q (w 0x154e0198612874f 0xba3e3c2ed0b11 0x2d1421f841706aa 0x10fe53e87b8805f) (w 0x24023e4c63f1015 0x212c06747d387ea 0xa842c447d98c36 0x1f86482887a8fbb))) (q (q (w 0x63a3f3c2170779 0x2b2c27647eb876a 0x8842558b8c8ff3 0x204e43f803a9013) (w 0x8ec5cd826b0a09 0x2bd2135c03b0b96 0x13cc28f481f89c6 0x65c21e44f38a3a)) (q (w 0x1dbc07f874a887b 0x118c275451d8ee2 0x20960b082d89047 0x30c2423c0870e61) (w 0x12c412884d810e 0x1a64201485791ba 0x21862d7876490b3 0x1fea433c2410d79)))) (q (q (q (w 0x1fee5c7882115da 0x1904425849106b5 0x208c3a9435b90b6 0x1d4c0ad87571496) (w 0x124638187571496 0x27b2435cacb0b59 0x1614532850d04ba 0x1d722c2c75714c2)) (q (w 0x21b617385290b92 0xef41da89890eb9 0x166c2c684090b92 0x1d4c2c282e710da) (w 0x16163ab8a61084e 0x1d44436c46909d5 0x554248858510e3 0x10bc37284270ea6))) (q (q (w 0x14ec3a741558e06 0x14cc3ae48838b5e 0x1c0c0ad88839106 0x20c0a9886a9123) (w 0x1c0c44887530852 0x22460aa87610922 0x1d8462482050eb9 0x1094448875902aa)) (q (w 0x25b4214808302a6 0x21aa102c7030eae 0x21ae3b087570ffe 0x1724340856903b5) (w 0x1d744f480330932 0x1d4c0ad886b0b16 0x1d844488759040a 0x556381849102aa))))) (q (q (q (q (w 0x1cec3ae86850ea1 0x76e3a582ed0b92 0x202415582191429 0x1d642c485a50412) (w 0xbb438e853f0a66 0x56c3ad837b0e96 0x1aa43a742058cd2 0x1d44078884b10be)) (q (w 0x214c24787b70c36 0x1b94102875d043e 0xbb40ad81db085e 0x554334874b0e06) (w 0x20c0a981da840b 0x8143a984270852 0x76e0aa87030cd2 0xc9c19084270699))) (q (q (w 0x212c07d8674840b 0x1d7435484550ea2 0x14c43a7835906da 0xc0c0fe83cb015e) (w 0x56c29189370b42 0x208c3a5870305da 0x76c102875302b6 0x2be0aa87030eae)) (q (w 0x1d4c565815b0b11 0x1d5c4b68a610ffe 0x5543a5870305da 0xc845fe40af815e) (w 0x76e34b86c682ab 0x26a0fec16d1595 0x107c102c32d071e 0x41c23b883d094e)))) (q (q (q (w 0x1a1c0a542ab82d2 0xaac56480d9069b 0x2bc0b487570852 0x20f4253841f040a) (w 0x10a405781690eae 0x1d3a155c0af090e 0x2794276436d8a6a 0xabc2c0862905d6)) (q (w 0x143a157c56b0ada 0x138426786690736 0x15443ac875b125e 0x16bc3ae85330a62) (w 0x88433985670b8a 0xaac3a98409076a 0x58452587528737 0x1d4a1e5c7570dca))) (q (q (w 0x1d5c0ad815703b6 0x180a22ac3cb03b7 0x17543ac44918eae 0x115424887028933) (w 0x53c3fd43cb8796 0x11540ed870288ab 0x1b940a9870283b7 0x54424c445583b6)) (q (w 0x2b2c20385630eba 0x195c46b82ab0ec2 0x1d4c4db84310252 0xf2c0a7875702c2) (w 0x54622a81db0dca 0x5743a984290dc9 0x5460a886c702c6 0x12720edc1031089)))))) (q (q (q (q (q (w 0x41c42043cb846a 0x121c0a885ac880f 0x101a218cacb0ec2 0x10a4218440782d2) (w 0x14c43ae4431884e 0x12461c685a088ab 0x1f9447f892d0945 0x8d410b822d119e)) (q (w 0xd4418780bd0aa2 0x127c1fa896106a6 0x14ac0ce827d1102 0x126623d847508fa) (w 0xfd431686af08b9 0x126413e8b3d093e 0x13e455a85508933 0x183423d81ff1412))) (q (q (w 0x67424c8203096e 0xa843ba44998a56 0x10d407185510dde 0x220427c847b12c6) (w 0x674295846308ea 0x29ea267c0330c92 0x233c26743e187c2 0x67444084f907c2)) (q (w 0x133e23e84750a56 0x156407883e915d5 0x13e428e82410ba6 0x15a40ce827d09c2) (w 0x14c42b388c70b8a 0x168417383610a66 0x12642678b3d0a56 0x187c2b7840a8ab3)))) (q (q (q (w 0x8741de456b8482 0x196c467856b0d92 0x18742ac85511336 0x7fc2bc85310076) (w 0x88c59e836105ce 0x14ac0ce84cf0b42 0xe4c3b443618932 0x203c2c4814f02b6)) (q (w 0xdd43e743938e0a 0x904165856f1206 0xec30085cb0726 0xbec173827d0a62) (w 0x12641b085f10602 0x246c38d43618a66 0x66c17d861686eb 0x1ef401b89548727))) (q (q (w 0xde0ff81950072 0xdc1ed87ff1281 0x53c295819d119e 0x53c0ce83830602) (w 0xe647485a2806f 0xf6e2d085350061 0xd8401b852b0be2 0x17440c8206806f)) (q (w 0x176295822d00e6 0x1266382815b0ed1 0x174c298856f0f49 0x172c24c801f0482) (w 0xd8429585350076 0xdc17d830105ce 0x42e0a7810a899f 0x133e01b819d099e))))) (q (q (q (q (w 0x156644788210321 0x7b410380650ffd 0x25040a7805d0ab2 0x674467822d0a62) (w 0xf8202ec52b099e 0x122411141ed89f2 0x7b6295819d03da 0x12c111848b0869)) (q (w 0xdc0ce805d03da 0xde0ce80370216 0x1760ce862b0445 0x42e3bb89470fa9) (w 0x17602e83010be1 0x1740f6c36107b5 0x1d9202ec52b0602 0xcda103c7090f8e))) (q (q (w 0xbb42e94301817a 0x19ac38f840287b7 0xa7c2ed85c10d32 0x82c19943e18536) (w 0x118c29a8765166e 0x13b42c482e70b42 0x1c843b8876707c2 0x7bc29f876b0ec6)) (q (w 0x231c2e280370a56 0xd8411086730ace 0x133e10d8ba08667 0x13b40d588110356) (w 0x159c2e281ef0a7e 0xf8413f881089f3 0x155c0bf823909f2 0xccc17d859d0ad2)))) (q (q (q (w 0xdc29581ef0a7e 0x5fe2b388c70b8a 0x7542c9858d0815 0x16742bc81ab014a) (w 0x5fc255894505f6 0x14c42bf852b04fa 0xe4c40785cc814b 0x15420bfc52b0be2)) (q (w 0xaec36a899b0b1a 0x16742bc819d0eea 0x1bd2199c2fb0a56 0x1dbc19982a1085e) (w 0xdc13e817f014a 0x30d41ed8712814b 0x14c417a83e082ff 0xa8c07d817d0f3e))) (q (q (w 0xbb4356893b0596 0x90401b81ef0a7e 0x171401d85cb0c3a 0x2940bf8567118e) (w 0x1c5217ac36100ba 0x14c407a43338956 0x3d6295859d0ad2 0x14c4151833307c1)) (q (w 0x1c3c07a82e70b12 0x231c0bf82f50dfe 0x29412085670b8a 0x17401b81ef0a7e) (w 0xa8c2c440a586c2 0x5fe41a879c81eb 0x2920f7c0fb0f55 0x7bc38d40a58a66))))))) (q (q (q (w 0xbd6411820283df 0x5fc17a80f503dd 0x29402e803706c2 0x1e1c478858881eb) (w 0x7be07a80370a62 0x13ac199c7870f65 0x7bc10184630a62 0x3d6052803701ea)) (q (w 0x13fc24687e71555 0x16220f7c5f50ae2 0x127c0f78b3d101e 0xd840ca827d0a66) (w 0x3d4052805d006e 0xbec17a876880bb 0x14ac07a805d0c1a 0x63a02ec0a5006e))) (q (q (w 0x14d418f40f58c92 0x157c0ce865b0aa2 0x7be052805d0a56 0x7bc10b80370779) (w 0x7be1a98550806f 0x16840ff865b12aa 0x157c0ce8195006e 0x29402e84270a56)) (w 0x6f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150620989089882620001),(1,85772108693537),(4,1026919682631073927),(6,1026919682631073959),(7,7342772080645354432000200985559082),(8,657604719695413264),(15,1121526064218751090),(17,136903090692231),(20,68915671629080378624761991),(23,614085967153614203947693752455),(24,121510666289266),(25,413),(26,1035928528602734689),(27,132502761472055),(28,9003074081190802063388),(29,432),(36,66499000275189672045895722),(37,123155504037921),(41,12550856818),(44,120409141239968),(45,1080947483117223969),(48,594281949430158698650845552785),(52,5387097863744825597977),(60,55315034689386229911437448),(65,15100739608),(66,136904567079064),(67,10738606215),(69,127007687565462),(74,269902968788146322503121567778),(77,66498742218954119836795020),(78,544757697290793403921059741836),(82,132502761922615),(87,100066028052534),(88,990905181343809707),(89,1116992773347049504),(92,14094033031),(95,111230030769542853118722102),(96,2008094739883495912427413026521098),(98,4464634536726974890016),(99,32989308600346),(102,824256599686324359),(103,193520556703776),(111,1116993322700849286),(112,1013412730965786657),(113,193520556802080),(114,92918531571846),(115,9003001995006777204884),(122,1855536378965262368),(124,11437526324480443850790),(126,122407096840672632358789126),(127,13208386729564038815799),(132,9150666050926625734753),(133,747790745615525802462866235440),(134,120408805433478),(135,120409073991837),(145,1080966725309087856),(146,981868287690743863),(147,67706598131915523057901703),(148,1026944424864284817),(149,8412728729037776207986),(150,53332421509149),(152,66496823744058005826723980),(159,14698496157),(160,130873009199294454394388522),(161,1558296054712582170),(168,12214255649),(170,136354475909272),(172,1558296054712647754),(175,53331615752209),(186,1026944424863801489),(188,80273610948643),(191,8265123215508995792923),(192,8043708243432174264352),(193,1053962721878794387),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,9187505468389987778674),(198,14905419600110310195234),(199,1585320401323032608),(200,95117554827398),(201,99515601338502),(208,194621209362531),(215,1630362445917470779),(219,1558295504352788506),(220,4563938333976320505005654197616654),(225,100617193595030),(227,113809789468807),(230,1855549573440340000),(232,123616354638624696366809105),(233,1504246261309063182),(237,87971467567243),(241,8412557571358463312011),(242,1058448729051603058),(244,508963939007725600),(245,128654404575370),(246,8892393596405767094327),(247,1085497266528657584),(249,115462613950599),(253,13892796551),(254,1117016414861140025),(256,1080977169931173903),(257,136903963025522),(258,4624934147330646503386982701547672),(259,7600896313666168094752),(260,2751725593),(263,3959660561),(272,424),(273,132505916514461),(274,13356510121307381817403),(275,1441182120080048145),(280,1035927979517337616),(281,1504246261309030414),(283,1035951071812124711),(286,19109863487005265641663498873737625634),(287,1035943376841785487),(291,1504246261309063238),(292,1008919575892967457),(294,100617461899411),(295,981863890114265121),(296,1504245711217672206),(298,102816619585650),(299,1053956124540297330),(300,102816350888050),(301,837769598330101906),(302,819754100241612915),(303,837768498751094899),(304,9187505472788839506034),(308,720662262243794968),(309,517972786523103285),(312,74053569468954403721560179),(313,842273745968218226),(316,436899745416740893),(321,11437499272096421175318),(324,508960089508872224),(325,1053945129424076947),(326,136901479964807),(327,1585329197751205905),(329,824256598410469415),(339,1396182408629731369),(340,66528238559257),(341,123707272880182),(343,164716107881909672765056276547289361956896),(346,824241198402371598),(348,1080992565912018987),(349,3758358545),(350,1121496924475826326),(351,1121530463137374361),(352,1053965467771551777),(353,134702591033512),(358,129361814882669232803545114),(359,1008894837753905168),(361,120410416005259),(364,123155503128600),(365,846779546229489707),(370,9187519005578155712681),(376,960671695881713977011655163933),(379,247606446115881701997610811420),(384,83016886444082),(387,1080952430986657816),(388,1035941176275001488),(389,175925887434800),(390,11142914363603156426766),(391,124259512238194),(392,175925618933792),(408,1945599024791339022),(409,8634085085593186295834),(410,91282754872004460325158926),(411,30790016974870),(412,8523422703179470684310),(414,10268844174),(418,5756041752418271895585),(419,68312389301879434160259186),(422,981872689764425843),(427,123157516910649),(429,20106906160968600222581326019588997126),(434,2211005499581924213504224828604426),(438,132503365599286),(439,990912328303599755),(440,1058466323049865370),(442,136349911810081),(444,720662262109577355),(446,62129386946608),(449,132506453811360),(451,129205167079563),(452,1116979029653635192),(453,8121122872),(461,584363920308719109600925106208),(462,1035943376841818262),(463,11437674910282462576655),(464,56628540162062),(465,69520097640877802478755955),(466,166033839407118),(467,1080966175620202557),(468,517946396431958042),(469,544988887400284185),(470,8486493186234764419206),(471,56628540211214),(472,1035948324644380819),(475,1058470171944525996),(476,123314603015258981840576578),(478,4026925088),(485,134154512384051),(486,120410080493719),(487,8412728722440571764850),(488,1026937277300465809),(489,12013723786),(490,8633918484298045898866),(491,134155586650226),(492,1026944424327389329),(493,517946396431851546),(494,1026923531659968651),(495,129756399468732),(496,4126125166018348756271647798104106132606124066),(498,9150233609146070204432),(501,131951059468320),(502,1035941174060408946),(503,1121528262436192337),(505,14295916658),(506,14698569842),(508,14161174642),(509,1017933924591100018),(510,981901281160478835),(513,112443752355270242096021554),(515,125359426855069),(516,6510215200),(520,175929444237368),(521,1080990366620844071),(525,9150666053128802877545),(528,8486430115494854189071),(536,123707273224246),(537,1058471271858380915),(538,136904500150425),(542,1121528264047124661),(543,9150593986731289845789),(545,53332488618016),(547,842258351462817825),(548,93700606493217119598936114),(550,517972787932479526),(551,109412029908202684592807978),(552,63779392733266),(553,53330005327897),(554,129204830994486),(557,91282533493061179851276302),(566,123314123386407213708361757),(567,247616118703174372530829410332),(568,1026944424931451080),(576,8892357587952800628889),(578,9187505493131415257245),(580,125359158263965),(583,436899195593818141),(584,120960306487484),(585,8855419053355559501905),(587,6936520760599708434457),(588,1008908581581832225),(589,827014676003959742973000204302),(590,134154512908402),(591,1974499),(592,129208120270962),(593,11807033199947459985440),(594,32989308665882),(598,549957784193497929607120731413282958934050),(599,13577348635934461648913),(600,124808731189362),(601,15705358563),(602,1058469622188712090),(603,16712114290),(613,123709756686490),(615,487304290122605574901487157185215698616354),(616,1612345298024603689),(617,11437499272096421175334),(619,27808651491857247890653213),(621,206716307144760),(626,12550643865),(629,6510313504),(630,3758489632),(631,96722330548270654896406560),(632,277330306866150144393750085666),(633,61146921975065661993044060364001869858),(634,13282196226605859799080),(637,75264524538506283131994285),(638,206716307046456),(640,16108036281),(642,63779392602162),(646,120960977428627),(648,66526963695648),(649,134704335839346),(650,15101165688),(654,886435798775119776134854410298),(655,1657386792527921200),(656,1657386792259289136),(659,86321730297995),(662,2214813719),(663,120410080493682),(672,136355884990579),(673,1693419988063002680),(674,1017928977057505394),(675,3579028681705518579744),(677,1035928531555762319),(678,136905037152370),(679,1117025213840203891),(681,321),(686,842273746773524594),(688,136904365981810),(689,1080992568530608242),(690,15168348274),(691,420),(695,58827899101234),(697,1040433780785995891),(698,136904500273266),(699,120958427046002),(701,1121528264315601077),(702,74962256307208068395270259),(705,25233924197),(706,616560638564714358982750683168),(707,136355281338483),(708,4026990624),(709,1117025213504659571),(711,123314123386406114666496032),(713,3221569574),(715,1441184319908610073),(722,53330273763357),(723,66528037232672),(724,8338914711901907861618),(725,4169450602749730717728),(726,120954399686688),(727,62128917176352),(728,4169432579003828797472),(729,544997684231667760),(730,14351864145614343323654),(731,255045873673483131460744527882),(732,14499438098204019736582),(733,14315123789751604543522),(734,14942159955973048975366),(735,1080977170736357468),(736,15089887040847405711394),(737,6863013045421294633075),(738,3449191),(739,986391685038006411),(740,7583793184),(741,3547451),(744,1008919576698273825),(745,517946946456313882),(747,1080987066341130273),(748,1441184319573041169),(749,14794739135668052885538),(750,62129386938385),(751,503637843795665278203456558679590902759458),(752,120407261913235),(753,8121024568),(754,136904365719666),(755,100615851294873),(756,14698127513),(757,8855364982675931406428),(758,289708194589033360018655952924),(759,134155586986098),(761,128107802738802),(763,126457663119507),(764,175925887434784),(765,837770147146031219),(766,8670811987839701573747),(767,1099002566443196530),(768,3547447),(770,9003020034147788226716),(771,842274297670320242),(772,123707608768662),(773,981870487184031777),(774,136905036890226),(775,1080987069696835665),(776,80273610948675),(778,124256962101362),(780,9150535423447419543667),(782,3547457),(783,175925887369248),(784,7583760416),(785,136904768422002),(786,80273610948709),(787,1035908187906162790),(791,1441214006856777753),(792,120407999996018),(795,3481935),(796,3514703),(797,1026941121899708530),(798,927825094242844729),(799,3416411),(800,3514715),(802,127007687368839),(803,1080944184179867760),(807,4169450602750603288608),(808,32342123342444150420537358),(810,702641815480746012),(811,132506252443793),(814,14765433011),(815,123705595445390),(816,10134568984),(819,15100747918),(820,1053944579600334891),(822,136903963148402),(823,1053962165746786371),(824,12349530278),(825,3481963),(827,175925618802705),(828,69520097645399546329890931),(829,1058471271858921586),(831,1116972981198831736),(833,1035952171391279218),(834,1117025213437550707),(835,119856365101171),(836,7785363769252576936051),(838,981898528287678579),(839,58830449360938),(840,125359426756761),(841,1026944424796971168),(842,69521278336081311319507059),(843,125359426314385),(845,61479228978961233119319965065135325250),(847,1053922586415644778),(849,120407060586646),(850,102814874517649),(851,102816619257970),(852,1585329197751590944),(853,120409074057386),(854,1441184320109936669),(855,124255217016946),(856,1053945679448522924),(857,66524144861216),(858,33853797224871843798065186),(859,120960977551474),(860,15975704609030874071054),(861,1044962120431878259),(862,58827831918618),(863,1053945129088532618),(866,1103481976277581939),(877,11807033199946923212832),(881,119860928594035),(886,9150612004984734302323),(893,1058460825155879027),(896,6899902032168378056819),(901,842273745229897842),(908,15369388146),(913,837749804301860922),(915,4169450593402606714912),(916,131951059501088),(917,927821796849270862),(918,981864992377716826),(920,1008886590141939808),(921,120960977551547),(922,7822338331537795268742),(924,69520097640877802478682227),(925,50031738830877),(926,62126433763345),(928,1657386792527716369),(929,8486344548204063932530),(930,1099010266179010764),(932,842274297670230151),(943,96723216208173269390852128),(963,58827899101210),(967,102814606057614),(968,126456388051091),(970,1053955567737331755),(972,1058472916428152946),(976,1121496924475957398),(980,120406120915058),(987,2213875027614258954266),(996,347),(1001,8634062628074497851506),(1004,176478126473248),(1006,32989040082969),(1008,80273610948662),(1009,12322934001327489499206),(1012,12550815901),(1013,1585381974309830688),(1014,100616455323795),(1015,113648177664763679797084214),(1016,1053928081825996833),(1017,3449209),(1018,32438814507037),(1019,32438814482449),(1020,1116992773346951200),(1021,6715335505092587692086),(1022,1117015867118985368),(1023,15302492313),(1024,3383599),(1025,123709756620954),(1026,100615851237521),(1027,1080967826968477808),(1028,517973337956999210),(1029,416),(1030,371),(1031,1116994974383554617),(1033,303),(1034,3481959),(1035,15101296844),(1037,13892788369),(1038,100615380738099),(1039,108203325485551235583762470),(1040,10268844167),(1041,14831853600),(1042,123155503652897),(1043,1360143716006101034),(1044,175929444204576),(1045,8855419025868775497821),(1046,1080949679992578107),(1047,100617260548135),(1048,1360145915297792014),(1049,1053962723153895571),(1051,12282183822),(1052,1396182408629731366),(1053,109962371203209),(1054,123709823721629),(1055,12550750365),(1057,102816283861146),(1058,10738679961),(1059,8264862001236339146848),(1060,15100756121),(1061,3514721),(1062,8264862007283720265824),(1063,3449143),(1064,846779544618819726),(1065,175929444237344),(1066,8634112177563386011744),(1067,1008894287998550049),(1068,120906233092572646318964786),(1069,428),(1070,125359426871496),(1072,7600896290027943182368),(1073,12683968544),(1074,3481903),(1075,517972784979566618),(1076,15101198493),(1078,53332421115933),(1079,120407060594835),(1080,8043600124599484022813),(1081,120407261847691),(1082,1116995522328051832),(1083,1876188),(1084,1035928531555762310),(1085,819735405792378934),(1086,125908712800370),(1087,3547439),(1088,125359158419656),(1089,1040431575990714400),(1090,1117015865104793657),(1091,1008891537675518010),(1092,113812004143243),(1093,12322933991431280402446),(1094,1876156),(1098,126456119427219),(1099,123705327009934),(1100,1008908581313396769),(1101,120409073827982),(1102,824241204979908742),(1103,102814740168794),(1104,12550668435),(1107,14698152083),(1108,3383631),(1109,2892111),(1110,1116994972370288697),(1111,1117024661197946937),(1112,1035930179346415677),(1114,9150666047629634240544),(1116,16711983288),(1117,102814606057617),(1118,3481969),(1119,74962256289203563610619936),(1122,945869183727558791),(1123,3449203),(1124,101717107744910),(1125,10537353369),(1126,100615851221127),(1127,123155772473377),(1128,12282380345),(1129,1035947773277192231),(1132,125359426347153),(1134,10738704531),(1135,87971266175115),(1136,8301958174457740894356),(1137,264949393987766173110248816646),(1139,12322906976431257542670),(1143,1360145915297710094),(1144,1117021357562339383),(1145,927827290380279867),(1148,1008926723457204320),(1149,8633918484298582802566),(1153,1117021362931564587),(1154,100615112966278),(1155,100615113023631),(1156,120409141239978),(1157,120960977617083),(1158,13355925639),(1159,7600752195183987212422),(1160,1612345298024710199),(1161,113810192121991),(1162,15101026477),(1163,166033839439910),(1166,1657386792259280913),(1168,1117015862554853409),(1170,13651108582383788974135),(1171,702645112874147868),(1175,8634112154473641828406),(1180,102816485359786),(1183,3416427),(1184,123155772538913),(1185,9187577558973266985127),(1186,8634112156672665083962),(1187,11142315362309506523184),(1188,1026944424058880157),(1189,1396172513092231218),(1190,12987016787981905813536),(1191,13577348635934797389872),(1196,6510313497),(1197,16107307057),(1199,14094229639),(1200,1026942225169875094),(1202,936862535503896711),(1206,15302664396),(1208,115462613680263),(1210,120407261945998),(1221,123709823721632),(1225,123705394077838),(1226,123705394077835),(1227,12765628834750780792858),(1231,129207314784410),(1233,134155519877308),(1234,14094508182),(1236,120410617782426),(1242,8634067138824709456076),(1244,125359426732185),(1246,12987052816778052313120),(1247,100616656593031),(1248,113809789468811),(1249,10335993889),(1252,109413756493959),(1253,1657386792527863887),(1255,13208413754460270772294),(1260,74961665912330613857763511),(1263,10738647179),(1264,1026944424931393736),(1271,981886983818403975),(1272,101167352135827),(1273,12282232986),(1278,13318999609771288756258),(1280,134155184070813),(1283,75264487762133718606119112),(1289,16175153379),(1290,33853944681719847509622818),(1293,87971266240654),(1295,1085497268138287153),(1297,8892321555856643178700),(1303,120409073909910),(1304,1058466873409495179),(1312,101167351947411),(1313,8892357587952868163744),(1314,128657021952147),(1316,1085492869623152800),(1324,134156593627341),(1328,16711975116),(1332,1080981022584717456),(1337,102816619479187),(1339,129207381631133),(1340,10738647067),(1352,113812004118673),(1353,113810192154769),(1354,112443752355270242096283730),(1362,102814740168732),(1363,1121530463137489065),(1367,100616052621459),(1368,102816619282566),(1374,1121521666642026703),(1376,100616052613262),(1379,10335928455),(1381,136351656902713),(1383,10335969422),(1384,1747451634491203618),(1385,1026944424931295389),(1386,923340190273118349),(1388,1819509228529131554),(1389,819754099772031030),(1392,120406792102030),(1393,8855364996965891448886),(1394,123707608768654),(1395,842273196279382070),(1396,125359426871515),(1397,1026941125658214554),(1401,238047488983054),(1402,13208386729564038815782),(1410,98416425255046),(1413,101167351988371),(1415,102816686727315),(1416,1035943376841785478),(1419,100616052646035),(1422,87971467477131),(1428,117111881121927),(1430,1116992773615460380),(1435,13355924648408021327914),(1438,132505916629165),(1439,125359426871453),(1441,8412557571359201657000),(1442,9150593983438795243670),(1446,102816283967549),(1450,103366643679389),(1454,810742502202212376),(1458,1035941176207327271),(1464,67707889381477186628796509),(1467,810742502202146832),(1468,100616052555921),(1469,1035926881885814886),(1470,1117019163639873575),(1475,1441218407722090521),(1477,6863017558368784269427),(1479,10537279627),(1483,166035852754982),(1486,1639371844329496620),(1487,1837530227933798444),(1492,8892357580804700209309),(1493,8892357563211104788625),(1494,1067432284041068560),(1495,1116992772810154000),(1499,8043708243427744768027),(1511,8634098644228005576842),(1513,1117005969499996217),(1514,9150404814659709632569),(1515,810742502202245148),(1518,129757070459037),(1522,594245071879327059109264850984),(1523,1080992565912535083),(1524,1080947480969617441),(1528,8855139800492855271457),(1531,8486448143090188738710),(1532,127007687237782),(1538,579421832517504857890245132423),(1542,1040432681274458250),(1543,100616052547719),(1544,12349530272),(1548,120408805474451),(1551,100616052646033),(1552,1117005966950203407),(1556,129207649484896),(1559,1040432681274572938),(1561,846779545692618803),(1563,123709756670112),(1564,842273747645841542),(1573,12550668445),(1583,84672462856331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ac01b82e703d9 0x14e40184037814a 0x296180837880bb 0x90405288dd108d) (w 0x2960b0814f0542 0x22640528c1f02a1 0x121c16c804b1896 0x54c38840a5829e)) (q (w 0x120c4b681958de6 0x2f5a052c0a51282 0x27820abcb7702ae 0x55c0cc81ed8872) (w 0x55e467847f014a 0x55c23f819f03d9 0x7b20abc0a5119e 0x11fc0528157033a))) (q (q (w 0x2b2c3f740a5919e 0x14c43ae85370ffe 0x192c3f9875708f6 0x55e0a8846301c6) (w 0xc3c35780a30c75 0x2b2c06241ed8b52 0x29844b687610ea6 0x17bc2b481510ffe)) (q (w 0x118c4d484b30eae 0x7b2062c3f508ba 0x7fe1fa87571216 0x1d5c1fa89a914c1) (w 0x1d5c08c81ec85eb 0x137c0ab80c48603 0x18ec2f9895f0056 0xbd423a87530eae)))) (q (q (q (w 0x18c41a3402b87ea 0xc3c12c802b10f6 0x7fc180875703da 0x151c1df84548057) (w 0x1d3c259867b0ea6 0x10744b8832f0682 0xac1fa875702a2 0x31606c86b706b2)) (q (w 0xcb41b384d90685 0x107424e834f081e 0x31443d80a1014e 0x1d5c35b845d00aa) (w 0xf2a015c02b07ea 0x54427540558ad2 0xac574875308c6 0x1d5c530402b8eae))) (q (q (w 0xaac44187528143 0xabc2f640c582a2 0xe2c0df81f50696 0x2b2c2518b870bc6) (w 0x184c3b087ff0dca 0xcc20480a108ce 0x1c743aa875109d6 0x4843ab81510e9a)) (q (w 0x55e1558753015e 0x150c2f1834b08dd 0x4843a687551596 0xe042b387f3015e) (w 0xaac3a984eb0812 0x1d5c3ff876102a2 0x28605081570882 0x7e40e0826705ed))))) (q (q (q (q (w 0x272c414885303d2 0x22f4329861d077e 0x24ba0abc6a90c9a 0x29dc1db41e9818a) (w 0x10042aa84a903d2 0x1d343aa846f080a 0x2bc245837b0242 0x1d4c27584410142)) (q (w 0x159c46381510556 0xeec1b6875c83d3 0x54420481e9078a 0x1fea0f4c2ab0ea6) (w 0xaac0aa80af02e2 0x162c3ae41718142 0x10240b886c70792 0x122c155875302a2))) (q (q (w 0x1a6a0ffc0a1015e 0xf1c23288c7088a 0x102427585670d1e 0x5443a68755125e) (w 0x22ac24d42598eb6 0x1d3c1e0806b019e 0x54433482590a76 0x212c1478454819f)) (q (w 0xb9c10e861f0c36 0x122c0a885230b42 0x33e2bf837b019e 0xbfc56d822f0735) (w 0x1d7411185290b42 0xaac3a98151077e 0x8be05080af0916 0x19a4062892f0d1d)))) (q (q (q (w 0x2841ac83690eb6 0x1d6c3348808818b 0xe5c3ac85190a46 0x8bc3a780c50a76) (w 0x33c3638063076a 0x122c0f4875103fe 0xaac3a980a1015e 0xaac3a981510812)) (q (w 0x1c743aa8156818b 0x1422067c2c702a2 0x202c49f8451088a 0x5442c2875109d6) (w 0x24bc3ad85190ad2 0x2804067874f0a76 0xc841938ba90eba 0x48415587530eae))) (q (q (w 0x31417e85a10a46 0x33e05080af0916 0x10241e481710d8d 0xbf45d4875d019e) (w 0x2bc3ab8151018a 0xc9c19082ab0ea6 0x16442a040a18142 0x440b18730818b)) (q (w 0x55e17585de819f 0x5c601d861d0615 0x7a608981170e45 0x30420ffc47510ed) (w 0x1044117c14f0532 0x2fda12cc21f077a 0x17dc3718429058a 0x9643e285330a6a)))))) (q (q (q (q (q (w 0x6642bf803b0c3a 0xb9c26085ff033e 0x36c26284c70b3a 0xe2155c3290a2a) (w 0x131c19282e705da 0xa642084039898a 0xcc33c87c50c26 0x67c0cc85310a6e)) (q (w 0x9662a98258855f 0xf8c5bb42f58072 0x67c10b821d0aa2 0x1314261819d0332) (w 0x5c411783bc8603 0xe417a87c50602 0x1f12117c2ab0eda 0x2f52155c21f0602))) (q (q (w 0x67c14c82f59172 0x212180c19d0332 0x14b42c440858876 0xc0401c85d30506) (w 0x8bc3ab803b0c02 0x1a1c39a42838eda 0x4145728b77132a 0x10a437980e102ba)) (q (w 0xaac359814f1142 0xcac19483250506 0x1d5c0ce819f0332 0x21611780850f9a) (w 0x18245c783d30e31 0xe415581708507 0x8bc18082830eda 0xaac2764039810a)))) (q (q (q (w 0x1b4c21486f302ba 0xe611783010072 0xc042c482e71119 0x10a40ca4085845e) (w 0xe60ff8039010a 0x37a042c2350949 0x24fc0074195981e 0xc0c255847d1016)) (q (w 0x14d4446887716f6 0x6740cc819f0a66 0x1d5c2f386f2801f 0x1c4412080f102c2) (w 0x16942b78787077a 0x3a0ffc0390f5e 0xb1c29887c103be 0x11f429a887c801f))) (q (q (w 0x3c2cd888d0606 0x674263819f058e 0x287c221400f898a 0xb9c26284c3077a) (w 0x1c440ad887708c6 0x3c3b6888d05fa 0x1f02007c0390f5e 0xc0c23e805d0ade)) (q (w 0x67c2cd888d05ce 0x1db4262819d098e 0x253202ec719046a 0x374346422f88c6) (w 0xa6415782f481bb 0x87c0ff81710f82 0x1f140ce819f0332 0xb9c02e876d001e))))) (q (q (q (q (w 0x1394388405d911a 0x1ebc0b0815b0de6 0x1eba02ec05d0072 0xe602e803909d6) (w 0xb9c01c84630b45 0x1314263805d0b92 0x1a5c007c00f0f8a 0x1d41e883b28073)) (q (w 0x1d6310877280bb 0x187a02ec00f00b9 0xa84276419992b6 0x67e1fe8030833b) (w 0x29820ffc00f11b1 0x10845794283801e 0xcb2155c5930076 0x3c42e42af801e))) (q (q (w 0xc0600787fe85eb 0x25b2181c00f1101 0x3c4dc431f801e 0x260078008864b) (w 0x2922194c00f140d 0x3c2ba432b801e 0xd0e0078a42865b 0x2af21a3c00f0869)) (q (w 0x3c244434b801e 0xd860078aea86a7 0xf6219cc00f0671 0x3c5a14367801e) (w 0xa6007802886d3 0x18ea1b6c00f12c1 0x3c1304379801e 0x5d6007817484c3)))) (q (q (q (w 0x78a1c0c00f0909 0x3c1e741e3801e 0xe5e0078baa8727 0x2cfa1cdc00f08e1) (w 0x3c56943b3801e 0x4a60078128876f 0x1a421e2c00f07b9 0x3c34943c7801e)) (q (w 0xf3e00783d08797 0x32172c00f05c9 0x3c376400d801e 0xf66007843287a3) (w 0x25220c5c00f0315 0x3c24043dd801e 0x186007806087fb 0x4aa1c1c00f0705))) (q (q (w 0x3c102412b801e 0x10060078406840b 0x2ba20f6c00f03d9 0xedc1a1400f801e) (w 0xbc2190c3270642 0x3cc2b785b505de 0x6a4433824101ee 0xa433840f3834a)) (q (w 0xa0a014c19b056e 0x77c34740f786d6 0x6963b18319062a 0x203418b83191249) (w 0xbbe40a8220856f 0xd0e0d582f189aa 0x1e021b5c3190626 0xc6418985330686))))))) (q (q (q (q (q (q (w 0xc6418989108687 0x176c14f8170880b 0x2a542ce869905ce 0xc74392877f0afe) (w 0x8e42288569043e 0x1e142b388c70ab6 0xc7618b83190686 0x1e241518b4d02e1)) (q (w 0x54c317431d863a 0xcf457286e90e0e 0x19c035877d0d96 0x21fc31c82130fc6) (w 0x101433286630c3a 0x14e43c087790356 0x87c18a83130a6e 0x30da19ec3430f0a))) (q (q (w 0xed4365877d02de 0xf2c231866e880f 0x1b2c2b1816f0252 0x9443f1806b0efa) (w 0x14ec3bc82210c6e 0xc54189836b0f02 0xc721b5c3430f0a 0x156c28482350a32)) (q (w 0x7540ec88c70ce6 0xdac34785670442 0xc6418a833d0f06 0xd0c3c2821f062e) (w 0x3c44c986ca863b 0x6dc033806b0efa 0x18dc32082510fc6 0xc4c3bd822110b6)))) (q (q (q (w 0x101a19ec317062a 0x9443f1824700d6 0x1e0420286630c72 0xc4c19e81ed0942) (w 0xd0c3c2827d062a 0xadc18e81a50f06 0x1e0a123c31d0ec6 0xc740d282b78a72)) (q (w 0x3d2123c2470ef2 0x1f8c1df815b1152 0x11d423e877d0e0e 0x3d618a831308c6) (w 0x26a218ec80d0ab5 0x1d341fa831f021a 0x1d341fa8645048e 0x109c3c4433d848e))) (q (q (w 0xc4c17789ce8687 0xcf41a187810632 0xd0c29887848687 0xfd42a281a48687) (w 0x12cc3c182470e9a 0xca219ec33d0686 0x43422e434388f2 0x273c3c0864501ea)) (q (w 0x18d42e2832d0f12 0xc5419e877d0fc6 0x1d3418c87850626 0x1de207ac3f5048e) (w 0x14ba1b5c0f50a72 0x7cc3088373022e 0x3d43bc836b04ae 0x3d6123874d07ea))))) (q (q (q (q (w 0x14c41818ad51369 0x151c1cb83b50112 0x9b4075815b02ee 0x1c1c3bc82970296) (w 0xb401080271392 0x464083833f069e 0x36c1bc841d021a 0x1d3418a831307ea)) (q (w 0x3d419e877d048e 0x69429887828043 0x3d412a884281eb 0x6dc23480f10e0e) (w 0xc5442d864102b2 0x1d34010877b062e 0x29641414159848e 0x5643be433d896e))) (q (q (w 0x16b414c874282b3 0x17942a287890832 0x95429a849f0062 0x5641c1814f0042) (w 0x3d429982470e9a 0xefc412854681eb 0x91c029874c82b3 0x1de415b81a5067f)) (q (w 0x8ac30e85d8834b 0x6dc38386cb0c86 0x52c078816902de 0xc5c18a80db106e) (w 0xcfc3b180f50f0a 0x91c3a680210ef6 0x6dc0788836856f 0x1df43f186330c7e)))) (q (q (q (w 0xc5c18a8313056e 0x843bd82470e9a 0xade07a8785034a 0x1c1c078816913e5) (w 0x18fc18b81b701f6 0xadc03382510c66 0x1dec18a8313034a 0x1d3419f87630042)) (q (w 0x232c0ac434f848e 0x3ec383834f0efa 0x18cc31f81b701e2 0x69415b806704a2) (w 0x3d43c2833f0ec6 0xc5418980210ef6 0x1b8c4af4021862e 0x40c08085c30c22))) (q (q (w 0x36c0108107020a 0xad207ac2470e9a 0x53c41b8067043a 0x3d40a381670d96) (w 0x3d6123874d01b6 0x8418b83190639 0xbc20d2c23502b3 0x1e1215ac3190626)) (q (w 0xad43c086210a66 0xa4414b82990346 0x1c1c0ad80db034a 0x1df4123874d01ea) (w 0x178c13286b481eb 0x56422884ed0c42 0x10a43c486e90566 0xc5c3928319084e)))))) (q (q (q (q (q (w 0x132407a80210636 0x52c0d18b968043 0x1e1406d821f052e 0x53c123874d0706) (w 0xec11a887f01ea 0x20ba010c02102b2 0x8d42e284d501b6 0xc6418981590ace)) (q (w 0x91c3a680210f02 0x3d60b3814a8043 0x220acc0310679 0x15b4278415b851a) (w 0x2b1a0d2c4fd09b6 0x1dc0a642478232 0x464146c0d904cb 0xade32e825c856b))) (q (q (w 0x28e28680a306d9 0x2d12178c167183d 0x58c3594313881a 0xc563ef875d0db2) (w 0x7dc10f821b1429 0x1c402890e83ef 0xc5e06881010016 0x82410c82630b81)) (q (w 0x114c2c783370b12 0xc6601081610542 0x19da18dc1530d59 0x11a4249431d82ba) (w 0x162219ec4eb0812 0xcc3098853115e 0x1e5c5e98620867f 0x5d424182ae869f)))) (q (q (q (w 0x2fc1ff82370872 0x16cc27183b9077e 0x1acc3aa87590b82 0x5ec0de8b7d03e2) (w 0x219445e82130422 0x87c19f82670442 0x843108acb069e 0xefc01c8752817f)) (q (w 0x87c3b087590b66 0xe456541759596 0x2ebc0ba85a7116a 0xd3c31080bf00d6) (w 0x1bc03685b4817f 0xb743b9406d8042 0x854037c1d50592 0x24c1318ad100da))) (q (q (w 0xa1414086b3046a 0x1d7420987df115e 0xd3c05f87c30e7e 0x8844328567109e) (w 0x1ba036c33f05ce 0x1ed2037c23505ce 0x1e9c0b781431056 0x3d41d3889b0296)) (q (w 0x542da803f007a 0x1f4403d806f0742 0x24c405863f07d6 0x104c4578285017a) (w 0x213c224826315a2 0x1acc3e1833f0ace 0x8439f87df0eba 0x10bc37c40158a76))))) (q (q (q (q (w 0xa6014815a807f 0x1be00483691271 0x20ac173816716a9 0x1d7415089590b12) (w 0x183c3ec86768127 0x2fa415080930db2 0xe643ae87b50df2 0x1c5c2eb833c8127)) (q (w 0xe643da809309ca 0x46c08e86468127 0x3d61d38588817f 0x46e08980d306f1) (w 0x2c58283390761 0x50e08980ab000e 0x11720adc3391621 0x2c58289a906da))) (q (q (w 0x5d60558113000e 0x44c05589a90145 0x12ac5f3868e8147 0x44c1b887d70fa2) (w 0xd64145853b0236 0x6f6089837108c2 0x1f5c131c8131061 0x6f61fb81bc8673)) (q (w 0x23ba1b4c11310dd 0xda438b80f3073e 0x213c0de875d0482 0x1cfc110856710ca) (w 0xdc43eb811b0f86 0x843b9811307ee 0x2c0ba86be81e7 0xfdc08980f306e2)))) (q (q (q (w 0x2c582815a81e7 0xb7a08dc0ab000e 0x2ea051c1130146 0x105409780811176) (w 0x1c056889b04ee 0x23a056c90b0016 0x2b205dc3b5042e 0x44c07980a301a6)) (q (w 0x3cc089811b07ee 0x2b625587d68147 0x2d40b2847d0265 0x28c2c480f505ce) (w 0x10bc45740b58226 0x30c13e89c3016a 0x20457040b58226 0x2d43ae8c1902d6))) (q (q (w 0x2d6079800b000e 0x27c414c831701e9 0x53c05180f30286 0x57c3da41139832) (w 0x1e5c0b381690db2 0x67208dc8a70df2 0x46c38b412f92b6 0x44c3ae82a10636)) (q (w 0xcc30980b50df2 0x28e051877301e6 0x2d63cb88e70fad 0x3ce0b5807b0289) (w 0x664040878f074d 0x1c0a7816b02ca 0xcc30981470016 0x232c41541138186)))))))) (q (q (q (q (q (q (q (w 0x19dc30d884b01c6 0x10bc3da88af02c6 0x44c07986d90852 0xe9a061c0c30146) (w 0x1c5c0758279161e 0x256c3da80a31056 0x21242f38aaf02d6 0x10a43da40c38186)) (q (w 0x30c08080a31056 0x10a42eb87b509d6 0x38a061c0c30202 0xc72075c82b17e2) (w 0xa8426940f38542 0x30c37c853b0826 0x44e3ae803b0c02 0x1ec08dc95b0d71))) (q (q (w 0xec0a7883700ce 0x1c43c8895014e 0x95a089c1130a76 0x77406041338a72) (w 0xe8414384d503ae 0x19c20982a5053a 0x8d4053814d1296 0x1f4406186f90122)) (q (w 0x18043ae841d065e 0x4cc11088150076 0x22e08983f90116 0x1f7a060c14f11b9) (w 0x12742b482a9096e 0x1d7406186f90116 0x22e08983f90266 0x3ec18d881d0949)))) (q (q (q (w 0x184c1638717074e 0xa8418d40fb8066 0x22e069808a8227 0x89c2cb81d10b1d) (w 0x5a436c87b508a6 0x184c46e814f02ce 0x1be43e1873f0066 0x1e5c05187a70186)) (q (w 0xb12099c0210116 0x2c5a0a1c5e50c2a 0x10243da415b829e 0x237417881690c1e) (w 0x22c099875d02b6 0x1be406880fa8117 0x28c3d3808b0186 0xcc309811281f7))) (q (q (w 0x22c38b80c30df2 0x17aa045c0fb0eba 0x1c04086a51056 0x53405180c30016) (w 0x22c3b980d30222 0x3ec03d812e81f7 0x5343da80c30df2 0x22840a780d30222)) (q (w 0x85207dc08b0ee6 0x162443f82e705b6 0x29cc14c81a30076 0x3ec3ae8253161e) (w 0x22840a6814f00ce 0x22c3b9811101a6 0x3443d087de81f7 0x1f742c4875d0566))))) (q (q (q (q (w 0x1be416f82e7100e 0x22c3b981110186 0x1d740b7812e8227 0x44c5828c39028e) (w 0x30c37c800b000e 0x3ec04587730222 0x30c0a788a08187 0x129a045c08b0ee6)) (q (w 0x238a061c31f0906 0x842de40fb8042 0x4be01085b48227 0x16da099c0210b71) (w 0x84236415b8042 0x3f601080fc82bf 0xfa010c0210479 0x181c3ae81758542))) (q (q (w 0x17e414c85950392 0x20ac07186530c3a 0x12dc17382fd100e 0x38c411866c81c7) (w 0x180414240e38882 0x1d7420981998076 0x6f605f8378833b 0x1f7a0e4c7a9048d)) (q (w 0x1be417383ab0506 0x26a43da80cb1212 0xfd422e8463037a 0x2fc05186470c62) (w 0x3c48540bf8392 0x1c5a007c0bf07ea 0x54c02d80bf8d4a 0xd9c061405b8df2)))) (q (q (q (w 0xacc20f83eb02de 0x10a402d86f90fbe 0x13945f4405b884e 0x183a0dec7b50bae) (w 0x1f7c288833d017e 0x1ed400787a701c6 0x5205fc05b037a 0x1e9c07180bf00a6)) (q (w 0x16c0de87b5001e 0xa8401f88ae802b 0x1d7400a80bd033a 0xcda01fc53b00a6) (w 0x2f420c838b00aa 0x24c21387df115e 0xfc3cb8015001e 0x3e00a80db0eba))) (q (q (w 0x209200ac2750189 0x7cc462403f892a 0x16e12286bc80ab 0xdcc08b83cd05a5) (w 0x2fe493871a8127 0x31610e806b0421 0x52a071c2ef15e9 0x5b41fe41bd829e)) (q (w 0x8601088088393 0x1aa20e8c29909d9 0x118c2d642278c92 0x91646e884c847b) (w 0x228444388df0e61 0x26a123c087058e 0x1da204dc41f0766 0xc2129c7b304c6)))))) (q (q (q (q (q (w 0x94a12bc0810f52 0x94e0a883af1852 0x3a4004851301cd 0x94c14a89bf052e) (w 0x140a782570172 0x874467802500ce 0x8c2129c6870da2 0xd7c0b182c10a6e)) (q (w 0x84c05c83e9036e 0x216c320824f00ce 0x58e124803b10fe 0x29642b482a30715) (w 0x1a1c00282570602 0x544490816312b6 0xfcc0cf80e682c7 0x17ec07480090a26))) (q (q (w 0xa544df829700aa 0x1a8c272825302c6 0x1dc0038429119e 0x3c4217807f004a) (w 0x39e0a780d9028e 0xb0c09c83950b45 0x1e417f835301de 0xc0421488cf016e)) (q (w 0x53c0738197085a 0x7600e807701b2 0x52a03cc6e30839 0x7606c814f003a) (w 0x2b2c2f1815d0db9 0x1aec041842709c2 0x6f403b80250096 0x2de06c8341003a)))) (q (q (q (w 0x51c14b82d500b1 0x1e405b81b50ae6 0xd0406c8007029e 0x12c08280e080b3) (w 0x3640a78087028e 0x6e436b40b7803a 0x57436486cd0d9e 0x19c041832b12b6)) (q (w 0x244c0a5804b0062 0x7406c814f010e 0x14dc07880e7816e 0x3641a0841d07ea) (w 0x3640a7814700b2 0xc7c239868680b3 0x75437d84a681d3 0x3a4195895b0422))) (q (q (w 0x19c0a7803b10fe 0x152074c04b063e 0x19c06c845b0d12 0xcac4ad8a2f004a) (w 0x21fc21280d90736 0x12c0a780e90076 0x1a1c02c801d00ee 0x9606c814f0296)) (q (w 0x1b2202ac14f010d 0xa8418582810592 0x8c2074c20d02ba 0xaac074821302ba) (w 0x21fc019861302a2 0x145a074c03b0c02 0x84425880e703aa 0x51c03380b901e2))))) (q (q (q (q (w 0x21fc074814b0a96 0x2dc1c680590076 0xd441f383850d6e 0x4ac195895b0106) (w 0x12c01280d90726 0x30c02a814f003a 0x53c00e80550096 0x9620f8366803b)) (q (w 0x19540a984290105 0x742658117020e 0x54202ac14f114e 0x4340f4865507b6) (w 0x740788117020e 0x1541fa814f114e 0x54c330814680b3 0x53c453801d0caa))) (q (q (w 0x21144398002816f 0xf7205bc14f016e 0x211423b883d040a 0x1541f88059016e) (w 0x19843514055829e 0x74398816105b2 0x16602a814f114e 0x17a40a788730095)) (q (w 0x1cc202cc05500b2 0x32c0a28073068a 0x7402c8941119e 0x16602a814f114e) (w 0x45c083834511f1 0x53c453805500b2 0x6a441c4055803a 0xa9c26484ad0226)))) (q (q (q (w 0x10bc1ba85831622 0x180401986a1003a 0x7742b388c70076 0x904433817d03ae) (w 0x24407880cb0752 0x16602a811f0152 0x21fc11980bb0425 0x19442d803b0c72)) (q (w 0x6cc076832f001a 0x2c2c44a89d90346 0x1640a8824d0fda 0x17440338499029e) (w 0x10b41808423085e 0x15408f80a900f6 0x1fc2006c941119e 0x216c31c825106be))) (q (q (w 0xfb43cc841d065e 0x19c03d85d1001a 0x2a44a080cb119e 0x52c02a860b023e) (w 0x364a080cb029e 0xcca02cc0cb0379 0x19607883ed0f32 0x9643d985310115)) (q (w 0x1942e981510f0e 0x1c34176805900f6 0x154078811f001a 0x250406588cf0932) (w 0x2504065814f028e 0x34039814a801b 0x53c4a088cf0196 0x166065803e801b))))))) (q (q (q (q (q (q (w 0x19602c807b0379 0xe2a054c1010261 0x6242f2867f17aa 0x15a41eb40b7803a) (w 0x64c0c482f1016e 0x2a40728191030e 0x74293814f00c6 0x219c29b869e816f)) (q (w 0x54402a80b70d2a 0x18c054872305e2 0x19400e8527029e 0xfc245814f14f2) (w 0xaba02ac00d00b2 0xc0401f4059934a 0x340a7824500aa 0x7406080ce807f))) (q (q (w 0xfc025814f03b6 0x17c04d400d801a 0x20c03484290206 0x740a788dd0852) (w 0x12e2148002807f 0x34025803f063d 0x940a780c2807f 0x3601f800d0097)) (q (w 0x5c419b82e71865 0x51c06d8151017a 0x544150814f001a 0x20c0a7814701b6) (w 0x51c4ad804f0196 0x53c08a89950292 0x199c5ae403f801a 0x64c072819102ba)))) (q (q (q (w 0x3445080110102 0x12e025801d029e 0xc8418f403f807e 0x51c065800300ab) (w 0xfc0258115132a 0x198201fc14f001a 0x22243048a9100d2 0x53c00688a1007e)) (q (w 0x10a4070403f803a 0x51a01fc00d007e 0x233c0658247088e 0x3400e814f1282) (w 0x139442b401d807e 0x53c006803f003a 0x7618c872c801b 0xfe45081790c4a))) (q (q (w 0xfa025c3d30d55 0x21ec2728269017a 0x12c548872b05e2 0x3640b388a1030a) (w 0x59c1238b8f0d4a 0x6ac1508198807f 0x189c025c0bd0cc2 0x21ec03d853b0296)) (q (w 0x74330405f810e 0x18940a58975017a 0x1a7a00ec8dd02f2 0x87c0ef86470a62) (w 0x18e31383af0742 0x1c8c03180670039 0x191a00ec8dd0e56 0x3400e85af0a66))))) (q (q (q (q (w 0x2e3c02f872b10f6 0xbc40b3808711ba 0x7601f8167048a 0x1be201fc2a10509) (w 0x10bc1ab86eb0b5e 0x148c2a6405f801a 0x5c00c844c80c7 0x104021868e802f)) (q (w 0x10e08e81e28083 0x191a032c23d09d5 0x16bc3e840698146 0x23c43ad409b8f26) (w 0x84a051c68f09da 0xc6a054c2150572 0x16bc3ce40b78566 0x73205cc78b0f4e))) (q (q (w 0x12f428f40bb8792 0x3c43db40c18976 0x38625483d6819f 0x3960bd89170e7d) (w 0x135a024c5690091 0x1dca073c46905da 0x169c3ac40e990c2 0x2e7434740ed8fa2)) (q (w 0x1a7420182c90a16 0xba417585c10cfa 0x38a077c567118e 0x13b407781bf0376) (w 0x205a071c4ab0b12 0x1a3a080c68508ea 0x77c2e081af173e 0x1c4c37f870f0956)))) (q (q (q (w 0x7e404a411d8e2a 0xac4182894f0a42 0x1bd404ac4e3055a 0xacc37c86f10dc2) (w 0x1bfc38780948257 0x121c2d64131874e 0x1860b980608273 0x5162e480950c41)) (q (w 0xfd40f98187061d 0xc420a7c3fb0126 0xa0a0a9c29f0452 0x984479406380c6) (w 0x18842e4829905ce 0x5862b4850482bb 0x58e253898b07cd 0x15842f283f904b5))) (q (q (w 0x1c409985ce82e3 0x9ac22582d080e3 0x4ce01d85cb0476 0x6340ad80fd00b5) (w 0x143c28d83630266 0x1c743aa892f1012 0x6b40d3880b127e 0x284c0f6405b8eb2)) (q (w 0x5e6018832a82e7 0x14e4006827d00d9 0xa8c2f1417b8a62 0xfac00e80f48313) (w 0x64615185a701eb 0x1b220c9c01d0db9 0xf0c2d84197803a 0x1560b480548333)))))) (q (q (q (q (q (w 0x1b24271822b0331 0x6663b787730eca 0x18e031832d0061 0xb9c14c82610c09) (w 0x67e25b85c90c42 0x69e25f84b90aad 0x18bc310827d00bd 0x134a02fc0330c26)) (q (w 0x17c3b9841302ea 0x18c01d860104fa 0x17e006817b0a72 0x17e02f842702f5) (w 0x5d60b4834b0701 0x13b202fc53100bd 0x14dc02f417b8456 0x6b6006862080bf))) (q (q (w 0x147a0d9c01d0db1 0xa6c0ab41b7843e 0x55e31085c902a6 0x1f420dcc3230685) (w 0x9406140ad815a 0x90c42c402582de 0x5c061c0fb0bb6 0xa6c054891703e2)) (q (w 0x6ac27184e710a6 0x14743b8877300ea 0x1c843b5876f128a 0x21fc019861304fa) (w 0x159c46385c50076 0x10bc37b40fb80be 0x18bc3ed805f0377 0xcc30987d70b4e)))) (q (q (q (w 0xc1426941bd80be 0x9042b781ab128e 0x3f45ee88d2839b 0x13cc0c681a90a32) (w 0x87c3108153122e 0x7343e880ed1162 0x39417382e905d6 0x6f40ef88670ade)) (q (w 0x9f407d8241034e 0x21fc01986810c26 0x159c463803b0c02 0x5f407240ed801a) (w 0x3ee29d80e881cb 0x203c07d843b0ed1 0xcc30987731052 0x9f43b9862f0dce))) (q (q (w 0x3ee019861301da 0x12623a80491345 0x5f63eb821f0ebd 0x2214113853b069d) (w 0x6f601986131052 0x744ad41d784fa 0x75c38b87df0d66 0x75e13e833f05da)) (q (w 0xcc30981570fad 0x159c4638241034e 0x55e01d887f01ca 0x4bc04b81610b39) (w 0x13cc0d4803d0a32 0x20a448b88310b76 0x1a04309821f02a6 0x159c46381a70066))))) (q (q (q (q (w 0x77c01d887f01ca 0xbac17482e710ce 0x6ca01ec2410ade 0x1c5c29d8797018a) (w 0x77c2b782ed007a 0x13240eb857f02ae 0x25e120803b10fe 0x1aca01ec5a70079)) (q (w 0x1c5c3ef806112b6 0x5f417382ed007a 0xcc309827d067e 0xed410080b4825f) (w 0x21a40ba80610f4e 0xb9c17687170092 0x55c0ef856f007a 0x132404b812f0afe))) (q (q (w 0x17c42d863901da 0xf600680fb0482 0x17940b8826f0af5 0xf402f827d0093) (w 0x87c359877680c3 0x8bc2a640978ee6 0x16ac30d85191096 0x146432740b590a6)) (q (w 0xb9c336860d08c6 0x14ec3b280b5816a 0xf404b80610966 0x25e3b4877300be) (w 0x1dcc2d384270eed 0x141c0e94097812e 0x3143a0806b0786 0x25e006809681db)))) (q (q (q (w 0x3ee20d81890fb5 0x169c07d821f0215 0x3ee02f803b10fe 0x3407d81910fbd) (w 0x10407e836481f7 0x9fc0d086bd0146 0x13cc0c686590352 0xbac2e08227122e)) (q (w 0x1f2c3dc89030536 0x18842e4817d02a6 0x21fc072821f0b4e 0xcc01d86130d02) (w 0x25c01e805f04fa 0x3d2020c0fb0992 0x3413e8041115e 0x18429d84b28083))) (q (q (w 0x1c32051c05f0082 0xb9c17680b504c2 0x18842e4815d0532 0x4fc23185be81eb) (w 0x14643d383590a9a 0x1e5c0d78b370d1e 0x3d43eb87b517ce 0x25c051880b127e)) (q (w 0x10403084a9007a 0xf92020c00d00be 0xe41a7895b018a 0xec43f827d078e) (w 0x256c0ff871680c3 0x18456584a30c42 0xcfc0be82ed03be 0x25c13e80330c26))))))))) (q (q (q (q (q (q (q (q (w 0x1ca2030c05f0082 0xbd4336812905ce 0x10401e8563086e 0x58a01ec05f00c2) (w 0x10624388690922 0x3e201ec00d0079 0x1dac3b782f70356 0x7411840618e42)) (q (w 0xaec13e806109a6 0xec30082a30b12 0x484359821b0432 0x13aa030c03d0a66) (w 0x8e42e084e902be 0x1c843b587050a3a 0x22c40d584d31072 0xa8c2c4805f04fa))) (q (q (w 0x159c2e2803b0c02 0x14cc359821b0432 0x184c151806109de 0xf2030c03d0066) (w 0x8942d040978a6a 0xc436b86cd0d9e 0x17c13e801d03da 0x24fc02f84b3012e)) (q (w 0x1840cb82e71016 0x14cc15185890576 0x1942774061807a 0xa8c019861300c2) (w 0x25e10e819280c3 0x1c6c39d81730f55 0x42c3ea81cd012e 0x240c3ed877704fa)))) (q (q (q (w 0x18401d860110fe 0xf4299803d00be 0x6bc11a80e080c3 0x166c17385190ade) (w 0x3403040978b3e 0x18401286c880c3 0x4e401286c28147 0xa8c15d80a30d5a)) (q (w 0x28e03080330c26 0x5bc046835505e9 0x1b74033865707c6 0x2df410b821d11de) (w 0xec43f87770216 0x9f402f80610fb6 0xf40518533007a 0x8e417b4061801a))) (q (q (w 0x28e4fe84f4811b 0xa040fa821b0119 0xec300858909da 0x76410c8826811b) (w 0x23417984ce81c3 0x25141f0858909da 0x1c842bf803d0a7e 0x231c2e281ab0ed6)) (q (w 0xec43f80e10ace 0x17c3b8876f00c2 0x5c4411865c811b 0x9f4259808d0bca) (w 0x562046c06100be 0x14cc04640e1865a 0x1c4a046c03d0ed2 0x1ab40d586d5003a))))) (q (q (q (q (w 0xcc30984d30576 0x3d6046803b0c02 0x180443f81cd0375 0x286a07cc2a10076) (w 0x22c4418816500ce 0x1af42b780f1060a 0xa8407c87cf0dea 0x21fc02f824101ea)) (q (w 0x236030808d0076 0x9b430685490c45 0x2342f2817104de 0xf402f827d0966) (w 0x109c01e853300c2 0x6e201ec00d00c2 0x22b40bd405f864e 0x27ba030c7730d92))) (q (q (w 0x23606b8265119a 0x20dc43c80a70e71 0x2440ad40f581b6 0x2ec00e86c68123) (w 0x2b2c38183c70ea6 0xcfc310803305da 0x1d2c0a8875d0ec2 0x5143e740bb807a)) (q (w 0xcc34087bf0fae 0x3e601d887f01ca 0x256c1f587f5124d 0x197c44b816f00c2) (w 0x3d405d40fb8296 0x1dbc048872281fb 0x7c441881e10ed6 0xfac39480f904ce)))) (q (q (q (w 0xcd44ad82111206 0x3f4033807b00fa 0x1f601d887f0a72 0x256c3b487f50e19) (w 0x25941da83cf0812 0x2ca42fd810708b2 0x35c0e380dd03e6 0x188414989168123)) (q (w 0x1fc07d809081fb 0x24603e80bb01ae 0x1f6c35e823501f9 0x2443bb87df1206) (w 0x1f406b81c701e2 0x2ec29c803b10fe 0x3c411a86bc80fb 0x24606d883710f2))) (q (q (w 0x3f6033807b0619 0x22b207cc0f90fb5 0x1da431080fb0192 0x42404887730eee) (w 0x24605d853901f2 0x18407dc0c90d71 0x19c03d80fd12b6 0x3e401d887f0122)) (q (w 0xba030c5390176 0x5a40aa87fd180a 0x2ca40a7811f02ca 0x35c03f81c71226) (w 0x1f40308005000e 0x3405d85390966 0xe24436871a805f 0x601a80010f56)))))) (q (q (q (q (q (w 0xacc05b82bb0d85 0x842030c0330c26 0x1f648186dd043a 0xbe29d8535005d) (w 0x10c438182ed0b91 0x105c07b805c80ff 0xba02ec5610aca 0x2640384091884e)) (q (w 0x642aa8557051e 0x2a426a856903c2 0x2e2c0d18943122e 0x216c4258399087a) (w 0x231c2e2803b10fe 0x1dc44a2802f0ace 0x1da403a82990a72 0x1c843a587730ede))) (q (q (w 0x4fc3a84019807a 0x1a3c381805b06b2 0x1d6c10f87f50b26 0xf43ae892f0cd2) (w 0x1a7c068827080b7 0x245c05481df00ce 0xa645c581a31286 0x8c04980690c42)) (q (w 0xec43f805b087a 0x19c07a4069805e 0xa645c581a30152 0x16c21e80230c42) (w 0x1c6017803b10fe 0xa6407781f70281 0x38c268837f0266 0x1f5c05688090d1e)))) (q (q (q (w 0x1f0c3e887a717ce 0x24fc072806900e2 0x159c405887f0b8a 0x14e402d857f0076) (w 0xba00cc02f0032 0x14e425980190092 0x10bc08181768093 0x1f844e089df00ba)) (q (w 0x8c01e868301b6 0x14e400c84b3005e 0x24429a853b0092 0x1d2c03f875c8033) (w 0x3400c402f807a 0x12601e80a08033 0x22d404d881f0129 0x3042b385c50b92))) (q (q (w 0x39410f80330d02 0xa540d1803b10fe 0x16e06d86210532 0x15cc08684dd00f1) (w 0x19c41b8a4100b6 0xec14c86b9052a 0x12406d80190c42 0x40c479405b843e)) (q (w 0x10f460680e9044e 0xa4441b80a704be 0x172435c829900ce 0xcc01d821f0c42) (w 0x16c02480db0032 0xfdc02887e080b7 0x176181836108be 0x1a600c87950ec9))))) (q (q (q (q (w 0x2edc03488f30f6d 0xcc2038c0190eca 0x2e1c18340758d72 0x41c288882d0c1e) (w 0xb441b814b00f2 0x184c3ef81090746 0x170c3b980190066 0x12406d805b0116)) (q (w 0x19c483811a80ff 0x21b438b409181b6 0x20dc08681030172 0x1fc2b986470122) (w 0x16c01d808b0092 0x2e1c37c407f8032 0x2564668821105a 0xef4235821917c9))) (q (q (w 0xdec41687170776 0xa0c083840909d6 0x184c104859700f2 0xcc37c802d106e) (w 0x1dcc21787390746 0x36c2e180190f2e 0x12403f805b0116 0x43402e88368133)) (q (w 0x212c3f5409b807a 0x3c402382cd0112 0xbc441b882d1056 0x22c10b895b120e) (w 0x80403a404781b6 0x1c5a03ac7970c1e 0x11c03a82f1091e 0x1e4197842f1076)))) (q (q (q (w 0x10ac323809b0f4e 0x36c2e180990ae6 0x16c00c808b0ee6 0x1c32023c04900fe) (w 0xbb40358c11059e 0x18842e486b90532 0x1da406d821f0076 0xf43a980190f1a)) (q (w 0x11e023805b8f6a 0x13b445a85af0c79 0x1d3c05a806c80eb 0x22fa03fc019007a) (w 0x2fdc46482990512 0x42406d83f50f52 0x27bc0b280748133 0xec04888370296))) (q (q (w 0x26410f80db0032 0x11c03f85f70212 0x18c29e40758032 0x11c03a801900ff) (w 0xde4322810c80eb 0x14443b0409987ea 0x26e00c803d15c6 0x1c447980cf06f1)) (q (w 0x1a4288860f05e2 0x87c00c87650f36 0x11c04d80db0a6e 0x26204dc5af00ea) (w 0x2d43a7409981b6 0x11c04d8019007a 0x15dc553818a8143 0x87c03884b70406))))))) (q (q (q (q (q (q (w 0x26429b8031016a 0x1d400c809b0142 0x80435c4071808e 0x1dcc30e809512b6) (w 0xf43ae80d70032 0xf43ae81090076 0x194203ac0710fbe 0xbc4307895b0402)) (q (w 0x2f9c1af80e70e2e 0x26429b87a70fae 0x1e5c3b9803d0eba 0x11c03a80958032) (w 0x64023807f00e2 0x1fe08b8c5e80eb 0x11c038809500e9 0x12bc364404780b6))) (q (q (w 0x643bb87650ede 0x1c6213804680b7 0x6436688f30e79 0xbe017804680eb) (w 0x5bc60c88730329 0x22b403580fa812b 0x16c0cc86c90d16 0x643b987770eca)) (q (w 0x2de202dc95b005e 0x2fa04cc16f112a 0x26e2e4862105da 0x2660238099005d) (w 0x1e434a802d0b85 0x28600c80db0bee 0x244333865f0135 0xc2402380db0076)))) (q (q (q (w 0x16e017805b0032 0x4c4173816d0081 0x1fdc28188bd0256 0xce411084ed0e52) (w 0x1f443ef86d90402 0x2644ad805b0ee6 0x177202dc019008e 0x133410940a7899a)) (q (w 0x1b2448e806b1116 0x2a600c87650ede 0xe3c04e827b0b29 0xabc1db84e111c2) (w 0xed4534835106fa 0x2760b483810876 0x222c10980a71161 0x274361807500d6))) (q (q (w 0x22f402380a905da 0xb9c1f5829912b6 0x88443286370e52 0x16e00c805b0132) (w 0x16c1d381690081 0x11c04c872905ce 0x13461740418032 0x16e0b688491582)) (q (w 0x13402284870269 0xc5c0b48c0d163a 0xa6402d88ad0136 0x11c2e4862105ce) (w 0x11601780410032 0x1c5c56080b70df1 0x1360b78b8f00e6 0x256c10085370671))))) (q (q (q (q (w 0x1063b980190082 0x5bc607804d0c8d 0x11c01986130082 0x1143ef808b0ee6) (w 0xbe0068071005e 0xd433f40418a66 0x11e15681f6808b 0x4fc38186ad0b4a)) (q (w 0x113c1bf83590ea2 0x1d6c33481af0a1e 0x184c3398531125e 0x1d643b080330442) (w 0x1d2c38e87530e9e 0x13600c802f007a 0x208403f85e10089 0xba022c0c902d6))) (q (q (w 0x2dc37b405b8a62 0x192038c7710e2a 0x82408e4065915a 0x8ec17582ed0dbe) (w 0x1c403286bd0f0e 0x35c466826501e2 0x184c017853f006a 0x19611086730066)) (q (w 0x3bc1ae81f70c3d 0x202410485970a1e 0x1bf43ed89030956 0x1f2c3a3879b0faa) (w 0xbc29f80650eee 0x88433980330c26 0x1fd2022c0450032 0x4fc38684ef008e)))) (q (q (q (w 0xd641ae872f0ed2 0x1ecc0d781df0a1e 0x1da43c687b910aa 0x88433980330c26) (w 0xf0428840478032 0x643b286c900cb 0x1b5c107871480eb 0x1b34107870880ff)) (q (w 0x1ab440e82ca8133 0x26406286c305da 0xcc309807f03be 0x6401d85cb10fe) (w 0x35c1bb813f00ea 0x11400c8035000a 0xbc342804d008e 0x64610807c80eb))) (q (q (w 0x11c022807500fb 0x13402d803b10fe 0xbc299804d0142 0x2edc47980c6808b) (w 0x112023c01900d2 0x404017404d804a 0x154017405b808a 0x18f41034045808a)) (q (w 0x22b433b40558032 0x31436040698d92 0x16c050804880eb 0x1ac10e80fa8137) (w 0x643b286c900d2 0x1b3c39d86c280d7 0x27601d887f018a 0x2740ef853700fd)))))) (q (q (q (q (q (w 0x26c022806b0132 0x64019803b0c26 0x3402d8049009a 0x296400a8270808b) (w 0x20dc4af84570506 0x17dc1d187390b86 0x114024802f01b6 0x5602480a10032)) (q (w 0x11600c80470ec9 0x1b1a00ac0410029 0x1d3c00e876100ca 0x10601e87530032) (w 0x1c0c015803d10e1 0xf400a87530082 0xbc0e480b28057 0xac218870305da))) (q (q (w 0x5e2020c03d0e96 0xbb4020858903fa 0x1d2c01584310e06 0x540178019007a) (w 0xc4c0aa8a228057 0xfd45fb823f1192 0x64015802f01b6 0x19dc5d6403d802a)) (q (w 0x144c14c859b012e 0x6c45a28295052e 0x159401a8009137e 0x88c24f807d00d6) (w 0xbc29f85310aee 0xec43f80330c26 0xf401882210ce6 0xac06d8019002a)))) (q (q (q (w 0x77c0624009803a 0x1ecc3b4878d0da2 0xbc00e85310012 0x2600c803b10fe) (w 0x640c0808d0001 0xbb404288d08003 0x1da438684ef02fe 0x184c01e80090002)) (q (w 0x1d2000c02b0066 0x154038806103be 0x184c43f807d00d2 0x25420080330076) (w 0x401585310392 0x5a40bc4009805e 0x2400c802f0002 0x77c04e401d802a))) (q (q (w 0x184c01d806b00fe 0x195a01ac0450066 0x2400e80350062 0xac00085310032) (w 0xbc299802f002a 0x3840174001801a 0x600c8001002a 0x3c0004009858e)) (q (w 0x561258000801f 0x200cc2f90001 0x464000401d83ce 0xbe08a80008057) (w 0x201ac2d50001 0x444000403d820a 0x11616e80008083 0x2023c2e10001))))) (q (q (q (q (w 0xb7c000404985c6 0x15617e8000809b 0x202dc2550001 0xb5c000406185f6) (w 0x1a644f800080cb 0x2035c55d0001 0x291400040719462 0x1f6573800080eb)) (q (w 0x203fc6bf0001 0x2444340859212 0x23608780008013 0x204ac8a10001) (w 0x1e4400040979562 0x26e47d80008133 0x204ec8bb0001 0x21d400040a186de))) (q (q (w 0x2a65528000814f 0x2056c1230001 0xf5400040b389ca 0x2de5398000816b) (w 0x205cc3870001 0x1d2400040bb8e66 0x3061458000817f 0x2062c3c50001)) (q (w 0x1ac400040c7907e 0x3464198000819f 0x2071c5fd0001 0x14c00040e78a1a) (w 0x3a6172800080a7 0x2077c8510001 0x1c0400040f584e6 0x3e63f4800081ef)))) (q (q (q (w 0x207dc70b0001 0x245400040fd8306 0x40e59e80008203 0x2082c6a70001) (w 0x312c000410783ca 0x42e2e380008213 0x2014c0290001 0x1bc000410d856a)) (q (w 0x10e021800080df 0x2c2000c2470001 0x2c602a813f08fa 0x1d643a8844f0e9d) (w 0xcf42d78708821f 0x45623489968223 0x1d6a046c0b10119 0xb9c02640b1821e))) (q (q (w 0x5401a857c821f 0x8e414d8280822f 0x6fc0ec80a28233 0x842051c3af0742) (w 0x46e033822110ca 0x30a010c0210899 0x82c35984ed0382 0x171407f88c7002e)) (q (w 0x46401081d90ace 0x5e01d86010356 0xa14121801b0225 0x2b6405182a31072) (w 0x46400b8213043e 0x78401d860110fe 0x171407f83490042 0x5e0d5844d0ace)))))))) (q (q (q (q (q (q (w 0x35403a8bf9016d 0x6d41a086ba8037 0x6600c857a8043 0x1f0a03ac54f063d) (w 0x28e25d84bd036e 0x40406780150af9 0x30e0c280f6816f 0x3dc04d80570175)) (q (w 0xac068810d0606 0x524039809a8177 0x4b41df80ac81ab 0x3fe03480a90e56) (w 0x404380d5005e 0x18bc3774001812a 0x187405781118222 0x43c3ee41138076))) (q (q (w 0x22c37c875d04ba 0x44e00c8113021f 0x46629b842b0176 0x1e41a080ff0011) (w 0x464017813b0082 0x14dc21580bb0002 0x3f4086809a8177 0xd0403c40fd8056)) (q (w 0x3f400d890501ff 0x14dc07480c501b6 0x2ec0b5800081fb 0x422000c53701fa) (w 0x267c14140bb82ce 0x172404540fd8056 0xe74055804d05ce 0xa34061410981a6)))) (q (q (q (w 0x442086c0e30212 0x1ed2088c03b0c3a 0x212c057811101d6 0x32c34a40af90b6) (w 0x43402080af1042 0x2ec000853d01fa 0x184292859c81d7 0x25c05f80290b22)) (q (w 0x14f404c8907106e 0x605d800101d6 0xc0c04d80a1055d 0x10ac08980d100be) (w 0x1fa02fc42f0a6e 0x17c002800704ba 0x2a202fc5370032 0x25e0048069025a))) (q (q (w 0x25c1a080d900f1 0x168204bc02b0082 0x27c09b8329072a 0x3e402a835304ba) (w 0x183c215809700be 0x15629b80190002 0x241401085011819 0x15407480c50036)) (q (w 0x42407b401b8a6e 0xac21780ae8043 0xaac0ea80c70042 0x1a1c0c2402192b6) (w 0x5dc063808d003a 0x36c2178837028e 0xd3200ec53d0612 0xac01e890502ee))))) (q (q (q (q (w 0x36c217801d005e 0x400d80210612 0x3bc0ea811a8003 0x66c0f5401b808e) (w 0x7603f80f704ba 0x38c0408acf0185 0x24410f808a8043 0x20dc03380db0d72)) (q (w 0x14ec00040558076 0x32c2e4810e80bf 0xb9c00089c10032 0x26c00c825d009a) (w 0x122026c0010a72 0x8c2024c185030e 0x21fc1d28237051e 0x1ec42d803b1096))) (q (q (w 0x22c069814d00ce 0x7ec026805f0002 0x2dc4275404d8002 0x10401e802f0012) (w 0x36434640098056 0x24015800100bf 0x14ec04c4009809a 0x13606d89c1120a)) (q (w 0x19e00480010046 0x1ee01780411209 0x4004802300ce 0x16bc4424001801a) (w 0x692004c34f0c42 0x1f7c4de84ed0432 0x132400487b5115e 0x216c425806d069e)))) (q (q (q (w 0x21fc07280330d42 0x672011c0010076 0x32c565853b0c42 0x6a033c9c1017a) (w 0x19c024808b043e 0x8c000833f05ce 0xd6a00dc02303f6 0x191c3d3882b0026)) (q (w 0xd3c05187b50fbe 0x39401986810012 0x2b2011c03b10fe 0x126053807d0b4e) (w 0x2cb40c78511087d 0x216c4258621110a 0x1ed4415818e80cf 0x19e42d884b00ce))) (q (q (w 0x104011805f0091 0x3c4017802b007a 0x15400dc0010036 0x1560e880be8047) (w 0xbc02080df043e 0x17e00080230036 0x1f7c3d3882b06b5 0x1e5c3e1873f0f6a)) (q (w 0xf401580f100be 0xbc02080df0026 0x374000801b0046 0xbc015804101be) (w 0x34000801b0046 0x118420c814c8003 0x3dc0618057009e 0x189c02586948027)))))) (q (q (q (w 0x1bd200dc5330fc2 0x1eec39b87a30632 0x2d9401f86ea8047 0xa8422786f68097) (w 0x8c0d58285024a 0xec30080b10096 0x3da011c80b127e 0x8e071802303aa)) (q (w 0x1d4c3778237007d 0x32c01d86010046 0x6c2998695017a 0x1fa009c0130002) (w 0x14cc1ce80ab0a62 0x4009800b01a6 0x6e07180c28027 0x1ec442a80170f65))) (q (w 0xfe29880008047 0x364025c90d00f1 0xfc00e405f800e 0x4e0098007000a) (w 0x25c0d70095 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107962483),(1,85772108693537),(4,74962256262181967859949600),(6,33),(7,16107061360),(8,657604719695413264),(9,1008919578443726963),(10,12282405043),(11,284758551601791847583887671328),(12,136905305702581),(13,8670789454447865020531),(14,8633895966300445950067),(15,1121526064218751090),(16,71031992780657636590796915),(17,4746653367376651254099040364937248),(18,1843345),(20,136901479989383),(21,1794203),(23,1269899),(24,121510666289266),(25,413),(26,12685041819),(27,16174653495),(28,15100747921),(29,432),(30,1286299),(31,15772418163),(32,1269907),(33,120408805539979),(34,12617924778),(35,12617859226),(36,9150666024536467619872),(37,8043604659541367644275),(38,113811735658630),(41,1499250),(42,824243953020043296),(44,116562327077014),(45,12282388594),(46,8080574708882250711094),(47,119857103298675),(48,1548461),(49,136904969928818),(50,12684976283),(51,614090803299848723907121643552),(52,10402971738),(53,100616455241842),(54,9150666050928169631776),(55,824253301218672775),(56,129207382007947),(58,136355616923763),(60,981893580485443699),(61,12282192006),(63,128654807089290),(65,15100739608),(66,14698381482),(67,10738606215),(70,14698528925),(73,14698537099),(74,1310867),(77,1053926984999059590),(78,10268860561),(82,995381289220464673),(88,7342811701981568587536459180195882),(89,1286297),(90,1053926984462155890),(91,74962256307228409897345139),(92,15772041355),(95,101167351947399),(96,128655142633619),(102,824256599686324359),(103,128655478374572),(104,128657558978707),(106,8633796887108643856518),(110,981898530502271091),(111,1116993322700849286),(112,136905372582002),(115,14765744275),(118,111233499189736339107602449),(121,175925551636497),(122,100615649935474),(123,819748601005752435),(125,100614911615090),(127,8523377629245750698099),(128,1843373),(129,16175038637),(130,12282060914),(131,129204898603122),(133,120409141207179),(138,104576031436796394391969818),(139,614090803668625977746161623155),(147,67706598131915523057901703),(161,8338761585115591278706),(177,72543851202616101191286928),(190,96723216235223459558146080),(192,8043708243432174264352),(194,94018043199622),(195,98416089710726),(197,1121495274805854322),(207,75263897394256962655232032),(214,925752),(222,74962256293717060856193056),(225,100617193595030),(245,128654404575370),(247,1085497266528657584),(253,13892796551),(257,136903963025522),(280,1035927979517337616),(306,84672462856327),(347,990891985593319539),(349,3758358545),(350,1121496924475826326),(351,1121530463137374361),(393,9150593988386597568662),(394,74962256072996693952176176),(399,1843404),(402,15101165721),(406,16711901298),(411,30790016974870),(419,16711778457),(423,9150666037732418633760),(470,8486493186234764419206),(483,15101190297),(488,1117016417344110707),(492,129207717011571),(495,129756399468732),(501,131951059468320),(503,1121528262436192337),(587,6936520760599708434457),(593,11807033199947459985440),(601,15705358563),(602,1058469622188712090),(603,16712114290),(630,3758489632),(637,75264524538506283131994285),(649,134704335839346),(672,136355884990579),(679,1117025213840203891),(690,15168348274),(707,136355281338483),(708,4026990624),(726,120954399686688),(759,134155586986098),(763,126457663119507),(768,3547447),(770,9003020034147788226716),(774,136905036890226),(780,9150535423447419543667),(782,3547457),(784,7583760416),(785,136904768422002),(792,120407999996018),(796,3514703),(800,3514715),(835,119856365101171),(842,69521278336081311319507059),(847,1053922586415644778),(866,1103481976277581939),(877,11807033199946923212832),(915,4169450593402606714912),(916,131951059501088),(917,927821796849270862),(930,1099010266179010764),(996,347),(1001,8634062628074497851506),(1006,32989040082969),(1008,80273610948662),(1020,1116992773346951200),(1024,3383599),(1025,123709756620954),(1029,416),(1037,13892788369),(1040,10268844167),(1044,175929444204576),(1051,12282183822),(1060,15100756121),(1069,428),(1073,12683968544),(1081,120407261847691),(1087,3547439),(1090,1117015865104793657),(1102,824241204979908742),(1111,1117024661197946937),(1124,101717107744910),(1128,12282380345),(1154,100615112966278),(1155,100615113023631),(1159,7600752195183987212422),(1163,166033839439910),(1183,3416427),(1197,16107307057),(1227,12765628834750780792858),(1353,113810192154769),(1376,100616052613262),(1381,136351656902713),(1464,67707889381477186628796509),(1470,1117019163639873575),(1495,1116992772810154000),(1511,8634098644228005576842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x70c2cc835103dd 0x36c41b83ad00ba 0x42c021853304fa 0x51a021c0d10136) (w 0x35c132814d024e 0x4c000808d0086 0x36c34a4043807e 0x12c29980c100bb)) (q (w 0x4c01f80430182 0x4e00085350002 0x1a7a021c21d10c5 0x216c3208531132e) (w 0x3c4034872b16e2 0xac020803d005e 0x10401580fe8097 0x4009804b01b2))) (q (q (w 0x1b84255801680fb 0x5e37886f70dea 0x1b1415b840d0c09 0x5c3ee82e7019e) (w 0x4543ad408b806e 0x2363a787030ea2 0x1d4a045c42f0115 0x2df4140408d811a)) (q (w 0xb9c0678497046a 0x180456580170b12 0x20840c040178076 0x5e015803d002e) (w 0x5c39787ad0045 0x12c020808b006e 0xf442d8641011a 0xfc03e80f10056)))) (q (q (q (w 0x13ea00bc0130002 0x8e014852b07be 0x18642cf88c90625 0xd405f86870a82) (w 0x1e40168297002a 0x9f401787e10056 0x5da00ac0db0082 0xa42178023045a)) (q (w 0x2fc01e8001002a 0xd4343814b0676 0xac03c802d052e 0x10413e802f0fc2) (w 0x14d400b801301b6 0x13c07b40018002 0x600680008027 0x6a009c0130039))) (q (q (w 0x560738071120a 0x6c010816f0129 0x11d400a40178002 0x14dc02e40158002) (w 0x51c0b780810016 0x400b883701b6 0x5bc5494015802a 0x5629c8014802f)) (q (w 0xa1200dc4270001 0x14cc05880f30462 0x180449f87f912b6 0x2b2c01d880b0c3a) (w 0x15c05e88030036 0x4c07b814d03aa 0x20c00a809b004a 0x5bc48740138002))))) (q (q (q (q (w 0x2e005809501a6 0x1ca2009c0010026 0x11c02e82e70a66 0x14402789071006) (w 0x20dc00580db113a 0x1fe2005c0010026 0x5c29a895b084e 0x2c02680010016)) (q (w 0x17c25a831e8017 0x40038005003a 0xf4403c40058016 0x35c0a68027000e) (w 0x40058005084e 0x1e07688ae800b 0x3400088490009 0x14c406f8048800b))) (q (q (w 0x21c0028041005e 0x3400d800102de 0x4402180448017 0x1040178187030a) (w 0xc1f54011800a 0x152009cacb007a 0x14c4009401592b6 0xf40018014802f)) (q (w 0x4400d80170a62 0x1401e800b0006 0x4601280008017 0xdc0678463056d) (w 0x1b3c36382e7132e 0xaec2c486d70d9a 0x2b2c42d86410026 0x2c015804101e2)))) (q (q (q (w 0xf400880030036 0x1ec0024013800a 0x40408b8296802b 0x35c03781b100ea) (w 0x4c08081eb002a 0x6c005802f0002 0x41ec800b800a 0x421d800a8027)) (q (w 0x13b40038bae802f 0x18e44ad817d069e 0xec43f861d10b6 0xc92003c0330d02) (w 0x58a00ec0010a9e 0x2942538587071a 0x5b4002803d000e 0x7400080390026))) (q (q (w 0x1ba003c00b002e 0xd40328081019a 0x1c05b81011582 0xbc01c8017003a) (w 0x4005816d000a 0x256c25140078026 0xec30e80110006 0xe002801b007a)) (q (w 0x52005c535000d 0xac005800301ba 0x41e38007000a 0xe0318001800e) (w 0x3a002c53700d9 0xcb2003c0010012 0x34002400b8002 0x1dc05a40038006)))))) (q (q (q (q (q (w 0x23c044813d00e6 0xfbc31181cf0396 0xe541c6872709ee 0x80c3a282e70316) (w 0x7c01885190b3e 0x3425b80190016 0xc000800f043e 0x6b2001c0030a7a)) (q (w 0x400780031596 0x1600080e08007 0x18c43e9400b8006 0xa008c02b010a) (w 0x2f402c40138a66 0x14a411a8513066e 0x15942d0859f019e 0xc42598001006e))) (q (q (w 0x342c482e70022 0x16b43b040158002 0xb9c0088031002a 0x4298800d0b12) (w 0x2c56580030026 0x20040ea89168007 0x68c0d8861300de 0x3c44e806b1052)) (q (w 0x2e406d88d10bee 0x14dc000810700b6 0x7140a1400b8006 0x1ac1488041179e) (w 0x16c08280db00fe 0x2c001c0010006 0xe29880028017 0xe001800d0015)))) (q (q (q (w 0x14ec001400b8a72 0x17bc213819e8027 0x12cc2b2800f096e 0x2e000800b0026) (w 0x3c0058acb0c41 0xc29a800100a6 0x24c0fd80b48007 0xa005c0010056)) (q (w 0x4e2178003801a 0x2600985390011 0x260048001001d 0xd1a00ac4290005) (w 0x80c030860d0722 0x6425b82bf0316 0x5e29b80010006 0x5c00081bd001d))) (q (q (w 0xa007c00d0a66 0x12406a40178166 0xc0b58821013a 0x1e00980068033) (w 0x22145d783c90629 0x1c00583eb00ce 0x5c004801912b6 0x2d2003c00d0026)) (q (w 0x5ac000802b10e6 0x265a004c0031042 0x1a7c3958b710f92 0x354078802f00d2) (w 0x274410816b002e 0x1c29880090006 0x1a004c0031036 0x14003400b8a62))))) (q (q (w 0x14a42898058800b 0xc408185a1019e 0x1b6c17380110c0a 0x32c2b2803b0c3a) (w 0x12cc00480030002 0x1c00780050016 0x340038535002e 0x3ec4644005802a)) (q (w 0xaf4017804101be 0x16c06480f50522 0x18001000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h61 h79 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1119 82),(R u34 Z2122 34),Z3579⟩,⟨(R Z349 u87 87),(R (R Z1363 u31 31) u59 59),Z2368,Z3826⟩,⟨(R u79 Z645 79),(R u126 Z1546 126),Z2699,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),Z3086,Z4091⟩⟩,⟨⟨(R u65 Z118 65),(R u23 Z1192 23),(R u108 (R u107 Z2252 107) 108),Z3632⟩,⟨(R u65 Z443 65),(R u32 Z1400 32),(R u108 Z2472 108),Z3858⟩,⟨Z671,(R u98 Z1735 98),(R u126 Z2781 126),Z3985⟩,⟨(R u82 (R Z916 u66 66) 82),Z1973,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4126⟩⟩,⟨⟨(R u1 Z211 1),Z1248,Z2276,Z3739⟩,⟨Z520,(R Z1441 u96 96),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u79 Z761 79),(R u107 Z1792 107),Z2872,Z4010⟩,⟨(R u18 Z985 18),Z2020,Z3328,Z4144⟩⟩,⟨⟨Z287,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z579,(R (R Z1497 u95 95) u125 125),Z2647,Z3920⟩,⟨(R u32 Z796 32),Z1867,(R (R Z2959 u123 123) u125 125),Z4048⟩,⟨(R u23 Z1039 23),Z2056,Z3496,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u23 Z1130 23),(R u98 Z2148 98),Z3594⟩,⟨Z402,Z1369,(R u126 Z2374 126),Z3831⟩,⟨Z650,(R u32 (R Z1627 u31 31) 32),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R (R Z3095 u44 44) u59 59),Z4099⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1200 32),(R u108 (R u107 Z2256 107) 108),Z3641⟩,⟨(R u65 Z450 65),Z1404,Z2488,Z3863⟩,⟨Z700,(R u98 Z1740 98),(R u126 Z2793 126),Z3993⟩,⟨(R u23 Z934 23),(R Z1983 u55 55),(R u63 Z3269 63),Z4130⟩⟩,⟨⟨(R u65 Z226 65),Z1260,Z2291,Z3758⟩,⟨(R u79 Z544 79),Z1452,Z2594,Z3902⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1802 34),(R u119 Z2886 119),Z4014⟩,⟨(R u82 Z1000 82),Z2031,Z3337,Z4148⟩⟩,⟨⟨(R u23 Z303 23),(R u18 Z1303 18),Z2333,Z3799⟩,⟨(R u108 Z607 108),(R u32 Z1501 32),Z2655,Z3926⟩,⟨(R u79 Z807 79),Z1881,Z2965,Z4056⟩,⟨(R Z1070 u87 87),Z2064,Z3538,(R Z1070 u87 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u108 (R u98 Z2158 98) 108),Z3613⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),(R u63 Z2390 63),Z3837⟩,⟨(R u79 Z656 79),(R u32 (R Z1631 u31 31) 32),(R u119 Z2730 119),Z3954⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),(R u108 Z3113 108),Z4107⟩⟩,⟨⟨Z146,(R (R Z1229 u87 87) u96 96),(R u108 Z2261 108),Z3680⟩,⟨Z471,(R u32 Z1412 32),Z2525,Z3875⟩,⟨Z719,Z1752,(R u127 (R u119 Z2834 119) 127),Z4000⟩,⟨Z951,(R u119 Z2003 119),(R u63 (R u32 Z3273 32) 63),Z4135⟩⟩,⟨⟨(R u65 Z233 65),Z1268,(R Z2300 u61 61),Z3763⟩,⟨(R u79 Z550 79),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨Z788,(R u108 (R u98 Z1836 98) 108),(R Z2911 u128 128),Z4040⟩,⟨(R u82 Z1011 82),Z2044,Z3434,Z4154⟩⟩,⟨⟨(R Z322 u15 15),(R u82 Z1323 82),Z2356,Z3805⟩,⟨Z618,Z1508,Z2670,Z3932⟩,⟨Z814,Z1892,(R u126 Z2992 126),Z4060⟩,⟨(R u18 Z1081 18),(R u107 Z2091 107),Z3543,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 (R u23 Z1184 23) 32),(R u108 (R u107 Z2200 107) 108),Z3617⟩,⟨(R u1 Z426 1),Z1394,(R Z2458 u44 44),Z3847⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1669 1) 34),Z2753,Z3958⟩,⟨(R u82 Z909 82),Z1958,(R u126 Z3223 126),Z4111⟩⟩,⟨⟨(R Z191 u66 66),Z1239,(R u108 Z2267 108),Z3686⟩,⟨(R Z509 u66 66),Z1428,(R u34 (R u18 Z2551 18) 34),Z3883⟩,⟨Z723,(R u107 Z1780 107),(R u127 (R u119 Z2846 119) 127),Z4006⟩,⟨Z970,Z2014,Z3319,Z4139⟩⟩,⟨⟨Z249,Z1280,Z2320,Z3774⟩,⟨(R u107 (R u79 Z556 79) 107),Z1490,(R u119 Z2632 119),Z3914⟩,⟨Z792,Z1852,(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u23 Z1027 23),Z2052,Z3489,Z4159⟩⟩,⟨⟨Z333,(R u82 Z1332 82),(R u126 Z2361 126),Z3810⟩,⟨Z627,(R u126 Z1533 126),Z2690,Z3936⟩,⟨Z830,(R Z1903 u97 97),(R u126 Z3003 126),Z4079⟩,⟨(R u18 Z1094 18),(R u107 Z2106 107),Z3572,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1120 82),(R u34 Z2125 34),Z3589⟩,⟨Z353,(R (R Z1364 u31 31) u59 59),(R u126 Z2369 126),Z3828⟩,⟨(R u79 Z646 79),(R Z1547 u96 96),Z2700,Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),(R (R Z3092 u44 44) u59 59),Z4093⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1196 32),(R u108 (R u107 Z2253 107) 108),Z3633⟩,⟨(R u65 Z446 65),(R u32 Z1401 32),(R u108 Z2474 108),Z3860⟩,⟨Z692,(R u98 Z1736 98),(R u126 Z2787 126),Z3986⟩,⟨Z917,Z1976,(R (R u126 Z3229 126) u128 128),Z4127⟩⟩,⟨⟨(R u1 Z212 1),Z1251,Z2278,Z3741⟩,⟨(R u79 Z539 79),(R Z1442 u96 96),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R (R u79 Z771 79) u95 95),(R Z1795 u97 97),(R Z2881 u55 55),Z4011⟩,⟨(R u82 Z997 82),Z2021,Z3331,Z4145⟩⟩,⟨⟨Z288,(R u18 Z1293 18),Z2329,Z3791⟩,⟨(R Z588 u44 44),(R Z1498 u125 125),Z2652,Z3921⟩,⟨(R u32 Z797 32),Z1872,(R (R Z2960 u123 123) u125 125),Z4051⟩,⟨Z1057,Z2057,Z3505,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1132 23),(R u98 Z2151 98),Z3595⟩,⟨Z403,Z1370,(R u126 Z2375 126),Z3832⟩,⟨Z652,(R u32 (R Z1628 u31 31) 32),(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R u18 Z891 18),(R u98 Z1942 98),(R (R Z3096 u44 44) u59 59),Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1202 32),(R u108 (R u107 Z2257 107) 108),Z3644⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),Z2499,Z3864⟩,⟨Z701,(R u98 Z1742 98),(R u126 Z2794 126),Z3994⟩,⟨(R u23 Z935 23),(R Z1984 u55 55),(R u63 Z3270 63),Z4131⟩⟩,⟨⟨(R u65 Z227 65),Z1262,Z2294,Z3760⟩,⟨(R u107 (R u79 Z545 79) 107),(R (R Z1469 u31 31) u61 61),Z2598,Z3904⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1811 34),(R u119 Z2888 119),Z4034⟩,⟨(R u82 Z1007 82),Z2039,Z3339,Z4149⟩⟩,⟨⟨(R u23 Z310 23),(R u18 Z1306 18),Z2342,Z3800⟩,⟨(R u108 Z610 108),(R u32 Z1502 32),Z2656,Z3928⟩,⟨(R u79 Z808 79),Z1882,Z2968,Z4057⟩,⟨(R Z1072 u87 87),Z2070,Z3539,(R Z1072 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u98 Z2160 98),Z3614⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),(R u63 Z2396 63),Z3839⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1663 1) 34),Z2736,Z3955⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),(R u108 Z3117 108),Z4108⟩⟩,⟨⟨Z159,(R (R Z1230 u87 87) u96 96),(R u108 Z2262 108),Z3682⟩,⟨Z472,(R u32 Z1413 32),(R Z2537 u97 97),Z3880⟩,⟨Z720,Z1765,(R u127 (R u119 Z2837 119) 127),Z4003⟩,⟨Z952,(R Z2006 u111 111),(R u63 (R u32 Z3274 32) 63),Z4136⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R Z2302 u61 61),Z3764⟩,⟨(R u107 (R u79 Z551 79) 107),Z1478,(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R u32 Z789 32),(R u108 (R u98 Z1839 98) 108),Z2912,Z4041⟩,⟨(R u82 Z1012 82),Z2045,Z3451,Z4155⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1325 82),Z2357,Z3806⟩,⟨Z624,(R u32 Z1512 32),Z2671,Z3933⟩,⟨Z818,Z1893,Z2995,Z4061⟩,⟨(R u18 Z1083 18),(R u107 Z2093 107),Z3553,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 (R u23 Z1187 23) 32),(R u108 (R u107 Z2205 107) 108),Z3618⟩,⟨(R u65 Z434 65),(R u32 Z1395 32),Z2459,Z3848⟩,⟨Z663,(R u34 Z1714 34),Z2757,Z3959⟩,⟨(R u82 Z910 82),Z1959,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4112⟩⟩,⟨⟨(R Z193 u66 66),Z1242,(R u108 Z2268 108),Z3688⟩,⟨(R Z511 u66 66),Z1429,(R u34 (R u18 Z2557 18) 34),Z3884⟩,⟨(R u79 Z751 79),(R u107 Z1781 107),(R u127 (R u119 Z2849 119) 127),Z4007⟩,⟨(R u18 Z971 18),Z2016,Z3323,Z4141⟩⟩,⟨⟨Z261,Z1282,(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨(R u107 (R u79 Z557 79) 107),(R Z1494 u95 95),(R u119 Z2633 119),Z3915⟩,⟨(R u32 Z793 32),Z1854,(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z1032,Z2053,Z3491,Z4160⟩⟩,⟨⟨(R u79 Z335 79),(R u82 Z1334 82),(R u126 Z2363 126),Z3813⟩,⟨Z628,(R u126 Z1535 126),Z2691,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R u126 Z3004 126),Z4083⟩,⟨Z1100,Z2109,Z3574,Z1100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),(R u34 Z2134 34),Z3591⟩,⟨Z354,(R (R Z1366 u31 31) u59 59),Z2370,Z3829⟩,⟨(R u79 Z647 79),(R u32 Z1617 32),Z2707,Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R Z3093 u59 59),Z4095⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1197 32),(R u108 (R u107 Z2254 107) 108),Z3635⟩,⟨(R u65 Z447 65),Z1402,(R u108 Z2479 108),Z3861⟩,⟨Z694,(R u98 Z1737 98),(R u126 Z2788 126),Z3989⟩,⟨(R u23 Z922 23),(R Z1979 u55 55),(R u63 Z3235 63),Z4128⟩⟩,⟨⟨(R u65 Z221 65),Z1254,Z2281,Z3745⟩,⟨Z541,(R Z1446 u96 96),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨(R (R u79 Z772 79) u111 111),Z1799,(R Z2883 u55 55),Z4012⟩,⟨(R u82 Z998 82),Z2028,Z3333,Z4146⟩⟩,⟨⟨Z289,(R u18 Z1297 18),Z2330,Z3792⟩,⟨(R Z590 u44 44),(R (R Z1499 u95 95) u125 125),Z2653,Z3923⟩,⟨(R u79 Z804 79),Z1874,(R (R Z2961 u123 123) u125 125),Z4053⟩,⟨Z1058,Z2059,Z3528,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u23 Z1141 23),(R u108 (R u98 Z2154 98) 108),Z3596⟩,⟨Z404,(R Z1388 u95 95),Z2377,Z3833⟩,⟨Z653,(R u32 (R Z1629 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3952⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R u108 Z3111 108),Z4105⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R u108 (R u107 Z2258 107) 108),Z3652⟩,⟨Z455,(R u32 Z1407 32),Z2511,Z3866⟩,⟨Z713,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2799 126),Z3998⟩,⟨(R u23 Z936 23),Z1997,(R u63 (R u32 Z3271 32) 63),Z4133⟩⟩,⟨⟨(R u65 Z231 65),Z1264,(R Z2297 u61 61),Z3761⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),Z2604,Z3906⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1824 u44 44),(R u119 Z2889 119),Z4036⟩,⟨(R u82 Z1009 82),Z2041,Z3341,Z4150⟩⟩,⟨⟨(R u23 Z316 23),(R u82 Z1316 82),Z2344,Z3801⟩,⟨(R u108 Z611 108),(R u32 Z1503 32),Z2664,Z3930⟩,⟨(R u79 Z810 79),Z1886,Z2969,Z4058⟩,⟨(R Z1075 u87 87),Z2074,Z3540,(R Z1075 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u98 Z2161 98),Z3615⟩,⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2435,Z3840⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),(R u119 Z2739 119),Z3956⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4109⟩⟩,⟨⟨Z184,Z1235,(R u108 Z2265 108),Z3683⟩,⟨Z486,Z1423,(R Z2538 u97 97),Z3881⟩,⟨Z721,(R Z1768 u43 43),(R u127 (R u119 Z2840 119) 127),Z4004⟩,⟨Z963,Z2011,Z3317,Z4137⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2307,Z3765⟩,⟨(R u107 Z554 107),Z1479,(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z790,(R u108 (R u98 Z1840 98) 108),(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨Z1023,Z2046,Z3452,Z4156⟩⟩,⟨⟨Z330,(R u82 Z1329 82),(R u126 Z2358 126),Z3808⟩,⟨Z625,(R u32 Z1514 32),Z2673,Z3934⟩,⟨Z821,Z1898,(R u126 Z2997 126),Z4062⟩,⟨(R u18 Z1087 18),(R u107 Z2102 107),Z3559,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 (R u23 Z1190 23) 32),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3619⟩,⟨(R u65 Z437 65),Z1397,(R Z2460 u44 44),Z3849⟩,⟨Z664,(R u34 Z1716 34),(R Z2778 u62 62),Z3983⟩,⟨(R u82 Z912 82),Z1969,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4124⟩⟩,⟨⟨(R u1 Z205 1),Z1245,(R u108 Z2269 108),Z3733⟩,⟨Z512,Z1430,(R u34 (R u18 Z2560 18) 34),Z3885⟩,⟨(R u79 Z752 79),(R u107 Z1789 107),(R u119 (R Z2855 u87 87) 119),Z4008⟩,⟨(R u18 Z972 18),Z2017,Z3325,Z4142⟩⟩,⟨⟨Z276,Z1285,(R (R Z2325 u111 111) u125 125),Z3786⟩,⟨(R u107 Z558 107),(R (R Z1495 u95 95) u125 125),(R u119 Z2639 119),Z3916⟩,⟨(R u32 Z794 32),Z1855,Z2948,Z4046⟩,⟨(R u23 Z1037 23),Z2054,Z3493,Z4162⟩⟩,⟨⟨(R u79 Z341 79),Z1341,(R u126 Z2365 126),Z3817⟩,⟨Z637,(R u126 Z1536 126),Z2696,Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3015,Z4085⟩,⟨(R u82 Z1107 82),(R Z2115 u97 97),Z3575,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1126,(R u108 (R u98 Z2145 98) 108),Z3593⟩,⟨Z357,(R (R Z1367 u31 31) u59 59),(R u126 Z2371 126),Z3830⟩,⟨(R u79 Z648 79),(R u32 Z1618 32),Z2710,Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),(R (R Z3094 u44 44) u59 59),Z4097⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1199 32),(R u108 (R u107 Z2255 107) 108),Z3639⟩,⟨(R u65 Z449 65),Z1403,(R (R Z2485 u111 111) u128 128),Z3862⟩,⟨Z695,(R u98 Z1739 98),Z2789,Z3991⟩,⟨(R u23 Z924 23),(R Z1982 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4129⟩⟩,⟨⟨(R u65 Z225 65),Z1259,Z2285,Z3756⟩,⟨(R u79 Z543 79),Z1447,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 Z1800 34),(R Z2884 u55 55),Z4013⟩,⟨(R u82 Z999 82),Z2029,Z3335,Z4147⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2331,Z3794⟩,⟨(R Z591 u44 44),Z1500,Z2654,Z3924⟩,⟨(R u79 Z805 79),Z1880,(R (R Z2964 u123 123) u125 125),Z4055⟩,⟨Z1069,Z2060,Z3536,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u23 Z1151 23) u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3602⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),(R u63 Z2385 63),Z3835⟩,⟨Z654,(R u32 (R Z1630 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z3112,Z4106⟩⟩,⟨⟨Z139,Z1227,(R u108 (R u107 Z2259 107) 108),Z3665⟩,⟨Z460,(R u32 Z1411 32),Z2512,Z3868⟩,⟨Z716,Z1746,Z2802,Z3999⟩,⟨Z941,(R u119 Z2000 119),(R u63 Z3272 63),Z4134⟩⟩,⟨⟨(R u65 Z232 65),Z1265,(R Z2299 u61 61),Z3762⟩,⟨(R u107 Z548 107),(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨Z777,(R u108 (R u98 Z1827 98) 108),(R u119 Z2892 119),Z4038⟩,⟨(R u82 Z1010 82),Z2042,Z3384,Z4153⟩⟩,⟨⟨(R u23 Z319 23),(R u82 Z1319 82),(R Z2354 u62 62),Z3803⟩,⟨Z612,Z1506,Z2665,Z3931⟩,⟨(R u79 Z812 79),Z1887,(R Z2991 u62 62),Z4059⟩,⟨Z1076,Z2083,Z3542,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R u108 (R u107 Z2198 107) 108),Z3616⟩,⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R Z2456 u44 44),Z3841⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z3957⟩,⟨(R u82 Z907 82),Z1955,(R u126 Z3222 126),Z4110⟩⟩,⟨⟨Z185,Z1236,(R u108 Z2266 108),Z3684⟩,⟨Z497,Z1424,(R Z2539 u97 97),Z3882⟩,⟨Z722,(R u107 Z1777 107),(R u127 (R u119 Z2843 119) 127),Z4005⟩,⟨(R Z966 u87 87),Z2013,Z3318,Z4138⟩⟩,⟨⟨(R u65 Z239 65),Z1277,Z2309,Z3773⟩,⟨(R u79 Z555 79),Z1481,(R u119 Z2621 119),Z3913⟩,⟨(R u32 Z791 32),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨(R u23 Z1025 23),Z2051,Z3488,Z4158⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1331 82),Z2359,Z3809⟩,⟨Z626,(R Z1525 u62 62),Z2682,Z3935⟩,⟨(R Z829 u96 96),(R Z1901 u97 97),(R u126 Z2998 126),Z4063⟩,⟨(R u18 Z1089 18),(R u107 Z2103 107),Z3560,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 (R u23 Z1191 23) 32),(R u108 (R u107 Z2250 107) 108),Z3620⟩,⟨(R u65 Z440 65),(R u32 Z1399 32),(R Z2461 u44 44),Z3854⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),(R Z2779 u62 62),Z3984⟩,⟨(R u82 Z914 82),Z1971,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4125⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R u108 Z2275 108),Z3735⟩,⟨Z515,Z1440,(R u34 (R u18 Z2561 18) 34),Z3886⟩,⟨(R u79 Z755 79),(R u107 Z1790 107),Z2859,Z4009⟩,⟨(R u18 Z983 18),Z2019,Z3327,Z4143⟩⟩,⟨⟨Z282,Z1286,(R (R Z2326 u111 111) u125 125),Z3787⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R Z2644 u123 123),Z3918⟩,⟨Z795,Z1866,Z2958,Z4047⟩,⟨(R u23 Z1038 23),Z2055,Z3495,Z4163⟩⟩,⟨⟨(R u79 Z344 79),Z1343,(R u126 Z2367 126),Z3823⟩,⟨Z638,(R u126 Z1545 126),Z2697,Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z3071,Z4087⟩,⟨(R u82 Z1113 82),Z2117,Z3577,(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
