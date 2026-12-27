import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136349643374616) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 5033746447) (lf 112434676557187076642734132)) (node (node (lf 3154255887) (lf 136351656640566) (lf 3154255887) (lf 3154255887)) (lf 133603213631667) (lf 999917328870719638) (lf 3293443)) (node (lf 1253401) (lf 102816351084699) (lf 1585337444088905816) (lf 3522875)) (node (lf 1859747) (lf 6912925767) (lf 130307900334283) (lf 3506539))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 1548461) (lf 1728595) (lf 70926621122665)) (node (node (lf 14027071633) (lf 12885729344) (lf 14027071633) (lf 14027071633)) (lf 12685058197) (lf 136903762043093) (lf 3277077)) (node (lf 32437539397651) (lf 35738221977629) (lf 958565) (lf 3162439)) (node (lf 56628540153895) (lf 5436416009) (lf 16980484331) (lf 3375481))) (node (node (node (lf 1138699) (lf 15436374118) (lf 1138699) (lf 1138699)) (lf 1433773) (lf 7852433491) (lf 2072701)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 12282380438) (lf 14832787611) (lf 3195173)) (node (lf 10478164998020038606868) (lf 106115557138589) (lf 127008828350631) (lf 3408215)) (node (lf 6715398561535624495238) (lf 7181279307) (lf 16040960233) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 15369355310) (lf 13624500363) (lf 13624500363)) (lf 32439284441139) (lf 1540279456911474758) (lf 139104060407996)) (node (node (lf 47832447000599) (lf 16241279077) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 68725987057693) (lf 3277107)) (node (lf 157231907782670) (lf 12953559201) (lf 136904835915945) (lf 3539297)) (node (lf 32438747504683) (lf 6241755149) (lf 134706483716307) (lf 136349106503696)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (lf 8633859947400709554314) (lf 183623408467982) (lf 139104664576213)) (node (node (lf 3154239495) (lf 117660227125306) (lf 3154239495) (lf 3154239495)) (lf 8929061901273753084066) (lf 53332287348809) (lf 3482023)) (node (lf 119307280507029) (lf 846779546229620890) (lf 63229100089443) (lf 3408193)) (node (lf 1417379) (lf 127008023060679) (lf 1071986469458690250) (lf 3285391))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 12470512450370236071954) (lf 66528305946681)) (node (node (lf 1812127763) (lf 133053792796736) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 136903762043033) (lf 3490073)) (node (lf 10404224881745549475850) (lf 68723839311901) (lf 2007269) (lf 3244363)) (node (lf 56628540137479) (lf 14027399367) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 2885804043) (lf 16241680498) (lf 2885804043) (lf 2885804043)) (lf 12953444497) (lf 14564368595) (lf 68727329235005)) (node (node (lf 10182981059645284720658) (lf 138552827412566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772813337) (lf 14966939803) (lf 3162407)) (node (lf 121508719763613) (lf 139101174472861) (lf 1044962122311188646) (lf 3539287)) (node (lf 3825541159) (lf 13758980235) (lf 15906709713) (lf 95667175669776))) (node (node (node (lf 86321394720907) (lf 136351119769646) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 119311441748167) (lf 1949918)) (node (node (lf 5838659591) (lf 16912449637) (lf 5838659591) (lf 5838659591)) (lf 1531963) (lf 14832803997) (lf 3473719)) (node (lf 106113677861009) (lf 680003) (lf 136904835670185) (lf 3408231)) (node (lf 58827831894059) (lf 15906480331) (lf 134156727894194) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 6510223433) (lf 139104933028021)) (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 1482805) (lf 66526426882073) (lf 3211529)) (node (lf 972865490711134356) (lf 35738222026797) (lf 133606435250403) (lf 3522881)) (node (lf 1876137) (lf 126457260597382) (lf 1071985919098699946) (lf 3424627))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (lf 166029410254886) (lf 16309215443) (lf 13872528070710125068344)) (node (node (lf 5570256915) (lf 786499) (lf 5570256915) (lf 5570256915)) (lf 30239992635415) (lf 977398781112287384) (lf 3522845)) (node (lf 10537361547) (lf 106115557187757) (lf 1612345848116297798) (lf 3457359)) (node (lf 100617059377319) (lf 14564335817) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 5033517067) (lf 16912769148) (lf 5033517067) (lf 5033517067)) (lf 1581229) (lf 16443449557) (lf 14020102025498287898684)) (node (node (lf 117108525703317) (lf 15704342624) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023607) (lf 122060556288154) (lf 3162411)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 66527500755017) (lf 3277149)) (node (lf 7046897705) (lf 1679437) (lf 130857723298000) (lf 9664225296))) (node (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 92487031301390908245950482) (lf 119311441649815) (lf 8658034785)) (node (node (lf 118207768879251) (lf 136354877866086) (lf 118207768879251) (lf 118207768879251)) (lf 32439015923739) (lf 139103053717661) (lf 3211577)) (node (lf 105563922038928) (lf 1745097) (lf 59930565173291) (lf 3539303)) (node (lf 90068884478223274941366282) (lf 14027432077) (lf 2007157) (lf 105563317338136)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 1417387) (lf 53331750363153) (lf 9150688575524852891828)) (node (node (lf 1225023080250851340) (lf 138550948364346) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 7852204085) (lf 53332287234073) (lf 3457297)) (node (lf 1269787) (lf 68723570860085) (lf 1876069) (lf 3227973)) (node (lf 1026919682631073954) (lf 7047028807) (lf 59930564993069) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 786467) (lf 84122371432583) (lf 84122371432583)) (lf 11745452199) (lf 1089988771796639890) (lf 16712106216)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 14967087315) (lf 3473695)) (node (lf 837755303000948874) (lf 139100906021045) (lf 128108608643271) (lf 3277139)) (node (lf 127004935774343) (lf 14564270217) (lf 1958063) (lf 3441023))) (node (node (node (lf 10403045515) (lf 11677491246) (lf 10403045515) (lf 10403045515)) (lf 1384593) (lf 16443416725) (lf 139104664395965)) (node (node (lf 1677910035) (lf 15435874405) (lf 1677910035) (lf 1677910035)) (lf 35737953542169) (lf 68725987057749) (lf 3440943)) (node (lf 1812127759) (lf 1441222253865304120) (lf 16712016103) (lf 3408225)) (node (lf 1384585) (lf 6241787981) (lf 1666395641519816786) (lf 15369109520))) (node (node (node (lf 1140973575) (lf 15369420854) (lf 1140973575) (lf 1140973575)) (lf 133602945179827) (lf 8191327264458147414166) (lf 3187075)) (node (node (lf 118209782145159) (lf 138554169589866) (lf 118209782145159) (lf 118209782145159)) (lf 1414162721943142426) (lf 53332555800657) (lf 3391803)) (node (lf 811043) (lf 125358554317000) (lf 1630362445917274154) (lf 3342697)) (node (lf 129205167038635) (lf 8707854109071898132620) (lf 68727329415253) (lf 15369175064))))) (node (node (node (node (node (lf 1138823) (lf 138548666662936) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 183623811153990) (lf 139104933028083)) (node (node (lf 3154239499) (lf 138550679928886) (lf 3154239499) (lf 3154239499)) (lf 133602945163411) (lf 1777753) (lf 3326211)) (node (lf 10330573011789929414664) (lf 103366643826858) (lf 1585337444088905808) (lf 3277117)) (node (lf 434217) (lf 5839052807) (lf 130307900334251) (lf 3539307))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 1417357) (lf 63227757764691) (lf 70926621122649)) (node (node (lf 7674566190327676371080) (lf 15369502784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16443220149) (lf 119311441764505) (lf 3326229)) (node (lf 32437539397643) (lf 68723839311925) (lf 1876195) (lf 3211591)) (node (lf 30239724199943) (lf 7047159881) (lf 15906726093) (lf 3424633))) (node (node (node (lf 1006739467) (lf 15704342563) (lf 1006739467) (lf 1006739467)) (lf 12953444521) (lf 6241853525) (lf 70926889492541)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 12282282134) (lf 14832722075) (lf 3260709)) (node (lf 10478164998020038606860) (lf 139101174472885) (lf 1071984270166999238) (lf 3424599)) (node (lf 8486285992611741450374) (lf 7181262859) (lf 16040960209) (lf 85771570872336))) (node (node (node (lf 1155085) (lf 126455514972206) (lf 1155085) (lf 1155085)) (lf 63225610018867) (lf 1540279456911474710) (lf 1139544861982818492)) (node (node (lf 3691175955) (lf 16242221170) (lf 3691175955) (lf 3691175955)) (lf 94298575369917379513745432) (lf 68725718491165) (lf 3309875)) (node (lf 88521223381137) (lf 12953551008) (lf 16712016073) (lf 3162467)) (node (lf 58827026571307) (lf 7315496973) (lf 134706483716275) (lf 138548129792016)))) (node (node (node (node (lf 1335435) (lf 100066027552796) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 1712209) (lf 139104664576181)) (node (node (lf 122887) (lf 12483035194) (lf 122887) (lf 122887)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3514795)) (node (lf 119307817394327) (lf 102816283967642) (lf 106993846205060452603936802) (lf 3440961)) (node (lf 1482915) (lf 118210990497927) (lf 1071986469458690218) (lf 3482023))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 14430150867) (lf 70926621024345)) (node (node (lf 3422740499) (lf 136352327729216) (lf 3422740499) (lf 3422740499)) (lf 31339772796967) (lf 136903762026649) (lf 3244315)) (node (lf 102814874558611) (lf 68723570745373) (lf 1892455) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 14564270279) (lf 16980484301) (lf 3375485))) (node (node (node (lf 5033287691) (lf 16643981347) (lf 5033287691) (lf 5033287691)) (lf 1581231) (lf 14832804051) (lf 14020102025498824900700)) (node (node (lf 10182981059645553156114) (lf 827488) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524279136309) (lf 14161633435) (lf 3211559)) (node (lf 121508719730837) (lf 139100905971869) (lf 1071984270166769830) (lf 3211609)) (node (lf 2751782921) (lf 129206375243915) (lf 1941737) (lf 100065222246416))) (node (node (node (lf 112710479093899) (lf 138550143057966) (lf 112710479093899) (lf 112710479093899)) (lf 63225610002451) (lf 119311441748119) (lf 8658067577)) (node (node (lf 5838921751) (lf 16913309820) (lf 5838921751) (lf 5838921751)) (lf 33539064487979) (lf 16980353229) (lf 3506487)) (node (lf 88521156264080) (lf 811075) (lf 9150634525732254580904) (lf 3424615)) (node (lf 58827026554891) (lf 13758980237) (lf 134156727763122) (lf 95667712540696)))) (node (node (node (node (lf 1006706695) (lf 117658213859356) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 5436416017) (lf 136905641074869)) (node (node (lf 79174434898054) (lf 128655343566906) (lf 79174434898054) (lf 79174434898054)) (lf 3825639475) (lf 66526963769429) (lf 3293449)) (node (lf 972861642219094152) (lf 35738222026781) (lf 1053968771944571042) (lf 3547567)) (node (lf 1482925) (lf 1646665) (lf 1941613) (lf 3473779))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 166029410254862) (lf 14430134419) (lf 13872528070709319761976)) (node (node (lf 5570453523) (lf 1876035) (lf 5570453523) (lf 5570453523)) (lf 1396146674501828646) (lf 1117012018962530456) (lf 3359007)) (node (lf 12550643867) (lf 106115557187741) (lf 1612345848116297766) (lf 3490127)) (node (lf 127005338443943) (lf 15638077641) (lf 9298226494919463764140) (lf 3359103))) (node (node (node (lf 10403029131) (lf 100067235512366) (lf 10403029131) (lf 10403029131)) (lf 1417361) (lf 14564368533) (lf 114852675792886373586534460)) (node (node (lf 954862087250813074) (lf 16241279072) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772715033) (lf 120960373571738) (lf 3309867)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 66527500754985) (lf 3293533)) (node (lf 1384615) (lf 5436448843) (lf 1990771) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 117659958689846) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 8658034753)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272303001642) (lf 139103053652125) (lf 3277113)) (node (lf 319523) (lf 1876169) (lf 58830516477995) (lf 3178857)) (node (lf 102816082665643) (lf 15906611405) (lf 68727597867123) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 14027432081) (lf 9298262528114529304756)) (node (node (lf 1225023080250851336) (lf 12885450816) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 12685058227) (lf 66526963769369) (lf 3490065)) (node (lf 1946378259) (lf 33539064438813) (lf 827491) (lf 3260741)) (node (lf 1368103) (lf 4899528713) (lf 68726792233005) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 1335392) (lf 92919001391241) (lf 92919001391241)) (lf 1071952929991475342) (lf 1744981) (lf 16712106200)) (node (node (lf 14161191059) (lf 14362083414) (lf 14161191059) (lf 14161191059)) (lf 100617327796375) (lf 14967087307) (lf 3490079)) (node (lf 1286173) (lf 103916399599773) (lf 128108608643239) (lf 3293523)) (node (lf 100617059360903) (lf 15638012041) (lf 16040943847) (lf 3473791))) (node (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (lf 1581201) (lf 1761367) (lf 139104597410012)) (node (node (lf 1677910023) (lf 15436914790) (lf 1677910023) (lf 1677910023)) (lf 66524816023605) (lf 53332555767837) (lf 3457327)) (node (lf 19193348118) (lf 1441222253865304120) (lf 15638257865) (lf 3440993)) (node (lf 1908905) (lf 7315529805) (lf 1666395641519816754) (lf 126453501706256))) (node (node (node (lf 1140973575) (lf 126456051843126) (lf 1140973575) (lf 1140973575)) (lf 102816485367955) (lf 999917878962176150) (lf 3195139)) (node (node (lf 819738705199775878) (lf 136355683172466) (lf 819738705199775878) (lf 819738705199775878)) (lf 103916399648939) (lf 70925010280529) (lf 3440955)) (node (lf 1368227) (lf 1630279) (lf 1630361895557480490) (lf 3391851)) (node (lf 129204227498123) (lf 5436432455) (lf 68727329415221) (lf 126454038577176))))) (node (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 183623811153934) (lf 136905641320661)) (node (node (lf 122891) (lf 105565599039546) (lf 122891) (lf 122891)) (lf 133603213598867) (lf 53332287348821) (lf 3350935)) (node (lf 88520954929301) (lf 103366643826842) (lf 1585337444088873040) (lf 3350935)) (node (lf 10773348927599370633250) (lf 6912794631) (lf 130307900137643) (lf 3309933))) (node (node (node (lf 9597689991) (lf 11677319203) (lf 9597689991) (lf 9597689991)) (lf 1941677) (lf 63227757748243) (lf 66528306077785)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 136903762043081) (lf 3211543)) (node (lf 3959644179) (lf 35738221912093) (lf 1908965) (lf 3342663)) (node (lf 56628540203047) (lf 5973286921) (lf 15906726061) (lf 3449251))) (node (node (node (lf 1812045835) (lf 15704809578) (lf 1812045835) (lf 1812045835)) (lf 11745435793) (lf 7852499029) (lf 68727329366109)) (node (node (lf 14161240211) (lf 133055269191766) (lf 14161240211) (lf 14161240211)) (lf 100617260679318) (lf 14967005387) (lf 3309861)) (node (lf 10478164998020038557708) (lf 106115557073053) (lf 1071984270166999206) (lf 3473751)) (node (lf 8486322021408760414342) (lf 12175328511995280900106) (lf 1958125) (lf 9663963152))) (node (node (node (lf 15944059559947) (lf 128654538260526) (lf 15944059559947) (lf 15944059559947)) (lf 63225878454323) (lf 1540279456911376406) (lf 3129472)) (node (node (lf 5838659603) (lf 16643981413) (lf 5838659603) (lf 5838659603)) (lf 94300641405253634983526424) (lf 12839492372788570325020) (lf 3359031)) (node (lf 106113677893785) (lf 581699) (lf 16712016041) (lf 3309923)) (node (lf 58827831877675) (lf 14027432139) (lf 134706483585203) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 102265050841116) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 6510223437) (lf 134706483601589)) (node (node (lf 3154239495) (lf 12483076154) (lf 3154239495) (lf 3154239495)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3547567)) (node (lf 119307817394325) (lf 1548349) (lf 106994141352965631956762658) (lf 3473729)) (node (lf 1417385) (lf 127008023044231) (lf 1071986469458493610) (lf 3359091))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 133605092925651) (lf 13872528070710125199448)) (node (node (lf 5570224147) (lf 138551351017536) (lf 5570224147) (lf 5570224147)) (lf 31339772796951) (lf 136903761928345) (lf 3440925)) (node (lf 10537361555) (lf 95509714830349899516968988) (lf 57731273482311) (lf 3359055)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 16980484269) (lf 3391869))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 1433745) (lf 16443416787) (lf 14020102025498824900668)) (node (node (lf 86321931657363) (lf 1876064) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558569) (lf 122060556353738) (lf 3260711)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 1071983720075411622) (lf 3178845)) (node (lf 7046766631) (lf 15772246155) (lf 1941713) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 63225878437907) (lf 122610110881991) (lf 8658067553)) (node (node (lf 84023517546404981246148614) (lf 128658296356966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 33539064487963) (lf 14832738461) (lf 3522871)) (node (lf 105563922071704) (lf 11953940565911115726914) (lf 1925227) (lf 3457383)) (node (lf 58827831861259) (lf 14832771277) (lf 1099011914909499570) (lf 100065759117336)))) (node (node (node (node (lf 2617319431) (lf 10469769244) (lf 2617319431) (lf 2617319431)) (lf 4094009357) (lf 6510223377) (lf 139104664330421)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 4094074931) (lf 53332287332377) (lf 3326217)) (node (lf 972865490711134344) (lf 68723839311931) (lf 1089997568963535010) (lf 3178821)) (node (lf 1876141) (lf 5436416071) (lf 68726792478797) (lf 3506547))) (node (node (node (lf 9740205152083120300038) (lf 14362001443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 166029410222094) (lf 133605092909203) (lf 136905641238745)) (node (node (lf 10134659219) (lf 16241279043) (lf 10134659219) (lf 10134659219)) (lf 1396146674501828630) (lf 1117012018962432152) (lf 3408159)) (node (lf 12550627475) (lf 139101174472891) (lf 1612345848116068390) (lf 3539279)) (node (lf 100616656707719) (lf 14027399305) (lf 1958123) (lf 3383707))) (node (node (node (lf 11476770955) (lf 102266258800686) (lf 11476770955) (lf 11476770955)) (lf 12953395345) (lf 16443482325) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 16643981408) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136297) (lf 122059885199514) (lf 3359023)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 13282128667113555558440) (lf 3318163)) (node (lf 11342766217) (lf 6241755211) (lf 64329148555315) (lf 9664462864))) (node (node (node (lf 1171471) (lf 12214599734) (lf 1171471) (lf 1171471)) (lf 102816619602099) (lf 122609976533143) (lf 8657838145)) (node (node (lf 118207768879239) (lf 133056611369066) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001626) (lf 1135028616360984732) (lf 3326265)) (node (lf 352291) (lf 1745101) (lf 1630362445917470794) (lf 3211625)) (node (lf 129204361732267) (lf 14832738445) (lf 66528306159701) (lf 10201333784)))) (node (node (node (node (lf 4764852231) (lf 128653330300956) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 14027399313) (lf 9298276040562678857908)) (node (node (lf 1225023080250834952) (lf 117660629778496) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3522833)) (node (lf 1946378251) (lf 68723570860077) (lf 860261) (lf 3293509)) (node (lf 30239724216359) (lf 5973352521) (lf 13429720636300764741676) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 1876003) (lf 110511187435657) (lf 110511187435657)) (lf 12953444525) (lf 5973385299) (lf 16712007896)) (node (node (lf 10403111059) (lf 14362124374) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 14967087259) (lf 3522847)) (node (lf 51131384569883) (lf 139100906021037) (lf 128108608413863) (lf 3342675)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 16040943791) (lf 3506559))) (node (node (node (lf 11476885643) (lf 11677728814) (lf 11476885643) (lf 11476885643)) (lf 864786797510852752) (lf 48934106488855) (lf 139104597409980)) (node (node (lf 3691192343) (lf 15704342629) (lf 3691192343) (lf 3691192343)) (lf 35737953443865) (lf 68725987057741) (lf 3506479)) (node (lf 19193348110) (lf 175930450911292) (lf 15638257833) (lf 3490145)) (node (lf 15637749897) (lf 5436448781) (lf 1666395641519685682) (lf 128652524994576))) (node (node (node (lf 3154255887) (lf 128655075131446) (lf 3154255887) (lf 3154255887)) (lf 133603213615283) (lf 972895731106496662) (lf 3227907)) (node (node (lf 963853893275631750) (lf 138554706460786) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916399648923) (lf 12987084341976316444752) (lf 3473723)) (node (lf 1400995) (lf 5839069255) (lf 131407546245347) (lf 3441003)) (node (lf 102816082649227) (lf 5436432399) (lf 68727597867061) (lf 128653061865496))))) (node (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (lf 8633913991695816810658) (lf 183623811121166) (lf 136905641320629)) (node (node (lf 3154239499) (lf 12482797626) (lf 3154239499) (lf 3154239499)) (lf 6863008549520194945170) (lf 66526426882133) (lf 3449251)) (node (lf 84122774184073) (lf 103366643761306) (lf 1859683) (lf 3375425)) (node (lf 1384611) (lf 98531217821732469624815622) (lf 131407411962059) (lf 3342701))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 12470386349580669698066) (lf 66528306077753)) (node (node (lf 1543675923) (lf 128655746220096) (lf 1543675923) (lf 1543675923)) (lf 1098981675319574676) (lf 119311441666201) (lf 3293463)) (node (lf 3959644171) (lf 68723839311917) (lf 1941733) (lf 3424585)) (node (lf 56628003266567) (lf 99135754527527676485877768) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 1812062219) (lf 16241279011) (lf 1812062219) (lf 1812062219)) (lf 1433769) (lf 7852433429) (lf 68727329366077)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (lf 35737953558581) (lf 14967005339) (lf 3326245)) (node (lf 121506840682651) (lf 139101174472877) (lf 8781695141208057757862) (lf 3490135)) (node (lf 1384489) (lf 15772262603) (lf 1958121) (lf 10939924496))) (node (node (node (lf 24740957921293) (lf 133052584837166) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 1540278906820018198) (lf 1958111)) (node (node (lf 3691175943) (lf 16644874360) (lf 3691175943) (lf 3691175943)) (lf 94300641436780481642561560) (lf 16980353237) (lf 3424567)) (node (lf 106113677893777) (lf 614467) (lf 15638012073) (lf 3342691)) (node (lf 32438747488267) (lf 14832738507) (lf 134156727894226) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 105563585773596) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 5436448785) (lf 139104933028053)) (node (node (lf 385039) (lf 15369453626) (lf 385039) (lf 385039)) (lf 8929061901273685835922) (lf 66526426882121) (lf 3383707)) (node (lf 720660063086346376) (lf 35738222026805) (lf 106994141370980030466244642) (lf 3506497)) (node (lf 1482921) (lf 117661167575174) (lf 1062978719843958954) (lf 3391859))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 16309199059) (lf 13872528070710125199416)) (node (node (lf 3422773267) (lf 14362001475) (lf 3422773267) (lf 3422773267)) (lf 31339772698647) (lf 1117012018962530504) (lf 3490077)) (node (lf 102814874558603) (lf 106115557187765) (lf 57731273482279) (lf 3440975)) (node (lf 88859811120682653817520134) (lf 13490512009) (lf 15906480301) (lf 3416479))) (node (node (node (lf 5033385995) (lf 16912449571) (lf 5033385995) (lf 5033385995)) (lf 12953428113) (lf 14832836821) (lf 14020102025498824769596)) (node (node (lf 99516339658901) (lf 15435874400) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558553) (lf 122060556353690) (lf 3309863)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 1908841) (lf 3244381)) (node (lf 3825541129) (lf 128656552321162) (lf 1908945) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 105565330604086) (lf 112710479126669) (lf 112710479126669)) (lf 92484965266054652776169490) (lf 122610110881943) (lf 8658067521)) (node (node (lf 100615582834835) (lf 133056342933606) (lf 100615582834835) (lf 100615582834835)) (lf 33539064422427) (lf 16980353181) (lf 3178809)) (node (lf 105563922071696) (lf 1679561) (lf 59930565173323) (lf 3506535)) (node (lf 90067113590792198824411146) (lf 15906513101) (lf 133605831098546) (lf 102264782405656)))) (node (node (node (node (lf 4764803079) (lf 10469810204) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 53331750395921) (lf 9298276040563618513076)) (node (node (lf 1224988445433233416) (lf 136351925076026) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 4094107701) (lf 66526963769417) (lf 3375377)) (node (lf 972865490711117960) (lf 33539064504349) (lf 1089999767986790562) (lf 3195205)) (node (lf 1876149) (lf 5973286983) (lf 68726792478765) (lf 3539315))) (node (node (node (lf 9740205152083657170950) (lf 14362632278) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360112928808026126) (lf 16309182611) (lf 136905574121688)) (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 1396146674501730326) (lf 1117012018828214424) (lf 3440927)) (node (lf 12550627467) (lf 103916399665309) (lf 1612345298024710182) (lf 3162451)) (node (lf 127005875314855) (lf 15638143177) (lf 1958119) (lf 3408255))) (node (node (node (lf 13624254603) (lf 105564793733166) (lf 13624254603) (lf 13624254603)) (lf 1581225) (lf 14832803989) (lf 139104664527037)) (node (node (lf 1237015) (lf 16912449632) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 1810525) (lf 3408175)) (node (lf 8117414157133615890572) (lf 1581121) (lf 13282196222757233557544) (lf 3375457)) (node (lf 15637749927) (lf 7315497035) (lf 64329148424243) (lf 9664503824))) (node (node (node (lf 1140973579) (lf 12214640694) (lf 1140973579) (lf 1140973579)) (lf 100617462112403) (lf 999917878962176198) (lf 3162371)) (node (node (lf 118209782161559) (lf 136355146301546) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272302936090) (lf 1827031) (lf 3359035)) (node (lf 417827) (lf 1876173) (lf 1630362445917470762) (lf 3309929)) (node (lf 102815948431499) (lf 15906480269) (lf 66528306159669) (lf 10201374744)))) (node (node (node (node (lf 2617434119) (lf 133051376877596) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 114912656949392) (lf 2039929)) (node (node (lf 79724190736521) (lf 12885688384) (lf 79724190736521) (lf 79724190736521)) (lf 16443154611) (lf 103972048137830297449857048) (lf 3178773)) (node (lf 3959660571) (lf 68723570860061) (lf 893029) (lf 3342661)) (node (lf 56628003282983) (lf 7047094345) (lf 13429788191944442740780) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 15435874339) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745468561) (lf 6241820755) (lf 136905574121688)) (node (node (lf 12013723795) (lf 15369683030) (lf 12013723795) (lf 12013723795)) (lf 12282380454) (lf 14832787659) (lf 3178789)) (node (lf 51131384569869) (lf 139100906021021) (lf 131407143526599) (lf 3359063)) (node (lf 127005875298439) (lf 1663051) (lf 16040911023) (lf 3539327))) (node (node (node (lf 13624369291) (lf 11677769774) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 47834326425623) (lf 139104597278908)) (node (node (lf 5838675991) (lf 15705350250) (lf 5838675991) (lf 5838675991)) (lf 66524816023593) (lf 53332555702301) (lf 3522863)) (node (lf 19193315342) (lf 175930450911288) (lf 136904835915977) (lf 3514795)) (node (lf 1400875) (lf 7315628109) (lf 1666395090623021106) (lf 133050571571216))) (node (node (node (lf 139279) (lf 133053121708086) (lf 139279) (lf 139279)) (lf 102816619585683) (lf 999917878962077846) (lf 3260675)) (node (node (lf 963870385950048390) (lf 138555109113976) (lf 963870385950048390) (lf 963870385950048390)) (lf 103916399583387) (lf 1585320401323098192) (lf 3506491)) (node (lf 1466531) (lf 6912811079) (lf 131407546245323) (lf 3457387)) (node (lf 129205167055019) (lf 5436399631) (lf 112434676543674628493180980) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde2480c43108ed 0x1ed435949038762 0x1b62483c707120b 0x1ed438349098f4a) (w 0x1c4634687109217 0x1a2c387490d86be 0xc12487c6bb06be 0x1e943d149118232)) (q (w 0x18bc48ac70b1227 0x14442a1491786be 0x246e25383789233 0x1d6a48ec7b50da9) (w 0x1e8e3d1891f8f4a 0x1d5a490c6310a0a 0x1ecc3324923920a 0x1ed43ab49258d1e))) (q (q (w 0x24a63da87b2924f 0x1414495c6650eae 0x1bde3da86f6925b 0x14dc3b6c6890ed9) (w 0x24a649487a0925f 0x242c36a49318cca 0x24d61f289029267 0x1a6a49bc68d0d79)) (q (w 0x7fc11d469b8ebe 0x24ee0d282309273 0x46449ec1df060d 0x1acc36a815d0466) (w 0x6ec161468f8d1e 0xa0418146b381e6 0x24fe3de86648dab 0x1af4332868d0f7d)))) (q (q (q (w 0x1b6c3c586b88d7b 0x250e1bd84609283 0x11fa4a2c0d70581 0x7a4119494781ea) (w 0x5fc142800e9293 0x253616882b29297 0x19324a7c31506b1 0x254633585fd0632)) (q (w 0x57a488c30d1221 0x87c32e495381ba 0x1bdc38349558436 0x25662d085d092af) (w 0x18f24adc1bd0a89 0x180c2f5495d8952 0x25862d0858892bf 0x241e1ae890702bd))) (q (q (w 0x258e3d687af0eb1 0x3a4b2c5630c6d 0x1d7c3ae4967906e 0x140c4b5c70f12d3) (w 0x25be3c5873092db 0x1b74399c75f0e65 0x1a1e34386e692e3 0x25ce0968131001d)) (q (w 0x1ad44bac7af0df1 0x221433a888a92ef 0x25ee33788d692f3 0x25f6099882f12e5) (w 0x3a4bfc96d06b9 0x20cc007498190a2 0x20ee41d800e9067 0x1c7a417c82f001d))))) (q (q (q (q (w 0x260e363836d0d0a 0x246a4c2c7b90cc9 0x25ac1ae44a38946 0x1a2634486da9237) (w 0x1b924c3c70d046a 0x245431849898f6a 0x262e4c48706922b 0xdb43a587a90e2d)) (q (w 0x263e34586ea931b 0x196a4c8c6bb056e 0x1d0a4c9c5270a52 0x265e35b89958f4a) (w 0x1ed439f499988ca 0x267634386b69337 0x267e35d898f0571 0x1eea415c82b001d))) (q (q (w 0x1b6e33286db0f16 0x1a3436f49a1846a 0x21cc16888c68dbf 0x13ac1bc49a3913a) (w 0x21cc2458880934b 0x266c3ab49a790ea 0x26ae3d787ac9353 0x18ea4d6c68b0d75)) (q (w 0x75c0cc49af8952 0x227c16888d49363 0x1ea436049b390ea 0x140a4dac1850de2) (w 0x6623aec68b0eba 0x20dc42d832f0486 0x26de1108889117e 0x1aec11a868b0db9)))) (q (q (q (w 0x22fc41b81988d17 0x26e638a836c906f 0x26ee29385290cb9 0x214647588510331) (w 0x1a160c286850d8d 0x18ea02cc0590475 0x4dc18346c78c06 0xcc410c8302937b)) (q (w 0x14a430389b0937f 0x26c60bd863b0c7a 0xc0a4e0c3350609 0x20ea4e1c30500ba) (w 0x11ea4e2c85d03fa 0x265423249c78866 0x272e30185e89393 0xd724e6c5110b15))) (q (q (w 0x1ed43964987930e 0x101c4e7c7570e5b 0x274e2ac88f293a3 0x1ae24eac24b10d5) (w 0x276620389d792de 0x23524edc5591181 0x22aa4eec66d0cd6 0x23524efc89f0ce2)) (q (w 0x277e4ef86750ce6 0x278643a86711101 0x1b9a4f1c76d0e89 0x52c06a46e79212) (w 0x57a0a5c2a108ae 0xa6c15f445793b2 0x27664cc815e9213 0x152a397c7a50e5d)))))) (q (q (q (q (q (w 0x8ea4f2c1bd0b7e 0x242c3d949e7837a 0xca43d9c66506ba 0x27a60fe823a9217) (w 0xb924f5c90f02bd 0x16418349ed936a 0x3a02cc66703fa 0x142446849ef904e)) (q (w 0x27ce14e80d493e3 0x27d6467867111e1 0x27de29185290bcd 0x27e611a894102bd) (w 0x206a0e1c17b0385 0x1ef24fdc891023e 0x1aee35d87bd8ebe 0xc0a4fec6bd02bd))) (q (q (w 0x18e24ffc32f04ea 0xb02500c5250a52 0x21a2501c0ef04fe 0x1632502c85b0916) (w 0x1e42503c21b044e 0x1ed43c64a098f4a 0x282e21583788f1b 0x16ca506c7a10c65)) (q (w 0x255c17a45b38a4e 0x283e373823692af 0x1afc508c7a70ced 0x7ac509c1850002) (w 0x153c3174a1583c6 0x28662fa8630942f 0x8da50dc7af0f1d 0x1ebc3b44a1d83d2)))) (q (q (q (w 0xee401f47698f1e 0x23dc16888a6943f 0x8cc499835c9443 0x19e433b80009447) (w 0x19e62f8864c8cef 0x82a512c5f30bb9 0x1ebc36b4a278432 0x200237cc6f91453)) (q (w 0x21a2515c2cf05a2 0x215a516c89703d2 0x24f2517c85305a2 0x1a34380493d861a) (w 0x1c060d285368d1b 0x14560c085230a29 0x162a518c2d106bd 0x17c432d4a338b42))) (q (q (w 0x28de186865e946b 0x168432d4a398be2 0x269627389a49477 0x114430c4a3d899a) (w 0x262e4c582b4947f 0x290625180f108f1 0x28d23c7ca290f1d 0x133a51ac5d90b26)) (q (w 0x1e2c3bf4a43826a 0x1984151865a8eff 0x291e13482f4948b 0x10e2524c7af0ef5) (w 0x164c3304a4b889a 0x1e443d2877c949b 0x293e2ec85750f23 0x1742528c68d05e5))))) (q (q (q (q (w 0x66c2a34a538ab6 0x1dee514877a8a8f 0x1cda514c4550cc1 0x295638a87378f4e) (w 0x197a52bc54f0a61 0xb5c4554a59866a 0x297621884d494b7 0xbe252fc7a50ed5)) (q (w 0xcc2404a618df2 0x113c1bc4a63805e 0x17440ed856a94cb 0x299e1f483ce8ad7) (w 0x8c2534c05f079d 0xeac1bc46e78dce 0x29b6248863094d7 0x29be4528509114d))) (q (q (w 0x18da51aca350ae9 0x18f2538c54f0be2 0x76c31e4a738a9e 0x29de344823294eb) (w 0x1c523f4c7e9001d 0x1c561b680011422 0x284613082671425 0x29e632c82a30c39)) (q (w 0xb120c3c187001d 0x153c31c4a7b8502 0x29fe140830a94fb 0x612540c331060d) (w 0x114432d49839306 0x1b9e37382b89507 0x2a1632c82a306a9 0x22b2289c5230a25)))) (q (q (q (w 0xe3a543c66d0cea 0x246c2804a898756 0x2a2e218847a9237 0x2a3627583c709a1) (w 0x179a547c4a3128d 0xeac23d4a9188aa 0x1f43e54a938902 0x16ec4e64a9590a6)) (q (w 0x13541f384ce939b 0x2a6606f815a952f 0xb0254dc2810bdd 0x25dc0ae427784ee) (w 0x24a43184a9d85ea 0x2a7e2f989298cca 0x152a550c92b0a01 0x179a551c3b30752))) (q (q (w 0x29a42664aa58a22 0x26740af4a69899e 0xca41ad4aa7856a 0x179430c4aa98cde) (w 0x24541ad4aab853e 0xbc42ef49158ce6 0x26a42824aad8af6 0x5941b149a988ca)) (q (w 0x2ac6170835e955f 0x2ace14f82a30605 0x57455ac9230a09 0x56a55bc07f082a) (w 0x12344cc4ab9823e 0x57255dca9901be 0x1aee04786650d76 0x17a255ec5a70b11))))))) (q (q (q (q (q (q (w 0x16940cc4abf8502 0xf342c84ac18c1a 0x2b1628886671587 0x17bc101860d050d) (w 0x209c2888ac50bce 0x273c2014ac78012 0x1d1a565c5051593 0x267415a498f931e)) (q (w 0x2b362d0886a933b 0x1d7c3b78a7d0a61 0x1faa53ec4650e8e 0x29f653e84ab01c2) (w 0x120c250885b0702 0x18142f385070c76 0x2b32567c86310a6 0x247c2804ad18cd6))) (q (q (w 0x281407584650e86 0x216c42e84d70702 0x21a456884f709a6 0x214c5638863159e) (w 0x2b363368acc923f 0x18ea55acab502b5 0x29f2567c6050942 0x218c302863b0906)) (q (w 0x26640ad4a7d90a6 0x464569c0eb1333 0x29f442e885b140a 0x214c27b885b0702) (w 0x247c02e85910a0e 0x247e56388630cce 0x6dc53ec55d0a89 0x7ec3068199158f)))) (q (q (q (w 0x209c2888ac50bce 0x14120fdc66710c2 0x113c2694ac58822 0x2b5e3028ad58c76) (w 0x2b6626984d71541 0x2b5c56dc85d140a 0xd241b14ad789ee 0x217455d87ea95bb)) (q (w 0x464302863b0956 0x2b7e0fd88630702 0x14dc29881cd0355 0x11843a3875f0ede) (w 0x1c14367873d0852 0x434086830eaa 0x209442c80e901ca 0xe0408c80411332))) (q (q (w 0x174c42e8a0510b6 0x164428382a90876 0x7ec431866700ba 0x13dc42d8ad715be) (w 0x2b3442e41fb923e 0x7ee1e681fb123f 0x1ef633287bd0e8d 0x30c56a4acd88ca)) (q (w 0x7ec00786050bd6 0x1edc3324ad5904e 0x2b7e2708aa095af 0x209c50289731012) (w 0x17ac304886b10ba 0x3c27b8adb0186 0x247c56a882703f6 0x281407589c892e7))))) (q (q (q (q (w 0x216c1c086650f72 0xa0c429886309ee 0x2b4442e8827001e 0x179c2f7860510d2) (w 0x7ee0fd89730b02 0x150c2a681d71581 0x179c0fd84f7071e 0x218441389730b02)) (q (w 0x46455d41fb8cce 0x216c1c0885d09a6 0x18ec255844f0fd6 0x25ce4318605159e) (w 0x2aba4e4c1b50585 0x1ebc3db4acf8666 0x192c3d6c6650f5a 0x183450381988f5f))) (q (q (w 0x160c2f581b50606 0x1ede54d828114f6 0xafa38fc71f06d9 0xa043db8a7b805e) (w 0x16940da81988f6f 0x1d0c23280d70586 0x183433287b90f4a 0x55a3a1c861104e)) (q (w 0x58c0cc8a070452 0x1f2407989c901a2 0x12f455d8ab70fd6 0x209c56c81190272) (w 0x14001866710c2 0x1edc3a185eb04f2 0x199c430882710a6 0x2aba3dbc85b0702)))) (q (q (q (w 0x3ac5664ad18692 0xe0450287b715ab 0x25cc27b885d10b6 0x179a3dbc86303f6) (w 0xccc40447438e86 0x18c43298a2f09c2 0x1cfc3da87a10f56 0x3ac1838465061a)) (q (w 0x28143a18853050e 0x132442d885d0702 0x1824434886b09ee 0x17bc2f8860d0c0a) (w 0x1edc2c085850bce 0x142c9882710c6 0x6e453e465383f6 0x634560473f8332))) (q (q (w 0x14442f3860d0e7e 0x1cfc48f86528e7f 0x2184413866703f6 0x194e283859083f7) (w 0xad428089270dc9 0x1cfe3af87468dcb 0xbe43a1c68d0f7d 0xe4423b47b58cca)) (q (w 0x1d843888aa88f6f 0x1bb638986ec923f 0x249e33282b50f7e 0x25ce23b803108f5) (w 0x11542f3857d0cd1 0x19a22bec1fb099a 0x7ee0fd857d0afe 0x21722bec30310a9)))))) (q (q (q (q (q (w 0x25cc3db4a2f8cda 0x29f624185008f6f 0xafc160802f0385 0x1ee452f85309583) (w 0xde23dcc6650a9e 0x21840fd8ad98b46 0xc3418a857c83f7 0x2b6e075815a8afb)) (q (w 0x7ec430842f15b1 0x1d6c4ca846283f7 0x2b8606082c095b3 0x1512571c5610c79) (w 0x17a2572c561036e 0xdb2573c60704f2 0xcc1c747198e32 0x2bae2a18ae98a8a))) (q (q (w 0x196a576c5590c6d 0x2bc64d28aef8c06 0x17aa579c5f10c9d 0x14c257ac60704f2) (w 0x1c741b64af78a0e 0x17bc14f861c8e3b 0x1e8c3164af98bce 0x14dc0e6855695f7)) (q (w 0x3c43f54afd8a62 0x2bfe241849b08f6 0x281c2e885650331 0x19741f383ed0536) (w 0x16d43018aef0bd6 0x10144e785029603 0x1992581c07f139f 0x1ee42e847bb8f76)))) (q (q (q (w 0x1e2c35c815c960b 0x1fc20387318e62 0x134c3e48119160f 0x2c1420583ed0836) (w 0x216c42e83810cda 0x2c04435866909ee 0x16242838861104e 0xdb2580c5b5078e)) (q (w 0x16d43344a5594aa 0x1fc4e88504960b 0x122c33883810f92 0x216c42e840b0836) (w 0x21a458284f70ad6 0x21841bc85b51602 0x215a580c86303f6 0x113c2664b0986ba))) (q (q (w 0x13522c3c5870c76 0x1d0c3324b0b826e 0x179c2c386688e87 0x18ea2c3cb010c0a) (w 0x28bc4358aef089e 0x1dbc52b4a2f8c0a 0x1d1c205875f0ba2 0x1fac06f84651352)) (q (w 0xad23a3c4830956 0x1ee431b476f81d6 0x216c42e83810e8e 0x161c3338a2f09ee) (w 0x7ec30285e70a0e 0x15aa2c3cb0110c6 0x139c32d47478b6a 0x247e48f85008f73))))) (q (q (q (q (w 0x1daa3a1c74305e9 0x19c442e472f8e5e 0x9e407588528ed7 0x96412981991352) (w 0x28142b5840b083e 0x2184413838110ba 0x21a43b5886306ea 0x2c142f5885b0cce)) (q (w 0x28be0fd8b010b0e 0x107c12c82530331 0x199c43088270ad6 0xdd45828a2f0c1a) (w 0x13dc2c381fb1602 0x8640cc4587960a 0x19a427b8aeb0aba 0x179c413829f10c2))) (q (q (w 0x7ec28889cd0bde 0x17422c3c5870b76 0x1fc0ae460d8ab2 0x28be53d82c0904f) (w 0x144a4f9c0b913e5 0x5fc14645138302 0x7060bd81c0851b 0x186a30cc5290c31)) (q (w 0x60428b461b8a52 0xa2e0bf828a8a2f 0x81a102c17d0409 0x5f4105420782fa) (w 0x8260be82088417 0xa3a0e2c17b0389 0x14a430b428f82fe 0xa260bf82888c2f)))) (q (q (q (w 0x1872143c17f050d 0x13dc52e461d8a52 0x28fe2948a3e94bb 0x2aaa513c17d144d) (w 0x115453c4a7b8a52 0x7c60ba81f094f3 0x17fa2aac51d0aa9 0x19d428245ff8a42)) (q (w 0xe1e1b283869557 0x155a1e2c3670789 0x148430045578a3a 0x9ce0bb82728c03) (w 0x9ba138c17704e1 0x5cc0d5426f82ee 0x167e28f859e8357 0x10a22cec51f0b39))) (q (q (w 0xda4213442986d2 0x7be0ba81ee884f 0x6b20d7c173035d 0x5e428641ad82e6) (w 0x142e0bc850a8a1b 0x2722287c1790a1d 0x5d450a49c981e6 0x246e33a891a942b)) (q (w 0x2580c66f1215 0x1a0c00046818d02 0x19ee33d80008d07 0x233ec67d0001) (w 0x1afc0c240018cfe 0x1afe36081848cff 0x612360c6c30309 0x1c5c1b641858d8a)))))))) (q (q (q (q (q (q (q (w 0xdb638d836c8d87 0x19921d3c727074d 0x1e941d346658f7e 0x1a663c58698874f) (w 0x1aba354c75f0d51 0x1c4c34e46af8ebe 0x1ac638986b08d3b 0x1c82362c7a70ec5)) (q (w 0x1e9c36447138f4e 0x1b463d386d08d93 0x1afa33dc7a90cf5 0x1ea436146bf8f52) (w 0x19f63cf867c8d87 0x1b3238bc79f0e31 0x1e2400046cd8f12 0x1b063c486c08003))) (q (q (w 0x1a4a1b6c78906d9 0x1d5435346938eaa 0x1c663aa873a8d4f 0x1a0238dc7550ea5) (w 0x1d5438e46818eaa 0x1a5638286948e3b 0x1bd2351c7050d45 0x1c1434146f58e0a)) (q (w 0x5ee0bd800e8d07 0x3a0c5c18b001d 0x5f400741818302 0x5fe0bf800e82fb) (w 0x3a0c4c189001d 0x212400747059082 0x1c9e403800e8e43 0x3a39dc84d001d)))) (q (q (q (w 0x1f1c0074753908a 0x1e0038198801f 0x662005c00b0331 0xdac286400d801a) (w 0x142e1b5850a8333 0x662286c36b0a1d 0x146c28541998a36 0x143628d850c8a17)) (q (w 0x29ea287c5230a2d 0x14a453c4517889a 0x1d7e337894e8eab 0x1c723b1c9e30a61) (w 0x5fa3c4c48f090e 0xd6a3c5c00b000e 0x154c4c1479f8626 0x17410447a58aa2))) (q (q (w 0xc1410d82088f4f 0x2406287a98616 0x1f1e49287068f7f 0x1b8a403c71106b9) (w 0x112c54848418d02 0x17a422685ee908b 0x213639884089093 0x16ca4a7c5b70cd1)) (q (w 0x1a0a2d9c5d1044a 0x278e0af80e901ca 0x1c5253cc3270d09 0x15d253dc38306fa) (w 0x1a0c3b34a918a0e 0x1f1c1af4b0d8332 0x250e2108942961f 0x27ba588c6830e79))))) (q (q (q (q (w 0x2c4e005800d000e 0xafa58ac19b0a95 0x198258bc6390a76 0x74c15f4b19866a) (w 0x46421084ce9637 0x24fc4d6815a963b 0x2c863e3835a963f 0x1de2591c25f1289)) (q (w 0x286c2ec4b258d06 0x167438e8784964f 0x2f44f74b29842e 0x27ba595c47b12e6) (w 0x133426780bd00be 0x10ac596c47b12e6 0x24143838ab0965f 0x290407a89ee9663))) (q (q (w 0x2cce08c815a9483 0x196a59ac11909a1 0x46456d4b378c1e 0x2cee17f82049673) (w 0x186259ec2a30cc1 0x2dc0694b3f8546 0x19825a0c15702a6 0x2c4a59fc65b167e)) (q (w 0x741c34b1390c2 0x2d1604587149687 0x2d1e31681d10aa9 0x13cc1bc4b499252) (w 0x1a143c344f189e2 0x2a0e2278a829697 0x2d3612c82531625 0x2d0a5a7ca83167d)))) (q (q (q (w 0x1b0c20284030e46 0x1672391c49709f2 0x1676325864f042e 0x16dc5a8c55b0a85) (w 0xa7c1824b538712 0x2d5e07b81c096ab 0x17425acc50b0bb5 0x100a5adc3ad0752)) (q (w 0x251a5a1c4051686 0x16ec48c4947871a 0x192c2d5886a9233 0x218421d844106f2) (w 0x144457c4b5d8b26 0x119400c840896bf 0x14442c44b618706 0xa642ff4b638b76))) (q (q (w 0x10b42f34b658c66 0x2d94316442d8c12 0x2d9e07b847e96cb 0x10225b4c60b0bd1) (w 0x1c7c34183c3010a 0x3a42828411081a 0x216442f85a110ca 0xabc0d54b6b904a)) (q (w 0x14d431981cb0026 0x10442a883a7080e 0x216442f86cd06da 0x1faa009c91314be) (w 0x215c55783a781be 0xa5c38e8185064e 0x19340e88551061a 0x10a42f98a9f0c5a)))))) (q (q (q (q (q (w 0x137440480130e72 0x164c5b5886b09c2 0x244c412885910be 0x25a43998ad71356) (w 0x1194056843f127e 0xe044c2899508c2 0xf641ea84028d9b 0x199c2da8a6896d7)) (q (w 0x17445a6841e96db 0x2cfc1b8837516da 0x17c4151862d0a9e 0x2d3643486610cb6) (w 0x1f24025807b0d05 0x102c20e84070806 0x21641b78b6d0ba2 0x6ac29b407b904a))) (q (q (w 0xefc28482d116c2 0x96c266886510ae 0x15ac3e486670b6a 0x21a4430840b082a) (w 0x281423084210a56 0x1a0a2b5c85b0702 0x101c201804b0032 0x108403d856a96db)) (q (w 0x119423080ad16da 0x209442d8381140a 0x1b0c38f86cb10b2 0x18b40e8854f0aa2) (w 0x2d3443585f3153e 0x4c39c84290ba6 0x10fc05686cd16d6 0x1ccc23084650842)))) (q (q (q (w 0x24fc4ca8a5f1226 0x216442f8381130a 0x281442d84d710d2 0x7442ff89288027) (w 0x1e6c5b285550306 0x244c361871d0eea 0x2a442a1407b930a 0x11842ad837b07f6)) (q (w 0x1ec21d843f06f2 0x16dc42c885f10c2 0x29244c2899510c6 0xb7c0c2418395ae) (w 0xd7c14883250ad7 0x96442b8b1306ba 0x17fe412885f04b6 0x1c5c38e874f09ca))) (q (q (w 0x19043e4885910be 0x156c1bd85428d97 0x10ec21f837908c2 0x60c2e9850f0d96) (w 0x16b42d085ab10ca 0x218c2db88610c82 0x26144ca86650e22 0x250c48c41838b26)) (q (w 0xdc42ad85b316be 0x10a2365c5b706de 0x1b362308465015a 0x7ec432857507f6) (w 0x218443381990d96 0x1b2e205859310c6 0x1b2c2f98b47153d 0x26e43ba87650e6e))))) (q (q (q (q (w 0x21ac26c86c30e3a 0x104420684150306 0x216c434885910be 0x244c4ca8013140a) (w 0x60e56b8a49130a 0x2b42148b6d0e79 0x2462365c46108ca 0x141239ec1fb0ab6)) (q (w 0x24fc4b48a050306 0x1cf42ba88648307 0x664366837b07f6 0x1c744dc87650e6e) (w 0x218c42c885f0822 0x1b2a39ec8670b26 0xd723cdc41106fa 0x96c31688570c92))) (q (q (w 0x10543e485d10a9e 0x199438885b70816 0x250e43189851226 0x2a464c289131691) (w 0x217c03d89430a09 0x24fc399879b12d2 0x21644128985132a 0x1ec1ec850480f7)) (q (w 0x2cfa03dc93f12d2 0x1e6e5a6865b089a 0x250e36187751521 0x21ac26e85f3158a) (w 0x217c03d85d30f36 0x216c26b886910b2 0x26144898013140a 0x1ee0c1893f12d2)))) (q (q (q (w 0xd2c2a581d31625 0x19841bd854f069a 0x202443584610c5a 0x136c26c843f088a) (w 0x2654489818300f6 0x216c26b8869130a 0x4c43185b7140a 0x1ee52a86cc8027)) (q (w 0x21841bc842f0b0d 0x17fe12985fe8307 0x1d3c2724a918f92 0x2cc213474f8e2e) (w 0x2caa5a3c5db0bb2 0x133c1e683c70946 0x2d3627b8861099a 0x2d7e2d183c70b11))) (q (q (w 0x28ec59f8451165d 0x27ba5b2c4f70b42 0x133426884330262 0xd040054b6f89ee) (w 0x614193835c96e3 0x96c42b4b7385b6 0x217c20a87c916e6 0x12c1e24b73904a)) (q (w 0x14245bac4070806 0x1cdc5b98b470a5a 0x1c5c38e89b90e52 0x17cc31685530aa2) (w 0x1c4442c885f153e 0x26144898a090cca 0x136426e893f0e66 0x128c1f580a28a5b))))))) (q (q (q (q (q (q (w 0x36401487eb02c6 0x21406b86830902 0x1c7c0ae815b00ea 0x217c430840b0822) (w 0x136426e882510b2 0x141400884e11012 0x27bc5958ab70f92 0x133c08c805f025a)) (q (w 0x13dc26b8431099a 0x250a5b9c4e11012 0x216442f84110a5a 0x14142f984d909ba) (w 0x116c4348b7310ce 0x25a433289370026 0xff40ae452d927e 0xefc26881190a0a))) (q (q (w 0x2d4c43185090aea 0x143c534842b06f2 0x164c2d085ab10ca 0x13dc26b88610f36) (w 0x244c33289370026 0x25a456b8a49130a 0x174c296886b127e 0x250e2da89588f37)) (q (w 0x217c3a7871d0bfd 0x58c05145ff90b2 0xfac24084b70052 0x29a403a80d706de) (w 0x27bc4a1815d02b6 0x2024316812d0a9e 0x17fc21d84db088a 0x104420684150f92)))) (q (q (q (w 0x2cac08c88690816 0x135c26784cd00be 0x219c21884f710d6 0x25a4296879b0a0a) (w 0x24fc38889371226 0x14b60098665130a 0x1c8c1df894716dd 0x116c42c885f10c6)) (q (w 0x126c3f5849309ee 0x27ba2ffc4d70906 0x21845a68a8f0866 0x1c8e1e683c709ee) (w 0x11fc39180f516dd 0x14244328b7506f6 0x1ca427c84f70bfe 0x124c42c885f0e2e))) (q (q (w 0x120c24d87eb092e 0x138440484dd09ae 0x24fc5048733168e 0x17cc4dc8737130a) (w 0x116c42c885f09ba 0xde22ffc493092e 0x2cfc28785ab16a6 0x56a38bc86116ca)) (q (w 0x2cbc38b472381ae 0x120c27b88630e2f 0x21a429685ff10d6 0x1e6e26b80130ba6) (w 0x86c1e68b3b099d 0x19842c4858b089a 0x16d42d08a3b167e 0x14ac28a886b09ae))))) (q (q (q (q (w 0x14c41bd847e928f 0x176408c86250e46 0x29a41df842109a2 0x2cfc2c985ab0aea) (w 0x120c27b8869165e 0x256643285090ba6 0x2cae1ef83d50ae9 0x297c332893712b1)) (q (w 0x2b5c52489851412 0x17fc435879b128e 0x4c27b84d70ba6 0x2cb22ffc8690a5a) (w 0x219a3cdc4f70862 0x14b4241879b0bfe 0x2a84009c4d70026 0x17fe27b894e8a5b))) (q (q (w 0x251e52e813109e9 0x256632789630a01 0x258e1ad896b0a01 0x19dc274811b1011) (w 0x133c54b808b06f2 0x27bc08c84090082 0x11dc4b9872306f6 0x21644308aff08f6)) (q (w 0x25ae27b8483104a 0x1672596c4f70cd1 0x140a2cec71d0f0a 0x217c2b6859d081a) (w 0x17cc249849710b2 0x165452a8b468b3b 0x192c2ce88650a12 0x24fc50489ab12d2)))) (q (q (q (w 0x17fc431898515ae 0x216442f88670be6 0x1676249848b092e 0xf341b78371128d) (w 0x25aa4a3c4310b0e 0x35c281815f07fa 0x26e424184f708f6 0x216442f864b0b2a)) (q (w 0x199449b8493092e 0x25a43998ad71356 0x13dc23b8389127e 0x97c49345958906) (w 0x25ae2f886290bd6 0x1654289884515f1 0x214c4a3886512d6 0x25cc06b80f713de))) (q (q (w 0x10c43cd8aff08f6 0x4c43086410b3a 0x1fac50284f70906 0x4e434852d0936) (w 0x11fc2a581d316ad 0x13ac1c4855b151e 0x13dc4308b65134a 0x86c10245958b6a)) (q (w 0x1676267866105fe 0x26945ad8a4108f1 0x167627b88610b3a 0x167421584bf167d) (w 0x16242c583c7079a 0x16d42d085950a2a 0x2d4c4d287168b2b 0x2c422cec4f710c2)))))) (q (q (q (q (q (w 0x17642ed8b470166 0x14dc02086250352 0xdec4f788530a62 0x11ec23b897301ee) (w 0x120c412885915fe 0x1fac27b84930916 0x16642ba47178936 0x19dc38f867f0782)) (q (w 0x9ac0d080410d06 0x3dc07a885313de 0x14cc1bd838508fe 0x177c31285f70a62) (w 0x1c5c21084330bb2 0x120c412885910be 0x1fac27b8493092e 0x167443185090936))) (q (q (w 0x2b5c52f8a091492 0x1654432850f130a 0x1fac502848310ce 0x21ac434852d0936) (w 0x1a0454845958026 0x46c03f808b0e22 0x10458f89fd0cca 0x13bc06b89ef1012)) (q (w 0x1e6c57f847b12e6 0x4c43585950862 0x13dc241882510b2 0x4e434852d140a) (w 0x24fa296c13114b9 0x16ec33445958eba 0x15341d685448b33 0x189619a83068b3b)))) (q (q (q (w 0x1c5238bcad90a01 0xa6c145475d810a 0x25ae1858307128f 0x250a502cb5b08ed) (w 0x2814520c3b1076e 0xc1a502c5b50b42 0x31421c4a55825e 0xc543d94a9189a2)) (q (w 0x2bfe210846095b3 0xc1a3dfc0c70f7d 0x16ca59dc33103f2 0x2d361b785b70ab6) (w 0x3145abc3cf09a1 0x2d9653484390012 0x250a5bbc281057d 0x2d406a4b798ab6))) (q (q (w 0xd6a05ac115022e 0x217251cc9291472 0x138428140138026 0x2df60ef82f296f7) (w 0x2dfe27684e906f1 0x2c225c0c5f10c71 0xc3410d8b1304ae 0x28ec330858b0c22)) (q (w 0x15d2584c5a10b6a 0xcc0e046458c8a 0x10841df8a349707 0x150a51ac4cf09a2) (w 0x18ea5c1c5451706 0x2e1e5508b858906 0x120c5c4c5630c79 0x2e2e00984d71542))))) (q (q (q (q (w 0x2e3621280e508cd 0x108c208840d0eb9 0x2e3423084030812 0xde23aec38116c2) (w 0x14125b0c4a50942 0x1741024b8f8906 0x2e4e2ac863c9723 0x13f626c848509f9)) (q (w 0x2baa5cacb930025 0x18e25cbc5430756 0x16042e8893508a2 0xde25ccc01310c2) (w 0x2ad25cdc4ad0956 0x134c3f5811901be 0x2e7624184490956 0xb045cfc29f0c35))) (q (q (w 0x35c07588530c72 0x134c08c8ab49743 0x286c5c085d8956b 0x2ad421084630e82) (w 0x13dc42d8b9d1742 0x2ad62ac848310ce 0xd742be829f0c71 0x160c3888b1310ae)) (q (w 0x1994129825904b6 0x102c20a85d10f92 0x2e5c2838b99156a 0x4c435885d0ab2) (w 0x16645ca84f70b76 0x12140428b448afb 0xe045c6875d0812 0xf123aec40d0822)))) (q (q (q (w 0x57402789e30e56 0x217c206875d07fa 0x216c2b6882510b2 0x137428143c589ee) (w 0x22c33e872916ea 0x21641e28407010a 0xe045c6856d104a 0x2c141e2c4f710b6)) (q (w 0x26544b789ad12d2 0x218c4c287bb127e 0x21ac42e88670afa 0x1ca62418aa08afb) (w 0x4c2ac84d70c7a 0x113c1f689028e57 0x26b44b483c49207 0x1eec49f899512de))) (q (q (w 0x2c143958863130a 0x2174433886b0afa 0x15f654884cc878b 0x1cae2d48a070cc1) (w 0x215a503c4f70b31 0x141412b8761100e 0xc34110840b1626 0x156433085d10c22)) (q (w 0x120c2dd85a11476 0x2c22403c013172a 0x201c28a86650e22 0x201e1e2885d0026) (w 0x201c548cb8b1349 0xf1642e8861078a 0x27bc219812d099d 0x202427b8b6f0792))))))))) (q (q (q (q (q (q (q (q (w 0xe344358aa109c2 0x16dc28785590a86 0xc541ae48078026 0x2e5c4038b60956b) (w 0x4c43085b70ab2 0x201e2878b950906 0x2c7c05780850ced 0x17e44dc8b0993fa)) (q (w 0x35c2ec85df07a2 0x2cbc23f842106f2 0xdfc42d84f708ee 0x14c41bd8381070a) (w 0x21845c4863d0a9e 0x4c412885910be 0x282452f850910d6 0x21744038863130a))) (q (q (w 0x2d1a1bfc86510ce 0x2bf41c083fb0c8a 0x26e43bb87370c8b 0x104420684d90e3a) (w 0x1d5c28485051542 0x26145048a5f124a 0xdfc2418ad71492 0x217c435880710c6)) (q (w 0x219c009861f10b2 0xdfe1e2886510ba 0x1cfc399875d0805 0x29cc298475d8702) (w 0x14c2539c381100f 0x10841bd85d914e2 0x2c7c06b847b08fe 0x216c27b8a350232)))) (q (q (q (w 0x282452f801314e6 0x142456b8a49130a 0xdfc0098b9310c6 0x29ce43383c510ca) (w 0x13342d589350ba1 0x11a427b8b610942 0x16dc2ac8543172e 0x2d161a48660965f)) (q (w 0x2cba5b7c6110c71 0x1b3a597c01310c2 0x73400f81ab0d02 0x2e3456a84650786) (w 0xe043ae85310a6e 0x1424412885910be 0x10fc38f41ab8e7e 0x2142ec84110d06))) (q (q (w 0x141455080db01b2 0x196c58f815d0be2 0x1d5c412885910be 0x282449f89ad124a) (w 0x1fac08c85ab130a 0x2d842548a3507a2 0x29240d5885b09ee 0x261456b8a5f1412)) (q (w 0x2cbc4318509127e 0x21841bf8a730906 0x143c42e88670026 0x2bf21bfc3c510ca) (w 0x1224242871d0eee 0xe043ae81ab0782 0x1424412885910be 0x11fc06b8b088357))))) (q (q (q (q (w 0x14c44dc837b070a 0x17e42a783d10822 0x177c31e83790a06 0x1edc210844b0bb2) (w 0x6ac42d84f71712 0x26143ab8a5f1412 0x218c2848925127e 0x216442f8861172a)) (q (w 0x219c009861f104a 0x1ca443584d710ca 0xf141bf8a9109ae 0x2af20d5c85d10c2) (w 0xcf4330437f878e 0xce432f43858b52 0xbfc2c743c58c22 0xf1c54685a70cc2))) (q (q (w 0xc1c061828a8ebb 0x1d7251ac3030fd7 0x14523aec37f0cce 0x1d743348a738b76) (w 0x19fc36881ee9523 0x261450485d883df 0x113429e847c8da3 0x3dc31e863b0586)) (q (w 0xcdc13a8304957b 0x2cbe151861a9613 0x2dd62d4834d0cc1 0x2a225c5c6111625) (w 0x11a42c34b958062 0x14442dd83ab172e 0x181c31d44699232 0x105412987c89733)))) (q (q (q (w 0x2e8621b85ee973b 0x2e8e43081fb15e1 0x197a5a6c3b11699 0xfa42664ba5844e) (w 0x13ac5774ba787e6 0x3cc0df82c29753 0x13dc5d38b60837f 0x15643db4ba78862)) (q (w 0xde25d5c477075a 0x2dcc5504bad87da 0x249449f8757135a 0x2dce0d5848310ba) (w 0x14c428385b50b11 0xe0423087450eda 0x10841e38b6310c6 0x7ee2c381fb0306))) (q (q (w 0x144c1c08aff0bcd 0x24fc39f855910c6 0x153c1db863503f6 0x216c0d584830026) (w 0x12b41d341fb96e6 0x118423284210b0e 0x9f42f543a78906 0x1ef41d345878c0e)) (q (w 0x4c23488630702 0x7ec5b9885b0356 0xfec5ae8460874f 0x164c39e857509b2) (w 0x2e3c205840d0ba2 0x16dc5a68b970a0e 0x216c24185d310c6 0x1b2a234c86510d6)))))) (q (q (q (q (q (w 0x2a8442e44fd89fa 0x1b2c26c807a8d97 0xe0427e8411081a 0x1ccc39f8a4908d2) (w 0x24fc56b87570f56 0x216c0fd83a7124a 0x216442f886b16e6 0x21740d585d3104a)) (q (w 0xedc31c41fb8906 0x7ec00986031746 0x2e9c5d443a78356 0x156431c446996c2) (w 0x7ec365c60309fb 0x118239ec0130356 0xe042f384210f7a 0x216c39e88630a26))) (q (q (w 0x7ec30183a708d2 0x4c0d588610906 0x13dc2188baa83f7 0x6ac0fd80130c7a) (w 0xe0457b8b5e874f 0x158c2da88630306 0x6ac009854f0ab2 0xe9c42d898514be)) (q (w 0x11a6191835a8307 0x1cf60fd863b0025 0x2c4c2b78b9d0805 0x1cf42f886070c96) (w 0x159443183810a62 0x153c0c188650ab2 0x21ac42e81ab0026 0x24fc39989250f56)))) (q (q (q (w 0xe9c42d898514be 0x60e0fd80130c7a 0xfe420d807f0f91 0x1c42018407077e) (w 0x217443584e11012 0xde43038b130b5e 0x218c1c0873d0c0a 0x1e6c42d85650ab2)) (q (w 0x24fc399818309ae 0x4c2b181ab03f6 0x13e403d43a790c2 0x218c1c083a70822) (w 0x174c42c885f0ab2 0x137426c893f0e7e 0x1e6c42d885d10d6 0x6ac009818309ae))) (q (q (w 0x18f4009407b83f6 0x197203dc07b03f6 0x16ac57741838b5a 0x10bc4d283a786f2) (w 0x1ea39ec5e70b5f 0x4c0d581fb0d8e 0x1ee05486808027 0x8120d5c2811581)) (q (w 0x184c31d41fb843e 0x15942ac81c28f37 0x209630783789013 0x217e4d28b3706f1) (w 0x278a431c0bf0609 0xc12432c15d023a 0x2cde14f8af78546 0x12ba5a6cb7f09a1))))) (q (q (q (q (w 0x2d762d08a411506 0x14025b9c5f30c9d 0xd0c58947a38f46 0x6842994b8f868e) (w 0x3ac0af4b9d8aa6 0x2e9e1f38a649747 0x179a5d4c33506c5 0x2a0c1bc4bab8c0a)) (q (w 0x1d82520c5a11482 0xdd4257490d921a 0xa6c1434a8386de 0x9be370826e975f) (w 0x15ea5d8c48b0a09 0x2bec2824bb383da 0x1e5639f879495f7 0x2ed61ba85ab167d))) (q (q (w 0xafa5dbc5f31229 0x184431d4bb984be 0x2e3c1f9865c9777 0xedc2b2863506f2) (w 0x20925dec44f10c2 0x2e3c330865f0b56 0x2efe43085630aca 0x95c58986110c7d)) (q (w 0x2e2a5e0c5d10b5a 0x172c5c7865d04a2 0x2c4a5c5cbc10aca 0x2e3e128825716de) (w 0x2f0632d89030c6d 0x197a5e1c0dd154d 0x182c32e4bc58c16 0x1d065938740978f)))) (q (q (q (w 0x2e3a593c68d05ed 0x2ef45c74bbf977e 0x21a433a8857177e 0x4c336886b0ce2) (w 0x2efe0638438977b 0x2e3a5decbbd10b9 0x21a44358b8b0b8e 0x19d4338866d10ae)) (q (w 0x2e2e5de801310ba 0x2e2c5de85cf0c79 0x173c3b588688b9f 0x18d42e840138026) (w 0x186a2e7c5ab0cb6 0x2e2e31c876b88a2 0x1ca4acc4e112b1 0x3040bd4bbd87d6))) (q (q (w 0x24342824bc9805e 0x77c1194bcb85c2 0x247e270891e979b 0x2f3e19484e11235) (w 0x140a5e8c2e11101 0x7fc1854bd38ec2 0x2f5e288859097ab 0x258a5ecc31f0ca1)) (q (w 0x1a0a4b1c49b05c2 0x11a25edc125024e 0xa64327446985b6 0x167a5eec32306b6) (w 0xb641ad4bdf87b6 0xa6c18542d9861e 0x2c4154be1860e 0xc1a5f1c879001a))))))) (q (q (q (q (q (q (w 0x1c5f14be58266 0x114422485e697c7 0x197a5f4c51117cf 0x289c11d4beb8536) (w 0x276606f89d8944f 0x12d25f6c27d0605 0x2f8a259c4b306e2 0xd041b144b590f2)) (q (w 0xcfc095815097c7 0x2fc633a893e97df 0x2fce1a283410969 0x2e5c5fac3b706f1) (w 0x2fa628885bb17d2 0x2e86415894b1741 0x2fde13e86070bd1 0x2fe6198832f0969))) (q (q (w 0x2fee18380c30605 0xb3c4d984a90fe9 0x2ffe4d284ce97fb 0x8d2600c19b0a99) (w 0x9a42ed4c038336 0x1da63b485d8980b 0xa2a603c6df1805 0x1b7c1194c09853e)) (q (w 0x30361f2841e9817 0x303e110829b06a9 0x5fa608c06109a1 0x112c5d64c13817e) (w 0xa1a5d6c4d509a2 0x30562f785e7053e 0x120423d83ab0721 0x306621885ee982f)))) (q (q (q (w 0x10c42f3829f0bdd 0x30761078a129837 0x10c460d82870bdd 0x30860de82c2983f) (w 0xc3418a83051111 0x5f40bd823a9847 0x15340eb81c0984b 0x7a41184c278a86)) (q (w 0x2ff65fe88749853 0xc1c185832f0515 0x16440fd85889857 0x30b6277881283f7) (w 0xe241bc4c2f8626 0x69c0cf8a129863 0x30d628485d89867 0x177261bca0111cd))) (q (q (w 0x1b7c1184c399436 0x30f613482b29877 0x8c261fc29f0cb9 0x146c50949339266) (w 0x16d40fd436b86d6 0x310632c8b2e83f7 0x2c2c21c844b09a1 0x2ee60cd8bb89887)) (q (w 0x1b7c346823105e6 0x311e0d288ce988b 0xbca624c5590a89 0x260a625c2610632) (w 0x14f40e14c4d864e 0x295e52b86368a7b 0x19603280671425 0x18e2627c5630ba1))))) (q (q (q (q (w 0xa1c0cb8bf597ea 0x163c17d828698a3 0x196c32e83e70536 0xbec2c74c538b4e) (w 0x12fe32d865d097e 0x179c0638c5317e9 0x2fd65f386030bd2 0x65c29384bf050d)) (q (w 0x17a42f380c717ea 0x12fe301863b0c06 0x2fd62c583e90b21 0x27f2629c381080d) (w 0x311c43a4c55811e 0x315e0758462988f 0x205262cc3291029 0x13842804c5b823e))) (q (q (w 0xde42b4863898bb 0x2fdc0fc85270f16 0x131462885890b22 0x2f9c58285b516be) (w 0x31462f485e7018e 0x317e2da85a50b15 0x18ea630c0eb154d 0x10c42f34c5198a2)) (q (w 0x2946528866498c7 0x1c3904c65862a 0x1a390c8e30016 0x1e2a633c243047a) (w 0x20ba634c243047a 0x34447800b000e 0x197422a861898d7 0x20ca637c66118db)))) (q (q (q (w 0x228c003800b001a 0x6ec07982c498e3 0x31d620a850298e7 0xc123d1c7a30c61) (w 0xe3a63bc30b0436 0x14442a64c798b3a 0x22941c0889c98f7 0x16a4636838498fb)) (q (w 0xcf451a4385867a 0x28a6514861898db 0x25564aa85b90411 0x162a5d2cba50cb5) (w 0x8841834c7f8b52 0x185a641c1f31903 0x1d9c0cc46179452 0x135454b83ce9453))) (q (q (w 0x321e20a8504990b 0x1972644c5bb0a95 0x16dc2894c8b8b8a 0x180c32e4c8d8b6a) (w 0x3246284887a991f 0x24e2649c32f06c5 0x7fc2c849398b7a 0x325e4d28660992b)) (q (w 0x61262fc1f518bd 0xdd420f4c998d26 0xe0457e4c9b86e2 0x2acc02e8304993b) (w 0x2f9264fc29f0546 0x5c01b4be5867e 0x26c2828407074a 0x2cf451d4017882a)))))) (q (q (q (q (q (w 0x16dc5294b3d8b42 0x32864d2865a94a7 0x4e2651c4ef02d5 0xce432e4ca580be) (w 0x19d45504ca78c22 0x32ae2b286389953 0x2c3a656c70706bd 0xc343d94caf859e)) (q (w 0x32ce186835c9963 0x196a65ac5a10cb9 0x10741bc4cb78b92 0x32ee09984ce9973) (w 0x14c2397c72f0a61 0xd2c32f47698ed2 0x32fe0f48576997b 0x1512660c9710469))) (q (q (w 0x135c3304cc383a6 0x235c33888fe998b 0x25ec44f4cc793ba 0x19d4657497b950e) (w 0x142449787ba950f 0x23342458c36925f 0x122c24887f4995f 0x200424688d48923)) (q (w 0x126c3f944918922 0x31c1464cc99176 0x333614f85e51997 0x12462488cc9118d) (w 0x1eda664c29f057d 0x1ff2667c477075a 0x234a668c8d1091a 0xa32669c7ff091a)))) (q (q (q (w 0x335616182bf017e 0x11fa66bc5bd0cd1 0xfdc0394cd989ee 0x55c330805319b7) (w 0x18f4248405382a2 0x16fc33441578906 0x337e26b84ce99bb 0x12d2670c96f0f75)) (q (w 0x1632671c25704a2 0xde2672c5a3078e 0x95425a4ce78c26 0x33c08b4ce9849e) (w 0x33b6047815c99d7 0x25fa677c61506f1 0x2e6c675497f8626 0xdbc1ba84b099e3))) (q (q (w 0x310622a8c4099e7 0x240202bc0571779 0x16d45af490189ee 0x18362db860c96bf) (w 0x1ee25dec16517c5 0x19bc55a47b98c12 0x1e2e006878a956b 0x11a25b9c66b16e5)) (q (w 0xd5c5fe44698cd6 0xdae0bc836a97c7 0x2be21c2c1930709 0x65c6784af993ee) (w 0x2a7e3358a9e97fb 0x258a250c4a11579 0x19bc5ee49638ce2 0x25663368958957b))))) (q (q (q (q (w 0x1e925eec1731865 0x19c457d47a58a3a 0x2cc63398b3095f7 0x1d72558c6731561) (w 0x92c5c7475d89d6 0x2b663378ad8971f 0x2a42619c66f18c9 0xc4c3d94a9189d6)) (q (w 0x1054040840698cb 0x223c6354cf18702 0x212430e85e898d7 0x215635d885499eb) (w 0x4e600180050271 0x2ba24f3c5bf13cd 0x14ca574c9190a22 0x10543f14cf78a12))) (q (q (w 0x33ee20a87c299f3 0x143267ec3810a69 0x140e14cff8ece 0xe044794d01851a) (w 0x341601582c29a07 0xb8e35f86f105c5 0x1bc62c480610409 0x8641024d078b16)) (q (w 0x27345b18d0980c2 0x342e287854296c7 0xb02686c1d319a9 0x3092687c639053e) (w 0x319c0058d11801a 0x1cea633c23d0486 0x239c003800b001a 0x31e663c854c9a27)))) (q (q (q (w 0x345646285f31191 0x197a68bc4c30b11 0xccc0b54d1989de 0x34760a3816a9a37) (w 0xc1268fc46f0961 0x1e9c1824d21817a 0xcbc0c989ff1a47 0x349e07b82c09a4b)) (q (w 0x60a694c5ad0cc1 0xc0a695c5ad0c2e 0xcac0c24d2d843e 0x6ac0e98b768657) (w 0x238c2f988ea9a5f 0x17cc3904d3191ce 0x2c006873b1302 0x602699cd31000e))) (q (q (w 0x148c003800b001a 0x34de13a878a9a6b 0x186a69cc00d02f5 0x83c0f74d3b889a) (w 0x22020f7c17500a2 0x10c44b94d3d8be6 0x47408d86829a7f 0x350e27b88729a83)) (q (w 0x34926a2c13309a1 0x6dc28a4d479a6e 0x352e39f84669a93 0x2c2a6a6c1370615) (w 0x2bcc31d4d4f879a 0x34dc19d83069aa3 0x29cc2c74d538616 0x35561df8a738b1a)))))))) (q (q (q (q (q (q (q (w 0x355e12782551a6d 0x356616080bd0615 0xa045bb802f0581 0x357669b82c09ab7) (w 0x197a0dac02f036a 0x29926afc5170982 0x299623d84810756 0xcc40fc86d50709)) (q (w 0x1b561868302870b 0x34126b0c0f30225 0xec431e402d805a 0x1e542ee4d058766) (w 0xa0413a861a8f2b 0x358e0dd823a8c37 0x35626b2cd371a99 0x6f415f4d5984fe))) (q (q (w 0x337e2108cde9acf 0xb0416181b71a6d 0x19ac3d68b729ad3 0x35ae20584068f5b) (w 0x15945c5cb8b0c79 0x29f653e863c9adb 0xc126b7c2690569 0x13dc1c74d718672)) (q (w 0x1740308a5c9ae7 0x2c00687e89aeb 0x1fa63fc80070ff2 0x73c1d284851305) (w 0x2aac28183e1042a 0x26404d835d06be 0x241434c87070eae 0x1d4a0e7c6750d72)))) (q (q (q (w 0x237c006800b000e 0xe960d882c2842b 0x260e006800702f9 0x35de1bc85ab192d) (w 0x35e616180f302d5 0x18fc5cd8ca30cbd 0x197429385ab0b96 0x176a651c25b06c6)) (q (w 0x1e462848cbf0f22 0x1e426bdc2bf19c5 0x15645c14d7d84d2 0x176c3c782309aff) (w 0x1c1428481a50f1f 0x35ec15482691afe 0x2c4c0f4817b1a6a 0x854181882f04a2))) (q (q (w 0x1c390817d1466 0x34d43c5800d0016 0x17c429486030c22 0x94412b824b1946) (w 0x35ee36f89489947 0xc0c27f882f0ec2 0x3c41d8081082a 0x2c003821502fa)) (q (w 0x1844241878b001a 0x18e45c7863d09ae 0x171c2e28661186e 0x96c1288ca30b6a) (w 0x15ea27fc61f04ae 0x1dfc11b85370802 0xbcc37e86890eda 0x85428481a503d2))))) (q (q (q (q (w 0x16dc2da8b130e0a 0x2e02417c2690b72 0x282429985db0a9e 0x1bec28481a50eda) (w 0x35fc17987050dfa 0x9a4154822b03d2 0x1bec1258b128df7 0xc344178a33042a)) (q (w 0x1c840be833518d6 0x1c69a878b1396 0x187c61b800d0016 0x1bee27f8343068e) (w 0x5ec37d82bf0969 0x2c3c5800d000e 0xd0c1a3861f186e 0x96c20f44ff89fe))) (q (q (w 0xddc29285270ba2 0x282435b46fb86e6 0x180c31c46fd8bb6 0x13fe12b84fe905f) (w 0xc0a5c0c5b71705 0x1a246144b8f866a 0x69413482b30dd2 0x36062da8a329947)) (q (w 0x2e026c1c3350cb9 0x3743f94d858ab2 0x7a443e4d8781d6 0x19c42ca4d8990da) (w 0x34003883a9b17 0x19c44964d8d8016 0x1fbc06f88889b1f 0x1fb406f88729b23)))) (q (q (q (w 0x2c0074d879b0e 0x36364668d8c9b27 0x2c00680070e09 0x69461e48db91b6) (w 0x365e1a183629b2b 0x27e2390c00d0e41 0x25c42024d99834a 0xefc2bc4d9b8466)) (q (w 0x30ec3324d9d8b26 0x22040d288f09877 0x36862db85449b3f 0x10c454b8a65099d) (w 0xedc4804da389ee 0xec448043ad875a 0x14e466743b18752 0xde45d388451202))) (q (q (w 0x133c54b8a5d075a 0x227a29cc43109ee 0x23c2044ba786ba 0xada6d3c3811b4b) (w 0x9f45b44da981d6 0x31fe0fc8c7e9b57 0xae26d6c1b50585 0x6126d7c0a904ce)) (q (w 0x36c629081c90532 0x36ce07880f502f9 0x36d64bd861113bd 0x36de46b860b11a5) (w 0xa8c64f8d2102f5 0xa7c15f82c1005e 0x36ee30388d29b73 0x21746dec08f13f1)))))) (q (q (q (q (q (w 0xb0406b82bf0336 0x23c0af4dbf853e 0x36d44d989269b83 0x28cc4684dc390ea) (w 0x8cc4a4850703be 0x1ae450d86890bb6 0x234c134815f0d6a 0x21742f886670c16)) (q (w 0x35fa6e2cdbf10ea 0x371e2ed88cf0a0e 0x234c6de8269034a 0x63c3338cc70c0e) (w 0x286c6df88750be2 0x23c6e28dc10d6a 0x3743fa4dc590ba 0x47c4fe8815155e))) (q (q (w 0x464182888b011e 0x21d442e829f0d76 0x2f326e4c2a31b7e 0x222c35c8ab30d12) (w 0x21740478dc502be 0x13dc45d4dc59b92 0x37146e5c0eb1b93 0x36ea6e2cdbf10ea)) (q (w 0x8cc42e4dcd84d2 0x37146da86650dbe 0xae46e689b29b9f 0x36ea6e6c875056e) (w 0x99c2858dc30bb6 0x61434286810ece 0x22c40f381e903c2 0x17c414888391196)))) (q (q (q (w 0x68c0ce89851412 0x19943768dcd034a 0x30ca6ddc8751b6a 0x181c46b88d304d2) (w 0x1d7c6db4c338c22 0x36ec61989b31ade 0x217433287110dda 0x36d444f8dbf10ea)) (q (w 0x26cc587475f9b8a 0x37146da889f1b7e 0x36de04186809867 0x68c1ac8327030a) (w 0x249c15b826b033a 0x1c4441c88cb1162 0x371a6ddc6650dda 0x199c11881a50556))) (q (q (w 0x1b7c43a885d031e 0x36ec4c28a090cca 0x181c46b88d31b9e 0x2acc0ef8c330c22) (w 0x17c4148875f1116 0x227c6df887510ba 0x27aa3afcdc51b6a 0x372c3af4c3380fa)) (q (w 0x30f23afcdbf10ea 0x1e84376862f0a5e 0x204a297c9250cca 0x2e126ddc8c91a32) (w 0x2e1632785010be2 0x249427089690f56 0x1d0a6dfc8bb127e 0x149431b4dc3823e))))) (q (q (q (q (w 0x6944764dc78a52 0x373611a894910fa 0x2e426e7c2d1161d 0x16242c7875d0b7a) (w 0x231c2488bca8b1f 0x2e463f988bb0cea 0x1c442788ab51191 0x140c4bf87611026)) (q (w 0x2ad633a88bf09ae 0x1c725e5c07d02b9 0xc8c53c4dd189b2 0x137426c871e94f3) (w 0x2b1624b8ac49ba7 0x6ba6e8c4dd1ba1 0x6be11882330036 0x1a126eac27b0609))) (q (q (w 0x8ca6ebc2d50596 0x23c11a4dd9811e 0x37761e689669bb7 0x6ba095c12b12cd) (w 0x30120d7c67f0d92 0x376a364c8c51a2a 0x10dc5214c05834a 0x378607981109bbf)) (q (w 0xa0e1418ae10bdd 0x204a570c77f0aed 0x2b6444e4de389c2 0x379e09386769bcb) (w 0x27f26f4cde51111 0x47c4094deb81ae 0x2c9e59386649bdb 0x37be1238241106d)))) (q (q (q (w 0x19be33783151641 0x16521fdc3fb0a61 0x204c2708df1882a 0x37d61a288369be7) (w 0x37a26fbc5b90cd1 0xd046fa4de98496 0x37e64bb81609beb 0x2f6c38f4dfb85ee)) (q (w 0x37fe07386769bfb 0x29c00c839d0e29 0x193c1ee8043088e 0x5740ad85010a06) (w 0x25a43d581430282 0x1bfc37b86af135a 0xc7c08f84e105ea 0xd3441b40438cda))) (q (q (w 0x182c68c40a78696 0x268c2b2882e8283 0x232412380a68287 0x91c0a0883687bb) (w 0x37a446483dd0482 0xf762f88a168283 0x287a223c4930e3d 0xa84088810f004e)) (q (w 0x1bde33a8c648d5f 0x504409889d1176 0x12e42f541419112 0x287e33a87b2942f) (w 0x180268cc89d1176 0x91c41b44418882 0x36ec3088661044a 0x22ec33a8dcf118e))))))) (q (q (q (q (q (q (w 0xc3409d88731192 0x19d445d4601913a 0x18063008d189c03 0x180258ecb1d0bb9) (w 0x286c58e46019bd2 0x231a58ecad70e86 0x2e6c31e4e039b9e 0x16ac703c5651c0b)) (q (w 0x23141348dc29c13 0x380444e831310e6 0x50444e86011026 0x47c17a46019112) (w 0x198c0b18cda9c17 0x64c14f815102aa 0xa2400480c30172 0x8a466d428f851e))) (q (q (w 0x2e40a8815502c6 0x333460a80090186 0xa3c32f86610bc6 0x9a40a088c48453) (w 0x255a0a0c8731112 0x13ac5cd428f823e 0x38041ae889c92af 0x22742778813051e)) (q (w 0x504300889d185e 0x5066f488c91112 0x209a147c6030cbd 0x1af44134601823e) (w 0x5061258140985f 0x140c3b08937104d 0x37a61a3883699b7 0x19e26f2cde51191)))) (q (q (q (w 0x19e64e68c510b26 0x155a628cde51111 0xe6629985370732 0x1bb41338daf0e85) (w 0x14345ce4daf8cca 0x19dc340867f0eca 0x19e628886789bcb 0x61428585fb0bb5)) (q (w 0x2a434186810ece 0x30f46b781a3033a 0xabc0af4e0184d2 0x383e12d87d29c1b) (w 0x3792708c2d51425 0x984178816101ce 0x39c1658e109bcb 0x36bc6f282b90566))) (q (q (w 0x1bb449f89ad034a 0x79c4c28a5f0cca 0x445ed4de583c2 0xdec6e98c2702ba) (w 0x10142048651072a 0x2f5c4e683bf0b26 0x379446085bb0a22 0x22bc047823303be)) (q (w 0x216c4398835117a 0x24fc39989ad118e 0x24943d586650dbe 0x174c46488bb0cda) (w 0x8cc42d4de58ada 0x6741594e118282 0x19dc33f8e1385aa 0xbac0b080e301ce))))) (q (q (q (q (w 0x23c70881e705de 0x22bc6f2831d0632 0x216c4398835117a 0x24fc4d688c70282) (w 0x19b433286ed0dbe 0x379644488c91176 0x230c708c08f1291 0x49413387b49c2b)) (q (w 0x35ee6bd86649c2f 0x50442d8de51c29 0x22ec33686650dbe 0xae26f2c8891192) (w 0xdaa70ac23702b2 0xc7470a81a3033a 0x385c3da82f3024e 0x1a3437686df1896))) (q (q (w 0x199c2c54e178cca 0x193426b8593163a 0x2c7649287ab0f5a 0xb5407180e706d5) (w 0x1bb40d2852f0572 0x30f2297c2690cca 0x1d9c6eb8685033a 0x2c7418c852f0a16)) (q (w 0x1bb441a88bd0ada 0x79c0ef85070cca 0x14be1348e1703c2 0x385c29781e91185) (w 0x231468a86c904d2 0x231c4c28a091bca 0x22240a0885b10e6 0x14be46488bb0cda)))) (q (q (q (w 0x1b7c0a08dd910b5 0x1b26464866d0cca 0xbe258ec1251bcd 0x14341cc4de59bf2) (w 0x37e636f82349bcf 0x19b470bc1a51341 0x19e4460808f1176 0x7a446181df10e6)) (q (w 0x22ec33689250f56 0x38661778cec8cf3 0x19b449f89ad0cf2 0x222445d86c91192) (w 0x19fa33cc14110b6 0x68c0ce86c9963a 0xbcc6258e15063a 0x1a3437686df0f6a))) (q (q (w 0x36c45ac4c4b8cca 0x38045ed86810ece 0x23c4d081a50346 0x1a343768a47024a) (w 0x79c4c28a090cca 0x9a462581e903c2 0x22bc45e88350cda 0x24fc4d68c4b1c32)) (q (w 0x14bc33c88c504d2 0x22f445788bb0cda 0x50442d8873106a 0x37fa297c8891192) (w 0x674508467981c6 0x26860f081e70346 0x2e72528c1e914a1 0x99c508868319fe)))))) (q (q (q (q (q (w 0x2e6c2d38af096b3 0x11042ef4cff895a 0x1e7428584418bb6 0xb1c33f86850d8a) (w 0x144425f4db1859a 0x37fe1758230897f 0x1b7c3768e01929a 0x386633a81a50cca)) (q (w 0x14442f483dd0a89 0xf5c2cf43dd8b76 0x38762bd85771c37 0x97c17583dd1186) (w 0xc4445e86850f0e 0x124270fc30f106a 0x153c27886330452 0x14441ee85450b3a))) (q (q (w 0x22ec33a88bf0b76 0x34641898813061a 0x268c463889d1112 0x13c03d42298a5e) (w 0x230c0f4857b0f6a 0x66470f89270452 0x6740c2867f0d8a 0x244c700819b0346)) (q (w 0x261452486df0dda 0x19d42e98ad70cca 0x3864460830f0622 0x227468c88c71346) (w 0x216c29786411176 0x20d444488730282 0x109a03dc8af117a 0x176c2ef85f5015a)))) (q (q (q (w 0x8a638c8ad71436 0x142c0f48b1d0f69 0x61433f86c50452 0x1bb461e8e130346) (w 0x23141348665124e 0x22f44578e1900f6 0x50442d8873106a 0xc3c18888bb0cea)) (q (w 0x231c44e88891a32 0x13bc147407b9346 0x17742f88dba9c03 0x6434080ad1b77) (w 0x614118823503ce 0x9a461e82b9059a 0x1b7c3768e01118a 0x69456b86651436))) (q (q (w 0x190441a88bd115e 0xc4418688bb0cea 0x38661898813061e 0xc441598c291b61) (w 0x13bc5264db184d2 0x36ea526c04f0af2 0x1ed452686810162 0x1e74220850b03d2)) (q (w 0x61433f86850d8a 0x1bb46d881a3033a 0x19945248a1b0dbe 0x3804462826915ae) (w 0x20d445e88af1c32 0xc3445d86750c82 0xc4c409830f0622 0x227468c807b0c3e))))) (q (q (q (w 0x50442d88731112 0x6411a407b8a5e 0x14dc00e82349a33 0xadc6eb87670a1a) (w 0x79c0f08b591a32 0x20d445e88af1276 0x34645094b59834a 0xae40f381e10596)) (q (w 0x22bc1798e130566 0x284e0d28835117a 0x30a4509826916b1 0x25d436f86ed14be) (w 0x2b5c33289851b5e 0xd0c6f44a13834a 0x6e421b8ddc96b3 0x16a41bc88370b3a))) (q (w 0x77c4e68bd717ea 0x2da42f788490462 0x14442dd88bf04be 0x199436f8c291186) (w 0x6e63388a131182 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(11,58492806812863093263833898130262335502),(22,12282093703),(33,309515236545801054768156917789),(41,626464157735231702525732356240),(43,111611974123661),(44,8228094636420488282251),(50,16616688715103144019930474951534026758),(61,963875885857292374),(83,9335016375532414804054),(90,65289816489413132611166344),(149,64684431138816591129526358),(156,102265051635847),(160,963872587053916246),(161,626471110018015262564363714617),(165,121508719665298),(171,127557711364185),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,139104597016749),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(204,194621209362531),(213,8966153550553756844200),(214,10847144907794660253702),(215,50180425894264476946815888659252052002),(218,8412557571358731853959),(220,2821375057634074278585657954267097209952919590),(223,127005875183751),(224,819750800968704134),(225,1035923583082487942),(226,1035927981128999046),(231,390660774542793824806364689483517751599118),(247,247610677466957843638193053736),(248,10994736874783114616842),(253,8670987639222433071242),(258,837765199746654346),(259,1053944579064430763),(260,1053937981860438154),(261,1053944578930204810),(266,1053941280395296874),(276,1002770121912015724478581850135),(311,14757656497436332810258),(312,11289920813158069854226),(313,11289920815357093109778),(315,100617461874835),(321,133605830877331),(323,837769598330101906),(324,1089973376620331187),(325,1089971177462849682),(326,1089973376486105234),(327,1139547611231649980),(364,11806492703664504217625),(369,2028399433919380983149711151349784),(405,1000293334364073782189368819741),(437,29922832695026112912244742),(438,14794739153262386675778),(447,1139541563380875469),(450,76473708734137883092770989),(451,12027736550504451858438),(460,108816532174561988472799270),(466,100617059377302),(467,76473745663674071199154376),(470,133606300901577),(472,133605092892873),(482,1139547609687875765),(494,7626787720865035874071287012728888),(509,13208337187768711651403),(531,1522263958689046546),(532,1522279351851835410),(534,1139544311555875029),(544,921139219441970303187357696050),(547,1010195645752699359689353789506),(555,43985162911758),(564,1441220608355999797),(584,136353804386393),(592,9187518998433074962585),(593,1026940026482163865),(601,136354006220952),(602,819754099772031030),(607,9335174031210683621558),(632,1139536064882999453),(638,16712106215),(639,16980582593),(645,194620672491619),(646,194621209395299),(647,16242262243),(649,15705358563),(650,16242229475),(651,136355885244595),(662,1094492920508293259),(663,1135024766325276758),(668,1094502817858248858),(670,8597079050343285055622),(675,8781695141208057757735),(682,1621353597059530792),(683,1621361843598065704),(693,1000292125438272184708288053282),(702,8929224051753341321418),(707,1121529911972421813),(711,626468995172747323093038760091),(714,70375254491216),(716,15772475614),(718,1071983720075436198),(719,1639378441399271468),(727,9335174031210213695688),(729,9298230998519359602892),(743,76473745641151674814431437),(767,1892567),(768,157234122432529),(774,136905037242576),(779,9150688575525389566132),(780,1117027414004367540),(781,9298262511619103187123),(782,1135043461982617780),(786,1139516821147566234),(802,18582440459704435528984244091176461033486212819231736527986760),(809,1071985917487824995),(818,3539072),(823,68723839295544),(827,14351864145614343323654),(828,14351864157160289263626),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,3449143),(836,3481903),(837,157783073013774),(838,3547451),(839,1860090012746768398),(841,3318025),(842,3350793),(844,3481873),(845,3514641),(846,3547409),(849,3350805),(851,3318039),(852,3514649),(855,467996044942069503757403734160),(856,3547421),(857,100617059246215),(861,8590319642),(862,2351232),(863,14499591230488700059682),(864,14794739135668052885538),(865,14499591248083033849922),(866,3187043),(867,139104933011672),(868,2028404386283927211470834052063238),(869,139104933011687),(870,103375628089503363965288518),(872,576524531696156754),(874,102816283967549),(877,2482304),(879,3547439),(882,316941969902780262251445501974),(883,2029367053930761338902),(886,3547447),(888,589330793994185904398825521323),(890,3350841),(891,53330676506653),(892,2580783),(893,15973785793),(894,1292596872448065586),(896,13208332681418425950255),(898,1035908187906162790),(904,3547457),(905,3187015),(906,2028448957264014187361744988487686),(907,38689205310397983312461846),(908,3318099),(909,3318109),(910,14942313105852063088706),(911,15052993570294320398402),(912,8929251051358054056050),(913,19194372122),(915,702641815480746012),(916,119305602343004),(917,9335124487215729164461),(918,3383631),(919,1508763056686776390),(920,22481682446),(921,3514703),(923,3187027),(925,1116972981198831736),(926,76473745668185917700718792),(927,3514711),(928,1544798451580813394),(929,576493741612089370),(931,74962108737782171311931592),(935,307039356319737415769300418588),(937,1053922586415644778),(938,136355885326525),(942,1139539913509281979),(943,1103504516400398432),(945,1544791853705740358),(948,35063091988392191936053318),(949,1135041812513890484),(950,3481959),(951,1396163716999209010),(957,2973999),(959,3481963),(964,122408203798455938494070850),(965,1026919683100868776),(966,3383667),(967,35063091961341453690814502),(968,287236849716500806075570077743),(970,1544798451580682290),(973,136903694917813),(975,11806492703664504242205),(977,38690090862204860565749816),(978,2454431560583041301546289728946210),(979,1053937981860438171),(980,8633918497494601515146),(982,563016481593065532),(983,576529479565672540),(985,8590467132),(986,576493191252230170),(987,8486502191785355919560),(988,139104530301141),(989,3473536),(990,2809984),(991,1053958323832209555),(995,2629760),(1012,810742502202212376),(1013,73146948904729977818603690),(1027,13208990271837423026246),(1028,1121524411998199942),(1042,9335174032309725266120),(1043,19193348113),(1045,819735405792378934),(1047,139104933011688),(1049,864771402066083904),(1051,963869287847886934),(1053,80273610948704),(1056,11326598117525976858630),(1058,133605831188693),(1060,133605831123122),(1062,40686628061198),(1064,1135006073687965820),(1066,837765196792938522),(1071,9335174027361922941128),(1073,846779544618852499),(1074,123623216985055448724119566),(1133,1035926881885814886),(1152,133605160050886),(1153,125359158403281),(1154,3383583),(1155,576496490458038286),(1156,103916131229862),(1157,70377133318173),(1158,194072392769592),(1159,157788509052984),(1160,102816283074587),(1161,3449209),(1162,4464634531777360658488),(1163,4722911482203211309112),(1164,1094503917638443206),(1165,436899747295928380),(1166,3383599),(1167,38690238350584107707596829),(1168,38690090862204860297248824),(1169,2892063),(1170,3383424),(1171,576491542320398358),(1172,576527280542253112),(1173,2891904),(1174,70375254458448),(1175,4722884455657577693222),(1176,3088512),(1177,176474770718758),(1178,1026940026280878283),(1179,3547423),(1180,1058448728514674830),(1181,1360143716006092842),(1182,102814672461867),(1183,3506304),(1184,2482463),(1185,139103993397456),(1186,12282380311),(1187,1089975025887764626),(1188,1360145915297783822),(1189,1094477525801844870),(1190,11437526296992653131814),(1191,1892574),(1192,14020088512500382261301),(1193,157233853964302),(1194,9335151511013455913098),(1195,9335174022963406774425),(1196,4612208489316382900253),(1197,8781695141208057634991),(1198,136904768675993),(1199,1139547611231568050),(1200,1139541563380875466),(1201,4464548965583463874585),(1202,136905573990601),(1203,963850593868234838),(1204,3514721),(1205,8929066404872709161106),(1206,1445725855640420432),(1207,3481935),(1208,2744623),(1209,999917878962176135),(1210,3416379),(1211,2580767),(1212,105565599572026),(1213,16913006721),(1214,86322065752122),(1215,38689205310393583789367325),(1216,1134987379708313724),(1217,8412526040113959207050),(1218,3440768),(1219,4722659249833927557134),(1220,3383607),(1221,1445686270402904086),(1222,12728703817006916894786),(1223,2810167),(1224,1292563883072208918),(1225,16980418780),(1226,3449175),(1227,2810143),(1228,396364600662245398),(1229,3383639),(1230,1292563883072307222),(1231,1292563332980850710),(1232,2028404386284037923464322595741730),(1233,9150548936445525671993),(1234,139103523545288),(1235,1117010367546597430),(1236,38689205292383034577305622),(1237,3416445),(1238,3514655),(1239,136905573982361),(1240,1121529912374952103),(1241,1116998272918749241),(1242,11548112178695171801122),(1243,7896075762185391259694),(1244,14315123807345938333762),(1245,16980418748),(1246,103366643761291),(1247,106115422896301),(1248,1139516821147631770),(1249,103366643826827),(1250,6899852479376994861102),(1251,999917878961684627),(1252,100616656593031),(1253,1139547611231699122),(1255,4722803382616404344846),(1256,194069171585038),(1257,1135044010932404326),(1258,138551418126382),(1259,2744607),(1260,396364600662237198),(1261,1121524414682021974),(1262,16644055165),(1263,16644571265),(1264,136351656714294),(1265,123623216985055448723996682),(1266,1044962120432017583),(1267,1040432130981970062),(1268,8781492448434473517195),(1269,576496490189602830),(1270,2434136757675242939008448914014232),(1271,783706608773414958),(1272,1053905541636317280),(1273,116560246309013),(1274,136354877939814),(1275,16309330130),(1276,25841073569806),(1277,1035930179346415643),(1278,8590114830),(1279,869297544702107818),(1280,2040037),(1281,102816619372691),(1282,9335110969269685993673),(1283,15772475607),(1284,3449203),(1285,1026938926702100680),(1286,15200693644016407478328),(1287,1400645325454360590),(1288,16616688732438838669006218255830958086),(1289,4340752604405320988039359916073007),(1290,2170465435547780508135207559380998),(1291,1099011914708263090),(1292,113643749955256794804297784),(1293,3416435),(1294,11142315338119445266446),(1295,6510092348),(1296,9150639008432972570679),(1297,4722659249833927589902),(1298,13651153631026661179442),(1299,71939720181062681064751242),(1300,224308023312483),(1301,1116976274834137143),(1302,9150422825756194070571),(1303,12282380423),(1304,1441222257623441463),(1305,1139541563380875434),(1306,8929070911221921120426),(1307,139104597278781),(1308,792358097817877920941605396536),(1309,139104597401820),(1310,9335079444071958790344),(1311,1117027414004408500),(1312,1139539913643598028),(1313,999920077649698963),(1314,139104060407989),(1315,11585073225236054728730),(1316,3416427),(1317,1103514963975757970),(1318,896345059937388840005245558795),(1319,35063092006408789468790858),(1320,4722848401019082522671),(1321,129757875929289),(1322,846779545692643467),(1323,108208048433055081740124230),(1324,1139544860908855483),(1325,9150449786876590481433),(1326,133605092835482),(1327,3449191),(1328,1364623126042066970),(1329,999917328870465671),(1330,68916963067816319242567830),(1331,130307833028746),(1332,1053964373361049804),(1333,1026940026280837319),(1334,113643749955257344492765209),(1335,8634112159971199967296),(1336,136903694131305),(1337,1090000867967975594),(1338,16711876777),(1339,233649375363086),(1340,123617277192009961460531234),(1341,2028456387322249135360833805762570),(1342,12987629351750679142492),(1343,1094477526070542490),(1344,869297544030929050),(1345,136354006221005),(1346,9039899997201130422428),(1347,53330676473881),(1348,119311374540934),(1349,1094496769738989718),(1350,1139539913240846490),(1351,68916963040788673358667911),(1352,9335142501614372888763),(1353,999917328870744214),(1354,819750799357165583),(1355,122059885224090),(1356,157236001456153),(1357,1094498968359362743),(1358,270248416590905358),(1359,563016481593032760),(1360,70375254491224),(1361,1071983718934585510),(1362,1099011915513651410),(1363,252231819058135054),(1364,1441220604597829661),(1365,1585320401054597185),(1366,7505387856700126030729720984199195),(1367,106115489833113),(1368,175929981149209),(1369,134702725243050),(1370,547234182274621990098304507963),(1371,576514084523163665),(1372,157234122432534),(1373,436896997308579865),(1374,14020966716625669070901),(1375,1099011914909311159),(1376,1035928531555958952),(1377,1071985919098437771),(1378,1585337445699559497),(1379,1071983720075288745),(1380,194069171617862),(1381,4722803380417381089350),(1382,576509136654090262),(1383,106115422724249),(1384,139101174210713),(1385,396364600662482970),(1386,576509136654090295),(1387,3408000),(1388,8389140539),(1389,157236001693722),(1390,139101174235293),(1391,576529478290440221),(1392,1914089222441812010),(1393,136904701575337),(1394,9187550532427431993513),(1395,1121529913046130869),(1396,73451025250241279394758856),(1397,8781695141208057888968),(1398,136905574113496),(1399,1139547611231781084),(1400,9335174031210750705864),(1401,14020628948305098539068),(1402,1121529911972389045),(1403,1103484725191131290),(1404,9298276039463033012434),(1405,4464634540575601393744),(1406,891425031574011810672575840326),(1407,1540347076943732806),(1408,8389140509),(1409,4722803382616404344849),(1410,1925342),(1411,43985162944529),(1412,842273747780214938),(1413,999914579554689163),(1414,282281160218219458583758716934),(1415,8590467128),(1416,12507189738243388162054),(1417,810743601982406702),(1418,1071984270166769703),(1419,9187577554025263325362),(1420,1139540462862344379),(1421,12282380457),(1422,14351864159359312551942),(1423,8590147606),(1424,70373106745400),(1425,12281339927),(1426,13318846477486608433158),(1427,576493741612023834),(1428,269902968788159846498022473789),(1429,1630361895557636173),(1430,1949911),(1431,1135041812513849533),(1432,157788039290905),(1433,19194404886),(1434,122060556288027),(1435,134702725243034),(1436,157240565358647),(1437,1058452027854921882),(1438,139103993299125),(1439,9335169527061367455956),(1440,544757697290793403921059741836),(1441,100957333674372041076719688),(1442,1139540462862344349),(1443,111838108835827811588161620),(1444,931039717589282765552942252104),(1445,13466573562360965169186),(1446,8412715207792929251482),(1447,9335169527061367455961),(1448,1071983720075436230),(1449,127008761372873),(1450,1103485275349622938),(1451,8634076146573316931722),(1452,9335016377732847435862),(1453,130857723044039),(1454,1139547060938940630),(1455,15772434637),(1456,1121521666105204940),(1457,8966180598543021457582),(1458,73148646162831639058219212),(1459,8191327264457341984921),(1460,1139544311555596466),(1461,183624683593798),(1462,1012735900393173226457181380626),(1463,139104932921525),(1464,68915893012521213693763723),(1465,14020088512500852293692),(1466,1139539913106366621),(1467,133603213631654),(1468,1139539913844850889),(1469,12987084357369814712349),(1470,1414224295265525810),(1471,125359158263965),(1472,8560329705972183711912),(1473,71939646596776408078729384),(1474,940940824516070174476355731516),(1475,1121530456224571484),(1476,16711876809),(1477,1135044011537268916),(1478,1540294300318351379),(1479,1139516821147631786),(1480,9150548914448850616385),(1481,16711999704),(1482,119311374540951),(1483,8781695141208057913558),(1484,136905506881717),(1485,1121521666105114777),(1486,13208413748962376736809),(1487,1135041812513849523),(1488,73450582312183234219262006),(1489,157236001693710),(1490,139104597278893),(1491,1441257442465546300),(1492,139101174456480),(1493,1121529913046376658),(1494,8412715211641354518682),(1495,851282596369686674),(1496,12987084355170791514192),(1497,13355924648406880313355),(1498,1139547061408727245),(1499,37783396492985339442855992),(1500,12281339943),(1501,139104932790453),(1502,106115020071065),(1503,1089988771796639923),(1504,76473745668182069678473425),(1505,252231819058159630),(1506,1139544311153000629),(1507,1139544312226742453),(1508,116009685147786),(1509,157233317101585),(1510,166037731794958),(1511,563003285641371677),(1512,9150404751430072582169),(1513,1945625414278545488),(1514,1058448728716075162),(1516,114852675792881974466011165),(1517,15089733922307694616582),(1518,2089335797133173826439968242941962),(1519,1639378441399312428),(1520,102816485294234),(1521,8006855301971831169081),(1522,139100771664029),(1523,133605831155925),(1524,73450914551760238665187532),(1525,1139544860908757171),(1526,1094478076094881962),(1527,76472675500278829288685715),(1528,28723388481),(1529,7121294492848293650486),(1530,1071985919098724522),(1531,1121529913046163637),(1532,7121294495598012334134),(1533,103366643761299),(1534,75263159357832243644145800),(1535,9335079444071958773914),(1536,1071983720075411495),(1537,166037463359502),(1538,166033168457775),(1539,238055474978830),(1540,1103514961828012178),(1541,238047421874190),(1542,114912589840528),(1543,1135012671898673308),(1544,999920075032182923),(1545,98416425255046),(1546,8966135548799832473746),(1547,8486502191235264069766),(1548,133605831139506),(1549,133605831139509),(1550,16616688737389691836617105506075492358),(1551,8966135551548611543186),(1552,127005875363990),(1553,64684099083895969310842941),(1554,8781438389294415822982),(1555,71939609680754869359984774),(1556,1360145915297783846),(1557,73147133372170714242826386),(1558,1139532216121606172),(1559,8590147601),(1560,8523422700980582056135),(1561,4722659247634904170513),(1562,13651113095330943262802),(1563,1876088),(1564,1878064824006098994),(1565,70371898638374),(1566,11437499272096421175334),(1567,1139540460714762419),(1568,134706416558269),(1569,599230082293228958457462407307),(1570,15975704559553589141546),(1571,1035927976296177703),(1572,1121527164602957990),(1573,21270183481367067735327128900281384994),(1574,170157800514327138535910310766060564185122),(1575,1121527164938354889),(1576,1135024766727962710),(1577,1504258906229702670),(1578,8590319638),(1579,1540279456911474743),(1580,702630267789516861),(1581,85768349900827),(1582,12987084357369814777885),(1583,129207784300717),(1584,391843957598208014),(1585,134156727894231),(1586,70373106737181),(1587,8781677105915740151950),(1588,8412584591307698462866),(1589,837768498281513018),(1590,76473487157030168680571050),(1591,9335169527061367193780),(1592,864790096045736000),(1593,824256600088977543),(1594,1585337444088905745),(1595,102816283992218),(1596,8781690634858845749382),(1597,8966189605742276296870),(1598,1035945574924869696),(1599,9335124487216131694765),(1600,102815948423322),(1601,102816082665626),(1602,1053964372689502346),(1603,1585337444088872977),(1604,1058473471284658342),(1605,139104597434556),(1606,1958115),(1607,1139547611231781052),(1608,8486321992267675230262),(1609,106115422920864),(1610,8781708649256550097071),(1611,1139540463399272636),(1612,9777224747619054845986),(1613,14295900304),(1614,891425031574011810672575963208),(1615,134702725243019),(1616,1139544861982884040),(1617,34760565381055563587575855),(1618,914332989407846546),(1619,1139547610761617589),(1620,53332488683585),(1621,16712106153),(1622,226507985788984),(1623,15368659031),(1624,12684623937),(1625,175934545068097),(1626,139104597401788),(1627,1139544861781491921),(1628,1026937277300441233),(1629,999920077649698973),(1630,1139544860908757149),(1631,13355929156955920621615),(1632,184171352080398),(1633,1071984270166999209),(1634,139104060145757),(1635,16913465473),(1636,134702456807590),(1637,1089987120784113843),(1638,134704335896755),(1639,8597218688323234226386),(1640,1053925882802675799),(1641,1089954680358510679),(1642,1089973376687440038),(1643,15772401839),(1644,118761685827734),(1645,4722803382616403951633),(1646,15503966383),(1647,122056126210131),(1648,2744448),(1649,106115087368246),(1650,130857655967914),(1651,9187582055974079889589),(1652,869294795721416758),(1653,7969808679346547925128),(1654,19193520154),(1655,9335156008563756302517),(1656,12322888965331752443921),(1657,119311374590104),(1658,9298276039463032750258),(1659,13208386729564038815782),(1660,1134986279256858705),(1661,702640713217220636),(1662,1612345848116207654),(1663,76473745663677920026763417),(1664,599232499111751435999570624679),(1665,1135033558256771143),(1666,16711819465),(1667,71939794188743396533059756),(1668,111612913893547),(1669,8929296117045168758982),(1670,1089973376687440041),(1671,1121523862846480534),(1672,4827778040735130712100415426609286),(1673,1116991675178483832),(1674,9298249001915302977622),(1675,8781713157805590683803),(1677,7121294495596602917008),(1678,995384038738034832),(1679,8228225254555254980759),(1680,846779546229465235),(1681,70729097265498520043225259),(1682,70729281732942006387622062),(1683,118209782366361),(1684,139102986404013),(1685,9335169527058145902765),(1686,1067456478330634413),(1687,1094501165839081646),(1688,1135043461781430389),(1689,76171477310752275358351477),(1690,124806650757288),(1691,8412557571359201657000),(1692,68915413320611904489603206),(1693,1135041812513841332),(1694,9150404784419448447030),(1695,1094496769738989703),(1696,15089733908563463725062),(1697,122607761014838),(1698,999920077112828061),(1699,4746648406249975715556685142917288),(1700,1089995916675719335),(1701,1932092074401251350),(1702,102816283967627),(1703,1058467972317143179),(1704,114857140314786375599358012),(1705,68915671624569631903293594),(1706,1090000867967713355),(1707,8412584595156257628305),(1708,102816619511955),(1709,133603213631623),(1710,8412557571358731862166),(1711,9335169510015715664027),(1712,7969817682696907849863),(1713,8781474434036232470663),(1714,68915671624570731549229195),(1715,127005875388591),(1716,8523422685585472848022),(1717,183632468164622),(1718,1135044011536842921),(1719,11437499272096421175318),(1720,1139513522210095258),(1721,122608969900166),(1722,133605092581515),(1723,1139536064279019708),(1724,6752256017036995592327),(1725,576519580135317518),(1726,287236849716500806075570118703),(1727,75264413961645522823790760),(1728,139103993348266),(1729,1139544861982597307),(1730,9187519004478308466856),(1731,117659959230487),(1732,8633913996085943459883),(1733,66526963794000),(1734,98967590600800),(1735,66526963761232),(1736,963872585039691799),(1737,564555065922452710034360025104),(1738,93695994235173915207327791),(1739,139101174407328),(1740,463901001343221774),(1741,360328655274328078),(1742,1630433370859986986),(1743,9150620988537844391975),(1744,127558852821158),(1745,1094500068206264470),(1746,183623408468015),(1747,1504258906229653551),(1748,1396163716999208998),(1749,1139544311555645621),(1750,8412557571358731714695),(1753,968367938397724810),(1754,134703060787329),(1755,122406174417886808991981574),(1756,134702725259445),(1758,3154427926),(1759,75263528054003691365564445),(1760,19193520150),(1761,576493741612089373),(1762,9039909004949604122720),(1763,16711983320),(1764,14966063190),(1765,122601989398551),(1766,91282533493058972573622286),(1767,70376864882743),(1768,122408351372412926619615298),(1769,123315045737123898500644930),(1770,846779546430816403),(1771,123617129618052973334986786),(1772,20267261994),(1773,20267261990),(1775,1094496770007195795),(1776,7969817686545534189703),(1777,7895909093815544946774),(1778,2176941003770584809486),(1779,7302553929377092452838849038843942),(1781,10134487054),(1782,963856087936098331),(1783,117659825201238),(1784,70375254491153),(1785,64683287310063136517308433),(1786,7896075762190894997590),(1787,1818799),(1788,238047421841422),(1789,2213875024314650247182),(1790,2028448957264014187375489957715974),(1791,11142108172536854732838),(1792,1139547611231387805),(1793,9150548901254710960183),(1794,1121523865866567833),(1795,1121521665232412825),(1796,9335174027911678468249),(1797,1414163272303001629),(1798,1288060833200660494),(1799,117660696887312),(1800,166033436925999),(1801,11437526291494759424041),(1802,767614100285683728870908674075),(1803,576517380843626510),(1805,1639378441399263276),(1806,110025605586145804856688682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273616586790cfd 0xacc15c81e703c2 0x22bc0dc82f31c26 0x2b5c4ba8835117a) (w 0x6e633886650dda 0x2f5e2db8aa314a5 0x32fc2c9866109e2 0x293434087650332)) (q (w 0xbdc4618ded0692 0x99c15589a107ba 0x22fc45e88af04be 0x66c46085d3106a) (w 0x14445194d198346 0x230c0ef8daf8b76 0x6e468c8a5105e6 0x29244ba8a131182))) (q (q (w 0x19c44c2891315ae 0x30f44e682b88373 0x384c41a88bd115e 0x17dc2ed49cd84d2) (w 0x34663b281850a16 0x68c68c81250d01 0x384c0f381e1139a 0x9a45238a5105e6)) (q (w 0x286c37681b9118a 0x284c56b866512ea 0x222441a88bd115e 0x14bc0a0885b10e6) (w 0x22ec463867100f6 0x20dc2d08bc68373 0x2736128825716b2 0x1ec29784ff0371)))) (q (q (q (w 0x284e0448db68373 0x37fa5acc1e10461 0x56411b4db1834a 0x230c0f48db78f6a) (w 0x1bb46d882b9139a 0x231c33886650dbe 0x222427f81a51176 0x21cc0dc807b0a5e)) (q (w 0x36da4e6c14110b6 0x19e26d8c6650dbe 0xb2c33f8db103ce 0x30f46d8c2b91c26) (w 0x199436f86ed16b2 0x22f445788c70ce2 0x231427f8269106a 0x21cc44481a5139a))) (q (q (w 0x22ec297814110b6 0x1b7c6ff49cd80f6 0x6e446386710cca 0x22240a0885b1176) (w 0x30f46d882b2987b 0x20d445e88af16b2 0x1b7c0a0885b10e6 0x231c33886650dda)) (q (w 0x2c325acc8891176 0x25242bc8cbf0096 0x386c2bd404b842e 0x1b143c38199197e) (w 0x230c025867f0d0a 0x99c17582ab07ba 0x22f4457825f04c2 0x66c4608641106a))))) (q (q (q (q (w 0x9862e9819d0346 0x26941bc86090cbd 0x16ec288859d06fe 0x1e1c2cf4267917e) (w 0xf5c02783dd8d06 0x15e63208cbf0af6 0x48e0918a4d1025 0x12c3418a290af1)) (q (w 0x20d445782b50152 0x12a2bcc30d0246 0x12e41a88af024a 0x19dc38181210659) (w 0xb2c025867f0d82 0x99c46181230af2 0x20d445e88af0f6a 0x230418683570c82))) (q (q (w 0x1bb436f8ad71492 0x230a025c5d30cca 0x12c0ef81e91b5e 0x2b5c52488c104c2) (w 0x261448986650dbe 0x12e0ce81a30336 0x19c433286df1bb1 0x1d9c2fb86848243)) (q (w 0x8a4056850b0bba 0x58456b8a1b1a32 0xbbc1168d190d02 0x4840f481e703c2) (w 0x67402588c504d2 0x26b450d8b590346 0x231c338893f15ae 0x222441a88bd115e)))) (q (q (q (w 0x14bc0a0885b10e6 0x27340dc807b1176 0x12e03d852f09fe 0x1ee644850f0a91) (w 0x2c82090c9410465 0x7d42c641238cea 0x1b0c3a5849c8283 0x864112858c8373)) (q (w 0x79e20d8cb883c3 0x24740facc030585 0xd74483870701ae 0x8b613c8ac08453) (w 0x98612c8253106d 0x99e51180810fa6 0x1eac33a8af3170d 0x25a463a432d924a))) (q (q (w 0x22ec33a835d0e1e 0x231c55887f2893b 0x22ec33a89250e0e 0x1c742b5835e8a17) (w 0x106424983110e0e 0x2a8424e8925082e 0xa4459e84d71b16 0x91c12688370fa6)) (q (w 0x20d445e88af0482 0x231c45d86751112 0x2da46b38512893b 0x19822b5cdef04f2) (w 0x1e4076457989de 0x177c58f815d015a 0x14242bb82eb05de 0x164c2e5895b1182)))))) (q (q (q (q (q (w 0x199449b804b0552 0x222456b8a1b1492 0x1a9c2bc824d0fa6 0xc3418882df030a) (w 0x1ecc1af82911026 0x20d445e8def18ca 0x40444489250e0e 0x15ac462850f0a16)) (q (w 0x22ec33a849d1186 0x314444e88c70096 0x142e5af885e893b 0x1ecc26b830d0cc5) (w 0x172c31d84831542 0x19d46f78b6f0c22 0x314444e88bb093a 0x15ae0778966893b))) (q (q (w 0x20bc14783b709e1 0x127442d44f18d8e 0x20dc1108d2a893b 0x35c01e81128af3) (w 0x1c1c4828ab9134a 0x258c1ae88130fe6 0x197418680a70542 0x19d444488bf0c16)) (q (w 0x28ca053c4d7031e 0x97405385150de2 0x22ec0c78193167a 0x168444e88c70456) (w 0x29e24e8c5116ba 0x1d3c1ea80810809 0x140c28284970926 0x1c1c387872d12d2)))) (q (q (q (w 0xc341a7835d0276 0x22ec33a88bd115e 0x102c6288641113a 0x135c4bf8c2c8543) (w 0x250c20582a10cc2 0x20dc12c81db0fa6 0x227445d86751112 0x25fa150cc510b42)) (q (w 0x135c2778813082a 0x88412986610fa6 0x22ec33a88890542 0x127462885a1113a) (w 0x2da2053c0a7118e 0x22fc4d242a184f2 0x182620e8a52869f 0x2cf42d0825d069e))) (q (q (w 0x1274115818f0326 0x16845b1434f98a2 0x116406b81128cc7 0x2cfc186807d120e) (w 0x2ad45c88c971476 0x250c3e9840b1546 0x15740e9825903b2 0x22ec33a8889117e)) (q (w 0x8ac3318b5d0b42 0xd3c11586630af2 0x2274628849d014e 0x7660cd8534814f) (w 0x1f41a7c2590fa5 0x19d433286df1292 0x1f4a2bcc8371112 0x94c4a4866380fa))))) (q (q (q (q (w 0x1a9e44486650dbe 0x15e602582a10af1 0xb7c362cb4b0b3d 0x1ecc1af8311061e) (w 0x15ec1eb89250e0e 0x15e44628509197e 0x190441a88bd0d4e 0x292446081e9118e)) (q (w 0x22ec33a888915ae 0x6ba2bcc8c30a26 0xc44187835f05be 0x19943d987070dbe) (w 0xaa441a88bd124a 0x231c45d86750096 0x230c295888903d2 0x314444e80a70af2))) (q (q (w 0x120c36340a7893a 0x2bbc18684d71236 0x16220d7c5a1191e 0x6bc28a8a331a12) (w 0x106c42f41af8b42 0x6be11581ae8af3 0x1b12353c8bf09e1 0x15ec11883d7033e)) (q (w 0x1eec5248689197e 0x1a9c462850915ae 0xc44189830f1026 0x20d445e87b3061a) (w 0x230c44481e90c82 0x67e33a88c1035e 0x77c31e89350b19 0x6be45f830d04ce)))) (q (q (q (w 0x6bc133cd05192d 0x16844a18bc10c1e 0x15645b78675117e 0x2d6c57541af833e) (w 0x2b942a188370b5a 0xc4c4098e010a1e 0x2dbc0d787b3061a 0x19d4444819f0ab2)) (q (w 0x18f20cfc04b1176 0x67c05341af972e 0x29e628889d093a 0x67e2af84ad0c79) (w 0x127656b8a490af5 0x16e442d455f8a12 0x1a2470888888d4f 0x1a9c45d86750f76))) (q (q (w 0x227405385b51186 0x1a9e0d88cd4814f 0x1bc60cd80d70585 0x7a44a486f905ed) (w 0x1c0e06783508df3 0xa6c0c786af0579 0x15641258ac0857b 0x220c168835a8d5f)) (q (w 0xb44405474b915a 0x2106420827290bf 0x2e8a4b1c4151259 0x9c089497f80fe) (w 0x28a64bd8962939b 0x2e8c4828757190d 0xd7419181ce949b 0x2ad65d189050e0e))))))) (q (q (q (q (q (q (w 0x24f61ae893d0465 0x14143b087110dbe 0x25ec437807d082a 0x29360478a4c95e7) (w 0x25ec526813315e5 0xb1c1668c4c949b 0x2ad44f58907082e 0x22ac47f807f01d6)) (q (w 0x269c45b88e51096 0x258c2458489090a 0x8ba45bc97b08b6 0xc1c16181df0336) (w 0x57c186811901ae 0x1b7c49b835d02ba 0x2396332822f8e22 0x241a52ac1fd14a9))) (q (q (w 0xe9411d80d700ea 0x29546a9830d03a6 0x354a579c1fd025e 0x2d2e12e8b0d8432) (w 0x2d660e98deb0585 0x23925aec12f1aa5 0x2bcc39d4b6380fa 0x152a5b4ca030d66)) (q (w 0x101c4788b9186f6 0x76c0e9841518a6 0x8bc39a81331696 0x22ac5b4801300fa) (w 0x22dc514848b195e 0x140245bc97b02de 0x2da6318835b0c92 0x241448987070eae)))) (q (q (q (w 0x1e845b44c038d6e 0x1bac4c489690e0e 0x24542fe827296d3 0x418686e1176e) (w 0x6c12f80af060a 0x36a415a8119008e 0x2da40758ba315b6 0xba43e582d11806)) (q (w 0x1f8c3e287d112f6 0x3a2fec48b0f9e 0x280c3ec86b315e6 0x2d2c0478b5895e7) (w 0x5bc57987c90266 0x17f43e4c7cf0fb2 0x22de4bd88b70fc2 0xb122fec5fd0fc1))) (q (q (w 0x34003800b02f6 0x4cc6a942c59a6e 0x354c10e815495e7 0x2b7c4054b4b8676) (w 0x140409e835a96b3 0x26b44b4870715b6 0x2d62616c6eb1312 0xc1261ec48b05a2)) (q (w 0xad412f8c4d9962 0x122c5b48b5901d6 0x300c48f880b1672 0x2ce6245897b187a) (w 0xc14185821b06a9 0x243e487815a96b3 0x2e8c23283ff0a09 0x1c3c482899b12d2))))) (q (q (q (q (w 0xc14186874b0e0e 0xad412f890f0232 0x208c16880eb185a 0x25ec2458b391106) (w 0x243e12688b68e97 0x22ac407848b15bd 0x2f3c4054b39915a 0x1aac0944c2d8916)) (q (w 0x20c05781298cfa 0x56c40888050346 0x247c6d482b502be 0xb440758c0316d2) (w 0x27aa33ec48b185a 0x220c16880eb011e 0x19f6174867d0d57 0xd724f5c08f1745))) (q (q (w 0x30b64828b698e0e 0x2084440832913d6 0x243c009867d11fe 0x22dc0b1897b1672) (w 0x6c411f8d648cfb 0x243e0fe80910476 0x280c5e788190e4e 0x243c4c04bcf8d66)) (q (w 0x280c2458bcf11d6 0x35c59948eb8d66 0x1c1c160830b120a 0x6c411f835d1a6e) (w 0xca40fe80910476 0x239c47f88210e76 0x280c4bd86b311d6 0x57c4a082368123)))) (q (q (q (w 0x66c06b81df11d7 0xafc160830b121f 0x25ec04788e49283 0xc1a048c0910026) (w 0x10444e848e5843e 0x2424e8c37d158a 0x24bc47b409182c6 0x24459c4b338702)) (q (w 0x19f64bd867d0123 0x315a45bc8b702c6 0x17c44cd85eb0842 0xd6c48a88d30e0e) (w 0x2456182830d176e 0x25fa5dbc07f18c1 0xc341ad8707120a 0x4cc5db825f060a))) (q (q (w 0x227c4bd88751366 0x2f3e03e89f8976f 0xafc4e280d70336 0x36344e48a030582) (w 0xc2c18283370676 0x2641d08036987b 0x3943408045012e 0x1a4c0ae815f01d2)) (q (w 0x4c35989c4808b 0xc1c0c2804500fa 0x2dcc04bc30d064e 0x40449286970f56) (w 0x9fc45888391196 0xb6c61e828111a6 0x1c1c5d343a185be 0x4044928697012e)))))) (q (q (q (q (q (w 0x9fc45888391196 0xb7c16d87d5187a 0x18c435e88d5113e 0xa0446985f31262) (w 0x25e46a87d5187a 0xf8403c80370139 0x1a4c3c4804507b2 0xe845b48327030a)) (q (w 0x20e4465810105be 0x11a434b848f1162 0x1c1c1af89250e0e 0x235404b86bd124a) (w 0x4cc022c89f0faa 0x1f5446b897b176e 0x2dca04bc16f116e 0x123c139871f09c6))) (q (q (w 0x24543708291090e 0x350412f800116b2 0x11c00d81190236 0x2e8c56d8da9056a) (w 0x1c2448289891356 0x26cc0758aa90e0e 0x232c4bd82e910ea 0xca446a88b11072)) (q (w 0x27646b889f102a 0x1eca139c08f1281 0x205419483a192f6 0x20ea243c8d7113e) (w 0x280c16080f3026e 0x235c4858814891f 0x1a4e0b1848689c7 0x1f2a04bc8b7012e)))) (q (q (q (w 0x26ac5c246e1882a 0x1c2648287570d6a 0x1e261b2836908cd 0x210245bc9ad17e1) (w 0x134a420c177015e 0x15c25589158872 0xa7c13d81550c76 0x134a498c0cf04fa)) (q (w 0x3ac4fe405780ae 0x179402b815496d3 0x18e431e876b021a 0x28043c5816303b6) (w 0x25c22d8931012e 0x4a02bc30d02c6 0x24c60f985e598aa 0x25ec62680eb00ae))) (q (q (w 0x15e1d0830d060e 0x1b0437982e5161d 0x21dc30f8101038e 0x1b8449642e59052) (w 0x302c3324b858906 0x7cc0098a95174f 0x2e1431d829f0f16 0xc1c0ef805705ca)) (q (w 0xe8418683270646 0x28040b1897b189a 0xf6c3254057812e 0x12146e9871f0a06) (w 0xb341af43a18912 0x15e0998056952b 0x2676075899d15b5 0x141424189d30c79))))) (q (q (q (q (w 0x24144b7875718a6 0x33e403f8ba30d72 0x58c3f1809712f6 0x34da02bc0571106) (w 0x43416181d71696 0x280431d86390216 0x27245a58006989b 0xc1c02a815498a3)) (q (w 0x31962b28d3680ab 0x31440bf80550676 0x186c3b580d10c7a 0x28041408275189a) (w 0x2c0be40559406 0x42c079863d03ae 0xb0415f83370676 0x4cc02a830b060a))) (q (q (w 0x15c04b8a031402 0x321e03e890680af 0x2c7c27080eb1015 0x32e635d80129913) (w 0x3426181822106a9 0xcb268cc0eb163d 0x34644058d658652 0xe043804c899912)) (q (w 0x4644bd8c888e03 0x36be02b80971913 0x36c6232838113a5 0x36de08c8d191105) (w 0x18ec31c84831b61 0x25ec6d78db69b63 0x147c34283a09b5f 0x26ac384864b064e)))) (q (q (q (w 0x120c31d85f10d6a 0xe8648287570a02 0xe8434382cd0569 0x7f43934dbb8d6e) (w 0x108424187169bb3 0x1c5e30385870c76 0x1e2a6eec2c70cfd 0x23c0098c83048a)) (q (w 0xc8c6dd8de99746 0x204412f80eb1402 0x320c0094dff900a 0xcb270cc08f1c03) (w 0x57a6ffcd651bfe 0x387e0478e1b8242 0xc1c0ef81ff0026 0x37fc5ac4e21861a))) (q (q (w 0x4a238bc0eb0e2e 0x36ea711c0850116 0x388c0af8aa7058e 0x2d64145825f014a) (w 0x201440880eb05d2 0x1d5c4cd8c569c4b 0x120c71185010162 0xa7c6dd863b1746)) (q (w 0x36ee14880eb04be 0x36ec18282a3170d 0xba440888051c4a 0x1c5c68ccd651a32) (w 0x2d6435e8de88e2f 0x120c3de84629acb 0x181c2c3863b0842 0x1ef60758a011aca)))))))) (q (q (q (q (q (q (q (w 0x141c0cd854d1035 0x177c15c837b0702 0x388c058826b171a 0x27f434389951412) (w 0x1ef440f8b1f130a 0x201440880eb05d2 0x36bc4bd871709c2 0x1c5e04b805702de)) (q (w 0x1ef619484e10659 0x25ec38b8d659016 0x256238bc057012e 0x18e431e85f10906) (w 0x36ee5cd863a92b3 0xb3447c836b0af5 0x47408d83fd0116 0x16544938e210efe))) (q (q (w 0xc943dd8b1f13fa 0x97c18381df0642 0x1ecc075830d060a 0x2c7a1fec82312f6) (w 0x122456a4de9827a 0x22c341871f06fa 0x2c7c4fe811d0236 0xff426d84df01d6)) (q (w 0x213c47488b912f6 0x4845d143fd9046 0x10444d44e21811e 0x220a4d4c37d0912) (w 0x36bc38b83fd87fa 0x1acc65c471780ae 0x4dc3de8a030e4e 0x376265cc97b0232)))) (q (q (q (w 0x35826d7ca030d66 0x186c22c817f0072 0x18ea6b0ca030c76 0xc1416082a30216) (w 0x1bc411b4dd996b2 0x199436f808f13fa 0xc1c0ef8daf0026 0x1bc64bd830d0652)) (q (w 0x36be64183a51a6d 0x4a40cd804d046d 0x35c07480e50586 0x4c04789fd02ba) (w 0x19944d686df049a 0x13844088805127e 0xba4378816f065a 0x1a378ccb912f6))) (q (q (w 0x4dc4c089c904a6 0x20465018a0104ea 0xb0407981371301 0x5bc40886f11406) (w 0x386469b48118de2 0x1c7c31e88650aca 0x10442068483090a 0x24fc2ca8aa1135a)) (q (w 0x213c47488b91402 0x36bc43549819046 0x37a40ae80d7011e 0x24fc4d687b3027a) (w 0x208c500897b1302 0x1c5c37888111bb2 0x2e8a02bc09700ae 0x105403f85031246))))) (q (q (q (q (w 0x1c5e03f89fc8de3 0x1f3c437881181d6 0x5bc435c16312f6 0x103424287149303) (w 0x47408d808b1973 0x2c7c4fe85951542 0x226c41888a11352 0x3ac456880f09c2)) (q (w 0x25ec437886b1b5f 0x2d2c638486b80ae 0x20cc0eb812f193e 0x414079863d0c76) (w 0x228c16082bf0216 0x15946a94b4b9406 0x134c628883300c2 0x1dac52580d10c7a))) (q (q (w 0x228c0998c4d0c36 0x2d2c14082751406 0x21ac04b816f08b6 0x1ca46b04b4b80ae) (w 0x3942088cb898a3 0x17942ca8aa101d2 0x22846288041049a 0x203c270889b1062)) (q (w 0x1c22628c8ad02c6 0x20cc0ad805d0daa 0x376406b80f30232 0x13845018c510582) (w 0x2d2c4568163101e 0x25c4bd805710d6 0x21d44bd881080af 0x315236ac0570faa)))) (q (q (q (w 0x58c271470981d6 0x15c44f897b0daa 0x4bc079883a8dab 0x21ae5018c3d0582) (w 0x354c626876b14e9 0x1acc41d89c5025e 0xa0413a8b630026 0x233444f897b10d6)) (q (w 0x1b5404b8a0300ae 0x25e02b87d502de 0x25a36ac90b11ad 0x2dea02bc0570d26) (w 0x1d5c075880b0dc2 0x220a04bc92513fa 0x4c04780970e12 0xa7c121878a812f))) (q (q (w 0x280455084830c76 0x19dc058846290d7 0xb9c31d86ef0906 0x6c6338291053e) (w 0x1d402381730392 0x2b6c15c82b50f12 0x97c1ab80eb1746 0x21aa5a5ca010c3e)) (q (w 0x2d2c405888309c2 0x19944d6873f0dda 0x40404b823d127e 0x151204bc16902ca) (w 0x152a435c4fd0bc6 0x66c1bd8d0313a6 0x25bc15c840718a6 0x2e8c35b86b90d0e)))))) (q (q (q (q (q (w 0x1f8c0758cf900fe 0x5a404b866d1106 0x122c3f0409784be 0x2ec25a5cc750a02) (w 0x2ec25bdc82119f6 0x2dec27088ff19f2 0x24ae4958b7b9696 0x25c663816902ca)) (q (w 0x4641b08304812f 0x1b842ca4c3d95b6 0x30f60b486bd187a 0x313640588110f85) (w 0x138444188110fc5 0x5a40b28c3d189a 0x66c4fc4097812e 0x23cc4e9837b0a96))) (q (q (w 0x25bc67c8cf1080e 0x1f8c03e8ba30d72 0x19b444189d501d6 0xfa04bc169012e) (w 0x331c49549d58776 0x5a40b280971257 0x220c37887e2812f 0x31361288c64987b)) (q (w 0x2a540c2191501 0x11742034c51993e 0x24b44fe873318cb 0x31345c54c75927e) (w 0x327e500828104ea 0x18ec0eb8c5102f5 0x26fc08580f30c7a 0x280c64f82c1057e)))) (q (q (q (w 0x314602b80971402 0x1d403e8c670025 0xc2c0fe817a98cf 0x56c04781190026) (w 0x2dec3b0893702be 0x327e16080d7057e 0x5a40b28c511255 0x15644354c5180ae)) (q (w 0x18f46e2876a90d7 0x233c435855909fa 0x66c125885d034a 0x2e8c35b86870572) (w 0x21d407587d500fe 0x331c408485d84be 0x217643a87d510ba 0x14dc1df81df0ca5))) (q (q (w 0x6941c08da7046e 0x10f44c6849e8ca7 0x104c207846508ce 0x1f52207cc530702) (w 0xa9a209c8751022 0x92c6e2863b021a 0x277412b8d8d065e 0x217446b89bf0826)) (q (w 0x43602b816918a2 0x233412882571a6d 0x127e0e98d368827 0x319c18589411389) (w 0x270c19788cd091e 0x280c16080f31076 0x31443ea810d0826 0x2e9a02bc05702d2))))) (q (q (q (q (w 0x77c0f9801300fa 0x2c40b98128821b 0x2b6c62b82b90f12 0x1bb449b8b8501d6) (w 0x14043ab899b0ec2 0x76c31e848f8906 0xb9203bc07900ee 0xcb45b483270646)) (q (w 0x1e262b0854a85cb 0x9f43c5807705c9 0x434500825f05d2 0x18ec22a8b9e80ef) (w 0x4ec26b80770e52 0x18f4008848e80ef 0xba40fe81db001e 0x4340478012821b))) (q (q (w 0xc8c1d08adb008e 0x1e2c19681c716d2 0x280412f827d050a 0x3ac49887c50fa2) (w 0x12b45bf410d8f96 0xb96500829f0c76 0xb94191cd6d0f15 0x24c409d810d1402)) (q (w 0x1dc26b87cb01d6 0x25ec26b8981187a 0x5bc0a48147060e 0x135c378407780ae) (w 0x2a82086c97b00ae 0x135c22d810d134e 0x43603b805712f6 0x3ac24582d10dc9)))) (q (q (q (w 0xb96456888311fe 0x1de03b810d0bf9 0x36bc68c827d1bfd 0x3594437410d82c6) (w 0x135c0b1810d0743 0x15c03b84bd12f6 0xff61fe88ac821b 0x1dc0b184bd021a)) (q (w 0x242c410410d80ae 0x58c247cb390e96 0x97c08682e500ee 0x1de02b84d712f6) (w 0xc12086c90d0a01 0x36ba172c149028e 0xff41d084d71236 0xc344bd863b0906))) (q (q (w 0x2d640c98305150a 0x15c03b82e5097a 0xff64bd848e8743 0x2ce41fe874b11fd) (w 0x1dc172897b0742 0x115430d407780ae 0x25ec26b8b868743 0xff602b80770742)) (q (w 0x3c39d848b1451 0x2d2a247c6b314aa 0x1f8403e822f0ec2 0x28a43e445fd8916) (w 0x1b960b1807712f6 0x1b9424585fd1155 0x123c009897b09ae 0x15c03b814902c6))))))) (q (q (q (q (q (q (w 0x123e03b827f07fa 0xff4247867d02dd 0x12f46ec809087fb 0x15c1fe82e502de) (w 0x313203bc07712f6 0xe8449586391402 0x25c02b816502d2 0x310431d409180ee)) (q (w 0x331c64f43fd9362 0xc1408580f307fa 0x2a0404882c1057e 0x5a404b84bd1406) (w 0x1de02b807702ca 0x25ec0b187170fa9 0x121a048c07701d6 0x2712048c09100ee))) (q (q (w 0xb0c18380130376 0x42c0a4814716c6 0x1a4c31d816f0faa 0x24443a827f0742) (w 0x15c03b889f12f6 0x2edc0b187d48123 0x11204bc077013a 0x25c2438163028e)) (q (w 0x1dc4bd88d70122 0xb94271404580ae 0x1dc4bd889f008a 0x104c42e404580ae) (w 0x25e12b8d8c8123 0x12f4182832f0662 0x1dc02281690122 0xedc258404580ae)))) (q (q (q (w 0x15e31d8639089e 0x1de5158bd10fd9 0x2465158a5b0fe1 0x574094804d0465) (w 0x24fc33289ad0dbe 0x315404780e901ca 0xb9606f8dc0813b 0x1ca1d0c00b1305)) (q (w 0x33410481550b4e 0x1984145821f0012 0x2fc0894073851e 0x1b1c307828b13e6) (w 0xff65dd803b0c76 0x1e2a209c43f0e9d 0x121e6e38bbb07fa 0x123e19e83391b19))) (q (q (w 0x94c271c2590f15 0x19f619e8d2c8bfb 0x1e8a349c9f711c5 0x197433085f109ae) (w 0x1ce03983048dcb 0x13bc19f8133078a 0xc1a394c16f17ca 0xcf410f8ba5097a)) (q (w 0x64c10f87ea8e97 0x6941c0892e8f93 0x16b45cd84868fd7 0x199c02281630b56) (w 0x27dc5cd48118a4e 0xcf425c84eb090e 0xc1a25ccc8f15de 0x21ae19e885d8432))))) (q (q (q (q (w 0x241048cb117f5 0x2e6c4d284d3078e 0x21ac24384ad1402 0x12e41458135018e) (w 0x1ca40b18811194e 0xc0a063c667008a 0x16ac6dd44879a46 0x19f429384870cae)) (q (w 0xf1470383a08973 0x149c1818305097a 0x36ea408c5a70cfa 0x12e42d388110cae) (w 0x31c33380450a4e 0x198425e83049023 0x180c50b8aee9217 0x1c864718720921b))) (q (q (w 0x238e12c87090969 0x199c69a83a10b15 0x24ae19e88e29237 0x31c4088ca71216) (w 0x199c02280130e52 0x2046384886e818f 0x2392063c013018e 0x169c5cd48e5867a)) (q (w 0x25060408a229263 0x12f44c0c33d1a51 0x2eea4c6c86b1307 0x31c44abc3c512ae) (w 0x19d44518259131a 0x26344ab8d8c938b 0x1ca44e288cd04b2 0x31e3338045018e)))) (q (q (q (w 0x27163f082d10f95 0x134c03085850411 0xc14330851711ca 0x13bc19f81330cbe) (w 0x27ac44049dd97ca 0x285e384888093ef 0x4644ce4a298026 0x145c2694a5584be)) (q (w 0x135c0864a5b8cbe 0xc1c104806114b6 0x121c24582d114aa 0x2acc12c800694ab) (w 0x4d4180865f1056 0x1d82540c4bd026e 0x296c26b85011816 0xc1c0ef820900c2))) (q (q (w 0x121c52a808f1502 0x27aa52ac48b0026 0xb441ad8707120a 0x2a0645b815c94b7) (w 0x219438f4b398232 0x2a8449b840d09b6 0x27445a5c665125a 0x21c4405808f13a3)) (q (w 0xc3452d88771052 0x1684514848b14aa 0x277400985270b5a 0xae43048d9e9453) (w 0x242c330825f134a 0x241a304c88111ce 0x1adc3438609061a 0x22044fb808f01d6)))))) (q (q (q (q (q (w 0x1b941868a5a8c13 0x302a372c48b05a2 0x1404183876103be 0x295633084d7097a) (w 0xce452dc2590969 0x1b940478a55067a 0x4c51486090916 0x822304c0131022)) (q (w 0xc0c4e185a10cfa 0x1c1c1ad830d1216 0x2a9c5d1825f120a 0x21d44d9808f01d6) (w 0x27740b78609113e 0x199c02280c713be 0x161453340c78026 0x198452584d300c2))) (q (q (w 0xcfc099865f051e 0x121a2c2cbe509de 0x9644c685a11a6e 0x138e13a84e28c13) (w 0xb12304ca010c11 0x18e408582c303ae 0xcf419c86570c76 0x304a304ca010c12)) (q (w 0x44c69b80f303ee 0xde431e803d0ad2 0xc1c06a8a011736 0x242c25e84eb08aa) (w 0x161432bc6610cba 0x1b96653845b1406 0x204633383cd0b19 0x2c514c17b057d)))) (q (q (q (w 0x96469b8a55800e 0x182465386e5067a 0x36b2304ca031402 0x270a372ca0101e6) (w 0x2804372883b09c6 0x16b432b44e39406 0x138e50184e30326 0x280c2c2860902dd)) (q (w 0x199c022845b018e 0x195e04087ce8c13 0x1e2c14088e518dd 0x61a372c9bb060a) (w 0xb0c13a878b036a 0x35c58f48e58582 0x12f409b898111ca 0x23964dd8a030232))) (q (q (w 0xc1413a82590dc9 0x35c62a48e591ca 0x299e17e82c11303 0x22cc40c8caf13a1) (w 0x344c0478519107a 0x2ccc47842c5858a 0x74c162451991f6 0x260419c833d0586)) (q (w 0x4c4728667008a 0x277c333804513ba 0x11430489dd02de 0x1b92162c0c70cce) (w 0x1b960c9818d1306 0xa9a40cc2591b19 0x9d43af82c1020a 0x2342082c6e51032))))) (q (q (q (q (w 0x14541c0892f1586 0xb0c6b4819b119e 0x260446988cd0cce 0xa0440cc2fb0dcb) (w 0x299c4e482731076 0xb14082833d091e 0x277c06380131406 0x11430489dd02de)) (q (w 0x116406a40c78cce 0x11644f940b7816e 0xb1619b8b54820b 0x11663c583a10615) (w 0x24dc1af8e0d0469 0x6e2304c7110dbe 0xf5426c81b9872e 0x101420385030a0a))) (q (q (w 0x105430487350ec2 0x20f643988c90fa6 0x204c46483291b7d 0x22ce4bd84f7113a) (w 0x21cc04786090cc9 0x31c4bd84f7113a 0x1ca639488e58026 0x260620a860917a5)) (q (w 0x1ce19f8073060d 0x1ca44c1c9dd02dd 0x13dc44e472991ca 0x38242d68d8c93a3) (w 0x1a3c3834a67919a 0x9644c688368d1f 0x13dc599c8bf12ae 0x1a3e347835e96ab)))) (q (q (q (w 0x3504223c40d088d 0x57456285030a02 0x1c1c387890512d2 0x4c047868e96b3) (w 0x137c26d871e970b 0x140c2238500970f 0x39c6a08b87088f 0x25a40af815d158a)) (q (w 0xd6c383870f120a 0x204c0478b85061a 0x227443988c71346 0x22bc45e88351176) (w 0x13dc5c2c9df0026 0x2394394816316aa 0x27340e14729818e 0x75c25484a101a2))) (q (q (w 0x23964ae80f70586 0x1d844e6c4d70a05 0x4cc117827300aa 0x5bc04088bb082a) (w 0x186a02ac89d0fa6 0x12a40b7863b11ca 0x1ca406380551a4e 0x16140b740558026)) (q (w 0x1ca402a84f71406 0x22ec33a889c80ab 0x31c02a84f716ab 0x22743de88c880ab) (w 0x2d5459981631026 0x13dc02a80c71176 0x77c53c894080ab 0x204347830705be))))))))) (q (q (q (q (q (q (q (q (w 0x71c34c80168f7b 0xcec1ae88370e1a 0x1a543de830d066e 0x1d8456285031ba6) (w 0x404099822f0e6a 0x105441a88bd115e 0x22740b780811176 0x301c161470d8fa6)) (q (w 0x1c344c188c88f7b 0x15446389df0e52 0x111a386c0c70026 0x8bc3428761158a) (w 0xc84192868f05be 0x8d2117c08f061a 0x1c1c5ac891d003e 0x23c117835d120e))) (q (q (w 0x204c41a88bd115e 0x2e1a117c01302c6 0x24143428757158a 0x4f4347815d05be) (w 0x23c1868321064a 0x7c3418b86888f 0x8d456280a9023a 0x241448e896902ba)) (q (w 0xd7448387070e1e 0x8bc223c08f088e 0x231c38681631026 0x22f441a88bb113a) (w 0x31c0098729115e 0x15627b805513be 0x222c18a80eb190d 0x31e46b88750faa)))) (q (q (q (w 0x2ad2117c2c7039d 0x22343e68899082a 0x1c36436882d110e 0x1c343848ad91105) (w 0x25ec05380c7011e 0x10541178c32818f 0x22343e680eb1746 0x222c4bc882d110e)) (q (w 0x31d2117c08f10da 0x23c384870d8dc2 0x260e38488748e53 0xdec6b54ab58e52) (w 0x15642a588d11286 0x1a244b788cf1292 0x27e435c819b034a 0x19d443a8dcb1746))) (q (q (w 0x199c047822f156a 0x314a117c0c7014e 0x4a5acc1a51982 0x29f2117c055045e) (w 0x1a144488b870ab2 0x20b44fc819d034a 0xc84192888d110e 0x24143ab80eb1352)) (q (w 0x3ac483808f1746 0x29f6436880d011e 0x202c047811f1501 0x29f60098a7d0e12) (w 0x260e009898302c6 0x1684469825f1219 0x25d44688a4705ea 0x2ae46fd86b503d2))))) (q (q (q (q (w 0x372c0478313023e 0x25e433a8875102a 0x8bc0b1898312f6 0x8be02a80a70026) (w 0x4c05389df1569 0x1c224c1c22f00aa 0x30b40ae4a8193be 0x202c0478313023e)) (q (w 0x277c0538a8110da 0x4c117898302c6 0x20463a422f80aa 0x36f24c1c013082a) (w 0x2e7e2a58a818336 0x22941bd8ba78ab2 0x1ae44b78cf1080e 0x105433380eb1746))) (q (q (w 0x1f3c4c189df0102 0x21bc44f80a70026 0x17924c1c055045e 0x2f464378bb781d6) (w 0x120c5dd825318e1 0x2e9c63e4bd384b2 0x277c5e98ad306f6 0x47c0758bd112f6)) (q (w 0x22144c18163101e 0x4c333822f10de 0x1ef2117c055014e 0x27f433287bd81ae) (w 0x2d2c242871e9307 0x104420689ad13c6 0x215463a893f023a 0x23c4468887105a)))) (q (q (q (w 0x10445c348558026 0x25a44328aab0a02 0x7244f64887935a 0xd7c11a8321064a) (w 0xc8636e870f06ba 0x3a42088dfd02b9 0x31d44d684d909ba 0xc5449f832d13fa)) (q (w 0x1f443e287d70fc6 0xcb60478982864b 0x2e9e1178b4b8026 0x33525e8c1db04b9) (w 0x7a45934bd3836e 0x2fee20a8c7497cb 0x301e290851d0c59 0x197c3308db514cd))) (q (q (w 0x3432616c9df12f6 0xd2c5338d8d15de 0x25ec2778c2d069a 0x202431e4c3393be) (w 0xb0415f8a2f0216 0xc4c08f8a9c9013 0x4c0478c33102a 0x202412f805512f2)) (q (w 0x8bc5d389df0cea 0x30ce67f86c6953b 0x31c468382790a29 0x199c2d0860d04a6) (w 0x310627e8512987b 0x341c48d8d4919a9 0x16845ba8b3d15de 0x33342694c4d8cce)))))) (q (q (q (q (q (w 0xbe418681190cbe 0x1b5c1df897505e6 0x7a412f89491b36 0x10542778c4d114e) (w 0x221445187cf02de 0x277c44f880912f6 0x2a74047822f174e 0x30f2626c0550026)) (q (w 0xbe40f488a70142 0x47c0ae86b512ea 0x31340b18259101e 0x1544428013011e) (w 0x2a74404825f12f6 0x1561178ba713be 0x28635c868903e9 0x27b202ac4f700a9))) (q (q (w 0x19d4114422f90ee 0x1684662422980fa 0xbe64d3887d0a02 0x2ca24f6c6751305) (w 0x192e325864f07b6 0x19f6181867d0741 0x26ec33e87c90f15 0x1684129891a8cfb)) (q (w 0x246c0fc8a348f93 0x198254ec4bf0cfa 0x18ea33ec28f0cfa 0x9f42434b29858a) (w 0x18ec1fa8b9a974f 0xcdc1628151029a 0x2ba43b542c5819e 0x199c27e863d095a)))) (q (q (q (w 0x7dc1834c3d8ab2 0x2b02628c33d189b 0x4bc0954c679a6e 0x4be03681528257) (w 0x454087845313e5 0xe40798a2f08a7 0x2c69b8d7093e7 0x2724586800698eb)) (q (w 0xcec42e4b0d9612 0x3884386485d800e 0x287c186830703be 0x4cc33a8013011e) (w 0x101c0dc8aaa8e1b 0x22bc45e883c8373 0x53241ec08f0cea 0x87619d8307043a))) (q (q (w 0x20f250fc33b1899 0x4c080861f0e1a 0x2e8c1688c028e1b 0x122c52687cb0fc6) (w 0x23c33a8a170cea 0x20f47018872907b 0x1c3600986750e1a 0x277427783c500e5)) (q (w 0x2172039c70d0266 0x20aa386ca010266 0xc1c06681df1c42 0x116419d821d143e) (w 0x20f650081330e1a 0x24f242eca010589 0x1ae448286890e0e 0x8ba50bc6751746))))) (q (q (q (q (w 0x1a3c5118297064e 0x20a433a830703be 0x5740268128845f 0x394526c707120a) (w 0x220c30f822e9807 0xd740748c02845f 0xc3433a8a23120e 0x285c4148871045e)) (q (w 0x40442e883d038e 0x4cc09d808f05d2 0x287c0668188845f 0xb1441b870d043a) (w 0xe1a10eca010266 0x366c20484110732 0x2a409482af009e 0x1ccc286815d02be))) (q (q (w 0x1c943bc8a5f135a 0x29e436c86dd0ece 0x19d43478a230466 0x174c2b6808f05d2) (w 0xc1c14581df0412 0x140018013060a 0x38c52643878022 0xc34511890706ba)) (q (w 0xba433a8011070e 0x259a1c3c013011e 0x19e40878041019a 0x19fc4d6815f01ae) (w 0x288c11983270dba 0xc1c34781df058e 0x20d445e88af0cea 0x38c0738a4c8a1b)))) (q (q (q (w 0xc34511890706ba 0x71c01d83870a1a 0x2324162821d031a 0x22bc45e883510e6) (w 0xba433a8a01045e 0x4cc09d8013011e 0x3345f7421d8c3e 0x87610e84ef0b0a)) (q (w 0x27641488710139 0x274117c6750e11 0x4ec00982e90cea 0xe1e33a868e813b) (w 0x268c1c3830d1641 0x4c0478675013a 0x1ce02a8073043a 0x19d404ec9830025))) (q (q (w 0x34da10ec013011e 0x187c61b8d530432 0x143604789ec870f 0x1ca347ca791ba5) (w 0xa5c1ae4073843a 0x213c474835f039e 0x19d43f18cf91172 0x73e4828707011e)) (q (w 0x2ce233ec3c50cf9 0x25a4190470d811e 0x202c37084e10a06 0x22dc5d188771052) (w 0x1c9630f808f0cea 0x1b8404c813f0a05 0x1a6c4b4880b0f96 0x8cc51186dd1c42))))))) (q (q (q (q (q (q (w 0xc1c0ef808f0cea 0x12d234dc013027f 0xc2c441829b067a 0x288c48381df01d6) (w 0x364a41ec30d0cea 0x1a6a42ec007001a 0x1c94047870d107a 0x168425c469b8026)) (q (w 0x32cc14786610516 0x57448281cf0e0e 0x19d408c84bd026a 0x73e0c78013011e) (w 0x202c3708c65110d 0x3ac396887710e2 0x241c383870f02ea 0x4fc186835d1446))) (q (q (w 0x404392869b039e 0x4fe33a8013011e 0x1d8426f84db0371 0x105430489810e6a) (w 0x22f43e988731026 0x19d4080813f115e 0x187c0398013011e 0x6e63208c88827f)) (q (w 0x12f433a867d1b6d 0x36c45598d08839f 0xbfc17e888301d6 0x4c19c892a85ff) (w 0x26540e782ff0cea 0x23c08c815d0d6e 0x1cc0dc82590026 0x19d46b241b9827e)))) (q (q (q (w 0x12d20e7c6750e12 0x220c4ab83070432 0xc8217fca01045e 0x220c1fe8483110e) (w 0x21dc41488711016 0x23c33a8101142e 0xbfe17f83050c3e 0xc8619c833d08b1)) (q (w 0xff633a8b691105 0xbfc1fe82590641 0x23c50081b9039e 0x6e609f80730026) (w 0x4fc0dc8b331165 0xa7c3c5413f80e6 0x73e11780128373 0x269c44084470a01))) (q (q (w 0x21dc41488711016 0x5744828757039e 0x4c04786750232 0x24f217fc13f00e6) (w 0x269c443870f0dba 0x21dc41488711016 0x23c33a82ff039e 0x2e1409f80730026)) (q (w 0x114a039c073027e 0x3cc51782c3004e 0x1ce10e8072827f 0x28040fb8d6d0015) (w 0xbfe3868012839f 0x34d40058d7f0e09 0xc863338007001a 0x2e6c01e8ce70c75))))) (q (q (q (q (w 0x13cc32f43fd97fa 0x111e308834b07fa 0x454051802b01fd 0x4be1a6812e88a7) (w 0x2e6c22ccb8906f1 0x19d438488788973 0xf468284528c13 0xf62768b7f1736)) (q (w 0xf4229c22102a5 0x8840a6403d80da 0x1824036803d019a 0x1c0c0a7403d8026) (w 0x34425c467d82a6 0x1bc1fe835102a2 0x13a425c469b8cfa 0xbfc01e869b09da))) (q (q (w 0x4c02a80c70c12 0x2ad201ec073014e 0x19d447140c78cea 0x13bc0978993088e) (w 0x15401e80c705fe 0xf603980a70026 0xdc4068803f022d 0x31e5008b9b0972)) (q (w 0x4be5008b9b14ea 0x12e406380d11bc1 0x4bc4e48a011736 0x199c5e885d0818f) (w 0x15a43c58ac0825f 0x54217fca01033e 0xbfc1bc80d108aa 0x2e6c1a8863d0c76)))) (q (q (q (w 0x53a1a8ca0107fa 0x43a1fec4e901a2 0xaec08a4569819e 0xde40cf83bb1582) (w 0x2e6c31e863b0c1e 0x16c433043bb9402 0x2092304c34d09e6 0x2eec31e863b05fe)) (q (w 0x335217fca011736 0x1a6e31e86c703ae 0x14e067834b00a5 0x3354005800702f5) (w 0x1a6e50086c70d36 0x20ba381c78b14a9 0xb04161828d03ae 0x61c035814f0212))) (q (q (w 0x280434d87031392 0x754087406b89e6 0x334077800d0586 0xd2c0a8406b80d6) (w 0x13c466a4109819e 0x6341a686090776 0x282146ca010326 0x4b40ae818901e6)) (q (w 0x23c050c1190262 0x8a419287cc89e3 0x4c0478675061a 0x13b403881528453) (w 0x8a400980c709e2 0x8a650084b880e3 0xff411484ed08a5 0x1b4009808f0142)))))) (q (q (q (q (q (w 0x9c2b4407180e2 0x3cc4e482c3000e 0x8a60bf8a288143 0x4ba096c131025a) (w 0x13b433e83f707e2 0x1c4050812d018e 0x13b433e40c79402 0x4b4063835100de)) (q (w 0x1c650080710142 0x14a035ca0100d5 0x284096806b088e 0x13bc500828d05fe) (w 0x15401e807100a7 0x29f201ec073014e 0xf403980a70cea 0x1c24436403d843a))) (q (q (w 0x1aac47f406b8cea 0x4c035867515b2 0x135c59e4071814e 0xc344a482f88143) (w 0x19943d989690dbe 0x8bc047867517e2 0x1c4053801300d6 0x1c651688f680d7)) (q (w 0x1cc01e850d00d5 0x1a94076403d8026 0x9c29e847c80d7 0xb0c08a8ccd03ae) (w 0x12a44ae8d270c76 0x13dc01e407381ee 0x11945c888ce807b 0x1f5424181d3081e)))) (q (q (q (w 0x36342b282590c7a 0x26544b7898d018f 0x25ec35b86b912ae 0x3ac0478c551746) (w 0x4c080866710ea 0x22ec46688b11196 0x1b92076c03d11aa 0xa040c6883b039e)) (q (w 0xb141398387161a 0x22ec46681330b0a 0x2062096c0131406 0x1b5414084e318a2) (w 0x27cc41d813704e6 0x2d8c3ea812d102a 0x4b60098a031176 0x13ac1e48af11229))) (q (q (w 0xbfc09b836f06ea 0x4fc4c68a671076 0x4b44bd89570b0a 0x233402a80ed1406) (w 0x21d2076c03d11aa 0x4c62a8dcb065a 0x3b601e80ed0ce6 0x4b60c782751581)) (q (w 0x185a097ca0f0571 0x139c25c41cf8ebe 0x31a10ec8cd09d6 0x404333834d0696) (w 0x2342063c8b11196 0x234c0f486031476 0x205408f8a471bf6 0x874616830d018e))))) (q (q (q (q (w 0x1ae44ba899512de 0x277c33986b50d6e 0x23c62a8ba312f6 0xcb2063c87501d6) (w 0x277c196421d92f6 0xbd45dc8234845f 0x1ad435c89750d12 0x2054189811f02ba)) (q (w 0x23c10e822f00a6 0x22ec076888b018e 0xf602a8013007a 0x239431d861b1a4d) (w 0x9a43a140c78952 0xf627b803c81db 0x23ca01dc03b021d 0x24c45dd421d96b2))) (q (q (w 0x414693422f994e 0x12a4063863b0222 0x69467e40c781ee 0x9ce1c08536820b) (w 0x2082146c337106d 0xb4468942c590be 0x3439342f9896a 0x343a192c00b000e)) (q (w 0x341a1a6cc3d0ab2 0xd46333858b0436 0x6ba1c3c60709f9 0xfde2ac83f18cce) (w 0x325c539830d16f9 0x183c31e8d05126a 0x73c32e43fd9782 0x16845e08942839f)))) (q (q (q (w 0x9a41fe440f8ab2 0x16843068559097e 0xc8419e8a9c87fb 0x15cc11b43218a56) (w 0x6940478da70e02 0x199436f893f0e66 0x215c45387bb0eda 0x352c375444793a2)) (q (w 0x97c2f382b90842 0x2292229c9cb0c06 0x23c3294447888e 0x199c63f447d8cce) (w 0x24fc399847c897f 0x1eec3b686650dbe 0x138e4e888a510de 0x1b7c4b7876d08f9))) (q (q (w 0x111a23ec7490e8a 0xf4437885709c6 0x1dc449b8ba2888f 0x114c45485090e02) (w 0x13dc44e8c7d01d6 0x25ec45281a5011e 0x114e28988a713be 0x21ba271c9b505cd)) (q (w 0x275c5d1445388a6 0x11f423284fb18a6 0x13dc44e8c7d01d6 0x227c43788a5011e) (w 0xf442b844708a6 0x21bc5db889c888f 0x18e2229c03d09ee 0x1084269447d8c0e)))))))) (q (q (q (q (q (w 0x152c1bd845689e3 0xc844a181d30816 0x8be11786670ab2 0xfde1fb84a91725) (w 0x15643338cc31afd 0x1e5c34683fc88af 0x115c28382690bb6 0x8ba1fec40f0be2)) (q (w 0x2b8c254889d01d6 0x23c1fe88850642 0x115c287840f1b6a 0x25ec4ef86cb1152) (w 0x228c437844708a6 0x155a117c03d10ae 0x10440d381cd164a 0x2e3449785310786))) (q (q (w 0x14241c08da718a6 0x26543dd876d12de 0x20c44e881cd930a 0x23c30f889f1136) (w 0x215a190c03d10ae 0x1a244a443fd811e 0x35ec6978884881f 0x22a41fe8857114e)) (q (w 0x229c452822f0642 0x108c38a4321807a 0xf0420881a7088f 0x2e3449784610786) (w 0xe042458da718a6 0x26144ca87bb12de 0x228404789d108a7 0x115e42b889b1062)))) (q (q (q (w 0x108454d8d7b1109 0xe044c2899508c2 0x115c45483fd0916 0x22ac1178513113e) (w 0x229442b88a70642 0xc8601e89d1007a 0x2e6c25c879b18e1 0x16242d285a304b2)) (q (w 0x369c67883bf0f9e 0x227c67088a30cce 0x1c0a1fec03d10ae 0x31c50181dd097e) (w 0x1cc4ae8115025a 0xff444e84a901ee 0x229411788a300aa 0x4b628a803d0642))) (q (q (w 0x1a0c6ae804103f5 0x162438f85a504b2 0x104406b80e90846 0x11841df87cf081a) (w 0x33c42038b8d08ca 0x26144b789951b4e 0x228445186670f76 0xe0442b889b1062)) (q (w 0x229442b848b011e 0x274445585151152 0xc84117889f025a 0x8b46384041807a) (w 0x33c43e7825304b2 0x229442b87bb12de 0x7ee25d8660825b 0x8b6333858906a2))))) (q (q (q (q (w 0x8bc020812d113d 0x10601e89d1007a 0x574096c40f0d71 0x14c4078321823e) (w 0x2452029c85705d2 0xdd427583c9026e 0x263409f82ff1066 0x14c4428a030b0a)) (q (w 0x25ec42b8055011e 0xf4020822f13be 0x180c256873c80a7 0x25ec45180530d8e) (w 0xf4453804113be 0xbfa029c4f70a26 0x28cc116837f03f2 0x16843338c330a2a))) (q (q (w 0xf44bd88a300a6 0x106117804113be 0x35a4501860901a9 0x1cc1bc8bbb0222) (w 0x67c25084a901ee 0x35628783f680a7 0xb04088c0d71b79 0x152c2f1813f8336)) (q (w 0x199c2ac84fd07ee 0xf4117804110ae 0x6fc0cf8d7301aa 0x31a06ac22f0082) (w 0x31e2029c07300a6 0x199c1bf8ae50776 0xa6c3304073837e 0x1cac17f8c710b4e)))) (q (q (q (w 0xafc2b08c13079a 0x6fc333854b0586 0x31e451819f134a 0xf1c5b7872b18e1) (w 0x31c0db83bb0a76 0xe3c33389a500e6 0x6fc0cf88a300a6 0x584178823680e7)) (q (w 0x35c0cd85db110a 0xd342a585f11b72 0x199c2ac84fd187a 0x6fc0cf838f10ae) (w 0x1b7c49b83f70a0e 0x22a44c286651412 0xfda063c857011e 0x35403980c70a22))) (q (q (w 0x15401e88a300a6 0x25ea029c22f0082 0x10406a805300e6 0x10602a803d045e) (w 0x23c0fa80d70bc9 0x199436f822f10ae 0xf6020803d13be 0x1462020c2190741)) (q (w 0x69450e40539b3e 0x23bc47a8055811e 0x3732039c89510fe 0xd8c1a18c6b011e) (w 0x35627f803c818f 0xb0c1a519ed 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(11,58492806812863093263833898130262335502),(22,12282093703),(29,6235720156976914792593),(30,122608432824473),(32,125356406562984),(33,309515236545801054768156917789),(34,76171108290306255799656535),(37,117660227911766),(41,5030636815415275158647191588495407),(42,11142315362309506523183),(43,1121530462466654360),(44,8228094636420488282251),(50,16616688715103144019930474951534026758),(53,118477903405421912725274630),(56,9150639005139001606187),(57,747788932374568527781302255663),(59,1116992773347090489),(61,1089998668676251814),(72,1116998270905163831),(75,106114953085024),(78,100616991932430),(80,139103992979549),(83,117660630597718),(90,65289816489413132611166344),(91,1103480875222524053),(99,411103140822513719838333067756946853199919),(106,1139547609889095833),(118,4722884429816101527578),(130,13208337187767973240879),(132,76472675473257231524511897),(134,4722803382616941142072),(136,10133823526),(144,157783073046542),(145,53330676514872),(148,163425615864559321056148537350),(149,7896048723000072126550),(150,1292591920887226382),(151,16624574905800796888285198),(156,102265051635847),(159,100617260687407),(160,8781713157803979694253),(161,626471110018015262564363714617),(165,121508719665298),(171,127557711364185),(176,108203104088588605979025455),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,139104597016749),(194,14905419600110310195234),(195,92918531571846),(196,95117554827398),(197,99515601338502),(204,194621209362531),(207,136904701452441),(213,8966153550553756844200),(214,10847144907794660253702),(215,9187550532977523704022),(218,8412557571358731853959),(220,1103507265045233832),(223,127005875183751),(224,819750800968704134),(225,1035923583082487942),(226,1035927981128999046),(230,174244512616199321753109441520187360952334),(231,626472622208505629903435448416),(236,1612380482799722566),(240,130857655943341),(243,125358554357905),(247,247610677466957843638193053736),(248,10994736874783114616842),(253,1139540463063752892),(258,837765199746654346),(259,1053944579064430763),(260,1053937981860438154),(261,1053944578930204810),(266,1053941280395296874),(270,623991297609643887158410731534),(276,100615112966278),(278,76473266012298258421334190),(304,117659824955478),(307,9335174027361922982076),(311,14757656497436332810258),(312,11289920813158069854226),(313,1612345298024849446),(315,100617461874835),(321,133605830877331),(323,837769598330101906),(324,1089973376620331187),(325,1089971177462849682),(326,64684505060910222651138134),(327,1139547611231649980),(336,1139544311555612853),(350,57128497300361709953925264),(354,9150404801458388541468),(364,11806492703664504217625),(369,2028399433919380983149711151349784),(370,157236001628185),(380,74960116241692341310070841),(400,481917598876016654),(401,76171514204266811593482412),(402,8412526040113757782044),(405,1000293334364073782189368819741),(406,12281970735),(423,117659086274576),(424,71335294344913888814252206),(437,29922832695026112912244742),(438,14794739153262386675778),(450,76473708734137883092770989),(451,136905507004597),(460,108816532174561988472799270),(464,1026919682631098536),(466,100617059377302),(467,76473745663674071199154376),(470,133606300901577),(472,133605092892873),(482,1139547609687875765),(494,2515288684753397086542147658792966),(504,9187523510829668098262),(507,1121523315976691865),(509,13208337187768711651403),(521,307039356319732912169673048092),(531,1522263958689046546),(532,1522279351851835410),(534,1139544311555875029),(544,921139219441970303187357696050),(547,156546505898354161178027518096747805097990),(553,1427412408481372527556233461825983072474251278),(556,1121521666038071500),(564,1441220608355999797),(574,136905507012789),(579,8633923006042299809964),(583,1139514622124294240),(584,136353804386393),(590,576519582752784426),(591,8412557571359201656999),(593,1026940026482163865),(601,136354006220952),(602,819754099772031030),(625,2434136759790973803798492227059736),(632,120959836307539),(638,16712106215),(639,16980582593),(645,76473745632152722635243720),(647,16242262243),(649,15705358563),(650,16242229475),(651,136355885244595),(662,1094492920508293259),(663,1135024766325276758),(668,1094502817858248858),(675,8781695141208057757735),(682,1621353597059530792),(687,4722884455657577725994),(693,64684283546847403920375894),(700,76473745632148873069265041),(702,8929224051753341321418),(707,1121529911972421813),(711,626468995172747323093038760091),(714,70375254491216),(716,15772475614),(718,1071983720075436198),(719,1639378441399271468),(727,9335174031210213695688),(729,9298230998519359602892),(743,76473745641151674814431437),(766,125356406628497),(767,1892567),(768,157234122432529),(774,136905037242576),(780,1117027414004367540),(782,1135043461982617780),(786,1139516821147566234),(802,18582440459704435528984244091176461033486212819231736527986760),(805,517250467903347457704092858406200857395266),(811,864770297587687439),(817,963849490866233359),(818,3539072),(823,68723839295544),(827,14351864145614343323654),(828,14351864157160289263626),(829,14499438098204019736582),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,3449143),(836,3481903),(837,157783073013774),(838,3547451),(839,20771215915288153484462613428554760226),(841,15369650290),(842,3350793),(844,3481873),(846,3547409),(849,3350805),(851,8929061901823508865193),(852,3514649),(855,9187527993535688491176),(856,3547421),(857,100617059246215),(861,8590319642),(862,2351232),(863,14499591230488700059682),(864,14794739135668052885538),(865,14499591248083033849922),(866,307042076661049923723839471650),(867,139104933011672),(868,2028404386283927211470834052063238),(870,103375628089503363965288518),(872,576524531696156754),(877,2482304),(879,3547439),(880,819734303528853558),(883,2029367053930761338902),(886,3547447),(888,4722803382616873951249),(890,3350841),(891,53330676506653),(892,3947873480190233624590),(893,15973785793),(894,1292596872448065586),(896,13208332681419566800943),(897,8412539555310954938514),(898,1035908187906162790),(900,70374583099439),(904,3547457),(905,3187015),(906,2028448957264014187361744988487686),(907,8590114833),(908,3318099),(909,3318109),(910,14942313105852063088706),(911,15052993570294320398402),(912,1089970077414260850),(913,19194372122),(916,6715263431551872589871),(918,3383631),(919,1508763056686776390),(920,22481682446),(921,3514703),(923,3187027),(925,1116972981198831736),(927,3514711),(928,1544798451580813394),(929,576493741612089370),(931,74962108737782171311931592),(933,9335151509913206218925),(935,307039356319737415769300418588),(937,1053922586415644778),(938,136355885326525),(942,1139539913509281979),(945,1544791853705740358),(948,35063091988392191936053318),(949,1135041812513890484),(950,3481959),(951,1396163716999209010),(957,2973999),(959,3481963),(964,9187550532425552830630),(965,1026919683100868776),(966,3383667),(967,35063091961341453690814502),(968,287236849716500806075570077743),(970,1544798451580682290),(973,136903694917813),(975,11806492703664504242205),(977,38690090862204860565749816),(978,2454431560583041301546289728946210),(979,1053937981860438171),(980,8633918497494601515146),(982,563016481593065532),(983,576529479565672540),(985,8590467132),(986,576493191252230170),(987,8486502191785355919560),(988,139104530301141),(989,3473536),(990,1950159247119671310),(991,1053958323832209555),(995,2629760),(996,76473229087283261457367185),(1012,810742502202212376),(1013,38689869460746877603864623),(1027,13208990271837423026246),(1028,9187302805307378639001),(1032,1062978719642370187),(1043,19193348113),(1045,819735405792378934),(1047,139104933011688),(1049,864771402066083904),(1051,963869287847886934),(1056,282270278373146871828672757766),(1058,133605831188693),(1060,133605831123122),(1062,40686628061198),(1064,1135006073687965820),(1066,56221470655531992004116509),(1070,8412526040113757683728),(1073,846779544618852499),(1074,123623216985055448724119566),(1077,139100771688602),(1133,1035926881885814886),(1141,211692274780913678),(1152,133605160050886),(1153,125359158403281),(1154,3383583),(1156,103916131229862),(1157,9335115473417257050290),(1158,9335174031210750664882),(1159,770207355635097614),(1160,102816283074587),(1161,3449209),(1163,4722911482203211309112),(1164,1094503917638443206),(1165,71335294353921087464898728),(1166,3383599),(1167,38690238350584107707596829),(1168,38690090862204860297248824),(1169,2892063),(1170,3383424),(1171,576491542320398358),(1172,576527280542253112),(1174,70375254458448),(1175,4722884455657577693222),(1177,176474770718758),(1179,3547423),(1180,1058448728514674830),(1181,1360143716006092842),(1183,3506304),(1184,4722659249833927589905),(1185,139103993397456),(1186,12282380311),(1187,1089975025887764626),(1188,1360145915297783822),(1189,1094477525801844870),(1190,11437526296992653131814),(1191,1892574),(1192,14020088512500382261301),(1193,157233853964302),(1194,9335151511013455913098),(1195,9335174022961124778137),(1196,9187523452546893447197),(1197,8781695141208057634991),(1198,136904768675993),(1199,1139547611231568050),(1200,1139541563380875466),(1201,70375254458385),(1202,136905573990601),(1203,963850593868234838),(1204,3514721),(1205,8929066404872709161106),(1206,1445725855640420432),(1207,3481935),(1208,2744623),(1209,999917878962176135),(1210,3416379),(1211,2580767),(1212,105565599572026),(1213,16913006721),(1214,86322065752122),(1215,157236001693713),(1218,3440768),(1219,4722659249833927557134),(1220,3383607),(1221,1445686270402904086),(1222,139103187722413),(1223,2810167),(1224,1292563883072208918),(1225,16980418780),(1226,3449175),(1227,2810143),(1228,396364600662245398),(1229,3383639),(1230,391843957598208026),(1231,1292563332980850710),(1232,2028404386284037923464322595741730),(1233,9150548936445525671993),(1234,139103523545288),(1235,1117010367546597430),(1236,576514084456439830),(1237,3416445),(1238,3514655),(1239,136905573982361),(1240,1121529912374952103),(1241,1116998272918749241),(1243,7896075762185391259694),(1244,14315123807345938333762),(1245,16980418748),(1246,103366643761291),(1247,106115422896301),(1248,1139516821147631770),(1249,103366643826827),(1250,9150404794861318774800),(1251,999917878961684627),(1253,1139547611231699122),(1254,1585388573460013136),(1255,4722803382616404344846),(1257,1135044010932404326),(1258,1049431081818857606),(1259,2744607),(1260,396364600662237198),(1261,1121524414682021974),(1262,1139547057717362845),(1263,16644571265),(1264,136351656714294),(1265,123623216985055448723996682),(1266,1044962120432017583),(1267,1040432130981970062),(1268,8781492448434473517195),(1269,157236001693743),(1271,783706608773414958),(1272,1053905541636317280),(1274,136354877939814),(1275,10552654602933063311407),(1276,25841073569806),(1277,1035930179346415643),(1278,8590114830),(1279,869297544702107818),(1280,2040037),(1281,102816619372691),(1282,9335110969269685993673),(1283,15772475607),(1284,3449203),(1285,1026938926702100680),(1286,15200693644016407478328),(1288,16616688732438838669006218255830958086),(1289,14942159963120948363279),(1290,2170465435547780508135207559380998),(1292,113643749955256794804297784),(1293,3416435),(1296,9150639008432972570679),(1298,13651153631026661179442),(1299,71939720181062681064751242),(1300,824256598142697606),(1301,1116976274834137143),(1302,9150422825756194070571),(1303,12282380423),(1304,1441222257623441463),(1306,8929070911221921120426),(1307,139104597278781),(1308,792358097817877920941605396536),(1309,139104597401820),(1310,9335079444071958790344),(1311,1117027414004408500),(1312,1139539913643598028),(1313,999920077649698963),(1314,139104060407989),(1315,11585073225236054728730),(1316,3416427),(1317,1103514963975757970),(1319,35063092006408789468790858),(1320,4722848401019082522671),(1321,129757875929289),(1323,108208048433055081740124230),(1324,1139544860908855483),(1325,819754099771842614),(1326,133605092835482),(1327,3449191),(1328,1364623126042066970),(1329,999917328870465671),(1330,68916963067816319242567830),(1332,1053964373361049804),(1333,1026940026280837319),(1334,113643749955257344492765209),(1335,8634112159971199967296),(1336,136903694131305),(1337,1090000867967975594),(1338,16711876777),(1339,233649375363086),(1340,123617277192009961460531234),(1341,2028456387322249135360833805762570),(1343,1094477526070542490),(1344,11207565334),(1345,136354006221005),(1346,9039899997201130422428),(1347,53330676473881),(1348,119311374540934),(1349,1094496769738989718),(1350,1139539913240846490),(1351,68916963040788673358667911),(1352,9335142501614372888763),(1353,999917328870744214),(1354,1441222253865263145),(1355,122059885224090),(1356,157236001456153),(1357,1094498968359362743),(1359,563016481593032760),(1360,70375254491224),(1361,1071983718934585510),(1362,1099011915513651410),(1363,252231819058135054),(1364,1441220604597829661),(1365,1585320401054597185),(1366,7505387856700126030729720984199195),(1367,106115489833113),(1368,175929981149209),(1369,134702725243050),(1371,576514084523163665),(1372,157234122432534),(1373,436896997308579865),(1374,14020966716625669070901),(1375,1099011914909311159),(1376,1035928531555958952),(1377,1071985919098437771),(1378,1585337445699559497),(1379,1071983720075288745),(1380,194069171617862),(1381,4722803380417381089350),(1382,576509136654090262),(1383,106115422724249),(1384,139101174210713),(1385,396364600662482970),(1386,576509136654090295),(1387,3408000),(1388,8389140539),(1389,157236001693722),(1390,139101174235293),(1391,576529478290440221),(1392,1914089222441812010),(1393,136904701575337),(1395,1121529913046130869),(1396,73451025250241279394758856),(1397,8781695141208057888968),(1398,136905574113496),(1399,1139547611231781084),(1400,9335174031210750705864),(1401,8412557571358597644445),(1402,1121529911972389045),(1403,1103484725191131290),(1404,9298276039463033012434),(1405,4464634540575601393744),(1406,891425031574011810672575840326),(1407,1540347076943732806),(1408,8389140509),(1409,4722803382616404344849),(1410,1925342),(1411,43985162944529),(1412,842273747780214938),(1413,999914579554689163),(1415,8590467128),(1416,12507189738243388162054),(1417,810743601982406702),(1418,1071984270166769703),(1419,9187577554025263325362),(1420,1139540462862344379),(1421,12282380457),(1422,14351864159359312551942),(1423,8590147606),(1424,70373106745400),(1425,12281339927),(1426,13318846477486608433158),(1427,576493741612023834),(1428,9187451429043353919642),(1429,1630361895557636173),(1430,1949911),(1431,1135041812513849533),(1432,157788039290905),(1434,122060556288027),(1435,134702725243034),(1437,1058452027854921882),(1438,139103993299125),(1439,9335169527061367455956),(1440,544757697290793403921059741836),(1441,100957333674372041076719688),(1442,1139540462862344349),(1443,111838108835827811588161620),(1444,931039717589282765552942252104),(1445,12282347648),(1446,8412715207792929251482),(1447,9335169527061367455961),(1448,1071983720075436230),(1449,127008761372873),(1450,117660630130774),(1451,8634076146573316931722),(1452,3800421136335905349646),(1453,130857723044039),(1454,68915671624569631903293579),(1455,15772434637),(1456,1121521666105204940),(1458,73148646162831639058219212),(1459,8191327264457341984921),(1460,70374583099406),(1461,183624683593798),(1462,1012735900393173226457181380626),(1463,139104932921525),(1464,68915893012521213693763723),(1465,14020088512500852293692),(1466,1139539913106366621),(1467,133603213631654),(1468,1139539913844850889),(1469,871585959133831136442225270871),(1471,125359158263965),(1472,8560329705972183711912),(1473,71939646596776408078729384),(1475,123314123386407213708361757),(1477,1135044011537268916),(1479,1139516821147631786),(1481,16711999704),(1482,119311374540951),(1483,8781695141208057913558),(1484,136905506881717),(1485,1121521666105114777),(1486,13208413748962376736809),(1487,8781695141206177472534),(1488,73450582312183234219262006),(1489,157236001693710),(1490,139104597278893),(1491,73450877464594764864536748),(1492,139101174456480),(1493,1121529913046376658),(1494,8412715211641354518682),(1495,851282596369686674),(1496,12987084355170791514192),(1497,13355924648406880313355),(1498,1139547061408727245),(1501,139104932790453),(1502,106115020071065),(1503,1089988771796639923),(1504,76473745668182069678473425),(1505,252231819058159630),(1506,1139544311153000629),(1507,1139544312226742453),(1508,116009685147786),(1509,157233317101585),(1510,166037731794958),(1511,25841073569809),(1513,8929264565456209346729),(1514,1058448728716075162),(1515,129757875871910),(1516,114852675792881974466011165),(1517,15089733922307694616582),(1518,2089335797133173826439968242941962),(1519,1639378441399312428),(1520,102816485294234),(1521,8006855301971831169081),(1522,4722848401019082498074),(1523,133605831155925),(1524,73450914551760238665187532),(1525,1139544860908757171),(1526,1094478076094881962),(1528,28723388481),(1529,7121294492848293650486),(1530,1071985919098724522),(1531,1121529913046163637),(1532,7121294495598012334134),(1533,576514084455981070),(1534,75263159357832243644145800),(1535,9335079444071958773914),(1536,1071983720075411495),(1538,166033168457775),(1539,1693423836756484184),(1540,1103514961828012178),(1541,238047421874190),(1542,114912589840528),(1543,1135012671898673308),(1544,999920075032182923),(1545,98416425255046),(1546,8966135548799832473746),(1547,8486502191235264069766),(1548,133605831139506),(1549,133605831139509),(1550,16616688737389691836617105506075492358),(1551,8966135551548611543186),(1552,127005875363990),(1553,64684099083895969310842941),(1554,8781438389294415822982),(1555,71939609680754869359984774),(1556,1360145915297783846),(1557,73147133372170714242826386),(1559,8590147601),(1560,8523422700980582056135),(1562,13651113095330943262802),(1563,1876088),(1564,1878064824006098994),(1565,70371898638374),(1567,1139540460714762419),(1568,136905574138083),(1569,599230082293228958457462407307),(1570,15975704559553589141546),(1571,1035927976296177703),(1572,1121527164602957990),(1573,21270183481367067735327128900281384994),(1574,846779545893945483),(1575,1121527164938354889),(1577,1504258906229702670),(1578,8590319638),(1579,1540279456911474743),(1580,702630267789516861),(1581,85768349900827),(1582,12987084357369814777885),(1583,129207784300717),(1584,391843957598208014),(1585,134156727894231),(1586,12322825909438941159438),(1587,69521647185412536411717800),(1588,8412584591307698462866),(1589,837768498281513018),(1590,76473487157030168680571050),(1591,9335169527061367193780),(1592,864790096045736000),(1593,824256600088977543),(1594,626466575550026989830371754123),(1595,102816283992218),(1596,8781690634858845749382),(1597,8966189605742276296870),(1598,1035945574924869696),(1600,102815948423322),(1601,102816082665626),(1602,1053964372689502346),(1605,139104597434556),(1606,1958115),(1607,1139547611231781052),(1608,8486321992267675230262),(1609,106115422920864),(1610,8781708649256550097071),(1611,1139540463399272636),(1612,9777224747619054845986),(1613,14295900304),(1614,891425031574011810672575963208),(1616,1139544861982884040),(1617,34760565381055563587575855),(1618,914332989407846546),(1619,1139547610761617589),(1620,53332488683585),(1621,16712106153),(1622,226507985788984),(1623,15368659031),(1624,12684623937),(1626,139104597401788),(1627,1139544861781491921),(1629,999920077649698973),(1630,1139544860908757149),(1631,13355929156955920621615),(1633,1071984270166999209),(1634,139104060145757),(1635,16913465473),(1636,134702456807590),(1637,1089987120784113843),(1639,8597218688323234226386),(1640,1053925882802675799),(1641,1089954680358510679),(1642,1089973376687440038),(1643,15772401839),(1644,118761685827734),(1645,4722803382616403951633),(1646,15503966383),(1647,122056126210131),(1649,106115087368246),(1650,130857655967914),(1652,869294795721416758),(1653,7969808679346547925128),(1654,19193520154),(1655,9335156008563756302517),(1656,12322888965331752443921),(1657,119311374590104),(1658,9298276039463032750258),(1659,13208386729564038815782),(1660,1134986279256858705),(1661,702640713217220636),(1664,599232499111751435999570624679),(1665,1135033558256771143),(1666,16711819465),(1667,71939794188743396533059756),(1669,8929296117045168758982),(1671,1121523862846480534),(1672,4827778040735130712100415426609286),(1673,1116991675178483832),(1674,9298249001915302977622),(1675,8781713157805590683803),(1677,7121294495596602917008),(1678,995384038738034832),(1679,8228225254555254980759),(1680,846779546229465235),(1682,70729281732942006387622062),(1685,9335169527058145902765),(1688,1135043461781430389),(1689,76171477310752275358351477),(1690,124806650757288),(1691,8412557571359201657000),(1692,68915413320611904489603206),(1693,1135041812513841332),(1694,9150404784419448447030),(1695,1094496769738989703),(1696,15089733908563463725062),(1697,122607761014838),(1698,999920077112828061),(1699,4746648406249975715556685142917288),(1701,1932092074401251350),(1702,102816283967627),(1703,1058467972317143179),(1704,114857140314786375599358012),(1706,1090000867967713355),(1707,8412584595156257628305),(1708,102816619511955),(1709,133603213631623),(1710,8412557571358731862166),(1711,9335169510015715664027),(1713,8781474434036232470663),(1715,127005875388591),(1718,1135044011536842921),(1719,11437499272096421175318),(1720,1139513522210095258),(1721,122608969900166),(1722,133605092581515),(1723,1139536064279019708),(1724,6752256017036995592327),(1726,287236849716500806075570118703),(1728,139103993348266),(1729,1139544861982597307),(1730,9187519004478308466856),(1731,117659959230487),(1732,8633913996085943459883),(1733,66526963794000),(1734,98967590600800),(1735,66526963761232),(1736,963872585039691799),(1738,93695994235173915207327791),(1739,139101174407328),(1740,463901001343221774),(1741,360328655274328078),(1742,1630433370859986986),(1743,9150620988537844391975),(1744,127558852821158),(1745,1094500068206264470),(1746,183623408468015),(1747,1504258906229653551),(1748,1396163716999208998),(1749,1139544311555645621),(1753,968367938397724810),(1754,134703060787329),(1756,134702725259445),(1758,3154427926),(1760,19193520150),(1761,576493741612089373),(1764,14966063190),(1765,122601989398551),(1766,91282533493058972573622286),(1767,70376864882743),(1768,122408351372412926619615298),(1769,123315045737123898500644930),(1770,846779546430816403),(1771,123617129618052973334986786),(1773,20267261990),(1774,960671696029278924051612762146),(1775,1094496770007195795),(1777,7895909093815544946774),(1778,2176941003770584809486),(1779,7302553929377092452838849038843942),(1781,10134487054),(1782,963856087936098331),(1783,117659825201238),(1784,70375254491153),(1785,64683287310063136517308433),(1786,7896075762190894997590),(1787,1818799),(1788,238047421841422),(1789,2213875024314650247182),(1792,102815948292142),(1794,1121523865866567833),(1795,1121521665232412825),(1797,1414163272303001629),(1799,117660696887312),(1800,166033436925999),(1801,11437526291494759424041),(1802,767614100285683728870908674075),(1803,576517380843626510),(1805,25841342005262),(1806,110025605586145804856688682),(1807,3154460694),(1809,19949415999091713996111887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c1a38257018d 0x1b82063c6650dbe 0x122c49681f59746 0x23c332893700a6) (w 0x8be27b804a80a7 0x14e063816900a6 0x28d414f84bd0cbd 0x8cc0ef8625171e)) (q (w 0x1b7c0298335011e 0x4c01e80d50cca 0x233c3f58dc880a7 0x356468887511a6) (w 0x1b9a029c01300a6 0x13dc46342f181d6 0x367c04789f901d6 0xf433884ff13c2))) (q (q (w 0x1b9a029c0530026 0x6940f482691b96 0x23c6e589f885ff 0x14c4678875034a) (w 0x365447640538026 0x8ba1a6c89310fa 0x69415b822f81d6 0x13dc229804a86ff)) (q (w 0x20a44388881011e 0x35ba1bfc37f10ee 0xdfc448887b045e 0x1a1c36f8073069a) (w 0x3652117c9850cca 0x234c467888b0d0e 0x8be117898510ea 0x14ba1a6c3471a55)))) (q (q (q (w 0x9a427b82b901d6 0x1c04297437f9126 0x1424299854f12ba 0x297c34381a506fe) (w 0x734297438f930a 0x21c443e808f09ee 0x1cc30f838f1052 0x206a0e6c6650dbe)) (q (w 0x2944186831f155e 0x23b447788f304d2 0xdfa1c7c89110f6 0x14ba1bfc9850d0e) (w 0xdfc3f583bb89ee 0x23c11b437f834a 0xa4c1368bdd07fb 0x15ec2ed85970786))) (q (q (w 0x7a428485f30aee 0x21c443e88811106 0x28241bf886d10ee 0x1b7c56b8a49130a) (w 0x73411780730cca 0x1ce33286df071e 0x73627b87091185 0x2cbc0c9829f090d)) (q (w 0x18f431c84ab0ed6 0x69467b81cc845f 0x350a1bfc98514be 0x21f428485310702) (w 0xdfe4c28a5f06fe 0x21ec27b87091181 0x13dc462437f86fe 0x23bc4c28a5f020a))))) (q (q (q (q (w 0x8bc2a7837f10fe 0x73443e41058026 0xdfe0478e16839b 0x97c18689bf090d) (w 0x17cc27085db0c9e 0xdfc44088831016 0x24943d581050a12 0x2b3c0e689851412)) (q (w 0x4c01e805300e6 0xd8c02288c0839b 0x1384327830d09ee 0x23c4479881b0be6) (w 0x199c49287ab039a 0x14c0398acf020a 0x2b520e6c03d0026 0x13dc462848b0702))) (q (q (w 0x73443f88fb11de 0x4c01e8073020a 0x1ce00980d500a6 0x9a427b82f10a5d) (w 0x220c0d2889903d2 0x13dc4f588c881ab 0x153c2998771126e 0x69428480d5045e)) (q (w 0x220c47988fd11f2 0x376a06accc70cda 0x153c29987710dbe 0x142417f888b045e) (w 0x21d446988cf034a 0x1cc66380d511a2 0x12a029c01300a6 0x1ce43e84f70e12)))) (q (q (q (w 0x203427b88550095 0xf40398ad11c22 0x1ce00986650dbe 0x14ba06ac11f02b9) (w 0x41643e84f70e12 0x23c27b8ba30a5d 0x1cc33289370026 0x734708886c839b)) (q (w 0x4c33286df020a 0x2f34312410580e6 0x8be08c815c839b 0x199436f8937039a) (w 0x414009803d011e 0x14940ed800685e3 0x8d40cd854518f2 0x13dc198832f0cce))) (q (q (w 0xf40098363011e 0x1f4c6f988c885ff 0x5a402284f706ff 0xf4567866705fe) (w 0x41417886650dbe 0x8da178c0530a1e 0x372c62a42ff9802 0xbc600982f110ea)) (q (w 0xe3e47c84ff11ed 0x2ef41a48d2b000d 0x292c51b8dfa881f 0x4e441084d3023e) (w 0x145da83cf081e 0x31e42ae89a50006 0x4bc0cd85450b3a 0x9a427b804b01d6)))))) (q (q (q (q (q (w 0x225c4738a2d011e 0x4c33384ff1102 0xbc4338866d071e 0x4be01e850f00a6) (w 0x23ea09cc3f7198d 0x19c409c812f09fe 0xbc4029850f007a 0x23c08f8de4825f)) (q (w 0x7a456888151b96 0x222c09c88d304d2 0xf409788d110ea 0xbc4029850f0026) (w 0x2c642e58542825f 0x73420384bd06f6 0x27dc35c868912de 0x1f8420a84f7118e))) (q (q (w 0x2ea40b4808f09fe 0x4c33386710272 0x143c029812f05e2 0x158402041cd807a) (w 0x13dc4ab83f1146a 0x2e0a1e7c335119a 0xf3c0e782570b96 0x4e42878667066a)) (q (w 0x14c178812f039a 0x363a029c03d0a1e 0x12c4fb848b03ea 0x23c332893709ee) (w 0x4c27f80c702d2 0x35441040c7807a 0x8dc36e89ad15a2 0x225c47b8a2d011e)))) (q (q (q (w 0x27d433889e1034a 0x4c01e84ff018e 0x4be1288d34818f 0x4e61a383431a69) (w 0x73e1b181cd84ae 0x7d633381db1985 0xd8c1a383431a25 0x7d60e781f509fe)) (q (w 0x1ae41bd868905fd 0x105408f815d160e 0x225c4108a2d0fc2 0x4c04786710cce) (w 0x1904338838f09fe 0x486090815c85e3 0x208451682ff823e 0xf3e009808f112e))) (q (q (w 0x2e6c09c84eb051d 0xf3c41786c70ac2 0x5940b482f10a46 0x1cc338838f03ea) (w 0x1904029803d018e 0x9443c5848680e7 0x9445d380c784ae 0x7d619a89bb0273)) (q (w 0x1ce01e805300e6 0xbc614d82a30bd1 0x94442886071882 0x2c521e7c36304ae) (w 0x1a2468182370ab2 0xdec27b86b90096 0x23c08f8b0702ba 0x5a441187e319f2))))) (q (q (q (q (w 0x23e40f483cf02ca 0x4143368cc71132 0x14c009803d0cce 0x107c2d9410580e6) (w 0xfc61b983770a4a 0xccc5de80c704b6 0xcbc09c43f78cce 0x1bc40074139832e)) (q (w 0x2c27b84e112ce 0x2fe4192800d000e 0xd8c12b825b0272 0xfdc1288a01079e) (w 0xfc43c5400f807a 0x95c12d8d3519ea 0x19b400743f78cce 0x94409c83f7079e))) (q (q (w 0xfc4063400f807a 0x3c0b4813906c2 0x1cc029803d0cce 0x47c37c400f820a) (w 0x2041b18815061a 0x96c6c687d5177a 0x1ce445825704a2 0x2054082c08f05fd)) (q (w 0x222c03981e902ca 0x3c4688013007a 0x324c128809680e7 0x4e6039800f007a) (w 0xf403981f500a5 0x14c0228dc880a7 0x199c00780730272 0x7a46228664801f)))) (q (q (q (w 0x344c10a8c6b0ce2 0xc346cb84ff04ae 0x2ada029c363068e 0x230c40e848b023e) (w 0x13dc44988f70fba 0x1c0a039c8f70ce2 0xc844104139801a 0x1cc04e8671112e)) (q (w 0x5a40478ad109fe 0xf4009800f00a6 0x1ce33383f080a7 0xaf404ec19b0221) (w 0x4e400983611212 0x944029825b00e6 0x44601e800f04ae 0x252408f825f14c1))) (q (q (w 0x2264411880903d2 0x19c43368cc7071e 0x4441b1808f1696 0x95c0398139177a) (w 0x3c009825b04a2 0x121a029c053007a 0x26ec12880c704ea 0x349409c40c7866a)) (q (w 0x1cc12882571a6e 0xf4007825b018e 0x180440a405380a6 0x2ef462d407382ca) (w 0x88412b86f91b1a 0x4b40398363061a 0x31e12d87d50102 0x94412b8d471b19))))))) (q (q (q (q (q (q (w 0xf400980c71116 0x14c00788d1119a 0x14e2938350801f 0x331c44184fd0439) (w 0x73c11640c78cda 0x2e0438241118b42 0x385c003800d0016 0xd4433685270b96)) (q (w 0x2ef45f98d3510a2 0x73e12b82210026 0xeec5fd8b690f95 0x444009825b011e) (w 0x12a0fac03d001e 0x331c67c89af018e 0xd4c15181f50cda 0x4c12d808f039e))) (q (q (w 0xd8c00781110442 0x268411a40c7807a 0x1a24088c2f705ea 0x209c35a86b912ea) (w 0x1f545de8815023e 0x22c443a888b1b1a 0x23c06388cb1072 0xc34009825b04ae)) (q (w 0x31e01e83630442 0x294c00181c11545 0x182c2c68515040a 0x197469a84bb134a) (w 0xd8412b82510cc2 0x168411685230cce 0x4c0b487288383 0x31c27b803d0096)))) (q (q (q (w 0xdc1488c98839f 0x84400a81cb0736 0x26c119823510a2 0x1a2412b82510132) (w 0x57458386b90d32 0x1f8c67c8823023e 0x19b444c884f11d2 0x3c08081c1039e)) (q (w 0x31c0b4808f02ca 0x44200ac03d0026 0x232c0e088d7063e 0x222c43a88b11072) (w 0x1ae44ba8689102a 0x1f54039811f0d6a 0x23c00a888b102a 0x3c063816502d2))) (q (q (w 0x256200ac03d0026 0x363419288510b96 0x2b3c186832f1236 0x95c12884ff1402) (w 0x7c0548064806f 0x5740af8099033a 0x1b7c49b869d046a 0x19b420a85030ec2)) (q (w 0x22f445d829109c2 0x21cc3e98835115e 0x11441b88131192 0x13fc27b803706c6) (w 0x95c128808f0cce 0x242a01bcacf04b6 0x19744dd891b053e 0x95c12883350b42))))) (q (q (q (q (w 0x19601e800f002a 0x20dc5d1892316f5 0xcbc5fc8d8d09ee 0xdfc45d4073998e) (w 0xd8c0228cc709ee 0x2b3c01b806500e6 0x95c128808f0cce 0x4c007801504b6)) (q (w 0x13240f04015807a 0x14c3c540379676 0x14e14d82211a6a 0xafa032c6db046d) (w 0x14c039c2c1013a 0x14e00780150026 0xafc51780ef02f5 0x35e4609409b8582))) (q (q (w 0x243c15f409d8586 0x12ec14f858d0582 0x8b4330865d1a6a 0x94400986670b42) (w 0x540398012818f 0x18f466386648223 0x8cc0ef88110b96 0x57c35c89370d12)) (q (w 0x27406b810b011e 0x2d7a04ec1690586 0x18ec5cd810b8a2a 0x37b444441c189fa) (w 0xa7c13c81c08397 0x72a0e0ca010f16 0x26b44b4815d16f6 0x72c36e82348397)))) (q (q (q (w 0xc7c6e141cb811e 0x72c44588d7102a 0x2740cd81c1198e 0x944063811104be) (w 0xd8c0b4808f155e 0xf4007801500a6 0x2b02029c4f70026 0x2cb4575858b05f6)) (q (w 0x34d41b985250a4e 0x199c19783310272 0x66c6de89ee813b 0xafc51789c301ae) (w 0x26ec02240c78582 0x9d43338d37106e 0xd8c59680c7006e 0x199c0298a03013a))) (q (q (w 0x95c01e8015001e 0x142465f400f807a 0xde1a58c70802b 0x6dc2b0882f19a9) (w 0x1161d08b8e807b 0x23fa029c7d910b9 0x232204ec8030936 0x2322063c4f71bc6)) (q (w 0x1f4a088c803091a 0x2ddc5c541c19796 0x72e0c781d303b6 0x335201ac0350205) (w 0x30dc3c541039212 0x7d61c089d8839f 0x341a102c1930699 0x305a108c5b50b42)))))) (q (q (q (q (q (w 0x87616184810066 0x1202116cbe715f1 0xdd425b42bd8a82 0xbfe14082c085f7) (w 0x1f7a190c34516e1 0x7a447c4325882a 0x63c5e9434d9132 0x28041288c6686a3)) (q (w 0xe6e13a8d2486ff 0x34e21ddc18f1ad9 0x28321e7c00b000e 0x127c16143f1924a) (w 0xfde19a89bb0582 0x2a22207c00d1451 0x9da229c03108e2 0xcc0e1427781de))) (q (q (w 0x2b046808cd48067 0x2cf42d08d1688af 0x127e66888c288e3 0x12863f7848d1111) (w 0x12de3f2848d1025 0x2da25cc0810fc1 0x13dc69f40b7854a 0x13ee2928538897f)) (q (w 0x256a286c5b7158d 0x13fc10245198b7e 0x14be2dd8ae8840b 0x1aba29cc0bf1a41) (w 0x13fc1dd453b8aca 0x14f60c98d2a8777 0x248228fc51f0d89 0x5dc50845578ce2)))) (q (q (q (w 0x15a6336891e82ef 0x2b122b9c4c3060d 0x19cc51845858ce2 0xf60c7803c8b3b) (w 0x163a2d9c6731b9d 0x1054629458f8b4e 0x112c1ba8b568bc7 0xe822f2cc850872)) (q (w 0x1e2c022421f843e 0x197c5da8cee808b 0x822300c197134a 0x332c10e46098432) (w 0x23c4ec421d8582 0x186e06f8ab88c2f 0x344a329c96f18a5 0x1c8233ec331065e))) (q (q (w 0x363234cc331065e 0x2c207469b8682 0xcbc0e581cf000e 0x72e1108a010c3e) (w 0x5fa060c0c11909 0x122c445440f84fe 0x413746a59112 0x1aae6fb801284df)) (q (w 0x16f42c546af865a 0x1b2e12580128d8b 0x1b5646b848b1191 0x115a372c2fd09a1) (w 0x235a378ccd503a6 0x63c353409d813a 0x1be621884cc8d4f 0x3702381c31f1c15))))) (q (q (q (q (w 0x2c6c560470581ae 0x344c2458d8c8e13 0x1a9444b470d906e 0xafc11c83028d4b) (w 0xcf463a47259a6e 0x7f46a64727860e 0x1c9c0fb8c748e53 0x3de07b856a8e4f)) (q (w 0x29a2b5c93306b9 0x1cae241848b08f6 0x1cd62de82011585 0x208239ec4ef099d) (w 0xb7c1af474589de 0x360410d853c8ebf 0x360467a47eb8422 0x6040be818b02fe))) (q (q (w 0x204612687de9013 0x206649287071471 0x86e6c0821b0421 0x44a412c29f17d5) (w 0x104a41dc3ab075e 0x54454441386d2 0x5645388a5110a 0x31606180c50bdd)) (q (w 0x111a227c44f0f6d 0xac5134447884a 0x2409b8c42907b 0x21761e484cc90ab) (w 0x217e1ba83e90af9 0x221e29285270ba1 0xf261e4813709a1 0x29a2219c4331485)))) (q (q (q (w 0x14243b4485d90ba 0xe8612883a09113 0x2e5a459cc311201 0x74c6d048b78ab2) (w 0x238e6c285591173 0x34a23bc3a908ed 0x24443748e58176 0x22946cc886e91eb)) (q (w 0x1fc3e14907811e 0x243e03f87e29217 0x336a032c1a500c9 0xf9c0f04915882a) (w 0x247e1c58a8e9237 0x24866c686711a25 0x2342495c25704a2 0x4c0f480710ce2))) (q (q (w 0x1dc1af493185d2 0x2294032886e9267 0x7cc3c54935811e 0x1054581493d84fa) (w 0xc1c49e830492b3 0x16fc0d98788927b 0x112e225844e8367 0x3702227c5b51235)) (q (w 0x16fe0d280dd1322 0x325a1d0c2570741 0x35723c4c9bb0b42 0xac6b1491b874a) (w 0x19b427f88fc92b7 0x260e06f89989303 0x11821d3c993074d 0x9e40e747638ec6)))))))) (q (q (q (q (q (q (q (w 0x180c4b283a6839f 0xe04397840892cb 0x26464cb84668e5f 0x26864608c6110f5) (w 0x29241798643197d 0x7a44a486d712ea 0xcbc29c46438a12 0xafc0da80fd001a)) (q (w 0xeec5008d370582 0x1fc0af400d84a2 0x270e4918502936b 0x272624a84990e3d) (w 0x1c9a4e8ccc90c75 0x13dc23d4727826e 0x27b606c868293d7 0x10146e9804f0d05))) (q (q (w 0x1f470d49ef8a06 0x27de66484fc93e7 0x1c5621f80b10e29 0x13400f81c91839) (w 0x57411a82330152 0xa5c49b86df02be 0x28363078aec803f 0xd72112c2250c19)) (q (w 0x7e388835f003e 0x41c06881e70145 0xee01d8720820f 0x1ed2507c3ef14e5) (w 0x260447d4a1183d2 0x8840fd49818ce2 0x7ee33385a903c2 0x3022d4c0d71331)))) (q (q (q (w 0x17cc53640c1826a 0x285e27e89de9333 0x1594638824108ad 0x1844333860d0ba2) (w 0x4c32b894888af 0x240c53a8c710482 0x1984451845703ce 0x25ec32e860f0c22)) (q (w 0x99a50ec88513be 0xb4c28f42679146 0x54164c7f10592 0x229c009800f1946) (w 0xf44227820d0482 0x22942b2837918e2 0x99c30685d1189e 0x228c320866710de))) (q (q (w 0x184433088a91062 0x277c4bd865d0c1e 0x33c444e42d3910a 0x229436e873309ee) (w 0x143c4538543143a 0xecc0f387cf0752 0x31c412080130c1e 0x1844330890314ea)) (q (w 0x19741698457192e 0x227c451897b13be 0x29d463881fb0cce 0x228c16984571206) (w 0x19844ef865d0c22 0x195c20242d392f6 0x9040f08013077e 0x29d450e8c71114e))))) (q (q (q (q (w 0x79c48186df0e66 0x115c3c187810816 0x323c451866705a6 0x197430786110cc2) (w 0x26920f0c9df12f6 0x19844518667189e 0x21aa169c9df12f6 0x240c53a8c71097a)) (q (w 0x198445181e105a6 0x277c4bd865d0c22 0x328c1648d7c83c3 0x4c00788a7110a) (w 0x864120844f146a 0xde463883d1041a 0x174462788a50aca 0x78443782670c1a))) (q (q (w 0x22a42f886110c1e 0x199c647865d0cc2 0x228c4bd864113be 0x240c31d41e19062) (w 0xb261518267948a 0x11b42a580dd120d 0x18f468287f10962 0x91c3078013001e)) (q (w 0x199c2b28bc103a6 0x21bc451897b13be 0xea611081e085a7 0x3414161800f1a3d) (w 0x29d40e982470c1e 0x31c42b282d31782 0x25ec4ef82c90752 0x2912164c1e11146)))) (q (q (q (w 0x8842b28c71134a 0x78416485d1189e 0x25ec4ef86671146 0x25ec4668ca083c3) (w 0x78433a8667189e 0x88464b42c993be 0x159416486111b1a 0x277c33385d1189e)) (q (w 0x78433a88cd12f6 0x18f468284b08593 0xb4e2b28247001e 0x37c4bc81e91c35) (w 0x234425e87f510d6 0x7ec3308013001e 0x1f5403f82210482 0x78433a88bb12f6))) (q (q (w 0xea620e857883f7 0x25ec4ef8db504cd 0xb240f08675119a 0x2f8c2df88ce84cf) (w 0x11b4161854b10ea 0x18f416987f508de 0x91c3078013001e 0x199c2b28bc103a6)) (q (w 0x7ea169c675119a 0x233430781e709ee 0x25ec16482d31b1a 0x78433a826713be) (w 0x7ec110865c83f7 0xb2413382d31b1a 0x25ec4ef81e10cea 0x29d45dd8d8c83c3)))))) (q (q (q (q (q (w 0x47c4ce41fb9736 0x316c4c1426784d2 0xf141c0834b12f2 0x13f402b88cf0cbe) (w 0x18ec2418b611176 0x16ac0fd87f51b6a 0x25ec0f085270b5a 0x7d445d42c993be)) (q (w 0x129446780810906 0x1514009863d0faa 0x91c12c83790a1e 0x32ac307860303a6) (w 0x199c1648d8d0aca 0x16ac0fd87f50b42 0x25ec0f085270b5a 0x47c55d41fb93be))) (q (q (w 0xd2c442880f18fa 0x1fc402b865f078a 0x285c5b08b9b113a 0x149c4ef8db50c76) (w 0x19d44bd81e10b56 0x150c63e405783f6 0x1f3a164c66706f6 0xb244ec807f04b2)) (q (w 0x31c42b285a10a1e 0x7844bd85ad00ae 0x19d444e848d13be 0x31c42b2882f03f6) (w 0x7844bd85ad00ae 0x13dc0fd867513be 0x15c6388e070fe2 0x7ec33a85ad0b56)))) (q (q (q (w 0x277c4bd81e10a4e 0x29c1e2883680af 0x7ee49b815c83c3 0xb2600580071a21) (w 0x19d46c642d38482 0x6440ca834b98e2 0x19d4452444f832e 0x19d44534457919e)) (q (w 0x19d4469446d91a2 0x115c2bb80150a12 0x564bc846d03d2 0x11be43a867510dd) (w 0x150e46986751151 0x7b60f681e507b9 0xf7646586751141 0x2c922bcc0570cd1))) (q (q (w 0x6c0b98369084a 0x8c42308afd010e 0x1b7c4ca8a5f1292 0x7a400a87830efa) (w 0xba41ee89df0c3e 0xe0423685430a12 0x18442a401588ae 0x19545b240878412)) (q (w 0x18e44ef42098c06 0x15c10486388b7f 0x19562da89df12f6 0x28d408c85a90585) (w 0x6340e98087060e 0x2d541c085b90b6a 0x16a602b85b708ae 0x97c08c86fd02b9))))) (q (q (q (q (w 0x8641818307011e 0x142432c85a90696 0x17c4301854316ca 0x25ec02b8ca70b7e) (w 0x16dc22b89df0906 0x16e400985b508da 0x180c2df45a98caa 0x2d542d48979002a)) (q (w 0xdc41c983b7094a 0x277c241897b06de 0x16e400985b50b6e 0x17042df40158af2) (w 0x113c4bd89a50cb6 0x97c384846e8b53 0x180c2a18d7d0f22 0x25ec4bc85a90be2))) (q (q (w 0x11b42db845713be 0x15e42dc80130b6a 0x4450a45a9802a 0x20cc0e386558242) (w 0x46409a834b011e 0xf2433087a90442 0x113c02b889b134a 0x4c2da846d07ba)) (q (w 0x19664bd85ab0b72 0x71c0c3808f0ca9 0x1ea42478119026a 0x22c44d283c90cc2) (w 0x9ac13186590cea 0x11b41ee844f00ae 0x4c4bd85ab0b6a 0x10042ba41878b72)))) (q (q (q (w 0x1db43bf82350a6e 0x176c3cb87930dbe 0x1c2423781a5030e 0x115c28485b90026) (w 0x61e2da846d0b6e 0xefc4d286e50cc1 0x176c3c9877f0aea 0x16ac284818704be)) (q (w 0x183c30183790a86 0x25ec02b85f10c22 0x16dc22b844f13be 0x542bc85b508da) (w 0x171c2df40158b52 0x562bc8015030f 0xf260d282690f1d 0x7a41e486f108dd))) (q (q (w 0x150c284801312f2 0x19d43ea448f88ae 0x8cc29bc0810cae 0x17f42ed87970dbe) (w 0x28f22d4c44f04be 0xefc2108b55094a 0x297c2bd85d90e02 0x1b5c36c8a491436)) (q (w 0x1c2423781a50462 0x4c22780570b52 0x142430885f10b72 0x25ec0c386030a86) (w 0x11b42db845713be 0x2d52252c5790b6a 0xf6c0468b6116b2 0x98c28f8a1507a2))))))) (q (q (q (q (q (q (w 0x17642ed83690166 0x14241ee844f0c82 0x78c0ba84570a86 0xd2c0e3846f0026) (w 0x123c25281df18da 0x16d423685f10c06 0x61c30885b70b72 0x25ec4ef8579002a)) (q (w 0x1b7c29b8234802b 0xd2c12c80150f2e 0x115c2378c6d034a 0x1844301848f0026) (w 0x61c2f8897b13be 0x16dc2dc85b508da 0x5625281df0af2 0x8d40cd87050585))) (q (q (w 0x1e5c36f89370a6e 0x1c2412f85fd0bb6 0x180c2a18509002a 0x4c0c385f10c22) (w 0x16d42dc845708da 0x277c4bd85790b6e 0x7ec3cb4015889e 0x4642f885090bb2)) (q (w 0x2eb432d846d0842 0x113c02b8b5f099a 0x150c20f83ef181a 0x277c4bd8c9b074e) (w 0x61e4b88236811b 0x7ee10b821305ed 0x118203bc07711e9 0x9a415c42f78e82)))) (q (q (q (w 0x16ac2d08a68874f 0xfbe28483c887bb 0x13ac237c2210cc1 0x1dd457e448f92f6) (w 0xf043c986c30eda 0x147431583a306ce 0x1da417b8a4f0bb2 0x101217bc5090702)) (q (w 0xefc08c83c18e62 0x1aaa252c4cd17fe 0x81a28ec057011e 0x139c22c4087810e) (w 0x277c227820789d6 0x2d92227c97b002a 0xdbc1b88965160a 0x277c227897b00ae))) (q (q (w 0x123c1bc44e7802a 0x18dc1a5860f0b5a 0x25ec227899316de 0xd2e00a89df14ea) (w 0x115c28a83a90119 0x16bc1a585590b92 0x14744ef84e7094a 0x25ec227899300ae)) (q (w 0x822046c45b0816 0x156430689430b56 0x2132104caed141a 0x13345ff83bf0232) (w 0x123e2d0850a8753 0x1dc42688937045d 0x14243978531077e 0x150c28a848f08da))))) (q (q (q (q (w 0xd2c2a783a90b5e 0x82422b838109ce 0x277c00a845b011a 0x113c4c980570a3a) (w 0xefc204408d92f6 0x46423f84d106f6 0x25bc0af815d01ae 0x8263cb8793126e)) (q (w 0x11b21a5c0150c75 0x14542478421186a 0x2e4c2b18ccf08ae 0x147410489930c7a) (w 0x150c2f88057002a 0x2345aa834b0c06 0x564ef897b089e 0x21b202bccb70c7d))) (q (q (w 0x2366e688911c2e 0x8262ed8a091309 0x24dc1ad89111531 0x30e456b434b8e22) (w 0x8f412187248753 0x26d2227c197065e 0x18f222bc7e501be 0x22ea236c2c3172a)) (q (w 0x4ac6ea448f8a06 0x95c6fa44a592ce 0x139e09980a7155e 0x12a146c33b0519) (w 0x63c130450b8266 0x14de066814e8a3b 0x5340668c4d12cd 0x12c28e828d00da)))) (q (q (q (w 0x4322a1c16309ce 0x1292086c4d70906 0x20dc067814d00d2 0x1474146816309ce) (w 0x432034c5430096 0x33ac567889d1346 0x20dc5fe88c70ce2 0x5440a683f500da)) (q (w 0x12c28e828d1176 0x1a401c816309ce 0x20dc0368106821b 0x147445f810d019e) (w 0x240c08a410782c6 0x20dc03681530146 0x43c0b188bf019e 0xa340348039020e))) (q (q (w 0x58c273804b0a3a 0x4ac43180fe8073 0x12c28e828d0056 0x27c087402b8072) (w 0x14741468163029a 0xae01580390096 0x142c01580cf04c1 0xcc441b402b8fe6)) (q (w 0x131c2c34039865e 0x1b600784b080d3 0xbc418284c70bdd 0x77c70f409f84fa) (w 0x204c167802a820f 0x21cc5808b0f0057 0x45626b84f0821b 0x4ae19c8ab30cb9)))))) (q (q (q (q (q (w 0x36020a6c5b310e5 0x92c44e42f183fe 0x19c445d44a5829a 0x1fcc5cd863e8963) (w 0x329c16785ab0b96 0x1c1c6f7835f0c22 0x22fc439804b124a 0x231c27f889d002a)) (q (w 0x16e40d744e7894a 0x22720d7c8c70ab2 0x12940d744f18b66 0x2e6c54387f2835f) (w 0x2acc2e5863f1176 0x16e445f8bf50b16 0xaac1cc450b9bde 0x29e42ed87790557))) (q (q (w 0x1ecc3b68a09059a 0x14243dd8985161e 0x230441a88bd1186 0x14740ff850a8a3b) (w 0x21cc00a889d118e 0x139c464804b118a 0x147612584a5035e 0x1ecc3bf86470aed)) (q (w 0x7fc46185090f76 0x15da2a1c8c103be 0xb34323857503de 0x1eec58787b30efe) (w 0x150c28588c30a12 0x231c1258015113a 0x230428e85f30bf6 0x22f427388c9035e)))) (q (q (q (w 0x231402582e910e6 0x129446341af8456 0x14546f78ab309fa 0x12c0d7850f03fe) (w 0x1dcc3898b42835f 0x18c431783a30aaa 0x135c24741ef877e 0x268c0f785f11476)) (q (w 0x1cb44898969118e 0x1c1c385870f15c6 0x102c1f2835d1482 0xc344a18015113a) (w 0x28d40e3855d04ae 0x22fc0958c6d106e 0x12c53985150a56 0x9720f7c50f0b42))) (q (q (w 0x153c48b448f83ce 0x268c24784a58ba2 0x22fc41b8611118e 0x11542f8889d002a) (w 0x11562d0865d0cc2 0x1984637890315c5 0x15744a1818f0b42 0x2502247c50f0a2a)) (q (w 0x9643e9848f061a 0x123e44e8015117e 0x12c41b833908a9 0x6bc42d848f08ab) (w 0x7bc0fc81df191a 0x24520f7c50f0096 0x46426b88bb0ce2 0xa7c12d8d710fa6))))) (q (q (q (q (w 0x2c646c188c718de 0x16840f784ff066a 0x24a20f7c50f0096 0x1fcc248848f85ae) (w 0x34543358669001e 0x6bc439860d118e 0x7bc4648515191a 0x1e5c49b81c08a17)) (q (w 0x96c4638d150bb6 0x2acc27e811904be 0x23142c183070606 0x145428381af10b6) (w 0x147602581ef0a1e 0x1fcc24882d70aad 0x22ec2708813177a 0x4640e045438c3e))) (q (q (w 0x176c12f83050aaf 0x1d5c49b878d04b6 0x22ec2a185030ec2 0x23244628d150cd6) (w 0x184c03645438816 0x166468286391726 0x142c2a188c70ab2 0x6bc42d88730a3a)) (q (w 0x7bc28a850f0a0e 0x95c41b450b8096 0x142c51a81f90a3b 0xe2285c04b0a1e) (w 0x12c285854384ae 0x13f43b58b928a17 0x15e61688b208abb 0x13c6439850b09e1)))) (q (q (q (w 0x1454278855d118d 0x6bc12e44f183de 0x13c40c9818f0a16 0x7bc08688c889e3) (w 0x13c4285889d002a 0xd7c194802a83df 0x15a015c87306ba 0x16cc46488c70c1e)) (q (w 0x22fc0f38873021a 0x24b4241859509ae 0x227202bc40b1176 0x134a02bc05704b6) (w 0xccc0998305177e 0x165426b84e11026 0x232420588bb1936 0x1f4c0408405077e))) (q (q (w 0x79e205893f0e66 0x173426b8a45106d 0x81445d859504ae 0x23020f3c40b03ce) (w 0x2a1c00b44f18a8e 0x1c7c44e8695152a 0x110c1ea839703ce 0x101c45d8595125a)) (q (w 0x15c3e98081080a 0x1c1c34b87570e66 0x22f40258925127e 0x6bc42d8873115e) (w 0x20470740178816 0x76c119845500af 0x36044a181df03f2 0x6bc42d81ef0096))))))))) (q (q (q (q (q (q (q (q (w 0x7e6331823283cf 0x199436f844384b6 0x227408681f88a17 0x79c46481df0a16) (w 0x6bc42d86650dbe 0x198c70b41f9802e 0x151e040801e8a17 0x2274086c10d0fa6)) (q (w 0x23244578835117a 0x216c33286df03ce 0x13c200bc017035e 0x10241bd82351c2e) (w 0xefc00b85cb00ae 0x1ccc0fc85910b16 0x21cc332893f0dbe 0x5e0d7885b03de))) (q (q (w 0x231c51280b10381 0x230450a8d8504d6 0x8d470b819d0346 0x1f4c41b80810522) (w 0x94412d82570886 0x231443988af117a 0x199449b86df03de 0x6bc42d89851412)) (q (w 0x5c46188c900af 0x77c2ab8624802f 0x12c00b825b0886 0x216c33289370dbe) (w 0x276c2a24017835e 0x8d470b819b1182 0x255c13087d30102 0x2c3c46382cf0fe6)))) (q (q (q (w 0x199436f88bf0b66 0x216c0f788730096 0x79e00b889d035e 0x22740f3810d1191) (w 0x20d445e8665002e 0x5e0d7885b115e 0x2274040802b0fa5 0x230c46480571c2e)) (q (w 0x21cc42d85b71182 0x6bc2da89250e0e 0x4ac1304057802e 0x8c404081df0fa6) (w 0x23040d285c51c2e 0x8bc268410d8b6e 0x12c086805683cf 0x199436f887310b6))) (q (q (w 0x22ea00bc017035e 0x12c446340578cda 0x5402b88c909fe 0x13042f54017802e) (w 0x9f43058d7114b2 0x5c128851d021b 0x25b42ce41af8096 0x129426b840b1176)) (q (w 0x3c24841ef8cc2 0x1c2c48986310cd2 0xd7c30188c70be2 0x5400b86031346) (w 0x7e627381af113a 0x140c13084150fa5 0xd7c38789691176 0x231a117c65f09ae))))) (q (q (q (q (w 0xb4411744439956 0x2c8444e422f8886 0x8bc18681af002a 0x6bc44e8873002a) (w 0x5c41b81f90286 0x1e9c18141f9835e 0x9f419c84551ae2 0x12c00b81f9031e)) (q (w 0x5a0fcc4e7035e 0xff20a1c1af0286 0x33b2117c85b03be 0x26b411783070232) (w 0xacc37486eb0d12 0x12c439848704be 0x23c0f3422f90b6 0x30443d441e78996))) (q (q (w 0x17bc54281e70616 0x2624159825f0bd2 0xcfc1ad8707120a 0x20dc0a1822f061a) (w 0x32344608dab034a 0x7e433385b70b6a 0x5c43984e710b6 0x6bc44e80150096)) (q (w 0xc1426085ee8287 0xacc4c48cac83cf 0x23040d281e704be 0x268c0f785b7191a) (w 0x19842f8885b118e 0x16b40c18241191e 0x5c4398143067a 0x6bc44e80150096)))) (q (q (q (w 0x15944d18b208287 0x22740a188c900ae 0x15c3e38aa88307 0xa34409889d1192) (w 0x7be0078668835f 0x60c0d782cf0fe6 0x12c0a18873113a 0x12c2a1822b061a)) (q (w 0x60c17489b68307 0x15c3d941af8096 0x227418681431192 0x22ea0d7c1af03f3) (w 0x268c31d848318ba 0x8be0a188c900ae 0x23c0718a15046d 0x71c2b288c70596))) (q (q (w 0x1b7c43988af117a 0x50c46480570cca 0xa3411788128673 0x14d401083390072) (w 0x1bb43b682b90566 0x19943dd825f0eae 0x216c2f481a5124a 0x16e464688c11186)) (q (w 0x21cc0d785b70b6a 0x50c4648057002e 0x1920d7c54f0096 0x19342998571011e) (w 0x24943dd87ab0eda 0x16d446088c3034a 0x15c43981830b6e 0xc342a781431192)))))) (q (q (q (q (q (w 0x4a0c1c1af0be2 0x6bc15181831bde 0x231c0a6889c8307 0xc0c0ff8512829b) (w 0x6be6f7827d17ee 0x77c2c684cb0611 0x14cc3b886df0462 0x2fdc2c385070a26)) (q (w 0x984285422f84fa 0x6bc42d81a5045e 0x5c439855913b6 0x12c0a188c900ae) (w 0x171c2e581830a9e 0x1b744d68556845f 0x27a118c1a50462 0x8c4460894f0a22))) (q (q (w 0xc0c243830503be 0x94412d883704fa 0x5c439822b029a 0x8bc0ed81830096) (w 0x22744d18b0e813f 0x8bc04f80130496 0x27e0a188c900ae 0x5320c1c5b3118d)) (q (w 0x91c45f893d00d2 0x5c66e8def0496 0x232402b8cb10096 0x1a6125889d0286) (w 0x60a0a6c24b03f1 0x2274034814d035e 0x12c00b88730496 0x141420c8dd080d3)))) (q (q (q (w 0x22ec0c284831542 0xb3416383270c7a 0x2c3c3d987d3118e 0x20d445e802b0b66) (w 0x1c1c04f8873115e 0x232402b89250eae 0x2e9c41b414d8286 0x227412b82510072)) (q (w 0x1a40258017029a 0x23042888b80829b 0xc140ef82310307 0xe441b827d0606) (w 0x21cc12b825104b6 0x216c04f804b002e 0x5a01cc14d00d2 0x534034809f0306))) (q (q (w 0x1c1c48e8c050307 0x63c0c9825d0056 0x50c464805710e6 0xe444e806910b6) (w 0x198c34581c08057 0x379a0d7c3090232 0x1c1c3b387790b3a 0x1b6448e8a7914be)) (q (w 0x10449d856b038e 0x22f40d281af03be 0x98402b88bf106a 0x60c28888b8835f) (w 0x53404f80171182 0xc343318986813f 0x232402b8261035e 0x174c01581a5113a))))) (q (q (q (q (w 0x15b40258143002e 0x21cc04f8039029a 0x142a015c06910b6 0x27c015827d0bfa) (w 0x22fc439806910b6 0x50c4648057002e 0x122438f40178096 0x1c1c558402b890a)) (q (w 0x12e27f88828073 0x15e33684e10b29 0x1eba034c3811599 0x3294267409f8be6) (w 0x144c54d4143899a 0x7fc5bb81bd1792 0x544fe414d83fa 0x6be00a8ad68307))) (q (q (w 0x70644b82d11109 0xd8a0fcc2690f69 0x25dc38141cb8396 0x11944c78d6e845f) (w 0x119c21e84288463 0x1b240ae425d88ca 0x39c16382cd0622 0x27f458787b3126e)) (q (w 0x9861ab80150cca 0x19e417a830f0cfd 0x2c746ee427d82b2 0x5dc13e8b1f124e) (w 0xd5c00a86650d1a 0xc4416680850116 0x1c1c1ae835f04c2 0x5de1ab8015124a)))) (q (q (q (w 0x2409a87bf1909 0x94412b872084c3 0xa360ed894284fb 0x366a159c36f123d) (w 0x1f4090430983be 0xce60e989388243 0x56a07bc0f301ed 0x3c23f435b9246)) (q (w 0x3ac4c88ba287fb 0x91c120878a8833 0x325222ac2750887 0x142410444b18b7a) (w 0xdfe1dd837e8413 0x1021ddc79508c5 0x103c13a895b048e 0x1fd2260ca010cce))) (q (q (w 0x7d646788bb03ea 0x34265c01518a9 0xa0407c80f301ae 0x103c2608013001b) (w 0x200c68186168983 0x139e46b81111192 0x103a278c9f1119d 0x46458f400d801a)) (q (w 0x2a8466f84628a17 0x31a228ec985132a 0x2804009827504fe 0x142c2f24543801a) (w 0x3e406b827f0502 0x4c49c80150982 0xb415d800d0a86 0x1a0c015400d881e))))))) (q (q (q (q (q (q (w 0x3e61f28a0e805b 0x9fe500818d0e4d 0x1f743ef82090fb5 0x5412c818300fa) (w 0x17c4123801309fe 0x9fc3c585650c72 0x35c13a828104be 0x31220c1ca01001a)) (q (w 0xa0428781830b6e 0x29045c941838576 0x168453985150796 0xa040c182031b02) (w 0x19a20c1ca01001a 0x303c4de427f8b8e 0x15943c581f716ba 0x60c2ae837f1716))) (q (q (w 0x280422a828104ea 0x5449f400d801a 0x3c27b80fc8307 0x31e423a854c83ef) (w 0x275c6d2437f8cce 0x316444f43cb9b82 0xb0c2ae81c287cb 0x9d46b68003001a)) (q (w 0x107c44344558502 0x11d6333837306ee 0x93423a82411235 0xb0a22ac00d08aa) (w 0x541964475801a 0x9d414083228983 0x355c579816a8647 0x63413a83630082)))) (q (q (q (w 0x8f40078331032a 0x150e4ee816a8a17 0xd8c1fb8d57001a 0x26ec3c58243001e) (w 0xfde2858275066a 0x95c125832d1625 0xfdc663850b04ea 0x15360ff86c48a8b)) (q (w 0x151430f8c370645 0x4e21fbc50b07ee 0x62a227c44f0362 0xcbc1cd82030a72) (w 0x30dc227813913fe 0xb0451781d30c3e 0x62e1fb82bf137e 0x77c0e9c08f11d5))) (q (q (w 0x113c00981f71ab2 0xafc0cd8a2f137e 0x7de1fb82c101ae 0x5ea101c2391ab1) (w 0x28bc15f82030e52 0x239c338832d10c2 0x62c1fb81f7119a 0x7de33887a28317)) (q (w 0x208a101c2790581 0x4e211cc89901aa 0x95c09c43f79402 0x94430f8c37089f) (w 0xd44288850c8a17 0x14361288d8c86a3 0x222c09688d106a2 0x62c00982e5011e))))) (q (q (q (q (w 0x22ec125800f0fea 0x3c24881f509ee 0x4c285808f09ee 0x944227412d8496) (w 0x4b4196867111ce 0x4b6285824b0026 0x32d4039c29f00e5 0x92c09680130686)) (q (w 0x92c039801286a3 0x4fc4844073825a 0x4b400983630536 0x92c5a5413f8496) (w 0x120c33681f4889f 0x331c27e863b09ce 0x3c27b801300e6 0x222a039c44f0496))) (q (q (w 0x1c603889310ce2 0x1c441289451c35 0xd4412d816b09de 0x4c047807309fe) (w 0x92c007812d0316 0x72a039c44f027e 0x73a096c363066a 0x9541b181030442)) (q (w 0x2ae209fc2bf0c3e 0x27cc3f1418b845e 0x331c35741cb869a 0x1f5433887e083eb) (w 0x9446cb8920845f 0x4821a8c4ff04ae 0x2c8c3a14121823e 0x11d415f450b963e)))) (q (q (q (w 0x16b40f3866088eb 0x22a20f3c281067a 0x5445388a50412 0xcf61f486608413) (w 0x2ed4534844d16c9 0x11362758bb487d3 0x26945da8a0b14d1 0x155e24585008a8b)) (q (w 0x22c1ff844708c1 0x15765c38865010a 0x87a2b5c38115fd 0xaf4289421f8a4e) (w 0x5215ecc190862 0x1cc00a45719302 0x16a627b86f88b07 0x10ca2dfc6030bcd))) (q (q (w 0x19b462e443389ee 0x17262da8ce48b8f 0x1aba1a8c3510029 0xfcc42f45cb8ce2) (w 0x17360c88e0687e7 0x3022f2c66b1331 0x19cc3af40c18012 0x4b6096813e8bcf)) (q (w 0x163a09fc9bb192d 0xa343e4458f878e 0x112e1b8844a8bd3 0x2b7a307c0150d5d) (w 0x16d416946178cda 0x18ae1b4871485a7 0x7b21b4c369088d 0x19cc25241ed82ea)))))) (q (q (q (q (q (w 0x12963398818888f 0xd72318c66d13dd 0xaca31bc357002a 0x19ac04f42b386e6) (w 0x18fe00a8934813f 0x1062323c4a9097d 0x7da20cc38100fe 0x188c3b146558916)) (q (w 0x10ec2c982f70c42 0xfa45b284f10cb6 0x22ec467838111a2 0x19c44698cc7089a) (w 0xd441b0866085ef 0xfa42d6809687d3 0x19c421082f70542 0x1abc6638b050a26))) (q (q (w 0x92c3844097929e 0x198432f83dd0a2e 0x7541de42f7929e 0x2cfc23584730b86) (w 0x87433481030ace 0x29a404b85450856 0xcd44a78993089a 0xbdc1a183471b1a)) (q (w 0x25a081c5830ce2 0x40c14181430862 0xd2419a894f0a26 0x160c582858305ee) (w 0x1cc0fa4097889e 0x1cc6fb4097812e 0x1c242c98c3e8207 0x292447d8509197e)))) (q (q (q (w 0x8cc68986d70542 0x12e41b0825104ae 0x24c443488f106a2 0x144c47b86af112e) (w 0x253c0fa8103160a 0x414410414380e6 0x2c14498814302ce 0x7d43578351112e)) (q (w 0x416081886900e6 0x14f41c2851303cd 0x16d42384143866a 0x6ac1cd8d710a2a) (w 0x95c0a18d131a6e 0x7d44a78103020a 0x2b02082c8e700e6 0x32fc2c9865d053e))) (q (q (w 0x234c36b85091492 0x1c446882a10466 0x233c1748b050a26 0x2041a1818f129e) (w 0x4c0fa825b0faa 0x1abc08286710206 0x145468b414380e6 0x35c40d585b50b42)) (q (w 0x50c44582750736 0x253c0fa8097031e 0x1cc35786710206 0x19c42864097820a) (w 0x1cc04b81050d5e 0xd0c5e2409784ae 0xcd44dd8044820b 0x50e1fb8096808b))))) (q (q (q (q (w 0x24b40888057096d 0x59c0c588148357 0xb0c096825f01ae 0x11d44458097057e) (w 0x2a0423a412d812e 0x94419182c101ae 0x25c30f8c3709fe 0xcb20c5c24b0026)) (q (w 0x1cc58241d58cda 0xe1c2298d0a83cf 0x1c2429d85b71726 0x95c0a180970582) (w 0x13c429941f584a2 0x234c27e854f119e 0xaec0e7829f1a1e 0x1b6452f81e703ea))) (q (q (w 0x187c3ea8081046a 0x50c12d819b0456 0x87604b825104ae 0x15c42a78cf713a5) (w 0x7d415d81cf1a1e 0x297c115861f11f2 0x75404782350db2 0x13fc12882570286)) (q (w 0x2c14196819b012e 0x72a0a1c073043a 0x75416180d704b6 0x73a0e5c09709fe) (w 0x25c30f825104ae 0x62c0f381ca839f 0x73c15f41cb8286 0x190c36d41cf8286)))) (q (q (q (w 0x234c4fb88cf1292 0xafc12f81cf19aa 0x1f54040818b1116 0x25c27f88d7025a) (w 0x234204bc1cb0286 0x1cc0e58097160a 0x1cc081801280e7 0x25e412878a80e7)) (q (w 0x40e21a82850bdd 0x4b600280090125 0x23c00981f30475 0xa4c420414380ea) (w 0x2bbc113878a8317 0x21b20e5c9cb051e 0x89c57741c18382 0x26d43ea41cf851e))) (q (q (w 0x79e3058cbc83ab 0x11820fac0391005 0xa5c195421d8702 0x162410f8590844f) (w 0x9dc3598228843f 0x9de075887a84eb 0x29e0538073002d 0x118c43d80e10ff5)) (q (w 0x3ac0534283843a 0xa861e6852c851f 0x76215dc4a908f5 0xe0413b41d98a9e) (w 0x374a17bc46308c2 0xc8e28085050822 0x120c24584bf014d 0xcb60ef8d548657)))))))) (q (q (q (q (q (q (w 0x3ac4d688270f95 0x11d21a8cb1f127e 0x542854385836e 0xef6189839b80e6) (w 0x225c08f80731156 0x13dc05343dd9042 0x47c1ee888115b6 0x15d21eec821112e)) (q (w 0x14ca1e9c3d307b6 0x4ba1f4c1d10392 0x19b43d7412f84ae 0x224c284889087ef) (w 0x113e648887c886b 0x1ae2229c48b1259 0x26d420a807f0ca6 0x11c6399840888d7))) (q (q (w 0x60a239c5bb18f5 0x252c5ea450b935a 0x14b64f1802a8a1b 0x2752299c32f17d9) (w 0x546f541dd83ba 0x264c04b453b80e6 0x23c45d888ce8a8b 0x151c33245679182)) (q (w 0x160e39f84628a8f 0x54338866d071d 0xce01983fc871f 0x2052116c22d12e5) (w 0x11dc3db43fd8cda 0x56c03c8b1c88ef 0x13dc58245bb82be 0x188606e89f28b87)))) (q (q (q (w 0x10ca311c57118a9 0x3ac462859509ae 0x21fc2b883250c46 0x188e43388d300e6) (w 0xee0b4824f0075 0x1ffc06e8c5510cd 0x234c2b8807310fe 0x9ec05c86230076)) (q (w 0x41c4b5403b817e 0x15c4469410780e6 0x219c06e810684f7 0x41e039803b10fe) (w 0x30aa311c48b0b8d 0x1cc33286df179a 0x5a43ef807d0ae2 0x41c3ff88d306c6))) (q (q (w 0x1cc01d894710ce 0x15c408c86ba8077 0xee469803b10ce 0x81424385b503dd) (w 0x1992083c03b066a 0x23ec08388fd0cd6 0x95434c4107926e 0x2b7a0b4c16906c6)) (q (w 0x5a43ef46438cd6 0x41e08388671796 0x19a403285b711dd 0x1f7c03e807310fe) (w 0x77c00788fb0cd6 0x23f443381690616 0xec08381191382 0x1cc70b887e8077))))) (q (q (q (q (w 0x166428788e2820f 0x1f4039810711de 0x1f7c00788d30ae2 0xee01d886702d2) (w 0x1cc43f80dd13f9 0x9ec01d87ff020f 0x41a01dc867011e 0x9f2083c08f0ae2)) (q (w 0x26b406a881f177a 0x23c08387ff127e 0x219c01d88950ae2 0xb74587403b91a6) (w 0x1994047801e820f 0x219c47088b5108e 0xee01d88a9002a 0x273a0b4c0eb11d5))) (q (q (w 0x135426783bf09ae 0x1d5c4e684cc84f7 0x5741e08905077e 0x22a213dc27b0232) (w 0x9f601d824b06ba 0x1af401d88271021 0x262185c8d30ae2 0x33c0aa806300fe)) (q (w 0xc3409e8721103e 0x93413e82470fbe 0x46401d859509ae 0x249434b87070616) (w 0x234a031c8d30ae2 0x18c01d824d064a 0x27f41ff8acc80c7 0x231466980df125a)))) (q (q (q (w 0x1ffc469857109ee 0x135c252406380c6 0xec1208062827b 0x5564f689c880c7) (w 0xec2dc80630cd1 0x18e53c85788077 0x2c7c59082ed124d 0x14ea13ec357002a)) (q (w 0x1cc12687cf00fe 0x1cc42b81bd0586 0x359c13c84428617 0x13441df8aac864b) (w 0x46439e84ef0842 0xf0618f87ac86bb 0x2fa2221c3151aa1 0xea266c51116be))) (q (q (w 0x7a4625447388e6 0x14ee60c803a89ab 0x200c33884ff1001 0x1fc3e545718cda) (w 0x166603f87e08af3 0x1412329c5710fe9 0x96c2a146578ce2 0xcd41b184ff0496)) (q (w 0x150c12581ee8a87 0x121c180812a83df 0x95c2da85c5008a 0x9440f78301866a) (w 0x32d404341ef8496 0x27041d0810d053e 0x150c00781ef0c4a 0xcd44dd824b04a2)))))) (q (q (q (q (w 0x1c627f8070810f 0x1f5433884ff0fc1 0x436009807113e6 0xd320f7c38f11a1) (w 0x54038888b0cda 0x1c60f781e90456 0x220425c8b5911e1 0x9ac1318a14869b)) (q (w 0xadc15a819d0346 0x36343368850856b 0x13fc12b8c93071f 0x331a25cc01504a2) (w 0x1c400a84b91752 0x97c68d83028a87 0x5403881df1786 0x4042a1807d012a))) (q (q (w 0x95c68e80968607 0x239c6638b8f0c4a 0x40404a854303be 0x54038825105ae) (w 0x19b447940958606 0x2acc27e4303919e 0x27e41c781a50606 0x94404a84ff04ae)) (q (w 0x1f400a807103be 0xd941b38da4812b 0x196635c896f0b8b 0x196e474866d1195) (w 0x1cc15b894f188d 0x15ac00b4663802a 0x97c4ae84830bde 0xe3c15c856514ea)))) (q (q (q (w 0x14cc28988cf188e 0x1a1c0ef8073129e 0x8ac00784ff132a 0x1afa335c01504a2) (w 0xae4339c7750526 0x13c462383e90732 0xec28788e3119e 0x1fd400786630cd6)) (q (w 0x78c0ba822b00e6 0x187c52f868703de 0x13c600a84ff0cb6 0xae40e886730731) (w 0x23cc0d281610a12 0xec28782b511c6 0x78c0ba822b00e6 0x13fc32d861f03de))) (q (w 0x257400b41d1802a 0x23cc1c7856519e2 0x9440e8894f0a66 0x13c43368571001e) (w 0x77c115807309fe 0x74652f8687002a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1121499123834839191),(7,14966702233),(9,1425454),(10,1572993),(11,14362787926),(15,1072094763337013074250831249422),(21,123314123386405015691821122),(22,16617317561422626556905373725637033990),(25,569517707998417786829486104726),(26,46528334626506628647457288874960748550),(27,76471642491624498616574016),(28,226507516026905),(29,1982578),(30,9335174024610325127337),(32,125356406562984),(33,309515236545801054768156917789),(34,9334921798841533825192),(37,1121502422302162998),(41,810742502202146832),(42,11142315362309506523183),(43,68725986951197),(44,8228094636420488282251),(49,8295822478326986686163499929108514),(50,4722830383870988599310),(52,576517383058546710),(53,118477903405421912725274630),(54,8228225255655572308142),(56,1053944576043507755),(57,1581239),(59,1116998272919207993),(61,1089998668676251814),(67,139102583791803),(70,747786514375157185347024445454),(72,1116998270905163831),(74,579394928272594081375389401105),(75,9335079442970366541992),(77,100617260572810),(78,1135043455740772441),(79,563016481593196636),(80,139103992979549),(83,14362820694),(90,65289816489413132611166344),(91,134700644655253),(96,1053964371145973907),(98,133605830647955),(99,9298163401634934923350),(106,157234122432526),(118,4722884429816101527578),(123,824242854582894678),(124,1090000316467355818),(129,1094498968694907027),(130,1139544311153041589),(131,70373106589721),(132,76472675473257231524511897),(133,133056679428301),(134,626468389160130852555431354390),(136,9298122867041077305433),(138,111061009932371),(144,265738219356921873),(145,53330676514872),(148,163425615864559321056148537350),(149,1139540460647653546),(150,9866182799),(151,15235293364),(156,1026921332435419304),(158,9334597487985141751864),(159,139104060244156),(160,8781713157803979694253),(161,1071959527262568463),(165,121508719665298),(166,8965959893570219761815),(170,16617317561419301641822431885672923142),(171,127557711364185),(176,108203104088588605979025455),(180,3209981192646309494798),(187,3689646088055404552226),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,3506368),(194,14905419600110310195234),(195,1508731716511252494),(196,95117554827398),(197,282270278373169389826809610246),(204,194621209362531),(207,136904701452441),(213,76170222544830299038818384),(214,10847144907794660253702),(215,3408064),(217,1121523314097250473),(218,8412557571358731853959),(220,1103507265045233832),(223,127005875183751),(224,9150449853955188408377),(225,1035923583082487942),(226,1035927981128999046),(229,626472924476817994562544238760),(230,139103456207037),(231,1139547611231649965),(232,38459486395677658814560516386905649160995557523473),(233,25841342136342),(234,157239827234838),(236,1612416770911297606),(238,128102769434758),(240,626472923628204698082202681430),(243,1139544311152943261),(246,2515288694122941222529935329083398),(247,15704531050),(248,10994736874783114616842),(250,15201252107413974097985),(251,4464634536726975152184),(252,4722884429266077171738),(253,1414190210337841178),(257,133602945179798),(258,139104462839981),(259,1139547610225025240),(260,73148646198845036336513074),(261,1053944578930204810),(264,9335110971466762797228),(266,1053941280395296874),(269,9335110971466964222126),(270,1540287703315832914),(271,8781708649256550039720),(274,136904701509805),(275,1000293334364073784938147889181),(276,100615112966278),(278,623996742166783320956839018631),(279,136349106577424),(280,284752808613717738307371589654),(284,10552672619533012271118),(302,103375628089502813068115986),(304,1053964371146162323),(307,4243142982560129671197),(311,1338782651207984607975840436797446),(312,11289920813158069854226),(313,1612345298024849446),(314,824258249356419210),(315,1035927976699158551),(317,8191300195024043114510),(318,292766415130648598),(319,1908958),(321,103371643899063401802555474),(323,837769598330101906),(324,1089973376620331187),(325,1089971177462849682),(326,139103993200809),(327,117660226871319),(336,1094503916496986251),(341,7302553858654304744000000899833896),(345,999917328266371207),(349,9187478466036227055766),(350,73450877617732545156538518),(354,9150404801458388541468),(356,71939498793112199188775054),(361,8670996634326321660046),(364,11806492703664504217625),(369,2028399433919380983149711151349784),(370,157236001628185),(376,1139539913509134511),(379,12618608874393092939858),(380,74960116241692341310070841),(381,1117012018358452376),(383,133603213631638),(384,76473376503590072563892379),(385,138553901195366),(388,770159521711906830),(389,127005874454574),(400,8412584596254762442891),(401,1010265462251925879490217705538),(402,1094501718346358959),(405,8965955363578688839769),(406,1090000867966935083),(412,1058448728514699406),(414,1139531665762771132),(421,1072112597870823700802581233689),(422,614087779435439884680666153007),(423,117659086274576),(424,819734305609277466),(429,23689642006),(430,61484137663793642080681188393480577051),(436,2332724718724998253256490438705158),(437,29922832695026112912244742),(438,14794739153262386675778),(447,8523413698176286384262),(450,1121523313359118505),(451,136905507004597),(455,1135006073687965825),(460,108816532174561988472799270),(461,100609340956698),(464,125357279051947),(466,100617059377302),(467,11437499272096353927190),(468,576524531696025650),(470,133606300901577),(472,133605092892873),(477,35063091916325800731099158),(478,824194469896364058),(480,4612231017210392829981),(482,1139547609687875765),(484,287236849531992808752303956010),(485,40686628233238),(487,1026919682631073959),(489,1630361895557537869),(494,10552654625477481431160),(498,864776898751496253),(500,1612345298024603689),(503,287236849679589279340117221418),(504,576527279736946744),(505,1090001416851472589),(507,563013732344275036),(509,13208337187768711651403),(510,85770565034012),(519,842273747645841542),(521,37480390175748646505087004),(524,463918595878346769),(531,1522263958689046546),(532,1522279351851835410),(534,1139544311555875029),(537,120960708993171),(538,8634112156672665083962),(544,921139219441970303187357696050),(545,940909693458729988909940875323),(547,71939794067088477535084600),(549,1035949974918717653),(550,139104865894605),(551,8634112154473641828406),(553,576527279267176528),(554,76171514118675878886400139),(555,10552240255272455733265),(556,1121521666038071500),(564,1441220608355999797),(565,463924093771759633),(566,9187523501482006995110),(567,139104060407981),(568,235850210787342),(569,1058472919313989746),(570,136901748514982),(571,8486502191785355919569),(574,136905507012789),(579,8633923006042299809964),(583,4722911482202137485337),(584,136353804386393),(590,576519582752784426),(591,1053959970750283865),(592,7896044216647773003834),(593,1026940026482163865),(594,9335043359741414219832),(600,1058470170803527855),(601,136354006220952),(602,819754099772031030),(603,7895909108658951888924),(604,136901748326529),(607,133605160050823),(608,12886401071),(613,12885286934),(614,8966176092744169758934),(618,21270183498708504413061611276277768226),(625,2434136759790973803798492227059736),(627,9298194958721854963759),(637,133606300901530),(638,16712106215),(639,16980582593),(645,2351296),(646,73450914353572713774268550),(647,16242262243),(649,15705358563),(650,16242229475),(651,136355885244595),(652,1044962122311065775),(654,67101065162300706261753878),(655,37480722140563735033741346),(662,47521929330458377054279474643025903626),(663,8966176093294126874824),(667,66496823744058005826723980),(668,103366643605651),(669,124259243802738),(670,1139547061408465069),(673,1053930282392346667),(674,1139531664017686696),(675,38689315873756188189671441),(678,1062978719843836079),(682,1621353597059530792),(683,12987084355170791555159),(686,255940908327386692459856056727014579779549622218014749),(687,4722884455657577725994),(691,106394622747093497941901392),(692,4612122915974116999197),(693,1540347077950373975),(697,995407130697097386),(700,100065222246415),(702,8929224051753341321418),(705,1932092624492707862),(706,193522167455817),(707,1121529911972421813),(711,9335110971468037849243),(714,70375254491216),(716,136349106503695),(718,175929981149239),(719,1639378441399271468),(724,133605428486346),(727,9335174031210213695688),(729,8120705079),(733,117578587792402862385053713),(735,1139547611231699154),(737,1925335),(738,22414909487),(739,1585335794821431325),(740,15772262570),(741,122058072596577),(742,136902889250969),(743,76473745641151674814431437),(753,12322888965331752198158),(754,113643639274792352479641625),(755,175929981149225),(756,76473229087283263336513681),(766,125356406628497),(767,1892567),(768,9335169527058951274677),(772,128654538793098),(774,136905037242576),(775,14899740855),(779,68725987016733),(780,1117027414004367540),(781,1288077326143430681),(782,1135043461982617780),(784,247723820847407121),(785,12987070844371909402653),(786,1139516821147566234),(789,2028471242300489109506482273075206),(792,32156760415885819592554069688405928398093610500102),(795,21475369020),(799,8486367065094702358570),(801,563016480385073181),(802,18582440459704435528984244091176461033486212819231736527986760),(803,1121529912307687559),(805,517250467903347457704092858406200857395266),(809,106113073684504),(810,4464634536726975143992),(811,1585333595798175824),(812,19260792879),(818,3539072),(823,68723839295544),(827,14351864145614343323654),(828,14351864157160289263626),(829,14499438098204019736582),(830,9150454359204419666040),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,3449143),(836,3481903),(838,3547451),(839,20771215915288153484462613428554760226),(841,15369650290),(845,7121294487350735511648),(846,3547409),(849,3350805),(850,1117010367815032890),(851,1089973376687399081),(852,3514649),(853,1818670),(856,3547421),(857,100617059246215),(861,8590319642),(863,14499591230488700059682),(864,14794739135668052885538),(867,139104933011672),(869,1581102),(870,103375628089503363965288518),(872,576524531696156754),(874,1135024762164027481),(879,3547439),(880,819734303528853558),(883,2029367053930761338902),(886,3547447),(890,3350841),(891,53330676506653),(893,15973785793),(902,9150548929847785488473),(904,3547457),(907,8590114833),(908,3318099),(909,3318109),(910,14942313105852063088706),(911,15052993570294320398402),(913,19194372122),(916,102816284008587),(917,549708853132626086393535012953),(918,3383631),(921,3514703),(922,129207784300683),(923,3187027),(925,1116972981198831736),(926,1139532765609566362),(927,3514711),(929,576493741612089370),(930,1139547059998621724),(931,74962108737782171311931592),(933,9335151509913206218925),(935,307039356319737415769300418588),(937,1053922586415644778),(938,136355885326525),(942,1139539913509281979),(950,3481959),(951,1396163716999209010),(957,2973999),(959,3481963),(964,139103993135292),(965,1026919683100868776),(973,136903694917813),(975,11806492703664504242205),(978,2454431560583041301546289728946210),(982,563016481593065532),(985,8590467132),(986,576493191252230170),(988,139104530301141),(989,3473536),(990,1950159247119671310),(1012,810742502202212376),(1013,76473708765686172845818030),(1027,13208990271837423026246),(1028,9150679564471803920518),(1042,139102986346675),(1043,19193348113),(1045,819735405792378934),(1047,139104933011688),(1051,963869287847886934),(1053,905332936777318548),(1054,589330187723265483283046154375),(1056,282270278373146871828672757766),(1058,133605831188693),(1060,133605831123122),(1062,40686628061198),(1064,1135006073687965820),(1070,1053964373361049739),(1074,123623216985055448724119566),(1091,15973785808),(1092,35063092001903540909523014),(1113,73450766964290252902662348),(1115,9187550532427432272086),(1133,1035926881885814886),(1137,1121523315976356014),(1138,954879131560116373),(1152,133605160050886),(1153,125359158403281),(1154,3383583),(1155,8486367065094702358550),(1157,85771570872335),(1158,9335174031210750664882),(1159,138548129792015),(1161,3449209),(1162,576514084791599121),(1164,1094503917638443206),(1165,8412557571358933221526),(1168,1116991675178483841),(1170,3383424),(1171,576491542320398358),(1172,576527280542253112),(1173,136352395329665),(1174,70375254458448),(1175,4722884455657577693222),(1177,11807033199947460640833),(1179,3547423),(1181,1360143716006092842),(1182,73450656103665879947215002),(1183,3506304),(1185,139103993397456),(1189,1094477525801844870),(1190,11437526296992653131814),(1191,1892574),(1192,14020088512500382261301),(1193,157233853964302),(1194,9335151511013455913098),(1196,576514084791992337),(1198,136904768675993),(1199,1139547611231568050),(1200,1139541563380875466),(1201,70375254458385),(1204,3514721),(1205,8929066404872709161106),(1207,3481935),(1209,999917878962176135),(1210,3416379),(1214,86322065752122),(1215,157236001693713),(1218,3440768),(1220,3383607),(1221,1445686270402904086),(1222,139103187722413),(1225,16980418780),(1226,3449175),(1227,2810143),(1229,3383639),(1230,391843957598208026),(1231,1292563332980850710),(1232,69521130654015936266649614),(1234,139103523545288),(1235,1117010367546597430),(1236,576514084456439830),(1237,3416445),(1238,3514655),(1239,136905573982361),(1240,1121529912374952103),(1241,1116998272918749241),(1242,19193315345),(1244,14315123807345938333762),(1245,16980418748),(1247,106115422896301),(1248,1139516821147631770),(1249,1292603468309823568),(1250,9150404794861318774800),(1251,999917878961684627),(1252,123314123386405014953541657),(1253,1139547611231699122),(1256,1121515066753458342),(1257,1135044010932404326),(1260,396364600662237198),(1264,136351656714294),(1265,123623216985055448723996682),(1266,1044962120432017583),(1267,1040432130981970062),(1268,8781492448434473517195),(1269,118761685926038),(1274,136354877939814),(1276,25841073569806),(1277,1035930179346415643),(1278,8590114830),(1280,2040037),(1281,102816619372691),(1282,9335110969269685993673),(1283,15772475607),(1284,3449203),(1288,4722848400468722704410),(1289,14942159963120948363279),(1290,2170465435547780508135207559380998),(1292,113643749955256794804297784),(1293,3416435),(1296,9150639008432972570679),(1298,13651153631026661179442),(1299,71939720181062681064751242),(1301,1116976274834137143),(1309,139104597401820),(1310,9335079444071958790344),(1311,1117027414004408500),(1312,1139539913643598028),(1314,139104060407989),(1315,11585073225236054728730),(1316,3416427),(1320,4722848401019082522671),(1321,129757875929289),(1323,108208048433055081740124230),(1324,1139544860908855483),(1325,819754099771842614),(1326,133605092835482),(1327,3449191),(1329,999917328870465671),(1330,68916963067816319242567830),(1332,1053964373361049804),(1333,1026940026280837319),(1335,8634112159971199967296),(1336,136903694131305),(1338,16711876777),(1339,233649375363086),(1341,2028456387322249135360833805762570),(1343,1094477526070542490),(1345,136354006221005),(1349,1094496769738989718),(1350,1139539913240846490),(1352,9335142501614372888763),(1353,999917328870744214),(1355,122059885224090),(1357,1094498968359362743),(1359,563016481593032760),(1360,70375254491224),(1361,1071983718934585510),(1362,1099011915513651410),(1363,252231819058135054),(1365,1585320401054597185),(1367,106115489833113),(1369,134702725243050),(1371,576514084523163665),(1372,157234122432534),(1374,14020966716625669070901),(1375,1099011914909311159),(1376,1035928531555958952),(1380,194069171617862),(1381,4722803380417381089350),(1382,576509136654090262),(1383,106115422724249),(1385,396364600662482970),(1386,576509136654090295),(1387,3408000),(1388,8389140539),(1389,157236001693722),(1390,139101174235293),(1392,1914089222441812010),(1393,136904701575337),(1395,1121529913046130869),(1400,9335174031210750705864),(1401,8412557571358597644445),(1402,1121529911972389045),(1403,1103484725191131290),(1404,9298276039463033012434),(1405,4464634540575601393744),(1408,8389140509),(1410,1925342),(1412,842273747780214938),(1413,999914579554689163),(1415,8590467128),(1416,12507189738243388162054),(1419,9187577554025263325362),(1420,1139540462862344379),(1422,14351864159359312551942),(1423,8590147606),(1424,70373106745400),(1427,576493741612023834),(1428,9187451429043353919642),(1429,1630361895557636173),(1430,1949911),(1432,157788039290905),(1434,122060556288027),(1435,134702725243034),(1439,9335169527061367455956),(1440,544757697290793403921059741836),(1442,1139540462862344349),(1443,111838108835827811588161620),(1444,931039717589282765552942252104),(1446,8412715207792929251482),(1447,9335169527061367455961),(1448,1071983720075436230),(1449,127008761372873),(1453,130857723044039),(1455,15772434637),(1456,1121521666105204940),(1458,73148646162831639058219212),(1459,8191327264457341984921),(1461,183624683593798),(1462,1012735900393173226457181380626),(1465,14020088512500852293692),(1466,1139539913106366621),(1468,1139539913844850889),(1471,125359158263965),(1472,8560329705972183711912),(1479,1139516821147631786),(1481,16711999704),(1484,136905506881717),(1485,1121521666105114777),(1486,13208413748962376736809),(1487,8781695141206177472534),(1488,73450582312183234219262006),(1489,157236001693710),(1490,139104597278893),(1493,1121529913046376658),(1495,851282596369686674),(1497,13355924648406880313355),(1498,1139547061408727245),(1501,139104932790453),(1507,1139544312226742453),(1511,25841073569809),(1515,129757875871910),(1516,114852675792881974466011165),(1517,15089733922307694616582),(1518,2089335797133173826439968242941962),(1519,1639378441399312428),(1520,102816485294234),(1522,4722848401019082498074),(1528,28723388481),(1531,1121529913046163637),(1539,1693423836756484184),(1540,1103514961828012178),(1541,238047421874190),(1545,98416425255046),(1546,8966135548799832473746),(1548,133605831139506),(1549,133605831139509),(1551,8966135551548611543186),(1552,127005875363990),(1553,64684099083895969310842941),(1554,8781438389294415822982),(1555,71939609680754869359984774),(1556,1360145915297783846),(1559,8590147601),(1565,70371898638374),(1577,1504258906229702670),(1578,8590319638),(1579,1540279456911474743),(1583,129207784300717),(1584,391843957598208014),(1585,134156727894231),(1586,12322825909438941159438),(1588,8412584591307698462866),(1589,837768498281513018),(1592,864790096045736000),(1593,824256600088977543),(1595,102816283992218),(1596,8781690634858845749382),(1598,1035945574924869696),(1600,102815948423322),(1601,102816082665626),(1602,1053964372689502346),(1605,139104597434556),(1606,1958115),(1607,1139547611231781052),(1613,14295900304),(1614,891425031574011810672575963208),(1620,53332488683585),(1623,15368659031),(1626,139104597401788),(1629,999920077649698973),(1634,139104060145757),(1635,16913465473),(1639,8597218688323234226386),(1643,15772401839),(1644,118761685827734),(1649,106115087368246),(1652,869294795721416758),(1657,119311374590104),(1658,9298276039463032750258),(1660,1134986279256858705),(1661,702640713217220636),(1665,1135033558256771143),(1667,71939794188743396533059756),(1671,1121523862846480534),(1688,1135043461781430389),(1689,76171477310752275358351477),(1690,124806650757288),(1691,8412557571359201657000),(1693,1135041812513841332),(1694,9150404784419448447030),(1696,15089733908563463725062),(1698,999920077112828061),(1701,1932092074401251350),(1703,1058467972317143179),(1708,102816619511955),(1709,133603213631623),(1711,9335169510015715664027),(1719,11437499272096421175318),(1721,122608969900166),(1722,133605092581515),(1723,1139536064279019708),(1728,139103993348266),(1731,117659959230487),(1732,8633913996085943459883),(1733,66526963794000),(1734,98967590600800),(1735,66526963761232),(1736,963872585039691799),(1741,360328655274328078),(1742,1630433370859986986),(1743,9150620988537844391975),(1745,1094500068206264470),(1747,1504258906229653551),(1748,1396163716999208998),(1753,968367938397724810),(1756,134702725259445),(1758,3154427926),(1760,19193520150),(1765,122601989398551),(1768,122408351372412926619615298),(1769,123315045737123898500644930),(1771,123617129618052973334986786),(1775,1094496770007195795),(1784,70375254491153),(1787,1818799),(1788,238047421841422),(1792,102815948292142),(1794,1121523865866567833),(1797,1414163272303001629),(1801,11437526291494759424041),(1802,767614100285683728870908674075),(1803,576517380843626510),(1806,110025605586145804856688682),(1809,19949415999091713996111887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189412883011659 0x2540e88cc7010e 0x1adc35c896f0cb2 0x77c115807d02be) (w 0x8ba04ac01500e2 0x74600a84ff04b6 0x95c27e8ab3071d 0x331c0ef81a50606)) (q (w 0x161a15ac01504a2 0x238c1c7850f0bc2 0x331c039825709fa 0x1f52180c01504a2) (w 0xad46de44f18cda 0x256038809503a2 0xe3a0e8c4f10fc5 0x19b402542b5865e))) (q (q (w 0x54039887513c2 0x2fdc444803a89e3 0x14ce1c7842106f6 0x11ec23f85f10a26) (w 0xc042a7856513a6 0x257425489af04a2 0x331c00a8803001e 0x144c29983028ae3)) (q (w 0x159423d847f0be2 0x26bc12883010a9e 0x1fd4007895d0952 0x5466385710cda) (w 0x20ec014803e8603 0x3c25184790226 0xa740a385ab02d6 0x11404b8d5f0256)))) (q (q (q (w 0x2e3c128825704b6 0xcd44dd84ff0c4a 0x37406b8301002a 0x13c404a80eb002e) (w 0x8ac0ef81ef0a86 0xfe038801500e6 0x11600a83310569 0x220a038c6530029)) (q (w 0x5403988750cda 0x1c204bc0eb012b 0x25c00b89af01ba 0x69436c86870572) (w 0x13f418180951276 0x1cc663838f053e 0x54128825704be 0x51e64586688257))) (q (q (w 0x8ac06e8071001e 0x5403984ff13c2 0x5ae14f803f0256 0x5403980eb13c1) (w 0x13fc0b58920856b 0x95c128803f0256 0x21c086416b802a 0xfc095825b0456)) (q (w 0x27d42ff816b002a 0x27840b586e7034a 0xfc039812b09fe 0x6e2086c01504be) (w 0x19c444b412b8a52 0x2e8c00b416b9116 0x26b400a80731b46 0xc3401f82f30dfe))))) (q (q (q (q (w 0x6440b5825f021a 0x24844f080bf0186 0xd1c27f8baf0512 0xa6c00a8073066a) (w 0xd4a0dcc08f021a 0x2262144c2e90442 0x5a198c88b0cda 0x95c02243018602)) (q (w 0xe3a022c10d002a 0xcc4144834504ae 0xa6c00a81b9008a 0x11f42874045821a) (w 0x436039855911c6 0xc020dcc3fd1045 0x27e45d180d701ba 0x7bc115801500e6))) (q (q (w 0xa260e8807d012a 0xc0603880dd13f1 0x17c430383ef0075 0x6e418080cf054e) (w 0x26b414483310242 0x7441c786dd00fa 0x95c12d82511276 0x11401f8015034a)) (q (w 0xa2604a8cc703de 0x1cc471810d025d 0x4840dc410d802a 0xe3c0e883310682) (w 0x88412b825b0972 0xa24663801506c2 0x8ac663810d0606 0x17bc01d410d807e)))) (q (q (q (w 0xd0c30a865e8243 0x16b42d5892106f2 0x4be4c9801509fe 0x13fc12b8a451241) (w 0x121a0dcc12f002a 0xd0c4904289866a 0x15da153c015068e 0x69428482370ef6)) (q (w 0xcc612b80148603 0x26ec09f89a5025d 0x4be00a84ff054e 0xc042878b8113e9) (w 0x1cc4f0822b0ba6 0x5427f81ef007e 0x5a209fc10d0662 0x5c4f08aa30336))) (q (q (w 0x5a600a80730762 0x27d40d2818718a5 0xec1d8801702d2 0x4bc03989e1027e) (w 0x5427f803f0816 0x10620b4c10d0662 0xec42f780170842 0x32344fa813f0076)) (q (w 0x8bc1d981690b6e 0x2784022812f083a 0x5427f833100e6 0xad4233412f821a) (w 0x248430585ed0842 0x306400b838104a2 0x8dc01d86d9132a 0x144c4fa81a50602)))))) (q (q (q (q (q (w 0x27840f78045007e 0x5427f833100e6 0x141c5c0413f821a 0x8cc36b8a490aee) (w 0x7bc01f822b0ab6 0x4fc00a833100e6 0x269410281b882d3 0xcc400a810d0ba6)) (q (w 0x4fc2db888702d2 0x21246bb4187825e 0x6e600a84ff054e 0x141c2bb8c0b0f05) (w 0x221c0c3803b0372 0x4bc09f85b702d2 0xcc40f78045007e 0x294c300412f821a))) (q (q (w 0xa9c1288921178e 0x5aa09fc01509fe 0x19742f884870792 0x8ac09f89f50a12) (w 0x1cc4f081ef008a 0x24845e3803b007e 0x23c097859304a2 0x5427f8331054e)) (q (w 0x121c0b5413f821a 0x19742f885db04d2 0x4fc2058d9b0ade 0x1b5c50d8bc70076) (w 0x8ac12882331242 0x27840f78045007e 0x23c097859300e6 0x43427f8331054e)))) (q (q (q (w 0x99417a403f802a 0x37e43a44045862e 0x10842c1410d834a 0x162c1df8308825f) (w 0x434232413f8b12 0x1e6c22c410d8702 0x61e4af803a82d3 0xc0c5c98a6b00f5)) (q (w 0x13fc04a819b034a 0x9441c7407b802a 0x13fc5b08a7502d2 0x520b4c529002a) (w 0x2f3c0e841b984a2 0x5a400b809704b6 0x2e4c18181a500e6 0x25e00a84ff012a))) (q (q (w 0xe3c303807b179d 0x96c12b80e103a2 0x18d45cd81b900e2 0x5a400b809708a2) (w 0x5427f809500e6 0x1b4582407b8a52 0x1ec1ba836f0456 0x2e4c0854097807e)) (q (w 0x181c01f807b012e 0x3e40ef8620812f 0x42a07cc095007e 0x42e03d803f0ab2) (w 0x17444ae80f900e1 0x96c0e880970216 0x13fc2da838f0c0e 0xfc03d85a3002a))))) (q (q (q (q (w 0x1ee00a81b904ae 0x18e204bc08f0219 0x25c04a40f980f6 0x13fc03d84fd0606) (w 0x5a04bc483002a 0xfc03980970b86 0x13dc0364097802a 0xfc1158375160a)) (q (w 0x1c2085c0f90ac6 0x2d845cd801701c2 0x25403980970216 0x3e4292801509fe) (w 0x2a32038c07b0c76 0xa9c3c4407b8b1e 0x331c00a803f04ae 0xcb4202409580e2))) (q (q (w 0x1e4c36f896f0466 0x23c529840b0f2e 0x9444908bc7012a 0xfc12b82a70b42) (w 0x25e0388cc7002a 0x9a40b58a07010d 0x17c403989e10bb6 0x24845e3803b196a)) (q (w 0x5412b82a704a2 0x1c401f8cc70b42 0x141c09f4097812e 0x294c205808f012e) (w 0x331c2d085b5012a 0x270204ac071007e 0x95c0958d070986 0x8ac3308cb504a2)))) (q (q (q (w 0x16d44b085a1002a 0x25e01f8071198e 0x5404b83350435 0x1c4663803f0456) (w 0x1c40e68cc6812f 0x24aa07cc097002a 0x25c28a80f9178e 0x1c466385a1012a)) (q (w 0x37da01fc015007e 0xfc365407189ee 0xfe3d98015802a 0x22ac1838095861a) (w 0x25c12b867c812f 0x546174097860e 0x42e00a86ba81f3 0xb22086c66713d1))) (q (q (w 0x4fe3338245047e 0x5a611182211681 0x5420a89c31369 0x6e6218803a82d7) (w 0xea0e6c2790075 0x17ac01d41d18c0e 0x86e288803a83df 0xea111c5d30c31)) (q (w 0x174c287422f9296 0x9e600a835e848b 0xa2a153c01506b1 0x54282428b8ba6) (w 0xbd600a8500856b 0x18ca180c6030075 0x543164303802a 0xc5e00a862e8613))))))) (q (q (q (q (q (q (w 0x10e2196c42f0075 0x10dc01d43318ba6 0xd4e00a8650868f 0x140a1acc0150c99) (w 0x54327435f802a 0xa06140803a86c3 0xea1c7c6050075 0x26c401d4285850a)) (q (w 0xf2600a89fc8767 0x14521f7ca5d0075 0x174c51f43fd8ba6 0x107600a8a188833) (w 0xea217c0151541 0x2be401d44319536 0x10e600a8aca886f 0x249a22cc015156d))) (q (q (w 0x2bd401d4467802a 0x11f600a8ad488f3 0xea25cc5d3167d 0x246401d442d885a) (w 0x140600a892489e3 0x2d22281c0151251 0x543324505802a 0x144600a89848a1f)) (q (w 0x24fa28ac01515ad 0x543dd4533802a 0x15be00a87b48a87 0xea2b8c8450075) (w 0x1ee401d45899092 0x16ae00a8b1e8b1f 0x2d922e1c9010075 0x174c2be45e18ba6)))) (q (q (q (w 0x17ae2e98a908afb 0xea2d7c5af0075 0x174c5a745ed9732 0x18062e98bb48bdf) (w 0xea16cc01505b1 0x306c01d4603983e 0x181e00a892c8c0b 0xea305cbf70075)) (q (w 0x5449746159742 0x188600a86d08c33 0xea316c9cb0075 0x14bc01d462f99ea) (w 0x12fe25f803a8a5f 0x1652319cc630075 0x174c6984595802a 0x14f62e9853c8c6b))) (q (q (w 0x34ca326cd5b0075 0x2afc01d464f8ba6 0x194e647803a8ca3 0xea32cc82f0075) (w 0x305401d45878b0e 0x198e6ba803a8cb7 0x1d0a332caf10075 0x13ec01d466b802a)) (q (w 0xec61d8803a89f7 0xea336cda30075 0x5452843ad875a 0x19ce363803a8ce3) (w 0xea33acae70075 0x542af467d9bbe 0x1a2e00a8c3a8abf 0x301a34ac90d0075))))) (q (q (q (q (w 0x5470b4697802a 0x192e00a864a8d33 0x2c9a357c01518a9 0x544d446bb802a) (w 0x1b0e00a87168d7b 0xea076c01501d9 0x174c10246c5954a 0xfc600a83f0840b)) (q (w 0x1a9a363c01517b1 0x5458746a78ba6 0xbfe17f803a8d93 0xfca368c5d30fd5) (w 0x174c22643f38ba6 0x1b5e404803a889b 0x2452062c0c50075 0x5403246d9802a))) (q (q (w 0x1b6e00a893280cb 0xea2d4c5a90075 0x22cc01d46dd927a 0x1b9e00a89588dcb) (w 0xea00fc015003d 0x5404646e994fe 0x16fe2df803a811b 0x34ea378c5d31811)) (q (w 0x543cf46f98ba6 0x5360a6803a8dfb 0x1a20fcc01503f1 0x541a54069802a) (w 0x127600a849c8697 0x14722abc0150aad 0x54566451d802a 0xe1e1c3803a8dff)))) (q (q (q (w 0x6aa104c5d30411 0x174c4b541ab802a 0xaf615e803a8ba7 0xea2323c6470075) (w 0x2eac01d43a9802a 0x73e0e7803a8e03 0xea1a8c01506a1 0x79c01d4105820a)) (q (w 0x72e0e5803a83cf 0x2842381c0151641 0x542474705802a 0xc8e00a8322891f) (w 0xea195c32b0075 0x40c01d42a18542 0x41e00a81068207 0x2f922a3c0150a8d))) (q (q (w 0x542b34709802a 0x1c2e00a8df08acf 0xea286c50d0075 0x8b401d470f9516) (w 0x1c4e00a8962845b 0x18a13dc01504f5 0xc9401d4063802a 0x114e00a8452864b)) (q (w 0xea221c0150885 0x5426a44cd899a 0xee101803a802b 0x3212101c9c50f9d) (w 0xb3c38144d58372 0x150c2848ae08e2b 0x21bc13482088e2f 0x229c0b0886e8e43)))))) (q (q (q (q (q (w 0x9a43824161914a 0x1c9e30b88828e4b 0x120c397c4d7085d 0x21d23a0c8750e63) (w 0x1d0e40584830c2e 0x2c643a4c5b1090d 0x1d24330475f866a 0x17ac1e284330516)) (q (w 0x25427b887916c2 0x17ac145875f10de 0x2d841e284f70866 0x1c9c038874110f2) (w 0xf16405848310ea 0x220440584830c85 0x169c2d882888867 0x64c52084868513))) (q (q (w 0x2c6420c829f0512 0x10cc441833514b2 0x1dc252428990f2 0x220424188790946) (w 0x1d0c441860110de 0x1c41e288750512 0x1bdc43640718e82 0xa2643a80711016)) (q (w 0xfea14fc36f05f5 0x15d40f285f70f4a 0x21ec2278717168e 0x14445048a5f1052) (w 0xdb439c85430efe 0x2d4c2b6887110ee 0x181c22d856d048a 0x21f217dc3930906)))) (q (q (q (w 0xbee43c82fb1482 0x2e941a182570969 0xbec1bc84510cbe 0x136c2f78593053e) (w 0x10bc44184d709be 0x120c43c88810c2e 0xa24437807110da 0xbee40588750202)) (q (w 0x21bc24186170095 0xbec40588750512 0xa2627083c08097 0x2204144844d1105) (w 0x12c3f684a30952 0x21e4038886d10ea 0x16142ae404b9016 0x137c438882910ee))) (q (q (w 0x11242f04071856a 0x1cfc038428994d2 0x22042878533126e 0x120c405804b002e) (w 0x21ec2278c9c80e3 0x14441f98a5f0c1a 0x12c00b88770512 0x16d42e742fb8c3e)) (q (w 0x1ddc17d43439482 0x21c443b84110e3a 0x1c41a184db09be 0x202c24182b50816) (w 0x1a217dc87909ae 0x22dc5cd887b1b0e 0x91417d86670b9e 0x5c43c80710686))))) (q (q (q (q (w 0xad420584d70096 0x14043ab404b8906 0x10ba025c04b00e3 0x15f2025c04b0906) (w 0xbee1ba83c709d6 0x220a025c04b10e9 0xc12025c04b0e86 0x54405d80d3053a)) (q (w 0x2ee224804b0266 0x120c4408077153d 0x5c6c3851c81a7 0x34c1f58b608783) (w 0xcdc44188e5029e 0x112405d833f0666 0x4cc43c8d451976 0x120c1e0872f0096))) (q (q (w 0x2ee025813310ea 0xc34199803f10dd 0x13b45a683eb02a6 0x4cc43c84a3094e) (w 0x43a0a7c0bb0096 0xcc425780cd0772 0x135c06b8cbb0892 0x21d4241842f0a3a)) (q (w 0x2ec00b804b0266 0xfac29b40cd829e 0x2a5c2768b4d0662 0x3345cd84ad0956) (w 0x21e409980bb029e 0xd0467140bb8096 0x336025886f06c6 0x1aec17985d506b9)))) (q (q (q (w 0x1392087c1e50622 0x21f408786c10ea2 0x17d42f988831476 0xc2416d82df0be2) (w 0x4ec41488770606 0x1e84440886d0096 0x143c34685111412 0x10bc1ec85430efe)) (q (w 0x14043ab84831556 0x189c364410f90ea 0x18844a1844e829f 0x141421f88830a56) (w 0x1a143ba871f1ba6 0x21c441488770d7e 0x14043d088750906 0xcc6188863682a7))) (q (q (w 0x140c16d82df02a6 0x43c2a7839f029e 0x2aac217840b07b2 0x14043838757019a) (w 0x21b443a84831102 0xad205dc7410176 0x123448280cd8eae 0x97c0f7410f85ca)) (q (w 0x21bc03b8278829f 0xb6e110865282a7 0xb961d683b10ba1 0x195457d84150405) (w 0x26cc22343378916 0x17442a78337113e 0x1f8420a834c866f 0x3234529833711aa)))))))) (q (q (q (q (q (q (q (w 0xd362ca88d4866f 0x1954048816f0169 0x227c4d986c88123 0xed41a68091016b) (w 0x5c19b840b1206 0x4c32e85f105ca 0x94c12882410442 0x163c0c982a9191a)) (q (w 0x269427784d70b5a 0x16cc44f4091832a 0x69403e823482df 0x1afc18487750aaa) (w 0x1b7c48988a11062 0xb4416a82030596 0x155c32a87610eb6 0x4c106816f0916))) (q (q (w 0x2f5c6cf407d8552 0x1f840758bcf0336 0x4c32e85f100fa 0x94c12882410442) (w 0xe4c26b85ad0552 0x5be245842e80fb 0x2694154807d002d 0x262c36d407d832a)) (q (w 0x241c0bf82b31456 0x4c0208307026e 0x16e43aa825f0cb6 0x2d4c06b80bf04a2) (w 0x299417286330a76 0x24403e84f70372 0x6340c982a9134a 0x11bc27585ad032a)))) (q (q (q (w 0x1f62d682db0b5a 0x1b22048c195040d 0xbd43fa889f059e 0x13ac04884831736) (w 0x14043ab819509ae 0x16b4237807d040a 0x244110853c8123 0x2d6c5a8407d80fa)) (q (w 0x7760ee81128123 0x1e643bc82ab0881 0xb1c16686c10d0a 0x81e2cd8352840b) (w 0x21e44d281b91409 0x31405f866c84a3 0x182205fc6030a76 0x1dc1838c690cc6))) (q (q (w 0x22043aa887503ee 0x181424184a316c2 0x14ec14286330be2 0x2a5c2898879017e) (w 0x13dc0dc84cf09ae 0x10542fe87ca818b 0x2b241af41f790f2 0x170c1bd887503ee)) (q (w 0xfbc26b83bf018a 0x18140dc84f7099e 0x29a2062c5130a76 0xa7c33086690afe) (w 0xbf42d485c30b7e 0x4dc30a80f50a76 0x120443c80bf099e 0x171a14fc1b909ee))))) (q (q (q (q (w 0x46414f888306b6 0x35c65d84cf1016 0x120c0dc84f70902 0x21e405f85c310ea) (w 0x20ac6a780c4853f 0x2a5c5b084bf0dca 0x14ec14281b909ee 0x5b2155c879017e)) (q (w 0xa42bc80a319d2 0x57406b80750902 0xbd43ab890502b6 0xfd425f86470906) (w 0x4dc27a861507da 0x10dc15581190266 0x2fc30281b909ee 0x28e2b884d710f2))) (q (q (w 0x1d8453289370e45 0x21d405182f509d6 0x4dc30a84bf0906 0x21e405f81b909ee) (w 0x94406240a389ae 0x13dc53180310a92 0x10dc43c866d09f6 0xc60dc85710556)) (q (w 0xc441586630ae5 0x18cc1f782ab0eaa 0x21e405f853b050a 0x46405140318ae2) (w 0x7dc21c40318062 0x185425f848310ea 0xa7c1df813706f6 0x2fc01885a9099e)))) (q (q (q (w 0x13dc43c853b0c0a 0x102c3a340318372 0x160443a8b610872 0xe2c1c68513078e) (w 0x13dc43c848106f6 0x16a41df80310372 0x16aa051c4bf0906 0x133c08c80a301ae)) (q (w 0x214a051c4f70372 0x14fc03a808f144e 0xf1c1c882bd109a 0xdec1d5845106f2) (w 0x30c240870f03de 0x28c415867d017a 0x133c1df811900be 0x6e427b88790b52))) (q (q (w 0x17c40a7405f8062 0x1f2c12d81528147 0xf9c5b084a30dce 0xbd43b08711077e) (w 0x135c241887910ea 0x93442940c380be 0x1b640ae87cb011e 0x24dc06183ef0232)) (q (w 0x120c43a82f50ec2 0x220a061c05f09ae 0x1ad44d586c71286 0x202c2c68ab90b26) (w 0x353c150866310da 0x135c26180bd1056 0x1c3c06b84bf00be 0xc410d8477199e)))))) (q (q (q (q (q (w 0x2f60dc84f70186 0x22c04286831391 0x100c20482f5081a 0x1ae4482896f0eae) (w 0xbd424a864a818b 0x14043ab87ab06be 0x2ae440584ef1106 0x3704429850d10da)) (q (w 0x21c44148877018a 0x35c1bd805f09ae 0x86c1c883930ada 0x1fb405283bf0b86) (w 0x17c4018818101e2 0xfbc1e68c1303de 0x12fc27b870f017a 0x29643a81b90186))) (q (q (w 0xd843d889371571 0x13dc38780d709ae 0x220c5bf880b063e 0xc42898389134a) (w 0x17c43c80c30b86 0x7bc12f8042817b 0x21dc43680bd0be2 0x202c0dc88711052)) (q (w 0x2694441887516fe 0x170c01885130712 0x29402f88790186 0xf2c11d885280bf) (w 0x2c2c33183bf00b6 0x150402f80c11056 0xc40dc80a50a26 0x35c2e1837b097e)))) (q (q (q (w 0x323427b80c30e1e 0x25bc2a140318062 0x1b344cb815c80bf 0x2f6c3418737010a) (w 0x394074871f1372 0xde45bc8882814b 0x102c052843b09b2 0x155c2c282b507b2)) (q (w 0x21e4438882910ee 0x86c5af8031002e 0x163c0488378817b 0x24610d8b5f0b42) (w 0x10dc2a783710a5d 0x1b142f880910612 0x266c48984610842 0x269c05e87570eb6))) (q (q (w 0x86c2668b931102 0x246018801710f2 0x114c2c2840d0149 0x20a443b8881134e) (w 0x25a4018801710e2 0x141c52b40a58a66 0x2942558701071e 0xc46c3843b065a)) (q (w 0x101a05ec51114be 0x1744205841b0af2 0x168c28385310a9e 0x10fc10e40c196be) (w 0x22044d380a50aae 0x25a439f8031002e 0x21e470240a58a66 0x3041bc80a50ac6))))) (q (q (q (q (w 0x14443998a5f017a 0x21ec6c388790a66 0x21b401885b50122 0x317c613409190ea) (w 0x1b1432d812b000a 0x156c1bc832d0b12 0x11cc27881d716be 0xdec1c0887b0436)) (q (w 0x16d400b88790122 0x1ddc28240058062 0xc241cf871d0123 0xf6426c8913014b) (w 0x34f421785110c0e 0x21dc29588e31102 0x91443a848310e2 0x18dc083868e817b))) (q (q (w 0x20a443b825b10de 0x1f2c280870710e2 0x181c21784150822 0x2e6c3f688750906) (w 0x108c3a740c190f2 0x30e43888770506 0x91406185b7116d 0x4ec24184111482)) (q (w 0x2e6c1ec88750096 0x220c43c8b61002e 0x120c303842f0182 0x306288899510ea) (w 0x21dc26c8d3d0149 0xf6443a848310e2 0x173c22640a59102 0x220c12680bc8187)))) (q (q (q (w 0x102c21784d70186 0x16dc30384150f96 0x242061c48310ea 0x21c443b8dd11a7a) (w 0x3c14440919102 0xde45a9824d0966 0x304048874f0876 0x21dc29582450186)) (q (w 0x12c09d887910e2 0xf64288891309ae 0x181c20a87cb085e 0x1d3a048c8750906) (w 0x1dc20e83f1073e 0x4ec438887701a6 0xf6428889130096 0x120c43a842f0c0e))) (q (q (w 0x59c37040c59102 0x13dc25180bb018a 0x181c060804b10f2 0x1f2a062c48310ea) (w 0x3c069c415049a 0x21d424186070176 0x2ee06080c50966 0x12cc05d81630dc1)) (q (w 0x120c303804b018a 0x198205dc0c110ea 0x12c279833f07e6 0x30c43d40c18176) (w 0x21f46c483bf0abe 0x1b406082fb0afa 0x13cc429837506de 0x1b605d804b1106))))))) (q (q (q (q (q (q (w 0x1ea048c091089d 0x1764283809116ea 0x21dc3a78445087e 0x13cc1e8813b10e2) (w 0x1b427b80bb0096 0x120c43a842f1106 0x181c20885111412 0x292036c8750906)) (q (w 0xdb439c8b470a12 0x22044898309073e 0x21c41e888770c0e 0x10bc26c85111412) (w 0x116c24188751a7a 0x21f203dc0bb1506 0x2d1c283807b16be 0xc241cf836d0e72))) (q (q (w 0x181c26c89131412 0x34f422d842f0a22 0x21dc24188811506 0x2ec1e8887510e2) (w 0x2f4227407b80da 0x1b405d850716be 0x2f4322887a8123 0x297c03d861f10fa)) (q (w 0x145452485111412 0x1ce46e887770122 0x21dc303841106da 0x21d4241842f09b2) (w 0x21c405d83d100da 0xf1c2d183f880db 0x10543e5806f00da 0x10bc30384d70816)))) (q (q (q (w 0x2ec43a804b0906 0x120c06986068097 0xb22025c04b10ea 0x2e4145406d83b6) (w 0x1be1828151053a 0x143a03dc24d19f1 0x912048c2b90dda 0x2966128c790402)) (q (w 0x7d205cc4c10615 0x244c17085e50a02 0x120c5c940bb8a22 0x30616882a6817b) (w 0xc5a061c9ab0a29 0x4a031c0630aa6 0x3ac12680c58d5e 0xddc1b985d1083e))) (q (q (w 0x18cc41b85270a4a 0x21e40c88197032a 0x53e29185290ca2 0x236c4ca8caf0439) (w 0x20dc0a785b70a22 0x65c34986330842 0x65429481910a46 0x15ec2008064829f)) (q (w 0xd5409985d303be 0x6941458619090e 0x4c0ca81970552 0x145452488df0a12) (w 0x54e0c88ac080cb 0x18f426b84831951 0x176c210863514d2 0x21e40a9825f0bbe))))) (q (q (q (q (w 0x14242888a0900ca 0x16dc46f88db04c2 0xddc33385b50b72 0x53c4668c710a4a) (w 0x1960cb81950322 0x3c41b80bb0ff1 0x65c0c88c7109ee 0x280433488e7032a)) (q (w 0x1fe205dc14f00ca 0x64463882e10136 0x1fe204dc195032e 0x126c27b847b01ee) (w 0x2a7c241870d0916 0x176c12f87290136 0x14443108a090842 0x153446d88df0a12))) (q (q (w 0x239c32780bb0a32 0x149c29285231402 0x644428814f119a 0x1c3204dc197032a) (w 0x65c0c88a9f165a 0x194473814f032a 0x65c63882f910a2 0x28040ca809b0322)) (q (w 0x214456c8c7080cb 0x223c0cb81950322 0x2544dd406580ca 0x65c0c88c7100ca) (w 0x25637d8065832a 0x21e43ec80810d31 0x16dc46d806500e6 0x21840cb81950322)))) (q (q (q (w 0x192040c0950b72 0x14ca032c08104b6 0x1b5447f40819a96 0x26e0328320812b) (w 0x2aba05dc56512b9 0xc07d82570136 0x1941bc409b80e6 0x54e03284a2829f)) (q (w 0x2a0b1c0651349 0x194003400b80ca 0x5b60328b60800f 0x240a0c8c0651481) (w 0x1942d7419580ca 0x7be0328b9a832f 0x28f20fac0650f15 0x19469b41f780ca))) (q (q (w 0x6d603281b48437 0x1992128c06514c9 0x194336426180ca 0xa1603285e88507) (w 0x1b7209cc0650271 0x1942fe428980ca 0xa7603283a08517 0xb2214fc06505a5)) (q (w 0x19457942a780ca 0x10603280408557 0x3812159c065079d 0x19448d42bd80ca) (w 0x72e03281ca8593 0xc9209fc065027d 0x1941a142d380ca 0x2fe03280be85b7)))))) (q (q (q (q (q (w 0x1a6a032c06500d9 0x1b611e83630486 0x10f40588b110851 0x22c1c080690102) (w 0x2061e485ab008e 0x1b22058c1b508e9 0x1ccc2e241b5855e 0x9343e842e58a66)) (q (w 0x5062d2814085f7 0x5042c882471a69 0xc2e1898e0a8283 0xd94201841505f5) (w 0x2164458805f06ce 0x21c44f405f85ca 0x13d453442e591ae 0x15b4537849c85f7))) (q (q (w 0x1fd406e85aa863f 0xc96309814e8643 0xcde215844b099d 0xce46418be1054d) (w 0x62a19cc5bd03fe 0x2e8c15c8da9008e 0x17c49b86ed15b6 0x35c1618d868317)) (q (w 0x6dc236854a867f 0xcfa1a1c5610cce 0x6360c684f70766 0x5cc0da8877003d) (w 0x143c357808f046a 0x6d602f85430d12 0x154429883970611 0x5e4139883e869b)))) (q (q (q (w 0x904007417982e6 0x1d4032863c84e7 0x24dc2f686671746 0x29d425a40658a1e) (w 0x13dc007801700ca 0x19624182730bda 0x3e21aac9370a1d 0x1f5440a888b023e)) (q (w 0xd6e1aa83dc81f3 0x29c1ad845301f1 0x30843e5435d89ee 0x3c2d580d701d6) (w 0x1f3a1b2c4f7014e 0x2b4c3e58073077a 0x47c1b287db0702 0xd7467d84150f9a))) (q (q (w 0x13dc053835b0916 0x1384485435b81f2 0x904029435d921e 0xd9653a8bbb00a7) (w 0x2b6c06b82c10af1 0x47c55c80d504be 0x1f343e287d70086 0x17c67d841519f2)) (q (w 0x49c29682b486cf 0x205c406880502ba 0xd7411c84e109ba 0x13dc053836706be) (w 0x17c287893701f2 0x1fc1f080988473 0x1a7440b87c30e9e 0xd7c11c86410a1e))))) (q (q (q (q (w 0x3e415a84850912 0x26602f84f7014e 0x2143e287d70059 0x35441380e901ca) (w 0xb602f811f1572 0x20b4015807f10c9 0x17c016888d0f9a 0xad41af809909be)) (q (w 0x24dc07c84f7014e 0x58c2e7402d8a1e 0x10541b284ad03de 0x199c11c802d0816) (w 0x1c41ad80f9001e 0x26d406a8d90805b 0x13dc053845700fe 0x123415a4071805a))) (q (q (w 0x1c61aa80708133 0x1f343e183550c35 0x29c01680710f82 0xc4c01f407189ee) (w 0x9dc27b801681f3 0x18f40eb84748473 0xd6e02f8a7a83af 0x3c425484f7138d)) (q (w 0xaee27b82ba86bb 0x181a1b2c4f709a9 0x9421b3c6ff07fe 0x2dac2ca425181e2) (w 0xac0d6840d0702 0xd9c34086830d9e 0x16ac1e481270116 0x17c29987330d5e)))) (q (q (q (w 0x28521b7c1c9035b 0x17c000437180be 0xdce02f86808003 0x278a1bac05f0d05) (w 0x17c3a7437780be 0xdb602f836c86f3 0x26e21c4c05f0e39 0x17c38f438b80be)) (q (w 0xe3e02f8676871b 0x2db21c8c05f0cf5 0x17c5ed439380be 0xe7e02f8bdc872f) (w 0x35021d0c05f0f49 0x17c6e843ab80be 0xec602f8dd2875b 0x284a021c05f0085))) (q (q (w 0x17c33c43b380be 0xee602f8b1c876b 0x192a094c05f0251 0x17c42043bd80be) (w 0xf1602f8e228783 0x272200fc05f003d 0x17c0f643cb80be 0xf3e02f863083db)) (q (w 0xaa0bbc05f02ed 0x17c191402b80be 0xf7602f85468647 0x16ea137c05f04dd) (w 0x17c34743e180be 0x55602f815487d7 0x20200ac05f0029 0x28c233405f80be))))))))) (q (q (q (q (q (q (q (q (w 0x1cc67140818a06 0xfb627b870e8147 0x26a05cc0730171 0x64c0b4409b8012) (w 0xfbe039872a82d3 0xcda0a0c5b90281 0xbbc119433789ee 0x1c4436f815d0c6e)) (q (w 0x8ce0c1850f135a 0xfc644280ed10dd 0xfce007807b11ad 0x2dac244848506f1) (w 0x150c4b785951556 0x1a21bcc5010eae 0x200c08883f581be 0x23a407c837907e6))) (q (q (w 0x29c46b8073115a 0x11921bcc2e909ee 0xe40af899b07fe 0xfce06f88ff1662) (w 0x200c06f807b0189 0xd9c0af43f9814e 0xfe45558761126e 0x29c401811101be)) (q (w 0xfe603988ad05d2 0xde64798d0306f1 0x280c0bd84550e51 0x5ee00786b308ea) (w 0xde627b83791191 0x67c6b989d313c9 0x5ec44c83790a56 0x22b20cfc00f0d66)))) (q (q (q (w 0x213c474824902ee 0xf2448788831132 0x13dc464888301d6 0x232444180eb018a) (w 0x274c5cf437989ee 0x2764273837b0702 0x3c04788030222 0x3ac46b86670026)) (q (w 0x23ca1fdc8c91106 0x3ac034440180d2 0x11ac12687e28807 0x102644180eb11e6) (w 0x214431d812b15ed 0xf2408c890f047e 0x23240758ae30b56 0x181a095c88307f6))) (q (q (w 0x1024095848300f6 0x13dc464837907f6 0x6f423a412b91ae 0xde646480df0802) (w 0x8944288db909f9 0x43c20584e70686 0xfe444c83790026 0x4ac0cf88030222)) (q (w 0x4ae46b84f71192 0x3c40183f3021d 0x235c04a88c90026 0x1d5c03d8656821f) (w 0x1cc456810f11fe 0x13dc46b812b012a 0x16cc441407b8a02 0x1ec09588ff021f))))) (q (q (q (q (w 0x4ac12588ac8257 0x200c1aa89528257 0x4ac009800f011e 0x133a03dc07b1106) (w 0x40c05f412b8372 0x14cc2eb85828207 0xb5c070848f08ce 0xe541ec862a833f)) (q (w 0x2642178047003a 0x14043ab895315b6 0x1cfc0708463135a 0xb7c33f40998a66) (w 0x11a401f86c9064e 0x2eca193c5010e0e 0xab42d543798786 0x7ec1a942ad8cd6))) (q (q (w 0xe3c33f43c3863a 0x45e0f7811687b3 0x276210fcd35043d 0x16521f9c381091a) (w 0x11c429943f9881a 0x102c11243fb8702 0x102610c8c808803 0xdfe0de837f1841)) (q (w 0x103420283d50b29 0xf21eac5330e66 0xe44035403d870a 0xe1606e86ae80d7) (w 0x10160c0817f0c5d 0x106627b8a93029d 0x138a20dc4f716cd 0xa8c10a441d8392)))) (q (q (q (w 0xa8e1b1863b14ea 0x12a431e84f704fd 0x3c404d875284ff 0x26e27b847b12e6) (w 0x10845128add11f1 0x145450d81650136 0x1cc43e889304d2 0x1b4c70981f08137)) (q (w 0xc6c1da83730cfe 0x7e407680450092 0x35408f80e701c6 0x2072024c2691572) (w 0x210c44980490136 0x24dc039887d11ba 0x23dc287868d0dda 0x26e567804984fe))) (q (q (w 0x138424b84930779 0x23742f9861700ae 0x44a02bc5010f56 0x1d4c05b847f0052) (w 0x17409a89551b66 0x23e43348b8f1382 0x23dc27b825f00ae 0x26c40e804904fe)) (q (w 0x11ec21083a88053 0x1744aa8db30be2 0x13dc3348b8f1382 0x1bc429c847a816f) (w 0x2dc0a384f70a2e 0x2de27b8073066a 0xa405b805711f1 0x23dc024809b103a)))))) (q (q (q (q (q (w 0x96c3ee402984fe 0x15e30384150093 0x852014c0290906 0x10543ee824f04ae) (w 0x1814009808f04f6 0xa427b8df70372 0x16aa014c5ff0a26 0x21f401488c301d6)) (q (w 0x13fc111409b80e6 0x4240a8865f01a2 0x47c40e81650692 0x2de449809b0232) (w 0xae42ab831b0839 0x1a1c3ab8a47008a 0x1ad435b890512ea 0x207408f8ab904ce))) (q (q (w 0x210c05b84d709de 0x3ac080835711ba 0x224c13480291186 0x1072022c07310fa) (w 0xf0c15c85570632 0x26ac3438757148e 0x1ad435b890512ea 0x9a40758adb133a)) (q (w 0xc74103836c816f 0x34617384e30de6 0xa5c06ac29906c1 0x121424480d181a2) (w 0xae42ab82f50392 0x26ac34387571ade 0x9a435a86b7120a 0x17e424283ba81db)))) (q (q (q (w 0x3ac35e40f18846 0x1cc43e80291186 0x3440e480908213 0xd5c08080c30212) (w 0x9a402288f901e2 0xa446180eb1126 0x210c46e807310fa 0xae400d83728123)) (q (w 0x1d8418e86ed030a 0x155c16a82cb16e6 0x3b45d180c30122 0x40405b8125024e) (w 0x9a402288f906ae 0xa446180eb1126 0x210c46e807310fa 0x3ac449826908ce))) (q (q (w 0xa4461807310fa 0x1f7412480128123 0xe5c1f08089016f 0x210c244802b0716) (w 0xa446180eb11ba 0x18aa061c07310fa 0x34615a8395003a 0x11c075823118ae)) (q (w 0x25a439f899d18c2 0x30c134876f0dd6 0x31844ce86eb135a 0x3c446e88430ede) (w 0x21f4075889304d2 0x137401488c300e6 0x3b602288f90122 0x1cc43e80c315b5))))) (q (q (q (q (w 0xd54061c0291186 0x3ac449826901e2 0xa4461807310fa 0x11447c809109ba) (w 0x11941ff82b481e3 0x1adc48289950eae 0x315c06884648213 0x49c299873f12d2)) (q (w 0x3ac078810915b6 0x237442180291186 0x1374039887d1126 0x34602288f90122) (w 0xac23283950569 0xa8a078c4dd0762 0x120c24588f7047a 0x8c0d184650026))) (q (q (w 0x21f401488c301d6 0x1a12011c16500e6 0xe5c523831d0632 0xae40e480f10046) (w 0x25d434389950eae 0x2e8c35a86b7120a 0x207404880ed01a2 0x9a402288f90086)) (q (w 0x3ac46e88431126 0x1cc43e80291186 0x10e20b80488047 0x5146d486870d59) (w 0x23b43ee80670352 0x2b8c12a82e70d0a 0xc341978215038e 0x98c4df83050192)))) (q (q (q (w 0xd5c46e884304be 0x1a8c080807310fa 0x23dc567881d0dea 0x2e8c00d82b8808b) (w 0x12607589051312 0x724173822701a9 0x19e075876f0572 0x1e60448079016d)) (q (w 0x10c343838900cd 0x1d5c5d1835f0d6e 0x11402487ab00f2 0x2b3c40e811b0756) (w 0x120c242848b0912 0x21f41ab88dd1086 0x23e4461810100e6 0x4640148023010e))) (q (q (w 0xdd2022c6f50136 0x11940238425003a 0x24dc4cd8ba318ae 0x3ac17a87610eae) (w 0x1cc43e8843008a 0x11604d80291186 0x126014816f1185 0xc340a283e306a5)) (q (w 0x97c13183050192 0xdcc34f86ef00ce 0x26ac5d18079071e 0x1d6449b86b10dda) (w 0xac021835f0ec2 0x47408d842f090a 0x1140248acf103a 0x21f41ab88dd1086))))))) (q (q (q (q (q (q (w 0x23e4461810100e6 0x4640148023010e 0xccc03740458136 0x135c270881d02ca) (w 0x23e404d8119008a 0xa40398023010e 0x90c11e82148047 0x54406780c5008b)) (q (w 0x21f401488c301d6 0x138440e816500e6 0x3ac062404989ae 0x85412188c300cf) (w 0x21f402483450682 0x138440e802900e6 0x1be08c85aa8093 0xa446180eb0092))) (q (q (w 0x21f2024c07310fa 0xa4461807300ce 0x23e40118105008a 0x30a022c4d70092) (w 0x16541fb89ad07b6 0x3ac44985330792 0x1214022807310fa 0x23dc31d85f111f2)) (q (w 0x120c01488c30916 0x10c1ba802a8093 0x165402380790236 0x237442183c90b56) (w 0x114039887d01d6 0x2b3c40e80291186 0x122c47b86730092 0x120c01180291186)))) (q (q (q (w 0x22c1cb402380ae 0x127c04c847c8053 0x210c6fb84f71186 0x1ff4039887d11ba) (w 0xe1443e40438046 0x4c01187fd00e6 0x13c24e40238086 0x9f44454043809a)) (q (w 0xe4a022c89f10ea 0x1c2024c0e508ba 0x94c25e84ef0812 0x13dc08885ad08de) (w 0x76c0ab404d8fea 0x19e3f4805789ee 0x4442488611009a 0x124431d87f509ee))) (q (q (w 0x103a026c48309ee 0xa41bb407988aa 0x110c1cd83b1024e 0x1fdc03987f1062a) (w 0x1eac29989ad0fce 0x24627b87f30a02 0x35bc15c812506dd 0x1fb46c3826915b6)) (q (w 0x26b43f387f70122 0x1fcc28786ed0a66 0x36e431d409189ee 0x26e12987c08133) (w 0x26453a87e90e16 0x122402680910942 0x13dc24887f50fe6 0x7cc00940b78906))))) (q (q (q (q (w 0x1f9402482ab0d5e 0x2dc27083b109f2 0x1fdc04c8a750fd2 0x128429987330fce) (w 0x1fcc244804d0122 0x13dc3fa84830922 0xeac206838c816f 0x19a061c4b70356)) (q (w 0x4c64180c31652 0x2e8c35781190116 0x2dc3f68d8715b6 0x14cc4d680910942) (w 0x1f9c3fb84910906 0x1fcc3fa8489090a 0x19e026864109ee 0xd6c024873704b9))) (q (q (w 0x13741d884f90716 0x1eac09381250886 0x14041cd87330e7e 0x1cc3f883150a66) (w 0x12143f387f70906 0x1343f987f50912 0x1fbc27b849100ce 0xec41fc838c8123)) (q (w 0x16ac1e4808b072e 0x1fdc3f780911b0e 0x1fd424484850fce 0x24627b804d0fe6) (w 0x31dc0998b01096d 0x1fa205bc28109ee 0x17b43f880b703ae 0x1343fa848300e6)))) (q (q (q (w 0x24403384f70922 0x1fd40b5809a816f 0x26e27b80b71b0e 0x4cc19d82890189) (w 0x12dc270809a8187 0x120c2f687e90186 0x19c04880b71b0e 0x1fd402684f70922)) (q (w 0x26400b404d80ae 0x442033c4f7014e 0x75c0338837131a 0x1342468017014e) (w 0x24624184f70922 0x31dc09a81370311 0x41c342407980f2 0xd7c55e840d0796))) (q (q (w 0x1cc44e88bd106a 0x25a4106848d002e 0x14043d587070a66 0x42c06c83ce8137) (w 0x7cc00986af011e 0x26c06384f90556 0x44299873312d2 0x20dc048864100f2)) (q (w 0x20d445e806703ae 0x123424c8017014e 0x13427b84910906 0x1d45dd813e8023) (w 0x19c56c807a80cf 0x1abc4d6801303aa 0x120c44585330792 0x37c039889f0922)))))) (q (q (q (q (q (w 0x19e27b88bb009a 0x19c04c898d1b19 0x4424184f70922 0xf240dd81428123) (w 0x24435780790026 0x37c03380991b1a 0x13424884830cce 0x19e27b80111176)) (q (w 0x22ec17282cf0695 0x1b2048c87509ee 0x75440a889f02ce 0x26b408f801302ee) (w 0x222c2998321070a 0x22ec07088cb1072 0x97c048406d89ee 0x22ec070850f08ce))) (q (q (w 0x21d427b82e5059e 0x2ca41f287148123 0x320c1258d8d113e 0x1abc19080130232) (w 0x21d4070806d0122 0x134248848300ce 0x15c27b80111176 0x1abc08c8e008023)) (q (w 0x2cdc31d404d8b56 0x10ba033c11900af 0x2a7c464806d827a 0x231c45d889d05c2) (w 0xf22048c07309ee 0x26e46a809986ce 0x31f201cc5010071 0x1bfc04d80390172)))) (q (q (q (w 0x24403984f701be 0x26443a40918022 0x5c6c3809b033e 0x24627b80110122) (w 0x37c03482d311e1 0x31427b88c70022 0x24427b88c701be 0x2de170806c8137)) (q (w 0x204c0998c230245 0x4405b807b0ad2 0xb8404880a70502 0x26c27b8073113a) (w 0x140c3248702816f 0x31617080c3885e 0x1ea063c3f51149 0x4417080c500da))) (q (q (w 0x1b405c80c680db 0x1cc008809b016e 0x26e277881480db 0x1b444f803911a9) (w 0x4bc040403980e6 0x4404c406d8a66 0x2de6c380170103 0x1b205cc03909ee)) (q (w 0x2e443a88d505ae 0x5c04880111b0e 0x1fca01cc4f70072 0xe43fa84f70102) (w 0x135c129854480db 0x4c1ee842f0f82 0x1f9c3fb8c21036e 0x20616080390022))))) (q (q (q (q (w 0x1984110828d0fd1 0x363c25d840b104a 0xb0404083fd12c2 0x361c06b8667067e) (w 0x20043fa80110b42 0xe43f8803909ee 0xa143e0408180da 0x734303840b082a)) (q (w 0xe43fa80110582 0x13dc0368d8701ae 0xfac01f406d8102 0xb7c2178d8f0822) (w 0x1fdc0088a9f0103 0x2463fa88010fce 0x1f9c3fb80110101 0xe403d87f51002))) (q (q (w 0x1fd4036807b0186 0xe43f888010022 0x2066c3809880db 0x13dc3f987f500e6) (w 0x1b405cc0110072 0x1f04412828a80db 0x361c20a84d70582 0x264303842f01ae)) (q (w 0x1fd427b87f30022 0x24440140c38072 0x24601c87f10186 0xd6c0cc804302b9) (w 0x1b34072838107fe 0xdb43b287390132 0x26b439f84d9075a 0x14cc217840d0822)))) (q (q (q (w 0x1f9c3fb80110c0e 0x2443fe84f70fe6 0x1b401c80c31006 0xe605c80390fea) (w 0x10bc02684d703c1 0x5c01c8011007a 0xf627b88bb014e 0xbc40c881d70385)) (q (w 0xffc30c406d8eba 0x1b446186070792 0x263405884750336 0x29c00b80390022) (w 0xff427b88c11176 0x1c4c1a7403d807a 0x444c682c10436 0x35c45d80a7002e))) (q (q (w 0x10201ec03d09ee 0x96409982ab1612 0x1c4c30b87d31026 0x29c01e88c91176) (w 0xf600884f7002e 0x1a4416e80cb0069 0xdf407c82d90d42 0x41c88279136a)) (q (w 0x26441c889f1116 0x11c23184250846 0x26b439f8707003a 0x1bfc2d583c90d52) (w 0xf406f85330a02 0x9141bf40018022 0x13419c88cf0162 0x1d4047801300d2)))))))) (q (q (q (q (q (q (w 0x16ac1e480990232 0x37c01c80110002 0xb3c13c4001807a 0x264383889f10ea) (w 0xf406f80010a02 0x2c407e40018022 0x1a541a3874b05fe 0xa0401c8301030e)) (q (w 0xd627b8017014e 0x77c0a681d30025 0xb040cd80fd1ab2 0xa0401c80b108ea) (w 0xf627b8017014e 0xd401e864d00f1 0x13dc00b80a70072 0xd406b82fe806b))) (q (q (w 0x427b8017014e 0x19d40e68b16806b 0x53a01ec13903a2 0x33cc31c832d076e) (w 0x236c2f681d108f2 0x10601c84f7007a 0x5c464d819502d1 0x94c1128b9300e2)) (q (w 0xcb4380406d8072 0x44034804080f3 0x264467404181be 0x1041a1809180d2) (w 0x37c01c801109ee 0x242020c001006a 0xd406f801100da 0x1bc63b406d8082)))) (q (q (q (w 0x4020806d0502 0x112020c03501be 0x26444f8875059e 0x161c6c6406d81be) (w 0x1cfc23184210132 0xe4008806f8a66 0x21d40cd818a8163 0xdec04c801d0a96)) (q (w 0x24439f856108ca 0x199c299850f0792 0x405880390022 0x10403682e901be) (w 0x132000c011006a 0x104036800101be 0x4e2000c011006a 0x181a00ec4750362))) (q (q (w 0x76468740358802 0x297c06b833f0083 0x4427b851100d2 0x1b60348d870072) (w 0xe4008872f039d 0x1b3439b838a8163 0x25bc5b584d90822 0x150c2178607132a)) (q (w 0x1cc05b40b98a22 0x9240ea40b789ee 0x24dc05b86af0026 0x1cc27b8d870a1e) (w 0x8c46840018002 0x35c6878d868047 0x156404c803909ee 0x13dc3f980390022))))) (q (q (q (q (w 0xd43f440b78002 0x401c80110686 0x1fcc008808109ee 0x1fd405b800109ee) (w 0x13c1fd40358002 0x8741b4808502ba 0x26544b78b6b0822 0x10bc30380e9126e)) (q (w 0x1a428785110a86 0xd43fd80b78702 0x1fcc3f387f70022 0x30e00087f509ee) (w 0xe4008803d0101 0x63c00084f70fe6 0xe04036403d8326 0x1fcc008803d0ff6))) (q (q (w 0x200a01ec00109ee 0x63420584d705b6 0x1a4303842f0172 0xe043fb80390022) (w 0x1fa427b80010fe6 0x200a034c001007a 0x4403480b10172 0xe0406187f50fee)) (q (w 0x13dc3f980350ff6 0x9640e540698002 0x105426b88030f82 0x144c303842f0172) (w 0xe043fb80390022 0x13dc00087f30ff6 0x30c01e803500d2 0x8a2000c0010fea)))) (q (q (q (w 0x57c03a810d1406 0x16420740118002 0xfc18681bf057e 0x5c053889d037a) (w 0x29201ac00109ee 0x279c0df8c2101de 0x13dc333815f00ea 0x308201cc1bd0002)) (q (w 0x4007803901ae 0x122c12685988073 0x26b401c89a71746 0x3c27b80350a66) (w 0x26b401c80b50002 0x26b401c403d8a66 0x3ac06940398a66 0x400780990c0e))) (q (q (w 0xf401c80b50072 0xd6000800f006a 0xf602b8c83054d 0xf201fc0bd0069) (w 0xf440f7803d8cce 0x5dc0d983691116 0x21d41bd838306fa 0x11c44f88391196)) (q (w 0x1bfc231811900ea 0x3c2d583c90132 0x14cc39f80350002 0xfc27b8039002e) (w 0x3ac0258b92807f 0xe400b8035007e 0xcc40c2403589ee 0x179c0af80e906e6)))))) (q (q (q (w 0x49c3b08711126e 0x105422c8657024a 0x20a443b85790f96 0x29c07b82c88073) (w 0x13dc00b800109ee 0xce409685d2807f 0x15e0ff84b10992 0x309414f80ef0749)) (q (w 0x24c000866704ea 0x16639a80010d66 0x9dc4d38877016d 0x14cc4d683c91746) (w 0x1a62888a5f02f2 0x5642cc848b0121 0x164034c35100d2 0x13dc39a8241007e))) (q (q (w 0x4007803507fa 0x3c02c80b480db 0xd403683fd0002 0x20607583a680db) (w 0x4052c24d001d 0xc92036c06d0163 0x31ac15e863b0ac6 0x2f600085cd03de)) (w 0xbc40bd824d00ad 0x16202bc3fd0002 0x25fc3ed4059849a 0xc390f6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1826968),(2,8670807484237389152279),(3,98967590600839),(5,98967590600843),(6,1121499123834839191),(7,14966702233),(8,708169106985587571336378630166),(9,1425454),(10,309517352276634317415055220770),(11,14362787926),(14,9187320822455069958316),(15,15975330763532491046926),(17,15705055338),(20,1842004685469474831),(21,15052993577442018517068),(22,1004404981955240080),(24,118209714733110),(25,569517707998417786829486104726),(26,127008559857779),(27,76471642491624498616574016),(28,30242857870700571154309146187187798068),(29,100617461874802),(30,616561545148398601667641294990),(31,1004398935714906198),(32,886440330512926861823436447814),(33,58830448975883),(34,7084387493897159770134),(36,123624987881505272054956055),(37,119309226369078),(38,12550774806),(41,810744151469588496),(42,11142315362309506523183),(43,75264303276675832007221363),(44,1058470172212781231),(47,513466988207816726),(49,556764428534058034280722450209268826562594),(50,9187482951490087043161),(51,1121515067021893659),(52,614087780616202655379936256087),(53,212942008510136900825406062598),(54,1117021915170996339),(55,616550663192622989585234452502),(56,122608030023824),(57,1581239),(59,1116998272919207993),(60,136904366006386),(61,16913260668),(62,16979959863),(64,11437499287489785290790),(67,139102583791803),(70,91282533493061179851268110),(72,126449743486998),(74,1135043459901522009),(75,1116995523334848632),(76,53332220239894),(77,139103052759068),(78,1135043455740772441),(79,563016481593196636),(80,139103992979549),(81,12953485366),(82,14966530193),(83,14362820694),(88,1826961),(90,136352328237152),(91,34760417793613067897724962),(92,37783138171019262444625990),(93,136903627448473),(94,9187482963586930016314),(95,1017931725769457778),(96,1441218405574606903),(97,10552573538141381378135),(102,226505905602640),(124,4362559517),(129,1017931725500735602),(133,385050),(135,1135007169977983041),(138,111061009932371),(139,9187397371002539376776),(144,124258908258418),(148,17530678889124769464139782),(149,999920077984972914),(156,100617394946216),(160,1058456975187501226),(165,121508719665298),(167,14228750536),(169,119311441690777),(170,2028481147634191950828891317288966),(176,7261682063566002567025611843829807),(177,16980353224),(182,136903762043084),(187,450395700824825890),(188,196828017123363),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,3506368),(194,14905419600110310195234),(203,1139547609084002418),(214,2028481147029101878752365689094162),(215,3408064),(217,1121523314097250473),(218,12214345775),(220,14430134386),(224,9150449853955188408377),(226,1035927981128999046),(230,100617462112370),(236,1612416770911297606),(238,70427898675125208245993606),(243,1139531664151781490),(246,307042076919304344603996602374),(247,136903761952921),(250,98968060395688),(251,1139532765609935048),(253,1414190210337841178),(257,9150449851753615007760),(258,33801217365467661710456948560858443338369357676578),(260,70730646814484620961644594),(261,1053944578930204810),(264,9335110971466762797228),(269,842273747646120104),(270,1540287703315832914),(271,8781708636060934045864),(276,100615112966278),(278,623996741539576004203577925746),(279,842271545871089778),(281,864726866542845966),(284,1035950522056359959),(290,15705333875),(296,67103537417881881115041939),(304,1139547610761724018),(311,143617366974359995321851920390),(312,11289920813158069854226),(313,14966694041),(314,824258249356419210),(315,1035927976699158551),(318,292766415130648598),(320,102816619585650),(321,118207835979890),(323,837769598330101906),(327,117660226871319),(334,12953485483),(336,1058464120469282930),(342,270248417060904986),(345,98967590600871),(349,1121514518809354390),(354,9150404801458388541468),(356,842273747377684630),(369,2028399433919380983149711151349784),(379,12618608874393092939858),(380,74960116241692341310070841),(381,76170960711863813679972508),(383,102816619348082),(384,139104933027954),(385,1693419987324829752),(388,1693419988130267224),(389,1414166021082071069),(395,1693419988130267192),(399,69520318695538267999698986),(401,15054128499942016950360),(403,14315236417679198265378),(405,6862796847897752903769),(411,126458267345050),(414,1139531665762771132),(419,14161174642),(422,113652235457531251960594505),(424,100065222516762),(428,1711436585663037500),(430,136903627317395),(431,193520556802128),(434,1053960520640577650),(437,29922832695026112912244742),(440,264949393471234821048244518918),(441,1823976541990764550),(442,1841990940500246534),(443,15090724729618878808074),(444,1630361895557357579),(451,136904701288562),(452,1824012830304206920),(453,1747451636638908488),(454,1837523629186318408),(455,1751918947952836614),(459,1842004685469474822),(460,108816532174561988472799270),(463,255045873156951779398740230154),(464,299613227610234533879222730786),(466,100617059377302),(468,63779392602162),(470,14942425704640249831496),(472,15053106169082507141192),(473,1823983689890152463),(474,1751930493898776586),(476,1751932692922064902),(480,34456525915544701768908806),(482,2139975450332613459983),(484,180238),(489,1630361895557537869),(490,6510190606),(492,247603725516224686323537100806),(500,1612345298024603689),(502,118761685434482),(503,549708852911251646710138282073),(504,58035302350015978734583834),(505,463924093771784206),(509,56630687907854),(510,15436898419),(513,56630755123255),(514,76171477031510404481728626),(521,37480390175748646505087004),(524,968390482211733654),(525,972895730301067417),(531,1522263958689046546),(534,1139534964968824946),(535,6510313560),(536,1017928977057505394),(538,8634112156672665083962),(539,9298276030116244635762),(544,921139219441970303187357696050),(550,139104865591411),(551,8634112154473641828406),(553,66526963753040),(563,30790016974870),(565,463924093771759633),(574,48384350666807),(590,58830449360938),(602,819754099772031030),(604,9335169523761758765171),(613,12885286934),(625,2434136759790973803798492227059736),(640,413),(645,2351296),(647,432),(648,420),(649,15705358563),(650,416),(655,37480722140563735033741346),(665,428),(669,124259243802738),(673,424),(682,1621353597059530792),(683,1585333595798208599),(691,12987624847057311547472),(692,4612122915974116999197),(693,1540347077950373975),(695,32438948806682),(696,124259646742642),(700,100065222246415),(706,193522167455817),(714,6510313552),(716,136349106503695),(718,175929981149239),(719,1639378441399271468),(724,120960709116018),(725,213014),(729,8120705079),(735,1139547610090717298),(737,118761685827698),(740,15772262570),(741,122058072596577),(753,12322888965331752198158),(758,136903694655602),(770,124259243827314),(771,6510280784),(773,1121520564580032626),(775,14899740855),(780,517972787932479526),(782,1135043461982617780),(785,12987070844371909402653),(786,1139516821147566234),(789,2028471242300489109506482273075206),(790,1139547610090455154),(793,134155586953330),(795,21475369020),(799,8486367065094702358570),(803,1121514514984001650),(809,1139547610761625714),(812,139104932921458),(817,118208976740466),(821,32989308665882),(823,68723839295544),(824,481918149437308975),(825,139104932790386),(826,1121520564311597170),(831,14315123789751604543522),(834,15089887040847405711394),(835,3449143),(836,3481903),(837,3154460710),(838,3547451),(843,206716307021912),(844,56628540203022),(850,1117010367815032890),(851,837770147750289523),(853,1818670),(855,385046),(857,100617059246215),(861,32989308600346),(865,180241),(868,532536),(869,1581102),(872,76473708734156024967446643),(875,9150643486745980616818),(879,3547439),(884,842273747041992818),(886,3547447),(892,1135041810433212531),(894,1441187618846343197),(897,4362567736),(898,481917599077490714),(900,481918149437284378),(901,6510313489),(907,517973337956999210),(908,3318099),(909,3318109),(912,579425458704555253046377447483),(914,4243233054552609906714),(916,102816284008587),(918,3383631),(920,14832836705),(921,3514703),(922,129207784300683),(923,3187027),(925,1116972981198831736),(926,1139532765609566362),(927,3514711),(930,1139547059998621724),(950,3481959),(951,1396163716999209010),(982,563016481593065532),(990,1950159247119671310),(1027,13208990271837423026246),(1042,139102986346675),(1054,589330187723265483283046154375),(1070,1053964373361049739),(1133,1035926881885814886),(1137,1121523315976356014),(1179,3547423),(1181,1360143716006092842),(1190,11437526296992653131814),(1191,1892574),(1192,14020088512500382261301),(1204,3514721),(1207,3481935),(1214,86322065752122),(1231,1292563332980850710),(1232,69521130654015936266649614),(1235,1117010367546597430),(1238,3514655),(1241,1116998272918749241),(1242,19193315345),(1256,1121515066753458342),(1269,118761685926038),(1277,1035930179346415643),(1284,3449203),(1293,3416435),(1296,9150639008432972570679),(1299,71939720181062681064751242),(1316,3416427),(1325,819754099771842614),(1327,3449191),(1332,1053964373361049804),(1335,8634112159971199967296),(1336,136903694131305),(1338,16711876777),(1339,233649375363086),(1353,999917328870744214),(1355,122059885224090),(1359,563016481593032760),(1363,252231819058135054),(1369,134702725243050),(1383,106115422724249),(1388,8389140539),(1389,157236001693722),(1393,136904701575337),(1410,1925342),(1413,999914579554689163),(1429,1630361895557636173),(1434,122060556288027),(1442,1139540462862344349),(1455,15772434637),(1466,1139539913106366621),(1486,13208413748962376736809),(1489,157236001693710),(1519,1639378441399312428),(1528,28723388481),(1556,1360145915297783846),(1577,1504258906229702670),(1583,129207784300717),(1586,12322825909438941159438),(1592,864790096045736000),(1593,824256600088977543),(1596,8781690634858845749382),(1634,139104060145757),(1643,15772401839),(1644,118761685827734),(1690,124806650757288),(1694,9150404784419448447030),(1719,11437499272096421175318),(1728,139103993348266),(1731,117659959230487),(1733,66526963794000),(1734,98967590600800),(1742,1630433370859986986),(1743,9150620988537844391975),(1747,1504258906229653551),(1760,19193520150),(1765,122601989398551),(1771,123617129618052973334986786),(1787,1818799),(1802,767614100285683728870908674075),(1806,110025605586145804856688682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3163e585790bc5 0x11ac0d087d70359 0x30c06280eb0102 0x1ccc3768a5f02f2) (w 0x143c2888125135a 0x30e05e83510a66 0x232c063c17710e9 0x934061889f1072)) (q (w 0xfc02b80bd00b2 0x1cd40368c5f16be 0xd41fe8001001e 0x105412687da80af) (w 0x400784f70ace 0x16642f187e080b3 0x1b627b80a7049a 0x1b42458697016d))) (q (q (w 0x14043d080a702f2 0x144452f85330e66 0x4007805909ee 0x16601a85010eae) (w 0x1fc3618c650c0d 0x29c12687db082a 0x1b6299873309ee 0x1fe31e81d913a1)) (q (w 0x24406b80410585 0x144452f807f0906 0x16409c806d0702 0x400786a7014e) (w 0x3c120803509ee 0x9cc00040418002 0x35c36187d480ff 0x400782c3049a)))) (q (q (q (w 0x233c1c086190336 0x15c01a804111a2 0x1ca2020c4f7014e 0x3c01f82470436) (w 0x400782410002 0x7f409b8096807f 0x5f455940978e76 0x3431d801d0e52)) (q (w 0x244241848b012e 0xb2406b80ef01e6 0xfc1208001001e 0x42006c001001e) (w 0x400780d701e6 0x4412082c88023 0x1862008c001001e 0x26b4008819b0702))) (q (q (w 0x22ec46888cf0a66 0x13dc01a8041001a 0xa940ee400d80ae 0x2c31d863d049a) (w 0x3c241805914ea 0x3400480ff0002 0xbda004c4f70006 0x184004842f022a)) (q (w 0x1cfc006801700ba 0x2e27b80350a66 0x16c11d82470389 0xbdc26b842109a6) (w 0x1c40988009085e 0x199c001800b049a 0x3400b8001001e 0x13dc01a85330e7e))))) (q (q (q (q (w 0x7140498a268013 0xbc41e400b8cce 0x9c11d40118cce 0x4400ec113004a) (w 0x1c40058007019e 0x120c02c8a75049a 0xd4000800f0cce 0x15c004820b001a)) (q (w 0x2e126800a8023 0x13dc00b80eb0095 0x1c03880cf003a 0x35c123800b049a) (w 0x2410580110122 0x5c000800f0cce 0x15c27b8035001a 0x26000800f0482))) (q (q (w 0x20e446580c71115 0x260068009113e 0x4007824d00d1 0x2b6a005c4f7002e) (w 0x5c43d88db00ce 0x1d401e401189ee 0x26b40ad83c90232 0x113c403401d8a66)) (q (w 0x5c00e845d01d6 0x120c27b851114be 0x2c53a8011004b 0x26b4000800f0906) (w 0x20a405b400b8a66 0x8e4075887701d6 0x15c01a800b0122 0x13dc004800d002e)))) (q (q (q (w 0x2e000800f0482 0x100c2418a750049 0x40078057016a 0x3400b88750012) (w 0xd400588cf09ee 0x3ac53a801c8013 0x3623e84830017 0x460ba8173046d)) (q (w 0x1e00382b318f1 0x1a004c24b0011 0x3a003c4f70cce 0x3a004c0010012) (w 0xafa00ec0010496 0x9600481bd039a 0xb2013c009070d 0x1a016c001014a))) (q (q (w 0x8fc00740079a6a 0xe4440402f8002 0x29c437886d134e 0xe62458098806b) (w 0xd40758ba30b32 0x13dc0538533135a 0x400780250522 0x9c000800f049a)) (q (w 0x3ac4d98044806b 0x3c012803510ea 0x9c27b80a70002 0x9403f8006804b) (w 0x4123800e800f 0x13140904007800e 0x199c69a81f5043e 0x79c5ba80258012)))))) (q (q (q (q (q (w 0x9e004802d09de 0x114c4d689b50fc1 0x17c467402d8a66 0x91c01340359072) (w 0x1662013c001001e 0xf604883c90916 0xd400384f7014e 0x13dc053803b01ae)) (q (w 0x101a01ac009000e 0x114c399845d0b32 0xb6299802d0c0e 0xd4012c2410049) (w 0x3c1268001001e 0x400782470002 0x160758004806b 0xe4425805f11e1))) (q (q (w 0x13dc0538009007f 0x13dc0538009000a 0x19ba020c035000e 0x10444f888b1366) (w 0x9e01a802700f6 0x12b40f785a704c1 0xd600480010ce6 0x9d40f782010b91)) (q (w 0x400780090bda 0x3c1d280248083 0x8040a040258002 0x940778229079a) (w 0x400786b30082 0x1940484025804e 0x1c01380010083 0x13dc0538025000a)))) (q (q (q (w 0x105402940058012 0x29c0168001001e 0x35c1d2803b09ee 0x40078009007a) (w 0x2c400384f7014e 0xec03f8d8c804b 0x233c02f80d7074a 0x400780251072)) (q (w 0x2400384f7014e 0x16142068412804b 0x181c21782f70172 0x269c440838101f2) (w 0x9dc437887710da 0xfc39f896901d6 0x13dc05380090a66 0x9405a8025000e))) (q (q (w 0x3c003806c804b 0x9040fa40278002 0x17c06b83a50582 0x29c0078179004e) (w 0x144c33a800109ee 0x142888a5f0012 0x3632013c025000e 0x17c06b83a50482)) (q (w 0x19d40138839119e 0x29c000800f0012 0x1c002851309ee 0x21dc05c4027804a) (w 0x24422f847d005b 0xbdc21085bf00f6 0x29c004800100ca 0x9c299873f0a26))))) (q (q (q (q (w 0x94003800509ee 0x21d46e5805e800b 0x14012c839119e 0x13dc0538009004e) (w 0x131c3744005800e 0x240c0817d0862 0x1c07782fe800f 0x24140872918e6)) (q (w 0x1f82003c001001e 0x264361848b049a 0x13dc00b8001001e 0x80a013c005000e) (w 0x181c3648415049a 0x9c075886f134e 0x13dc00b8001001e 0x1c05a8005000e))) (q (q (w 0x15e41e44027800a 0x4005800e8077 0x2e27b8007002e 0xf600584830131) (w 0x13dc00380170076 0x12d201dc027000a 0x120c00485ed15c6 0x1c00b802f0132)) (q (w 0x5c01d803d09ee 0x9c00284f7000e 0x1ccc024802a8077 0x10545f883d50c0e) (w 0x20a443b87cb0af2 0x3ac437824d01d6 0x5c000800f0076 0xee00284f7000e)))) (q (q (q (w 0x120c1bd81b300dd 0x372c005800d009a 0x24013803b10ea 0x1c00b8001001e) (w 0x332005c4f7000a 0x3143e5872d082a 0xd4016807a801b 0x1c27b80170012)) (q (w 0x144c3058a5a801f 0x194006800f005e 0x24000887b0702 0x1c27b800b002e) (w 0x102006c027000a 0x24000800d01d6 0x1c27b800b002e 0x2c0128027000a))) (q (q (w 0x1400380170012 0x2c14000c01d09ee 0x9c41d986e2800b 0x261da867e800f) (w 0xd7a005c0011bed 0x1c2a006c40d09ba 0x26cc10182f90142 0x2b64087400f8d92)) (q (w 0x960008668803b 0x1d5c1cb800d0055 0x26428085ab0116 0xc2a013c0eb0792) (w 0x225c440882104d2 0xe342498322805b 0xbca006c00d0b0a 0x44a7402f83ca))))))) (q (q (q (q (q (q (w 0xc4c15686fc806b 0xee2808707023e 0xf606b81190505 0x16aa01fc283014d) (w 0xdd2014c3c90052 0xa601480e701c6 0xd41fe8cd70da1 0x172c43640418002)) (q (w 0x11600088971116 0x114355808f0465 0x16cc44b40458002 0x91c126800e8093) (w 0x1b44022807d0552 0xf62007c03507fa 0x6840d4837901c6 0x142413e830f0622))) (q (q (w 0x205c16280c1129a 0xb440d881d100a 0x1a1c28087070552 0x9a4287868d0a22) (w 0x1424478402d8076 0xc3438180c11442 0x177c2ee85f10cbe 0x14043838a690842)) (q (w 0xee00085111412 0x9a401d84ef0059 0x6bc524844d0092 0x3e01a8045001e) (w 0x46408f874509a1 0x42e5402d8002 0x21b40e080628077 0x22442f9800d0076)))) (q (q (q (w 0x223441688971132 0x3c28087a10eae 0x2b6447f4045806a 0x122025c03b0093) (w 0x3c022804b003a 0x222c56c88d6803b 0x19fa007c00f003a 0x165c2bb401d8772)) (q (w 0xbac70e404583ca 0x1a143c3879d0882 0x1444504830f0622 0x135c38587ce8093) (w 0x12e2d08661049a 0x47c4078247006d 0x77c025830d0d76 0xff43688d810482))) (q (q (w 0xde01a800f110a 0x3c455803b00ed 0x16ac00482e28097 0x1c5c02882ef041e) (w 0x144452f83e90aea 0xf7c6c5404d852e 0x13410b851f07a6 0x20c414b804b0202)) (q (w 0x292445588851142 0x144452f83e9035e 0x12e01a800f114a 0x10bc314803b0e41) (w 0x459a404d910a 0x14c2e583f080a7 0xefc026805789ae 0x29bc0d78a490aea))))) (q (q (q (q (w 0x14a02cc001114e 0x7ec18f8053877e 0x82202dc8850426 0x16c28f85f704ca) (w 0x16402684d71656 0x29bc45383e90096 0x22ac4428831006e 0x144452f88ad114a)) (q (w 0x6bc524850f0d1a 0x3c44f8035001e 0x21bc1f78302806f 0xdcc0c28b9d0aa6) (w 0x642fb8421015a 0x57410485df01ae 0xbbc10782eb0b56 0x20c42ba871700a2))) (q (q (w 0x1e8445288851142 0x297c29989ad0a02 0x6bc52485111412 0x12e00088a714de) (w 0x2f7c24983890f09 0x165421783d3073a 0x164c10b8cc5009b 0x22b4450830d0096)) (q (w 0x229c53781af1492 0x21bc1da8d6e8097 0xe74249838b0076 0x20c42ca842f07a6) (w 0x221428886871142 0x6bc524857500a2 0xefc02b88a50e2e 0x29bc0d78a490aea)))) (q (q (q (w 0x203a028c001114e 0x7ec02d811f09de 0x10ec25c4057910a 0x22b4442811f09ca) (w 0x9b40f6405989ae 0x1aec335815d0032 0x1e1438d80590b56 0x15c0268b2b0b3e)) (q (w 0x228402580510b26 0x14cc4d688ab110a 0x6bc524850f0d1a 0x229c01a8a6f006e) (w 0x227c00788ad0082 0x183c4374037801e 0x20c4093800d0052 0xdc45588851142))) (q (q (w 0x400785010eae 0x14d41bd841a8083 0x6146eb81c910de 0x29c1d683b10fe2) (w 0x120c24584970936 0xc741d083170612 0xd644a884dd09b2 0x22144508831013e)) (q (w 0x14043d587a10be6 0xdd2025c51114be 0x15bc006808504da 0x12c2c9858b03be) (w 0x1042d5815d0032 0x2214450883107fa 0x1d5c4558037114a 0x3c29989ad0a02)))))) (q (q (q (q (q (w 0x3c44f85b5006a 0x1c8401d889e8033 0x22ac01b85f30032 0x3e01a800f110a) (w 0x225c01d859d10d9 0x6644585010e0e 0x14cc3998da711e1 0x106075805e806f)) (q (w 0xdc025c00b0025 0xefc277812b014e 0x46447f802d1042 0x2682016c001023e) (w 0x9f4176812b02b2 0x27ec16880c109de 0x1404383811910f6 0x167401840378002))) (q (q (w 0x135c2b584ce809b 0x29c24580518aae 0x46401d8037009a 0x1cfc28087570e0e) (w 0x205201bc0010a66 0x369a026c0010e7a 0x12c46785330e66 0x29c04d84d1077e)) (q (w 0xd401b804d0372 0x408f8119001e 0x94415086d6806f 0x10dc04e832b0a26) (w 0x2a5c26b84e9085e 0x13600081b90256 0x134053809500a1 0x1cfc28087570232)))) (q (q (q (w 0x235c00088f30a66 0xb408f80371046 0x6601a800f0032 0xb61fd815900bd) (w 0xde06b80eb007d 0x46fb810b0025 0x48442e817e807f 0x6401f404d8002)) (q (w 0x14605f828e8033 0x15e44b803b1115 0x3a409483290c6d 0xb402f804f0152) (w 0xc9a016c5010e0e 0x15a027c083071e 0xf1202bc01915b2 0x4ec23383c9015e))) (q (q (w 0x21b4416864109ea 0x4ac54b833701ae 0x6401a81b90506 0x46402b81c1001e) (w 0x1a9404c40598002 0x16e05380eb1116 0x16ac02b886d00b2 0x16a4276880c80b3)) (q (w 0x54c44583c70ad2 0x3741f687ef0906 0x2fc289805901ae 0x21b400c800f006a) (w 0x21b402d80570382 0x6600c8ad900ae 0x3401d802910dd 0x122c10e400d915a))))) (q (q (q (q (w 0x1cf40958421014e 0x203c006800109de 0x20c408c811f024e 0x1d5c45288851142) (w 0xfc299873f0a02 0xd400c800f1156 0x7a006c019113e 0x7a007c6df0022)) (q (w 0x22346fb8013011e 0x46000850f105a 0x666c082190421 0x4c04782330021) (w 0x2da008c0011bee 0x6d4009401f8056 0x2b6447c40298016 0xfe2778b448077))) (q (q (w 0x16fc3168347050d 0xfc6ce84d080af 0x1aba01fc00109de 0x23ca01bc119006e) (w 0x23644fd8015007e 0x46470a8173034a 0x1a1c0f4872504d2 0x292428786df0a22)) (q (w 0xdc00ac0350a2a 0x2b6c05f80a6806f 0x14cc4d68015006e 0x4c01a851300e6) (w 0xde6148012802b 0xc8c00f815500d5 0x202c01f88830d5e 0x47c0938125072e)))) (q (q (q (w 0x1d5c41488770232 0x21ec38b83d70a02 0x1cc28a8a4903d2 0xdc0d3810b006a) (w 0x113c287849d0dbe 0x5443d801303d2 0x23200fc073006a 0xd428786df02b2)) (q (w 0x14cc4d68dc100e6 0x1c0ae40378026 0x16ac4d680ab052a 0xdc29987050e12) (w 0x4c00a8829003e 0x2c1403980230016 0x10fc21740078002 0x5604786988017))) (q (q (w 0xd4467824b0026 0x1e003807310ea 0x224135826306e1 0x144434383c90572) (w 0x7e14983c08027 0x8e289805110d9 0x224200fc01f056d 0x1c4368035002a)) (q (w 0xae2003c6cb00e6 0x11c0d28089003e 0x24dc376815b02be 0xde0d2868a803f) (w 0x2c2a01fc001152d 0x40fb40478002 0x166000885c80a3 0xbea02dc0010459)))))))) (q (q (q (q (q (q (w 0x4549405d8002 0x6000812a80bf 0x238a00cc22b0031 0x8ac01940618456) (w 0x148428d85da8067 0x6c0b9801c80c7 0x6e5d1808115b6 0x108429a8a710751)) (q (w 0x35c66c89eb06f6 0x297c28786ed0572 0x7600b84a90a22 0x19600380111109) (w 0x20c444f80271159 0x5e402088f2804f 0x32020c51114be 0x10400b400d800e))) (q (q (w 0x24ea020c2a9017e 0x814364406783c6 0x20b430f8641086a 0x14445048a5f111a) (w 0x3428786df00ce 0x224c00388851122 0x1cc44124067800a 0xc0431680570c76)) (q (w 0x14154851300ce 0x91432c4067801a 0x19c030c55900c2 0x14154888b0096) (w 0xbc1024067801a 0x143c34685090092 0x18c28a8a4914be 0xb342888a0904d2)))) (q (q (q (w 0x22940f48036805f 0x12c3648037914e 0x1a6003800500ce 0x154040801d0ff9) (w 0x1bb436f82a9034a 0x12200ec2690a1e 0xc440d1883f06d6 0x19c409281271c2a)) (q (w 0x7447681e90e0a 0x143c37686df0c3e 0x9a403185151492 0xb3c16685111412) (w 0x1c01b8069058e 0x340338641000a 0x170432c401d8096 0x15c14d80250ca6))) (q (q (w 0xaa4289801d0c5a 0x12c030800d000a 0x7600680050552 0x37400b82bb0fe1) (w 0xaa46b7876f01ae 0x494213402584d2 0x61406e87190b56 0x941f484e30036)) (q (w 0x17ec02285df0842 0x229453788ad0bf2 0x24dc41888a70412 0x292452f850f0dda) (w 0x9a4031861f0a2a 0x23ca00dc5111412 0x1b2456c884f005e 0x19430f801b0076))))) (q (q (q (q (w 0x34002801d000e 0x2fc01680168037 0x144c15480230b56 0x2214416801b000a) (w 0x7444c8891000e 0x2fc01380168047 0x144c15480071142 0x8c002801d0036)) (q (w 0x144c00e8040804b 0x8a00dc01b000a 0xd4012801b15b2 0x4600380108037) (w 0x12a405d80330585 0xe34005821c803b 0x314c1bb84110056 0x1cfc093801d014e))) (q (q (w 0xf5406b893712de 0x143c2a185330216 0x227c04788a50d5e 0x221441888a110de) (w 0x12c00d80070022 0x29bc2ec400b801a 0x18ac45684450032 0xc8c1fe84e50822)) (q (w 0xa0c3a68607085e 0xee41cb8a1b02aa 0x36c08c8127023e 0x6bc1ea896901ae) (w 0x22140c184cb0216 0x23c44f88a11062 0x4400580070fe2 0xfcc053400d8096)))) (q (q (q (w 0x23c3f888a5001a 0x2c0038011113e 0xba4003c0350096 0x3611780068017) (w 0x1a008c137000d 0xc1c003401985fa 0x7619a80068037 0x1a011c00b12f9)) (q (w 0x18940034025808e 0xae5678006804f 0x9ba017c2ff000d 0x21c00340338016) (w 0xb6005802c800f 0x177a005c00b003d 0x38c05580ad089e 0x220c311880a803f))) (q (q (w 0x16c20240379102 0xee0dc81030c0a 0x10640b1833d00a1 0x15c402c404180be) (w 0x18cc0dc803b0c3a 0xebc08b403b8c0a 0x5b40a781490b86 0xc07d814b00ba)) (q (w 0xd941418001007e 0x1762000c1b90036 0xe22788831a7a 0x12a00dc03710e9) (w 0xa7401340378c7e 0x98c2fb8208807f 0x4c00f80e706e2 0x5840d285530d16)))))) (q (q (q (q (q (w 0x22ac43788a1114e 0x28242a1876d114a 0x16cc47840458a22 0x140148044808f) (w 0xda014c04b007e 0x12c6c081df036a 0xe641da8772806f 0x1a2c0e3801303d6)) (q (w 0x29bc0d2807d18e2 0x21bc41888a1114e 0x6d42a1876d114a 0xfc014861f006e) (w 0x12a009c3fd0096 0x1cdc2134029802a 0x10f41d185550ee6 0xac454f83170752))) (q (q (w 0x14043d0819d055e 0x2e8c00f82350be6 0x1a2429989ad0792 0x23c2888a090a86) (w 0x12c01488f111e6 0xd641ef862a806f 0x2cc01982950f5a 0x69c01086188067)) (q (w 0xf240ae80430066 0x176c3d58533135a 0x1db41a685111412 0x23c28087a10a86) (w 0x113c4408d3d10fa 0x21dc43d80031106 0x144450480371052 0xe009804b000a)))) (q (q (q (w 0x12a44f586f90c75 0x35c06e80170ff6 0x14cc4d683c91746 0x4c025808f0052) (w 0x3c28740038006 0x28c047887710de 0x150a001c04b0006 0x674004401394ee)) (q (w 0x8d41e481e303d6 0x23c2a186890026 0x236441f82910096 0x5400288ed0006) (w 0x7c1cf40098096 0x8d41e481eb03c6 0x28242a186890026 0x21dc148808f0a22))) (q (q (w 0x14004887d10f6 0x42a001c0030096 0xd402580030232 0x143c3de86ae8007) (w 0xe0258003011e 0xba004c089009d 0xc0258dc101ae 0x56357804a8027)) (q (w 0x12c085803d0d5d 0x361c00a401f8006 0x26b4009401f803e 0x143a00fc01f0a66) (w 0x2e001804b0016 0x5600b80eb0029 0x65a010c2d11b3d 0x7c2df8673095a))))) (q (q (q (q (w 0xa0c00b40298006 0x13d2017c0d701d6 0x34026802507ce 0x191c0dc835d0a76) (w 0x960018079003e 0x8c00686630001 0x191c1ae853b004a 0xc2898079003e)) (q (w 0xd42898029002a 0xb40854001800a 0x144c43d80291106 0x21bc0188017006a) (w 0xc02580011052 0xe44554001800a 0x267c6e04023913e 0xbc00c80408053))) (q (q (w 0x12c014801981ae 0x69412f80030372 0x2a9a016c04b114a 0x12c04780290042) (w 0x144c001853b04be 0x10b40dc8019000a 0x1428980030a76 0xc216853b005a)) (q (w 0xd400280010a26 0x135c0294015802a 0x23c21783fb0216 0xd443d88750096) (w 0xc01889a7002e 0x11a00ac001002a 0x2e07580230016 0x143c0728009001d)))) (q (q (q (w 0x21d444088830072 0x2c414887710de 0xc00a803b002e 0xd4002804b0a26) (w 0x142c00940018002 0x198c01340018002 0x400380030022 0x10407a800c8013)) (q (w 0x7c0dc80090a76 0x1c001842d003a 0xd400285130002 0x2612d8000800f) (w 0x2e000802b003d 0x2e8c43a80c510f5 0x5c29989ad0e66 0x1cc00f802b004a))) (q (w 0x12c004808f000e 0x400280350a26 0x26b45d1801a8013 0x140429987570016) (w 0xec00b804b011e 0xc01a85130012 0x40398007000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h79 h88 h92 h95 h97 h103 h109 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3938,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,(R u39 Z1971 39),Z2991⟩,⟨⟨(R u39 Z310 39),Z4048,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1274,(R Z2222 u123 123),Z3325⟩,⟨Z565,Z1490,(R (R Z2458 u16 16) u47 47),Z3596⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1763 39),Z2732,Z3808⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 (R u82 Z1113 82) 88),Z2064,Z3082⟩,⟨⟨(R u88 Z399 88),Z4071,(R u88 Z399 88),(R u88 Z399 88)⟩,(R u82 Z1331 82),Z2252,Z3417⟩,⟨Z624,Z1512,(R u34 (R u18 Z2561 18) 34),Z3642⟩,⟨Z926,(R u34 Z1812 34),(R u120 Z2781 120),Z3858⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,(R u120 (R u88 Z1212 88) 120),(R u34 Z2125 34),Z3177⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u109 Z2309 109),Z3489⟩,⟨(R Z694 u16 16),Z1538,Z2636,Z3718⟩,⟨Z964,(R u39 Z1855 39),(R u120 Z2886 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4027,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1236,(R (R Z2191 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1413,Z2345,Z3559⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u88 Z1646 88),Z2682,Z3764⟩,⟨Z1025,(R u34 Z1923 34),Z2946,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3943,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1072,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2997⟩,⟨⟨(R u15 Z317 15),Z4054,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1283,Z2228,Z3335⟩,⟨Z595,(R Z1498 u125 125),Z2499,Z3615⟩,⟨(R u82 Z902 82),Z1780,(R Z2747 u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),(R Z2089 u45 45),Z3087⟩,⟨⟨(R u1 Z417 1),Z4076,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,Z2259,Z3437⟩,⟨(R Z643 u45 45),Z1516,(R u98 (R u82 Z2587 82) 98),Z3665⟩,⟨Z937,(R u98 Z1826 98),Z2788,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4012,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 Z1216 88),(R u98 Z2145 98),Z3196⟩,⟨⟨(R Z483 u2 2),Z4123,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1397,(R u109 Z2317 109),Z3498⟩,⟨Z713,Z1542,(R Z2644 u123 123),Z3724⟩,⟨(R u18 Z972 18),(R u109 Z1887 109),(R u120 Z2897 120),Z3900⟩⟩,⟨⟨⟨Z275,Z4032,Z275,Z275⟩,Z1248,Z2198,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4151,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1447,(R u109 Z2362 109),Z3577⟩,⟨Z820,(R u34 (R u1 Z1668 1) 34),Z2693,Z3786⟩,⟨Z1038,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3947,Z88,Z88⟩,(R u18 Z1082 18),(R u39 Z2016 39),Z3004⟩,⟨⟨Z329,Z4059,Z329,Z329⟩,Z1288,Z2233,Z3352⟩,⟨(R Z614 u92 92),Z1502,Z2525,Z3619⟩,⟨(R u82 Z909 82),(R (R Z1795 u97 97) u103 103),(R Z2752 u125 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3987,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u109 Z2102 109),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z424 1),(R Z4085 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1355,(R Z2271 u112 112),Z3458⟩,⟨(R u109 Z653 109),Z1528,(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨Z948,(R u98 Z1836 98),Z2799,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4016,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u120 (R u88 Z1223 88) 120),(R u98 Z2157 98),(R Z3201 u61 61)⟩,⟨⟨Z498,(R Z4136 u112 112),Z498,Z498⟩,Z1401,(R (R u109 Z2326 109) u125 125),Z3517⟩,⟨Z720,Z1548,Z2655,Z3746⟩,⟨(R u18 Z985 18),Z1905,(R (R u120 Z2906 120) u128 128),Z3904⟩⟩,⟨⟨⟨Z293,Z4036,Z293,Z293⟩,Z1259,Z2205,(R u63 Z3270 63)⟩,⟨⟨Z542,Z4156,Z542,Z542⟩,Z1464,Z2374,Z3582⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1736 98),Z2707,Z3792⟩,⟨Z1046,(R u98 Z1944 98),Z2965,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z1103 82) 88),Z2029,Z3015⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4064,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u18 Z1303 18),Z2241,Z3395⟩,⟨Z618,Z1507,Z2541,Z3635⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),Z2763,Z3847⟩⟩,⟨⟨⟨Z172,(R Z3999 u112 112),Z172,Z172⟩,(R u88 Z1156 88),(R Z2114 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4101,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2303 109),Z3464⟩,⟨(R Z665 u79 79),Z1533,Z2623,Z3703⟩,⟨Z953,(R u98 Z1840 98),(R u127 (R u120 Z2841 120) 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u120 (R u88 Z1227 88) 120),(R u98 Z2163 98),Z3222⟩,⟨⟨(R u15 Z513 15),Z4141,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1406,Z2341,Z3539⟩,⟨(R u15 Z735 15),(R (R Z1628 u24 24) u31 31),(R u120 Z2678 120),Z3759⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),Z3911⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4043,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1265,Z2218,Z3318⟩,⟨⟨Z558,Z4161,Z558,Z558⟩,(R (R Z1473 u31 31) u61 61),Z2446,Z3591⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3800⟩,⟨Z1058,Z1955,Z2971,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2992⟩,⟨⟨(R u15 Z314 15),Z4049,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1277,Z2223,Z3327⟩,⟨(R Z587 u16 16),(R (R Z1495 u95 95) u125 125),(R (R Z2459 u16 16) u47 47),Z3602⟩,⟨(R u18 Z891 18),(R u39 Z1764 39),Z2733,Z3809⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 (R u82 Z1114 82) 88),Z2067,Z3083⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,(R u82 Z1332 82),Z2253,Z3420⟩,⟨Z626,Z1513,(R u98 (R u82 Z2577 82) 98),Z3644⟩,⟨Z934,(R u34 Z1813 34),(R u120 Z2782 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4007,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 Z1213 88),(R u34 Z2128 34),Z3192⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u109 Z2311 109),Z3493⟩,⟨(R Z695 u16 16),Z1539,(R Z2641 u123 123),Z3719⟩,⟨Z966,(R u39 Z1868 39),(R u120 Z2888 120),Z3896⟩⟩,⟨⟨⟨Z247,Z4028,Z247,Z247⟩,Z1239,(R (R Z2193 u47 47) u59 59),(R Z3229 u128 128)⟩,⟨⟨(R u15 Z524 15),Z4148,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1415,Z2349,Z3560⟩,⟨Z814,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u120 Z2690 120),Z3765⟩,⟨Z1027,(R u34 Z1924 34),Z2947,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3944,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,Z2011,Z2998⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4056 u112 112),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1285,Z2229,Z3337⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),Z2511,Z3616⟩,⟨(R u82 Z903 82),Z1781,(R Z2748 u125 125),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u109 Z2091 109),Z3088⟩,⟨⟨(R u1 Z420 1),Z4077,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1343,Z2265,Z3445⟩,⟨Z650,Z1520,Z2594,Z3670⟩,⟨Z938,(R u98 Z1827 98),(R u120 Z2793 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4013,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u120 (R u88 Z1217 88) 120),(R u98 Z2148 98),(R Z3198 u61 61)⟩,⟨⟨(R Z484 u2 2),(R Z4133 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1398,(R u109 Z2320 109),Z3500⟩,⟨Z716,Z1545,(R Z2645 u123 123),Z3726⟩,⟨(R u18 Z973 18),Z1888,(R u120 (R u88 Z2898 88) 120),Z3901⟩⟩,⟨⟨⟨Z282,Z4033,Z282,Z282⟩,Z1251,Z2200,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z531 15),Z4152,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1452,(R u109 Z2363 109),Z3578⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1669 1) 34),Z2697,Z3787⟩,⟨Z1039,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3950,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),(R u39 Z2018 39),Z3007⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4060,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1290 18),Z2235,Z3357⟩,⟨(R Z615 u92 92),Z1503,(R Z2537 u97 97),Z3620⟩,⟨(R u82 Z910 82),Z1799,Z2753,Z3839⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u109 Z2103 109),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4088,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1363 u31 31) u59 59),(R Z2272 u112 112),Z3460⟩,⟨(R u109 Z654 109),Z1529,(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨Z950,(R u98 Z1837 98),Z2804,Z3880⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4017,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u120 (R u88 Z1224 88) 120),(R u98 Z2158 98),Z3203⟩,⟨⟨(R Z509 u66 66),(R Z4138 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1402,(R (R u109 Z2327 109) u125 125),Z3524⟩,⟨Z721,Z1551,Z2656,Z3747⟩,⟨(R u88 (R u82 Z997 82) 88),(R u34 Z1906 34),Z2912,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4039,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1260,Z2211,(R u63 Z3271 63)⟩,⟨⟨Z546,Z4157,Z546,Z546⟩,(R (R Z1469 u31 31) u61 61),Z2375,Z3585⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2719,Z3793⟩,⟨Z1051,(R u98 Z1948 98),Z2966,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R u120 Z2053 120),Z3016⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4065,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u82 Z1319 82),Z2242,Z3397⟩,⟨(R u15 Z619 15),Z1508,(R u34 (R u18 Z2551 18) 34),Z3637⟩,⟨Z917,(R u34 Z1803 34),Z2773,Z3848⟩⟩,⟨⟨⟨Z184,(R Z4000 u112 112),Z184,Z184⟩,(R Z1181 u95 95),Z2117,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4115 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1381,(R u109 Z2304 109),Z3465⟩,⟨Z671,Z1534,Z2624,Z3704⟩,⟨Z960,(R u98 Z1841 98),(R u127 Z2843 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4023,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u120 (R u88 Z1228 88) 120),Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4142,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1407,Z2342,Z3540⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1629 u16 16) u31 31),(R u120 Z2679 120),Z3760⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z3912⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4044,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1267,(R Z2219 u123 123),Z3319⟩,⟨⟨(R Z559 u79 79),Z4165,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1478,Z2452,Z3593⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R (R Z2726 u55 55) u61 61),Z3803⟩,⟨Z1059,(R u39 Z1959 39),Z2972,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2994⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4050,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1280,Z2224,Z3328⟩,⟨Z592,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u16 16) u47 47),Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1765 39),Z2736,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2080,Z3085⟩,⟨⟨Z406,Z4073,Z406,Z406⟩,(R u82 Z1334 82),Z2257,Z3424⟩,⟨(R u15 Z630 15),Z1514,(R u98 (R u82 Z2583 82) 98),Z3651⟩,⟨Z935,(R u34 Z1814 34),(R u120 Z2783 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4008,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u88 Z1214 88),(R u34 Z2134 34),Z3194⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1393 u95 95) u123 123),(R u109 Z2313 109),Z3495⟩,⟨(R Z697 u16 16),Z1540,(R Z2642 u123 123),Z3721⟩,⟨Z967,(R Z1877 u45 45),(R u120 (R u88 Z2889 88) 120),Z3898⟩⟩,⟨⟨⟨Z249,Z4029,Z249,Z249⟩,Z1242,(R (R Z2195 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z525 15),Z4149,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1418,(R Z2354 u45 45),Z3572⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),(R u120 Z2691 120),Z3773⟩,⟨Z1032,(R u98 Z1932 98),Z2948,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u39 Z2013 39),Z3001⟩,⟨⟨(R u39 Z319 39),Z4057,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1286,Z2230,Z3339⟩,⟨Z604,Z1500,Z2512,Z3617⟩,⟨(R u82 Z906 82),Z1792,(R Z2750 u125 125),Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2093,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1344,Z2269,Z3454⟩,⟨(R u109 Z651 109),Z1526,Z2597,Z3680⟩,⟨Z940,(R u98 Z1828 98),(R u120 Z2794 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u120 (R u88 Z1218 88) 120),(R u98 Z2151 98),(R Z3199 u61 61)⟩,⟨⟨Z486,(R Z4134 u112 112),Z486,Z486⟩,Z1399,(R (R u109 Z2323 109) u125 125),Z3503⟩,⟨Z718,Z1546,(R Z2646 u123 123),Z3742⟩,⟨(R u18 Z974 18),(R u109 Z1898 109),(R u120 (R u88 Z2901 88) 120),Z3902⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z1254,Z2201,(R u63 Z3267 63)⟩,⟨⟨Z536,Z4153,Z536,Z536⟩,Z1453,(R u109 Z2364 109),Z3579⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),Z2700,Z3789⟩,⟨Z1043,(R u98 Z1942 98),(R Z2963 u125 125),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3952 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1093 18),(R u39 Z2020 39),Z3010⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,(R u18 Z1293 18),Z2236,Z3359⟩,⟨(R Z616 u92 92),Z1504,(R Z2538 u97 97),Z3632⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),Z2761,Z3840⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3995,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2106,Z3111⟩,⟨⟨(R u65 Z434 65),Z4097,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2274 u112 112),Z3462⟩,⟨(R u109 Z663 109),Z1530,(R (R Z2619 u55 55) u59 59),Z3688⟩,⟨Z951,(R u98 Z1838 98),(R u127 (R u120 Z2834 120) 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1225 88),(R u98 Z2160 98),Z3220⟩,⟨⟨(R Z510 u66 66),(R Z4139 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1403,(R (R u109 Z2328 109) u125 125),Z3536⟩,⟨Z722,Z1552,(R Z2670 u56 56),Z3756⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),Z2921,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4041 u112 112),Z300,Z300⟩,Z1262,Z2214,(R u63 Z3274 63)⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,(R (R Z1470 u31 31) u61 61),(R Z2381 u112 112),Z3587⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3794⟩,⟨Z1053,(R u98 Z1949 98),Z2968,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3956,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),(R u120 Z2056 120),Z3017⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4068,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u82 Z1322 82),Z2247,Z3399⟩,⟨(R u15 Z620 15),Z1509,(R u34 (R u18 Z2557 18) 34),Z3639⟩,⟨Z922,(R u34 Z1810 34),(R Z2776 u56 56),Z3849⟩⟩,⟨⟨⟨Z185,Z4002,Z185,Z185⟩,(R u88 Z1210 88),(R u34 Z2119 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1388 u92 92) u95 95),(R u109 Z2306 109),Z3467⟩,⟨Z681,Z1535,Z2630,Z3706⟩,⟨Z961,Z1850,(R u127 Z2847 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4025 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1229 88),Z2179,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4143,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1411,Z2343,Z3542⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u24 24) u31 31),(R u120 Z2680 120),Z3762⟩,⟨(R u82 Z1012 82),(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61),Z3913⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4045,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1268,(R Z2220 u123 123),Z3321⟩,⟨⟨(R Z560 u79 79),Z4166,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1479,(R Z2456 u47 47),Z3594⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1751 39),Z2727,Z3805⟩,⟨Z1063,(R u39 Z1962 39),Z2978,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3942,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1071,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2995⟩,⟨⟨(R u39 Z316 39),Z4051,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1282,Z2226,Z3333⟩,⟨Z593,(R (R Z1497 u95 95) u125 125),Z2488,Z3614⟩,⟨(R u82 Z901 82),Z1770,Z2738,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),(R Z2086 u45 45),Z3086⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1337 u92 92),Z2258,Z3428⟩,⟨(R u15 Z632 15),Z1515,(R u98 (R u82 Z2586 82) 98),Z3654⟩,⟨Z936,Z1824,Z2787,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4011,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u120 (R u88 Z1215 88) 120),(R u34 Z2137 34),Z3195⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1395,(R u109 Z2315 109),Z3496⟩,⟨Z701,Z1541,Z2643,Z3722⟩,⟨Z970,(R u109 Z1886 109),(R u120 (R u88 Z2892 88) 120),Z3899⟩⟩,⟨⟨⟨Z261,Z4031,Z261,Z261⟩,Z1247,(R (R Z2196 u47 47) u59 59),(R u127 Z3260 127)⟩,⟨⟨(R u15 Z529 15),Z4150,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1420,(R u109 Z2361 109),Z3575⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),(R u120 Z2692 120),Z3774⟩,⟨Z1037,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3946,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R u39 Z2015 39),Z3003⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4058,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1287,Z2231,Z3341⟩,⟨(R Z612 u92 92),Z1501,Z2513,Z3618⟩,⟨(R u82 Z907 82),(R (R Z1794 u97 97) u103 103),(R Z2751 u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1150 u24 24) u31 31),(R u109 Z2096 109),(R Z3093 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4081,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1349,(R Z2270 u112 112),Z3456⟩,⟨Z652,Z1527,Z2598,Z3683⟩,⟨Z941,(R u98 Z1829 98),(R u120 Z2795 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4015,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1222 88),(R u98 Z2154 98),(R Z3200 u61 61)⟩,⟨⟨Z497,(R Z4135 u112 112),Z497,Z497⟩,Z1400,(R (R u109 Z2325 109) u125 125),Z3505⟩,⟨Z719,Z1547,Z2647,Z3745⟩,⟨(R u18 Z984 18),(R (R Z1901 u97 97) u103 103),(R u120 (R u88 Z2904 88) 120),Z3903⟩⟩,⟨⟨⟨Z288,Z4035,Z288,Z288⟩,Z1256,Z2203,(R u63 Z3268 63)⟩,⟨⟨Z541,Z4155,Z541,Z541⟩,Z1455,(R u109 Z2365 109),Z3581⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1735 98),Z2706,Z3791⟩,⟨Z1044,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3953,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1094 18),Z2026,Z3013⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4063,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u18 Z1299 18),Z2240,Z3392⟩,⟨(R Z617 u92 92),Z1506,(R Z2539 u97 97),Z3633⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z2762,Z3841⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3996,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2109 109),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4099,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1366 u31 31) u59 59),(R Z2275 u112 112),Z3463⟩,⟨(R u109 Z664 109),Z1532,(R (R Z2620 u55 55) u59 59),Z3697⟩,⟨Z952,(R u98 Z1839 98),(R u127 (R u120 Z2837 120) 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4019,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u120 (R u88 Z1226 88) 120),(R u98 Z2161 98),Z3221⟩,⟨⟨Z512,(R Z4140 u112 112),Z512,Z512⟩,Z1404,Z2329,Z3538⟩,⟨Z723,Z1606,(R Z2673 u56 56),Z3758⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z2922,Z3910⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4042,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1264,(R Z2217 u123 123),Z3317⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,(R (R Z1471 u31 31) u61 61),(R u127 (R u109 Z2420 109) 127),Z3589⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3799⟩,⟨Z1057,(R u98 Z1950 98),Z2969,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R (R Z2059 u103 103) u112 112),Z3071⟩,⟨⟨Z380,(R Z4070 u112 112),Z380,Z380⟩,(R u82 Z1323 82),Z2249,Z3412⟩,⟨(R u15 Z621 15),Z1510,(R u34 (R u18 Z2560 18) 34),Z3641⟩,⟨Z924,(R u34 Z1811 34),(R Z2779 u56 56),Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4005,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u88 Z1211 88),(R u34 Z2122 34),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u109 Z2307 109),Z3488⟩,⟨Z691,Z1536,Z2632,Z3716⟩,⟨Z963,Z1852,(R u127 Z2850 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4026,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,Z2185,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z519 15),Z4144,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1412,Z2344,Z3543⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2681,Z3763⟩,⟨Z1023,(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4047,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1273,(R Z2221 u123 123),Z3323⟩,⟨⟨(R Z564 u79 79),Z4167,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1481,(R (R Z2457 u16 16) u47 47),Z3595⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1752 39),Z2729,Z3806⟩,⟨Z1064,(R u39 Z1965 39),Z2990,Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
