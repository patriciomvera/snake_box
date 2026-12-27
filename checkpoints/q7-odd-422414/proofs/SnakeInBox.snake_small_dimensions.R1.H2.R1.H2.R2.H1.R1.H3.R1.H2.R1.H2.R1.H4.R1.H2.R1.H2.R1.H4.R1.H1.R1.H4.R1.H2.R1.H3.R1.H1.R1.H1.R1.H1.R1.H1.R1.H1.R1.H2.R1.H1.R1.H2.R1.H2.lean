import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1640601 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15503777927) (lf 2064547) (lf 9518817198302440800262)) (node (lf 1269787) (lf 139103053652125) (lf 1269787) (lf 1269787)) (node (lf 15637749927) (lf 8855504637150434525356) (lf 15637749927) (lf 15637749927)) (node (lf 100617260679318) (lf 3473719) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 900812294115631238) (lf 14832771277) (lf 16644522042) (lf 900812294115631238)) (node (lf 1288047087694594062) (lf 1941733) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 129205167022219) (lf 134156727894194) (lf 129205167022219) (lf 129205167022219)) (node (lf 136901614182553) (lf 3375457) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 79174434898054) (lf 16309199059) (lf 2064462) (lf 79174434898054)) (node (lf 1368227) (lf 132506789404841) (lf 1368227) (lf 1368227)) (node (lf 102816619602099) (lf 136905641238745) (lf 102816619602099) (lf 102816619602099)) (node (lf 106115557187757) (lf 12886081552) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 954862087250813074) (lf 1630359) (lf 2031856) (lf 954862087250813074)) (node (lf 100617059377319) (lf 130307900334251) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443154611) (lf 3162371) (lf 16443154611) (lf 16443154611)) (node (lf 12953551032) (lf 16912711708) (lf 12953551032) (lf 12953551032)))) (node (node (node (lf 1204363) (lf 14564335817) (lf 2031790) (lf 1204363)) (node (lf 50031738740763) (lf 138553297830044) (lf 50031738740763) (lf 50031738740763)) (node (lf 1400875) (lf 16175169768) (lf 1400875) (lf 1400875)) (node (lf 136901614297269) (lf 3473723) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13624270987) (lf 8707854109071898132620) (lf 1572954) (lf 13624270987)) (node (lf 2214846493) (lf 1612345298024710182) (lf 2214846493) (lf 2214846493)) (node (lf 12684992683) (lf 1675403389523623988) (lf 12684992683) (lf 12684992683)) (node (lf 9150449853405299277976) (lf 3506535) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 936836693155233932) (lf 7852433491) (lf 1966309) (lf 936836693155233932)) (node (lf 10773348927599370633250) (lf 136905372803273) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 133603213631667) (lf 136905574121688) (lf 133603213631667) (lf 133603213631667)) (node (lf 139100906021045) (lf 85772107743256) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 10268893331) (lf 16711885001) (lf 2064632) (lf 10268893331)) (node (lf 127005875314855) (lf 129758144315562) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 3514795) (lf 1499191) (lf 1499191)) (node (lf 614467) (lf 1875998) (lf 614467) (lf 614467)))) (node (node (node (lf 4764917767) (lf 50033081294923) (lf 16644489270) (lf 4764917767)) (node (lf 102264984453258) (lf 133606435250403) (lf 102264984453258) (lf 102264984453258)) (node (lf 102816082665643) (lf 1990771) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107875993) (lf 3342661) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 7453250302387237781643) (lf 5436465169) (lf 1966272) (lf 7453250302387237781643)) (node (lf 2214830097) (lf 127008828350631) (lf 2214830097) (lf 2214830097)) (node (lf 1062952877763674252) (lf 139104664576213) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1414162721943142426) (lf 3424627) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 10134659219) (lf 16443482325) (lf 2064613) (lf 10134659219)) (node (lf 1482921) (lf 8855486620552901755048) (lf 1482921) (lf 1482921)) (node (lf 8929061901273753084066) (lf 1121530463204868280) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 106115557138589) (lf 16644243480) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 12282159239) (lf 1117012018828214424) (lf 12282159239) (lf 12282159239)) (node (lf 127005875298439) (lf 139104396091627) (lf 127005875298439) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 3440927) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1745097) (lf 2064414) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355835527) (lf 13691871370) (lf 12482986042) (lf 13355835527)) (node (lf 121508719763613) (lf 860261) (lf 121508719763613) (lf 121508719763613)) (node (lf 129205167038635) (lf 134706483716275) (lf 129205167038635) (lf 129205167038635)) (node (lf 136901614280857) (lf 3473755) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1171471) (lf 131955422757008) (lf 15704342595) (lf 1171471)) (node (lf 88521156264080) (lf 127008761233574) (lf 88521156264080) (lf 88521156264080)) (node (lf 11745411214) (lf 9298276040563618513076) (lf 11745411214) (lf 11745411214)) (node (lf 103366643761306) (lf 3416479) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 1777863) (lf 16108044394) (lf 12013756563)) (node (lf 1876149) (lf 58830516477995) (lf 1876149) (lf 1876149)) (node (lf 7852204085) (lf 139104597410012) (lf 7852204085) (lf 7852204085)) (node (lf 139101174472861) (lf 12886179868) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 7969714099905612644488) (lf 1558295504352788506) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8486322021408760414342) (lf 139104127639725) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100617327796375) (lf 3178789) (lf 100617327796375) (lf 100617327796375)) (node (lf 125358554317000) (lf 1573027) (lf 125358554317000) (lf 125358554317000))))) (node (node (node (node (lf 1138823) (lf 126457260597382) (lf 1573038) (lf 1138823)) (node (lf 32437673631771) (lf 138553297895628) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524425) (lf 9298226494919463764140) (lf 12416524425) (lf 12416524425)) (node (lf 1515577) (lf 3506487) (lf 1515577) (lf 1515577))) (node (node (lf 900812294652502150) (lf 15906513101) (lf 16912957498) (lf 900812294652502150)) (node (lf 1288047087694561294) (lf 2007269) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 8633859947400709554314) (lf 134156727763122) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7084382990303170461848) (lf 3514795) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 88520417992845) (lf 16309182611) (lf 1966170) (lf 88520417992845)) (node (lf 1400995) (lf 136904835915977) (lf 1400995) (lf 1400995)) (node (lf 133602945179827) (lf 136905641238713) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115557187741) (lf 16107307024) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 954862087519248530) (lf 118761350283414) (lf 2064624) (lf 954862087519248530)) (node (lf 96218610196615) (lf 129207851638955) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685090997) (lf 3293443) (lf 12685090997) (lf 12685090997)) (node (lf 106115490054304) (lf 1335326) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 1335435) (lf 15638077641) (lf 2064558) (lf 1335435)) (node (lf 102814874558611) (lf 1585317652275527712) (lf 102814874558611) (lf 102814874558611)) (node (lf 58827831877675) (lf 16175169744) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115288719529) (lf 3506491) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 11476885643) (lf 1504246261309063182) (lf 1876160) (lf 11476885643)) (node (lf 2214846489) (lf 128108608643271) (lf 2214846489) (lf 2214846489)) (node (lf 11611234445) (lf 139104933028083) (lf 11611234445) (lf 11611234445)) (node (lf 1531963) (lf 3457387) (lf 1531963) (lf 1531963))) (node (node (lf 936836693155217544) (lf 14832804051) (lf 16242221170) (lf 936836693155217544)) (node (lf 1384611) (lf 136905372803241) (lf 1384611) (lf 1384611)) (node (lf 133602945163411) (lf 136905574121656) (lf 133602945163411) (lf 133602945163411)) (node (lf 103916399599773) (lf 10200793112) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 10268893319) (lf 16711884953) (lf 10268893319) (lf 10268893319)) (node (lf 100617059360903) (lf 1062978719843958954) (lf 100617059360903) (lf 100617059360903)) (node (lf 1396146674501828646) (lf 3547567) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 811075) (lf 15435874334) (lf 811075) (lf 811075)))) (node (node (node (lf 9597689991) (lf 58829979639883) (lf 16912924726) (lf 9597689991)) (node (lf 121506840682651) (lf 1053968771944571042) (lf 121506840682651) (lf 121506840682651)) (node (lf 96218878664843) (lf 1666395641519816754) (lf 96218878664843) (lf 96218878664843)) (node (lf 136901614297257) (lf 3457359) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 112711552835723) (lf 132505178579089) (lf 16241918066) (lf 112711552835723)) (node (lf 106113677893785) (lf 127558852821190) (lf 106113677893785) (lf 106113677893785)) (node (lf 96218677297294) (lf 139104664576181) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399648939) (lf 3309941) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12013707411) (lf 16443416725) (lf 16108011622) (lf 12013707411)) (node (lf 1876137) (lf 9150634525732254580904) (lf 1876137) (lf 1876137)) (node (lf 8929043885775664726162) (lf 139104664527037) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139101174472885) (lf 16912678936) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 819738705199775878) (lf 1558296054712647754) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6715398561535624495238) (lf 132507057873101) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717107957927) (lf 3473695) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745101) (lf 1425571) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208417415) (lf 14027432139) (lf 15369453626) (lf 11208417415)) (node (lf 121508719730837) (lf 958565) (lf 121508719730837) (lf 121508719730837)) (node (lf 102816082649227) (lf 134706483585203) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115288604825) (lf 3490139) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 43432789811215) (lf 131955422724240) (lf 2064451) (lf 43432789811215)) (node (lf 105563922071696) (lf 1908841) (lf 105563922071696) (lf 105563922071696)) (node (lf 96218677297294) (lf 9150688575524852891828) (lf 96218677297294) (lf 96218677297294)) (node (lf 102816283967642) (lf 3383707) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 1777815) (lf 16644915306) (lf 14161240211)) (node (lf 1026919682631073954) (lf 1630362445917470794) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 12416622771) (lf 139104597409980) (lf 12416622771) (lf 12416622771)) (node (lf 139100905971869) (lf 10469720092) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7969822190145161576596) (lf 1810525) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1384489) (lf 139104396091597) (lf 1384489) (lf 1384489)) (node (lf 101167352135846) (lf 3326251) (lf 101167352135846) (lf 101167352135846)) (node (lf 56630151028807) (lf 1966243) (lf 56630151028807) (lf 56630151028807))))) (node (node (node (node (lf 1204359) (lf 14027399367) (lf 1876142) (lf 1204359)) (node (lf 50029859676187) (lf 121510263619740) (lf 50029859676187) (lf 50029859676187)) (node (lf 15637881001) (lf 132507057856721) (lf 15637881001) (lf 15637881001)) (node (lf 106115288719541) (lf 3391803) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10403045515) (lf 15906611405) (lf 1572931) (lf 10403045515)) (node (lf 1318945) (lf 1892455) (lf 1318945) (lf 1318945)) (node (lf 8633913990596238000266) (lf 133605831098546) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9150449853405433594024) (lf 3424615) (lf 9150449853405433594024) (lf 9150449853405433594024))) (node (node (lf 114909770817679) (lf 133055135768722) (lf 2031706) (lf 114909770817679)) (node (lf 1466531) (lf 136904835915945) (lf 1466531) (lf 1466531)) (node (lf 133603213615283) (lf 136905641107641) (lf 133603213615283) (lf 133603213615283)) (node (lf 139101174472891) (lf 16644177936) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1237015) (lf 16711885013) (lf 16644980850) (lf 1237015)) (node (lf 127005338443943) (lf 129758144512202) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443187381) (lf 3449251) (lf 16443187381) (lf 16443187381)) (node (lf 12953551008) (lf 12482723870) (lf 12953551008) (lf 12953551008)))) (node (node (node (lf 1335443) (lf 15638143177) (lf 12886392886) (lf 1335443)) (node (lf 102814874558603) (lf 1859683) (lf 102814874558603) (lf 102814874558603)) (node (lf 58827831861259) (lf 16175136976) (lf 58827831861259) (lf 58827831861259)) (node (lf 106115288719513) (lf 3350935) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13624369291) (lf 1504246261309030414) (lf 15436611686) (lf 13624369291)) (node (lf 2214846481) (lf 128108608643239) (lf 2214846481) (lf 2214846481)) (node (lf 15906218155) (lf 136905641320661) (lf 15906218155) (lf 15906218155)) (node (lf 1414163272303001626) (lf 3539307) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 5570224147) (lf 14832836821) (lf 2031845) (lf 5570224147)) (node (lf 1417379) (lf 132506789159081) (lf 1417379) (lf 1417379)) (node (lf 133603213598867) (lf 136905573990584) (lf 133603213598867) (lf 133603213598867)) (node (lf 139100906021037) (lf 12886147096) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12282175639) (lf 136903762026649) (lf 12282175639) (lf 12282175639)) (node (lf 127005875364007) (lf 129207784521898) (lf 127005875364007) (lf 127005875364007)) (node (lf 1396146674501828630) (lf 3359007) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 11953940565911115726914) (lf 1966110) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 10134610055) (lf 50033081278475) (lf 12886425658) (lf 10134610055)) (node (lf 121508719730843) (lf 1089997568963535010) (lf 121508719730843) (lf 121508719730843)) (node (lf 129204361732267) (lf 1666395090623021106) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115288703129) (lf 3490127) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 918820095555379338) (lf 132505178546321) (lf 2031808) (lf 918820095555379338)) (node (lf 106113677893777) (lf 127558852821158) (lf 106113677893777) (lf 106113677893777)) (node (lf 11745444006) (lf 139104933028053) (lf 11745444006) (lf 11745444006)) (node (lf 103366643826858) (lf 3449251) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10403111059) (lf 1777875) (lf 16644882534) (lf 10403111059)) (node (lf 1482925) (lf 9150666052578913616040) (lf 1482925) (lf 1482925)) (node (lf 8929061900174174208146) (lf 139104664395965) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 106115557073053) (lf 10469228572) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 101715631349911) (lf 1558296054712647706) (lf 101715631349911) (lf 101715631349911)) (node (lf 8486322024707362447522) (lf 132507057873069) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 101717107957911) (lf 3490079) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876173) (lf 12483584058) (lf 1876173) (lf 1876173)))) (node (node (node (lf 13356032135) (lf 14832738507) (lf 128655343566906) (lf 13356032135)) (node (lf 8117414155484147122316) (lf 1876195) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 133605898215603) (lf 129205167055019) (lf 129205167055019)) (node (lf 136902151184553) (lf 3539291) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 96216999387275) (lf 1728595) (lf 1966158) (lf 96216999387275)) (node (lf 352291) (lf 136905372803303) (lf 352291) (lf 352291)) (node (lf 1466419) (lf 9298262528114529304756) (lf 1466419) (lf 1466419)) (node (lf 1548349) (lf 85771570872336) (lf 1548349) (lf 1548349))) (node (node (lf 14161436819) (lf 1728711) (lf 16913350762) (lf 14161436819)) (node (lf 1368103) (lf 1630362445917470762) (lf 1368103) (lf 1368103)) (node (lf 12685058227) (lf 139104597278908) (lf 12685058227) (lf 12685058227)) (node (lf 139100905906333) (lf 16107405340) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7969822190145161576584) (lf 6241869853) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524455) (lf 139104396091565) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135830) (lf 3408183) (lf 101167352135830) (lf 101167352135830)) (node (lf 56630151012359) (lf 2031779) (lf 56630151012359) (lf 56630151012359))))) (node (node (node (node (lf 1335431) (lf 15638012103) (lf 1966254) (lf 1335431)) (node (lf 50031738724379) (lf 138553297895580) (lf 50031738724379) (lf 50031738724379)) (node (lf 15637749897) (lf 132506990739664) (lf 15637749897) (lf 15637749897)) (node (lf 101717107974297) (lf 3440955) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 11476787339) (lf 14832738445) (lf 1572942) (lf 11476787339)) (node (lf 18144022470681) (lf 1612345848116297766) (lf 18144022470681) (lf 18144022470681)) (node (lf 4094009387) (lf 2007157) (lf 4094009387) (lf 4094009387)) (node (lf 9150418326558640242840) (lf 3457383) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 936828446616682632) (lf 5973385299) (lf 2064474) (lf 936828446616682632)) (node (lf 1859747) (lf 128108608430249) (lf 1859747) (lf 1859747)) (node (lf 102816619585683) (lf 136904835801273) (lf 102816619585683) (lf 102816619585683)) (node (lf 103916399665309) (lf 16912613392) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 30238650343447) (lf 14564368537) (lf 16913416306) (lf 30238650343447)) (node (lf 100616656707719) (lf 129758144512170) (lf 100616656707719) (lf 100616656707719)) (node (lf 16443220149) (lf 3482023) (lf 16443220149) (lf 16443220149)) (node (lf 12953518240) (lf 1572894) (lf 12953518240) (lf 12953518240)))) (node (node (node (lf 89070240874630) (lf 15638012041) (lf 16107618358) (lf 89070240874630)) (node (lf 85772310036618) (lf 63229100089443) (lf 85772310036618) (lf 85772310036618)) (node (lf 10994736873683535806474) (lf 132506990739664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 136902151184567) (lf 3178821) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13624500363) (lf 1712209) (lf 15705047146) (lf 13624500363)) (node (lf 2214830105) (lf 128108608413863) (lf 2214830105) (lf 2214830105)) (node (lf 15906349229) (lf 136905641320629) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272302936090) (lf 3482023) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 5570453523) (lf 16443449557) (lf 2064485) (lf 5570453523)) (node (lf 1417385) (lf 136904835670185) (lf 1417385) (lf 1417385)) (node (lf 6863008549520194945170) (lf 136904768684216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139100906021021) (lf 16107372568) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12282159251) (lf 136903761928345) (lf 12282159251) (lf 12282159251)) (node (lf 127005338427527) (lf 1941613) (lf 127005338427527) (lf 127005338427527)) (node (lf 1396146674501730326) (lf 3408159) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1679561) (lf 2031646) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208351879) (lf 58829979607051) (lf 12482887738) (lf 11208351879)) (node (lf 121506840682637) (lf 1089999767986790562) (lf 121506840682637) (lf 121506840682637)) (node (lf 102815948431499) (lf 134706483716307) (lf 102815948431499) (lf 102815948431499)) (node (lf 136902151184565) (lf 3391835) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 918828892453707914) (lf 114912656949392) (lf 2064576) (lf 918828892453707914)) (node (lf 106113677861009) (lf 127558852591782) (lf 106113677861009) (lf 106113677861009)) (node (lf 11745443982) (lf 139104933028021) (lf 11745443982) (lf 11745443982)) (node (lf 103366643826842) (lf 3187075) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12013723795) (lf 14564352151) (lf 16913317990) (lf 12013723795)) (node (lf 1876141) (lf 1925227) (lf 1876141) (lf 1876141)) (node (lf 1482805) (lf 139104127525053) (lf 1482805) (lf 1482805)) (node (lf 139101174472877) (lf 102265050841116) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 119309428072601) (lf 1558296054712582170) (lf 119309428072601) (lf 119309428072601)) (node (lf 8486285992611741450374) (lf 139104127639757) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101717107859607) (lf 3522847) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876181) (lf 1572899) (lf 1876181) (lf 1876181)))) (node (node (node (lf 7305658333200028598407) (lf 15906480331) (lf 16107651130) (lf 7305658333200028598407)) (node (lf 1288047087694594070) (lf 1908965) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 129204361715851) (lf 134156727894226) (lf 129204361715851) (lf 129204361715851)) (node (lf 136902151184537) (lf 3318163) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 96216999387271) (lf 63228026183699) (lf 2031694) (lf 96216999387271)) (node (lf 811043) (lf 132506789404873) (lf 811043) (lf 811043)) (node (lf 63225878470707) (lf 9298276040562678857908) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115557187765) (lf 9663922192) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 7748434236364146507923) (lf 1728663) (lf 16242311282) (lf 7748434236364146507923)) (node (lf 56628540137479) (lf 1630361895557480490) (lf 56628540137479) (lf 56628540137479)) (node (lf 12148170901) (lf 139104060407996) (lf 12148170901) (lf 12148170901)) (node (lf 106115557171361) (lf 16644276252) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 7969822190145161560200) (lf 139103053717661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11342766217) (lf 139104127393965) (lf 11342766217) (lf 11342766217)) (node (lf 101167352037526) (lf 3424567) (lf 101167352037526) (lf 101167352037526)) (node (lf 15503794375) (lf 2064419) (lf 15503794375) (lf 15503794375))))))
set_option maxRecDepth 65536 in
private def p1640601 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb2235c20903f1 0x22404f436d8776 0xd9e1b383a68777 0xdda1d3c10105a9) (w 0x5240da436b86d6 0x11b604480a086ef 0x11be062814d001d 0x11c618682230611)) (q (w 0xba2239c2050405 0x53a23ac1370052 0x4b41ad447782b6 0xbc418344798252) (w 0x11f615e830888f7 0x36a23fc32b0645 0xebc1c94481832a 0xe561d183948727))) (q (q (w 0xe121b2c36506fd 0xe161b7837f8772 0x3a241c401001d 0xfd400743f987f2) (w 0x12160eb81e487eb 0x4d2240c19b0901 0xda41c1448781da 0xd621c1c37502de)) (q (w 0xdc2244c2a10546 0x44c09b448b86ca 0xda61b48374891b 0x12021bac26b0699) (w 0x7040e284510802 0x30c06281b4891f 0xa84151835a8923 0x120624884810927)))) (q (q (q (w 0x1006228840101b5 0x12460ca819b0902 0xd3224ac0250275 0x7040f044978656) (w 0x126e0e281b68933 0x12760db802b0369 0xdf224fc11d05d1 0x5c40d6837d86fe)) (q (w 0x1286195832082e3 0xdca251c3b9072d 0x8b611684a58726 0xfae1f582bd07d9) (w 0x129e07282c1056d 0x125608d84950371 0x18a1f9c3f3001d 0xa8c18f415f82be))) (q (q (w 0x11cc18644a9853a 0x3de06080f688e7 0xc2c184820b05a5 0xa7c151834a85a7) (w 0x824106830c8957 0x4a409782e88413 0x33c06a81a6895b 0xec61da83b0895f)) (q (w 0x6da181c2a10605 0xd82258c15b02c6 0x41bc8361876e 0x30407a40c98192) (w 0x31c14e829481eb 0xac01682ec852b 0x9c01482ec805b 0xede08e813686f3))))) (q (q (q (q (w 0xd620b5c37d02d5 0xebc1d5437d85e2 0xd7c0b383588967 0x12de0968136896b) (w 0x4e225cc129026d 0x4fc0d644bb8036 0x12fe0c581e0897b 0xd72260c25106bd)) (q (w 0xed41d244c3838a 0xed612681f8874b 0xb42262c24b03f1 0x131e1a4834d020a) (w 0x3de0be80fd01ed 0xd841c744c98302 0xcfa1b0c1ed0002 0x3a1c7c35502ce))) (q (q (w 0x5240c040cb8196 0xa4e14e82928997 0xa1e14381f30511 0xd22144c251063d) (w 0xd32266c2cf04d2 0xc92267c349020a 0xee41b744d18292 0x84410a83608773)) (q (w 0x5b424580a286c3 0x134e15e830c8917 0xe5a26ac0b303c5 0x9dc1dd83978772) (w 0x21413b43b98112 0xebc1cc44d78426 0x84c16f82730756 0x3c08980da84e7)))) (q (q (q (w 0x6d216fc0ef01ca 0x27a1d5c16102ce 0x4c01143af8106 0xc82009c04b0092) (w 0x80c13140498292 0x136e0c681e689b3 0x7b226ac1c309a9 0x3f41a741ed8722)) (q (w 0xae21c8c2c5056a 0xd221d3c2b3074e 0xcac1ac44dd857a 0x13860cf81e689bf) (w 0xd3c168c10105a1 0x1396044827689c7 0xc7c1928161067d 0xe6e1d1839a89cf))) (q (q (w 0xb9c172802f0431 0xe8e06782d2805f 0xc1a274c1bd03c1 0xec05044eb857a) (w 0xec11680a089db 0x13be0c7834c845b 0xa4a0afc05302bd 0x3140aa4293818e)) (q (w 0x3ce06080f282ab 0xcf219dc2a30675 0x31c14b433d8546 0x54e0628152852f) (w 0x48a092c0c30249 0x30407c41238186 0xce6151833881f3 0x53a0a8c0c502a1)))))) (q (q (q (q (q (w 0xa8c19f414f818a 0xc061508300867f 0x11da16ac29f05a9 0x9441c74477818a) (w 0x43e05e810e871f 0xfba14dc29b0651 0x123c248432987d6 0xb7e06182de87d7)) (q (w 0x21b0c1e906c1 0xdea000c39f06c6 0x3040074363871a 0x31e063800e8183) (w 0x3a061c0c3001d 0x33400740c5818a 0xdee1f1800e819b 0x3a1c6c3fb001d))) (q (q (w 0x1c06d400f87fa 0x2e00580da800f 0xa5a006c00d01b5 0xa8c1c740db853a) (w 0xe3e0e28480852f 0x3120bac17508ed 0xc2a1cfc00b000e 0xbec18543e3844a)) (q (w 0x6dc015808e87f7 0x6dc094812287fb 0x92c14441238376 0x120625280a08513) (w 0x123e1ae812f0601 0x792248c32d09b9 0xcfc19144f183aa 0x3400383f289e7)))) (q (q (q (w 0x3a40d443f38016 0x8aa27ac4cb02fa 0x7141af44818902 0x13a60c184e889ef) (w 0x10140cb819d07e5 0x13ee00b80c089f3 0xcea247c48f06b1 0x13f61ac835f02ce)) (q (w 0xc221f9c40507e5 0xbc418544ff8582 0x9fc14081f88a03 0x7fc15f82b28a07) (w 0x141e0ff82b28a0b 0x1426185820b0611 0xc7a285c29105c9 0x143e127850d8482))) (q (q (w 0xc82286c3310a19 0x2d40f245118666 0xae410382b48a27 0x14560e281b8840f) (w 0xa44285821d005d 0x145e09e816c8a17 0x6e228cc08d0371 0x13f228dc1c10232)) (q (w 0x5240bd44fd85f6 0x1fc02880628a3b 0x63c0f0405180fa 0xacc00e80f280c7) (w 0x9940fc407d856a 0xb0c283451f84d2 0x9bc13681f88a0f 0x934110846a84db))))) (q (q (q (q (w 0x11ae17b81f884df 0x54a290c19f069d 0x148e0da81b900b2 0xc22292c1470301) (w 0x86c18545278596 0xbc4294c2e5005e 0x14b612c82b28a57 0x4660a481190369)) (q (w 0x6da297c067013d 0x51419145318292 0x73c1424533865e 0x14d619584df06b6) (w 0x7e229bc2fd06b5 0xcd4263453985e6 0xcd40fc453b83e2 0x14fe17c835a8a7b))) (q (q (w 0xfca2a0c0b903cd 0xa122a1c1d703a6 0x7140da454583e2 0xed610e83b48a8f) (w 0x1526120832d063d 0x13122a5c15d029d 0x8341d344c5843a 0x7cc27e454d8566)) (q (w 0x153e23781b689fb 0x147a2a8c3370699 0xbec29e455385f6 0xb2c2a1835f06ba) (w 0x78229ec4050592 0x150c18582fd09f2 0x1024201830d0596 0xc222aac40b080e)))) (q (q (q (w 0x1014137853d0aa6 0x102c20384090806 0x9440fc45578aaa 0x14f42a1822106b6) (w 0x101410583050596 0xc161a981e08417 0xc2417e84f906a2 0x100c2aa85570416)) (q (w 0x82e20584070812 0xd3a1a8c0670915 0x41d94403833a 0xece127833c8003) (w 0x96c0be44058696 0x10260438274880f 0xc2201fc03f0271 0x49409a440b896e))) (q (q (w 0xb9c10f82188917 0x66c0f344b785da 0x7440ca81e28a7b 0x41c10780128a87) (w 0x40407c40138096 0x51419783208097 0x83e0728134820f 0x15560dc80590369)) (q (w 0xf522abc0850141 0x86c11b40b18162 0x156602b80c48437 0xc9418f8161029d) (w 0x1576076817e8ab7 0xacc15c810101e5 0x5ae0b581ac8abf 0xd741ad82250509))))))) (q (q (q (q (q (q (w 0x158e255844c8ac3 0x159600b80190571 0x12229cc2090a71 0xb2418345678656) (w 0xbac0d9814e8ad3 0xd641ad821d02ba 0x17428f82eb85ee 0x15ae1958321063e)) (q (w 0x3641508535029d 0x174175850f0ad6 0x3661958321063e 0xe7c17c81cd06b5) (w 0xd2423b815b053e 0x17406c834d099e 0x3661958321063e 0x87e173821f05d9))) (q (q (w 0xbae1f380ad0781 0x32176c2a105c9 0x30c09a450f87d2 0x1c060800b000e) (w 0x1c1fa456b8016 0xdea1fac41b0016 0x143c1f4800b000e 0x4d401284fa86f7)) (q (w 0x155408884fb826e 0x143e08881b90222 0x341fa456d8382 0x15be2aa84fa87eb) (w 0x6e22b5c00d0ad5 0x92c122456f8ade 0x2c00683f8848b 0xc0a2b8c42b000e)))) (q (q (q (w 0xc0e184830d0446 0x6922b9c2130851 0x69607e815b02e6 0x4d22bac1630369) (w 0x130419d457781fa 0xe8e17e83a28983 0x4ca2bac15b0ae9 0x130419c413381fa)) (q (w 0x1306118843c8673 0xf5a2bcc27d07c1 0xbc4184457b84fa 0x15fe07581808afb) (w 0x12c62588153036d 0xd6a2bcc579088d 0x89418045818656 0x161608e84b68b07))) (q (q (w 0xd722c3c19d03cd 0x4e22c1c35b0b06 0x12ea2b2c56501de 0x15662ac84bb802a) (w 0xa122c4c17f02f6 0x944281858b8442 0xd3410682d08b1b 0x7c427142d18696)) (q (w 0xcf6168833d049e 0x8e611c81ef0475 0x6da0f9c1f3046d 0x5840b383ab0056) (w 0xeae09681348477 0x138e09c80270249 0x163e07e80cf0aee 0xd7a2c8c1c503c1))))) (q (q (q (q (w 0xf9a2c6c35b0b1a 0x154a2c9c34d032e 0xd3a2cac30907d2 0x67418245978326) (w 0x133c16583e70612 0xdec19b8592860b 0x154c1ac4305860a 0x7821bdc34107d2)) (q (w 0xfec0fc455383a6 0xdec137824d07f7 0xdee18283e90592 0xc161bd85950609) (w 0x7821bdc0a503c9 0x84c13b43e982b6 0x165611a81f88b27 0x5ea2ccc2c50569))) (q (q (w 0x84c22e459b831e 0x167e0eb81e08b3b 0x552013c0270269 0x5560bf817b00ae) (w 0x4e208fc11f08e9 0x93c29c4027804e 0x93e1a783030696 0xc0a23ac1010271)) (q (w 0x29c29745398596 0xa4c072856a814f 0x16c12245a1853a 0x150e0598542848b) (w 0xe7a2d1c0b70a79 0x35c1d1439f801a 0x15fe038857e8747 0x14ea273c4a909cd)))) (q (q (q (w 0x12ac168453b83ee 0x14e6067853885a3 0xc021f4c15d07d1 0x38c09c45a5825a) (w 0x169e05483e081c7 0xc221fac41b07e9 0xa3c1534347868e 0x16ae2b583f28b53)) (q (w 0xf1a2a9c1850aa5 0x492118c4410462 0x16b609a8027025a 0x16be0c581850ad5) (w 0xc222d8c0dd0271 0x5740be45b38b5a 0xa8401745b583c2 0xa742dcc1f50b6f))) (q (q (w 0xa7c15083088b77 0x5fc07682d08b7b 0xad410382d48b7f 0x2c006800e85ab) (w 0x9e2007c44d000e 0x4742b742798426 0x170e08d856e8b83 0x2e22e2c055011d)) (q (w 0x6fc2b545c78126 0x1540db45c98382 0x13de17884f680ab 0x162a2e5c06d02f9) (w 0xd7a2c5c30b0662 0xce429b45cd85fa 0x4b40da45cf85fa 0x77c28785ae8ba3)))))) (q (q (q (q (q (w 0x16bc2e481e48b5f 0x2c00680c68b5f 0xb522e4c29d000e 0x5041cf45d381da) (w 0x175e00680c08bab 0x5f22ecc19d03c1 0x176e0a4851d0036 0x17761498201056d)) (q (w 0x177e19a824d0699 0x5f22f0c1790269 0x3a42ea45e380de 0xd3a2f2c17d02fe) (w 0xd2a1d9c34b0766 0x4fc0b645e7833a 0x15d42bb85c882db 0x179c0cb85c88aeb))) (q (q (w 0x64c2e445e78696 0x7240db45e98312 0x17b60d1834c8bd7 0x17be0c880e102fd) (w 0x17c600680070185 0x11b42f9c08307b5 0x158c2d5446d8142 0x16ae0f081d303ae)) (q (w 0xd2a2fac3530611 0x17d40f045f78656 0xb2c1a585ab0596 0x2242f945ab8b56) (w 0x30c09a84f88be7 0x2c00680070182 0x6740cb82a105fa 0x84c1dc44f98b56)))) (q (q (q (w 0x17e60e2835a8beb 0x65c1f985bd0ad5 0x14da1f9c5ab033a 0x75c2d583090686) (w 0x4da1f9c4f907e6 0x13e60018017024a 0x16ae043808907a9 0x3e22fdc08507ad)) (q (w 0x74c0f144f989f2 0x29e04180a683c7 0x10d2288c1450a21 0x3022fec437066e) (w 0x6c0b3823b00aa 0x5840b2817b02fa 0xa8c14f83488037 0x6d40b981348477))) (q (q (w 0x18060a483228bff 0x83a2ccc0e50b31 0x65c1a6420f89c6 0x142428144e3865e) (w 0x135a301c2fd06be 0x5c02544d7872e 0x9f613e84088097 0xd72124c2490535)) (q (w 0x15f42c7429b8656 0x8940fc4409820a 0xc522c7c30b0412 0x362124c3130492) (w 0x1740a746058522 0x163e126858e8c0f 0x1652304c21309c9 0x9c2ac42338466))))) (q (q (q (q (w 0x1566076855d02f6 0x58616881610679 0xcf60b2816306b5 0x122a2aec0270b11) (w 0x1626070848b804e 0x17dc14d820d0a05 0x93c184420d892e 0x146608d8518849f)) (q (w 0x1c00580c10301 0x82a2cac5d5001a 0xa4410f45d58272 0x17de165824e843f) (w 0x182e0fc82cf069d 0xf0a306c12f08f9 0xb1415b44c18982 0x26404981b68c1f))) (q (q (w 0x184e08881368c23 0xd322f8c00b0be1 0x172230ac3370332 0x2c0474617899e) (w 0x7340054619801a 0xbc422d461b893a 0x61c2ca461d88c2 0x7342e841918322)) (q (w 0x72400d835a8b2b 0x6460c8817c8037 0x17462e485f105cd 0x5ea2e6c1cd0b99) (w 0x187e003800b0182 0x7d40fb82850911 0x94e129815e8c43 0x188e1cf85f10375)))) (q (q (q (w 0x6ea26bc4d70aad 0x86a312c5f10c32 0xbc417485010a12 0x155e1b485568c4f) (w 0x23a08bc1170371 0x1892314c003000a 0x72c08b4625873e 0xc0028090822f)) (q (w 0x18b6165834e8c57 0xd3c24b810102a9 0x187e1cf861e8c5f 0x86413180030405) (w 0x6460a481908433 0x50e0c381430b95 0x61e08280fd0569 0x18b20c8c1190321))) (q (q (w 0x341c641a18342 0x11da1c6c00b000e 0x172e18f832100ba 0x181e18f86070641) (w 0x18b60da831906b5 0x182a167c2cf03f1 0x75c2e7453b8a76 0x11641f9845a8b9f)) (q (w 0x74c2e4460b88ba 0x90c131463183ae 0x2b41de406980d2 0x74c00743bd8152) (w 0x74c2c1463383ae 0x59c190463581aa 0x95403d463782ba 0x169c1f8407b84be)))))))) (q (q (q (q (q (q (q (w 0x36006861e8b4f 0x2c61de80b1077d 0x172425b85b90be1 0x3541998582877b) (w 0x16e605583cc877f 0xf221c8c52d0721 0xf52054c0ab0152 0x2a605483cb015e)) (q (w 0xd7a057c4490719 0xe7c250438d8b16 0xf2e06a85ce8793 0x7821eac1c10231) (w 0x224223444983aa 0x884141452d8846 0x173e05a84f08b17 0x187e0378071018d))) (q (q (w 0x132231cc29f0565 0x175a264c39f000e 0xc7a2ebc00b000e 0x18ee195849704ae) (w 0xb4229fc1d70a7d 0x15ec20c42d18656 0x13260c584c88af7 0xc0e06782c10605)) (q (w 0x2161eb80850831 0xebe1d783bb07b5 0xe42046c08d022d 0xfcc1e54117858a) (w 0x15602b80548723 0x18ba169c5bd05a5 0x12ac0b043cb8326 0x35e06b860282c3)))) (q (q (q (w 0x93a1edc3f30bed 0x3441e5424f8b7a 0x163e2de858e8797 0xf6a06bc1dd01ad) (w 0x7c40f941dd81a6 0xf6e09685f083e7 0x78a2fbc2fd0615 0x13242c841e3830a)) (q (w 0x312264c1c50926 0x40424540c5828e 0x15660c585588917 0xf9a0a3c1470bc5) (w 0x3dc26545e38b72 0x4cc28e40f78292 0x734012861901c2 0x46c1bb81bb0392))) (q (q (w 0x90419141338292 0x1e605d80788377 0x16e02c805b0649 0x6ea120c2890505) (w 0x123400541bb8662 0x186030809c891b 0x52e0a582430649 0xb9228ec6390a99)) (q (w 0xbb22a6c21d044a 0x164c22342ed853a 0xc2a301c45d0882 0xe42ea46198b5a) (w 0x9d604482748c5f 0x18e6115803b078d 0x18f61dd839704e9 0x1826221860907d9))))) (q (q (q (q (w 0xa0a2dbc29d0b6d 0xf120f8c1ef03e2 0xe5c2c943c589da 0xf8e11083e2872f) (w 0x142c14882250481 0x134c248858a8483 0x1402b84d88b17 0xc3c27080128b27)) (q (w 0x89c1128221016a 0x2d62c984768027 0xa0c00982310c71 0xe6414983930512) (w 0x1174301858b0426 0x111c220828704f6 0x6b4093810e861f 0xd841b1804f0362))) (q (q (w 0x854108824703da 0xe8427282750516 0xdbc1b6837f0946 0x8b427681fd03f6) (w 0x10ec1ff8231078e 0x13e0448441089e 0xc8c27780b50699 0x13a05ac24b04a2)) (q (w 0xa0c00983c7015a 0xb5c1208457016a 0x22421b8469061e 0xa1c0f8844707e2) (w 0x53a009c1ab04f6 0x15c0ba404f8486 0x2d611d84c6815b 0x43e1a482ab063d)))) (q (q (q (w 0xc7c1908197009d 0x118a027c4ef069a 0x14f42e440138026 0x49e059854309e2) (w 0x163a0bac60908b1 0xc2c23141b184de 0xa0c112845104de 0x9f2009c013049a)) (q (w 0x7b611e838b0736 0x60418c84790269 0x17bc07685d30b92 0x1b6105814300da) (w 0xaca0a1c383013d 0xa7414f84a904ba 0x7ee17885088303 0xa44112850d0509))) (q (q (w 0x7bc2a241fd8a16 0x97c056847e8423 0x85609a820a815b 0x43c131422d88f2) (w 0xd2415e8430821f 0xf8c14242478656 0xa4c05a850d04eb 0x91e1958211048e)) (q (w 0x5cc0ad822d073d 0xb0c14983210b96 0x8ec0d582470a06 0xcac1a48497099e) (w 0x862116c013086a 0x1744256821d098a 0x2d41788581067a 0x8ec24b821103fa)))))) (q (q (q (q (q (w 0x10c210cc32b099e 0x8b410c85030592 0x125c11d8349015a 0x4c0d584350656) (w 0xaac15885b28433 0xfa40a7805704c6 0xf8c14282890376 0xc92116c1ab0416)) (q (w 0x8b4149855b0b26 0x9d2116c2110356 0x4c10c822d0496 0x74c2c9814e845b) (w 0xa142c6824b0376 0x7f417883e30616 0x188410c81ab045a 0x8b623082110026))) (q (q (w 0x3741e880670285 0x29405985090b5a 0x16f40f281830a06 0x10440ec81ab03c2) (w 0x4c10583ef0112 0x1184222822d0432 0x140c0fd8460848f 0x91c00982810b6e)) (q (w 0x163430c422d845a 0x3b4318839f0756 0xa240dd82930ab2 0x18842a983e3050a) (w 0x4c0d5820b0422 0x4042ae820a848f 0x1634318857d0316 0xf8c178830b005e)))) (q (q (q (w 0x8440098621048e 0x91e116821908c2 0x154c2de80d70ad5 0x4c10581d9097e) (w 0x1184123822d0432 0x92c0568262845b 0x89416182ab03f2 0x18c429f85810526)) (q (w 0x133c02781970b92 0xcac24b823b0692 0x4c0d58219045a 0x2b41268274815b) (w 0x82428141ab88c2 0x4c21a81d90926 0x6ae23080ad0356 0xc7c14984eb0861))) (q (q (w 0xa14112822104aa 0x2b40d5832b049a 0xb142f342198026 0xe7c11dc293045b) (w 0x75c12a847f063e 0x7d410c83f30c6a 0xcac1268561050a 0x86605681ab0026)) (q (w 0x10aa123c3f30885 0x864281849303b2 0x2b40d582690026 0x9d612a83228433) (w 0xb9425685c902ba 0x10c4195847b0596 0xe2c2ab83dc8517 0x4e40d783ed0072))))) (q (q (q (q (w 0x16ac0ce810905a2 0x82c2e882e90152 0xa2c1f9853f03a6 0xa2e0de826b0656) (w 0x884112821d0852 0x9342b0828503ea 0x4c10c81fd0656 0xa2c12380ad0356)) (q (w 0x7d41108225043a 0x9340fe82850ac2 0x2b40d580130656 0x16dc28142478432) (w 0x9a410c82470502 0x4e00980ad0356 0x6e40a28111073d 0x26604980990c22))) (q (q (w 0x1052056c5190a9d 0x3bc01f41ab8026 0x8661cb80a0807f 0x132a091c46f0245) (w 0x30a078c0f100e2 0xddc298802b0116 0xa4c2488468848f 0xf8c1418289049a)) (q (w 0x26604c81e484d3 0x1464056808b018d 0x3a412f84ca8517 0x4442e4429f8c02) (w 0xadc00a82c50276 0x5610080ef04c6 0x98408d805f018d 0xd3c15b83190aee)))) (q (q (q (w 0x172407282c5099e 0xa2c04a809b0396 0x116200ac533002a 0x6d4084844104e6) (w 0x72c2e4405f851a 0xc5c267805f038e 0x9ec00a823d063a 0x17240888130802b)) (q (w 0xa2c07785dd058a 0x26e072860e80bf 0x26c2e481cb00bd 0x96411282270a66) (w 0xa7400a851f04aa 0x30c0da40158846 0x1464056846f0116 0x72c2cc862280bf))) (q (q (w 0x7d42b2805f012a 0x5414481070506 0x11a413480130846 0x3a40bd4015850e) (w 0x91a045c1490bd2 0x234005409581e2 0x111c00a820a811b 0x70c2ec8098802b)) (q (w 0xa0c0fa84370416 0xa2414380130846 0x5623480150526 0x127a04cc0130841) (w 0xa0a056c225043a 0x1802061c1f503ee 0x17b2083c24b04a2 0x92c1288533099e))))))) (q (q (q (q (q (q (w 0x147c12880b48277 0x70e06181f10506 0x70e0e180ad0415 0x13c20e3c0130845) (w 0x185a0e5c51b0126 0x92c12882890a66 0x72c0d883e30506 0x10dc0e381c30186)) (q (w 0x541208469050e 0x30e1f9841e802b 0x4c00a81ab0132 0x71e013846e8387) (w 0x18b20e5c1fd0029 0xefc00381110756 0x15942ee82bf058e 0x73c249805f01de))) (q (q (w 0x3be1b583ac800f 0x7c60e283fd0a8d 0x17520fbc2430636 0xb0407e830d008a) (w 0xa140dd8145073e 0x12bc24980b907c6 0x7140f281c503c2 0x540e1843508c2)) (q (w 0x8841fd8460828b 0x514149850d050a 0x70c21a81c50926 0xe3a0a2c211002a) (w 0x51410581e10a1e 0x540e18435038a 0x10441a883d0828b 0x38c09e803907de)))) (q (q (q (w 0x794288856b0c22 0x78414983a30306 0x140c02f800706f6 0x10d40e28493028a) (w 0x118410580150386 0x1354278838e800f 0x70c0a280070166 0x1702003c015086a)) (q (w 0x1534142405f838a 0x17c10540b38a1a 0x1c00a81c3086a 0x1444170833c800f) (w 0x71430881e480bf 0x4ee126813a828b 0x82a113c5c90791 0x96418f82930136))) (q (q (w 0x73431284cf04aa 0xcac09d85610392 0x734287409b8c42 0x82c26786250277) (w 0x188404d826b0c2a 0x54003832b0386 0x133c12a847e8137 0x87417486250366)) (q (w 0xa141ab81c9039a 0x14da120c32b0ac2 0x133c05a8625039a 0x904125824d0a66) (w 0x72c06c829d0422 0x1c19581c30136 0x18a4039409b802a 0x158405a824b021e))))) (q (q (q (q (w 0xf6c28a85550422 0x125c2678197033e 0x17e424982250a3e 0x70c04d83f3038a) (w 0x26e00a80070656 0xb242d2856f0415 0x73c249851f0692 0x15d410540b58656)) (q (w 0x2d406c82f905c2 0x124c2818281041a 0xa0413f8535039e 0x540e180070136) (w 0x14c40158376800f 0x98430f83a68057 0x26e07681330996 0x127430d8355053d))) (q (q (w 0x52427a40b58292 0x43c037808e821f 0x26c00d80b50246 0x84431080f100da) (w 0x1b60838285044a 0xa5c298802b011d 0x1b4149814b0092 0x41c00a828507c6)) (q (w 0x82a024c0070356 0x1240e782470afe 0x1c00a81ab0292 0x1b60e681188093) (w 0x187c26580e701ed 0xba400d81210c4a 0xa14112821d015a 0x41c31080b303fa)))) (q (q (q (w 0x6e00a800700da 0x644073805f0351 0xddc03885db0996 0xa040e785b7048e) (w 0x5402480990036 0x9c41314049800e 0x14940c682930562 0x7dc0a3806f0296)) (q (w 0x5242b0821103e2 0x1240a281c5020e 0x1c04c8149002a 0x78c03884c880bf) (w 0x6c3088095048e 0x151c02f83d5023a 0x12404c8149038a 0x172200dc007002a))) (q (q (w 0xac0e481cd0116 0x90c2b380f1018e 0x5f2015c32b0c02 0x1b42f4849704ae) (w 0x524300802b0526 0xa4a015c32b0ace 0x156431d861f023e 0x75c10583f50b7e)) (q (w 0x147c112858103a6 0x6ac0c783f309de 0x6c195802b0836 0x1e0098015000e) (w 0x4e22f83f308cd 0xe400ac1370415 0xae16584028037 0x344165819d080a)))))) (q (q (q (q (q (w 0xcb4267404987e6 0x107426b83d680bf 0x3e2036c419082e 0x4e2037c137002e) (w 0x22e07c80270082 0x23e0ce81970ad5 0x12e09a804b026d 0x25604f83bb0bf5)) (q (w 0x16440e281970a45 0x714249808e8133 0x26604c81110b22 0x68a04dc03b0145) (w 0x20c050409f82ca 0x4e0098464815b 0x1782059c03d0c25 0x14242c640b58236))) (q (q (w 0x10dc218830b0856 0x8fc10b8000818f 0x9f413b824901be 0xd9c1cd83b1054e) (w 0xa3c1c4838b070e 0x18dc219813f097a 0x10941fb842f0526 0x21c0ab842d037a)) (q (w 0x621b81db07b2 0x42419181ed035d 0x417282e9052a 0x9ec1da8429010e) (w 0x57425a834d07b2 0x15c40b3816303b6 0x15a42fb82bb0596 0x10dc21a84eb060e)))) (q (q (q (w 0x31c0de84310856 0x12d4137834c8003 0x10d2043c16702c6 0x82a06fc4310a4e) (w 0xc2409481690096 0x31c21a84310c1a 0x3ac0bb84d881cf 0xd34125820b026a)) (q (w 0xd64110826f03f2 0x183428481290856 0x10dc06384350862 0x8aa075c0e7081a) (w 0xa9c1d483950ae6 0x37400d842f051e 0x10cc0aa84270c4e 0xcd419583430466))) (q (q (w 0xaec073840d01d6 0x7343068309085a 0x21c11784310252 0x10d421b842b018e) (w 0x6c06f85708037 0x10ac21b8435010e 0x101c206401b818e 0x57420a834d0002)) (q (w 0x15c40e4816702c6 0x6c18385f70596 0x10dc21a8431018e 0x18a42e284d88003) (w 0x140c2f5849d0496 0x17d4164841503f2 0x10a421384dd0692 0xa842dc80670a3e))))) (q (q (q (q (w 0x10c4178842f05f6 0x6641e6815b0002 0x9ec21a8189081a 0x17f421b816306ba) (w 0x147c1a6401b87ce 0xa8421a85fd0036 0x10dc000843105f6 0x21e13681a08037)) (q (w 0xa3c04d80ef05b5 0xad411a842d0782 0x7e421980db061a 0xcd419580fd00ce) (w 0xd241a78213081a 0x109c1f385e30b2e 0x21c1e6851f0852 0x10bc00d85710596))) (q (q (w 0x10c417e82fb05e2 0x10dc00082a105de 0x9c1054001886a 0x21e2bb820a8037) (w 0x13b2037c06f0269 0x6ba04dc22b094a 0x25420c40c7870a 0xbc42c64095875e)) (q (w 0x39e0e781b481bf 0x3ae0b3815d0645 0x1b2077c1bf03c1 0x27c1a740f18af6) (w 0xb4409a409f8692 0x41e02e815281ef 0x43e06a83370b05 0x78208cc2330619)))) (q (q (q (w 0xec04d411d832a 0x10f426082130077 0x118204dc3c308b2 0x48e00084690722) (w 0x17fa077c18501dd 0x4ce24c81110382 0x7a40f582db0871 0x2d403880c4828b)) (q (w 0x98415c40718416 0x64c16583b2816b 0x5fc2f28160818b 0x5241cf8193018a) (w 0x82a038c0710282 0x12fc1cf40c58266 0x3140a081c50926 0x1c20a0c4690267))) (q (q (w 0x4cc0a0818f0ac6 0x3840064071818a 0x31624c820b01de 0x63c038859b0ac6) (w 0x1c4062817a81df 0x1132038c0ef089a 0x62c2d740c581de 0x1c603880c50416)) (q (w 0x1572062c0070671 0x1182070c0e10316 0x3141ad40ef85fa 0x75c077835f01aa) (w 0x3560708632818b 0x35425f8553001d 0x136a062c469018a 0x78206ac0a9014a))))))))) (q (q (q (q (q (q (q (q (w 0x31410540eb81d6 0x29427880d481df 0x6bc16c845c81ab 0x20c153822b095a) (w 0xaec11780450436 0x108c1f083f108ae 0x110428483090616 0xe406e80ed08c6)) (q (w 0x4a409784b9026a 0x167c22481e7037a 0xe4c062818f00c6 0xdc41b9837f074a) (w 0xfc2099c07106de 0xe421183e1015a 0x3542cf84490972 0x4cc038818f00c6))) (q (q (w 0xe3429b4063818a 0x48c0eb80d705fa 0x6142da407188d2 0x96c27780c4815b) (w 0x2b40c281e102ce 0x158c070800c815b 0x2b403180ef031e 0xfcc220400d8416)) (q (w 0x4541054063887e 0x3162c4856a815b 0x2009c0130001 0xcac18f40d5801a) (w 0x18e031800081af 0x1632070c5bd0361 0x6740ee40ef8926 0x1c40004123819e)))) (q (q (q (w 0x4ce15e824e80e3 0x82a03fc0bb00fd 0xdfc0d640c5818a 0x112c00383588283) (w 0x2a0a3c2a30542 0x4ca005c3bd0b76 0x8cc02041338c1a 0x1b603683e48297)) (q (w 0x11b41b784a30c05 0x2a403685f30af2 0x137c17e830480db 0x1c1f883ef07da) (w 0x16141bc83b682a7 0x11bc0dd81f882ab 0x8042d6802705f6 0x394184830303fe))) (q (q (w 0x14a20abc2c1094e 0xb40dc415b85e6 0x1524234402d896e 0x1b40a941618a1a) (w 0xe7c2e6846080db 0x5a607281c682c7 0x13fc1cf416382c6 0x7e423085cd05f6)) (q (w 0x1c0b1855f03fe 0x11a40a4818102c2 0x7fc28e826282c7 0x1c24781f90636) (w 0xd0413141778302 0xc6c1a6417b863e 0x15b40d1817b04aa 0x45c1cf82b30abe))))) (q (q (q (q (w 0x5340a480730302 0x626157801a830b 0x62403e856d013d 0xe7c237818504b2) (w 0x5240c08163022e 0x1e6010807880fb 0x98404682530166 0x82c159852108de)) (q (w 0x45c1cf826b0a0e 0x8403f409f8302 0x126404680b304a6 0xd0c241839f0416) (w 0x53418f80d7013e 0x60408b826b0a0e 0x57c03c402180fa 0x11bc2b6808d0166))) (q (q (w 0x9ac1cf802104be 0x6040b081170a0e 0x139a010c07d0416 0x2ec0d2807b0276) (w 0x9c059856d02be 0xe7c1058161011a 0x8403e818108de 0x82a010c20b02d2)) (q (w 0xca2010c0210aca 0x16541af4027854a 0xaf42314079839a 0xc9412e82b300f7) (w 0x1e419f800700f2 0xacc15c81010bae 0x84192832104ba 0x860c08161000e)))) (q (q (q (w 0x2442af811309f5 0xa409b407d8c56 0x1fe29683f08053 0x1fc013809b0885) (w 0x8a409781e105d6 0xa4018803d0472 0x175c00180330abe 0x33415c82b30202)) (q (w 0x1f4250856505be 0x97c190834302fa 0xaf40b0850703f2 0x60415981010bae) (w 0xc94121825d0572 0x9e10580070042 0x7e401380ad043d 0x4042eb81610a0e))) (q (q (w 0x97415c81810566 0x22413c4027864a 0xc615f84608053 0x175c0188071074d) (w 0x97415c82b30202 0x9e0c08325004e 0x53c15c80ed0415 0x84013825d0486)) (q (w 0xb540bc81768063 0x33c17e82ff05f2 0x4a4243820a8067 0x1c195803306be) (w 0xd0c130817e8067 0xd3a038c2b50572 0xaca03ec259055e 0x5cc03e807f82f6)))))) (q (q (q (q (q (w 0x1c618f807102f2 0x61c07480b502fd 0x1c419f8033073e 0xc7c013818102c2) (w 0x31c23640338062 0xb0423040718be6 0x1f615a832b073e 0xbfc1af81290429)) (q (w 0x1c10381f900fa 0xc7c013818102c2 0x52c25c407d8062 0x13fc1cf80f30bee) (w 0x14140fc82fb06be 0x1c195807d08c2 0x1418f818102c2 0xc4019855b0012))) (q (q (w 0x1b203ec0270042 0x12e40ea80390af2 0xabc2388462811b 0x26c03d82b48137) (w 0x139c28381f900fe 0xcc2ad805700fa 0x60401080270062 0x454037402182c2)) (q (w 0x21405040278016 0x534192403188da 0x48c00040338486 0x5540b08607067e) (w 0xbc17a800b0416 0x2e06a846302b6 0x118a012c0250121 0x784000402f8816)))) (q (q (q (w 0x181c19f802f0686 0x3e400b84b90c26 0x354010816101ea 0x16c0124057819e) (w 0x4d409481e0804b 0x1b202dc20b033e 0x15e4000805b0c5e 0x181c19f80570016)) (q (w 0x18203dc16101aa 0x22c012812b000a 0x7541058139026a 0x84003805b0b9e) (w 0x181c19f8057019e 0x9603d816101aa 0x10600280090081 0x111a012c0250001))) (q (q (w 0x15e23180630b3a 0x94105811100dd 0x9606a8021019e 0x118c200853908d1) (w 0x11a2005c0250016 0x9600084630246 0x14f42d180a50789 0xf44055852e80c3)) (q (w 0xa41ce836b00c2 0xfbc20884210112 0x46402040298002 0x49410581370096) (w 0xa411e855b0012 0x51c222845b087e 0xcac0b0800f0622 0xe8c010800b0c0e))))) (q (q (q (q (w 0x2c01086070656 0xbf426f82d28013 0x2c0108007019e 0x2c1888147018a) (w 0x9541e540098012 0x137c097839e8053 0x1182030c4a10536 0x354303807b8656)) (q (w 0x1182004c00b0012 0x1f600580090a56 0x35c06c802900c1 0x51c003800900fa) (w 0x133a004c3110016 0xcac06b806104aa 0xc440058147000e 0x1c26180008053))) (q (q (w 0x2030c0090016 0x24019800b03e2 0x1114109861c80fb 0x8bc1f780630902) (w 0x7c01c8461061a 0x78407e81050206 0x32c00081e5014a 0xd7c0db849d0102)) (q (w 0x2c003807d039e 0x97c01480090066 0x7e030831b04ba 0xbec1198205046d) (w 0x21a030c309061a 0xb203ec35f0366 0x80c0f783010242 0x642ea40038006)))) (q (q (q (w 0x584030800308de 0xc9418881470042 0xc7c00583530012 0x1fe25d820a805b) (w 0xfe2042c02d04c6 0x2c0428073071e 0x98c00484d10066 0x1254105402d805a)) (q (w 0x41403e8353005a 0x33c005800701fa 0x2400f831f064a 0xc942378008805b) (w 0x14401e80ba80fb 0x3fc0e781c5026e 0x1f408d801b0b86 0x2c0b0820b00d6))) (q (q (w 0x6e0168009003e 0x134400d807f00e5 0x6e0048033003e 0xc237801901c5) (w 0x182001c35f019e 0xc17d81f9059a 0x71421a400386be 0x51c00380030033)) (q (w 0x2419283110016 0x6c13180210052 0xe1058161003e 0x2401480190015) (w 0x33c1f581e08033 0x2400c80010037 0x7bc1048300803f 0x5840aa801f04e2))))))) (q (q (q (q (q (q (w 0xc06780290012 0x1c005801906be 0x39c31240038416 0x1ba00cc39f0be2) (w 0x6403c81110292 0x51c00480030416 0x1c18880210016 0xc28785c88007)) (q (w 0x70400040098416 0x2600185c90012 0x1102005c34504e9 0x2541b784a302ea) (w 0x90c131842300ca 0xab415880c10816 0x2e409c848d007e 0x79401c81a70016))) (q (q (w 0x2340a9806d03c2 0x1724004800d053a 0x2e2bc80030526 0x16c0cf82ad069d) (w 0x99c279401984d6 0x64234401f84aa 0xc14985c90016 0x14b401d83c68017)) (q (w 0x118c03180570462 0x2c0ea851307e2 0x2e00185c90012 0x2c00cc291004d) (w 0x2e105800d0006 0x302010c0a509e1 0x5c01e82b100d2 0x7c25c806f026a)))) (q (q (q (w 0x79c006819f0416 0x8405881e50252 0xc2e4800b014a 0x172400580210152) (w 0x842d3400b8006 0x50200bc0030b92 0x7941b785f3037a 0xc403680f1016e)) (q (w 0x7e2bc80390082 0x7c09c82ad005d 0x4f42e480190526 0x34004814f0006) (w 0xfc410580170016 0x1040958014802f 0x5c0ea85cf013a 0x2c0a7805900a6))) (q (q (w 0x2400185c9000e 0x1d41314009801a 0x7e40d3807703fe 0xc5c198829303c2) (w 0xd7414d82f905fe 0x240eb848506be 0x172414e8007001a 0x17a004c0010006)) (q (w 0x1334235400b84ca 0x1c19584df0016 0x2e0048003053a 0xa7414981570415) (w 0x37a00ac0030012 0x5e28081fb03b2 0x150200cc0250011 0x5c19881050466))))) (q (q (q (q (w 0x64280837d0afa 0x24001829d000e 0x108200bc0150002 0x7e01c83ef00e2) (w 0x15f431384750212 0x2c4091800709ee 0x5410581270b46 0x66c0f081bd0006)) (q (w 0x940008009002e 0x168410740158012 0x118200bc0cf0526 0x130a005c00b002a) (w 0x54000800700f6 0x5400b820a802b 0x6400480030016 0x138c12a80ea8007))) (q (q (w 0x18cc1ae40098006 0x65c004400b88d2 0xc06880070016 0xcbc1998468800f) (w 0xe0008003000e 0x12f2003c26d0a41 0xdbc1bf816d09d2 0x134a004c37106ca)) (q (w 0x2005c47d0446 0x19c1dd40158c16 0x2f405f82dc802f 0x860fd80de8033) (w 0x9628480ef0615 0x1402013c0cf0915 0xfcc1e740218042 0x69a014c3d307a2)))) (q (q (q (w 0xfba016c0db030e 0x2841f7402f8286 0x43c00185228063 0x342318461038a) (w 0xa400040338002 0x400684128053 0xa4c11685c88077 0x54402e832b01ae)) (q (w 0x118c0e281d70a96 0x574000800d08c2 0x20c06380a6807b 0x6fc0e8842307c2) (w 0x1060de803b0002 0xfb2028c6330001 0x2400b40538106 0x2600080670112))) (q (q (w 0x1284195823b044d 0x1660cb80ae80af 0x40ce81970801 0x40ce805880b7) (w 0x12ac28f853a80b3 0x96012846080bb 0x11c01c821900c5 0x1142d84047802a)) (q (w 0x20401b802f008e 0x1084011849b093a 0x4c0048067007e 0x111400183ef0172) (w 0x8400684110a06 0x79405281830b7a 0xa40f083e905f6 0x417e800f023a)))))) (q (q (q (q (q (w 0x9413d84610416 0x19c1dc84208047 0x84c04983ef0bd6 0x3420884450422) (w 0x8400a81e5014a 0x47401483e90b7a 0x18c13d84610002 0x9417e800f0046)) (q (w 0x7840b2835d08c2 0x401282fd001e 0x13e42d6402388c2 0xbe000820b001a) (w 0x3e425d801d04c5 0x761058001001a 0x7409c80390061 0xa3c16e83ad06d6))) (q (q (w 0x4c040824501c2 0xbc001849b0986 0x8c22a806f0212 0x3400783e902ca) (w 0x540f280a503c2 0x82c00085bd0042 0x118401282fd05de 0x41c2398262803b)) (q (w 0x12c424d800500aa 0x78400680e10b8e 0x79418680450006 0x7cc19d40058002) (w 0xb4022800506ba 0x3f4001830d0272 0x344204801b020a 0x16f40f28021003a)))) (q (q (q (w 0x82c006846103c2 0xc00940058002 0x2404c841e8037 0xfcc207820b0622) (w 0x11fa004c001001a 0xdc411e83650a2e 0xcc20f80170c7a 0xcac14d847904f6)) (q (w 0xa403380090026 0x176400680af081e 0x67c0cb818307e6 0x794052800503c2) (w 0x141f984430002 0x141f983ed0002 0xfcc02c40098002 0x760008005002f))) (q (q (w 0x141f985d9015d 0x147c2a840218002 0x8419b835b05ee 0x740048493000a) (w 0x10c10e8034800b 0x47c174835f012e 0x45417c81370262 0x82c0048005090a)) (q (w 0x1c41f640058002 0x4241a584750072 0x15ac20f846105d2 0x6f40fa83e3043a) (w 0x7140e981d903ae 0x2941ab83550416 0x26002800103be 0x761a585df059d))))) (q (q (q (q (w 0x74c0eb82ed0ad6 0x40ef820b06aa 0x15f2010c009000a 0x75c007846108ea) (w 0x82c000800503a6 0x40418484608047 0xb9c14e85c9003a 0xd540e981d7026a)) (q (w 0x40ef820b06ae 0x8a00ec009000a 0x7140ec81bd003e 0x400e8109014a) (w 0x166402e401f800a 0xfcc01080af05c6 0x77c004801d003e 0x1400081d303ae))) (q (q (w 0x75c00b40098416 0x400481e7000a 0x3c2048460802f 0x82c00481e7002e) (w 0x140e281d303ae 0x13f411b40098002 0x11400181fb0a02 0x1184280840903ce)) (q (w 0x12242b581c50046 0x74c10581d70012 0x1482007c001000a 0xa401c826b08ea) (w 0x410580a70142 0x161c052836907da 0xf74029800d081e 0x140e2841f03b2)))) (q (q (q (w 0x3da00bc00107e6 0x6bc00981090c0a 0x14c00b838b097a 0x23c207841f07ba) (w 0x12242b5800f07e6 0x75c0de800d0012 0x140e281d303b2 0x322004c20b0002)) (q (w 0x434085804d02b2 0xc5418982990022 0xaa416e8019028a 0xd9c25983b10b52) (w 0x5ac0b88389070e 0xbbc07d81bd097a 0x54147813f01ba 0xc242d680e508aa))) (q (q (w 0x40e28461004e 0x14028820b0012 0xfbc04183de801f 0x3c000800503b2) (w 0xdd4014400f8036 0xc4c19383ed014e 0xe2c1c383690762 0xf7402c81bd097a)) (q (w 0x114c147813f03b2 0x5410580db0b32 0x2bc06980570026 0x3c1f9803d03ae) (w 0x4004800503a6 0x3c1f983dd00a6 0x26000800503b2 0x3420883f3081d)))))))) (q (q (q (q (w 0x30c004c0090002 0x10840008005038a 0x400281c50012 0x1ba004c469000b) (w 0x141f8400f8c1a 0x33c0ce824e8023 0x14006804b00de 0x5e000820b0012)) (q (w 0x5bc0c1813303c1 0x19c051837106ca 0xaf400580070052 0x4400480a5002e) (w 0xe409a80dd0b7a 0xec000820b026e 0x3c02d4007800a 0x1c0f381e50b0e))) (q (q (w 0x40048005001a 0x1e00284630416 0x23a005c00508c5 0x240f381e50252) (w 0x82c00085bd000e 0xd0c088804e801b 0xa4c09481e10612 0x2c000812d08fa)) (q (w 0x1c10581150012 0xe42d885a8801f 0x4fc1c0835106ce 0x44421180a502da) (w 0xaec0c18115002a 0x4b423e84570612 0x7840cf802900ce 0x410580070252)))) (q (q (w 0x14004800d0076 0x340078012801b 0x59c200400d8016 0x16c0f0834d0056) (w 0x40058009000a 0x2e00283f1001a 0x4a4096834703c1 0x2c00380090002)) (q (w 0x100402083f0801b 0x2c13580490052 0x78400381090006 0x14000800d00b6) (w 0x284630012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640601 : (runProg 5 (evenMask 217) (s1640601,get4 s1640601 0) p1640601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h48 h55 h59 h61 h64 h79 h88 h95 h97 h107 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u60 := (R u64 (R u63 (R u48 Z3270 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1640601 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u107 Z1792 107),(R Z4016 u62 62),(R (R u1 Z18 1) u2 2)⟩,⟨Z618,Z2375,Z618,Z618⟩,⟨(R u82 Z1000 82),Z2802,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3577,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1942 98),(R Z4063 u60 60),(R Z190 u66 66)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R u82 Z2586 82) 98),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1069,(R (R Z2960 u123 123) u125 125),Z1069,Z1069⟩,⟨Z1440,Z3758,Z1440,Z1440⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u107 Z2093 107),(R (R Z4113 u62 62) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2680,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1262,Z3111,Z1262,Z1262⟩,⟨Z1528,(R Z3903 u32 32),Z1528,Z1528⟩⟩,⟨⟨(R Z509 u66 66),(R u111 (R u107 Z2214 107) 111),(R (R Z4163 u56 56) u60 60),(R Z509 u66 66)⟩,⟨Z948,Z2733,Z948,Z948⟩,⟨(R u82 Z1323 82),Z3317,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z3960 u62 62),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1836 98),(R (R Z4032 u23 23) u60 60),(R u65 Z28 65)⟩,⟨Z634,(R (R Z2379 u109 109) u112 112),Z634,Z634⟩,⟨Z1023,(R (R (R Z2907 u88 88) u119 119) u128 128),Z1023,Z1023⟩,⟨Z1424,Z3594,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z233 65),Z1955,(R (R Z4069 u32 32) u109 109),(R u65 Z233 65)⟩,⟨(R u48 Z781 48),(R (R Z2620 u55 55) u59 59),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1107 82),(R (R Z2991 u60 60) u62 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1446,Z3791,Z1446,Z1446⟩⟩,⟨⟨(R Z403 u88 88),(R u34 Z2125 34),(R Z4146 u56 56),(R Z403 u88 88)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2690,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1274,(R (R Z3118 u123 123) u128 128),Z1274,Z1274⟩,⟨Z1533,Z3918,Z1533,Z1533⟩⟩,⟨⟨(R u107 Z542 107),(R u107 Z2257 107),(R (R Z4167 u60 60) u62 62),(R u107 Z542 107)⟩,⟨Z952,(R (R Z2750 u119 119) u125 125),Z952,Z952⟩,⟨Z1341,Z3337,Z1341,Z1341⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3974 u79 79),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1854,(R Z4048 u60 60),(R u1 Z103 1)⟩,⟨(R (R Z670 u79 79) u109 109),Z2525,(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1051,Z2912,Z1051,Z1051⟩,⟨Z1428,Z3641,Z1428,Z1428⟩⟩,⟨⟨Z244,(R u48 Z2020 48),(R (R Z4075 u32 32) u56 56),Z244⟩,⟨(R u48 Z792 48),Z2636,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R Z1126 u88 88),Z2997,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3837,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2160 98),(R Z4152 u62 62),(R u65 Z434 65)⟩,⟨(R u82 Z907 82),Z2696,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1283,(R Z3123 u128 128),Z1283,Z1283⟩,⟨Z1538,(R Z3938 u60 60),Z1538,Z1538⟩⟩,⟨⟨(R u107 Z558 107),(R Z2275 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z963,Z2781,Z963,Z963⟩,⟨(R (R Z1367 u31 31) u59 59),Z3463,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1736 98),(R (R Z3980 u62 62) u79 79),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z4055 u109 109),(R u65 Z127 65)⟩,⟨Z713,(R u34 (R u18 Z2557 18) 34),Z713,Z713⟩,⟨Z1058,Z2947,Z1058,Z1058⟩,⟨Z1436,Z3738,Z1436,Z1436⟩⟩,⟨⟨Z300,(R (R Z2061 u103 103) u112 112),Z4093,Z300⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2646 u119 119) u123 123),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z3013,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3875,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u111 (R u107 Z2201 107) 111),(R Z4158 u56 56),(R u65 Z449 65)⟩,⟨(R u82 Z914 82),Z2719,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u18 Z1303 18),(R (R Z3224 u125 125) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1542,(R Z3946 u32 32),Z1542,Z1542⟩⟩,⟨⟨Z613,(R (R Z2302 u47 47) u61 61),Z613,Z613⟩,⟨Z967,Z2788,Z967,Z967⟩,⟨Z1381,Z3488,Z1381,Z1381⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3988 u32 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1795 u97 97) u103 103),(R (R Z4019 u23 23) u32 32),(R u65 Z24 65)⟩,⟨Z621,(R (R Z2376 u109 109) u112 112),Z621,Z621⟩,⟨(R u82 Z1010 82),Z2804,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1394,Z3578,Z1394,Z1394⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1943 98),(R Z4064 u62 62),(R Z191 u66 66)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 (R u82 Z2587 82) 98),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1072,(R (R Z2961 u123 123) u125 125),Z1072,Z1072⟩,⟨Z1441,Z3763,Z1441,Z1441⟩⟩,⟨⟨Z381,(R u107 Z2106 107),(R (R Z4129 u56 56) u109 109),Z381⟩,⟨(R u82 (R u65 Z862 65) 82),Z2681,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1265,Z3112,Z1265,Z1265⟩,⟨Z1529,(R Z3914 u56 56),Z1529,Z1529⟩⟩,⟨⟨(R Z510 u66 66),(R (R u107 Z2220 107) u123 123),(R (R Z4164 u56 56) u62 62),(R Z510 u66 66)⟩,⟨Z949,Z2745,Z949,Z949⟩,⟨(R u82 Z1325 82),Z3325,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z3962 u79 79),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1837 98),(R (R Z4033 u23 23) u62 62),(R u65 Z29 65)⟩,⟨Z650,(R u48 (R Z2457 u47 47) 48),Z650,Z650⟩,⟨Z1032,(R (R (R Z2909 u88 88) u119 119) u128 128),Z1032,Z1032⟩,⟨Z1425,Z3595,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1982 u47 47) u55 55),(R Z4072 u32 32),(R u65 Z237 65)⟩,⟨(R u48 Z784 48),Z2623,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1108 82),Z2992,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1447,Z3806,Z1447,Z1447⟩⟩,⟨⟨(R Z405 u88 88),(R u98 Z2148 98),Z4148,(R Z405 u88 88)⟩,⟨(R u82 Z901 82),Z2691,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1277,(R (R Z3119 u123 123) u128 128),Z1277,Z1277⟩,⟨Z1534,(R Z3919 u79 79),Z1534,Z1534⟩⟩,⟨⟨(R u107 Z547 107),(R u107 Z2259 107),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z960,(R Z2751 u125 125),Z960,Z960⟩,⟨(R (R Z1363 u31 31) u59 59),Z3339,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3975 u79 79),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1866,(R Z4049 u62 62),(R u65 Z115 65)⟩,⟨Z701,(R Z2537 u97 97),Z701,Z701⟩,⟨Z1052,(R (R Z2934 u59 59) u61 61),Z1052,Z1052⟩,⟨Z1429,Z3684,Z1429,Z1429⟩⟩,⟨⟨Z283,Z2053,(R Z4076 u32 32),Z283⟩,⟨Z815,(R (R Z2641 u119 119) u123 123),Z815,Z815⟩,⟨(R (R Z1176 u88 88) u95 95),Z2998,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z1478,Z3848,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2163 98),(R Z4154 u56 56),(R u65 Z440 65)⟩,⟨(R u82 Z909 82),Z2697,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1285,Z3221,Z1285,Z1285⟩,⟨Z1539,(R Z3939 u62 62),Z1539,Z1539⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z2297 u47 47) u61 61),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z964,Z2782,Z964,Z964⟩,⟨Z1369,Z3464,Z1369,Z1369⟩,⟨(R u98 Z1739 98),(R Z3982 u23 23),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1932 98),Z4058,(R u65 Z128 65)⟩,⟨Z716,(R u34 (R u18 Z2561 18) 34),Z716,Z716⟩,⟨Z1063,Z2948,Z1063,Z1063⟩,⟨Z1437,Z3739,Z1437,Z1437⟩⟩,⟨⟨Z309,(R (R Z2062 u103 103) u112 112),(R Z4101 u62 62),Z309⟩,⟨(R (R Z827 u79 79) u112 112),Z2647,(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3015,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3881,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R u111 (R u107 Z2203 107) 111),(R Z4160 u60 60),(R u65 Z450 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2721 u55 55) u61 61),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1316 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1545,(R Z3951 u109 109),Z1545,Z1545⟩⟩,⟨⟨Z614,Z2329,Z614,Z614⟩,⟨Z970,Z2793,Z970,Z970⟩,⟨(R (R Z1389 u95 95) u123 123),Z3525,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1752,(R Z4010 u56 56),Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1826 98),(R Z4027 u23 23),(R u65 Z25 65)⟩,⟨Z622,(R (R Z2377 u109 109) u112 112),Z622,Z622⟩,⟨(R u82 Z1011 82),Z2897,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1421,Z3591,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1948 98),(R Z4065 u32 32),(R u65 Z231 65)⟩,⟨Z777,Z2594,Z777,Z777⟩,⟨Z1074,(R (R Z2964 u123 123) u125 125),Z1074,Z1074⟩,⟨Z1442,Z3787,Z1442,Z1442⟩⟩,⟨⟨Z388,(R (R Z2115 u97 97) u109 109),(R (R Z4131 u60 60) u109 109),Z388⟩,⟨(R u82 (R u65 Z864 65) 82),Z2682,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1268,Z3113,Z1268,Z1268⟩,⟨Z1530,(R Z3916 u60 60),Z1530,Z1530⟩⟩,⟨⟨Z512,(R u107 Z2252 107),(R Z4165 u60 60),Z512⟩,⟨Z950,(R (R Z2747 u119 119) u125 125),Z950,Z950⟩,⟨(R u82 Z1329 82),Z3333,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z3965 u79 79),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1839 98),(R Z4035 u32 32),(R u65 Z31 65)⟩,⟨Z652,Z2488,Z652,Z652⟩,⟨Z1043,(R (R (R Z2910 u88 88) u119 119) u128 128),Z1043,Z1043⟩,⟨Z1426,Z3613,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1983 u47 47) u55 55),(R Z4073 u32 32),(R u65 Z238 65)⟩,⟨(R u48 Z786 48),Z2624,(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1109 82),Z2994,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3809,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2154 98),(R Z4150 u60 60),(R u1 Z421 1)⟩,⟨(R u82 Z902 82),Z2692,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1280,(R (R Z3120 u123 123) u128 128),Z1280,Z1280⟩,⟨Z1535,(R Z3925 u32 32),Z1535,Z1535⟩⟩,⟨⟨(R u107 Z548 107),Z2265,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z961,(R (R Z2752 u119 119) u125 125),Z961,Z961⟩,⟨(R (R Z1364 u31 31) u59 59),Z3460,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z3977 u56 56) u79 79),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1867,(R Z4050 u32 32),(R u65 Z125 65)⟩,⟨Z707,(R Z2538 u97 97),Z707,Z707⟩,⟨Z1053,(R (R Z2938 u59 59) u61 61),Z1053,Z1053⟩,⟨Z1432,Z3686,Z1432,Z1432⟩⟩,⟨⟨(R Z295 u66 66),Z2056,(R (R Z4077 u32 32) u60 60),(R Z295 u66 66)⟩,⟨Z817,(R (R Z2642 u119 119) u123 123),Z817,Z817⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z3003,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3861,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u111 (R u107 Z2197 107) 111),(R Z4156 u60 60),(R u65 Z443 65)⟩,⟨(R u82 Z910 82),Z2699,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1286,Z3222,Z1286,Z1286⟩,⟨Z1540,(R Z3940 u79 79),Z1540,Z1540⟩⟩,⟨⟨Z597,(R (R Z2299 u47 47) u61 61),Z597,Z597⟩,⟨Z965,Z2783,Z965,Z965⟩,⟨Z1370,Z3465,Z1370,Z1370⟩,⟨(R u98 Z1740 98),Z3986,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1936 98),Z4060,(R u65 Z130 65)⟩,⟨Z722,(R u98 (R u82 Z2577 82) 98),Z722,Z722⟩,⟨Z1064,Z2958,Z1064,Z1064⟩,⟨Z1438,Z3741,Z1438,Z1438⟩⟩,⟨⟨Z329,Z2064,(R (R Z4110 u56 56) u103 103),Z329⟩,⟨(R u18 (R u1 Z836 1) 18),Z2678,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,Z3016,Z1235,Z1235⟩,⟨Z1500,Z3896,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z452 65),(R u111 (R u107 Z2207 107) 111),(R Z4161 u62 62),(R u65 Z452 65)⟩,⟨Z917,(R (R Z2722 u55 55) u61 61),Z917,Z917⟩,⟨(R u82 Z1319 82),(R (R Z3226 u125 125) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1546,(R Z3957 u56 56),Z1546,Z1546⟩⟩,⟨⟨Z616,(R u48 Z2333 48),Z616,Z616⟩,⟨(R u82 Z998 82),Z2794,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3574,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1765,(R Z4014 u60 60),Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1828 98),(R (R Z4030 u23 23) u56 56),(R u65 Z26 65)⟩,⟨Z628,(R (R Z2378 u109 109) u112 112),Z628,Z628⟩,⟨(R u82 Z1012 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1423,Z3593,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1949 98),(R (R Z4067 u32 32) u103 103),(R u65 Z232 65)⟩,⟨Z778,(R (R Z2616 u55 55) u59 59),Z778,Z778⟩,⟨(R u18 Z1081 18),Z2965,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1444,Z3789,Z1444,Z1444⟩⟩,⟨⟨(R Z402 u88 88),(R u34 Z2119 34),(R (R Z4132 u62 62) u109 109),(R Z402 u88 88)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2683,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1273,Z3117,Z1273,Z1273⟩,⟨Z1532,(R Z3917 u62 62),Z1532,Z1532⟩⟩,⟨⟨Z518,(R u107 Z2253 107),(R Z4166 u62 62),Z518⟩,⟨Z951,(R (R Z2748 u119 119) u125 125),Z951,Z951⟩,⟨(R u82 Z1332 82),Z3335,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z3966 u32 32) u79 79),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1841 98),(R Z4046 u56 56),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z666 u79 79) u109 109),Z2499,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1046 u23 23),(R (R Z2911 u88 88) u128 128),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1427,Z3632,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z239 65),Z2011,(R Z4074 u32 32),(R u65 Z239 65)⟩,⟨(R u48 Z790 48),Z2630,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1120 82),Z2995,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3830,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2157 98),(R Z4151 u62 62),(R u1 Z426 1)⟩,⟨(R u82 Z906 82),Z2693,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1282,(R (R Z3122 u123 123) u128 128),Z1282,Z1282⟩,⟨Z1536,(R Z3936 u56 56),Z1536,Z1536⟩⟩,⟨⟨(R u107 Z554 107),Z2269,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z962,Z2753,Z962,Z962⟩,⟨(R (R Z1366 u31 31) u59 59),Z3462,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),(R (R Z3979 u60 60) u79 79),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1872,(R Z4053 u103 103),(R u65 Z126 65)⟩,⟨Z712,(R Z2539 u97 97),Z712,Z712⟩,⟨Z1057,Z2946,Z1057,Z1057⟩,⟨Z1433,Z3735,Z1433,Z1433⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z2059 u103 103) u112 112),(R (R Z4078 u32 32) u62 62),(R Z298 u66 66)⟩,⟨Z820,(R (R Z2645 u119 119) u123 123),Z820,Z820⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z3004,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3866,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u107 Z2200 107),(R Z4157 u62 62),(R u65 Z446 65)⟩,⟨(R u82 Z912 82),Z2700,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1288,Z3223,Z1288,Z1288⟩,⟨Z1541,Z3945,Z1541,Z1541⟩⟩,⟨⟨Z610,(R (R Z2300 u47 47) u61 61),Z610,Z610⟩,⟨Z966,Z2787,Z966,Z966⟩,⟨Z1375,Z3467,Z1375,Z1375⟩,⟨(R u98 Z1742 98),(R Z3987 u32 32),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1937 98),(R Z4061 u56 56),Z139⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u82 Z2583 82) 98),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1065,(R (R Z2959 u123 123) u125 125),Z1065,Z1065⟩,⟨Z1439,Z3756,Z1439,Z1439⟩⟩,⟨⟨Z332,Z2083,(R (R Z4112 u60 60) u103 103),Z332⟩,⟨(R u18 (R u1 Z840 1) 18),Z2679,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1248,Z3017,Z1248,Z1248⟩,⟨Z1527,(R Z3897 u79 79),Z1527,Z1527⟩⟩,⟨⟨Z455,(R u111 (R u107 Z2209 107) 111),(R Z4162 u56 56),Z455⟩,⟨Z937,(R (R Z2726 u55 55) u61 61),Z937,Z937⟩,⟨(R u82 Z1322 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z1644,(R Z3959 u60 60),Z1644,Z1644⟩⟩,⟨⟨Z617,Z2374,Z617,Z617⟩,⟨(R u82 Z999 82),Z2799,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3575,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u107 Z1780 107),(R Z4015 u62 62),(R u107 Z1780 107),(R u107 Z1780 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640601 ok1640601)
