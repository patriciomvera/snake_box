import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2574825 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32989308665898) (lf 63779392733266) (lf 9518817198302440800262)) (node (lf 7748434236364146507923) (lf 745547) (lf 3342697) (lf 7748434236364146507923)) (node (lf 1859747) (lf 48384350765126) (lf 16643981347) (lf 1859747)) (node (lf 96218677297294) (lf 860261) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13355901063) (lf 499769) (lf 1103514964915290292) (lf 13355901063)) (node (lf 118207768879239) (lf 5033746447) (lf 1835152) (lf 118207768879239)) (node (lf 88859811084653856798556166) (lf 119311441764505) (lf 13087752250) (lf 88859811084653856798556166)) (node (lf 63225878454323) (lf 127558852591782) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 11476787339) (lf 1745091) (lf 1794235) (lf 11476787339)) (node (lf 3959644179) (lf 1080978823225868432) (lf 15436284006) (lf 3959644179)) (node (lf 12416589993) (lf 50583642456138) (lf 16241942642) (lf 12416589993)) (node (lf 12416622741) (lf 8855486620552901755048) (lf 12416622741) (lf 12416622741))) (node (node (lf 96216999387271) (lf 1035937878814244998) (lf 3326245) (lf 96216999387271)) (node (lf 990878240020267148) (lf 8929206032956583854226) (lf 15436316774) (lf 990878240020267148)) (node (lf 15906218155) (lf 123709890928797) (lf 16242180210) (lf 15906218155)) (node (lf 3825655849) (lf 131957302001836) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 1597575) (lf 846779546229620890) (lf 16443662547) (lf 1597575)) (node (lf 117108525703317) (lf 119860392116362) (lf 3187075) (lf 117108525703317)) (node (lf 1482921) (lf 119311441748119) (lf 117659421818926) (lf 1482921)) (node (lf 7583703087) (lf 1908965) (lf 7583703087) (lf 7583703087))) (node (node (lf 92919001391241) (lf 581699) (lf 66528238960728) (lf 92919001391241)) (node (lf 963870385950048390) (lf 4966629390) (lf 16241524850) (lf 963870385950048390)) (node (lf 127005338427527) (lf 119311441666201) (lf 15369453626) (lf 127005338427527)) (node (lf 133602945179827) (lf 66527500755017) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 7785513052) (lf 7453250302387237781643)) (node (lf 6107389979) (lf 63228026216531) (lf 1277987) (lf 6107389979)) (node (lf 15637881001) (lf 14832853203) (lf 14362124374) (lf 15637881001)) (node (lf 1499191) (lf 6644391979) (lf 1499191) (lf 1499191))) (node (node (lf 936845489248256140) (lf 7047159881) (lf 3195205) (lf 936845489248256140)) (node (lf 221207) (lf 7852499029) (lf 12215148598) (lf 221207)) (node (lf 15906349229) (lf 123709823844560) (lf 16241279077) (lf 15906349229)) (node (lf 8120639529) (lf 62129454063665) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 1335443) (lf 4094124085) (lf 2007157) (lf 1335443)) (node (lf 3691175955) (lf 6241787981) (lf 1335440) (lf 3691175955)) (node (lf 1876149) (lf 972895731106496662) (lf 131953073193006) (lf 1876149)) (node (lf 97318524493969) (lf 57181517660230) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 900812294652502150) (lf 1630403) (lf 136905574121688) (lf 900812294652502150)) (node (lf 101715094446217) (lf 1513271052884082760) (lf 11678187566) (lf 101715094446217)) (node (lf 8486322021408760414342) (lf 136903762026649) (lf 14362894422) (lf 8486322021408760414342)) (node (lf 8929043885775664726162) (lf 108807751456828358694338600) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 112710479126669) (lf 5839069255) (lf 3162371) (lf 112710479126669)) (node (lf 120407060603019) (lf 102158438002440724053245970) (lf 12483526714) (lf 120407060603019)) (node (lf 3959791659) (lf 6241869909) (lf 15369715802) (lf 3959791659)) (node (lf 30239925518358) (lf 6577274922) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 5570256915) (lf 13490512009) (lf 3211601) (lf 5570256915)) (node (lf 1745010702) (lf 14832836821) (lf 14631067738) (lf 1745010702)) (node (lf 26391433527310) (lf 123709823844560) (lf 136354877866086) (lf 26391433527310)) (node (lf 136901614297241) (lf 62129386946608) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 10134610055) (lf 103916399665309) (lf 8121131061) (lf 10134610055)) (node (lf 5838921751) (lf 15906513101) (lf 1179715) (lf 5838921751)) (node (lf 56628540153895) (lf 1777753) (lf 13087719478) (lf 56628540153895)) (node (lf 132503030800529) (lf 128108608413863) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10403029131) (lf 630857) (lf 136904768684216) (lf 10403029131)) (node (lf 972878684850667668) (lf 132506252353737) (lf 14362542166) (lf 972878684850667668)) (node (lf 3825606697) (lf 136903761928345) (lf 1876163) (lf 3825606697)) (node (lf 12416622771) (lf 136905372803273) (lf 12416622771) (lf 12416622771))) (node (node (lf 122887) (lf 127008023060679) (lf 3326211) (lf 122887)) (node (lf 121508719730843) (lf 120410953375891) (lf 14631010394) (lf 121508719730843)) (node (lf 102815948431499) (lf 123709890977997) (lf 1835109) (lf 102815948431499)) (node (lf 100617260679318) (lf 7584194637) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013723795) (lf 15638143177) (lf 3244381) (lf 12013723795)) (node (lf 811043) (lf 9003002018649834406036) (lf 1876131) (lf 811043)) (node (lf 96768768688294) (lf 1035953273856082082) (lf 96768768688294) (lf 96768768688294)) (node (lf 1116994424628740264) (lf 132506722107568) (lf 1116994424628740264) (lf 1116994424628740264))))) (node (node (node (node (lf 1138823) (lf 32989308665882) (lf 63779392733234) (lf 1138823)) (node (lf 86321931657363) (lf 6107521035) (lf 3309941) (lf 86321931657363)) (node (lf 10773348927599370633250) (lf 48384350765078) (lf 16644333688) (lf 10773348927599370633250)) (node (lf 1450033) (lf 893029) (lf 1450033) (lf 1450033))) (node (node (lf 13356032135) (lf 499761) (lf 2039929) (lf 13356032135)) (node (lf 118209782161559) (lf 5369315398) (lf 1876112) (lf 118209782161559)) (node (lf 127005875314855) (lf 123709622509769) (lf 119859250413626) (lf 127005875314855)) (node (lf 32439284424723) (lf 127008761233574) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 13624270987) (lf 1679561) (lf 16242131130) (lf 13624270987)) (node (lf 6107127827) (lf 1728595) (lf 16107372656) (lf 6107127827)) (node (lf 11879653513) (lf 50583642456090) (lf 16643981379) (lf 11879653513)) (node (lf 16443187381) (lf 9150634525732254580904) (lf 16443187381) (lf 16443187381))) (node (node (lf 114910844559497) (lf 7047028807) (lf 3211559) (lf 114910844559497)) (node (lf 990895282651873428) (lf 5973385299) (lf 16107405424) (lf 990895282651873428)) (node (lf 12685025453) (lf 123709890863261) (lf 16644833400) (lf 12685025453)) (node (lf 8120639543) (lf 130307430383788) (lf 8120639543) (lf 8120639543)))) (node (node (node (lf 1204363) (lf 1548349) (lf 16309313747) (lf 1204363)) (node (lf 954862087250813074) (lf 1679437) (lf 3219847) (lf 954862087250813074)) (node (lf 1876137) (lf 119311441649815) (lf 119858445107246) (lf 1876137)) (node (lf 7583703085) (lf 1941733) (lf 7583703085) (lf 7583703085))) (node (node (lf 110511187435657) (lf 614467) (lf 66528238960696) (lf 110511187435657)) (node (lf 84122774184073) (lf 1712209) (lf 16644178040) (lf 84122774184073)) (node (lf 127005875298439) (lf 136903762043033) (lf 126456320278586) (lf 127005875298439)) (node (lf 102816485367955) (lf 66527500754985) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 86321394720907) (lf 1876181) (lf 7785513020) (lf 86321394720907)) (node (lf 102814874558611) (lf 50033618214931) (lf 1335452) (lf 102814874558611)) (node (lf 8560118009301034123400) (lf 14698569883) (lf 15369683030) (lf 8560118009301034123400)) (node (lf 31339772796967) (lf 7248560202) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 936845489248256136) (lf 14027399367) (lf 3227973) (lf 936845489248256136)) (node (lf 221199) (lf 14564368595) (lf 1597603) (lf 221199)) (node (lf 15906218125) (lf 15101296856) (lf 16242221170) (lf 15906218125)) (node (lf 101717107974297) (lf 62129655578704) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 1597587) (lf 4094124077) (lf 8121131123) (lf 1597587)) (node (lf 5838659603) (lf 7315628109) (lf 11678122030) (lf 5838659603)) (node (lf 1026919682631073954) (lf 118761685926038) (lf 133052584837166) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 57181517660198) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1138699) (lf 1663171) (lf 136905574121656) (lf 1138699)) (node (lf 119307280490633) (lf 132506252353741) (lf 12215058486) (lf 119307280490633)) (node (lf 3288670247) (lf 136904298930377) (lf 14631329882) (lf 3288670247)) (node (lf 8929061900174174208146) (lf 136905372803303) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 1171471) (lf 56630687899719) (lf 3187075) (lf 1171471)) (node (lf 981886983818403986) (lf 102158438020455122562727954) (lf 1278019) (lf 981886983818403986)) (node (lf 32438747488267) (lf 6241869901) (lf 126458467762266) (lf 32438747488267)) (node (lf 101167352135846) (lf 1941613) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 5570453523) (lf 14564335817) (lf 3342673) (lf 5570453523)) (node (lf 319523) (lf 14564368533) (lf 1835043) (lf 319523)) (node (lf 26391433494542) (lf 1859683) (lf 136355548954736) (lf 26391433494542)) (node (lf 136901614280857) (lf 132506990739664) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 11208351879) (lf 103916399599773) (lf 112434528969722038816768052) (lf 11208351879)) (node (lf 100615582834835) (lf 14027432077) (lf 1597584) (lf 100615582834835)) (node (lf 30239724199943) (lf 66526426882133) (lf 15033876534) (lf 30239724199943)) (node (lf 797232803100295312) (lf 127558852821190) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 11476770955) (lf 11953940565911115726914) (lf 1121530463204868280) (lf 11476770955)) (node (lf 972878684850667656) (lf 123709085524113) (lf 14630977626) (lf 972878684850667656)) (node (lf 11879653543) (lf 1794139) (lf 15436636262) (lf 11879653543)) (node (lf 12685058227) (lf 136905372803241) (lf 12685058227) (lf 12685058227))) (node (node (lf 3154239495) (lf 118210990497927) (lf 3350935) (lf 3154239495)) (node (lf 121506572181645) (lf 133605092909203) (lf 1835164) (lf 121506572181645)) (node (lf 837764100167843978) (lf 123709890977949) (lf 1876192) (lf 837764100167843978)) (node (lf 1515577) (lf 7584194605) (lf 1515577) (lf 1515577))) (node (node (lf 14161207443) (lf 8560262142083443769480) (lf 3318163) (lf 14161207443)) (node (lf 1368227) (lf 1761367) (lf 15435874339) (lf 1368227)) (node (lf 792729753094504590) (lf 1089996469384528034) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1116994424494424216) (lf 1085497268139327664) (lf 1116994424494424216) (lf 1116994424494424216))))) (node (node (node (node (lf 1204359) (lf 32989308600346) (lf 63779392602162) (lf 1204359)) (node (lf 117108257235091) (lf 6107521035) (lf 3342709) (lf 117108257235091)) (node (lf 1482915) (lf 48384350666774) (lf 102266258800686) (lf 1482915)) (node (lf 3288719405) (lf 958565) (lf 3288719405) (lf 3288719405))) (node (node (lf 84122371432583) (lf 466993) (lf 66528306077753) (lf 84122371432583)) (node (lf 118209782145171) (lf 5369315342) (lf 15436218470) (lf 118209782145171)) (node (lf 100617059360903) (lf 136904298930391) (lf 15033909306) (lf 100617059360903)) (node (lf 63225878470707) (lf 1908841) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11476885643) (lf 1745097) (lf 7852630109) (lf 11476885643)) (node (lf 3959644171) (lf 50033618231379) (lf 16241590386) (lf 3959644171)) (node (lf 15637815465) (lf 50583642390554) (lf 16644595832) (lf 15637815465)) (node (lf 12685058197) (lf 9150666052578913616040) (lf 12685058197) (lf 12685058197))) (node (node (lf 792713258540826760) (lf 5973352521) (lf 3350935) (lf 792713258540826760)) (node (lf 990895282651873420) (lf 6241820755) (lf 16241623154) (lf 990895282651873420)) (node (lf 15906250925) (lf 1008927827197329612) (lf 15436914790) (lf 15906250925)) (node (lf 66524279136297) (lf 1974385) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 1335435) (lf 4094124077) (lf 16309313715) (lf 1335435)) (node (lf 954862087519248530) (lf 5436448843) (lf 1245328) (lf 954862087519248530)) (node (lf 1482925) (lf 118211661586583) (lf 15033810990) (lf 1482925)) (node (lf 7583703081) (lf 2007269) (lf 7583703081) (lf 7583703081))) (node (node (lf 110512261177481) (lf 680003) (lf 66528238829624) (lf 110512261177481)) (node (lf 119307280507029) (lf 7583965261) (lf 1278104) (lf 119307280507029)) (node (lf 6715398561535624495238) (lf 136904298930389) (lf 131953878499386) (lf 6715398561535624495238)) (node (lf 102816619585683) (lf 66528037642313) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 112710479093899) (lf 1026937276964864194) (lf 7785381948) (lf 112710479093899)) (node (lf 120407060603027) (lf 63227757748243) (lf 11678220334) (lf 120407060603027)) (node (lf 1400875) (lf 990912328639266970) (lf 15034171482) (lf 1400875)) (node (lf 30790016974870) (lf 7248560170) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 936845489248239752) (lf 14564270279) (lf 3293509) (lf 936845489248239752)) (node (lf 188431) (lf 14832804051) (lf 14362632278) (lf 188431)) (node (lf 1433647) (lf 15101296848) (lf 16643981413) (lf 1433647)) (node (lf 136901614297269) (lf 62129655578672) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 873787397950750854) (lf 499765) (lf 7852679221) (lf 873787397950750854)) (node (lf 3691175943) (lf 14832738507) (lf 12214992950) (lf 3691175943)) (node (lf 1368103) (lf 118761685827734) (lf 136351119769646) (lf 1368103)) (node (lf 132503030849681) (lf 57181517430822) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1812062219) (lf 1728707) (lf 136905573990584) (lf 1812062219)) (node (lf 828746454143238280) (lf 123709085556881) (lf 12483493946) (lf 828746454143238280)) (node (lf 3825541159) (lf 123709622395033) (lf 1835203) (lf 3825541159)) (node (lf 4094107701) (lf 132506789404873) (lf 4094107701) (lf 4094107701))) (node (node (lf 122891) (lf 6912925767) (lf 3195139) (lf 122891)) (node (lf 981886983818403978) (lf 133605092925651) (lf 1597596) (lf 981886983818403978)) (node (lf 3959808043) (lf 1567303803656110156) (lf 131956025983066) (lf 3959808043)) (node (lf 101167352135830) (lf 925805) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10403094675) (lf 15638077641) (lf 3293523) (lf 10403094675)) (node (lf 352291) (lf 16443482325) (lf 1835171) (lf 352291)) (node (lf 25841342136334) (lf 7718363235) (lf 25841342136334) (lf 25841342136334)) (node (lf 136901614182553) (lf 132506990739632) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 13355835527) (lf 103916332548268) (lf 136905641320661) (lf 13355835527)) (node (lf 118207768879251) (lf 15906611405) (lf 14362476630) (lf 118207768879251)) (node (lf 56628540203047) (lf 66526426882121) (lf 15369420854) (lf 56628540203047)) (node (lf 1466419) (lf 127558852821158) (lf 1466419) (lf 1466419))) (node (node (lf 13624254603) (lf 1646787) (lf 1990875) (lf 13624254603)) (node (lf 972878684850651272) (lf 132505178546321) (lf 1835160) (lf 972878684850651272)) (node (lf 12416524455) (lf 51133398278219) (lf 16107044931) (lf 12416524455)) (node (lf 16443154611) (lf 132506789159081) (lf 16443154611) (lf 16443154611))) (node (node (lf 385039) (lf 127008023044231) (lf 3178789) (lf 385039)) (node (lf 121508719730837) (lf 8929206034056162730178) (lf 1278053) (lf 121508719730837)) (node (lf 4094042157) (lf 121510733455517) (lf 15436873830) (lf 4094042157)) (node (lf 3825655861) (lf 132507057627309) (lf 3825655861) (lf 3825655861))) (node (node (lf 12013756563) (lf 1663051) (lf 3309923) (lf 12013756563)) (node (lf 1400995) (lf 48934106488855) (lf 15436374118) (lf 1400995)) (node (lf 96768768688270) (lf 1876069) (lf 96768768688270) (lf 96768768688270)) (node (lf 33539064487963) (lf 1990771) (lf 33539064487963) (lf 33539064487963))))) (node (node (node (node (lf 1335431) (lf 32438948806682) (lf 63228495937586) (lf 1335431)) (node (lf 99516339658901) (lf 120410282221707) (lf 3252619) (lf 99516339658901)) (node (lf 1417385) (lf 47834259308566) (lf 13087653934) (lf 1417385)) (node (lf 3288719401) (lf 1876195) (lf 3288719401) (lf 3288719401))) (node (node (lf 110511187370119) (lf 4026990640) (lf 66527500640313) (lf 110511187370119)) (node (lf 819738705199775878) (lf 5369282574) (lf 16107307120) (lf 819738705199775878)) (node (lf 127005875364007) (lf 123709622509721) (lf 12483076154) (lf 127005875364007)) (node (lf 100617462112403) (lf 66528037642343) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 13624369291) (lf 1876169) (lf 7852630077) (lf 13624369291)) (node (lf 6107127819) (lf 63227757764691) (lf 16644243576) (lf 6107127819)) (node (lf 12416524425) (lf 50033282596890) (lf 15034138710) (lf 12416524425)) (node (lf 16443220149) (lf 7315480619) (lf 16443220149) (lf 16443220149))) (node (node (lf 936828446616682632) (lf 7047094345) (lf 3178821) (lf 936828446616682632)) (node (lf 990895282651824268) (lf 6241853525) (lf 16644276344) (lf 990895282651824268)) (node (lf 12684992653) (lf 995415378645057692) (lf 16108003440) (lf 12684992653)) (node (lf 8120639541) (lf 62129722695729) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 1597579) (lf 499771) (lf 1099011914909499570) (lf 1597579)) (node (lf 1237015) (lf 6241755211) (lf 1278096) (lf 1237015)) (node (lf 1876141) (lf 118761685926086) (lf 15369355310) (lf 1876141)) (node (lf 97318524526737) (lf 1892455) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 900812294115631238) (lf 811075) (lf 66527433523256) (lf 900812294115631238)) (node (lf 119307280507017) (lf 7583965257) (lf 1335448) (lf 119307280507017)) (node (lf 8486285992611741450374) (lf 123709622493337) (lf 136351925076026) (lf 8486285992611741450374)) (node (lf 133602945163411) (lf 66528037642281) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 95118293082253) (lf 1630279) (lf 7248511036) (lf 95118293082253)) (node (lf 102814874558603) (lf 102157552558725185994768402) (lf 12215091254) (lf 102814874558603)) (node (lf 32438747504683) (lf 1810525) (lf 14630559834) (lf 32438747504683)) (node (lf 30790016876566) (lf 7248363562) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 1204243) (lf 15638012103) (lf 3342661) (lf 1204243)) (node (lf 1812127759) (lf 16443416787) (lf 14630469667) (lf 1812127759)) (node (lf 26391433527334) (lf 15101264080) (lf 16644874360) (lf 26391433527334)) (node (lf 101717107875993) (lf 62129655382064) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1543626759) (lf 499757) (lf 8121131093) (lf 1543626759)) (node (lf 5838659591) (lf 14832771277) (lf 12483428410) (lf 5838659591)) (node (lf 30239724216359) (lf 118211594469526) (lf 102266795671606) (lf 30239724216359)) (node (lf 132503030833297) (lf 56631426072614) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 5033517067) (lf 1859779) (lf 1121530463204868280) (lf 5033517067)) (node (lf 972861642219094152) (lf 132505178579089) (lf 1597592) (lf 972861642219094152)) (node (lf 7046766631) (lf 136904298930329) (lf 1876035) (lf 7046766631)) (node (lf 7852204085) (lf 132506789404841) (lf 7852204085) (lf 7852204085))) (node (node (lf 3154239499) (lf 5839052807) (lf 3293443) (lf 3154239499)) (node (lf 981886983751221386) (lf 118211795902611) (lf 14362574934) (lf 981886983751221386)) (node (lf 3959775243) (lf 123709890978005) (lf 136354072559706) (lf 3959775243)) (node (lf 101167352037526) (lf 892973) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 14161191059) (lf 14027399305) (lf 3342675) (lf 14161191059)) (node (lf 417827) (lf 14832803989) (lf 1876003) (lf 417827)) (node (lf 792729753094504590) (lf 106994141352965631956762658) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 833265998702641304) (lf 132506990543024) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 11208417415) (lf 4094107697) (lf 136905641320629) (lf 11208417415)) (node (lf 100615582834823) (lf 8707854109071898132620) (lf 14630912090) (lf 100615582834823)) (node (lf 56628540137479) (lf 123709622509781) (lf 131953610063926) (lf 56628540137479)) (node (lf 32439284441139) (lf 1044962122311188646) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 10403045515) (lf 1679555) (lf 1990843) (lf 10403045515)) (node (lf 1269787) (lf 132506252353681) (lf 1876120) (lf 1269787)) (node (lf 15637749927) (lf 50033349713947) (lf 16107724912) (lf 15637749927)) (node (lf 12685090997) (lf 136904835670185) (lf 12685090997) (lf 12685090997))) (node (node (lf 96216999387275) (lf 963880284776317062) (lf 3309861) (lf 96216999387275)) (node (lf 846763051944411276) (lf 8043744303020015894674) (lf 1876124) (lf 846763051944411276)) (node (lf 11879686315) (lf 121510733389981) (lf 16107962480) (lf 11879686315)) (node (lf 66524279136309) (lf 131957302001868) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 14161240211) (lf 6107537483) (lf 3342691) (lf 14161240211)) (node (lf 1466531) (lf 47834326425623) (lf 16241680498) (lf 1466531)) (node (lf 96768768655502) (lf 827491) (lf 96768768655502) (lf 96768768655502)) (node (lf 33539064422427) (lf 64329148555315) (lf 33539064422427) (lf 33539064422427))))))
set_option maxRecDepth 65536 in
private def p2574825 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9322bac1890925 0xe9c2b1457784e6 0x32429245798aba 0x15f6194824c8af7) (w 0x14aa2bfc3a70851 0xf122c0c5530192 0x28418a4583827e 0x161e0aa81708b0b)) (q (w 0xc522c4c20f044d 0x11aa2c5c26b04e6 0xd5411d8479090e 0x11ae093839c86ab) (w 0x10e223cc32b0871 0x13b400a4487866e 0xae41b7458d8a62 0x14cc27880148b1f))) (q (q (w 0x13d429a801489e3 0x8ec22d846e89eb 0xc842be459188c2 0x35400580d28afb) (w 0x35627c801481a7 0x13a628c84e90029 0x10d227cc12703b1 0x78c2b145938656)) (q (w 0x13b408945958a36 0x116c23044ed8a96 0x3fc0ec445b8206 0x8d418b446181f6) (w 0x37404645978462 0x60206ec1c505ee 0x8dc1d14599824e 0xe9c1ca459b8462)))) (q (q (q (w 0x165c2308014872b 0x16761af80e088c3 0xc842cfc2d70625 0x4be07d812e8b43) (w 0x168e1c4838d0865 0x6b604d81ad03a9 0x1696139827907f1 0xee01d804100c9)) (q (w 0xf8a2d3c14904f5 0x122422845a98716 0x40c000845d0913 0x16b60aa81748b57) (w 0x114622984510001 0x56a229c4130809 0xe9c217415f82be 0x16c60f185448b5f))) (q (q (w 0x113a2d9c1a50405 0xf541f745b587aa 0x16de1ac824c87df 0xf0a2dcc2f10499) (w 0x5161f983f7028a 0xf0e18f83230499 0x10822ddc3330499 0x70e21884390386)) (q (w 0x522dec3570b6d 0x119a257c4b7095e 0x119e11d80010912 0x12260cf81a30b55) (w 0x16ae18982ed06d5 0x70a2dfc2b90499 0xdaa2e0c431071a 0x40a2e1c36f052e))))) (q (q (q (q (w 0x9cc1b545918b22 0xe1c1bc45c586da 0x42c016824c86f3 0x16162be8584805b) (w 0x171e21881490869 0x10b22e4c20f0405 0xa0c23345cb8826 0xa741f1427f84fe)) (q (w 0xc3418582f88507 0xc2e1ea83ca85f3 0xd12186c3b307f1 0xb1423343e38192) (w 0xcbc12642c58596 0xcb42dd45cd866a 0xace15985be8b77 0xfe41f981650505))) (q (q (w 0x16fe02580488507 0x2d2237c46f0475 0x98418745cf804a 0xc3c01083128ba3) (w 0x75a2e8c5d10ba7 0x4ba010c0230042 0x17560e981d5003e 0xe422ebc2550601)) (q (w 0x5040eb45d9874e 0x1776091839c8bb7 0xe6c1ce802304bd 0xe6c2c183a28bbf) (w 0x17861d984308b07 0xf022f1c02500cd 0xaac1b8413f827e 0x11b6236823a8783)))) (q (q (q (w 0x7322f2c3310869 0x95415145e78132 0x75400f81d28bd3 0xde608083788bd7) (w 0x4b20d9c0ff0365 0x8d416f412d81f6 0x10861c6842085bf 0x97a1bdc10106f5)) (q (w 0x3fc0d8425f8462 0xb8611a82e08363 0xb720adc0fd02b5 0x3ec09842dd846a) (w 0x98611882608263 0xf12144c2330511 0xe2c1ef43c58712 0xf861c583e087bf))) (q (q (w 0xec20afc0fd02bd 0xe1420d43b18702 0xb4e11682d28837 0xb42167c22d059d) (w 0x3cc09042d1845a 0xdde07c83768243 0x9fa2d0c09d0b41 0x8b4162427f8456)) (q (w 0x115e22b8000858b 0x222cc4590001 0x1174081400188aa 0x40e22f810288ab) (w 0x211dc4690475 0x122c11d40018916 0x117623d84748477 0x11b222bc47b08ad)))))) (q (q (q (q (q (w 0x119422c445f88f6 0x3ee07d801488b3 0x52082c1050029 0x3f400a41018202) (w 0x3fe07f801481fb 0x52232c4fd0029 0x132c00a446989fe 0x11d6281801488db)) (q (w 0x44a00ac4910029 0x340894007800e 0x460088112801b 0xdda089c4eb0225) (w 0x3521bbc37f045e 0x8dc1bc40d58a72 0xdee1c3837a86f3 0x44a080c2370201))) (q (q (w 0x14ec23241138a72 0x11a62a0846888cb 0x11d2236c4d508d9 0x126c00a44758a8a) (w 0xc1c07782a8802b 0xa042f4447b868e 0x12461ea83ea8917 0xd8426644cb874e)) (q (w 0x87e10f842a89d7 0x32427ec281068d 0x1332281c2c309ff 0xa041a0453986c6) (w 0xf8e14083e28bd3 0x1642132c2650b21 0xf3a1d4c3a90756 0x5942d441ff83fe)))) (q (q (q (w 0x116a1d5c3f307f2 0x10742f04217842e 0xdac19784b08bdb 0x143c12684b189d6) (w 0x1ec16f44eb8a0e 0x17c609581d68bdf 0x17ce1b182b506d9 0x124a2fac2510589)) (q (w 0x5442c84493856a 0x17e62da85108bef 0xd3c2fdc2810689 0x124e24984ea8bfb) (w 0xdb2141c3b30505 0x124e27584930a72 0x17b229cc25d062d 0x94413f45ff865a))) (q (q (w 0xf54225460184ae 0x181614082a28c07 0xf6e1ed83d90b21 0xc5a2c8c2c90bd1) (w 0x4541ce4607803a 0x182e1ea84488c13 0x1ec170460d8826 0xfca307c315061e)) (q (w 0x11f2308c26f04d6 0xb461bb82d108ba 0x95c18280170551 0x11f6051831488bb) (w 0x184e148828f0545 0xc5a30ac24f0735 0x83c22546178142 0xa4c14783ca8c33))))) (q (q (q (q (w 0x120622d8480851f 0xe720a5c0290295 0xdb230dc3a304de 0x7f4226461d8566) (w 0x7f61a784050686 0x143c28382490c39 0x1332310c50d0c3f 0x9e41d544cd86b6)) (q (w 0x13ac15c83690c47 0x186215cc50d0c42 0x104c15c851107aa 0x143426685150a26) (w 0x124c0fe85c48573 0x104c15c850b0592 0x142428685150a26 0x7a42c441fd8a0a))) (q (q (w 0x10f40fe42b9831a 0x90c311836e83fb 0x91428785070566 0xd12266c50d0926) (w 0x17e414083d503fe 0x14440fe850b0a0a 0xd3c2e241fd899a 0x7f6286849303fa)) (q (w 0x13aa0ffc3d307f5 0x164428544cd8c3e 0x13ac266834f06b2 0x133628985090a1a) (w 0x1872275c44103f9 0x142c16485e9069e 0x141c266824509d6 0x144c284850d0a1e)))) (q (q (q (w 0x13ae04b827e899b 0x13340fec43f03f9 0x1416249850c899b 0x14142e2834f0c19) (w 0x144c26685110a1a 0xfba0fec1fd0a2a 0x124c15582bb0aea 0x7a40c68226899b)) (q (w 0x113420c841707b6 0xf641f54505889e 0x9ac30743d9855a 0x9643074509848a) (w 0xe940ff450b848a 0x1444266836e83ff 0x7f424983230b1e 0xed41d541fd8a1a))) (q (q (w 0xd7412643b58486 0x8c09644cd86be 0x6ca011c39d0736 0x4b60ec81d70372) (w 0x177a289c3b90499 0x93228ac39b04da 0x70a19cc3390662 0xecc2f0857585ea)) (q (w 0xbc414b85768b23 0x9141dc81c28aef 0xc541cc81d68387 0x48623181208733) (w 0x1082231c1ed0869 0xa405d45c5838e 0x17e616485d68bc3 0xed2231c41f08c5))))))) (q (q (q (q (q (q (w 0x27c2f8461f84e6 0xccc13a836e8be3 0x18860fe850d0926 0x188421884110c15) (w 0x7f428684930666 0xacc1dc83aa8c17 0x143c283860b0a22 0x143424982430962)) (q (w 0xd3c1b543ab83fa 0x143424983330756 0x21404041fd83fa 0xcce209844c810b) (w 0xeae0c5818d08b5 0x117e22f84830835 0xb82090c1330241 0x9e42c1413385d6))) (q (q (w 0xb2418144838736 0xc0616483008927 0x12c6126829d07e5 0x1712283c3b30735) (w 0x1654215450d85ea 0x144619383148a1f 0x6160c2818708a9 0x61e1b183610499)) (q (w 0x1474008800d09d1 0x1840bf44e9800e 0x160e0ca817c80c3 0x6022dbc2f10b6d) (w 0x17ba0afc17f02be 0x1474274418185d6 0x39403a80e689d3 0x15d62ba843080eb)))) (q (q (q (w 0x3fa2f7c1330629 0xf5c22540ff80f2 0xc4c13682608c17 0x49c0eb4621862e) (w 0x17be2f783168c47 0xe72312c4130855 0x84410046278766 0x9541534211833e)) (q (w 0x18ae08e81728c53 0x802181c0990605 0x1c234462d841e 0x5e2234c56b001a) (w 0x3400380fd01f6 0x10fc0d8462f8226 0x4431741b18412 0x18be14c85a88413))) (q (q (w 0x97a318c3f507f2 0xbb416f425f8c36 0x9e01380b68c67 0xdde22d847f06ed) (w 0x188222dc2810549 0x10fc2f7447f85b6 0xdac2e183668bdf 0xad415d824c86cf)) (q (w 0x6400f817e8c6b 0x10d413c813e803f 0xa44132413f8866 0xfac0ae8139036a) (w 0x4e61f6844b0892 0x2da0aec3a707d9 0xacc1da41b58056 0xfd2132c245047a))))) (q (q (q (q (w 0x5541e642798766 0xfae15e824c876b 0xb84307800504c1 0xe740a481d68c6f) (w 0x18ee02380d68c73 0xb0231ec375072d 0x163231fc2450492 0x9bc2e8446188c2)) (q (w 0x1040bc458d861e 0x74c03c81b28c83 0x98418a407983ae 0x191613b802e8c87) (w 0x163a320c64102fd 0x18c2323c2430b9a 0x9c401746318776 0x19261e1836e805f))) (q (q (w 0x16da325c0870179 0x8dc1bd45b78646 0x606184818086f7 0x70a184c2730a11) (w 0x242c241c3848e 0x117e1c2845e8a13 0x18c209fc5a3027d 0xe0c1ed4585820e)) (q (w 0xea61c083a887b7 0x181a2f7c4410bdd 0x49409646078032 0xe4e1ba8392825b) (w 0x5e4320816102b5 0x6cc002812e82b7 0xe241c583f4825f 0xe7430d83c482c3)))) (q (q (q (w 0xec624083b087eb 0xdea219c3b30865 0x4423a44818352 0x186e2b78007001a) (w 0x75212fc25f0745 0xb2420043a38146 0x19361b183c28c63 0x193e2b784130ad5)) (q (w 0x4423a841308d1 0x11a63278007001a 0x1c00680110201 0x4407d4101870e) (w 0x193e1d3842a88eb 0xc5c2cb826d0b71 0x9cc21c426d8626 0x49c0e945b984ea))) (q (q (w 0x194e15582a68ca3 0x7321cbc255072d 0x1c07e4655834a 0x69c0e940fd8022) (w 0x8e1d98022834f 0x15321e7c155079d 0xadc12646578502 0x196e06484d88cb3)) (q (w 0x197625980990971 0x119232fc00d0029 0x15940068011000e 0x198602e82a888cb) (w 0x2640e7466384aa 0x199e02e81728ccb 0xe1409a81b70205 0x7cc0f680a6826b)))))) (q (q (q (q (q (w 0x10c2334c00b0006 0x1a2335c38d0712 0x3920b5c16b02ca 0x85410b466d869e) (w 0x85e1fe8078842b 0xdde209841906ed 0x19be1cd826b0bbd 0x10961f684250895)) (q (w 0x19c6215844707d9 0x10d2339c0c508a1 0xe941ce4675866e 0x19e61ea83cc8cef) (w 0xdc233dc2bf07ed 0xd8431a467d869e 0x1a061b7867f86d6 0x135c341c5f30b9a))) (q (q (w 0x3a40e6449d893a 0x12742a344d78406 0x127625c85310a96 0x114225cc63506dd) (w 0x5340bd4095812a 0x1874196836a82f7 0xbce17980e68a8f 0xdac1b6832f0c69)) (q (w 0xefe1df843a8d0b 0xfdc2d2829d0499 0x30606086728877 0x802048c0910129) (w 0x16ec2c7409582aa 0xdbc1b185ba8403 0xbc421d436386da 0xfe41ee85128877)))) (q (q (q (w 0xadc1f543dd87ee 0x3fa1eec3dd07d7 0x188c0e98641003e 0x5242ee401f824e) (w 0x6ec0df81d281ff 0xe9c10f815c8293 0x144e2dd836a843f 0x163e1b082b306c5)) (q (w 0x16960b4816304f1 0x3f6089800d01f9 0x16ee25581e30929 0x1e2103c155040d) (w 0xe0421445dd8246 0x30c2334673870a 0x8dc118839a8d0f 0x1a2e155806c8d13))) (q (q (w 0x197e00380110cbd 0x18ea346c05101c1 0x38231dc29f00ea 0x2d21aec35d0112) (w 0x7bc2f0468f810e 0x117e133845e8bc3 0x10d231dc63b01c9 0x186a0f9c1f3083e)) (q (w 0x382274c4e903c6 0x10ca0b3c21d02ce 0x104c200461b883e 0x1a4e16384668d23) (w 0xb2424980e90685 0x31c14283468d2b 0x14b4327852e850b 0xb0c2f446978a56))))) (q (q (q (q (w 0x1a6e0aa852c8d33 0x74c2f5809b01f5 0x128c32f409b83aa 0x5260a4807881f7) (w 0x1772024c2950091 0xe241cd41098212 0x44c0038474852b 0x6f40d94113801a)) (q (w 0x17540978078837b 0xf7c14c816a80f3 0x3cc09a412f87c2 0x9961238264826b) (w 0xec214cc23d0c8d 0x3e41bb43b18702 0xf7e07b848886ef 0xa621eec10f07b9))) (q (q (w 0xe141bb4299848e 0x10ee0b0843a86ef 0xdba1eec19707b9 0xd5c1ac86350b9a) (w 0xcbc30e43578d0a 0x9542a9447586d6 0xfd2244c3050926 0x166c00f4493824e)) (q (w 0xd3c199401f824e 0x4e61ed81388b37 0x165c31a83c30b55 0x1740ba45ab856a) (w 0x118605184608bab 0x12ba2eec0830169 0xbac321446188c2 0x160a175c2e1048a)))) (q (q (q (w 0xbac31044af80be 0x160e34c831285d7 0xb61de802d04f5 0x196213dc2f10ba1) (w 0xec1ae80690056 0x3c257804b00be 0xb3434943bd832a 0x17ae192866a895f)) (q (w 0x190e11a8231061d 0x191e1c4838b07e5 0x120a137c26f04c1 0x3fc0844295852a) (w 0x42612d831081ff 0x44408581f70b45 0x120e1d985148623 0xecc1ce813b0b09))) (q (q (w 0x102418740238046 0x102613a826b0862 0x6600e80190629 0x1362218c05d03f9) (w 0xdbc155824f0c0a 0xd9e1b382ed061e 0xacc28ac3e30aa1 0xd9c1b0834f06de)) (q (w 0x1616064834286c3 0x15542ab84cb0aa5 0xb0c205839b0b0a 0x9d41358409061e) (w 0x14540c342758556 0xd9c1a7836f04ea 0x1a64187427586c2 0x148c0c3836f04d6)))))))) (q (q (q (q (q (q (q (w 0x10fc1a782750a52 0x174315427586ce 0xd9e1f1854c86c3 0x1492204c275069e) (w 0x9d621f840904ea 0xc8c25684bf030d 0x9d41a78367064e 0x1344326852486cf)) (q (w 0x10fc1b3852904ea 0xd9419384b684eb 0x9d4120823f0c86 0x47608e817484eb) (w 0xd9e0f28119039d 0x157a204c0190bc5 0xa04185440b87aa 0x145615d836e8997))) (q (q (w 0x2da284c25b0a11 0x89a2c2c083013a 0x4a403045e38312 0x4a6193836e80c3) (w 0x9ea32cc2810551 0x6040ea427b85da 0xdbc15f848e8303 0x174413d863683ab)) (q (w 0x604207465f84ea 0x141c11884828303 0x8dc1c382b28463 0xace12a8464846f) (w 0x97a241c04b01c1 0x1860c7806106f6 0x167a21dc43b06dd 0x7bc0a540a5814a)))) (q (q (q (w 0x1b2091c123076e 0x14120a5c0b70aee 0x1a0c27241ef841e 0x12a42b085410ad6) (w 0x384059806c876f 0x53410244a980a2 0xede1db84c489cb 0x1a22262c2c90685)) (q (w 0x190c29845078766 0xb7631b82dc8a63 0xecc2a0c6890bbd 0x15ae16483068ac3) (w 0xaa2129c2530721 0x1a1a17fc0f105fe 0xd4c1a88347050a 0x11ec2f4825704a2))) (q (q (w 0xdfc20042518502 0x3e41e84257870a 0x8a4128428581ea 0xa14164847b04ae) (w 0xa8418342518502 0x11d212bc34701e2 0x1b2142c299030e 0x382150c051056e)) (q (w 0xbdc046447b8106 0xbde19a8514811b 0x11ba19ac5bd06d5 0xc12156c2af055a) (w 0x83c227451584aa 0x177e0f1852e8b3f 0xb4a17ec2fd0729 0xb4e182830705c6))))) (q (q (q (q (w 0x167c22582e90835 0x32c06f42e3841e 0x61c2f985128837 0x15ae12a856a8a27) (w 0x4cc21a82ef05c1 0x1284067848285df 0x194250443589b6 0x12e633584b88c6f)) (q (w 0x17b4219833103ed 0x41c08683dd083a 0xcc60f6861a83ef 0x6a420f818108c5) (w 0x7c4243418183da 0x107e283853e83db 0xfe2219c0bf01c1 0x62434d43bb8776))) (q (q (w 0x48e0cc812287f3 0x512231c2430a11 0x190c2e841458c8e 0x14263358574890f) (w 0x9ea2bac6430b19 0x1a24337427b848a 0x7de28381f68b1b 0x197a016c2450059)) (q (w 0x8b425745078c86 0x118e1238462845b 0xb2120c24104f5 0x3441de402d857a) (w 0xc340fb862e84f7 0x84c30541f784f2 0xd0405f866c8427 0xe407342bd868e)))) (q (q (q (w 0x38a01cc0d701a6 0x4ec2ed40d382ce 0x59e01f80d68277 0x17ec14080eb0549) (w 0xef607284da861b 0x157c2b185790a1d 0x143e2ef8516895f 0x145e28f81e30ae5)) (q (w 0x161228fc09d0bb9 0x27404045738afa 0x15e610784d08103 0x12c201cc03901c5) (w 0xaa2258c2f10aee 0x64c1dd45d180a6 0xeee14983548327 0xaee1b182bb0a25))) (q (q (w 0x144e17b85bd06d9 0x19fa20dc0830835 0x176e2f986490786 0x12c61d984b10b21) (w 0xe6605181f10731 0x2da2c8c1f10ce9 0x13420e0c0bb0382 0x10c14f45dd8cb6)) (q (w 0xa0417f83468bbf 0x7c42f845f380ba 0x182e21e82748be3 0x70a23fc00508fd) (w 0x18e41fa41c387fa 0x5bc0e585888c37 0x2561078155012a 0x123424d84a30509)))))) (q (q (q (q (q (w 0x22c0e280e482df 0x1522045c00b0096 0xdfc2a785690c62 0x1409641c5870a) (w 0x72e0f5868e825b 0x123c1b784df0b55 0x126e26d84ad064e 0x17d2251c4ad0146)) (q (w 0xa04063866108ba 0x132426e85e90bf6 0x31e26d836f0632 0xc3217bc2f70669) (w 0x1a141b782ab069e 0x123c25684df09aa 0x186a19ac4db09b2 0xb9c224445d8256))) (q (q (w 0x8542378417085a 0x8561f683ad044e 0x79c0f484270271 0x4b604f812c884f) (w 0x123a224c60d09cd 0xd3c26a84df0d0a 0x112625684db0892 0xd9c08c82fd085d)) (q (w 0x8da08cc3a703ca 0x40431341e58bfe 0xc941b741138226 0xb8e24282e2846f) (w 0xf3431683ab07fe 0x83c30183d50422 0xb8e1d582e285fb 0x83c0ee819f09ad)))) (q (q (q (w 0xffc22f83ec86cf 0x8441e6862d05fa 0xa44107860305d2 0x17da1ffc3d50b3e) (w 0x78414883ff04ce 0xba42c483ef07da 0xf542cf820f0c06 0xa461e482a283c3)) (q (w 0x115c15380170609 0xc2c19e8071059e 0x98c1348291080e 0x15b42a1850108de) (w 0x167c107860305d2 0x11dc297815707aa 0xa3c1ba83b0802f 0x167c1f480170472))) (q (q (w 0x14bc1ea82e30756 0x634280818b0206 0xab424840178ada 0xb8c0d285b3002e) (w 0x14040f082fd0756 0x180c174856d0a86 0x14bc1ea859f041e 0xf3200bc52f06ce)) (q (w 0xdda038c0f501f2 0x16f423a410382a2 0x8042de41578532 0xdb20c5c54706b2) (w 0x24c12b418d8876 0x6e427c42018596 0x8e608a86648373 0xdaa12bc47705a5))))) (q (q (q (q (w 0x324078426386b6 0xa461b9829484d3 0x123214ac43d076d 0xa6625f84ad0bb6) (w 0x104c30142a3896e 0xb2e21f83b6855b 0x10ac167c22507e1 0x8a4115866085a7)) (q (w 0x8f4192848685fb 0x174134423d846a 0x7ee05181fa84d3 0x1a12182c47f076d) (w 0xc9619382f704ea 0xd5a1acc33705ed 0xd9e256848f09be 0x137c26a83590669))) (q (q (w 0x136c24784ad066e 0x135417b833486ef 0x137c24784ad09b6 0xfc4112842e85ef) (w 0x852157c3ad055e 0x19c421683af088e 0x109210ac2230442 0x89c0f381e907b6)) (q (w 0xeac20c842c83cf 0xd4423781e7044a 0x137415782150a0a 0x136427184c909a6) (w 0x173431a828b0a26 0xc6419784e709aa 0x12b424784df05ee 0x79a0f4c37709b6)))) (q (q (q (w 0x7f20f3c46f0756 0xa741fb8195018e 0x7541a785cd0516 0xc9426c849d0d0a) (w 0x12b426f84d502ae 0x123c26d81e9057e 0x55e02f81fc818f 0x1a420eac44909c5)) (q (w 0x3242e441e98592 0x30e0618200842b 0x16fa100c6010549 0xff40d9422380be) (w 0x6a60d483b68367 0x108214ec40f076d 0xff41bd42a587fa 0xc9620683b685ef))) (q (q (w 0xeda170c3fd05c1 0xb6c1db42d585aa 0xcbe1fe844285b7 0xeda19ac41d076d) (w 0xff42e041af835e 0xdee1fe860e86ef 0x142a1d5c5ed076d 0xff418443ad87fa)) (q (w 0xebe1fe85c48613 0x14321d8c3fd0a11 0xff423443db87fa 0x1e61fe807887d3) (w 0xbaa0a4c3fd0291 0xff407f42eb87fa 0x9d613a83b681ff 0x18216ec3fd05b9))))))) (q (q (q (q (q (q (w 0xcc41db406187fa 0x7de0fb83b68663 0x4ca177c3fd05dd 0x6041db413387fa) (w 0xfb630583b68303 0x7121ffc3fd0961 0xff409641c587fa 0x7960f283b6825b)) (q (w 0xeda0dec3fd0379 0x31c1db41f383e6 0xede18c8436818f 0xff60c8818f0019) (w 0xf4c206c4130c31 0x107608a85d4881f 0x10860d2809903a1 0x6021b4c32706d1))) (q (q (w 0x35c072418186f2 0xe9c1c9407580ea 0xe4e02c80f086f3 0x112a212c3370cb9) (w 0xeee20983330776 0x146a215c0b300cd 0x133c28c851d0d06 0x10ee0b1821c886f)) (q (w 0x125221ec1bf03f1 0x9d221bc4b3086e 0x694202443f86b6 0x110e308837a880b) (w 0x1b2223c0130ae5 0x37a0cbc197009e 0xba42004449817e 0x99c12942c7858e)))) (q (q (q (w 0x91c1c4854084a7 0x8c40e14247870e 0x5bc26f41c38ac2 0xc740ef81388463) (w 0xdf42bf864f0636 0x4641d3853709ee 0x4e60ed82268233 0xfec0efc2bf01f5)) (q (w 0x43c08581110306 0x6242b3838b0712 0xe342c884be84cf 0xb2c1ba81e885d3) (w 0x1194174856f0aa2 0x42c088810f09da 0xb2427f852883d3 0x42c088810f09da))) (q (q (w 0x137c1a780d286fb 0xb7c03b834300fe 0xdf40ce829d0586 0x14a410780c90406) (w 0x92c1c6838703d2 0xa720f4c1110aa2 0xe1c101819d0a06 0x191a1a1c0c9071a)) (q (w 0x44408580fb057e 0x7ec0ec437d821e 0x159c1bc8115042e 0xd0c101819d06fa) (w 0x42c10784650ade 0x14a4064810f0222 0x7660f482e90aa2 0x93c1bd8327097d))))) (q (q (q (q (w 0x15bc12583750bb2 0x76416581e905d2 0x444085810f08ca 0x12fc15f812883b3) (w 0x159c0fdc4df02de 0x66a0ecc1e903b2 0x42c1f98161057e 0x5861c58389021e)) (q (w 0xe1c02e860902e5 0x11ac0fe82670712 0x66e1c4838703b2 0x3bc193867d0bf5) (w 0x181415581cf097e 0x17ac274851d0aa2 0x43c088810b048e 0xe240cd839d022a))) (q (q (w 0xe241c38615070e 0x23c28884be81df 0x42c2f584e9039e 0x76628e810f0222) (w 0x4440ed85a309d1 0x19aa0f4c10f0216 0x1962123c311066e 0xe542a8856501de)) (q (w 0x76412781fb0ace 0x15bc0f486650a96 0x3be0cd851d048e 0xc1c127839f0565) (w 0x42c1c381110592 0x76608a8389021e 0x1dc25f83190171 0xb0c16f807b0606)))) (q (q (q (w 0xe341c381d9053a 0x13b404c85510496 0x6740858111021e 0x7a42768099039a) (w 0x44408581f9021e 0x3bc0cd851d048e 0x1ee13a836a80ef 0x76603b84bf064e)) (q (w 0xfa4327839d0ac9 0x7a41c4838703b2 0x45408781110216 0x159c123856f01de) (w 0x1de0cd807703f6 0xdac1d483190851 0xd3c14782c70342 0xfa419982130806))) (q (q (w 0x83c25f81ed0ade 0x110414a852906ea 0x1dc29b84f70712 0x42c088810f09da) (w 0x159c0ef836e81df 0x104c2e581190632 0xa54087810b0222 0x14740f482470ade)) (q (w 0x43c276807701de 0xe72077c10b0222 0x11ac28e81e90472 0xe1c27680ef0aca) (w 0x43c088810b0712 0xdc4076865281df 0x454127835b039e 0x15941ce839b09be)))))) (q (q (q (q (q (w 0x172c18c851d0712 0x15bc1c3829503d2 0x8c208cc0770bd6 0x193c2b383f3057e) (w 0xe2c1c481e90232 0x43c088829507d2 0x17ac2b7810b00ee 0xf04169411981de)) (q (w 0x159c25f83a7064e 0x119426f81fb06b6 0xfa42b7811908d6 0xe1c07782950bd6) (w 0x43c088810b0712 0x110429440ef80ee 0x1dc0f48227041e 0x46607781fd04ce))) (q (q (w 0x14a403c81db0b11 0x42c0888441052a 0x46407781fd04ce 0x27c22e407980ee) (w 0x66e1c481ed070e 0x34c10581390359 0x354066808301c6 0x7f413384bf0336)) (q (w 0x46426f835b0222 0x3bc03c816100ee 0x87415682ca80f3 0x3ec02580e50416) (w 0x34425f81ed0ade 0x444087810b0712 0x1e403b84df06b6 0x3bc08c81610ace)))) (q (q (q (w 0x11c07040778ab6 0x114a01ec4db007a 0xb8413a4047834a 0x13402480e480f3) (w 0x13603b85da8093 0x356124835f00f1 0x15f2077c0770499 0x1dc1e140fb80ee)) (q (w 0x43e03b82828217 0x32008c0770021 0x1dc003400d80ee 0x44603b861c800f) (w 0x133208cc0770aed 0x1dc19c413980ee 0x66e03b863482c3 0x9b20d0c0770411))) (q (q (w 0x1dc34241ad80ee 0x77e03b836283b3 0x3f20f4c0770d05 0x1dc13d40fd80ee) (w 0x7e603b85bc83db 0x61a0fdc0770c99 0x1dc1f5418780ee 0x52e03b814a8413)) (q (w 0xaea109c0770509 0x1dc1ff423180ee 0x44e03b81128473 0x151a0c5c0770315) (w 0x1dc1ab424780ee 0x93603b83588497 0xff2133c0770b1d 0x1dc340426d80ee))))) (q (q (q (q (w 0xa0e03b844684f7 0x44203bc0770b6d 0x8fc1248243030e 0x80610082a68223) (w 0xf440a685d102f9 0x5f6117822b0452 0x5f60be81950931 0x5f60be82fd03f9)) (q (w 0x14f4117822b0615 0x8241fb417d82fa 0x8ae11f804c8453 0x12f207ec1eb01f9) (w 0xb5c04241eb8532 0x16c02b8450810b 0x184c233405782fa 0xaa41a08347006a))) (q (q (w 0xb2418e831b04fe 0xe5c27d403582fa 0x85a02dc0f301f2 0x7a42af41a7834e) (w 0x2e2117c53f094e 0x20c1938585028e 0x4d408f8456828f 0x5f404c85e703a2)) (q (w 0x4d61558200823f 0x26a0e8c34f0989 0x26e00981af0016 0x8ea0d7c17d08b1) (w 0x5f4000420182fa 0x8ee0be83548003 0xf7a048c17d0121 0x5f4060423f82fa)))) (q (q (q (w 0x7be0be81ee8183 0x109a0f0c17d03c1 0x5f40f3427f82fa 0x5f60be83ba83cf) (w 0x91a03cc0790c65 0x5bc247426784ce 0x7a4261416f8942 0x14fc27184a70abe)) (q (w 0xa3e2d98436850b 0x2f60fa81610179 0x165c3218327014d 0x80423882b0814f) (w 0xcdc05480ba8403 0xa409e85b1047a 0x2a608a8131039e 0x188a098c2550551))) (q (q (w 0x63c250413d8372 0x28401281c0831f 0x8f619985628373 0x10fa053c013014d) (w 0x3c214ec1870612 0x2842e740918122 0x11540608090854f 0x54c0a781170236)) (q (w 0x9a048c17102e6 0x1492013c3290142 0xa6c03240c18b0e 0x8ac246406b80d6) (w 0x118c09c41178216 0x53e00484bd09b6 0x240a7807706dd 0x181a0a7c36d00ef))))))))) (q (q (q (q (q (q (q (q (w 0x3ec02880670696 0x12f401284db0012 0x10ea0a9c14f0942 0x167407280870882) (w 0x3ec028806d02a6 0x9426d80770012 0x1de0a784bd0942 0x3bc003825b0b4d)) (q (w 0x54e0048051009e 0x2240a9801900cd 0x1dc0dc80b70176 0x136c25080a1004a) (w 0x128203bc14f097a 0x12f20a7c40906de 0x53e0a7817186de 0xdc40c380db004d))) (q (q (w 0x2240a940278012 0x940dc80bb016e 0x5c405080270942 0xdbc26d4027829e) (w 0x10f40734027804e 0x1c04381cb054e 0xcac05081970332 0x3ec028802500da)) (q (w 0xc9c25084db0012 0x5941f040db804e 0x35406d8289053e 0x1dc00280030c0e) (w 0x144012806700da 0x128426d800901f6 0x45a03bc027064e 0x12b425e80270012)))) (q (q (q (w 0x61c1b5402780ee 0x1234250848f064e 0x1de01382770012 0x9425e804d0959) (w 0xa62012c00900ee 0x1e408440778012 0x2241b5835b030e 0x28405b8009000a)) (q (w 0x36e0128077064e 0x2dc06d808d06d5 0x1dc05083270382 0x1d203bc025000a) (w 0xef41a582e10596 0xa6c2e980050006 0x2ec0a0800702c6 0x118c077806b0372))) (q (q (w 0x28405b80890032 0x2426d84bd004a 0x35403b84a1004e 0x1423185d301de) (w 0x9405080b70112 0x2403b84db097a 0x6441b081fc8033 0x2d421b8087000e)) (q (w 0x128426d84bd0042 0x1a010c55d0306 0x58c01081bf0282 0x9400e825d00d6) (w 0x12f400c80fb0142 0x7600480770942 0x8603b86170979 0x2361d382cf0b5d))))) (q (q (q (q (w 0xcac2b183190556 0x641908209050a 0x2403b84a1097a 0x195c1e540b5804e) (w 0x6c1e2839f06e6 0x10ec10e806b020e 0x35c070808707aa 0xcac13984db004a)) (q (w 0xc8410482850536 0x2d42ae80030942 0x7400280270232 0x12f4004801901f6) (w 0xa44200401b80ee 0x157400d82950826 0x7401082c3016a 0xc84104832b0ac6))) (q (q (w 0x2425084bd0032 0xb2c00dc077004e 0x15740998538803b 0x6c220808d003a) (w 0xc6405082ab000a 0x824142832b0ac6 0x128425e80190642 0x16013800900ee)) (q (w 0xc5c16182810579 0x1534046855d04ba 0xc6405082ab0882 0x824142832b0ac6) (w 0xa6c00284a10642 0x136c013800901f6 0x6e03b84bd0032 0xb0c21b84050a1d)))) (q (q (q (w 0x9741d080210256 0x234214855d074a 0x1d414a85cb0826 0xa6c14280050036) (w 0xc8407d85630412 0x6418c81190656 0x1dc25e84db0942 0xc00480270556)) (q (w 0x39410582ac8007 0x128426d804b01a2 0xb64066834c800b 0x2c434584908033) (w 0xcac1bb8593074a 0x8a414280050ac6 0xebc21d821d02d2 0x120c1ae80e5010e))) (q (q (w 0x14d427a804b01a2 0x12f400182950032 0x7f200cc4a109b6 0x88c0db82250122) (w 0x3a40a6844d0caa 0x694101862d01d6 0x136c2798559041e 0xc27a84a10a4a)) (q (w 0x28c1a481ac8037 0xd7c1a7801b086e 0x34400c83ed097a 0x6e26d800309ea) (w 0x20c09c80fb0369 0x6c009801d813a 0x136c25e801906be 0x21c21d40198942)))))) (q (q (q (q (q (w 0x6e025848301ca 0x8240c183ef0509 0xac03380650556 0x10c143835d01de) (w 0x128426d84bd0096 0xd7c00e40218466 0x38c0dd80d2803b 0x20c16c8081003a)) (q (w 0x12f4001802109ea 0x7611984a109b6 0x7406880cd09e9 0x6600184db0032) (w 0x64151832704c5 0x123c007824a803b 0xc00e846d095a 0x4c1b3401d8032))) (q (q (w 0xdac193848c8043 0x4c010835b009a 0xc200cc019003a 0x7603380690286) (w 0x86085829d06d5 0x132012c20f0665 0x196c2d94027801e 0x15e4251843709a2)) (q (w 0x640138031818e 0xc600c8030804f 0x66c08580a508c1 0x10e15a800305f6) (w 0x10c25b83270c85 0xc053804c8087 0x9e01380310086 0x2742c281470c89)))) (q (q (q (w 0xb02018c3270006 0x162c19380438b86 0x16cc1108654809b 0x134047807b00d7) (w 0x6424f84970192 0x540078213064e 0x123424780030062 0x162c021404d804e)) (q (w 0x84c02684370146 0xc9c0188015001e 0xc013848d091e 0xa6c23d82e0804f) (w 0xb82021c249052e 0x1812021c04300fe 0x9c00c854d0556 0x1c40f3404d849e))) (q (q (w 0xe1420c841707ce 0x10b42178227055e 0xcac2b1831903c6 0x1902038c20f097a) (w 0x7f409e812704da 0x13d414083d5079e 0x1534250800305b6 0x2342ae8071086e)) (q (w 0xcac2b18319050a 0xaac18b8043097a 0xc84250820909b6 0x10e25e80fb0516) (w 0x59c11381830c6d 0xe407081e30416 0x28c04e80ad086e 0x136c00c8043015e))))) (q (q (q (q (w 0xcac2b1804d0a4a 0x12f407d829b0232 0xb541874043804e 0xbb4219806a80e3) (w 0x1c418a830f011e 0x14d410480778112 0x12c25e847d086e 0x7f203dc4a109b6)) (q (w 0x89c2f1818302ee 0x3841058167008a 0x46c11f40818072 0x7f41c08137041a) (w 0x60c13683f1044e 0x14c22d40338066 0x21c055803300ca 0x149425e82850102))) (q (q (w 0x128426d804b0a9a 0x78c0e78115039a 0xaac21b808f0ac6 0x18c334864a8067) (w 0x2fc27e406384da 0x18c03280ab01c2 0x136c02584bd00be 0x9a40fe40638942)) (q (w 0x11f42a6803300c6 0xc27a807b097a 0xb0c18a808f0a4a 0x14d4021830f00f2) (w 0x1dc00c804d004e 0x136c00184f50096 0x11f421b85250942 0x12f402685350086)))) (q (q (q (w 0x27418a4033804e 0x12f402680430066 0x1652013c0270a6a 0x382019c1db0746) (w 0xa8c25e40438116 0x1340138128809b 0x514122844280c7 0x192c0d9803280cb)) (q (w 0x136c121802b0506 0x10da019c1db0942 0x121c23e82c3008e 0xa14327803304c2) (w 0x134013800300ca 0x157420683d30826 0x18c29280190ac6 0x15fc0a2822e8067))) (q (q (w 0xf4c01983190652 0x1340138413081a 0x15742b1852509b6 0x274182403380c6) (w 0x18e112815c808f 0x1b403381670035 0xc54130827100cb 0x1494281862080ef)) (q (w 0x1e600180190a9a 0x9b4029862b03f9 0x2ac03680670306 0x13f203dc04b010e) (w 0x121a040c54d0586 0x19c0158081015e 0x1ec07080bf02ce 0x12c03c80a3086e))))))) (q (q (q (q (q (q (w 0xc250855d09ea 0x6413a80c7004e 0xda40268033008e 0x64026803304ea) (w 0x195421b4033804e 0x10e404780a303b6 0xdec141826f05d6 0x141c12082430056)) (q (w 0x128426d800304ea 0x13611b84bd0656 0x76c177857508f1 0x23c05184370caa) (w 0x1e6195800305d6 0x168431081b505b9 0xc03c809d0106 0x12f419584a109b6))) (q (q (w 0x3bc03f868c80f3 0x27404185a10626 0x8dc03c85248103 0x1e600c80270066) (w 0x120c21d816700d1 0x10da045c04b0072 0x22c03b80a300f6 0x7cc02384f50096)) (q (w 0x64001804d00f2 0x157429284a109b6 0x9c11b84bd0656 0x12c03240338066) (w 0x153404e8582808f 0x942b1404d8032 0x149413a804d0656 0xd3c0098019030e)))) (q (q (q (w 0x19619481b4809b 0xd1c1e582e505a1 0xa0414f83d3068a 0x1bc005838f0512) (w 0xa3a037c54d017e 0x9f433081fd09f2 0x93c037840f053e 0x82c2928563062e)) (q (w 0xcac05f807f00fa 0x20407080e7064e 0x194077804d00a2 0x4c013801905f6) (w 0x20c01985a1013a 0x14440178584809b 0x1342508327028e 0x27424d809d0006))) (q (q (w 0x136013836e805f 0x8f41d88399051d 0x83c1a7854d0192 0xcc00c82750a4a) (w 0x2241704065809a 0x82c04780e70626 0x10dc06485b300d6 0xbc27a804b0a4a)) (q (w 0x19425084db0006 0x1be02680190a9a 0x2e401c81bf0115 0x28c18982e10112) (w 0x128426d80270032 0xc017804d09ea 0x1c2037c06f00ca 0x6540fe407185f2))))) (q (q (q (q (w 0x4bc03cc3cf00ef 0x1c4077829f07a6 0xa040e381bf0172 0xa40158163001a) (w 0xe40b3806700d2 0x14c401380e1007a 0x642a6852505f6 0xc01784f50096)) (q (w 0x19402684a109b6 0x2ac023403980de 0xbc27a8019004e 0xe403284a10006) (w 0x2ea023c04d09b6 0x1be014806d0282 0x10ec0b485df00d1 0x964077806f001a))) (q (q (w 0x14c40138047062a 0x13d4025803305f6 0x1942508003005e 0x136c01c8089010e) (w 0x59431d4033809a 0xa4015800d01de 0xef40b3806700d2 0xe404380890066)) (q (w 0x128427a804b00ca 0xbec298804d09b6 0xbc01380190006 0x39c0b3842a8057) (w 0xce25084db077a 0xcc1a7802504e9 0x158c00c8525004e 0xbc27a804b0656)))) (q (q (q (w 0xc9c25084db0006 0x6c25440258056 0x6e25084db0b36 0x9d425481830b0d) (w 0x17c0b381fd0036 0x64292802700a6 0x14d4190832901de 0xbc27a832b0ac6)) (q (w 0xc9c25084db0006 0xce012820b0056 0xa041e9807907c1 0x153413a803d053e) (w 0xe625084db0096 0x136c025803d053d 0x36400d403d8942 0x58c01c840f007a))) (q (q (w 0xcc03380690166 0x158c02580250416 0x149429a84f501de 0xca419584db0942) (w 0xbc01583270642 0x6e01380190006 0xf82012c03f0085 0x1d4144829f02d2)) (q (w 0x144088801d004a 0x42c18f832303f6 0x12dc256848d009a 0x64013801b097a) (w 0x6e16580198006 0x76043821901bd 0x12412780530cb1 0x28c2a683650bde)))))) (q (q (q (q (q (w 0x37c04481b10882 0x13d4067815901ca 0x434027821b0836 0x136c25e80190006) (w 0x46403640258942 0x6c405185e10276 0xa400c801d01ca 0xae0cc82a0804f)) (q (w 0x158c01582ad0abd 0x6c29a832b01f6 0x12f4012800d0052 0xbe26d820b0942) (w 0x6c15685c70ac5 0x12f4014802b0abe 0x136c2508025001a 0xce05185e08057))) (q (q (w 0x6c12482a50055 0xa9404484348057 0xe626d84bd07b6 0x10d405e834f0479) (w 0x128425e80290a6a 0x1bc03d855c807b 0x3bc21b826b04b2 0xac019803d0112)) (q (w 0x34013820b005e 0x128400d800b004a 0x12f426d80cf003a 0x12ba01fc5350032) (w 0x108c2098005075a 0xefa002c55f0036 0xb4002856303ea 0x22406e80ef007e)))) (q (q (q (w 0xcc0158039007a 0x1284013820b005e 0x34005801b0a6a 0x12f426d80cf003a) (w 0x157a002c0250032 0x60c0cc82ab07de 0x14020803b00ce 0x33c00e800d0052)) (q (w 0x128426d84bd0032 0x5040a54005804a 0x38400880290a3e 0x32c04e8083003a) (w 0x64001800509ea 0x14d425084db097a 0x6ac0424005804a 0x6d401480ef0022))) (q (q (w 0xa0c065809d0106 0x12c02884f501f6 0x128429a8025000a 0x6400184bd09b6) (w 0x16840cd836e800b 0x2e19382fb0a62 0x14c4005827b08d9 0x14193800305f6)) (q (w 0x54018836e8017 0xc193800b091e 0xe00282a3000a 0x1362005c4410041) (w 0xd3c247824b061a 0xc9c1b7836b0556 0x14001800f03d6 0xc9c1b785c30016))))) (q (q (q (q (w 0x3c002801903d6 0x56c0fe40038006 0x2e02b8184800b 0x16941d582f105e5) (w 0x1532006c04f07ba 0x3fc24940118af6 0x3a40e88370802b 0xb2418083070632)) (q (w 0x1e003825e8033 0x78200dc1f1003d 0xfe40b9401d85c6 0x19cc2b6402182ea) (w 0x89c09081ce804b 0x13cc2ca8001041e 0x264078839300aa 0x127406180c9086e))) (q (q (w 0x83c27240018006 0x654000812702f2 0x3240b7838f02da 0x9c2f981fc804f) (w 0xc24e85250192 0xc6434a40278a9a 0xafc1b6836f069e 0x9c001849d02de)) (q (w 0x61c1f185208053 0xdb41b7834f0c3e 0xa40b780c7057e 0x84c25d4029804e) (w 0xa4015c53309b2 0x18407e4027804e 0x49c091801f02f2 0xac2a6401f832a)))) (q (q (q (w 0xc128849c8053 0x127c0f484ba805b 0x125c0f484b4805f 0x31c29085250063) (w 0x21c2414033865e 0x57c2cc826d008a 0xbfc093805302fe 0x17cc27f834f03fa)) (q (w 0x12f425085fb0502 0xe60648003093a 0x151426381e90955 0x81408186028077) (w 0x32410784cb0572 0xa1401c803b071e 0x9c19780c70066 0x14cc017854c8067))) (q (q (w 0xcbc0638033005f 0x149413480008067 0xc24e84370132 0x31c29080308003) (w 0xe3c19780330002 0x8140c1817a8003 0x14c064820f0b12 0x78c33281150862)) (q (w 0x3240788285002e 0x127421b80990002 0xbc01380330006 0x1952000c32f018e) (w 0x9e21b85950132 0xbe0b782bf06d9 0x10dc2dd8655092d 0x45433b86248063)))))))) (q (q (q (q (q (q (q (w 0x17406085ad044a 0xc17b801f03fa 0x1494013849c803f 0x62406040278006) (w 0x157c00a81fd00ba 0x158c2508027003e 0xa5417b84bd0a4a 0x13540fc401f8002)) (q (w 0x9e017826506b6 0xfd2010c05d0041 0x7f4010811501fe 0x401382f7002a) (w 0x560008295003e 0x5e28b81e3002d 0x1954290824b0969 0x26421b80170062))) (q (q (w 0x5421b8003093a 0xa54000801f004e 0x17ec2a640018002 0x5e0bd81fc802b) (w 0x7e0a883d70799 0x861c283830895 0x30c2b580970069 0x1574013c5f904aa)) (q (w 0x156427985630002 0xc62a68003093a 0xce2b8856b0aad 0x15ac291820f02f9) (w 0xcc18e831b0b02 0x71424e80e90912 0x3b409a40338006 0x30c2fc801905ce)))) (q (q (q (w 0x155c12a84c50ad6 0x71424e85010ae2 0x7a426040198006 0x129429d84e1006b) (w 0x9fa01cc0010062 0x193c18e803d8636 0xac2aa84130afe 0x127402d8039004e)) (q (w 0xcc00c8003038a 0xb1200cc0010062 0x16402a8515063a 0x12741a3813101da) (w 0xc7427540278006 0x9c19e85d7060e 0x954061835306a2 0x153400a8003093a))) (q (q (w 0x9a00ac55909e6 0x9542fd82810c26 0x18a013c003093a 0xc62bf85af088a) (w 0x158c00080150ab9 0xc7415740118022 0xd200ac003093a 0x4019c4a50a76)) (q (w 0xd60088019018e 0x4400c803b018d 0x4c419f83068033 0x127407480eb04aa) (w 0x9a01cc003006a 0x9e001849d00b6 0xafc1b78319004a 0x6401c828502de))))) (q (q (q (q (w 0x960008011006a 0xd400c8039004d 0x87c01040278002 0x9401383850706) (w 0xc200cc0350032 0xf640f7823b05ce 0x1554012c3a7002a 0x155c277854f0056)) (q (w 0xd400880190a46 0xc6c14682008023 0x14543148131063a 0x3ac001849d004a) (w 0x158c2ae833b01d2 0x8b200cc55909e6 0xe4c1838055063a 0x9e12a80f10a2a))) (q (q (w 0x9c07683c70261 0x104c199844b0526 0x9e2ae8003093a 0x15403981af04ad) (w 0xc60788393060e 0x11cc15883c904a5 0x4c41468037035e 0x3b404b80930c52)) (q (w 0x95401280270062 0x13cc2ae8003093a 0x83c10282030ab2 0xcec29285630032) (w 0xd9a00cc0010022 0x6401d802789aa 0xcc01340318022 0x400880190067)))) (q (q (q (w 0x5401e857e806b 0x16c293852d0d2e 0xa1200ac003093a 0x541078021004a) (w 0xc19d849d00b6 0x64013835b005e 0xc420980010022 0x460088295006a)) (q (w 0x560c983dd0341 0x19e200cc1550c59 0x7da012c0f501f2 0xcd42f24027832a) (w 0x14ac2b58522805f 0x13541ad834c8063 0x8d405f80c90a66 0x4940fe40358466))) (q (q (w 0xe609381fc806f 0x7f201dc19103f9 0x5b4011403d83da 0xfe32881fc8047) (w 0x7f2020c12d03f9 0x63c0fe404384da 0x6e00d81fc808b 0x7f200ac01503f9)) (q (w 0xc24e4027804e 0x1261dc80ee808f 0x1a5a003c101000d 0xdfc201404d8826) (w 0x8c424b404f870a 0x10e202ac52109a2 0x1260b0802f0092 0x42018c0990061)))))) (q (q (q (q (q (w 0x314035405580aa 0x26421080f3023e 0x100c00f81a5008e 0x6941ba8407059a) (w 0x1574292801f808e 0x14bc287804c80af 0x125c12684b4809b 0x724290804d0062)) (q (w 0xca018c04700ae 0xce0188057003e 0x11c128801f0aa5 0x600080330062) (w 0x179a00fc0550a49 0x180c20a81e1044a 0x3d4107804f008e 0x108c2af81a50c5a))) (q (q (w 0x1232018c01f0002 0xcdc19684b70336 0x16d41a7836b06da 0xc40008285041e) (w 0x67c2f34001803e 0x157c205801d03ba 0x108c02384f30ab2 0xc6000801f0022)) (q (w 0x67c1b584250399 0x180c00e834f036e 0x83c1ea8021089e 0x442118285004a) (w 0xc400f80010392 0x15402b40018006 0x8c40c584d8803b 0x16cc0b78215006a)))) (q (q (q (w 0x15c0008011041e 0x2a00ec01d034a 0xa542a6400b8346 0x1a402885a8803f) (w 0x4c41fb805302d6 0x153424582810556 0x12842ae8077052a 0x740008047018e)) (q (w 0x47407b800a804b 0x8404a862d0422 0x940aa855d041e 0x1433d400b8a4a) (w 0x5bc04c80a900ee 0x99c0048013096e 0x740e480c70022 0x16000800b008e))) (q (q (w 0x8615f80770319 0x4c14a826909e1 0x99c04c8009001e 0x402a80c70022) (w 0x140058047003a 0x2601384a0800b 0x2e17b80030385 0x240008011000a)) (q (w 0x4400080050392 0x9e40c180948013 0xdcc29283b507a6 0x40e480090046) (w 0x1632004c011000a 0x91c087823903ca 0xecc00482650006 0x141f28011083e))))) (q (q (q (q (w 0xedc28a40018002 0x69c1d2808f037a 0x4541c881d703a6 0x12f40f8863d06ea) (w 0x44023855d04aa 0x75a002c001086e 0x5a004c09f006e 0x6740d4862d0086)) (q (w 0x104409f815703a6 0x149427a820f0c06 0x10dc25e81f10012 0x7c4002809b0002) (w 0x440008437097a 0x74c0ce8018800b 0x199a007c4bd03e2 0x45400740138312))) (q (q (w 0x10dc29280050026 0x12e2002c0110002 0xcdc2c881d905ea 0x14007c231095a) (w 0x1600084370022 0x18fc2dc85c301dd 0x12340ef833703e2 0x10dc00884a1091e)) (q (w 0x120400340138002 0x2412f80450076 0xc01c801b007e 0x7c40098285000a) (w 0x440008437097a 0x12c2248206800f 0x69c0438105033a 0x4540a4821703a6)))) (q (q (q (w 0x142f881550baa 0x7c429284db0026 0x1c0008437097a 0x97a004c011050a) (w 0x7c400181d3064a 0xa1400280090be2 0x421b84bd0026 0x14940aa841d0022)) (q (w 0x44009800f000e 0x14ca001c001086e 0xcdc131836b0bfa 0x135425b8011006a) (w 0xc002c5210a6a 0x12f4010848c8007 0x69c27a40078006 0xcbc31e803d022a))) (q (q (w 0x10426d855d04aa 0x10dc003802103e2 0x5bc02380110002 0x7fc1c840078006) (w 0x3041ba83b50306 0x18a415585250006 0x174023855d04aa 0x13140154007800e)) (q (w 0x8c40c5834f0bba 0xc0b78007048e 0x42003c0470022 0x1e00180070016) (w 0x52004c16f0005 0x2e03b82950302 0x2c3318281003d 0xadc01780470aba))))))) (q (q (q (w 0x99c25e81f10092 0x1c0008437018e 0x2e00880090006 0xcc400681230225) (w 0x31c13384bd0016 0x4421b8009000e 0x600280030002 0xb2c00040038882)) (q (w 0xc12880288003 0x8c424f4005808e 0x9442a6400789b2 0x9440034009808e) (w 0x1e0018009008e 0x2e02382510975 0x2c0f48251093d 0x2400381d5008e))) (w 0x1600080050006 0xc299802d0001 0xa 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2574825 : (runProg 5 (evenMask 217) (s2574825,get4 s2574825 0) p2574825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h31 h32 h39 h53 h55 h59 h61 h62 h79 h95 h96 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2574825 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2933 u59 59) u61 61) u185 185),(R (R u1 Z18 1) u2 2)⟩,⟨Z455,(R u53 (R u39 Z1866 39) 53),Z3800,Z455⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z4013,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u16 Z1618 16) 32),(R Z3016 u126 126),(R u65 Z129 65)⟩,⟨Z547,(R u39 Z1971 39),(R (R Z3909 u8 8) u48 48),Z547⟩,⟨Z940,Z2253,Z4052,Z940⟩,⟨Z1242,(R (R Z2645 u119 119) u123 123),Z1242,Z1242⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1732 98),(R u127 (R u125 Z3166 125) 127),(R u65 Z232 65)⟩,⟨(R u15 Z630 15),(R Z2060 u103 103),(R Z3934 u12 12),(R u15 Z630 15)⟩,⟨(R u82 Z1007 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4098,(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),Z2696,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z332,(R Z1795 u103 103),Z3496,Z332⟩,⟨(R Z719 u80 80),Z2115,(R Z3955 u14 14),(R Z719 u80 80)⟩,⟨(R u82 Z1109 82),Z2368,(R Z4138 u48 48),(R u82 Z1109 82)⟩,⟨(R u32 Z1399 32),(R (R Z2801 u117 117) u126 126),(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1494 u95 95),(R u125 Z2944 125),(R u65 Z27 65)⟩,⟨Z498,(R (R Z1904 u103 103) u117 117),Z3866,Z498⟩,⟨(R u82 Z907 82),Z2200,Z4023,(R u82 Z907 82)⟩,⟨(R u32 Z1191 32),(R u98 (R u82 Z2583 82) 98),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z184,(R u34 (R u1 Z1663 1) 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z184⟩,⟨(R Z564 u79 79),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R Z3915 u8 8),(R Z564 u79 79)⟩,⟨Z962,Z2258,Z4058,Z962⟩,⟨Z1265,Z2655,Z1265,Z1265⟩⟩,⟨⟨Z244,(R u98 Z1739 98),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z244⟩,⟨(R u15 Z634 15),Z2076,(R Z3941 u14 14),(R u15 Z634 15)⟩,⟨(R u82 Z1011 82),(R u125 Z2308 125),Z4116,(R u82 Z1011 82)⟩,⟨Z1341,(R u53 Z2719 53),Z1341,Z1341⟩⟩,⟨⟨(R Z403 u80 80),(R u34 Z1813 34),Z3633,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u34 Z2134 34),Z3984,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u82 Z1120 82),(R (R Z2482 u111 111) u128 128),Z4147,(R u82 Z1120 82)⟩,⟨(R u32 Z1412 32),Z2878,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 Z1507 62),Z2965,(R u65 Z31 65)⟩,⟨(R u15 Z524 15),(R u34 Z1916 34),(R Z3899 u8 8),(R u15 Z524 15)⟩,⟨(R u82 Z914 82),(R Z2218 u111 111),Z4030,(R u82 Z914 82)⟩,⟨Z1214,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1214,Z1214⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1689 65) 98),(R (R Z3118 u123 123) u128 128),(R Z191 u66 66)⟩,⟨Z605,(R (R Z2037 u8 8) u48 48),(R Z3922 u12 12),Z605⟩,⟨Z967,Z2265,Z4082,Z967⟩,⟨Z1285,Z2671,Z1285,Z1285⟩⟩,⟨⟨Z288,(R u39 Z1751 39),Z3317,Z288⟩,⟨Z653,Z2088,(R Z3945 u14 14),Z653⟩,⟨(R u53 Z1032 53),(R u62 Z2335 62),Z4126,(R u53 Z1032 53)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1829 98),Z3690,(R u1 Z424 1)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z2154 98),Z3998,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2487 u80 80) u128 128),Z4156,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1430,(R (R (R Z2884 u55 55) u64 64) u184 184),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1532,(R u62 Z2978 62),(R u65 Z125 65)⟩,⟨(R u15 Z531 15),(R u98 Z1943 98),(R Z3904 u8 8),(R u15 Z531 15)⟩,⟨Z926,Z2223,Z4037,Z926⟩,⟨Z1227,Z2630,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1719 34),(R (R Z3122 u123 123) u128 128),(R u65 Z225 65)⟩,⟨(R Z614 u80 80),Z2054,(R Z3929 u12 12),(R Z614 u80 80)⟩,⟨(R u18 Z981 18),Z2269,Z4090,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z2690,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1780,Z3327,(R u39 (R u15 Z318 15) 39)⟩,⟨Z707,Z2103,(R Z3951 u14 14),Z707⟩,⟨Z1057,Z2357,(R Z4133 u48 48),Z1057⟩,⟨(R (R Z1393 u95 95) u123 123),(R u62 Z2767 62),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1839 98),Z3745,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2166,Z4004,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2537 u117 117),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1442 u96 96),(R (R Z2910 u119 119) u128 128),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z24 65)⟩,⟨Z486,(R u39 Z1867 39),Z3848,Z486⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z4014,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R u34 (R u18 Z2560 18) 34),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u16 Z1620 16) 32),Z3071,(R u65 Z130 65)⟩,⟨Z548,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R Z3911 u8 8),Z548⟩,⟨Z952,Z2254,Z4055,Z952⟩,⟨Z1247,(R (R Z2646 u119 119) u123 123),Z1247,Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u65 Z233 65)⟩,⟨(R u15 Z631 15),Z2064,(R Z3936 u12 12),(R u15 Z631 15)⟩,⟨(R u82 Z1008 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4099,(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z2697,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z398,(R u34 Z1802 34),Z3500,Z398⟩,⟨(R Z720 u80 80),(R u34 Z2119 34),(R Z3957 u14 14),(R Z720 u80 80)⟩,⟨(R u82 Z1113 82),Z2370,(R Z4139 u48 48),(R u82 Z1113 82)⟩,⟨(R u32 Z1401 32),(R (R Z2804 u117 117) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1500,(R u125 Z2955 125),(R u65 Z28 65)⟩,⟨(R Z509 u66 66),Z1905,Z3868,(R Z509 u66 66)⟩,⟨(R u82 Z909 82),Z2205,Z4024,(R u82 Z909 82)⟩,⟨(R u32 Z1197 32),(R u98 (R u82 Z2586 82) 98),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨Z185,(R u34 (R u1 Z1666 1) 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z185⟩,⟨Z593,Z2011,(R Z3916 u8 8),Z593⟩,⟨Z963,Z2259,Z4059,Z963⟩,⟨Z1267,Z2656,Z1267,Z1267⟩⟩,⟨⟨Z275,(R u98 Z1742 98),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z275⟩,⟨Z650,Z2077,(R Z3942 u14 14),Z650⟩,⟨Z1021,(R u125 Z2321 125),Z4117,Z1021⟩,⟨Z1343,(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181),Z1343,Z1343⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1826 98),Z3635,(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z2145 98),Z3992,(R u16 (R u15 Z726 15) 16)⟩,⟨(R u82 Z1121 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4148,(R u82 Z1121 82)⟩,⟨Z1423,(R (R (R Z2880 u55 55) u64 64) u184 184),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u62 Z1509 62),(R u62 Z2966 62),(R u65 Z32 65)⟩,⟨(R u15 Z525 15),(R u34 Z1922 34),(R Z3900 u8 8),(R u15 Z525 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2219 u111 111) u123 123),Z4031,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1215,Z1215⟩⟩,⟨⟨Z194,(R u98 (R u65 Z1692 65) 98),(R (R Z3119 u123 123) u128 128),Z194⟩,⟨Z606,Z2051,(R Z3923 u12 12),Z606⟩,⟨(R u18 Z971 18),Z2266,Z4084,(R u18 Z971 18)⟩,⟨Z1286,Z2678,Z1286,Z1286⟩⟩,⟨⟨Z300,Z1754,Z3318,Z300⟩,⟨(R Z667 u79 79),Z2089,(R Z3947 u14 14),(R Z667 u79 79)⟩,⟨Z1037,(R u62 Z2337 62),Z4127,Z1037⟩,⟨(R (R Z1389 u95 95) u123 123),Z2753,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1836 98),Z3696,(R u1 Z426 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2158 98),(R Z3999 u48 48),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2488,Z4163,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1436,(R (R Z2906 u119 119) u128 128),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1534,Z2989,(R u65 Z126 65)⟩,⟨Z541,(R u98 Z1944 98),(R Z3905 u8 8),Z541⟩,⟨Z934,Z2226,(R Z4041 u48 48),Z934⟩,⟨(R Z1229 u96 96),(R (R Z2641 u119 119) u123 123),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R Z1729 u2 2) 34),(R Z3123 u128 128),(R u65 Z226 65)⟩,⟨(R Z616 u80 80),Z2055,(R Z3930 u12 12),(R Z616 u80 80)⟩,⟨(R u82 Z997 82),Z2276,Z4092,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z2691,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1781,Z3328,(R u39 Z319 39)⟩,⟨Z715,Z2106,(R (R Z3952 u14 14) u48 48),Z715⟩,⟨(R Z1074 u117 117),Z2359,(R Z4134 u48 48),(R Z1074 u117 117)⟩,⟨Z1394,(R u62 Z2768 62),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z447 65),Z1850,Z3756,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,Z4005,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1178 u119 119),(R Z2539 u117 117),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R Z1446 u96 96),(R Z2911 u128 128),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z25 65)⟩,⟨Z489,(R u53 Z1872 53),Z3849,Z489⟩,⟨(R u82 Z903 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4018,(R u82 Z903 82)⟩,⟨(R u32 Z1184 32),(R u34 (R u18 Z2561 18) 34),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z172,(R u32 (R u16 Z1623 16) 32),Z3086,Z172⟩,⟨Z554,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R Z3912 u8 8),Z554⟩,⟨Z960,Z2255,(R Z4056 u48 48),Z960⟩,⟨Z1248,Z2647,Z1248,Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),(R u62 Z3194 62),(R u65 Z237 65)⟩,⟨(R u15 Z632 15),Z2065,(R Z3937 u12 12),(R u15 Z632 15)⟩,⟨(R u82 Z1009 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4100,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2699,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R Z400 u80 80),(R u34 Z1810 34),Z3613,(R Z400 u80 80)⟩,⟨(R Z721 u80 80),(R u34 Z2122 34),(R Z3958 u14 14),(R Z721 u80 80)⟩,⟨(R u82 Z1115 82),(R Z2376 u126 126),Z4142,(R u82 Z1115 82)⟩,⟨Z1403,Z2859,Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1502 32),(R u125 Z2956 125),(R u65 Z29 65)⟩,⟨(R Z510 u66 66),(R u34 Z1906 34),(R (R Z3895 u8 8) u12 12),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),Z2211,(R Z4025 u48 48),(R u82 Z910 82)⟩,⟨(R u32 Z1200 32),(R u98 (R u82 Z2587 82) 98),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨Z186,(R u34 (R u1 Z1668 1) 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z186⟩,⟨Z595,(R u39 Z2014 39),(R (R Z3918 u12 12) u14 14),Z595⟩,⟨Z964,Z2261,Z4061,Z964⟩,⟨Z1273,Z2664,Z1273,Z1273⟩⟩,⟨⟨Z282,(R u98 (R Z1745 u66 66) 98),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z282⟩,⟨Z651,Z2080,(R Z3943 u14 14),Z651⟩,⟨Z1023,(R Z2324 u111 111),(R Z4124 u48 48),Z1023⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1827 98),Z3639,(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z2148 98),Z3996,(R u16 (R u15 Z729 15) 16)⟩,⟨Z1129,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4149,Z1129⟩,⟨Z1424,(R (R (R Z2881 u55 55) u64 64) u184 184),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u62 (R u32 Z1513 32) 62),(R u62 Z2972 62),(R (R u65 Z34 65) u66 66)⟩,⟨(R u15 Z529 15),(R u98 Z1936 98),(R Z3901 u8 8),(R u15 Z529 15)⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z4032,Z917⟩,⟨Z1218,(R (R (R Z2619 u55 55) u59 59) u179 179),Z1218,Z1218⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1694 65) 98),(R (R Z3120 u123 123) u128 128),(R u1 Z205 1)⟩,⟨(R Z612 u80 80),Z2052,(R Z3924 u12 12),(R Z612 u80 80)⟩,⟨(R u18 Z972 18),Z2267,(R Z4086 u48 48),(R u18 Z972 18)⟩,⟨(R u18 Z1299 18),Z2679,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u39 Z1763 39),Z3319,(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z668 u79 79),Z2093,(R Z3948 u14 14),(R Z668 u79 79)⟩,⟨(R u53 Z1038 53),(R (R Z2351 u14 14) u48 48),Z4129,(R u53 Z1038 53)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u62 (R u53 Z2755 53) 62),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1837 98),Z3704,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2160 98),(R Z4000 u48 48),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u53 Z2499 53),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1440,(R (R Z2907 u119 119) u128 128),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1548 u96 96) u126 126),Z2994,(R u65 Z127 65)⟩,⟨Z542,(R u98 Z1948 98),(R Z3907 u8 8),Z542⟩,⟨Z935,Z2231,Z4043,Z935⟩,⟨Z1235,(R (R Z2642 u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1730 98),(R u127 (R u125 Z3162 125) 127),(R u65 Z227 65)⟩,⟨(R Z617 u80 80),Z2056,(R (R Z3931 u12 12) u48 48),(R Z617 u80 80)⟩,⟨(R u82 Z998 82),Z2281,Z4095,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),Z2692,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1792,Z3488,(R u39 (R u15 Z320 15) 39)⟩,⟨Z716,Z2111,(R Z3953 u14 14),Z716⟩,⟨(R u18 Z1087 18),Z2362,(R Z4135 u48 48),(R u18 Z1087 18)⟩,⟨(R u32 Z1395 32),Z2795,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z449 65),Z1852,Z3773,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2179,Z4006,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2541,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1453,Z2912,Z1453,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z26 65)⟩,⟨Z497,Z1887,Z3854,Z497⟩,⟨(R u82 Z906 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4021,(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),(R u98 (R u82 Z2577 82) 98),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z176,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3091,Z176⟩,⟨(R Z559 u79 79),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R Z3914 u8 8),(R Z559 u79 79)⟩,⟨Z961,Z2256,Z4057,Z961⟩,⟨Z1264,Z2652,Z1264,Z1264⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1737 98),(R u62 Z3195 62),(R u65 Z238 65)⟩,⟨(R u15 Z633 15),Z2067,(R Z3938 u12 12),(R u15 Z633 15)⟩,⟨(R u82 Z1010 82),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z4115 u48 48),(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),(R u53 Z2710 53),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z401 u80 80),(R u34 Z1811 34),Z3632,(R Z401 u80 80)⟩,⟨(R Z723 u80 80),(R u34 Z2128 34),(R Z3959 u14 14),(R Z723 u80 80)⟩,⟨(R u82 Z1119 82),(R Z2380 u126 126),Z4146,(R u82 Z1119 82)⟩,⟨(R u32 Z1407 32),Z2872,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 (R u32 Z1504 32) 62),(R Z2962 u123 123),(R u65 Z30 65)⟩,⟨Z512,(R u34 Z1910 34),(R (R Z3896 u8 8) u14 14),Z512⟩,⟨(R u82 Z912 82),(R (R Z2217 u111 111) u123 123),Z4027,(R u82 Z912 82)⟩,⟨Z1211,Z2594,Z1211,Z1211⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1669 1) 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z190 u66 66)⟩,⟨Z600,(R u39 Z2017 39),(R Z3921 u12 12),Z600⟩,⟨Z966,Z2262,Z4063,Z966⟩,⟨Z1277,Z2665,Z1277,Z1277⟩⟩,⟨⟨Z287,Z1746,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z287⟩,⟨Z652,Z2086,(R Z3944 u14 14),Z652⟩,⟨Z1025,Z2329,Z4125,Z1025⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z406,(R u98 Z1828 98),Z3641,Z406⟩,⟨(R u15 Z735 15),(R u98 Z2151 98),Z3997,(R u15 Z735 15)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4150,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1428,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u62 (R u32 Z1515 32) 62),(R u62 Z2977 62),(R u1 Z99 1)⟩,⟨(R u15 Z530 15),(R u98 Z1942 98),(R Z3902 u8 8),(R u15 Z530 15)⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z4034,Z922⟩,⟨Z1224,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1224,Z1224⟩⟩,⟨⟨(R u1 Z213 1),(R u98 (R u65 Z1695 65) 98),(R Z3121 u123 123),(R u1 Z213 1)⟩,⟨(R Z613 u80 80),Z2053,(R Z3927 u12 12),(R Z613 u80 80)⟩,⟨(R u18 Z974 18),Z2268,Z4088,(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),Z2680,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u39 Z316 39),(R u39 Z1764 39),Z3325,(R u39 Z316 39)⟩,⟨(R Z670 u79 79),Z2094,(R Z3950 u14 14),(R Z670 u79 79)⟩,⟨(R u53 Z1043 53),Z2356,Z4131,(R u53 Z1043 53)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u62 (R u53 Z2762 53) 62),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1838 98),Z3706,(R u65 Z441 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2161 98),Z4002,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),Z2512,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1441 u96 96),(R (R Z2909 u119 119) u128 128),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1617 32),Z2995,(R u65 Z128 65)⟩,⟨Z546,Z1955,(R Z3908 u8 8),Z546⟩,⟨Z937,Z2250,Z4046,Z937⟩,⟨Z1236,(R Z2644 u123 123),Z1236,Z1236⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1731 98),(R u127 (R u125 Z3163 125) 127),(R u65 Z231 65)⟩,⟨Z618,Z2057,(R Z3933 u12 12),Z618⟩,⟨(R u82 Z1000 82),Z2294,Z4096,(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2693,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z329,(R Z1794 u103 103),Z3495,Z329⟩,⟨(R Z718 u80 80),Z2112,(R Z3954 u14 14),(R Z718 u80 80)⟩,⟨(R u82 Z1103 82),Z2364,(R Z4137 u48 48),(R u82 Z1103 82)⟩,⟨Z1398,(R (R Z2800 u117 117) u126 126),Z1398,Z1398⟩⟩,⟨⟨(R u65 Z450 65),(R u39 Z1854 39),Z3774,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2185,Z4012,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1455,Z2921,Z1455,Z1455⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2574825 ok2574825)
