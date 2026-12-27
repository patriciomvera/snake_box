import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218155) (lf 981901281160872082) (lf 3162411)) (node (lf 5436088337) (lf 16443187381) (lf 6510321749) (lf 3457383)) (node (lf 32437673615371) (lf 680003) (lf 15504007367) (lf 102264782405656)) (node (lf 1417385) (lf 1679437) (lf 16309313747) (lf 13087653934))) (node (node (lf 11208302727) (lf 1450033) (lf 5973368903) (lf 3391803)) (node (lf 10134659219) (lf 12416622745) (lf 794719) (lf 3359091)) (node (lf 981886983818403986) (lf 1876181) (lf 1049465172316979368) (lf 10469531676)) (node (lf 127005338427527) (lf 5436465223) (lf 7852597337) (lf 15369453626))) (node (node (lf 352267) (lf 132503030849681) (lf 794713) (lf 3244363)) (node (lf 204823) (lf 103366643826842) (lf 123709890961617) (lf 3506557)) (node (lf 846763051944411276) (lf 5436416071) (lf 129207784521898) (lf 1597470)) (node (lf 15637881001) (lf 53331750412305) (lf 25636356158) (lf 119860592590926))) (node (node (lf 3154255883) (lf 133603213615283) (lf 12765570287405265141786) (lf 3391835)) (node (lf 119309428007061) (lf 851282596235411612) (lf 827491) (lf 9664225296)) (node (lf 53328528793617) (lf 58829979639883) (lf 1657386792259289136) (lf 13825761358)) (node (lf 129205167022219) (lf 132506252353737) (lf 3244303) (lf 15369764960)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 6241820755) (lf 3440943)) (node (lf 114910844559501) (lf 3825623063) (lf 6510321693) (lf 3359083)) (node (lf 50031738707979) (lf 1728707) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 1876141) (lf 6241787981) (lf 2007157) (lf 11677769774))) (node (node (lf 13356032135) (lf 62125695688745) (lf 5973270551) (lf 3326269)) (node (lf 12013723795) (lf 33539064487963) (lf 6376087631) (lf 3375481)) (node (lf 33537319477275) (lf 6912811079) (lf 59930564976683) (lf 123155772080156)) (node (lf 3288670247) (lf 114363102478534) (lf 206715971502136) (lf 133053390143546))) (node (node (lf 5033517067) (lf 16174686377) (lf 6510288981) (lf 3457359)) (node (lf 2080563207) (lf 1548349) (lf 15101264080) (lf 3408255)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 7584194637) (lf 827422)) (node (lf 58827831894059) (lf 62128917192721) (lf 3227907) (lf 126457662455886))) (node (node (lf 5301854225) (lf 1089970077883973778) (lf 120960977617098) (lf 3375457)) (node (lf 972878684850667668) (lf 516143) (lf 1876195) (lf 123154966773776)) (node (lf 53328528744465) (lf 99740291179273090748661770) (lf 132506990739632) (lf 15033720928)) (node (lf 8633913991695749628042) (lf 8855378520966094717072) (lf 3391773) (lf 133055940280416)))) (node (node (node (lf 1335443) (lf 3154468903) (lf 14832836821) (lf 3326257)) (node (lf 114361021636744) (lf 1396149973103820838) (lf 123709890977997) (lf 3285391)) (node (lf 120407060603027) (lf 1646787) (lf 62129454243881) (lf 128653061865496)) (node (lf 3154452519) (lf 14832771277) (lf 7852679253) (lf 131953073193006))) (node (node (lf 84122371432583) (lf 11215841098488869093392) (lf 1540282755513466950) (lf 3195205)) (node (lf 29139004497941) (lf 11584834534455804051482) (lf 1843297) (lf 3506553)) (node (lf 85837127663781805736280076) (lf 6912794631) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 7046897705) (lf 13960339654) (lf 7852630077) (lf 15033983072))) (node (node (lf 13624369291) (lf 1466419) (lf 123709622395033) (lf 3277139)) (node (lf 10201784454) (lf 4094074909) (lf 106993846205060452603936802) (lf 3539327)) (node (lf 2214846487) (lf 13490512009) (lf 132507057873069) (lf 16107044894)) (node (lf 102816082665643) (lf 123709085573321) (lf 3350935) (lf 123159932829786))) (node (node (lf 5301985291) (lf 7852171315) (lf 1810525) (lf 3514795)) (node (lf 17044376608779) (lf 12617973936) (lf 1892455) (lf 128652524994576)) (node (lf 811043) (lf 129207314784459) (lf 1990771) (lf 15436374118)) (node (lf 3020251149) (lf 7718264915) (lf 3522847) (lf 16108003440)))) (node (node (node (lf 319495) (lf 96768768688294) (lf 14832803989) (lf 3424567)) (node (lf 5570224147) (lf 1515577) (lf 123709890928797) (lf 3457393)) (node (lf 120409073868947) (lf 1745097) (lf 7584161833) (lf 10469269532)) (node (lf 6912532487) (lf 14832738445) (lf 134706416615636) (lf 113262180548666))) (node (node (lf 900812294115631238) (lf 97318524493969) (lf 1777753) (lf 3342661)) (node (lf 954862087519248530) (lf 103916399648923) (lf 12986944728738600517712) (lf 3391869)) (node (lf 121506572230797) (lf 127007486173319) (lf 129207851638955) (lf 1335326)) (node (lf 12416589993) (lf 62127843434573) (lf 208914994790460) (lf 15705071722))) (node (node (lf 86321394720907) (lf 7718002739) (lf 51133398212635) (lf 3424599)) (node (lf 84628054252200188107210760) (lf 12685107373) (lf 8634112179769926238370) (lf 9663963152)) (node (lf 18144022470673) (lf 15638143177) (lf 62129722695761) (lf 12482723875)) (node (lf 129205167038635) (lf 123709085573265) (lf 3514795) (lf 128657491050586))) (node (node (lf 9961593097067841011718) (lf 12685058227) (lf 53332555816989) (lf 3342691)) (node (lf 50029725442059) (lf 1507504) (lf 1612345848116068390) (lf 10200793112)) (node (lf 1859747) (lf 129207314768011) (lf 1666395090623021106) (lf 16241279011)) (node (lf 7315365933) (lf 133605361361107) (lf 3309861) (lf 133056342933606))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 1089987672217763986) (lf 3244331)) (node (lf 5436219409) (lf 12685058197) (lf 53332555767837) (lf 3506535)) (node (lf 50029859659787) (lf 811075) (lf 15504007335) (lf 13087473688)) (node (lf 1482921) (lf 5436448843) (lf 16309313715) (lf 113261375242286))) (node (node (lf 13355786375) (lf 26941189365777) (lf 5973368855) (lf 3506491)) (node (lf 10403094675) (lf 12416524441) (lf 6510338127) (lf 3391859)) (node (lf 981886983818403978) (lf 1026937276964864194) (lf 1080992018976014504) (lf 13087506460)) (node (lf 783718705347707014) (lf 5302214727) (lf 7852597305) (lf 126456320278586))) (node (node (lf 614411) (lf 11879686289) (lf 6510288921) (lf 3342667)) (node (lf 2080563219) (lf 103366643761306) (lf 123709823844560) (lf 3539325)) (node (lf 990878240020267148) (lf 5973286983) (lf 1941613) (lf 13825064990)) (node (lf 1400875) (lf 62127843434513) (lf 3162371) (lf 123159127523406))) (node (node (lf 2080514055) (lf 133603213598867) (lf 121510733439131) (lf 3440987)) (node (lf 119309428007049) (lf 516155) (lf 860261) (lf 13087408144)) (node (lf 18143888220177) (lf 50033081278475) (lf 132507057856689) (lf 14630469667)) (node (lf 6862972516324592599178) (lf 123709085524113) (lf 3490073) (lf 126458870415456)))) (node (node (node (lf 1204363) (lf 1433647) (lf 14564368595) (lf 3457327)) (node (lf 96766755176584) (lf 4228325415) (lf 6241820701) (lf 3391851)) (node (lf 85232590831888008332066826) (lf 1859779) (lf 1908841) (lf 10201374744)) (node (lf 1876149) (lf 14027432139) (lf 958579) (lf 15369355310))) (node (node (lf 891803995751907463) (lf 62125695688721) (lf 6376022087) (lf 3350935)) (node (lf 12013756563) (lf 33539064422427) (lf 6376087583) (lf 3408249)) (node (lf 51129505521691) (lf 6912860231) (lf 1630362445917470794) (lf 10469810204)) (node (lf 3825541159) (lf 114363102478534) (lf 206715971371064) (lf 13826023502))) (node (node (lf 10403029131) (lf 132503030800529) (lf 6510288969) (lf 3490127)) (node (lf 253975) (lf 4094124085) (lf 123709823844560) (lf 3441023)) (node (lf 990895282651824268) (lf 14027399367) (lf 7584194605) (lf 1875998)) (node (lf 90067113590792198824411146) (lf 123709085573325) (lf 3260675) (lf 128656685744206))) (node (node (lf 5301985297) (lf 1089973376418857106) (lf 120960977617050) (lf 3408225)) (node (lf 972878684850667656) (lf 516127) (lf 1908965) (lf 9664503824)) (node (lf 319523) (lf 99740291233316286277107722) (lf 132506990543024) (lf 1876003)) (node (lf 1417261) (lf 1728595) (lf 3359007) (lf 15435874405)))) (node (node (node (lf 1597587) (lf 11142112670088899674150) (lf 16443449557) (lf 3309875)) (node (lf 936845489248239752) (lf 1396149973103820822) (lf 123709890977949) (lf 3375473)) (node (lf 102814874558603) (lf 1679555) (lf 7047274569) (lf 131951596797976)) (node (lf 6912548903) (lf 15906513101) (lf 958549) (lf 133052584837166))) (node (node (lf 92918464454791) (lf 11879702701) (lf 1540282755513466902) (lf 3227973)) (node (lf 86321931657363) (lf 11584834534455803985946) (lf 53332555800657) (lf 3187075)) (node (lf 86322065875085) (lf 98531217785703672605851654) (lf 130307900334283) (lf 131951865233436)) (node (lf 11879653543) (lf 13893189830) (lf 7852499005) (lf 1876035))) (node (node (lf 13624500363) (lf 3959857203) (lf 123159866671304) (lf 3342675)) (node (lf 10134634630) (lf 4094009373) (lf 106994141352965631956762658) (lf 83572547584016)) (node (lf 2080595991) (lf 14564335817) (lf 1067481769849749676) (lf 16241279006)) (node (lf 96218878664843) (lf 132505178595529) (lf 3416479) (lf 14630559834))) (node (node (lf 3154370567) (lf 4094107701) (lf 53332555817045) (lf 3539297)) (node (lf 32437673631771) (lf 12617973936) (lf 57731273252903) (lf 131951059927056)) (node (lf 1368227) (lf 129207314800843) (lf 1666395641519816786) (lf 15704342563)) (node (lf 7315234859) (lf 6107586579) (lf 3178789) (lf 16241279077)))) (node (node (node (lf 581639) (lf 11812593834) (lf 16443416725) (lf 3506487)) (node (lf 3422773267) (lf 466997) (lf 123709890863261) (lf 3482023)) (node (lf 120409073868939) (lf 1876169) (lf 108807456308923179341512744) (lf 10940022812)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 134705476960436) (lf 119859250413626))) (node (node (lf 900812294652559497) (lf 132503030849705) (lf 6510288981) (lf 3162439)) (node (lf 1237015) (lf 103916399583387) (lf 12986944728738600517664) (lf 3416479)) (node (lf 103914386137229) (lf 927851487757353094) (lf 129758144512202) (lf 11677319198)) (node (lf 11879653513) (lf 53331750412361) (lf 208914994659388) (lf 16107724912))) (node (node (lf 95118293082253) (lf 7717937171) (lf 12765570287955625001034) (lf 3490135)) (node (lf 84122774184073) (lf 12685107357) (lf 8929260084949279064226) (lf 10939924496)) (node (lf 53328528793629) (lf 14564270217) (lf 1657386792527921232) (lf 12483584058)) (node (lf 102816082649227) (lf 132505178595473) (lf 3547567) (lf 131956025983066))) (node (node (lf 9961593105863934033926) (lf 12148170901) (lf 6241869909) (lf 3359079)) (node (lf 50031738724379) (lf 12617973936) (lf 1612345298024710182) (lf 10200834072)) (node (lf 10773348927599370633250) (lf 8043708269824413548682) (lf 16443662563) (lf 16241680498)) (node (lf 11879686315) (lf 120410819158163) (lf 3326245) (lf 131957099724906))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 1744981) (lf 3309867)) (node (lf 97316510998665) (lf 16443220149) (lf 6510321741) (lf 3211625)) (node (lf 50031738740763) (lf 1630403) (lf 127008828350631) (lf 113259898847256)) (node (lf 1876137) (lf 6241755211) (lf 16309182643) (lf 119858445107246))) (node (node (lf 11208417415) (lf 62125695688749) (lf 6376071239) (lf 3522875)) (node (lf 12013707411) (lf 101716906541208) (lf 6510338079) (lf 3424627)) (node (lf 981886983751221386) (lf 1630279) (lf 1925227) (lf 113260167282716)) (node (lf 1035920284480454790) (lf 12322848423588720623686) (lf 7852466233) (lf 128655343566906))) (node (node (lf 2885902347) (lf 16174686381) (lf 729161) (lf 3359055)) (node (lf 2080563219) (lf 846779546229620890) (lf 15101296856) (lf 3359103)) (node (lf 990895282651873428) (lf 7047028807) (lf 7584194667) (lf 14630469662)) (node (lf 32438747504683) (lf 62128917192781) (lf 3187075) (lf 13825253454))) (node (node (lf 5301739527) (lf 837768498751226002) (lf 121510733373595) (lf 3490139)) (node (lf 828746454143238280) (lf 4228341807) (lf 893029) (lf 113259361976336)) (node (lf 53328528777241) (lf 58829174300683) (lf 132507057660081) (lf 14631067738)) (node (lf 8633859947400709554314) (lf 132505178546321) (lf 3244315) (lf 128657893703776)))) (node (node (node (lf 1335435) (lf 3288719403) (lf 14832804051) (lf 3506479)) (node (lf 114358941221000) (lf 3825524759) (lf 6241755165) (lf 3457387)) (node (lf 85232590957988797898440714) (lf 630857) (lf 7584161895) (lf 15369175064)) (node (lf 1026919682631073954) (lf 14832738507) (lf 7852679253) (lf 126455514972206))) (node (node (lf 22541666230281) (lf 62125695672337) (lf 6376022039) (lf 3547567)) (node (lf 14161240211) (lf 32439015923739) (lf 778319) (lf 3424633)) (node (lf 51131384569883) (lf 5302181895) (lf 1630362445917470762) (lf 15369207836)) (node (lf 7046766631) (lf 114363102478534) (lf 206715166064696) (lf 14631329882))) (node (node (lf 13624254603) (lf 16174686353) (lf 6510288921) (lf 3162451)) (node (lf 188423) (lf 4094124077) (lf 1859683) (lf 3473791)) (node (lf 18144022454295) (lf 14564270279) (lf 110016382146554406048989228) (lf 15435874334)) (node (lf 90068884478223274941366282) (lf 132505178595533) (lf 3293443) (lf 131955220676686))) (node (node (lf 3154370571) (lf 3825639475) (lf 120960977551514) (lf 3440993)) (node (lf 972878684850651272) (lf 4228243487) (lf 1941733) (lf 15369109520)) (node (lf 352291) (lf 120410416455883) (lf 132506722107568) (lf 1876131)) (node (lf 3288703019) (lf 6107603027) (lf 3408159) (lf 15436914790)))) (node (node (node (lf 873787397950750854) (lf 97318524510375) (lf 14564368533) (lf 3359031)) (node (lf 1812127763) (lf 1396149973103722518) (lf 121510733455517) (lf 3408241)) (node (lf 120407060603019) (lf 1745091) (lf 7047274537) (lf 133051108442136)) (node (lf 3154436103) (lf 14027432077) (lf 958517) (lf 12482797626))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 1540282755513368598) (lf 3260741)) (node (lf 99516339658901) (lf 11584834533905444192282) (lf 53332555800609) (lf 3219847)) (node (lf 103914386186389) (lf 127007486189767) (lf 130307900334251) (lf 133051376877596)) (node (lf 12416524455) (lf 1712209) (lf 7315628093) (lf 1876163))) (node (node (lf 909820593553113227) (lf 63225878454323) (lf 119311240331416) (lf 3359063)) (node (lf 1253401) (lf 11658617006051033448476) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 86441664369572614550798358) (lf 15638077641) (lf 1080994217999302828) (lf 11677319203)) (node (lf 129204361732267) (lf 114912858284177) (lf 3449251) (lf 15369715802))) (node (node (lf 5301854215) (lf 7852204085) (lf 53332555817037) (lf 3162467)) (node (lf 50029859676187) (lf 1540280) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 1400995) (lf 120410416439435) (lf 1666395641519816754) (lf 15704809578)) (node (lf 4094042157) (lf 7718199315) (lf 3195173) (lf 16242221170)))) (node (node (node (lf 2617434119) (lf 11812593830) (lf 9003002018649834406036) (lf 3522871)) (node (lf 5570256915) (lf 466985) (lf 995415378645057692) (lf 3506545)) (node (lf 837755303000948874) (lf 1745101) (lf 132506789404873) (lf 95667980976156)) (node (lf 96218610196615) (lf 44535523139655) (lf 1990887) (lf 123157785346106))) (node (node (lf 2885787659) (lf 11879702673) (lf 729173) (lf 3211591)) (node (lf 2080579607) (lf 102816351084699) (lf 12986944728738600452128) (lf 3441021)) (node (lf 121508719730837) (lf 1035937878814244998) (lf 129758144512170) (lf 12482723870)) (node (lf 15637815465) (lf 62127843434569) (lf 208914457788476) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 92487031319405306755432466) (lf 12765570287955625000986) (lf 3539287)) (node (lf 101715094462613) (lf 12685058205) (lf 8929278099347788546210) (lf 95667175669776)) (node (lf 18144022437905) (lf 1663051) (lf 1657386792527921200) (lf 1597603)) (node (lf 129205167055019) (lf 132506252353741) (lf 3383707) (lf 133055537627226))) (node (node (lf 1187857) (lf 12685090997) (lf 6241869901) (lf 3408231)) (node (lf 32437673615379) (lf 581699) (lf 15638257863) (lf 10939990040)) (node (lf 1417379) (lf 8634004080183119200394) (lf 16443662547) (lf 102266258800686)) (node (lf 12684992683) (lf 133605361344659) (lf 3211559) (lf 133056611369066))))) (node (node (node (node (lf 1335431) (lf 12684992653) (lf 5973385299) (lf 3326251)) (node (lf 114908697043081) (lf 9002857885867424759956) (lf 53332555702301) (lf 3342697)) (node (lf 50031738707987) (lf 1663171) (lf 15503777959) (lf 119856968712216)) (node (lf 1482925) (lf 7315497035) (lf 1099011914909499570) (lf 123156980039726))) (node (node (lf 13355901063) (lf 26941189333009) (lf 6376071191) (lf 3244349)) (node (lf 10403111059) (lf 1531963) (lf 778331) (lf 3252619)) (node (lf 1286173) (lf 5302198343) (lf 59930565173291) (lf 119857237147676)) (node (lf 1384489) (lf 114912858300615) (lf 206715971502168) (lf 131953878499386))) (node (node (lf 5033385995) (lf 11879653521) (lf 729113) (lf 3440975)) (node (lf 188435) (lf 102816283967642) (lf 15101296848) (lf 3383707)) (node (lf 990895282651873420) (lf 5973352521) (lf 62129722712109) (lf 15033171998)) (node (lf 32438747488267) (lf 62128917192777) (lf 3195139) (lf 15369617486))) (node (node (lf 3154370577) (lf 1089973376486105250) (lf 120410684874907) (lf 3318163)) (node (lf 972861642219094152) (lf 4228341791) (lf 958565) (lf 119856431841296)) (node (lf 53328528777233) (lf 99739700883462732043010058) (lf 132506990739664) (lf 15033172003)) (node (lf 8633913990596238000266) (lf 132506252353681) (lf 3293467) (lf 131956428636256)))) (node (node (node (lf 1597579) (lf 3288719399) (lf 14295916693) (lf 3522863)) (node (lf 114361021636748) (lf 4228177943) (lf 123709890978005) (lf 3244397)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 62129454243913) (lf 126454038577176)) (node (lf 1368103) (lf 15906480331) (lf 7852679221) (lf 128654538260526))) (node (node (lf 40133852274697) (lf 62125695639569) (lf 5570617367) (lf 3178821)) (node (lf 7748434236364146507923) (lf 11584834534455804051498) (lf 778271) (lf 3449251)) (node (lf 51131384602653) (lf 56630151012359) (lf 1630362445917274154) (lf 126454307012636)) (node (lf 3825606697) (lf 13960339658) (lf 7852630109) (lf 15033172035))) (node (node (lf 11476885643) (lf 8855234388183685070992) (lf 123709622493337) (lf 3195219)) (node (lf 10201784466) (lf 4094124061) (lf 63229100089443) (lf 3506559)) (node (lf 2214846491) (lf 15638012103) (lf 132507057873101) (lf 15704342558)) (node (lf 90068884532266470469812234) (lf 114912858316945) (lf 3326211) (lf 133054732320846))) (node (node (lf 5301854219) (lf 4094074931) (lf 120410617757850) (lf 3490145)) (node (lf 1269787) (lf 12685090993) (lf 2007269) (lf 126453501706256)) (node (lf 417827) (lf 129206509478091) (lf 1085497268139327664) (lf 15435874339)) (node (lf 4094009387) (lf 7718215763) (lf 3490079) (lf 15705350250)))) (node (node (node (lf 188423) (lf 96768768688294) (lf 16443482325) (lf 3408183)) (node (lf 3422740499) (lf 1396149972701069334) (lf 121510733389981) (lf 3441009)) (node (lf 120409073885339) (lf 1679561) (lf 7584161865) (lf 10469228572)) (node (lf 6912598055) (lf 15906611405) (lf 134706483601589) (lf 13087752250))) (node (node (lf 110512261177481) (lf 11879702697) (lf 1540282755110715414) (lf 3293509)) (node (lf 117108525703317) (lf 103916399648939) (lf 53332555735073) (lf 3375485)) (node (lf 103914386186381) (lf 113812943986823) (lf 130307900137643) (lf 286750)) (node (lf 15637749927) (lf 53331750412365) (lf 208914994790492) (lf 15436636262))) (node (node (lf 42333143965709) (lf 3959840787) (lf 1794139) (lf 3408215)) (node (lf 84628054252200188107210772) (lf 12685107381) (lf 133606435250403) (lf 9663922192)) (node (lf 18144022470681) (lf 14027399305) (lf 1974385) (lf 11678277678)) (node (lf 102815948431499) (lf 132506252353743) (lf 3482023) (lf 126458467762266))) (node (node (lf 5301985311) (lf 12416622771) (lf 6510321755) (lf 3309923)) (node (lf 32437539397643) (lf 1540272) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 1466531) (lf 129206509461643) (lf 1666395641519685682) (lf 16107462768)) (node (lf 7315267629) (lf 102158438020455122562727954) (lf 3227941) (lf 131956831289446)))) (node (node (node (lf 10134560903) (lf 11745444006) (lf 6376071251) (lf 3359035)) (node (lf 5570453523) (lf 466969) (lf 6510338139) (lf 3539313)) (node (lf 981870491076804746) (lf 1876173) (lf 132506789404841) (lf 102265050841116)) (node (lf 127005338443943) (lf 5436465227) (lf 1982694) (lf 12483076154))) (node (node (lf 221195) (lf 16174686383) (lf 6510288969) (lf 3162443)) (node (lf 2080579607) (lf 103366643826858) (lf 12986944728738332016672) (lf 3473789)) (node (lf 121508719730829) (lf 1646665) (lf 129758144315562) (lf 548894)) (node (lf 12416524425) (lf 62128917192783) (lf 778303) (lf 16241942642))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 12765570287955624935450) (lf 3359067)) (node (lf 101715094462601) (lf 12684992669) (lf 1876069) (lf 102264245534736)) (node (lf 53328528793625) (lf 50033081294923) (lf 1657386792527724592) (lf 13825064995)) (node (lf 129204361715851) (lf 123709085556881) (lf 3211535) (lf 15033213024))) (node (node (lf 3288604689) (lf 12416622741) (lf 6241869853) (lf 3424615)) (node (lf 50029859659795) (lf 614467) (lf 128108608413863) (lf 95667712540696)) (node (lf 1482915) (lf 8634058123378647646346) (lf 16443662515) (lf 11677491246)) (node (lf 11611234445) (lf 1089990970819895490) (lf 3309863) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2006374822b0f0d 0x200e1df84a30749 0xeba402c3530645 0xd2c1d74807876a) (w 0x19c37748098766 0x2036363867a9017 0x18222f5c6c70bd5 0x14343f1480f8d5e)) (q (w 0x204e1e783ae9023 0x1ab240ac0ef0581 0x1abc34b48178d5e 0x1e7240dc6ad1033) (w 0x1abc336481d820a 0x169a410c6ad103f 0x4143d148238a1a 0x17ac33448258fae))) (q (q (w 0x177436285c08bd7 0x20a636386a8904f 0x1b12415c6c70cd1 0x1704334882d8d8e) (w 0x1aa2418c4bf105f 0x208c27a8833901a 0x1b1c30f48358a1a 0x1fdc1e486ee8c3f)) (q (w 0x1d441e486d6906f 0x18dc33385f89073 0x1a0241dc30f02f6 0x20fe27d883d8bae) (w 0x1704416c82d0d51 0x1852421c8231083 0xdcc23446159052 0x211619283b29053)))) (q (q (q (w 0x1a4a423c38b1009 0x212e36288498d8e 0x21361e783d50645 0x87a427c5db0be1) (w 0x65c109485183ba 0x21561da83b090a7 0x170242bc0ef0585 0x176c36848598d9e)) (q (w 0x17c62f8885b8b82 0x10c442ec3250761 0x1cec0ee873c90bf 0x5dc131801490c3) (w 0x21961ec83b090c7 0x13fe1a784ff0a41 0x219e2ca82cb0b71 0x21a62ad88490cf5))) (q (q (w 0x14342d6881b0ab9 0x8d410d486b8a8a 0xb2440a486d83aa 0x21c613b826490df) (w 0x1314263840b108d 0x632423c46d08d6 0x1aec33548738542 0xf5c26448758d72)) (q (w 0x21e6338866e90ef 0x132243dc69b0c91 0x19c4325487d87c2 0x17562ea861890ff) (w 0x52440c4a70e89 0x197a441c111022a 0x176431148858d8e 0x188635d86208c47))))) (q (q (q (q (w 0x188c33248878bda 0x1d6c441879a8c47 0x1d9400a48898f2e 0x43c08987658f5a) (w 0x1ada3d6c889022e 0x1ec400a4889910a 0x1d6c00a47698ed2 0xf44191475b8f2e)) (q (w 0x1b2c2e0488b8922 0x216e42d861c911b 0x21ca447c20505ed 0x175c30548738546) (w 0x48c00581208c17 0x48e1e583228243 0x472448c4af0e85 0x2242449c00f0026))) (q (q (w 0x1db400a4891895a 0x11a244ac3230edb 0x186a44bc3070612 0x17bc14a88998bb2) (w 0x227635786589137 0x1aa444fc6c70ca9 0x228e05380d29143 0x183a452c69b0d99)) (q (w 0x74c10d460f8bb6 0x229e11982f683a7 0x1ae2454c89f0cd1 0x17642f748ab8d76) (w 0x17be317830e8bb3 0x17460bd85d10bf5 0x17ee25784a10e8d 0xbca456c1dd0a7d)))) (q (q (q (w 0x1aec33048af847e 0x1862459c6571163 0x91417b4619901e 0x106409e80b8901f) (w 0x12bc39d48b58506 0x22e6182833c916f 0x22d245dc4af0e95 0x48402a40a18142)) (q (w 0x220245ac38d0922 0xdd42344881895e 0x22fe2578740917b 0x52460c50d09f1) (w 0x52461c7570f02 0x1d3a3b0c7ab0ec2 0x86a462c753099e 0xd5429048c783b6))) (q (q (w 0x1b3a464c56b0ad2 0xc8422948cb8ce2 0xd642b648cd8636 0x175c34c48cf86a6) (w 0x1ca423f87d08baf 0x7f4104853e8d33 0x13b41c9855491a3 0x1a26363868891a7)) (q (w 0x23562ad881b0b59 0xaca46bc3390761 0xa9246cc2cf0392 0x87246dc181030e) (w 0x1abc35248dd8442 0x237e36386a08d4b 0x1f5a470c5430ad1 0x9f417048e3832e)))))) (q (q (q (q (q (w 0x239e276855291cb 0x23562a2850d11a9 0x23a613b827d0581 0x792475c1d10435) (w 0x23b616082c703fa 0x17cc477c6b30b85 0x16aa478c17b0002 0x11342d5458d8b1a)) (q (w 0x23d635d86a291e7 0x185c2d584270525 0x1a8c2ee85d30d52 0x16aa213c5bf0d42) (w 0x10b420f82930c2a 0x109e2df84270aee 0x10b635186bb0cf9 0x14aa2e9c35b0071))) (q (q (w 0x170c00045dd86ba 0xd2c45c45c38b8a 0x1a8614f82948b8b 0x87410f823303cd) (w 0x23de16482f48d47 0x9642c5829f084d 0x23e62c58576884f 0x23ee14a86150b59)) (q (w 0x17161d985c5075d 0x5d410f48fd86ea 0x1a8e35188ff82e6 0x1892480c05308dd) (w 0x162c2dd45db8bb6 0x23ce14f88f28c4b 0x136a481c19709f5 0x1ada26dc17909d2)))) (q (q (q (w 0x12242db461f8c3e 0x13c0288540920b 0x24261b983b2920f 0x242e1e4822b0ac1) (w 0x1912486c50d0b59 0x77410d48499092 0x1e1c252873a921f 0x1d1c03386e8894b)) (q (w 0x244e08c846a9223 0x86a346c69b0d19 0x86a48ac1fd0406 0x940d249178366) (w 0x9610d821f0366 0x230a0d9c04f043d 0x14ba48cc01511fe 0x1aec345491b8392))) (q (q (w 0x2476123808a8d17 0xaba48fc3d30761 0x150c2b349218bb6 0xc1c184846e9247) (w 0x1936359864c924b 0x1acc31f49278c5e 0xc3c1b3862f0c7f 0x222e247888a9253)) (q (w 0x24b6262892b8992 0x11ba497c3d70985 0x5d4476493186e6 0x8842af48ed858e) (w 0x24d62a285bc9267 0x157a49bc89f0d25 0x1abc33f49398a8a 0x24f624883229277))))) (q (q (q (q (w 0x148249fc4110645 0x25062b3856b037a 0x24f24a1c34d0645 0x111c2d5493d891e) (w 0x251e346852e928b 0x13244a4c34d0761 0x48e1e881229297 0x223a4a6c3050765)) (q (w 0x52447c8d30412 0xbe237ec7030dfa 0xc1c4a648d38442 0xbe413e82f6929b) (w 0x4477862e929f 0x9e417a48ef861e 0x23c2438c87104ca 0x166a4a8c25304ae))) (q (q (w 0xb6c24e4285850a 0xbd40dc82a492a7 0xf84191495585ee 0x13241c884c492af) (w 0xc5c18e845512b3 0x257616c82c292b7 0x257e17c820305e9 0x258626383530989)) (q (w 0x1e0a4b1c40b08d1 0x129c3c24965895a 0x25a6253870692cf 0xc8a26cc4e909b1) (w 0x12fa01bc185006e 0x19c434e496b8792 0x25b61b983a88d3b 0x12ea4b7c23d0435)))) (q (q (q (w 0x11aa4b8c1550bd6 0x5524b9c46f071a 0x25de2578975817e 0x17b2282c50509b5) (w 0xf7c26345ed8d76 0x170441685aa92f3 0x12ea4bec58b12f7 0x22c4364497f905e)) (q (w 0x260e2e0845b1303 0xd7e1af836311dd 0x3cc4bb88870565 0x11a4028837c910f) (w 0xe5c2a9497788d6 0x261612485688aa7 0x5524c3c5450a55 0x19824c4c10505ce))) (q (q (w 0xe7c22f45ed8bda 0x12ac36486bb0cc2 0xfcc1f688ee9317 0x11442278322931b) (w 0x2646285856c931f 0x117a4abc3dd12ad 0x154a4c9c36101ea 0x26562b68567040a)) (q (w 0x265e17380f302a9 0x266636981590ded 0x87a4cdc47708bd 0xd741d74917922e) (w 0x173c3158642933b 0x19ba4cfc00106d2 0xf1c2ad469d8d3a 0x216c14949a18a1e))))))) (q (q (q (q (q (q (w 0x226644c865a90b7 0x5524d1c0b70e39 0x207c25d49a58be2 0xbac417481f8cb2) (w 0x26a61df855a934f 0xbe24d5c3bb097d 0x56c38e49ad848e 0x19dc26a84f4935f)) (q (w 0xb240a4871c9363 0x5262db85b908fe 0x232e2e088cb0cb5 0x17c44c449b3886a) (w 0x26d636485c08be3 0x26d24dbc48912fd 0x16dc4dcc6b90d76 0x26f623b897e9377))) (q (q (w 0xbd24d3c9a70975 0x1aec36449bf85b6 0x18e418749c18d72 0x270e23b84ba8c73) (w 0x271627d828f0869 0x19c436386830caa 0x12ea4e3c66f0cd2 0x26be2388495135e)) (q (w 0x272606582eb1365 0x13342a049cb8e76 0x17044528680939b 0x1a063c8850d09ea) (w 0x130a452c2011399 0x20cc2d649cd876a 0x1e343c8850d09ea 0x273e1eb83ae9067)))) (q (q (q (w 0x1b02434c86909e9 0x21d42db49d18ce2 0x274e2c484770972 0xeca4d3c161134d) (w 0x12e219ec781067a 0x21a2415c6c51056 0x196a4eac50d077e 0x27042de49d78ce2)) (q (w 0xcac4e549c18b82 0x272a4edc4a913b3 0xcac25489dd8882 0x156c1da84c893bf) (w 0x13d433d86c70d26 0x107233dc4390a1a 0x268e238847f1346 0x278620984170989))) (q (q (w 0x278e2a082010aa9 0x1bfc227888f0991 0x278c2668833053e 0xe92419c31d0f16) (w 0x1e0a447c4c9076a 0x1e1419e89db93b6 0x133433d49e58f1a 0x150c3c5879113c6)) (q (w 0x176c368467b863a 0xad62e082b513cf 0x10dc03a83f306bd 0x19c4325865b074a) (w 0x3d42e088591316 0x1d543bf80cb05d6 0x262e19584a90f12 0x13242b2887305f1))))) (q (q (q (q (w 0x111c37f867b0aa2 0x277c3c389e50872 0x1e1419e87830656 0xcf63c6878b0eae) (w 0xbac4d785eb02a9 0x12940ad84410196 0x1cec247871d0f0e 0x11bc23480ef1106)) (q (w 0xcf63c08757067a 0x15b407681bb0319 0xa6428586ff0aa2 0x16ac2d388f30f22) (w 0x1ae435d86ab1046 0x274c23b83b50b6e 0x16242a1878b0eae 0x129620d84130b2e))) (q (q (w 0x1434411881b0ab5 0x5222f5c78d0f22 0x241c026864b13a2 0x1e0c1bd832b074a) (w 0x130c1da85eb07ae 0x150c3c084a50f0e 0x14cc1ae878d063a 0x104c2c489670f0a)) (q (w 0x1e1a026c4170836 0x17ae2208149898a 0x1362098417009a 0x198439d81051335) (w 0xb8c2e086c90d76 0x192e3c088630efa 0xddc40dc9d90f05 0xd743c6864b10e7)))) (q (q (q (w 0x220e14c82f88c97 0x1aa42ae85ad0442 0x192c3c249af8d26 0x14cc026858712ce) (w 0x1872325c33d0f0e 0xbac39d461d8c5a 0x30414f885a8c5b 0x274e167871c93a3)) (q (w 0x107423884990b7a 0x274437f844f13bf 0x5443180a50efa 0x1b1436386b710e6) (w 0x9443c087570b82 0x192c3c685870c5a 0x14cc02689670a86 0xcac447464b867a))) (q (q (w 0x277c3be48738f06 0xddc00a8863014a 0x1a6c35b864910e6 0x170436286cd0d8e) (w 0x18b41ae87810eae 0x192c21c84410f0e 0x150c4b3804d0b0e 0x13619e85330f1a)) (q (w 0x1df417182cf1381 0x105c38e858710c6 0x19263c08471092a 0x272c2f5c4390bd5) (w 0x1e0c19589650c92 0x14cc026837306f2 0x1363c68543067a 0x1b3c2e08845138d)))))) (q (q (q (q (q (w 0xed425c866f0ce2 0xa642d4433d875e 0xecc19288688c93 0x192e28683af076a) (w 0x192c3c1832b13a9 0xac234dc7870f22 0xebc3c14845859e 0x1e1422084a490d3)) (q (w 0x104c3c6814912ce 0xcac4ee44a5882e 0x25940a488738f1a 0x129423483730f06) (w 0x12e2252c413082e 0x21a2447c55b0d3a 0x11dc44783b5077e 0x1e342a187910a1a))) (q (q (w 0x269c39d48698f0e 0x276c1d783db0dba 0x110443484770f1a 0x21a63c2878712ce) (w 0xed41d883251395 0x269c286888e934f 0x269e3c685430f22 0x16f44cd82c910ad)) (q (w 0x19c436386c10cbe 0xbe232fc66f0cd2 0x215e124856d0382 0x63432f84b9076a) (w 0x1e143c5875704c2 0x1544438844112ce 0xdec2c38477134e 0x21a41ae85330a6e)))) (q (q (q (w 0x1e043ab87870882 0x14001831d0a86 0x259c3c2804d094a 0xcac1d987828cbf) (w 0x197c3c68833064a 0x195c33e89c49067 0x20cc4e7881a8caf 0x19f632f89670f1a)) (q (w 0x192c3c1832b0cf5 0x1e2c3c889e3099a 0x197c3c6831d0a86 0x262c39d464b8cfa) (w 0x131423884990e3a 0x111432589cf0f06 0x1e34202867d0872 0xbd2325c65f0f0a))) (q (q (w 0x32c42d867b8532 0xbca33ec73b05d6 0x82433e48338532 0x19f6128878b0aaa) (w 0x1d5c13088570319 0x132242bc3d70f16 0x274437f8869889e 0x94442b877d05c6)) (q (w 0xc7433e855107ae 0x14cc1bd858712ce 0xc743c0865f0c96 0x192e02684a50006) (w 0x1e2c34d88a50aa9 0x78a32fc78d0a86 0x19f62c18541057a 0xb2416782bf0ef9))))) (q (q (q (q (w 0x19c436085bc8d37 0xed425c86c18cde 0x215e2348471075e 0x1aec36486570b81) (w 0x1e0c19585bd0d72 0x133429a869b10ae 0x197c2a8867d0b0e 0x1c743c385fb0882)) (q (w 0x11a42388495091e 0xc742a1875708de 0x13425280030f1a 0x21242ad45358c96) (w 0x131a32bc3bf1006 0x1a4c2ad865f876a 0x131233ec6550d8e 0x19f421a469b8872))) (q (q (w 0x123c34d873b0196 0x1e4428686570f0e 0x1e0c19589650a86 0xa6412482f28caf) (w 0x196c338861b0526 0x1cec17580cb086a 0x1d5c13082b9031a 0x1bfa30dc2510f16)) (q (w 0x9ec4e8841d089e 0x186c3be826505c6 0x1e1c247846b0d36 0xcac32b855113ba) (w 0x161c3c1896504a2 0x14d41ae853306e6 0x13400284a50c96 0x1362ce87570f1a)))) (q (q (q (w 0x223a20ec61d052d 0x129623b8441077e 0x143425284c70f0d 0x259c1d787850f06) (w 0xe3c2a1878d08d2 0x153c3c88393072e 0x1e2c3c0804d0646 0x24dc218404d8b3a)) (q (w 0x12961df832b0ab6 0x3bc09481450e39 0x16f422e85338592 0x19a435b86631386) (w 0x195432c86c70d5e 0x14d63c1832b0862 0x143425289a70f05 0x150c3c6849f0f22))) (q (q (w 0x186e0658154894b 0x18ba325c84b0b81 0x135418786750d66 0x208c27a83bd0b26) (w 0x1a4c35486830ab6 0x195432d86c70ce2 0x18be195850d0862 0x156a32bc50d09e9)) (q (w 0x10c41dc86591032 0xee6286832b0c5e 0xeba317c633061d 0x17ac1dc437786ee) (w 0xe4c1d7878312ca 0x1d543bf838f072e 0x1e342a185250f12 0x11dc25243b98f22)))))))) (q (q (q (q (q (q (q (w 0x10343c281490882 0xee419183f90816 0xfac2b887810f16 0x26721dcc59d009a) (w 0x12e422d84a5876a 0x1b1c35786690cc6 0x1cea2f5c6550cb2 0x11dc2f584330196)) (q (w 0x150c22084770a6a 0x1e144b381490f1a 0xfe4207840b081a 0x16741dc854f0646) (w 0x1e043c5804d07d6 0x48c1b783ae809b 0x124423441498646 0x199c4d843b986e2))) (q (q (w 0x44c685cd0a1e 0x10d41b183f3002e 0x191432a88030862 0x19a433886c70d06) (w 0xcac25084b90cde 0xc941d6440f877e 0x143e082845e875b 0x14d621a88a90971)) (q (w 0x17022f5c637061d 0x20b42d646338956 0x18de175829f0c66 0xeba32dc6cd0b81) (w 0x170233ec36f079a 0xfb41af46b99056 0x10c4289801d07e6 0x195427a84fb074a)))) (q (q (q (w 0x19c436386830c8a 0x12e429a866f0cd2 0x249c18745358656 0x58412686dc8c8b) (w 0x199633886648cab 0x1702366c11b08dd 0x32c149481993ce 0x20b642187909057)) (q (w 0x1e32340c6810f19 0x215425c482d905a 0xc9436286c70cd2 0x212623b86810b82) (w 0x1df2425c3d71281 0x14c1bd485785c6 0x16ea438c53d0a76 0x1af425d899b0a66))) (q (q (w 0x14ce23b866d0cc6 0x1e1a331c8190561 0x259c2508829091e 0x1dfc23b85348943) (w 0x63229ac7890eaa 0xbd4121824704f2 0x1aa42d6829905f2 0x1b140b086c70dba)) (q (w 0x1e2c3ab8633137a 0x20663c687910a1a 0x26142b482450319 0x20be41784bc911f) (w 0x1a02452c2c905e5 0x115c43884cd0c5a 0x1e0c195831d0f02 0x1a6c4ec48a98f1a))))) (q (q (q (q (w 0x1344548785091e 0x1cea454c78d0f06 0x1b743c1892780d2 0x22a44a083e7126f) (w 0x2454c04d0f16 0x199c22f85cd0206 0x14ec33b89a306ba 0x13541f981990dfe)) (q (w 0x13e421c8447099a 0x1dfc4e48681086e 0x143429287890eaa 0x1984065878d0f22) (w 0x19fc32c86c90d76 0xbac31986cb0d5e 0x50c1ec805c8cb3 0x7640f08499016e))) (q (q (w 0x1df438e853f075e 0x3bc08280f506ba 0x1bfc4d1845d08b6 0xc7421c84470842) (w 0x8841da85608cff 0xa6422782f90992 0x19fc31b85ad0dfe 0x1a4c35486610cb2)) (q (w 0x1b1436486c70d76 0x1e4428682eb0c66 0x260422e46338f1a 0x104426446378b82) (w 0x18cc39d4659898e 0x18ce454804d0ae2 0x18ca330c48f1051 0x22a433087851096)))) (q (q (q (w 0x14d2319c04d0f16 0x21c41df867f899a 0x1b1622b87810f06 0x20642c384cd1091) (w 0x11043c886c505d6 0x1e3418e86330f0e 0x21c2362c73b009a 0x115c3c087830cfe)) (q (w 0x1b1e16d82c08cff 0x1ac42d6828b09ed 0x14e419e428b8d06 0x9140c682d7057e) (w 0xa2c2858569130a 0x1e2c3ab84cd0b06 0xcf6171877d0882 0x261412481c105e5))) (q (q (w 0x76415b8261031a 0x1df419e853d0b0e 0x17043c5875705c6 0x12e433786710d9e) (w 0x11041da867f08ee 0x1e3418e86330f0e 0x1b143c5804d1282 0x160e1958680867b)) (q (w 0xed435c467f8f1a 0x20a41b98471075e 0x110431688730f06 0xcf43c286330f0e) (w 0x1a6c1c884c8867b 0xe2c26346338872 0x27643c64681871a 0x5243c186330d63)))))) (q (q (q (q (q (w 0x1e2c3c0833d0646 0x19c414588488c67 0xed426684b90cde 0x1e0c1b783af0a76) (w 0x1d543bf8477081e 0x14341c085250f12 0x1e0a145c78d0f22 0x13341c883af0b06)) (q (w 0xdc429d84690c5a 0xa2e3c6828b0f0a 0x11a426685350f09 0xe2c1c887830a76) (w 0xa2c4a083b5079a 0xc8c31987870882 0x15c43c0878b067a 0x522145c78d009a))) (q (q (w 0x1e2c2fd89650942 0xcac1d2433d8f02 0x27843408322881f 0x15ec29d87810f16) (w 0x1286026833d0516 0x14ca29ac32b1005 0xc8c3c2841b082e 0x14d43c1836f06e6)) (q (w 0x208c35686af0c8e 0xd742c487810f16 0x169c285888e8a6b 0x1e1429986af0d5a) (w 0x106c20b881b06e6 0x25041c583230b2e 0x1e1c22085350f22 0x15ec29d835d0942)))) (q (q (q (w 0x1e2c3ab828b0b12 0xcf43c6804d0f02 0xc2c26d428b8b3a 0x106e1828504867b) (w 0x68a250c17909b1 0x13bc2cc41a382e6 0x1006184840089b3 0xcea26dc17909b9)) (q (w 0x5dc134433b860a 0x78e0ba81e284d3 0x7920f3c17503cd 0xc1c1bd41e582ea) (w 0xffe18483fe86f7 0x692184c3090805 0x5dc13541a582e6 0x100e27584fe84d7))) (q (q (w 0x992133c17704cd 0x13bc2cd426582ee 0x7a60ba81e889bb 0xdf21bfc30706fd) (w 0x13ac291437d860e 0x1416276855489ff 0xa12290c4eb0a41 0xba43164285882e)) (q (w 0x7360b681cc8a47 0xdaa28dc4e30a35 0xbfc1b4436b85fe 0xd9e17f836686d3) (w 0x9720e7c16d039d 0x13942a6425d82de 0xfde18083f68a67 0x66a0e5c16d0395))))) (q (q (q (q (w 0xbf4199419b82d6 0x134e0b884d28667 0x1352268c17109a1 0x12ac4c444d582e2) (w 0x153624f899a8a6b 0x186a012c8ff0049 0xbfc4cf455585d6 0x160e24d88b48af7)) (q (w 0x221a1afc2ff06bd 0x127c4de42e785ce 0x166e180898c8b33 0x22e6c5cd0001) (w 0x171c00045cf8b9e 0x17262e480008b8f 0x5ea000c5cb0001 0x17d40bd45cb8be6))) (q (q (w 0x17d62fb817a8be7 0xc3a0bdc5f902f5 0x18d418745f78c62 0x170636885c0861f) (w 0x178a2f4c6bb0bd1 0x1acc33a45e38ce2 0x186e359863a8bf3 0x193a300c6b30c01)) (q (w 0x1ad42e346318d6a 0x17ce35a85f28b8f 0x17222fbc6b50bed 0x1a9c2fa45c98d4e) (w 0x18be353862e8beb 0xc3a000c6910001 0x199c2f3430f8d22 0x173633385cc8bcf)))) (q (q (q (w 0x181a2f5c6670bd5 0x18ac30846078c56 0x18a631586288c23 0x522e7c62b0b9d) (w 0x5fc00a417382e6 0x5e60bc801482ff 0x520bac1750029 0x5f400a417782ee)) (q (w 0x18ae39c801482fb 0x52319c7710029 0x1ddc00a46358ef6 0x193e38d80148c77) (w 0x52333c7750029 0x1c0c640158db6 0x36006818c800f 0x632008c0110319))) (q (q (w 0xc0c269418d8eba 0x134618184d089a7 0x134a26ac30309a9 0x138426844d389c2) (w 0x135627084d489a3 0x1282337c7b50ed9 0x13a426d46718616 0x100e0db840289b7)) (q (w 0x5e2142c4ef0509 0x1ed40c641798616 0x18ae3a0862a831b 0x18d2319c7b70c65) (w 0x1eec31d46358f7e 0x193e391864e8c77 0x52333c7b90ccd 0x12bc2aa40158dc6))))))) (q (q (q (q (q (q (w 0xb9617288d88aab 0xb9a2c1c3990b05 0x12bc4e442e782ae 0x103420584c48ceb) (w 0xa2c3c587810646 0x111421e85ea8d03 0xe3434d86b08d23 0x52429d89650f06)) (q (w 0x1e04340831d0b02 0x1674145804d0f16 0x103e1b0840e8d03 0x15142ad46a78f06) (w 0x1a043c7850d0d5b 0xed41eb86a68d5f 0x604290856c8d63 0x2504359c8e7040a))) (q (q (w 0x1aee07d88448d6b 0x1b16006800702ed 0xf74364c6af0f21 0xf2c35346cb876a) (w 0xd844c146a7876a 0x1b461a3883a8d9f 0x79236dc9d30b75 0x21bc22e471b809e)) (q (w 0x192c2af47398b76 0x1d76155852e8eaf 0x22c434585b908c2 0x1db641389b50d6e) (w 0x10ca309c5cd0c25 0xeba3b8c5ab1142 0x1ac4364477586da 0x1e14340878f076a)))) (q (q (q (w 0x1bfc43486b192ce 0x196c4e8869310f6 0x161c128862d104e 0x1e34250840d082e) (w 0x259c3c0878b0646 0x104c26244178d02 0x1bfc12889d08d93 0x130c205844f0b0e)) (q (w 0x1a4c43d86c90d62 0x105c31688270cb6 0x1e2c191878d0942 0x105e34089670f02) (w 0x94434f861d0525 0x161c35780c1053e 0x24b422784130dfe 0x1e2c1da83d70f22))) (q (q (w 0x1a043c084a10f1a 0x1a044bb865907f2 0xc8c24783f90a46 0x105e20b87810f16) (w 0x6641de803f0b35 0x13e42ad845f08b6 0x216449d86930cca 0xcac316888d104e)) (q (w 0x1e0c2a2850d06c2 0xe444a083af0f22 0x1e2c2388397071a 0xe043c687550f12) (w 0x1e3c3c28967082e 0xa3c27c43818d02 0xcac44e893b086a 0x1e443c186470a1a))))) (q (q (q (q (w 0x10e41ee83cb0d4e 0x1552147c959098e 0x1a9c26343bd81ea 0xe04147865b10f6) (w 0x1e144b384170f1a 0x1b2a147c6810f1e 0x148c1e589650c96 0x105c1478491098e)) (q (w 0x814473428f8f1a 0x196a1c0c5670ada 0x1e3c3c889870d1a 0x191e16f82f6882f) (w 0x131c1f389270db9 0x192e325855a8d03 0xeba34fc47f1325 0x173c33c46a7871a))) (q (q (w 0x1ac624d89788d5f 0x230a364c5cf0ca5 0x1b2e0068011000e 0x27023bbc29f12f5) (w 0x1dee3c787910a8a 0x1d5a3dbc2991149 0xfac23547578a8a 0xe2c23447bb81de)) (q (w 0xa3e2ce828e9007 0xc8a40cc2c905ed 0xbac31b481b8cb2 0x1c74238873b01ea) (w 0x1264247878507e2 0x1e4c3c0878b0646 0x26e42dd4845851e 0x1dc606087709093)))) (q (q (q (w 0xc8c24789671089 0x2122422c7810f16 0x22e41d8484b859e 0x21be1bf88698006) (w 0xb6c0a3808905ed 0x21ce469855e8113 0x1504443c2010a09 0x884419488f8a76)) (q (w 0x211642284c49143 0x145c28c81f51075 0x156c2af85b910ce 0x1dc2452c6930d6e) (w 0x1a1428d4771853e 0x1abc26848a98be6 0x22d61b9846c8d5f 0xeba469c3251211))) (q (q (w 0x162c3bb446788ce 0x1e0a46cc4390eef 0x236437f48ff8d02 0xc8c2918845089e) (w 0xa3c3c987810f16 0x152441d4845916e 0x8842b048d98a96 0x249e14c85a305f2)) (q (w 0xbe417a8203049d 0x1aa449385ac849f 0x249e35485a70d26 0xbda4b2c8f70b71) (w 0x223a4b3c24505b2 0x11fc22e488f86e6 0x2564422498181ea 0x3bc12882c09307)))))) (q (q (q (q (q (w 0x262647b85ba930f 0x159c28588410b4d 0x15da4c5c58b0a9e 0x1a944c6c4330512) (w 0x162c446897d113a 0x10e4147879307e2 0x18b64c187850c5a 0x12e2365c78b0d95)) (q (w 0x21e4218845b073a 0x26d442c889d1162 0xefc35c4993911a 0x146e0d8851a8d73) (w 0x16a24cdc97b0b4e 0x267e28c8561035e 0x15d42d4850d09a1 0x267c0bd826f04e6))) (q (q (w 0x152c2a485eb0cee 0x112c22485b70b76 0x1a9440b88ab0bae 0x22344da865b0d72) (w 0x16da4d1c3bf0b16 0x162c4d189a78a8a 0x1d544da88ab08ee 0x14ca4d1c7890efe)) (q (w 0x142c49145338d1e 0x205c2c585a70b6e 0xed44da88ab111a 0x110442c88790972) (w 0xbda347c9a30f22 0x11dc3474923849a 0x170c01f845e8d1f 0x10d427d801d06be)))) (q (q (q (w 0x17ac2f7867709aa 0x22c443c84b9076e 0x26d442c889d1276 0x264c1f683f3111a) (w 0x16743c6801d8656 0x1e24292804d067e 0x1a3c3c987550efe 0x5c21a49a38882)) (q (w 0xedc2cd89b1865a 0x14bc25c80450776 0x22c4345887908be 0x22344da8859113a) (w 0x150c4d1878f06c2 0x11044c987550f12 0x7426b878c9347 0xa2c18b833f10e2))) (q (q (w 0x1dfc3c487810a4a 0x1e4c22b839b0eaa 0x170a00ec99307d6 0xedc2f789b1007e) (w 0x21e422f84b90776 0x26d442c889d1162 0x743c78361111a 0x264c1f983ed1346)) (q (w 0x1a3c3aa877f0f12 0x16743c6401d8882 0x16743c944d78f26 0x7623b801c8d1f) (w 0x144c27c828d0b59 0x24ec3bf8789061e 0xa6447b428d902e 0x162c4be85b91327))))) (q (q (q (q (w 0x1214146865107ee 0x10244da88ab0a86 0x227421884350132 0xe924d1c32b111a) (w 0x173a4dec389070a 0xe9436e804300ca 0x1dfc2b383b507ca 0xed44a040658eaa)) (q (w 0x173a4e0c4f10f16 0x270e1d28043002e 0x2644e180651381 0xcac22084350862) (w 0x144c31c877f0eaa 0xfdc2c585a70a16 0x268c4de828d0ca2 0x10c421a84090132))) (q (q (w 0x216444e881710fe 0x1dfc3c4832b111a 0x1632032c441003a 0x2641fb428d931a) (w 0x1cea2c6c431086a 0x205c4cd498d82a2 0x17de2fb8685111a 0xc9c25f898d0869)) (q (w 0x12142c585f70776 0x11043bf878909ae 0x223444e80650aae 0x196240885910f2) (w 0xc3a193c6450b19 0xfac328828b067e 0x1dfc3c484310b1a 0xfe4145430f8f26)))) (q (q (q (w 0x17de3c587810646 0x146e2d3851b0b55 0x19162af81f50b71 0x15d4136817b0a96) (w 0x145c2f5867709a2 0x162c4be899f0b4e 0x22ac44688170d4a 0x1a1632d85d7136a)) (q (w 0x26362ad85af0b4d 0x1e2429286850d1d 0x1a163c687550efe 0x229413981f505a9) (w 0x1a3e2c5897d0b72 0x7b40bd88670395 0x134c20b852d06ca 0x1e3c2a2855f0d1e))) (q (q (w 0x1d543bf87890d0a 0x26d4455868b104e 0x19dc3c8865b0bae 0x17ac30186270a1a) (w 0x263428c85170c5e 0x1e2424484850902 0x175c44688170efe 0x1943c883bf0cb6)) (q (w 0x19dc26840658882 0x153c1b8853a86cb 0x189e12682f88c07 0xdae1d2804306d5) (w 0xa64164824d05f5 0x25f42c582fb8b76 0x21e425c83c10dba 0x1e444da88591156))))))))) (q (q (q (q (q (q (q (q (w 0x135c317c0650d72 0x22ac17d897a89af 0x164c19342fb936a 0x1e2426b832b05f6) (w 0x1ae43c8801d0efe 0xeec446889d0c5e 0x12e41e086dd076e 0x76032885910f2)) (q (w 0x72032c58b134d 0x9e4134401d8882 0xc9e08982c285f7 0x2b418441e183c2) (w 0xdc41dc84d788da 0x1312317c31d0922 0x1e043bb86ff131e 0x1a1600e87870f16))) (q (q (w 0x17442a482cd0b71 0x95433b86790d22 0x10842b9857709a2 0x27341d2899f0656) (w 0x1d543bf87890872 0x21fc2eb86850b16 0x196c35288171156 0x1e4444689b510b2)) (q (w 0xe6c234835d11fe 0x1a1600e87870a4a 0x11c4249884b0e39 0x1a3e00e87870b16) (w 0x1e1c3c58781108d 0x212e18480ad003a 0x211418c868f0d0a 0x1e4c00e87870c5e)))) (q (q (q (w 0x260c21c898a8d0b 0x743c3884507ba 0x74316878687bb 0x22964ab84c68d1f) (w 0x743c389610d1d 0x117415485ba8d1f 0x1a9445888ab0aee 0x1a3c238888d136a)) (q (w 0x162c342878507e2 0xc7445246858f26 0x1e1c347c78b0f02 0xc6442548ff803a) (w 0x1e0447f884512ee 0x212e00e87870736 0x44418e830908d1 0x131c42388450716))) (q (q (w 0x16e4167871d12c2 0x1e0442587910a8a 0x22ac3c9858b0f16 0x743c3878f136a) (w 0x11c424986da9097 0x162c00e87871096 0x1b6e4da88ab0f26 0x11c42a286810f21)) (q (w 0xfc41b086cf0eda 0x1a143c786db0f0a 0x1e4c2c5801d0f0e 0x1b6e49982f68d0b) (w 0xa3a342c6850ef9 0x743c3876d92c2 0x159c1ac84c89097 0x26d445585bd0a86))))) (q (q (q (q (w 0x1e2c3c08957059e 0x1c74238828f0632 0x1e1c342884b0926 0x19fa47fc77d003a) (w 0x17ac33b84d50b3a 0x16f42dd85490b26 0x1dec29289b51156 0x1c7416788ff0f22)) (q (w 0x1e2442584710926 0xcfc2b8877d0efe 0x743c38685051e 0x10d406086fe9097) (w 0x2274264843908a2 0x16743c6832b111a 0xc643c5878112ae 0x23fe00e8787051e))) (q (q (w 0x6a42e849338d0a 0x1414433855d03d6 0x13e433c88710a86 0xcac28684cd09aa) (w 0x14942ce878d0cfe 0xe6c3aa87890f02 0xa3c18b85710efa 0x212c00e87870d0a)) (q (w 0x26d4455888d1276 0x24cc3c8865b0bae 0x15143ae845e8353 0x6a43c7877b06c2) (w 0x22c442587850efa 0x24cc3c889b50d16 0x6a423889608353 0x743c38685051e)))) (q (q (q (w 0xf761ee87928353 0x1b3a342c68f1089 0x11c4248878507e2 0x21141ee878f0d0a) (w 0xf763c9801d0f0e 0x1a0600e86810f0d 0x11442d5829f0dfd 0x1af440b84c90872)) (q (w 0x14742b385430b6e 0x1a04238859f07c2 0x1e4c2c5801d0f0e 0x3044d943dd87ba) (w 0x1a062ce878d0656 0x1bfa342c32b0861 0xa3c21c84510d02 0x23fc1ee46818992))) (q (q (w 0x11b408c830887bb 0x1244263838b08d2 0x1e1c3168845063a 0x1bfa316c1a9003a) (w 0x132421c84510eee 0x1a441f7828c8d1f 0xb442a4817b11b2 0x16ec2db871d03f2)) (q (w 0x267c4b084710926 0x1dfc3c4868f076a 0x1a9444e87910eaa 0x26d4455888d102e) (w 0x1e4c2c5865b0bae 0x11c439c428d867e 0xfc42bb825112c2 0x1e1c316828d0f0a)))))) (q (q (q (q (q (w 0x223435281a9003a 0xf744da88ab1162 0x1db40d4c7930b16 0x6a2146c01d0f0e) (w 0x7600e87870d02 0x1dec2a282c90db5 0x196c2eb87910f1e 0x19dc1c386908c5b)) (q (w 0x13541d2855b124e 0x1e3433f832b0a1a 0xed431685250b3a 0x209c3bf8789003a) (w 0x196c2eb885910fe 0x6a42b883dd0f22 0x3b200ec28d08e2 0x28617a80eb0142))) (q (q (w 0x6a616c81d90585 0xe020ecc5490ab5 0x11b2146c3170a3a 0xc2400580ad06fa) (w 0x1254191438792ee 0xe5c44343dd892e 0x17ba24bc53b0a82 0x23a1b5c36b0c7e)) (q (w 0x1b0425e462d840e 0x11a231fc489059e 0x153c29d467f87d6 0x10441c888048a9f) (w 0x1b060dc86ca8d03 0x11aa26bc4d708d1 0x2ac13446db8222 0x15ca39cc2bf0586)))) (q (q (q (w 0x21123aec88d0d4a 0x1a123b6c319063a 0x12e2342c8cb07e2 0xed42b547778cd6) (w 0x1df61c883228ef7 0x159c2b685510d81 0x201616c82f28d83 0x223c24b831d09ad)) (q (w 0x21c61b983ae9097 0x10cc22e814d0e75 0x1cea443c9d70cca 0x12449448ff82be) (w 0x24ce20588289253 0x221e42c888712fd 0xcca4c1c36d09ad 0x8040f1498b861a))) (q (q (w 0x266e1ae83b2931b 0x157a425c3731095 0x1044499469d8d3a 0x268e19a83a89267) (w 0x11b22a7c36f0a9d 0x119e1b9882908ce 0x201a410c8210975 0xa644c4480786e6)) (q (w 0x162c413897d0d6e 0x13f627e83b09313 0x1e1c22089890f25 0x269e1a783b09313) (w 0x24fa4d9c2210ab9 0xc9418749c1871a 0x12e41da83c50752 0x21642c9866913ae))))) (q (q (q (q (w 0xdcc3c8882d104e 0x15c400e87830f0a 0xcdc1bb88c2861f 0x17da1bbc3d50762) (w 0xdcc1bb83af079e 0xff408c846e86ef 0x271e22d8784938b 0x159a1b7c36f1025)) (q (w 0xc742294813871e 0x32c29a4453862e 0x1ace1c786b29393 0x9924e5c941075e) (w 0x204c1c049cd84f2 0x1ace35989409027 0x274e1d8834f0701 0x26ba4eac3db0761))) (q (q (w 0x26ca4d7c545104e 0xa6414e82f911b2 0x1a4c354833f0b5a 0x209c1f6828b0b2a) (w 0xc3c44383eb105a 0x1e4428689af0f1e 0x1e343aa877f0f12 0x17dc1ae89c6861f)) (q (w 0xfac2c0854f0a76 0x1dda145c28b009a 0xa2c4a088b1076a 0x11042ce878b009a) (w 0x12e41da89ca809b 0x1e2c02688270cd2 0x1104187801d0f06 0x1e0c48f804d8b3a)))) (q (q (q (w 0x11042ce830f003a 0x1b02145c7871312 0x1bfc07580e704fe 0xd3421a80bb0182) (w 0xa2c192834f06a2 0xf4c25d8669113e 0xc3c00e8783009a 0x1e1c4c4859d0882)) (q (w 0x3ae32a873a8177 0x2ec1d8834f0ada 0x743c1804d07a6 0x26242ce8441061e) (w 0xc5c1e989d30f0e 0x743c1830f009a 0x26243c384410b3a 0x2ee220897e809b))) (q (q (w 0x175c29689a11251 0x26d432d84170d16 0x743bf8789099e 0xa2e3c787910a8a) (w 0xdb427a850b0701 0xc3e1d883af064a 0x230c1a8c3390765 0x11b419e80ad022a)) (q (w 0x105e41483731096 0x1b6a2a7c3eb0db5 0x155439d458187fa 0x217c1f5846b01de) (w 0x17644eb84bf076a 0x1e0c41388590cd2 0x1e1c23b8785003a 0x1e1c220804d08e2))))))) (q (q (q (q (q (q (w 0x195628684f68bef 0xc8a360c6a90b4d 0xae44e647558726 0xcdc1d842b98156) (w 0x25f43db85b88eef 0x1adc2af82210b16 0x1e442a288270d26 0x119c3c784b7096a)) (q (w 0x13423b878508e2 0x743c187870bee 0xc8c1fd86da905b 0xebc1ba836d1186) (w 0x1e043c583b10672 0x11c4233882d051a 0x11dc3c284890e3a 0x743c18787009a))) (q (q (w 0x1adc4b243fb8f26 0x25f42a288270532 0x1e4420b878f0b16 0x12d4238801d0f06) (w 0x1c7423b87850bee 0x1e4c3c3804d0912 0x1b6e0b0873a882f 0x133c446893b061d)) (q (w 0xfec3c7878d0516 0x1214240847108ce 0x13423b87850f26 0xa2e00e87830f0e) (w 0x1b7414583db082d 0x17dc00e87830db6 0xc3e2ce828b8f0e 0x223414c88171219)))) (q (q (q (w 0x9c19180b701ca 0xdb446183370046 0x1e041d783b106ea 0x23fc37f84b50f16) (w 0x122438e828b0b02 0x13423884770f0a 0x743c187870bee 0xfee18787910f1a)) (q (w 0x18e40f686110461 0x157c4d0852f0a22 0x26d4349868b0ab6 0xfe4234835d104e) (w 0xf543c783230a8a 0x1e0436e8377079e 0x12dc3bf87890f16 0x16042fb84850902))) (q (q (w 0x1e0c244871d0516 0x1e1c23b8785003a 0x1e441fd804d08e2 0x1e343c385f70db6) (w 0x3ac0484231861e 0xec41ba88c30046 0x1b7411883db075e 0x11c414585810db6)) (q (w 0x122438e801d0f06 0x17dc02684770f0a 0xfc4219404d8f0e 0x8c61f8843081d7) (w 0xb02145c8410b59 0x48c263430f90c6 0x743c1804d0eda 0x252a1bbc7810f16))))) (q (q (q (q (w 0x743c1876d0246 0x126c42287810f16 0x8c21bbc04d06ee 0xf3e1d883251196) (w 0x1e0c3b681231291 0xa3c3c0878b003a 0xf56353849c851f 0x1db40918439079d)) (q (w 0x1e2c00e8783009a 0xaca1e7c7850f02 0xf5426143fb8c46 0x1e2c3b68123079e) (w 0x13400e87830f02 0x1a3c422437786ee 0x1343b681230922 0x1e043c5801d0f06))) (q (q (w 0x1db409184c706ee 0x1e2c00e8783009a 0xa3c3c943778f02 0x1322147c04d06ee) (w 0x1e043c5876d0246 0x743c1804d051e 0x16742508586803b 0xa3e2ed82b2809b)) (q (w 0x25aa1bbc22105e5 0x13fa1e7c3c90d3a 0x164c46c43d5837a 0x3ec22e44178b2a) (w 0x14460ee82c688cf 0x16f22c0c44d0b31 0x146446c45f7859e 0xf6c1d746118a2e)))) (q (q (q (w 0x3f408085ce8c47 0x3fc08185cc8d1f 0x126c24c83228207 0xb0c13c82c68d3b) (w 0x1b6e08b82c28d4f 0x77445685650435 0x1b7620584008acb 0x1bfe48b81a5043d)) (q (w 0x106a38ec029043d 0x2b4234441b8ae2 0x90410e473b88da 0x1db62a1877a8483) (w 0xec41d9838b06fd 0x1dfe13082be8ef7 0x150429e838f06f5 0x1e0e1ec84c68f03))) (q (q (w 0x91c3c2c2a305f1 0x1e2e15082f48f13 0x90c323478d85ba 0x1e3e13182c08c8f) (w 0xebc1d8838d1285 0x20b616e82f48f23 0x52a420c5070349 0xafa051c1470146)) (q (w 0x172055c2c30156 0x21160a18145040e 0x87a42fc3350645 0x6fc01d4887831e) (w 0x59c38b403b81c6 0xb9430f89349187 0xf4c1d448cb859e 0x10b621685728753)))))) (q (q (q (q (q (w 0x8d60c082351191 0x1df247fc0a902ed 0x1df6237846d081a 0x86a0f7c1ef11e1) (w 0x5cc10f491f847e 0x263429d492982ea 0xd2c3be49438a82 0x15ca1a5c3b3075e)) (q (w 0x9642bb477d899e 0x25962a1853e9297 0x15da300c6010b95 0x183c109457791ea) (w 0x263612c82909313 0x23c618184e111e1 0x1ffa402c2451009 0x70c4b249af8792))) (q (q (w 0x26ce238846c92cb 0x274a4e3c1970fc5 0xed44c843d387a6 0x94c16582ae9323) (w 0x126409149cb85c6 0x1e424e6c4c50992 0x22e23c8c6810822 0x133c2ba49d3869e)) (q (w 0x14f41c7854093b3 0x1ac03b86d6871f 0x1d0c03386e493b7 0xf0c2b046e593b6) (w 0x277603b874693b7 0x1c924efc0cb0865 0x27863cc874301e6 0x14f24f1c4890975)))) (q (q (q (w 0x24842e045518aa2 0x72c2e686049243 0x181611e86f48397 0x1fd400680070c69) (w 0x8dc119800693cb 0x8dc11986c493cf 0x1c0ba821893d3 0x1c0b9818d001a)) (q (w 0x1c3ad49eb801a 0x8624f6c7a1001a 0x27aa0b9c17502e6 0xba442b49eb831a) (w 0x27c63a5800693df 0x27c4463818d02e5 0x1d2c008417385d6 0xa8447582eb02e6))) (q (q (w 0xba436541738546 0xa840b982f705b2 0x231e4f781738546 0xbdc4f7c1fd0435) (w 0x27b600889ec93e3 0x231c17187a113e2 0x5ce15182a102e6 0x279c00680110c55)) (q (w 0xa8411982eb0e96 0x5ce29181730546 0x18aa463c01113d5 0x443a58007001a) (w 0xe4c47349eb8e96 0x8724f9c5690ada 0x16aa4fac1b9036a 0x245416148219042))))) (q (q (q (q (w 0x27e613e82be93ef 0x27ee0dc81b50431 0x27da4fec40d0801 0x9dc4fc49f783a2) (w 0x27fe035879893f3 0x28063ce84790e3d 0xe92501c67909a5 0xe540a54a0586c2)) (q (w 0xdf2503c49b098e 0xea4b9c46f12e6 0xba43c3403b86b6 0x11dc24487269413) (w 0x28362c586f49417 0x1272507c269058d 0x3aa508c4c512b2 0xe5402f481f903e))) (q (q (w 0xbd21cac08b0122 0x67410e4a1385ae 0x28560d0821e833b 0xbe250bc19d13d5) (w 0x284c4f54a1982e6 0x5cc50c82370466 0x284e17585230df2 0x17250cc2eb13d5)) (q (w 0xe660a081450732 0x15023c0c1dd0f01 0xc6424e4a1b83ba 0x150c456449d862e) (w 0x1a665058698915b 0x1d1a24ec49d12c1 0xbac3a84a0b85d6 0x6d410e8522943b)))) (q (q (q (w 0xb6416b8a1905f2 0x16742504a1f85ee 0x2ac2c381dd0943 0x2886009878f015a) (w 0xe66005810f0731 0x16dc1ae88ad0e9d 0x1d1423f845f00ca 0x1aa444280ef0232)) (q (w 0x251447486ab1156 0x1d4c2c583990e2e 0xa64140827f1442 0x97c16b8233047a) (w 0x1aae2a2874e8733 0x284c2df839905e9 0x286416b823f143a 0x148c50f8233046e))) (q (q (w 0x7744f9439985d6 0xebc3a148858432 0x157c1ae83b50786 0x1afc34485d70a5e) (w 0x118c4fe46898d6e 0x1d4c25086bf8b0e 0x1d3c3a0847100ca 0x11340b483ce8943)) (q (w 0xac19c83e8879f 0x21ac067895b0e9a 0x131c4b084390076 0x35447484a1098a) (w 0x1d1c14082770532 0x8542df8a13079e 0x1d041cc81750d12 0x1d3c2a281c303b6)))))))) (q (q (q (q (q (q (q (w 0x8dc50c82d705ea 0x1b5c11f8a1d0466 0xbac1108523047a 0xb5c17a8277057e) (w 0x148c11982371432 0xec43082be8077 0x82c15382f504ee 0x8dc50c82d705d6)) (q (w 0x5d201dc5230466 0x1d040e881db142e 0xec17b82d70436 0xee291839905d6) (w 0x3561ef83e30645 0x1b421ccc1d50aa1 0x7d40d782730712 0x15742dc85b70ab6))) (q (q (w 0xf7e1df84bc879f 0xa32250c50d0ab9 0x154618c831112ae 0x13d2344c36108bd) (w 0x1514325442d885a 0x1b461ac84fe8c97 0x1d12435c1c90a59 0x111c3b848ad88ee)) (q (w 0xbc016883a8ee3 0x133c41f865a805b 0x20ee2238700805f 0x1c2241fc35509fd) (w 0x1be24fec441088e 0xc741f4444d889a 0x110c3f44a138632 0x70c10b4a178e2a)))) (q (q (q (w 0x28761ab8038842f 0x21f20eac1d50435 0x27aa50fc317131e 0x1b92510c249048a) (w 0x1d4a511c3d707ce 0x6dc10e4a258b3a 0xf4a513c1bd036f 0xdfc40443d3862e)) (q (w 0x55c4ba437f862e 0x181e303864292eb 0xe2514c493108d 0x2d40764039803e) (w 0x136e18584da9457 0x21022a9c4ed0aa5 0xc1c4e048418052 0x143e255850e9383))) (q (q (w 0x277a362c0110d89 0x129c07549df895e 0x103e254840e81d7 0x1a7a255c4ab1301) (w 0x5c4478469f8952 0x25de44b897691e3 0x72a342c4a90d09 0x12b44d841cb82da)) (q (w 0x236627288d89303 0x105a308c4e30c21 0x225c1c3441789ca 0x33c00280d0870f) (w 0x14f4029837a819f 0x63436240d18a76 0x8c6253823086f7 0x8d21efc4a307bd))))) (q (q (q (q (w 0x128c35c42358312 0x1ae625486ce894f 0x1ee2e485e100f5 0x4722f0c7a113d9) (w 0x16ea362c003000a 0x11c423546cf882e 0x27b626784f69363 0x79a516c3730695)) (q (w 0x14de29b80530402 0x86a517c31711cd 0xcac27c4a3183ce 0x28d60c7821c9467) (w 0x86c0c482011191 0x13ac2768568946f 0x148651785209473 0xdfe3bd837f1171))) (q (q (w 0x197a517c0530b89 0xfa4261465f88e2 0x130e18c831d081a 0x14f429d805303c5) (w 0x28ee1ae83aa83c7 0x202251ec2cf0c49 0xe3c2824a3f86e6 0x44494438f8a7a)) (q (w 0x6344f38505801a 0x1f42520c233046e 0x243a521c7e901d6 0xec39e4a45847e) (w 0x29261758a4785c6 0x292e16c82d7118d 0x15ca49bc6e5126d 0x162c3fa457387e2)))) (q (q (q (w 0x442c589e4949b 0x8cc4754a4d949a 0x293e0ee853c91d7 0x1c006801102f1) (w 0x162c3ff4a5189d2 0x1cd423f87dc94a7 0xb0c028811e94ab 0x14342d440ab8156)) (q (w 0x296601483b094af 0xb6416b824713d5 0x1b5c52dc2f505f2 0xde4366416782ce) (w 0x297616c89ea8d9b 0x14f252fc44701d5 0x1b5a530c38f040a 0x14844f9422b8456))) (q (q (w 0x26c61f589b08a43 0x1892531c053075d 0x21d431249b99372 0xa8c37c48758976) (w 0xb6c38b816502ce 0x59e16c82d713d6 0x2ea532c32b0e85 0x12242fd8a4702ce)) (q (w 0x2ee16d87170e8e 0xbe426281bb0141 0x184422285a682cf 0x30447d4a6791b2) (w 0xa4a47dc29f088e 0xec43824a6984b2 0x222c4b44a6b895a 0x29be26485fa94db)))))) (q (q (q (q (q (w 0xc8c537834d14d5 0x1244381870d091e 0x1c3453689690bf6 0x1c124b4c5fb0e06) (w 0x1bf2256c969095a 0x1c386800d0022 0x1c33346fd8e1a 0x25a63f78011001a)) (q (w 0x29ae008800702e9 0x4400680070ec1 0x65c3e44a6d8f8e 0x215e42b801c94df) (w 0x1712538c0f30e4d 0x27fc36f4a738006 0x29c60828a7093ff 0x1f3a10bc18f042d))) (q (q (w 0x1da253ac6f500d6 0x29de0068011000e 0x52c0a2804b00b9 0x2636171898c8097) (w 0x1c5a518c0031461 0x1c7a53cc0fb020a 0x57c3744a7b81ea 0x3400a4a7d82ba)) (q (w 0x29de3f08a7694ff 0x3400880070c65 0x444f246338fda 0x26264c485c08fdb) (w 0x196a4f2c3db0ad9 0x32c14a4a8185c6 0x84c02081ee9507 0x7be07989748083)))) (q (q (q (w 0x1f0a331c2e30cc5 0x77448b4a858766 0x2a2603b87c2950f 0x1f0a015c3250055) (w 0x95c14b49dd93ba 0x2a36530821a9517 0x252a521c9d71485 0x1514435494b87e2)) (q (w 0x2a4611e82f6951f 0x1d5a549c24305ed 0xfec22f43c38786 0x2a560d0850887f7) (w 0x76254bc4810bd5 0x7fc0f341d9878a 0x2a6642e84f8878b 0x2a6e24284810c71))) (q (q (w 0x26aa1bcc3790a81 0x121454b49ab8896 0x2a7633b84d2952f 0x2a7e14e829b0ba1) (w 0x16e2550c35d0a1d 0x22d22d1c55d0b46 0x1a3429648b5822e 0x2a9623b84bc9547)) (q (w 0x1a8a553c3730e75 0x14e42374aa98342 0x170a237c3fd0b0e 0xdcc4e74aab8202) (w 0x2abe1718826955b 0x2a02299c5f50a65 0x17022fac5451546 0x142c470428f851e))))) (q (q (q (q (w 0x22441b9888091c3 0x2ace1ec84c89563 0x1324262849901a9 0x1ac6358898f156b) (w 0x117a55bc0290ef5 0x872294c5bd0a52 0x9fc0254ab9833e 0x2af61e587749577)) (q (w 0x86255fc98f1259 0x12444c14ac1831e 0x7f45604983863a 0x2a961e48aa49583) (w 0x170a1c9c39310e1 0xf2c4c74ac38192 0x39401085d2958b 0x8613e828301d2))) (q (q (w 0x1314263844f01a9 0x2b1e12c86628ba7 0x2792564c9f505f1 0xe5c1914acb8a16) (w 0x2b2a467c56b119e 0x9344f24acb849a 0xa740c88290959b 0x2b460a98296959f)) (q (w 0x172c555c0fd1555 0x2b4416681950322 0x187415a82af1396 0x2b4e17185c10bb6) (w 0x2482561c0c31585 0x13ea490c2e30392 0x134256ac01b09aa 0x15d256bc5cb0bf2)))) (q (q (q (w 0x19dc0bd84d10b1e 0x1cc03685cc8b1f 0x2b6e1f384c695b3 0x5ea467c411119d) (w 0x2b435f4add95b2 0x13c1a546bf8b0e 0x274c4b64adf8a82 0x2b8e0e482ae95c3)) (q (w 0xf9628e83e50ad9 0x246a28ec493098d 0x2674297491b86c2 0x2b961f888f8933b) (w 0xc9a12ec61304b9 0x147c4f2432783b6 0x17242f2810c8a3f 0x17961f589de821b))) (q (q (w 0x10da309c0690f85 0x7217ec2fd0602 0x8840c7820f043a 0x5bc04d825c841f) (w 0x279623b85ba84bb 0x240a573c0770f95 0x19c3794ae98656 0x2bb603386d495d7)) (q (w 0x40a4b8c0f512e1 0x11dc424410380e6 0x32c06086f89093 0x2bc603b870495df) (w 0x29aa579c0770ea5 0x1bd2535c18d001a 0x3408f4af580ce 0x11e44b84af78022))))))) (q (q (q (q (q (q (w 0x1fb63fa87ec92e3 0x20c257cc07714d9 0x1dc3a84afb877e 0x2bfe23b86e695fb) (w 0x2c061bd8a6b058d 0x120e24384830c71 0x121e3cc80770e79 0x2c0e03b89e11349)) (q (w 0x1e62582c0670dbd 0x138c2d34b0780ee 0xe0c22f4b0989ce 0x11d44da882f1162) (w 0xc002811e9617 0x46c08c8760823f 0x1c0088a7e961b 0x2c3e183894294ff))) (q (q (w 0x2c4624a80b70285 0x392125c24b0a3d 0x65c519451f806a 0x104420c80e69467) (w 0x2c5619584fa9627 0x1f3258bc2610581 0x193a58cc7cb0a8a 0x2c6e00680070022)) (q (w 0x3400380110c75 0x9641f885788c77 0x15a410489f2963b 0x2c8623b87d8963f) (w 0x2c3e185800f161d 0x29aa591c3ef11dd 0x56c38f4b2583f6 0x2ca60cb89ec964f)))) (q (q (q (w 0x2cae3e080770e89 0x2cb60ad81610da9 0x1d4257ecafd0f99 0x3cc172422b8456) (w 0x2cbe0b086de85cb 0x1b5a316c62d11c9 0x78a461cb2d1186 0x56439441e389da)) (q (w 0x2cce16c8a929663 0x1d92575caeb0ea1 0x2cd6008800d000e 0x2cde0af815b0ded) (w 0x2cdc37c81650e2d 0x18ee3f8863a82cb 0x2cd2581c2e91605 0x1bb453f4b358faa))) (q (q (w 0x2ce62448724966f 0x2cee121824d0c75 0x2cf60b081690df1 0x2cf436b815f0da5) (w 0x2cfe12182f0967b 0x2cd25a0c2dd0fd9 0x2caa5a1c2df05ba 0x1b7a595c4870a6a)) (q (w 0x55403386e7020a 0x1f3c1e086f4968b 0x2d26286828a968f 0x29fa500ca010f35) (w 0x58459686ed0f1a 0x2cb601a891c94ff 0x250a485c50d1215 0x294c4ec4b4b86e6))))) (q (q (q (q (w 0x2c6a4ecc7ff0ff6 0x14d43934b4d848e 0x15144dd4b4f932e 0x75c089895c96a3) (w 0x2d560ba854096a7 0x135a58dc72d1635 0xdc618e8371092e 0x2d3259fc2d9167d)) (q (w 0xbd417c82d705b2 0x1cca5a6c9bf0e5a 0x1f6a5abc6d50792 0xb7c4074b59926a) (w 0x2cee1238b3a901f 0xaca158c2e30561 0xb8c15742b385c6 0x1aee17186ba855f))) (q (q (w 0x28122a8c31b0aa1 0xbac4ba4a058952 0x287e1888a1e92eb 0x7ba0b3c2a302cd) (w 0x128c4d541ef85d6 0x26ae24f8aa48947 0x2322010c1830041 0x102c26141839472)) (q (w 0xfee17183fa8987 0xad2299c4e50a65 0x5bc4a842b585c6 0x254624f89709193) (w 0x207a147c2e3051d 0xbb4568481f893e 0x287e18d8a1e92e3 0x29a2541c2eb1505)))) (q (q (q (w 0xba45674a6985c6 0x20ae175882a954b 0x2b8a254c4a90d11 0x28e4467468985c6) (w 0x127e24f8848919f 0xdc2424c15b12a1 0x27643fb43718c06 0x27660fd81e492a3)) (q (w 0x1f5c373890b0fb5 0x2b462a287e4959f 0x2c12532ca650e99 0x2fc4cb4ae381e6) (w 0x132432c8454960b 0x2d6e4ad83e908ab 0x1d14373815d0e0d 0x2d7e0ae86d496bb))) (q (q (w 0x1cca4ccc9990df1 0x1fb25b0c75102ae 0x1b6a5b1c2d905ae 0x263c26446db85b6) (w 0x123c24880d516cb 0xb741784b678ba6 0x26640ab8b5e96d3 0x131422788a496bf)) (q (w 0x25264a4845496d7 0x10d4075832b0fad 0x25264a484c896db 0x1e725b7c209071d) (w 0x1a43e44b718882 0xb643654b738dde 0x60a365c85705ae 0x2cc43a345218a42)))))) (q (q (q (q (q (w 0x1892598c8c30dd2 0x55c3a64b758592 0x28740764b778e5e 0x2c143a64a1d8992) (w 0x2c163d1870f0e5e 0x1c4a453c2df114d 0x55c3944b6196c2 0x164c24585b696f3)) (q (w 0x75611981d48917 0x1cd21e7c8d9079d 0x1ff25bdc71502ae 0xb9639a87a905ca) (w 0x1b5a51ec47f1479 0x2d7c4cc871702c6 0x2c6c0ab89ea9333 0x2d7e4cc82430dfa))) (q (q (w 0x2df616481c3055d 0x1f9a5bfc44114ed 0x184c3744b818882 0x2e0e03486de8c27) (w 0x1a8a5c2c23705f1 0x29c43a24b87831e 0x265c3974b8994f2 0x5844b54b8b8e9a)) (q (w 0x2e3612382f092d7 0x2a325c7c175071d 0x17c43e04b9183ba 0x77c1bc4b938f32) (w 0x5bc0b8857886f3 0x2d5644b8b54972b 0x2e5e3a784a90e85 0x48a591c3f51645)))) (q (q (q (w 0x12bc3a74b9987f2 0x107c212842c9737 0x109619c8908883f 0x78a216c06b0f8d) (w 0x320f1c4e90312 0x18aa0e9ca4103a6 0x12bc3a64b9d895e 0x2e862578750973f)) (q (w 0x1aa421588df0ef9 0x162c20f8823106a 0x12bc2868753118a 0x13ac409441f9736) (w 0x13ac35a442b8d66 0x13b42b346b38702 0x131c2fd456789d6 0x8ae257822a8d6b))) (q (q (w 0x1d4a3bec4af0e79 0x109c37c4813895e 0x109e3be84af0ea6 0x205c2dc89930b55) (w 0x1a5634a86971156 0x8ac2858a95116d 0x2e842a289390ab6 0x1a5e2c588128457)) (q (w 0x2e842a286950455 0x107c5cf422b8872 0x109c4898b9d0456 0x102c45e8469074e) (w 0xf2c1ec83b5131e 0x22ec09183d71742 0x225c44885fb0d6a 0x13145cd84db0d2e))))) (q (q (q (q (w 0x24cc262422b8bf6 0x17ec35a88bb0246 0x22041158891112e 0xe9e25786f88457) (w 0xe9a20fc3af1121 0x16745cf88d5053e 0xf5c1e58ba1131e 0x17ec21c86b5076a)) (q (w 0x22ec448822b112e 0xe9e2fd84c51736 0x2ac44148b99083d 0x225c1d388911176) (w 0x8ae440822b0bf6 0x17ec24984af0e2d 0x22ec49543a78456 0x17ec44888bf0456))) (q (q (w 0x16ac14f84ac883f 0x24b42fd8439131e 0x15142db86bd102e 0x25b45cd85511742) (w 0x11c42cf8697066a 0x22ec19188911116 0x17ec115848f0922 0x2bbc1494427917e)) (q (w 0x263c256429384a2 0x17ec248829f083e 0x107e45d88bf0456 0x224419b88fd1739) (w 0x123c24888bb0646 0xcde45f85fb0456 0xcdc2fb89c50ef9 0x109c1d3822b08e2)))) (q (q (q (w 0x2afc1498586895b 0x187440b85a90b12 0x12442df86c30d7a 0x17ec45d88bf1122) (w 0xa4e20f84270456 0x22ec19183d31121 0x17ec115848f0922 0x1e3c3be441f917e)) (q (w 0x12b42fb82c908ca 0xcdc1fe8293126a 0x143433883a708e2 0x1514213859d173e) (w 0x8ac5cd841f1742 0x8ac45d888b0762 0x21c42fd8891117e 0x224445f822b1116))) (q (q (w 0x1502115c5fb1176 0x8ac44042938156 0x1f64465879a8457 0xc741fc8976866f) (w 0x107e49e84c6874f 0x2e3a213c4470e09 0xbe20bec17902fa 0x2c40164465836a)) (q (w 0x1bfa016c0d701b2 0xe2c1be40b183b6 0xbdc46d88e481af 0x24f41d340d985f2) (w 0xc0e18186ae86fb 0x1f62256c22b104d 0xa7c38844af96b2 0x17c403486e68b7f)))))))))) (q (q (q (q (w 0x1ae43a745fb8456 0x2e4a34ac7450e86 0x1d1a2fdc22b0bf6 0x1a5e59e870914fa) (w 0x8ac07d82cf07f5 0x21f434e43fb86c2 0xe441cb89408d5f 0xe5e1f184c88723)) (q (w 0x1ad614e81930529 0x12a649a88890951 0x1d4235cc22b155d 0x8ac41746ab8d56) (w 0x1b0e56887e68d7b 0x1f6a3bec5451235 0x2e12409c7c1077e 0x229c52888238546))) (q (q (w 0x226c0aa48278f1a 0xefc3a8482f8456 0x195c3a648358e86 0x222653c82b09103) (w 0x1d0a448c9ff10ad 0x201244dc7250956 0x65c37748058532 0x22461158890916f)) (q (w 0x22ee13081d106f5 0xb02187c327061d 0x23b245dc2c31176 0x1c28248bd90c6) (w 0x22fe51384fe8a0b 0x218c0878175057d 0x5d2187c327061e 0x8ac446432783b6)))) (q (q (w 0x18de1158636911b 0x187e51e861f0d75 0x55235dc22b1041 0x8ac21841558456) (w 0x12fe11584be8863 0x117a25dc22b0975 0x8ac22e445f8456 0x116e115845a88bb)) (w 0x12e225ec22b0979 0x4b98456 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,95663820357678),(16,6973684503214254375056),(18,126455582638231),(21,747680010643497031),(22,209530010094338696736556621852831749666599765115322385),(23,34760565381074805980643366),(27,7822338328240803946633),(28,900812294585450633),(29,1531967),(32,27586958531725566733702461551460960173513735553030),(37,66498447197157976588845200),(38,9003105611336667119794),(50,1711431087903563868),(61,193138595101796551330933850118),(68,8117508747569197695121),(80,995414277253963912),(81,990895282651816076),(85,8043694750228364476572),(88,1035930730377601158),(93,123157987418142),(103,1245335),(104,8707921672962785788108),(106,8412728724089973784721),(107,1053957225595887754),(108,102266393821336),(117,1540294300586934294),(129,122407096840666035289055259),(134,1825580289944514897476308764278790),(143,119857237680263),(144,119859250954395),(145,8412728724089973891266),(164,71032804631083553853604034),(170,10551816850933027127318),(178,85772108308513),(179,123709555024025),(185,12416393279),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,8855495607955443761286),(191,873797843311214726),(193,1085497268004847784),(198,107214464712872),(205,10847144907794660253702),(206,96768768680071),(209,95668787273862),(210,126455112851590),(212,129205167038618),(217,96218408771723),(219,128104917229737),(229,163425616307353245215308726278),(230,10994736874783114616842),(231,10994736881380184383498),(233,1026919682832400523),(234,15772016813),(236,1657386792259428429),(240,1058449279075721355),(241,129207985717422),(242,1053937981860438154),(243,1053944578930204810),(244,1053944579064422538),(247,10551960980964509982745),(263,51681207656487),(267,96768767647783),(277,95),(280,1540294300586934342),(282,1085497268004839597),(288,132502896558225),(293,1085494517682217105),(295,1080965077316993168),(302,282270278373146871828672757766),(306,102266662445202),(307,133053390684339),(308,133052988022930),(309,133053390676114),(322,16443482301),(325,468426044199125048),(326,1085496168560591049),(327,423371354281426970),(329,71032730812568866141847708),(343,1414163272303001642),(344,1414163272303001626),(345,1414163272302936090),(346,423370803921633306),(348,12685041819),(370,777499493317219479498038566943),(371,2213875024314985848857),(381,133053592002706),(382,188022797131798),(385,32040297801453765893636102),(388,133055135768722),(391,73449401725068867697614982),(403,7158178969948368552070),(409,12027736546106405347334),(411,4746623645330839295625074697281562),(413,113263121064070),(414,16242229475),(421,8412701699742960730266),(424,127007486197895),(431,2028466290842674116885172300431366),(434,222108463186019),(435,12175256455500821782538),(436,12175328513094859710474),(437,3724368744495445259213762556098501381221564482),(439,129206509478033),(440,1090000317608321229),(443,12617973809),(444,1058470171944280203),(445,1026919683100868776),(446,4929204958542815210260297317679298),(447,8634112174271025463430),(448,1085496168627699916),(451,73148646153823889913397452),(455,1080993118353195178),(456,8892366596801457397960),(457,1067482319001608397),(458,6494028618853308776584),(459,123709555286161),(460,1085496717980590253),(467,8966171583096624423118),(468,1085481323207401670),(470,114363102478407),(476,1058469622188753101),(478,1288079523354763293),(481,34156102430726847872761873),(482,1053944578862850186),(487,284383374390356128959444418741978210379772631227629602),(489,132506856317129),(490,131957033337009),(494,8412710713539151020189),(495,12987016787981905813536),(498,1085494517279621265),(507,12470512453668838203410),(509,32342160285471893740666909),(511,133055538430163),(512,119860996235410),(513,15637995687),(519,12322906983029065515087),(523,35365249678820507950317602),(525,124807925784691),(526,1950092726867640342),(527,8412728727938197422274),(530,1058472920723611783),(531,113259898937422),(533,8892384612298606076104),(534,125907906191377),(536,188022394601542),(550,83569393999902),(553,15034163405),(554,123709018407064),(557,1558296054712647754),(558,1558296054712647706),(559,1558296054712582170),(562,11812544679),(563,104575551798932480008347677),(567,604188190085763263703031169171),(577,123314123386407213708361757),(579,113262180384815),(581,208914457731101),(587,1080993118353596618),(590,123709689503900),(591,522470889196339260),(592,1657386792527913008),(593,1585320400450560032),(594,13892198475),(595,4169401060405654708286),(596,34156102421726246828736538),(597,1558295504352436253),(598,3383358),(599,114856808354507317928738876),(604,1585320401323098192),(605,1585320401323098144),(606,1585320401323032608),(607,1585320401054597152),(609,8855450582408893153424),(616,194620672491619),(617,194621209362531),(618,194621209395299),(619,1089992070801293514),(620,16443654356),(621,16242262243),(622,16443408564),(638,128108608487631),(639,131957033337000),(642,8412589094907057373352),(647,12765561280205473407007),(648,1058448728716075162),(653,113652309221987349571502152),(654,123709756670109),(655,6789163011584847675537),(656,8892384612296458338472),(657,1425471),(660,7708172336237054321208571025776666),(665,277331515939561726010775109666),(666,10551947470165694996502),(667,130305752514731),(678,1558298803491651610),(679,990912325082046547),(680,1085496168560730313),(681,130307833176236),(682,157232310509594),(690,8892389104352958570671),(691,16175112400),(697,1666395641519816795),(699,1878064824006098994),(701,262466865186225991416331452422),(704,436899195795013657),(705,8302030241399372595339),(710,846853145309238580850943754310),(711,67133518563449852033142546417290903586),(716,436899197540089888),(717,247615513981974117185715519494),(721,114861530175994157374840880),(735,128653061865529),(736,28991799358),(737,14351864145614343323654),(738,126457730384006),(739,14499438098204019736582),(740,14647012050793696149510),(741,14315123789751604543522),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,8412728728487013326993),(746,3449143),(747,3481969),(748,3514655),(749,3547451),(750,1630414672786972770),(752,837768498281513018),(753,3514649),(754,188030649040927),(755,3318043),(756,3416349),(757,14942313105852063088706),(758,2842911),(759,14315123807345938333762),(760,28413114347620815381717014),(761,14499591230488700059682),(762,4169446099700865785898),(763,1711427238203187229),(764,3187043),(765,4422075381112613282722858831962134),(768,11031603344631304355874),(769,1085496717980950733),(770,1089968428347703312),(771,2711851),(773,3481903),(775,3547439),(776,34156176267245487659581474),(777,1008919575893114911),(778,3088695),(780,2548015),(781,3187015),(782,3547447),(783,517963988886503453),(784,3416379),(785,132505044336785),(786,208914927550524),(787,16174743697),(788,3350845),(789,80273610948638),(790,62871116326991826624151697),(791,1090000317541212365),(792,3219795),(793,1035926881885814886),(794,1089951383434608754),(795,414381199000584218),(796,15052993570294320398402),(797,1080962878159519856),(799,32644576221327636767703069),(802,114861530189507708257435693),(803,11611119761),(804,206720602112104),(805,4169446102999400841278),(806,3187027),(807,702641815480746012),(810,1612350795918622758),(811,1612350795918622790),(812,15101239504),(813,28454928446),(815,15100256337),(816,8670983144970466771151),(817,423371354281492506),(818,3514715),(819,1053922586415644778),(823,125903880405126),(824,15705358563),(826,5906153503),(829,1540153),(830,132506923425997),(831,120960977551443),(832,1026942225639678146),(834,4243215057748501323838),(836,11585037196439035723823),(837,3416427),(838,3481963),(839,123615100291544634567647238),(840,1824012830639751234),(842,70730204155664050361450526),(843,123155504037921),(844,123159933321309),(845,15101296729),(846,8412728729037172129949),(847,12765628834200219279389),(848,1396149971895656470),(849,1053944579131490442),(850,3449203),(851,102816485294234),(853,131957099700254),(854,1657386792460812368),(855,72846193360510446021918877),(856,8412728714190879137937),(857,8892384612298606084296),(858,1396172513494769686),(860,3383355),(861,4280081524847911829536),(862,436899746759032864),(863,9003105606939358675099),(864,226507180802136),(865,1080992568462647392),(866,102265051635847),(867,102816283861146),(868,12507189738243388162054),(869,851275998359699502),(870,1058466323049701515),(871,7707595456783136366745751340253218),(872,131957033476264),(877,120409073991837),(878,119861331779730),(882,13825605679),(894,810742502202212376),(895,126455582638214),(909,1053937981860438171),(910,109413152407687),(924,1089974476467503274),(925,120960977551507),(938,8744783628215627874498),(939,4169446097500903030832),(941,837749804301860922),(942,4280162592940142247998),(944,927821796849270862),(946,981864992377716826),(948,1008886590141939808),(950,132502963200081),(952,63777983315993),(954,120410483581133),(955,114363102470279),(957,1053962173465280650),(958,109411956121219791879364655),(959,1094478076094881962),(960,71032730812578761746538634),(961,123709823770769),(962,11812544665),(964,11342651537),(965,12617949337),(966,12147990681),(967,1094478076094660755),(968,1026942225639661762),(982,707150362641645626),(987,11811659833),(989,120960976576539),(1014,1089970077414260850),(1024,8264925050529462878257),(1025,990912328639324365),(1026,132503701921849),(1027,129207314800721),(1028,13893189833),(1029,1035907085977903135),(1030,3383655),(1031,16174653597),(1032,1035951067181686880),(1033,8855419053355559501905),(1034,103366643826715),(1035,3449209),(1036,1441853),(1037,8412728721890615034050),(1038,8264979067335235330075),(1039,34760196396652087828807702),(1041,11745435801),(1042,8486484160886587252763),(1043,124806315090073),(1044,1058466873409683663),(1045,170428060811295),(1046,12349513885),(1047,18740416410517387784437782),(1048,3579091737048506679328),(1049,12617908281),(1050,1080977166776803358),(1051,8855473062466563088465),(1052,1080943081916342302),(1053,102264782659642),(1054,3481959),(1055,131957033410728),(1056,13356040359),(1057,4280153588489666625598),(1058,66498447057536491931697290),(1059,8412728728488691384474),(1060,29319808829427026774695958),(1061,8929305124793776562383),(1062,8412670175645416308881),(1063,3547423),(1064,129205167055014),(1065,11142297325370270408746),(1066,13893156945),(1067,102266259095598),(1068,28723363902),(1069,423372453591793686),(1070,13960339527),(1071,69823878752919380542677186),(1072,1058439924568932382),(1073,8965991420966902775942),(1074,123708951281809),(1075,208914457518133),(1076,1035942277397676171),(1077,13355929156955920621615),(1078,132506923163821),(1079,579425459663903088503338655944),(1080,129207314809039),(1081,1657425825526284368),(1082,34760196405659836839591968),(1083,132506252411087),(1084,3514721),(1085,3481935),(1086,132506252411081),(1087,3514703),(1088,13208904646819318382622),(1089,1441849),(1090,72846340763301508094984358),(1091,11745443879),(1092,11585257889863274291250),(1093,68917073748282960456048834),(1094,3440702),(1095,8855495625552529318092),(1096,927843789497827386),(1097,107214867234971),(1098,64080595611984007657504902),(1099,14765744323),(1100,2810167),(1101,12766074726298262585422),(1102,3449175),(1103,3383639),(1104,12616933425),(1105,10403111046),(1106,8892357587952868163778),(1107,11745468573),(1108,2271889873848535090615370251567138),(1109,3416445),(1110,119853277749278),(1111,132503769120943),(1112,3416411),(1113,2842967),(1114,8670960626971927077021),(1115,1035907082286850064),(1116,126457260597382),(1117,73450656103665879947215002),(1118,601709588411321238805166506118),(1119,131957033337007),(1120,1612350795918393382),(1121,85771571437601),(1123,8412526042313250930856),(1124,247607957310045204831870730246),(1126,15369765081),(1127,8892326058356624605360),(1128,129206173802669),(1129,129207314800711),(1131,127007553347719),(1132,279807395206457740615961870370),(1133,12416557208),(1134,11745411121),(1136,132502963200105),(1137,1035947767102824487),(1138,851282596570955932),(1139,130307833036972),(1140,102816753819802),(1141,12550791341),(1142,8633918497494601515146),(1143,2028448957264014187361744988487686),(1144,29922832695026112912244742),(1145,206715971444761),(1146,3416435),(1147,1507389),(1148,203417369329714),(1149,57178765705241),(1151,873796744135131270),(1152,986403778591932555),(1153,1612345298024710191),(1154,1711431637323751453),(1155,129207784136843),(1156,129207314800838),(1157,13577312601639481630737),(1158,1693415589211209784),(1159,129205167063215),(1160,123154966773807),(1162,12685009069),(1163,11745444009),(1164,873778601320824878),(1166,92918464479368),(1167,16174669994),(1168,3948026603128125538351),(1169,16174776465),(1170,14698438810),(1171,1855545175863656528),(1172,873794544776331398),(1174,8412728727938734350530),(1175,1085491220020134095),(1176,1058466323049865370),(1177,1058466323519676623),(1178,1711429987989159996),(1179,13825851536),(1181,3449191),(1182,8412728729038447247554),(1183,8412710712439907877058),(1184,8892393619499203035336),(1185,8670987639222433071242),(1186,206715971108889),(1187,1914089222441615402),(1188,123709018464408),(1189,1666395641519759419),(1190,1695939),(1191,1482928),(1192,111834567619477442948628530),(1193,8154442781860312883387),(1194,12617941144),(1195,8892357587952331268290),(1196,15101264077),(1197,15101173912),(1198,102815948423322),(1199,1507501),(1200,15101296841),(1201,990912329109119178),(1202,129206173147179),(1203,16174768301),(1204,1053941280395296874),(1205,106389641527148872540086289),(1206,1058466322915647686),(1207,11745443985),(1208,11437206531522364170267),(1209,8634062630277010899082),(1210,10551960965571212951577),(1212,123709823754385),(1213,522469239727571000),(1214,517965640100200504),(1215,3579091739248066805792),(1216,188022394576903),(1217,1089994819580321997),(1218,132506990739625),(1219,103366642786331),(1220,3468267135425726201894),(1221,12027736546106740891654),(1222,1396179110363332646),(1223,8412728726838417309849),(1224,132502963167313),(1225,499769),(1226,8892384613399460028624),(1227,86441664356061815668711446),(1228,85772108693537),(1229,13893156939),(1230,13356379571894910541866),(1231,13873608931871713525801),(1232,13577312604388663763017),(1233,1040445877025063113),(1234,3468267126628559306774),(1235,128107064975561),(1236,13577312604388730871887),(1237,12987016787981838319633),(1238,12349415569),(1239,8929305058264664907793),(1240,120406858768467),(1241,120410080493661),(1242,27918057534),(1243,3579091737047298474013),(1244,517965640368635964),(1245,522476936711864382),(1246,12322848430735546228806),(1247,12550865053),(1248,1026942225639629000),(1249,67963555842068352477073370509482319890),(1250,1094495119531794579),(1251,1035951066040360999),(1252,1288079525166710815),(1253,172627285418026),(1254,8412728726288862822557),(1255,132506252337354),(1256,51681207664665),(1257,128108541304966),(1258,132505044304017),(1259,3514711),(1260,1053939631262097546),(1261,13577312602188029493265),(1262,123159127523375),(1263,188022394601503),(1264,927843788289327131),(1265,12986944728738331623453),(1266,1711431636585504828),(1267,1026919682966675591),(1268,68915929865480813361356946),(1269,98967590600734),(1270,13208386729564038815782),(1271,103915661418669),(1272,11812593837),(1273,1085496168627437740),(1274,12416573609),(1275,102816082665626),(1276,102816753819818),(1277,101716571013289),(1278,15033630809),(1280,8265123232005697019962),(1281,224308023312483),(1282,12322906976431257542726),(1283,1013422628717961364),(1284,123156980039743),(1285,15033172031),(1286,133050571595792),(1287,8929066403773197533330),(1288,1013429777423040668),(1289,1080981022584717456),(1290,127005338452103),(1291,1089994265327452249),(1292,98967590600767),(1293,1058470170803527855),(1294,557138306461838821665126088838),(1295,132506252288153),(1296,132503232192542),(1297,132506252353583),(1298,15503081502),(1299,15637799081),(1300,8412728727937257545882),(1301,7969822201690302128264),(1302,8670996655768946098330),(1303,1035941725225443462),(1304,8633913992795529773191),(1305,1612345848116142127),(1306,11812593703),(1307,8892366568211067805864),(1308,16175112368),(1309,114363102445643),(1311,129207314800841),(1312,125356406612143),(1313,129666223386726824151810070),(1314,132506923262127),(1315,516126),(1316,63),(1317,8412566580757278351528),(1318,1089970077414260853),(1319,1062978719843836079),(1320,124806650757288),(1321,133057014046832),(1322,1089990967061004381),(1323,1693417239149862968),(1324,114363102191751),(1325,102816686415902),(1326,851283145991192606),(1327,1540294300586418198),(1328,1080993118353236138),(1329,114363102224523),(1330,126457662201886),(1331,7626473247218318460287942020890658),(1332,1396179110363332630),(1333,1026919682631098536),(1334,927840490828922958),(1335,1035941169227751463),(1336,981870484633411611),(1337,126457730384011),(1338,1089984369185931311),(1339,1008905284121591904),(1340,85768014356507),(1341,6862891406993494630427),(1342,1008885483583037465),(1343,51990009038567735256424479),(1344,28454928443),(1345,170428060712991),(1346,1008917380493738062),(1347,129205167055017),(1348,1008919572671488031),(1349,11437260581314962309139),(1350,1080993118353219754),(1351,13355951674954057474095),(1352,12617900177),(1353,12617883793),(1355,14942313113000029519938),(1356,13208805619304965660710),(1357,15052993577442286829634),(1358,222109000056931),(1359,1842027227001487394),(1360,12766061180315008196639),(1361,1914089222441812010),(1362,170427658133545),(1363,1058466873409659027),(1364,8634116660276319305863),(1365,117570471193471488694116358),(1366,1085496717913841871),(1369,123709555335313),(1370,8412728726287990104209),(1371,8634058125025498710151),(1372,127005405601961),(1373,544755279439176704206725947536),(1374,123709756661965),(1375,68917073739269163795890329),(1376,851277098341736487),(1377,14351864145615215845386),(1378,68917073730263064254103705),(1379,517965638221127706),(1380,11812593833),(1381,132505043869801),(1382,132506722099345),(1383,911196412949700897872745807919),(1385,2028473713042005658534307984326687),(1386,108211921663782136047779847),(1387,262474119626695491017844785186),(1388,14942159963120948469778),(1389,132506252443793),(1390,2028404384168122559704495900844050),(1391,581900735574761486513669161099),(1392,71032989121046137443836038),(1393,6862837339606898417691),(1394,203417369403442),(1395,1053955569616281631),(1396,1612345298024783919),(1397,131951059927087),(1398,702640709861367836),(1399,1245207),(1400,927825089276403736),(1401,133048558018607),(1402,1089950282311655455),(1403,68916815309192502525001883),(1404,7600869300870536618015),(1405,34155733495850322625019936),(1406,131955220676655),(1407,981863890114289680),(1408,8412557569709464420506),(1409,510087516991996268718086938646),(1410,708171222568756798951397244960),(1411,927843781712404511),(1412,25233760344),(1413,29319919523410516331724826),(1414,8080601748622762098766),(1415,129205704016046),(1416,8080633257327412322444),(1417,995412625906122888),(1418,1612345298024783910),(1419,1094478076094881946),(1420,1080992567254687822),(1421,810742502202245148),(1422,1666395090623094843),(1423,1085496168627544240),(1424,1053962166686457949),(1425,2332724717515814161207132285911046),(1426,1026919682966642856),(1427,6862891410292029530143),(1428,13208386729564038815791),(1429,708167596529302768272017711126),(1430,92919001391244),(1431,6862837367096501084191),(1432,123155772473377),(1433,12550774929),(1434,981883686357368922),(1435,810742502202146832),(1436,927827291655610446),(1437,98967925956720),(1438,83572548182049),(1439,102816686645393),(1440,8929075406574271570034),(1441,981888633891168346),(1442,47524322875161557932398246693529968662),(1443,8929151952371149709393),(1444,4169428083102930419768),(1445,71032730817082911062605962),(1446,102816686415900),(1447,708167594684214036332414230550),(1448,4280153590688689913918),(1449,102815948316811),(1450,581900130890490747562029564038),(1451,8855139796093801996316),(1453,8855450578559863816336),(1454,981868291314892833),(1455,6641625096038930120737),(1456,1080949682677350433),(1457,1089975026223218802),(1458,8412728721890614984857),(1459,8412728727937257513105),(1460,101167217901725),(1461,8892357587952868016281),(1462,846820508149126330986011418646),(1463,8855504637700055998634),(1464,123157785288762),(1465,1035941173657387039),(1466,208919893794908),(1467,1035913683047555097),(1468,8264843959342521901081),(1469,8928926776787827171359),(1470,1414234198319259698),(1471,1008905284121591897),(1472,131956428636249),(1473,837748700830187551),(1475,1053944579131260967),(1476,119857236893723),(1477,708171221461708928260222746646),(1478,103366442426513),(1480,1080993118353318063),(1482,203417369329699),(1483,104580717400684026562592794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da21ac22b0869 0x8ac21944378456 0x118611584608867 0x25fa1d2c22b0749) (w 0x8ac4be48218456 0x232e1158996918b 0x274242dc22b10b5 0x8ac4bd48d58456)) (q (w 0x170611585c091bf 0x216247ec22b1369 0x8ac32d48598456 0x1dc611587708cb7) (w 0xad2489c22b1385 0x8ac2c642b58456 0x246e11589a48b1b 0x18fa495c22b1379))) (q (q (w 0x8ac1b5463f8456 0x76115801c86d7 0x119a418c22b1061 0x8ac32544678456) (w 0xbe115802e8c97 0x210a3aec22b0eb9 0x8ac4ba48438456 0x25d611589ba9273)) (q (w 0x26e242bc22b10ad 0x8ac33149778456 0x7be11581ee8cc7 0x2a021e1c22b0785) (w 0x8ac2fa497b8456 0x14a611585288beb 0x1d5a490c22b1241 0x8ac56947578456)))) (q (q (q (w 0x25fe115898892fb 0x2c2a107c22b041d 0x8ac14749898456 0x265e1158ac6851f) (w 0x2d424d2c22b1691 0x8ac5b649b58456 0x26ee1158b4e9373 0x2c124dec22b1689)) (q (w 0x8ac4f149c38456 0x1b2e11586ca93a3 0x2c0a145c22b0515 0x8ac4db49e38456) (w 0xbf611582fc936f 0x2bea43ac22b10e9 0x8ac2f849ff8456 0x25ae115896a8be3))) (q (q (w 0x1e4a115c22b1715 0x1bd451ec75300ce 0x2a5603b87929503 0x72557c9d70869) (w 0x154c2b74ab180ee 0x722a9c1810372 0x1dc3a0456f9446 0x1bb4216801c958f)) (q (w 0x93411f83d7085b 0x1eaa568ca390ace 0xb9c3974ac7958e 0xb9e38787a30e9a) (w 0x226e3e083f11135 0x14d60aa853514f5 0xa4a53dcaf71601 0x21943e7429383ba))))) (q (q (q (q (w 0x233c2644ad380ee 0x2c0604586f495f7 0x2c0e204809d11dd 0x12e2582c1c10fd9) (w 0x2c2e220885910f2 0xb7409b891d0fd9 0x91c3f6413785be 0x37405a808b12be)) (q (w 0xc45140db81b6 0x228e15087ec81bb 0x1a04121824701da 0x36c046808b0296) (w 0x492045c7bf0fea 0x1362092c457169a 0x45c13582870826 0xa8407681250fba))) (q (q (w 0x16c09b82470fda 0x228a092c7350266 0x49417881338546 0x7c09b808b00b6) (w 0x1c5405380dd0c6a 0xbe200fc7350dea 0x9aa045c05b0266 0x136414380a9169a)) (q (w 0xb7451581450822 0x91c04287ed016a 0x1cd402d81330116 0xb7459687ec8117) (w 0x22c06d814105be 0x1c5437a801f0e6a 0x1d4c0af816102b6 0x22e4d687ec803f)))) (q (q (q (w 0x36e3238133016a 0x3940a080351681 0x36e323813301b6 0x4ec06ecb8d0fd9) (w 0x1fb2092c133016a 0x39401a808516d2 0x191c09980db024a 0x5840ad86f50e6a)) (q (w 0x1fb2042c01f0ea6 0x4cc07280350f1a 0x4d405a80dc806b 0x24a01ac133006a) (w 0xd206dc0e70d02 0x147c3f640358c8e 0x1bd401a873481bb 0x21400f816102b6))) (q (q (w 0x57c3a9401f8ea6 0x23200fc01f0e2a 0x1a741ad84c10272 0x1f3c5488a94806b) (w 0x21600f87e90f06 0xb7409b81bf0fd9 0x1fa455a8035010a 0xd63fa87bf003e)) (q (w 0x2bc33a802b0c69 0xb743f68267036a 0x50c0a28059010e 0x35404484150816) (w 0x1efc55a8439098e 0xae00f87e90fea 0x16611e8ad30f25 0x1a741ad834d0122)))))) (q (q (q (q (q (w 0x236c01a802b0982 0x1fa455a8753019e 0xae3fa87bf003e 0x9341f388cf098d) (w 0x24c09f82f6806b 0x9c43088872810b 0x216c46f828b0d26 0x1ffc3bc87bd095a)) (q (w 0xed406a840505d6 0x7c3f48ab50872 0x212043c7f50f7e 0x131c1ad834d00b2) (w 0xac14f808708aa 0x1d4c55a80bf006a 0x7c3f487bf0fea 0x5743a9402b8e2a))) (q (q (w 0xae38a802b0dea 0xd6171803b0f51 0xae0158b7b0ea5 0x29d202cc4ad0d6d) (w 0x4f4042c4c70796 0x1e4c07281590e6a 0x8dc0dd86f5131e 0x1efc3fa824702ce)) (q (w 0xbd417c87530056 0x18d2043c01f0fd2 0xa3c05781c30b06 0xc424883ff0242) (w 0x263c22786f50ba6 0x3a407280f302b2 0x9e414187a90e6a 0x21c3f68b6305ba)))) (q (q (q (w 0xbe417a82c90406 0x7c3f487bf0fea 0x1cd2043c7530056 0x90c50386f502b2) (w 0x1fd44c7813305de 0x38400f87e90f7e 0x36c2e940898056 0xb7c39a81590dea)) (q (w 0x38c04482f7040e 0x1fa43df87f501c2 0x21c0998753003e 0x2a8402a40898056) (w 0x216401886350cca 0x1f7409080e7015e 0x35449e8419081a 0x1cd40ac86f507c6))) (q (q (w 0x7f416f87a904ce 0x1efc3fa82d9040e 0x29d202ac4710ea6 0x56439a84990246) (w 0x8cc12187930dea 0x1314264805505ee 0x5cc15081330112 0x1fa43df87f5010e)) (q (w 0x1563a9802b003e 0x8cc1218af50f25 0x21e01581330ea6 0xb7c39a81591601) (w 0x37c04382f7040e 0x1543a9802b0266 0x2acc1b7898e80ab 0x176c17280770f9e))))) (q (q (q (q (w 0x1e4c5b182ed0b82 0x56437a8605048e 0xac3df87f50e6a 0x15417c82f50ea6) (w 0x212043c01f0fd2 0x8dc4c787930936 0x1ac43c687ed02ce 0xbe417a8203010e)) (q (w 0x1fa43df87f500aa 0xe5a00fc02b003e 0x72415a402b88a2 0xd4c1a6896c80ab) (w 0x21e0fa85d0810b 0x18da044c58b1289 0x1ac00e408d87e2 0x2fe1f88460815f))) (q (q (w 0x1412067c5ed08c1 0xc51740db90da 0x27e439c40df83ce 0x3d406783bc81c3) (w 0x7e40f982b2819f 0x48612c829681c7 0x283a05cc0b901cd 0x52073c00b00a6)) (q (w 0x1172092c00f0026 0xfc421b413587e2 0x4e6077891a826f 0x4ee4dd85350f35) (w 0x4f626a832909e9 0x4fe1b486070399 0x16e20a1c9d7086d 0x15dc47e405980b2)))) (q (q (q (w 0x5b40b8853082cf 0x11841d1843682e7 0x73607a89388377 0x292a103c3db0ad5) (w 0x251c32d42678f0a 0x9c616d82c284d7 0x9e650f869d16d5 0x26fa143c4770975)) (q (w 0xd4c05c42e58546 0x1a3432d40b98632 0x1662a2805885df 0xebc1d8836d10bd) (w 0xf2425e4329909a 0xda615182f286a7 0x25e41d389610645 0x140c428436f8f06))) (q (q (w 0xef652c821e8747 0x237a1ffc87f10b1 0xf7445a4405853e 0x104625686a88817) (w 0x9aa227c64905e9 0x1c6c15f449986c2 0x2b4200449b8582 0x25fa056c40d08c6)) (q (w 0x11dc35e4401832e 0xfc41b08460881b 0x1d0c3a2874f0ea6 0xebc1c6886e88c7) (w 0x101c02188ee8983 0x2624233850f0132 0x246c42c80170cca 0x1af4410834701e6))))))) (q (q (q (q (q (q (w 0x13661c1836688cf 0x13d621d843f0c71 0x2c92207c3ff081d 0x6e617b82f50372) (w 0x216228fc4890d79 0x15de1958535955e 0x25d22c1c89d1119 0xf8449e45ed8b16)) (q (w 0x166e2cd843087c3 0xec41a6c34d1381 0xd342644607875e 0xd361d783b1098e) (w 0x14c231ac47f0e61 0x32c3a242ef85de 0x131a118c231086a 0x143c38f45318c0e))) (q (q (w 0x1e9a324c7170e4e 0x6e238dc7db020a 0x1b0c250485f84c2 0xa14235486d8fce) (w 0x15f62bf857d0582 0x1702135c6c304d5 0x1e1c0cb841d883a 0x1d1c50588eb0196)) (q (w 0x15fe2ce87e304a2 0x61c2bf81b9057d 0x60c135457f8312 0x6040e181fb0402) (w 0x9ae3f282e30b3a 0x21b62ce886d0fc5 0x8d43c381c90801 0x1a4c110820510da)))) (q (q (q (w 0x1f942ce87e3095a 0x2a0c3a3420585c6 0x81410d8787032e 0x9ac17185c10c3a) (w 0x1f8c3ce867b06ba 0xfc46442058b3a 0x25fc14783310452 0x7240cb89211182)) (q (w 0x86c0c187870fce 0x24ec16482030412 0xb8c135888d040a 0x1ebc0f581810f3a) (w 0x16743f1835d0fbe 0xb642bf42058fca 0x32c3a34205840a 0x7410c818f052e))) (q (q (w 0xb8c2e089210c3a 0xb643ce840184b2 0x1f94164820303fa 0xbdc2bfc2050fd2) (w 0x216c21188f890db 0x108e33d8259118a 0x1e7417188fd11ea 0x21b40fd87e90e72)) (q (w 0x8160c382050afe 0x23f447a858b0ae9 0x1b0a2bfc2bf04a2 0x23f4345886b048a) (w 0x80c0fd857f0f3a 0xc94542457f8fca 0x20f427d8ae910d7 0x16743f1865b032e))))) (q (q (q (q (w 0x15fe102857f0fd2 0x15c439c84230f39 0x108e47e88f5030e 0x149c25082450fcd) (w 0x1fa42ce87e310a6 0x196c2eb860b0846 0x15fc0fd82030442 0x8cc3f287871412)) (q (w 0x1f92101c2f703f7 0x7f416481fb0802 0xb6439c42038406 0x80c3ce8571030e) (w 0x61c0fe82f6830f 0x23c400418783f6 0x65c325897f076a 0x2302101c7871412))) (q (q (w 0x64c35a84018852 0x187434889cb02f6 0xe0c41e89a50c42 0x19ec47e85c10c96) (w 0x1e74171826b12f6 0x7f40ff820303a2 0x1d9c3d781eb0386 0x1f943f181fb0fbe)) (q (w 0x61c3f4859d1022 0x23041d687c283ff 0x192c41e83b51466 0x1e1c50481970cb6) (w 0x7ec10281ff0436 0x167440887e50fc6 0x13e20ffc1870fd2 0x80e0cb8a3310d6)))) (q (q (q (w 0xafc12888050521 0x33402185c284d7 0xa4429785cb012e 0x19ec0e48867052a) (w 0x80c28a826b0f3a 0x1adc345883d0c3a 0x12b447e865b0b82 0x86c3c38a09032e)) (q (w 0x60c2a182090402 0x16743f181ff0fce 0x7ac0c081870fd2 0x1f943ef87670f5e) (w 0xad2021c1fb040a 0xa7c369409784b2 0x10dc20383f68303 0x14c443b4183886a))) (q (q (w 0x7ae1b98ade830f 0x7ee17180bd0be1 0x7fe17a82770371 0x394074835b127d) (w 0x80634088ce81cb 0x80e3a889db0dad 0x1d343f1815f0e1d 0x20844d88432840b)) (q (w 0x1572135c88d113a 0x4da148c7510d56 0x26e43e041378656 0xe0e4568746856b) (w 0xbe21d6c2e30be1 0x8f417c42438486 0x149e06084348847 0x159c0c344438886)))))) (q (q (q (q (q (w 0xf5c2b3418787ae 0x8ee11d8ab88a63 0x12fa2bfc4410975 0x91c1b445f18882) (w 0x1a46174885286d3 0xfea369c355134d 0x249451443fb88fe 0x80651c82008f0f)) (q (w 0x25023d7c5671329 0xbb44de48018ace 0xbae175882e85db 0x154a1c8c3170721) (w 0x63428245538382 0x14602880e68a0b 0x1a5205cc3570171 0xc0458140e7948e))) (q (q (w 0xc061808b228d2b 0x119a016c1630059 0xc7c1c8416385c6 0x7ae00781ea8723) (w 0x119e15182a1000d 0xa522bec57d0b0d 0xc2c2c34805910e 0x1e340dc404d809a)) (q (w 0x20243aa83ae905f 0x10e0218a768eab 0x202649e820110f9 0x214e59b806913d5) (w 0x1d443a68a651181 0x21ae11989f090cf 0xb82436c1590e4d 0x1b9442b486f91a2)))) (q (q (q (w 0x5945bc870890af 0x221e411820490e7 0x1be43a285810e8d 0xa7c05e885a8b03) (w 0x512451c7470e12 0xb6c4aa48b58592 0x1f040828798919f 0x7ec38248d18e86)) (q (w 0x29241c186bc83f7 0x1f94361849891df 0x97224cc7d10f86 0xa5c14a891d84da) (w 0x24fe52b874c9273 0xa3a0b1c47902c5 0x104449f447994f2 0x104e20984dc927f))) (q (q (w 0x1d0c3e081fb0f31 0x1376477874683f7 0x464131846f058d 0x1a5c3c68b3084c7) (w 0x25061eb8a6288df 0xdaa4a2c3bf0f4d 0xbfe1d2838505fe 0xdae21889df14c9)) (q (w 0x12ec25f83bb1535 0x12ee41186968863 0x251e3a382db02c9 0x11c423f836f0e89) (w 0x162c4558753126a 0x291c3a7805911fa 0x25b63a887410e96 0x22144b6886113f5))))) (q (q (q (q (w 0x1c5c4f581b50382 0xb6c16c823d0846 0xb24153820b05ae 0x2bbc2238576910b) (w 0x2a44442894692db 0xbdc16b8a5c910b 0x107a4a3c23d1046 0x251c442441f8056)) (q (w 0x1be4523896c910b 0x25b620183b0928f 0x23230fc2590c3d 0x25dc16482c101de) (w 0x59a4bcc73d148e 0x187c1f8897904a2 0x1d142388a470b16 0x1d4c34e8717127a))) (q (q (w 0x25e63a587410b3a 0x20024cac3f10ee1 0x25da4d3c5ed0a86 0x26c652382f70592) (w 0x26c411f856f134d 0x1d4c4bc8471148e 0x15bc49f87508adf 0x25e452386f9053e)) (q (w 0x113a2b7c7530b16 0x12b44bb86a90592 0x113e3a98a470a1a 0x24fe3c58a2105ed) (w 0x269e510878513d5 0x1d444b3893f05ae 0x187c39e856f089e 0x1c5c49e874508e2)))) (q (q (q (w 0x162c4bc874d0d3a 0x113e3a9874b0e82 0xb3c23c89650bed 0xd7400e85650e7a) (w 0xe9436b874f00d6 0x291c1da83e7081e 0xe4440d45658e2e 0x21ec53285650723)) (q (w 0x291c25686b70cb6 0x1d144bc874d0e86 0x1d2c3a0869d127a 0xf5c1c8456588e2) (w 0x25e43a0874b0aca 0x14441de88628723 0x1d04523801d10c2 0x10bc49c43bd8e7a))) (q (q (w 0xef40cb88c10662 0x117c0778a7901f2 0xebc434835d08b6 0x24f43a284710e7e) (w 0x19942b8869d0e2e 0x18744bc874d10b2 0x1d4432d883d0b82 0xe44523874b0e82)) (q (w 0x65c46043bd889e 0x196c41e89790e9a 0x10be1c88a470ea2 0x38c22f80491191) (w 0x29e423c88890bee 0x664428873d059e 0x74460818f0326 0x1cfc1de8a65085e)))))))) (q (q (q (q (q (q (q (w 0x24f43a284710e92 0x2164332869d0e2e 0x12b435b89790e9a 0x196c41e85c10bb6) (w 0x291c3a587410ea2 0x3e447840498722 0x195c0c9819907e6 0x219c0738a65172e)) (q (w 0x24d416882d30982 0x1d1423880490e9e 0x199434e8717127a 0x1adc4bc874d10b2) (w 0x1d4432d883d095a 0xe44523874b0e82 0xb2422286ce8093 0x1b5c11782f7124e))) (q (q (w 0x156c35b87370e7e 0x12b434985610442 0x219a071ca470ea2 0x20f40718ab3041e) (w 0x1d3428685610cb6 0x291c3a884ad0d26 0xe4402483b50d02 0x11c43a0874b12f2)) (q (w 0x38e0ac8b1a8093 0x1c7a073c85314d9 0x29c43cd80f514f2 0x1bc40ac873081f3) (w 0x91c01b80908723 0xef6065891a806f 0x1d72217c1c9051d 0x2994440445b89a2)))) (q (q (q (w 0x261c0b344c18ea2 0x1322288c3f1011a 0x1be22b2c6d1107e 0xa7c37b456f888e) (w 0xb0442f82c28c3f 0x199434f86d68caf 0x1bca367c03b10b2 0x724254801d123e)) (q (w 0xfec16780fb0386 0x11fc36786df05c6 0x31e0638a8a87f7 0x12a648d898710b5) (w 0x1b3e0d881ab09ed 0x1b463d284cf0f45 0x1a4240dc4411061 0x214191483f8392))) (q (q (w 0xb5c58b40859266 0x1dfe16b877e90a7 0x2c2a42fc58b1295 0x3bc135486188ee) (w 0x1b141ee882890d3 0xc6618c8a2d07f2 0x1fca215c42b139d 0x139c27087d30ae6)) (q (w 0x220657286e68ae7 0x222642c88311485 0x129a058c0030161 0x2a7a499c4810892) (w 0x24cc54d86110c8a 0x1a4c14d83bf094e 0x1aa42d385170d6e 0x15642f64645895a))))) (q (q (q (q (w 0x24ce25686690972 0x17445a682cd0e3d 0x2d5c2ac85b904e6 0xa642ab87190e56) (w 0x9cc04345598362 0x163a043c5b90abe 0x15142a5861104da 0x2a6c54b8559010e)) (q (w 0x210c2d381b10a2e 0x162c39087190e56 0x1adc35486930902 0x156644686a5095a) (w 0x267c043854b153d 0x156422584b31536 0x12b434986a90d6e 0x162c39087190e56))) (q (q (w 0x1c7c1668a9e810f 0x23122acc7190e56 0x21e39480870882 0x1464308826f0b1d) (w 0x152c2c585a914ae 0x156415382d48b1f 0x17ac314858f04e6 0x1a942a585490c72)) (q (w 0x1cac44689770bda 0x162c4da87210e32 0x112c25686a905ab 0x156604387290892) (w 0x156425689330d81 0x21e2c58729010e 0x19e426883ef0eb9 0x9cc2a586110ba2)))) (q (q (q (w 0x1c6439589770bda 0x6c42c589b50e42 0x162c42185ab0b4e 0x22842b044118822) (w 0x145c1a385a90ab3 0x156452b43478592 0x172c2fc84d10a1a 0x1cac26483b5133e)) (q (w 0x59c3ae826f0e32 0x152c1a382d5080e 0x17b434986a90592 0x104421c84ad12ee) (w 0x9be043858b136a 0x1cc423d862f0e4d 0x1c8438c85450c22 0x157c164837685ab))) (q (q (w 0xa6414d82d50b72 0x263c1da88c50b4e 0x1cb426284c70872 0x1a4c23885710e46) (w 0x162c25686b70d52 0x1bda043c26f010e 0x21c30f88c5088e 0x9be5b7853c810f)) (q (w 0xa2a16ac8b308b9 0xa7435a81930802 0xd1e2e0861d0a1a 0xdde2638ac50989) (w 0x7243488ad91539 0x8941148adc8803 0x1d42200ca8f0802 0xfec36a44118c96)))))) (q (q (q (q (q (w 0xb7c00843fb8dce 0x164422d445d85ba 0xd842e6835f0cee 0x229c2f0436386c6) (w 0x87423281a488b7 0x1dfc19e41a5847a 0x243c11f8a41151a 0x99c17b455983ba)) (q (w 0x259c0e088c684cf 0x163e51c82f9129e 0x10322c8c8fb0e11 0x5c4296440d9492) (w 0xf1c54d452d82da 0x4ca30fc8211062 0x2cfc06e46299666 0x2cfc04540dd8c52))) (q (q (w 0x6fc46783948117 0x22c59987ed048e 0x97c0528a8101ba 0xbd2045c00b0152) (w 0x22c134827705f6 0x2a622089d08117 0x2d8a06ec0350b81 0x2ccc09982f5135a)) (q (w 0x1d4c3c980670dea 0xb6c40a891a837f 0x170442781cd0e6a 0x7c05e808b006a) (w 0x1f740df87150ea6 0x4e601a8138839b 0x14445589b30b79 0x1ff447688fd0a8a)))) (q (q (q (w 0xb0451682c905ae 0x1efc3fa81cd0272 0x2f43ff808b006a 0x1d4c03b801f0f9e) (w 0x4e60df87150f26 0x132212fc2db1245 0xd441042778c0e 0x7c3f48a170912)) (q (w 0x124401b42fb837e 0x248c263865916c6 0x97c39a82fb07ce 0x29d40e681390f7e) (w 0x45c36346298f26 0x196417d87348cb3 0x23b217dc1cd0116 0x18a44a083d710e2))) (q (q (w 0x4e404582c705f6 0x213c06e4139839a 0xd405e815501bb 0x6fc38a875302ae) (w 0x22c0e686590e6a 0x1d4a045c13901de 0xf644a44139820a 0x2acc3038782837f)) (q (w 0x2a0457987cf07b2 0x16620e6c7930fea 0x1f743f480350882 0x1e4a0e6c01f039a) (w 0x24f45b542fb95e6 0x7ac5a54607943e 0x3f44e584008c53 0x246c305868d0c42))))) (q (q (q (q (w 0x1d4c05e865b11fa 0x1fcc3de87790ffe 0x1ff40e4801f006a 0x196c346899c8c17) (w 0x189c16e8b048d83 0x191c3058923159a 0x7bc0778735145a 0xd43df87f502aa)) (q (w 0x1d4c05e80dd003e 0x1ea43c98a3d0dea 0xbec3e781cd0116 0xf6440d87e88117) (w 0x246a06ec035076a 0x11043a980cb10d2 0x1fd406e841f0fd2 0x1c5401a801f0f7e))) (q (q (w 0x73417d87cf0116 0x2bec263408b9502 0x246c04c846081bb 0x73642c866501fe) (w 0x7be19584410869 0x17f217dc0690ea5 0x107e1fb819b0c62 0x7c401e8057027d)) (q (w 0x22c409882b308be 0x147a01ec5e90c42 0x111c2934057877e 0x4fe17d87ce8263) (w 0x12c34e83d104ed 0x1fb413f813f140e 0x1cd411982370c0a 0xb3c17b82f51522)))) (q (q (q (w 0x1efc3fa828f0592 0x16d42af41f18116 0xa3c25686bd0d26 0x8fc30287ff0792) (w 0x1fa404580350442 0x206414742fb83e2 0x3140dd42fb85f6 0x86c04541bb87e6)) (q (w 0x181411f89ae8793 0x8ec3f643d18116 0x7740f887a88477 0x1dea0f8c08b0386) (w 0x1fe2029c3b300a6 0xd440d43f39182 0x141c1f94527803e 0x8741d8818f064a))) (q (q (w 0xed404583bf0f9e 0x248c10487ec87e7 0x1ffc2b58b47129e 0xed41e887cf077e) (w 0x1ffc2b68a270a4e 0xed404587cf077e 0x1ffa2b5c52707a2 0xec4201856d07e6)) (q (w 0x223449d808b043a 0x149c1e883b5006a 0x25b410e43d18ad6 0xbec3d443f38ada) (w 0x22c10d890f0386 0xcd41d442fb803e 0x17644e48752866b 0x1ea400f803510b2))))))) (q (q (q (q (q (q (w 0xf443f4862f0fba 0x30417587528753 0x4cc10f8715031e 0x7c09c886b03e2) (w 0xf443f487a90116 0xa7c40241338532 0x287430b87150182 0x7c41cd8a15007a)) (q (w 0x1cd450880fb1426 0xb243f682dd0506 0x108c3028233046e 0x11c409982f905ea) (w 0x82c01a84c50992 0x1ea4292808b003e 0x4ce22b83d10fd2 0xe6c01ec03d11f9))) (q (q (w 0x295424e80fb16b6 0xb243f682dd0e6a 0x108c3028233046e 0x82c01a82f905ea) (w 0x263c22b801f0116 0xf443f487bf0fea 0x2954167803c8507 0x22c10580350e6a)) (q (w 0x7e1cd8457003e 0x7c025868104ed 0xf443f487bf0fea 0x9fc302823d027e) (w 0x27ec3f6894f04fa 0xa0c46d808b03e2 0x4cc4c785250f52 0x1fa43df83a90fea)))) (q (q (q (w 0x7e3d4813907a2 0x1464219841f0529 0x18742c9832d04ae 0x14d442d828b13ae) (w 0xa7c42c85c111be 0x21438a87cf0182 0x1efc3fa8439131e 0x1fa4045820b006a)) (q (w 0xf63ee84f107a2 0x184420b822f13b5 0x16ec2fb85930b2a 0x25ec47e85d71156) (w 0xf8c39a86f5059e 0x24f424987cf067e 0x1314264892d08e2 0x1de400f87dd007a))) (q (q (w 0xd43df87f50f7a 0xea43d483d10fd2 0xe8c5c8401f8ffe 0x22a00fc01f0116) (w 0x8ea01ec01f148a 0x7c045880f05ba 0x4cc01e82e08267 0x22c11f894f122a)) (q (w 0x20244234133803e 0x7c407780fb0fba 0x7c3df87f50792 0xf43d483d10fd2) (w 0x7c045823f0e6a 0x4e610086ae807b 0x10540a280ef05f5 0x1fd409c88a5098a))))) (q (q (q (q (w 0xf443f4801f0f7e 0x22c11f803d0266 0x874045401f803e 0x67c4f787ec807b) (w 0x22c17b894f007a 0x1f3c1da834c807b 0xd43fa83c30eae 0x1fa4110801f0ffa)) (q (w 0x8fc3ff860507a2 0x60a00fc08b007a 0x7c2cf40358ca6 0x4ac0948624803f) (w 0x22e1678976807b 0x281202cc58b00b1 0xb3c331412987fe 0x263410b82ae8257))) (q (q (w 0x4fe2ce801e8267 0x7c623984750bdd 0x80623a83b70971 0x100210bc1c912f9) (w 0x1a3412c825304ae 0x170432d82170c1e 0x25c3dd8166845f 0x20c43a3423b84b2)) (q (w 0x18544154283948e 0x1f9c286859085c3 0x1c1a175c9c70fc6 0x10d421b83f1088e) (w 0x2bb4571891a85f7 0xe8e2b8859e869b 0x14220d1c1a30a11 0xdf400f43a9864a)))) (q (q (q (w 0x9341f380dc86fb 0x172c2fc8ad481bb 0xf4612487848793 0x2b22067c3f1019d) (w 0x163c58f43e3846e 0x18742e043ff85ee 0x100e53f89ea8803 0x107e1f8858b0eb9)) (q (w 0x11ce23e854912e9 0x10720ddc0ff0375 0xba404b82590422 0x29b403b89ea85d3) (w 0x986130801e88eb 0x7a23ec597003d 0x218c00f45278b0e 0x136e2b884da8a93))) (q (q (w 0x7a134c57104d1 0x15c418443f987f2 0xff61fe801e8613 0xcf22b5c585003d) (w 0x15c41c3433d8ae2 0x135e2b884d6870f 0x18ba2c2c9c5003d 0x15c442545878ae2)) (q (w 0x164635f801e8b1f 0x28322cbc78f003d 0x15c4529459d8ae2 0x16d62b88a4c8b3f) (w 0x25422f4c5711305 0x15c41b845f98ae2 0xc3e187801e86e3 0x7a1d3c3a7003d)))))) (q (q (q (q (q (w 0x22f400f46059176 0x3862b880e08c17 0x7a30ac5710e71 0x15c4028404d809a) (w 0xdbe1b7801e80a3 0x7a231c57108c5 0x195c00f457d8afa 0x113e2b8844e8c2f)) (q (w 0x7a131c263003d 0x1dfc00f462f90a6 0x15ce2b885728c63 0x222200fc319003d) (w 0x8fc1ff43198ae2 0x165c19382c287ff 0xb3c29482b28ae3 0x2a8a07dc0fb08fe))) (q (q (w 0x1f42267c65b099e 0xbc3d145298882 0x14344f645978f4a 0x1e9459487a28ca7) (w 0x1cc40ad874e8caf 0x1abe12c80548cc7 0x15a416485430b71 0x22a2b4c23f115e)) (q (w 0x258c26b46bf8912 0x1c5625686688deb 0x3922c1c58301d5 0x185a20cc31d0832) (w 0x20f432d472185b6 0x1cae1f881668e47 0x22a2391c72309ed 0x16dc2dd861103f2)))) (q (q (q (w 0x1cb20fcc5a10692 0xd263f0874b02b6 0x3b6233803101d9 0x563b481610029) (w 0x269239ac82313d5 0x9643cd47398882 0x1bb23a9c85b0b06 0x5a63f0870d02d2)) (q (w 0x1bb20b2c1650e8d 0xb54075475782b2 0x56c3e842d587e2 0x53c17447278e4e) (w 0x1dd23bfc1510ef3 0x29413443cd879a 0x296160814504f6 0x1dc2134ca490931))) (q (q (w 0xa7c462427b8b16 0x4ce12c81328933 0x21621d0c3a11061 0x148c00e41438286) (w 0x4d623f81348a47 0x1f1c068840f0fdd 0x1f54276831f09d2 0x6140c58a1881a3)) (q (w 0x6b40fc47718312 0x27ac14c8a830b52 0x6140c5843d05ea 0x1ecc3b584df0312) (w 0x6b433d88c4835b 0x1cb416883a309e2 0x11c44bb82c90926 0x223440b85c10c3a))))) (q (q (q (q (w 0x1e820d6c8fd1156 0x23428888f90552 0x1a940d687d507e2 0x16d44bb888d0592) (w 0x11c40c58189030a 0x236414d8a56835b 0xed406885310fe2 0x10e421e84450992)) (q (w 0x237a068c7b30ed6 0x1ad406881f98cf6 0x4fc31989eb0196 0x205c2e0861d035a) (w 0x22ac2db82c9111a 0x62c0c4818511fa 0x2cec3ab40d188e2 0xa640658a570952))) (q (q (w 0x1e8417a82f713d6 0x344249872d059e 0x6140c4813f0c66 0x223440b81ad0316) (w 0x8fc21640d18592 0x1fc459d887705a3 0x132417b83b50ab6 0x10e42d085d70316)) (q (w 0x10b62d882c90cb6 0x1fc459d853105a1 0xbd417b8299134a 0x62c0c281890c66) (w 0xb24068842d05a3 0x1b2a068c1ad027e 0x8fc37687c700d6 0x200451c83e70a62)))) (q (q (q (w 0x1ae0c284ed0636 0x2a7c46c86790279 0x151430883470a96 0xb4403587f1134a) (w 0x18cc3d9876b09be 0x62c0c28189027e 0x16542de888d1276 0x22ac23885bb0b26)) (q (w 0xd1c20b406b91fa 0x1bb209ec7b30ed6 0x13241f3823f015e 0x1fc429887c71472) (w 0x1ac21c8445027a 0x22ac06885bd0b76 0x11c444688fd1276 0x6140c4813f0c66))) (q (q (w 0x277a035c1ad0316 0x62c1f889eb0d36 0x1cb2057c189030a 0x96416781670a9e) (w 0x285430a88950f42 0x151429782c90386 0x163c3f7837500b2 0x1ed418f831b09d2)) (q (w 0x62c47e868b0aae 0x34619084d706ba 0x293c0e1823b0f41 0x1f5406883870a7a) (w 0xc8418f84e9015e 0x22742da806b09da 0x6240c2818b111a 0x7243f740af8746))))))))) (q (q (q (q (q (q (q (q (w 0x743d081e30476 0x1641648614803b 0x6240c587ef03ca 0x6b634d81f8827b) (w 0xc24002833b0345 0x14f444782bb08d6 0x135c00e8051027a 0xc8418f831b09d2)) (q (w 0x62c2ab84ed09d6 0xb6c3964051830a 0x1f543f7847f03c6 0xb24312805100b2) (w 0x1ac1d180af035a 0x62c47e88ab0b6a 0xf3a028c189030a 0x295c21e84450536))) (q (q (w 0x1ecc3b584df1086 0x23f445588170a1a 0x24ec1a3865b0bae 0xed449340af911a) (w 0x12b4286869b098e 0x614028813f0c66 0x146035818b0312 0x1dc40288ad10fe1)) (q (w 0x1ae46e856080a3 0x2a7c29781ed0b45 0x1a2c45585d70b66 0x2bc39c88210c3e) (w 0x1fbc2a288fd0cb6 0x16641ae87d510e2 0x137c3198b7f075e 0x6240c287b30ed6)))) (q (q (q (w 0x1fc41df87c70316 0x1443f083b50ace 0x26fc068801c827b 0x11c439682990faa) (w 0x20844db88df0b32 0x4f409f85b516fe 0x159c3f883bf0f8e 0x61402887e1076a)) (q (w 0x1f82068c18b0312 0x34606880511036 0x26fc3f885690039 0x12043ea872d0c22) (w 0x27942dc84710912 0x19ec2d382c90c4a 0x205c45582990536 0x2dfc44688fd11be))) (q (q (w 0x1dac275813f0b6a 0x61402887e10f66 0x1d2a00ec18b0312 0x28e4126816914fe) (w 0x6240c280510fc2 0xa64145413d81a2 0x2cc29388ff01d2 0x13bc274866f07fa)) (q (w 0x22742f241698f6a 0x62c132888d0a4e 0x24020d1c4ef09d2 0x68c32c82710ad6) (w 0x16b2005c00b022a 0x196414c825105c2 0x5a400281a3137e 0x6140c589eb0016))))) (q (q (q (q (w 0xb242de40058312 0x164c14e867b11b2 0xa2c1e388ab0b2a 0x11dc43088fd015e) (w 0x2dfc3f087b30ed6 0x4f43f8850d00a2 0x6140c4801d0c66 0xa7c39c400b8316)) (q (w 0x23343f080050e1a 0x14341d1805116fe 0x74319813d0fe2 0x1f540c581850312) (w 0x34402883490016 0x7cc0e740058ee2 0xa6416481328017 0x14616d82f6803b))) (q (q (w 0x2be4498493112d 0x3460028b651331 0x12f2099c0050e41 0x1b9a09ec6e915fe) (w 0x54315416982c2 0x1cf40af8700802b 0x62645689b4830b 0x1bac36c822f0de1)) (q (w 0xb0a0c5c6df0dc2 0x68e00282db105e 0xa5c12c8b2f0f39 0x176440582ed032e) (w 0x6b644685d510b2 0x1d3439e81970241 0x48644685d5035a 0x6b600288a7118d)))) (q (q (q (w 0x211a0e7c0050645 0x1449641e3800a 0x48e002812283cb 0x255a0a4c0050291) (w 0x144c741ed800a 0x46002801083f3 0x1a006c0050019 0x144524007800a)) (q (w 0x99600286808477 0x1e42161c00507b9 0x141a542d1800a 0xc26002837a85c3) (w 0x279a18dc00513d1 0x1406a431f800a 0xc86002888a81ab 0x2902191c005118d))) (q (q (w 0x1455f433b800a 0xd2600285d2868f 0x2bda1a5c0050d61 0x14535437b800a) (w 0x74e00281d2870f 0x24f21e7c0050c09 0x1434e43dd800a 0x36e00280da885b)) (q (w 0x29ea222c0050a09 0x1413c44a9800a 0x102e002840a84f3 0x1e1a1b7c00506dd) (w 0x140dc44df800a 0x39600280e48373 0xf82274c0051099 0x140f543e1800a)))))) (q (q (q (q (q (w 0x13ae002882e83d7 0x1d52276c0051451 0x1423344ef800a 0x1416002861688cf) (w 0x28b2194c0050651 0x1413b4511800a 0x99e002826684ef 0xdda22ec00508b9)) (q (w 0x143034377800a 0x14f600285588a63 0x7fa2a7c0050c51 0x1400f41ff800a) (w 0x2160028084803f 0x2d9a2acc00516d5 0x141be4567800a 0x4e6002813886fb))) (q (q (w 0x2ad220cc0050831 0x144e64569800a 0x1600280ec8ad7 0x8ea076c0b50281) (w 0xc4c18e8317085a 0xc7612c813e862f 0xc8a060c0c10d41 0x16564a782f913ea)) (q (w 0x79e10d886b03cd 0xbd411082c90b45 0x1f8a2d0c29905f2 0x1f9c11084a1027e) (w 0x1a4c3618089129e 0x1c2444684ad102e 0x168e14c8a490542 0x10a2d4c86b14ed)))) (q (q (q (w 0x1282021c9f50b46 0xbe43f185a38442 0x12b434986c3027e 0x16b63f38a490086) (w 0x10c2d688f700b1 0x10e52487e50fce 0x253c17c89f50b51 0xfda021c043047e)) (q (w 0x50c203809d0d92 0xfc03a832b0aee 0x4fc3a643f79236 0x4c452f828b09e6) (w 0x1be4577829f0182 0x21644eb85c10c3a 0x1cd2279c56f148e 0xbf22d4c8a70f1a))) (q (q (w 0x1e340d642fd8196 0x5120d6c23f1046 0x14ea088c2c30222 0xe4e1b9888f0726) (w 0x2164171803b0f29 0x275c17e873e8077 0xf74497403b8076 0xbf624984ca85c7)) (q (w 0x476236873b0239 0x1d8431589291561 0x27dc35384448997 0xe1a2d6c1dd150e) (w 0x1a5421941fd83fa 0x2a0c01f891c8b63 0x213c30e8555052e 0xc9433a45b38076))))) (q (q (q (q (w 0xec08181548b6b 0x117c1da8a3a8207 0x100652484008b77 0x5ac0b88b150edd) (w 0x179652487148ba7 0x206a302ca490e45 0x292442c46079492 0x170652485c08c23)) (q (w 0x20c2256ca490959 0xd0c09446179492 0xec52484b303e2 0x1f9c2b386f28967) (w 0x1d445b0815b02b2 0x17942bf46258e66 0x18a6524885a8bcb 0xe8652483a10a69))) (q (q (w 0x2352337ca491561 0x2df417846819492 0xa8431d469b8432 0x1144216463b8546) (w 0x1a8652488208d3b 0x302046ca490119 0xdda358ca49032e 0xef234ec56b0d3a)) (q (w 0x292448d43bd9492 0x84e52482128d6b 0xa520aaca4902a9 0x292414b42959492) (w 0x1b2652488c4852f 0x237a2ccca490b31 0x292425346cb9492 0x1b86524888c894f)))) (q (q (q (w 0x196a376ca4911f9 0xec2e4465b9492 0x601d80008b93 0x173a2e6c03b0b99) (w 0xec2f545cf8076 0x17be01d85ee8bd7 0x170a31cc03b0c71 0xec2e345c38076)) (q (w 0x1c3601d89128b8f 0x1a1238ac03b11b1 0xec20b46859492 0x1a3e01d868e882f) (w 0x192a0e5c03b0395 0x2924017464b9492 0x1c86524875c805f 0x23ea35eca490d79))) (q (q (w 0xec53347239492 0x1cfe01d8a968e5b 0x106524803b0081 0xf0a3a5c03b1535) (w 0xec4be43c39492 0x1d5e01d8ad88eab 0x23223aec03b1585 0xec55547618076)) (q (w 0x1dc6524897e8ed7 0x120a24fca49093d 0xec08644838076 0x1e1e5248848821b) (w 0x2622107ca49041d 0xec12e478f9492 0x1e4652489a484bb 0xa2a3c9ca491369))))))) (q (q (q (q (q (q (w 0x29244db428b9492 0x1e8652489fe8f2b 0x18da016c03b0059 0x29242fd46379492) (w 0x4ee524813a8bf7 0x17b23d4ca491615 0x29242bb45ed9492 0x13d601d84f48aef)) (q (w 0x58a177ca4905dd 0x292428f41638076 0x103e524840e8a3f 0x14d2135ca4904d5) (w 0xec03d45359492 0x59e524816680f7 0x228a202ca490809 0x292406347b39492))) (q (q (w 0x16065248580818f 0x24ca218c03b0861 0x292443047b59492 0x104652484108f77) (w 0xd8a043ca49010d 0x19121b1c03b1492 0x187a322ca490076 0xc6230fc03b1492)) (q (w 0x292436043199492 0x73652481cc8d83 0x8ba02bca4900ad 0xd32117c03b1492) (w 0x2924239434d9492 0x7c601d81f088e7 0x4a2175ca4905d5 0x292420f41299492)))) (q (q (q (w 0x1665248058883f 0x48210bc03b042d 0x292435f41219492 0x1ce652487388d7f) (w 0x22a0c4ca490311 0x29240a1408b9492 0x1d4e52487528287 0x133a2c1ca490b05)) (q (w 0x29242cb44cf9492 0x1076524841c8b2f 0x62a24cca490931 0x2924060418b9492) (w 0xec52483f68183 0xfde52484ca8077 0x1caa265ca490b65 0x292408145b39492))) (q (q (w 0x1cae12886288207 0x58a0b2c87302c9 0xa9c2fd416382b6 0x3c1ba82e08bf7) (w 0x1efe1ba8a728f7b 0x3c28381b305c1 0xdd400185c50766 0x141e06581428367)) (q (w 0x62e379818b0dad 0x1d4436b890b0e99 0xc8424880d08f8f 0x147c38b47cf8926) (w 0xf643ce47d58e8e 0x19c38f86df02b6 0xebc08d80ef05d2 0x32c0d98523022a))))) (q (q (q (q (w 0x1efa3eec7bd06ea 0x96409547e1827e 0x1f843ee87170e7a 0x1ef408d811501de) (w 0x1f7647a86ec8257 0xfac330863f0e8d 0x150c27787dd0af2 0x1d3c0f5853f099a)) (q (w 0x148c00786af04b2 0xed402780ef0366 0x1c5c1ba812b075e 0x1ef408d873d022a) (w 0xef2027c7bf027e 0x13c09581b381de 0x2a9c5aa404f8f7a 0x1cec0278179009e))) (q (q (w 0x72e0f981ca8257 0x78a0f5c92b09e9 0x1a521bac1e505a2 0x8621d7c3410712) (w 0xa7c382421994c2 0x15b40e082a489df 0x14fe11f82f9129e 0x15b6384823d1679)) (q (w 0x203c3c683d10805 0x1d42201c4b10d2e 0x2cda31fc6f302c2 0x20a2330c2a10546) (w 0x2cda161c3eb0586 0x142234ac2df05ba 0x32c3a04709917e 0x1ef607780968e77)))) (q (q (q (w 0x63c200873b052d 0x14ea39dc17504b2 0x1424351821d0ac6 0xc1c18283110e12) (w 0x4fc0ba81790e76 0x250c0f443118eb6 0x5d418381790622 0x6e43c5870283d3)) (q (w 0x45c32783bd02ae 0x18ac49280ef0576 0x68a188c17503d2 0xb54381864f01de) (w 0x32c220827b0f0e 0x1da423b813f07e2 0xc443b281e902ea 0x3d40d1864e8a77))) (q (q (w 0x254c27541a381de 0xb5421c84c51422 0x7a418983150346 0xfc413d87030196) (w 0x14ec18881750eca 0x16ac14c89be8347 0x10e4075889f0d52 0x193c065858b098a)) (q (w 0x14ec0d1847108fe 0x7a409f83110eca 0x2b1a0d1c1750e82 0x7a60ba8523129a) (w 0x9ee0ba894d0f55 0x53c07584b50119 0x68c0d240eb82a2 0x18ac03486e303d2)))))) (q (q (q (q (q (w 0x24920d1c27b02ea 0x170c0f840af815e 0x11641d2801b0686 0x17b20f4c06f01fe) (w 0x29fc2d4427b88ee 0xbdc11e82331186 0x2c9c39e43119046 0xc5648a83228627)) (q (w 0x1d4222cc24d01b1 0xa2c3c8850b159a 0x14ee2118522896b 0x9644cb89930c51) (w 0x170c27385ca8ac7 0x9640e281c70aea 0xa7c3c845ab82da 0x7140e387608c9f))) (q (q (w 0x17042ed82b1051e 0x1c0e11e80d88563 0x10721f1c3e30d29 0x186414a441d938e) (w 0x171c31e46198d22 0x21e04387328e13 0x29da174c2e9090d 0x1cee58d89eb02b6)) (q (w 0x1cea3b2c77f0a45 0x56c39947698f12 0x15d2399c7e70ea2 0x29da3dfcaa515ae) (w 0x92459882450806 0x1c0068014848b 0x100e2018b30802b 0x148a3eec2c900b1)))) (q (q (q (w 0x7d42de47e1804a 0x156c2ae817b096e 0x164c0ec84170bd6 0x1ea42d7855a882f) (w 0xa6c2d38417078e 0x22ac34986a9053a 0x110437684ad0516 0xb7c3c48968882f)) (q (w 0x1e344b442df85ba 0x12de16f836900b6 0x156e3a785b50761 0x257c00280d301d1) (w 0x156c25387ca800b 0x11c4002843904ca 0x93405a87fb0296 0x1ee44af82f112d2))) (q (q (w 0x1625b82df06d2 0x14150864712d1 0x25a2002c2df06d2 0x34e1b482a11526) (w 0x34c072845301d1 0x2cc0518141014e 0x1ee416f84b7000a 0x57c3a740058962)) (q (w 0x1d3a002c0050e22 0x198c00286f102c2 0x15540778132800b 0x141438673109e) (w 0x32c3ec87870e62 0xeb43d240a38e9e 0x29c22080a2814f 0x1f643a780cb000a))))) (q (q (q (q (w 0x2c84220881e8147 0x28c3a780cb000a 0x1435a40a38fb2 0xcca053c74f0196) (w 0x9aa069c5ef0c36 0x1405380e581de 0x1104051874f0196 0x18745c382968147)) (q (w 0x264414540a78b82 0x28dc06f40e98c2e 0x148a0a0c21b036e 0x3fc35a414b843a) (w 0x6400d802e81ff 0x11402382ee805f 0x11e12c8296808b 0x6be0d781ab0425))) (q (q (w 0x31606284290e19 0x148a0dbc8eb0a45 0x27dc29141d183a2 0x1d8c01d87d68427) (w 0x9ae07c86b484cb 0x148a145ca450a45 0x16b429142df8a7a 0x114e32286c88853)) (q (w 0x6c01f83890b61 0x1ad435089d70682 0xc643e886110a6a 0xc662c187630fa6) (w 0x185c3e2875f075d 0xfc00d83a10d42 0x18444eb84330d6a 0x15dc4eb87c3086a)))) (q (q (q (w 0xe843f143418c22 0x1d121a0c3410f92 0xe863a687430d0a 0xeec2c6864d0bdd) (w 0x227443d892b0902 0x1b8432d86a10c2e 0x129e2bb87c2875f 0x148a15ac5830569)) (q (w 0x17342ff44b79436 0x20743e845358336 0x17f403785c68a7b 0x29a414b829d0336) (w 0x156e2e0861d04b2 0x4c18381a30a81 0x163622083408a83 0x1662023c0cb008d))) (q (q (w 0x7c41a945938882 0xf7a2d6c5c300f6 0x185a062c0c503d6 0xd8c05f41eb878e) (w 0x275c0dd871901f2 0x184433283f10956 0xf1e21c858286c7 0x5209ac03d0269)) (q (w 0x143420b40158022 0x16be2e786788957 0x86c29144d589aa 0x15341cf87ba8b63) (w 0x6c21e80d2873f 0x1dc0a185830686 0x18443328461070a 0x12f2069c08d07e2)))))))) (q (q (q (q (q (q (q (w 0x4aa1c2c3b7090a 0xcd4171412b86a2 0xf7419089a285c7 0x26a2095c12b06a3) (w 0x10c21dbc4e309ca 0xe1425186390892 0x39607286b48863 0x35a21ec4410196)) (q (w 0x131427686f5022a 0x1e9a06bc493098e 0x148a08ac7a500b2 0x7a41ef4449843e) (w 0x201c2f841e9877e 0xf5c1e9842a897b 0x139c27285b88857 0xfac2c4804c89cb))) (q (q (w 0x5460a885768b13 0x1bc04f85cf0069 0xd64eb8075086e 0x10cc06a843905f9) (w 0x53423583eb07f2 0x54204fc49301de 0x16ec3d4414d8882 0xbf64a2879882a3)) (q (w 0xcbc0e6806f0b85 0x4a435e83610966 0x1e6417e87a50c2e 0x4a63cf87590f46) (w 0x1e820e6c49708d9 0xbf4195803b018a 0x19a43cf87a30f4e 0x174c308887f095a)))) (q (q (q (w 0x1dca062c6e11276 0xbf60b681710bea 0x17ec53482990845 0x15a2197c6e10baa) (w 0x1e5c3cd86df078e 0x23442918069065e 0x32c2aa8b2b0276 0xf1e09f86110bb2)) (q (w 0x10de0d5816b0a69 0x1dc372856709dd 0x171c2fe819b158e 0x11c0b580190356) (w 0x1ad42ea803f01fa 0x32c12c86290dc2 0x1c0441d84988357 0x1a436f84978ace))) (q (q (w 0x13c40d587990f2e 0xe5c1ee41ab878e 0x3bc2764397898a 0x2bc35a89e3078f) (w 0x6ae0d5813e8967 0x14d63e580fb0e49 0x12fe25f82871025 0x148a2ddc0430a45)) (q (w 0x3f42ad45f59522 0x1d406586b500ee 0x6ac278879d0ece 0xa5c0b5855a8357) (w 0x1dc2ea807501fa 0x13c412c86e10d6a 0x96c2e784308ab7 0x8740c782970863))))) (q (q (q (q (w 0x1d429186df047a 0x19a42ea806f00d2 0x1e7c25686e100ee 0x6ac065855b0eb2) (w 0x13440e385ae80df 0x162c10b87550aea 0x1a9412c875f0f8a 0x171c2fe819b0dc2)) (q (w 0xfc07e829d0032 0x32c35a8629052e 0x1d7c12c86e10baa 0x4fc278806f0f32) (w 0x1be22080e48033 0x29a407e8437052d 0x6c24c870104b2 0x1a742b582fb0872))) (q (q (w 0x1b842ea861113ae 0xc620cdc0f9007e 0x6ae35a853d0882 0xbb417d832510c9) (w 0x25340d5819b0d3a 0x1ad42ec89d701f2 0x32c00c84f10c22 0x6ae42a86168337)) (q (w 0xa761bb832104ed 0x9640c780c10e02 0x144402180a70d46 0x1ad42ea80ef129a) (w 0x6aa190c04f0dc2 0x9645b881ab8b6a 0x3bc4a68511014e 0xc84258804f0d6a)))) (q (q (q (w 0xc86065819b0032 0x1ca424a80b71169 0x3cc19489210f66 0x1e7437487e504b2) (w 0x2de4a680ef0a22 0x62a21bc43903c9 0x16d41d8886507ae 0x253428880b7086e)) (q (w 0x6435a806701de 0xc8429180cb0336 0x6422081aa816f 0x11441ee4019816e) (w 0x6600c813e816f 0x5cc17785cf1405 0x5ce376868b0392 0x1ca20cdc3511051))) (q (q (w 0x2522190c9fd035a 0x14d21a8c3d704f2 0x10de45588b10c42 0x64065814f0ac5) (w 0xb2433d86c88a6b 0x45629a8b71022a 0xd1c16486890b7d 0xa6405785e905ea)) (q (w 0x1754065825914d2 0x4542e085db0dc2 0x10141bb87008ab7 0x1942c5843908e2) (w 0x1e5c3d387a503ca 0x12b435b81150ab6 0x50c1f88528822b 0x156e06583250b6a)))))) (q (q (q (q (q (w 0x142417c86d307a9 0x11c534818f0532 0x160a1eac4db0196 0xf542d7c79b16e2) (w 0x1b842ea80cb0ab6 0x21c19b87da8ab7 0x1a741f8847101f2 0xc1417d814306ee)) (q (w 0x18444eb80cb064a 0x3e421c856a866f 0x1e5c3cd80d30b06 0x156c19b83d50bd3) (w 0x175435281150ae6 0x148c06584f10dc2 0x24c42d587bc822b 0x6441f583f504ea))) (q (q (w 0x11c2bc8575032a 0x1b8431485d50d4a 0x242213ac0cb04b2 0x79219bcb710b6a) (w 0xcda1eac587010a 0xc2c26683d504ea 0x45608a85230a9e 0x6f407c81051685)) (q (w 0x142417c82f50ac6 0x29a414c8047031e 0x6f606586e10baa 0x16bc13ac77f0031) (w 0x22c04343f58196 0xbec1bb869d08e2 0x18444eb8325060a 0xfd413a85e88ab7)))) (q (q (q (w 0x13c437086a50ae6 0x45629181150196 0x8f4119846f0029 0xa6413ac2f9046e) (w 0x32c12c862907eb 0x16d608a80190b57 0x8f458883c50435 0x2aa436f87ad0652)) (q (w 0xcdc0c2831302c2 0x642da87970f3a 0xcde0278457022a 0x3bc07984df010d) (w 0x1b221e2c0cb0ac6 0x1a4c35b85450b42 0x7943d28439095a 0xf143cb87a707aa))) (q (q (w 0xfd45344337866e 0x32c37085d50b5e 0x8f419143c58032 0x229c3c68823002a) (w 0xcdc1e2811487eb 0x108c34e8b5c878b 0xa6407c81050616 0x156c5348563037a)) (q (w 0x17541e281150196 0x45600c83370dc2 0x10e42b58135010d 0x4543cb879b0b06) (w 0x12b430886b70cca 0xf1419b80190196 0x1e0c1ec8276822b 0x1e34411818c826b))))) (q (q (q (q (w 0x1c7a0c6c8a70d3a 0x5740ac87010d3a 0xba20dec7970dbe 0x45400c80cb029e) (w 0x2dc42c5845284ef 0x1d643cc87a70f3a 0x45400c85ab0f3e 0x125a08ac2770a46)) (q (w 0x25841f442e98f2e 0x1e3422d4337898e 0x564380871f1046 0x3e404643c582ba) (w 0x10e4262856908e2 0xa6417487530f36 0x1e5c1e286df0846 0x45413b85230a6a))) (q (q (w 0x148a08ac0190196 0x18a414c82750ef2 0x9de00c82590196 0x1d6c059845d0221) (w 0x13c1ed824b11ae 0x2c1c12683e50f2e 0xfd429181610dbe 0x9dc3ce8313030a)) (q (w 0x1e6a059c019022a 0x2dc406580b30b06 0x8fc34d40b384ee 0x11c0c7877f0a46) (w 0x18a42ea85db0532 0x96406586e10b82 0x1c7c1f3851c808f 0x1c040ae81570dbe)))) (q (q (q (w 0xd8a088c7970a62 0x13143cc842d065a 0x10e41a1887710fa 0x32c27885830286) (w 0x1e6c1f8879f0f2e 0x14d408a80b30222 0x143f240198032 0x4140b4853c800b)) (q (w 0xbf43e2822e8167 0x1a6a088cafd00ee 0x18a414b8299031e 0x17042ed86e10baa) (w 0xa543db82b2822b 0x87410d818f0386 0x176c37085d50196 0x6409f41698b82))) (q (q (w 0x1e343c485e08033 0x58436f824b8c8e 0x2b9a13bc313030a 0xe420c41118222) (w 0x57437e40398142 0xace45382dd07c6 0x85a051c0a30fc9 0x25c40b581970fd6)) (q (w 0x1b842ea82590d5e 0x85e471897082d7 0x5ae051801902d5 0x1d82117c7eb045d) (w 0x89414b82a909ca 0x8bc41f81970452 0x1f9a174c10105fa 0x1adc05182e900de))))))) (q (q (q (q (q (w 0x183c37085d5095a 0x1cc2aa80cb0b82 0xba629186110bb2 0x8a611482250ec1) (w 0x1fda174c01905d1 0x20cc14a422f845e 0xbf641f81970442 0x10bc0b782c9045e)) (q (w 0x1b842ea814f00aa 0xd9a117c5c10c1e 0x18f40b981831316 0x171c17e86510c82) (w 0x95c16480010b92 0x10bc039806d02de 0x32c0a7807700aa 0x275c2ea860f05d2))) (q (q (w 0x115c30886e10b82 0x6291816b0146 0x1f4c4b880730451 0x40438d883f032e) (w 0x1b842ea8825020a 0x17642aa85c10c1e 0x148c05180190c22 0x32c11740018002)) (q (w 0x28c00c85230002 0xecc38e86fe8003 0x421e804282d7 0xaac26c852e8307) (w 0x1d2c25786bd07be 0x12b435b86690c86 0x15143e986ed0d16 0x66400d88c08557)))) (q (q (q (w 0x2684155868f0037 0x209438d87630a8a 0x28c08281010306 0x12b434980010086) (w 0x155400c86e11276 0x18ca0c1c6110bb2 0x1cbc3c688a71046 0x1f5c38781630333)) (q (w 0x8120b1c7eb0ede 0x32c2b141998332 0x9d414c87388557 0x1c4c453863a85d3) (w 0x57c17482750e66 0x60c021815b0332 0x2092000c0190002 0x643f18019087a))) (q (q (w 0x1b8449d801a8307 0x1a3c27a861e8037 0x1f4c28681d90036 0x41421e871b0ec6) (w 0x76625686930306 0x172c14c81931319 0xb2416682f10ed6 0x272c157823d00ea)) (q (w 0xdcc0e186130f86 0x1f7c07781cd071e 0x75419e82590ece 0x17042ed86e10baa) (w 0x73628887c28327 0x14f40c980cb0076 0x640ec87b10ece 0x60c08280ef0002))))) (q (q (q (q (w 0x64e00c83a28307 0xa5a0c1c1830779 0x172a0ecc07714de 0x41410b42e9954a) (w 0x6437085d50a46 0x8a4348421784b2 0x1f143e6832d855a 0x1cc28881d90f92)) (q (w 0x40449280cb00ee 0x183c37085d501de 0x17642aa83638b82 0x1cc19643678c22) (w 0x238c3e98153052e 0x41408088250e36 0x170430786e10baa 0x5c426a432d8032))) (q (q (w 0xd9c196855482e3 0x18442ec85230002 0xcb20c1c0190306 0x7aa196c01906c6) (w 0x19a425e41eb8896 0x234c27d4363895a 0x5402e80ec86cf 0x8f42b68b310d2a)) (q (w 0x560ea8115046e 0xdc400a80ef0555 0x57c0b080cb06f2 0x563b28259067a) (w 0x1f3202ec15b0331 0x2c24076c75f0956 0x1aa402e844103de 0x32c30889d7095a)))) (q (q (w 0x1b14161814280bb 0x28fc48485c5064a 0x6661b9894d0a22 0x640c180cb00ba) (w 0x53c0c1405d8002 0x31c0b886548587 0x175457e87c914de 0x1cc03b86e11276)) (w 0x148c0cc837180da 0x4292801500ba 0x560c180cb0032 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8855491120851174514719),(2,128657893703713),(3,98967590600839),(5,10994750418568285085706),(6,98967590600843),(8,98967590600851),(10,72543814304613351847059487),(12,15503671327),(13,7584145415),(14,777520043395941468959732031547),(15,581898015011997957338149478514),(16,6973684503214254375056),(18,126455582638231),(21,123708548259985),(22,3122240455364267479424979806590255961794068497),(23,63229100089351),(26,8701435997499269520748864086466582),(27,7822356348138549485713),(28,4482947376886669913879080384798864),(29,282281462117691515710375976982),(30,1711431082534215707),(32,411077715827796721407849408258558233034758),(33,128657894269024),(34,58830448975883),(35,1085430736074579999),(36,123709890822174),(37,66498447197157976588845200),(38,1099006966033170546),(39,14698537099),(40,12550799517),(41,1053962173465280683),(42,481917599077490714),(43,508960089508675613),(44,63229502775356),(50,1711431087903563868),(53,13577591859452069085264),(55,986341646855823382),(61,23575750736072334194589702),(66,8670956122272788218050),(67,131951865258012),(68,206715904000025),(69,63228093095965),(70,63228093358106),(75,63225878364186),(79,56829060904242351094661733644459302939),(80,995414277253963912),(81,15705309290),(82,8117414171977022914675),(83,8633913992243289931798),(84,193520556310557),(85,8043694750228364476572),(86,14832787611),(87,123709756563642),(88,126456387985547),(89,554663030919856706648931557403),(91,8302030249098034561177),(92,63173790476715710720688274),(93,123157987418142),(95,1558308699096301594),(96,20804059161),(98,326709291727616667761008809117508979392543),(99,170428262039571),(103,4243161005203365552157),(104,68009752117698541332332577),(105,284757040333796304419358457878),(106,1013426478418247825),(107,70730462468690557130743923),(108,102266393821336),(109,8892389096105144869032),(110,132506252230801),(111,8634112168222302503083),(112,846779546699382899),(113,54408008319310170467590161),(114,8080110801829297905686),(115,927840490828923024),(116,8892123330394641072160),(117,12618090913706902036511),(118,72543149699361862528385057),(124,981886983817388059),(125,114860719424477891580616733),(127,409845160357314579),(129,1002817873374779577945752330262),(134,222846737750257574251306500102),(136,8855491110947046940703),(138,792729745644470294),(142,8117553791813754781834),(143,119857237680263),(144,569520125960791510527991210006),(145,1013426478418354370),(146,107212048482320),(148,39881586526909415291604189936785555487),(149,71032915311551844401627330),(152,22951804953),(153,102814874550386),(154,15101190289),(155,12618090917005437296662),(156,8892344074953217671325),(157,86446239720617418101612566),(158,106393737249296278226206736),(159,1892466),(160,596757829693219428382981619887),(161,5503500310),(164,8670983141121773338818),(165,11812519982),(166,463924093234978847),(168,104579721240477998074519578),(170,1288047087694594070),(177,569518310985263770034227109912),(178,123155772538913),(179,63779392602162),(180,792729745644314650),(181,1035941727306113194),(184,4206335084793312657414),(185,2312459644815036283742985773989894),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,8855495607955443761286),(191,873797843311214726),(192,83572547854352),(193,8855446063955656835103),(194,837753100084658209),(195,16175079631),(196,8043302895823727894558),(197,8855491099957634916368),(198,1013423727357173913),(201,12483190815),(205,581901642232232710987734139074),(206,96768768680071),(209,94018043199622),(210,126455582433414),(212,129205167038618),(213,932298455085482015),(214,132502896484505),(215,1360118426701742121),(217,10402136095),(219,12550774830),(220,12617941163),(221,12766687180112651345939),(222,68009715143118106252288031),(223,123708950904977),(229,32945368614000418885812230),(230,71032657030099467250696270),(231,116561924391106),(232,102815948431406),(233,98967791927435),(234,15772016813),(236,93700237450176681616859158),(240,1058449279075721355),(241,1013430877135847578),(242,1013430327178813634),(243,1053944579198673034),(244,3925385790960969968307649323906564247834058779),(245,62128917127200),(246,1085491219483205826),(247,1540287703919747094),(248,14315123814493904920648),(252,1013429226861772953),(253,8043708259925385396256),(254,103915929821352),(255,12617932971),(256,12986944727089064566861),(257,111230030490276790905733150),(258,1035951069798907937),(259,1085497266461343889),(263,401447),(265,102815948292142),(267,65893320141482271015428123),(268,8855495625549576224934),(276,279804674200931819076481794054),(277,86446682307337513307734038),(279,594280736039479343121722236950),(280,1540350927046377542),(282,1085497268004839597),(285,1085491220020101314),(288,132502896558225),(289,12349448337),(290,8892339548812460818465),(293,837755852622536762),(295,1080965077316993168),(302,34456525915544701768908806),(303,132503701790865),(304,102816485367922),(305,9003069574291767058546),(306,569518308734706939948716777494),(307,102816149790873),(308,72544183262030423676157994),(309,8043618171432110120982),(311,1080993118353334442),(312,102815746990234),(314,123157651775521),(315,837722860897443871),(316,1085491218274820249),(317,63229167149147),(321,1008854700411584542),(322,16443482301),(323,1585320401255989280),(325,132506923261998),(326,1085496168560591049),(327,32989308600346),(328,13577884630810639073310),(329,71032730812568866141888668),(330,170428060712982),(331,170427658059798),(334,1013430326574727321),(341,63225878274074),(343,1414163272303001642),(344,30225359365392793736527878),(345,467994231553295041418716520479),(346,103371644061222677013790742),(348,12685041819),(353,8855446063955656826907),(360,121510599188674),(362,4243165518152599814166),(367,129208052834350),(368,986402131405193370),(369,596756922703657277585058513090),(370,102815679881369),(371,69520097519281709097910314),(372,960735165926058256496238886946),(373,8855473106450383634479),(374,708167595791243854139286085654),(375,58830449360938),(381,12618554814706701877270),(382,767614105192774388443876024342),(383,55497419007054343473973257905663180870),(384,284756435243629658348332335110),(385,32040297801453765893636102),(388,98968060395688),(391,58639839069350577887559794),(392,846772947481534497),(393,837755299107913761),(394,851279297432117416),(395,132506252320925),(396,67707889196797708955017238),(397,7158147446950403104914),(398,15502630963),(399,98967926202503),(400,8892339546058245480476),(401,810744701695393960),(403,7158178969948368552070),(404,8523382166934332653713),(406,72544219984294363409932315),(407,539804123265014325451746959382),(409,12027736546106405347334),(410,1085494517682487497),(411,8855450586256848289936),(413,12081045679),(414,15436898419),(416,69521499696976103322411030),(419,8302021235300837638297),(420,1013430875457790097),(421,1013416579323601041),(422,56220806644775441016283158),(424,1085491219147538589),(425,12987016787981905428497),(431,2028466290842674116885172300431366),(433,1058466322847637536),(434,222108463186019),(435,108207531811626079386091558),(436,103365435662481),(437,1540357530223050834),(439,70730462473201303583596658),(440,594280739692182400133056815135),(442,1013430326574727322),(443,1013430876330541209),(444,1058470171944280203),(445,8043591158639566749851),(446,579423948543544575812401905778),(447,8634112174271025463430),(448,1085496168627699916),(449,123159932805150),(450,1585320400450592800),(451,98967590625448),(455,1080993118353195178),(456,8633778867209890963487),(457,1080993118353580239),(458,6494028618853308776584),(459,1013430327178707089),(460,1085496717980590253),(463,1558298803491692570),(464,8486484171882576412702),(465,1884275),(466,1504246261309063238),(467,8634067138824910782578),(468,1044962122310926407),(470,409860003831472150),(471,282280555681630791056298131488),(475,1657386792058101839),(476,1058469622188753101),(478,2147737626),(481,508965587066945553),(482,6862976957242795089937),(483,1013430325702008859),(484,487303293079914278590975320297710477918215),(486,132505849684173),(487,6936818041063652671602),(488,16174620825),(489,132506856317129),(490,8670983144970063986803),(494,1013431426891710658),(495,12987016787981905813536),(496,8892344074954895663298),(497,851276547377725456),(505,1085481873298555055),(506,1008902534335766561),(507,927848185665241222),(508,120410819158130),(509,8043483056851252797456),(510,120410684416114),(511,132506856153263),(512,311),(513,1085490665163071521),(514,7785349145),(517,71032472508618835846717597),(518,53332421509152),(519,481941791085035599),(520,1080922741420982302),(521,16443449524),(523,4169432590001696423969),(525,124807925784691),(526,8486511133002838695958),(527,7718322267),(529,12349464721),(530,1058472920723611783),(531,113259898937422),(532,129205166882862),(533,1085496168493621455),(534,1013431425616593053),(535,481918149437284378),(536,58488364539258045572883240244494811142),(537,188022394601494),(538,188022394503190),(539,126039150698878878786109499),(542,120403033063455),(545,188022998482969),(546,98967791960232),(548,11409866798),(550,83569393999902),(551,1013431425615945758),(554,123709018407064),(556,1085469775247900817),(559,1558296054712582170),(560,1558295504352788506),(561,104580717454789895864434714),(562,11812544679),(563,101716369547399),(567,123157450194977),(569,63779258458189),(570,927840490828922927),(572,702611573675876394),(574,134704470073458),(577,15052993577442286829597),(579,113262180384815),(581,208914457731101),(588,7718240281),(589,8633923006042299809964),(590,123709689503900),(591,63778184716348),(592,1657386792527913008),(593,1585320400450560032),(594,13892198475),(595,8265069143176409448470),(596,8043622688235273388188),(597,4169428086402069053473),(598,413),(601,557139213967941278391618232342),(602,7637605125092477960222),(603,1058470170803527726),(604,1585320401323098192),(605,1008902535140999201),(606,12987566294214371975200),(607,106394327545140722933628960),(608,13208949747144270299166),(609,8855450582408893153424),(613,1072090530546991801924535369734),(615,517973337956999210),(616,194620672491619),(617,194621209362531),(619,990912328773484659),(621,15705333875),(622,1008926168667389982),(623,123709756252314),(626,25502195772),(628,954878033860771985),(629,103365569912985),(630,1013430325702008986),(631,113259898847289),(633,10201292830),(638,128108608487631),(639,131957033337000),(642,103366643630194),(643,5503500319),(647,12765561280205473407007),(648,1058466322848432282),(653,113652309221987349571502152),(654,123709756670109),(655,53331682918429),(656,8892384612296458338472),(657,1425454),(659,1099002567986659442),(660,123159932780633),(662,199018853261347),(664,1085491219952844953),(665,277331515939561726010775109666),(667,130305752514731),(669,12349218862),(670,8265123232001669980187),(671,132505111224472),(672,1058470170333364358),(676,7158178972145177116786),(678,1558298803491651610),(679,8670987648569691291822),(680,1085496168560730313),(681,8892384607350803603625),(682,157232310509594),(684,1085491220019953817),(690,131957033541800),(691,1013430325701976209),(692,1013428676434567313),(693,1013428677307285661),(695,10201276446),(696,58639839069350577686233202),(697,203424281813093),(699,56630755057686),(701,262466865186225991416331452422),(702,68312389427989571186147442),(703,193520556802080),(704,1008926173499228190),(706,986399381619105906),(707,1058469622188712051),(708,1053940177192239187),(710,69521499696981051124736022),(711,8855495625552529318003),(712,9003029042994028437618),(713,6510305312),(714,11812593836),(715,70730646787462470421659686),(716,53332421574688),(717,56826525286097205055880275287808753670),(718,79172689879056),(719,131949248012400),(720,1711570176124485689),(721,1657421977235587175),(724,96217804775454),(726,32154296149512646684405254918941967258340066148358),(728,11812552750),(729,63779392675890),(733,128657893621806),(735,128653061865529),(736,432),(737,1751918947952836614),(738,126457730384006),(739,1769933346462318598),(742,1823976541990764550),(743,1841990940500246534),(744,15089887040847405711394),(745,196828017057827),(746,3449143),(747,3481969),(748,3514655),(749,3547451),(750,1630414672786972770),(753,3514649),(754,6510313504),(755,3318043),(757,1824012830304206920),(758,7718404188),(759,1747451636638908488),(760,193520556703776),(761,14499591230488700059682),(762,12617654318),(763,1711427238203187229),(764,111834493805477343605424178),(765,65894057876106442438860822),(768,11031603344631304355874),(769,1085496717980950733),(770,57181517660198),(771,6510215200),(773,579414578187675272741955616882),(775,3547439),(776,428),(777,1008919575893114911),(778,846779546363838579),(779,53332220182560),(780,31131906106611580174385174),(782,3547447),(785,132505044336785),(786,8855423550362076708897),(787,16174743697),(788,3758506006),(789,80273610948638),(790,62871116326991826624151697),(791,102816485163122),(792,102816485294194),(794,1053928081825964123),(795,50583642456090),(799,1080943082923106337),(804,104580127014836859749089308),(805,62129588469840),(807,62129319903257),(809,13208386732862775025702),(811,886435798775119739300476305455),(812,120409074057373),(813,424),(815,15100256337),(816,833260499332366352),(818,3514715),(819,1053922586415644778),(823,11677589535),(824,15705358563),(826,5906153503),(830,132506923425997),(831,120960977551443),(832,409625),(836,11585037196439035723823),(837,3416427),(838,3481963),(840,1360143715536330794),(843,123155504037921),(844,123159933321309),(846,1013423728632242329),(847,12765628834200219279389),(848,53332488683552),(849,1053944579131490442),(850,3449203),(851,102816485294234),(853,131957099700254),(854,1657386792460812368),(855,517972784979501082),(856,170431214903321),(857,8892384612298606084296),(858,17594266632214),(860,3383355),(861,4280081524847911829536),(862,53332488618016),(863,63228428640285),(864,936862529195171882),(865,1080992568462647392),(867,102816283861146),(868,7718240312),(869,7785349176),(870,1058466323049701515),(871,1612345298024603689),(872,8634112156672665083962),(877,120409073991837),(878,119861331779730),(880,420),(882,13825605679),(886,416),(890,990912329109028979),(895,126455582638214),(897,837765748428570769),(900,1472695771055865862),(906,34156176172663297475412002),(909,8855419042361449373723),(912,63779392733266),(913,6979633177),(915,8265123215508592926751),(917,12012945430),(918,930965972560829890170928300066),(922,810744151738097694),(925,8264952087524081369121),(927,1824012831176761416),(933,1837523630058872904),(939,1823983689890258962),(942,1751918948825358346),(944,30225322435874200030887942),(948,67706487500990677305663521),(950,132502963200081),(952,26391433527334),(954,120410483581133),(955,114363102470279),(957,1053962173465280650),(958,109411956121219791879364655),(959,517946395895013407),(960,71032730812578761746538634),(961,123709823770769),(962,11812544665),(964,11342651537),(965,12617949337),(966,12147990681),(967,436899196801646618),(968,62129319903288),(969,63779258589276),(970,53332219789341),(976,508960090113040416),(983,1085496168627806416),(986,4243260101441960509528),(987,11811659833),(989,6510305360),(991,4126059831139285923338622190640939315199574050),(995,111230030877608350300102686),(999,68010231800605601566949409),(1002,1008892083806928926),(1006,103911567269995),(1008,126455246938158),(1025,990912328639324365),(1030,3383655),(1031,16174653597),(1032,1035951067181686880),(1035,3449209),(1041,11745435801),(1042,8486484160886587252763),(1043,124806315090073),(1044,1058466873409683663),(1045,170428060811295),(1046,12349513885),(1050,1080977166776803358),(1051,8855473062466563088465),(1052,1080943081916342302),(1053,102264782659642),(1054,3481959),(1055,11142315362309506465839),(1056,13356040359),(1058,66498447057536491931697290),(1063,3547423),(1064,129205167055014),(1067,113262181335184),(1070,13960339527),(1071,203417369403451),(1074,123708951281809),(1075,13208949747144269807646),(1077,1433773),(1078,8043483027159472398353),(1079,8670879545684550647964),(1080,129207314809039),(1081,1008892088638775327),(1082,4243188036700492759072),(1084,3514721),(1086,132506252411081),(1087,3514703),(1088,13651572478436390092816),(1089,1441849),(1090,842269347316768798),(1091,8486511176441534398497),(1096,927843789497827386),(1100,2810167),(1101,12766128796985944072270),(1102,3449175),(1107,11745468573),(1109,3416445),(1111,132503769120943),(1112,3416411),(1115,1035907082286850064),(1116,126457260597382),(1121,85771571437601),(1125,10551803340134145040406),(1128,981897980947316763),(1131,127007553347719),(1136,132502963200105),(1137,1035947767102824487),(1138,851282596570955932),(1139,130307833036972),(1140,102816753819802),(1142,8633918497494601515146),(1143,8265123183072328810526),(1144,29922832695026112912244742),(1145,206715971444761),(1147,1507389),(1148,203417369329714),(1153,1612345298024710191),(1154,1711431637323751453),(1155,129207784136843),(1156,129207314800838),(1158,1693415589211209784),(1160,123154966773807),(1162,12685009069),(1163,11745444009),(1164,873778601320824878),(1167,16174669994),(1168,481918149437308975),(1169,16174776465),(1175,1085491220020134095),(1179,13825851536),(1181,3449191),(1187,83569796571166),(1190,1695939),(1191,1482928),(1194,12617941144),(1196,15101264077),(1197,15101173912),(1198,102815948423322),(1199,1507501),(1200,15101296841),(1203,16174768301),(1205,12987016787981636984849),(1207,11745443985),(1209,8634062630277010899082),(1213,3473467),(1216,188022394576903),(1218,132506990739625),(1222,1396179110363332646),(1226,63779392675865),(1227,63225945612314),(1228,85772108693537),(1229,13893156939),(1235,1085466477786767390),(1237,12987016787981838319633),(1238,12349415569),(1247,12550865053),(1249,86446682442475195184496672),(1251,1035951066040360999),(1253,172627285418026),(1255,132506252337354),(1257,128108541304966),(1258,132505044304017),(1259,3514711),(1260,1053939631262097546),(1262,123159127523375),(1263,188022394601503),(1264,927843788289327131),(1266,1711431636585504828),(1269,98967590600734),(1270,13208386729564038815782),(1273,1085496168627437740),(1274,12416573609),(1276,102816753819818),(1277,101716571013289),(1278,15033630809),(1280,8265123232005697019962),(1290,127005338452103),(1295,132506252288153),(1297,132506252353583),(1298,15503081502),(1299,15637799081),(1304,8633913992795529773191),(1305,1612345848116142127),(1306,11812593703),(1311,129207314800841),(1320,124806650757288),(1325,102816686415902),(1330,126457662201886),(1332,1396179110363332630),(1335,1035941169227751463),(1342,1008885483583037465),(1345,170428060712991),(1348,1008919572671488031),(1352,12617900177),(1356,13208805619304965660710),(1359,1842027227001487394),(1362,170427658133545),(1366,1085496717913841871),(1369,123709555335313),(1371,8634058125025498710151),(1373,544755279439176704206725947536),(1374,123709756661965),(1376,851277098341736487),(1379,13826023471),(1380,11812593833),(1381,132505043869801),(1382,132506722099345),(1383,911196412949700897872745807919),(1389,132506252443793),(1392,71032989121046137443836038),(1396,1612345298024783919),(1397,131951059927087),(1399,1245207),(1400,927825089276403736),(1404,7600869300870536618015),(1406,131955220676655),(1412,25233760344),(1414,8080601748622762098766),(1415,129205704016046),(1417,995412625906122888),(1420,1080992567254687822),(1422,1666395090623094843),(1432,123155772473377),(1433,12550774929),(1434,981883686357368922),(1436,927827291655610446),(1449,102815948316811),(1453,8855450578559863816336),(1454,981868291314892833),(1455,6641625096038930120737),(1464,123157785288762),(1465,1035941173657387039),(1466,208919893794908),(1467,1035913683047555097),(1472,131956428636249),(1473,837748700830187551),(1476,119857236893723),(1480,1080993118353318063),(1482,203417369329699),(1483,104580717400684026562592794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45411e858f0c25 0xcf412c877f0a46 0x8f408a405d8196 0xcac03480350dd2) (w 0xd630887670196 0x17141da802900d5 0x1f0c1b988711212 0x1f8c22b8811006a)) (q (w 0xd9a014c4ad0d26 0x1cc03689dd02e2 0x148c20e89c704ae 0x1b8449d805d0052) (w 0x149400a87e30fce 0x60c06580190002 0x45411e80b2802b 0x9643bf85230556))) (q (q (w 0xa60c180150196 0xa5201ac15f02c5 0x70c0c7828f0f6e 0x1b842ea821b043a) (w 0x1b64255863e80bb 0xd402e823d0dd6 0x54201ac0cb02c2 0x110433a832508ee)) (q (w 0x1ae30886650fae 0x1d84059c1f50081 0x181436784e30562 0x31c0b7825302e2) (w 0x1ac0cb8297052a 0x148c1b8807300da 0x183c01482c3006a 0x1b842e085d51276)))) (q (q (q (w 0x32c00c80010a4a 0x158201ac183002a 0x8f440886e90102 0x12b4349805d0442) (w 0x714367876080d7 0x95c14a877102e2 0x271c039806d0452 0x24ec0358523083a)) (q (w 0x14f437080290baa 0xd43ef87e30fce 0x640008525002a 0x22e2000c1830196) (w 0x28fc48481cf003e 0x28d414b4015929a 0x64065858c803f 0x22bc48a80de8053))) (q (q (w 0x8740c782950532 0x1b842ea80290436 0x40658019047e 0xd61ed83f28053) (w 0x189a035c8e1099d 0x45614a80818532 0x1b842ea8241031e 0x54c03782ec82a3)) (q (w 0x155429186110bb2 0x23420b1c6110bb2 0x60e0a9807700de 0xf6c10385430d81) (w 0x155412681c90306 0x148c30885d902c6 0x954165892082c7 0x28c01481628307))))) (q (q (q (q (w 0x175400f40298002 0x14a430b401f8dc2 0x25341f98511076a 0x8fc01480cb0b1a) (w 0x41407780190002 0x2040744163877a 0xa5c2a788e28103 0x17540a9852303b2)) (q (w 0x96419e81050dc2 0x93437582e881d3 0x263414c827305e6 0xb24033875d0422) (w 0x17540b681c7038a 0x9643708097132e 0x58c07480010a46 0x3a435a80190052))) (q (q (w 0x25e00c81630052 0x238c3738acb09ed 0x1632074c82511a2 0x5c407480190a22) (w 0x1b8449d807300ce 0x3bc03b85250032 0x148c082810101fa 0x58c04b80cb161e)) (q (w 0x32c35a80010052 0x81c4af88e68053 0x1ba414c8221079a 0x19c4e38a83107e) (w 0x148c2ea860f13ba 0x28c02186e10b82 0x14f400c87e30002 0x15dc0e640978052)))) (q (q (q (w 0x1f8c3d881ad13fa 0x732074c0cb0032 0x25c074852300ee 0x3bc079853d0e52) (w 0xef401487b10002 0x11e00080470053 0xbdc4a789f50629 0x188a04bc23f04ea)) (q (w 0x5cc37787c906ba 0xb24039806d05fa 0x154217807704ae 0x17042ea860f029e) (w 0x28c04b85230dc2 0x58406580190002 0x1c12074c0470052 0xa8c01a89fd0aee))) (q (q (w 0x253c19188870976 0x32c11f827503aa 0x4060a7802881fb 0x1b3c17882c90561) (w 0x31c14a81710532 0x1f243e28a6f049a 0x1b8449d85d50dca 0xd3c01888b882c7)) (q (w 0xf6c56683b10122 0x5b610286ef049a 0x138c0bd80b30561 0x94c36786050eae) (w 0xa5c14a817102de 0x58c0b68197018e 0x183c03b807300da 0x1b842e085d51276)))))) (q (q (q (q (q (w 0x148c08080b38196 0x11c074852501fa 0x400c816102be 0xb2414740478052) (w 0x183c0e4814f05fa 0x1b842e085230baa 0x1f8c06580a30086 0xc8401a84a68087)) (q (w 0x8fc07e8a7d02ae 0x2ca01ac7e30196 0x148c20e825900ce 0x10c2928101006a) (w 0x6401480cb008e 0x96c0e540018002 0xd742bc82ef0a56 0x11c4235846d07d6))) (q (q (w 0x1e6409483df0f36 0x1a9425686690f3a 0x1e9c376868b0dc2 0x1e8c3d2802f0da2) (w 0x120a014c0190002 0x165c4f68353068a 0x63c03d85cf021a 0x13c05386a304b6)) (q (w 0x19a43ac879f08ae 0x82c370893b095a 0x1e9401786d1008a 0x7c201ac39b0f46) (w 0x170c4b583530896 0xd43cd80ff00f6 0x54c01780290736 0x1d643cf86d1008a)))) (q (q (q (w 0x19a43d2879d0f46 0x43d38019095a 0x312014c0ef0416 0x1e7c3cc87a103d2) (w 0x21fc25686690eb2 0x1e72017c7a70c22 0x1ea01ac00100de 0x19a4021c9ab0036)) (q (w 0xd43cd80ff095a 0x32c01f802f0736 0x1e743d187590052 0x82c00087a70032) (w 0x194c3d24029877a 0x1e8c0cb86e11276 0x9b412e40358032 0xa54039806d008b))) (q (q (w 0x11e06586b5052e 0xa42918197006a 0x6437085d50f46 0x1e7413b80010f4e) (w 0x65c02340298002 0x437085d50f46 0x11414a40358032 0x1b7c0c78063008b)) (q (w 0x7c01f8151043a 0x148c11f80cb0d6a 0x437085d5006a 0x2b3436f40358052) (w 0x195c24380670a16 0x1ac4f640478032 0x87410d818f0386 0xd40238523047e))))) (q (q (q (q (w 0x1b8449d87a50f46 0xd601480190002 0x65c023c8830529 0x32c36f8523049a) (w 0xa401a8161012e 0x643d186e10baa 0xa5a014c0010f3a 0xfc0cb8073008a)) (q (w 0x6c0f585ac806b 0x14443cd80ff006a 0x3bc017803f0736 0x19a42ea80cb0d6a) (w 0x1e5c3d384ad0dc2 0x643d187590f3e 0x6e01480010f3a 0x2dc426583310ce9))) (q (q (w 0x148c11f821d031e 0x170435a85d5006a 0x400c87a30dc2 0x1e9a00dc0cb0036) (w 0x1e8c3ac879f0956 0x43ce801b0032 0x1b842ea8114805f 0x3f4022c523032e)) (q (w 0x57c06586df005e 0x643d1801b02c2 0x6e01480010f3a 0x1e743d187590085) (w 0x1e6c07f820b0cd2 0xa407787970a22 0x12b435a803f0736 0x32c00080190f4e)))) (q (q (q (w 0x92c14f8700805f 0x148c0cb8121052a 0x1e5c288813b005e 0x176400d80290f46) (w 0x3bc37085d50c22 0x6400080cb0d6a 0x8f4218801e805f 0x1a403a85230dbe)) (q (w 0xfc0178799090e 0x1d643cf80cb0d6a 0x12b4334801b0f3a 0x43ce82770002) (w 0x28041b9811c803f 0x77c1da86bd08e2 0x8fc0d6821b07e6 0x1c04014801f0f3a))) (q (q (w 0x15ea017c001017a 0x1e6c3c7854d00da 0xbc291854f02a6 0x14943ce87590736) (w 0x199400d833d0052 0x30c06480190c22 0x253c06d401b8002 0x8fc03486df0f12)) (q (w 0x1c0400f80290f2e 0x400d8799017a 0x400d87990cde 0x8740c780468037) (w 0x1b842ea801f047e 0x142c54c401b8036 0x19c36f8acd07b6 0x6c2918197090e))))))) (q (q (q (q (q (q (w 0x643d186e11276 0x11a00dc01f0002 0x1b7a014c6e10baa 0x6141fa80cb008a) (w 0x7c00d81610626 0x43ce80190f46 0x187401a81548003 0x193c380401b909e)) (q (w 0x4ec34e883b003f 0x32c35a80ef0a22 0x17643d187970002 0xc8a017c0190c22) (w 0x2a440ea819d04fa 0x10e0d28423047a 0x1dc03485230dbe 0xbe00c802f0f32))) (q (q (w 0x1e9a022cabd0029 0x634135402f805e 0x64c00c804480d7 0x32c03540458002) (w 0x193a035c001008a 0x1c6c4128707088e 0x1ac03dc6b5075a 0xbc00c80450196)) (q (w 0xbc19686b4808b 0x11606580450a46 0x87c0e188f7055d 0x29a414b8299031e) (w 0x176c37085d504b2 0x12cc291806b8b82 0x1c6401d40978002 0x2dcc05ec7250167)))) (q (q (q (w 0x115c000856709be 0x30e00c86b501de 0x30c27680bd1385 0x1ad42ec80ef01e6) (w 0x2bc22b80190c22 0x85a04bc0970002 0x25c05ec6b5065e 0x30e01780450196)) (q (w 0x209446887630075 0x31600c86b5075a 0x11406580970186 0x109c486402f805e) (w 0x1163e687c909de 0x1b7c02f83e7011d 0x8fc1cc837909da 0x1ad429180ef00d2))) (q (q (w 0x2ab43cc80cb00ee 0xcf43018001015e 0x25a047c02f0032 0xbc556808f0196) (w 0xec3cc408f8002 0x115c00c87590f46 0x32c000802f155a 0x2ab40658097011e)) (q (w 0x201dc02f0002 0x4da047c02f030e 0x1e6c30880cb13ae 0xec00c87a30f32) (w 0x32c05e4097811e 0x25e04b808f0076 0x2be004800f0a81 0x1b7c11f813915b5))))) (q (q (q (q (w 0x6c09d80690a46 0x18442e080cb0bb2 0x6400087a30f32 0x2f406580c4817b) (w 0x25c047803b005e 0xee18580ae805f 0xe5c36f402f805e 0x1e642bb80690872)) (q (w 0x6406580010f46 0x79455e8084811f 0x409a81bc812f 0x1a7443640af805e) (w 0x2aea05ecb5d0dce 0x20b416e895b05a2 0xe2061c69d0ad6 0xddc150814905a2))) (q (q (w 0x8dc0618999093a 0x2f4082805d0676 0x25c06581d5026a 0x10e442e84348073) (w 0x31606583d91566 0x8a436780410561 0xa5414b817104da 0x1bac36c88b7018e)) (q (w 0x1cc0338aeb0dde 0x31405e810500da 0x187449d80390a46 0x170437089d70c1e) (w 0x25c06585250c22 0x1c4c3c8870e8073 0xf8c11b815d1106 0xe405740418566)))) (q (q (q (w 0x64000802f0326 0xb9a01cc001030e 0x27ec0e1828f013e 0x9f416483230aee) (w 0x2a4411e80450872 0x42b383970846 0x18444eb808f0196 0x27e00c84ad0d52)) (q (w 0x208c15080e30cc1 0x124c1ab89990142 0x1324262895907d2 0x7e424989988143) (w 0x10cc1f583b9066e 0x75404f80a10872 0x275c0c980cb0002 0x27e01780390c22))) (q (q (w 0x159c057c0770089 0x6425686a90002 0x27c29140c58dca 0x261204fc039018a) (w 0x27ec1fc84690a6e 0xc8c0f683e10382 0x75429f82f9129e 0x31e0008531047e)) (q (w 0x31c29180dd0dc9 0xe40c98001013e 0x10e00c8042813f 0xe3a063c3c50dbd) (w 0x209c3c68823070e 0xfb4375835e8193 0x1d431b850f00d2 0x6ec2e9833f08e2)))))) (q (q (q (q (q (w 0x1145ad8337020a 0x19944eb895b16ba 0x24ec25686a90c22 0x8410f40758dc2) (w 0xb2414781c3004a 0x3e402e833b0f16 0x10c06380750192 0xbc065800103aa)) (q (w 0x8601c8019013e 0x12b4354834b015d 0x14941b88486804b 0xbe00c80390326) (w 0x8601780210a45 0x8411f81d50b29 0xe401080dd126e 0x1cba010c03b0002))) (q (q (w 0x3bc422402f82b2 0x32c1e584150d6a 0x1314091804f026a 0xe60008493098e) (w 0xe43cc80cb0aed 0x424984c50872 0x1772021c0190f46 0xc940bd83b30a8e)) (q (w 0x97436885970d9e 0x108c36f80630b9a 0x63c14a829904da 0x1ad404d80f10d46) (w 0x187402780cb014e 0x1a2c370893b0b82 0x1e8c3ac879f0dda 0x18e01087a50032)))) (q (q (q (w 0x8f40d2886b1461 0x18c3cc80690dbe 0x643d380430e3e 0xf1c35a40438042) (w 0xdd2031c0010196 0x406586b501de 0x8ac05989e08137 0x32c35a88cb00d6)) (q (w 0x6430885d908ae 0x10e04d80630086 0x229c20a80410095 0x7e426389990246) (w 0x79455e87cf0872 0x741b74041826a 0x18742118a91047a 0x200c19b401d8bb6))) (q (q (w 0x10e44ef83eb003a 0x275c2e084c5098e 0x159c381401d8c22 0x7e443580a080c7) (w 0x124424980631332 0x10c020808f003a 0x7601080190002 0x32c00081350699)) (q (w 0xe600e85230072 0x8bc0c5815d0e21 0x640108001037a 0x19d419288650196) (w 0x79455e843903f2 0x7429180010072 0x7600e8523018a 0x10e41c5867f06d5))))) (q (q (q (q (w 0xe626284c7066e 0x131c22a83590f5d 0x1061eb853103ca 0x10e000801d0042) (w 0x258411d80d706f9 0x10c000801d0926 0x8fc06c40638042 0x742988459126e)) (q (w 0x7603180010086 0x7e3d1801f0f4d 0x1dec02980030dfd 0x22dc0c082948007) (w 0x6fc001852300ce 0x170433a861d064a 0x1a742b580cb0872 0x8400c801d0002))) (q (q (w 0x10e07c83bc8007 0x1c1a031c003003a 0x117c32481f902ae 0xc941d5835d071a) (w 0x1e0c21c84710cea 0x7407c83d91566 0x1ae00086110cca 0x21ac1ae80df02d5)) (q (w 0x8bc238852308be 0x26641c881bd06ee 0x1844332806b017a 0xc07c80630196) (w 0x8400c801d0002 0x10e403d801e8007 0x741a5856915de 0x2342031c0190002)))) (q (q (q (w 0x32c0aa85fb1706 0x1764001801d00c6 0x20940b440638c22 0x148c2bb801f047a) (w 0x15a401280450872 0x1aa4001801d0696 0x40658019095a 0x960638890803f)) (q (w 0x229c411878d01cd 0x7c012885700ea 0x6400e800100c6 0x7402180198006) (w 0x23945608294803f 0x108c548823d0532 0x148c088848680c7 0x32c2e0861d00c6))) (q (q (w 0x18e00c80030042 0xfea035c4370f81 0xe44012806b00d2 0x6400f86ed00c6) (w 0xe00e80210006 0xbdc2a9827d0549 0xf9c1268adb05f2 0x17ec5c1401984f2)) (q (w 0x174063401f83f6 0x963728523047e 0x641a8801f029e 0x401082790196) (w 0x10c00cc003003a 0x374012401f803a 0x40c3801f0196 0x7400c80f90006)))))))) (q (q (q (q (q (q (q (w 0x1b8a001c94d0003 0x1dc034852312de 0x3c00480130346 0x6400187aa8033) (w 0x16a42c040018002 0x1e42e385de8007 0x42400bc0170033 0x25439b873d0e8a)) (q (w 0x7603e839b0002 0x6bc11283c90451 0x9b412c82ad0d22 0x148c0cb8295052e) (w 0x1d143a880030212 0x1d2439b873d0e9a 0x170430e860f0002 0x1cf200fc6e11276))) (q (q (w 0xaa414b40218002 0x150c1c181970b7a 0xc12682070a46 0x1874000801f0e9a) (w 0x8425686b70b82 0x14445c4801d0a4a 0x2c7200ec0ef0042 0x7e27880cd0606)) (q (w 0x7c14b81950031 0x41c08480030a46 0x96428887451712 0x1874292801d144a) (w 0x8437086a50b82 0x3bc39b839b00fa 0x8f40f3401d8002 0xfc04a8016803f)))) (q (q (q (w 0x20fc1108047002f 0x7c012c523032e 0xe6c03e8021009e 0x43a6874f0e6e) (w 0x2e2400180248087 0x1874307874d0086 0xe6c03e80210b82 0x400e874f0e6e)) (q (w 0x5e1cd8016804b 0x10e000873700fa 0x6542f985df00f1 0x1a2414b82cd0322) (w 0x176c0e489cb0c3a 0x1761fc846a808f 0xca424a804704b2 0x1cdc3a485c1007e))) (q (q (w 0x3bc01085230002 0x11a01fc39b00fa 0x3dc18e87370e92 0x148c021803f0e2e) (w 0x842e0804f003e 0x43a7839b00fa 0x439b8016807f 0xa1c2d2849e802f)) (q (w 0x65414b82950552 0xc29180170032 0x1d145c481070212 0x21e400e8025007e) (w 0x842e0861d0c22 0x1d1c39b839b00fa 0x6d442040038002 0x8f410e853b1212))))) (q (q (q (q (w 0x14043a640178416 0x148c2a784cd1206 0xc9400086e11276 0x153200bc909002e) (w 0x184433284dd094a 0xc00b87450e8e 0x110425a40178002 0x183c3a682fd0512)) (q (w 0x439e85c10c3a 0x15421782c9027e 0x439e87470d5e 0x7c29180a30006) (w 0x74a001c017009e 0x7c54889f504fa 0x15fa00bc5230a76 0x21e400087470706))) (q (q (w 0x1be2001c0030c22 0x1afc47987170b52 0x1aa400cc5230b16 0x439e8747095a) (w 0x179c030810a803b 0x2a9447c817b013a 0x1d2437086a50c3a 0xb3416781830e6e)) (q (w 0x17042ed82590d12 0x115c00e80010e7a 0x7605180010dae 0x1dd411f81410701) (w 0x4fc30383b51072 0x1d2a00fc0010a46 0x174435e8617087e 0x20fc11182270106)))) (q (q (q (w 0x1cdc3a4860f0e9a 0x439e81c91396 0x20e2010c5c10bb6 0x181c0e783b5051a) (w 0x11ac23683f906da 0x7c01085e508e2 0x28c36b80ef003a 0xc000874706c6)) (q (w 0x1aa43578018803b 0x4fc0104019895a 0x28c00e8019003e 0x1cf43a386d706c6) (w 0x1792001c0030002 0xc00cc7470706 0x26ac3a840038002 0x165200ec7450dae))) (q (q (w 0xedc17f401f847e 0x10ec1df83df0656 0x1e344d34021887e 0x1c5c37c8025901e) (w 0x1aa42c586bf11e6 0x18b417c403f8d72 0x10e1da8923049a 0xc00088350c0d)) (q (w 0x23ba023c0010e8e 0x110425f4055906a 0x9642c585b280c3 0x17ac20386a080c7) (w 0x15d426886770e7e 0x1d24251858b11f2 0x21e41c286e10d4a 0x7c291406b8c22)))))) (q (q (q (q (q (w 0x253c0fe82f6803f 0x1cd203ac23f123e 0x934040407983aa 0x1d1c14183c10dae) (w 0x1d1c3a180470882 0x1ac2001c0030002 0x1e82023c65d0c3a 0x226409840218042)) (q (w 0x2b2403a407b8d62 0xe5203ac523047e 0x21e403040338066 0x134c17740618c22) (w 0x1cfc1ce832b0cee 0x181c220857f075e 0x20630888790946 0xe00087410005))) (q (q (w 0x20e37c844d0931 0x25a047c4470931 0x80a04ac0010e82 0x251c4338567041e) (w 0x1d443a6850d0e82 0x175c04a80010e86 0x439e897b107a 0xddc24e8048812b)) (q (w 0x1d0427980978d3a 0xb3c23c409b8e8a 0x86406481c30e2e 0x63c266852303aa) (w 0x251c43384c11466 0x2543a2809b0e86 0x1d344bd850d107a 0x256000873d0ea2)))) (q (q (q (w 0x26e358850d0e25 0x15bc116829f0059 0xddc36b86f915de 0x122c238848d0f06) (w 0xed428e87170bee 0x1aac28686ad0942 0x1cf43a8874d0e9e 0x178c00087490e6e)) (q (w 0x12b435b86930c22 0x27605b8376805b 0x15ac37c84390c9d 0x1d1407d87170d3a) (w 0x1cf43a8874d0e9e 0x176c30886650002 0xb425686b70b82 0x1242288946805b))) (q (q (w 0x10441da84c70992 0x1d343a787430a1a 0x8f4291409f8ea2 0x4016809e8143) (w 0x253c03c8946805b 0x37449b874d047e 0x251a03cc0010e86 0x2be00080a78a62)) (q (w 0x3ec38b8279128d 0x61c3a180af0e8a 0x12b433285db0d6e 0x1d343a786110b82) (w 0x1be2057c0010e7a 0x22c38b40b38d02 0x159c19b84710926 0xfac1dc86810df2))))) (q (q (q (q (w 0x289412c83d502ce 0x1d12045c0010e7a 0x1cf42c5808b00c6 0x4fa045c001144a) (w 0x1be405bc29f0d92 0x40f28439013a 0x4fc3ee82f6817b 0x1622062c3c30442)) (q (w 0x1264219840504a2 0x2bbc37c84390d02 0x31436b8567072e 0x1d3c3a880bd0e86) (w 0x2f6000861113ae 0x3ec38b869d09e5 0x1c5c2d484f2818b 0x1d0c3be80fb0a46))) (q (q (w 0x1cf405e8745018a 0x1844332874f0ea2 0x12b435b85c10bb6 0x2f600086ed0d16) (w 0x148a063c1dd0a45 0x8fc29140c98342 0x3660ed852281af 0x148a06dc2370a45)) (q (w 0x8e429140df833e 0x39e10a852281c7 0x148a074c2330a45 0x82c12740f1922e) (w 0x3de11a852281e7 0x148a07cc31b0a45 0x1e0429140fb863e 0x406428852281fb)))) (q (q (q (w 0x148a082c33b0a45 0x6742914107944e 0x42e18785228213 0x23b2086c3cf0a45) (w 0x82c30541118416 0x4762228522822b 0x148a090c2930a45 0x82c24d41299046)) (q (w 0x4de10589d88263 0x148a09cca150a45 0x2214291413b90d6 0x52613385228283) (w 0x148a058c0b10a45 0xc9c291414f9722 0x58e2b8852282a3 0x148a0b4c3ff0a45))) (q (q (w 0xc44291416b834a 0x1d2439b84aa82db 0x5c63a3874d0ea2 0x21ba0b9c0030002) (w 0x230c491862704fa 0x520bdc001004a 0x560b983a30cfa 0xd7446180430749)) (q (w 0x251c000817b004a 0x21fc00a874314ca 0x1d1c0b9874d0c22 0x153200ac0030002) (w 0x5ec012835d1712 0x22c400087450e7a 0x543a284f30dda 0x43a3800302e6))))))) (q (q (q (q (q (q (w 0x1d1c00b8402802b 0x1dd435940178002 0x1fc1e986d707b6 0x1d3c3a68017107e) (w 0x1cf400a85c10c1e 0x960b980030002 0x7c0b6820901ed 0x16f200fc0010e8e)) (q (w 0x173c0fb82cd0e96 0x272c289851511e2 0x20fc5198ae900e2 0x264066801f0392) (w 0x1d0c1b5894703de 0x1d343a48737004a 0x183c25686b70e9e 0x24ec44e85c10bb6))) (q (q (w 0x110439e80150dc2 0x5cc00180010e8e 0x24401189d2804b 0x1b5c1ed89d5159a) (w 0x5c41f822100fe 0x1704307874f0e9a 0xc000873d002a 0x1c42cd401782e6)) (q (w 0x103c4c0801f0776 0x1d0c53289470402 0x5cc0128745002e 0x1d1c3a487370882) (w 0x12b4334874f0e9a 0x5400186e1113a 0x1b6425540158002 0x1f0c3e280ec802f)))) (q (q (q (w 0x8e05085b0803f 0xa6c2d083ef0e29 0x175c0d885170d6e 0x105c25686c902ce) (w 0x96220825912f6 0x162c012803f0ea1 0x1d2439b873d0006 0x400a8a250e8e)) (q (w 0x5642f87448007 0xc1b9803b0255 0xfe05e8002804b 0x10e01280010e82) (w 0xf744978439016d 0x10c29885510df2 0xc01280010e82 0x2742df86c88087))) (q (q (w 0x1c63dc81e50872 0x1fe00181870129 0x1fc01280151449 0x439e86e10d4a) (w 0xc0c3802c802b 0x10c0628744804b 0x439e874f004a 0x184433284ad0d6e)) (q (w 0xc00a85c10bb6 0x22c0014015929a 0xc03c8094804b 0x1d1429880b28087) (w 0x2894012825900c6 0x1cf400a80030086 0xb2012c03b0002 0x1d040018025015e))))) (q (q (q (q (w 0x9401f802d8002 0x402485588077 0x94001803b0aa2 0x1b241d3403f805a) (w 0xa7c262823b0872 0x542a883dd0df2 0x94001803b0002 0x1d12001c03f005a)) (q (w 0x401f800309e6 0x1122000c0010e82 0x13842ba4003831e 0x1543a3401589ce) (w 0xb61088296804b 0x161c1b9808505c5 0xac02483488077 0x275c15a402b8e82))) (q (q (w 0xa9c000403f8c22 0x419e814e8087 0x18c40788a508093 0x40a780c7036e) (w 0x10a400040558092 0xe001865280c7 0x1e6461815b0281 0x1fe3f186c3099d)) (q (w 0x2042c6db0001 0x4142d8407980f2 0x1fe03f87e48117 0x2048c2610001) (w 0x31c000409585ae 0x2be2a480008133 0x2059c11b0001 0x45c00040b78232)))) (q (q (q (w 0x31615e8000817b 0x2063c1130001 0x43c00040cd85b6 0x3de15f800081db) (w 0x2082c2c50001 0xb1c000410f8582 0x45e0e880008227 0x206cc0d90001)) (q (w 0xadc000411985b2 0x4ae0eb80008237 0x20a0c2bb0001 0x259c000416791d2) (w 0x5ce0f0800082db 0x20bdc5850001 0x257400041818352 0x3f607e80008307))) (q (q (w 0x2080c1010001 0x27e400041858426 0x63636680008317 0x2055c0ab0001) (w 0x2c3400040bb8176 0x64e59980008323 0x20cac9bf0001 0x42c000419994b6)) (q (w 0x43608680008217 0x2088c1110001 0x12a40004115822a 0x3860708000833b) (w 0x20cfc6150001 0x9c400041218242 0x69617280008343 0x20d4c6c70001)))))) (q (q (q (q (q (w 0xa2c00041ad8816 0x4c60988000835f 0x20dac4b70001 0x141400041b78afa) (w 0x6f613180008377 0x20dfc25f0001 0x18c400041c18c5e 0x5260a48000838b)) (q (w 0x2058c0b10001 0xb7c000414f829e 0x72632c8000838f 0x20e5c6a70001) (w 0x294000415182a2 0x4ce0998000814b 0x2005c0430015 0x144000416382c6))) (q (q (w 0x5a60b4800080a3 0x20e6c0430995 0x10c01a400196a6 0x6e021801a806b) (w 0x72c0c280f10239 0x3c607d81088087 0x33408581c1021a 0xff40db410b817a)) (q (w 0x424086c151015e 0x45c0e0838701b6 0x2a438b418581b2 0x42c0c280ef0aaa) (w 0x1704334884f0b76 0xe8c02a8671095a 0x38e0718108836f 0x1d243a180810e9d)))) (q (q (q (w 0x2060e18457087a 0xe8c045c1c50115 0x17d20dbc1b70213 0x42c0c288c30282) (w 0x1540db83a30ce2 0x15608480550b76 0x27ca085c12700f1 0x11041b54127820e)) (q (w 0x6de06b8520830b 0x1540b481af00a9 0x6be16480f680ab 0xe1a0e8cab70295) (w 0x9ea0e9c2a10546 0x1dea0eac7d70a8a 0x275c2208231064a 0x1fc06c80550c22))) (q (q (w 0x75e19e814f0386 0x11041d080cb007d 0x75c19e814f00fe 0x75201fc0550386) (w 0xb2408240038006 0x167c2fc89e504a2 0x28c2dd80030fb6 0x12b435b833d029e)) (q (w 0x1b84352865b107a 0xdfa01fc055007e 0xe1c06d807f83a2 0x45c05880550382) (w 0x416021803f0132 0x414030c05500c1 0x2bbc0f7804483ab 0x4a41c341d7840a))))) (q (q (q (q (w 0x7540eb81170382 0x12b430886a913ae 0x59201fc105007e 0x60c082c8c30ed2) (w 0xfc0ea81cb0342 0x70c04c8268807f 0xfc03185ba8397 0x6262c58188807f)) (q (w 0x20e40e980a105e1 0x1541de858109ba 0xfc0a0811701de 0x75e2aa875083ab) (w 0x26433a832500a5 0x1d34255875080a7 0x110458480530e6e 0x1540ea84ad0d52))) (q (q (w 0x28c00181d680a7 0x20f42e0884f01de 0xfc02980490cb6 0x2adc224404980aa) (w 0x22a0eac0f7015e 0x18fa024c0530092 0xbdc41e80a10006 0x21c05180cd0cb6)) (q (w 0xe085833d029e 0x71409d80cd0209 0xc0e3805503aa 0x15405880530092) (w 0x3f2024c0610007 0xe7c3e44053920e 0x151429684ab0fae 0x196c34686110cca)))) (q (q (q (w 0x1d440a687cc80c3 0x110458480610fee 0x12b435481c7000a 0x154001804901de) (w 0x168c0e84003807e 0x1a4c0e386c306fe 0x1f8c3f380b1095a 0x402024c0550006)) (q (w 0x196c41e84f7031e 0x1f8c2dd8053099a 0xc02487e71022 0x1f02001c055007e) (w 0x71c0b4403f84ca 0x49c0db40038006 0x3b40bf404981ae 0x3c408e4055818e))) (q (q (w 0x48c3bb81ce80c3 0x176247805c8117 0x10c078c0d90219 0x18e1d180630ce2) (w 0x45c07ec1c100c1 0x18e02183a300c6 0x41606d84650295 0x1e2a085caef05f5)) (q (w 0x47607d810d812a 0x1fe06c809900fd 0x114034816b0da9 0x2bbc01f86b501ea) (w 0x12b43548163019a 0x36c3c2807f013e 0x26408b81c1070e 0x3f400180630746))))))))) (q (q (q (q (q (q (q (q (w 0x45c02481170746 0xdea01fc0430132 0xdfa022c1c501b6 0x11f40304049823e) (w 0x54404583f90a4e 0x45c33880b7157a 0xfc1d181c7018a 0x52427940618006)) (q (w 0x1d1428682910442 0x1840eb81b30e9a 0x184425685d90d26 0x10ac0e3803f01de) (w 0x18608481c70006 0x18442ec8555013d 0x1840e380ef0006 0x29c3a14063807e))) (q (q (w 0x18407783bd0e9a 0x18e0018063007e 0x1d145cb865f081d 0xef43a6874f0e86) (w 0x71c03186110cca 0xc01f80ef00c2 0xe1c0948998807f 0x45c0e08133026a)) (q (w 0xe8c001803f0086 0x2f41a3899880c3 0x30c0244063957a 0x4d403181410372) (w 0x5244cc40498006 0x1240ea80cd008a 0xc09a813b00c6 0xfc05883a300c2)))) (q (q (q (w 0x38c4cc4045838e 0x70407883870252 0x1260dd81190266 0x4a44cc80d5006d) (w 0x124402481130612 0x4cc0e0805d03c6 0x672024c1bb0232 0x4cc08c8049020a)) (q (w 0x19c400181c10376 0x1261d181c7007e 0x17d4030c11d1331 0x2f40a0815105ee) (w 0xae40264063816e 0xdbc2fa80ad050a 0x3443f080b8809b 0x275c01c849107ba))) (q (q (w 0x2dc0b480450c22 0x1344cc8063038a 0xfc00181c70746 0x12a01cc049017a) (w 0x9fc4cc895b0b22 0x6e417a878b0502 0x45c06281410bea 0x14407c80f6808b)) (q (w 0x16c2026c0ed019a 0x2664094819d01d2 0x1140e28023009a 0x19c401f80030072) (w 0xe02483a3038e 0x23405f83610c69 0x2dc05983f68073 0x37c06d814a807f))))) (q (q (q (q (w 0xc08b8095070e 0xfc42834045821e 0x18444eb82310a52 0xd5408384fe8093) (w 0x32419c83b10a12 0x1160228112809b 0x116022811b03fd 0x10a03fc47100c9)) (q (w 0x11fc0464043808a 0x21c1de80458e8a 0x54405b80ed0117 0x10c0778003009a) (w 0x130a04fc09909b6 0x1bd423484d7072e 0x14bc2dd847106ba 0x1c5c2a2805700ca))) (q (q (w 0xef43a8874f0e86 0x1adc0e180ef017a 0x27c32d868d095a 0x118a02bc0990086) (w 0x176433280570aaa 0x10c077809f0c22 0x74c4cc40578132 0x2642dd813505ea)) (q (w 0x3b40438079022e 0x504001804d02a2 0x14ea026c09909b6 0x3ac38386e703a6) (w 0x27e08b816102be 0x74c2b283a90215 0xbdc17a80e701b6 0x136c08b809f0396)))) (q (q (q (w 0x199403184630132 0x15c026861113ae 0x10c0a080ef0006 0x2640b4404d8132) (w 0x136001813f009a 0x2dc05981790369 0x31c0be405786e6 0x106c1d9406381da)) (q (w 0x26609080ab0892 0x26413785030891 0xc09c805700c6 0x18e026804300af) (w 0xc09c803f0085 0x40201fc063009a 0x18c01f80530a06 0x18aa01fc0030086))) (q (q (w 0x2cc029c139077a 0x10c0778003016e 0x31c0294063809a 0xc04580ef01da) (w 0x18c026804301de 0x35c02685b080a7 0x6bc02c405380a6 0x2cc312866702ee)) (q (w 0xc09c80bd016e 0x154066819e80c7 0x1bcc23f879280ab 0x4d4373859d0722) (w 0x1e402285bb02b2 0x18c0778055010e 0x134001813900ae 0x20b2022c04300a6)))))) (q (q (q (q (q (w 0x1542d880fb0316 0x2dc059891880ab 0xe401186e680af 0x3bc231889b02b2) (w 0x182011c6110cca 0x8c2d880570142 0x1140268055010e 0x1d4021803f00a6)) (q (w 0xe618480f68047 0xe0018023027d 0x1caa011c2470065 0x180400540338532) (w 0xf6c09e400b83e6 0xfe1d883b51446 0xbd2021c2990111 0xe242f54045812a))) (q (q (w 0x17b433b85170812 0x152c268855f0aba 0x23e43df8575044a 0x175425686930b16) (w 0x5637086a5002a 0x1dc2026c1670089 0x1a4c0104053832e 0x1482010c87f10f2)) (q (w 0x15612683d102da 0x72202bc8350be1 0x20d403587d504a2 0x1863a180250e8e) (w 0xac0cc80430df1 0x43c59c8b748057 0xa6c00a40438352 0x3bc02182510c52)))) (q (q (q (w 0x17643af852502aa 0x5625686b70c22 0x1f0c2b3834b1135 0x32c04780150e0a) (w 0x13c457e86110cca 0xc03b86e50746 0x1f0c2988704802b 0x226c39280a9011e)) (q (w 0x6fc33288790087 0xc03b86e50c22 0xac0304015802a 0x1aa4372852509e2) (w 0x1861d18003095a 0x2a4031c02b0e8d 0x1aa403081bf0e2e 0x5430884ad10f2))) (q (q (w 0x11d200ac0030dca 0x51c0a2805b016a 0x3bc09683690e4a 0xb2404785550e0a) (w 0x162c2f685b908e2 0x176437280771632 0xc25686b70c22 0x6fc0214015802a)) (q (w 0x199400a86e500ee 0x56001861110f2 0x334021c0bd0149 0xf7c01287d508e2) (w 0x1d443a184b1106a 0x1aa4308887900c6 0xc00a86e5095a 0x24143b6851e80b7))))) (q (q (q (q (w 0x1d1a030c4ad0d6e 0x6fc38b806101ba 0x1b9402d858b049a 0x6a200ac003002a) (w 0x1c2202dc1a103fe 0x108407f8333172a 0xc6402485290686 0xd92030c6e10d4a)) (q (w 0x1b64373841f0206 0x54c2888061026a 0x18441de85d901de 0x1cc036839b09e2) (w 0x1494001801500ce 0x83436040638746 0x1514325855d076a 0x28a035c4ad0d26))) (q (q (w 0x14ba03ac6f1026a 0x4441ae8251005a 0x1874001804f05c2 0xb6376868b0b82) (w 0x11cc2e1847b0bdd 0x1b9c12d80650a2e 0x18409a88810b3a 0x1514271852d005a)) (q (w 0x1b41cd84f100d6 0x1a9425686b700e6 0x3bc376868b0dc2 0xef40a9806700ea) (w 0xc1d1801500c6 0x1f9c5c081aa805b 0xc0168aeb026a 0x13f4566402d802a)))) (q (q (q (w 0x1bc374406187b6 0x32c020806700c2 0xc1d1801500c6 0xc9401f4041805a) (w 0x12b4024866900ce 0xd7406786e6807f 0x19c4e781350daa 0xb4020803f06a2)) (q (w 0x1d1a016c0150006 0x1c8425e83eb0336 0xdcc1c984cd0b16 0xe8c00a861110f2) (w 0x1274227403f805a 0x1d1c1bb869d0083 0xfc3a284f30b26 0x146a01fc02d002a))) (q (q (w 0x2a7c2998687061a 0x169c13982d30362 0x205c43a86bb0b6e 0x19ac33684891156) (w 0x6b422084bd0e2e 0xec19a87470b16 0x1cdc00a84f106e6 0x149401683a30e92)) (q (w 0x6401dc03f0aae 0x113c1bb4019805a 0x265437c8a1f00c3 0xec3a280190b16) (w 0x660168015007e 0x2ec48280430e2d 0xddc37c403b8e8e 0x1e4c238803b011e))))))) (q (q (q (q (q (q (w 0xfe25686b70b16 0xdda021c1890e8d 0x162c3c984f308e2 0x1aac01f87450086) (w 0x643a780150ea2 0xa640ca403f805a 0x110405486cb0e2e 0x1d1c2a880608087)) (q (w 0x162c04786f90086 0x642568669007e 0x561d18015005a 0x5f200cc0770005) (w 0xb60278511016e 0x72404280cd03fd 0x21c0ad8a88807f 0x10e0018015007e))) (q (q (w 0x1dc37285670e09 0x10c01f808702ae 0x16a021c003002a 0xf4043805b819a) (w 0x34c3e0403d81de 0x1a942b9803d00ee 0x10c25686e10d6e 0xc27880150196)) (q (w 0x2cc40c9873a807b 0x9343c4894f0087 0x2662030cb3110e6 0xfc030853101ba) (w 0x11bc1224063802a 0x18603081bf00a2 0xf44035c10d0339 0xb52037c16d1332)))) (q (q (q (w 0x21f421c804d01de 0x9fc0258471085a 0xbd412482a516ba 0x3340288279062e) (w 0x5b403080dd00de 0xf400a80cb00c6 0x1094016403d8746 0x1640978064805b)) (q (w 0x12b435b802d000a 0xf400a8625010e 0x1fc3c14005807e 0x1c431289990d6e) (w 0x79401f809d095a 0x5401e800507aa 0x266c23040058746 0x232016c6110cca))) (q (q (w 0x1c9c34c808701ea 0x145c24283008097 0x14a420b89df0972 0x2fc3b187db0fa2) (w 0x235c1d983b506ba 0x3b40be806d00e6 0xc0b9805b01de 0x275c43c8665019a)) (q (w 0x1b8435285730c22 0x1660638136809b 0x14417a805b01c2 0xf40248325009a) (w 0x54002804b019a 0x64c59a40498006 0x1c1c373810d0f12 0x50c192802c8097))))) (q (q (q (q (w 0x56402583f101ea 0x1b22016c0cb02ae 0x15ac17a84390532 0x140168087019a) (w 0x1600a8049007a 0xb647180c10095 0x182002c0050745 0x5401e8005030e)) (q (w 0x1204396803a800b 0x146414d84710706 0x1adc20b86c90f6a 0x1d2439b84ad0d52) (w 0xee3a384410b16 0xf4414c804513d5 0x1d440b680830d92 0xee3a384410076))) (q (q (w 0xddc34e87cf0081 0x1aa437c802b0dca 0x5401d84ad011e 0xa002c0050006) (w 0x1409f40158dca 0xee00d85c08057 0x1f2201ec4010d61 0x142e080770036)) (q (w 0x11c22140418006 0x1be4532874d0e8e 0x2bbc4fe80030682 0x3743e640458056) (w 0x1f24391850d0dca 0x114001801914de 0x1160018af10056 0x1be4532807b0e99)))) (q (q (q (w 0x1160158003008a 0x27f43f185990fad 0x6c07287e2808f 0x17040028aef13fa) (w 0x6a024c02b0006 0x124023801b8196 0xac00280030b82 0x1401d8002808f)) (q (w 0x19c09a86ee8077 0xc02380cb0076 0x1d32022c02b008a 0xc02286f9007a) (w 0x4ac0c140458056 0xbd401980f6808f 0x1c4c04d84168067 0xf42ea870b0df6))) (q (q (w 0xac10282eb0dc2 0x59434b81bf0006 0x17c0494049808a 0xdc1ad800d16be) (w 0xe5c4ad80d5039e 0x11401f89990326 0x2ddc38740378092 0x5e40118a508097)) (q (w 0x1740c682b90a4e 0x104c01b81bd07f2 0x26640c9839712aa 0x1140248005007e) (w 0x70c14c86188047 0x253c0e282f50442 0x65c5778005012a 0x12c011804d8006)))))) (q (q (q (q (q (w 0x1409f8045007e 0x67412380288047 0x12c0c98197009a 0x11457780031332) (w 0xa60118005027e 0xc9429c83b314dd 0x19d43b8852700ee 0x111c37785690dba)) (q (w 0x70c3a6870f02ba 0xa0404881c5009a 0xbd44aa80ed0442 0xa4066813300a2) (w 0x14001813f0046 0x4c2011c049008a 0x123c01b8091012a 0xfc4cc819306de))) (q (q (w 0x12402280050006 0x16401940298046 0xce066813300a2 0x1c14388869f0ded) (w 0xb41ec83e710ce 0x1f422a8197007a 0x17544cc849d0096 0x1bb445886e11276)) (q (w 0x8c014802b0066 0x140018aef0092 0x20340104023808a 0x32c02040218d06) (w 0xb601a85548053 0xea012c0290049 0xce3f180298196 0x18342ea85d90059)))) (q (q (q (w 0x32c00280030c12 0x2cc0e0800c805b 0x15c3a3400d800a 0x26b400340358aaa) (w 0x5f201bc02308ce 0xdc3c48011001a 0x8c00281810382 0x1f2401686908023)) (q (w 0xbc40e1822100ee 0x119c01b8095038a 0xb60118003000a 0x64c01680770321) (w 0xb601580110006 0x65c286802109f1 0x1d0c3a6875114ca 0xac00184570e8e))) (q (q (w 0x2ea010c525005a 0xf440b682a115f2 0xc01086271246 0x43402140218046) (w 0x2f4016c0230f12 0x4601080110077 0x8400881bf0059 0x60c04089dc8023)) (q (w 0x176443c803501de 0x4400280030c22 0x4543c4800c8043 0x704010800d806e) (w 0x176443c803501de 0x1401180030c22 0x6143a340218022 0x25cc12883eb1056))))) (q (q (q (q (w 0x90c023810f0532 0x187430889d70232 0x3401580110b82 0x1401180030382) (w 0x154010803b0022 0x1b9401580230022 0x64c035400d8006 0x92008c0230f12)) (q (w 0x1f22010c02b001a 0x640b8401f803e 0x660158021003e 0x6400fc1bf0021) (w 0x3600186e5001a 0x20a200cc10d0045 0x24241fc80271626 0x5e4438803109d2))) (q (q (w 0x141c9837302f6 0x86006804f0046 0x3bc05b85550c55 0x960028003022a) (w 0x1e240c98019000d 0x13c01280078046 0x18442ec8021001a 0x6401f802c8033)) (q (w 0xc240d440198022 0x1406380010382 0x8601987468003 0x6a407b80ed02e9) (w 0x1c0668005015e 0x6406683690002 0x6c39740018046 0x2a400280030e2e)))) (q (q (q (w 0x244430885c110f2 0xfc00080030056 0x103401488368033 0x21e400c801d159e) (w 0xc32d85d70c22 0xc48880010056 0xfc59840198002 0x20da00dc0010032)) (q (w 0x1eec0b08b09002e 0x18fc56787c70882 0x196c2eb86e1102e 0x6400d802b1222) (w 0x2b82000c0030002 0x1541ed8acd000e 0x14006813f0046 0x1c5c2208794800f))) (q (q (w 0xfc0038b31087a 0x1c59880210002 0x14000813f007e 0x13ac0d28038800f) (w 0x8c066880f0f1a 0x4fc2f28020801b 0x40068699000a 0x7c0068b31000e)) (q (w 0x1bba000c001000e 0xa740004007805e 0xc2b386e50046 0x42006c0230002) (w 0x3400080230696 0xf440b6819c8023 0x8c000810d04f2 0x4fc45b4017801a)))))))) (q (q (q (w 0x19c03980cb039a 0x1400880030b82 0xc04b86e4800b 0x8c0008011001a) (w 0x560088014801b 0x2bac03685450015 0x69c02984e50b7a 0xbd407982210592)) (q (w 0xa64136816f05f2 0x1c0cb8a83052e 0x541bb869d08e2 0x3400280cb0056) (w 0x1704376861d1156 0x40018011002e 0xe00480018046 0x2002c3050001))) (q (w 0x4c0004007801e 0x2e18380008013 0x1c00180090345 0x265638000800f) (w 0x1a42d880a10249 0x43d587410012 0x141d980070006 0x16)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h7 h27 h43 h55 h59 h60 h61 h62 h79 h80 h91 h95 h96 h107 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u62 (R u60 Z3265 60) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1109 82),(R Z2112 u107 107),Z3517⟩,⟨(R u7 Z362 7),(R u82 Z1329 82),(R u62 Z2341 62),Z3789⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R u123 Z2634 123),Z3924⟩,⟨(R u82 Z906 82),Z1905,(R u123 Z2952 123),Z4021⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R u43 Z2172 43),Z3591⟩,⟨(R u65 Z434 65),(R u96 Z1432 96),(R u63 (R u43 Z2388 43) 63),Z3833⟩,⟨(R Z667 u79 79),(R u98 Z1742 98),(R Z2697 u124 124),Z3947⟩,⟨Z962,(R u7 Z1965 7),(R u60 Z3085 60),Z4058⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1218,(R u60 (R u43 Z2229 43) 60),Z3665⟩,⟨(R u43 (R u27 Z522 27) 43),(R (R Z1496 u95 95) u125 125),Z2472,Z3878⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),(R Z3968 u79 79)⟩,⟨(R u82 Z1011 82),Z2020,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4104⟩⟩,⟨⟨(R u7 Z303 7),Z1268,(R Z2302 u61 61),Z3735⟩,⟨Z607,(R Z1551 u126 126),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z786,Z1866,(R (R Z2884 u55 55) u64 64),Z3994⟩,⟨Z1069,Z2054,Z3385,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1120 82),(R u34 Z2122 34),Z3539⟩,⟨Z395,(R u27 Z1344 27),(R u62 Z2345 62),Z3801⟩,⟨Z638,(R u98 (R u65 Z1694 65) 98),(R Z2643 u119 119),Z3931⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),Z2965,Z4026⟩⟩,⟨⟨(R u65 Z130 65),Z1189,(R u43 Z2179 43),Z3604⟩,⟨(R u65 Z446 65),Z1453,(R u63 Z2396 63),Z3858⟩,⟨Z674,(R u43 Z1754 43),Z2710,Z3952⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4062⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1226 96),(R u60 Z2235 60),Z3684⟩,⟨(R u27 Z529 27),Z1500,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3882⟩,⟨Z722,(R u34 Z1813 34),(R u62 Z2767 62),(R Z3973 u79 79)⟩,⟨Z1038,Z2031,Z3321,Z4108⟩⟩,⟨⟨(R u7 Z309 7),(R Z1285 u91 91),(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨(R Z614 u80 80),(R u63 (R u27 Z1571 27) 63),(R u98 (R u82 Z2577 82) 98),Z3909⟩,⟨Z795,Z1875,(R (R Z2907 u119 119) u128 128),Z4000⟩,⟨Z1075,Z2060,Z3452,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1141 7),(R u98 Z2154 98),Z3551⟩,⟨(R (R Z404 u71 71) u80 80),(R (R u27 Z1363 27) u59 59),Z2357,Z3823⟩,⟨Z651,(R u98 Z1730 98),Z2654,Z3935⟩,⟨(R u27 Z922 27),(R u98 Z1942 98),(R u62 Z2971 62),Z4030⟩⟩,⟨⟨Z172,(R Z1203 u32 32),(R (R u43 Z2191 43) u59 59),Z3633⟩,⟨Z471,(R Z1470 u61 61),Z2435,Z3863⟩,⟨Z695,(R u43 Z1766 43),(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨(R u18 Z985 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u62 Z3195 62),Z4086⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2267,Z3703⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R u62 Z1519 62),Z2511,Z3886⟩,⟨(R u7 Z729 7),(R u98 Z1829 98),Z2783,(R Z3977 u79 79)⟩,⟨Z1051,Z2042,Z3328,Z4124⟩⟩,⟨⟨(R u7 Z316 7),(R u18 Z1297 18),Z2329,Z3763⟩,⟨Z620,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2594,Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,Z2912,Z4006⟩,⟨(R u18 Z1082 18),(R u43 Z2076 43),Z3467,Z4146⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3575⟩,⟨(R u1 Z421 1),Z1394,Z2368,Z3829⟩,⟨Z663,(R u98 Z1736 98),(R u60 Z2665 60),Z3941⟩,⟨(R u27 Z937 27),(R u98 Z1949 98),(R (R Z3012 u124 124) u126 126),Z4053⟩⟩,⟨⟨(R Z190 u66 66),Z1214,Z2223,Z3641⟩,⟨(R Z510 u66 66),Z1479,(R Z2456 u64 64),Z3874⟩,⟨Z706,Z1791,Z2745,(R Z3962 u79 79)⟩,⟨(R u82 Z1007 82),Z2014,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4094⟩⟩,⟨⟨Z275,(R u27 Z1248 27),Z2285,Z3719⟩,⟨Z590,(R u96 Z1528 96),Z2537,Z3898⟩,⟨Z779,(R u98 Z1839 98),Z2871,Z3985⟩,⟨Z1058,Z2046,Z3337,Z4128⟩⟩,⟨⟨(R u7 Z322 7),(R u82 Z1319 82),Z2333,Z3774⟩,⟨Z627,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2619 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R (R Z2938 u59 59) u61 61),Z4011⟩,⟨(R u18 Z1094 18),Z2096,Z3495,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),(R Z2114 u107 107),Z3521⟩,⟨(R u7 Z363 7),(R u82 Z1331 82),Z2342,Z3791⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R u123 Z2635 123),Z3927⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R u123 Z2953 123),Z4022⟩⟩,⟨⟨(R u65 Z118 65),Z1185,(R u43 Z2174 43),Z3595⟩,⟨(R u65 Z437 65),(R u96 Z1437 96),(R u63 Z2390 63),Z3835⟩,⟨(R Z668 u79 79),(R u98 (R Z1745 u66 66) 98),(R Z2699 u124 124),Z3948⟩,⟨(R Z964 u91 91),(R u7 Z1971 7),(R u60 Z3086 60),Z4059⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u96 Z1222 96),(R u43 Z2230 43),Z3670⟩,⟨(R u27 Z524 27),(R (R Z1497 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3879⟩,⟨(R Z719 u80 80),(R u34 Z1801 34),Z2753,(R Z3969 u79 79)⟩,⟨Z1023,Z2021,Z3317,Z4105⟩⟩,⟨⟨(R u7 Z305 7),Z1280,Z2309,Z3737⟩,⟨Z611,(R u63 (R u27 Z1566 27) 63),(R u34 (R u18 Z2557 18) 34),Z3905⟩,⟨Z788,Z1867,Z2898,Z3997⟩,⟨Z1070,Z2055,Z3437,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1129,(R u98 Z2145 98),Z3540⟩,⟨(R (R Z400 u71 71) u80 80),(R u27 Z1346 27),(R u62 Z2348 62),Z3803⟩,⟨Z640,(R u98 (R u65 Z1695 65) 98),Z2647,Z3932⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R u62 (R u60 Z2966 60) 62),Z4027⟩⟩,⟨⟨(R Z139 u71 71),Z1192,(R u43 Z2181 43),Z3613⟩,⟨(R u65 Z449 65),Z1455,(R u63 Z2398 63),Z3859⟩,⟨Z675,(R u43 Z1763 43),(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨(R u18 Z972 18),(R (R Z2006 u71 71) u111 111),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4080⟩⟩,⟨⟨(R u65 Z225 65),Z1227,(R u60 Z2240 60),Z3686⟩,⟨(R u43 (R u27 Z531 27) 43),(R u62 Z1507 62),(R (R Z2487 u80 80) u128 128),Z3883⟩,⟨(R Z723 u80 80),(R u98 Z1826 98),(R u62 Z2768 62),(R Z3974 u79 79)⟩,⟨Z1044,Z2039,Z3323,Z4109⟩⟩,⟨⟨(R u7 Z310 7),(R Z1287 u91 91),(R (R Z2325 u111 111) u125 125),Z3759⟩,⟨(R Z616 u80 80),(R u63 (R u27 Z1572 27) 63),(R u98 (R u82 Z2583 82) 98),Z3910⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,(R (R Z2909 u119 119) u128 128),Z4002⟩,⟨Z1076,Z2064,Z3460,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1151 u55 55),(R u98 Z2157 98),Z3560⟩,⟨(R Z405 u80 80),(R (R u27 Z1364 27) u59 59),Z2359,Z3826⟩,⟨Z652,(R u98 Z1731 98),(R u60 Z2655 60),Z3936⟩,⟨(R u27 Z926 27),(R u98 Z1943 98),(R u62 (R u60 Z2977 60) 62),Z4031⟩⟩,⟨⟨Z173,(R u96 Z1210 96),(R (R u43 Z2193 43) u59 59),Z3635⟩,⟨Z486,(R Z1471 u61 61),Z2446,Z3866⟩,⟨Z702,Z1769,Z2732,Z3957⟩,⟨(R u82 Z997 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u62 Z3196 62),Z4088⟩⟩,⟨⟨(R u65 Z239 65),(R u27 Z1236 27),(R (R Z2270 u107 107) u124 124),Z3706⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R u62 Z1520 62),Z2512,Z3895⟩,⟨(R u7 Z735 7),(R u98 Z1836 98),(R Z2804 u126 126),(R Z3978 u79 79)⟩,⟨Z1052,Z2043,Z3331,Z4125⟩⟩,⟨⟨(R u7 Z317 7),(R u18 Z1299 18),Z2330,Z3764⟩,⟨Z621,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2604,Z3914⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨(R u18 Z1083 18),(R u43 Z2077 43),Z3488,Z4147⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2163 98),Z3578⟩,⟨(R u1 Z423 1),(R u60 (R u27 Z1398 27) 60),Z2370,Z3830⟩,⟨Z664,(R u98 Z1737 98),Z2670,Z3942⟩,⟨Z940,Z1958,(R (R Z3017 u124 124) u126 126),Z4055⟩⟩,⟨⟨(R Z193 u66 66),Z1215,(R u43 Z2224 43),Z3642⟩,⟨Z512,Z1481,(R Z2458 u64 64),Z3875⟩,⟨Z714,(R Z1794 u107 107),(R (R Z2747 u119 119) u125 125),(R Z3963 u79 79)⟩,⟨(R u82 Z1008 82),Z2016,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4096⟩⟩,⟨⟨Z287,(R u27 Z1251 27),(R Z2297 u61 61),Z3722⟩,⟨Z593,(R u96 Z1529 96),Z2538,Z3899⟩,⟨Z781,(R u98 Z1840 98),(R (R Z2880 u55 55) u64 64),Z3986⟩,⟨Z1063,Z2047,Z3339,Z4129⟩⟩,⟨⟨(R u7 Z323 7),(R u82 Z1322 82),(R u62 Z2335 62),Z3784⟩,⟨Z628,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨(R u18 (R Z900 u2 2) 18),Z1900,(R u123 Z2940 123),Z4012⟩,⟨(R u82 Z1103 82),Z2097,Z3496,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),Z2117,Z3524⟩,⟨Z391,(R u82 Z1332 82),(R u62 Z2343 62),Z3794⟩,⟨Z634,(R u98 (R u65 Z1689 65) 98),Z2636,Z3928⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R u123 Z2954 123),Z4024⟩⟩,⟨⟨(R u65 Z128 65),Z1186,(R u43 Z2175 43),Z3596⟩,⟨(R u65 Z440 65),(R (R Z1444 u91 91) u124 124),(R u63 Z2392 63),Z3837⟩,⟨(R Z670 u79 79),Z1746,Z2700,Z3949⟩,⟨(R Z967 u91 91),(R Z1979 u55 55),(R u60 Z3087 60),Z4060⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1223 96),(R u60 (R u43 Z2231 43) 60),Z3680⟩,⟨(R u43 Z525 43),(R Z1498 u125 125),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3880⟩,⟨(R Z720 u80 80),(R u34 Z1802 34),(R u62 Z2755 62),(R Z3971 u79 79)⟩,⟨Z1025,Z2025,Z3318,Z4106⟩⟩,⟨⟨(R u7 Z307 7),(R Z1282 u91 91),Z2311,Z3739⟩,⟨(R Z612 u80 80),(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z790,Z1868,Z2901,Z3998⟩,⟨Z1072,Z2056,Z3445,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u7 Z1132 7),(R u98 Z2148 98),Z3542⟩,⟨(R (R Z401 u71 71) u80 80),(R u27 Z1349 27),(R u62 Z2349 62),Z3806⟩,⟨Z643,(R u34 Z1719 34),(R u60 Z2652 60),Z3933⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R u60 Z2968 60),Z4028⟩⟩,⟨⟨Z158,Z1198,(R u43 Z2183 43),Z3620⟩,⟨(R u65 Z450 65),Z1464,(R u63 (R u43 Z2399 43) 63),Z3860⟩,⟨Z681,(R u43 Z1764 43),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨(R u18 Z974 18),(R (R Z2007 u71 71) u119 119),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1228 96),(R u60 Z2242 60),Z3697⟩,⟨(R u43 (R u27 Z532 27) 43),(R u62 Z1509 62),Z2488,Z3884⟩,⟨Z725,(R u98 Z1827 98),Z2776,(R Z3975 u79 79)⟩,⟨Z1046,Z2040,Z3325,Z4110⟩⟩,⟨⟨(R u7 Z314 7),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3760⟩,⟨(R Z617 u80 80),(R u63 Z1573 63),(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,(R (R Z2910 u119 119) u128 128),Z4004⟩,⟨(R u18 Z1077 18),(R u43 Z2065 43),Z3462,Z4142⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1156,(R u98 Z2158 98),Z3572⟩,⟨(R u1 Z417 1),(R (R u27 Z1366 27) u59 59),Z2362,Z3827⟩,⟨Z653,(R u98 Z1732 98),(R u60 Z2656 60),Z3937⟩,⟨(R u27 Z934 27),(R u98 Z1944 98),(R u62 (R u60 Z2978 60) 62),Z4051⟩⟩,⟨⟨Z184,Z1212,(R (R u43 Z2195 43) u59 59),Z3637⟩,⟨Z497,(R Z1473 u61 61),Z2448,Z3868⟩,⟨Z703,Z1778,Z2733,Z3958⟩,⟨(R u82 Z998 82),Z2011,(R u62 Z3197 62),Z4090⟩⟩,⟨⟨(R Z244 u71 71),Z1242,(R (R Z2273 u107 107) u124 124),Z3716⟩,⟨Z565,(R Z1521 u32 32),Z2513,Z3896⟩,⟨Z747,(R u98 Z1837 98),(R Z2805 u126 126),Z3981⟩,⟨Z1053,Z2044,Z3333,Z4126⟩⟩,⟨⟨(R u7 Z318 7),(R u18 Z1303 18),Z2331,Z3765⟩,⟨Z622,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,(R (R Z2934 u59 59) u61 61),Z4008⟩,⟨(R u18 Z1087 18),(R u43 Z2080 43),Z3489,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2166,Z3579⟩,⟨(R u1 Z424 1),(R u60 (R u27 Z1403 27) 60),(R Z2380 u126 126),Z3831⟩,⟨(R Z665 u79 79),(R u98 Z1739 98),Z2679,Z3943⟩,⟨Z949,Z1959,(R u127 (R u123 Z3055 123) 127),Z4056⟩⟩,⟨⟨(R u1 Z200 1),(R u96 Z1216 96),(R u60 (R u43 Z2226 43) 60),Z3644⟩,⟨(R u27 Z518 27),Z1490,(R Z2459 u64 64),Z3876⟩,⟨Z716,(R Z1796 u107 107),(R (R Z2748 u119 119) u125 125),(R Z3965 u79 79)⟩,⟨(R u82 Z1009 82),Z2017,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4097⟩⟩,⟨⟨(R Z296 u66 66),Z1260,(R Z2299 u61 61),Z3724⟩,⟨Z594,(R u96 Z1538 96),Z2539,Z3900⟩,⟨Z782,Z1852,(R (R Z2881 u55 55) u64 64),Z3992⟩,⟨Z1064,Z2051,Z3341,Z4130⟩⟩,⟨⟨Z353,(R u82 Z1325 82),(R u62 Z2337 62),Z3786⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R u123 Z2628 123),Z3921⟩,⟨(R u82 Z902 82),Z1901,(R u123 Z2941 123),Z4018⟩,⟨(R u82 Z1107 82),Z2109,Z3500,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1119 82),(R u34 Z2119 34),Z3525⟩,⟨Z392,Z1337,Z2344,Z3800⟩,⟨Z637,(R u98 (R u65 Z1692 65) 98),(R u123 Z2640 123),Z3930⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R Z2963 u125 125),Z4025⟩⟩,⟨⟨(R u65 Z129 65),Z1188,(R u43 Z2177 43),Z3601⟩,⟨(R u65 Z443 65),Z1447,(R u63 (R u43 Z2394 43) 63),Z3854⟩,⟨Z671,(R u43 Z1751 43),Z2707,Z3951⟩,⟨Z970,Z1985,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4061⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1225 96),(R u60 (R u43 Z2233 43) 60),Z3683⟩,⟨(R u43 (R u27 Z528 27) 43),(R (R Z1499 u95 95) u125 125),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3881⟩,⟨(R Z721 u80 80),(R u34 Z1810 34),Z2757,(R Z3972 u79 79)⟩,⟨Z1037,Z2028,Z3319,Z4107⟩⟩,⟨⟨(R u7 Z308 7),(R Z1283 u91 91),Z2320,Z3756⟩,⟨(R Z613 u80 80),(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z792,Z1874,(R (R Z2906 u119 119) u128 128),Z3999⟩,⟨Z1074,Z2057,Z3447,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u7 Z1135 7),(R u98 Z2152 98),Z3543⟩,⟨(R (R Z403 u71 71) u80 80),(R u27 Z1358 27),Z2356,Z3813⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2653,Z3934⟩,⟨Z917,(R u98 Z1937 98),(R u60 Z2969 60),Z4029⟩⟩,⟨⟨Z159,Z1201,(R u43 Z2185 43),Z3632⟩,⟨Z455,(R Z1469 u61 61),(R u63 (R u43 Z2401 43) 63),Z3861⟩,⟨Z687,Z1765,(R (R Z2724 u55 55) u61 61),Z3955⟩,⟨(R u18 Z981 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u62 Z3194 62),Z4085⟩⟩,⟨⟨(R u65 Z237 65),Z1231,Z2262,Z3699⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R u62 Z1510 62),Z2499,Z3885⟩,⟨(R u7 Z726 7),(R u98 Z1828 98),Z2782,(R Z3976 u79 79)⟩,⟨Z1048,Z2041,Z3327,Z4111⟩⟩,⟨⟨(R u7 Z315 7),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨Z618,(R u96 Z1643 96),(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,(R Z2911 u128 128),Z4005⟩,⟨(R u18 Z1081 18),(R u43 Z2067 43),Z3465,Z4144⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1176 u71 71) u95 95),(R u98 Z2160 98),Z3574⟩,⟨(R u1 Z420 1),(R (R u27 Z1367 27) u59 59),Z2364,Z3828⟩,⟨Z654,(R u98 Z1735 98),(R u60 Z2664 60),(R Z3940 u79 79)⟩,⟨(R u27 Z935 27),(R u98 Z1948 98),Z3001,Z4052⟩⟩,⟨⟨Z186,(R u96 Z1213 96),(R (R u43 Z2196 43) u59 59),Z3639⟩,⟨Z498,Z1478,Z2450,Z3873⟩,⟨Z705,Z1779,Z2736,(R Z3961 u79 79)⟩,⟨(R u82 Z1000 82),Z2013,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4092⟩⟩,⟨⟨Z262,(R u27 Z1247 27),Z2276,Z3718⟩,⟨Z588,(R u96 Z1527 96),Z2525,(R Z3897 u79 79)⟩,⟨Z778,(R u98 Z1838 98),Z2859,Z3982⟩,⟨Z1057,Z2045,Z3335,Z4127⟩⟩,⟨⟨(R u7 Z320 7),(R u82 Z1316 82),(R u62 Z2332 62),Z3773⟩,⟨Z626,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,(R (R Z2935 u59 59) u61 61),Z4010⟩,⟨(R u18 Z1089 18),Z2089,Z3491,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2171 43),Z3589⟩,⟨(R u1 Z426 1),(R u60 (R u27 Z1404 27) 60),(R u63 Z2385 63),Z3832⟩,⟨(R Z666 u79 79),(R u98 Z1740 98),Z2680,Z3945⟩,⟨Z950,(R u7 Z1962 7),(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),Z4057⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u96 Z1217 96),(R u43 Z2228 43),Z3661⟩,⟨(R u43 Z519 43),(R (R Z1495 u95 95) u125 125),(R Z2460 u64 64),Z3877⟩,⟨Z717,Z1799,(R (R Z2750 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R u82 Z1010 82),Z2019,(R u63 Z3246 63),Z4098⟩⟩,⟨⟨(R Z298 u66 66),Z1267,(R Z2300 u61 61),Z3733⟩,⟨Z599,(R u96 Z1540 96),Z2541,Z3902⟩,⟨Z784,Z1854,(R (R Z2883 u55 55) u64 64),Z3993⟩,⟨Z1065,Z2052,Z3384,Z4133⟩⟩,⟨⟨(R u7 Z361 7),(R u82 Z1328 82),(R u62 Z2339 62),Z3787⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),Z2630,Z3922⟩,⟨(R u82 Z903 82),Z1903,(R u123 Z2942 123),Z4020⟩,⟨(R u82 Z1108 82),(R Z2111 u107 107),Z3505,Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
