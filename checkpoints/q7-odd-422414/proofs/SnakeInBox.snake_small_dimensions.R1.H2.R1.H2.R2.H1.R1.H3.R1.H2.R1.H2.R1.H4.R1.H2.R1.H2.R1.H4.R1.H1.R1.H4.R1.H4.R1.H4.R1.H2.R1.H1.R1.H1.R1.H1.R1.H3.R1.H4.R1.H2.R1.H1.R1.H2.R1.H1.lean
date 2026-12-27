import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11678277678) (lf 90119) (lf 90119)) (lf 1360112928808026126) (lf 118211795902611) (lf 8389566517)) (node (node (lf 792713258540826760) (lf 15369453626) (lf 792713258540826760) (lf 792713258540826760)) (lf 9002857885867424759956) (lf 123709622493337) (lf 3178789)) (node (node (lf 102814874558611) (lf 16107044965) (lf 102814874558611) (lf 102814874558611)) (lf 2621500) (lf 53332690051161) (lf 3490135)) (node (lf 100617059377319) (lf 58829979639883) (lf 130307900137643) (lf 3359103))) (node (node (node (lf 11208302727) (lf 1335397) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 14832804051) (lf 133056343752886)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717040758936) (lf 121510733373595) (lf 3440943)) (node (lf 14832345237) (lf 1745091) (lf 860261) (lf 3514795)) (node (lf 11879653543) (lf 761933) (lf 110016824868412175078228012) (lf 117657408552976))) (node (node (node (lf 900812294652559497) (lf 113261375242286) (lf 900812294652559497) (lf 900812294652559497)) (lf 63225878454323) (lf 103366625961301253300994070) (lf 139104597410012)) (node (node (lf 100615582834835) (lf 128656685744206) (lf 100615582834835) (lf 100615582834835)) (lf 103366643826842) (lf 53332555767837) (lf 3522875)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 15638257863) (lf 3457387)) (node (lf 32438747488267) (lf 13893189774) (lf 7584161841) (lf 10201096216))) (node (node (node (lf 43433863536647) (lf 119858981978166) (lf 43433863536647) (lf 43433863536647)) (lf 6863008549520194945170) (lf 6510288983) (lf 3449251)) (node (node (lf 1261056275853262856) (lf 126458467762266) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 8389107757) (lf 139103322218701) (lf 3211591)) (node (lf 1482921) (lf 729161) (lf 128108608430249) (lf 3277173)) (node (lf 7315267629) (lf 6510157841) (lf 16443662563) (lf 100066027552796)))) (node (node (node (node (lf 1597575) (lf 12483584058) (lf 1597575) (lf 1597575)) (lf 96218744414351) (lf 120410953375891) (lf 139104664576181)) (node (node (lf 3422740499) (lf 133053390143546) (lf 3422740499) (lf 3422740499)) (lf 170427993604118) (lf 1794139) (lf 3326245)) (node (node (lf 14698111123) (lf 16912449637) (lf 14698111123) (lf 14698111123)) (lf 1597507) (lf 15101296856) (lf 3359067)) (node (lf 100617059360903) (lf 99739700883462732043010058) (lf 129758144315562) (lf 3473791))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 7583703057) (lf 16443449557) (lf 25233883224)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 33539064487963) (lf 120960977617050) (lf 3326259)) (node (lf 1237135) (lf 1745101) (lf 1908965) (lf 3342691)) (node (lf 11879653513) (lf 15906480331) (lf 132507057873069) (lf 15369109520))) (node (node (node (lf 5033287691) (lf 11677769774) (lf 5033287691) (lf 5033287691)) (lf 63225610002451) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (node (lf 14429659287) (lf 119861129461846) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 68725718491165) (lf 3408193)) (node (lf 811043) (lf 118210990497927) (lf 15504007335) (lf 3244397)) (node (lf 90067113590792198824411146) (lf 7583948877) (lf 132506990739632) (lf 119856968712216))) (node (node (node (lf 11745239183) (lf 126456051843126) (lf 11745239183) (lf 11745239183)) (lf 4094074931) (lf 6510288981) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 138553095848026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021045) (lf 139103053652125) (lf 3244363)) (node (lf 1876149) (lf 14564270279) (lf 1049465172316979368) (lf 3375481)) (node (lf 11879686315) (lf 12396716473472743178256) (lf 134706483585203) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 13825064995) (lf 1105927) (lf 1105927)) (lf 96768768655502) (lf 8929206032956583854226) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 12416639143) (lf 52232909905947) (lf 3424553)) (node (node (lf 1286173) (lf 133056342933606) (lf 1286173) (lf 1286173)) (lf 811075) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 8486322024707362447522) (lf 129207314800843) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 16241279011) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 9003002018649834406036) (lf 68727329235005)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 1414163272302936090) (lf 53332555817045) (lf 3424567)) (node (lf 1843357) (lf 1630279) (lf 57731273482279) (lf 3457383)) (node (lf 8560118009301034123400) (lf 6375989323) (lf 139104396091565) (lf 133050571571216))) (node (node (node (lf 15944059559947) (lf 131953073193006) (lf 15944059559947) (lf 15944059559947)) (lf 102816619602099) (lf 119311441649815) (lf 3195139)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 8389107771) (lf 123709890977949) (lf 3522881)) (node (lf 1859747) (lf 8486466157489772093634) (lf 7584161895) (lf 3375473)) (node (lf 129205167038635) (lf 5302198289) (lf 64329148555347) (lf 126454038577176))) (node (node (node (lf 13892706439) (lf 138550679928886) (lf 13892706439) (lf 13892706439)) (lf 12685058227) (lf 53332287234073) (lf 3162391)) (node (node (lf 32437539397643) (lf 128657893703776) (lf 32437539397643) (lf 32437539397643)) (lf 139100905971869) (lf 6510338139) (lf 3490127)) (node (lf 56628003282983) (lf 14564270217) (lf 59930565173291) (lf 3539321)) (node (lf 15906250925) (lf 63228026200147) (lf 133605898215603) (lf 10469810204)))) (node (node (node (node (lf 4764917767) (lf 14630469667) (lf 4764917767) (lf 4764917767)) (lf 3288719401) (lf 7852433491) (lf 1990839)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 101717107974297) (lf 12765561280206010400794) (lf 3309867)) (node (node (lf 10478164998020038606860) (lf 138554169589866) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1859779) (lf 8929260084949279064226) (lf 3375457)) (node (lf 1384489) (lf 1679437) (lf 68727060930637) (lf 100065222246416))) (node (node (node (lf 9740205152083657170950) (lf 100067235512366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1466419) (lf 52232775720983) (lf 1711436585126035516)) (node (node (lf 47832446984211) (lf 123159127523406) (lf 47832446984211) (lf 47832446984211)) (lf 103916399583387) (lf 51133398294557) (lf 3391803)) (node (lf 10537345169) (lf 47834057990151) (lf 1612345848116068390) (lf 3342697)) (node (lf 58827026571307) (lf 12322848423038629232654) (lf 1974385) (lf 10939990040))) (node (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 133602810945683) (lf 14430036119) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570860061) (lf 121510733389981) (lf 3227973)) (node (lf 1384611) (lf 1646665) (lf 7584161833) (lf 3359091)) (node (lf 1053944578930204834) (lf 7584096333) (lf 1666395641519816786) (lf 138548666662936))) (node (node (node (lf 1140973577) (lf 117660227125306) (lf 1140973577) (lf 1140973577)) (lf 16443187381) (lf 123709622509781) (lf 3522841)) (node (node (lf 50031738707979) (lf 15435874405) (lf 50031738707979) (lf 50031738707979)) (lf 1135011022429847708) (lf 6376087631) (lf 3359063)) (node (lf 56628003266567) (lf 50033081294923) (lf 1630362445917274154) (lf 3391869)) (node (lf 26941189349391) (lf 63228026183699) (lf 7852679253) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 133605361361107) (lf 7852433461)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 123709622395033) (lf 3195173)) (node (node (lf 120407060603027) (lf 16108003440) (lf 120407060603027) (lf 120407060603027)) (lf 21475328048) (lf 6510321753) (lf 3539287)) (node (lf 96218610196615) (lf 50033081278475) (lf 129207851638955) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 16443416787) (lf 7852597337)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 101716906541208) (lf 120410684874907) (lf 3457327)) (node (lf 14832607389) (lf 1679561) (lf 893029) (lf 3539297)) (node (lf 12416524455) (lf 893005) (lf 110016824881924623227781164) (lf 119856431841296))) (node (node (node (lf 2885787659) (lf 117659421818926) (lf 2885787659) (lf 2885787659)) (lf 63225475784723) (lf 12617996333166656897046) (lf 139104597409980)) (node (node (lf 118207768879251) (lf 131955220676686) (lf 118207768879251) (lf 118207768879251)) (lf 103366643761306) (lf 68725987057741) (lf 3277117)) (node (lf 319523) (lf 118211393167559) (lf 15638257831) (lf 3506539)) (node (lf 58827831894059) (lf 13893157006) (lf 1657386792527921200) (lf 13087473688))) (node (node (node (lf 9731956871) (lf 123157516910646) (lf 9731956871) (lf 9731956871)) (lf 8929043885775664726162) (lf 53332287348761) (lf 3482023)) (node (node (lf 12416393367) (lf 128657491050586) (lf 12416393367) (lf 12416393367)) (lf 8389107741) (lf 123709890863261) (lf 3260743)) (node (lf 1876137) (lf 860233) (lf 132506789159081) (lf 3309941)) (node (lf 7315365933) (lf 7583899665) (lf 16443662547) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 792729753094504590) (lf 133605361344659) (lf 139104664330421)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 52233044189267) (lf 3162407)) (node (node (lf 14698373275) (lf 16913309820) (lf 14698373275) (lf 14698373275)) (lf 581699) (lf 1859683) (lf 3391835)) (node (lf 127005875364007) (lf 120410416455883) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 14564368533) (lf 25233784920)) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (lf 32439015923739) (lf 120960977551514) (lf 3391797)) (node (lf 10335993998) (lf 1876173) (lf 1941733) (lf 3359079)) (node (lf 15637815465) (lf 15906611405) (lf 139104127639757) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 15369355310) (lf 2885902347) (lf 2885902347)) (lf 63225878437907) (lf 119311441748167) (lf 3129438)) (node (node (lf 118207768879239) (lf 123159664394326) (lf 118207768879239) (lf 118207768879239)) (lf 4094124085) (lf 123709890978005) (lf 3440961)) (node (lf 1368227) (lf 127008023109831) (lf 15503777959) (lf 3309933)) (node (lf 90068884478223274941366282) (lf 5302231057) (lf 16175169712) (lf 123155503644696))) (node (node (node (lf 13892722831) (lf 128655075131446) (lf 13892722831) (lf 13892722831)) (lf 7852236853) (lf 53332287332377) (lf 3326217)) (node (node (lf 1269787) (lf 15033213024) (lf 1269787) (lf 1269787)) (lf 103916399599773) (lf 8265136760400524181660) (lf 3408207)) (node (lf 1026919682631073954) (lf 15638012103) (lf 1080992018976014504) (lf 3408249)) (node (lf 12684992683) (lf 1728595) (lf 16309313747) (lf 117658213859356)))) (node (node (node (node (lf 1543626759) (lf 13825761358) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 1744981) (lf 1135041811574325428)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 12416639127) (lf 12765570287955625001034) (lf 3522857)) (node (node (lf 51129237069845) (lf 138553901154406) (lf 51129237069845) (lf 51129237069845)) (lf 1630403) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 8486285992611741450374) (lf 981897982156300482) (lf 68726792478797) (lf 9663963152))) (node (node (node (lf 13745036271623) (lf 16241680498) (lf 13745036271623) (lf 13745036271623)) (lf 132503030800529) (lf 1761367) (lf 1711436585663037532)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 1414162721943142426) (lf 53332555817037) (lf 3473719)) (node (lf 1253521) (lf 47834058006599) (lf 57731273252903) (lf 3506535)) (node (lf 1400875) (lf 5302214671) (lf 8855504637150434525356) (lf 138548129792016))) (node (node (node (lf 24740152582155) (lf 133052584837166) (lf 24740152582155) (lf 24740152582155)) (lf 100617462112403) (lf 14430134471) (lf 3219847)) (node (node (lf 12282159239) (lf 128657222615126) (lf 12282159239) (lf 12282159239)) (lf 33539064504349) (lf 139103053766869) (lf 3547567)) (node (lf 368681) (lf 8486430125394151096454) (lf 7047274569) (lf 3441009)) (node (lf 129205167055019) (lf 7584096335) (lf 64329148555315) (lf 128653061865496))) (node (node (node (lf 113811198697607) (lf 12482797626) (lf 113811198697607) (lf 113811198697607)) (lf 12148170901) (lf 6510288921) (lf 3211543)) (node (node (lf 50029725442059) (lf 131956428636256) (lf 50029725442059) (lf 50029725442059)) (lf 139100905906333) (lf 6510338135) (lf 3211601)) (node (lf 56628540153895) (lf 15638012041) (lf 59930564976683) (lf 3187075)) (node (lf 15906349229) (lf 63227623530515) (lf 1099011914909499570) (lf 15369207836)))) (node (node (node (node (lf 4765048839) (lf 14631067738) (lf 4765048839) (lf 4765048839)) (lf 3288719377) (lf 7852466261) (lf 1892567)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 101717107875993) (lf 12765570287405265141786) (lf 3391789)) (node (node (lf 10478164998020038557708) (lf 133057014022256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 11953940565911115726914) (lf 8929278099347788546210) (lf 3408225)) (node (lf 3288670247) (lf 630859) (lf 68727060930605) (lf 102264245534736))) (node (node (node (lf 92918464454791) (lf 102266258800686) (lf 92918464454791) (lf 92918464454791)) (lf 32439284441139) (lf 52232641470535) (lf 139104664527069)) (node (node (lf 47832446984199) (lf 13825253454) (lf 47832446984199) (lf 47832446984199)) (lf 102816351084699) (lf 51133398229021) (lf 3440955)) (node (lf 15100780697) (lf 56630151012359) (lf 1612345298024710182) (lf 3359083)) (node (lf 32438613270539) (lf 113813078204559) (lf 7584194665) (lf 95667712540696))) (node (node (node (lf 25839664226315) (lf 13087719478) (lf 25839664226315) (lf 25839664226315)) (lf 102816619585683) (lf 972895731106496662) (lf 3326211)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 139103053766813) (lf 3293509)) (node (lf 1417379) (lf 598087) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 1053944579064422562) (lf 6510190609) (lf 1666395641519816754) (lf 10469269532))) (node (node (node (lf 3288473615) (lf 119859250413626) (lf 3288473615) (lf 3288473615)) (lf 12685058197) (lf 119311441764505) (lf 3391773)) (node (node (lf 10537361555) (lf 15436914790) (lf 10537361555) (lf 10537361555)) (lf 1135011022027194524) (lf 6376054863) (lf 3408215)) (node (lf 56628540137479) (lf 58829174317131) (lf 1630361895557480490) (lf 3416479)) (node (lf 1360113478899417126) (lf 102157552558725185994768402) (lf 7852679221) (lf 133051376877596))))) (node (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 97318524510351) (lf 120410819158163) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 170427993702438) (lf 1008925627905638600) (lf 3260709)) (node (node (lf 120409073885339) (lf 16241279077) (lf 120409073885339) (lf 120409073885339)) (lf 2621488) (lf 1585320401457348696) (lf 3178841)) (node (lf 127005338443943) (lf 58829174300683) (lf 129758144512202) (lf 3408255))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 3288670225) (lf 14295916693) (lf 206715971502168)) (node (node (lf 15944596496403) (lf 15704342595) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 120960977617098) (lf 3522863)) (node (lf 1269911) (lf 1745097) (lf 958565) (lf 3162467)) (node (lf 15637749927) (lf 7315628109) (lf 139104396091627) (lf 123154966773776))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 32439284424723) (lf 12617969311018801217558) (lf 139104597278908)) (node (node (lf 10268893319) (lf 133054732320846) (lf 10268893319) (lf 10268893319)) (lf 846779546229620890) (lf 53332555702301) (lf 3350935)) (node (lf 352291) (lf 127007486189767) (lf 128108608413863) (lf 3539307)) (node (lf 58827026554891) (lf 113813011087502) (lf 132507057856689) (lf 113259898847256))) (node (node (node (lf 96216999387271) (lf 12214640694) (lf 96216999387271) (lf 96216999387271)) (lf 8929061900174174208146) (lf 5973401673) (lf 3514795)) (node (node (lf 12416393353) (lf 131956025983066) (lf 12416393353) (lf 12416393353)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3342663)) (node (lf 1482925) (lf 7047159881) (lf 1080992019110461640) (lf 3342709)) (node (lf 7315234829) (lf 7584096273) (lf 16443662515) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 96768768688294) (lf 8043744303020015894674) (lf 1135041812513980628)) (node (node (lf 5570256915) (lf 13825065027) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 52233044189211) (lf 3211559)) (node (node (lf 120409073868947) (lf 128658296356966) (lf 120409073868947) (lf 120409073868947)) (lf 614467) (lf 63229100089443) (lf 3440987)) (node (lf 127005338427527) (lf 129206509478091) (lf 1941613) (lf 3539327))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 16443482325) (lf 2072701)) (node (node (lf 117108525670547) (lf 16241279043) (lf 117108525670547) (lf 117108525670547)) (lf 1414163272303001642) (lf 120410617757850) (lf 3359031)) (node (lf 1286297) (lf 1876181) (lf 2007269) (lf 3408231)) (node (lf 15637881001) (lf 1695823) (lf 139104127639725) (lf 128652524994576))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 92484965266054652776169490) (lf 14564384979) (lf 3162371)) (node (node (lf 12282159251) (lf 14362124374) (lf 12282159251) (lf 12282159251)) (lf 4094124077) (lf 123709890977997) (lf 3473729)) (node (lf 1400995) (lf 118211393151111) (lf 1044962122311188646) (lf 3342701)) (node (lf 102816082665643) (lf 6510207049) (lf 16175136944) (lf 10201374744))) (node (node (node (lf 113811198713999) (lf 131953610063926) (lf 113811198713999) (lf 113811198713999)) (lf 11363716799950764785684) (lf 5973385241) (lf 3457297)) (node (node (lf 32437539397651) (lf 15369764960) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3440975)) (node (lf 1368103) (lf 13490512009) (lf 1925227) (lf 3424633)) (node (lf 15906218155) (lf 50033618231379) (lf 16309313715) (lf 119857237147676)))) (node (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 5973385299) (lf 1990887)) (node (node (lf 10403111059) (lf 14630469699) (lf 10403111059) (lf 10403111059)) (lf 12282388647) (lf 12765570287955625000986) (lf 3162411)) (node (node (lf 51131384569877) (lf 131957099724906) (lf 51131384569877) (lf 51131384569877)) (lf 1663171) (lf 133606435250403) (lf 3211615)) (node (lf 8486322021408760414342) (lf 1053955576194228418) (lf 68726792478765) (lf 10939924496))) (node (node (node (lf 22541666230281) (lf 16912449571) (lf 22541666230281) (lf 22541666230281)) (lf 797232803100295312) (lf 52232775721043) (lf 1711436585663037500)) (node (node (lf 30238247673863) (lf 117661569302606) (lf 30238247673863) (lf 30238247673863)) (lf 103916399648939) (lf 68725987057755) (lf 3522871)) (node (lf 1843353) (lf 56630687899719) (lf 1612345848116297798) (lf 3539303)) (node (lf 32438747504683) (lf 6375989319) (lf 9298226494919463764140) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 138550143057966) (lf 24740957921293) (lf 24740957921293)) (lf 102816485367955) (lf 118211661586583) (lf 3227907)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (lf 68723570860085) (lf 121510733455517) (lf 3178821)) (node (lf 434221) (lf 8486466154191170060422) (lf 7047274537) (lf 3457393)) (node (lf 837765199746654370) (lf 6510206993) (lf 64329148424243) (lf 131951596797976))) (node (node (node (lf 13892968591) (lf 13087752250) (lf 13892968591) (lf 13892968591)) (lf 16443154611) (lf 5973286937) (lf 3277079)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 851282596235411612) (lf 6510338127) (lf 3162451)) (node (lf 30239724199943) (lf 1044953874296258696) (lf 1630362445917470794) (lf 3219847)) (node (lf 1433647) (lf 63228026216531) (lf 2007157) (lf 126454307012636)))) (node (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (lf 7583703087) (lf 7852499029) (lf 1892535)) (node (node (lf 14161240211) (lf 1597541) (lf 14161240211) (lf 14161240211)) (lf 101717040857256) (lf 121510733439179) (lf 3359023)) (node (node (lf 12684861595) (lf 138554572243056) (lf 12684861595) (lf 12684861595)) (lf 1646787) (lf 1876069) (lf 3440993)) (node (lf 7046832169) (lf 6241755211) (lf 68726792233005) (lf 13087408144))) (node (node (node (lf 756688309946753158) (lf 11677491246) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225610018867) (lf 52232641470487) (lf 139104664395965)) (node (node (lf 10256777027746147745798) (lf 15369617486) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 846779546229620890) (lf 68725718605853) (lf 3473723)) (node (lf 15100780689) (lf 56630687883271) (lf 15638257891) (lf 3391851)) (node (lf 58827831877675) (lf 13893189830) (lf 62129722695729) (lf 100065759117336))) (node (node (node (lf 43433863553039) (lf 113261912113206) (lf 43433863553039) (lf 43433863553039)) (lf 133602945163411) (lf 1777753) (lf 3350935)) (node (node (lf 13745439023113) (lf 14630559834) (lf 13745439023113) (lf 13745439023113)) (lf 8389107765) (lf 139103322218709) (lf 3342661)) (node (lf 1482915) (lf 5973286983) (lf 132506789404873) (lf 3424627)) (node (lf 7315234859) (lf 7583932433) (lf 1666395641519685682) (lf 10940022812))) (node (node (node (lf 10035244958226898321416) (lf 123157785346106) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16443220149) (lf 123709622509769) (lf 3490077)) (node (node (lf 12550643867) (lf 15704342629) (lf 12550643867) (lf 12550643867)) (lf 21475328048) (lf 12913153249393756520526) (lf 3424599)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 130307900334283) (lf 3441021)) (node (lf 1360113478899417102) (lf 102158438002440724053245970) (lf 68727329415221) (lf 138548935098396))))) (node (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 97318524477583) (lf 133605361377491) (lf 139104664576213)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 170427993702422) (lf 977398781112287384) (lf 3309861)) (node (node (lf 12550627475) (lf 16242221170) (lf 12550627475) (lf 12550627475)) (lf 21475328048) (lf 15101305049) (lf 3211609)) (node (lf 100616656707719) (lf 58829979607051) (lf 129758144512170) (lf 3441023))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 14832836821) (lf 25233883240)) (node (node (lf 46732801122323) (lf 15705071722) (lf 46732801122323) (lf 46732801122323)) (lf 33539064487979) (lf 990912328639266970) (lf 3277107)) (node (lf 1269903) (lf 1876169) (lf 1876195) (lf 3309923)) (node (lf 12416589993) (lf 14832738507) (lf 132507057873101) (lf 9664503824))) (node (node (node (lf 2885804043) (lf 123156980039726) (lf 2885804043) (lf 2885804043)) (lf 63225878470707) (lf 12617996333166656798742) (lf 139104060407996)) (node (node (lf 12282175639) (lf 138552290541646) (lf 12282175639) (lf 12282175639)) (lf 102816283967642) (lf 68725987057693) (lf 3375425)) (node (lf 417827) (lf 113812943986823) (lf 15504007367) (lf 3178861)) (node (lf 58827831861259) (lf 6510207053) (lf 16175169768) (lf 117657945423896))) (node (node (node (lf 113809185431687) (lf 15369420854) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 5973401625) (lf 3547567)) (node (node (lf 14564139161) (lf 133055537627226) (lf 14564139161) (lf 14564139161)) (lf 103916399665309) (lf 139103053717661) (lf 3162443)) (node (lf 1876141) (lf 7047028745) (lf 1080992019110461608) (lf 3252619)) (node (lf 90673421238059478307651596) (lf 12396716463577138528272) (lf 134706483716307) (lf 13087506460)))) (node (node (node (node (lf 106663500726406) (lf 1597603) (lf 106663500726406) (lf 106663500726406)) (lf 96768768688270) (lf 8929188018558074372242) (lf 1135041812513980596)) (node (node (lf 5570453523) (lf 13826023502) (lf 5570453523) (lf 5570453523)) (lf 12416639155) (lf 51133398278219) (lf 3309863)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (lf 680003) (lf 106993846205060452603936802) (lf 3473755)) (node (lf 6715398561535624495238) (lf 129207314784459) (lf 68727060930667) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 14832803989) (lf 68727329366077)) (node (node (lf 954848893111279762) (lf 16241942642) (lf 954848893111279762) (lf 954848893111279762)) (lf 1414163272303001626) (lf 1810525) (lf 3408183)) (node (lf 1286289) (lf 1026937276964864194) (lf 1892455) (lf 3424615)) (node (lf 15637749897) (lf 5302214727) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 128654538260526) (lf 5033517067) (lf 5033517067)) (lf 92487031319405306755432466) (lf 14564384967) (lf 3187075)) (node (node (lf 14429642899) (lf 15369683030) (lf 14429642899) (lf 14429642899)) (lf 4094124061) (lf 139103322218715) (lf 3506497)) (node (lf 1466531) (lf 127007486173319) (lf 1908841) (lf 3285391)) (node (lf 129204361732267) (lf 7583948873) (lf 1990771) (lf 15369175064))) (node (node (node (lf 11745222791) (lf 133053121708086) (lf 11745222791) (lf 11745222791)) (lf 12416622771) (lf 6510288969) (lf 3490065)) (node (node (lf 50029725442067) (lf 126458870415456) (lf 50029725442067) (lf 50029725442067)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3457359)) (node (lf 30239724216359) (lf 15638143177) (lf 59930565173323) (lf 3449251)) (node (lf 12685025453) (lf 63227757764691) (lf 16309182643) (lf 123155772080156)))) (node (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 3288719405) (lf 6241820755) (lf 1990871)) (node (node (lf 12013723795) (lf 14631329882) (lf 12013723795) (lf 12013723795)) (lf 828762948696850582) (lf 12765570287955624935450) (lf 3244331)) (node (node (lf 10478164998020038606868) (lf 133056611369066) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1728707) (lf 8634112179769926238370) (lf 3318163)) (node (lf 8486322024707295297670) (lf 1053962173263995074) (lf 59930564993069) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (lf 1080961228892078224) (lf 52232775721031) (lf 1711436585662906428)) (node (node (lf 47832447000599) (lf 119860592590926) (lf 47832447000599) (lf 47832447000599)) (lf 103916399648923) (lf 53332555816989) (lf 3359035)) (node (lf 1843345) (lf 56630687948871) (lf 1612345848116297766) (lf 3211625)) (node (lf 25841543503883) (lf 52232104534087) (lf 9298240007367613317292) (lf 10200834072))) (node (node (node (lf 112161730035853) (lf 102266795671606) (lf 112161730035853) (lf 112161730035853)) (lf 133603213615283) (lf 14430134423) (lf 3285391)) (node (node (lf 14429905047) (lf 133055269191766) (lf 14429905047) (lf 14429905047)) (lf 33539064438813) (lf 139103053766861) (lf 3195205)) (node (lf 10773348927599370633250) (lf 8486466157489704943750) (lf 7584161865) (lf 3482023)) (node (lf 1053937981860438178) (lf 7583948817) (lf 63228563054643) (lf 133051108442136))) (node (node (node (lf 927837190414786694) (lf 113262180548666) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685090997) (lf 103971162662587912732344344) (lf 3424537)) (node (node (lf 50031738707987) (lf 138553498501216) (lf 50031738707987) (lf 50031738707987)) (lf 1135011022429913244) (lf 6376087639) (lf 3293523)) (node (lf 56628540203047) (lf 1663051) (lf 1630362445917470762) (lf 3375485)) (node (lf 26941189349415) (lf 50033618214931) (lf 8389566579) (lf 128653330300956)))) (node (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 14564368595) (lf 1761463)) (node (node (lf 14161436819) (lf 1876163) (lf 14161436819) (lf 14161436819)) (lf 101717040857240) (lf 121510733439131) (lf 3408175)) (node (node (lf 14832345243) (lf 138554706460786) (lf 14832345243) (lf 14832345243)) (lf 1679555) (lf 827491) (lf 3490145)) (node (lf 10920940892388331929608) (lf 7315497035) (lf 110016382146554406048989228) (lf 113259361976336))) (node (node (node (lf 900812294115631238) (lf 13087653934) (lf 900812294115631238) (lf 900812294115631238)) (lf 32439150206995) (lf 12617996333166656897094) (lf 139104127525053)) (node (node (lf 10268893331) (lf 126457662455886) (lf 10268893331) (lf 10268893331)) (lf 103366643826858) (lf 68725987057749) (lf 3506491)) (node (lf 123155772539024) (lf 98530627489893313900199942) (lf 128108608643239) (lf 3441003)) (node (lf 58826892337163) (lf 113813011087502) (lf 7584194609) (lf 102264782405656))) (node (node (node (lf 43433863536651) (lf 117659958689846) (lf 43433863536651) (lf 43433863536651)) (lf 133603213598867) (lf 5973401685) (lf 3416479)) (node (node (lf 1261056275853262868) (lf 15369715802) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 4094009373) (lf 123709890928797) (lf 3162439)) (node (lf 1417385) (lf 7047028807) (lf 132506789404841) (lf 3539315)) (node (lf 4094042157) (lf 7584096329) (lf 1666395090623021106) (lf 95667980976156))) (node (node (node (lf 11879456911) (lf 12483076154) (lf 11879456911) (lf 11879456911)) (lf 16443154581) (lf 119311441666201) (lf 3522845)) (node (node (lf 14698127515) (lf 15705350250) (lf 14698127515) (lf 14698127515)) (lf 21475328048) (lf 1843297) (lf 3473751)) (node (lf 88859811084653856798556166) (lf 58829040082955) (lf 130307900334251) (lf 3539325)) (node (lf 1360113478899384334) (lf 120410953392339) (lf 8389566549) (lf 11677319203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a2d0c5230b41 0x14d2490c229043a 0x14da491c30b0622 0x1caa492c1430292) (w 0x24a636389278f06 0x23ba495c76f0d41 0x11cc3e8492d8aa2 0x24c63c186c6925f)) (q (w 0x24ce47984730fa9 0x1b4249ac06d0781 0x24de18286d18cce 0xb02497c92f11dd) (w 0x1dbc3b6493981d6 0x189c49ec6cb1277 0x1d4a4a0c305127f 0xc123a9c76d0ede))) (q (q (w 0x11fc19749438452 0x251e3c1869c928b 0x1db44a4c76f0e39 0x25362a886249297) (w 0x253e33487810c95 0x1e024a8c7830ed1 0x192c38c89538f06 0x255e493876892ab)) (q (w 0x1eaa4acc7830d6d 0x1a1a4adc90f07ca 0xc6c0ab86db0e2e 0x257e331873092bb) (w 0x254c3b449618a76 0x25344b1c64b12a7 0x259e3b4862692cb 0xc144b4c9310d39)))) (q (q (q (w 0x25b610e820112d7 0x12924a8c9510d59 0xcc41de496f8722 0xd2e1a583bc92e3) (w 0x84a337c7210cdd 0x5dc0fd497383a6 0x25de01383c292eb 0x1fe24bcc21d0609)) (q (w 0x192a4bdc8e5096e 0xcc41e2497d8f16 0x260616787f892ff 0x8424c1c3310785) (w 0x13cc464498580ea 0x13dc46d498789e2 0x7f24c3c9871196 0x4b43f549898386))) (q (q (w 0x53c12f800e9317 0x263e06b812a931b 0x15161b585450ad1 0x25a44c8c2d105fd) (w 0x265610e899383f6 0x265e31587530b85 0x24e24ccc58f0aa2 0x7b432149398592)) (q (w 0x2564363499b83d6 0x267e2d285c6933b 0x1fb43f483910fed 0x268e2d285849343) (w 0x26964498817001d 0x269e41c807510b9 0x26a641b88b3001d 0x1c7a4d5c6690eed))))) (q (q (q (q (w 0x26b6367871f8e42 0x1bc2377c7570ddd 0x198435846f18e42 0x1de43bd86c8935f) (w 0x3a4d9c3031363 0x40400749b58206 0x1c263c187088203 0x199435f49b78e32)) (q (w 0x1afe3bd86b88ccb 0x3a332c6650e21 0x1dda4dcc8971036 0x13dc46c49bb8e12) (w 0x226c00749bd91d2 0x202400749bf903e 0x102400749c190ea 0x1e1e3c3864a9387))) (q (q (w 0x271627084dd065d 0x271e26b838b0955 0x22da23dc47b1289 0x23224a2c84500ea) (w 0x1a8a4e4c4f909f6 0x1b340ff89cb8cc6 0x26fc27989a4939b 0x13d427d88ca939f)) (q (w 0x274e1dd845a93a3 0x275645c8075108d 0x210a4e1c9c30959 0x275427988b500ea) (w 0x217c27b886093af 0x233c27b88de93b3 0xcbc411800e93b7 0x2776084800e9047)))) (q (q (q (w 0x13ec44988171192 0xc5c25249df89f2 0x13c446f49e1862a 0x13c447449e391da) (w 0x1e0c35649e591ee 0x18a44a8828893cf 0x24f431449e990c6 0x27b64f386c693d7)) (q (w 0x14b432049ef8512 0x1dbc37e49f18a56 0x27d63c186f893e7 0x201400749f78ed2) (w 0x1d5c3c449f990b6 0x1a8e32586a313f7 0x199c35249fd83fe 0x27fe26b832e8d4b))) (q (q (w 0x2806431846110bd 0x1be2501c77b0ef1 0x1d40954a059262 0x282603a820e940f) (w 0x1a1412786570d4d 0x233c40b816a849f 0x282e36a831a8d4f 0x2836485883702d5)) (q (w 0x19760ab865d0d11 0xc0a344c0990951 0x42c0954a0f935a 0x21f427988789423) (w 0x42c08389b89427 0x285e0e9820c942b 0xc1a50cc107001d 0x1aba50dc86313de)))))) (q (q (q (q (q (w 0x14542c34a1d8d7e 0x287e4e683028a2b 0x1bec385c77b0e15 0x288e4e285089443) (w 0x172a512c3430785 0x24ac3584a278b5e 0xd52514c1ff1257 0xfd44704a2b8626)) (q (w 0xb3c3fe4a2d9222 0x24c43c04a2f85a2 0xb8c498c64b0606 0x220c16787f49463) (w 0x1fec16788889467 0x1f7c1718854946b 0x1fdc1718918946f 0x28ee2a885389473))) (q (q (w 0x28f6400883f001d 0x28fe4478813001d 0x64a520c50d11e1 0x1c843c541938296) (w 0x290e12882be8f17 0x1d52522c36f0b99 0x11844214a478cc6 0x23dc25e88da9493)) (q (w 0x7cc2c44a4b8fde 0x1e0c39d4a4d83d6 0xf0a527c7690e77 0x1d442e1892d0a96) (w 0x218c14486ad0cd2 0x13cc45c816d0522 0x7a411b4a5189f6 0x29441088213034e)))) (q (q (q (w 0x1f2c09987a50452 0x22e403a84670872 0x29462dc84fb09e6 0x23bc529c34f0785) (w 0x8a40848999137e 0x4cc07187a50256 0x69c1504a55930e 0x295e30e854b0422)) (q (w 0x68c148802f0329 0x23bc4cc82150422 0x29541e18a57103e 0x1d4219858f14a2) (w 0x294627d84f31172 0x4fc14980ff0255 0x29560d382310542 0x18ac52bc54f0b99))) (q (q (w 0xa2435686690ed2 0x5b41488863016e 0x1f2c2338a550422 0x23dc4788a5111e6) (w 0x13cc27d88b900ea 0x17ca52cc433130e 0x145c31082790946 0xbc0c6816b078a)) (q (w 0x84c0d3822b0522 0xabc0d98239041e 0x1b1c33486b70562 0xb8c4df887d0602) (w 0x1fbc07581090216 0x2964071812d0256 0x261c03a8a5111e6 0x13ec45c889b0866))))) (q (q (q (q (w 0x23c447b88ed103e 0x1adc1584a5189e6 0x1b1c0e18a598cd2 0x42c171830510fa) (w 0x4ac3f7821b01d6 0x4cc071812d0f4a 0x70c1584a5b930e 0x3fc43e87ef05b2)) (q (w 0xa7a52ec0eb0216 0x91c43e82c104ee 0x8e4477861511ea 0x218c144828702ee) (w 0x297409580b10526 0xa7a52fc6ad0d6e 0x186414fc2a102c2 0x1da431485f711ea))) (q (q (w 0x1f2c2338a5f0cd2 0x23dc219898714b6 0x13cc528884711e2 0x17cc2fa89e88543) (w 0x1854477851702ee 0x218c476881f1136 0x297e10d830494b7 0x29863b686610d96)) (q (w 0x1764531c5710c69 0x1a743ac877903fa 0x1b1c36486690cbe 0x1fbc10d82e3060a) (w 0x119c21a87cb025a 0x13cc2fb8a610c52 0x86c4e6830494c3 0x23bc532c177139b)))) (q (q (q (w 0x218c53088f50c2a 0x18a2530c4f311e2 0x1d643b685d9086a 0x1b1c36586690cc2) (w 0x17dc286821b060a 0x186430e88f511de 0x16403587a514c2 0x23c452888470542)) (q (w 0x13ec27988b911ee 0xb8c52586368543 0x1adc3bc87ef14ba 0x19a432f812d0256) (w 0xc1402c86c70d92 0x294647b821b139a 0x176419883eb08b5 0x19a439587590a76))) (q (q (w 0x1fbc17183010d8e 0x5dc52887a50272 0x143430f886311ee 0x185c47a861b11de) (w 0x153c2e388f294a3 0x18d4313858d0b1e 0x197c33087790eda 0x298618086c90d96)) (q (w 0x17dc09c87ef05c6 0x79a09cc61711ea 0x6fc110859505c2 0x1a0c001815700a6) (w 0x1c1c32786530c9a 0x18a420a84770e0a 0x197c330869b0eda 0x402029c6c90d96))))))) (q (q (q (q (q (q (w 0xb043f782110052 0xc1416482e3042a 0x5ec2a980530602 0x14ec29a816d02e6) (w 0x8f422d887d0662 0xfac0478239048e 0x1cac3ac85d90bb6 0x226c4758899103a)) (q (w 0x143430f8863103e 0x23d42fb861b11de 0x23ca029c8cb0c2e 0x8a42a781018b9a) (w 0x1da41828627042a 0x1e9402986690d8e 0x39c52888470272 0x23c414f80db01c6))) (q (q (w 0x185c47a85f70c3e 0x14e47b82a11196 0x40209cc76f0eb9 0x1da4313854f125a) (w 0x14342ed87590cd2 0x23dc2fb88f111de 0x6fe3c187588203 0x172a23bc5db0d8e)) (q (w 0x3f417d47058b1a 0xb1c13b829d02be 0x16342e44707857e 0x189c280854f0c66) (w 0x14063bb87690c52 0x1732528c1ad0b99 0x172c2da83230ad2 0x187c528829d02d2)))) (q (q (q (w 0xd341e14a678c36 0x28644a288b714d3 0x13c408588970216 0x5340eb81f509ea) (w 0x9dc09682fa94d7 0xa7c0298a6b0582 0x59414e4a6b8c3e 0xe9c1ca4a6d82be)) (q (w 0x1d4537c4a9095a 0x844538c1f5128a 0x340d381a303ae 0x98c04f82bb053a) (w 0x13d42788a6b04de 0x29b430b814d00a6 0x187c53681d90c3e 0x38c14f4a6b829a))) (q (q (w 0xb02071c12b0526 0x7ac536829384b6 0x1d44d281d703b6 0x29ce0a680e300e2) (w 0x29b403a82910421 0x42c0ec81db03d2 0x29ac4c388b514e6 0x14c27a82a1029a)) (q (w 0x19cc06d80bc8523 0x194c52a885f0512 0x83c328861902da 0xc46a88d70426) (w 0x2142c785f71086 0x18e431b81c3038e 0x1de415782b1022e 0x197c35686b70cf6))))) (q (q (q (q (w 0xc0436386c90cd2 0x1fac5178011098e 0x42407f8a13134a 0x205444888d30216) (w 0x14c150898711b2 0x11da042c0eb0522 0xc142fb82470a1a 0x22fc43b88c71182)) (q (w 0x128c1e2885d118a 0x14017810f08b6 0x83c0d18215032a 0x185c30d861f0426) (w 0x11de0d3823481b7 0x230c0bb81c31329 0x210443b88c71182 0x642339c85d117e))) (q (q (w 0xd3401841918346 0xc4c18b845a932b 0x23941f287a294ab 0x6444ca800f0212) (w 0x36c23b8a670ce6 0xa4402984f509e2 0x4cc0728a6d0c36 0x3240738a55025a)) (q (w 0x36e042861f053e 0x3960ac815d0539 0x1c1c083826f04c5 0x64630f80e50c2e) (w 0x21430f80e501b6 0x27343d140858522 0x22dc4a2806b02ee 0x36e02c84f509e2)))) (q (q (q (w 0x1c1e18983150779 0x187c0728071001e 0x11dc533867281cb 0x39451f806f00c6) (w 0x186c042805309ea 0x187c53682910322 0x238406d88608323 0x187c30d81910212)) (q (w 0x646042805309e2 0x424339c071001d 0x261c40b8893116a 0x13d415080850322) (w 0x48c17d408580a6 0xa3c04f8a6d0952 0x21e416382c304de 0x19a434e81fd0386))) (q (q (w 0x1e8410d83050d8e 0xa8446989d7134a 0x164148805309ea 0x214071806b00e2) (w 0x12b407389d28323 0x39414f80cf0812 0x21407181910c3e 0x18dc4d8830081cb)) (q (w 0x131c0c8c2e301cf 0x17dc4cac7e90523 0x185c14f88c5025a 0x13d445a88c70c3e) (w 0x21840bb88e093a7 0x261c30f861b139a 0x1ac07288450f46 0x38c02c89d300ea)))))) (q (q (q (q (q (w 0x14c27882a1010a 0xeec23d845a80a7 0x102406184ad0716 0x38e39d8776810b) (w 0x3963ad877b0d5d 0xa861de84530959 0x176c31b89ab0eb1 0xf124d5c24705b2)) (q (w 0x3fc27749d3869a 0xc7c19089e1095a 0x26aa533c315062e 0x109c22d4a6b898e) (w 0x12a41c583bb09de 0x33c0848409095a 0x29ce3b4862a94db 0x1db431b86610ef9))) (q (q (w 0x21dc0858a6e94eb 0x176c2ec824707d6 0x33c0074a77911e 0x29ee0958a7981aa) (w 0x29f60848a69001d 0x246a53fc5cb1235 0x1e82540c8d50c2e 0x16d2541c7b10c2e)) (q (w 0x185c4884a858a56 0x185446b4a878c36 0x16d2544ca8711a2 0x14a42b485cb0646) (w 0x29465288a8b8b9a 0xb02546c02d0785 0x1daa547c26f04ee 0x189c3198a919406)))) (q (q (q (w 0x29f653e8a7a9527 0x5dc54ac211108d 0xddc4bf4a9782da 0x2a66363830092ff) (w 0xc0454dc99d055d 0x24ae4958284953b 0x2a7e12381c30402 0x2a8603589cd0f41)) (q (w 0xb0416381eb03ad 0x10cc4c3810b1547 0x28645514aa5903e 0x13e446d4aa780e2) (w 0x2a9c0858aa99172 0x2aae40f8aa31136 0x1a04556c7730c99 0x714557c1570006))) (q (q (w 0x153c3134ab18372 0x2a7c555887c9567 0x8e40fa805911ea 0x2ade2fc8628956b) (w 0x15ec1bf831b08d6 0x19d400180bd038a 0x194c32b86d50ca2 0x1b7c37086e30c9e)) (q (w 0xc2c1af8019067e 0xa2429b853b0a42 0x1da439e86b10e5e 0x1a84334865f0cc2) (w 0x13cc27a869d0d3e 0x1ac3cd437f8a1a 0x18c3d1465390ee 0x194c163810b142a))))) (q (q (q (q (w 0x6cc4e684f509e2 0x2a7c124837f0402 0xdfe11c814700b2 0x231403589cd1505) (w 0x2ad427a84f306fe 0x2a9c442437f80b2 0x245c27a82471182 0xdfc47888a71056)) (q (w 0x18a21bfc23903ea 0x2a8445a465788e6 0x185c4e8805909e6 0x18a421c82888ceb) (w 0x19843b486b10dc7 0x1a7435085f50cd2 0x70c20582010be6 0x145c038887d137e))) (q (q (w 0x23c446588b91556 0x299c33a881f11da 0xdfc30b89d1130e 0x7d429780590472) (w 0x406297810086ff 0x2aac12f8071137d 0x2a0e30b89d11172 0x70c43e810111ea)) (q (w 0x85410081f511e2 0x1ac433086a103fe 0x40602c837f050a 0xc02550c5cd11a9) (w 0x2ad61618aab8592 0x29da55cc071142a 0x231445b85f70a1a 0x19a43638ab9118e)))) (q (q (q (w 0x1abc32f875b0d5a 0x19d427a84f10366 0x198435082010202 0x1641bf82850d62) (w 0x1ac4e687ac8ceb 0x29de27a80591182 0x70c33a89cd0ca5 0x1984350820114ee)) (q (w 0x1641bf82850d62 0x1d6a080c10109ea 0x1024537437f8ef6 0x1bc46d89bf0212) (w 0x211c1d684f913a2 0x29c233ac89b13aa 0x1bc51f81090812 0xa12538c9451082))) (q (q (w 0x11cc11c862912a2 0x12a409087bb0142 0x33c2048a6d010a 0x215400785f70212) (w 0x1c4429884b1002 0x185c5338a7100ea 0x13c427a89d7128a 0x1da2080c1010cea)) (q (w 0x8e431485db037e 0x4843dd80a108e6 0x102453680850952 0x14342fb8109019e) (w 0x212c4008855001e 0x1d4038884f10a6 0x251430b8a6714e2 0x19d427884f513ae)))))))) (q (q (q (q (q (q (q (w 0x176c072828694ef 0x2aee2e588f29573 0x406080817714ed 0x1abc3148439050d) (w 0x1d6c334865f0ed2 0x25443144a778eb2 0x177421e8435050e 0x2a9443e443d94ee)) (q (w 0x1d421e8239048e 0x274446588b90bee 0x23bc30a861b11ea 0x2a9a53bc10111ee) (w 0x22d443c8abd80ea 0x13cc27a88171126 0x228c55e8882957f 0x2afc30d88bf104e))) (q (q (w 0x2a2427a8239048e 0x24bc4f54abd89e6 0x42410d8085060a 0x1c442687ab001e) (w 0x238447d807500d6 0x186c45f88271146 0x172a497c4f509e2 0x23540fe8ac1842a)) (q (w 0x18cc1f2858d0ae2 0x17741f584a9095e 0x1a743ac87790bb6 0x1da43b586690cbe) (w 0x1ac3d080590c52 0x22d403889a50212 0x262a2b8c4f309ea 0x15c423987c70522)))) (q (q (q (w 0x261c27984f513ae 0x2a2449788d311b2 0x40453b8abd09e6 0x24be2fb88d88ae3) (w 0x17dc489498b9512 0x2a242b8898b0c36 0x4060808a7709e6 0x8e433487590bb5)) (q (w 0x48418280a10d8e 0x1024536821b0952 0x1e640078109019e 0x1ac03885f70a1a) (w 0x21ac4d3886910de 0x2014438886110ba 0x187c30d861710b6 0x48627a84f10202))) (q (q (w 0x14042b8c2150609 0x1da4313855111aa 0x802280c4f30d8e 0x2afc0b68a6d8386) (w 0x1d642ed8239052e 0x143428086690d3a 0x235c46880cd0bee 0x1c430c861d134a)) (q (w 0x236445a89d710be 0x13d4279812111a6 0x486080805900a6 0x10ec14b816d0a75) (w 0x1d642ed85d90472 0x1b1c52f45018e56 0x334280866914ef 0x1ac03887a5137e))))) (q (q (q (q (w 0x275c2fb850d1172 0x23d447789d11196 0x218c30c861d0c3e 0x40409088f711e2) (w 0x96c553410180a6 0x2a9e2c685c68243 0x2af62ed80e50515 0x2b0e3ad877b0e59)) (q (w 0x235a538c88f14e1 0x21ba562c85f0c32 0x2b16562861f0c2e 0x2b1e0fe89690605) (w 0x2b260e1821b05a2 0x1936327864d0005 0x5dc565c2471511 0x34c066800e959b))) (q (q (w 0x2b4635f872c959f 0x4aa569c02f0785 0x1772344c1090d12 0x272c0fd4ad58bee) (w 0x25443154ad78d7a 0x86c54a49518512 0x4bc4df87a50056 0xb8c16087ef012e)) (q (w 0x1b1c18283010592 0x2c414486ad0cd2 0x2a564c3810b0256 0x2b6605f80c5137d) (w 0x86c52e899d0605 0x2b763348a9895b7 0x2b861588adf8d6e 0x211c1078ae38366)))) (q (q (q (w 0x2b6409580eb15b6 0xb444c381330f4a 0x218c54b8a9510fa 0x2b9656e86ac95b7) (w 0x1f2c05b8ae78512 0x2a5443e82d115b6 0x2a5643188cb152e 0x1b8a54bc1e903b1)) (q (w 0x91c47a85f30bea 0x1adc3b682af0472 0x1b2c33486610d5a 0xf1425183030d8e) (w 0x3ac431816d005e 0x1a7a371c109137e 0x2b5c52e4adb8ef6 0x84c42381770386))) (q (q (w 0x23c440f8a970dc6 0xb44152821510c6 0x5dc10988468dc7 0x2c454b8a1b02da) (w 0xa9416886e30256 0x22e4465881f130e 0x1b8e10a886313a2 0xc94344812309dd)) (q (w 0xb451589bf0646 0xa1c11c82c10786 0xc1436386690d5a 0x21f4085812b0162) (w 0x145c54a82150dc6 0x261c53381010a5e 0x23c447b88ed103e 0x1b8e43189d11172)))))) (q (q (q (q (q (w 0x42c16082c914c1 0x10f411c824710fa 0x23bc30a88f50bee 0x23dc4c388630dc6) (w 0x2aea371c8cb11e2 0x18d410a858d0b1e 0x1b1c3bb82d10606 0x1404085866910fa)) (q (w 0x17dc2868acf0256 0x186430e88f511de 0x23dc47888cb0dc6 0x299c0808053103e) (w 0x2b4c1094053930e 0x6cc0e188430a03 0xb4456e86b70562 0x84c54b82108dc7))) (q (q (w 0x3c3718a129437 0x234c075810b0212 0x274445a88d9102e 0x299c080805309e6) (w 0x2a5c10946e3930e 0xa9440b828902da 0x31405f89a494bb 0x2b344214a618256)) (q (w 0x1ab41448a5d050e 0x85418186c70cd2 0x2a240bb884294bb 0x5b41238211152b) (w 0x19a43568289050e 0xb4452e83010d8e 0x1fac09787a094bb 0xc0418282e30436)))) (q (q (q (w 0xa1c35686690d8e 0x205c4218aa30472 0xb043638aaa952f 0x36435680970cd2) (w 0x2c40b6802b0512 0x163c11888d49577 0x12bc0918639027e 0x2a344d24acd8592)) (q (w 0x8e41608acd0d12 0x197c3568779050e 0xc1436386c90cd2 0x2a5c55d8211042a) (w 0x217c5308a5d10f2 0x1b8c09580b1159e 0x234c40b88d9116a 0x261c533805309e6))) (q (q (w 0x84a029c10113a2 0x286c371c14b029a 0x26764ce82b09437 0x29f252ec2d115c1) (w 0x299c02981010dc6 0x14342fb8a6a94c3 0x209c41987dd1012 0x26fc007882b100a)) (q (w 0x42407f8a691352 0x186c30f81010216 0x29ae53380530c2e 0x17dc40482471579) (w 0x200416381770a1a 0x20ac40288271066 0x2c40a6814f106e 0x2984535812b14f6))))) (q (q (q (q (w 0x185c30d861f0202 0x265241bca6700a6 0x23124cac5f709ea 0x2172530c8f509ea) (w 0x23da535c86309ea 0x12a253ec8c709ea 0x12bc43e8a978216 0x176431b824707d6)) (q (w 0x197c3ac87790bb6 0xc0436386c90cd2 0x23bc3f7850d05c6 0x29ac30d899511e2) (w 0x185c53085f70c3e 0x12b426c8394957b 0x3fc09584570952 0x299c41b8a7d157a))) (q (q (w 0x22da41bc0530202 0x2aa655484f109ea 0x2af61e1834d1429 0x4ac06a80cf1371) (w 0x1aec1574acd81fa 0x1d74095866101d6 0xb4455c85db0162 0x1fb4566887b048e)) (q (w 0x239c28685f70522 0x13c4471886111c2 0xa4630b861b0c3e 0xb4431b848d055d) (w 0x19a433087770d76 0x91c2ed87590eba 0x2ae65348a18891b 0x2b3606a80cf137d)))) (q (q (q (w 0x123443e8ab90256 0x23d446d850d0bee 0x207c478886311de 0x279455482911136) (w 0x186c30f8101106e 0x15ea029c0530c2e 0x91c15940e381c6 0xa460bb82008203)) (q (w 0x18e2246c6670d81 0x131c16c85850b1a 0x233c46c87eb0a32 0x13cc1e2834d069e) (w 0x1b062fb86368ccf 0x29f43f484c705b2 0x3fc0078667106f 0x13d40298a670212))) (q (q (w 0xb643f646678b9e 0x16344dc863501f6 0xf142c2834d0bee 0x2aa444b861b0a32) (w 0x199c4c389e313ca 0x199e2e784f100a6 0x2b5e26382d90c6d 0xd3422d845d0c51)) (q (w 0x1fb407d89b901aa 0x17dc2ee83eb15ae 0x13c44c389e51552 0x19a43bb8769048e) (w 0x1aec330875d0d6e 0xe4407f883695d3 0x13d4029866715d2 0x1adc3348777029a))))))) (q (q (q (q (q (q (w 0x4ac05882868ccf 0x197c35782470cce 0xa4447046678d72 0x29f241bc059128a) (w 0x1c44e14ae994ba 0x14c57489c38722 0x186c41b8a67029a 0x1ae432f869f0cce)) (q (w 0x2ba627884f50366 0x3c03780711081 0x299c0a68ae90212 0x1a7c333861b106e) (w 0x13d40d986b90cbe 0xe442c24ae989e2 0x23ec45f81ed0a32 0x7d4100817703aa))) (q (q (w 0x186c41b8a6715d2 0x53427a84f100a6 0x1a7c15285cf0366 0x199c02c86b90cbe) (w 0x176c285858495d3 0xe440ea898b03da 0x22d40fa820102ee 0x13d4029898713ae)) (q (w 0xa940d9814d09e6 0x1ae432f869f048e 0x16435d86610eba 0x195c3e24aeb8cce) (w 0x17dc56b87e9025a 0x3ac53389c314fa 0x2bac30d8ae9106e 0x1da43bb869f0cce)))) (q (q (q (w 0x1adc35c86690cbe 0x53427a84f100a6 0xb4453e46678366 0x299c0a680531386) (w 0x2ba60a68a6714f6 0x2ba657482d113c9 0x3ac57482d111b1 0x91c3338101055a)) (q (w 0x1462333c1b309e6 0xeac2c283bd0a8e 0x27c160812309de 0x12b42558421081e) (w 0x22d443c83910216 0x14c4c388cf1126 0x2652574c4f309ea 0x21dc0e98077025e))) (q (q (w 0x33c09589c314fa 0x2ba427a8053000a 0x299c0a685cf0cce 0x1f14096899495d7) (w 0x19a43b489958cae 0x21040bb82010d3a 0x29f445f806f0bee 0x4ac02c89c3001e)) (q (w 0x186c0d984f500a6 0x5342e7866715d2 0x3a576caeb14ce 0x2ba45758aed01aa) (w 0x299c0a685cf0cce 0xe4403889d295d7 0x42c0848877001e 0x13d40298a6715d6))))) (q (q (q (q (w 0x5342e7866715d2 0x2bb60388a6895d7 0x2bc62788aef942a 0x324579c0db0255) (w 0x2bd6278861b11c2 0xa2457bc0b10255 0x1a74356883715f3 0x1f2432b87690cd2)) (q (w 0x21140bb8af115ea 0x238443d85f703a6 0x186c57589e51552 0x13c4029866715d2) (w 0x173c0d9814d09ea 0x261c30f88608ccf 0x3c03a89d2906f 0xa84085810903aa))) (q (q (w 0x14641c8858503da 0x186c433885d13a7 0xf02575c14d0c3e 0xa940ea8afb80ea) (w 0x14642c281ed15d2 0x233c0a6885f0c3a 0x299c57588b50722 0x20dc27984f50b9e)) (q (w 0x199e02984f10cce 0x102c1e08071139d 0x2bae0298391095a 0x269457ec0710781) (w 0xe44575810915ff 0x13d402988b511ae 0x274a580c4f30cce 0x2c0430b88c5120e)))) (q (q (q (w 0x53427a805314ce 0x13cc3338a890a5e 0x261c30b88e693a7 0x13c433389d31603) (w 0xe4428c858a8ccf 0x274e46289071066 0x210c581c1770a75 0xbc33482130e56)) (q (w 0x18e41e287770662 0x1fac4d282d900e2 0x42407f84af1426 0x163425684a50216) (w 0x162c2c4850b0bd6 0x185c46c88b50722 0x14bc5808a6713a6 0x13c40298a89158a))) (q (q (w 0x1cae33384f309ea 0x12ac3bb84af0c65 0x273c3ac81090cd2 0xf1412380710bb6) (w 0x18742a3898b10be 0x142c28c858d0a5e 0x2ba41c8858b0b12 0x233c40b88d9116a)) (q (w 0x199c27984f500a6 0x1d66533872b0b9e 0x274e0a885270a31 0x1de432f876b1329) (w 0x102425484af0c66 0x13d42fb85870b1a 0x274c2c5839114fa 0x173c53387590c36)))))) (q (q (q (q (q (w 0x265639580530cce 0x19a434e821b03fd 0xb4443b4ae98eee 0x2ba431a82c90586) (w 0x1bc3cf884102ee 0x1644ca800f00c6 0x187c53585870b1a 0x13d42fb88bf1026)) (q (w 0x274c2c5839114fa 0x173c53387590c36 0x4ac39580530cce 0x13d41c8881314f2) (w 0x173c30d89d30b16 0x1d6402986670e56 0x25643bb499594ce 0xb6456b8ae9855e))) (q (q (w 0x3fc43b87e9048e 0x17dc4ca80eb0216 0x162c1c88a6b14fa 0x1d6430f861b13a6) (w 0x199c27a805314ce 0xaba3acc72b0b9e 0x1ddc33486b705a2 0x2bc443d824701d6)) (q (w 0xb4431a499589e2 0x17dc578887b132a 0x131c319499589e2 0x29e44ca8af294cf) (w 0x146447085870b1a 0x225c40d88370c36 0x261c4f189e51552 0x199c39585cf0eb2)))) (q (q (q (w 0x1aca333c05309e2 0xb1c43e472b8cc6 0x1e923acc239048e 0x16403589d514ca) (w 0x2aa41d689958256 0x186c477861f10c6 0x18da4eac667130e 0x292c3f782d915d2)) (q (w 0x21f412389bf01f6 0x23dc40f889b1432 0x275453489e581d6 0x23d447b85f7159a) (w 0x199c30f88630c2e 0x279403889871552 0x23d42fb8acd13aa 0x2aa430f861710c6))) (q (q (w 0x275633388f7130e 0x23bc31385310509 0xe4445c89d10c36 0x176c25783eb094a) (w 0x1abc3ae86370bba 0x197c33087690eee 0x1adc35c86bb0cd2 0x23dc0298247055e)) (q (w 0xac24f2c9d50cce 0x19a410986b70366 0x1de42c6863494fb 0x1b240d9865f0b12) (w 0x22e41c8830114ba 0x279447a861713a2 0x275433388f700a6 0x2b5e1c88afc93cb))))) (q (q (q (q (w 0x14c30f89d11172 0xf02574c9d50cce 0x274445c8af18722 0x2c1633389d500a6) (w 0x2c1e30b85f711e9 0x274445c80711609 0x2ba443189e5160e 0x21f43f789bf05b2)) (q (w 0x23dc085810901fe 0x279607589d50cce 0x211a150c3910541 0x18c03787a514ca) (w 0x1642568409137e 0x187c431861b11de 0x2ba633389d513ca 0x23cc582c5710b99))) (q (q (w 0x1dac313854f125a 0x18cc3bc865f0d92 0x23dc583861b095e 0x1d64431476b8cce) (w 0x1d6630b88f50c3e 0x1d6414280e50bb9 0x26fc037884702ee 0x1dac25483eb0812)) (q (w 0x23dc583858d0b02 0x185c47a861b11de 0x27544f2861f10c6 0x396574866700a6) (w 0x211c47982050b91 0x189c100854f125a 0x19a433087690d42 0x6cc02c86ad0d62)))) (q (q (q (w 0x80456e869c8ed7 0x74c16088470592 0xa1411c824710fa 0x23dc58380590ed6) (w 0x279430f886311ea 0x14c07285870366 0x199c44d861713a6 0xf5c479476b8c36)) (q (w 0x8143d285cb15bb 0x1dac0bb884700d2 0x187c43180e50b0e 0x186c30b89d311de) (w 0x27544f282a11172 0x39633380531136 0xa8612385f70879 0x146443e861d10c6))) (q (q (w 0x207c44d858b058e 0x27c46588f711da 0xe44256840b11ea 0x1c44e789e500a6) (w 0x275407289d11172 0x151c1de476b8cce 0x13bc1d5858515d3 0x91c43e82c10246)) (q (w 0x187443185f7087a 0x27c25588cb11ee 0x12b420588f5080a 0x273c4ea80530722) (w 0x199c4e888b900e2 0xb02583c0e513ca 0xeac0ea84ef0246 0x2c1c4e9858503da))))))))) (q (q (q (q (q (q (q (q (w 0x102c04f84050ed6 0xe444e784ad0956 0x274445c807500e2 0x207c44d805301ca) (w 0x3964f289d50cce 0x27442078aeb1171 0x226c09584570132 0x12ac21080e50cce)) (q (w 0x1dae4ea89e5095a 0xe4453c89d11171 0x2794072812b0ed6 0x199c44d881f13aa) (w 0x13cc45a405380a6 0x261c1c880e59172 0xf943cf466793a2 0x275627a80630ed7))) (q (q (w 0xc144f2c9ed0509 0x2bae4208177043a 0x91c57580690ed5 0x12a431f82c310ee) (w 0x230c4ea8a3f0812 0x13d445f85870b4a 0xf9446149d58c36 0x8143cf85cb15d7)) (q (w 0x29ca583c4f500d2 0x11cc46186690aa2 0x8043e285cb0d3a 0x1dc0bb813300fe) (w 0x187c5358b071082 0x16430d84f5117e 0x15443154b078366 0x1e7c53288409613)))) (q (q (q (w 0x1604583806300de 0x29e4095805913aa 0x14c27a8813117e 0x29ac30d831513a6) (w 0x185c1c88a610c3e 0x16942c349d58cce 0x2c2e2d28adc960f 0xdac58585c715b9)) (q (w 0xcbc09f847f08b6 0x102425484d309b6 0x2994423806f137e 0x23b41c780530f4a) (w 0x16430d88ef1172 0xc5440f8a790256 0x199c30f839114d6 0x198c366447f93aa))) (q (q (w 0x6cc4b688f295bb 0x28a24b6c5870b96 0x1d644798285043a 0x5dc4b685810b4a) (w 0x11fc034807f108e 0x23bc53c812b00b2 0xe4453589d5103e 0x185c4e9861f00a6)) (q (w 0x11fe333861b062a 0x218c4778acd1329 0xeb4333861b0c3e 0x23924b6c47f1552) (w 0x29e457949d58b9a 0x13c441b881b11c2 0x186c18a847f12da 0x17d4320447f8cce))))) (q (q (q (q (w 0x5b40d9821292db 0x1adc14282b31453 0xb3c54e46b78d5a 0x1fbc579c247153b) (w 0x42c07f8b0d90fa 0x23d430f886301d6 0x199c23f8b0f8c2e 0x191c21684ea9623)) (q (w 0x169411488f289d7 0x47c09786470f4a 0xc1418087ef0592 0x11fc0758053153a) (w 0x74c1074b138d8e 0x199c18a8ab8962b 0x49c5888aa9103e 0x91c5894b1788fe))) (q (q (w 0x187c4318b1710fa 0x2c4e333861711ea 0x1adc1428177108d 0x1d5258bc6ad048e) (w 0x2b76182875595ba 0x21f2275c4eb0c85 0x2c4c3348b171572 0x187c43180eb024e)) (q (w 0x185c47a861b11de 0xc54333847f103e 0x191255ccb111552 0x1fa2588c5f50592) (w 0x3fc589c87715e6 0x2aa45358a610216 0x3ac33386170c3e 0x2c5e23f8ab909ea)))) (q (q (q (w 0x1adc33486c70609 0x8540e9887b048e 0x5dc42282110426 0x275235bc4f102da) (w 0x1da431583e50a9e 0x91c14286ad0cd2 0x21ea4eac47309e2 0xa141238abd957a)) (q (w 0xc1436386690d5a 0x186c47086b7042a 0x20dc58080eb024e 0x2ae4278866708fe) (w 0x190258ccb170722 0x4b43f64b1b8b4a 0x91c4ea8a9d0f92 0x1adc3d18aef10f6))) (q (q (w 0x3ac093861b11c2 0x199c23f88371602 0x2c5c1c88ab909e2 0x2bcc55e46b79632) (w 0x2c0435b812f0fda 0x3ac58b8391106e 0x49c3338ab909e2 0x270c53d447f88fe)) (q (w 0x1ade02c81fc8ccf 0x177a4e1c1270781 0xf943d049d5848e 0x186430e85189573) (w 0x54418c8518957b 0x238406d83c095df 0x186c55484f1106e 0x2c3258bc47f130e)))))) (q (q (q (q (q (w 0xd344df8a1901f6 0x2aa40758127078a 0x186c577858b029a 0x218c44d847f13c6) (w 0x261c30b88f50c3e 0x2b341d68995162e 0x23bc30f88631552 0x265658b89870c36)) (q (w 0x199c4e9814d0b15 0x12b418b861b0c2e 0x2b3657489d28ccf 0x11fc25683170b16) (w 0xc5c5664ae9932a 0x2b364ca847f095a 0x16b431f82c103a9 0x27c5748acd0b0a))) (q (q (w 0x199c4e7800b0816 0x1c403a84ad0956 0x265423f8053024e 0x27fe26989fe8ccf) (w 0x199c1e04acd894a 0x2774256466788fe 0x2bbe229834915d3 0x1dae45c876b1185)) (q (w 0x1dac27a8b0b0f49 0xdc401882030102 0x15c0ea800f08b6 0x12b40858109024a) (w 0x16942d684db0cce 0x1614295832f15de 0x53402984d709a6 0x185c30d89d30b16)))) (q (q (q (w 0x4aa3b5c47f132a 0x223a585c49f08ae 0x1daa58bc89b09ea 0x199c58b89951616) (w 0x29ac27a8b0c8ed7 0x185c3338a610c3e 0x12ac07f810b01d6 0x2c4c4ca847f0ed6)) (q (w 0x12ac075810b01fe 0x185c5358a610ed6 0x199c4ca847f0c3e 0x3964e880e48ed7) (w 0xb042b3816104c5 0x1bc00e81d506ea 0xffc31f800f065e 0x16ac229844d0812))) (q (q (w 0x53429585ad0b4a 0x162c2c284ad0956 0x185c3b589d3024e 0x2c5c072861f0c36) (w 0x265423f80530cce 0x116401689ce88ff 0x594308899a8ccf 0x265621486108ed7)) (q (w 0x273e18089ed050d 0x26d626d89b50951 0x3423d80c308b5 0x2c662a78374961b) (w 0x25b258ec177153d 0x2c862ec8b1f8b1a 0x98a591c76b03ad 0x2c9655182c305d2))))) (q (q (q (q (w 0x2c9e25785f50c89 0x2c8a594c10d0951 0x2cae25482c309a6 0x1d0250eca1d0559) (w 0x2cbe35e8b2d8eae 0x21f40e181010af6 0x9f43204b3191ea 0x7c41074b338c8e)) (q (w 0x7bc1074b3583da 0x2cd43238b3783d6 0x2cee0d0820e9673 0x84c0d0802b0329) (w 0x13c440d4b3d841e 0x1cac398481b903e 0x211a395c53b050a 0x5b40bb8b3f9436))) (q (q (w 0x2bbe577832e9683 0x2d0e189881f11da 0x13d440988bd15dd 0x129426984d71686) (w 0xc4c02983c11552 0x9f4308445388a6 0x204e1d486470c82 0xe5445e84a10652)) (q (w 0x185c23f80531552 0xca41d3881295df 0x11fc02989e3072e 0x2b4408048138c2e) (w 0x14340bb81c30a76 0x20cc37188011012 0x3c4158805104e 0x13d4577834d142a)))) (q (q (q (w 0x186c30f847f09e2 0x42407583310c2e 0x4ac18984531026 0x2cc459f49e388b2) (w 0x23d44df850d005e 0x42c478886311de 0xddc409810913c6 0x116409580eb08a6)) (q (w 0x186c30f847f0626 0x91c15744538c2e 0x13d41e18aee93c7 0x204e2298813161e) (w 0x29ea568c4f1106d 0x1902577c61f100a 0x204c53d4b0f8b1a 0x2cc63bd873c94f7))) (q (q (w 0x70c144857b0d5e 0x143451e880902ee 0x209c41986e3058e 0x29ec0a6814f1056) (w 0x2c406780d515de 0x11fc1bb88130256 0x12b2409c6170c36 0x28fa53dc12b08ae)) (q (w 0x55a577c9bf09ea 0x1a042fd8555037a 0x193c32b862b0202 0x197c36f87690d72) (w 0x1ab4357833f0cd2 0xc40b682850e56 0xcbc3e2835906e2 0x109c26b845d08f6))))))) (q (q (q (q (q (q (w 0x4421984a508b6 0x22f445d888d1022 0x186c27a88bf0a1a 0xaba23dc247078a) (w 0x1d7433086bb059e 0x91c23d83eb0bbe 0x22fc43b87e90a1a 0x11fc02984f51182)) (q (w 0x298430f8a6b0c36 0x3fc08580eb0c2e 0x29ec0848aef01aa 0x114c40983c51552) (w 0x16342fa864288f7 0xabc2ba85db0592 0x197c35c873d0eb6 0xa1439586af076e))) (q (q (w 0x21f428682471682 0x11ec47888ef1172 0x298453d80eb0216 0x204c1e28aa914d6) (w 0x186c30f847f00a6 0x2c5a1dbc4530c2e 0x114c1db8315078a 0x134c20184a4876f)) (q (w 0xac4597857688a7 0xedc1e080e488f7 0x1af416782b08c9f 0x15ec331c7410cc6) (w 0x23bc32783770a1a 0x70c07f87ef01d6 0x11fc4788a1b108e 0x261c095810b1426)))) (q (q (q (w 0x9c413046bb876e 0x181c35ec6450be6 0x128c35d88f50c32 0x4ac28b832f0216) (w 0x199c017834f068e 0x23b41c5847f00a6 0x39440f8689001e 0x193c18a83b7130e)) (q (w 0x1af630c86bc8d77 0x10f2395c423081d 0x1aec1e14741848e 0x1aee27983b701ca) (w 0x27a452d816d167d 0x2b642f287cb08ce 0x2c424e847f0c42 0x207c0958acf0bea))) (q (q (w 0x193c35d84a1062a 0x1d7627983b7130e 0x1d7430a874111e9 0x12840958acf10c6) (w 0x193c18a881f0d76 0xedc50984f3130e 0x199c1e147418bea 0x4ac409c0970ebb)) (q (w 0x193c35d84a113d3 0x296e1db80e5130e 0x29ee30a85170be5 0x188456cc3450785) (w 0x11fc3a08a5b14f6 0x14c47689ff093a 0x1aec250812b159e 0x261c3278315103e))))) (q (q (q (q (w 0x1d0627983b701ca 0x18fc409c8130581 0x1284095805301ca 0xedc4c3864f0d76) (w 0x8b40404b178e82 0x199c1b680bf027e 0x5ac52d8aa30786 0x190c17682e900ae)) (q (w 0x207c072838b08fe 0x13cc47689ff09b6 0x12840958053062a 0xedc4c3864f0d76) (w 0x98a333cb170e82 0xb042f2809704ea 0x2b3c3a086670c7a 0x207c35d84a10256))) (q (q (w 0xedc4c3805309e6 0x4aa333c64f062a 0x3944c3810b1026 0x42c4f446bb876e) (w 0x1d061db80e5130e 0x204e06280bf001d 0x4fc55d822d0421 0x1a9c3a08aa31026)) (q (w 0x1aec17682e905de 0x42c0958acf10be 0x193c18a847f00a6 0xedc3338817130e) (w 0x91c50d8a94845b 0x1aee144828702da 0x12a432285e30e55 0xb3c3f584db0d12)))) (q (q (q (w 0x19a436383010592 0x11fc02986bb0d5a 0x217c058822d1426 0xc544c38817159e) (w 0x1cae1db86670c9e 0x3923a0c50d0af5 0x195a3aec3b70eba 0x15e42c686430bea)) (q (w 0x1cf435686690ed2 0x2cf24f4c6af0cbe 0x6cc0e1884315b2 0x1d7434489ff13d2) (w 0x234c465837700a6 0x8b450988cf08fe 0x205c40987c7159e 0x193c18a898701ca))) (q (q (w 0xac23aec3b70cce 0x1d7432f82c90d72 0x210c0e186bb0d5e 0x424007802b1436) (w 0x2b3c42f872b01d6 0x261c32783150162 0x199c40b847f11a6 0x1abe1db822d1426)) (q (w 0x15e4164858d0c8d 0x1aee39e86b90562 0x210c395cad31435 0x1e823aec8d30386) (w 0x1b2455548138266 0x3c3ae86bb0cbe 0x39418a88170212 0x4ac07589870942)))))) (q (q (q (q (q (w 0x234c1168a130d5e 0xddc23f83b70cce 0x15e235dc0530c9e 0x1aec323858d0cc6) (w 0x128400787eb0eba 0x4ac075810901fe 0x205c1168a130d5e 0xc541bb866711a6)) (q (w 0xedc4c380e50c9e 0xab2116c47f00a6 0x15742e343b7891a 0x198e035813e8c9f) (w 0x1cf2333c1751561 0x1abe2bd81fd15b6 0x16435dc96b03f9 0x27444eb821b0ebb))) (q (q (w 0x8b4072806b0f42 0x23442b0854c93d3 0x1a740ff816d02ee 0x27fc18186c70cd2) (w 0xb24353851b0776 0x263425684a910be 0x27c09082c305da 0x70c55f887904aa)) (q (w 0x42410d89e90366 0x1c4035800f0f42 0x233c40b889303ea 0x275c07288cb11a6) (w 0x11fc02989d1130e 0x198a40bc22d00b2 0xbbc47088bf010a 0x13c427a8a150586)))) (q (q (q (w 0x14c47788fb1106 0x34002861b045a 0x2144e687a88cc7 0x164035813f15ea) (w 0x274640b800d045a 0x27c4e88a6f1551 0x14c55182c305de 0x3400581f508fe)) (q (w 0x221c522845a93a3 0x12a410f83bb13fe 0x22043298409095a 0x14c4e8887b10ee) (w 0x5dc067800d045a 0x13c410a88170cc6 0x285443d49e989ea 0x1427889e90212))) (q (q (w 0xb24572828493d3 0x21f450c82c30eb2 0x1640bb81ff13d2 0x340058005045a) (w 0x4fa3acc8170cc6 0xb0c1778837010a 0x215c03584f11432 0x1d644338a6b10c6)) (q (w 0x14c002800b001a 0x1d6640b861f045a 0x216c402867314d5 0x185c30f8b248ce7) (w 0x27a608582c6900b 0x20260a7881b1012 0x1c44df84f11371 0x1c443b481b9552))))) (q (q (q (q (w 0x21d443e800f09ea 0x201250cc809045a 0x14c40d8a190216 0x2016404822d08fe) (w 0x2143d48a6510cd 0xe9c1ca806b027e 0x16423f84ad0952 0x205c006861f045a)) (q (w 0x236c06d88369433 0x5dc14240db845a 0x286406d84f110c6 0xb0c11c809f05de) (w 0x187c23f80531546 0x198435886631012 0x7d440287590d42 0x16342ba40db902e))) (q (q (w 0x12b444383770b8e 0x21ec2a785510812 0x5dc278850d0a6e 0x36c42b887d1112) (w 0x1cf433186170c3e 0x1984397869f0cbe 0x7d440287590d42 0x13c443e4663902e)) (q (w 0x1d66084810710f6 0x205c0e188050cc6 0x2452404c1b303ea 0x7fc1f282150b9a) (w 0xdbc35886610d42 0x27fc123845b050a 0x12b425488850776 0x1eb4084840913a2)))) (q (q (q (w 0x1c40358a79001e 0x13d40bb88e31182 0x21ac486891709e2 0x23c4453882b11fe) (w 0x11fc02981b31012 0x186c30f822d00b2 0x24aa404c8170c2e 0x245c1488177048e)) (q (w 0x8b402c886b121a 0x11fc30b861b0c3e 0x15e4553895a906f 0x24ae34f865f0e7a) (w 0x85410f85cd121d 0x27fc1b7892b03fa 0x16402988fb0f56 0x8542e6492b845a))) (q (q (w 0x186c50c892a93a3 0x1400589b51012 0x116c035805306ee 0x12a41d383950776) (w 0x12b4116847f001a 0x24ae40b8409019e 0x23bc50ccb1d11e9 0x16441b892b10c6)) (q (w 0x185c30d861f045a 0x2c0241bc809102e 0x16450c84f1163a 0x2382495c617045a) (w 0x218a50cc8ef09e2 0x13c44714a5b95a2 0x286452d892b11e2 0x186c30f847f106e)))))))) (q (q (q (q (q (w 0x13c45804837902e 0x197c35c810111ea 0x286452d82910d3e 0x16441b80eb0212) (w 0x185c30d861f045a 0x2212080c809102e 0x1d6423f866301b6 0x10b432340db8202)) (q (w 0x266c0f6876b0203 0x36c0eb816703d6 0x185c23f80530016 0x98a06dc1f5102e) (w 0x75c0858aa302ca 0x185c30f814d03b6 0x3c03888c08cc7 0x1d6647888a709ea))) (q (q (w 0x1dae18a83170959 0x202647784f5117d 0x20de007870715dd 0x1c45308b1d1011) (w 0x186c02c8759106e 0x201430f86730c2e 0x11fc116881b0cc6 0x2c74419475983ea)) (q (w 0x20143ac882b104e 0x36c339881b0cc6 0x8b402c847f03ea 0x205c30b861b0c3e) (w 0x1b543b986f481b7 0x19ce18d83fb0cc7 0x102404289b5027d 0x20fc51e884b0212)))) (q (q (q (w 0x1c403a806b1002 0x13c427a8a71128a 0x14c40b80db0cea 0x18a2042c22d08fe) (w 0x8e421c8a7b0bea 0x1da435882850512 0x1a7435086690cc2 0x102c50981c30522)) (q (w 0x23b402c86211506 0x3c0fa847f11e2 0x13cc44d8071103e 0xa0c297898701ca) (w 0x8b421989d702ee 0x14d206dc08509f6 0x197c2e6872d0a9e 0x85410f873d11e6))) (q (q (w 0x12b41bb86af0af6 0x1e9402c83eb0876 0x14344c3810900d6 0x284c0e1861911ea) (w 0x7d406d88630242 0x207c0728071001e 0x11fc27988f11136 0x13ec116843313ae)) (q (w 0x86c0fe4291810a 0x1ac3d280590877 0x218c0908a130386 0x1c400781f501b6) (w 0x23c444d881f01ca 0x10cc4eb847f09e6 0x13d604284fb045a 0xe2436a87730dcd))))) (q (q (q (w 0xd6415880f10636 0x136c4ff82c90fde 0x17d42fc84ab0c86 0x17641bb858d073e) (w 0x1cf43ad857b0aee 0x13d434f865f0d72 0x284c28681c30522 0x218c30c812111ea)) (q (w 0x226427b805301b6 0x11fc47888ed11d6 0x42427d89d703ea 0x226c038881f001e) (w 0x261c11680e509e6 0x2caa06dc0850866 0x14c552809f1556 0x275c0fa88ed08fe))) (w 0x3c084861509f6 0x39444d8071103e 0x23bc2198987045a 0xa4604284f301b6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(41,16913268831),(66,15033163862),(109,15033229407),(113,1715930288477519914),(114,123159665295455),(115,68727262117948),(128,1139545411738575036),(144,4746596413070557184484947577168015),(156,3449203),(200,68727262117917),(201,1035923583082487942),(223,3383667),(278,15033548895),(295,88558022405657761937637394),(328,175936894361695),(329,846779546565034131),(335,12416630936),(336,4612203984617176784951),(421,127008023109834),(447,3416435),(475,1950091627960090666),(541,1360112928807854094),(542,4280162591290404823090),(553,1139544311086096586),(571,833263249520951440),(573,32644945174212514352021530),(575,15772418143),(582,3547451),(629,76473265962754263198695580),(640,932341341542793351),(650,1094504467595583658),(674,1049464070858932391),(696,2621617),(720,13429788191944845393964),(806,14351864145614343323654),(807,132506990731465),(809,837748151007264784),(811,206715971444761),(814,15089887040847405711394),(817,2777413),(818,2842939),(819,145657469730884196773837111989692583395346),(823,3514641),(825,2028463815567242959403672777801746),(836,120960977100942),(849,2482270),(850,3547439),(851,963869287847886934),(859,1360165705768886314),(861,26391433527310),(862,5132053817913626343650223654715538),(863,3416379),(864,1711436585595797564),(872,3547457),(881,11745386638),(887,3481935),(888,3514703),(898,16174678125),(899,1695939),(900,3383643),(901,3416411),(911,3514721),(917,8634008573885262446727),(925,3383659),(928,13355960682153647882282),(937,3088753),(938,3023169),(942,78618302996522),(949,14698438810),(963,3440734),(965,3498367),(1033,117658012532752),(1041,7822338331541016559750),(1168,95667176218673),(1169,196819561537603),(1170,196819561537571),(1171,3383655),(1172,2941249),(1174,1035951067181686880),(1175,1135024761694216278),(1176,6308724784),(1177,1080987066072694873),(1178,113813010899089),(1179,3547184),(1180,102816283074587),(1181,3449209),(1182,3088705),(1183,21542895720),(1184,7785480240),(1185,21475762193),(1186,981863339888590894),(1187,3383599),(1188,3432801),(1189,3088737),(1190,1693417239149863000),(1191,3383390),(1192,468422743449452566),(1193,3137913),(1194,2891870),(1195,3088743),(1196,3383611),(1197,1080990364070625377),(1198,2028448957264014187371642338213922),(1199,3481959),(1200,1914086473058533414),(1201,3088478),(1202,522479686094930008),(1203,27649802344),(1204,2629935),(1205,2482224),(1206,139104060407925),(1207,1058466873409683663),(1208,13893189703),(1209,1058448728514674830),(1210,11142297321521979711530),(1211,113812742398087),(1212,21475762223),(1213,8855419025868775497821),(1214,3506270),(1215,113808983547975),(1216,1080949679992578107),(1217,13892698183),(1218,113811266068646),(1219,123159933796447),(1220,11142315338119512449038),(1221,1135024761694109782),(1222,1094481374629748870),(1223,118209782169742),(1224,175930249535536),(1225,4611951757196836290598),(1226,1103514964915331252),(1227,508966138500808752),(1228,4612194984016065790000),(1229,139104596893867),(1230,1445688469694529562),(1231,139104396075240),(1232,7490080713748104462364),(1233,1139543212648317130),(1234,117657543163990),(1235,819733752497750062),(1236,138548264091772),(1237,309520072913306433269021466653),(1238,2892097),(1239,3449143),(1240,3121473),(1241,25568968752),(1243,2892123),(1244,119856566419546),(1245,3121499),(1246,1135026967227105375),(1247,123155101302880),(1248,102264380375098),(1249,13893189787),(1250,9335079445721964413122),(1251,1139531116141191322),(1252,119861129502799),(1253,3481903),(1254,25841073528846),(1255,32989040230422),(1256,16175136817),(1257,133056343859394),(1258,13651108582383788974135),(1259,8265105193963593777198),(1260,981902378725531702),(1261,125908712865887),(1262,986394981894938758),(1263,963855541401804879),(1264,14765744323),(1265,11585073225236054728730),(1266,176475307655206),(1267,3383607),(1268,120409074057386),(1269,21542895704),(1270,2629943),(1271,176475307556886),(1272,16980418780),(1273,3449175),(1274,3383639),(1275,3088727),(1276,100065357119542),(1277,3465599),(1278,423364756406321166),(1279,9335079443522806939842),(1280,1008923976489705526),(1281,3416445),(1282,2810177),(1283,113811198787734),(1284,113811266068650),(1285,14315123807345938333762),(1286,1135006073687965820),(1287,23689920560),(1288,120409073827982),(1289,1008923976758190138),(1290,102814740168794),(1291,1058448728581857446),(1293,1053944579131490446),(1294,1400652473420890154),(1295,270242369075724302),(1296,2842967),(1297,9335079445721628868802),(1298,118211393167502),(1299,139104395829424),(1300,96216797241383),(1301,1035945575462789254),(1302,8929260079443331440723),(1303,138548934582331),(1304,68725785362461),(1305,1035930179346415677),(1306,1089973374874959933),(1307,1135002774078464046),(1308,1135035759427665981),(1309,1612350795918393382),(1310,95667310608430),(1311,113259496652878),(1312,8634085096041432768608),(1313,846779546565255338),(1314,132505715417264),(1315,3481969),(1316,963865984279191598),(1317,9298167939323382202461),(1318,129206173802669),(1319,3088747),(1320,76171219020333935068840108),(1321,127007485706375),(1322,118761685803158),(1323,16174678121),(1324,1860019635412615194),(1326,68723436503066),(1327,21475221521),(1329,114852565071884586276323371),(1330,463901001343180814),(1331,14020088509751603503133),(1332,118211392684167),(1334,11142315338119445266446),(1337,27649704024),(1338,1697925786780794940),(1339,27649237009),(1342,124828047983311868127567898),(1343,1090000864007831664),(1344,131949046661206),(1346,1135037413930401964),(1347,14429339750),(1348,7651246166),(1349,76171219020333934464827560),(1350,113809588076679),(1351,102816753819802),(1352,3121529),(1353,563013732344332380),(1355,120960977617083),(1356,3375164),(1357,1445688469694595098),(1358,32438948700186),(1359,34760565182894980355899406),(1360,1044952773106204758),(1361,8633918497494601580698),(1362,579423645131340407851572781143),(1363,16175136877),(1365,2621629),(1366,3186947),(1367,2028404384168011861222355525255174),(1368,17780452848007417922643620327522975750),(1369,25234841716),(1370,175934411194522),(1371,206715904262229),(1372,963849492678582358),(1374,1026945522630844578),(1376,16175169585),(1377,3039591),(1378,7651115062),(1379,270242369075757070),(1380,4612167936026263822350),(1381,459414444951658547),(1382,76472970792326687528386754),(1385,113810661818503),(1386,1666400589322010674),(1387,129207314800775),(1388,127007486189710),(1390,3022896),(1391,2580540),(1392,32989308600346),(1393,94012271190042),(1395,32989040132118),(1396,8080619771270226264198),(1397,1080977166776778769),(1398,14430101639),(1400,129207314800782),(1401,517946396431851546),(1403,10335928343),(1404,1396200556410101798),(1405,13893189807),(1406,13893189767),(1407,963884133267947606),(1409,13208332681418425950255),(1410,21476810984),(1411,1139543212648317098),(1412,206715770167384),(1413,995415928602255502),(1414,68916704763853643288092819),(1415,139104597278829),(1416,139102985822269),(1417,62266542601573591473905690),(1418,1058448728581857422),(1420,972888033719287913),(1421,1139544862318485724),(1423,139102985822317),(1424,111834973357709642949214290),(1425,626470808524592267935048097954),(1427,139100838338653),(1428,990912328639144083),(1430,3481963),(1432,3416427),(1433,139104060407989),(1434,130303873360014),(1435,103915594293390),(1436,1139531663749259406),(1437,788223404620963982),(1438,69519950030907411973464206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc2a783450a99 0xb2421c86450c56 0xab4143816d0bea 0x284c1238a9f087a) (w 0x1b1c3b486b10522 0x1a7435086690cc2 0x13ec4eb805900a6 0x185428d88f511e2)) (q (w 0x226c40f88ed08fe 0x10cc4c3822d01ca 0x36c477861d10c6 0x16421d808509e6) (w 0x1ac3d284fb13ae 0x13cc219822d01ca 0x199a21cc6b9010a 0x17ec35682850332))) (q (q (w 0xbb421e866902d6 0xb0c11c82550d8e 0x70c5098aa50522 0x226440e80530366) (w 0x11fc47888ed11d6 0x20c27d89d703ea 0x3c084861511ea 0x39444d8071103e)) (q (w 0x218c2198987045a 0x13cc06d88ef0c3a 0x1a7c21d4053810a 0x1e9402984390cbe) (w 0x13cc4eb80e500d6 0x164042843309f6 0x17dc4634053845a 0x36e2678508810b)))) (q (q (q (w 0x39603880751479 0x1532116c3910959 0x53455142918a9e 0x86c3d74439858e) (w 0x119c315443b90a2 0x7d410e843a887b 0x10ee490843a88ff 0x142227ac58f0c71)) (q (w 0x1084284465f883e 0x199e1978661883e 0xcba334c76f0e5d 0x109c1974675899a) (w 0x1a7e084812a8d3b 0x8da350c49d0a11 0x6ac2b446ad82ca 0xcba357c5c70b96))) (q (q (w 0x116c358c47908fa 0x1b9e2c68ac08d73 0x1ae61d3849d0d71 0xcba37ac6b10a11) (w 0x132c33a472d8842 0x1cf623386288e5f 0x1d423accb210ae9 0x4a41e1475b93ce)) (q (w 0x20265968578900b 0x26921e2c0750789 0x3a40bc9b909ee 0x237a3dcc7c30f72) (w 0x1b5240dc8bd09f2 0x207e18d8003155a 0x2ac05280370066 0x2aba01bc0df01c2))))) (q (q (q (q (w 0x184a055c23b048a 0x3a309c63d04fa 0x13e451f415982b2 0x13e442e463d9372) (w 0x13e43e4483790c2 0x13dc45a492b8f8a 0x22f24c3c9c9116e 0x26924dac8cf09f6)) (q (w 0x19024ebca3f09f6 0x107c2524a138852 0x224c27d888e9433 0x230427d88d294b7) (w 0x1e8427d879e94c3 0x210427d884294d7 0x235427d88c294df 0x29e60bb88d094e3))) (q (q (w 0x29ee43c84f710f5 0x2a0e46480f50fd5 0x2a5646884f711c1 0x2a7e42184f71089) (w 0x2a8e3e384f70f91 0x2392552c1770fa1 0x145a554c8d509ee 0x283c28245178a4e)) (q (w 0x2a6e54d8302941f 0x1912556c3910779 0x27b41824abb899e 0x191442a49ed850e) (w 0x93e1278156957f 0x2b3e25683a70951 0x254e32589530c51 0x25542824ad18bee)))) (q (q (q (w 0x2b96385878495b7 0x1462577c64b0926 0x207a28cc6170c36 0x19021bcc3790706) (w 0xe54252438383e6 0x2c06171830095eb 0x17a613a85e90c21 0x16d24f5c9eb0601)) (q (w 0x42c16045b58756 0x15ec15585de962f 0x11542288430963b 0x2c962c182c69643) (w 0x207a595c58f0ae9 0xcba597c3f707da 0x295a59fc4830902 0xc143158b41842a))) (q (q (w 0x171c0f885b49687 0x9f415f4b458b9a 0x2cec1094b4784ea 0x12544db85049677) (w 0x2d261f28796936f 0x252637e89490a09 0x16945a5c3d310a1 0xf3418d4b4d90aa)) (q (w 0x12d45a64b4f8dba 0x2b6a5a8cadb169b 0x6840c94b53895e 0x192c3c5870096ab) (w 0x192a5abc4470f17 0x131c56d4b598f0a 0x215417787de96b7 0x2afc5aec4b5096e)))))) (q (q (q (q (q (w 0x1dec5ac4abf896a 0x2d863198b5f8ef2 0x2afa5b1c4b515b5 0x1dec3c24abf895e) (w 0x1b7418d47858ef2 0x1dec38d85048dbb 0x1c6e25a86330ef2 0x211a3bccb4d0a09)) (q (w 0x27ec3984b4d8a12 0x21442a885350c96 0x14d44ab862a8e63 0x255e42688510aa2) (w 0xef24fdc9b10c71 0x2d9641f861706aa 0x18e25b3c7210e01 0x2d423c2c64b0f0a))) (q (q (w 0x3625a8ca4909f2 0x4d43dd4b69826a 0x1c0422380b716d7 0x13e419b897d0e42) (w 0x210c5a8884716db 0x21145b288410c2e 0x2dbe30c8839109a 0xacc5b8c48d0f19)) (q (w 0x119c5b542b38c96 0x2d444238b6f16e7 0x2d9442086171086 0x20fc4008ae9108a) (w 0x17d42c6871a95d3 0x21145a6860710aa 0x10b42148617153e 0x119c5b588468e37)))) (q (q (q (w 0x210c38d8b659492 0x1b44580471b8c2e 0x4b428287df0e46 0x2dbe1e988408e47) (w 0x1544539c94f14e5 0x16945bbc85116eb 0x211c4268b6310aa 0x2de630b8a9f108a)) (q (w 0x1e3435ac6d30d69 0x2dc5bdc64b050e 0x18e416c87de96fb 0x120421884af09be) (w 0x24441d8b7d0f76 0x1e0c3bb800f131a 0x20fc400864b0f02 0x8e430b88431072))) (q (q (w 0x14225bfc6190be6 0x20e45be87bb0902 0x2de45bf8855138a 0x210c30c858d1096) (w 0x8e430b8a9f107e 0x2ba42be871b0be6 0x2d9630b884316ca 0x277641f880113b9)) (q (w 0x263441d82d90f09 0x135421687df0be6 0x2d325bcc83f095e 0x12a25bfc45d1492) (w 0x2de65378b7913ba 0x181c254809b0be5 0x3c5bc885509a6 0x15f430b8b650722))))) (q (q (q (q (w 0x163441f880115d2 0x2d96214850895d3 0x211c4288afd16dd 0x1ddc53387de96df) (w 0x192c3c0878301fe 0x29bc5a688550b1a 0x1c6c25284a90722 0x17d42148607085a)) (q (w 0x185c5a8471b8c2e 0x2bf44208845108e 0x1af442a478195d2 0x200425784b5157e) (w 0x29243c0857d15b6 0x2ba438d8005108e 0x1af630b8a9f108a 0x21023c0cb7d16d5))) (q (q (w 0x20e44268afd16da 0x211457488430c32 0x210c5b986bd0c2e 0x20e2533c6bd0c2e) (w 0x185c42186190f02 0x17cc30b8a9f0472 0x1c6c35e8a670afa 0x162c15d81d48d7b)) (q (w 0xafc41d47818bda 0x15fc3c282c905b2 0x2dbc2d487810be6 0x132c42a87df00a6) (w 0x129422984af09aa 0x1c6c2c68801095a 0x1422229c6bd15d2 0x4cc3cb457f88ba)))) (q (q (q (w 0x2df43c0c7bb07aa 0x1eea3c2c8431072 0x9cc5be84310902 0x132c254810b04c2) (w 0x29bc11c8785108e 0x15f41c885f31082 0x210c38d86bd08a6 0x1430c86171072)) (q (w 0x10c630a880115d2 0xd561de8afd06a9 0x1424229c135090d 0x21041e988470d7b) (w 0xeac1d4861706aa 0x10c419785a710a2 0x10c630a884b107e 0x1be43c187190ef1))) (q (q (w 0x1c6e4208337087e 0x1b523bcc3d70f2d 0x144c18d87250ee6 0x14d436ac3cf0bfe) (w 0x1c843b48733129a 0x10fc37c87010f06 0x199a37cc3370aa2 0x14d2333c84b107e)) (q (w 0xf2437c47018aa2 0x1b6636c831a8793 0x21045378b7f0791 0x16ac1d5835510aa) (w 0x21243ff883d0752 0x210c426856d107e 0x29245ba43c990a2 0x2a7c5a6884d10a2))))))) (q (q (q (q (q (q (w 0xcbc201841f0842 0x173c41f884b0792 0x185c30a843107d6 0x124c1bb83548793) (w 0x1be637e876f0e1a 0x110c05b87230f75 0x210c41c883f0df2 0x2134524871b096a)) (q (w 0x28dc18046f99086 0x2a7c37c8b4c8dfb 0x100c20f8421108a 0x16942d38855065e) (w 0x185430c86170792 0x20fc425843107d6 0x6cc1bb85888793 0xcbc1c683548863))) (q (q (w 0xe3c26684a48df3 0x1b6e36d831a8e1b 0xc6a38dc7890c95 0x1c8438846638cc6) (w 0x1c8e5b8864a8e23 0x2132399c96510a1 0x1ccc42647318e62 0x1e0e35788508e67)) (q (w 0x14123c2c3930b09 0xaba38ec4b50e3a 0x24f418047238e46 0xe441aa47898c56) (w 0x132c42348019082 0x210c54f84f312de 0x181c26e864094cf 0x192c5728494957f)))) (q (q (q (w 0x210c5b98a7295cb 0x213442885510c2e 0x2ba61e4884b0d5e 0x2ba44238a4916c5) (w 0xb243c44b4d8c2e 0x15445a688550c86 0x292442683c910a2 0x1abc30b8ae9108e)) (q (w 0x20023c4c3c91096 0x2ba4423883f1696 0x1abc3c488450c2e 0x1cc23c4c3c91096) (w 0x1ffc41e87330daa 0x214442683371092 0x1cce4e286408dab 0x212c5378a670df1))) (q (q (w 0x2dcc4b24801907e 0x17d4421884d10a2 0x1abc30b88010f12 0x21524b2c3c91096) (w 0xcbc42286070e3a 0xf4c420838d0722 0x212c4a6876d0ede 0x29243c185f5107e)) (q (w 0x17842c28965108e 0x21341e4884b0f12 0x178630a86171002 0x178238ec78b087d) (w 0xc644e946678cce 0x145e0a885168edb 0x63a132c14f04c9 0x52c0cb418f8296))))) (q (q (q (q (w 0x1836296860c832f 0x1842206c3170819 0x54428d46118a5a 0xd5e18983568a37) (w 0x98a1a8c31306a1 0xc5c2084263829e 0x7560a681d48823 0x75a0ecc14d03b1)) (q (w 0xc541c941d7829a 0x103e18b840e8727 0x15120cac14b0329 0xc4c1a945458a52) (w 0x183e296860e86a7 0x76a130c14f04c1 0xc541cb41db829a 0x16ce29585b2872f))) (q (q (w 0x159a1cac3150729 0x14a42b245678a52 0x15ae294856a8acb 0x15a22dbc52b0b6d) (w 0x14b44ca45698a52 0x1e260a88abc8f07 0x184a2f4c52d0bd1 0x54428c4613885a)) (q (w 0x72e0a281ca8a33 0x18122adc5210ab5 0xc341c446058a4a 0x9360a3824c8713) (w 0x168a0bec14302f9 0x148c2cf45a38a46 0xfee18783fa8b3f 0x7221fec30f07f9)))) (q (q (q (w 0x50c0bf41c9828a 0xd06185834082ff 0x144219fc30b067d 0x52428745118292) (w 0x144e0a485128a1f 0x2ac2371c6e31679 0xc341bc4801828a 0x1ae618a86b886f3)) (q (w 0x2cba4b2c4f116c5 0x13c44db4995861e 0x274e0a68b22936f 0xa090c00b0241) (w 0x196c00146598cb2 0x194632880028cb7 0x55a001c6550005 0x1a0c0ab46558d02))) (q (q (w 0x1a0e34281568d03 0x67a0abc68702ad 0x1a4c0cf46858d22 0x79e34d81e6833f) (w 0xc6a136c6ab04d9 0x1c5427e431b8dae 0x192e3c6864a89fb 0x79a33dc77b0cf5)) (q (w 0x1dec13641e78ef6 0x19de3b7867684db 0x19b2342c76f0d09 0x1c8433e466d8eae) (w 0x19e636986788cfb 0x67a33fc6d30cfd 0x1dcc392419f8da6 0x1a463b986de8d0f)))))) (q (q (q (q (q (w 0x1a2a338c7730ce1 0x1dcc34a468b8ee6 0x19463ba86508d27 0xc6a340c7750d01) (w 0x1d9c001431b8eea 0x1a563b386d88007 0x1bda341c74f0d05 0x1c5c32c469b8e2e)) (q (w 0x1aae38b86da8cb3 0x1aa2335c6c50cd5 0x1b1432d46a98d8a 0x52e0a5800e8cb7) (w 0x3a0aec15d001d 0x504007415182a2 0x5360a6800e8283 0x3a0a7c14f001d))) (q (q (w 0x2034007415b82b6 0x1b4e410800e8d8b 0x3a36bc827001d 0x20bc00746d99066) (w 0x1b7e3ee800e8db7 0x3a37bc82b001d 0x1c0b5400f8f2a 0x2e005816a800f)) (q (w 0x14420b5c80f02d5 0xc4428745118622 0x144e18885128a1f 0x143a288c51f0a21) (w 0x147c289450f8a3e 0x1c5618c85168a27 0x151228dc5270a35 0xc643c44545834a)))) (q (q (q (w 0x17a621185e88e2f 0x1462309c52d0c25 0xc640a845198632 0x506405814082a3) (w 0x1b4a184c3090d89 0x227c0b546c5913a 0x1b4e45186d682d7 0x1b6a36bc8af0db1)) (q (w 0x1f9c36f46d99156 0x1b7e45386f68db7 0x482007c79d001d 0x1c9c289412180ea) (w 0x1abc2bf86d48def 0x21545378841074e 0x1ccc42186f90b0a 0xe642f186170bd6))) (q (q (w 0x212c41f86670652 0x17841e4856d0b9e 0x15a42e646678c2a 0x1b5654281f102be) (w 0x253c4b346f98d5e 0x1c96003814e8e43 0xc02399c0f51539 0x1c2c5ac474f859e)) (q (w 0x1d9e1c08aee8eaf 0x14223b7c3ab0b95 0x2a444a6477389c2 0x154c2aa895c8eeb) (w 0x1e2604e84388ef7 0x12523c6c94f0d8d 0x1ddc38586371272 0xf0a3cac94f16b2))))) (q (q (q (q (w 0x27dc22147dd81ca 0xe2c1aa480d8c52 0x253c3638b00901f 0x209e42a88218fbe) (w 0x212c19784dd09be 0x20ae30b8a9f107e 0x17cc3dd823916f9 0x2d94284841f0902)) (q (w 0x186441c85171056 0x20fc425832f1086 0x20ae3338617153e 0x18ac2a88b4310a1) (w 0x26bc4f386cb0ed2 0x17cc05b8239050e 0x117424084290f76 0x210c28b884d0a12))) (q (q (w 0x132c20186670c2e 0x20ac41f884b065e 0x2652240c6191072 0x124c0bd83cf008a) (w 0x1c4429c83b9092e 0x1c6c4be86690dde 0x15441c083370f0e 0x1abc1aa88511082)) (q (w 0x20fc25783ab074e 0x21343ff88491096 0xe6442186191072 0x211430b8a9f0902) (w 0xca435e8667109e 0x1aba1e7c6170902 0x133435e46678b5e 0x185c2408329079e)))) (q (q (q (w 0x12061cb83bc879f 0x171c2e681f11509 0x19140f985b29057 0x20ce07e82c0905f) (w 0x1de249cc2e10cb9 0x4f43bc4ab1826e 0x2af64fd83028ef3 0xc12574c1f108ed)) (q (w 0x24f43154b238f1a 0x8542a78b2f860a 0x28f259ec5cb0b8e 0x43a5a5c00b000e) (w 0x13c1c44b4d800a 0xfac25443898aee 0x18541e74b5181d6 0x2d8e1fc8378879f))) (q (q (w 0x12525b2c6d10601 0x26c431b49bb9376 0x1f7c2578a371602 0x137442a85f709be) (w 0x212c19783cf10a6 0x2dc40644dd907e 0x26c63c68300901b 0xb6407a89bb0c6d)) (q (w 0x17642b786329377 0xc1a2b7ca030926 0x16a42e54b6b8da2 0x2dbe26e850896db) (w 0x1e541bf82390bb9 0x16342c2479596b2 0x2dce211864496e3 0x12f417189b30c6d)))))))) (q (q (q (q (q (q (q (w 0x7b42db4b798bee 0x2e062c2858b16ff 0x2e0e2fb84bd0321 0x18a25c2c0270295) (w 0x17dc25e82e314ea 0x2e1e16489b094eb 0xb241834b898c8a 0x21525c6c6d11717)) (q (w 0x1cdc2ad4b899712 0x2b445c447378d02 0x2dbc22e84291713 0x137441f884b065e) (w 0x2caa5b7c3cf10a6 0x17dc286894d149e 0x128c57e8a3c949f 0x2e3e01f80e88947))) (q (q (w 0x28f25c8cb830fbd 0x15d2586cb0d0196 0x17dc39d8855161e 0xc044f585d30d8e) (w 0xf3c42982cf153a 0x213c41d87df06ee 0x299c075810b01fe 0x2a7c53784a50952)) (q (w 0x117423c841f0852 0x212c1978b6f0a12 0xc0226ec4dd107e 0x253c3638a6785a2) (w 0x26ee25e89ba961f 0x25725b7c5f710a9 0x25725c9c59b0b32 0x27aa2c9c5930b2a)))) (q (q (q (w 0xb8c4f54b9585a2 0x2ba657485c6972f 0x1902372c6e50681 0xe445c0482f905e) (w 0x2e662d485c89703 0x191a5cdc9210609 0x9f43084b9d84fa 0x1b4409e8b9a973f)) (q (w 0x2e0e5c1864b0fbe 0x172c3ef821516f1 0x214428483ab09c6 0x1dcc42a4b839706) (w 0x214c5c184dc8ee7 0x211426e8773079e 0x3ac11c82c08ee7 0x153c4b186249707))) (q (q (w 0x258e2fb85a70b8e 0x2e6e3208b9f0c8d 0x2d2a5cfc3a70b09 0x198c1fe4b4b9096) (w 0x12bc5ae864687fb 0x139c274832e8cc7 0x13a60f7864689cf 0x19743a64b5d8b96)) (q (w 0x284e2138a129743 0x2c7424d4ba39736 0x2e9e2c78632974b 0x167a5d4c19b02ad) (w 0x167e319863703c6 0x1e025d5c61b0d5d 0x153c553478188e6 0x140c3c08ada954f))))) (q (q (q (q (w 0x1b4449d8b428f03 0x2ebe3258787175b 0x1e063c083d310a2 0xee25d8c36b0b8d) (w 0xce619c84470026 0x16342d28579109d 0x2ed607f84a89767 0x2ede2d3838f0b09)) (q (w 0xe761d2839d0ae9 0xe9618089ad0a09 0x167e355874b0b3d 0x191c15c81eb03a9) (w 0x2c3422d49ad8952 0x20fc4d689ff1762 0x12745cd49ad9096 0x161c1c789ad07fe))) (q (q (w 0x169430d876d0b0a 0x2c362fb8ba6935b 0x75a5d3c2750c21 0x283a5dcc2c705da) (w 0x9c41314bbb859e 0x267a5dec2c70586 0xdbc2e34bbf86de 0x32c0618a3c9783)) (q (w 0x12ac04e840e8187 0x13341c7870d0197 0x1174568438f8652 0x1e044238bc38a12) (w 0x1dcc22e8962978b 0x1dce3c0884709ba 0x258e41d8b0f10a9 0x13b25e3c2d11261)))) (q (q (q (w 0xe3c3b94bc98262 0x1e0442384dd10a6 0x21141fa87668ee7 0x213c5e184af099a) (w 0x1e0442384dd0ee6 0x214a3b9c8531086 0x28dc31b4bc5978a 0x13445ac8a031797)) (q (w 0x1e044238bc5095e 0x2f1642a88530bee 0x211c284845d1711 0x12bc3ca4bcd8f02) (w 0x2f1442283f5179a 0x183442985f71086 0x21544b18773064a 0x12bc2688bca8ee7))) (q (q (w 0xcdc05b8b568f2b 0x1864426883912c7 0xcdc21f4b578c2a 0x120c5ab87ba978b) (w 0x2d5e1e7850908ba 0x21545ab84d11041 0x1e0442387731086 0x1eec4b1884c9043)) (q (w 0xf3c22e84830c2a 0x120c5e485088907 0xc8c42186191072 0x211c3b983cf064a) (w 0x2f0a241c8210f02 0x17dc5ac8a030f2a 0x27c3c4477390aa 0x1dce3b988528f2b)))))) (q (q (q (q (q (w 0x1e0442381311721 0x1e044238773108a 0x1f7a3b9c85510a6 0x1e044238b010ef2) (w 0x214442a864b0da2 0x7442db44838906 0x1dca3bcc58b0b0a 0x20aa241c4830c2e)) (q (w 0x17723b9c3230aba 0xe54255482187d6 0x2bd4207809d12c7 0x17d41648aba96af) (w 0x192c36889530602 0x2f0e2fa89529723 0x211c284845d1712 0x1db25c4c8530f02))) (q (q (w 0x16944cf87850aba 0x15ec0d98ab48f0b 0x3d4426883b0a1a 0x210c24b861b01d6) (w 0xfd43888b310da2 0x1d9c4be8b590c96 0x13943ef84af0702 0x211c5c484cf108a)) (q (w 0x2ad642984830f02 0x213c3c28ab110a1 0x271427084cf156a 0xeb4425883f1712) (w 0x2ac63c088470906 0x1b444a98b110601 0x11742418ab58c96 0x2c463c088470a12)))) (q (q (q (w 0x1d843b383ed0c09 0x9ac4cf8683109e 0x153c0ce843b0442 0x254c31583050602) (w 0x4dc3dd879708ce 0x18b43ff8849026a 0x1e1c49d84af0b9e 0x2114558864b0da2)) (q (w 0x211c2418b11099e 0x185c42143ed8f02 0x2cf21f6cab107da 0xfac5da44838b4a) (w 0x136426a832e8ec3 0x162c1d58b7e89ab 0x85418144d98b0a 0xfac1bb87588f03))) (q (q (w 0x171a3acc4a90956 0x32c2524ab18b4e 0x2c4608184a88197 0x2dfe2d682ed0c8d) (w 0xafc161809b04c5 0x195434981c89713 0x1e1c09c85d88393 0x16b417986468d27)) (q (w 0x2f2e0f482349793 0x2d2a5e6c4af0a11 0x196a5a5c2f105e6 0x20ec5d281c707f2) (w 0x12cc25886630dba 0x15ec3ff883d1092 0x210a5e7c5750b1a 0xfc45b14bd18c36))))) (q (q (q (q (w 0x2f4e1688a0e96c7 0x12bc25b8bc90fbd 0x2f161fa8bc49793 0x253c38c8505108d) (w 0x2f163c58bc497ab 0x2f5e07984b9103d 0x12dc3228b4b0fbd 0xea42524bd9895e)) (q (w 0x16c43214bdb8756 0x124c1bb897097bb 0x25c64fa8709087e 0x2e0426c83290195) (w 0x25bc20f80ca97bf 0xef41b4835497c3 0x2f9620f896e97c7 0x7525f3c38b0195))) (q (q (w 0x1ac5a44be983da 0x17062e083049693 0x12aa5efc39117bd 0x8f42ed4beb89aa) (w 0x641a04bed8bfa 0x2e6a1a0c443087e 0x167a2d5c32f0b56 0x2f922cfc6330746)) (q (w 0xd141de4be5884e 0x128e04e84a297df 0x2fc61c8896f0956 0xc6a5f9c94b0a09) (w 0x21325fac6e107b2 0xc6c3704b7796ee 0x6c5fa833e97ef 0x214439885510a6e)))) (q (q (q (w 0x1cc61f6883d1092 0x2fd611182270cb9 0x21241ec86dd060a 0x189c2fd87ff107a) (w 0x11bc4a786c70ed2 0x2134428855108d2 0x1ddc2cf4bf98c36 0x253c2dc883d1092)) (q (w 0x2fee42a856d0bee 0x2bba5fec3431755 0x30c5fe845b07d6 0x26b42c2884506ee) (w 0x11bc22e8bfb0b4a 0x2fe423987bb08d2 0x1464423885317aa 0x30e1f688411096))) (q (q (w 0x19a428684330e61 0x2b6c234846f0f0e 0x14da398c61b109a 0x2c124d6c55502e6) (w 0x1da436386270a9e 0x15d2398c94f0e62 0xc6c34085970736 0x14dc00d833f0dc2)) (q (w 0x1cc42fd86230a6a 0x2b6c2378469135a 0x1e1c5ac86691662 0x2134061884f0a1a) (w 0x10cc30f861b1072 0xfb43ff883d1092 0xa1a061c853108e 0xfd44b845978baa))))))) (q (q (q (q (q (q (w 0x1cc65248ada8dc3 0x267a061c8470186 0xcc429a453d8a7a 0x1641e149718b76) (w 0x1a761d3869c95df 0x2caa38ec3310e39 0xea42e343898712 0x2efc509832e960b)) (q (w 0xe5c1a54bd58b4a 0xc8c194848497f3 0x1b561d486d497f7 0x20aa130c27104c1) (w 0x1b543574b05960a 0x2ff612f82c68dab 0x1cc25ffc5a50b95 0x30e42380c30c2e))) (q (q (w 0x1614396c3a70e59 0xf242f185eb0c82 0xf26425883f0bc2 0x210406184af17e1) (w 0x1da431445eb87da 0x2fc620284a88e63 0x15ea600c3eb1621 0x3945124c03838e)) (q (w 0x20fc1ff8409065e 0x12ac1c584a91096 0x12bc26387df01fe 0x12d442283ed1082) (w 0xffe42380c310aa 0x3943c48b951075 0x177405882390256 0x1cc44fa81bf0886)))) (q (q (q (w 0xfac1ff88430bee 0x3fc25583910952 0xfb44208845095e 0x12d426387df10a6) (w 0x140c42388550186 0x2c423c4c8470186 0xcc43ee4a258816 0x25f45b38761087e)) (q (w 0x1e2451283ff1086 0x131c3ef83ed1082 0x211c42a84b5108a 0x211c28180c3095e) (w 0x1ac1e143ff8186 0x1e260ea85868ec3 0x28962d28bc90cc6 0x1d341fc801b0cb5))) (q (q (w 0x2e940e385370a6a 0x77441d854f0b46 0x15d42bd86630b8e 0xef424083770b5e) (w 0x12cc31687ff107a 0x213c28685b9108a 0x2c8407d80a08cc7 0x100405685f50472)) (q (w 0xf0407285d90bbe 0x15d41978377091e 0x153c2e3858d0b5e 0x198c19883430a6a) (w 0x1c44598837f0cd2 0x14344be8b590f0e 0x1db45bb8a25109e 0x212c41f8bd1109a))))) (q (q (q (q (w 0x12dc3ef884310a6 0x12bc1ff8847108a 0x2b61f688410186 0x198e0618503108d) (w 0x1da431240ad815a 0x282c34883409077 0x212442883df0f16 0x12cc1a0c3ed107a)) (q (w 0xfd442380c30962 0x14bc4228853015a 0x1b4410a8b8a8f17 0x17642af875f0b92) (w 0x142c32385f51696 0x1e2c51285a51636 0x30c25b87df095e 0x214c05683f5108e))) (q (q (w 0x1d823c5c3ff108a 0x10fc3cb8b118662 0x21444be8b6707ca 0x21043c5876d144a) (w 0x211c06183ff07da 0x211442980ad07ea 0xca42d78b9a8f17 0x2e2c2af89d09643)) (q (w 0x1cc42fa864517b2 0x10fc38189f50da2 0x12bc59084810662 0x12cc258852f0682) (w 0x21141fa878b0186 0x211c1ff80ad10a6 0x196a1a0c3ed1082 0x22436e8bcf070e)))) (q (q (q (w 0x10fc2ef8019066a 0x1c44598837f0886 0x14344be8b5916ce 0x1e2c4278341109a) (w 0xffc3ff883d1092 0x211c06184b10966 0x211442980ad07ea 0x2b606188470a06)) (q (w 0x71c55743418bd6 0x1cc608480e4838f 0x12a43988a5313b9 0x210406184af07d6) (w 0x21423c5c0ad07da 0x27761f688411692 0x17345a4c1a1031d 0x1014197855d0a9a))) (q (q (w 0x1cc425480e500e2 0xe2c1e1884b107e 0xf0c30e89dd077a 0x2b406184af108e) (w 0x20fc28d83ed1082 0x186c421871d0682 0x211c30d8a490f16 0x16ec2e388508e3b)) (q (w 0x163419885350a9e 0x19a439885750786 0x14345ac87871662 0x12a44b78377109e) (w 0x210406184af094a 0x1c7442680ad07da 0x128c3ac473190a6 0x14345ac8b3106fe)))))) (q (q (q (q (q (w 0x12bc3988341109e 0x210405683ff0186 0x214c38e884d07da 0x17842b1899e815b) (w 0x2c6c32385e71696 0x1f7c2578a250b4a 0x2c444ab4341896e 0xf9434387970a26)) (q (w 0x18541e483591416 0x21242b6834110a2 0x173c1f68841107a 0x12c425983ff015a) (w 0xd0642380c3108a 0xe5a1e4c667065d 0x185c1aa83c90652 0x11c021807c8bc3))) (q (q (w 0x15545d989950072 0x123c05b80bb042a 0x111c2e6862b07ce 0xdac33586f3087e) (w 0x1b7418d83311762 0x178419183590902 0x24ec5988b0910a2 0x1e1c5ac866f16ce)) (q (w 0x20e4426884312fa 0xd0430c86150c2e 0x20f4424884b107e 0xffc1f688410ffe) (w 0x211425884b3015a 0xe633188470186 0x18aa021c3290b65 0x253c49d86c70b82)))) (q (q (q (w 0x185c05640478f0e 0x271c25184a48177 0x185405643418716 0x26c15b826087cf) (w 0x1f72130c4a90be6 0x102c1978a3d068e 0x20fc30c82610806 0xfb442083411096)) (q (w 0x145c06184af0c8a 0xffc05685eb107e 0xe65e183e70072 0xe2056c3470785) (w 0xe642380bb1492 0x10fa05dc3f50885 0x2a9c2ba40c387ea 0x17dc4f542618a6a))) (q (q (w 0xf9e09880388683 0x209a1ffc6650561 0x13345f343e787ce 0x128e4e285aa891f) (w 0x214409b89211645 0x117459e45ab8072 0xe41f384dd0b5e 0xda45df84808b83)) (q (w 0x16ac2e085e18646 0x17061f383ed1082 0x93612686a90db9 0xf0c2c3807f1795) (w 0x158c1b585cb0eda 0x27144cf85a50aba 0x212c1f385c10a12 0x21042d58039107e))))) (q (q (q (q (w 0x85459145e787da 0x17ae240836b0b9a 0x271427085ab0bce 0xfb442085c10a12) (w 0xe41f3883f1096 0x1eec23384828b83 0x16ac30b8843026a 0x17ac1f380390b82)) (q (w 0x17041e783230b56 0xf3e01c83ed1082 0x133c284845d1721 0xe601c83e7079e) (w 0x2e4a1e7c6090c85 0x1b721f3c6010bfe 0xfb632e83d987b2 0x16ae01580990295))) (q (q (w 0x2f4a2e0c3d510b9 0xf5c43645e7896a 0x198e0d981fc8bd7 0x199642e83d70f31) (w 0x218a335c3d510c5 0x283a337c86d07a6 0x1e62354c2e3098e 0x269c034871d87aa)) (q (w 0x74c16347319072 0x155c2ac8b928eb3 0x1f7609787e08f17 0x217a3ffc799096e) (w 0x2fc06787bd08c6 0x20fe097871c904f 0x11cc1d248478fc2 0x212616e8300874b)))) (q (q (q (w 0x255e10b82190ca9 0x25be168899d1321 0x137e27184df065d 0xc024cac3a30b45) (w 0x8640ab49dd8596 0x42c2564a0f842e 0xb0c13882c6944b 0x219c00589f8947b)) (q (w 0x24de49b877e9493 0x2a9e01382071691 0x832524c0071491 0x74c1614b118a86) (w 0x2d2e115820e9693 0x2dde08480bf0255 0x2e2e59d81950425 0x172a5c8c2710c89))) (q (q (w 0xe445f04b95840a 0x19d62138674974b 0x2ece255809d0949 0x12a25e1c1d90419) (w 0xf0a5e4c427083e 0x19ac3cc4bcf80ea 0x145c2f986208cd7 0x153c2e4886c97a3)) (q (w 0x288421f4bd38b1a 0x4d42424a218936 0x12162f98429090e 0x27e25ecc02f179d) (w 0xea41c94be1820e 0x2e2a5f3c58b0b0e 0x301603a85018a02 0xb02524c8671491))))))))) (q (q (q (q (q (q (q (q (w 0x186c5004c0784be 0x302e03682109813 0x30362a0836b0ad1 0x874597c551165d) (w 0x30462a58194981f 0x304e016845901b1 0xafa60ac1a50329 0x6141064c1783ae)) (q (w 0xb0c04d82be9833 0x271c1a2832e9837 0x30764ff84a8938f 0x176260fc2470bb5) (w 0x9d41314ac39586 0x308e11585ca9843 0x1a7a595cb2b11ed 0x9c417d469f819e))) (q (q (w 0x273a613c1ef184b 0x27bc1824c29859e 0x30ae04b814e93df 0x2e2c0ca815f03b1) (w 0xb3c5734c2d9436 0x30c61eb87a4985f 0x2be140842b015d 0x10ae0a6814b0425)) (q (w 0xf1618983150789 0xc0a619c07514d1 0x2dc6174c35859e 0x30e60bb81fe986f) (w 0x2fa62c58be90b09 0x8e412382c710ed 0x30f6198853a9877 0x30fe1898315077d)))) (q (q (q (w 0x5c60bc8171155d 0x17720bcc50d0bb1 0x2fdc19f4c41848e 0xdfc2ee4bf78616) (w 0x310e12382848bbb 0x2aba4b4c96903f5 0x240a622c3110a3e 0x14a42958c478b8e)) (q (w 0x312e16c87f89893 0x2642626c1f30b6d 0x2b2448e4c4f8436 0x221c3d78851122a) (w 0x42404c812a98a3 0x3fc26d84aa98a7 0x34c06689a498ab 0x2ee65dc82c098af))) (q (q (w 0x8e44a38663058d 0x8744bc89ed0d8e 0x316662b812a8cc7 0x18d235bc1b30d6d) (w 0x10842074a919522 0x317610d87a098b7 0x317e415836b0785 0xc942698b731839)) (q (w 0x16409544d38ed6 0x8ec16a82ac96e7 0x318e05b89ee98c3 0x4d43d18aa30436) (w 0x319627b8053026e 0xe5a633c07114a5 0x153c1d489bd133e 0x18a43158b3d0bee))))) (q (q (q (q (w 0x1b2c554893b15fa 0x2a542338305181e 0x261c30c861d11ce 0x1e8c10d81351546) (w 0x31a627b8053026e 0x31940bb8c671529 0x31a64c38c6913b2 0xd9c32d86e50889)) (q (w 0x18ac070805b0baa 0xb2423381fd13d6 0x24ec33b88e70366 0xb1c160894713ea) (w 0x8e436386cb0c2a 0x5d44f68305152a 0x272463280b702ee 0x4d455188951032))) (q (q (w 0x14c09b87a30436 0x5b44e6405b89ee 0x96c095829700b2 0x285402d8861019a) (w 0x14c27b81370f46 0x14342bb405b8106 0x267c2c688e30386 0x2aa44de854f167a)) (q (w 0x119c60783410c56 0x186430e88e7152a 0x1854473436789ee 0x5dc4f68a95048e) (w 0xd9c4ec8c65016e 0x1b1c365873b1276 0x16c53d82cf186a 0x2a8c10d8c69102e)))) (q (q (q (w 0x4dc09a87ed0f46 0x16e27b80530262 0xd9e06980cd102d 0x1b9647385f711d1) (w 0x1732632c2471851 0x187414f4ae995d2 0x2ba45548c0f152a 0x24ec233862b0a9e)) (q (w 0x2a8c10d83050d96 0x16c09b81350f46 0x16e0fa84f700a6 0x6e402a859103cd) (w 0xdac5154ae985be 0x31ae1b48a2a98d3 0x18542f9858317a1 0xd044f588e70bea))) (q (q (w 0x2a8c171889708ce 0x14c09887ed026a 0x25144c383c109ee 0x84c27b89c900b6) (w 0x1b1c4f3828902da 0xd9c4ec80b11602 0xb461588170132 0x25144c38a9f0786)) (q (w 0x1fb444b89c900b6 0x31b627b80530262 0xca427083a91735 0x29ec16381d3072e) (w 0x4941e088e718ca 0x27640588c6d137a 0xf0c0168c2b06ce 0x1fb444b89c9128a)))))) (q (q (q (q (q (w 0x2a7c27b80530262 0x27aa636c98700b6 0x29ec2f982cf0bea 0xc8c1cb81d30b06) (w 0x18543718a2b08ce 0x205c615809918da 0x1fb444b802d06ce 0x14c09a8aa30262)) (q (w 0x261c54f83c30782 0x272427b805b128a 0x5b453e86c686cf 0x160e1678c370602) (w 0x1424242850d11cd 0x1b1c206873b0af6 0x1c541828329074e 0x74c10a88e3072e))) (q (q (w 0x84c10881b30576 0x319c1a3802f152a 0x160c53d8a15020e 0x4d455181310fda) (w 0xf041bb83c300a6 0xd9c09580eb130e 0x2a7c4e484f7128a 0x191c36a448580b6)) (q (w 0x69c1d383a9046e 0x74c0e68297072e 0x84c10882bb0572 0x28546338347005e) (w 0x160e09583c30782 0x160c3f6874f14f5 0x261c09b848510c2 0xd9c029813113b6)))) (q (q (q (w 0x2a7c4e484f7128a 0x2cd42c34a7d80b6 0x1424276899f046e 0x142c1cb820f00a6) (w 0x14ec191832506d2 0x62c54a8a2b18d2 0x6cc1098b3b02da 0x1b1c4ac89270562)) (q (w 0x43c167800514fa 0x1214430858314f6 0x276c1b3812b01d6 0x14c09887ed026e) (w 0x2a7c1e183310782 0x13dc02d8945130e 0x119c597405b9392 0x14402a8aae86cf))) (q (q (w 0x121628685da80a3 0x160e2c383a90b15 0x251647983d50f5d 0x8021a8c3510061) (w 0x5dc4fe46a38d46 0x19ae335885c93fb 0x217253dc2e30fdd 0xf4c487466f8cde)) (q (w 0x2abe2d4858694fb 0x2cbe284811f09d9 0x160c2c38c4d0585 0xb441db864a966b) (w 0x241c00386d6876f 0x1c0a6820c986f 0x3136003814b02d6 0x31b644080071381))))) (q (q (q (q (w 0x21b2626c16b1899 0x832637c3d70b96 0x26da5c2c20f170a 0xf543cd49b787ea) (w 0x2c6364c7190ee 0x31ce1eb8a3e98db 0x12bc25e864710e1 0x31de60d8b8498eb)) (q (w 0x31da626c00b1899 0x10842084c79839a 0x26cc27a4c7b893e 0x18424d9c2e3097a) (w 0x191c63ec643085a 0x3206548862698ff 0x320e05f81070255 0x532642c1ed0b95))) (q (q (w 0x8ac106821100de 0x2fce5f98628990f 0x2f9a644c09f0959 0x9dc15f4c8b8e2e) (w 0x69c0d1820c991b 0x16b463e8b7e991f 0xa3c15f4b7f85da 0x1036210840c851f)) (q (w 0x12b456780750729 0x406080861098fb 0x324610981cf1435 0x161a649c5b11845) (w 0x4aa2d6c1cf0b5a 0x2cdc1614c9580de 0x1cc40954b37839a 0x9be1378c8c992f)))) (q (q (q (w 0x68e0d381a30415 0x2baa080c1010c1d 0x12dc3fe420b87aa 0x41c4df460f896a) (w 0xf4c3f44aeb90fa 0x22dc1e988e4991b 0x326e23987b49933 0x1f8a64ec4730f91)) (q (w 0x172264fc87d096e 0x2d401b4ca18b4a 0x1bc034800e9947 0x329e1e987ae994b) (w 0x32a62568acf0729 0x1a7a655c0d51929 0x32ac0a6840918fa 0x31f60e9810b0ed6))) (q (q (w 0x4aa656c10b0585 0x1dc0954caf9856 0x1eb2659cc2b1963 0xf543d14cb587aa) (w 0x23a265cc8b7196f 0x183e30787ed098e 0x231265dc3d5116d 0xf943d84cbd810a)) (q (w 0x33062fb8916997f 0x330e3d985f70f61 0x2ea662c5f711cd 0x143443449499292) (w 0x33261d585b2998f 0x2f9a665c2e9057d 0xac4b94ccd83a6 0x33460378212999f))))))) (q (q (q (q (q (q (w 0x23ca669c61517a1 0x22da618c8b91862 0x33563d188e507ae 0x82e1058ca70f3d) (w 0xc942764c319862 0x183c5254ca78646 0x74c30a85169497 0x301c04e8c1b0be6)) (q (w 0x33243224517801a 0x335e13c8cc98c86 0x185c206c49f0819 0x279417f4cd98be6) (w 0x94015821093cb 0x33760e78aae99b7 0x974129800b0eda 0x57c0ec8c8e84a7))) (q (q (w 0x337e2a885c284bb 0x2e7458d4ce1843a 0x16943214b1b8b4a 0x338e1c08496973b) (w 0x14d2672cca70a11 0x14c2f34ac39586 0x11415845e789fe 0x70c4a3895903fa)) (q (w 0x33a60e1857699cf 0xbe2406c4671019 0x1c6a17bc2f702ca 0x1efa17cc50d12c2) (w 0x119c421496188ce 0x33ae41c87bb0c3e 0x33b63de861f0f8d 0x1ee2677c4670f79)))) (q (q (q (w 0x7cc2e54cf188ce 0x118423387ca99e7 0x232c23987c699eb 0x33e6084814a99ef) (w 0x22d267bccf519ed 0x269267dc7c508c6 0x6941084cfd8c3e 0xc8c62f4cff8356)) (q (w 0x34061cb83c098bf 0x8241634d038646 0x3416066825b0256 0x341e0a583c5147d) (w 0xa02684cc2b0581 0x18dc05182390bea 0x1afc5018117055e 0xcba051c2d90cf6))) (q (q (w 0x3144fc46bf8c16 0xbd43234d0b817e 0x146e18c851a9a1b 0x146238bc5270e2d) (w 0x10cc02d45198a4e 0x16ae18b85aa80b7 0x16d263dc09d18f5 0x35c62b45b58a56)) (q (w 0x30460178c1098af 0x1a72604c61d1811 0xc5c396469d862a 0x342e0638d0a8e5b) (w 0x1c92413c0cd104d 0x13dc05d47258016 0x263e4c78c588177 0x2dfa622c1491889))))) (q (q (q (q (w 0x340904b7f82ca 0x31664f08af48243 0x2f121fec30f07f9 0xc4c4e34bc589f2) (w 0x134e19684d2938f 0x203a19cc4fb0671 0x148c5c9480f8646 0x1e1618e87849727)) (q (w 0x1e2a510c4f71441 0x148c1f3478b8a42 0x5c60a1817087cf 0x2d5a3bdc5210ef5) (w 0xe4c2c24b5793c2 0x1c960b587249a1f 0x145a061c4f70185 0x13e43b3425f84be))) (q (q (w 0x1d9e19187848a2f 0x1b823c2c2291365 0xb3c49844f789ee 0x26ce0f685b28dc3) (w 0x17b62a485ed0ed9 0xe5a5d3c5e5174d 0x22046364d118942 0x344e0c8888a98db)) (q (w 0x12a268ac05915ed 0x143429b4d17895e 0x231c1ea87b29a33 0x1e441ea87e89a37) (w 0x347e0f681d89a3b 0x129a690c9270a71 0x347c1064d2387d6 0x349619b85389a3f)))) (q (q (q (w 0x3482693c7290a25 0xf543d54d218a9e 0x14a429585c89a53 0x231c19b89129a57) (w 0x58430e81929a5b 0x34c668f85ca9a5f 0x2f3c699cd031455 0x34de066814c9a6b)) (q (w 0x244a639cc731949 0x7a40ea4ca58aa2 0x1c405645158a2a 0x334069842a9a73) (w 0x34f61fa8a209a77 0x16da69fc0731519 0x24422dbc5870b06 0x2c2154d418aa2))) (q (q (w 0x62406982969a87 0x351e066812a9a8b 0x23d446d80bb1195 0x24be49788d69a93) (w 0x286a6a5c3810af5 0x172a6a6c18915ae 0x16d42e54d4f8b62 0x354e04a82c09aa3)) (q (w 0x17626aac5b10c8d 0x158c2e64d5787ea 0x16c40808bdc9ab3 0x35762368bf69ab7) (w 0x357e48385f71215 0x2c4d485f7186d 0x23126b0cd5f000e 0x35963d88d6387ae)))))) (q (q (q (q (q (w 0x231a6b3c3e30d55 0x2c0a84d6987ae 0x1c926b5c527000e 0x2c0a54d6d84a2) (w 0x24742fb891a9adf 0x35a42fb8d629ae3 0x12f44734d639ae2 0x1a0c3614d698ff6)) (q (w 0x109421182808d07 0x1b0e2fb886e884b 0x1c526b9c09f0581 0x217a6bac5f30c2a) (w 0x14343804cef99de 0x2f8c18983bc9aef 0x35e610283c097c7 0xb026bdc5510c4d))) (q (q (w 0x1de2644c10d1912 0x1de618c8315063e 0x45c05280a900a1 0x8c410740a58232) (w 0xb0c1758d6c8153 0x59466b4117858e 0x17a463d86448233 0x335e23380ba8bd3)) (q (w 0x18426bec4870a11 0x10e6648c7f0086 0x35fe02181f118fd 0x36062db81f10b0d) (w 0x1b0268bc3eb1a2d 0x157c2e64b5f96be 0x36160868b849b07 0x25426c3c46115b5)))) (q (q (q (w 0xa1a4a8c467016e 0xba41604d89848e 0x25f437883b89b17 0x2c3430a87d69b1b) (w 0x364617183029b1f 0x364410f81370f1d 0x12bc6c7877f0da2 0xddc57d421f80a6)) (q (w 0x85410781b30af2 0x1b4439d80751b22 0x87c3bf87770f76 0x87e2c784af1b1e) (w 0x13442718bf91545 0x14c3e9821f0f6a 0xd1455687730faa 0x1334267832f0fb2))) (q (q (w 0x1f3c30d8aa30996 0x188210fc0530f86 0x70c3df812117fa 0xb8c10d8ac70366) (w 0x1ac3dd87b90f1e 0x1f6402c807500e2 0x8a455e44e38fa6 0x1f543c7858f05c6)) (q (w 0x1f4c2718c5f026e 0x87c25784a10722 0x132c19784d10f6a 0x1f6426687c30f9e) (w 0x1f4a271c053099e 0x171c2c487d50b1e 0x1b2450186390b1a 0x86c56383030366))))) (q (q (q (q (w 0x164035878f05c6 0xef41e087bb06d6 0x1ed425784e315f6 0x1f3c265832f09a2) (w 0x133c3ec84cd0f86 0x38c36044e380a6 0xb0416382c90366 0x33b42fb89ab0f7e)) (q (w 0x1ae425080251856 0x12bc1de83c306ee 0x133c3ec84d10f6a 0x185c3eb850d0866) (w 0x2ab43e9821f0fa2 0x132c19784e30686 0x14c26687c30f9e 0x138e10d8b7881c7))) (q (q (w 0x4c42fb81910f69 0x1ae602986170fae 0x26ae25780e31546 0x1643dd8a6519d9) (w 0x4dc3c783c3179e 0x26ac3ec89c50686 0x1f3c071805b1546 0x87c3e880530f86)) (q (w 0x1f6435c87c681c7 0x1f1449584fb099e 0x38e257805301c6 0x87e06680d30f71) (w 0x1c3e7800b0f71 0xe0c32246b98f9e 0x2c00386de8707 0x73460d49ab91fe)))) (q (q (q (w 0x2c003814c957b 0x2c0038a3e99db 0x5dc42e48bd917a 0x14ac2e34d8f917e) (w 0xe0446d4d938a52 0x18ec2844d959172 0x5b40d9820c9b2f 0x366e02e88c49b33)) (q (w 0x367642b81c310d5 0x21f43df847315b5 0x12dc4dc4d9f80a6 0x26fa6d0c6db137e) (w 0x83a6d1c00b000e 0x368a6d2c02703b2 0x1c3694da391da 0x30da6d3c8fb0016))) (q (q (w 0xe8440f4c378016 0x36ae27285089b53 0x2b7610e8add19c1 0x72a4b4c96905fd) (w 0x36b615682af0096 0x2642620c3f51881 0x4d402949fb93f6 0x2a603480a89b5f)) (q (w 0x8421ffc3ff092d 0xb644fd4db18306 0x2ec42c681310fd6 0xda428484af042a) (w 0xef4197836b0b9a 0x1aaa6d9c8cf1126 0xb7449c4db5897e 0x130c25f86dc9273)))))))) (q (q (q (q (q (q (q (w 0x130e2618db4897f 0x5c6d6815302fd 0x279c6c482471886 0x5c0bf4db592b2) (w 0xbb417486a69b6f 0x235c4978c1e9b73 0x122c20b8672983f 0xf665fa83d88917)) (q (w 0x2eca339cb2d0aed 0x102c2564bf58722 0x1cc0c482109b77 0x36fe03789a49b7b) (w 0x37062c786730e35 0x1a9a6e1c7050aed 0xf0a6e2c22f0456 0x36ca6e3c6af1762))) (q (q (w 0x36ce4498355064a 0x17326e4c0731349 0x1a646da4dcb982a 0x36d602586590d1e) (w 0x127407385f50be5 0x20ac1b78509095e 0x233c40786f91b66 0x1c54168862d1126)) (q (w 0xda46e483c29b67 0x224c467880f065e 0x24d411487a09b93 0x1424257849d13f6) (w 0x35d420584031b92 0x163c2a88c810bea 0x15b41688db311aa 0x4c454149fb91a2)))) (q (q (q (w 0x84c59d8c109b67 0x37366d982b10366 0xabc05880eb140d 0x91c4f389591b12) (w 0x374603a8af09b9f 0xab404380171b69 0x25646c48c43055e 0x91c18086c713ce)) (q (w 0x2f3c5788dcc9b6b 0x25644a7805300ea 0x373616883010d8e 0x36cc15881b30a01) (w 0x253c02989fb0a03 0x234c03a82d112b2 0x21e41688a991b9a 0x188c1da853493f7))) (q (q (w 0x16342f98b3d0a16 0x12bc07386390bea 0x26944ef840b0952 0x1b24501892700de) (w 0xed618086c7129e 0xdc23684750db9 0x85432a81e70b3a 0x844028865b0c9a)) (q (w 0x2b9c0b6817b02e6 0xaac078812b0162 0x1b2c33b86c901d6 0x91411d82d10602) (w 0x27ac2fa80ae806f 0x28c257850908ba 0x8ac09586a70212 0x84c10786e30342))))) (q (q (q (q (w 0xbdc01b82b10366 0x1e843e3829f0fd6 0x224409b8daf0262 0x25643168815119a) (w 0x261c1da80530d92 0x22d418086c7129e 0x21e416888d113f6 0x3ac095403790be)) (q (w 0xa1c15780b10147 0x279c45a83b5006e 0x1b1c4a7898712b2 0x234443c82d10602) (w 0x1e8201bc9fb10be 0x23541eb80af826e 0x1b1c4a78053006e 0x22d443c82d10602))) (q (q (w 0x85466d403793f6 0xde30a80368557 0x83a1dac3d51195 0x307a2cec1b3042a) (w 0x6fc50182ad14c6 0xc0436386c912b2 0xb4440a88911b6a 0x18b44c588d7048e)) (q (w 0xdc310852f03ea 0x140201bc87910be 0x253c029898700ea 0x261c4a7450192b2) (w 0x18e42b984969317 0x123e194848e8ae7 0x23224fdc3d71169 0x33dc56d4a63897a)))) (q (q (q (w 0x36d62ae85cc95cf 0x13fc6e6c0531361 0x7740e54dd385a2 0x32a4257856d0c72) (w 0x1bc4d2809f0952 0xc0958a070d2e 0xa1414380170162 0x22443f58a8301da)) (q (w 0x3ac11c81f5102a 0xabc15681310096 0x1b244f389591406 0x374c46583010d8e) (w 0xb4401b823910be 0x157c650400390f2 0x17242fa8ab2806f 0x18fc2e541cb8c82))) (q (q (w 0x1a5e0138c1483bb 0xcba6e9ccf712a5 0x19526acc5af1ab2 0x16c43534dd58d16) (w 0x12a42fa88209baf 0x14c4a748219576 0xc0436381311bb3 0x377609880529bb7)) (q (w 0x17d409880531ba5 0x374e00188d90c8a 0x374a6efc0f90565 0x374e6ed82c9025a) (w 0x21e46e986e10fd5 0x37643634ddb842a 0x21e409a8215186a 0x23526eccdd30fd6)))))) (q (q (q (q (q (w 0x6f40e34de1845e 0xabc1588011048a 0x22d44b180eb13be 0x102c3158dc90aaa) (w 0x142420f850108ba 0x376c09f88d31aea 0x235411885a50b5e 0x1904468858d19be)) (q (w 0x205446688910c2a 0x1b1c4ac800311b2 0x1b3452386cb1276 0xb3c6ec885f05fa) (w 0x99c10a88790fd6 0x374c17a827104fa 0x16941ca41c783de 0x190425582370752))) (q (q (w 0x3ac5418053026e 0x235c4f18dcf0c96 0xbd40b0827d038e 0x1b4400188d903de) (w 0x217c17e86c712b2 0x21e46e987eb059e 0x337c6f041c7842a 0x18242c681f10d4e)) (q (w 0x1854322864711a2 0x2084029427d842a 0x278c32580eb1506 0x71c13e88d7048e) (w 0x2564368800311b2 0x1b3452386c7037e 0x1fac167885f05fa 0x71e10a88791ba6)))) (q (q (q (w 0x369417a81610329 0x72c2d281f31a3e 0x71c6e9800311b2 0x9f6029864a8397) (w 0x15442c6896d0c4d 0x4dc3d0822919be 0x23440e588d504fa 0x1b4400188d90c2a)) (q (w 0x1b3452386cb1276 0x374c3f582cf0602 0x366415641cb90f2 0x72c46b82471886) (w 0xc0436389e712b2 0x374c3f582cf10be 0x37320e3c1c710f2 0x17d44f5845d0a12))) (q (q (w 0xb3c00188d90c8a 0x71c43c8dd30fd6 0x72e1238722838f 0x2f3c5d885410d5d) (w 0x232c1ea85c7116a 0xf94409427d919e 0x2b9a17ec3a50f8e 0x4b4465872380a6)) (q (w 0x12bc00188d909ca 0x169450d47c7838e 0xc46c827d1822 0x232c1ea88b500ea) (w 0x1e841ea88b5179e 0x9f64658231045e 0xf943d0813319ed 0x232c5dd827d11aa))))) (q (q (q (q (w 0x1fac0e384af00a6 0x9f610a88790f8e 0x278c46b86150a01 0x2a0c61a86c712b2) (w 0x217c10a827d099e 0xb3c0e3800311b2 0x9f643c87c70fd6 0x17346d285431829)) (q (w 0x172c2d285b11a3e 0x14c46582fd11aa 0x71c257800311b2 0x21e43e387eb059e) (w 0x28244c542fd84fa 0x1b1c4ac82b10366 0xbf42678a830602 0xb3c0e3800311b2))) (q (q (w 0x9f443c87c70fd6 0x71e16b86548007 0x375c0d68ca104b9 0x9f61c88be884bb) (w 0x80429d81c30a25 0x19c405e80130032 0x8ec12289570d0e 0x5dc14282891886)) (q (w 0xb5e58788d8817b 0x26b217ec87900a6 0x196432a87270a26 0x7040da80130c9a) (w 0x279c49381fb0512 0x91c11d8245128e 0x26444f28a1f0d8e 0x2ba11dc17705a2)))) (q (q (q (w 0x70432d45018436 0xab40ba80870e52 0x310c6c489e30a1e 0x224446b8c1f048e) (w 0x18544684671902a 0x25640df86710f8f 0x8ec4c886c713ce 0x233440a82fd0a02)) (q (w 0x2364168856d1122 0x21e442f80031086 0x29141d5832e8477 0x14044c946718b96) (w 0x234c0e188d902ee 0x16542888ce89027 0x193432c86550e4e 0xab46308247048a))) (q (q (w 0x5bc4ac873b19ce 0x26444c986c702ea 0x204c28081c305a2 0x2334448823b11a6) (w 0xbf4421885f102a 0x8ee43c800311b2 0xa12409ca1d0509 0x70c469482182de)) (q (w 0x196c69389ac92db 0x2352055c2450156 0x262e10a821d17fe 0x18124c9cca111a9) (w 0x11cc32b8adb083a 0x86432e8765017a 0xa1462182a703f6 0x1a9435a893b0cd2))))))) (q (q (q (q (q (q (w 0xb340bb864b0f0e 0x37343e380bd8596 0x8ec31680531196 0x21e442f80031086) (w 0x377a3e3c8cd102a 0x22c1fd86590382 0xdfc2ed85df0bf2 0x15e21fdc69b16b2)) (q (w 0x19640268979132a 0x143c0e182b3010e 0x1974343874d07f6 0x20840ba81570caa) (w 0x2cc436886b51886 0x91c5ac864b16f6 0x224405e87c711ae 0x210c42f8815119a))) (q (q (w 0x14c11d862d0006 0x373416582cd1196 0x1d6c14240bd90f2 0x264a1fdc17719c2) (w 0x14e410a854f0aa2 0x4e009801903fe 0x55c28785fb0bb5 0x4c144450f8e4e)) (q (w 0x251c4f389270156 0x25a436381c1036a 0x2244469898b05fe 0x4e0bb8815119a) (w 0x4c0e1850112d1 0x262c4b6401382ee 0x4a055c9e51026 0x4e0bb80ab048e)))) (q (q (q (w 0x17e610d813d0f41 0x17e4343c96b03f5 0xb3c3f58177054e 0xfec46a45f98026) (w 0xfee323858d0b4a 0x234c0e1850103f5 0xa1435989cb07f6 0xb3c3f584e50bf2)) (q (w 0x4e0bb80130592 0x210c11d80bd1596 0xfee43c885f0006 0x6d432c850f1511) (w 0xabc15680870382 0x279c4ac81bf050e 0x234c4c582ff0d8e 0x4c40a88cd1122))) (q (q (w 0x4e055816f02ea 0x2ae0e18adf0559 0x8ec05e83fb0026 0x21e442f80031086) (w 0xb3c09887ea8007 0x2f443c80030027 0x2f621386708007 0x8ee2f9809d19b1)) (q (w 0xab21fdc6190005 0x33dc5a145f98386 0x14c4a787690d8e 0xa6412e85ca8ce3) (w 0x1b1c18282150ce2 0x9760018053129e 0x43a34dc50d0bbd 0x4ac129811f0942))))) (q (q (q (q (w 0x80c1028b1b052e 0x1874467822f1b8a 0x16145ff800318ae 0xc38b85a5160e) (w 0x2bec1d788b484a7 0x15d40b6837705f2 0x2cc4286858d1a3e 0x172c46888d316b2)) (q (w 0x4b43f586e1042a 0x187456282530ce2 0xc141887904ba 0x94e46a82fd00a6) (w 0x1e840998cf70c55 0x2c8c4a782290ed2 0x14c30e88d10aa2 0x94e42182530006))) (q (q (w 0x97635381ef1ab5 0x2c1a359c78d12f1 0xfec3b6875b83aa 0x94c17e81f502ca) (w 0x204e0d5899e8f8f 0x2c1c0ea81eb1ab5 0x7d43e383fb0eda 0x125a0eac2fd04a6)) (q (w 0x256438482b10862 0x1fac16783030d8e 0x27fc27388c91506 0x193c2578893119e) (w 0x2c6c5ff85a5042a 0x10c617e805310f2 0x14562d2851517fd 0x9743e3c55f133d)))) (q (q (q (w 0x10c45ff81f50a2a 0x75617e825303aa 0x235410e80531645 0xa0eac25303aa) (w 0x106c302425d8c3a 0x168a17ec6270c56 0x2b0459144319742 0x235c2868ce90b1a)) (q (w 0x2d6459888d107f6 0x235228ac87900a6 0x253c363851512f2 0x75412e88d300a6) (w 0x8545ff41d584a6 0xe7c3a685a284a7 0x976674857b0cba 0x15ea28ac7610f41))) (q (q (w 0x1d362868b591662 0x4aa16bc2d710f1 0x25bc62b80eb172a 0x1db443c85870366) (w 0x163456080030c32 0xb443648a030c6a 0x21e4168830110f2 0x24fe2a8893e9043)) (q (w 0x24fc4c88229015d 0x1864497882111aa 0xc43c88d903aa 0xd74312482191a2) (w 0x1dec24589698a6a 0x23c120839d0b2a 0x12143608635082e 0x6fc501893b02f2)))))) (q (q (w 0x1b2436589270e76 0x5e6180850d0d8e 0x224430c88d7125e 0x23641688815119a) (w 0x234416b800310f2 0x1874421882111a6 0x7a45b6448b8006 0x2642410c7890b0e)) (q (w 0x18d43bf86d10a02 0xb440ea88210b1a 0x14063b681f510f2 0x235410e893f1321) (w 0x21e446c88d10a02 0x18741fd892f0916 0x48b8006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,117660227911766),(3,1026919682631073927),(5,1026919682631073939),(7,80274013601808),(9,1013427569674395707),(27,9335137998015349260457),(28,11677712430),(33,76473487395749536770457772),(35,7584071768),(40,16616688715103144019930474951534026758),(41,1835103),(45,14630510679),(66,1135020363647705166),(81,10067492891),(82,3166841946425577600608726120151796729356886022),(84,132502896590993),(85,481918149437308975),(86,113812943519879),(87,123709420126224),(93,12618090910408166268950),(94,8892357585753643434160),(97,12618090910408166268998),(101,8929215044004330766538),(109,139103322202328),(113,121506236194840),(114,113809252540462),(115,68727262117948),(128,1103514965451964596),(139,68915671624569631903293594),(140,9335133493863080468661),(144,8634008574435555172495),(156,3449203),(160,9798991907),(165,106663836270726),(166,106664104706182),(167,106664641577094),(168,15234908294),(171,14905419600110310195234),(172,106663970488454),(173,106664238923910),(174,106664775794822),(181,107214464712872),(184,2089335797133173826439968242941962),(188,1393954485036238174074660543133382001258094626),(190,10846928735012546469894),(191,10847144907794660253702),(199,819750800968704134),(200,68727262117917),(201,1035923583082487942),(202,1035927981128999046),(203,1035927981531652230),(207,15975348768584749072392),(209,833262149740863630),(223,3383667),(227,960671695881713977011655163933),(228,2028384577127457100133599765872650),(229,4243174508307478405146),(234,123159665131606),(235,128654538801323),(236,128655344107691),(237,128655344124075),(238,1139543211708489904),(243,126034501461787381667807244),(261,131955220938849),(271,100615515725848),(278,1058466323049865370),(285,9003105606939358675099),(294,16617053857906804222975521130776256530),(295,2312442300355490579888528234397714),(297,139104396075057),(302,33067857343278268256500813882572209388418291269666),(303,9003105586046356021395),(304,896376796195283413657660768326),(305,1089971177462849682),(306,1089973376486105234),(310,15385107008019447037972),(311,102816753819818),(318,8670987648569691291822),(327,846779546699489450),(328,1040455772025438313),(329,846779546565034131),(335,12416630936),(336,4612203984617176784951),(341,96217401974833),(345,423370803921633306),(363,1135024766324555862),(379,138551150198940),(380,4243233078744483151910),(382,13873626950668336824372),(388,9798991939),(397,14499591248083033849922),(412,103375480398456633684475911),(415,12027664488512367419398),(416,68727194976316),(421,127008023109834),(424,4665484109443757495728421985124487),(425,1035941177416278150),(426,8486466158039662133442),(427,1035945575865442438),(435,508963388580560921),(444,2028466290842674116885172300431366),(447,3416435),(449,139104597278893),(452,60154260313955814260865013033078472780),(455,8929282601297611768013),(457,119860593524939),(458,128656686547147),(459,128657491853515),(462,1630361895557636173),(466,436900847075950617),(474,1008923970047172625),(475,563001634427650090),(482,13893132463),(484,76473450457222096153542850),(487,1139544312226742453),(492,2292159902540046336915620455915554),(499,309520375071023889232731373602),(502,18777373921608059592012762774524723234),(509,133605025595478),(510,282280555275775397087943393298),(511,232760536037143348928926007322),(518,995413179554291858),(519,1089988771796639890),(520,1089990970819895442),(530,7859263338288086687922),(533,873794544776364166),(536,2515296122368525333366585419956258),(540,1053945129088696474),(541,131953073455153),(542,206715166056473),(553,1013429227533009096),(571,833263249520951440),(573,32644945174212514352021530),(575,131951059410991),(576,1053962173465329862),(577,139104396075096),(578,13651113095330943262770),(581,1135036313076449366),(582,3547451),(583,8929237562002467578061),(593,626470808561485763231843156162),(607,123315045737123898500644930),(609,122408351372412926619615298),(617,1139531116543705242),(618,8412710713539151020189),(620,9298240006267967611082),(622,1013422079767593006),(623,8412728729037172129949),(625,4612203982415468929041),(627,9335079443521531822237),(628,1139540462862213293),(629,76473265962754263198695580),(634,14020088508102268911676),(635,124829228345221518832894039),(638,14462679751585358856270),(647,67133518563449852033142546417290903586),(648,194621209362531),(649,194621209395299),(650,963884132999020560),(651,481935743771099215),(652,1859799),(653,16242262243),(670,1139543212648358115),(674,15637995687),(685,13282160193960348811304),(690,131957033582792),(691,131957033582760),(692,128108541313192),(693,131957033337000),(695,567652471836953652352421959925243681923154),(696,2621617),(697,63145347823023719496319548222385512474),(703,15101296729),(705,129207784546474),(713,20771398481735503198137239968799850530),(715,11437508310083813433366),(718,96216797290539),(719,63140865388219903370051416335550316610),(720,13429788191944845393964),(721,13429788193594314162220),(725,14161338519),(726,1139539913509036205),(729,1080994218401956012),(730,1135037413930541228),(731,9298240006267967209642),(736,927841585306451985),(750,1878064824006098994),(752,9335137988668561154249),(755,4612122917624927969328),(756,9335142488417951441051),(757,1080963971429089297),(758,15235178663),(764,11585037196439035723823),(770,13724936101522781667380),(774,138554908754132),(775,1135026963334570077),(776,134706416484532),(777,16443482301),(798,981897978263421023),(805,3539038),(806,14351864145614343323654),(807,132506990731465),(808,14499438098204019736582),(809,837748151007264784),(810,14315123789751604543522),(811,206715971444761),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,123709823819987),(816,15101239507),(817,56522964173095614076338190),(818,927841588461051958),(819,9335137995266369102024),(820,3449191),(821,1008919578443644982),(822,3481873),(823,1080987069697146934),(824,132506185285784),(825,1914089222441812010),(826,68917073748282960992862402),(827,3449113),(828,3547417),(829,3416349),(830,3514653),(831,3547421),(832,14499591230488700059682),(833,11695686131284848214050),(834,15532626910815719833608),(835,26391433527334),(836,120960977100942),(837,3186983),(840,3187015),(841,522480785271013458),(842,14647165200672710262850),(843,1049465169229701263),(845,13651108587333000773682),(846,1026942225639629000),(847,120410952851598),(848,1013430327178846411),(849,423364206314962958),(850,3547439),(851,963869287847886934),(852,4612122919274195320861),(853,14942313105852063088706),(854,1080963428250878096),(855,1085497268005273800),(856,8412728726839155589314),(857,7584071727),(858,3547447),(859,1360181105307025455),(860,810742502202212376),(861,26391433527310),(862,1013430876800450760),(863,76473598022154291630325941),(864,1711436585595797564),(865,1089971173771354166),(866,9798991973),(872,3547457),(873,126453636186214),(874,76171219020333937954742472),(875,133050705952882),(876,131951194325104),(877,85771705958428),(878,15052993570294320398402),(879,128652659441770),(880,51681006321693),(881,8486322025257252348046),(882,1135040161635016794),(883,16174129201),(887,3481935),(888,3514703),(890,8412728728488423030978),(891,222109000089699),(892,76171219020333937954750664),(894,1441290430901878830),(896,1612350795918622790),(898,16174678125),(899,1695939),(900,3383643),(901,3416411),(902,1058469622188753101),(904,3514715),(906,15705358563),(907,1859767),(909,3473502),(910,819734303528837174),(911,3514721),(912,7785480286),(913,1008923974476505180),(914,1026919683100868776),(917,8634008573885262446727),(918,1026942225236975816),(919,8412728729038447247554),(920,819733753772818478),(921,50031738896413),(923,2271889873848535090615370251567138),(925,3383659),(926,206715971362841),(928,13355960682153647882282),(934,4243233078744483184682),(935,21475319837),(937,3088753),(938,3023169),(939,2842718),(940,1058448728716075162),(941,76473450479738993033724076),(942,78618302996522),(944,13893157009),(947,76473487400253688167121097),(949,14698438810),(950,16242229475),(951,132505983885488),(953,1135039612953878729),(954,1715935237286715480),(956,1135039063264878779),(957,259998541189180248672323338274),(960,21476286524),(961,134706416525492),(962,4612194984015260000273),(963,3440734),(964,8707921672960638042284),(965,309519165997612314212440637474),(966,2629726),(970,1053958323832209555),(988,83572682702872),(995,1139543212648358057),(1006,100065289355292),(1023,6715051743127529766928),(1024,2170465435547780508135207559380998),(1026,13893157015),(1028,1914089222441615402),(1030,4280068011299847987225),(1031,8486488679886425268418),(1033,1139543212647915689),(1035,981902376309932127),(1037,125908712800351),(1039,2028448957264014187361744988487686),(1040,8892393622247847706798),(1041,7822338331541016559750),(1043,680124364347875382),(1045,1135039612953886924),(1047,9335151511563212128460),(1049,103366643826845),(1051,981897980679020598),(1053,226507180802136),(1055,819741450354417718),(1059,819708463797420060),(1060,21475860533),(1118,927840490828922958),(1168,95667176218673),(1169,196819561537603),(1170,196819561537571),(1171,3383655),(1172,2941249),(1173,981897978665754648),(1174,1035951067181686880),(1175,1135040161366581334),(1176,6308724784),(1177,1080987066072694873),(1178,113813010899089),(1179,3121200),(1180,15089999657227509891106),(1181,3449209),(1182,3088705),(1184,7785480240),(1185,21475762193),(1186,1080987065535823951),(1187,3383599),(1188,284755528955165385041084342294),(1189,3088737),(1190,1693417239149863000),(1191,3383390),(1192,468422193693638681),(1193,7785398360),(1194,2891870),(1195,14315123789751940145186),(1196,3383611),(1197,1080990364070625377),(1198,2028448957264014187371642338213922),(1199,3481959),(1200,837753099548024890),(1201,8634067138824441004186),(1202,68725987041368),(1203,27649802344),(1204,113652235435006656753975369),(1207,562982392235900954),(1208,13208765035231608365154),(1209,1058448728514674830),(1210,11142297321521979711530),(1211,113812742398087),(1212,21475762223),(1213,8855419025868775497821),(1214,3506270),(1215,113808983547975),(1216,1080949679992578107),(1217,13892698183),(1218,113811266068646),(1219,119861130412127),(1220,11142315338119512449038),(1222,1094481374629748870),(1223,100615649869910),(1224,175930249535536),(1226,1639378441600868396),(1227,508966138500808752),(1228,4612194984016065790000),(1229,139104596893867),(1230,1445688469694529562),(1231,139104396075240),(1232,7490080713748104462364),(1233,1139543212648317130),(1234,117657543163990),(1235,819733752497750062),(1236,138548264091772),(1237,1053941280395296874),(1238,1612345298024587305),(1239,3449143),(1240,770108),(1241,1080994218401956011),(1242,125908444364895),(1243,34760196396652087829258266),(1244,119856566419546),(1245,37783211930970660580843549),(1246,1135026967227105375),(1247,123155101302880),(1248,102264380375098),(1249,13893189787),(1250,9335079445721964413122),(1251,626467483757186866425871523994),(1252,119861129502799),(1253,3481903),(1254,25841073528846),(1255,32989040230422),(1256,16175136817),(1257,76473487368724642081915051),(1258,13651108582383788974135),(1259,963883579753939039),(1260,981902378725531702),(1261,125908712865887),(1262,21475319861),(1264,14765744323),(1267,3383607),(1268,120409074057386),(1269,7785349180),(1270,30239925600278),(1271,30239791300630),(1272,16980418780),(1273,3449175),(1274,3383639),(1275,3088727),(1276,100065357119542),(1277,963883577538953233),(1278,3800452647788931833870),(1279,9335079443522806939842),(1280,1008923976489705526),(1281,3416445),(1282,2810177),(1283,113811198787734),(1284,113811266068650),(1285,14315123807345938333762),(1286,1135006073687965820),(1287,14905419600110645796898),(1288,120409073827982),(1289,139104060383445),(1290,102814740168794),(1291,1058448728581857446),(1292,990912329109119178),(1293,1053944579131490446),(1295,270242369075724302),(1296,27506309415048039130251290),(1297,9335079445721628868802),(1298,120410617757883),(1299,139104395829424),(1300,96216797241383),(1301,1035945575462789254),(1302,8929260079443331440723),(1303,138548934582331),(1304,68725785362461),(1305,1035930179346415677),(1306,1089973374874959933),(1307,1135002774078464046),(1308,1135035759427665981),(1309,1612350795918393382),(1310,102816485294234),(1311,113259496652878),(1312,8634085096041432768608),(1313,846779546565255338),(1314,132505715417264),(1315,3481969),(1316,819754099772031030),(1317,1135030266030686301),(1318,129206173802669),(1319,37783175123059703584325706),(1320,76171219020333935068840108),(1321,127007485706375),(1322,118761685803158),(1323,16174678121),(1324,1860019635412615194),(1325,117661570195551),(1326,68723436503066),(1327,21475221521),(1328,1053959974374162527),(1329,8043744255183340355613),(1330,463901001343180814),(1331,21475860539),(1332,118211392684167),(1333,963883579619401744),(1334,11142315338119445266446),(1335,963883581632667694),(1336,1080981572138434655),(1337,6980091992),(1338,563013181447536669),(1339,27649237009),(1340,8486466091509342396455),(1341,1008892086827352125),(1342,1080990361252012111),(1343,1090000864007831664),(1344,131949046661206),(1345,8043744272225300602907),(1346,1135037413930401964),(1347,14429339750),(1348,7651246166),(1349,76171219020333934464827560),(1350,113809588076679),(1351,102816753819802),(1352,1697925786780926012),(1353,563013732344332380),(1354,1035947775424774239),(1355,120960977617083),(1356,3375164),(1357,270248416591085594),(1358,32438948700186),(1359,981902378188660782),(1360,1044952773106204758),(1361,981902376712265752),(1362,8486186851289478258712),(1363,100067437764751),(1364,1080983771698561119),(1365,2621629),(1366,129207314800838),(1367,1085496717980573866),(1368,132506923630797),(1369,25234841716),(1370,139102985633880),(1371,206715904262229),(1372,963849492678582358),(1373,1139544861244612796),(1374,846779546028318867),(1375,1139544312227045589),(1377,35063091988392191936053318),(1378,7651115062),(1379,270242369075757070),(1380,4612167936026263822350),(1382,76472970792326687528386754),(1383,120410617782426),(1384,68727195025496),(1385,113810661818503),(1386,1666400589322010674),(1387,129207314800775),(1388,127007486189710),(1389,53332622934104),(1390,62129655570479),(1392,32989308600346),(1393,94012271190042),(1394,423388948615282714),(1396,1032476148866230692937556271121),(1397,1008891537675518010),(1398,14430101639),(1399,13893156879),(1400,129207314800782),(1401,517946396431851546),(1402,70730278001252019864174786),(1403,10335928343),(1404,1396200556410101798),(1405,13893189807),(1406,13893189767),(1407,963884133267947606),(1408,21475860509),(1409,13208332681418425950255),(1410,1135039612953886923),(1411,1139543212648317098),(1412,206715770167384),(1413,995415928602255502),(1414,14020088509202183315548),(1415,8389378107),(1416,1049465718582927530),(1417,62266542601573591473905690),(1418,1058448728581857422),(1419,120409141239986),(1420,972888033719287913),(1421,1139543212648267957),(1422,7505387856700126030729720984199195),(1423,139102985822317),(1424,1139543762806735053),(1425,770096),(1426,8670992143371883397274),(1427,139100838338653),(1428,990912328639144083),(1429,896344759033901351275193958474),(1430,3481963),(1431,76170628652458287556034715),(1432,3416427),(1433,139104060407989),(1434,76171182131347188388020378),(1435,842269349196808334),(1436,1139531663749259406),(1437,96218677321870),(1438,16175169624),(1439,8412728726838417309849),(1440,16174096433),(1441,206729662832728),(1442,9298244509318241878237),(1443,134702725243050),(1444,1058449279075868826),(1445,1085463729074946190),(1446,981886983818403975),(1447,123314123386402266375880770),(1448,120960976576539),(1449,121502545199192),(1450,1035925232752582790),(1451,599233709292125307270466224332),(1452,3407966),(1453,563003286044213277),(1454,1139543212715376813),(1455,563013181648896060),(1456,563013732344250460),(1457,2332724719933924086383570313297926),(1458,3547196),(1459,3514711),(1460,8301998703555248275590),(1461,29058629680),(1463,1135002771461660718),(1464,129207784521837),(1465,10335993871),(1466,62129319952472),(1467,120406792102030),(1468,563013181447208989),(1469,51680737902614),(1470,423386197420032025),(1471,1139543762403811501),(1472,76171182131347190535807180),(1473,103366642786331),(1474,873795096478564498),(1475,1548382),(1476,8929070911221921120426),(1477,8486322025257252274310),(1478,29059686448),(1479,4381495706021261461097490666356870),(1480,1139544860908757171),(1481,2535581007851665260734022372622370),(1483,68727262085149),(1484,1085496718383251629),(1485,1139543762471190740),(1486,1139544862318485692),(1487,1062978719844114637),(1489,1139543762471190745),(1490,73148683047312037668110543),(1491,16443408563),(1492,122105197364106410166902818),(1493,1085497267870949576),(1494,238072522219608),(1495,16174006360),(1496,132506990485703),(1497,120960977551507),(1498,120960977617053),(1499,1085496717980950733),(1500,9335106446426121814170),(1502,8929066404872709161106),(1503,1139543212648243401),(1504,132506990616777),(1505,8633913992795529773222),(1506,4243215057748501389391),(1507,68725785452592),(1508,120411087610010),(1509,797232803033186448),(1510,15101263965),(1511,13893157039),(1512,604185469818179189645885489330),(1513,6715407537944660877366),(1514,76473450479740094625972418),(1515,136128400889713847613745612530154444308486),(1516,113811198894215),(1517,130306826453197),(1518,1139544862318100653),(1519,623994928667413969166757707983),(1520,842273196279382070),(1521,1035947225669820618),(1522,1058466323519676623),(1523,1058470171877425322),(1524,1058470170803519662),(1525,68916852301775236653883546),(1526,13651153627726985224245),(1527,127007486197961),(1528,990912328840200339),(1529,522470889397911640),(1530,1058466873409659027),(1531,247614002861602096447494873094),(1532,8634116677871190270156),(1533,123159866687693),(1534,1094477525197996179),(1535,139104396075184),(1536,990912325082046547),(1537,13355924648406880313355),(1538,1035941725963935914),(1539,1094478076094660755),(1540,127008626122806),(1541,932341891634348177),(1542,15637995688),(1543,62129319903279),(1544,109413622153383),(1545,896316391606640786),(1547,8633923006042299809964),(1548,1040428282691272873),(1549,103366643761299),(1550,76472970792326687394119834),(1552,1103514961828012178),(1553,132506990272685),(1554,1135011021960085660),(1555,1135011021960126620),(1556,265742617940303894),(1557,106664641618054),(1558,70730646787499311108309126),(1559,265742617134997526),(1560,131956429406352),(1561,118211392954503),(1562,175925820260381),(1563,8929251051358054056050),(1564,11142297321521979711502),(1565,62265952296756033513513011),(1566,1612398074918617126),(1567,13893132430),(1568,111829918476942290041921591),(1569,1396179110363324454),(1570,29922832695026112912244742),(1571,129757943210096),(1572,1876080),(1573,8855139785649448001595),(1574,8412526042313250930856),(1575,1441220604195102737),(1576,623994323982922527993578258446),(1577,120410684416142),(1578,139102919409821),(1579,12282159190),(1580,8634067138824709456076),(1581,1089992620221554834),(1582,963849490866249775),(1583,9298244509316563935374),(1585,391843407372533785),(1586,517946396431851542),(1587,15503843463),(1588,1049465171377447046),(1589,1035947225669755014),(1590,837768498281513018),(1591,8707682954685415079953),(1592,927843787484176442),(1593,7600846768577071595633),(1594,71333560152741101678542877),(1595,7158183480145401471146),(1596,7158183480145401471149),(1597,133055739748507),(1598,986406528444915883),(1599,1139543762470928564),(1600,563013732344332348),(1601,102814606057614),(1602,132502963724459),(1603,8892204438074592379026),(1604,986399381686542483),(1605,8670996655219123085482),(1606,927827292729384988),(1607,101716571013289),(1608,837765749569536142),(1609,139104395583661),(1610,96217603424391),(1611,6715308479642773930030),(1612,1080983771161567322),(1613,702645111263797276),(1614,981868288160776281),(1615,8264979100320718872634),(1617,3122240455364105195389047207106953556619509767),(1618,1135033558256984169),(1619,1135028616763613340),(1620,1053962723422486682),(1621,118209245298823),(1622,120409141239978),(1623,873796744336490630),(1624,7600842269375960580230),(1625,62266837853094002950275206),(1626,1053921484756230223),(1627,981863890114265167),(1628,981897978128900186),(1629,981897974974726161),(1630,1135040160829710414),(1631,1089950282312196193),(1632,1089999761073676394),(1633,1135040156668960784),(1634,1089990964980654170),(1635,8486321992267675230262),(1636,9335151511563211866284),(1637,1139513522210095274),(1638,8670987648019868377263),(1639,8670811983991209574535),(1640,96218677297287),(1641,604188190048847275151204991154),(1642,1080983771161952346),(1643,12618090910408098652182),(1645,96768768532615),(1646,1085496717980590253),(1647,1657386792527913008),(1648,1657386792527913007),(1649,104576031423286146071388186),(1650,9298172442927036965020),(1653,783709904019308590),(1654,8412589094906856038568),(1655,963870386016690230),(1656,684627416702459991),(1657,132503836164269),(1658,123155503587415),(1659,123159664853081),(1660,986394982230483078),(1661,7896134288640320413774),(1662,100615112933462),(1663,128104850071694),(1664,1053962173465329806),(1665,1053962173465305230),(1666,6899906538517656977555),(1667,788221753809748046),(1668,7158183480143924879494),(1669,10268893238),(1670,76473265944722270892425372),(1671,8707921672962785788108),(1672,1053963822531436699),(1673,9297996746458153828381),(1674,10334953487),(1675,120406858768467),(1676,13208386729564038815782),(1677,1135020365459718241),(1678,927827294809759772),(1679,8744810635517526139046),(1680,1860114746121437222),(1681,990912328102002771),(1682,13208337187767973437478),(1684,1035907085978312783),(1685,16175112368),(1686,9298194954321929101383),(1687,824258249289425030),(1688,8892384588107202551974),(1689,579425459663930110100766834822),(1690,579425459663930110099156222086),(1691,873798944500670598),(1692,13893181575),(1693,873798944769106062),(1694,34759975017706604842237978),(1695,113811198763143),(1696,1089997561312190569),(1697,564559297458000805908477755526),(1698,828762948696924295),(1699,100615649910926),(1700,846824135148410040490903928854),(1701,13355924648408021327914),(1702,66196326413717610819600519),(1703,139104395591853),(1704,9298244509317503254700),(1705,846779546229465235),(1706,1139543211641372845),(1707,13651113095330339184727),(1708,626470506403817828721353949353),(1709,9335142504910625865901),(1710,2028461339686942996186841982640134),(1711,138554707320949),(1712,9298248983227028275317),(1713,9298249016214658392081),(1714,1089984369185931377),(1715,122407908650548009623896081),(1716,8929206002164486258781),(1717,124806650757288),(1718,8412557571359201657000),(1719,68915929865476964466614406),(1720,1135040163111411824),(1721,950362888018804883),(1723,13208386732862775025734),(1724,932356185419800747),(1725,206715971575911),(1726,8302025742749292626072),(1727,76473487395749536770457777),(1728,9298240006267967250602),(1729,132506654736553),(1730,66195846802871445708161179),(1731,53332622934103),(1732,1396179110363324438),(1733,1139513522210095258),(1734,423381800648753166),(1735,8486430115490425069607),(1736,175930249445405),(1737,1974501),(1738,8265123242997524987979),(1739,1139545411805782232),(1741,8929151935873978343439),(1742,8633913996085943459883),(1743,1008908581313675322),(1744,8265123215512351850589),(1745,1008905284121591904),(1746,70729023428980979902242951),(1747,1035926881885814886),(1748,2028471242602572963435951522136070),(1749,139103322177693),(1750,777516413555760094553181634604),(1751,1253471),(1752,792729753027199111),(1753,8302016735541581013019),(1754,132506654941360),(1755,10847144907794660253719),(1756,9335016375533689962582),(1757,1094495119531524243),(1758,932345739992227975),(1759,963866537323782230),(1760,4612194984015730294826),(1761,13356528173640116355114),(1762,8892294512816187367510),(1763,8892393619499203027086),(1765,8892366571509669748870),(1768,129207314800815),(1770,10884029392041627942946),(1774,1286239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2054466889102f1 0x1874468417985a2 0x122c46981790a03 0xb5c1fd88d7125e) (w 0x5e6001887911b2 0xc0216bcdb310f1 0x7544a786c70026 0x158c19743fb90f2)) (q (w 0x24fe3b389c48917 0x233c4c380751b8d 0x25b65d1850892d7 0x18744b5898b899e) (w 0x25ae001861903aa 0x249c1588a290a6d 0x174c18086c712b2 0x256449d82af0c4e))) (q (q (w 0x4c18086c70d96 0x21e44c382d700ea 0x154430c88d703aa 0x2354001861d11a2) (w 0x262c0bc83fb12d6 0x5e40ea80030c32 0x1b1c6d98a5885af 0x2082181c1c30606)) (q (w 0x85418188d30e2e 0xc16b88430b96 0x208643c81d50026 0x5940f581011335) (w 0x234c38b87890b0e 0x208446a821d0606 0xc43c86190026 0xb5c421817903aa)))) (q (q (q (w 0x133c30c896c8027 0x5e40ea80030026 0x16bc1cb8afa8027 0x1d5466f41018b4a) (w 0x235405782291286 0x1874468810105af 0x261c009858d0006 0x4060ea817907f6)) (q (w 0x2a744f585d308f5 0x1fac541845d059e 0xc0a23dc1310a12 0xdac16785cd042a) (w 0x11ec27289c50fd6 0x16bc46984810386 0x163444988cf0b4a 0x2b742804303930e))) (q (q (w 0x404421830311aa 0xc43c861911ae 0x16341fd817903aa 0x2eb439f41018026) (w 0x2f8c1bb85750e8a 0x2d5a181c50908ba 0x14341818af50cbe 0x224c2d285af11a6)) (q (w 0x75426780130b1a 0x1874468861911ae 0x40600181790202 0xb5a0bcc7830a11) (w 0xc30e88d10202 0x4e009858d03aa 0x4063fd85f70ff9 0x21820eac3f515a9))))) (q (q (q (q (w 0x118428242d792ca 0xb1c0f582fa8607 0x1cc10843fb8582 0xc2c187844888f7) (w 0x197e11283048a03 0x1fa2172c68305c9 0xf4c48a468385c6 0xcdc581473f9182)) (q (w 0x1d5603982128e8b 0x208668e84c71a35 0xdcc01f43038606 0x23141ea87b092d7) (w 0x262e4a78a7692db 0x264e28284b51975 0x33b216bc2d710e1 0x241c61b49df82d6))) (q (q (w 0x86c02e8ac693c7 0x206119808093cb 0x28763d984b50f45 0x28a63fc82e31239) (w 0x130626284c10db9 0xc3c44a85171149 0xbce1798d54898b 0x29663fc8bff0fed)) (q (w 0x2a0e29285210c49 0x2b06003800b001d 0x1e42565c21b0f31 0xf3425f4add859e) (w 0x2b7e1198d82897f 0x1252573c3d3110d 0x34925b6c49716c6 0x11843154b9582ee)))) (q (q (q (w 0x23042c788c29743 0x2eee17386a6975b 0x352a573cae710ed 0x2c36c4c158386) (w 0x22544ae4c1f800e 0x257244ac8dd1032 0x30de41689011152 0x318648c84b511c5)) (q (w 0x1962650c1ef1a9d 0x277a07cc0f701f2 0x33660d58cbb83d2 0x2302673c1771a31) (w 0x35ec4434cb5996a 0x70c48a4ce99106 0x1c4dc4ced910e 0x240c60f4d258016))) (q (q (w 0x349e19b890e983f 0xf4c6aac4730f89 0x237c6924d759266 0xf54239878e9a4b) (w 0x2b026aac5051aaa 0x11cc3ec4ac18f52 0x36ce23987be9b33 0x371e28284b51a35)) (q (w 0x371c6aa84b51b31 0x13fc6ba85049b8f 0x2eb4463495592aa 0x372607e82c29aeb) (w 0x37364638bad0c71 0x373e46c892f0c6d 0x264a53eca7d117d 0x371c50e88e9193a)))))) (q (q (q (q (q (w 0x2b4448d49939aaa 0x70c48c4c9d923a 0x1c6b74d559116 0x2d4c3224d6f82d6) (w 0x371e13a826496a7 0x64a64fcc9f10f5 0x35c42424dd3805e 0x3302242c91b122a)) (q (w 0x163c5b04cc18b1e 0x37660a6858a9baf 0x376e3ea846311a9 0x1ec26efc3c30415) (w 0xe9c6884d9b9b36 0x87e063821e9a23 0x203a08cc2770231 0x25c6a9480f863e))) (q (q (w 0x356e0b28d5a9aa7 0x34120e4c1450391 0x148c2184d05820e 0x2fae3b58bea8863) (w 0x3632278c4f11291 0x13cc181494989f2 0x13ce27c8ce28607 0x2db205ecd2b0179)) (q (w 0x34c69b4b6d89f2 0x1216242890e99c7 0x103c210832912c5 0x30c4484d379952) (w 0x1cf26c6c30b115a 0x37863ea88d51ae2 0x1b5a6f1ccdf11c9 0x28546d089a5136e)))) (q (q (q (w 0x1b4a4dbc0eb09fe 0x2c8435f4de58a1a 0x379e0b489ff0c8a 0x23c26f4c1e903ad) (w 0x280c5864deb8b1e 0x1c2c1bf856e961b 0x37b64e8807c8adf 0x21e26f7c5d70af5)) (q (w 0x12f43f1496192c2 0x34bc14b4df190f6 0x2b446524d2f84e2 0x292c5af4df394e6) (w 0x337a5afc8f511ee 0x14044484df58b1e 0x16de0f985b68a03 0x37de46984670fa5))) (q (q (w 0x37e63fa80f511c1 0x1d4e66f87531299 0x17dc2c78a911299 0x213c42a884d19d6) (w 0x53a4a6c85310a2 0x17dc3a94a9184b6 0x118443e47538b1e 0x1de463b4ceb90f2)) (q (w 0x37cc6a0477983a6 0x119c3e84d4194e6 0x119c3a94df391a2 0x222c44488871106) (w 0x1d4e44287bf10f2 0x18e431a84bd0201 0x327243cc635198a 0x118446c4cc59a82))))) (q (q (q (q (w 0x6c5fb4d4191ee 0xf5c3d64bf78a6e 0x72602781c89bf7 0x1fba6b3c3dd1acd) (w 0x378c4704c9b9936 0x37f60d982ac9bc7 0x368a6ffc1811785 0x23ca6d1c6a708c2)) (q (w 0x1dea700c8d508c2 0x341414b4e038bf6 0x82a682c25b019a 0x82e0958a0700d2) (w 0x1b62699cd330785 0x187c7004d059a0a 0x24bc2a887209c0b 0x3814230861f11a2))) (q (q (w 0x1c8630c84ff198a 0x3816230861f0025 0x10aa278c4b709e1 0x1acc01c4e07878a) (w 0x6cc1648ac69c13 0x383616382c11c17 0xb0c160825b0299 0x3f430f89b69c1f)) (q (w 0x41c07e86da936f 0x12ac2c086409c23 0x27ac257897b0bea 0x11fc50f43a5874a) (w 0x5b4095813300b2 0x1f5414d80c1052e 0xbbc17689df074a 0xb1c6c58e010592)))) (q (q (q (w 0x96c30f8e0f1772 0xe427f86d9001a 0x30670489030e42 0x3041d2c1070db1) (w 0x297c3d740c19c12 0x1d3c3fc4721825e 0x253c3638721143f 0x3ec4bd4721910e)) (q (w 0x384e7028adb0212 0x382406087210071 0x1c865558e0e8183 0x118430f8e099126) (w 0x38564a786c716ea 0x385e0068b871c1d 0x2dd270ace150da6 0x2c45034e199c0a))) (q (q (w 0x1b41e18331088e 0xf4c5b3895b117e 0x22fa70dc01312fa 0x386c06883d3140e) (w 0x385470c86d31c0a 0x96c16340d18182 0x260c5104e1583a6 0x33f2510c3c106ee)) (q (w 0x1b4c5ba8cfd88c2 0x387606881071c37 0x1b451086191459 0x23841e9895b117e) (w 0x23440688e0501d6 0x256e0608e1d1c32 0x256c0818a331361 0x387470c80d11c36))))))) (q (q (q (q (q (q (w 0x136c25440d18c3e 0x26c61778e0e92b7 0x30436c80cd0415 0x41c70940c181a2) (w 0x30606880c10db2 0x2d0a068c0cd140d 0x1184105c6c70ed2 0xe8c1264a2d929e)) (q (w 0x15bc5b085db07f2 0x373c6a0892f05ba 0x1ddc3c3813916b2 0x235c4668891129e) (w 0x34be5478d2e9687 0x234c5a1c50d1685 0x1184234846f11a2 0x373e27f8a4b15b6))) (q (q (w 0x13fc6d08d871349 0x2b6c23088d69b0f 0x96c5dc8a4b1b9e 0xa9427f82831b0e) (w 0xd6c2fd824c9b0f 0x10fc04186930bbe 0x244c4d4850d07ea 0x12cc63088d9123e)) (q (w 0x25946c68a830962 0x24ec4be8b6715b6 0x2d0a126c7870272 0x234446b88d3096a) (w 0x1184234846f1a82 0x13fc141824d849a 0x1a6e1fa869a9687 0x229c45782390da6)))) (q (q (q (w 0x26c45dc800d1126 0x187c1528d871686 0x1c825a1c7870272 0x253c36389651166) (w 0x24bc25a859e8e43 0x11bc6a08891119a 0x13fc390846108d2 0x2962390c94f0eee)) (q (w 0x2b6c25b8931042a 0x24c40998c5c94b3 0xb2452c846119ee 0x161418a89b11c1e) (w 0x2d0c2b687210b4a 0xe43b680c10b72 0x53a390c4ff0c3e 0x74c163858b062a))) (q (q (w 0x13fc1264a599c2a 0x2b6c70b8da0849b 0x2e9c5a94b4389fe 0x26c417783210582) (w 0x1db452c824d1686 0x9363908283054a 0x934230878d1c11 0x2322126c6190c3e)) (q (w 0x3045d784610c3e 0x28b4009424d849a 0x93630f80c1049a 0x1f4c3c7821b1311) (w 0x2c1c0f58d5a8e43 0xea4357478d8eb6 0xef4191832b1363 0x28b40604b438902))))) (q (q (q (q (w 0xca41e44a2d8026 0x8bc0c0820c96a7 0x308e2d48c22975f 0x34ea62ec76b1c1d) (w 0x34b421f4c618252 0x9345c38c5c9a5b 0x361e0a78bb8970f 0x363656d84af1569)) (q (w 0x373e19683250da9 0x247c6aa87411231 0x2c3c44447419226 0xa9c1804b0f95a2) (w 0xfac1bb85df0af6 0x2cc425784a90956 0x2b6c28686c70272 0x24644a7878716b2))) (q (q (w 0x2c3c489891f1116 0x102469680129aab 0x12ac1f583911352 0x2b6c5b384af0952) (w 0x2e1c6aa8b0f12fa 0x2e1c702424d849a 0x9d45c8424d849a 0x38146c6824c961f)) (q (w 0xdb4074424d970e 0x2ec41de4b8786d2 0x93630c824c9723 0x932696c9e11bb1) (w 0x33f41268107136e 0x934085824d020e 0x26de4938c3c849b 0x93630f824d1459)))) (q (q (q (w 0x932516c2cf1531 0x14346a5424d8c32 0x30f6098810e9533 0x14a67ec13700a5) (w 0x258a6aac005187a 0x32a420783290996 0x14a4b1c00500a6 0x2a7443b4d8d8a12)) (q (w 0x2a7600984fb0fd2 0x155431584370a71 0x6d432c817102ae 0x249c49d82b10382) (w 0x1b2c120824b12b2 0x86c61a8a9b0d8e 0x267461a4171859e 0x84c10a81b3036b))) (q (q (w 0x29bc0c4806f0422 0x22fc3f482cf02e2 0x223443b8811118a 0x4400984fb1176) (w 0x3ac07f8cfd14d6 0x32f20e0c61d0c32 0xd9c4f58a710f1a 0x1f1410d82cf08ce)) (q (w 0x29bc43b88bf0fd2 0x4c4009806f09f6 0x7040958963026a 0x33f453580d300a6) (w 0x70630e86190e2e 0x1cf40d98b071979 0x1b2c4a3893b03fa 0xd9c5388a5f0d8e)))))) (q (q (q (q (q (w 0x86c27d88bf0f8a 0xbec2d28a708497 0x161c2c681f319be 0x291c0fe81b3195a) (w 0x297c36386cd128e 0x3834128824b11a2 0x4d40988a6f0436 0x28444b1805900de)) (q (w 0x186430e81c10216 0x34c0298a6b0e2e 0xd9c48a41c199fa 0x1efa125c90d0fa6) (w 0x221c441896386ce 0x30d61b38850933b 0x1f626ecc1a7046d 0x5c43eb4e0586ce))) (q (q (w 0x1edc3e6878f0f6a 0x246a704c3670f82 0x24043fc87af02e2 0x5c6704882d1152) (w 0x5c60b88963110d 0x1fd451981c30369 0x1eea0b8c1711106 0x92c0b8884d186a)) (q (w 0x9dc14b41718876 0x2aec0f982f504e2 0x121c2148dcf1426 0x34441e18509005e) (w 0x9f40b88d3915fa 0x4c409a8cfd0022 0x4ac085801301d6 0x187438b80d300e2)))) (q (q (q (w 0x35340e080530c32 0x704038812b0216 0x10dc561417181a6 0x1cc50d41b5886a) (w 0xb8c1a041c18312 0x215451b8340886b 0x28bc54d443790a6 0x5c630f817092c7)) (q (w 0x24ec29a8d5d0c55 0xf8c36386cb124e 0x2a6e2a8894307ba 0x2aa457e89b1072d) (w 0x234c681850d1536 0x23344e489db0022 0x2a544c3807100b6 0x170c4e28b1e9363))) (q (q (w 0x24ec52383470c4e 0x1b2c36688d90786 0x1544114894316f2 0x210a4e4c00900a6) (w 0x16944b989bd09c6 0x34e41e186af005e 0x2a544d889c91552 0x35543f5861d158a)) (q (w 0x4d44c781311546 0x232467e80710f42 0xa0c02989db130e 0x22fa0b8c17100b6) (w 0x230a271c8e109f2 0x1e8a4c7c8e509f2 0x13e437249b189f2 0x187c0b846e5997a))))) (q (q (q (q (w 0x272668987e282e3 0x119c1828a050889 0x281603a8e06888b 0x27264e48a2f01cd) (w 0x1e6a511ca2300a5 0x2b0e180894315ba 0x2b762b3803d06e9 0x1174527837717c5)) (q (w 0x30d6168879a963f 0x5940f987831575 0x16ca689c4cf1746 0x133c5d18d13174a) (w 0x2fc2247c053091e 0x123c2844ba58212 0x14c267861f0c32 0xca41d480ca97e3))) (q (q (w 0x35565d989d69a9b 0x13ec45f83670f89 0x296411480131abb 0x1a2409b807714d6) (w 0x2cfc2d989d70212 0x1db45d18d131a9a 0x2fc453889f113c2 0x5c430c8053099e)) (q (w 0x2fc627d87c48b67 0x14c26785b30a11 0x2c7c36b45b38c3e 0x26a436c86df0da6) (w 0x381e0e18ac6963f 0x1d4c1258a2f129a 0x48462889210026 0x4d4098813700b2)))) (q (q (q (w 0x2c7c084868901a2 0x2f7c0b8828300a6 0x142430c876d0b66 0x6d43ba494d80a6) (w 0x163c31985510a1a 0x1b7c36986d70bee 0x6d64d486d9134a 0x1d4c21b8a2f1c0d)) (q (w 0x484009824b08ce 0x4dc02c80e30876 0x424068812b026a 0x1db42d98bdf019a) (w 0x14c4a684d10c32 0x16cc5ef8171036a 0x253425786190eda 0xc8c6be41b58c3e))) (q (q (w 0x35744fd424b80a6 0x4dc53582290b67 0x6d45388053026a 0x96c70641b58c3e) (w 0x1ac54f89210026 0x16c09580d100b2 0x1d4c08380128ea7 0x315c0b889a51552)) (q (w 0xd023a9c1b500b6 0x1dd648989111466 0x261a3a9c61f0ea5 0x6d60da87530c3e) (w 0x1d4e23c847d0791 0x1b5636a85291609 0x248641585290df1 0x2d0c1a186af0756)))))))) (q (q (q (q (q (q (q (w 0x2d5423b8296929b 0x103c04f8487148a 0x49c09484a91792 0x31ac68983c3179e) (w 0x142409b89e1167e 0x203c0b884cf13e2 0x2c7e0da80530c32 0xe4436a836f1609)) (q (w 0x17dc4e44b3f97c6 0x26a436b814d058e 0x30d43a04b55829e 0x1b4439d830114be) (w 0x10f421b87710ed2 0x2d54090801308ce 0xef45e7812706ee 0x153c634831d18be))) (q (q (w 0x203c0b88b451242 0x38c09b81310c32 0x2cfc28484af026a 0x4860da8053163e) (w 0x74462e8d2f05f5 0x162c093812917d2 0x1db41c88af115f6 0x20ac29481208e83)) (q (w 0x203c0b881310e82 0x2c7c0da80530c32 0x2d4c5ea8b428243 0xb0a3a0c5e118d6) (w 0x15d40d983771386 0xc14363873b0aee 0x17342c6863f042a 0x234c6348bb10a1a)))) (q (q (q (w 0x14245118a951686 0x276c44987410026 0x8d23a0c05b00a6 0x2dfc0d5880f83a6) (w 0x1d045ff899f160e 0x14c0b881370026 0x1db402d88d7036a 0x1faa3a0c1210c32)) (q (w 0x2324490cddd14ea 0x270e4de845d00b6 0x4c425781910fd5 0x14c49789c30a12) (w 0x26f430c805b11ae 0x288a090c1210e82 0x1d060298d930ea6 0x2d5a090c61f0241))) (q (q (w 0x2c845ea8af5083e 0x6d426789e10c32 0x4844da898700a6 0x270e6e78b568ea7) (w 0x231446384350fd1 0x385453ac01309f6 0x275c084868900ee 0x4dc3a9845d1386)) (q (w 0x5c44c386191aaa 0x14c09081b50262 0x1d4c194824a8ea7 0x14c2838053026a) (w 0x14c0988a748497 0x1d4c23380128ea7 0x81470a8d508ea7 0x4ac1638077039a))))) (q (q (q (q (w 0x42c4eb80cd04b6 0x5c409b86190ea6 0x1424267813501c6 0x261c02981b50496) (w 0x1d4c5f841218242 0x5c602981350026 0x21ea0dac36b06a5 0x13e4463424b89f2)) (q (w 0x1ccc43b475391d2 0x482399c8b70fd2 0x14441c441218c3e 0x359c34a87270dd2) (w 0x1cec5018dcd0992 0x1b1c36485570bfe 0x250c1a0899713d6 0x29ac23382e30452))) (q (q (w 0x4c409b87c50fd2 0x261c2448053026a 0x298444688bb14e2 0xe2627d88c7175a) (w 0x2ca2090c61d0241 0xf5c3d145118812 0x13e442246e989f2 0x26c43cf47279082)) (q (w 0x1fa427c87ec9083 0x2e8c2268bda908b 0x1ac24d8c0530d62 0x27ba1c5c3150716) (w 0xe3435849c382ee 0x169c3584a75862a 0xd2c1d38bf895eb 0xd2c357494d929a)))) (q (q (q (w 0x215a58fc3a70756 0x21ac3cc88391592 0x14c09b812110e2 0x1fd421a89129593) (w 0x199443644359222 0x35c451489ea8ccb 0x2b0a5a9c0530262 0x4c45a98b09127a)) (q (w 0x1dd45d6c053026e 0x14c098810b0eeb 0x1fe4579888697c7 0x2fc602981311236) (w 0x24443fa8af31105 0x2e5a61ac0530262 0x18f2628c7530dca 0x2cf262ec009001a))) (q (q (w 0x46514d138b5e 0x364c57a8b3c8003 0x1c3257ac45d00a6 0x27c425186b1080e) (w 0x2eac5f1440788f2 0x31641958bdb1362 0x278430d861708ba 0x1dd223cc44d0952)) (q (w 0x14c098845d15ea 0x12a40858479080e 0x113430d861713c2 0x8a44cb444d80a6) (w 0x2e8c4c7858d0aa2 0x21043588c511a26 0x206c62e84e3108a 0x186c0988137089a)))))) (q (q (q (q (q (w 0x1136029845d0c2e 0x242c6af8b970fe5 0x128e283805288f3 0x2232386c4f911c5) (w 0x1c3446044c5898a 0x14c283844c8e1b 0x1dd611e8284889b 0x6424cbc44d1b19)) (q (w 0x26c648587f31abe 0x1b6c4fc80b118c9 0x22bc3b58a151382 0xcbc004800d14aa) (w 0x185c24481211362 0x12bc26684cb09a2 0x132e2268053132e 0x132c52ac0db00a5))) (q (q (w 0x1b9407344cb889a 0x137c42282e30c2e 0x288c3a98997095e 0x1134265881b18ba) (w 0x100c62c444d80a6 0x1cbc35e44cb8652 0x11344da898714b6 0x8a41b346e580a6)) (q (w 0xe243e28a6b06cf 0x29c40298135026e 0x132c372438989f6 0x14c4da8a5b0e5e) (w 0x3572265c44d130e 0x15f459e8a710452 0x2a7400182390be6 0x129425480eb0216)))) (q (q (q (w 0x100c214861514d6 0x11740988135026e 0x1cbc09085090dca 0x261c02989b514b6) (w 0x231a201c4cb089a 0x107c62c44cb89f6 0x1cbc28486e50652 0x11344da898714b6)) (q (w 0x2c4c42e46e580a6 0x42c00184fb118a 0x107c09884a901d6 0x261c09080530a12) (w 0x206e23387c48ea7 0x1b941c78753065d 0x261c52d872f0806 0xe3e029844d136a))) (q (q (w 0x1fcc3d487851891 0x100e46f88ff1216 0x35c448b878511cd 0x113608085f71986) (w 0x1fd42c785511525 0x39c1718a290fee 0x5ec29b444d889a 0x14343638a9b124e)) (q (w 0x24744898943194a 0x242443889190f66 0x38c30d844d123e 0x10cc1d684af129a) (w 0x14c09a81370262 0x113c5a1444d8242 0x1ec2372c38f0a6f 0xddc3d687b3149e))))) (q (q (q (q (w 0x10dc3688afb1286 0x2d4c5848c0f0ee2 0x117430d84350dca 0x4c409b844d0a12) (w 0x10d630b838f00a6 0x14c09881370805 0x26dc1df4403886a 0x299452f80590d8e)) (q (w 0x21b457d885102ee 0xea45d144358242 0x1ebc487850d086a 0x14c09b891b122a) (w 0x1aac5748156886b 0x155c2ac8ab70bf6 0x20943d58911109a 0x2a0c31587f51142))) (q (q (w 0x1b2c49d86291612 0x10de21d83050d92 0x10ac50381071859 0x1d45e7834d08a2) (w 0x213a226c7070242 0x113421b890d181e 0x186c1cc8741086a 0x11743588131026e)) (q (w 0x1c1c02989c51446 0xe662018617071e 0x2a6c0bd80b513dd 0x4dc3e787a90452) (w 0x219c28e8053026a 0x240c28684358242 0x241c5fc874111f6 0x100c1cc832b11fe)))) (q (q (q (w 0x1c1c21983ad0c2e 0x16045c54399871e 0x1d45e78afb069a 0xb8c43c44038242) (w 0x4ac083888a886f 0x29940678c4300b2 0x247c48989a902ee 0x18cc21b810088a3)) (q (w 0x1b244f38a0308a2 0x1e4221bca5f0d8e 0x64666187b30322 0xd3428ec0d508b5) (w 0x21c436186328dcb 0x1b2450186e5086e 0x108420184dd14be 0x2c7c357832f0b1a))) (q (q (w 0x1c1c51181910c36 0x4c409b8121071e 0x185c0298509095e 0x28bc44544038732) (w 0x5ec08083e7014a 0x248c3138cdf0a3e 0x291c3808a3b124a 0x1b34493867b1276)) (q (w 0x11d436386c90d96 0x2eb456185510452 0x4dc0c88c3517e2 0x27221f3c0530262) (w 0x6641f388710d86 0x3ac04d828113be 0x73c0e9812b05ee 0x2e2c215833108b2))))))) (q (q (q (q (q (q (w 0x4c43838075179e 0x4840298135053e 0x24445bc87f48503 0x6cc0fd817711c2) (w 0x10dc228858d0b0e 0x1b1c4f389470eda 0x2de43f042f7860a 0xbdc4388861158a)) (q (w 0x10b4140843b09ba 0xe9c372832f085e 0x64420184d90e5a 0x4dc09884af0866) (w 0x142409a80e30242 0x185c30d876d00a6 0xe3c3838a230732 0x74c4ba884a8503))) (q (q (w 0x161c17a89470366 0x250c11486430d8e 0x23ec3d48c1f09da 0xcb429588671b26) (w 0x58c29681670656 0x186c3b6828102d2 0x14c2848131026e 0xa061cc86170242)) (q (w 0xe3c53a844f0779 0x250c3d442f780a6 0x2c243b886d119fa 0x364c60f861b11f6) (w 0xbdc0b4816302ce 0xa061cc828108ba 0x134439786171361 0x14c52a8509095e)))) (q (q (q (w 0xbde140838f0e0e 0x12ac2258127077d 0x14c1c58675094a 0xbdc140838f0e0e) (w 0x8d42e689028717 0x23fc226850d086a 0x59c0b18433075a 0x4dc294861b11f6)) (q (w 0x4c423c840700a6 0xe2c30b84a3120e 0x1c1c02982f708ba 0x1a12140c281071e) (w 0x11d45c9803502e6 0x2aa458485510452 0x18542c68a950d5e 0x24bc30085ff0c72))) (q (q (w 0x1b2c0738a031276 0x236458082e30d92 0x1fac44987a11446 0x27644ed88151122) (w 0x4c4257828100b6 0x4d40718121026e 0xe3a17bc0530a12 0x18541aa438b8e0e)) (q (w 0x11e411c85f3093a 0x2dc23382e3139e 0x233c433890b0fe6 0xe2c39785270a5a) (w 0x4d407182f714aa 0x48402985090262 0x2aa217bc281071e 0x18e4584858d0d5e))))) (q (q (q (q (w 0x1b243658a031276 0x1fac25e8b0105c6 0xbdc22e80530262 0x2a5402d88c913b6) (w 0xa0430a89bd0502 0x2f541cb83548717 0x1b2c49d8b091552 0x181c32282c90602)) (q (w 0x27146d784870652 0x14c30a8a950716 0x276c17b845d071e 0xe2e140805b1126) (w 0x232417b845d1241 0xa0402d838b11ae 0x162c40088d28733 0x2b1c4e681b302ea))) (q (q (w 0x20c02c85470436 0x2bfc1e083bd153e 0x224409089d915f6 0x2b1a1dfc05b119a) (w 0x5fc3268059036e 0x1a3c0ab82850256 0x8e404b80011416 0x8a416383dd1ace)) (q (w 0x2aa404181070aae 0xe5c5ea8581102e 0x18842978c67077e 0x23344488815071e) (w 0x2e8c20983291546 0x4dc3d081310fd6 0xe2c46b89eb0bf6 0xbb417486a70332)))) (q (q (q (w 0x18ac33b86c713ce 0xb2418086cb1276 0x36bc24384290c8a 0xe644de89c50006) (w 0x2764029889313b6 0x1174140805b0242 0x258c4ce419985ee 0x2cfc11c8a1b0876)) (q (w 0x18545e88a2b005e 0x42c09380030786 0x1c1c09084a901d6 0x6645f281370262) (w 0x121c214841f071e 0xbdc1408053026a 0xe2e3618870836f 0x57408582a118d9))) (q (q (w 0x56c4d281591352 0x2e9425486d713f2 0x121c20f812118ce 0x6dc17b8281026a) (w 0x6641c787070e5e 0x484140862100a6 0xe3c383872f036e 0x2f420dbc0530332)) (q (w 0xf0c138815d069e 0x16c4085812705ea 0x2e944178c1d0c8a 0x2f94509841f0852) (w 0x4c409a84870652 0x14c0db84cf13c2 0xbdc140838f0242 0xcb422941998332)))))) (q (q (q (q (q (w 0x66402982f70502 0x18f41a4851c8333 0x261c23e83250822 0x14346cd41b780a6) (w 0xa060bb8a650a76 0xa8646284f911cd 0x55c0de83b110ed 0x196460d800b04ce)) (q (w 0x5ec02781b3045e 0x15dc39385210286 0x14d429d89ad0aea 0x1b1c493873b0502) (w 0x7c42c6863f060a 0xdac2e68bb1042a 0x48441b83270662 0x138c150850d1082))) (q (q (w 0x91c125404f8106 0x92e09088371876 0x1d7c43d86d10e9d 0x92c39985df09f2) (w 0x772125c84503b2 0x92c16382c1040a 0x27c09580771926 0x13c22d83eb013a)) (q (w 0x11f40db8005019e 0x13146538053130e 0x138c150850d095e 0x186c30b87670e1a) (w 0x142409b8131194e 0x261c029819908fa 0x16444d68156809f 0x359c687870d0a1a)))) (q (q (q (w 0x22ec23685fb0b1a 0x248c584862719be 0x24ec52386e9124a 0x1b1c36586cd124e) (w 0x263c4a182290aa2 0x146430b82a1009e 0x4dc420861b09c6 0x20dc19181351256)) (q (w 0x14c0cc89870242 0x362c17689de809f 0x1e3458385630582 0x220a04ec327133e) (w 0x213424c8e0d1bf2 0x299442841b791c2 0x1932125c12110da 0x794079807d0066))) (q (q (w 0x38342d084990fbe 0x282c3c4874b09fa 0x16342918d670636 0x249449183dd08da) (w 0x92c2a88b0919be 0x1c242b6805309fe 0x1b2c49d86c7124e 0xc14366866d148e)) (q (w 0x1e6461c87968067 0x1c240db80330242 0xc140af86c7128e 0x20c04e843b15ba) (w 0x14641f58411013e 0x329c22d862d0c2e 0x1640388129024e 0x4c409b861b06ee))))) (q (q (q (q (w 0xef41e184af01c6 0xd0c2848bcf0902 0xd64192832308fa 0x4d402783ad00b6) (w 0x292019c19900a6 0x142c16485df0922 0x15840d9854d1836 0x8e412a872503fa)) (q (w 0x5d44a381bf0cf6 0x1b24706816d02de 0x86c4e688170d8e 0x2dfc02c812714be) (w 0x2f3c24083c3153e 0xd1463386151512 0x13c19383230a5e 0x233444888151192))) (q (q (w 0x1fac4ec81351546 0x4c465381370f42 0xc257819900a6 0x1f6090805b0066) (w 0xf0454f805914c9 0x1e8409089d915f6 0x276029805b026e 0x8d408382ed0581)) (q (w 0x158c40b898d179e 0x267c69c8bff06d6 0x48402d8003063a 0x18120dbc053026e) (w 0x1d2c3b185a102aa 0x2c2466f841b1ace 0xf7449d8a470c4e 0x250c2a886cb0d9a)))) (q (q (q (w 0x15b40db8aa90452 0x18842e7809d072e 0x329c316807d152a 0x2334448804f0646) (w 0x1e8409881210332 0x14c02d8033026e 0x15f432089bc80fb 0x2a245d3854d1242)) (q (w 0x2994706816d11a2 0x164093821b139a 0x12041de83c3153e 0x11741b78369179e) (w 0x4dc3d0807d0a12 0x232402783250646 0x27640cc80530006 0xce02d80330242))) (q (q (w 0x24745148d710c6d 0x16e2fb80e6809f 0x1fd4543891305c6 0x2765b7885280fb) (w 0x33c06a812516a9 0x2d520aac0530262 0x14c257813100de 0x274532838a836f)) (q (w 0x297c37e409d8242 0x27431387710da2 0x127c5858059036e 0x6440aa845b0812) (w 0x4c4257807d026e 0x185c1b5809d80a6 0x14c23e831d0a9e 0x185c0aa41e58c36))))))))) (q (q (q (q (q (q (q (q (w 0x286c1a4814a82ab 0x284434f8b0b08b6 0x92e029847d063a 0x49c0db84091951) (w 0x12bc18e81550496 0xf5c6ba424b8c2e 0x280c0c8804f19be 0xc143668a470d92)) (q (w 0x185c03e824b0876 0x295419381e5168a 0x186c25781370262 0xcc029847d0a12) (w 0xd2422d404f8332 0x424093849f0856 0x796029847d063a 0x18e431982e30201))) (q (q (w 0x37b406e811a8203 0x310c05a817300a2 0xb1a028cc65059e 0x247c028888b04aa) (w 0x22c448488710ffa 0x280c3368101106a 0x1b3413389e70cf6 0xc1400586c70d92)) (q (w 0x16342c08215045e 0x12b41b58bb10b9a 0x164041840908b6 0x33740f2812b036e) (w 0x38c23e8327063a 0x12bc09081350322 0x1460298131026e 0x37608584a117d1)))) (q (q (q (w 0xd2400e8b190139 0x4dc06e812b00ee 0x55430b85190c36 0x295428484af009e) (w 0xc74019805308fa 0x31f4161401d8332 0x27607389c90592 0x27446383d71239)) (q (w 0x7402881e51ac6 0x185c28c81370322 0x554098861b00fa 0x295428484af009e) (w 0xc74019805308fa 0x164c31c401d8332 0x233446c81731406 0x1b244f788151122))) (q (q (w 0x33bc2338df308da 0x99c1648b3d060a 0x277c16085b5042a 0x1b8c50d8c870422) (w 0x38c2578359063a 0x6641938b450ac6 0x48402981350162 0x2a22027c129024a)) (q (w 0x24ec21e885f1386 0x29bc10d8a5f0d96 0x102c2f785ab009e 0x29ac05881251952) (w 0x173c5308121026e 0x7409a80e30c2a 0x14c5a2854f0066 0x2542027c199064e))))) (q (q (q (q (w 0x13ec018885d02da 0x424093800313ae 0xa028c1210216 0x27347068d8f09f6) (w 0x275c0378a6f0436 0x484654840b0bde 0x14409580590c2a 0x153c1b58373009e)) (q (w 0x4dc5358327168a 0x740cc813501c6 0x27ea027c0530066 0x4dc5358a710712) (w 0x13c310405180a6 0x4840cc80510ee6 0x270c537404f803a 0x217c0018a8912e6))) (q (q (w 0xc14365893b087a 0x84453740518242 0x153c02882150436 0x304c015801f06ea) (w 0x1f6058812101b2 0x74c59e84670005 0x27609086e30b02 0x17341ba81a90079)) (q (w 0x86c2a78050807b 0x2745378197007a 0x142058357095a 0x2c4092812900fa) (w 0x4dc53580330332 0x4840298135003a 0x1b3a028c6150b9e 0x30bc0b980a50cfa)))) (q (q (q (w 0x22fc05b82e31602 0x217446387e910ee 0x13ec00888bb111a 0x2a7400189d7028e) (w 0x29ac09880eb0216 0x38c2578121026e 0x2a2204ec053026a 0x13ec090885f14ca)) (q (w 0x1bc53789cd1b1e 0x274095805913ae 0x173c090813714d6 0x2cf204ec0530c2a) (w 0x17cc001857d08ce 0x28413d827f180e 0x158c611800b04b2 0x4ac256803d00ee))) (q (q (w 0x14084840b06ae 0xc9c30a8051013a 0x7409081370332 0x4d407185070066) (w 0x16ca005c04f00a6 0x4dc53582290c2a 0x29c401ec053026a 0x2362005c01d0016)) (q (w 0x24dc08040518996 0x193c2e6858d042a 0x2acc1ba409d8aba 0x304c03e801f0bee) (w 0x32f200fc12101b2 0xb2453780e713ca 0xb1c16081b303a6 0x25c00f407d80a2)))))) (q (q (q (q (q (w 0x4dc53581350252 0x6cc656401f80a6 0x98c537827103fa 0x5c40858121036e) (w 0x309c50b40a180b2 0x74c59a82c30a92 0x284405080051966 0x251c49d807d003e)) (q (w 0x8a44a186c70d96 0x42c310809d14e2 0x38c027800b02e2 0x66418e84af0a0e) (w 0x4d409b8a6b0262 0x144019812100a6 0x2664544400b803a 0x20ac53883890452))) (q (q (w 0x2984284845d06de 0x14c09b8a6b0646 0x13ec3f4401f80a2 0x17bc163404f8fd6) (w 0x42c25584a90b02 0x30a4122865a80fb 0x6ec3e28001016e 0x1dec36e805503ce)) (q (w 0x204442e8877117e 0x1f400184fb111a 0x163410a86390992 0x171c2e685ff0c02) (w 0x29c44f58a830c56 0x142401e845d06de 0xd642e7801f0c2a 0x4d409b8a6b0332)))) (q (q (q (w 0xb8c00580330242 0x19dc49d86c91406 0x4c40278b010d96 0x6029801d00a2) (w 0x314c04f875900ed 0x42c254840f000a 0xc8c000817116ae 0x14c09b8199064a)) (q (w 0x60058033003a 0x362c1638dc503ad 0x2e09080030216 0x2dc63185330889) (w 0x13ec42e88bf0f8a 0x1b2c49d862b0016 0x7cc5228301042a 0x2aec41786410592))) (q (q (w 0x31641f585e30bde 0x14c26783230242 0x29c2005c61508ba 0xc74005803d17aa) (w 0x14c09a83270646 0x1f1463188b48017 0x5b411483d710ba 0x16942be854d14e2)) (q (w 0x32c5d18b570c42 0x29ac19283230016 0x133c0908135026e 0x29541b4836f00a6) (w 0x7401981990002 0x18e43c5862a8003 0x1b243658a031276 0x27ac58085ff0c02))))) (q (q (q (q (w 0x1a8422d400b88ce 0xcc1de83c30252 0x41a1805308fa 0x2634001401d8332) (w 0x17d449d8bd1087a 0x48418080e70d96 0x14c09a80e3095e 0x1fd45328790803f)) (q (w 0x7c1718a370fc2 0x16403a83bd093a 0x1dcc62f854f06d6 0x74193831d168a) (w 0x133c09081370262 0x469c803300a6 0x102c0ac401f8332 0x49c2d484ad046a))) (q (q (w 0x2bec1b58bb10b9a 0xc741c88aad15e2 0x34e40198053026e 0x244a01ec1990002) (w 0x21c43d9885514ca 0x317c00f805900ea 0x40cc803d0ee6 0x14c2678121026e)) (q (w 0x25c503401f8066 0x12842158bd1007b 0x2f3c57d8347093a 0x66418e812100ea) (w 0x13e00e80010066 0x12841a38caf17a1 0x4841e083c3093a 0x40198199063a)))) (q (q (q (w 0x2dc0014051803a 0x48411c898d13da 0x1b6c00586d880ab 0x127457f83090282) (w 0x1c402a85f30816 0x17d4027843b00a2 0x4dc098831d01ce 0x1c5400f80e3095e)) (q (w 0x400e81990c2a 0x13e02981350066 0x28a43f583670fe9 0x146029813105c6) (w 0x200c3f0800b10d9 0x74027885f10b2 0x38c25781210262 0x2e00f8053026a))) (q (q (w 0x4c417180510f21 0x542027c053026e 0x2e0457e81271b76 0x664191839115e2) (w 0x2a028c0330002 0x38c30a801d009e 0x133c00f8051026a 0x3812005c03300a6)) (q (w 0x1ecc489891d0452 0x7400f800b11b2 0x133c30a8137026a 0x1b4a005c03300a6) (w 0x39400789f914ca 0x1c409384a90816 0x14241b483c300b2 0xcc0cc86150016))))))) (q (q (q (q (q (q (w 0x48402981370002 0x163c6fb86288017 0x222a00fc1011982 0x215405b8c650cc6) (w 0x21c446c87fd123e 0x13e02981310242 0x13a028c2e309e9 0x280c49d8de1003e)) (q (w 0x10ec18286c90d96 0xf0c3b984a100b2 0xd145568bcf077a 0x4c400e80010332) (w 0xcc26784af026e 0x1884029813501c6 0x7e005801d0242 0x251c3dd87210f7d))) (q (q (w 0xc144f786c7016e 0x123c21d80031592 0x2a9c2548a450f2a 0x4dc2a6816d0296) (w 0xdbc0908053026a 0x49c03880590a36 0x188418e83690786 0x14241b48aad179e)) (q (w 0xcc0cc800b003e 0x484029801d0002 0x6ac0f4880e8003 0x2e2e585870b8e) (w 0x286c0ec815f1821 0x7e2d28d0e803b 0x23a2019c001129d 0x13e48c88c709e6)))) (q (q (q (w 0x1e3a029c75709e5 0x45e3405587ae 0x25e000875680fb 0x407a82d907fd) (w 0x2861e9887c813b 0x37600081770d45 0x445c805311e1 0x38e6f588f280a7)) (q (w 0x842072c05d001d 0x456d41018462 0x48600089308237 0x1e62092c683118d) (w 0x1c92094c7ab02ee 0xb0c1608257039a 0x5c61178db082ab 0x221a0c8ccff0ad5))) (q (q (w 0x23da050c8770142 0x3f465540e381c6 0x6662858be8832f 0xc0410a82c918ed) (w 0x243c0bb886c8353 0x6ee0008786836f 0xc120f2c0011645 0x44aa41a98352)) (q (w 0x7ce0008ae483cf 0x10fa122c00117e5 0x4282424b8002 0x9ee000849684b3) (w 0x124a13fc0010929 0x422342818002 0xbde00084488543 0x126a1a4c0010885))))) (q (q (q (q (w 0x422043578002 0xdce00083b886cf 0x2b421c4c0011461 0x45bd438b8002) (w 0xe660008b7c871f 0x254a1d8c0011375 0x432543b98002 0xf760008b58877f)) (q (w 0x1c6a1f3c00112f9 0x440644038002 0xace00082b2880f 0xeda01cc0010071) (w 0x435443b78002 0xbe600082f88827 0x1b8220dc0010d25 0x45b0442f8002))) (q (q (w 0xffe00083fe886b 0x15ca21bc0011b81 0x43a6443d8002 0x110600089fc887f) (w 0x72a221c0010d65 0x466241cb8002 0x111e0008b74888b 0x375a224c0011939)) (q (w 0x45af444b8002 0x113e0008992889b 0x2d6a228c00114e5 0x428044538002) (w 0x11e6000856e88eb 0x262a126c0010499 0x4060447d8002 0x11e00080468183)))) (q (q (q (w 0xe5a000c0011569 0x121e2e583550752 0x16402e820f0071 0x12465b382a0891f) (w 0xdca04ec4bd0139 0xffa03cc0e100f2 0x9c0ca40e181ea 0x83434b820e87ff)) (q (w 0x12564b688f48927 0x125e23584710db9 0x1fea24cccbf11e9 0x45a24dc91f05c6) (w 0x2fc36b4105820a 0xef44624117818a 0x128e0198776893f 0x85409044a58c72))) (q (q (w 0x13260e182b2898b 0x132e22d861b06a5 0x333226ec12f0ff5 0x42c25544e38e2e) (w 0x13d60c4897289db 0x13e608680991951 0x17dc27dc9f70e79 0xd3c5e744fd99ae)) (q (w 0x161c2d48b348a03 0x14761fa81f28a0b 0xca4558855f0791 0x122c4cf45238646) (w 0x14ce1fa83568917 0xe22a3c2770c89 0xe9c1c94557845e 0x8460883748ac3)))))) (q (q (q (q (q (w 0x1c6a1456f832a 0xe5c6bc81d68ae7 0x9bc5c4459183d2 0x168610980388b27) (w 0x13ca2d5c36b0901 0x1c5c66945b38e22 0x138459045b58be6 0x180630e886c8bff)) (q (w 0x2712051c0590145 0x1816284863b0c9e 0x3a31dc4cf127d 0xfd413f463d801a) (w 0x192e1fa82f684ff 0x21f4331c74f0fdd 0x19d60198a2c8cdb 0x79233bc22b18f1))) (q (q (w 0x74c0d4467b93a2 0xcd619a85348cfb 0x17d43178643118d 0x159a341c2c90b1a) (w 0x8a40f246858356 0x1a5e5b382f68d27 0xf72251c4a30c69 0x1a861fa85dd8bba)) (q (w 0x9ea351cb65077d 0x19f401c46a986ee 0x2e6435346b394be 0x37141068c190a7e) (w 0x2024201453f83a6 0x1b3625a82588d87 0xf9a367c2eb1775 0x2cb420146e18e3e)))) (q (q (q (w 0x128e2c784a28dcb 0x832374c2c90d45 0x2ab21ffc20f07fe 0x27c13146fd868a) (w 0x1c6e044824e8e1b 0x9ea127c269049d 0x175c1ab4721896e 0x1d522ebc3811a96)) (q (w 0xb6c1f64727831a 0x89c111846908de 0x23340f280470602 0xfb63638891102a) (w 0xfb4396c12f0fd5 0x1b1c4a143ed9572 0xcc1f688cb015e 0xfb61648120815f))) (q (q (w 0x190a399c21503c9 0x2c1a3a0c2e9168e 0x295c228474d83a6 0x27123abccf70ea7) (w 0x150c2e647639b6a 0x85405788d5130a 0x15fc000476783ca 0x67439b457f8ec6)) (q (w 0x1aac5d482848e6f 0x16342bb83c70ba6 0x189c23485f50c86 0x232c1e6873708a2) (w 0x205446682670afe 0x235446788911126 0x1ad43b4852f042a 0xb242018b2d077e))))) (q (q (q (q (w 0xcc363830103be 0x6cc0e68d830d4e 0x22d401986c70352 0x235c42f88930ece) (w 0x2bc46a874d11a6 0x15fe0f282150006 0x2cb40d481b31b85 0x143401984030d8e)) (q (w 0x79410a857f11a2 0x1d3446988d71126 0x15fe00180af11aa 0x259a2e9c1071709) (w 0x17342a7874d8066 0x1dc649787330ecf 0x15fc3c2c0af11aa 0x2bc3b388d48aff))) (q (q (w 0x39c6c28a628ecf 0x1b3c13887eb0eb2 0x24bc3998c770592 0x14fc0b0889311b2) (w 0x74c05788d50eda 0x9c6001857f0a36 0x74c13885a50e81 0x15fc28d876d0a7e)) (q (w 0x9c605788d50006 0x171c10a854f1281 0x15fe2fa853f8b96 0x2bc46a85a50c86) (w 0x1b3e00186a705d2 0x2bc46a853d0a35 0x1b3a3c3c7850eda 0x2ffc4cf81d10356)))) (q (q (q (w 0x2bc46a8003160e 0x24bc3a647878f0e 0x1e163c387848f13 0xe0428b85d10ae9) (w 0x379c32288c9095e 0xcbc3a682e90c16 0x23446c1855d0d4e 0x16342d785b119ce)) (q (w 0x1ccc2e685cb0a9e 0x233c42f88930006 0x234c46b80af11aa 0x1e142018b2d12be) (w 0x1dc41388843116a 0xf0a2e8c0af11aa 0x23523a6c54d154e 0x190a3b8c0af0cf6))) (q (q (w 0x14fc2fa892f1b72 0x1d8c09987568f0b 0x182c23e86450f42 0x224c2d886a705d2) (w 0x17143c48843119e 0x153c13880030f0a 0x2bc46a87710abe 0x1e142d787888eaf)) (q (w 0x157c2ae8757065e 0x235446788930006 0x1d5e3b8854f015e 0x210c42f8aef0881) (w 0x1d8c10d85148ec7 0x100c4af85390662 0x5dc3b8854f0ba2 0x210c3ab88d110be)))))))) (q (q (q (q (q (q (w 0x10342da427184e2 0x97c0b0825702aa 0x10361c086c282ab 0x10344648abb0769) (w 0x19403987a1116a 0x31dc0d989a51b62 0x234c0aa86a71b8a 0x190c12f858d0b4a)) (q (w 0x55646788930c8a 0x371430388cf1ab1 0x37142e588930c12 0x9c40aa86090d4e) (w 0x1ba405788d50006 0xcbc2b1867a82ab 0x181c29f85af076b 0x235446788930bea))) (q (q (w 0xed228ac271015e 0x19141d588cf1126 0x360c53c43b58c86 0x79435a8215050a) (w 0x10842da8239077e 0x16943228893076a 0x9c437488430c86 0x145442f80af11aa)) (q (w 0x305a1dac1550d4e 0x58412b82e90d9e 0x5540018271076a 0x16c42bf8bdc82ab) (w 0x2bc46a815505da 0x185454541558006 0x2c0439643b583a6 0x11f401987a10d8e)))) (q (q (q (w 0x31da28ac15511b2 0x145401c8677076a 0x23540aa82711126 0x5563748003015e) (w 0x1d9c2fa825f1b7d 0x1ba4001827119fe 0x1454421400382aa 0x2a82001c7330006)) (q (w 0xe3998003015e 0x2be17582e71899 0x21ac1fa838106ad 0x21bc0aac86110ba) (w 0x9c622e800084bf 0x82a173c4cf01b6 0x1424175c45d0066 0x1f8417184a4876b))) (q (q (w 0x21c41da84af09a2 0x1f82173c58d05ce 0x21c41da84d10712 0xed617385cb042a) (w 0x284c1b786150791 0xed426780db1746 0x1c1c43382e70b8e 0x2e8c30a86ae85cf)) (q (w 0x17142a0848686df 0xb2426243b58e0e 0xed432285cd0793 0x1ac419784810852) (w 0x14242f0836f0b5e 0xdbe173870710ce 0xed6383898d057d 0xed4214c42f10ad))))) (q (q (q (q (w 0x18842e682150b22 0xd141a3836b0c7e 0x1f842408bb10686 0xdbc27284e1138a) (w 0xd0e173870710ce 0x1be21b7c3230b55 0xed61b784810a82 0xe9c0d58c0d0779)) (q (w 0x13165a283b50ede 0x219c17383430d7a 0x14da28ac3290646 0xed441545378c36) (w 0x131428485370a2a 0xb9e43382e70686 0xd0e1aa83a7072d 0x6cc0e18b851071))) (q (q (w 0xb3c21782b1042a 0x216c42b83bf091a 0x34da1aac0eb10d6 0x21a21dac005075a) (w 0x46c43144c59612 0x14de60484af0a2b 0x1bec4388b0d10d9 0x150415089ff160a)) (q (w 0x216c4338331068a 0xc30a886f095e 0x33bc1e1886b0c36 0x128409580b11a16) (w 0x14fe1d383950c36 0x1f84438847f0711 0x14dc09884cf05ce 0xeb429f806b134e)))) (q (q (q (w 0x30aa173c3a7072a 0xae4b987590056 0x27d426780bb10c1 0x1d3c1a086c710e2) (w 0x145409887e1059e 0x186c4378cef0006 0x27e228ac4af0c2a 0x2a5a29bc0d5019e)) (q (w 0x18542da8d350c26 0x264310853f80ea 0x14dc6848c2b13f2 0x2f8450380750056) (w 0xb9c1e0457f90b6 0x218c4e2887085cf 0x218468184f109fa 0x219c09187e105ce))) (q (q (w 0x1b443c042e790b6 0x152c381821109e3 0x2a5c4308bcf0176 0x21bc2bf8cef05ce) (w 0xb243de80990a7e 0xac68589f91856 0x2c429b8d090006 0x1d442d8be1140e)) (q (w 0x185428d854c85cf 0x14fe69f8a0689fb 0x21c4323858115f5 0x218c3de84730bce) (w 0x4c408f811d025a 0x14fc0028861021e 0x215c10882150eaa 0x1d4578807512e6)))))) (q (q (q (w 0x1d4395457f97b2 0x1b5443645ab8afe 0x1c3c59685790b1e 0x191c63a827b10e2) (w 0xf041a183a906ee 0x8440d982b90b22 0xd341a7802f0eaa 0x21845e78d030fc2)) (q (w 0x21ac2d5810b01fa 0x216c29f80eb0afe 0x152c109434380ea 0x741a7c0751716) (w 0xd0c17380750786 0xd0c1a78bce803b 0x14fe07a8720869f 0x21c44cf854118d1))) (q (q (w 0x1e641f286cd10da 0x1c6429f87e1025e 0xa8437d89f50e16 0x2c406788270006) (w 0x218419889f910ae 0x21c416484ea8a7f 0x1f8425b809d01c2 0x281a04ec86310c2)) (q (w 0x218c04e80fb0a7e 0x27e40d982e710ae 0xddc57883c30686 0x1d41e08581071a) (w 0x4ec01d069e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980344920),(1,14362787926),(3,1026919682631073927),(5,8892393622247847714960),(7,80274013601808),(9,14362820694),(14,1053956124473417782),(15,76473450479738995181469900),(21,71031550081329411241730190),(25,413),(27,9335137998015349260457),(28,1425454),(30,932343540901691539),(33,76473487395749536770457772),(35,925784),(39,856730678146176996341057290266),(40,14020088508102268911645),(41,70730425516595134570651674),(42,684626315781464088),(45,68727195009084),(60,6775018080640940684942670402076689),(62,8389091376),(64,8892091831589153112200),(66,1135020363647705166),(75,347),(78,1008920128199712822),(80,1080987069697179706),(81,10066550799),(82,3166841946425577600608726120151796729356886022),(84,132502896590993),(85,481918149437308975),(86,113812943519879),(87,68915745429563624255717533),(93,12618090910408166268950),(94,1085489020795371696),(96,1080990366688133217),(97,12618090910408166268998),(101,8929215044004330766538),(104,932345739924947091),(109,139103322202328),(110,463901001343385614),(113,9298240005718076661856),(114,5387097861542111469583),(115,68727262117948),(124,122407096840672632358789126),(128,1085463728604979342),(130,68916852234211894783967389),(139,133051175854194),(140,1139542662825058485),(141,6510313560),(144,491568),(146,1135020366264647741),(148,8486322008206566809616),(156,3449203),(160,9798991907),(165,106663836270726),(166,106664104706182),(167,106664641577094),(168,15234908294),(170,7018293144695921571928420030791706),(171,14905419600110310195234),(172,106663970488454),(173,106664238923910),(174,106664775794822),(181,107214464712872),(184,1085463728806281351),(188,1103514964714029236),(190,10846928735012546469894),(191,10847144907794660253702),(199,819750800968704134),(200,1080992017096761486),(201,1035923583082487942),(202,1035927981128999046),(203,968376735967191175),(204,1058456975590146147),(207,15975348768584749072392),(209,833262149740863630),(212,1441258545937244330),(218,1049465170840576134),(219,8855473083357954695207),(221,420),(223,3383667),(224,8634008573885799587975),(227,960671695881713977011655163933),(228,247610677356250354299502420008),(229,517946946456313882),(234,13651153627726515724338),(235,128654538801323),(236,128655344107691),(237,128655344124075),(238,1139543211708489904),(242,48),(243,1080977170467922012),(249,50583642456090),(261,27650826328),(271,12282159128),(278,1058466323049865370),(285,9003105606939358675099),(290,63778184724568),(293,1540279456911474758),(294,126456119214177),(295,2312442301262406305528384630046738),(297,139104396075057),(300,193520556802136),(302,33067857343278268256500813882572209388418291269666),(303,7018312956572696246452328841265178),(304,896376796195283413657660768326),(305,1089971177462849682),(306,1089973376486105234),(310,15385107008019447037972),(311,102816753819818),(312,16980345049),(317,1558296054712582170),(318,8670987648569691291822),(319,12765664863547799822362),(320,1558296054712647754),(327,846779546699489450),(328,1040455772025438313),(329,846779546565034131),(335,12416630936),(336,1540279456911376406),(341,96217401974833),(345,32438948806682),(363,9298140897930449190966),(370,2515266397298923014271456770277404),(371,7637794319713375928374),(373,1974489),(377,1139543211641249949),(379,1540278906820018198),(380,517972787932479526),(382,13873626950668336824372),(385,106394770212927811797917783),(388,9798991939),(397,14499591248083033849922),(410,13208337187768711700553),(412,103375480398456633684475911),(415,12027664488512367419398),(416,68727194976316),(417,932345190168977462),(420,1540279456911474710),(421,127008023109834),(423,932345190169264182),(424,4665484109443757495728421985124487),(425,1035941177416278150),(426,70729023455991580804431901),(427,1558295504352788506),(435,12617969311018801217558),(439,1053970420540760265),(441,1504245711217672206),(444,2028466290842674116885172300431366),(447,3416435),(449,139104597278893),(452,8389001245),(453,8389550168),(455,3691397142),(457,119860593524939),(458,128656686547147),(459,128657491853515),(460,47832447205401),(462,1630361895557636173),(466,1080966725309087856),(472,4612208486017445355549),(474,73148646149317537614061647),(475,68723436568618),(476,950360),(479,432),(482,13893132463),(484,1548465),(487,1139544312226742453),(492,2292159902540046336915620455915554),(494,416),(499,428),(502,1548336),(509,9298001285247925452954),(510,282280555275775397087943393298),(511,8486322025807343861928),(513,424),(515,522465391034163225),(518,486447589735653418),(519,1089988771796639890),(520,1089990970819895442),(521,563003285641232413),(525,63779392733266),(530,7859263338288086687922),(532,837769589873311773),(533,873794544776364166),(535,3959816221),(536,307042983687456028022492430370),(538,68727262249052),(539,563012083009732650),(540,1053945129088696474),(541,131953073455153),(542,7708172341677700124820318760296474),(543,517972787932512298),(544,463901001410535438),(545,925743),(546,1135040163112337496),(547,7584145496),(548,1135040163111370840),(549,563013732679901276),(550,76171255868779487197659196),(551,106394770266998495654314081),(552,852056),(553,68725987016733),(570,188030850195478),(571,833263249520951440),(572,1032479775976032704315389599826),(573,932341891634348167),(574,385041),(575,131951059410991),(576,1053962173465329862),(577,139104396075096),(578,916151800327122249307646722098),(579,4888640139939716502281388394299568),(581,626470506330030852427186978985),(582,3547451),(583,792726998207307791),(584,1932092624492609558),(585,8597218666330316988586),(586,1089994268951576690),(587,123314123386405014953541657),(588,1089994264790581361),(589,1135040157474242621),(591,1089982173786554446),(593,563013732679901244),(594,68726725247036),(607,123315045737123898500702274),(608,123314123386407213708361757),(609,122408351372412926619615298),(610,13872987471407020179510),(612,481917599077490714),(613,65289927305010855409795206),(617,1139531116543705242),(618,8412710713539151020189),(620,9298240006267967611082),(622,133050638680092),(623,8412728729037172129949),(625,8670951612624504545455),(627,9335079443521531822237),(628,1139540462862213293),(630,120960977551547),(632,29059588156),(633,12765628834750780792858),(634,8670811988390866698375),(635,124829228345221518832894039),(636,8634062628076712550547),(637,188574029504537),(638,1053969871657287846),(640,127007485976711),(642,76170997623352613229904026),(647,67133518563449852033142546417290903586),(648,990912328974688403),(649,194621209395299),(650,69823620363364113486102550),(651,481935743771099215),(652,1859799),(653,16242262243),(654,517964540790104090),(657,76473450479740093820584105),(665,12765664862997775466522),(667,118209715036214),(670,1139543212648358115),(674,15637995687),(675,1139544860908789941),(683,132503030800430),(685,13282160193960348811304),(688,121510666289355),(690,131957033582792),(691,131957033582760),(692,128108541313192),(693,131957033337000),(695,70126184012810431172509863),(696,2621617),(697,68915929865478614002499726),(705,129207784546474),(712,8634058125027982057643),(713,8929070911222122463402),(715,11437508310083813433366),(718,96216797290539),(719,63140865388219903370051416335550316610),(720,93469629595694),(721,13429788193594314162220),(726,1139539913509036205),(729,15827788350986566361114),(731,76171182140359338062487722),(736,927841585306451985),(745,7158178970498392998043),(747,7343088965789655503642497999257626),(750,63779392602162),(756,9335142488417951441051),(757,1080963971429089297),(758,15235178663),(764,11585037196439035723823),(767,1139543762806776013),(768,131956898398262),(770,626471715477224915537260904642),(774,138554908754132),(775,1135026963334570077),(776,134706416484532),(777,16443482301),(797,5132048865549338369752181948137666),(798,107212048482320),(805,12618090910408099020822),(806,14351864145614343323654),(807,132506990731465),(808,14499438098204019736582),(809,837748151007264784),(810,14315123789751604543522),(811,206715971444761),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,21475172369),(816,15101239507),(817,1441275036530638907),(818,1080977172481572918),(819,9335137995266369102024),(820,3449191),(821,1008919578443644982),(822,1441275038544396384),(823,1080987069697146934),(824,132506185285784),(825,1914089222441812010),(826,483357),(828,3547417),(829,1974504),(830,1441281086395474095),(831,3547421),(832,14499591230488700059682),(833,927805851984052285),(834,131957033582769),(835,26391433527334),(836,120960977100942),(837,3186983),(840,3187015),(841,925713),(842,14647165200672710262850),(843,1932092074401251350),(845,111829881547431942942285874),(846,1026942225639629000),(847,120410952851598),(848,522480784801194034),(849,60),(850,3547439),(851,963869287847886934),(852,1558357077675171866),(853,14942313105852063088706),(854,1080963428250878096),(855,1085497268005273800),(856,8412728726839155589314),(857,1441281086395473937),(858,3547447),(859,1360181105307025455),(860,810742502202212376),(861,26391433527310),(862,1013430876800450760),(863,76473598022154291630325941),(864,1711436585595797564),(866,9798991973),(870,1585335794821455960),(872,3547457),(873,126453636186214),(874,9298244509318107455688),(875,133050705952882),(876,131951194325104),(877,85771705958428),(878,15052993570294320398402),(879,128652659441770),(880,353),(881,8486322025257252348046),(882,363),(883,16174129201),(884,189),(887,3481935),(888,3514703),(890,8412728728488423030978),(891,222109000089699),(894,1058472920723611849),(896,1612350795918622790),(898,16174678125),(899,1695939),(900,3383643),(901,3416411),(902,1089987120515678387),(904,3514715),(906,15705358563),(907,1859767),(909,2312442300355490579888528234397719),(910,819734303528837174),(911,3514721),(913,1008923974476505180),(914,1026919683100868776),(915,1040445325121503367),(919,8412728729038447247554),(920,819733753772818478),(921,177),(923,2271889873848535090615370587144226),(925,3383659),(926,206715971362841),(927,1080992567254663265),(928,1139540460647653546),(930,108202661326189092844003375),(934,70126220951337874474057905),(935,21475319837),(937,16174678104),(938,932341341542989959),(940,1058448728716075162),(941,76473450479738993033724076),(942,78618302996522),(944,13893157009),(949,14698438810),(950,16242229475),(953,1135039612953878729),(954,1396179110094872614),(956,76171182131326297667141807),(957,259998541189180248672323338274),(960,21476286524),(961,134706416525492),(965,309519165997612314212440637474),(966,76473487400253688703828142),(970,1053958323832209555),(988,83572682702872),(995,1139543212648358057),(1006,100065289355292),(1023,6715051743127529766928),(1024,2170465435547780508135207559380998),(1026,13893157015),(1033,1139543212647915689),(1037,927825092095434830),(1039,2028448957264014187361744988487686),(1040,9298086840444423774301),(1041,7822338331541016559750),(1045,1135039612953886924),(1047,9335151511563212128460),(1049,103366643826845),(1053,226507180802136),(1055,819741450354417718),(1059,819708463797420060),(1060,21475860533),(1098,539769061058762446553242501160),(1118,927840490828922958),(1169,196819561537603),(1170,196819561537571),(1171,3383655),(1172,2941249),(1174,1035951067181686880),(1177,1080987066072694873),(1178,113813010899089),(1180,15089999657227509891106),(1181,3449209),(1182,3088705),(1185,21475762193),(1186,1080987065535823951),(1188,409871001766641678),(1189,3088737),(1195,14315123789751940145186),(1196,3383611),(1197,1139531116342124698),(1198,2028448957264014187371642338213922),(1199,3481959),(1200,963872585039945786),(1202,68725987041368),(1204,113652235435006656753975369),(1205,1049431081818857606),(1207,562982392235900954),(1208,13208765035231608365154),(1209,1058448728514674830),(1211,113812742398087),(1212,21475762223),(1213,8855419025868775497821),(1215,113808983547975),(1216,1080949679992578107),(1217,13892698183),(1218,113811266068646),(1220,11142315338119512449038),(1222,1094481374629748870),(1224,175930249535536),(1226,1639378441600868396),(1229,139104596893867),(1231,139104396075240),(1232,7490080713748104462364),(1233,1139543212648317130),(1234,117657543163990),(1236,138548264091772),(1237,1053941280395296874),(1238,1612345298024587305),(1239,3449143),(1241,1080994218401956011),(1244,119856566419546),(1247,123155101302880),(1248,102264380375098),(1250,9335079445721964413122),(1251,626467483757186866425871523994),(1253,3481903),(1256,16175136817),(1257,76473487368724642081915051),(1258,13651108582383788974135),(1262,21475319861),(1263,1026919682631098536),(1264,14765744323),(1265,1089970077414260850),(1267,3383607),(1268,120409074057386),(1269,7785349180),(1272,16980418780),(1273,3449175),(1274,3383639),(1276,100065357119542),(1279,9335079443522806939842),(1280,1008923976489705526),(1281,3416445),(1282,113811198722182),(1283,113811198787734),(1284,113811266068650),(1286,1135006073687965820),(1287,14905419600110645796898),(1288,120409073827982),(1290,102814740168794),(1291,1058448728581857446),(1292,990912329109119178),(1293,1053944579131490446),(1294,9298140877039728304144),(1295,1441283832623792187),(1296,62567150450249943745183770),(1298,120410617757883),(1299,139104395829424),(1300,1135039057962598461),(1301,1035945575462789254),(1303,138548934582331),(1305,1035930179346415677),(1306,1089973374874959933),(1308,1135035759427665981),(1309,1612350795918393382),(1310,102816485294234),(1311,113259496652878),(1312,8634085096041432768608),(1313,846779546565255338),(1314,132505715417264),(1315,3481969),(1316,819754099772031030),(1317,1135030266030686301),(1318,129206173802669),(1320,76171219020333935068840108),(1321,127007485706375),(1324,71032730672954528108855430),(1326,68723436503066),(1327,21475221521),(1331,21475860539),(1332,118211392684167),(1334,11142315338119445266446),(1339,27649237009),(1341,1008892086827352125),(1342,1080990368231374945),(1343,1090000864007831664),(1344,131949046661206),(1345,25233760344),(1346,1135037413930401964),(1348,7651246166),(1349,76171219020333934464827560),(1350,113809588076679),(1351,102816753819802),(1352,873801144329461894),(1355,120960977617083),(1356,109412029908202684592807978),(1362,8486186851289478258712),(1365,2621629),(1367,1085496717980573866),(1371,206715904262229),(1374,846779546028318867),(1375,1139544312227045589),(1376,810742502202146832),(1378,7651115062),(1381,819734300642910255),(1382,76472970792326687528386754),(1383,120410617782426),(1385,113810661818503),(1386,1666400589322010674),(1387,129207314800775),(1388,127007486189710),(1391,132506654679185),(1392,32989308600346),(1393,94012271190042),(1395,1080977172749623354),(1397,1008891537675518010),(1398,14430101639),(1400,129207314800782),(1401,517946396431851546),(1403,10335928343),(1404,1396200556410101798),(1406,13893189767),(1408,21475860509),(1409,13208332681418425950255),(1410,1135039612953886923),(1411,1139543212648317098),(1412,206715770167384),(1415,139102986346675),(1416,1049465718582927530),(1418,1058448728581857422),(1419,120409141239986),(1421,1139543212648267957),(1422,7505387856700126030729720984199195),(1424,1139543762806735053),(1426,8670992143371883397274),(1427,139100838338653),(1428,990912328639144083),(1429,896344759033901351275193958474),(1430,3481963),(1431,76170628652458287556034715),(1432,3416427),(1433,139104060407989),(1435,842269349196808334),(1436,1139531663749259406),(1437,96218677321870),(1438,16175169624),(1440,16174096433),(1441,8892384612299277197510),(1443,134702725243050),(1444,1058449279075868826),(1445,1085463729074946190),(1446,981886983818403975),(1447,123314123386402266375880770),(1448,120960976576539),(1451,599233709292125307270466224332),(1454,1139543212715376813),(1457,2332724719933924086383570313297926),(1458,3547196),(1459,3514711),(1460,8301998703555248275590),(1461,29058629680),(1462,57491443542417847953778846112267059206),(1464,129207784521837),(1465,10335993871),(1467,120406792102030),(1468,563013181447208989),(1473,103366642786331),(1474,873795096478564498),(1475,7416487435122425118868),(1476,8929070911221921120426),(1477,8486322025257252274310),(1478,29059686448),(1479,4381495706021261461097490666356870),(1480,1085497266461556937),(1482,108202698242195238399959087),(1485,1139543762471190740),(1486,1139544862318485692),(1487,1062978719844114637),(1488,206715166138455),(1489,1139543762471190745),(1495,1085468127255675049),(1496,132506990485703),(1497,120960977551507),(1498,120960977617053),(1499,1085496717980950733),(1500,9335106446426121814170),(1502,8929066404872709161106),(1503,1139543212648243401),(1504,132506990616777),(1505,8633913992795529773222),(1506,4243215057748501389391),(1508,120411087610010),(1509,797232803033186448),(1510,15101263965),(1511,13893157039),(1512,604185469818179189645885489330),(1513,6715407537944660877366),(1514,76473450479740094625972418),(1515,136128400889713847613745612530154444308486),(1517,130306826453197),(1519,623994928667413969166757707983),(1520,842273196279382070),(1523,1058470171877425322),(1524,1058470170803519662),(1525,8412701696994047139994),(1526,13651153627726985224245),(1527,127007486197961),(1530,1058466873409659027),(1531,487301631484064890391735115939970007236679),(1533,123159866687693),(1534,1094477525197996179),(1535,139104396075184),(1536,990912325082046547),(1537,13355924648406880313355),(1538,1035941725963935914),(1539,1094478076094660755),(1541,932341891634348177),(1543,62129319903279),(1546,109411734719758510718410799),(1547,8633923006042299809964),(1548,1040428282691272873),(1549,103366643761299),(1550,76472970792326687394119834),(1551,1080962878159519856),(1552,1103514961828012178),(1554,1135011021960085660),(1555,1135011021960126620),(1557,106664641618054),(1560,131956429406352),(1561,118211392954503),(1563,594245071879327059109264850984),(1566,1013429775409307794),(1567,13893132430),(1568,111829918476942290041921591),(1569,1396179110363324454),(1570,29922832695026112912244742),(1571,129757943210096),(1573,8855139785649448001595),(1574,8412526042313250930856),(1575,1441220604195102737),(1577,120410684416142),(1578,139102919409821),(1579,12282159190),(1580,8634067138824709456076),(1581,1089992620221554834),(1583,9298244509316563935374),(1584,106664910250135),(1587,15503843463),(1589,1035947225669755014),(1590,837768498281513018),(1591,8707682954685415079953),(1592,927843787484176442),(1593,7600846768577071595633),(1594,71333560152741101678542877),(1597,133055739748507),(1598,986406528444915883),(1599,1139543762470928564),(1600,563013732344332348),(1601,102814606057614),(1602,132502963724459),(1604,986399381686542483),(1605,8670996655219123085482),(1606,927827292729384988),(1607,101716571013289),(1608,837765749569536142),(1609,139104395583661),(1610,96217603424391),(1611,6715308479642773930030),(1612,1080983771161567322),(1613,1008892088639234076),(1615,8265123232005697019962),(1616,139104395698349),(1618,1135033558256984169),(1620,1053962723422486682),(1621,118209245298823),(1622,120409141239978),(1623,873796744336490630),(1624,7600842269375960580230),(1626,1053955572166901857),(1627,981863890114265167),(1628,981897978128900186),(1629,1026919682966642856),(1633,1135040156668960784),(1635,8486321992267675230262),(1636,9335151511563211866284),(1637,1139513522210095274),(1638,8670987648019868377263),(1639,8670811983991209574535),(1640,96218677297287),(1642,1080983771161952346),(1643,12618090910408098652182),(1644,1049464069583937707),(1645,96768768532615),(1646,1085496717980590253),(1647,1657386792527913008),(1648,1657386792527913007),(1649,106664910217367),(1650,9298172442927036965020),(1651,108203104088588605979025455),(1652,13873032533796472127546),(1653,1008923976758140986),(1654,8855491099955487432747),(1655,963870386016690230),(1656,684627416702459991),(1657,132503836164269),(1658,123155503587415),(1659,123159664853081),(1660,986394982230483078),(1661,7896134288640320413774),(1664,1053962173465329806),(1665,1053962173465305230),(1666,72542449087924266349936752),(1667,788221753809748046),(1668,7158183480143924879494),(1670,76473265944722270892425372),(1672,128657693171867),(1674,10334953487),(1675,120406858768467),(1676,13208386729564038815782),(1677,1135020365459718241),(1678,927827294809759772),(1679,8744810635517526139046),(1680,1860114746121437222),(1681,990912328102002771),(1682,981883686357368922),(1683,8855473044873370263623),(1684,1035907085978312783),(1685,16175112368),(1686,71032730821593108833255558),(1687,467997858884264306003884032134),(1688,8892384588107202551974),(1689,70730646931632093517693062),(1690,579425459663930110099156222086),(1691,73148646149317541103878290),(1692,13893181575),(1693,873798944769106062),(1694,34759975017706604842237978),(1696,1135030265761988697),(1698,828762948696924295),(1699,100615649910926),(1700,846824135148410040490903928854),(1701,13355924648408021327914),(1702,8929291605748087439565),(1703,139104395591853),(1705,103366643605651),(1707,13651113095330339184727),(1709,1139543762806472877),(1712,9298248983227028275317),(1714,1089984369185931377),(1716,8929206002164486258781),(1717,124806650757288),(1718,8412557571359201657000),(1719,1026919682631073959),(1720,1135040163111411824),(1721,950362888018804883),(1723,13208386732862775025734),(1725,206715971575911),(1727,76473487395749536770457777),(1728,9298240006267967250602),(1729,132506654736553),(1730,66195846802871445708161179),(1731,626468389197028844303149056134),(1732,1396179110363324438),(1736,175930249445405),(1737,1974501),(1738,8265123242997524987979),(1739,1139545411805782232),(1740,1134990677303369817),(1742,8633913996085943459883),(1743,1008908581313675322),(1744,8265123215512351850589),(1745,8265105214309727010905),(1746,70729023428980979902242951),(1747,1035926881885814886),(1748,2028471242602572963435951522136070),(1749,139103322177693),(1750,777516413555760094553181634604),(1753,837753100084912186),(1755,10847144907794660253719),(1758,932345739992227975),(1763,1103514962096447634),(1764,103366643761309),(1765,8892366571509669748870),(1768,129207314800815),(1769,1035937327380496551),(1770,10884029392041627942946),(1772,1080965627274166416),(1773,8855401009271242760281),(1775,1080972771884908641),(1777,111230030877649032968880176),(1778,8486159873126987292771),(1780,128654740144299),(1783,109412029908191688335450154),(1784,8043618171438351753274),(1786,13577366650333239762992),(1789,1053921485226065999),(1790,1414224295265525810),(1791,70729023460506727251017897),(1792,1080987070233444441),(1793,2373326681574384249572409773228066),(1797,851274341038809102),(1799,7158183480145871061126),(1800,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d4070c2cf15c1 0x27409887e109d7 0xd3c0d98af110c2 0xd0c1738857003a) (w 0x25c12f401d80ea 0x186c2a4800317ce 0x84c59d81950c2a 0xb3c07a8ae3003a)) (q (w 0xa0204ec86110ae 0x1c2c06f825f0226 0x335c38186fb0cf2 0x18544378cef07ea) (w 0x21741c080030f7a 0x13ea089c86110d6 0x33bc5e882a10bea 0xcdc00187bd10b6))) (q (q (w 0xac001811310d2 0x2c461580cf0132 0x2745f081350256 0x27600e885d10b6) (w 0x160403e821518dd 0x1e6442b85150dc6 0x4dc05888710056 0x12b409584cf1952)) (q (w 0x4243448b7718a6 0x7442e885b013a 0xed4089409d93f2 0x1c0a089c85d0c2a) (w 0x17bc15082c1171a 0x1469b8ca919de 0x1bbc03c42e78006 0xa8438186ff0cf2)))) (q (q (q (w 0xe0400187bd19de 0x21a419b82e710c2 0x216c015886b0226 0x85400180b110ba) (w 0x1e6410a842919b6 0x4d409b80d519b6 0x1e604e801d0256 0x215c16782290241)) (q (w 0x169458d8d0c8227 0x133c59c811310da 0x167457041138fc2 0xd54089887100fa) (w 0x1442b810f059e 0x1f8403c80eb013a 0x67a089c1370f32 0x2942a78035044a))) (q (q (w 0x1c4c436867f0b9a 0x12f417184f307ae 0x200c42c886510e2 0x163463a403590d6) (w 0x1c2439d84f30af2 0x1dec31340a58702 0x12ec32285f5033f 0x200c42c84af0972)) (q (w 0xf3c43742e784ce 0x15ec2bc850d0b1a 0x292401a86e50687 0x6cc0e682b90702) (w 0x3ac58a820f10d6 0x141c2b7403590d2 0x1d0432285c5138a 0x292411b8b4705d2))))) (q (q (q (q (w 0xdd21a7c85b10ce 0x2ce434289c50a0e 0x216c433834f0456 0x2dac389434f8406) (w 0x21c425e82e309e6 0xd3e10a886b069e 0xb2429d8929060d 0x17b400182bf066e)) (q (w 0xd3c666850b0a32 0x21a401a82150406 0x6340c18021005e 0x3ac008885d02da) (w 0x8643087bd0f32 0xb7c3a182e70b65 0x1b1c1c083070686 0x13f201ac0a50ed2))) (q (q (w 0x34f431583310a9e 0x186c4378cef0006 0x8bc2f542e78c2a 0xb9c43480351976) (w 0x1b1c3b48d9110e2 0x8544358381014a 0x8444b981b30572 0x42c43080210426)) (q (w 0x4dc09a87990226 0x219c04e807901d6 0x863f0801d10ba 0x8201ac5f70761) (w 0x12441f34079824e 0x173c310409d866e 0x14346a58860814b 0x6a443581b318fa)))) (q (q (q (w 0xcc59686c70d66 0x10cc562885b0806 0x7442e861b10d2 0x1a43cc867510ae) (w 0x31ba089c7e10042 0x142426784cd150a 0x27c16381cd040a 0x1bc4fc885d1952)) (q (w 0x1e6403c867510ae 0x743f0802100d2 0x1424257851685cf 0x21ac173886107ea) (w 0x74089800310ba 0x285c278875e85cf 0x333428585ed0bbe 0xc1e11c848907ea))) (q (q (w 0x309c28285ed0419 0x218425484cf05f6 0xb2412a809f060e 0xb9c0e98b490eb2) (w 0x19d442b81130006 0x1bc4fc80790fc2 0x32a2173c01d0042 0x13145e943438816)) (q (w 0x2cc449d85790c56 0xe041b986eb0dda 0xcdc435834310c2 0x33bc0d981d3040a) (w 0x217430a8bfd10d2 0x2f5a1a7c00300b2 0x145c19c83330796 0xfd41c080c304be)))))) (q (q (q (q (q (w 0x200c42c88650912 0x2d9c378886f10ba 0x30e43583e70e22 0xb1c1d4820518dd) (w 0x2f24276809f16ae 0x217406188611952 0x20c0348799003a 0x1174001806f13f2)) (q (w 0xc1c54b88608187 0x2d243ac82c9013e 0x21bc17385070186 0x215c0898003069e) (w 0x27e403c81350cea 0x743f0802100de 0x1e6114807c8043 0x1ffa010c1310041))) (q (q (w 0x30e370825907aa 0x11cc3de81330e39 0x218c00e885d0186 0x742e040c38042) (w 0x1f82089c02110c6 0x13e469b425f8cea 0xae0858a110056 0xac173c25f10ad)) (q (w 0x44c3cc8069025e 0x7442d80c310c2 0x1e62015c4330b9e 0xf540d9886d0152) (w 0x1c3c596857b07a6 0x21ac1c0850d09e6 0x42c4308ccd096e 0x84431867510ae)))) (q (q (q (w 0x217430d88690a32 0x35409580eb003a 0x211c037802b0006 0x7442e802110c6) (w 0x8441f88628187 0x325a089c01d10ba 0x19d442b8be10a6e 0xc06181130fc2)) (q (w 0x8443181f50056 0x82c0b68d208057 0x21b411882110b9a 0x1cc41ea83d30f32) (w 0x185c500886303ea 0x185443483370042 0x2b1400e885d10de 0xb44252401d8056))) (q (q (w 0xae2fb84348043 0x60460f82771a09 0x6241d240c38312 0xc1e14a82c68227) (w 0x30e06181eb0226 0x73415e828d1a09 0x4aa089c0c30312 0x44c6b682bd0412)) (q (w 0xe9406181811206 0x7bc60f40c38312 0x44e13b820d191e 0x1212146c28f052d) (w 0x6ec021828f8272 0x8e450b820d056a 0x35fc14781ba857b 0xa3c0378972851f))))) (q (q (q (q (w 0xccc15a8cd08667 0xad611c815f057a 0x7bc0f88587051d 0xad460f81cd041a) (w 0x30c30c861d0eda 0x96c36c82510472 0xa5c089828c851f 0x307a089c0c3051e)) (q (w 0x10a14dc2990536 0x1f5423384490232 0x74c0e686e90536 0xa5c30f88d50226) (w 0x30e0618619051e 0x30c06680d30db1 0x246425e87f68187 0x466372857a8227))) (q (q (w 0x178c16086130951 0x8ac01c428f8bca 0xad62fb85da8537 0xaca15ec37f07b9) (w 0x8740fd42b3848e 0xcce1178c1883f7 0x2c1c3ad81e917fd 0x4343ca8ca883d3)) (q (w 0xd3e4098bfe8673 0x74c10781a112e5 0xdd61778dc886ab 0x1c92177c2ef1065) (w 0x2ebc10683b58456 0x1a6c45a425184a2 0x22dc46288c1117e 0xf3e52088ee8797)))) (q (q (q (w 0xd22214c4630f1d 0x6ec4f9811b1a2e 0x121619b864a8893 0x124626784e1072d) (w 0x23ca252c21b0711 0xb8c3c844cd9bb6 0x13c60e9858689db 0xa8227dc707111d)) (q (w 0x141623184fd816e 0x31ac5158325165d 0x1d41e28d3a8a0f 0x14de6ff8c4c8a2b) (w 0x64e0c98dd312ed 0x4fa29fc22f1b05 0x133c37a454181d2 0x15fe23082588adf))) (q (q (w 0x4aa2cec0710255 0x16ae085806f01a6 0x64a2d9cd530255 0x7445574187830e) (w 0x135e26b8b208327 0x1aba1d5c3ab1a99 0x58c24545b59b26 0x148e19585228917)) (q (w 0x1cda2b9c16b0ae5 0x1d469a45c18a42 0x178629686048ba3 0x17ca18fc31f0a45) (w 0x31464a428f851e 0x178e50480388a47 0x179e1828979042a 0x17ae17682e91ad5))))))) (q (q (q (q (q (q (w 0x181625d84b90d55 0x1e92303c05d0f5d 0x208408d46138436 0x19de58787248c97) (w 0x169c2e58cd90b8d 0x195c3ec45838b06 0x16c45ae45a791ee 0x23c4071840c8caf)) (q (w 0xff233fc8db1172 0x7a046c08d082a 0xf4c09243fd8b06 0xb8c44544159452) (w 0x17022c1ca2f0fc6 0x8bc1da46858ef6 0x12ac62d84ac876b 0x1ace6b4891e8d5f))) (q (q (w 0x482361cd271185 0x12fc12c46cf8876 0x1b8e058838e897f 0x35da262ccef0989) (w 0x364c11b46e5866e 0x10ba375c16302ce 0x119c10546ed8436 0x1be60e18ae08deb)) (q (w 0x122e2d28abf0915 0xda37dc6e50da5 0x1a6c4874037845e 0x235448d88e5122a) (w 0xe0c0b281788dff 0xbb40b28c7e82f3 0xe436889788707 0x14744724707877e)))) (q (q (q (w 0x83438388d51236 0xafc257861f052a 0x238214ac2c301d6 0x1c2647188c90dca) (w 0xe0c0f881ed0529 0x5e60bc84cf05da 0xfd428e8b830bb9 0xbb46ad8178852b)) (q (w 0x2fdc29a41798c32 0x9e613c854685db 0x46c68e84b71971 0xc6418a858a8707) (w 0x19f42a3c1d30633 0x279c2cb83488e1f 0xe8c2ba459793ea 0x143444143a38736))) (q (q (w 0x331c4354713910a 0x1c8637883728e3b 0x1cae5ff834f0469 0x7a396c98d0eb1) (w 0x207a00fc5a5173e 0xfc46a5804b0676 0xdcc1d1835b07f2 0xe0428b850d09e6)) (q (w 0x1c442018b2d0dde 0x6bc4b5435b87ce 0x986596826087f3 0x1cc610a870508fd) (w 0x13d239bc0d30b39 0x42c39b44f580e6 0x23c41e78b2a8e77 0x1b541e0474391e6))))) (q (q (q (q (w 0x19de4f886768eaf 0x2c003858104dd 0xd1c1de83970326 0x1db439d85690646) (w 0x18740d685290c32 0x2e30e81ad0ace 0x23320c9cd390ac9 0x147c46e89051aae)) (q (w 0x6ac24341ad8a4a 0x64c0048d030ad2 0x2d0a0d5c73b0c3a 0x18740c981ab0052) (w 0x7543d940298e76 0x7563d881ab8f46 0x15a40d281af0061 0x187403880d31a72))) (q (q (w 0x1fac25288d8835f 0xe243f643478f42 0x9ea243c53311d2 0x86c24388e70d66) (w 0xf74388837f03aa 0x162c1bb834707ce 0x3ac07e82bb160e 0x18743b6873b0e6e)) (q (w 0x8e427a80390c32 0xbc01681d5852e 0x18740c98029035e 0x11fc0f2400b8016) (w 0x8440e68dd88053 0xe403981890eaa 0x37d448b41938052 0x1cda0d7c911123e)))) (q (q (q (w 0xf0c01682970576 0x64c03981890eaa 0x121e23e87a0868f 0x12963d5869b0f59) (w 0x1b4401c89790dfd 0xd1c1ee837f077e 0x159639d86190c3a 0x2b4a012c0251519)) (q (w 0x8e40128297004e 0xa5a2b2c1930aca 0xadc39b4187830e 0xddc07585328acf) (w 0x246a2c5c58b0586 0x2352359c91119c2 0x1acc2c588d119c2 0xaec2c3858d1bc6))) (q (q (w 0xe43b685670e6e 0x1d441f387110876 0x186430e83470066 0x61a2b2c5650e76) (w 0x64c1a38565004a 0x6840ea41878c3a 0xea423b8235072e 0x2bf42e685c703e2)) (q (w 0x61c005873b004a 0x187436a8afc8017 0x2c27a8073015a 0x199c2c84193830e) (w 0x2b430e81930dd6 0x1cec0c482110eaa 0x61c00584f500e6 0x61e25287a28017)))))) (q (q (q (q (q (w 0x380a0c9cc0f11e5 0x22a441681df083a 0xc040f286291236 0xefc368862b181e) (w 0x46c1d080330ed2 0x243a0c9ccf70326 0x4dc67b8193008e 0x64e30c80390016)) (q (w 0x64c33881370015 0x64e30e800b0266 0x6240d0c7330421 0x2e00580670326) (w 0x32ec6b68299052d 0x64e5b3834880cf 0x292a0eac47d0f49 0x186413241f1825e))) (q (q (w 0x33dc4f54235852e 0x26404a822c84cb 0x734115820c8533 0x16fc01043478312) (w 0x30945a443a980fa 0xebc2bc44778eb2 0x13d60b086ac894b 0x159606680d30db5)) (q (w 0xe2a2b3c5bb0055 0x143a2c5c7ef0a06 0x35ec2ac878b04d2 0x1aac2cd85f70c4e) (w 0x16c01581390b32 0x1f943ed87f10376 0x1da4015c5f70896 0x1fbc234846f0066)))) (q (q (q (w 0x159c41d444b8b16 0x17dc2c5844b0066 0x11b409a87b48897 0xcc3b483610056) (w 0x11745e6844b0716 0x161a015c44b0716 0x8a43d6444b8b6e 0x143e388828088db)) (q (w 0x1fea2accc850925 0xefc36881311602 0x6c0bf4567923e 0x162e17186a28037) (w 0x36043bc4599923e 0x33422cdc1d30896 0x1bc36b45b7831a 0x16fe09a87d68b77))) (q (q (w 0x1a12333c44310a5 0x9ac0ef841d06c6 0x1a8c0f283b908a2 0x20c437082590742) (w 0x1f5c3338473115a 0x46c2588b4e8ccf 0x79224bc3c7092e 0x4dc3d846718432)) (q (w 0xefc3688a5f0d0b 0x199c47a86ad90a6 0x2ffc274872a8ccf 0x32846ad44e98b4a) (w 0x4cc33346b38e56 0x1ec410d81208dc3 0xb0a375c8530dc2 0x28d4508810b0d6e))))) (q (q (q (q (w 0xefc352812d022e 0x214c37087b10436 0x1ade37582c90cce 0x6cc0fe811716e5) (w 0x1bac16486670586 0x45e42983bf0d4a 0x1fec57e84b70d51 0x3ac08380fd0dae)) (q (w 0x239c35688f5022e 0x45e35b83e70e22 0x199c08b812d1469 0x1ab424a41178dd6) (w 0x86c08b44958dc2 0x125442986e10f62 0x4c40978498822f 0x1ccc1074495946a))) (q (q (w 0x74c5a48127022e 0x246c1648117092a 0x12660378cce892b 0x10342c68d6514fd) (w 0x3422333c8c5122e 0x22bc36b80950dd2 0x45c15581e4812b 0x1d408b4095812a)) (q (w 0x1aa630e886e8557 0x239a356c54919b9 0x13f235bc0f515e2 0x16643fd44fd88ce) (w 0x1b8608186d68b33 0x6343b683c31999 0x42c10986d7005e 0x45c0e98127020e)))) (q (q (q (w 0x1bae15583c08daf 0x239c26d86e10955 0x163437588c5081a 0x16c468f8da5122e) (w 0x15e41bb81170b4a 0x172c2c685a5122e 0x2b8439982a5146a 0x100c5968a5d123e)) (q (w 0x79411486848dc3 0x1bae53388888d0b 0x19f608b88af0cfa 0x244237fc9390d45) (w 0x5b4198854b1476 0x1ec40368c0b0786 0x45c1e983e5118a 0x9c12683fe8e57))) (q (q (w 0x1294462473b8412 0x1cec10783c30366 0x150c2a289110a72 0x100c5968117034a) (w 0x17342a785cb0b1a 0x6ec334872b1236 0xcc41d7849e894b 0x2e8454443af86ee)) (q (w 0x6cc2bc83af0a72 0x24ec08b84a5041a 0x172c2c68403165a 0x17342a78bff122e) (w 0x6ec334872b1236 0x25721d7c1e5042a 0x77c1b0846904d6 0x24ec18084510c4e)))))))) (q (q (q (q (q (q (q (w 0xe6c01986c70376 0x66c10681b30af2 0x245c2a783af02da 0x172c5ff85cd0b1a) (w 0x22b4418872b1236 0x6ec3348117120a 0x79410a8403165a 0x1aac234811a875f)) (q (w 0xf841ed81570986 0x1b1c424865f0442 0x62c12643e18066 0x2c0426e449f8312) (w 0xf843d880330d8e 0x24140f283af123e 0x8321d7c831115a 0x14bc54443e18d5a))) (q (q (w 0x137624a86a2894b 0x28f44f183b507c1 0x74c19986d70eb2 0x14e626e8117120e) (w 0x17321f0c22b07c1 0x151626e81171622 0x45c0b6820715f1 0x166431d8b1a8d5b)) (q (w 0x23d445789070262 0x84c15586d7875e 0x1b1c4f385450d5a 0x278c164886f0602) (w 0x45c26e833307c2 0x33e45e78be68667 0x84c0c685490a96 0x45c4578333024e)))) (q (q (q (w 0xbd435b86d68667 0xebc47a81310ff6 0x6cc3708117039e 0x14e426e83331112) (w 0x4c436b82f487c3 0xf8415583af11ea 0x137408b8333039e 0x2e720e7c61d0a72)) (q (w 0x16642ff8bd50bc2 0x13740e788af120e 0x23d409883af11ea 0x2dc2df41cf875e) (w 0x5b41df86b50512 0xbd625283af11ea 0x4c404f8b171469 0x199c47381091952))) (q (q (w 0x1d40d986a30592 0x84410685bb00d2 0x45c1d788f505ea 0x73e39986a9039e) (w 0x241c4e284df0935 0xbd61d788f5115e 0x1914197860b0f05 0xbd42e585090b5e)) (q (w 0x1a8c10a85670592 0x23d4457890703ca 0x1e0438242f5875e 0x1a1447a43338c72) (w 0x126e48d83e1875e 0x35cc20842f585ea 0x188422d84cf18f6 0x291404a836b0a12))))) (q (q (q (q (w 0x8541648a350b9a 0xa0c0e781e50d46 0xbd419283e11236 0x23d409883af11ea) (w 0x156454544a5875e 0x20ac2b181e5042a 0x45c1f0891b094a 0xbd41918283039e)) (q (w 0x14241e1863a85eb 0x267c5df820506d6 0x1252252cbff160e 0x19f410a891f17fe) (w 0xcc36386a303ca 0x171424942f585ea 0x169425285b48927 0x133c1b744958eda))) (q (q (w 0x278c2e38b330b6a 0x12542e5822f0456 0x22bc08b83af11ea 0x82a1b7c1cf120e) (w 0x290c51a420b88ba 0x8bc3c0859113c6 0x1394240836b0b9a 0x142406d89c50c7e)) (q (w 0xdbc2d785b10416 0x241c24a80330d8e 0xebc47a81cf115e 0x36e17a886f022e) (w 0x24d410785811365 0x85411487b100da 0xebc47a84e119be 0x246c0198751022e)))) (q (q (q (w 0x16340e7891101b6 0x73c2238910841f 0x83c1b7c50908ba 0x36c48d83af11ea) (w 0xebc1b788f4841f 0x2d9206dc0db1236 0x34ca1b7c3bf146a 0xdbc15584f10016)) (q (w 0x36c27284cf0c3e 0xebc47a876d041e 0xbd443781cf022e 0x83e233800081b7) (w 0xc8c155c5af0b69 0xcdc05183728903 0x245c562838109e6 0x231417a876d003e))) (q (q (w 0x1bc40e7891101b6 0x133c47384af0e22 0x126c04a83af11ea 0x23d428484e506de) (w 0x246c17583e7075e 0x1174222809587c2 0x28e019820b039e 0x36e17a861f10dd)) (q (w 0x1b1c04a8333123d 0x142425780330eee 0x82e1d788f50146 0x1fec09d86f50fad) (w 0x36c46b820b05c6 0x23d404a891f0066 0x166c0d740db875e 0x1db408b807d1112)))))) (q (q (q (q (q (w 0xcc3a88095123e 0x6be0e780db1236 0x12bc09e80510ff5 0x45c2cd89170a12) (w 0x247c3b683af11ea 0xcc3bb80a3012a 0x6bc11487b1039e 0x247c37580db1236)) (q (w 0x14601986c7012a 0x1a5412183f30bbd 0x10c43a387490c9a 0x7840ce85bd0b46) (w 0x1a1c1af8049002a 0xefc3528d190402 0xf741bf840312be 0x562868119073e))) (q (q (w 0x16a024c38b0fb1 0x17dc251409585b2 0x36e22e84508147 0x172a08bc61700a1) (w 0x1a4c3c741af8e66 0x82e07d814c839f 0x1772121c61500a1 0xbae12382b316a2)) (q (w 0xbd63ea80b710d9 0xbdc1fa84670f91 0x2dc6a442a18542 0x179461043338f96) (w 0x8f4400409b8136 0x8c01f435f8492 0x8e22d80e9170e 0x12a201fcd150515)))) (q (q (q (w 0x185c00140e9899e 0x186c001436f80a2 0xebe26789e0873f 0x4aa1f0c10b0ed5) (w 0xecc13d43f380d2 0x3960728a3e888b 0x46a24ac6071185 0x126e23983b9164e)) (q (w 0x142251c61900a1 0x1824028425784ae 0x13762f98050894b 0x184226fc5cf0c19) (w 0x263402844e18b9e 0x146e2e7851a8a73 0x98a2a2c5f100a1 0x173c20842638b9e))) (q (q (w 0x103e2e7840e8823 0x142205c40b00a1 0x173c4e9454b8bde 0x158e2e7876c8ab3) (w 0x2e6a2b3c5cf0f05 0x173c5ab45918b9e 0x32e2e780ca8b33 0x2c822d1c5cf1745)) (q (w 0x173c5ef45bb8b9e 0x8ee11d80508b7f 0x330a2f0cc0700a1 0x173c6ad45e58b9e) (w 0x17c62e78d708bdf 0x31fa2f9c5cf1ac1 0x173c02146078b9e 0x17a62e785e88087))))) (q (q (q (q (w 0x1e32226c5cf0899 0x173c1d546098b9e 0x135e2e784d68757 0x34da2ffc5cf0bfd) (w 0x173c2c9460b8b9e 0x18362e78b888b27 0x142308c5cf0c75 0x173c1e543438686)) (q (w 0x18562e78bbc8797 0x1aba147c28f00a1 0x122c02846178b9e 0x18662e786b28917) (w 0x1420d6c5cf0359 0x173c6e340518e5a 0x18ee2e7870c8c43 0x221a199c5cf0665))) (q (q (w 0x26bc0dd45cf9302 0x365404b83568ccf 0x42c07588db11e2 0x19fc20a86a28cfb) (w 0x19fe03781a0882b 0x346425d84b90ef5 0x175c45f888d0fd2 0x10c42bb44b9828e)) (q (w 0x14341148225073a 0x1fb447087a305c6 0x12ee0ef81470972 0x15ec2bb837b0861) (w 0xb8c2868229044a 0x1fb447088b70f46 0xdf40cf468583be 0xc3c1f885d5117e)))) (q (q (q (w 0x1a140f985d704f6 0x1c4401987690976 0x100c596895f07ce 0x10420cfc1df028e) (w 0x289c358845b084a 0x11b451c89ab122a 0x80c15c819f11fe 0x79435181b3039a)) (q (w 0x5b430d80eb0352 0x8e408b80330d8e 0x4dc14f8285047a 0x65c0048005026a) (w 0x60c017816d01aa 0x740dd89af0cfe 0x42c61981170c3e 0x10946b742039956))) (q (q (w 0x22521bec411065a 0x96425c83a106c6 0xf9c38880330e32 0x19f42018b2d12be) (w 0x114455b85d5033a 0xdf422d845d0c52 0x77c0cf8133053e 0x73415c81e50d46)) (q (w 0x3ac00481a90366 0x1da436381830c36 0xa1411e82390066 0x65c0178c330406) (w 0x6ec4d7800501aa 0x19fc0b68cab0216 0x60e08b861f003a 0x12dc0cec3cd16d9))))))) (q (q (q (q (q (q (w 0x23c447187f71182 0xa140a3818311fa 0x65c0088c330406 0x1c4433f816d01d6) (w 0x740dd89af07ce 0x32ac08581170c3e 0x51c5e78ccc828f 0x42c28c867f005e)) (q (w 0x366447b41479956 0x17840a682c28307 0x67e6ca8742832f 0xafa101c61b1715) (w 0x187c101437d8dd2 0x12bc1ad4203828e 0x45c04d86d30c8a 0x26a410180590c36))) (q (q (w 0xdf415b86a305c6 0xc240a08a151c22 0x333436f8a3f0d8a 0x187c0a8810b140a) (w 0x46204dc147020e 0x6cc30d81171bca 0x28fc1c0809b0407 0x281466686df142a)) (q (w 0x51c08381510216 0xe0410186148137 0x281451f82830136 0x31f430a4203828e) (w 0x26c0a382031372 0x142101c1170506 0x1b7c0e985470c2a 0xa0c04d81470406)))) (q (q (q (w 0x80c3748c1a8407 0xe2c0008918856f 0x173205ec45d017a 0x245405e845b036a) (w 0x1b1c30d830508da 0x281c00681470066 0x33c095820500d2 0xadc0e982030136)) (q (w 0xade37482c0817b 0x80c05e8309813e 0x15da05ec1170136 0x5fc2868d4b0d06) (w 0x1954088868b0d0a 0xee41c585fb05ca 0x2cb401987691506 0x66c0a181df0806))) (q (q (w 0x4b409a841482ff 0x1c9402181b1053e 0xd4c193836d0b9a 0x5c0bf845d08b6) (w 0x8e412a8287050a 0xb0455e81b30412 0x79416481a9042a 0xa940fa8ca90d46)) (q (w 0x51c034800d0506 0xcc363812b022e 0x281c30d81bb135e 0x15b404d8203019e) (w 0x26c1018309017a 0x5fe04d8308817b 0x186c0da80db08b5 0x153c04d8a07028e))))) (q (q (q (q (w 0x80c06780bd02fe 0x2f630f89f88137 0x26e04d861f0039 0xac206dc6670515) (w 0x3d425e82d9087a 0x5fe3338288828f 0xb020d4c1331861 0x6c60b281d9161e)) (q (w 0x191c32285af0d7d 0x143433941b582d2 0x118446d42038806 0xd4e35283be853f) (w 0xdb644282f91105 0x9042fc826b0bb9 0x3462135c3bf091a 0x339c42b437d8aa2))) (q (q (w 0xf621f8c8851106 0x327c08d43d987be 0x91c264441190fa 0xf9c388819c882b) (w 0x109650c80ca833b 0x2ec21ec9f30375 0x12e630d80128177 0x100a25dc4610235)) (q (w 0x16c40d744bd92be 0x14663998bfe835f 0x16be3f4867510ed 0x1fdc44280f515e5) (w 0x7341ff45b191c6 0xd7c14243ff82be 0x14840bb850d135a 0x14ec185833b19ce)))) (q (q (q (w 0x1ad428681771a96 0x2cb40dd8669077e 0x36dc142435f8806 0x11842234521850e) (w 0x14062808a048baf 0x106a2f0c63f1651 0xcd21f7c3ef083a 0x17dc203433586c6)) (q (w 0x17e61fa8516880f 0x2dc05d838b11d1 0x19ce67d88b88c7f 0xbd2214c4290f49) (w 0x14ca33ec38f0886 0x1c2c1c082851706 0x6ec1ee89b9135e 0xc540b58a2505d2))) (q (q (w 0x52c68386df062e 0x8242d9416b82da 0x1ba433fc1071836 0x28f46b7416b82d6) (w 0x13c40a5852b020e 0x15240b581d30a8e 0x187400e8185031a 0x8dc2f58b0682d7)) (q (w 0x33342f084f0846f 0x177c1fa8cd48bc3 0x289417f86c7037e 0x15841948590837f) (w 0x3a461842ff8726 0x142c0df857d05fe 0x27c11b822f0bc2 0x306c3ac82c90472)))))) (q (q (q (q (q (w 0x1d40e98215020e 0x27a466641bf80d2 0x1d40df814f02a2 0x74c2a389730b6e) (w 0xb020dfc16b142e 0x33240218275024e 0x28fa021c6a30592 0x8be29986df0702)) (q (w 0x8de0758107142a 0x1b7c51f85f91371 0xb040d88255095e 0x25c11b41b185d2) (w 0x168c2848c30846f 0x145c2c684af0b96 0x10a13ac3f5081a 0xbfe69280438a7e))) (q (q (w 0x22f2194c0431355 0xbfc19482750086 0x1ccc10681b30362 0x1bc03a823700d2) (w 0x182a021c61d0006 0x8dc0218ca90612 0x1874001806f00ea 0xc0b581bf0342)) (q (w 0x1c0a021c0390c3a 0x2f3c19882a116ca 0x119c2cb873c82d7 0x280c49d86c10fb2) (w 0xc0436386c90d96 0x2c40b58689095e 0x320c2d9812b0592 0x140400e8075020e)))) (q (q (q (w 0x5ae30e80030c3a 0x4aa0d8c69707cd 0x4d461841bf846e 0x9d44a187d484eb) (w 0xe6409c86d10356 0x18ec65481bb077e 0x8dc03481610a7e 0x8e430e800300de)) (q (w 0x34ac1eb890284eb 0xa864ef88bd1582 0x182c4dc85f70d41 0xa8217fc2371352) (w 0x8e417f825504ea 0xc00e82370582 0x5ac10681d30c3a 0x9d6034806f0086))) (q (q (w 0x28547088b791351 0x81403782c31836 0x1ba40218275042a 0x34ac057847684eb) (w 0x2be2a3859b0ba6 0x307c4d580a31419 0x2bc11b85cd147a 0x333411b40af8592)) (q (w 0x150c0578cad0586 0x8240c2806f0a92 0x9d40c58003040e 0x52a057c04302d6) (w 0x151c4b9867f0b6e 0x5fc4fc418583a6 0x6fc058867f02da 0x6840c681850006))))) (q (q (q (q (w 0x10c057816b0dd2 0x2be09a81a88087 0x5ae01c861d0085 0x4ee09d8b010fe5) (w 0x16c26882e30fe5 0xaa44404185895e 0xfd428e829515aa 0xb2409c818511be)) (q (w 0x28342f9805b0376 0x12bc0b4816702c6 0x119c09d87ce830b 0x6361df86d10277) (w 0x111c0d0c5b51205 0x59c6d3852b064e 0x28340c6816902c6 0x5a40b181670486))) (q (q (w 0x35ec0d04185830a 0x369c2f981bb1276 0x614467861b022e 0x59c0b1852b064e) (w 0x5ac440418582d2 0x10cc05281671882 0x30043f9418d8506 0x220412382d90bba)) (q (w 0x6cc393860d1046 0x28c2c785790592 0xc9c29385bf11fe 0x16e4506889f0656) (w 0x5a41ee8b310506 0x32c1bb816702c6 0xbac44040a3865a 0x16642c384f10366)))) (q (q (q (w 0x7d40c688df0146 0x14ac196832b0a4e 0x6ec09c85f3030a 0x2940b3816302d2) (w 0x28e38382830866 0x233c30d8d7b1b4d 0x17cc0dd893b0146 0x28e0b3816302d2)) (q (w 0x32e0dd893b1af5 0xefc368813b088d 0x90c08b8da70006 0x58c50682830146) (w 0x369a051c16902ce 0x128c30e85f30196 0x59c0b180a310ce 0x14ac2948c4702d2))) (q (q (w 0x14b455586428147 0x4ee1df86d10a56 0x17cc06540a38146 0x5a40b381630276) (w 0x1a9a065cd931206 0x369c06581170bae 0x240c0b4816702c6 0x32e05188ed1b26)) (q (w 0xe2c50641858c36 0x59c0b48da30276 0x32a051c0a302c6 0x28e0c280a30486) (w 0xd22065c461008d 0x110c443413b887a 0x59e22188f282c7 0x20120b4c09916d1))))))))) (q (q (q (q (q (q (q (q (w 0x5a6012816908aa 0x10840c2c40f0945 0x5a406b80990a12 0x63420f8184831b) (w 0x35e0b480d70132 0x3c08a812f0ac9 0x9641808a5f01be 0x27d436886790e32)) (q (w 0x2c419883670e06 0x118c502803907d6 0x264069821f18ae 0x45623e800e81bf) (w 0x281401c80df0ec2 0x34c4df809901a6 0x36206fc0d70132 0x115c06f8099004a))) (q (q (w 0x5746d1813a81b3 0xc5c058815b02b2 0x31406b809907d6 0x37c06c80c90006) (w 0x18fc16b88628193 0x28c19740498092 0x36605189c481af 0x27fa06fc0a30ab1)) (q (w 0x28c35841698146 0x1e0518006830b 0x139a0c6c0a309a9 0x28c56641a18146) (w 0x81e0518c1c837f 0x322a10fc0a3138d 0x28c34e42378146 0xa560518d6c84eb)))) (q (q (q (w 0x2faa150c0a313bd 0x28c39742a98146 0xbae051857285af 0x1842082c0a30209) (w 0x28c29b42ff8146 0xc9e0518d6e8613 0x15ba128c0a304a1 0x28c1da43298146)) (q (w 0xcb605183fc8657 0x71a033c0a300cd 0x3b4055864d05a6 0x5d420a824701e2) (w 0x2dc14440a382de 0x4d4230889881db 0x92c05b87c101e3 0x2d9c30d889108ea))) (q (q (w 0x71e187830b07ce 0x2752129c2530609 0xaf615e830f0622 0x2244187830b0361) (w 0x10f4078824a85a7 0x2dc3e0830b061e 0x3c608b889105a6 0x124c33d42bd857a)) (q (w 0xaf443981d309e2 0x71c07885630506 0x5dc25e853a81e3 0xc4418580f1107a) (w 0x16d2078c1c71142 0x19a413042bd9762 0xc3418581bb0806 0x22940e388a10622))))) (q (q (q (q (w 0x152c25440f181e2 0x19a43804261899e 0x22a4188830b0376 0x3c60e388a101e2) (w 0x71e07884a310b1 0xb4e078861f10b1 0x3c6078861d10b1 0x19a412586231245)) (q (w 0xf9c20d81bb16ce 0x3c445082d31122 0x71c18783110616 0x2964086814a81e3) (w 0x103a0e3c1890a8e 0x17ec2e042d38cc2 0x4aa185c62b0c52 0xc3e06a830d80c6))) (q (q (w 0x98a188c4a11665 0x28f4175432f961e 0xd260e98355166e 0x16721aac4a10c8d) (w 0x19f4436436781aa 0x3c41ec43b58886 0x140978cb087b3 0x32621fec0cd01f6)) (q (w 0x221a206c11b096e 0x230a20fc91d14ce 0x17c32644218886 0x221a21ec0f100c2) (w 0x8040d982a7057e 0x2241348957087a 0xa2414281e50472 0x2404416886d036e)))) (q (q (q (w 0x6ec4d784210886 0x1a8c16484031396 0x125c338865c84d3 0x154c4b442a781e2) (w 0x7e00f8b1a887b 0xc0a22ac5030501 0x1ec1824457825a 0x100c377838106e6)) (q (w 0x36a203dc3bf0da2 0x25241408357008a 0xfd4232845f06f2 0xf54214428181e2) (w 0x7c19643578c96 0x1c14a8cca865b 0x133c2bf88f286f3 0x10ec0fe4429895e))) (q (q (w 0x1a8a21dc039092a 0x30c21c44758b9e 0x12a425784ba8927 0x23cc46a840b0212) (w 0x42425484cf022e 0xb4435144958816 0x125426ac91d0977 0x380408d4495910e)) (q (w 0x14e4592828e89cf 0x12b424a800d000a 0x1c52278c1090816 0x14e4278828f0486) (w 0x102c24a800d000a 0x1ce42ad440b8212 0x23cc2668258892b 0x1fe404a891c89e3)))))) (q (q (q (q (q (w 0x12bc27884d101d2 0xcc38c88870952 0x2bc205809f0212 0x61412c88f2812b) (w 0x16434f418588ba 0x61422d833106e6 0x12b42548377095e 0x424461800d159e)) (q (w 0xcc1f387190de2 0x140068c2b012a 0x281c01c4095813e 0x116e4ad85ce830b) (w 0x2ac22d82d11239 0x8e40c28915110e 0x8b4002800d1856 0x25604f8109012a))) (q (q (w 0xf222dc109140d 0x11f43d7403d8212 0xf401c8a1100d6 0x254002800d1856) (w 0x14063878038807b 0x32a401982690d8e 0xf412d81090c36 0x1832293c095013e)) (q (w 0x96c12a840b0dd2 0x4dc2784529812a 0x1c7c4e5843b0266 0x6cc0e983e70806) (w 0x32a459484af0a52 0x254084809f007a 0x7340b540958a4e 0x102c08481f5058e)))) (q (q (q (w 0xb5c700443b812a 0xef419883450496 0x3425684ab07d6 0xd165b388d50212) (w 0xe4421d803d0871 0x137a1a2c109068a 0x37f2214c42d0852 0x1d7c2c482d9091a)) (q (w 0x177c3fc83ab123a 0x142c15480d702d2 0x102c443827d0dfa 0x42424e840507d6) (w 0x18bc48e42a9801a 0x1fe402684db0af2 0x5bc0ba80a3188a 0x262453685df03be))) (q (q (w 0x9ac4e58b2d06fe 0x2ac20183dd0bba 0xaa448a8ced082a 0xfac24e83c100b2) (w 0x91c480882d0106 0x3c401c840b110e 0x13447008624809b 0x15343fc85f10a9e)) (q (w 0x5b4051858d0c86 0x2ac53685790592 0x221c67682470852 0x2404416886d068a) (w 0x24541bb80390e3e 0x1da428d861b11aa 0x100c59689cb0066 0xeec02c840b045a))))) (q (q (q (q (w 0x5be0788109095a 0x5ba135c25b0925 0x34401c416f8c3a 0x243c286811919da) (w 0x102c084822d122a 0x12b41bb826b0c3a 0x247208cc109045a 0x2b64103818d1896)) (q (w 0x42400684a902de 0x24720b7c3e7110e 0x15e42c6862f0c92 0x177425585f506ee) (w 0x2cb40b783eb009a 0x2ac30d84030592 0x91c084891519da 0x13601c840b110e))) (q (q (w 0xe44116834b0551 0x91c084804d17ea 0x116a026c40b110e 0xb24367816f8132) (w 0x2842135c09f162e 0x266135809900d6 0xe40268441121d 0x314a026c09902de)) (q (w 0xd4c4c4426b80b2 0xb6601c89150553 0x9f402686010ac5 0x5bc01c847f05b2) (w 0x9ac2058099110e 0x1340358c52809b 0x247204cc119009b 0x424026895b076e)))) (q (q (q (w 0x28c01f8a6c8233 0x21b412381190ff2 0x6ec4e589af0132 0x20b401c8ced0806) (w 0x8b448a840b1202 0x3c44438109009a 0x286c0b680da807f 0x8b450380750162)) (q (w 0x91c01f8109009a 0x21b2026c40b110e 0x42401f804d01a2 0xfc08482b6807f) (w 0x254160403d807a 0x251201fc6e90212 0x2452026c12f0262 0x4c461840958a1a))) (q (q (w 0x1b1c3a787f9025e 0xfc443803d0066 0xfe50380ae807b 0xcc3d78a770071) (w 0xfe05f803f0266 0xf4479897b09cd 0x26609a812d0c3e 0x23ca051c61d0181)) (q (w 0x3ec01e897b026a 0x72c08b40af807e 0xe9444380eb0b9e 0x235401f80fb000a) (w 0x23ca01fc09910da 0x2bc01f843309ce 0x1b1c50f403f826a 0x4bc01440998066))))))) (q (q (q (q (q (q (w 0x3ec5038039015f 0x8544c240bf8132 0x1ebc52f83050072 0xa243fc816d025e) (w 0xcc36380b10e9e 0x33443683bf0d6a 0x13446140bf817e 0x30da026c099017e)) (q (w 0x11c41e382db05be 0x46c33886a308d6 0x1dc09787f912f6 0xfc3ea80051186) (w 0x33c083812b007a 0x134443809b0072 0x2fe03580288133 0x41c09588f30132))) (q (q (w 0x221c04d8039019e 0xbbc4bd4099809a 0x3464b2811b123a 0x221c01e88e504b6) (w 0x26426688f3009a 0x14e406840db807e 0x133406d82f50176 0x14479809911aa)) (q (w 0xfc01e88e5001a 0x3b201ec04d110e 0x41c15b409982ee 0x2352068c04d110e) (w 0xe3c01c82f50136 0x2a4443681370052 0x3400280d10472 0xf40268887007e)))) (q (q (q (w 0xfe0788800807b 0x196a026c0f10cb1 0x3c435540d181e2 0x46607886dc81b7) (w 0x19320b7c0f10635 0x3c4328426b81e2 0xb66078877a856f 0x130216dc0f10985)) (q (w 0x3c42cf42df81e2 0x3e607880f885df 0x12fa18dc0f10c09 0x3c41ad434581e2) (w 0xd6e07884968697 0x5fa00ac0f10029 0x3c64368039036e 0x2f0a0bfc3af0651))) (q (q (w 0xccc46541b79b4a 0x10e04d80428653 0x39a0afc15f0329 0x2fd469640e7898e) (w 0xe20cacbb302a2 0x1740fe43339436 0x12f468c437f8436 0xf9c2ea8192874b)) (q (w 0x64e05b83b9071e 0xbaa032c0650201 0x69e1088235034e 0x69c108813709e9) (w 0x62403789731922 0xda40184235800a 0x2cbc095403186e2 0x1bc19183250062))))) (q (q (q (q (w 0x1041a840318312 0x32440d381610062 0x8d430f861d00ca 0x6240378973000a) (w 0x2b42c085b48063 0x4d401840418782 0x84c11a861d0082 0x10400f806f0312)) (q (w 0x158c64881a70426 0x1411a84a30c3a 0x7e0c4806f12e6 0x16d2018c4cf1635) (w 0x142421285811782 0x7c30f861d0426 0x8d4251818900de 0x13442c181208083))) (q (q (w 0x8d400f80310082 0x25cc6488005034e 0x6240378211042a 0xe14601401f81a6) (w 0x29c11f826c8083 0x5bc34082cb0c06 0x29e0be868d056e 0x9ac059812d0fa9)) (q (w 0x221c2e782cb0caa 0xaba059c82d1202 0x1952025c2ad0096 0xe440ca417d84d6) (w 0x6442a6421395ae 0x8d657b828a8323 0xacc0dd80eb135e 0x8fe12381b302da)))) (q (q (q (w 0x286c10885c50b09 0xc4c18e81910a9a 0x5340a8823f062a 0x6464e089f90486) (w 0x26a42fb82d11901 0x16142c6854f1346 0x31ca11fc151062a 0x34c2136c6d900ea)) (q (w 0x8142a6826d047e 0xc4c0a881910412 0x646141814d1382 0x6440edcbe903b5) (w 0x6460a6831502a2 0x644104c61d10b5 0x15320c8c243029a 0x74c4d1818f0ad6))) (q (q (w 0x7d40218242831f 0x5840c7816503ae 0xc7418983150c3a 0x63e0c88151029a) (w 0x170a11fc1f50085 0x1a1c3a8816d0522 0x163436c821d0066 0xe406f85851346)) (q (w 0x90c270899b047e 0xc8418981510366 0x18740a68191062a 0xf840a640df831e) (w 0x2dc4453418f8322 0xc5450184790c66 0x8fe09a87c28323 0x26944dc83f5080e)))))) (q (q (q (q (q (w 0x9b64fc89a90c36 0x26fc25a819107b9 0x26941fa85f704da 0x26a44dc81510c36) (w 0x18740a6818f0486 0x5410140df81be 0x63e2e488aa802b 0x7b4343854f0b7a)) (q (w 0x75c6f48203074a 0x5dc0a681b30dbe 0xe406f86d313f2 0x17f40ef82a68323) (w 0x50425a84350c72 0x1ee401987770d8a 0x26e409b89bf0266 0x30fc51f80e5144a))) (q (q (w 0x26a406e868700b2 0xe40bb83171346 0xc540a885850b1a 0xe410e868684db) (w 0x9b436c803902ee 0x1b4c0d989f90322 0x53418a81db01be 0x1ac3ce419182a2)) (q (w 0x30fc02c81fd0436 0x9b601c84031396 0x8740b786f307d1 0x25241bf81fd0736) (w 0x2f144e5845f08ca 0x26e44d28403066e 0x1b1427f8a25017a 0x5be1418315062e)))) (q (q (q (w 0x5bc0fec24d137d 0x76c0c8826d147e 0x1b4c01c8151062a 0x5be0d9814d01be) (w 0x3ac09b8da10a39 0x6c4058812b025e 0x26e44d2833707ea 0x1640728a25017a)) (q (w 0xa0c1368a3f02de 0x5440d981db0322 0xe40a68315062e 0x3720b7c0df0da6) (w 0x5bc25189f90366 0x64601c80df0da6 0x2e541e9854f031d 0x63c08b89a4831f))) (q (q (w 0x100c4af8137137e 0x37a40f6819101ca 0x128c4fc803903ae 0x37c369816f029a) (w 0xfdc17b418f875a 0x289402689b90172 0xc5c0a0805f00c2 0x4dc07240b9862a)) (q (w 0x1cd435282010323 0x2e437b41b182ee 0x45c4d283370e8a 0xeb40c781b10ada) (w 0xc540ed84a313f2 0x1b4c01c816f02a2 0x3740d9814d01be 0x5bc25189f916ce))))) (q (q (q (q (w 0x6cc06f86d30072 0x7ec36c40b987ce 0x6c618a81511346 0x137411c82bb0469) (w 0x10d40dd85f5135e 0xd4c0d889a9096a 0x28944dc80dd00b2 0x16142c680b9137e)) (q (w 0x5dc18b81b3031e 0xc540ed84a313f2 0x1b4c0b78151029a 0x53427d803901be) (w 0x5be27d814c8173 0x57e0ec815f1435 0x1f0c1ea81330f39 0x2d9c19b814d0a0a))) (q (q (w 0x37c369816f07ce 0x63c126885a831f 0x53406f8117134a 0xcdc27e823e831f) (w 0x2d9c4fc8117134a 0x1b4c0b7814d07ce 0x63c44d84a301be 0xecc22a418f829a)) (q (w 0xfd436d8131137e 0x187c4d284eb178a 0x1ee20d8c3e70e22 0x5ec09680d106b6) (w 0x4c44df8af70516 0x11407b80f50db6 0x27e4159824701d6 0x229c0e989c10362)))) (q (q (q (w 0x6ec59689af1532 0x5040d9818f0806 0x37c369816f0d8a 0x53405c89b900b2) (w 0x3fc07086da808b 0x27040d9876b01d6 0x38618a8317144a 0x532022c14d008a)) (q (w 0x1c841f340e181c2 0x26c4d240f5866e 0x37c369838101ea 0x151c36f804502de) (w 0x3844dc80b9029a 0x4bc1ea879c808b 0x1144e084eb0db6 0x3844dc816f0366))) (q (q (w 0x4c436d40b9829a 0x226c02289c109d6 0x53407089b90172 0x2e600680458366) (w 0x91206fc5310bb5 0x6840da40f79b66 0x12bc000418f85e2 0x1ff401587f88003)) (q (w 0x6860b6828a8057 0x21f20d8c2db02ad 0x72a0edc8f10552 0x2a401c41ed8b06) (w 0x33c20084ca8153 0x8c61188038846b 0x1fb4474841311b5 0x7360e68038847f)))))))) (q (q (q (q (q (q (q (w 0xe2122c3470071 0x408d426d966e 0xa2e1a480388003 0xe204ec0b70139) (w 0x259444542919696 0x32da153c87b19d6 0x8ac1ff42a9978a 0xab61fa83b08457)) (q (w 0x148201ac3f50069 0xbfc58d42af9baa 0x21f467586cc856f 0x264449e86248577) (w 0x172c2e382150a9e 0x2d0431242f18bee 0x1df4368893b1322 0xbc42c686350efe))) (q (q (w 0xc2a178c5f705a2 0x236c14f8ba106c6 0x118425c42f79032 0xd261fa8a20868f) (w 0xaba1a8c1691635 0xd4e16682cb044e 0x84a0b4c1690425 0x2fbc16b4363895e)) (q (w 0xda62bf887c85af 0xd121a9c3530601 0xf1c1e6811908d2 0x15743a685cc868b) (w 0x256c20280d7043e 0x37bc26441038206 0x81c0df80eb06ee 0x40a0dfc3eb0386)))) (q (q (q (w 0x7ec416410389ae 0x14c46d41fb8286 0x236c6ca853280a7 0xc2210fc8f1040f) (w 0x108c0c786450792 0xbcc30f8599064a 0x34020c7c4db18b2 0xf62056c0ad0556)) (q (w 0x79467484690bf6 0x21fc4038887008e 0xd4a179c0330ed2 0x21a412381e50886) (w 0x1b1c48788f9104a 0xd4e0dd89af0066 0x2594234846f05dd 0xbbe0198777096a))) (q (q (w 0xdc60de85950aed 0x6f60de81e10aed 0x155410181c90ae9 0x5b42e58d190b1a) (w 0x7d4442887f1786 0x5fa0e4c30904ce 0x70c12e417f89ae 0x1fd43ed87f10a1a)) (q (w 0xe8c21841e18fee 0x99e06d874a84bb 0xe8c1b0899508d2 0xc7c24543098236) (w 0x1c4425b8444863f 0x1d9417e436187ce 0xdac2da42fd8cba 0x2b6056824c86d7))))) (q (q (q (q (w 0xdae2d2836b133d 0x15fa0e0c1c10071 0x36f401c436386c6 0xe6e62f8756870b) (w 0x2cf20b4cb9102d1 0x16940b443a588c2 0xe0407a41698722 0x1c0403681988757)) (q (w 0x1b61de83c10662 0x24620ccc2270609 0x2f6c32043af8976 0x177c2fa83eb105e) (w 0x10dc41a43b18bb6 0x5260a281491052 0x1b21d9c1930f7d 0xe441b18719124e))) (q (q (w 0x90416a80aa80db 0x22fc40d8b088157 0x17dc17742d59186 0x21ec15d888a85df) (w 0x79e0d481e68577 0x12cc25883df05d9 0x22dc461850d0aa2 0x6ec33488bf1176)) (q (w 0x24740a387f885db 0x1c441e98ae71932 0x1ddc1df848d07ce 0x11418c41478066) (w 0xe2a18cc00d0012 0xd5c33943b799ee 0x36cc22943578c96 0x64a1ddc88b0fc6)))) (q (q (q (w 0x91c1d8419388ce 0x4c4b083b28793 0x6060c080388767 0xe20e9c1d30071) (w 0x1cc01c41898312 0x1be037803880e7 0xe203bc1f500ed 0x84401c420d841a)) (q (w 0x75e0fa81d68423 0xe20c5c18b0071 0x1d401c406980d2 0x816102803880eb) (w 0x1e521eccb3b0071 0x30cc01c43e183ea 0xfae5e7803887d3 0x2ee21fbc42b0071))) (q (q (w 0xf1401c43ff83ea 0x10066498038878b 0xe2203cc910071 0x333401c440b970a) (w 0x10564b980388827 0xe20d1c1a30071 0x351401c44239a76 0x10a666d8038884b)) (q (w 0xe2215c5d10071 0x361401c41b7836e 0x10d60fa86088863 0xe213ec1f504f9) (w 0x7d46c34437975e 0x7a60fa81e88877 0xe2220c1f51a5d 0x7d421c444598c2)))))) (q (q (q (q (q (w 0x114e0fa8bca8873 0xe222ac4e30071 0x2d2401c42eb85d6 0x117e3ac803888b7) (w 0xe2232c1f5182d 0x30c01c401d803a 0x11ae2d680388187 0xe219cc1f50671)) (q (w 0x16ac01c417182e2 0x946128803888e3 0xe223cc5230071 0xcac01c448b8a2a) (w 0x124e0fa84e88657 0xe224bc1f50c31 0x40401c449d980a 0x14602880388203))) (q (q (w 0xe2256c59b0071 0x11ec01c447788ee 0x126624c803888f7 0xe21f9c3f30071) (w 0x8ac01c449f893e 0x12c62db80388457 0xe2259ca050071 0x10c01c409b8136)) (q (w 0x12e65e180388087 0xff20e3c1c70071 0x7d407843fd83ea 0x69e0d3803881e3) (w 0xe20afc15f0071 0x7c01c406580ca 0x7d66e88038803f 0xe201bc0370071)))) (q (q (q (w 0x63c01c41c98392 0x2e600480b88073 0x8420c7c2f310f9 0xa140b6817700ea) (w 0x7941a986b5042a 0xbce1238283077e 0x844017812f1bbd 0x12f63638305042a)) (q (w 0x8420c7c2f3031d 0x310c0f2816d042a 0x30c2179c3bf0d6a 0xa0c13482f300d2) (w 0x63e28c818f0142 0xf946d981330f35 0x45c036800285e7 0x18ac4a5825880db))) (q (q (w 0x4bc0998c9f1b66 0xf943cd806d10fa 0x1544141887d031e 0xdba036c8871106) (w 0x12ca25fc2830196 0x12fc01e8475097a 0x13060c780750066 0x89c11182cb05f9)) (q (w 0xcc0f286a30ed2 0x23cc17ec92d044f 0x18b4260881d11d6 0x11d2036c06d031e) (w 0x13062218029025e 0x63c25f406d80da 0x207447582fc897f 0x18b40c784bf10fa))))) (q (q (q (q (w 0xcc25e8474831f 0xf436c806f11e6 0x9a20c7c18f05fb 0x1b60c7806d0506) (w 0x1b20c7c36b07d5 0x1184241406d8a32 0x12fe25d88f6897b 0x614105802f07d5)) (q (w 0x8440b682890162 0x85435a85830bc6 0x1b40f283bf0d46 0x2c0a017c075078a) (w 0x310c19887290a26 0x19a416583c30cba 0x1ac10b82190d6a 0x7941df81bb0d46))) (q (q (w 0x244c23e81770f66 0x82e44588351212 0x130e351812f0b05 0x82c25d847d0f36) (w 0xbe036856d005e 0x894105c12f0f35 0x1c642c183450dfe 0x21dc0f280330d46)) (q (w 0xd16403887f1116 0x1a8c2c1812f1a35 0xd1425d806d005e 0x1eca017c06d005e) (w 0x12fc43e4345825e 0xbe036802f097f 0x8a4036c1370f35 0x1b1c1298887098f)))) (q (q (q (w 0x132e017803303ca 0x9c66d584e504e1 0x8a4266c1370f21 0x7943a782710ff2) (w 0xcc36384cb005e 0x132e01986c704a6 0x1a8c26ec1310b05 0xbe265802f09bf)) (q (w 0xa2405b81330f7d 0x8a4108879b02da 0xefc35a81e5042a 0x149428f85da8997) (w 0x8a4034879a89c3 0x652265c1e50996 0x6561c88ad709b2 0x13660128b4d0b39))) (q (q (w 0x21ec1fa850f07cd 0xb340b9865c89c7 0xd6c35189dd1886 0xefc35a80330d8e) (w 0x91c0dd813909c2 0x13962c186a282e7 0xba273c12f1861 0x132c00144e98c36)) (q (w 0x13a6443828309d2 0xb2c0cd8143055d 0x1a8c0f28c43059a 0x4e427083bf0d6a) (w 0x2bca0cdc2470376 0x2dc0c287b501d6 0x66c27442af8162 0xa274c02f0a5e))))))) (q (q (w 0x54c6d643a5874a 0x13434786990a42 0x169430d83a482a7 0x84c43b43a58506) (w 0x12bc25a83d510f6 0x4bc3cd812d01ee 0x39c3f140f790fa 0x222c2fb80f70b06)) (w 0x39e017887d074a 0xf789d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979337304),(1,14362787926),(3,98967590600839),(5,963884132261617799),(7,80274013601808),(9,14362820694),(10,20605366676720917908702815054700265506),(13,10847144921538958262311),(14,12214255662),(15,1058469619772219438),(16,68726725247035),(17,4381532852081048213366829793575056),(18,13892771975),(20,16107307055),(21,1135039057962623004),(23,129208052826167),(24,9335137998014946959541),(25,413),(26,4612203982418153529373),(27,9335137998015349202990),(28,2821372338700196846587994613422273008491192366),(30,16107331696),(31,264949393471234821048244518918),(32,13355924648407215857675),(33,8523238035251232923694),(34,11476811910),(35,925784),(36,623989487689330232623090040919),(37,1414163272303001611),(38,1823976541990764550),(39,856730678146176996341057290266),(40,71031550081317865027158062),(41,70730425570698803507068954),(42,684626315781464088),(45,68727195009084),(50,1085458779393286190),(51,3793263735438554786575352534868118),(52,9731956782),(54,123707540848656),(55,9597673518),(57,113809051148334),(58,13892706350),(59,927820697673187375),(60,68727060520977),(61,481935193209880593),(62,8389091376),(64,8892091831589153112200),(66,1135020363647705166),(70,282280555386464868729455443995),(74,8855491060922825105507),(75,347),(76,11437445244293988343833),(77,14429937710),(78,3800425643785434095641),(80,1080987069697179706),(81,131953677353057),(82,126458199982195),(83,38091501563654387629563847918265568835384834605062),(84,132502560841774),(85,4612203991212367454255),(86,5132046387553455102179399569621089),(87,16107413551),(89,39880612679050762345827399152898752518),(92,1597611),(93,517963990832963606),(94,118207298977846),(95,131955288039471),(96,1080990366688133217),(97,1080966727187955758),(100,14161666199),(101,7584096343),(104,1841990940500246534),(107,116561924391106),(108,1139534415615557826),(109,1824012830304206920),(110,463901001343385614),(111,111829918476949987696984103),(112,120408000053382),(113,9298240005718076661856),(114,7600716163087761530895),(115,72846451610404630095675447),(116,1139534415481421978),(118,1396163716931960857),(120,8855473083357954695190),(122,463918595677175822),(123,71032656881437242395385902),(124,14942272559708702466054),(128,1085458779393343534),(129,344405803003158979153225639470566701424755),(130,8080516178031825715357),(137,9298212941231439978587),(138,80274013601839),(139,1761394),(140,1837523629186318408),(141,6510313560),(144,491568),(146,1135020366264647741),(148,8486322008206566809616),(156,3449203),(157,48384350765078),(160,9798991907),(163,5111761497233135994677617039777871),(164,138554169499683),(165,106663836270726),(166,106664104706182),(167,106664641577094),(168,15234908294),(169,28685426392421414464849088832550473449940445118470),(170,7018293144695921571928420030791706),(171,14905419600110310195234),(172,106663970488454),(173,106664238923910),(174,106664775794822),(175,579425458483194354400245104686),(177,131953878057007),(179,131956428505135),(180,9335137998014544208066),(181,8523359635189950996526),(183,94018043166798),(184,1085460428459401262),(185,2332732149387843675983545589055513),(188,1139534413333717165),(190,247603725516224686323537100806),(191,9335137992516986134643),(192,100616656707630),(193,1135030261601239129),(194,113809789468718),(195,7505070978810781671668024774901776),(196,100616522227758),(197,127005875298350),(198,995415927595483293),(199,9335137998015282405422),(200,8301962654965878349839),(201,63227757518873),(202,9298240006267967594703),(203,7158183480143924740210),(204,21475762217),(205,517970036200497198),(206,2332724721747644911244232848785414),(207,492770742851743850281249112283767907377248),(208,1396207697397170198),(209,833259400894464046),(211,3772981326741597458334482080841774),(212,131956429406361),(213,916151799441246122774821748752),(214,1666451723256750181),(215,16980517037),(216,2535548817784198423388617124937762),(218,76473450412170705508991157),(219,8633913992795328143406),(221,420),(222,13355924648405873598509),(223,60152698801175357777346493382708912175),(224,8634008573885799260206),(227,71032730817071915744944174),(228,270913263256152481050979674803598739927801571538485292),(229,517946946456313882),(230,102815948431406),(231,83572548313112),(233,129205167022126),(234,123154966773807),(235,128654404575279),(236,128655344107691),(237,70730425426523139070091278),(238,1139543211708489904),(240,33069084044885606635750672179012735508936571289628),(242,48),(243,1080987069696450652),(244,9335137998015013797935),(246,76169189527141825707958298),(248,1135030266030596189),(249,50583642456090),(250,129207314800686),(253,1360219032015683619),(254,1035951071879643270),(257,517973337956999210),(258,97318255845422),(259,7018268385895135562577349572223002),(260,15503745078),(261,102265117949968),(262,96768433111086),(263,139102985576473),(264,96768164479022),(271,7018293146509753131294524483231770),(275,37480906774666249402540066),(277,8892366574258851520558),(278,1058466323049865370),(279,7018293141066930287622905515401242),(280,132503030603822),(282,65289927318521654291882118),(283,1058465773025419434),(285,9003029042994028437618),(287,76170591758937146599866416),(289,1892466),(290,8892172917275247042606),(293,1540279456911474758),(294,126456119214177),(295,2312442301262406305528384630046738),(296,72844680538322124657705006),(297,175938840961259),(299,102816485367922),(300,193520556802136),(302,60150082105389812032584132286841421858),(303,100066027593782),(304,9335065931621728469106),(305,819754100241612915),(306,1008923974476660796),(307,1643868845209387080),(308,1080990368232030255),(309,1751918947952836614),(310,842268248410013742),(311,102816753819818),(312,16980385949),(314,121510599155912),(316,139102986379445),(317,1558296054712582170),(318,8670987648569691291695),(319,12765664863547799822362),(320,470969905499484533953110006233995854102534),(325,1058448727105191982),(326,56826413428427738337034390),(327,68312389427989571186147442),(328,1085462629361762350),(329,846779546565034131),(330,842273747646120104),(332,1058466322848080019),(333,132503030833198),(335,1008926169338945623),(336,98967590625448),(339,76170591758969038879596602),(340,539785382701146987553343856719),(341,1139543212312600776),(342,37783212025546253091168285),(343,4198845071191577104741318244286487),(345,517946396431958042),(346,1666400589322141746),(347,626470506330017338329098788979),(349,106394770294026694649397306),(350,132506990723271),(361,1013427578063700083),(362,113647882516871697201291342),(363,69823768112993932202819778),(364,31738103172507353634668578),(365,14942425704640249831496),(367,15052993577442286829597),(370,2515266397298923014271456770277404),(371,102266796474422),(373,810742502202130478),(374,39881505367560437122680748380602941518),(375,37783175118555553999888475),(376,1085436237391265851),(377,837731659608170554),(378,8855256894083166822423),(379,62478259601418881878923705619048701996),(380,517972787932479526),(382,1080987068354396206),(383,626470506330017346576241410163),(385,106394770212927811797917783),(387,842273747042099354),(388,60150082105389812032593164778420797484),(389,7626470771035750198224399838314530),(390,84672462856327),(391,118207835938951),(392,9335115471219240378523),(396,1925315),(397,14942313110800872046621),(399,76473450479738443814740082),(403,98967590600871),(404,6937138747480824195424324179132471),(405,1085466478256726062),(406,9335137998015014060238),(407,9335043393282626437235),(409,1053944578527313966),(410,1612345298024849481),(412,8634062628076712517679),(415,12027664488512367419398),(416,68727194976316),(417,8634062628074497925234),(418,138549002207248),(419,127006076051545),(420,62567150558337984136667162),(421,2332742054721878788405404268511246),(423,139104396075177),(424,76473450479735145682714805),(425,8855473083358156472379),(426,9335115471219240435867),(427,5111721881942952907784005731754071),(429,15052993577442152669209),(431,34760565381073157317124143),(432,3579078221298399395855),(433,12987566294214371975255),(435,118211392782471),(436,12987516736468811440186),(437,1139543212648349895),(438,70730646787462470421659686),(439,12214747222),(440,13356005718149585920045),(441,1504245711217672206),(442,139100771664029),(444,76471457997162163891142791),(446,13208386732862775025702),(447,1360130521329647633),(449,8043708243432174264408),(450,932345739991900206),(452,8389001245),(453,8389550168),(455,3691397142),(457,119860593524939),(458,128656686547147),(459,128657491853515),(460,47832447205401),(461,9298244509318107488398),(462,1630361895557636173),(463,15503638614),(465,199018786078797),(468,68727060791355),(469,3948067152569081389070),(471,138554169442363),(472,7505118023555179703296150748282930),(473,7896044216648980709431),(474,8855256894081488797743),(475,1008923974476734579),(476,950360),(477,9297996768452413235258),(479,432),(482,13893132334),(484,61481926848964032129402066929933836343),(485,7505070978810781986970028349177906),(487,8634112177563386011744),(492,93469830922286),(494,416),(496,1053958323831988271),(499,428),(500,118211392626734),(501,13893156910),(502,1548336),(503,517967839459205205),(504,7261682063565781206096727329161263),(505,84672462856238),(507,873778601589260334),(508,128102769434758),(509,9298001285247925452954),(510,927842139089559599),(511,9335106446426121650223),(512,139104395567150),(513,424),(515,837764649587949614),(517,873795096142823470),(518,8855419053355559485469),(519,963886882650996851),(520,8265123232005696979002),(521,8670987648019868377134),(522,1058448727910498350),(525,63779392733266),(527,1441290435331309680),(528,131955220398127),(529,873798943158419502),(530,828762948696596526),(532,96767157788718),(533,70730646931632093517627438),(535,3959816221),(536,66195846802871445372493870),(538,76473450479738993033240623),(539,1085468126920122414),(540,1053945129088532527),(541,626468389197028833307495809071),(542,13873563895874768879689),(543,517972787932512298),(544,467997858884264295008499187759),(545,925743),(546,106664910053422),(547,7584145496),(548,8080367511959618904086),(549,9298240006267967348906),(550,76170591758937148277653564),(551,106394770266998495654314081),(552,852056),(553,797231153564221487),(554,8670951612624504545326),(555,106394770212926162530476119),(557,1058449279075696686),(559,1058448728715903022),(562,8633923006042299793455),(565,1139539913509019694),(566,1053921485226065969),(568,986391135013363758),(570,131953878859888),(571,76170997447703980284264494),(572,84672664100910),(573,932341891030114350),(574,385041),(575,131951059410991),(576,139104396034253),(577,139104396075096),(578,103367400792108542871592982),(579,117657408553007),(581,113811735633966),(582,3547451),(583,792726998207307791),(584,1139539363686490315),(585,9335137998014610800687),(586,15053047625036465766440),(587,9335137998009510289455),(588,1058448726903808046),(589,139100838174745),(590,1035941725963894830),(591,100616521916462),(593,1499250),(594,139104664068210),(598,9298240006267967332398),(600,127005002620974),(601,113809252466734),(604,8633913992795328397358),(605,1024059),(606,1139543212647260247),(607,138553499009120),(608,16107651119),(609,16912957585),(610,113647513509919434833010742),(611,1013412178323521585),(612,481917599077490714),(613,6862697750010494640174),(614,123705527336976),(617,1139531116543705242),(618,138554572144699),(619,1139543211574403187),(620,981898530703769735),(622,138553566117949),(623,16913277114),(624,203417369485362),(625,65893319875757250496249914),(626,16912957596),(627,131956429406365),(628,8855495603555316195374),(629,50031738830877),(630,702640715096104976),(633,12765628834750780792858),(634,131953543487632),(635,124829228345221518832894039),(636,8634062628076712550547),(638,1540278906014588953),(640,175937632559150),(643,5111736740548413319382673162199174),(648,990912328974688403),(651,481935743771099215),(652,16980517099),(653,15705333875),(654,517964540790104090),(665,12765664862997775466522),(668,873801144060657778),(670,1139543212648358115),(672,554662426383214016270531952776),(674,124808731189362),(677,14161436786),(683,132503030800430),(688,121510666289355),(689,15436898419),(691,134704738500723),(692,128108541313192),(696,2621617),(703,193520556802135),(705,138550948626493),(709,1024029),(713,6936818046562150465651),(718,113809789468807),(720,93469629595694),(723,13873086573691184054388),(727,113262181187662),(728,70730204065627244401082423),(729,846779544618819726),(730,132506990723272),(733,1139543211641512051),(753,113811266027566),(754,1134986278787244048),(755,175935753371761),(756,9335002864184515059827),(757,1139535512979595432),(758,15235178663),(759,1139543209493766259),(767,1139543211977056371),(771,1139540460714754163),(773,70730241085243671794827379),(774,6936818044912748806259),(775,1135026963334570077),(777,1008885487811043375),(778,6899902032168378056819),(779,8080637785666051260531),(784,1103484175300837491),(798,107212048482320),(807,132506990731465),(809,837748151007264784),(810,14315123789751604543522),(811,139104395952301),(814,15089887040847405711394),(815,21475172369),(817,1441275036530638907),(818,1080977172481572918),(819,311),(820,3449191),(821,1008919578443644982),(822,1441275038544396384),(823,1080987069697146934),(824,385065),(826,483357),(827,1139531664017686696),(837,3186983),(840,3187015),(841,925713),(845,111829881547431942942285874),(849,60),(850,3547439),(858,3547447),(860,810742502202212376),(861,26391433527310),(862,1013430876800450760),(864,1711436585595797564),(865,8855473096552094556231),(866,9798991973),(872,3547457),(873,126453636186214),(874,9298244509318107455688),(876,131951194325104),(879,128652659441770),(881,10133889074),(882,108203104115611853010952271),(883,16174129201),(884,189),(886,32438747373585),(888,3514703),(892,481918149437284378),(893,7261672134656105948021375330082895),(896,1612350795918622790),(900,7261682063566961941832633420562511),(904,3514715),(905,8634112156672665083962),(906,15705358563),(907,1859767),(909,2312442300355490579888528234397719),(910,8634112154473641828406),(911,3514721),(913,1008923974476505180),(920,79172152467503),(921,177),(923,113811735658631),(927,1080992567254663265),(928,1139540460647653546),(929,7342856270845887814182767992504394),(935,21475319837),(937,16174678104),(942,78618302996522),(944,13893157009),(949,14698438810),(953,1135039612953878729),(954,1396179110094872614),(988,83572682702872),(995,1139543212648358057),(1006,100065289355292),(1059,819708463797420060),(1060,21475860533),(1170,196819561537571),(1174,1035951067181686880),(1177,1080987066072694873),(1180,15089999657227509891106),(1196,3383611),(1197,1139531116342124698),(1199,3481959),(1200,963872585039945786),(1202,68725987041368),(1207,562982392235900954),(1208,13208765035231608365154),(1213,8855419025868775497821),(1215,113808983547975),(1217,13892698183),(1226,1639378441600868396),(1232,7490080713748104462364),(1233,1139543212648317130),(1234,117657543163990),(1236,138548264091772),(1238,1612345298024587305),(1256,16175136817),(1267,3383607),(1268,120409074057386),(1273,3449175),(1287,14905419600110645796898),(1288,120409073827982),(1290,102814740168794),(1294,9298140877039728304144),(1295,1441283832623792187),(1298,120410617757883),(1301,1035945575462789254),(1305,1035930179346415677),(1309,1612350795918393382),(1310,102816485294234),(1311,113259496652878),(1315,3481969),(1317,1135030266030686301),(1318,129206173802669),(1320,76171219020333935068840108),(1321,127007485706375),(1327,21475221521),(1331,21475860539),(1332,118211392684167),(1341,1008892086827352125),(1342,1080990368231374945),(1344,131949046661206),(1345,25233760344),(1349,76171219020333934464827560),(1351,102816753819802),(1352,873801144329461894),(1355,120960977617083),(1356,109412029908202684592807978),(1362,8486186851289478258712),(1365,2621629),(1381,819734300642910255),(1385,113810661818503),(1387,129207314800775),(1391,132506654679185),(1392,32989308600346),(1397,1008891537675518010),(1398,14430101639),(1400,129207314800782),(1406,13893189767),(1408,21475860509),(1410,1135039612953886923),(1411,1139543212648317098),(1419,120409141239986),(1421,1139543212648267957),(1422,7505387856700126030729720984199195),(1430,3481963),(1432,3416427),(1433,139104060407989),(1446,981886983818403975),(1457,2332724719933924086383570313297926),(1459,3514711),(1479,4381495706021261461097490666356870),(1488,206715166138455),(1496,132506990485703),(1498,120960977617053),(1499,1085496717980950733),(1506,4243215057748501389391),(1520,842273196279382070),(1526,13651153627726985224245),(1530,1058466873409659027),(1533,123159866687693),(1535,139104396075184),(1546,109411734719758510718410799),(1549,103366643761299),(1554,1135011021960085660),(1557,106664641618054),(1560,131956429406352),(1563,594245071879327059109264850984),(1566,1013429775409307794),(1569,1396179110363324454),(1575,1441220604195102737),(1578,139102919409821),(1587,15503843463),(1589,1035947225669755014),(1590,837768498281513018),(1592,927843787484176442),(1601,102814606057614),(1604,986399381686542483),(1606,927827292729384988),(1613,1008892088639234076),(1618,1135033558256984169),(1623,873796744336490630),(1626,1053955572166901857),(1628,981897978128900186),(1647,1657386792527913008),(1649,106664910217367),(1650,9298172442927036965020),(1653,1008923976758140986),(1655,963870386016690230),(1656,684627416702459991),(1657,132503836164269),(1658,123155503587415),(1659,123159664853081),(1660,986394982230483078),(1664,1053962173465329806),(1672,128657693171867),(1676,13208386729564038815782),(1677,1135020365459718241),(1678,927827294809759772),(1681,990912328102002771),(1684,1035907085978312783),(1689,70730646931632093517693062),(1692,13893181575),(1696,1135030265761988697),(1699,100615649910926),(1703,139104395591853),(1705,103366643605651),(1717,124806650757288),(1732,1396179110363324438),(1739,1139545411805782232),(1740,1134990677303369817),(1742,8633913996085943459883),(1743,1008908581313675322),(1744,8265123215512351850589),(1747,1035926881885814886),(1753,837753100084912186),(1765,8892366571509669748870),(1784,8043618171438351753274),(1789,1053921485226065999),(1792,1080987070233444441),(1797,851274341038809102),(1799,7158183480145871061126),(1800,102814740168732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c00b808702a5 0x25646218d890096 0xc040e586c713ce 0x14bc0cd80f68097) (w 0x3de0988087805e 0x12bc43d896109ed 0x2c6c018813505fe 0x186c63686c70006)) (q (w 0xa0c0d7803704a6 0xc604384e9005e 0xd0409a861b12c1 0x3dc01885831116) (w 0x1ae2018c087005e 0x362405b82af056e 0x4d412986c713ce 0x6bc01b861b0006))) (q (q (w 0x12a01bc1310506 0x14bc2b680370b06 0xc40988247005e 0xc618c84e9010e) (w 0x13445da40378982 0x297c1a285828097 0x94c043c30114ce 0x39c01986c70062)) (q (w 0x146401b4031806e 0x125a018c03109be 0x90c0174037826e 0x4240c2402f8062) (w 0x39e26381e48063 0x17f41b883df0361 0x25c410140f78752 0x1d424e81b30786)))) (q (q (q (w 0x6ec33482830142 0x221c44287131106 0xb40af40a1805e 0xf0c15980eb030a) (w 0xa0c03a849d0366 0x1cfc4784153805e 0x6ec09c83c882bf 0x136c0f3866c8363)) (q (w 0xd4c28681b1095e 0xcc363828302be 0x6c601780a102a6 0x22c11182cb02f9) (w 0x794351814302f6 0xefc35a8c431b12 0x6ec09c824709c2 0x22e01986c70332))) (q (q (w 0x5f606583d305d9 0x17ec1e681bd186d 0x5f40f288c3135a 0x2cc433481e7073a) (w 0x176c2ef841907ba 0x4e414183530a1a 0x22a0bec2470376 0x23cc45c81cb8082)) (q (w 0xd4c28685df02fa 0x6ec09c828302be 0x6c412383dd1662 0x57e050802f02a6) (w 0x5f607580ff03d9 0x61419980b10341 0x348a0d0c02f00ea 0x6c62ef8377095e))))) (q (q (q (q (w 0x176c1e980f7118d 0x13841ee8b310a1a 0x6640dd8139048e 0x52453e80330d8e) (w 0x299c48e40f7875e 0x68401986c701ee 0x91c0be83bf0d6a 0x3de050802f02be)) (q (w 0xf3c3a181b10041 0x5f407b80e311ee 0xf7459881bb0272 0x57c0508247005e) (w 0x38e0a980a08043 0x51c0b9812d0fb1 0xebc48988c711d2 0x7c450e40f7805e))) (q (q (w 0x52407b83e50752 0xbc0af802101c6 0x139c0a340f78142 0x38c1d780f71186) (w 0x284017815f0042 0x8407183af033e 0xf7459880a102be 0x221c0738021805e)) (q (w 0x25604a890e8143 0x66a071c74f0fed 0xec409880e30a1a 0x4e401986c7099e) (w 0x91c010802f0376 0x5f40d040f78142 0x28412383bf0d6a 0x1e43d5414781ee)))) (q (q (q (w 0x72c46340799226 0x14342ef83dd1662 0x12ec12381bb0272 0x8409b83af00f2) (w 0x28401780f7028e 0x1e605080f709aa 0x282073c0e7110d 0x4f423640f782a6)) (q (w 0xcc36383050b62 0x10419f413d805e 0x111c045817b06ba 0x1954348837d0e02) (w 0x13841ee8b310cd2 0x177c01986c70332 0x91c0dd81390a1a 0x2042045c2cd0596))) (q (q (w 0x51e0a288191532 0x10cc34d87090795 0xd4c0a386a30116 0x6ec09c86690506) (w 0x91c01783dd1662 0x1e405080f7027a 0x5ec05940218042 0xc0414280411b12)) (q (w 0x230c04a81bd135a 0x84487891503ca 0xefc35a80330d8e 0xf7459881bb0cd2) (w 0x3dc0508247005e 0xfc42a888868043 0x6ec33482831106 0x2452020c021005e)))))) (q (q (q (q (q (w 0x5dc62140798886 0x1ad4141804106a6 0xe7a010c021077e 0x221c01082830996) (w 0x22e297819a8083 0x7ea010c0210082 0x58c0104041828a 0x110c05787f88143)) (q (w 0x256a059c6a3059e 0x2cc05040f7881e 0xbcc02340218042 0x11e073888710fa) (w 0x1e9c3c98551044d 0x2860f282290f56 0x2ce010828306dd 0x32c050812f0cd9))) (q (q (w 0x8402380330d8e 0x45a059c62d0166 0x107416c40cb8042 0x2e841dc80e78742) (w 0x32c0018e010afe 0x79418081df0596 0x2cc416890f11e6 0x1c6436380470506)) (q (w 0x8412180330ed2 0x242465282268167 0x107c0a4802114ce 0x11c01780330d8e) (w 0x8412180b30197 0x11d209ec1310167 0x18b409e81370142 0x8405980470486)))) (q (q (q (w 0x13f4345801a8043 0x1f64001865501da 0x2424096861b0332 0xb342c1841f106a) (w 0x1ad45b382d10596 0xefc1f386a30d8e 0xa0c065852f0066 0x6e26080470042)) (q (w 0x197c32e83db0231 0xa14099823d0f36 0x5b46d9846908de 0x8540ef84b90ea6) (w 0x79435186c70d6a 0x6c0d78033077e 0x21f443f8807005e 0xf4418d84f28043))) (q (q (w 0x21dc0bf887b01e6 0x2d413581d90bc6 0x55c09a87bf0766 0x1e6c11282e50caa) (w 0xa24124823d026e 0x77c25c816d050a 0x1a8c35a8711042a 0x18b41df83e703ca)) (q (w 0x21fc403801b035e 0x86010802f110a 0x7940b682150971 0x1ad40d7802f050a) (w 0x6c0108247077e 0x12e40db8dca8043 0x6bc01781e5042a 0xa0c00d80210486))))) (q (q (q (q (w 0xb940bb87748043 0x11e403887f1106 0x11c621812f0251 0x1a8c23e862d0506) (w 0x86410b83bf0d6a 0x11e088802103ca 0x1dac08184d301ed 0xa0c30d800305ee)) (q (w 0x3152050c52f0b72 0xc17b84d7072a 0x3ac07c80a10c36 0x5d40fb81570566) (w 0x91c62184e10286 0x11c297820b0596 0x1da423e85b90506 0x4e41df86b50066))) (q (q (w 0x79410c82170376 0x6c35182c90042 0x80a023c02f0a36 0x6416f803f0612) (w 0x22411e865d0aa6 0x1c4c3f183f106da 0xa14403887f110a 0x28cc0bb8c430512)) (q (w 0x6c2dc802f0506 0x19a41df86b50d46 0x85c1ee8b310376 0x1d4a017c1e50432) (w 0x11c336802f068e 0x6c01986c70c5a 0x6e01081e5042a 0xbe000846106dd)))) (q (q (q (w 0x4bc3d240478506 0x6c010847d008e 0x2262308000808f 0x6c023802f0cd9) (w 0x6e14180330d8e 0x9c4266402f80da 0x1b1c23e802f0e9e 0x6e010801b0066)) (q (w 0xee2010c4dd0601 0x4b46d98d9f0c62 0xcc36383010b06 0x8443e801b1116) (w 0x8600d80330d8e 0xa2416e82190e35 0x1b1c18081e5050a 0xbe1df86b50066))) (q (q (w 0x169c22880e70235 0x160c165812d1b32 0x23dc4898301059a 0xcc3b486c7106a) (w 0x1b1c53380210036 0x137a023c0210066 0xfaa023c0470036 0x22c121406d8662)) (q (w 0x21a023c0470042 0x11c00d80330d8e 0x24e424a401b8042 0x109413c81a68043) (w 0x191425986210312 0x1d408e811f01f6 0x25c2994047830a 0x3041e088db06ee))))))) (q (q (q (q (q (q (w 0x4c02381f5169a 0x1d42b1846b0c3e 0x74245818501d6 0x12d41d440478036) (w 0x21b4431887110c2 0x69a043c01b10ae 0x6241c2840709ea 0x1d409780fb0966)) (q (w 0x304226408b830a 0x6140458583169a 0x11c0ca80870916 0x1b429a40478ac6) (w 0x21b4434871d0aa2 0x11c0dd86690036 0x24b44c1853480db 0x30447988ef079e))) (q (q (w 0x19a403a806d0382 0x72023c0470376 0x11c036c01b0946 0x21e00d801c808f) (w 0x14ca023c0470c3a 0x4e41f38711163a 0xfd41ee8b310376 0x108c01883f68117)) (q (w 0x1e6a018c3c500ea 0x28644380978d26 0xddc299874f0fd9 0x1c4430f80130782) (w 0xc41df83e70da2 0x6140758131003e 0x11c24581370142 0x21c251808700ea)))) (q (q (q (w 0x10ac30f8086808f 0x11c04381c10062 0xaf2023c0870c3a 0xf0c1bb85750b1a) (w 0x63c02340b38782 0xf042408396816b 0x11c05a81c10062 0x21f205ac075010e)) (q (w 0xd43f740cb854e 0x3ec12688f711b6 0x4c24581850966 0x21c05a81f50196) (w 0x25bc1a488e8806b 0x85409681b319ee 0x6241c28b4d0b42 0x1d400980cb006a))) (q (q (w 0x61405a81f501d6 0x21c30f80870916 0xe3430f8506806b 0xd400f83c107d6) (w 0x21c245818503ea 0x2d41cd80b500ea 0x21c2518075008e 0x21b201ac0870c3a)) (q (w 0x11e01a801b0886 0x34c186812f1699 0x1674057810e810f 0x59c060800501a6) (w 0x11c01a856304fa 0x5bc2f386d8815f 0x2d601986c7075a 0x2d4065c4430079))))) (q (q (q (q (w 0x30f42ce40b5806a 0x11c05a800501a6 0x2bc01a856304fa 0x10fa057c0470946) (w 0x23c438081c312fe 0x21f447988ef079e 0xd40dd8669015e 0x39e09b8028816b)) (q (w 0xd402380c1016a 0x265205fc035017e 0x80c1f7833504ce 0xb34221890f012a) (w 0x58c0e182b105a2 0x11842bf8a830742 0x39c30f8013016a 0xf9c38f80af00f2))) (q (q (w 0xefc24680330ed2 0x1c401a81bb0cd2 0x11c069859d01d6 0x11e02384a3017e) (w 0x6c097847d0f31 0x2563a787e080f3 0x1b1c00d885700f2 0x138a03cc0350066)) (q (w 0x4c41bb80131be2 0x194a057c3c10c3e 0x9f405780b588fa 0x128c01b85631116) (w 0xd41d6824d10fa 0x23da057c079008e 0x158c21a80bf94ce 0x1b1c01a84a301db)))) (q (q (q (w 0x2bc023824d0066 0x31ac67240f380f2 0x4c401b861f1456 0x2bc407984a30786) (w 0x3ce03c8047006a 0x7a207bc24d00f1 0x1e9462788f70e2e 0x128c01b84de81f3)) (q (w 0x3cc03580f701f2 0x11c01986c7015e 0x128a057c03500f2 0x221403c80b30e26) (w 0xeb405a80b3808e 0xd405783dd1662 0xddc21f84a2816b 0x23c447781c30782))) (q (q (w 0x31ac248850881e7 0xe6c1e083c30c3e 0x2d4126804701e6 0x3ce01a8079015e) (w 0x1e4207bc61303b5 0xcc363874f08fa 0x16403580f70262 0x1e405a824d01e6)) (q (w 0x124a057c035015e 0x104425782bb025e 0x21f4675836906c6 0x2bc5768013008e) (w 0x2d601a83e70e3e 0x3ce0988ad71699 0x4bc168847d0f65 0x2b5c1b584d90602)))))) (q (q (q (q (q (w 0x2d403880350786 0x2bc069859d01e6 0x1e401986c7008e 0x2cc403880b2816b) (w 0x2ce05780b507ba 0x122407f81bf1341 0x241d680ad0946 0x2bf41ee8b311a72)) (q (w 0x1b1c2ce8301059e 0xcc4230824b0066 0x29a400980b30786 0x2bc038804701a6) (w 0x2d403c83e716ce 0x2bf469c86d5006a 0xd60578047016a 0x6d43f785671b2d))) (q (q (w 0xc0416482cf0c8a 0x16d4688839701fe 0x2425182ab15fa 0x11c069859d1a72) (w 0x2d401986c7015e 0xe6c01a80b300f2 0x2bc0238071016a 0x11e098825e806b)) (q (w 0x1e2056c01b10ae 0x2b2a01ac0350c3a 0x6c3374079826e 0x111c45f40af806a) (w 0x4c01a861d08c2 0xbf41e980af0c3e 0x6c30f8862815f 0x4cc67a862a8167)))) (q (q (q (w 0x2d61eb892d0f4a 0x22e400d88630c3a 0x2cc00980330ed2 0x110c057803511e6) (w 0x30c40978a1e815f 0xd444380330d8e 0x4dc33240af815e 0x2ce01a80af0036)) (q (w 0x152079c20f0f89 0x133c09a80f3041e 0x1b1c3a7802a80ab 0x2bc09880550066) (w 0x2cc30f80a10026 0xae0578137006a 0x3a02ac61f0165 0x28ec00b82810106))) (q (q (w 0x1e8c19b8485178a 0x7c0f282290f3e 0x24941f3871116ce 0x5e201895f0aa2) (w 0xf8c1c3833d014d 0x22c38083a303c6 0x14341be8cdf0242 0x230445b82290cbe)) (q (w 0xf7401a801b0f3e 0xefc3688b2d148e 0x100c4af8551124a 0x20c3728dfa8107) (w 0x100c4af8035002e 0x1a4c3d54017826e 0x6b409b8097002e 0x6ec09c80550026))))) (q (q (q (q (w 0x5e05980af0056 0xae01e801f0db1 0xf4108806f0db1 0x245417c816d0e66) (w 0x187c00986c30056 0x243c01a80b3015e 0x2ba00bc06d002e 0xa400b402b826e)) (q (w 0x4c43f340178056 0x5c30e80b28057 0x3fc26884a6802f 0x1b0416d8a0e80ab) (w 0x1b603e884905a2 0x218c3de84730ea5 0x367a041c0170036 0xcb4525858315c2))) (q (q (w 0x4bc09580eb0212 0x158c01a8ce3008a 0x20c0c480a90366 0x8c403482110266) (w 0x10040ec408b802e 0x11141f94097802e 0x8c4108818919f2 0x1132050c01700d2)) (q (w 0x4bc2c180a1049a 0x20c0c4808b012e 0x1a409982310422 0x19aa041c0170152) (w 0x4aa045c0350036 0x338c2ab82eb0622 0x268c5838bff040a 0xd420085a5065a)))) (q (q (q (w 0xc0c3364097802e 0xd401986c70e32 0x28630f812d0026 0x1bc12640a78116) (w 0x3fc22480b10256 0xb442fb8264815f 0xd5a059c87d11ee 0x4c67b80b3015e)) (q (w 0x29c04580350c3e 0x113c05f887c8167 0xcc01a86c70e32 0x158c04b80a70166) (w 0x19b204bc0830116 0x1b1c30f80130112 0x29e045812d0066 0x198a057c0af027d))) (q (q (w 0x33dc057887d0072 0x5c30f84d70026 0xd401986c70116 0xe60418097014e) (w 0x62403781d90b41 0x7943738574814f 0xf3c46d88f10702 0xe4053824d1172)) (q (w 0x20c04580170802 0x25c01a8403165a 0x31c41788d1a8073 0x5c181812d19ee) (w 0x4c01a80330e32 0x14d2053c08b0c3e 0xdc41ce83ef05b2 0xb4442483370d82)))))))) (q (q (q (q (q (q (q (w 0x23bc47b83cf11e2 0x29c43e881d1172 0x1b1c045861f0026 0x2cb44af80330eee) (w 0x25c01c80350806 0x315404a40398106 0x15ec54c837710c2 0x10d438e886b1b3a)) (q (w 0x2cb41e6806d10e2 0xcc20186c70eee 0x2194431885d10d2 0x5c00d88571006) (w 0x130a041c0350ac6 0x2562b1801703d2 0x158c00b81e90142 0xeda04bc0390106))) (q (q (w 0x25404b8d1b0c3e 0x158c00b81e9097e 0x25601c8083006a 0x204bc0e31109) (w 0x19c40f040a19b66 0x1be412082cd059e 0x3ac04b80a10992 0x934069812f061a)) (q (w 0xcc36380170b72 0x4cc3168403165a 0x3ac37c80968143 0x4bc18685830776) (w 0xcc363824d01a6 0x19b204bc1330142 0x105c06d40a198aa 0x18dc2ec843d141e)))) (q (q (q (w 0x2ac2fb807d05a2 0xddc1bd80a111ee 0xf3c47881c30af6 0x23ac40e88b911de) (w 0x1ddc3b486c710fa 0x100c596895f0066 0x1f601a81bb0272 0x1fda050c03518e1)) (q (w 0x1fa2053c7ad0dda 0x1e42055c79f0dda 0x70c055837f0e9e 0x1a9401986c7014e) (w 0x182a053c035077e 0x29c07f80ab8c3e 0x25c12680050142 0x20c01a809500fa))) (q (q (w 0x21c126407d8072 0x305447840878106 0x22e446d80ed079e 0xcc363801710fa) (w 0x25601a8403165a 0x34a204bc47d0f3d 0x21c23080970552 0x1f430f8013012a)) (q (w 0xe601a80390106 0x404097818b05cd 0x1a600b801b00d2 0xe4034861d0115) (w 0x21c4044801280d3 0x1ddc36383cd00da 0x1a401a885d0066 0x215c401886510c6))))) (q (q (q (q (w 0x187401c861b0036 0x19d442340398072 0x6c42b886310ba 0x4dc01c4069806a) (w 0x1efc3a787b480db 0x133c30f8013041e 0xe409a80ad0262 0x4c427280330d8e)) (q (w 0x4c401c407d8072 0xd419684e48107 0x5c03e80830ac6 0x85411081c8810f) (w 0x1e6c441871303ca 0x100c596895f002e 0x25601a85ae8117 0x1ed43f684671789))) (q (q (w 0x1b1c351874f1466 0x187c00980950066 0x4d404384010116 0x2b4041801700da) (w 0x20c272807d0072 0x21e01c80ad0c3a 0x17943c882ad0f65 0x48410d879b0f46)) (q (w 0x1741d5408b8b06 0x1e6c43d8883110a 0x7a4053803510ee 0x187c00980830116) (w 0x21c03680170ac6 0x187403e8039015a 0x1a201cc039015a 0x11e00d8857008e)))) (q (q (q (w 0xe602380390945 0x216c44d80090499 0x216c30e801b0072 0x10ba023c0390036) (w 0xc5c02a87e713a2 0x11c00b8875062a 0x4d4678405d8072 0x228c02384a3178a)) (q (w 0x187c0098035111e 0x2402e8897001a 0x6c42d84370ad2 0xe400b831d0172) (w 0x15433a87e68027 0x11c43a8315062e 0xc6401c40178072 0x70c275802a806b))) (q (q (w 0x5c44b8035114e 0xe402388750026 0x4c00d82088027 0x5e15280138072) (w 0x4a00dc2550025 0xba4009402b84ae 0xe60e88012806b 0x4a023c1d30025)) (q (w 0x43400940558a72 0x1a6085801280bb 0x4a036c0fd0025 0xafc009407d820e) (w 0x21e16180128107 0x4a045c2c50025 0xb1c00940958582 0x2860e68012812f)))))) (q (q (q (q (q (w 0x4a053c25b0025 0x285400940ad8572 0x2ce1f08012815f 0x4a05ccbe10025) (w 0x306c00940bf9422 0x38e1ff801281b7 0x2baa076c2930025 0x320c00940f3802e)) (q (w 0x3e6209801281ef 0x4a07dc4150025 0x2a3c00940fd84da 0x406137801281ff) (w 0x4a081c2950025 0x10c400941079912 0x42e21d80128213 0x4a086c4410025))) (q (q (w 0x3844009410f9c1e 0x4661fd80128223 0x4a08ec4390025 0x164c009411f88aa) (w 0x50e3068012827b 0x4a0a2c45b0025 0x2a5c009414788be 0x54e27c80128293)) (q (w 0x4a082c1050025 0xdd400941578e82 0x58e232801282bf 0x4a0b9c28d0025) (w 0xce400940c38186 0x5ee6a9801282eb 0x4a0bec3070025 0x2894009417f8a22)))) (q (q (q (w 0x63e2f580128317 0x4a0cac4710025 0x16cc009419984a2 0x67e30a80128337) (w 0x4a0d0cb170025 0x5e400941a7851e 0x6c6280801282f3 0x4a028c0510025)) (q (w 0x19c00941b5895a 0x6de23b801280cf 0x4a005c00b0025 0x126400941bd848a) (w 0x70651e8012837f 0x4a0e1c9e90025 0x65c00941c98456 0x26e04d8012832f))) (q (q (w 0x4a021c0430025 0x71c009416b82d6 0x72e5488012838f 0x4a0e6c28b0025) (w 0x5c127401386f2 0x5e00b802e83a3 0xbe07e83d905d5 0x12aa07ec3e90015)) (q (w 0xa841ca855703ba 0xd6023803509ae 0x71a0c7c18f160d 0x51c25181990ac6) (w 0x62414b41c7808e 0xbec080815d037e 0xa6c0818083031e 0x4140e3805d0212))))) (q (q (q (q (w 0x182a02ec047086e 0x135c01a8395020e 0xd40be820c806b 0xd602e84010c3e) (w 0x2a2c5288181052d 0x187c30580a702a6 0x29e01a805d0142 0x8e41e782b511ed)) (q (w 0x29c04b820d093e 0x1740dd8139006a 0x40c1f68094806b 0xd410a829b0aae) (w 0x2b4c23d40358946 0x1034646405d80e6 0xefc36881b080e7 0x40607e824c814f))) (q (q (w 0x1472081c09b0149 0x1bc0e64105896e 0x1ccc214410980a2 0x61406481a700aa) (w 0x1a402ac1090e2a 0x3840e140c98206 0x12a405f854b00de 0x46c22484af0162)) (q (w 0x324034834308c2 0x1a4084809b0006 0x11e43e540e18206 0x27cc16484fd032e) (w 0x26c00181bb0d46 0xcdc0a9c8630206 0x32407088ef1172 0x326034809b0006)))) (q (q (q (w 0x34cc02ec73300b9 0x29c064809b00ea 0x8e4374809481c3 0x5f6037812b0dc6) (w 0x65a0c0c0890005 0x1b1c081817d1556 0x63e00e817d8066 0x6020cbc4b709e5)) (q (w 0x4cc3e541818136 0x1ec5b387a509fa 0x23c445c833707ce 0x60443188ef11b6) (w 0x384064809b0006 0x4cc391407b814e 0x5f403683031496 0xcc38c8003003a))) (q (q (w 0x26c07080c900f6 0x29ec0368152814f 0x22e435188f7066e 0x38403d80a711de) (w 0x2d203dc09b0006 0xcc04d88cb0ed2 0xd406180c11172 0x1ec0ca80690062)) (q (w 0x31c67b80ba8063 0x232c07981850162 0x3f4251810111b6 0x1bc09540358136) (w 0x2d612680a781a6 0x232445a81970fd5 0x4143f440c191a6 0x155c03340c7916e))))))) (q (q (q (q (q (q (w 0x1942d08211027e 0x31c1e980c3037a 0x3ec1f387110182 0x34c03781890946) (w 0x3ac036807d03fa 0x19601a809b016a 0x2f1429a86230835 0x128c286895f07ea)) (q (w 0xcdc46d88f10806 0x47c033c8cb11de 0xc401a80651172 0x34ca018c07b0136) (w 0x6140e683eb005a 0x9fa016c09b00ea 0x1b407580af1b42 0x4cc3d1403580fa))) (q (q (w 0x2692032c3d50f92 0x15140254035806a 0x7bc19581b7036a 0x9840288027041a) (w 0x7340a381450382 0xba013c031008e 0x694108402f8382 0x28fa025c5cd1516)) (q (w 0x73a028c6df0df6 0x1ee203ac2f5016e 0x2c405b80bf00de 0x8e455581a080f7) (w 0x1b4435a807b050e 0x4d400e8343077e 0x15404d80030062 0x9e0348103004e)))) (q (q (q (w 0xb403e805d0965 0xfb4041402d804e 0x1bc10a80fb0bda 0x3e403e81510816) (w 0x9c08180470212 0x13144364027805a 0x15609a8030808f 0x1ee4678809d0da5)) (q (w 0x5b42b8821080bb 0x1b4400180750512 0x1da402383bf0d6a 0x17403781370066) (w 0x1da402a804705aa 0x26c00180310066 0x11e0c7807d005a 0x191202ec05d147d))) (q (q (w 0x85402584a50476 0x5c4003802b03ca 0x1a8c164805d00de 0x1f438a809b0006) (w 0x11c02a801d0392 0x40c0168027031e 0x9e09286a2803b 0x147429983810225)) (q (w 0x23a458087ec805b 0xf9c3888027005a 0x52a013c3bf0da2 0x20545b140478312) (w 0x9ec0f98359116a 0x1c4425780d904fe 0x1ba4076404b87ce 0x25c00e80a7029a))))) (q (q (q (q (w 0x15600e80a70396 0x53403787330421 0x7402a807d008e 0x7c25980f880bb) (w 0x10aa00fc07d00d2 0x1d6034809b01fa 0x4d40d182770545 0x34c037842502e6)) (q (w 0x1f402889a480f7 0x14403785a080a3 0x7c201895f00ea 0x128c061809b0ac6) (w 0x15403e804700ba 0x2692028c01d0062 0x66403d80af045e 0x1d41f3871100ba))) (q (q (w 0x3ac03e801f008e 0x144251856300aa 0x7604d801d0062 0x33ca00fc29f047d) (w 0x55c6b540318536 0x9fa023cb070b4a 0x113200fc01f1496 0x56a028c8f714f6)) (q (w 0x1f400e80a10962 0x284374808680ab 0x5ac02a809b02d6 0x74121809b003a) (w 0x18a41b28020803b 0x1b1c3b483010c4e 0x15622581428043 0xf0a010c5f70041)))) (q (q (q (w 0x85406b8bb10eba 0x12841d38561085a 0x2b4323864317fe 0x2c1c2d289a30366) (w 0xd5202ec563003a 0x2c1c2d289a3015a 0x92401f406f865a 0x3742fb89ad0bb6)) (q (w 0x257c0dd813917da 0x5417c403f8806 0x540fc81e4802b 0x64026407582ee) (w 0x283c14282890492 0x1a943ba807503fe 0x540e283bf0d6a 0x7200ac17705f2))) (q (q (w 0x5340cf40198886 0x7403b8cae809b 0x70c705809480eb 0x66c0d9875c80f7) (w 0x5940eb409d810e 0x28608e819f04c6 0x1d600e80750239 0x22a053c30d1861)) (q (w 0x1672045c16f029e 0x14744d24025804a 0x2fe0998932816b 0x79423f82170616) (w 0x14bc22188f3079a 0xcc3b482690842 0x741df86a50082 0x4cc03b80f68083)))))) (q (q (q (q (q (w 0xf410e809c8187 0x7435182c90116 0x68201ec041075a 0xed416488e50472) (w 0x33d405d86a30886 0xd9c05880c50006 0x74020803d0b3a 0xa405f811a807b)) (q (w 0x1b422188f312f6 0xf600e803d00d2 0xf400c80a311e5 0x10609987a48033) (w 0x64069859d014d 0x18740fe4019807a 0x1cc0d48cf68147 0xf400e861f02ce))) (q (q (w 0x1ce00c806900da 0x23cc472897b0339 0x1cc4618901105a 0x44036806901d6) (w 0xf400c807d0146 0x1cc30f800a80e7 0xf400c807d0146 0xf61718d1c8033)) (q (w 0xb8c1c487310c71 0xcc3bb8a4b1a3a 0x60c5808c9a80e7 0x113c0978a4b0236) (w 0xefc36883e70e3e 0xc942138234814f 0x29c0bf8bb709de 0xb2406d40bb97fe)))) (q (q (q (w 0x29c6a786a303ae 0x186c2b180bb02ea 0x30c03b812f00fe 0x23dc53d86a28177) (w 0x23c41af88da817f 0x23bc05f8bff02ea 0x186c05d88b910c6 0x4ac03b812f00fe)) (q (w 0x27c0d0407f819e 0x12bc18081490592 0x33dc1df811b0da2 0x134061801900fe) (w 0x12f4024409f803a 0x1fc67b8003013e 0x7402680c30032 0x195c56f8676813f))) (q (q (w 0x12408e8075095e 0xc04f81750236 0x30c00c807f19ee 0x1fc052801d009a) (w 0x1d600e804d0032 0x1d443181930f95 0x134061807f0006 0x4a203ac019003a)) (q (w 0x80430d807f8436 0x1641df86bb0d4a 0x7406a830f0256 0x27e002819f0366) (w 0x8cc3278351000d 0x745ff80a5092e 0x185c2c080390032 0x112205dc005033e))))) (q (q (q (q (w 0xc3409980b119ee 0x4b41db40b18006 0x346c1f3871f0606 0x27c05d80030162) (w 0x1fc10040b180ea 0x16430d807f8d76 0x6cc06a830f0256 0xefc3528005033e)) (q (w 0x6429e832c817f 0xc67b80488187 0x12409984568093 0x30c2b140498006) (w 0x1c7c05f8049065a 0x6400e80b107ce 0x1400e80a100ea 0xc3c0ea404980ea))) (q (q (w 0x10467b40b1803a 0x2ec47b838b08fa 0x1d4024801d0162 0x4cc67b83288083) (w 0x2d9c352837f0f4a 0x10405f83e7077e 0x1400e819f0366 0x12443188b900ea)) (q (w 0x7403a80050142 0x462024c61f0083 0x4340f582a1069e 0x43c06683fd0386) (w 0x1d600e80a30396 0x2c600c84970039 0x1e843d580f50f3d 0x118406f86248177)))) (q (q (q (w 0x21445f88b50472 0x86c1ea81ff00f6 0x1da409c861d0176 0xefc01981bb0d4a) (w 0x4ac1bb80590162 0x14069830d0c2e 0x6400e804900ea 0x115c22740498082)) (q (w 0x10430e824c80f7 0x2c638b832c810b 0x1ec46482ef11b1 0x1c7c09c81ad0162) (w 0xc3430f83e70376 0x16e4024808501a6 0x12602080190ada 0x75203ac0750031))) (q (q (w 0x7403a80d3061a 0x43a03ac0410092 0xb243d28cf7061e 0x4b4351847d0716) (w 0x1d405888f700a2 0x10400c801d0092 0x5d405580408093 0x22e203ac01d0092)) (q (w 0x187430f824d00ce 0x1e8c34d87a080f7 0xf2c65a83d50f56 0xf2c03381bb0272) (w 0x8e430f81bb0272 0x1ec069830d023a 0x346a033c01d0c3a 0x1d4033405b80b6))))))))) (q (q (q (q (q (q (q (w 0x2e3a020c0410092 0xc8c5fd816101fe 0x4fc0b484ef05f6 0x10140498a4d0246) (w 0x2fd4083806b0812 0x2bc411682990722 0x19e374817a8093 0x19c095806b092d)) (q (w 0x64020804d003a 0x8e4094828480eb 0xb2404e80950436 0xefc35a86d10602) (w 0x21c4177886080f7 0x186c03d886510c6 0x74067812b00d6 0x134024856d0b72))) (q (q (w 0x21603a80190082 0x1e8a049c3ed0139 0x1ac3d287b305de 0x19c049812b0436) (w 0x2140dd8139035a 0x74026804900ea 0x15b402080190b72 0x4aa024c041004a)) (q (w 0x1d6035876108b2 0xb242f781d7010d 0x1ec3cc40858602 0x186c05080930436) (w 0x1040248075003a 0x64042801c80eb 0x1ee02483bf0da2 0x12400e8c2b0239)))) (q (q (q (w 0x63414e8540812b 0x1dcc2af83f904ea 0x62c0a480a5160a 0x474059801b0122) (w 0x12400c801d0142 0x4ac035807b00ea 0xfb200dc041012a 0x74007808b0436)) (q (w 0x22e10d8186801f 0x24c11c821b0355 0x1ac0dd8139023a 0x1ac00d800f0256) (w 0xc03d80950256 0x1041d6801d00ea 0x14050400f8092 0x3e00e8049001e))) (q (q (w 0x184a00dc0cd0145 0x6cc30e86bb049a 0x72c02c806b012e 0x10400e801b0256) (w 0x1040078737001e 0x1bc27986de801f 0x162c1f389a90e22 0x44451f81511b42)) (q (w 0x1f403680eb015e 0xf468d401b80d2 0x144053813300b6 0x1b430d805d1496) (w 0xf600c800f00d2 0x10600780690185 0x7c28e821705ed 0x7429780411496))))) (q (q (q (q (w 0x1b407580190b72 0xcc3b483e70e22 0x3c034803d0006 0x1062c587ec803f) (w 0x174525851d11d2 0x6401e8003003e 0x3c034806d01d6 0x33dc0448328803f)) (q (w 0xf600183e716ce 0x12bc28e8cb900a5 0xc041648163065e 0x1b440d7803d0266) (w 0x1c440018155077e 0xc013803d87ce 0x1b4075801d0c36 0x64007806900fa))) (q (q (w 0x1edc00a4027803e 0x1263e687d30fa2 0x1f84430819710d5 0x126a02dc86310ba) (w 0x18b402486a30592 0x58413980228093 0x58c0a1813d0bd2 0xc041c182c908ba)) (q (w 0x1b4403680490266 0x75c06a8069077e 0x23c400a88ee8047 0x6bc011881d11d6) (w 0x1c4402d801b0c5a 0x3ac034806d07ce 0x1cc09980a68037 0x6c525804f00a6)))) (q (q (q (w 0x1a403683e70e22 0xb4020401b81d6 0x31c01e8a4b009e 0x1c4400d8003043e) (w 0x7400f802707ce 0x1f403680eb0032 0x1ca00dc00f00d2 0x187c67b8d410266)) (q (w 0x2c452580510236 0x1a40368019003a 0x6a00fc01b001e 0x1f401a40238c3e) (w 0x118c032402780d2 0x964060851d018e 0xf9c38f871100a6 0x18c01d8080805b))) (q (q (w 0x232a01ac5030706 0xd201dc8f1040e 0x75c00985bb00ae 0x12bc01d860f0cae) (w 0xf9c3888027005a 0x7400d801f0046 0x1a403680eb0032 0x17436f4013801e)) (q (w 0x369c2c580151352 0x5740ad81410c36 0x2e408886c502b2 0x3c03e8019003a) (w 0x5630f801315da 0x9c0388a530149 0x4c00783e70e22 0x368405a4019802a)))))) (q (q (q (q (q (w 0x5400c800b015e 0x1a4036807d0026 0x182a007c00f01d6 0x4dc007401382ea) (w 0x1dc033812a802b 0x6600e804d002a 0x6e0e5814d012d 0x6c06680770255)) (q (w 0x6600e8019002a 0xdc00fc47f0125 0x8e0078137003a 0x161c02a85a91849) (w 0x9e0e080970286 0x8c01381b300fd 0x4dc00e83bf0d4a 0x164007861b0ac6))) (q (q (w 0x32a011c0cf0256 0x9e007801d006e 0xe445fa82d70149 0x82016c04d001e) (w 0x11f410c87b30f26 0xcc29780930886 0x6ec09c81ad014a 0x4dc00e8027005a)) (q (w 0x640268023001e 0x1aea00cc00f0262 0x43408c803708fe 0x4c406681b300b2) (w 0x43c00d80971a8e 0x7409b80190396 0x740858019801e 0x1a8c27687b28037)))) (q (q (q (w 0x7400a802188fa 0x6e00781310036 0x82011c08b0241 0x21400f40278262) (w 0x841df86d1026e 0x4dc00c801d0262 0x27c00cc01b001e 0x2ccc3e380068037)) (q (w 0xa42d282ff014a 0x140cf80390036 0x740078019026e 0x4dc00e81310042) (w 0x1e00c8025001e 0x28200dc137004d 0x64002801d000e 0x7e16980e8800f))) (q (q (w 0x11fc35d81b3046d 0x4ac02c801f0162 0x4dc002861f0042 0x1c06981310b3a) (w 0x1600e800f0032 0x187404382c90045 0x5e407181d70472 0x121c00d81bb0272)) (q (w 0x1674002861f0026 0x6409b800701a6 0x20a002c00f003a 0x56c0a6815d05f6) (w 0x1403e806d029e 0x181c0568588800f 0x169417f83931666 0x1a400e80290bfe))))) (q (q (q (q (w 0x4e0078015000a 0x4c00cc06d0041 0x4e002801d002a 0x6bc0b184af065d) (w 0x1e7c3d182c909e6 0xa423e86a30f5a 0x1f407583e70e22 0x5400e801300d2)) (q (w 0x45400e4013800a 0x83a00dc00500fa 0x3ac3c787a30096 0x6ec09c81ad001e) (w 0x121c23e800500d2 0x4c00d80110c3e 0x5400c8015003a 0x3c09a8005003a))) (q (q (w 0x7401b80e68023 0x540144013801e 0x49c6804015803a 0x14034800f0bfe) (w 0x1600980150022 0xf0c1a6800b0149 0x14003807118ce 0x1e08b80058022)) (q (w 0x5a005c0050485 0x1f643e882e102ee 0x3e35187cd0f6e 0x4622182f501e1) (w 0x4dc2294013803a 0xc7c0d780470b96 0x56002801d0b4a 0xc00282430025)))) (q (q (q (w 0x2dc5524013800e 0x58c11c838f050a 0xefc35a801d035e 0x663338098802f) (w 0x45c00a8cf70905 0x445404015800a 0x2c00e80150886 0x4a008c0050946)) (q (w 0x5a009c0050946 0x45c00186a30592 0x4400284a30026 0x1e443140118016) (w 0x45c67781e50002 0x14251801d0022 0x4ec04781d08003 0x119c1cc88f9104a))) (q (q (w 0x1400e8019016e 0x8640038003001e 0x128c35181e5042e 0x2c00e8001000a) (w 0x1e6417187dc8017 0x2c438847d0d46 0x14251801d0002 0x82005c1330003)) (q (w 0x2240ea400f825a 0x7400580070006 0x7400780008007 0x409a800b0006) (w 0x24000c0050946 0x1618e80008007 0x2003c3170001 0xc8400040098626))))))) (q (q (q (q (w 0x3600680008017 0x2007c3150001 0x227400040119016 0xc00680448027) (w 0x5e18c8000802b 0x226c1eb81370c79 0x3444786d907a6 0x46a00cc0010006)) (q (w 0xd2c28b827b011a 0x186c09788a31b42 0xf1c1e687111126 0xe041f383d50c7a) (w 0x5c453818b112e 0x44009889b111e 0x1c000800d0006 0x57c459401b801e))) (q (q (w 0x225c2bf89651b42 0x11841f3871f0316 0xc00080151136 0x6c0078007001a) (w 0xd8407780d08037 0x4bc3e187e706b6 0x62c44b888f0266 0x400980111136)) (q (w 0x17c030800f000e 0xc447801b01ca 0x15d200dc001001a 0x1dd42aa803f04ba) (w 0x1ad42dc8d190a1a 0x2cc40dd8669077e 0xe041b9833b07ba 0xf9c378818b112e)))) (q (q (q (w 0x3740dc8177111e 0x229c05e861b1146 0x4c0088019002e 0x1c001800d0002) (w 0x1af2008c117001e 0x90c1fa8517095e 0x4444980f51146 0x229c0c588970702)) (q (w 0x1400d888f002e 0x3c00380010016 0x34001801b0322 0xc40758086800b) (w 0x187412180430a66 0x225c1c080f51146 0x224c1f387110316 0x5c45380050136))) (q (q (w 0x400a8019111e 0xaa005c00f000e 0xbc04180eb0a66 0x85419381210592) (w 0x123c14883d90b42 0xf9c388800b00b2 0x2a404d863d1126 0x62c44b8381000a)) (w 0x223c00c8017114e 0x3c0018001002a 0x2400783bd000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h40 h55 h59 h60 h61 h69 h79 h80 h95 h96 h111 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3982,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1155 u31 31) u55 55),Z2094,(R u60 Z2978 60)⟩,⟨⟨(R Z402 u104 104),Z4058,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1337,Z2262,Z3488⟩,⟨⟨Z650,Z4145,Z650,Z650⟩,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2436,Z3722⟩,⟨Z948,Z1866,Z2736,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),(R u98 Z2148 98),(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z455,Z4091,Z455,Z455⟩,(R (R Z1445 u96 96) u124 124),Z2311,Z3539⟩,⟨(R u80 Z710 80),(R u98 Z1732 98),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1916 34) 40),Z2778,Z3907⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4022,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1242,Z2192,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,(R (R Z1496 u95 95) u125 125),Z2342,Z3596⟩,⟨Z830,Z1769,(R u123 Z2628 123),Z3806⟩,⟨Z1037,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u40 Z2878 40),Z3926⟩⟩,⟨⟨⟨Z319,Z4040,Z319,Z319⟩,Z1282,(R u60 Z2229 60),Z3333⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4127,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u32 Z1515 32),Z2369,Z3644⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1810 34) 40),Z2683,Z3847⟩,⟨(R u18 Z1089 18),(R u40 Z2029 40),(R u123 Z2940 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1167,Z2103,Z2998⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2276,Z3496⟩,⟨⟨(R u79 Z657 79),Z4151,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1659,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3733⟩,⟨Z960,Z1874,(R (R Z2750 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1202 32),(R u98 Z2157 98),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3561⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z2783,Z3911⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4026,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1251,(R Z2196 u59 59),(R Z3229 u128 128)⟩,⟨⟨(R u79 Z545 79),Z4114,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1500,Z2349,Z3615⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R u123 Z2635 123),Z3813⟩,⟨Z1044,(R u40 Z2014 40),(R (R Z2907 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4044,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1293 18),(R u60 Z2235 60),Z3341⟩,⟨⟨Z615,Z4132,Z615,Z615⟩,Z1533,Z2375,Z3665⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R Z2697 u124 124),Z3858⟩,⟨(R u82 Z1103 82),(R u40 Z2037 40),Z2948,Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R (R Z1180 u95 95) u119 119),Z2115,(R Z3015 u124 124)⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u123 Z1376 123),Z2289,Z3510⟩,⟨⟨Z671,Z4155,Z671,Z671⟩,(R u34 (R u1 Z1669 1) 34),Z2512,Z3739⟩,⟨Z965,Z1892,Z2757,Z3896⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,Z1218,Z2166,Z3196⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3575⟩,⟨(R u80 (R u79 Z807 79) 80),Z1746,Z2598,Z3789⟩,⟨Z1021,(R u40 Z1960 40),Z2794,Z3915⟩⟩,⟨⟨⟨Z249,Z4030,Z249,Z249⟩,Z1262,Z2205,Z3319⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,(R u32 Z1504 32),Z2359,Z3619⟩,⟨(R u82 (R u65 Z866 65) 82),Z1793,(R u60 Z2652 60),Z3826⟩,⟨Z1058,(R u40 Z2018 40),Z2920,Z3934⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4049,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1319 82),Z2241,Z3422⟩,⟨⟨Z626,Z4136,Z626,Z626⟩,Z1545,(R u63 Z2385 63),Z3686⟩,⟨Z924,(R u98 Z1840 98),Z2707,Z3864⟩,⟨(R u82 Z1115 82),Z2070,Z2958,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1187 32),(R u34 Z2125 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1423,(R Z2301 u61 61),Z3524⟩,⟨⟨(R Z695 u16 16),Z4161,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u98 (R u65 Z1695 65) 98),Z2538,Z3758⟩,⟨Z970,Z1905,Z2767,Z3901⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4017,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1235,Z2177,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,Z1481,Z2336,Z3591⟩,⟨(R u80 Z814 80),Z1764,(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z1027,(R Z1984 u55 55),Z2859,Z3921⟩⟩,⟨⟨⟨Z300,Z4036,Z300,Z300⟩,Z1271,(R u123 Z2216 123),Z3325⟩,⟨⟨Z562,Z4123,Z562,Z562⟩,Z1510,Z2364,Z3635⟩,⟨(R u82 Z901 82),Z1799,(R u60 Z2665 60),Z3833⟩,⟨(R Z1074 u69 69),(R u40 Z2025 40),(R (R Z2933 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u40 Z360 40),Z4054,(R u40 Z360 40),(R u40 Z360 40)⟩,(R u82 Z1329 82),Z2250,Z3439⟩,⟨⟨Z638,Z4141,Z638,Z638⟩,(R Z1550 u96 96),(R u63 Z2396 63),Z3716⟩,⟨Z936,Z1854,(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨Z1132,Z2083,(R u60 Z2968 60),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,Z2096,(R u60 Z2981 60)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,Z1341,Z2267,Z3489⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u40 Z2446 40),Z3724⟩,⟨Z949,Z1867,Z2745,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),(R u98 Z2151 98),(R u60 Z3085 60)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,(R (R Z1446 u96 96) u124 124),Z2320,Z3540⟩,⟨(R u80 Z713 80),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1917 34) 40),Z2779,Z3908⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4023,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1245,(R Z2193 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z542,Z4110,Z542,Z542⟩,(R (R Z1497 u95 95) u125 125),Z2343,Z3602⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,(R u123 Z2629 123),Z3808⟩,⟨Z1038,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2881 u55 55) u64 64),Z3927⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4041,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1285,Z2230,Z3335⟩,⟨⟨(R u80 Z597 80),Z4128,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u32 Z1516 32),Z2370,Z3647⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1811 34) 40),Z2692,Z3848⟩,⟨(R u18 Z1094 18),(R u40 Z2030 40),(R u123 Z2941 123),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1176 u95 95),Z2109,Z3010⟩,⟨⟨(R u1 Z421 1),Z4064,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1367 u31 31) u59 59),Z2277,Z3498⟩,⟨⟨(R u79 Z660 79),Z4152,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2488,Z3735⟩,⟨Z961,Z1880,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,(R u98 Z2158 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,Z1464,(R (R Z2326 u111 111) u125 125),Z3564⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z2787,Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4027,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1254,Z2198,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,(R u32 Z1501 32),Z2356,Z3616⟩,⟨(R u82 (R u65 Z859 65) 82),Z1789,(R u123 Z2640 123),Z3816⟩,⟨Z1046,(R u40 Z2015 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3931⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4045,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1306 18),Z2236,Z3359⟩,⟨⟨Z618,Z4133,Z618,Z618⟩,Z1534,Z2377,Z3682⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R Z2699 u124 124),Z3859⟩,⟨(R u82 Z1107 82),Z2064,(R u123 Z2952 123),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),Z2117,(R Z3017 u124 124)⟩,⟨⟨(R u65 Z441 65),Z4082,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u123 Z1377 123),(R Z2297 u61 61),Z3515⟩,⟨⟨Z678,Z4157,Z678,Z678⟩,(R u98 (R u65 Z1689 65) 98),Z2513,Z3741⟩,⟨Z966,(R Z1900 u69 69),Z2761,Z3898⟩⟩,⟨⟨⟨Z146,Z4012,Z146,Z146⟩,Z1227,Z2170,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z515,Z4102,Z515,Z515⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3577⟩,⟨(R u80 (R u79 Z808 79) 80),Z1751,Z2604,Z3791⟩,⟨Z1023,(R u40 Z1962 40),Z2802,Z3917⟩⟩,⟨⟨⟨Z250,Z4031,Z250,Z250⟩,Z1264,(R u123 Z2210 123),Z3320⟩,⟨⟨(R u79 Z555 79),Z4119,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1506,Z2361,Z3620⟩,⟨(R u18 Z890 18),Z1795,(R u60 Z2655 60),Z3828⟩,⟨Z1064,(R u40 Z2019 40),Z2921,Z3935⟩⟩,⟨⟨⟨Z345,Z4051,Z345,Z345⟩,(R u82 Z1322 82),(R u60 Z2242 60),Z3424⟩,⟨⟨Z627,Z4137,Z627,Z627⟩,Z1546,(R u63 Z2388 63),Z3690⟩,⟨Z926,(R u98 Z1841 98),Z2710,Z3866⟩,⟨(R u82 Z1120 82),Z2074,(R Z2963 u125 125),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1190 32),(R u34 Z2131 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1428,(R Z2302 u61 61),Z3528⟩,⟨⟨(R Z697 u16 16),Z4162,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u34 (R Z1729 u2 2) 34),Z2539,Z3759⟩,⟨(R u18 Z971 18),(R u40 (R u34 Z1906 34) 40),Z2768,Z3902⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,Z1236,Z2181,Z3220⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,Z1490,Z2338,Z3593⟩,⟨(R u80 Z816 80),Z1765,(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨Z1031,Z1997,(R u40 Z2871 40),Z3922⟩⟩,⟨⟨⟨Z303,Z4037,Z303,Z303⟩,Z1273,(R Z2218 u111 111),Z3327⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,(R u32 Z1512 32),Z2365,Z3639⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1800 34) 40),Z2670,Z3835⟩,⟨(R Z1075 u69 69),(R u40 Z2026 40),(R (R Z2934 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4055,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1331 82),Z2253,Z3452⟩,⟨⟨(R u79 Z645 79),Z4142,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1552 u96 96),(R u63 Z2399 63),Z3718⟩,⟨Z937,Z1855,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R (R Z1151 u31 31) u55 55),Z2086,(R u60 Z2969 60),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2097,Z2990⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2270 u124 124),Z3493⟩,⟨⟨Z654,Z4147,Z654,Z654⟩,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2458 u16 16) u64 64),Z3725⟩,⟨Z950,Z1868,(R (R Z2747 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1199 32),(R u98 Z2152 98),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨Z460,Z4093,Z460,Z460⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z2781,Z3909⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1247,(R Z2194 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u79 Z543 79),Z4111,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1498 u125 125),Z2344,Z3613⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2630,Z3809⟩,⟨Z1039,(R (R Z2010 u111 111) u119 119),Z2898,Z3928⟩⟩,⟨⟨⟨Z332,Z4042,Z332,Z332⟩,Z1286,(R u60 Z2231 60),Z3337⟩,⟨⟨(R u80 Z608 80),Z4129,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1525,Z2371,Z3651⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2694 u124 124),Z3849⟩,⟨(R u18 Z1095 18),(R u40 Z2031 40),(R u123 Z2942 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1177 u95 95) u119 119),Z2112,(R Z3012 u124 124)⟩,⟨⟨(R u1 Z424 1),Z4079,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,Z2280,Z3500⟩,⟨⟨Z663,Z4153,Z663,Z663⟩,(R u34 (R u1 Z1666 1) 34),Z2499,Z3737⟩,⟨Z962,Z1881,Z2753,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,(R u98 Z2160 98),Z3177⟩,⟨⟨Z492,Z4097,Z492,Z492⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3572⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨(R u82 Z1011 82),Z1958,Z2788,Z3913⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1256,(R u123 Z2199 123),Z3317⟩,⟨⟨(R u79 Z550 79),Z4116,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u32 Z1502 32),Z2357,Z3617⟩,⟨(R u82 (R u65 Z862 65) 82),Z1790,(R Z2643 u119 119),Z3817⟩,⟨Z1051,(R u40 Z2016 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨Z336,Z4046,Z336,Z336⟩,(R Z1311 u28 28),(R u60 Z2239 60),Z3395⟩,⟨⟨Z624,Z4134,Z624,Z624⟩,Z1535,Z2380,Z3683⟩,⟨Z917,(R u98 Z1829 98),Z2700,Z3860⟩,⟨(R u82 Z1109 82),Z2065,(R u123 Z2953 123),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3995,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u34 Z2119 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4083,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u123 Z1382 123),(R Z2299 u61 61),Z3517⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,(R u98 (R u65 Z1692 65) 98),Z2525,Z3752⟩,⟨Z967,(R Z1901 u69 69),Z2762,Z3899⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,(R Z1229 u96 96),Z2171,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z520,Z4103,Z520,Z520⟩,Z1478,Z2332,Z3579⟩,⟨(R u80 (R u79 Z810 79) 80),Z1754,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨Z1025,(R u40 Z1963 40),Z2804,Z3918⟩⟩,⟨⟨⟨Z261,Z4033,Z261,Z261⟩,Z1267,Z2211,Z3321⟩,⟨⟨(R u79 Z556 79),Z4120,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1507,Z2362,Z3632⟩,⟨(R u18 Z894 18),Z1796,(R u60 Z2656 60),Z3829⟩,⟨(R Z1070 u69 69),(R u40 Z2020 40),Z2922,Z3936⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4052,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1323 82),(R u60 Z2243 60),Z3427⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R Z1547 u96 96),(R u63 Z2390 63),Z3697⟩,⟨Z934,(R Z1850 u104 104),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨Z1129,Z2076,Z2965,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3999,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1191 32),(R u34 Z2134 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1442 u96 96) u124 124),Z2307,Z3536⟩,⟨⟨(R u80 Z700 80),Z4164,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u98 Z1730 98),Z2541,Z3760⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z2773,Z3905⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4020,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1239,Z2183,Z3222⟩,⟨⟨(R Z534 u15 15),Z4107,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1494 u95 95),Z2339,Z3594⟩,⟨(R u80 Z818 80),Z1766,(R u123 Z2622 123),Z3803⟩,⟨Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2872,Z3923⟩⟩,⟨⟨⟨Z310,Z4038,Z310,Z310⟩,Z1277,Z2223,Z3328⟩,⟨⟨Z567,Z4125,Z567,Z567⟩,(R u32 Z1513 32),Z2367,Z3641⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),Z2679,Z3837⟩,⟨(R u18 Z1083 18),(R u40 Z2027 40),(R (R Z2935 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4056,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1332 82),Z2254,Z3456⟩,⟨⟨(R u79 Z647 79),Z4143,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z2404 u15 15),Z3719⟩,⟨Z938,Z1860,Z2732,Z3876⟩,⟨(R (R Z1153 u31 31) u55 55),Z2088,Z2972,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1161,Z2102,Z2997⟩,⟨⟨(R u1 Z417 1),Z4061,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2273 u124 124),Z3495⟩,⟨⟨(R u79 Z656 79),Z4148,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u80 Z2474 80),Z3726⟩,⟨Z951,Z1872,(R (R Z2748 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1200 32),(R u98 Z2154 98),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z469,Z4094,Z469,Z469⟩,Z1452,(R Z2324 u111 111),Z3559⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2782,Z3910⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4025,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1248,(R Z2195 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z544 79),Z4113,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1499 u95 95) u125 125),Z2345,Z3614⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,(R u123 Z2634 123),Z3810⟩,⟨Z1043,(R u40 Z2013 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3929⟩⟩,⟨⟨⟨Z333,Z4043,Z333,Z333⟩,Z1288,(R u60 Z2233 60),Z3339⟩,⟨⟨(R u80 Z610 80),Z4130,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1532,Z2374,Z3661⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),(R Z2695 u124 124),Z3854⟩,⟨Z1100,(R u40 Z2034 40),Z2946,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3992,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1179 u95 95) u119 119),Z2114,(R Z3013 u124 124)⟩,⟨⟨(R u1 Z426 1),Z4080,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u123 Z1371 123),Z2281,Z3505⟩,⟨⟨(R Z669 u69 69),Z4154,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u34 (R u1 Z1668 1) 34),Z2511,Z3738⟩,⟨Z964,Z1886,Z2755,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u98 Z2161 98),Z3195⟩,⟨⟨(R Z507 u66 66),Z4098,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3574⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 (R Z1745 u66 66) 98),Z2594,Z3787⟩,⟨(R u82 Z1012 82),(R u40 Z1959 40),Z2793,Z3914⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4029,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1260,(R u123 Z2204 123),Z3318⟩,⟨⟨(R u79 Z551 79),Z4117,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1503 32),Z2358,Z3618⟩,⟨(R u82 (R u65 Z864 65) 82),Z1791,Z2647,Z3823⟩,⟨Z1053,(R u40 Z2017 40),Z2912,Z3933⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4047,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1316 82),(R u60 Z2240 60),Z3397⟩,⟨⟨Z625,Z4135,Z625,Z625⟩,Z1536,Z2381,Z3684⟩,⟨Z922,(R u98 Z1839 98),Z2706,Z3861⟩,⟨(R u82 Z1113 82),Z2067,(R u123 Z2954 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1184 32),(R u34 Z2122 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1388 u95 95),(R Z2300 u61 61),Z3521⟩,⟨⟨(R Z694 u16 16),Z4159,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u98 (R u65 Z1694 65) 98),Z2537,Z3756⟩,⟨Z969,(R Z1903 u69 69),Z2763,Z3900⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R Z1234 u96 96),Z2175,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,Z1479,Z2333,Z3589⟩,⟨(R u80 (R u79 Z812 79) 80),Z1763,(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z1026,Z1969,Z2805,Z3920⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4034,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1268,(R u123 Z2212 123),Z3324⟩,⟨⟨(R u79 Z557 79),Z4121,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1508,Z2363,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),Z1798,(R u60 Z2664 60),Z3830⟩,⟨(R Z1072 u69 69),(R u40 Z2021 40),Z2932,Z3937⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4053,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u82 Z1325 82),Z2245,Z3434⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,(R Z1549 u96 96),(R u63 Z2394 63),Z3704⟩,⟨Z935,Z1852,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨Z1130,Z2077,(R u60 Z2966 60),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u98 Z2145 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4090,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1443 u96 96) u124 124),Z2309,Z3538⟩,⟨⟨(R u80 Z701 80),Z4166,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u98 Z1731 98),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R Z995 u28 28),(R u34 Z1911 34),Z2776,Z3906⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4021,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1241,(R Z2191 u59 59),Z3223⟩,⟨⟨(R u79 Z539 79),Z4108,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1495 u95 95) u125 125),Z2341,Z3595⟩,⟨(R (R u80 Z829 80) u96 96),Z1768,Z2624,Z3805⟩,⟨Z1033,(R (R Z2006 u104 104) u111 111),(R u40 Z2875 40),Z3924⟩⟩,⟨⟨⟨Z316,Z4039,Z316,Z316⟩,Z1280,(R u60 Z2226 60),Z3331⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4126,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u32 Z1514 32),Z2368,Z3642⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2680,Z3841⟩,⟨(R u18 Z1087 18),(R u40 Z2028 40),(R (R Z2938 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u80 Z387 80),Z4057,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1334 82),Z2258,Z3458⟩,⟨⟨(R u79 Z648 79),Z4144,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2435,Z3721⟩,⟨Z940,Z1862,Z2733,Z3879⟩,⟨(R (R Z1154 u31 31) u55 55),Z2091,(R u60 Z2977 60),Z3981⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
