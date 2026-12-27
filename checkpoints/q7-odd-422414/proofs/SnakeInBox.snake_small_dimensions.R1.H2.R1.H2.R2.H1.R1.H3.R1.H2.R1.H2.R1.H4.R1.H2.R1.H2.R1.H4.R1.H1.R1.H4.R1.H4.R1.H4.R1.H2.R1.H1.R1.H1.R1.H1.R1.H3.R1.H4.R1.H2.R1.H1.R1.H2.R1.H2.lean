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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 729161) (lf 139104664576181) (lf 15704342595)) (node (lf 10478164998020038606860) (lf 7852466261) (lf 3424567) (lf 10478164998020038606860)) (node (lf 12684992683) (lf 123709890977997) (lf 3506547) (lf 12684992683)) (node (lf 33539064487963) (lf 1049465172316979368) (lf 123155772080156) (lf 33539064487963))) (node (node (lf 1663147) (lf 1679437) (lf 25233784920) (lf 15369683030)) (node (lf 319523) (lf 119311441748167) (lf 3178821) (lf 319523)) (node (lf 96218677297294) (lf 6510338127) (lf 3539325) (lf 96218677297294)) (node (lf 68723570860085) (lf 68726792478765) (lf 15704342563) (lf 68723570860085))) (node (node (lf 5570224147) (lf 13893189774) (lf 3219847) (lf 126458870415456)) (node (lf 30239724199943) (lf 5973286937) (lf 3440987) (lf 30239724199943)) (node (lf 1466419) (lf 133056343867619) (lf 119856431841296) (lf 1466419)) (node (lf 1135011022027194524) (lf 1974385) (lf 133052584837166) (lf 1135011022027194524))) (node (node (lf 14429905047) (lf 7584096273) (lf 3260709) (lf 133056342933606)) (node (lf 32438747504683) (lf 120960977617050) (lf 3342697) (lf 32438747504683)) (node (lf 7852171285) (lf 1612345298024710182) (lf 119856968712216) (lf 7852171285)) (node (lf 1745101) (lf 1666395641519685682) (lf 113262180548666) (lf 1745101)))) (node (node (node (lf 2617434119) (lf 15638143177) (lf 1103514964915290292) (lf 119860592590926)) (node (lf 1269903) (lf 16443416787) (lf 3391803) (lf 1269903)) (node (lf 1433647) (lf 139103053766861) (lf 3252619) (lf 1433647)) (node (lf 1414163272302936090) (lf 1630362445917470794) (lf 128653330300956) (lf 1414163272302936090))) (node (node (lf 43433863536647) (lf 761933) (lf 1711436585663037500) (lf 133055269191766)) (node (lf 368681) (lf 14430134423) (lf 3342661) (lf 368681)) (node (lf 3288719377) (lf 1843297) (lf 3441023) (lf 3288719377)) (node (lf 4094009373) (lf 68726792233005) (lf 100067235512366) (lf 4094009373))) (node (node (lf 46732801122323) (lf 7583948877) (lf 3416479) (lf 138553498501216)) (node (lf 88859811084653856798556166) (lf 123709622395033) (lf 3440993) (lf 88859811084653856798556166)) (node (lf 63225878454323) (lf 860261) (lf 126453501706256) (lf 63225878454323)) (node (lf 21475328048) (lf 7584161841) (lf 113261912113206) (lf 21475328048))) (node (node (lf 1269787) (lf 63227623530515) (lf 3211559) (lf 138554169589866)) (node (lf 10994520702001000833058) (lf 53332555817045) (lf 3178861) (lf 10994520702001000833058)) (node (lf 16443220149) (lf 128108608413863) (lf 128653061865496) (lf 16443220149)) (node (lf 56630687899719) (lf 16309313747) (lf 12483076154) (lf 56630687899719)))) (node (node (node (lf 22541666230281) (lf 12175256455500821782594) (lf 1892567) (lf 126457662455886)) (node (lf 1286289) (lf 16443482325) (lf 3350935) (lf 1286289)) (node (lf 1360113478899417102) (lf 139103322218701) (lf 3449251) (lf 1360113478899417102)) (node (lf 103366643826842) (lf 130307900334283) (lf 11677319203) (lf 103366643826842))) (node (node (lf 113811198713999) (lf 15906480331) (lf 139104597410012) (lf 15369715802)) (node (lf 1876137) (lf 6510288983) (lf 3490127) (lf 1876137)) (node (lf 7583703085) (lf 15101296856) (lf 83572547584016) (lf 7583703085)) (node (lf 139100906021045) (lf 132507057873101) (lf 117659421818926) (lf 139100906021045))) (node (node (lf 1237015) (lf 6510206993) (lf 3383707) (lf 16107044965)) (node (lf 126456052383911) (lf 52233044189211) (lf 3162467) (lf 126456052383911)) (node (lf 63225610002451) (lf 1908965) (lf 138548129792016) (lf 63225610002451)) (node (lf 614467) (lf 132506990739632) (lf 12214640694) (lf 614467))) (node (node (lf 14698127515) (lf 120410953392339) (lf 3391789) (lf 14698127515)) (node (lf 12550791339) (lf 68725718605853) (lf 3285391) (lf 12550791339)) (node (lf 170427993702422) (lf 7047274569) (lf 10469269532) (lf 170427993702422)) (node (lf 98531217785703672605851654) (lf 8389566579) (lf 131953878499386) (lf 98531217785703672605851654)))) (node (node (node (lf 1400975) (lf 129207314800843) (lf 7852597337) (lf 138552290541646)) (node (lf 1843345) (lf 12617996333166656897046) (lf 3473729) (lf 1843345)) (node (lf 792729753094504590) (lf 139103053652125) (lf 3375485) (lf 792729753094504590)) (node (lf 4094124085) (lf 129207784521898) (lf 14362001443) (lf 4094124085))) (node (node (lf 13892968591) (lf 12322848423038629232654) (lf 3129438) (lf 133055537627226)) (node (lf 125356406571176) (lf 5973385241) (lf 3490135) (lf 125356406571176)) (node (lf 132503030849709) (lf 106994141352965631956762658) (lf 100065222246416) (lf 132503030849709)) (node (lf 139100905906333) (lf 139104396091597) (lf 15369355310) (lf 139100905906333))) (node (node (lf 47832446984199) (lf 7583932433) (lf 3375389) (lf 16912449637)) (node (lf 11879653543) (lf 121510733439179) (lf 3424615) (lf 11879653543)) (node (lf 133053122248883) (lf 57731273252903) (lf 102264782405656) (lf 133053122248883)) (node (lf 11953940565911115726914) (lf 64329148555347) (lf 131953610063926) (lf 11953940565911115726914))) (node (node (lf 1794203) (lf 133055269994707) (lf 3522863) (lf 1794203)) (node (lf 4094042157) (lf 53332555702301) (lf 3482023) (lf 4094042157)) (node (lf 12282290327) (lf 108807456308923179341512744) (lf 10469531676) (lf 12282290327)) (node (lf 126458200129735) (lf 8389566549) (lf 14362001475) (lf 126458200129735))))) (node (node (node (node (lf 4764803079) (lf 860233) (lf 139104664330421) (lf 16107044931)) (node (lf 14832607389) (lf 7852499029) (lf 3473719) (lf 14832607389)) (node (lf 12685025453) (lf 139103322218715) (lf 3539315) (lf 12685025453)) (node (lf 32439015923739) (lf 1925227) (lf 10469810204) (lf 32439015923739))) (node (node (lf 24740957921293) (lf 630859) (lf 2072701) (lf 126458199326806)) (node (lf 352291) (lf 14564384979) (lf 3195205) (lf 352291)) (node (lf 1450033) (lf 6376087639) (lf 3359103) (lf 1450033)) (node (lf 68723570860061) (lf 59930564993069) (lf 16107044899) (lf 68723570860061))) (node (node (lf 5570453523) (lf 13893157006) (lf 3293443) (lf 128657893703776)) (node (lf 56628540203047) (lf 123709622509781) (lf 3490139) (lf 56628540203047)) (node (lf 32439284441139) (lf 133056612303075) (lf 123154966773776) (lf 32439284441139)) (node (lf 21475328048) (lf 7584194665) (lf 138550143057966) (lf 21475328048))) (node (node (lf 117659959230615) (lf 1728595) (lf 3309861) (lf 138553901154406)) (node (lf 58827026571307) (lf 120960977551514) (lf 3359083) (lf 58827026571307)) (node (lf 11363716799950764785684) (lf 15638257891) (lf 123155503644696) (lf 11363716799950764785684)) (node (lf 1876181) (lf 1666395090623021106) (lf 117660227125306) (lf 1876181)))) (node (node (node (lf 4764917767) (lf 1663051) (lf 1990887) (lf 123159127523406)) (node (lf 1237135) (lf 14832836821) (lf 3440955) (lf 1237135)) (node (lf 26941189349415) (lf 139103053766813) (lf 3375481) (lf 26941189349415)) (node (lf 1414162721943142426) (lf 1630362445917470762) (lf 131951865233436) (lf 1414162721943142426))) (node (node (lf 1187983) (lf 893005) (lf 1711436585662906428) (lf 138552827412566)) (node (lf 10773348927599370633250) (lf 14430036119) (lf 3162439) (lf 10773348927599370633250)) (node (lf 7583703087) (lf 6510321753) (lf 3473791) (lf 7583703087)) (node (lf 8389107757) (lf 110016382146554406048989228) (lf 102266258800686) (lf 8389107757))) (node (node (lf 29139004497941) (lf 6510207049) (lf 3449251) (lf 15435874405)) (node (lf 100617059377319) (lf 977398781112287384) (lf 3490145) (lf 100617059377319)) (node (lf 63225475784723) (lf 893029) (lf 128652524994576) (lf 63225475784723)) (node (lf 2621488) (lf 1657386792527921200) (lf 117659958689846) (lf 2621488))) (node (node (lf 50031738724379) (lf 63228026216531) (lf 3309863) (lf 133057014022256)) (node (lf 10994736874783114616866) (lf 53332555817037) (lf 3244397) (lf 10994736874783114616866)) (node (lf 9002857885867424759956) (lf 15503777959) (lf 131951596797976) (lf 9002857885867424759956)) (node (lf 56630687948871) (lf 16309182643) (lf 15369453626) (lf 56630687948871)))) (node (node (node (lf 40133852274697) (lf 120410416455883) (lf 1892535) (lf 128656685744206)) (node (lf 1843357) (lf 16443416725) (lf 3375425) (lf 1843357)) (node (lf 1360113478899384334) (lf 123709890863261) (lf 3539321) (lf 1360113478899384334)) (node (lf 103366643761306) (lf 129758144512202) (lf 12214255651) (lf 103366643761306))) (node (node (lf 1433743) (lf 15906611405) (lf 139104597409980) (lf 126458467762266)) (node (lf 1482925) (lf 5973401625) (lf 3162451) (lf 1482925)) (node (lf 3288670225) (lf 1859683) (lf 85771570872336) (lf 3288670225)) (node (lf 139100906021037) (lf 132507057873069) (lf 119858445107246) (lf 139100906021037))) (node (node (lf 30238247673875) (lf 7583948817) (lf 3162391) (lf 16108003440)) (node (lf 3288670247) (lf 12765570287955625001034) (lf 3309923) (lf 3288670247)) (node (lf 102816619602099) (lf 1941733) (lf 85772107743256) (lf 102816619602099)) (node (lf 680003) (lf 16175169712) (lf 15369420854) (lf 680003))) (node (node (lf 12550643867) (lf 133605361361107) (lf 3359023) (lf 12550643867)) (node (lf 129205167055019) (lf 68725987057749) (lf 3375473) (lf 129205167055019)) (node (lf 170427993604118) (lf 7047274537) (lf 95667980976156) (lf 170427993604118)) (node (lf 118211393167559) (lf 7852679253) (lf 133053390143546) (lf 118211393167559)))) (node (node (node (lf 1663119) (lf 14698537163) (lf 206715971502168) (lf 119861129461846)) (node (lf 15100780697) (lf 12617969311018801217558) (lf 3506497) (lf 15100780697)) (node (lf 96768768688294) (lf 9298154428528259072156) (lf 3391869) (lf 96768768688294)) (node (lf 4094124077) (lf 1941613) (lf 14630469667) (lf 4094124077))) (node (node (lf 3288473613) (lf 113813078204559) (lf 3162371) (lf 138553095848026)) (node (lf 1368103) (lf 6510288969) (lf 3539287) (lf 1368103)) (node (lf 132503030849705) (lf 106994141370980030466244642) (lf 102264245534736) (lf 132503030849705)) (node (lf 851282596235411612) (lf 139104396091565) (lf 126455514972206) (lf 851282596235411612))) (node (node (lf 10256777027746147745798) (lf 7584096329) (lf 3391773) (lf 16913309820)) (node (lf 15637749927) (lf 121510733439131) (lf 3457383) (lf 15637749927)) (node (lf 1482805) (lf 1612345848116297798) (lf 10201096216) (lf 1482805)) (node (lf 1679561) (lf 64329148555315) (lf 133053121708086) (lf 1679561))) (node (node (lf 14698373275) (lf 133055538430163) (lf 3391797) (lf 14698373275)) (node (lf 7315267629) (lf 68725987057693) (lf 3359091) (lf 7315267629)) (node (lf 101717040857240) (lf 132506789404873) (lf 113260167282716) (lf 101717040857240)) (node (lf 1646665) (lf 7852433461) (lf 14630469699) (lf 1646665))))) (node (node (node (node (lf 1543626759) (lf 14564270279) (lf 1135041812513980628) (lf 16241279043)) (node (lf 8117414155484147122316) (lf 14564368595) (lf 3522871) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 123709890977949) (lf 3277173) (lf 15906250925)) (node (lf 1414163272303001642) (lf 59930565173291) (lf 15369207836) (lf 1414163272303001642))) (node (node (lf 1171471) (lf 6241755211) (lf 68727329235005) (lf 128657222615126)) (node (lf 417827) (lf 14564384967) (lf 3227973) (lf 417827)) (node (lf 3288719405) (lf 6376087631) (lf 3383707) (lf 3288719405)) (node (lf 4094074909) (lf 68727060930637) (lf 16241279011) (lf 4094074909))) (node (node (lf 1220629) (lf 113813011087502) (lf 3326211) (lf 131956428636256)) (node (lf 56628540137479) (lf 123709622509769) (lf 3318163) (lf 56628540137479)) (node (lf 63225610018867) (lf 1876069) (lf 9664503824) (lf 63225610018867)) (node (lf 21475328048) (lf 62129722695729) (lf 102266795671606) (lf 21475328048))) (node (node (lf 1261056275853262868) (lf 50033618231379) (lf 3326245) (lf 131957099724906)) (node (lf 58827831877675) (lf 120410617757850) (lf 3391851) (lf 58827831877675)) (node (lf 12685058227) (lf 128108608643239) (lf 15369175064) (lf 12685058227)) (node (lf 125358554317000) (lf 16443662563) (lf 119859250413626) (lf 125358554317000)))) (node (node (node (lf 4765048839) (lf 58829174317131) (lf 1990871) (lf 13825253454)) (node (lf 10335993998) (lf 16443449557) (lf 3473723) (lf 10335993998)) (node (lf 26941189349391) (lf 139103322218709) (lf 3408249) (lf 26941189349391)) (node (lf 846779546229620890) (lf 1630362445917274154) (lf 133051376877596) (lf 846779546229620890))) (node (node (lf 11745239183) (lf 7315628109) (lf 1711436585126035516) (lf 123159932829786)) (node (lf 1417385) (lf 972895731106496662) (lf 3211591) (lf 1417385)) (node (lf 62125695688721) (lf 1585320401457348696) (lf 3506559) (lf 62125695688721)) (node (lf 8389107741) (lf 110016824881924623227781164) (lf 11677491246) (lf 8389107741))) (node (node (lf 46731190542357) (lf 7583948873) (lf 3482023) (lf 15436914790)) (node (lf 127005338443943) (lf 1794139) (lf 3514795) (lf 127005338443943)) (node (lf 32439284424723) (lf 958565) (lf 131951059927056) (lf 32439284424723)) (node (lf 21475328048) (lf 132507057856689) (lf 119858981978166) (lf 21475328048))) (node (node (lf 1286299) (lf 50033618214931) (lf 3162411) (lf 138554572243056)) (node (lf 102816082665643) (lf 68725987057755) (lf 3309933) (lf 102816082665643)) (node (lf 1499191) (lf 1908841) (lf 133051108442136) (lf 1499191)) (node (lf 56630687883271) (lf 1099011914909499570) (lf 126456320278586) (lf 56630687883271)))) (node (node (node (lf 1400973) (lf 129206509478091) (lf 1761463) (lf 131955220676686)) (node (lf 1253521) (lf 1761367) (lf 3408193) (lf 1253521)) (node (lf 1360112928808026126) (lf 139103322218653) (lf 3187075) (lf 1360112928808026126)) (node (lf 102816283967642) (lf 129758144512170) (lf 12482723875) (lf 102816283967642))) (node (node (lf 1695887) (lf 1695823) (lf 139104597278908) (lf 128657491050586)) (node (lf 1876141) (lf 6510288981) (lf 3359063) (lf 1876141)) (node (lf 7583703081) (lf 63229100089443) (lf 9663963152) (lf 7583703081)) (node (lf 139100906021021) (lf 139104127639757) (lf 123156980039726) (lf 139100906021021))) (node (node (lf 30238247673863) (lf 7584096333) (lf 3375385) (lf 16241279077)) (node (lf 7046832169) (lf 12765570287955625000986) (lf 3342691) (lf 7046832169)) (node (lf 133603213615283) (lf 2007269) (lf 95667712540696) (lf 133603213615283)) (node (lf 811075) (lf 16175136944) (lf 126456051843126) (lf 811075))) (node (node (lf 14698127515) (lf 133605361377491) (lf 3440943) (lf 14698127515)) (node (lf 15772016811) (lf 53332555767837) (lf 3441009) (lf 15772016811)) (node (lf 100617327796375) (lf 7584161865) (lf 100066027552796) (lf 100617327796375)) (node (lf 127007486189767) (lf 7852679221) (lf 138550948364346) (lf 127007486189767)))) (node (node (node (lf 1400987) (lf 15772278987) (lf 25233883240) (lf 123159664394326)) (node (lf 15100780689) (lf 12617996333166656798742) (lf 3522881) (lf 15100780689)) (node (lf 96768768688270) (lf 6510338139) (lf 3416479) (lf 96768768688270)) (node (lf 4094124061) (lf 68727060930667) (lf 15033172003) (lf 4094124061))) (node (node (lf 1812127763) (lf 13893189830) (lf 3187075) (lf 15033213024)) (node (lf 30239724216359) (lf 53332287234073) (lf 3359067) (lf 30239724216359)) (node (lf 132503030849681) (lf 133606435250403) (lf 113259361976336) (lf 132503030849681)) (node (lf 1135011022429913244) (lf 8855504637150434525356) (lf 128654538260526) (lf 1135011022429913244))) (node (node (lf 12282175639) (lf 6510157841) (lf 3178789) (lf 128658296356966)) (node (lf 15637815465) (lf 120960977617098) (lf 3506535) (lf 15637815465)) (node (lf 4094074931) (lf 1612345848116297766) (lf 113259898847256) (lf 4094074931)) (node (lf 1745097) (lf 1666395641519816786) (lf 138550679928886) (lf 1745097))) (node (node (lf 14698373275) (lf 6241820755) (lf 3359031) (lf 14698373275)) (node (lf 7315365933) (lf 68725718491165) (lf 3391859) (lf 7315365933)) (node (lf 101717040758936) (lf 132506789404841) (lf 117658213859356) (lf 101717040758936)) (node (lf 5973286983) (lf 112434676543674628493180980) (lf 15033172035) (lf 5973286983))))) (node (node (node (node (lf 4764852231) (lf 15638012103) (lf 1135041812513980596) (lf 117661569302606)) (node (lf 1269911) (lf 14832804051) (lf 3359035) (lf 1269911)) (node (lf 15906349229) (lf 139103053766869) (lf 3342709) (lf 15906349229)) (node (lf 1414163272303001626) (lf 59930564976683) (lf 126454307012636) (lf 1414163272303001626))) (node (node (lf 43433863553039) (lf 7315497035) (lf 1711436585663037532) (lf 131955757547606)) (node (lf 811043) (lf 14430134471) (lf 3293509) (lf 811043)) (node (lf 3288719401) (lf 6376054863) (lf 3408255) (lf 3288719401)) (node (lf 8389107765) (lf 68727060930605) (lf 16912449571) (lf 8389107765))) (node (node (lf 15944596496403) (lf 6510207053) (lf 3350935) (lf 133055940280416)) (node (lf 88858040197222780681601030) (lf 123709622493337) (lf 3375457) (lf 88858040197222780681601030)) (node (lf 32439150206995) (lf 827491) (lf 15369109520) (lf 32439150206995)) (node (lf 2621500) (lf 7584194609) (lf 12214362166) (lf 2621500))) (node (node (lf 1261056275853262856) (lf 63227757764691) (lf 3162407) (lf 133056611369066)) (node (lf 58827831894059) (lf 1810525) (lf 3457387) (lf 58827831894059)) (node (lf 16443154611) (lf 15638257831) (lf 126454038577176) (lf 16443154611)) (node (lf 1630279) (lf 16443662547) (lf 123157785346106) (lf 1630279)))) (node (node (node (lf 13745036271623) (lf 58829979639883) (lf 1990839) (lf 15369617486)) (node (lf 1286297) (lf 14564368533) (lf 3522875) (lf 1286297)) (node (lf 1360113478899417126) (lf 123709890928797) (lf 3424633) (lf 1360113478899417126)) (node (lf 103366643826858) (lf 1630361895557480490) (lf 138548935098396) (lf 103366643826858))) (node (node (lf 13892722831) (lf 14832738507) (lf 139104127525053) (lf 14630559834)) (node (lf 1482921) (lf 1777753) (lf 3244363) (lf 1482921)) (node (lf 3288702993) (lf 15101305049) (lf 3539327) (lf 3288702993)) (node (lf 103916399665309) (lf 139104396091627) (lf 113261375242286) (lf 103916399665309))) (node (node (lf 116558702772373) (lf 7584096335) (lf 3547567) (lf 15705350250)) (node (lf 127005875364007) (lf 52233044189267) (lf 3539297) (lf 127005875364007)) (node (lf 63225878470707) (lf 1876195) (lf 133050571571216) (lf 63225878470707)) (node (lf 581699) (lf 16175169768) (lf 123157516910646) (lf 581699))) (node (node (lf 12550643867) (lf 102157552558725185994768402) (lf 3309867) (lf 138554706460786)) (node (lf 129205167038635) (lf 53332555816989) (lf 3342701) (lf 129205167038635)) (node (lf 170427993702438) (lf 7584161895) (lf 138548666662936) (lf 170427993702438)) (node (lf 98530627489893313900199942) (lf 2007157) (lf 128655343566906) (lf 98530627489893313900199942)))) (node (node (node (lf 1269903) (lf 129207314784459) (lf 133056343752886) (lf 133054732320846)) (node (lf 1843353) (lf 12617996333166656897094) (lf 3440961) (lf 1843353)) (node (lf 96218744414351) (lf 139103053717661) (lf 3219847) (lf 96218744414351)) (node (lf 1548349) (lf 129758144315562) (lf 13825064995) (lf 1548349))) (node (node (lf 13892968591) (lf 5302214727) (lf 139104060407996) (lf 131956025983066)) (node (lf 1876149) (lf 53332287332377) (lf 3424599) (lf 1876149)) (node (lf 7583703057) (lf 106993846205060452603936802) (lf 95667175669776) (lf 7583703057)) (node (lf 139100905971869) (lf 139104127639725) (lf 11677769774) (lf 139100905971869))) (node (node (lf 47832447000599) (lf 6510190609) (lf 3424537) (lf 16242221170)) (node (lf 7046766601) (lf 12765570287955624935450) (lf 3359079) (lf 7046766601)) (node (lf 133603213631667) (lf 1892455) (lf 100065759117336) (lf 133603213631667)) (node (lf 630857) (lf 1990771) (lf 128655075131446) (lf 630857))) (node (node (lf 1532059) (lf 119861130461395) (lf 3457327) (lf 1532059)) (node (lf 15772115115) (lf 68725987057741) (lf 3457393) (lf 15772115115)) (node (lf 12282388631) (lf 7584161833) (lf 102265050841116) (lf 12282388631)) (node (lf 127008023109831) (lf 68727329415221) (lf 13825065027) (lf 127008023109831)))) (node (node (node (lf 1663131) (lf 15772377291) (lf 25233883224) (lf 14362124374)) (node (lf 123155772539024) (lf 12617996332616565440534) (lf 3547567) (lf 123155772539024)) (node (lf 96768768655502) (lf 6510338135) (lf 3441021) (lf 96768768655502)) (node (lf 8389107771) (lf 62129722712109) (lf 15435874339) (lf 8389107771))) (node (node (lf 3422740499) (lf 113813011087502) (lf 3195139) (lf 15369764960)) (node (lf 56628540153895) (lf 6510288921) (lf 3391835) (lf 56628540153895)) (node (lf 797232803100295312) (lf 128658297356515) (lf 117657408552976) (lf 797232803100295312)) (node (lf 1135011022429847708) (lf 9298226494919463764140) (lf 131953073193006) (lf 1135011022429847708))) (node (node (lf 14429659287) (lf 7583899665) (lf 3195173) (lf 131956831289446)) (node (lf 1400875) (lf 990912328639266970) (lf 3211625) (lf 1400875)) (node (lf 7852236853) (lf 1612345848116068390) (lf 117657945423896) (lf 7852236853)) (node (lf 1876169) (lf 1666395641519816754) (lf 12482797626) (lf 1876169))) (node (node (lf 10478164998020038606868) (lf 7852433491) (lf 3408183) (lf 10478164998020038606868)) (node (lf 90673421238059478307651596) (lf 123709890978005) (lf 3424627) (lf 90673421238059478307651596)) (node (lf 33539064487979) (lf 132506789159081) (lf 119857237147676) (lf 33539064487979)) (node (lf 7047028807) (lf 139104664576213) (lf 15435874371) (lf 7047028807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c609b812b0a6d 0x19ce0e781d506b5 0x19d605080a706b9 0x11d226bc52509ad) (w 0x6412046778a22 0x19ee1b786408cf3 0x15aa33ec5250925 0x90233fc645057e)) (q (w 0x113c24e46818062 0x1a0e0348190893b 0x125c342c5110a1d 0x1a260e5841d0d0f) (w 0x13d6287851109e9 0x11ca345c1370395 0x1444264468d8a4a 0x106a348c50f0d1f))) (q (q (w 0x148c21c469386de 0x1494291469588a2 0x1a6621c84c70d2f 0x118a34dc525090d) (w 0x76405584a7098a 0x1a7e22684da8d3b 0x1a5c28546a186c2 0x1a4c351c4390d2f)) (q (w 0x1a9e285841c8d4b 0x72c354c67d08e5 0x1ab610c82dc8d57 0x902357c1f70479) (w 0x1ace17186b1802e 0x4ac0e546b58436 0x18dc177858a8d6f 0x1aee29684388d73)))) (q (q (q (w 0x162a35ec1e70489 0x79c12146bf833a 0x1b0e01c811e8d83 0x1b1618e831f0c35) (w 0x1b1430e83230c59 0x1b1e07381108d8b 0xe02364c0610119 0x7121b4c20706d2)) (q (w 0x43c35486cb833e 0x108427a83ca8d9b 0x1a0e0cb868289eb 0xf3a367c69b0925) (w 0xe42e446d1875e 0x133426546d38b52 0x12c224dc49b0997 0x112c24044b1899a))) (q (q (w 0x146c28e84948dab 0x12f236cc1c90daf 0x147424444bd8a4a 0x1b7625e85188db7) (w 0x1b7e31d83230c55 0x792370c5290871 0x1822371c311061a 0x186a372c5b30072)) (q (w 0x11da373c325064e 0x126408986e9889a 0x1bb601a860a8dd7 0xc7c377c0350c0d) (w 0xc9c30e46f18dda 0x1bc637886f38642 0x1bd630580390b69 0x1bde2e583230b99))))) (q (q (q (q (w 0x1be631083230c61 0xc9419380790c35 0x18fc18e86308df7 0x192418e863a8dfb) (w 0x1c06292847c8dff 0x124a381c687083d 0x1c1e0b987058e02 0x1c261a983550861)) (q (w 0x12d2385c511096d 0x13e4295470d8a4a 0x44c21c84770e1f 0x11e6227847888ef) (w 0x172a184c30903c9 0x146a388c5cf0562 0x19f425a47138a3a 0x1c5e01c808c8e2b))) (q (q (w 0x2e238cc0390239 0x12840ec471b8c42 0x1c7e32d80b88e3b 0x1192390c1790241) (w 0x722223c0ab088e 0xcc2d744658936 0xcc0464723806a 0x1c9e36d847e8e4b)) (q (w 0x722394c33d0729 0x147425f472b8dd6 0x1cb63718330897f 0x1202397c1f30485) (w 0x6742c746778cee 0x19f42914731833e 0x161a291c4390392 0x17ca33ec5ed033a)))) (q (q (q (w 0x170a399c58d033a 0xd7a39ac573035a 0xcd4321473786de 0x14b6266852c8e73) (w 0x13da39dc20907a9 0xac42d8473d889a 0x1924178862c8e7f 0x149427147418b02)) (q (w 0x1d0e03c808c89c7 0x6223a2c36d07a9 0x5ea3a3c451090e 0x72a0bdc17d015e) (w 0xe14214417d8252 0x4a437581ca870b 0x23a4c0c30dd7 0x191221ec43d0876))) (q (q (w 0x144427f474b87aa 0xdb433d874a8e9b 0x13ec228850b083a 0x190c320833507be) (w 0x13ea3a5c64907e2 0xe6c1e9474f8a4a 0x30c37585408ea3 0xc7430486e5005e)) (q (w 0x71a3a9c0250642 0x6b43aac42b0dae 0x15ec3acc2fb0eaf 0x13f428e847e8eb7) (w 0x8f415382e48ebb 0x1d8628584208ebf 0x143c215844b0a3d 0x1d9600c81948ec7)))))) (q (q (q (q (q (w 0x14fa3b3c21b05c9 0xefa3b4c54f081a 0x1034330476b86a6 0x102c314476d8822) (w 0x14323b7c76d0c46 0x1074213850d8e26 0x23415487668ee3 0x1af23b9c0790ecf)) (q (w 0x124c0e346bd8416 0x71c36781868eeb 0x19de33b816e8d9f 0x1dde0a780e7022a) (w 0x1de601786eb0a7d 0x1dee30583250c59 0x1df63b2803500f6 0x117421dc5150875))) (q (q (w 0x38c3bfc0ab0002 0x1e0e1b6841c8f03 0x191c3bb877d0bcd 0x107a3bec141004a) (w 0x10fc00043f387e6 0x7bc256843f8882 0xd840e781ff0016 0x120426c817306ba)) (q (w 0xc7c19084750896 0xbc29d4441866a 0x1dc0ca47858bc2 0x37c37583210f0a) (w 0x1ddc0a88441022a 0x2960a080a5004a 0x185c01786eb0ed1 0x1df4190831f014a)))) (q (q (q (w 0xd430940a5804a 0x294220c6430642 0x1da615f841e814b 0x9418f87790c0d) (w 0x1bcc376840d0de6 0x1d2a052c0a5081a 0x1bcc376474b86ae 0x1d2c323840d0eef)) (q (w 0x112c23a81130246 0x94052816f0902 0x1de60cb81c68e97 0x124c03b877d8326) (w 0x45406f847d08a2 0x5bc240844b08ea 0x152a3c3c025014a 0x94309802f0dd6))) (q (q (w 0x1bac3c247898642 0x4543c480e70f0e 0x5bc240844b08ea 0x1d2c1908025014a) (w 0x11d628e84fc814b 0x1c8a240c0330b69 0x294240c4810642 0xf7c3ae8170814b)) (q (w 0x294061848089fb 0x19042088776814b 0xc843774723814a 0xd4308474b863e) (w 0x1d2e190874b0822 0x1c8a3aec12307a5 0x18aa052c0a50e96 0x1d2e3b7872387e2))))) (q (q (q (q (w 0x29420a80350b91 0x48c0e547878642 0xc7c3c386ee8f13 0x124c0be46ef8642) (w 0x173c20a87768f0f 0xf3a052c0a50dde 0x103c31446ef8736 0x10342ed478b8b96)) (q (w 0x7223c5c78b082a 0x1dba3c6c1110d52 0x86c120478f829e 0x1e4e1f883e08f23) (w 0x1b1437987910c15 0x1e5e22887748f2b 0x1e660c48487890e 0x1e5e0b9879708f9))) (q (q (w 0x181a3cac0a50f29 0x1b143ca831f0f22 0x1dca3cac0a50de6 0x1d6a3b9c795014a) (w 0x185a3adc3f10642 0x17223cdc6470642 0x19223cec5cf0642 0xb823cfc6190642)) (q (w 0x98c17385e700f6 0xf7c1ee842b029e 0x114422484fb0a36 0x6b40e38493092a) (w 0x190c3208581066a 0x10543ce84110eb6 0x1d6e206879b07e2 0x1e8619a814f09f9)))) (q (q (q (w 0x1e8e32186410bce 0x184c30887a10bc1 0x840c987a30642 0xaa417082e50106) (w 0x1d6c038808d00a2 0xfc420a879d0822 0xb92041c40d0f36 0x20c3cf475b8042)) (q (w 0x20e3ca80a50ee6 0x1dec18e83210c11 0x50401081948ee7 0x14415584fd048a) (w 0x10542e6806f011a 0x61a3bdc40d0c72 0x23422580690916 0x13f41ef805109fe))) (q (q (w 0x1dec2f2814f033e 0xcd41f887590afe 0x18d42e686330c72 0x10342088415063a) (w 0x10ac16881868eb3 0x112c28c848b033e 0xf7c27d84ff08a2 0x14427e42d1829e)) (q (w 0x191c20a85cf011a 0xb442f38077081a 0x1904321833507e2 0x1034323862d0822) (w 0x1dcc3ac84150b9e 0x2943ca80830dfe 0xaac01082448897 0x1dc04681950917))))))) (q (q (q (q (q (q (w 0xb442f3844b0282 0x191c316833507e2 0x1d6432185cf0c82 0x29404186ff0ee6) (w 0x1e542068411082a 0x2960a7818a8107 0x123a168c0c30229 0xfc4215444b889e)) (q (w 0x15ec3b3857c889f 0x2340288170891f 0x112423f814f003a 0xb4431944898912) (w 0x122227dc0250dca 0xaa43ad44898032 0x1d6600c84ff811a 0x1dee3ac819f0dfd))) (q (q (w 0x1a43bd819f0c55 0x53c24480a5030a 0x9e2052c0df063e 0xb94244c2e3050e) (w 0x178c10c807b0ef7 0xc8404186c50c0e 0x2943ac8795863e 0x2323acc01d07ae)) (q (w 0x1044319805f0ea6 0x144046479f863a 0x11f427d81730f43 0x1da4285845108e6) (w 0x30c03b879f0ac2 0x17941f880f30b66 0x10443ac86ff0c66 0xc7404180a50f2a)))) (q (q (q (w 0x2961eb80df0642 0x11ce36284150b99 0x13ee10c801d0ebd 0x90237fc4150b92) (w 0x743bd47598072 0x11cc37f86070432 0xc7404183d7014a 0x902052c31f0642)) (q (w 0x1bfe04182190de2 0x1d7e18f83210c0e 0x1d7c20684fb0c2d 0x13ee05283210106) (w 0x1e56362840d0c71 0x29618e80a509f6 0x195c10c83410731 0x30c1b044fb8c2e))) (q (q (w 0x1e8e03c82e48f3f 0x181c10c839907d2 0xd5c3ca84fb081a 0xc8418e80830ede) (w 0xd0227dc0a5063e 0x87c1cc4795869e 0x13ec1eb84110f2a 0x1d7e3af8083014a)) (q (w 0x10441a0821d0731 0x1d7c36286fd0ee6 0x20c05284fb07ae 0x53c0ca85e6814b) (w 0x1d242a144fb8282 0x234012802f0dea 0x173c3b982350deb 0x1b142088641082a))))) (q (q (q (q (w 0x874122475f814a 0x1bb611a82ab0dda 0x1e9600e801f0731 0x10343ca86ed0ebe) (w 0x20c36287730822 0x864120475f814a 0x1ea603c875e8f4f 0x173a3c4c78907a9)) (q (w 0x1034323841509f6 0x6400d839889f7 0x104420687950f57 0x1dde05287770106) (w 0xaa437986ff0c15 0xb943bb80a5011a 0x1d7c10f875f0f52 0xc7c30340838106))) (q (q (w 0x1c140b740a58c16 0x1d7e13086148dff 0xe523bbc36f0841 0x113424c47a9875e) (w 0x87c10e87728f5b 0x1ec61f784308f5f 0x1ece05d80df0241 0x53c367c19d0d9d)) (q (w 0x1ede2f385810f6b 0x13de0e587ad09ed 0x1eb61f781970869 0x1ee62f087b50af5) (w 0xf8a3ddc3af0861 0x98429f47bd829e 0x103c20983408f7f 0x18cc3a982408f83)))) (q (q (q (w 0x10443b9831d08e6 0xe623a9c7af0d8a 0x1bf42088341003a 0x1bd4362840d0f5e) (w 0x173c3b986ed046a 0x1b142088641082a 0xc1c18446ed8ea6 0xc2601a8240860f)) (q (w 0xa9c3d146f58f5e 0x1ebc3d186ec854f 0xb6c154808c8dfb 0x1bf637686fd0ea7) (w 0x10543ce83210f6d 0x1a420686f50f36 0x1bf4171807100f6 0x1c43dc86ed0f5e))) (q (q (w 0x1bf4171806900f6 0x1054206879d0f36 0x1bb637a86ed0f5e 0xe62052c6f30149) (w 0x103437687950032 0x1ebc37a80a50822 0x71c38281708ddb 0x1d603a82e08de7)) (q (w 0xe6c3d846f58616 0x6c40ac46fd87ba 0x1d963b281930e0b 0x139a393c7270309) (w 0x123624684e789f2 0x40608081030239 0x34227cc0d90239 0x1ebe08e812101b2)))))) (q (q (q (q (q (w 0x7c12082a70ee5 0x61a153c2ab011a 0xc7423942ab829e 0x10543ce85cf0ece) (w 0x1ede1cd843088e7 0x1ee615382430ee5 0x11c06b80030f01 0x10841c7836102c2)) (q (w 0x136c03280670ed2 0x113422a850b09ca 0x11fc24184510892 0xafc061817308fa) (w 0x18442ae85af066a 0x184c2cb85f70c1a 0x1d9c37a848f0f36 0x1bb404183210f72))) (q (q (w 0x144105840d052a 0x1ebc239805f0552 0x104400f808d0042 0x1c140ca4003882a) (w 0xe6c07384330bce 0x11242728389071e 0x5c427e847f07de 0x191c27d85b5066a)) (q (w 0x1ebc00186430c82 0x105437680830042 0x144105840d0822 0xe00f8473011a) (w 0xb9206bc51d09c9 0x1e40b0c08d0552 0xa9c00182450ee6 0x624246838a8007)))) (q (q (q (w 0xc12080a4848b 0x112604a853e854f 0x1b14052821b054d 0xdec1e740038006) (w 0x64c0da809e814b 0x11363788002854f 0x1d92228c0350f39 0x179a22ac40d082a)) (q (w 0xd422a85e10642 0x20e0018083002e 0x110406f844d01ce 0xf52220c0030dda) (w 0xa4421b44558246 0x1904190861088e7 0xb4406186768643 0xd43cd814f0642))) (q (q (w 0x10342088003004a 0x110422880190106 0x20e22684150006 0x9bc25085150965) (w 0x20c240426f83b2 0xfc430c40038006 0xb4618183308107 0xc862df81290a99)) (q (w 0xc82220c2b30841 0xc82226c1090256 0xe7421643218ce2 0x11f6142833088a3) (w 0x79414282870661 0x120628884d888ff 0xe02246c30103c9 0x123e1e783d301ba))))) (q (q (q (q (w 0x12ce16182c503c9 0x123226cc39b0eb9 0x1bf41c444e585fe 0x13ce38084f289f7) (w 0xb9227ec0f50241 0xc943184597843e 0x10ec25046778c1e 0x3c21dc1d90002)) (q (w 0x19c02680470026 0x5343bf401380ca 0xc942e4404d8286 0xc942b046c58b9a) (w 0xc8c30346ed8aba 0x183a378c6e70c12 0x4a307c621064e 0xa3421846f584b2))) (q (q (w 0x184c19386248dfb 0x14fc193853c8e0b 0x16bc19385b08ecb 0x189c19386148ecf) (w 0x1e6e06186228ee7 0x1e7630d806b0af9 0x1ee631183230c65 0x1f0e2d883230b65)) (q (w 0x1f162af83230ac1 0x18da3e3c0c30acd 0xcfa3e4c6270646 0x1194196433f869e) (w 0x1f2e10c823c88cb 0x107a3e6c3030869 0xfc434bc4390d2e 0x1f4634c832c8f9f)))) (q (q (q (w 0xb4c3e9c4bf0a4d 0x4403347d58872 0x103420883408023 0xb8400f82dc8683) (w 0x1f660d681c68faf 0xefa381c703038d 0xe741c443bf8466 0x9b4132843a8fb7)) (q (w 0x1f76091874484db 0xefa3efc1cb0842 0xefe1ea83cf020a 0x1ac227cc4f90241) (w 0x1a3c19647e1803e 0x93c2df468f896e 0x1f962e183af0fc7 0x1f9e254824b03b1))) (q (q (w 0x1f443f2c2ed0fc9 0x10e429684b88fd3 0x10e23f5c29d0a5b 0x6d42b945278a4e) (w 0x1fb617682ef0b86 0x146e28d851d0a4d 0xbb43e847ef884e 0x12a625481d88fe3)) (q (w 0x16d23f2c7e50659 0x1c3c26d47f38662 0x16fc1b7835b0872 0x1c3e01a808c89b7) (w 0x8f23fac6d70859 0x1fe620687f783f2 0x1fa23fdc4cd0971 0x18a3f4c73f064a)))))))) (q (q (q (q (q (q (q (w 0x15523fec08d012e 0xa7402b87ff812e 0x7ac35d84cd0972 0x16c43f485b5064a) (w 0x16cc3fc85af081a 0x200620785a90b76 0x62c401c44b0a5d 0xacc3ff418b8872)) (q (w 0x1fa42da8801100b 0x1fe42d7840d0b62 0x16d23d1c7a30b66 0x1fa639f82b30ffe) (w 0x15cc267849d0fb1 0x1d823fcc08f065a 0x1ffe1b787618d2a 0x127c24248018b7e))) (q (q (w 0x10e40b8852f090b 0x7ac3d0829c893f 0x1e9410e801b0b5e 0x201e02b849e8f4b) (w 0x14a428884b70f49 0x16ec20685b10872 0x1e8c1c8840d0f86 0xe4620685b10fd2)) (q (w 0x14a6157873f0fe5 0xe463d1821f0721 0xcc23d1c28d0661 0x25429b47a5855e) (w 0xe423f4c55504a2 0x25c16543918816 0x131c3f242cb8662 0x7ac14b84b50a4a)))) (q (q (q (w 0x94c29b47e58b5e 0x134428a84a09013 0x9341fc833b03b2 0x1374349835b0943) (w 0x12e429284cd0a16 0x7ac1b78297096a 0x11fe2dc847e896b 0x12d225cc36f06b5)) (q (w 0x12940ec42498492 0x1d9c2948248894b 0x8cc3fb85c30b5e 0x16442d68231076a) (w 0x16c42dd83830b6e 0x1cfc3ff42498b7e 0x1f0c3f985bb0b7e 0x7941398285050e))) (q (q (w 0x98c1eb85b90492 0x926206840b0722 0x1304169820b0fed 0x155225ac4b70a22) (w 0x12d414c80570ff2 0x1f9417685b10b52 0x12d62d885bb0e7e 0x1fca25bc735038d)) (q (w 0xa1c2d987c3096a 0x170c0f28273050a 0x103412483af0762 0xe44131840b081e) (w 0x82c1cb42498b72 0x8543fb439181be 0xc0416e44b583ca 0x129c0ec4217842e))))) (q (q (q (q (w 0x13062958438894f 0xb92261c4cd0985 0x200c21c44cd80fa 0x149635285be89bb) (w 0x16ea26dc4db0b75 0x123c2df45258a4a 0x14ae01083928a53 0x132419647e5872a)) (q (w 0x13740c347f385da 0x108434381c689bb 0x16bc10c87f68ff3 0x1ab417f85b49007) (w 0x1ab62d887c3063e 0x1f4e21c87d305a9 0x10342d888050ec1 0x123c2dd85bf06de))) (q (q (w 0x1fc2405c2490b72 0x103440585b50e7e 0x10cc0cb87f88fe3 0x16fc1b787f10b86) (w 0x16d439f85bb0492 0x16e4247840d1016 0x1f8c40147f18492 0x16cc206880b0b6a)) (q (w 0x9242dc848f0fe2 0x149425084da8fc7 0x7ac2db85910b5a 0x10c2250c5bf0b76) (w 0x1ab425a45258dc6 0x1a923f8c5b90ece 0x16c42dd85bf100a 0x10343f887e307de)))) (q (q (q (w 0x1a9612485b9091e 0x16cc1ff87f30b85 0x16bc10a821903ca 0x1a4c2878511049e) (w 0x1cfc29483ef0b72 0xf941c986a50b6a 0x16ec12485b90fc6 0x856205840d0fe2)) (q (w 0x8521f2c52d052d 0xd54202447f88fe 0x10261aa8408880b 0x101a1b4c35106d1) (w 0xd4c1de440786aa 0xe061a88380877b 0xde2075c0a301d5 0xd341fe43798692))) (q (q (w 0x8460e8821087fb 0xeb2063c0a1018d 0xd2c1d543ad8696 0x3a605180e88757) (w 0x7c2064c0a10191 0x73c0f741f1839e 0xce6053833883df 0xcea19bc0a7066d)) (q (w 0xcc27e433b814e 0x143e01a879089fb 0x9b2294c0a30f01 0x110c000426d83a6) (w 0x622280008887 0x2aa222c45d0155 0x1184055445d88be 0x2ae23180aa88bf)))))) (q (q (q (q (q (w 0x58a07fc47101fd 0x128c0ec416388f6 0x10e6297843883b3 0x3fa22dc51d08b5) (w 0x14740b140ff8a3a 0x115e288845682c7 0x12aa230c51509a1 0x145422944638a2a)) (q (w 0x119e28a846688a7 0x1172236c51508d9 0x145c0ec445d8a2e 0x11c628484a483b3) (w 0x110a22fc4f108bd 0x13142534443898a 0x6248800088f7 0xcda19cc1d50671))) (q (q (w 0x75419d433783aa 0xce61a383388677 0xcea19bc347066d 0xd3c1a1433b868e) (w 0xda606d83688687 0x8bc24787a50941 0xe4c2e187670b5e 0xfa429285b1096a)) (q (w 0x78411083e7081a 0xe0c1eb85b908fe 0x85620582150492 0x414056838107a9) (w 0x92624780ad8ed6 0x71a1c0c6950d4d 0x83c3ea447f833a 0xc4618883308923)))) (q (q (q (w 0x12861b883730d39 0xb52251c6950925 0x146425f842b0d06 0x90a252c6950a4e) (w 0x84c3fb44a7806a 0x1a5424987d88957 0x12fe2e184b58ae6 0x16e40f2830d061e)) (q (w 0x201a262c40d0f86 0xb1c1f685550282 0x13143d18331050a 0x16c420785a9067e) (w 0x10343e185b903ca 0x1f7c2df44c5842a 0x125c285842106de 0x5040b886d50e02))) (q (q (w 0xa342aa83ed00ae 0x16ec19882af058e 0x85420685b1067e 0x16e40f282ff04e6) (w 0x9ce20785a9098a 0xb4c062824d04d9 0x1aec24084c306be 0xdbc10781eb0dc2)) (q (w 0x123c3fb85bf0b5e 0x16e41738233045e 0x16a42dd85910b6e 0x9cc11085b1081e) (w 0x16f42d9840d0f86 0x9cc0f082cb042a 0xee42474215881a 0x85418082ca845f))))) (q (q (q (q (w 0x856206827303c2 0xf3c1ea81050ed5 0x10d408383bc849b 0x6ae0d5844684e7) (w 0x2022163c0991011 0x128c0e543bd813a 0x72c3438420898b 0xf3c091836d09a3)) (q (w 0x102c10a44f187a6 0x142624e81c6842b 0x10aa16ac6dd05a9 0xb9c39a87d90dae) (w 0x170c1f8830f0ae6 0x79410a85c1061a 0x128c0e3430d8b72 0x1ac16a842a8a23))) (q (q (w 0x7e412142d58346 0xc3419845158036 0x11d40a083e08a2f 0x10aa252c527094a) (w 0xfc417881ad0db2 0xfc417887568a3b 0x6b43b1841e8a4b 0x1442297c3f105e2)) (q (w 0x1a4e21a8683832e 0x13820e6c1970399 0x170a270c3790002 0x137c1bc46938d26) (w 0x1f3c349437988ba 0x145c157828d09bf 0x170418685b903ca 0x14942b94517842a)))) (q (q (q (w 0x170c3db83888d27 0xf6c24983f109c6 0x67436781c70e06 0x15cc10582150b82) (w 0x1ec03885bd0b56 0xb7417086ad00d2 0xa1414687c30ece 0x145c19882af0586)) (q (w 0xa3618685b903ca 0x124c186c19f038d 0xbc416a45178d2a 0x1a961f885c285ab) (w 0x1ab61d383a50d39 0x10c236bc1ad0e05 0xecc1e8427384e6 0x1b7633881ca8767))) (q (q (w 0x10223b1c169086d 0x27436e476b82d2 0x149421c8573093a 0x15cc091851c8a4b) (w 0xcc4119831307a6 0x170a28ec5250b7e 0x147414643118622 0xa3418882150b82)) (q (w 0x5040c843118b66 0x1a8c20d451d80d2 0xfc41d883cf06da 0x10c43b584368763) (w 0x1a8e2dc80b88a4b 0xc5e18b831903c9 0x1bf218cc44709dd 0x1b7629284ef8516))))))) (q (q (q (q (q (q (w 0x2aa37ec39d084d 0x3f41d5476b81a6 0x1fa21d5c4270856 0xdb43774781857e) (w 0xcac3c087d08f23 0x127434287de8f03 0x16fc21c86e10f47 0xf3a3c0c781049e)) (q (w 0xcf41c947b7840e 0x8b41128388867b 0x71c24d832c844b 0x11ec27683aa845b) (w 0x126e1f886fc8757 0x562232c19d08c9 0x6540acc19302ca 0x1f5610486d08dfb))) (q (q (w 0x1f8e07b80730325 0x1fa60f08279042d 0x1fc619882af0f9d 0xec23f9c7810b6a) (w 0x16d41468311055e 0x145c2e143118f02 0x67c29143b18b56 0x200e049831a8ff3)) (q (w 0xa342e087e90621 0x1242188c7810b6a 0xb9c18085b304d6 0xa3418885bd0fe2) (w 0x17042d887810b6a 0x1fa63f985c08623 0x1c4c3f9c7350855 0x1fa417383050a4e)))) (q (q (q (w 0x17041f887810b6a 0xabc26f47e98b86 0x20163c085b50662 0x9ac40282e70949) (w 0xfc42d887e90b66 0xc440ee84050b82 0x1fca188c5c30762 0x1faa1d8c2e7060a)) (q (w 0x16a4202c1eb00ae 0x1296205840f0b76 0x15523f4c1eb052d 0xcc415782c9094a) (w 0xc1425a44a5842a 0xc442d885c3094a 0x16ea252c7810b6a 0xb242058555080a))) (q (q (w 0xcc2164c215055e 0x103c2d482c91006 0x8540ee81db0b62 0x12943c085b50622) (w 0x1c4c1d887f0842b 0x17042e183f10a4e 0x16d404986928593 0x16d416485b30f02)) (q (w 0xb262e185c10f02 0x16d43ec83bd0ae5 0x170c21c849d0f02 0xb2210ac2150b7e) (w 0x93210ac215081a 0xf82164c1db06f6 0x9e43eb431184c6 0x137c1f786968763))))) (q (q (q (q (w 0x1e042da8331055e 0xdec3ca43bd8b82 0x10161d786d10fca 0xcd41c780df0ef9) (w 0x1a403585bb0b56 0x12742d882d70822 0x10e413584c301ae 0x83c24886bb0a4e)) (q (w 0x16cc18a857305ce 0x1e042da83bd0606 0x16fa252c5c1042a 0x12942de8405058e) (w 0x8542dc83bd0dc6 0x71a163c7810b6a 0x10e424e86970f5a 0xcc41578215077b))) (q (q (w 0xff2252c7810b6a 0x16f4282849104ca 0x4bc0af86d108be 0x71c1b680d50642) (w 0xacc34b84210396 0x25c04c85550a6e 0xf5c21185910b6e 0x1274370868505ce)) (q (w 0xc0c2d982c70872 0x1e042da8215094a 0x85420685b0842b 0x98c03a4215858e) (w 0x98c10584fa80eb 0x10da132c2e105c6 0x3a2163c3b70366 0xf72074c44508da)))) (q (q (q (w 0xcc222fc6e10e9a 0x6e4351446d85ce 0x10442d844a5836e 0x137e13587e8896b) (w 0x1a54263832d0b69 0x137e29684de89f7 0xbbc21a84a50ae5 0x8c416e450585ce)) (q (w 0x55c0c845ab8466 0x1a8e1dd84328d27 0x1df611e82050fed 0x7c21e4c3c90395) (w 0x7c614c82970016 0xed60f283b50a49 0xeae213822b0755 0x1aca1ccc6790731))) (q (q (w 0x1a4419644278432 0x12b412a81d88d23 0x1e0640085ba8d67 0x7ba3d6c1d90959) (w 0xdbc1ae800d0d66 0x16b42db85bf09b6 0x4d422344db842a 0x95425481cb0262)) (q (w 0xfd42c885ad0b6e 0x1a54249850b083a 0x16fc1b782b50576 0xeaa359c4110b76) (w 0xf042d685b70a32 0x170c1c183f10d2a 0xebc10e83928757 0xad415d83ab0727)))))) (q (q (q (q (q (w 0x16d42e084fb0d66 0x8542d785b90682 0xcd414a84da8757 0xad415d86e10902) (w 0x136e20885bb0fa2 0x13ee1b980bf06b9 0x124c20e836d0f11 0x136e34a84db0a16)) (q (w 0x11741d182230711 0x340f784ad03b2 0xfd420c835b06ba 0xaec15a84fb09b6) (w 0x149c24080d70fa2 0xeac2de83350dc2 0x105420885a90b76 0x16442d685b7052a))) (q (q (w 0xe8e2e085b5042a 0xe8c1d5c73f0fa1 0xd8c36843a38b6a 0xf0c0f3835a86c7) (w 0x136e0128242895b 0x1f6a1f2c1e707c9 0x87412042118422 0x1ace11883ce843b)) (q (w 0xebc3ea84ef03c9 0x1abc00d824289df 0x8c405646af83ee 0x1ace359824c815b) (w 0xf4a056c0ad091d 0x10341d54789875e 0x109a1d1c5b50746 0x8542d783a305ce)))) (q (q (q (w 0x109e285841e8757 0x794397c0350e5d 0x84c17085b904e2 0xbec2b9807105c6) (w 0x16cc10a85af05ce 0x16d41d185c305da 0x1f560f384a684e3 0x1aec3fd8075052e)) (q (w 0x8542d782710b62 0xbb42d982fb0ae6 0xe8c17385b50b86 0x1d61d185b50656) (w 0xc22138c02f0485 0xf3c1cd83890416 0x129c0f3835b06da 0x149c37080d70902))) (q (q (w 0x1e041c985bd066a 0x170425a85bb0f2a 0x12d610a85af00ea 0x1e061d1832b0b69) (w 0x142c20d44b5896a 0x1c7423181f08fd3 0x118e3fd850083e3 0x16fc12d852d03e1)) (q (w 0x7c610a85ad0b6e 0x16d41d182e905d6 0x16cc2e084b504d6 0x48c0e6450186ae) (w 0xdf428183d1093a 0x10dc1f784a507ba 0xe4c1d787bb0666 0xbbc2b982e70a02))))) (q (q (q (q (w 0x12d413585b50746 0x8542d785b30b82 0x79c138433380ea 0x1fec13082970a6e) (w 0x1e541c985bf0d76 0x1d410a85af0666 0x170425a826b0b6a 0xee429243338b66)) (q (w 0xdf422a41e183c2 0xfbc21a8505039a 0x12ec386849d084e 0xb9c25381e7052e) (w 0xbac174835703e2 0x17042d9826b0746 0x16bc2da8075096a 0xfc21d41cd842a))) (q (q (w 0xa5c1f1800b03d2 0x149c3fd84750532 0x7342dd83350d76 0x16b42db83330b7a) (w 0xe8c17482eb0b22 0x170425a826b0b6a 0xe8c2da832b0b66 0x1f5a0f4c3ab039b)) (q (w 0x7341d182e704c6 0x85425385ae83e3 0x7c420885b107ca 0x7c62da84110e7e) (w 0x35c23a87e104c9 0x7a42de83350a4e 0x73403a83a305ce 0x7c42dd82150b5e)))) (q (q (q (w 0x8bc0f240758b82 0x103428a87f6839b 0xa7402c826c83d3 0x7ec25381e7052e) (w 0x16c435d87fb03d2 0x103c205840d0b52 0x8542d785910b6e 0xe8c2d982eb00ea)) (q (w 0x108202cc7810b6a 0x1a5434284930792 0x1ad42d740758dc2 0x1641d182e7042a) (w 0x7a6135829880b3 0xe220f8c26b052d 0x1c0a0fdc35b0f22 0x24c02c422f87e2))) (q (q (w 0x1b8c1da4265897e 0x26433884c484db 0x13c214cc0590b7e 0x99414683b9055e) (w 0x814253428d80b2 0x8542d78299051a 0xf5409184c4851b 0x1b8c14c84a7040e)) (q (w 0x8542d7828d0662 0x16602c82650b72 0x85622382550951 0x14e212ac2510b91) (w 0x173a132c5c904a6 0x93c2e7428d84a2 0x94429c42998bb2 0x16a4369802d0667))))))))) (q (q (q (q (q (q (q (q (w 0xe8e07981948727 0xeae1ba83770d59 0x15d21dac0f70329 0x14e417783c98122) (w 0x15d4048833287cb 0x8b615f822c884f 0x111221dc1a7038d 0x792252c125024e)) (q (w 0xeb2187c313061e 0x6640e343138456 0x49409380aa896b 0x12fe0b281948977) (w 0x90a145c28b0919 0xa3429c448d8072 0xcfc1f68416851b 0x140e01c87ae8a03))) (q (q (w 0x1342282c031023d 0x145609584d186de 0x342292c36b01a1 0x33408d453781b6) (w 0x15ce0a783de819b 0x19222c8c13907a5 0x5940e045a98fb6 0x16d60ce86f28383)) (q (w 0x16de09081750329 0x150a2dcc7070395 0xa3c027467184a6 0x3c437e404f82d6) (w 0x7dc01087ae851f 0x7220fbc2430482 0x79c1b046ad833a 0x1b4e19a83dc8d6b)))) (q (q (q (w 0x7ba379c14f07c1 0xf820f7c1cf0f5a 0x53c0b743e188ea 0x1aa6354810e8e0f) (w 0x1c360ea83470efd 0xd4c38ec3cf0ca5 0x4a4365473f86a2 0x1c418582e28f03)) (q (w 0x122624484cc8f23 0x90a266c50d0851 0x612286c24d040e 0x16e23d6c1430342) (w 0xfc431d47db80ae 0x53c2da47eb8c72 0x8c1cf80fe8b6b 0x11020d4c1a901c6))) (q (q (w 0x1f140e584970d0a 0x2642a08129012e 0x1fc61b680030646 0x13823f9c20703f1) (w 0x1bd40eb8047001e 0x44009806500ce 0x18bc1ab87e10f42 0xd419185fb0b36)) (q (w 0x38c38640118566 0x3c377838d0712 0x194033804b008e 0x9043f0820b0f42) (w 0xdbc1b986350f92 0x166c00887b9043a 0x24c2bf86f1006a 0x124c27182b30fe2))))) (q (q (q (q (w 0x125c342844108ae 0x2642a081290396 0xc04b87c50646 0x4610281f8801f) (w 0x234090817900c5 0x1b94120801f0042 0x1bc400787c30dce 0x3e00180970646)) (q (w 0x1dfa00fc2b309a1 0xcd41ef40238046 0x12e0618476808f 0x1602032c28d0b91) (w 0xa642e44067835a 0x75e127865e81c7 0x472146c5eb0171 0x47214cc0f10066))) (q (q (w 0x94429d4017802e 0x1dc0c944418bc2 0x134600b819288ef 0x6b417886d908a1) (w 0x10cc148840888a3 0x1336266841c8523 0xb1a270c691083d 0xa460d983b70522)) (q (w 0x102213bc28704ed 0xeec2c842c788e6 0x3b40808192876f 0xb1e16384068203) (w 0x163a203c2510ebd 0x18da239c2ed05de 0x15da2c8c609049e 0xf422cdc5e705de)))) (q (q (q (w 0x93c2a645fb875e 0x1b6603d81928d23 0x1b9630482510a81 0x11cc2bf82fb0c75) (w 0x20e041861688e7 0x1b9e2a883f10a9d 0x1752347c68f03d1 0x102c28046ef866a)) (q (w 0x182c33886448a03 0x1bd6128853e8ce3 0x101e20386910a79 0x77418d46718ce2) (w 0x11cc3a0431b83b6 0x9de16d827688e7 0xf2a16dc6ff0389 0x1a4609583cb86de))) (q (q (w 0x1bfe1d787630f75 0xe2a386c31b0661 0x2cc0df474181ce 0x1a8426041bd837a) (w 0xacc2ac41bf866a 0x155c20a855e8d43 0x1d8e15985568ebf 0x158e15882b30ac5)) (q (w 0x158c30e82bf0abd 0x1e8600c811a8eff 0x47a0fbc03703ed 0x118c1f147a18f42) (w 0x1432231c26b03d2 0x3c40c9450d83b6 0x5041f7816a8f77 0x1fc0c3842b008a)))))) (q (q (q (q (q (w 0x68c22d86db0e26 0x1fe20181e4808b 0xd020b5c34f0f81 0xa540074341869e) (w 0x7a619181e8801f 0x137a148c0b30521 0x76c255434f864a 0xeae1a483aa88b7)) (q (w 0x7c2250c3490941 0xc9424841f18646 0x114609b84508923 0xd72255c19d0a45) (w 0x9442a844df866a 0x9442bd46db8c32 0x135c1af47c18a66 0xb7e13182de8f93))) (q (q (w 0xcea3f8c1790119 0xdb43e4480189aa 0x200e00e80168f93 0xcf2402c36f0cc5) (w 0x1c5a19ec7290042 0xe43f080210e42 0xdbc33047218eb2 0x1c8e39186288e53)) (q (w 0xf4a403c20f071d 0xeec21b48098776 0x203613583dc9017 0x1a8a407c37f07a9) (w 0x7ba163c3bb058e 0xfc432d48118572 0x205605c88138cae 0x19aa40bc25f08f5)))) (q (q (q (w 0x176a40cc66d07e2 0x102c19f481b87e2 0x1d8c2e5481d87da 0x207e19a84b88ec7) (w 0x632410c36f0839 0x63a0a9c1af02a6 0xacc0f4415782ae 0x1ce0398152835f)) (q (w 0x7a20a9c51b089d 0xdf41ea451b8a5a 0x20960a781709047 0x15b2413c1b10321) (w 0x72224dc49b0816 0x2642984829835a 0x148424e8829025a 0x4b600182e70936))) (q (q (w 0x37c1c6820b0eb1 0xe44148123023a 0x14642aa849d09c6 0xb9c24d812d0a42) (w 0x1abc3e2412d873a 0x15a40968553060a 0x1f2c164856b0006 0xc0c0f2856f03ea)) (q (w 0x10443e282ff0602 0x15a2096c0030aca 0xf3c1cb856b073a 0x1254389842d0736) (w 0x4a43c681c901be 0x940178531035a 0x8f41208555040e 0x154c173821b0eb2))))) (q (q (q (q (w 0x159417f81e5060a 0xc181856f0602 0xfc43ab85528937 0xc206856d0126) (w 0xb9c24d87c50ad3 0x15543a4875e8f97 0x14c4121848d004a 0x15bc37181f30132)) (q (w 0x126c00787c50f96 0x4b42b380030aca 0x15bc2b4855e825b 0x157437683270606) (w 0x4b61738003025a 0x20224dc5650171 0x30c2e4403b8076 0xd4c1e740818c22))) (q (q (w 0x83c316455586a2 0x37c08d45698c16 0x9c30b475f8176 0x171407385d68f8b) (w 0x156415f87d08f97 0x2e2414c0030bce 0x193405c482b8c7e 0x20be18a8330905b)) (q (w 0x13de09584f70d21 0x612354c6a90389 0x9ac37940eb81d6 0x1fd63fa86ca8de7) (w 0x1fd2418c0970005 0xe6c049857d0346 0xcc417381230f6e 0x79410383d5040a)))) (q (q (q (w 0x11ea102c621047a 0x69c0d5483385e6 0xbdc17984a8834f 0xbce17b88328357) (w 0x2407580a90191 0x1c04412814f0e0e 0x2406442f78d36 0x6cc0d8871a9067)) (q (w 0x18a43918572906b 0xb3c13e826e8ae7 0xb3e273838a84df 0xe2a41bc39d0982) (w 0x4e438d47518ea2 0x1edc12148398276 0x774102483b891e 0x14dc1ea42058fee))) (q (q (w 0x11ac23782f68fef 0xfbc1f642f78886 0xcc417382d90eaa 0x924102824d0412) (w 0x67c211862108b6 0x86c3be4205867e 0x1a0409b853e8413 0xcc417382d90fea)) (q (w 0x13341f7881d0412 0x814313839d06de 0x8163118383033e 0x149216cc0930f39) (w 0x37c19fc12109f2 0xbda22dc2d90312 0x1c1c0c3803d0012 0x124c380869b104a))))))) (q (q (q (q (q (q (w 0x116a17bc14f038e 0xc01c848d0f4e 0x71c249869b0d2a 0x37c3d7445b833e) (w 0x1a0616c8189099b 0x1a6c34a8003040a 0x116c3128039033e 0x8162f1819f0eea)) (q (w 0x4c15c82c10951 0x48c22280ff0752 0x47c0118001087a 0x1e5c05d80c5017e) (w 0x1a40c1808d00a2 0x71c24b8457092a 0x4e0a68143033e 0xabc38183ef009d))) (q (q (w 0x1c6c02282e70662 0x48408e80d90272 0x6f4009818901be 0x14fc2af817b0afa) (w 0x17e404c88310126 0x1a6c21185990c3e 0x1a540198003092a 0x67c31181c70926)) (q (w 0x232009c5cb0bc6 0x5c40c3805100d2 0x1a6c38080330026 0x178c0cf81c70926) (w 0x26429f40138b96 0x4c31382530047 0x71c24986950006 0x81430385e3033e)))) (q (q (q (w 0xe142b940138816 0x1a6c3a78713030a 0xbdc0e38493092a 0x53c0cf85990bf2) (w 0x424211874b0c52 0x172c009841706ae 0xe434040138bc6 0x1a6c34a80030de2)) (q (w 0x13e3788694808b 0x366216838705ad 0x1f4207fc2530c0d 0xdec1ea417b8efe) (w 0x6f600185108307 0x5c4102c0510e49 0x1a6c0c380690282 0x172c0e384930e02))) (q (q (w 0x178c0cf80130282 0xb061be85fa8027 0x10c41e883ef0f05 0xe163bf869685ef) (w 0xe1e1dc880f03c9 0xc421d4c4670889 0xc463e682e107de 0x24c1e8c0030d29)) (q (w 0xa22bc1c70926 0xc1c2445b8126 0x18ac21a83ef0126 0x115c0cb808f0026) (w 0xe14255857c870b 0x124a22bc1230bc6 0x25c09186ad07a2 0xf461c2857d0bc6))))) (q (q (q (q (w 0x232288c13b0c4d 0x181c37d868180c6 0xcc402280330412 0x189c09e8457013e) (w 0x10c4311839b0796 0x124c009862b0816 0xf440e184990e7a 0x48c2f1857d033a)) (q (w 0x40c1c281bb02d2 0x20940348204813f 0x1c0404f86290556 0x172c0e184930d36) (w 0x178c1c2857d033a 0xf2c288409f8246 0x10041cd81050e36 0x102c21a84370c46))) (q (q (w 0xc4400141058246 0xaac21c80690f3a 0x27c0828629029e 0x1a6c24e80130c56) (w 0x126439e84930e9e 0x15f40ce85cb0386 0x27e09185e3070a 0x1e840dd80af01a1)) (q (w 0x4c31582f7020e 0x10e2082c09f070a 0x1ec420e41698006 0x4dc1e5836f0736) (w 0x189c0b480990a7e 0x18ac2058623020a 0x125c342849d0026 0x6740e384990e7a)))) (q (q (q (w 0x4162f183850afa 0x53c383875f0309 0x1c0434d81050c52 0x6742e581c70926) (w 0x27c2f183850afa 0xabc19881bc813f 0x18ac21a83ef0e06 0xe142be819d0026)) (q (w 0x137204fc09f0bc6 0x9842244105829e 0x5ea0b4c22d0abe 0xc54047861d0006) (w 0x27c17380130c56 0x1494010812082f7 0x187412886070072 0x181c01c848d0482))) (q (q (w 0x4f409d853f04a2 0x2543bf41bb8c3a 0x6ec31382610a7e 0xb9c001861d08ca) (w 0x178c0bd857d013e 0x102c02241bb8246 0x124c34d82ab0c52 0x6ec181879d0d5a)) (q (w 0x4c31585cb0246 0x5ec2be819d013e 0xd9c29b40458bc6 0x5a431387a107aa) (w 0x27c17380030c3a 0x178c0bd857d033a 0x1c640274169808a 0x124c34d818901be)))))) (q (q (q (q (q (w 0x5a4181879d038e 0x67404f80130c56 0x1142f1817b0afa 0x11610c83988027) (w 0x4541b080e70675 0x114c02d80050016 0x50c0a684a508c2 0x30c0b781730e0e)) (q (w 0x16e28b862a809f 0x13ea04fc5e30006 0x110c22284d30676 0x5cc0708005087a) (w 0x1a3438084d7021e 0x124c0a78143029a 0x67c36582db0e56 0x4a401141438186))) (q (q (w 0xf400084d482d3 0x209415583370182 0x17e431485730e0e 0x102c311417b8b32) (w 0x1a6c3a7817b0377 0x50c36584930e02 0x187c2cc809f02d2 0x18ac0cf83830bf2)) (q (w 0x178c2e580130b62 0x30c0b486cc8287 0x5ee31280e70c56 0x134c1d083390e81) (w 0x53421e8443088a 0x138c0c287ad029e 0x124c06080bd0d36 0x39c0cf86cb0d9a)))) (q (q (q (w 0x50c312817b02d2 0x172c2cc861f0bf2 0x4c315809f0b62 0x1c9c0b741438bc6) (w 0x70e05e816e82f7 0x13ea102c0e70c49 0x53402680011002 0x4ac3c486268003)) (q (w 0x17ec313404d8246 0x1f4414183fc829b 0x141c02782bf0ed2 0x5fc0878127088e) (w 0x1a14240816f0e0e 0x10e43708479090a 0x13e0cc819b0186 0xc30e81bd0376))) (q (q (w 0x4c2d881430846 0x187c2cc85e30b96 0xf8c02084428377 0x110a104c52708ea) (w 0xcdc073818b007a 0x2ac22284610412 0x121438381c30182 0x18a40a78439093e)) (q (w 0x187c2fc804f0376 0x4c2d885cb0b32 0x187400181430846 0x178c0de81990336) (w 0x1a44279816e809f 0xdbc0a641bb8186 0x44c1af812306da 0xf7a002c0050016))))) (q (q (q (q (w 0x134c055833707ea 0x40028172829b 0x384346870109ae 0x1340e286a90926) (w 0x166430f85f90c4a 0x5a435440018186 0x6061800101ce 0xb6c0bd804d0409)) (q (w 0x140a78000800b 0x27429f40018186 0x1aac087417b8252 0x30c0bf817b037b) (w 0x5ee000819d0afa 0xe6c1d781bb0c4d 0x5a408741bb886e 0x1ba40dd862501ce))) (q (q (w 0xc540bd816f0906 0x40cb819d0afa 0x13c3c780018186 0x172c00985b10286) (w 0x5343b7417b8bc6 0x61401e80e10886 0x1a6c3a78171030e 0x1340e284930e02)) (q (w 0x166430f85f90c4a 0x1405e80c10002 0x39c24381848003 0x13c0bd8001000b) (w 0x172c00985b10286 0x24c2be40018bc6 0x178c0008013833a 0x1362078001809e)))) (q (q (q (w 0x142c249877f0fbd 0xf8a027c0030d2a 0x3d43d440bd866a 0x181a070c00102d6) (w 0x82c0df8759046e 0xe6c3d083890176 0x189429380d7066a 0x12ac09183d30c46)) (q (w 0x384027808f0afa 0x5b42f184130f16 0x189c04f80030002 0x2543bf8420809f) (w 0x1a5409b850b0a7e 0x104c311836f098a 0x16c402780010006 0x1c6c08182c6809f))) (q (q (w 0x50e25186b681c3 0x1343ca852b0f51 0x1b420bdc09f075e 0xe4416b418581ba) (w 0x124c34d84bd0312 0x1e742be819d0392 0x188418383170c36 0xebc09180a505ce)) (q (w 0xc2f186ff0f12 0xebc19e40a5813e 0x3841be86d08377 0x5ec05287890376) (w 0xc262409f813e 0x13c04f86270256 0x2962098000813f 0x1074210828107f9)))))))) (q (q (q (q (q (q (q (w 0x5ee18c83ac81c3 0x1d041cd875d0989 0x188c0268629066a 0x178c001852701ae) (w 0x6ec35b86268377 0x189400186950926 0x13e027809f014a 0x14fa04fc1230f11)) (q (w 0x35c1c740a584e2 0x178a0ddc3350a4e 0x3d41ca405b80b6 0xe6c000840f0f2a) (w 0x67c24a87130852 0x178c0cf81c70bc6 0x4315840f0e46 0xd6c0fe841a8387))) (q (q (w 0xe84250826f038b 0x9f40218149044a 0x1b4c023844f0852 0x138c3a787130d0a) (w 0x124c24a849709ae 0x1c8c021c1c7066a 0x187c2fc840f0c52 0x178c315819f0b32)) (q (w 0x1894311805b0002 0x420985b10386 0x12740b486ca808f 0x1f941cd84290a42) (w 0x1e542f1819f009e 0x13439180470c56 0x10a023c0010826 0x67c2cc861f0bf2)))) (q (q (q (w 0x5a620986228087 0x1c8c02386250086 0x18ac02d804d0c52 0x178a021c0010bc6) (w 0x4c0e3404785b2 0x178c02786950926 0x16e20286e2809b 0x188437880391075)) (q (w 0x7f636e83308387 0x104c0e182058606 0x70e000840f009e 0x135c0c487b306b9) (w 0xf6c0e384930d36 0x1a6c3428187083a 0x4c0e38493092e 0x178c37880470072))) (q (q (w 0xdbc2078629009e 0x189c00084130c46 0x814021804d0386 0x10c0278001081e) (w 0x124c16c8746808f 0x1f920c3c0e70392 0x70e0c3862502d6 0x11c2d883d30246)) (q (w 0x178c02780130002 0x189c09581c28393 0x42f180130392 0x4e02385b1009e) (w 0x4c181840f03f9 0x4e021804f0002 0x13437887210001 0x1c0c1ed8244808f))))) (q (q (q (q (w 0x1e74157819d0d9e 0x70e04983310afa 0x6741ea8123030d 0xc54371857d040e) (w 0x189425380e70386 0x1bc41cd8621075e 0x189c27b8168830f 0x18a402385b1030e)) (q (w 0x13c00085e3081e 0x4c1cd804d0086 0x1f5c23e83b08027 0x4c207804f0606) (w 0x163a009c0010086 0xcb2021c58d07e2 0x74c14f40478562 0x4cc0e5404d839e))) (q (q (w 0x184c1278664809f 0x1f0417d86da82d3 0x9442a74047808e 0x48c29141878c2e) (w 0x72634a87868387 0x7f62a882ed0a81 0x8162c581ad0cd9 0x82617c82f50951)) (q (w 0x106a0dcc1b91015 0x14e210cc34d0692 0x92c0d542458252 0x9be12785f08357) (w 0x1852138c2b10841 0x1782140c613073a 0x39c403426f84de 0x1944301869c8557)))) (q (q (q (w 0x40c40442d78b46 0xb6606184de8207 0x157216dc1eb0cbd 0xbd633f824f057e) (w 0x156217bc6310171 0xbb436d42f9857e 0xbd41964311865a 0x186217ac6990652)) (q (w 0xa0421643198502 0x75c30843378c32 0xcf61d787e483af 0xe1633687cf0cd5) (w 0xe4630482ef0af5 0x1fba1ccc59b0bc9 0xd420343d1873a 0x101e3e2854e87fb))) (q (q (w 0x3a2059c0b3058d 0xd2c0bd40e98146 0xb1e18e868e82f7 0x118a023c31f008d) (w 0x6c244431d8646 0x10d40f0807e863f 0x190a0f0c0b7060e 0x5040c64307873a)) (q (w 0xc8e35085e2831b 0x15da0d7c52d035d 0x20121a5c5e505e2 0x54a224c7610f9e) (w 0x54e323864908e6 0xa740f481eb0c65 0x13602685f888a7 0x11263b084490e51)))))) (q (q (q (q (q (w 0x115e31182b30acd 0x7ba1c2c4490709 0x152a0f7c35d001a 0x96440b444984a6) (w 0x32e06587a088c3 0x118e38d82b11055 0x119631382b10c89 0xff604a83fd0119)) (q (w 0xe02241c41508c9 0x1054311872306de 0xca41c284830562 0x10540094381881e) (w 0x50c02c43858562 0xac00c82a68907 0x65c3c642a7811a 0x121e0ca819101be))) (q (q (w 0x153c29f851b0a81 0x8434181928947 0x6bc31b84bd8912 0x184313840f0cd6) (w 0xca42b582a700a2 0xff2030c4830702 0x18603b806100ba 0x6be048817d0a99)) (q (w 0x124c0d7847f0b15 0x18402c85f10d2a 0x70c08c40618906 0x1eec0ca819702ea) (w 0x1234308411981e2 0x1fec14e81e70ffe 0x46400986bb049e 0x1b24028805d0efe)))) (q (q (q (w 0x1841948033011a 0x93c1c887d08233 0x1cdc255858682eb 0x48408e80bb0246) (w 0x904121802103ce 0xca40ba8399006e 0xe143e886e10902 0x18403b806d00f2)) (q (w 0x123430a40378232 0x119414e81e703d6 0x1b243fd80510c4e 0xca401986bb011a) (w 0x18601b80610cbe 0x1a5425584590075 0x15ac04a854d033a 0x162c35c819d045a))) (q (q (w 0x1dc03680790be2 0xde01b806100d2 0xcb426787a30991 0xd4046805d0efe) (w 0x25437a403b8652 0x1f44158877f0c0e 0x7c201dc3290076 0xd3c3fd857b0faa)) (q (w 0x15f42c682b10d76 0x1f7a02ec2ef0b0e 0xac4030c4930a16 0x17430d81198d2a) (w 0x63201dc40f0076 0xcd4163831d0fda 0x16ec2e085bd0b62 0x128c24e817c80bb))))) (q (q (q (q (w 0x1443bf805d0872 0x9040468021011e 0x1760488329006a 0x102400a82930109) (w 0x10d40c9819102ce 0x1f4418882e7036a 0x16da00ac695098e 0x90402e808d0042)) (q (w 0xdc207803b006a 0x23c3bf8091002a 0xca401b840f0076 0x1760f58616802b) (w 0x2160ca81770119 0x1e5400a80f70f56 0x4e417b4015881e 0xcc14c84f900e6))) (q (q (w 0x7242d9407381e2 0x24400a854100e6 0x5620a80370076 0x2f201dc0210cf1) (w 0x174330407384d6 0x4a02ec1e9053a 0x105401b80150232 0x4c08c8036802b)) (q (w 0x1b640108488817b 0x4e610f84888233 0x59e20a84bd0029 0x5d60c980190d91) (w 0x6363e882e70779 0x6be0f181dd0159 0x6d63e785170be5 0xf8c1c7817f038d)))) (q (q (q (w 0xb8417182630416 0x124c3a680d705ce 0x1b8429387d1066a 0x19bc2fa86690d2a) (w 0xb8a0dac1b50cc6 0x6d43e882e7043e 0xe1200ac01502ce 0xe140c6801502ce)) (q (w 0x5603b840f02ce 0x2f20b3c4d70d69 0x1dd200ac415002a 0xcd440340bd833a) (w 0x4660ba8118831b 0x8ba0bac3310005 0x204421041b5835a 0x125c26b868506b6))) (q (q (w 0x1a2c12c825f0926 0xc9430841c386de 0xc9430a41e98c66 0xc942a041f18c6e) (w 0x20c19287ea845b 0x72c38a829a8107 0x1cb400142598566 0xb8c17f82788527)) (q (w 0x1e413cc00305ca 0x184400f855c8533 0xc9c2ae429b864e 0x1e410d8278854f) (w 0x3fa10dc415081e 0x1d9409b82798536 0x1dcc00180970132 0x4a10dc4150436))))))) (q (q (q (q (q (q (w 0x2340108177032a 0x86c00787e10482 0x1bc214dc415006a 0x86e10d829b082a) (w 0x73616182c50399 0x2b605683510d65 0x8cc12683510491 0x7ce25381f3091e)) (q (w 0x64a124c011094d 0xe2406f820b0d62 0x72c24984e30716 0xf541cd842f0246) (w 0x18943f987b7066a 0xcc414987b9094e 0xc37c82490026 0x3cc09f4249801e))) (q (q (w 0x1b443d4829101ba 0x26400982490f12 0x3c314821b0006 0x926287840f0f2a) (w 0x186c22d852f0af9 0x93636f82af001e 0x24c17387570af9 0xc391824d0662)) (q (w 0x1b7c207800f0c52 0xa4a124c50f0492 0x7360018555039a 0xec2124c4150491) (w 0xc0c20787d7050a 0x93612486f10006 0x15ea0d7c1af0761 0xc9c30b8619036a)))) (q (q (q (w 0x87c0d741b58026 0x1bc42078299049a 0xc19782490436 0xc04981b4835f) (w 0x6d41598012836b 0x5de0bb8194836b 0x122418f80210109 0x4b420781b500f6)) (q (w 0x6bc1988303012e 0x21612486f10006 0x25c00981b5054d 0xc942f241af8006) (w 0xc9430c41b58bc2 0x1054042421b8c76 0x87601a821c810b 0x134c25783390421))) (q (q (w 0xcdc17e846108e2 0xdd41fc84e30e26 0x13d43818493092a 0x6b409b868b045e) (w 0x15742bd87650566 0xc04b80930132 0x18343b986f1059a 0x186414087050bee)) (q (w 0x104c0424211864e 0xc941298540810b 0x16bc19285b28493 0x8b6116853c849b) (w 0xa062bd83250afd 0x16e2109c2130965 0x1abc0f942918186 0x99613285d883e7))))) (q (q (q (q (w 0xa6610d80830dad 0x85a14dc3b909e1 0x1c2413684b304ea 0xa8c3eb42178586) (w 0xdbc09b84f484db 0xa6c36e81f10736 0xa0411684b30532 0x264136867703d2)) (q (w 0xabc20684110126 0x1b5c2c2426d8006 0xa13ac65b1026 0xc9431a4299865e) (w 0xcbc136429b8c26 0x5140b7426d8006 0x5d613681748547 0x196c2c288130ead))) (q (q (w 0xbfc182840d03ca 0x5d4153c2e70602 0xb4400142c38006 0xb0e13682c3058f) (w 0x6b420680830ea9 0x5d4173830f0502 0xb0c33b82930436 0xb2a041c00304da)) (q (w 0x20c30786f109ca 0x4dc00f41758006 0x264108855d0eca 0xc9c3b98003012e) (w 0x5d414287d6803f 0x183c37884e50662 0x1572041c0030106 0x114439f41758566)))) (q (q (q (w 0x193c32d85850a8e 0x114431c42118c62 0xfc437388190cce 0xdbc3b840438086) (w 0x8142c48587073a 0x10e0218755035a 0x70c26b80c506b9 0x1a2c40283350926)) (q (w 0x19a42a8866d0cc6 0x10c33786590bba 0xb9c0f9812d0822 0x2640498295046a) (w 0x10e0428003012e 0xcc404182a5094d 0x103404180030086 0x24c04c82108087))) (q (q (w 0x8fa021c0430006 0x5f4012849302ce 0x1d642df80c30e92 0x1b72096c0850bb2) (w 0x197c19a812d0462 0x26433586650a9a 0x6a4055412d8006 0xddc1f983f508f6)) (q (w 0x152433085bb06ea 0x10842c385ff0b3e 0x1a1420f87770432 0xc840e58495092e) (w 0x6a604281f682cf 0x59c32e85150b79 0x8840e6812d0352 0x12cc04980990822)))))) (q (q (w 0xc3718293055e 0x4b6021840d0106 0x70c06280550b71 0x2642b28547026e) (w 0x174c1a28003012e 0x194c19a8167810a 0x195c35781cd0c9a 0x1034021812d0c9e)) (w 0x10e0418295046a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117660227911766),(1,1835103),(2,481918149437308975),(7,14630510679),(8,126458401571015),(9,14362820694),(10,126456118911070),(11,96768768688283),(15,76171182126836992965337175),(17,123709420126224),(27,1080990366687830110),(29,1695915),(33,1053962174002167903),(34,129207784661199),(35,106394770212927811797917783),(37,3800452647788931833870),(38,1540348726613663766),(39,21475172369),(44,11677712430),(45,76473487400253688838365405),(46,6937183316948720518830955654995990),(48,27650826328),(50,1008919578443644982),(51,1008892086827352125),(57,111829881547431942942285874),(58,7584071768),(63,9335156008563756302517),(64,8486430115490425069607),(65,13826064479),(66,1499231),(79,139104396075057),(82,963884132999020560),(85,14905419600110310195234),(86,9298244509318107455688),(89,1139543762806472877),(94,27649335325),(99,10846928735012546469894),(100,10847144907794660253702),(101,100617126535337),(102,1040428282691272873),(107,3416427),(108,63145347823023719496319548222385512474),(112,13873626950668336824372),(113,1080987069697146934),(116,30225285546890752019488808),(117,777516413555760094553181634604),(127,963883577538953233),(128,842269349196808334),(129,139104395698349),(130,4243174508307478405146),(140,8929210523360460988570),(156,8929282597998741119130),(161,7584071727),(166,67133518563449852033142546417290903586),(169,623994928077041559123224412220),(171,1094478076094898346),(172,8929066404873313271962),(176,986406529451376782),(177,15385107008019447037972),(179,69215172601022822675562574),(180,1080992567254663265),(181,1859767),(186,927825092095434830),(187,842273747041992855),(189,307042983687456028022492430370),(190,21475221521),(193,132506654941360),(194,1139543212647915689),(195,1089984369185931361),(197,423370803921633306),(198,109412029908202684592807978),(211,15089999657227509891106),(212,118211392954463),(213,123315045737123898500702274),(215,9298249001921007796319),(218,981897980947456058),(220,1139543211641249949),(221,4243233078744483184682),(222,26391433527334),(223,4243233078744483151910),(224,1135011021960085660),(226,113652235435006656753975369),(228,6308618257),(235,1080990368231374945),(236,14499591248083033849922),(240,76473487400244890865991861),(244,1035947774887903327),(247,487301631484064890391735115939970007236679),(248,1080983771161690207),(253,896376796195283413657660768326),(254,9298140877039728304144),(258,1135039057962598461),(260,123314123386407213708361757),(265,68917073739274662092333259),(266,18777373921608059592012762774524723234),(267,626468692572330524061378207944),(270,1925327),(274,1630361895557636173),(278,981897978128883728),(279,68727194976316),(290,819734300642910255),(292,981863891188047951),(294,981897980142149678),(298,927841585306451985),(300,3210102802481034764310),(306,1080977172481572918),(311,1080977172749623354),(312,206715166138455),(313,9335151511563212128460),(314,1135040162373533784),(315,121510397894811),(316,569517103203367476754922209297),(320,981897978934190108),(325,8412728729038447386824),(326,837768498281513018),(327,1089973926376104090),(328,463901001410535446),(332,14832836703),(333,1053962173397418079),(337,1396179110094872614),(339,9298172444576505848008),(341,109411734719758510718410799),(352,9335137998015349260457),(355,139102919524447),(356,1135039612953878729),(359,1914089222441812010),(360,139103322202328),(362,37783211930970660580843549),(363,594245071879327059109264850984),(364,108203104088588605979025455),(365,8855473044873370263623),(367,990912328102002771),(377,122408351372412926619615298),(378,8855364980473217138780),(380,837753100084912186),(387,8634085101539662078048),(388,1695946),(390,21475860539),(393,1639378441600868396),(395,1139536064882999453),(396,9298240005716868702286),(397,1135028616763613340),(400,131953073455153),(401,963872585039945786),(409,819734303528837174),(413,194621209395299),(414,139104396075234),(415,896316393150300302),(416,1859799),(417,16242262243),(421,8043618171438351753274),(423,4243215057748501389391),(433,1139543212648358115),(436,15637995687),(444,2271889873848535090615370251567138),(451,76473450488747293544939689),(457,819733753772818478),(465,1058448728716075162),(468,10884029392041627942946),(469,309519165997612314212440637474),(470,13429788193594314162220),(472,1089992070801309908),(473,1085496718383251629),(474,129205167079578),(475,139104395583661),(478,139102985633880),(479,9298244509318241878237),(484,100065289355292),(485,1657386792527913008),(488,4612208498113751269468),(496,1878064824006098994),(498,6715051743127529766928),(514,1139543762806857929),(515,8929151952371149299727),(531,819708463797420060),(540,3539038),(541,21475860533),(542,1751936541212688390),(543,1769950939722170374),(544,927843787484176442),(545,1823994135250616326),(546,14315123789751604543522),(547,15089887040847405711394),(548,1053921485226065999),(549,3547451),(550,131951059410991),(551,1711436585595797564),(553,6937153602757642903437406078885910),(554,16175136817),(555,1035945572240769113),(558,14499591230488700059682),(559,522480785271013458),(560,14942371661443848749073),(561,8265105214309727010905),(562,1080987070233444441),(563,3186983),(566,15101263965),(568,14647165200672710262850),(569,1135030266030686301),(570,3416435),(571,12617998506),(572,3547439),(573,14942313105852063088706),(574,123709823819987),(575,21475319837),(576,3449191),(578,3547447),(579,6899884008966661201934),(581,968387730814984334),(583,1085497268005273800),(584,481935743771099215),(589,810742502202212376),(590,3547457),(591,51680737902614),(592,259998541189180248672323338274),(594,14315123789751940145186),(595,1695942),(596,15052993570294320398402),(597,51681006321693),(598,13208765035231608365154),(600,3514703),(602,21475319861),(603,1441290430901878830),(604,1612350795918622790),(605,14905419600110645796898),(607,851283146058317978),(608,3473502),(609,3514715),(610,770096),(613,3514721),(614,1035927981598556203),(616,846779546095444138),(619,3383655),(620,16174129201),(621,13893156879),(623,13208386729564038815782),(624,522470889397911640),(625,3383659),(627,3481963),(631,9335137998015148269772),(632,16175169624),(636,96218677321870),(637,1612345298024587305),(638,15772016806),(639,986406527371001998),(640,73753441168072177142382770),(641,1035941725963935914),(642,932341891634348177),(644,3547196),(646,9298244509316563935374),(647,1794255),(654,103366642786331),(657,6308724784),(659,3407966),(660,2170465435547780508135207559380998),(667,128108541165735),(682,1974501),(689,123155503587415),(692,8265123242997524987979),(712,1080983771161567322),(715,129207314825370),(724,896344759033901351275193958474),(725,130306826453197),(730,517946396431851542),(824,131956429406352),(825,196819561537603),(826,196819561537571),(829,1035951067181686880),(830,1035930179346415677),(831,1080987066072694873),(832,963870386151424142),(834,3449209),(835,3088705),(836,7785480240),(837,21475762193),(841,1094478076094898330),(842,3383390),(843,7785398360),(845,3383611),(846,2028448957264014187371642338213922),(847,3481959),(849,1139544862318100653),(850,1135002771461660718),(851,27649802344),(859,21475762223),(860,8855419025868775497821),(861,3506270),(862,113808983547975),(863,1080949679992578107),(864,13892698183),(865,113811266068646),(866,981897980679020598),(867,11142315338119512449038),(869,175930249535536),(872,139104396075240),(874,3449143),(877,1135020365459718241),(880,3440734),(881,1139536065151606984),(882,981897978128900186),(883,1135040156668960784),(884,3481903),(885,25841073528846),(886,981897978665754648),(887,8486321992267675230262),(888,119861130412127),(889,111829918476942290041921591),(891,981902378725531702),(894,1089973926376063130),(895,1139543212648267957),(896,3383607),(897,7785349180),(899,1396179110363324454),(901,3449175),(902,9298172442927036965020),(903,13892796566),(904,1008923976489705526),(905,3416445),(907,113811198787734),(909,963869287847886934),(910,129757943210096),(911,1135006073687965820),(913,1135040161366581334),(914,11745312918),(919,14430101705),(920,138548934582331),(921,1089973374874959933),(922,1135002774078464046),(923,1612350795918393382),(924,8634085096041432768608),(925,132505715417264),(926,3481969),(929,14698070158),(930,16174678121),(932,463901001343180814),(934,3449203),(936,13356528173640116355114),(937,995415928602255502),(938,68727262117948),(939,68727262117917),(940,13893189807),(941,120410617503898),(944,6980091992),(945,963870386016690230),(946,963883579619401744),(947,963883581632667694),(949,122105197364106410166902818),(950,14429339750),(951,7651246166),(953,1080981572138434655),(955,206715770167384),(956,2621629),(957,1089991520709853338),(959,123159664853081),(960,1441220604195102737),(962,837748151007264784),(964,139104396075184),(965,7651115062),(968,139102919409821),(969,1666400589322010674),(970,16242229475),(972,32989308600346),(973,8486466091509342396455),(975,13208332681418425950255),(976,11812593830),(978,15101296729),(979,129207314800782),(980,1139543212648317098),(981,15772434575),(983,1035927981598785678),(986,517946396431851546),(987,132506990485703),(988,1035947775424774239),(989,103366643802266),(990,13651108582383788974135),(991,963849492678582358),(992,927827294809759772),(993,981902378188660782),(995,8486186851289478258712),(996,1860114746121437222),(997,8633913996085943459883),(998,1139544861244612796),(999,68727195025496),(1000,53332622934104),(1001,423388948615282714),(1003,14765744338),(1004,21475860509),(1005,391843407372533785),(1006,16174096433),(1008,1695899),(1009,129205234262173),(1010,15839617250),(1011,123314123386402266375880770),(1012,226507180802136),(1015,563013732344250460),(1016,100616522383502),(1019,1085493966248738983),(1020,68725785452592),(1021,3514711),(1022,1013427576117608590),(1023,62129319952472),(1025,11812593819),(1026,1135033558256984169),(1030,13651113095330339184727),(1034,9298248983227028275317),(1036,1135040163111411824),(1037,1089971173771354166),(1039,13208386732862775025734),(1040,206715971575911),(1041,132506654736553),(1042,1396179110363324438),(1043,1139513522210095258),(1044,1008908581313675322),(1046,1035926881885814886),(1047,139103322177693),(1048,1253471),(1049,10847144907794660253719),(1050,9335016375533689962582),(1051,4612194984015730294826),(1052,8892294512816187367510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9c2a887570a65 0x20c10e8042825b 0xb1c15383308087 0x8fa0e1c0430006) (w 0xb7417182a10112 0x20c00182130516 0x194a044c1c30086 0xcd40b3813f07aa)) (q (w 0xa5411a864f0352 0x104432680b50162 0x85c001809906a2 0xa6432b809304ea) (w 0x70c1578089081a 0x10e02180830006 0x129c11d87e10d01 0x20c1848089810a))) (q (q (w 0x1772021c0431062 0xcd420340839036 0x59e061874906c2 0x6a630b83250c71) (w 0x2ec06f80330241 0x59c1b0838b049a 0x72c24984d709c6 0xf543db81230736)) (q (w 0x21436281e7040e 0x7a40d48335045a 0x934094829082cf 0x21c2da81b5051e) (w 0x9ec0b382ad00a2 0x1b140ee84050536 0x6a41168281010a 0xc6c20881e9081a)))) (q (q (q (w 0xb1419880990126 0x59e37880030086 0xcd41cf84fb0155 0xe6c23087e50536) (w 0xf2c30682b907ea 0x19d43398777083a 0x135c342873d0492 0xdbc24984970932)) (q (w 0x59c0f8868b026e 0x7a41a0840d0352 0x1bb404c822d0822 0x1bc404286c5012e) (w 0x10c39781678006 0x59c0fa84a68353 0x943a441b58086 0x1bdc3ac82410f86))) (q (q (w 0x3c04c853f010a 0x6d43dc80890006 0xc0d4809702ce 0x81440c842a801f) (w 0xfc43aa40898cda 0x1db433181ad02cf 0x1a942e041a98b0e 0x6d41488082836b)) (q (w 0x72c24b8685083a 0x6d43aa41c3810a 0x70c09485c30e6a 0x22c17280210f5e) (w 0x6a402882a9010e 0x24c04c8085025a 0x1d2404141c38006 0x12da041c085036a))))) (q (q (q (q (w 0x1074289849d02fa 0x1d4c01280330106 0x26409681c3055a 0xc04982e70352) (w 0xb141b6840d040e 0x1eba041c4110006 0xaa4043808b0eb6 0xcc3a1408b810a)) (q (w 0x94c18c408b8116 0x1c4c09680890796 0x72c24c873d092a 0x10340d4808b0642) (w 0xb1c0ef8083077e 0x104417380990126 0x3c00182c50662 0x21c2cb40838086))) (q (q (w 0x1eac04640878552 0x20c043834100f2 0x2140314083801e 0x21e0018083012e) (w 0x121c04083270001 0xb9409486eb07d6 0x94392801b0ece 0x1d940438079011a)) (q (w 0x20c20580850132 0x3fa044c003001e 0x2643b28773003e 0x22420b401f8006) (w 0x214021801f0592 0xfa4172401f8106 0x1e4046821f0f56 0x21e00f800f010e)))) (q (q (q (w 0x1d9409b840b04f1 0x22600180970132 0x21c0d7807b0271 0x7e041800f003e) (w 0x1ec0ca802105c5 0xc18180850002 0x1f6c1ac8258810f 0x1724308855d00ae)) (q (w 0x1a142108087064e 0x1cec0e38123092e 0xfac3e68273032e 0x2143eb826307ce) (w 0xabc001830303b6 0x13bc3b940858816 0x77c0ed80850112 0x7741d88003012e))) (q (q (w 0x7c16380030606 0x143c041800f0086 0x3e34a8003801e 0x1fe200fc2530a61) (w 0x93c2f340438006 0x21618386448107 0x1f42043c13d023d 0xc29140898006)) (q (w 0x152406185388117 0x55407680b881ff 0x17c2096c1930322 0x1922041c5e10106) (w 0x65c2684085810a 0x176209cc1c70246 0x1b820d4c65f0186 0xc26241af8006)))))) (q (q (q (q (q (w 0x4e609c81ca836b 0x1f4a0e1c00305e9 0x740ab41cd8006 0xc270401d8d26) (w 0x76e001829682af 0xb4a0f4c0030659 0xc14e41f18006 0x7d6001829e83e7)) (q (w 0x1f3a0fbc0030471 0xc24f42058006 0x84600182d4840f 0x10e2109c0030d2d) (w 0xc29342178006 0x86e00186ba8433 0x62a110c0030981 0xc02c418b8006))) (q (q (w 0x6fe00181be80b3 0x12aa116c00308bd 0xc3f742318006 0x8ee00188368473) (w 0x6ea06cc00301b1 0xc02541bb8006 0x50e00181428097 0x1ffa082c0030209)) (q (w 0xc1e8423f8006 0x54e00181528493 0x1d82126c00308a5 0xc02642598006) (w 0x560018014809b 0x1720e4c0030391 0xc01b405d8006 0x1d60018074806f)))) (q (q (q (w 0x46a001c0030779 0x61c323426d8a6e 0xadc15e84a8830f 0x8f611e861684eb) (w 0x146213cc0770769 0x22a13dc42d001e 0x2442c642818246 0x13e408080b8850b)) (q (w 0x9ac0e6410181e2 0x4860908058839b 0xa2e1f6816b0a01 0x1c3a148c3030761) (w 0x11fc2c042938fc2 0x2f214cc5e7052f 0x11540da40bd801e 0xa7609b81b48537))) (q (q (w 0x86214fc7fb03e9 0x142410b42a187c2 0xd941d9871a854b 0x3cc41c811b019a) (w 0xa9e265821a819b 0xa92154c4e70441 0x34408d42ad832e 0xaec0d2821481a3)) (q (w 0x71c09a8131056a 0x166430f81b500ea 0x15f20d2c4930bf2 0x1efc0d282158122) (w 0x8c249868a834b 0x8e00781a50c3a 0x6d20d2c1970115 0x3cc3d442b78246))))) (q (q (q (q (w 0xb0e3a28258857b 0x60c37142c58efe 0x1b0c1b383d48307 0x6d409180230c4e) (w 0x60c3d28002858f 0xb2e06a83788593 0xf6c23d876b02dd 0x10cc1cd838b048e)) (q (w 0x96420e82b507de 0xb2430e824b0596 0x17e42cc861f02b6 0xd5c09186270c42) (w 0x139c10b84850a16 0x71c07c81970442 0x208c38d800f0926 0x124c09c80df01da))) (q (q (w 0x172c1638607001e 0x189c15e86250c52 0x6d409180010046 0x4e406f875081db) (w 0x3c110849309ce 0x48c0768623066a 0xaf43128629036a 0x3b600080230c4e)) (q (w 0xdb409cc00f0d4d 0xaf639182b707aa 0x3b4163c0230c4e 0x59400b83a281db) (w 0x1e5406682b709a2 0xd0c07980230c4e 0x1a2200bc00101da 0xf4c1e7812306da)))) (q (q (q (w 0x10cc076c3ef019b 0x6c40118627075e 0xd0a0b2c0010e36 0x1e54011862706c6) (w 0x3740b242c9858e 0x1ea43c486d101de 0xb2401186270002 0x3be391813881bb)) (q (w 0xe2206ec0dd058d 0xb9c107849107b2 0x100c0f084350c36 0x1c6c0f281390362) (w 0xb64311882306f6 0xdb41cd83b90776 0x415b83d507a6 0x8c31386210b96))) (q (q (w 0x139c34f86250c52 0x16c430380dd0442 0x8c31382bd002e 0x8c14d862681bb) (w 0x1c8c41a84328273 0xb120b2c0cd07de 0x10d429f8183012a 0x1c6c0d884030392)) (q (w 0x3bc2d886210776 0x5c0008165079a 0x189c09c837d06da 0xee407741838046) (w 0xdec0c181e502ca 0x189c310800106fa 0x3be09c836d0046 0x16c42e584db0095))))))) (q (q (q (q (q (q (w 0x12c09480a48097 0x88434f835f03ce 0x30c09c836d01ba 0x16c407786230b96) (w 0x9dc1454017802e 0x12e0578155025a 0x20e4052c0f109a1 0x10d421983af0096)) (q (w 0x18841c3404b8c42 0xf4c200883907fe 0x12c200871b1072 0x8c3138001002e) (w 0xdfc14d404b855a 0x3341dc80af83ca 0x189c31083ef07fe 0x2ba066c0170046))) (q (q (w 0x10cc21a82330c42 0x5bc411879a815f 0x85c0da84850246 0x2bc143828b0282) (w 0x16c421983af086a 0x8c3138017055a 0x12c38d80cd0b96 0x55403b88268097)) (q (w 0x5e00080170096 0x1a8a025c0770321 0x5c0d983bb01da 0x5e00080230c4e) (w 0x14fc24987d90429 0x5c31581c9001e 0xab40528000802f 0x400b85b08003)))) (q (q (q (w 0xabc0014001856e 0x8e0cb8280802f 0x3c4147840b0f5d 0xe419f40a580ee) (w 0xe412182410042 0x1ebc27f8062815f 0x33603c808d012e 0x173403584cd0f31)) (q (w 0x3362e2819d019a 0x10443fe82811005 0x2942e2819d019a 0xf5c20b40a58aea) (w 0x29601980a4819b 0x29206ec1370085 0x9441f240a58126 0xcca076c2a703d2))) (q (q (w 0x3b415f8557012a 0x2942e780af0b92 0x173c057825481db 0x2f42ba40ef814a) (w 0x1ee03d828e825b 0x1ec09cc12d0b89 0x173407785390122 0x1f2203dc3d701da)) (q (w 0x47c1ea80610176 0x93c29c85d9027a 0x173c084839304a2 0x7ac052840d0e22) (w 0x17242ed840b0baa 0x18603d878b015e 0x8e203dc19f04f5 0xaa41c740a587e2))))) (q (q (q (q (w 0x9e407b8158815f 0x3be23a821881db 0x43a0aac14f0315 0x6143c4410f8256) (w 0x56607b84768257 0x14ca0b2c7390c81 0x3cc1ca4183835a 0x62e02b81f2830b)) (q (w 0x7a205cc0cb0171 0x155424740cb8562 0x6c61a482ca8323 0x40208cc0770231) (w 0x150a080c03300ee 0x6b42fa41b38252 0x6c20f0c7310aee 0xb6c30a41e58942))) (q (q (w 0x6ae0d581e8842b 0x8c2119c1eb103d 0x4ec16042318252 0x16424e86b68277) (w 0x14741504239842e 0xd6a12ac26b039a 0xbbc37241ef83de 0xe2213bc0890f82)) (q (w 0x17b2115c2230456 0x175a13dc5ef066a 0x12c40fb42818dde 0x1e24095813e83ef) (w 0x4fe27381fa8257 0x191432181650b51 0x2b6056824083f7 0x18bc32a880d0c3d)))) (q (q (q (w 0x6d2143c34d068e 0x72429f428b889a 0x1524039854a8543 0x7242a140738a82) (w 0xaf604884728553 0x1ea160c77f0e05 0xe32162c043078e 0xf0c05242c7846e)) (q (w 0x160419582048593 0xeac0ae814c8597 0xfc420e882106ee 0x1d341d2847b074e) (w 0x160c0d78167014a 0xfc412485790ae2 0xaec007850b014b 0x5361658581056a))) (q (q (w 0x53400782c90fd1 0x154a0a6c3f10596 0x80405282b9012e 0x534102800f0a16) (w 0x53410282af08da 0x40407884be814b 0x4dc2a540f18f76 0x53626181f08203)) (q (w 0x1702006c00d0191 0x80c0f240c98286 0x9640af80f90506 0x8a415281b50426) (w 0x18142d282a703d2 0x3262b680c9057e 0x9d404482e90fcd 0x49c0da41e5848e)))))) (q (q (q (q (q (w 0x5f404c854e83d3 0x7c62e08217093a 0x2ca064c0c90c8e 0x322059c12b0206) (w 0x4a40454103812a 0x4ae2e081030a9e 0x4ac0cb803b0325 0x23c39942038fc2)) (q (w 0x32609580c90406 0x32408181f1030d 0x32432b80f08193 0xacc0c540f180ee) (w 0x4ae01082408207 0x19820c3c1a70549 0x2ec0f3836b0e6e 0x153c01885050486))) (q (q (w 0x32412782610c2e 0x45c00a80d08063 0x37c163861681a3 0xd7c068811d0486) (w 0x36c1b383690cc2 0xe6c11084e70192 0x19ac1ea836d07a6 0x3460d784810062)) (q (w 0x82c0f382370479 0xd7c138876e81b7 0x46c06f838d01b6 0x139c34280c901a2) (w 0x199c1e9839b0442 0x19ac1ea836d0f12 0x48c0d784810062 0x57c34e40d1836a)))) (q (q (q (w 0x107407c8201056a 0x6bc34281c704b2 0xe34111800f0926 0x2ec069811b01be) (w 0xe6c333836d01a2 0x19ac1e9878907aa 0x195430285a50062 0x139c0d784810192)) (q (w 0xc60da81230442 0xbcc23d82b50111 0x4bc12e82570156 0x3c249843b009e) (w 0x124c3ec82848193 0x19bc064854f001e 0x181432a81b50062 0x3c439940318b4a))) (q (q (w 0xc43238093054a 0x3261e6826c8063 0xb8a068c2b30005 0x9a41f140db8606) (w 0x13ac21e84710296 0xf141d6817b09d2 0x7fc00380fb01aa 0x11e426f8115037a)) (q (w 0x11d4110869f042e 0xcd405782270432 0x2be2068030800f 0xc206ac2b707a5) (w 0xacc2b040f18816 0x45e0f981f504d6 0x208dc30305c1 0x208ec031081a))))) (q (q (q (q (w 0x103c018414b8822 0x5ee1eb879482bf 0xa3a0c5c3d70761 0xf5c37341a787ae) (w 0x7c61eb8814837b 0x1720a9c3d702a5 0xf5c08c405d87ae 0x7600e80308233)) (q (w 0x16a018c3d70521 0xf5c076405b87ae 0x7ce1eb86fc81db 0x2ca0fac3d70ef5) (w 0xf5c14340b387ae 0x80e35f85f083ff 0x7ea111c6d5035d 0x3640c442278ad2))) (q (q (w 0x36603582f10346 0xce01980f50f5d 0x19c207ac22302e5 0xee403f4189812a) (w 0x1fe05b8437086a 0x68e1108335059d 0x17b2111c479042d 0x137a11bc5ef037e)) (q (w 0xb642e2423d86de 0x6ba124c5ef0bda 0x104400942598e16 0x9a634f822084bb) (w 0x1e2206ac3bb01a9 0x2f42f0426d856e 0x1ac3da42758af6 0x1ae31a85890bde)))) (q (q (q (w 0x5c60b8883302dd 0x8b2142c2b1047d 0x69a133c2670506 0x69e02c841300ee) (w 0x1612143c29f0435 0x161204dc09b0fb2 0xb9c0b38305035a 0x1e4c0c085ea851f)) (q (w 0x18c413581cd04aa 0x6bc0cb874d051e 0x2c438f81f102ce 0x59e17380b7016a) (w 0x26e159809b0ac9 0x194a0c0c217093a 0x77c11f81cd8322 0x2c405a882d06a6))) (q (q (w 0x3c438f8181016e 0x59c05b80b1016a 0x1a1441081cc82cf 0x2bc41681f1035e) (w 0x77c0b386210822 0x2dc05a80b106a6 0x1bcc0d385ea82cf 0x3360b68295019a)) (q (w 0x424066818b0c61 0x1d340f8816703c6 0x2d405880b7035e 0x20b2066c239052a) (w 0x33431084111042 0x2dc0f881af0d0a 0x2082066c0b50162 0x8fa0b3c1af0d0a)))))))) (q (q (q (q (q (q (q (w 0x410b849d0136 0x33407880af105a 0x2d4058871f02da 0x59c416409b816e) (w 0x174c0af841303e2 0x2dc05a80b10136 0x26e1a983510e3a 0xd4c1aa87790865)) (q (w 0x26c066c217093a 0x3340f881668137 0x194c05b80b50162 0xa1438d41678aaa) (w 0x2c44168167015e 0x155432980b7016a 0x10440b3c09b0c7e 0x334102871e8303))) (q (q (w 0x2c405a80b708c6 0x3c40b3409b8136 0x1d204dc1810136 0x50c2f840b18562) (w 0x2de04d8316816b 0x2e202dc09b00b5 0x15c0b9409b8136 0x25c15885fc8173)) (q (w 0x76c02b855b019b 0x1fec20885f9009a 0x1360e981cf0436 0x1ef204fc09f0395) (w 0x3be07781d303aa 0x17e40e981cf050d 0x96406681da82cf 0x15c2ad81cf03a6)))) (q (q (q (w 0x33605785f902ce 0x32414d40ef81de 0x3bc2ef80f3030a 0x134066817b02da) (w 0x30c13483608193 0x7540e780c90b5a 0x642064c04d0bfe 0x120409f40cd8f6e)) (q (w 0x7440e781af0442 0x180402685ff03aa 0x120425c40c98192 0x180c0ea81cf035e) (w 0x13602685ff0192 0x326026815f0b8d 0x3be02684150b8d 0x13602684130b8d))) (q (q (w 0x12040ed84190ce5 0x86c11681af0ff6 0x1342ff80ef0bf2 0x3240e981d5039e) (w 0x107c1fa81b0809b 0x57422340c98842 0x81c15281e9024a 0x3be02681b503ca)) (q (w 0x3ce336830d0be1 0x10f209fc1430c29 0x17c2014c04d0052 0x45406f817f031e) (w 0xfc0ae84a50052 0x5cc0b781b50282 0x19442d185d90352 0x6bc36a813f0286))))) (q (q (q (q (w 0xa940cb82210dd2 0x4561b881c48053 0xa920aec2030549 0x5fe3368167833e) (w 0x1b1a0c0c71700b1 0xcd433241858446 0x6462098036831f 0xa2a0d3c0910515)) (q (w 0x13429441b1805e 0x7360268442838b 0x12a20e7c04d08f5 0x1340ec41d1809a) (w 0x756026843c83a7 0x12820ecc04d087d 0x13417941db809a 0x78e026820883bf))) (q (q (w 0x7920d5c04d0355 0x13400341e5809a 0x1640d480f4800f 0x46400e404d8bb2) (w 0x3d617d8754803b 0x44609480270221 0xfec024814702c5 0x7640e9845d0332)) (q (w 0x15aa024c0c708d2 0x11140ea8053011e 0x19442f882030332 0x75422240538b46) (w 0x1e00381a2818f 0x4660f581f70435 0x1fa0a3c2f902ad 0xa03fc1b7016e)))) (q (q (q (w 0x2942c5400385ce 0x77c05540a58b1e 0x190c0c285e68157 0x55e0f08104816f) (w 0x22209ec13d00b1 0x9ac10840038006 0x6161d4817082c7 0x106a02dc05b0dfd)) (q (w 0x48c1b686cb0d0e 0x6a61f883d3079e 0x1a1436587dd0835 0x10a4290851f093a) (w 0xfc40cf81a90736 0x6de158825c8353 0x66c0cc81350309 0xad40d541d3838e))) (q (q (w 0x6ae123824b03a2 0x43e050810f0b45 0x1fc21a80230135 0x10540c581dd0512) (w 0x8e18587d70372 0x53c0da814303a5 0x197c325859f0baa 0x6bc36a800f0926)) (q (w 0x3941d0838a80ff 0x39407d838a8317 0xdcc07481a281cb 0x2ec1e984df0736) (w 0x4242f785e90f42 0x13b204dc09b02b6 0x80418982b5039e 0x382074c0890456)))))) (q (q (q (q (q (w 0x2b2070c4470a0e 0xac427840ad8a1a 0x466107811881f7 0x19a20adc1350395) (w 0x16ac21841b982ce 0xf8c1f7826304e6 0x8ec2d341d387be 0x29e05180a70b42)) (q (w 0x160a481a10009 0x7d20a4c1890385 0x7ba03cc079043e 0xdbc17582e904b6) (w 0x18343048615066a 0x6260d784810c22 0x164433680d90b15 0x86c261824f04de))) (q (q (w 0x3c28c82170896 0x6863bf820481b3 0x1620e1c14f03a5 0x33c02c411f823e) (w 0xb60168058819f 0x16201cc03900b1 0xedc02c41d989fa 0x7a63d0805883bb)) (q (w 0x1620f7c80300b1 0x424059406180c2 0x7c628180588167 0x162043c08700b1) (w 0xcc02c41f78f76 0x136084804c8067 0x162084c13b00b1 0x8c02c409b8136)))) (q (q (q (w 0xbe404a853a8047 0x5b4019405984c2 0x4c40cc80e08067 0x6d4152850b026a) (w 0x2440ae40e1801e 0xcc09ac1430516 0x59c324403384da 0x14403681808277)) (q (w 0x78408f80bb02e6 0x85c1528123090a 0x1b601c8033036a 0x79c26a833b0f3d) (w 0x66412184470e0e 0x49409384850902 0x85c0d782a5005e 0x7240618551036a))) (q (q (w 0x17d42d386590cc6 0xa9404881e08303 0x59c0e4853b0403 0xcc1c1806d0302) (w 0x606048853a80db 0x7840d581870266 0x6d400782a5098e 0x16542f485f50bc2)) (q (w 0x78404886da830f 0x59c019806d054a 0x1b6019806d030e 0x179a0b3c0910aa1) (w 0xcc036813b8276 0x61e04c853a80db 0xc5400b41ab826e 0x2642994017905e))))) (q (q (q (q (w 0x81604981e08407 0xcc0368209854a 0x15c04a85588067 0x47c29d80bb02e6) (w 0x12140da8123026e 0xd1c1ef406d842e 0xb429d4211869a 0x1b60da806d026e)) (q (w 0x86a10fc0970ad5 0x5362f2826b029a 0x1c1c0cd80bf088d 0x124c0f282a5096a) (w 0x84410b8485001e 0x2fe0a781af0e9a 0x19c20f2c1e10549 0x104401942238122))) (q (q (w 0x8e403680008473 0x61211cc5f102da 0x66c0cc80d30142 0x121415281b50e0e) (w 0x6bc3a68211042e 0xd5c11c80d3829e 0x3ec00041858066 0x5c405480ea81f7)) (q (w 0x2a60e6846b08de 0x5b41d7841101f5 0x179428785e081d7 0x23c0a382ed04a2) (w 0x3ee2f380910a76 0x3ec0f080f50aed 0x179c07585f507e2 0x3d60c280eb8066)))) (q (q (q (w 0x284004803d0151 0x1c0434d8707104a 0x260e381050926 0xcc1ab80d301e9) (w 0xa3207ac0930153 0xcc06a810900b6 0xc8a07dc0a9030a 0x17d411780970822)) (q (w 0xcc07a80fb03c2 0x16c24d40f58152 0x124c380882500ae 0x10440008097013e) (w 0x16e0b680d50212 0xe0c02d81e10011 0x24c0a7803306ae 0x260c280a901ea))) (q (q (w 0x59c0f0405b826a 0x2a60e3830d02fa 0x3c2498009013e 0x16a004c05b01d6) (w 0x26004820904da 0xca02dc0990165 0x6d2004c00901e2 0x96c05540338356)) (q (w 0x27e16283f70316 0x37c12184ad0345 0x5b4041803903e2 0x9ec2f681af0902) (w 0x20e00485f10bde 0x5b401c812b03e1 0x2ce0b486428157 0x3560d7874d0385))))))) (q (q (q (q (q (q (w 0xb9c18581490531 0x2cc03f833501aa 0x2ac007849302da 0x31a06ac0090106) (w 0x31402081310332 0x20940da82a50142 0x84410b84850e0e 0x56c0d7874d029e)) (q (w 0x622020c00f0926 0xb5a063c0b1049e 0x13ec1fa824b01ca 0x89406381b50c2a) (w 0x86406b84810292 0xcd41ef83e304fe 0x6bc3a6816d00fe 0x10432240c7829e))) (q (q (w 0x1fc19a83e3018e 0x6bc3a6816d0166 0x2405580d5029e 0x1c40ab40b38106) (w 0xb9c16f406980d2 0x1862038c3e30416 0xcd41ef824f013e 0x53c108821901ae)) (q (w 0x124c0ad81af0e9a 0x6e405381d7001e 0x27c186866c813f 0x2cc287800f0926) (w 0x1ea04fc0830012 0x19240b281fb00e2 0x1d34034809f010a 0x2410c80d7035e)))) (q (q (q (w 0x1a60598083029e 0x36405f808f0add 0x6e433186190c76 0xaf40fe40718012) (w 0x29c0388261058a 0x2405980690156 0x88c06c40718106 0x2ac0dc80710c2a)) (q (w 0x20c00480b300d2 0x1a405581b9044e 0x86406b80830166 0x17c401980698012) (w 0x1ee0c7865e80e3 0x34a041c47f0b11 0x74c0498083066a 0x1d3400784930606))) (q (q (w 0x53c0348009035e 0x3742a4408380e2 0x1041f140858cc6 0x53c0d7874d066a) (w 0x2640dc80850083 0x1c4004808300d2 0x20e038808302fe 0x402019c0330be1)) (q (w 0x124c0e5806b013a 0x1fa035c009001e 0x1c4035816d0082 0x14a020c0690106) (w 0x71c0b78825018a 0x6d403d80e509f6 0x124c020865f0cca 0x120410b8485001e))))) (q (q (q (q (w 0x2410c80d7035e 0x17c2020c071029e 0x5b42f6824906de 0x10400481af0902) (w 0x1fc061870680a7 0x85c242816d00a6 0x1b40a540418082 0x14e2f8804102da)) (q (w 0x104029835701a5 0x14e051810e8083 0x162a034c0b50081 0xa940ce8143034e) (w 0x1d2020c04100d2 0xcc2f885e700b2 0x14d41b780e08067 0x6d409b85490a8a))) (q (q (w 0x1040b6811c80b3 0x164048829880d3 0xcc00784930162 0x1a621180690082) (w 0x76a035c041015d 0x9c410982290506 0x1ac00084650196 0x6d40e380f90332)) (q (w 0x1a42d1865f0c8a 0x131c249803302da 0x104078800f0a16 0x196440280e080d3) (w 0x3cc0538041061a 0xcc004800f0926 0x104078806900d7 0x572036c09300d3)))) (q (q (q (w 0x108c036809900b2 0x104034803301e2 0x40c233800c8083 0x15bc00084450172) (w 0x1964047841102b6 0x66c0f080f30b4e 0x12143fd819f0332 0x85c10d82a50926)) (q (w 0x5b40358357001e 0x3609a80330082 0x13c223825703a1 0x5bc04a81450a76) (w 0x2ec17c82b50576 0x48c07c81e90586 0x6d41528493090a 0x1654006800f042e))) (q (q (w 0x752019c5e70bd2 0x111404b855900aa 0x51404c853b0266 0x2ec0b7817302a2) (w 0x121409180f903d2 0x165410b81b5054a 0x7a2019c0330bd2 0x1060da80bb0246)) (q (w 0x53c10b848502de 0x1fdc0f440338066 0xcc07881b50246 0x752019c16d001a) (w 0x42c2528155007a 0x1c1c10880a10182 0x6040cc814f104a 0x1d3410b84850392)))))) (q (q (q (q (q (w 0xa9401981b5035e 0x71407481a2807b 0x111c1b8800b03c6 0x92411b803f028a) (w 0x17a42f7827b0aee 0x1c1c0b9816f0b2a 0x240b6867d0186 0x1214152800d0782)) (q (w 0x35c0d78481042e 0x6d409381250432 0x240db82c28013 0x124c211803d0532) (w 0x6d4091800d001e 0xac408e40098066 0xf60b6800d8006 0x72401e80910a85))) (q (q (w 0xa01ec0090066 0x3414c403f8562 0x3c2498009007a 0x360c3800982da) (w 0x3423f80170405 0x2400784930392 0x8140e340098066 0x20a42128212801b)) (q (w 0x71c0f0808f05f2 0x242fa800f0926 0x3c249800d0bce 0x124c054400d8012) (w 0x340198009001e 0x240af80608013 0x5e0048060801b 0x17c4019c29d0a75)))) (q (q (q (w 0xe241cd80cc807b 0x15612082430416 0xec14981790241 0x176200bc039002e) (w 0xe600b80090286 0x12e407386bd0375 0x191432081650c86 0x6bc240821d0bce)) (q (w 0x2641454059802e 0x5c01c803700b2 0xe40af80170362 0x2440e48538806f) (w 0x11fc2ba40398012 0x242e2803900b3 0xe600b800f0926 0x82c009834b0299))) (q (q (w 0x18612084150126 0x184034c1c90f09 0x16c0bd85f5008a 0x8d400a85e702be) (w 0x11601c8037002e 0x5ec19e830d0c91 0x3c249815f00c3 0xe40228037002a)) (q (w 0x7e4008870c80d7 0x90c049805b082a 0x5c3d3806b02be 0xe2035c039006e) (w 0x5ac19e406d802a 0x150c3c0864900e3 0x57c02d820880eb 0x1ac017806d00ea))))) (q (q (q (q (w 0xdc0078493008a 0x57a022c0170072 0x17bc01c805504f6 0x35c11a8069006e) (w 0x15600b80450432 0x90410581bb02bd 0x16e321864101ce 0xb4408b80510525)) (q (w 0x79c20a80130022 0x2b4121815f012e 0x86c3fd803700b6 0xe40228055002a) (w 0x6cc05b4011802e 0x11fc0e48532806f 0xdc049800f0926 0x540088025005e))) (q (q (w 0x5c022803900aa 0x5e049812c8023 0xe2012c0090b8a 0x912008c0110826) (w 0x24071402f8132 0x173a01bc1910022 0x108201cc009082a 0x19ec2a180950ac6)) (q (w 0x242e7841304a6 0x4c007850b0c16 0xdc00886450072 0x2404c8264806f) (w 0x157201cc011006e 0x34400f404581a2 0x7e1818097008a 0x3c249847f0149)))) (q (q (q (w 0x4c01b8093003e 0x4401c8415007a 0xe200fc0370132 0x2ec0ec403d882a) (w 0x4dc29e81eb0e6e 0x116110869f036a 0x3f412f81ed0091 0xf2c04584b90456)) (q (w 0x4dc0278335047a 0x44004853d0c26 0x1274273873d0432 0x1a7c1b78675042e) (w 0x8cc22440498442 0x1a7c00880450092 0x1522022c0990442 0x2640198045053a))) (q (q (w 0x18240ba805c8067 0x7ac22b824c808b 0xca022c117008a 0x1d3401e801303fe) (w 0x7e01b801f035e 0x1e43328041037d 0xe420a8013042a 0xce00f865f0022)) (q (w 0x4c1a782b3043d 0x197c0198637082a 0xdc01c801f0c2a 0xda006c00d0022) (w 0xa2c006401f8132 0x104c01c400d803e 0x77c25d400d801a 0x10c21d819f089e))))))))) (q (q (q (q (q (q (w 0x155c15f82c2803f 0xce00680090b9e 0x4f408f81ef0fe1 0x4f4019800d005a) (w 0x192019c00d012a 0x3201bc0110012 0x11c14c4039867a 0x440078493098e)) (q (w 0xf620a808f0026 0xfc41604041806e 0x542f38649033e 0xe40208037082a) (w 0xa5a01cc03302f6 0x3400a85e70046 0xcc0078493006e 0x6d426c83888047))) (q (q (w 0x5943168643041e 0x3401180150c16 0x8842738033006e 0x1b6a011c0390022) (w 0x23c3bf84410352 0x3c263800d008e 0xdc20a80130022 0x99c0ed835a8083)) (q (w 0x7ac227818b044a 0x594321819f0876 0x167430586410c92 0x105400980410bce) (w 0x3c28c8493006e 0x4411084e70d3e 0x8e01980390046 0x82c2e6879100b1)))) (q (q (q (w 0x175c3e5838f031a 0x7c2ee833d0502 0x124c28c84e70496 0x17242ea800f0442) (w 0x17142c985d10b9e 0x440bd800d0012 0x3419e82008067 0xcf401e803982f6)) (q (w 0x8c019817b001a 0x1b6c20a81a0807b 0xcf409d8039007a 0xcc008817b001a) (w 0x1e4414c40398046 0x12ec13e81ce807b 0x67c21583dd022a 0x192400283f10086))) (q (q (w 0xe3c105820d007a 0x19040b2864301ce 0x179c31e859d0c16 0x3c28c850b0926) (w 0x1d3411084e70d3e 0x1622002c011035e 0x15ea01ec54b0462 0x14ca020c53d0462)) (q (w 0x39c020811108fe 0x11e40078493007a 0x1201ec011042e 0x8c0198039002a) (w 0xce00a8032800b 0x1840b282ab0c85 0x342f3860b0c5a 0x884273800f0926))))) (q (q (q (q (w 0x8c00280330022 0x2440678138800b 0x34004802d010e 0x8c20980368047) (w 0xfc0094023800a 0x124c125801f0bba 0x442e4800f0a32 0x164c2e885cf0046)) (q (w 0x1420880090b8a 0x109a002c0050826 0x17142e785c9017a 0x1200fc0110012) (w 0x11fc2a940238132 0x105400980d10ab2 0x25c01280930606 0x7940078493000a))) (q (q (w 0x12016c0050126 0xcf40f240338126 0xde006803302f6 0x6d4091812f0135) (w 0x1a7c006853b0bda 0x4413a40398442 0x15fc159834e8083 0xa9423f867d0aa6)) (q (w 0x4c020800f0926 0xdc0ee8039082a 0xcc0068023012e 0x7940168005004a) (w 0x1401284130066 0x14cc0b18550806f 0x4a429d8541037a 0x46201cc1e10116)))) (q (q (q (w 0x17942f685ef004e 0xf400885e10a76 0x4c0198039067a 0x8c006817b082a) (w 0xb40028025006e 0x1600280250826 0x242e28017003d 0x24002815e8013)) (q (w 0x12004c0f7000b 0x1dc002400d80fa 0x4e03780048023 0x1200bc1930009) (w 0x9e4002401f832a 0x960bb80048047 0x12013c04b0009 0x564002402d81da))) (q (q (w 0xde0f980048067 0x1200ec01d0009 0x1f8c002403983ee 0x17340c685c8800b) (w 0x65c01c403d8baa 0x10641164039854a 0x1a7c135834f06b6 0x190c110815f066a)) (q (w 0x187432081eb0c5a 0xf601e85d68083 0x54a01cc0110071 0x6fa021c64900ce) (w 0x4340da4007800e 0x732003c0c3000e 0x5bc0b981510016 0xa8c00381130976)))))) (q (q (q (q (q (w 0x6fc10b848508f2 0x11f401840078186 0xe2005c11b0606 0xac34040318286) (w 0x25433f402b812a 0x113409280c9008f 0x50c322824b036a 0x142c014813f06ae)) (q (w 0x85c23c8053001e 0x50c026400f8072 0xe438780510822 0xac145400f801e) (w 0x222007c039001e 0x191435c828b008e 0x3c00680130286 0x644322400d8072))) (q (q (w 0x7d2006c00d0062 0xdc010801902c2 0x18cc0778566801f 0x5ca009c64b0b3e) (w 0x30c0b940298102 0x121401e80290026 0x17c10c80d7042e 0x37c00c808d00a2)) (q (w 0x3c0168039006e 0x24403340138822 0x5f40e380070a86 0x18f42e786410c86) (w 0xe420880130b3a 0x1e0168217093a 0x18c04782b104ed 0xdc00c802b011a)))) (q (q (q (w 0x3e0038001001e 0xac30581110a85 0xe401b800f01be 0x1e003821708f2) (w 0x52007c079082a 0x12009c0070826 0x1c402182a5032e 0x1c0068013001e)) (q (w 0x1c156801c800b 0x54020860a801b 0x140068413082a 0x122c3874005800e) (w 0x71c0cb80170032 0xda003c217093a 0x1ca006c0050076 0x84012400f8252))) (q (q (w 0x3400280350482 0x1600880050e1e 0x12006c019006d 0x69401940138132) (w 0x5601c8071089a 0xe5c00d80250119 0x8c01981c1020e 0xb400980150012)) (q (w 0x5ca004c0050126 0x104401e817d01fe 0x86424e848501ae 0x8402880db042e) (w 0x3401b808d01be 0x1401c80090132 0xa940c18550802b 0xe4009801b8392))))) (q (q (q (q (w 0x4e0028093002a 0x4c031800d0119 0x504007808a801b 0x6400b801f032e) (w 0xa840228051011a 0x1fec3a684130016 0x26401c821b035e 0x24c00d400b800a)) (q (w 0x3420a80990016 0x2601c80050012 0x18c3874007800e 0x45a003c009000e) (w 0x1c3c01a80510d82 0xa8410d87fb0a1e 0x2404c8007082a 0x12003c039000a))) (q (q (w 0x160088007012e 0x140784007815e 0x5bc02b87c68013 0xe40138141040e) (w 0xa940cb8217090a 0x140af80af0002 0xbc2e740098012 0x2bc3b181b50006)) (q (w 0x140af80390012 0x14e40d683c88007 0x242ee81c9054a 0x140af80390006) (w 0x6a004c0950007 0xfc154400b811e 0xe400480070002 0xe400580028003)))) (w 0xc04b80090002 0x502be 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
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
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u40 (R u34 Z1810 34) 40),Z2998,Z4093⟩,⟨(R Z695 u16 16),(R u34 Z2131 34),Z3575,(R Z695 u16 16)⟩,⟨(R u82 Z1107 82),Z2357,Z3840,(R u82 Z1107 82)⟩,⟨Z1453,(R Z2697 u124 124),Z3952,Z1453⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1905,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4117⟩,⟨(R u18 (R u1 Z833 1) 18),Z2198,Z3632,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2390 63),Z3879,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1507,Z2762,Z4007,Z1507⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3320,Z4135⟩,⟨Z934,(R u60 Z2243 60),Z3737,Z934⟩,⟨Z1235,(R (R Z2538 u81 81) u97 97),Z3908,Z1235⟩,⟨(R Z1552 u96 96),Z2859,Z4031,(R Z1552 u96 96)⟩⟩,⟨⟨(R u79 Z557 79),(R u40 Z2031 40),Z3493,Z4155⟩,⟨Z1025,(R (R Z2325 u111 111) u125 125),Z3800,Z1025⟩,⟨(R u18 Z1308 18),(R (R Z2620 u55 55) u59 59),Z3930,(R u18 Z1308 18)⟩,⟨(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z4053,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1839 98),(R Z3015 u124 124),Z4104⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2151 98),Z3591,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1129,Z2363,Z3854,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3956,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z319,(R u40 (R u34 Z1916 34) 40),(R (R Z3199 u61 61) u64 64),Z4121⟩,⟨(R u18 Z890 18),(R u123 Z2212 123),Z3641,(R u18 Z890 18)⟩,⟨(R u32 Z1190 32),Z2435,Z3883,(R u32 Z1190 32)⟩,⟨(R u32 Z1514 32),Z2773,Z4017,(R u32 Z1514 32)⟩⟩,⟨⟨Z469,(R u40 Z2014 40),Z3331,Z4140⟩,⟨Z940,Z2267,Z3760,Z940⟩,⟨Z1242,(R u34 (R u18 Z2557 18) 34),Z3912,Z1242⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u40 Z2878 40),Z4038,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨Z618,Z2074,Z3500,Z4161⟩,⟨(R Z1044 u5 5),Z2330,Z3810,(R Z1044 u5 5)⟩,⟨(R u82 Z1332 82),Z2630,Z3935,(R u82 Z1332 82)⟩,⟨Z1754,(R u123 Z2952 123),Z4057,Z1754⟩⟩⟩,⟨⟨⟨Z158,(R Z1874 u5 5),(R u127 (R u123 Z3061 123) 127),Z4108⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z2160 98),Z3613,(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2369,Z3861,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2732,Z3981,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z336,(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),Z4126⟩,⟨(R u82 Z909 82),(R u60 Z2229 60),Z3686,(R u82 Z909 82)⟩,⟨(R u32 Z1197 32),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3895,(R u32 Z1197 32)⟩,⟨Z1533,Z2782,Z4023,Z1533⟩⟩,⟨⟨Z512,(R u40 Z2020 40),Z3341,Z4145⟩,⟨(R (R Z967 u67 67) u81 81),Z2280,Z3765,(R (R Z967 u67 67) u81 81)⟩,⟨Z1251,(R u98 (R u82 Z2583 82) 98),Z3917,Z1251⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z4042,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z648 79),Z2091,Z3528,(R u79 Z648 79)⟩,⟨(R u69 Z1063 69),Z2339,Z3823,(R u69 Z1063 69)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R u60 Z2655 60),Z3941,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩,⟨Z1769,(R u60 Z2966 60),Z4061,Z1769⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1892,(R u60 Z3085 60),Z4113⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z2193 u59 59),Z3617,(R u80 (R u79 Z812 79) 80)⟩,⟨(R Z1176 u95 95),Z2375,Z3873,(R Z1176 u95 95)⟩,⟨(R u32 Z1501 32),(R (R Z2752 u119 119) u125 125),Z3995,(R u32 Z1501 32)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1984 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4130⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u60 Z2239 60),Z3722,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1212,Z2512,Z3901,Z1212⟩,⟨Z1546,Z2793,Z4027,Z1546⟩⟩,⟨⟨Z532,(R u40 Z2027 40),Z3451,Z4151⟩,⟨(R u82 Z997 82),Z2307,Z3787,(R u82 Z997 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2604,Z3924,(R (R Z1285 u73 73) u81 81)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2920,Z4046,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u79 (R u69 Z659 69) 79),(R (R Z2114 u73 73) u97 97),Z3543,(R u79 (R u69 Z659 69) 79)⟩,⟨(R u18 Z1087 18),Z2344,Z3830,(R u18 Z1087 18)⟩,⟨(R u123 Z1387 123),Z2670,Z3947,(R u123 Z1387 123)⟩,⟨(R (R Z1796 u67 67) u97 97),(R u60 Z2977 60),Z4081,(R (R Z1796 u67 67) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u40 (R u34 Z1811 34) 40),Z3010,Z4095⟩,⟨(R u80 Z713 80),(R u34 Z2134 34),Z3577,(R u80 Z713 80)⟩,⟨(R u82 Z1113 82),Z2358,Z3841,(R u82 Z1113 82)⟩,⟨Z1464,Z2700,Z3953,Z1464⟩⟩,⟨⟨Z261,(R u40 (R u34 Z1906 34) 40),Z3177,Z4118⟩,⟨(R u18 (R u1 Z836 1) 18),(R u123 Z2199 123),Z3633,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1182,(R u63 Z2394 63),Z3880,Z1182⟩,⟨Z1510,Z2763,Z4009,Z1510⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3325,Z4136⟩,⟨Z935,Z2250,Z3739,Z935⟩,⟨Z1236,(R (R Z2539 u81 81) u97 97),Z3909,Z1236⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u40 Z2871 40),Z4033,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2064,Z3495,Z4157⟩,⟨Z1027,(R (R Z2326 u111 111) u125 125),Z3801,Z1027⟩,⟨(R Z1311 u28 28),(R u123 Z2622 123),Z3931,(R Z1311 u28 28)⟩,⟨(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z4054,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1852,(R u127 (R u123 Z3055 123) 127),Z4105⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2154 98),Z3593,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1130,Z2365,Z3858,Z1130⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3957,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u40 (R u34 Z1917 34) 40),(R (R Z3200 u61 61) u64 64),Z4123⟩,⟨(R u18 (R Z900 u2 2) 18),(R u123 Z2216 123),Z3642,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1191 32),(R u40 Z2446 40),Z3884,(R u32 Z1191 32)⟩,⟨(R u32 Z1515 32),Z2776,Z4018,(R u32 Z1515 32)⟩⟩,⟨⟨Z471,(R u40 Z2016 40),Z3333,Z4141⟩,⟨Z948,(R Z2273 u124 124),Z3762,Z948⟩,⟨Z1245,(R u34 (R u18 Z2560 18) 34),Z3913,Z1245⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R Z2881 u55 55) u64 64),Z4039,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨Z628,Z2076,Z3505,Z4162⟩,⟨(R Z1046 u5 5),Z2331,Z3813,(R Z1046 u5 5)⟩,⟨Z1337,(R u123 Z2640 123),Z3936,Z1337⟩,⟨Z1763,(R u123 Z2954 123),Z4058,Z1763⟩⟩⟩,⟨⟨⟨Z159,Z1880,(R u127 (R u123 Z3062 123) 127),Z4109⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z2163 98),Z3614,(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2370,Z3864,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3983,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4127⟩,⟨(R u82 Z910 82),(R u60 Z2233 60),Z3697,(R u82 Z910 82)⟩,⟨(R u32 Z1199 32),Z2488,Z3896,(R u32 Z1199 32)⟩,⟨Z1535,Z2783,Z4024,Z1535⟩⟩,⟨⟨Z515,(R u40 Z2021 40),Z3422,Z4146⟩,⟨(R u18 Z971 18),(R Z2297 u61 61),Z3773,(R u18 Z971 18)⟩,⟨Z1262,(R u98 (R u82 Z2586 82) 98),Z3918,Z1262⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4043,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u69 Z652 69),Z2096,Z3536,(R u69 Z652 69)⟩,⟨Z1064,Z2341,Z3826,Z1064⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R u60 Z2656 60),Z3943,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩,⟨Z1777,(R u60 Z2968 60),Z4062,Z1777⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u69 Z1893 69),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4114⟩,⟨(R u80 Z816 80),(R Z2194 u59 59),Z3618,(R u80 Z816 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2380,Z3874,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1502 32),Z2753,Z3997,(R u32 Z1502 32)⟩⟩,⟨⟨(R u40 Z369 40),Z1997,Z3317,Z4132⟩,⟨Z917,(R u60 Z2240 60),Z3724,Z917⟩,⟨Z1215,Z2513,Z3902,Z1215⟩,⟨(R Z1547 u96 96),Z2794,Z4028,(R Z1547 u96 96)⟩⟩,⟨⟨(R Z534 u15 15),(R u40 Z2028 40),Z3452,Z4152⟩,⟨(R u82 Z1000 82),Z2309,Z3789,(R u82 Z1000 82)⟩,⟨Z1288,(R (R Z2615 u55 55) u59 59),Z3926,Z1288⟩,⟨(R u98 Z1735 98),Z2921,Z4047,(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z2115 u73 73) u97 97),Z3564,(R u79 Z660 79)⟩,⟨(R u18 Z1089 18),Z2345,Z3833,(R u18 Z1089 18)⟩,⟨(R (R Z1443 u96 96) u124 124),Z2679,Z3949,(R (R Z1443 u96 96) u124 124)⟩,⟨Z1799,(R u60 Z2981 60),Z4083,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u98 Z1827 98),(R Z3012 u124 124),Z4097⟩,⟨Z722,(R u98 Z2145 98),Z3579,Z722⟩,⟨(R u82 Z1115 82),Z2359,Z3847,(R u82 Z1115 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2707,Z3954,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z300,(R u34 Z1910 34),Z3196,Z4119⟩,⟨(R u18 (R u1 Z838 1) 18),(R u123 Z2204 123),Z3635,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1184 32),(R u63 Z2396 63),Z3881,(R u32 Z1184 32)⟩,⟨(R u32 Z1512 32),Z2767,Z4011,(R u32 Z1512 32)⟩⟩,⟨⟨Z459,(R (R Z2010 u111 111) u119 119),Z3327,Z4137⟩,⟨Z937,Z2254,Z3756,Z937⟩,⟨Z1239,Z2541,Z3910,Z1239⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2872,Z4034,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z2065,Z3496,Z4158⟩,⟨Z1032,(R (R Z2328 u111 111) u125 125),Z3803,Z1032⟩,⟨(R u82 Z1319 82),Z2624,Z3933,(R u82 Z1319 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2940 123),Z4055,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1855,(R u127 (R u123 Z3056 123) 127),Z4106⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2157 98),Z3594,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1132,Z2367,Z3859,Z1132⟩,⟨(R Z1494 u95 95),(R (R Z2724 u55 55) u61 61),Z3958,(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4124⟩,⟨(R u82 Z906 82),(R Z2218 u111 111),Z3644,(R u82 Z906 82)⟩,⟨Z1192,(R (R Z2458 u16 16) u64 64),Z3885,Z1192⟩,⟨(R u32 Z1516 32),Z2779,Z4020,(R u32 Z1516 32)⟩⟩,⟨⟨Z472,(R u40 Z2017 40),Z3335,Z4142⟩,⟨Z950,Z2276,Z3763,Z950⟩,⟨Z1247,(R u34 (R u18 Z2561 18) 34),Z3914,Z1247⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2898,Z4040,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),Z2077,Z3517,Z4164⟩,⟨Z1051,Z2332,Z3816,Z1051⟩,⟨Z1341,Z2647,Z3937,Z1341⟩,⟨Z1766,(R Z2963 u125 125),Z4059,Z1766⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1881,(R u127 (R u123 Z3063 123) 127),Z4110⟩,⟨(R u80 (R u79 Z808 79) 80),Z2170,Z3615,(R u80 (R u79 Z808 79) 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2371,Z3866,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3985,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1958,(R (R Z3226 u125 125) u128 128),Z4128⟩,⟨(R u82 Z912 82),(R u60 Z2235 60),Z3716,(R u82 Z912 82)⟩,⟨(R u32 Z1200 32),Z2499,Z3898,(R u32 Z1200 32)⟩,⟨Z1536,Z2787,Z4025,Z1536⟩⟩,⟨⟨Z520,(R u40 Z2025 40),Z3432,Z4147⟩,⟨(R u18 Z983 18),(R Z2299 u61 61),Z3774,(R u18 Z983 18)⟩,⟨Z1268,(R u98 (R u82 Z2587 82) 98),Z3922,Z1268⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4044,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u69 Z653 69),Z2102,Z3539,(R u69 Z653 69)⟩,⟨(R u69 Z1065 69),Z2342,Z3828,(R u69 Z1065 69)⟩,⟨Z1381,(R u60 Z2664 60),Z3944,Z1381⟩,⟨Z1778,(R u60 Z2969 60),Z4064,Z1778⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u69 Z1894 69),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4115⟩,⟨(R u80 Z818 80),(R Z2195 u59 59),Z3619,(R u80 Z818 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 Z2385 63),Z3875,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1503 32),Z2755,Z3999,(R u32 Z1503 32)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3318,Z4133⟩,⟨Z922,Z2241,Z3733,Z922⟩,⟨Z1218,Z2525,Z3906,Z1218⟩,⟨(R Z1549 u96 96),Z2802,Z4029,(R Z1549 u96 96)⟩⟩,⟨⟨(R u79 Z544 79),(R u40 Z2029 40),Z3488,Z4153⟩,⟨(R u82 Z1009 82),(R (R Z2323 u111 111) u125 125),Z3791,(R u82 Z1009 82)⟩,⟨(R u18 Z1293 18),(R (R Z2616 u55 55) u59 59),Z3928,(R u18 Z1293 18)⟩,⟨(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z4049,(R u98 Z1736 98)⟩⟩,⟨⟨(R u69 Z664 69),(R u34 Z2122 34),Z3572,(R u69 Z664 69)⟩,⟨(R u18 Z1094 18),Z2349,Z3835,(R u18 Z1094 18)⟩,⟨(R (R Z1445 u96 96) u124 124),Z2680,Z3950,(R (R Z1445 u96 96) u124 124)⟩,⟨(R u34 Z1801 34),Z2990,Z4085,(R u34 Z1801 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u98 Z1828 98),(R Z3013 u124 124),Z4103⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2148 98),Z3589,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1120 82),Z2361,Z3849,(R u82 Z1120 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2710,Z3955,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z310,(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),Z4120⟩,⟨(R u18 (R u1 Z840 1) 18),(R u123 Z2210 123),Z3639,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1187 32),(R u63 Z2399 63),Z3882,(R u32 Z1187 32)⟩,⟨(R u32 Z1513 32),Z2768,Z4015,(R u32 Z1513 32)⟩⟩,⟨⟨Z460,(R u40 Z2013 40),Z3328,Z4138⟩,⟨Z938,Z2262,Z3758,Z938⟩,⟨Z1241,(R u34 (R u18 Z2551 18) 34),Z3911,Z1241⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u40 Z2875 40),Z4036,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z2067,Z3498,Z4159⟩,⟨Z1038,Z2329,Z3806,Z1038⟩,⟨(R u82 Z1323 82),(R u123 Z2629 123),Z3934,(R u82 Z1323 82)⟩,⟨Z1746,(R u123 Z2941 123),Z4056,Z1746⟩⟩⟩,⟨⟨⟨Z146,Z1866,(R u127 (R u123 Z3057 123) 127),Z4107⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z2158 98),Z3596,(R u80 (R u79 Z804 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2368,Z3860,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3960,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1936 98),Z3223,Z4125⟩,⟨(R u82 Z907 82),Z2223,Z3665,(R u82 Z907 82)⟩,⟨(R u32 Z1196 32),(R u80 Z2474 80),Z3886,(R u32 Z1196 32)⟩,⟨Z1532,Z2781,Z4022,Z1532⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u40 Z2019 40),Z3339,Z4144⟩,⟨Z961,Z2277,Z3764,Z961⟩,⟨Z1248,(R u98 (R u82 Z2577 82) 98),Z3915,Z1248⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4041,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z647 79),Z2086,Z3524,Z4166⟩,⟨Z1058,Z2333,Z3817,Z1058⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R u60 Z2652 60),Z3939,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩,⟨Z1768,Z2965,Z4060,Z1768⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1886,(R (R u123 Z3068 123) u124 124),Z4111⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z2191 u59 59),Z3616,(R u80 (R u79 Z810 79) 80)⟩,⟨Z1167,Z2374,Z3868,Z1167⟩,⟨Z1500,(R (R Z2750 u119 119) u125 125),Z3993,Z1500⟩⟩,⟨⟨(R u69 Z342 69),(R u40 Z1959 40),(R (R Z3227 u125 125) u128 128),Z4129⟩,⟨(R u82 Z914 82),Z2236,Z3719,(R u82 Z914 82)⟩,⟨(R u32 Z1202 32),Z2511,Z3900,(R u32 Z1202 32)⟩,⟨Z1545,Z2788,Z4026,Z1545⟩⟩,⟨⟨Z522,(R u40 Z2026 40),Z3434,Z4148⟩,⟨(R u18 Z986 18),(R Z2300 u61 61),Z3784,(R u18 Z986 18)⟩,⟨Z1274,Z2594,Z3923,Z1274⟩,⟨(R u34 Z1719 34),Z2912,Z4045,(R u34 Z1719 34)⟩⟩,⟨⟨(R u79 (R u69 Z658 69) 79),(R (R Z2112 u73 73) u97 97),Z3540,(R u79 (R u69 Z658 69) 79)⟩,⟨(R u69 Z1069 69),Z2343,Z3829,(R u69 Z1069 69)⟩,⟨(R u123 Z1383 123),(R u60 Z2665 60),Z3945,(R u123 Z1383 123)⟩,⟨Z1789,Z2972,Z4079,Z1789⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u69 Z1898 69),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4116⟩,⟨(R (R u80 Z829 80) u96 96),(R Z2196 u59 59),Z3620,(R (R u80 Z829 80) u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2388 63),Z3876,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1504 32),Z2757,Z4005,(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2006 u104 104) u111 111),Z3319,Z4134⟩,⟨Z926,(R u60 Z2242 60),Z3735,Z926⟩,⟨(R Z1229 u96 96),(R (R Z2537 u81 81) u97 97),Z3907,(R Z1229 u96 96)⟩,⟨(R Z1550 u96 96),Z2804,Z4030,(R Z1550 u96 96)⟩⟩,⟨⟨(R u79 Z545 79),(R u40 Z2030 40),Z3489,Z4154⟩,⟨Z1023,(R Z2324 u111 111),Z3794,Z1023⟩,⟨(R u18 Z1306 18),(R (R Z2619 u55 55) u59 59),Z3929,(R u18 Z1306 18)⟩,⟨(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),Z4051,(R u98 Z1737 98)⟩⟩,⟨⟨(R Z694 u16 16),(R u34 Z2125 34),Z3574,(R Z694 u16 16)⟩,⟨Z1100,Z2356,Z3837,Z1100⟩,⟨Z1452,Z2692,Z3951,Z1452⟩,⟨(R u34 Z1802 34),Z2997,Z4091,(R u34 Z1802 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
