import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2564808 : Store4 := (node (node (node (node (node (lf 548871) (lf 15906218155) (lf 52232775720983) (lf 3260741)) (node (lf 1466523) (lf 16443187381) (lf 14832738461) (lf 3408249)) (node (lf 120409073901723) (lf 680003) (lf 130307900334283) (lf 15369207836)) (node (lf 1876137) (lf 15906480331) (lf 3416479) (lf 13825065027))) (node (node (lf 2885902347) (lf 97318524510351) (lf 118761685827734) (lf 3277139)) (node (lf 47832447049751) (lf 101167352037526) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 1302559) (lf 56630687948871) (lf 62129722695729) (lf 128653464518686)) (node (lf 127005338443943) (lf 13893157006) (lf 3178789) (lf 133054732320846))) (node (node (lf 43432789794827) (lf 7583703081) (lf 977398781112287384) (lf 3318163)) (node (lf 10330573015638421454856) (lf 1414162721943142426) (lf 57731273482311) (lf 9664503824)) (node (lf 87971601760398) (lf 860233) (lf 1099011914909499570) (lf 102266258800686)) (node (lf 11879653513) (lf 12470512453668838203458) (lf 3440943) (lf 15704342629))) (node (node (lf 2214731791) (lf 12550840499) (lf 120960977617050) (lf 3457387)) (node (lf 32437673631771) (lf 499757) (lf 62129454243881) (lf 10201374744)) (node (lf 10805829789) (lf 99740291233316286277107722) (lf 7852630077) (lf 12214640694)) (node (lf 102816082665643) (lf 7852466261) (lf 3391803) (lf 102816082665643)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 47834326425623) (lf 3211591)) (node (lf 29139004497941) (lf 9002857885867424759956) (lf 6376087583) (lf 3506553)) (node (lf 51131384602653) (lf 11953940565911115726914) (lf 129758144512170) (lf 133051376877596)) (node (lf 125356406571176) (lf 15906480269) (lf 3547567) (lf 1876035))) (node (node (lf 112711552868493) (lf 96768768688270) (lf 5973401673) (lf 3424599)) (node (lf 14429659287) (lf 101717040857256) (lf 133056343867619) (lf 3539327)) (node (lf 18144022421519) (lf 118211393167559) (lf 1990771) (lf 12214255651)) (node (lf 126455515512999) (lf 5302198289) (lf 3309861) (lf 126458199326806))) (node (node (lf 43433863536647) (lf 97318457409704) (lf 51133398278219) (lf 3342691)) (node (lf 119307817394325) (lf 103366643826842) (lf 1612345848116297798) (lf 9664593936)) (node (lf 18144022470673) (lf 13490512009) (lf 7852679221) (lf 119858445107246)) (node (lf 15637749897) (lf 133605361361107) (lf 3162419) (lf 16241279077))) (node (node (lf 97316511015049) (lf 133603213631667) (lf 6241869909) (lf 3408241)) (node (lf 50029859659787) (lf 103916332548268) (lf 7584161833) (lf 10201464856)) (node (lf 88521223381137) (lf 129207314800843) (lf 208914994659388) (lf 12214730806)) (node (lf 102266259734699) (lf 16443416787) (lf 3522875) (lf 102266259734699)))) (node (node (node (lf 4765048839) (lf 26941189349415) (lf 12617996333166656798742) (lf 3260747)) (node (lf 99516339658901) (lf 170427993604118) (lf 12913148743045081579550) (lf 3375485)) (node (lf 121506572181645) (lf 1745101) (lf 7584194667) (lf 102265185058846)) (node (lf 56628540153895) (lf 6375989323) (lf 3244315) (lf 16241279043))) (node (node (lf 17043571204107) (lf 3288719405) (lf 12691760790363645214744) (lf 3359067)) (node (lf 12282224791) (lf 1531963) (lf 860261) (lf 9663963152)) (node (lf 10551960966121102983182) (lf 117661570236615) (lf 1666395641519816754) (lf 14362001443)) (node (lf 7046766631) (lf 1513252360850833424) (lf 3309863) (lf 14630559834))) (node (node (lf 113810124972175) (lf 63225878454323) (lf 12765570287955625001034) (lf 3457383)) (node (lf 119309428007049) (lf 4094124085) (lf 127008828350631) (lf 10200834072)) (node (lf 2214846481) (lf 1663051) (lf 134706483601589) (lf 128654538260526)) (node (lf 58827831877675) (lf 14698602707) (lf 3522869) (lf 133056342933606))) (node (node (lf 792721505079361672) (lf 4094074931) (lf 6241755165) (lf 3539313)) (node (lf 10671595675) (lf 4094042145) (lf 1925227) (lf 95667980976156)) (node (lf 319523) (lf 128657491869899) (lf 3187075) (lf 117660227125306)) (node (lf 3288703019) (lf 16443482325) (lf 3440961) (lf 3288703019)))) (node (node (node (lf 109962438246537) (lf 1360113478899417126) (lf 118211661586583) (lf 3539279)) (node (lf 47830836387863) (lf 101717107859607) (lf 14765719712) (lf 3473789)) (node (lf 8117414157133615939732) (lf 1630279) (lf 130307900154029) (lf 119857371365406)) (node (lf 56628540137479) (lf 113813078204559) (lf 3473695) (lf 15369617486))) (node (node (lf 25840603766799) (lf 3288719377) (lf 14564384921) (lf 3490139)) (node (lf 1253401) (lf 32439015923739) (lf 1908965) (lf 9664225296)) (node (lf 88521357615247) (lf 1646665) (lf 133605898215603) (lf 15704342563)) (node (lf 12416524455) (lf 63228026200147) (lf 3309867) (lf 14630649946))) (node (node (lf 113260302041231) (lf 11289920815357093109794) (lf 121510733439179) (lf 3342697)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 127558852591782) (lf 10201096216)) (node (lf 2214797329) (lf 50033081278475) (lf 25233883240) (lf 12214362166)) (node (lf 58827831861259) (lf 1744981) (lf 3473719) (lf 58827831861259))) (node (node (lf 1728661) (lf 12416622771) (lf 14832853149) (lf 3506547)) (node (lf 14698127515) (lf 21475229728) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 434221) (lf 761933) (lf 3285391) (lf 126456320278586)) (node (lf 7315365933) (lf 52232775721043) (lf 3547567) (lf 7315365933))))) (node (node (node (node (lf 548875) (lf 12685025453) (lf 48934106488855) (lf 3293509)) (node (lf 1728667) (lf 12685058197) (lf 995415378645057692) (lf 3424633)) (node (lf 14698373275) (lf 811075) (lf 130307900137643) (lf 126454307012636)) (node (lf 1482925) (lf 13758980237) (lf 3449251) (lf 14362001475))) (node (node (lf 5033385995) (lf 97318524477583) (lf 118211594469526) (lf 3342675)) (node (lf 47832446984199) (lf 100617260679318) (lf 106994141370980030466244642) (lf 3441023)) (node (lf 18144022454295) (lf 47834057990151) (lf 7584194609) (lf 10604118046)) (node (lf 127005875314855) (lf 113813011087502) (lf 3195173) (lf 119861129461846))) (node (node (lf 43433863536651) (lf 7583703057) (lf 1794139) (lf 3514795)) (node (lf 101715094462613) (lf 103916399648939) (lf 57731273482279) (lf 15369109520)) (node (lf 87421510402190) (lf 7047159881) (lf 133605831098546) (lf 11677491246)) (node (lf 15637815465) (lf 120410953392339) (lf 3457327) (lf 15705350250))) (node (node (lf 3288473615) (lf 133603213615283) (lf 120960977551514) (lf 3539307)) (node (lf 50029859676187) (lf 499741) (lf 7047274569) (lf 15369175064)) (node (lf 88521357598865) (lf 120410416455883) (lf 7852499005) (lf 15369420854)) (node (lf 129204361732267) (lf 7852499029) (lf 3440955) (lf 129204361732267)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 12617996333166656897094) (lf 3342663)) (node (lf 10537345173) (lf 1499191) (lf 6376054863) (lf 3539321)) (node (lf 121506572230797) (lf 1679561) (lf 129758144315562) (lf 10603487262)) (node (lf 1368103) (lf 1062970472097464460) (lf 3383707) (lf 15435874371))) (node (node (lf 112161729937549) (lf 96768768655502) (lf 5973401625) (lf 3490135)) (node (lf 100615985504407) (lf 101717040857240) (lf 133056612303075) (lf 83572547584016)) (node (lf 52229017165847) (lf 127007486189767) (lf 64329148555315) (lf 12482723875)) (node (lf 126456052383911) (lf 7583948817) (lf 3326245) (lf 128657222615126))) (node (node (lf 43433863667727) (lf 1466419) (lf 51133398278171) (lf 3359079)) (node (lf 101715094446217) (lf 103366643761306) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 2214846493) (lf 15638143177) (lf 7852679253) (lf 11677769774)) (node (lf 1400875) (lf 14698586323) (lf 3277107) (lf 16242221170))) (node (node (lf 720655664502898824) (lf 16308953267) (lf 6241869901) (lf 3441009)) (node (lf 50031738740763) (lf 103916332548252) (lf 108807456308923179341512744) (lf 133051108442136)) (node (lf 10805813401) (lf 119860593524939) (lf 208914457788476) (lf 133053121708086)) (node (lf 128654538801323) (lf 14832836821) (lf 3350935) (lf 128654538801323)))) (node (node (node (lf 22541666230281) (lf 26941189349391) (lf 12617996332616565440534) (lf 3408207)) (node (lf 954862087519273109) (lf 1396146124410372118) (lf 1810649) (lf 3391869)) (node (lf 121508719730829) (lf 1876173) (lf 7315742797) (lf 10603749406)) (node (lf 30239724199943) (lf 6375989319) (lf 3359007) (lf 117661569302606))) (node (node (lf 25839664226315) (lf 62125695688749) (lf 14564384981) (lf 3391835)) (node (lf 14429708439) (lf 33539064487979) (lf 893029) (lf 95667175669776)) (node (lf 10551960966121102950414) (lf 126457663258823) (lf 1666395641519685682) (lf 14630469667)) (node (lf 3288670217) (lf 1728595) (lf 3424553) (lf 15369715802))) (node (node (lf 113811198713999) (lf 63225878470707) (lf 12765570287955625000986) (lf 3506535)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 127558852821190) (lf 95667712540696)) (node (lf 18143888220177) (lf 50033081294923) (lf 134705476960436) (lf 11677859886)) (node (lf 32438747488267) (lf 16309215443) (lf 3359031) (lf 15704391786))) (node (node (lf 1237141) (lf 4094074901) (lf 12839352759550854397980) (lf 3359091)) (node (lf 102815008792731) (lf 21475328048) (lf 59930565173291) (lf 100066027552796)) (node (lf 352291) (lf 1679437) (lf 3195139) (lf 119859250413626)) (node (lf 4094009387) (lf 14832803989) (lf 3473729) (lf 4094009387)))) (node (node (node (lf 109962438312073) (lf 1360113478899417102) (lf 118761685926086) (lf 3244369)) (node (lf 47832447000599) (lf 100617327796375) (lf 1859683) (lf 3539325)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 130307833233580) (lf 10604027934)) (node (lf 88858040197222780681601030) (lf 13893189830) (lf 3490079) (lf 126457662455886))) (node (node (lf 43432789811215) (lf 7583703087) (lf 119311441666201) (lf 3539291)) (node (lf 48930482233367) (lf 1414163272303001642) (lf 1941733) (lf 113259361976336)) (node (lf 720663361889681550) (lf 598087) (lf 134156727894226) (lf 917539)) (node (lf 11342766217) (lf 63228026216531) (lf 3326251) (lf 133055537627226))) (node (node (lf 113261375783055) (lf 102816619602099) (lf 121510733439131) (lf 3359083)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 127008761233574) (lf 113259898847256)) (node (lf 10625473221738958618640) (lf 58829979607051) (lf 25233883224) (lf 113261912113206)) (node (lf 90067113590792198824411146) (lf 5973385299) (lf 3506487) (lf 90067113590792198824411146))) (node (node (lf 1269911) (lf 12685058227) (lf 121510733455517) (lf 3539315)) (node (lf 120409073885339) (lf 175925887369248) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 893005) (lf 3293443) (lf 128655343566906)) (node (lf 11879686315) (lf 48934106587207) (lf 3178821) (lf 11879686315))))) (node (node (node (node (lf 1161964990027087878) (lf 11879686285) (lf 52232641470535) (lf 3342661)) (node (lf 1728691) (lf 16443220149) (lf 6376087639) (lf 3449251)) (node (lf 981886983952629915) (lf 598083) (lf 129207851638955) (lf 128653330300956)) (node (lf 1876141) (lf 15906611405) (lf 3482023) (lf 14630469699))) (node (node (lf 5033517067) (lf 96218744414351) (lf 1777753) (lf 3359063)) (node (lf 10671562903) (lf 101717107974297) (lf 133606435250403) (lf 3473791)) (node (lf 18144022454287) (lf 98530627489893313900199942) (lf 7584161841) (lf 133051511095326)) (node (lf 127005875364007) (lf 7583948877) (lf 3227941) (lf 14362124374))) (node (node (lf 25840603750407) (lf 97318524526737) (lf 52233044189267) (lf 3162467)) (node (lf 101715094462601) (lf 103916399583387) (lf 57731273252903) (lf 126453501706256)) (node (lf 1318945) (lf 14564270279) (lf 2007157) (lf 113261375242286)) (node (lf 12416524425) (lf 133605092925651) (lf 3506479) (lf 917605))) (node (node (lf 79724190736521) (lf 16308936883) (lf 120410617757850) (lf 3285391)) (node (lf 50031738724379) (lf 103916399665309) (lf 7047274537) (lf 126454038577176)) (node (lf 10805829785) (lf 129206509478091) (lf 208914994790492) (lf 126456051843126)) (node (lf 129205167038635) (lf 14564368595) (lf 3473723) (lf 129205167038635)))) (node (node (node (lf 4764852231) (lf 15906218125) (lf 12617996333166656897046) (lf 3162443)) (node (lf 12147957909) (lf 170427993702438) (lf 6376054815) (lf 3187075)) (node (lf 121508719730843) (lf 1745097) (lf 129207784521898) (lf 95668115193886)) (node (lf 30239724216359) (lf 1695823) (lf 3244303) (lf 15704342595))) (node (node (lf 112161730035853) (lf 96218677297294) (lf 5973385241) (lf 3539287)) (node (lf 118208171548823) (lf 101717040758936) (lf 1876069) (lf 85771570872336)) (node (lf 17044242358287) (lf 127008023060679) (lf 64329148424243) (lf 548899)) (node (lf 1384489) (lf 7583932433) (lf 3162407) (lf 14362214486))) (node (node (lf 81605370723237347941498886) (lf 32439284441139) (lf 52232909905995) (lf 3408231)) (node (lf 119307280490633) (lf 102816283967642) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 18144022437905) (lf 15638012041) (lf 958549) (lf 15369355310)) (node (lf 32438747504683) (lf 16309199059) (lf 3309875) (lf 128658296356966))) (node (node (lf 792721505079378060) (lf 16308986035) (lf 6241869853) (lf 3457393)) (node (lf 50031738707979) (lf 103916332482716) (lf 128108541542568) (lf 86871887822876)) (node (lf 10805813393) (lf 128656686547147) (lf 3129438) (lf 12482797626)) (node (lf 128655344107691) (lf 16443449557) (lf 3375425) (lf 128655344107691)))) (node (node (node (lf 92919001391241) (lf 26941189316623) (lf 119311441748167) (lf 3457359)) (node (lf 1237015) (lf 101717107957927) (lf 1810593) (lf 3416479)) (node (lf 6936696433977169445004) (lf 1876181) (lf 7584194637) (lf 113260301500446)) (node (lf 56628540203047) (lf 5302181903) (lf 3408159) (lf 119860592590926))) (node (node (lf 17043571204103) (lf 3288719401) (lf 119311441764505) (lf 3440987)) (node (lf 14429905047) (lf 33539064487963) (lf 958565) (lf 100065222246416)) (node (lf 10551960965571011592206) (lf 126458200129735) (lf 1666395090623021106) (lf 1876003)) (node (lf 10920940892388331929608) (lf 50033618231379) (lf 3162411) (lf 126458467762266))) (node (node (lf 113811198828687) (lf 11289668611578937106466) (lf 12765570287955624935450) (lf 3539303)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 127558852821158) (lf 100065759117336)) (node (lf 2214830105) (lf 58829979623499) (lf 7852597337) (lf 133052584837166)) (node (lf 58827831894059) (lf 16309248211) (lf 3408183) (lf 133056611369066))) (node (node (lf 1269909) (lf 7852236853) (lf 14832853205) (lf 3391859)) (node (lf 120407194837147) (lf 21475328032) (lf 59930564976683) (lf 102265050841116)) (node (lf 417827) (lf 630859) (lf 3227907) (lf 12483076154)) (node (lf 7315234859) (lf 16443416725) (lf 3506497) (lf 7315234859)))) (node (node (node (lf 1812062219) (lf 1360113478899384334) (lf 972895731106496662) (lf 3162451)) (node (lf 30238650327047) (lf 101167352135846) (lf 63229100089443) (lf 3359103)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 130307430383788) (lf 15369224222)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 3522847) (lf 128656685744206))) (node (node (lf 43433863553039) (lf 62125695688721) (lf 14564368537) (lf 3244381)) (node (lf 48930482233365) (lf 1414163272303001626) (lf 2007269) (lf 117657408552976)) (node (lf 87971601793174) (lf 5973286983) (lf 134156727894194) (lf 16241279011)) (node (lf 15637749927) (lf 12470404365078758056002) (lf 3359023) (lf 15435874405))) (node (node (lf 113261375897743) (lf 12282405043) (lf 121510733373595) (lf 3391851)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 1908841) (lf 117657945423896)) (node (lf 88521357631641) (lf 99739700883462732043010058) (lf 25233784920) (lf 117659958689846)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 3522871) (lf 90068884478223274941366282))) (node (node (lf 1466519) (lf 16443154611) (lf 121510733389981) (lf 3252619)) (node (lf 12550660251) (lf 581699) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 1417385) (lf 7315628109) (lf 3326211) (lf 12483166266)) (node (lf 12684992683) (lf 48934106587159) (lf 3195205) (lf 12684992683))))) (node (node (node (node (lf 1006706695) (lf 15906250925) (lf 52232641470487) (lf 3162439)) (node (lf 945853788618670228) (lf 16443154581) (lf 6376087631) (lf 3473785)) (node (lf 1286173) (lf 630851) (lf 129758144512202) (lf 10469900316)) (node (lf 1876149) (lf 14832738445) (lf 3514795) (lf 827459))) (node (node (lf 112710479126669) (lf 96768768688294) (lf 5973401685) (lf 3408215)) (node (lf 12282175639) (lf 101717107875993) (lf 128658297356515) (lf 3506559)) (node (lf 52229017165851) (lf 98531217785703672605851654) (lf 1657386792527921200) (lf 11677319203)) (node (lf 100067236446375) (lf 7583948873) (lf 3260709) (lf 15369683030))) (node (node (lf 43432789794823) (lf 97318524493969) (lf 52233044189259) (lf 3309923)) (node (lf 119307280507017) (lf 103366643826858) (lf 56631493189671) (lf 128652524994576)) (node (lf 18144022470681) (lf 15638012103) (lf 958579) (lf 117659421818926)) (node (lf 15637881001) (lf 14430150867) (lf 3522863) (lf 1876080))) (node (node (lf 97316511015053) (lf 12550856883) (lf 1810525) (lf 3375473)) (node (lf 32437673615371) (lf 103916399599773) (lf 7584161865) (lf 128653061865496)) (node (lf 10805829777) (lf 129207314784459) (lf 208914994790460) (lf 128655075131446)) (node (lf 129205167055019) (lf 14832804051) (lf 3506491) (lf 129205167055019)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 12617969311018801217558) (lf 3244363)) (node (lf 12147990677) (lf 170427993702422) (lf 6375989279) (lf 3219847)) (node (lf 103914654638229) (lf 1876169) (lf 1941613) (lf 100066161770526)) (node (lf 56628003282983) (lf 5302214727) (lf 3490073) (lf 917571))) (node (node (lf 1171471) (lf 1450033) (lf 5973286937) (lf 3342681)) (node (lf 118209782161559) (lf 101716906541208) (lf 827491) (lf 86871082516496)) (node (lf 10551960966121102983190) (lf 127008023109831) (lf 1666395641519816786) (lf 13825064995)) (node (lf 3288670247) (lf 7583899665) (lf 3211559) (lf 133055269191766))) (node (node (lf 96217938927759) (lf 63225610018867) (lf 50033349713947) (lf 3424615)) (node (lf 119309428007061) (lf 1548349) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 2214846489) (lf 1044953874296258696) (lf 958517) (lf 126455514972206)) (node (lf 58827026571307) (lf 133605361377491) (lf 3391797) (lf 15435956326))) (node (node (lf 792721505079378056) (lf 1482805) (lf 6241820701) (lf 3482023)) (node (lf 10404369013426366930954) (lf 103915929829532) (lf 128108407095464) (lf 10469269532)) (node (lf 10805780625) (lf 128657491853515) (lf 3162371) (lf 113262180548666)) (node (lf 1417261) (lf 14564368533) (lf 3408193) (lf 1417261)))) (node (node (node (lf 110511187435657) (lf 25841409253391) (lf 119311441649815) (lf 3490127)) (node (lf 30238650343447) (lf 101717107957911) (lf 1777825) (lf 3441021)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 7584194605) (lf 117658348077086)) (node (lf 56628003266567) (lf 12322848423038629232654) (lf 3440927) (lf 13825253454))) (node (node (lf 25839664226311) (lf 62125695688745) (lf 14564384969) (lf 3473755)) (node (lf 118209782210711) (lf 33539064422427) (lf 1876195) (lf 102264245534736)) (node (lf 88521357615255) (lf 126458200178887) (lf 134706483716307) (lf 15435874339)) (node (lf 11879653543) (lf 63227757764691) (lf 3244331) (lf 128657491050586))) (node (node (lf 95668115996815) (lf 11289920813158069854242) (lf 12765570287405265141786) (lf 3309929)) (node (lf 7969822190145161576596) (lf 499771) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 2214830097) (lf 58829979639883) (lf 206715971502168) (lf 102266795671606)) (node (lf 58827026554891) (lf 1089990970954121427) (lf 3424567) (lf 16241279088))) (node (node (lf 1466517) (lf 11363716799950764785684) (lf 14832853197) (lf 3424627)) (node (lf 12550643867) (lf 175925887369248) (lf 58830516477995) (lf 10469531676)) (node (lf 811043) (lf 6241755211) (lf 3260675) (lf 15369453626)) (node (lf 4094042157) (lf 1761367) (lf 3522881) (lf 4094042157)))) (node (node (node (lf 2885804043) (lf 1360112928808026126) (lf 118761685926038) (lf 3195219)) (node (lf 47830836371463) (lf 101167352135830) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 7584194665) (lf 126454441230366)) (node (lf 100617059377319) (lf 13893189774) (lf 3293473) (lf 13825343566))) (node (node (lf 25840603750411) (lf 7583703085) (lf 14564270233) (lf 3211615)) (node (lf 10330573015638421454868) (lf 1414163272302936090) (lf 1892455) (lf 119856431841296)) (node (lf 87971601793166) (lf 729161) (lf 134156727763122) (lf 100067235512366)) (node (lf 12416589993) (lf 12470512451469814947906) (lf 3408175) (lf 15436914790))) (node (node (lf 1187857) (lf 133602945179827) (lf 120960977617098) (lf 3441003)) (node (lf 1269787) (lf 499765) (lf 7584161895) (lf 119856968712216)) (node (lf 88521357631633) (lf 99740291179273090748661770) (lf 7852630109) (lf 119858981978166)) (node (lf 90068884532266470469812234) (lf 6241853525) (lf 3359035) (lf 90068884532266470469812234))) (node (node (lf 1728663) (lf 12685090997) (lf 14832803997) (lf 3375481)) (node (lf 14698143899) (lf 614467) (lf 1630361895557480490) (lf 10469810204)) (node (lf 1482921) (lf 14832738507) (lf 3350935) (lf 133053390143546)) (node (lf 11611234445) (lf 52232775721031) (lf 3227973) (lf 11611234445))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca3ecc3cf0835 0x13223edc2430476 0x132a3eec2fd0606 0x86a3efc17102ee) (w 0x1a7c32547e18072 0x164e34f85928fc7 0x1f9e09787e58bda 0x17b23f4c6850b81)) (q (w 0x3ac09747eb8d3e 0x1fbe03d82c88fdb 0x1a1a3f8c053073d 0x1a1e32885590b0a) (w 0x17d22fbc5890bed 0x17d62cd82f90b0e 0x1a0a3f9c0df0591 0x1fde2f887f58d0a))) (q (q (w 0x1fe634186850cd5 0x134a3fdc24305f1 0x10ec18b47fd894a 0x200634f85bc8fff) (w 0x1de2401c4df0aad 0x15b2402c7b501d6 0x166c2c388078d4e 0x15b2405c1331013)) (q (w 0x19fc406c58b0d3a 0x204634f867e901f 0x1324409c7e30cfd 0x177a40ac4df1006) (w 0x19042d445df8d3e 0x205e184817b0c06 0x194240cc80f0ab5 0x2076267881b8b0a)))) (q (q (q (w 0x200a40fc26b034d 0x19fc2ac4821901e 0x16f63f585bc9047 0x117a408c8110ba5) (w 0x203c2ac482586d2 0x20a634384ca904f 0xe6a415c3190735 0x6f4277482d865e)) (q (w 0x20c61e7845e905f 0xa7a419c08108c1 0xa8a41ac0a704d6 0x9ac2a1883789a2) (w 0x1a262c386889073 0x167241dc365073d 0x72c284459d8b12 0x20fe0f3822c907b))) (q (q (w 0xa7a420c1950431 0x2004333484384d2 0x211e13482c6908b 0x1c1a424c23b05f1) (w 0xc641d0484b85aa 0x213e18c840a909b 0x504428c07b027d 0xbd416a86fc90a7)) (q (w 0x9b407e82c890ab 0x1c340f3871090af 0x216e0c582a290b3 0x3fc230485d899e) (w 0x2186075813090bf 0x1364431c1c70539 0x75410d48658346 0x21a60b3814090cf))))) (q (q (q (q (w 0x16842e4c68d0b91 0x50a12bc17b04ae 0xfb429d486b816e 0xbca436c3c5083e) (w 0xa042a9486f85ae 0x8642de886e90e3 0xb642b348738476 0x13a429348758a9e)) (q (w 0x1fe42934877846e 0x137c43dc55d10f3 0xb3c3f9487d8a22 0x21fe2ef85ec8fe7) (w 0x18f4440c67d0bfd 0x1352239c4730612 0x1f94099463d834a 0x15409f488385ee))) (q (q (w 0x1cfc02a875a910b 0x22262c58690910f 0x185a30ac66f0c29 0x160c2eb46178c86) (w 0x1a4c34a85ee9117 0x1c62447c2f7111b 0x1a7c3184891890a 0x179e2c385e69127)) (q (w 0x165444ac6950bc1 0x179e2f38638912f 0x226607b80f90ee5 0x15b244dc8930d21) (w 0x10d43ff489d8d46 0x1d2402a87948fff 0x121c24587a2913f 0x228e2c285c29143)))) (q (q (q (w 0x1e4a452c5f3043a 0x1c5a453c715091a 0x229e453848f0916 0x22a63ae84850ebd) (w 0x156a2e9c69f0ba5 0x1fdc2ad46898d12 0x22b62e985ec9157 0x161c2ed48af8522)) (q (w 0x22ce2cd82911163 0x165c314c6850c51 0x22de34f8624916b 0x222c2cb48b98cfe) (w 0x22ee33786a48b2f 0x8742e1c56d0b86 0x171e2c485c6917b 0xa8a344c6890c55))) (q (q (w 0x1a5434948bf834a 0x161e2c3859a9183 0x172a2cdc7eb0c49 0x15e62d382590af2) (w 0xc22461c7a70311 0x15fc2d548c58bf6 0x204163457f82f6 0x231e0f085ab8596)) (q (w 0x3f4464c0a50279 0x233625e853c9197 0x4040a148cf896e 0x234e1e8841e91a3) (w 0x142a46ac1e7044d 0x1540a148d783ce 0x236e252850891b3 0x4f246ec8a505ed)))))) (q (q (q (q (q (w 0x1a5431948df81fe 0x150a471c62711c3 0xcbc1d048e5894a 0x23a632784cc91cf) (w 0x23a22ccc6150b31 0x1fa42eb48e98b06 0x1c3424687468fd3 0x23b602b83a091d7)) (q (w 0x23be38e848d0f4d 0x23c63a2848f0e19 0x1e8a448c8910e2d 0x2246448848d0912) (w 0x8b2479c1a509b1 0xeec3da48f5834a 0xbdc3f5869c91ef 0x23e617187eb8ada))) (q (q (w 0x23ee3bc82d50e05 0x23f638482d50efd 0x1c1247fc2e30de1 0x137c266490185c6) (w 0x17d62fa81329207 0x1c94482c49d0e41 0x12dc25e853a920f 0x10d41e3841e9213)) (q (w 0x1c7c07087029217 0x190c353490d8ef2 0x243e133829e8d4f 0x16143364911814e) (w 0x244e34f865a8cdb 0x75415f49158cfe 0x5fc155491785ba 0x8e417c42ab855a)))) (q (q (q (w 0x8e445282f8855b 0x21164228526914b 0x156233bc6850ced 0x1a7c3394919922a) (w 0xaa248ec5ed1237 0xbd248fc17d0306 0x248e2b48921911a 0x6543da492585c6)) (q (w 0x65445249278ebe 0x24ae48986909253 0x1a542ea492d89f2 0x92c163492f8cea) (w 0x19ca499c1cb1263 0x3c409e48899112 0x9e413f82c8926b 0x24e64608680926f))) (q (q (w 0xbd249dc5590aca 0x21fc15e493d8bda 0x1fa410f487f85ea 0x24fe346856e8fd3) (w 0x25060bd80050b42 0x15624a1c1cf03ae 0xb3c164494589ba 0x252634a8674928f)) (q (w 0x252e298892f051d 0x17542ad8401051d 0x19d42c585810cfe 0x20442ad44018ce6) (w 0x14cc20383f9051e 0x75410f44018802 0x19d434a864c880f 0x86c2de82f68b03))))) (q (q (q (q (w 0x15c42b780048ce7 0x162c32d84fa8adf 0x196e46086688ae3 0x7b233ac5470a65) (w 0x1a542df481183f6 0xc6420e494d8bc2 0x16262c485e8883b 0x12a24a7c195099d)) (q (w 0x177c34844a9896e 0x16162c285d892a3 0x10024a9c369073d 0x137c2ae44018a8e) (w 0x255e0f3822892ab 0x14d209cc139073d 0x211410d495984a6 0x40c1e88464908b))) (q (q (w 0x257603f813c92b7 0x257e17a88ad051d 0x19824b0c10308c1 0x17962f286618cde) (w 0x258e0fe82030451 0x19424b2c1b70451 0x179415f45858b0a 0x1a5432e496789fa)) (q (w 0x13ea2eac5d50cbb 0xe822f2c2bf0bca 0x91c11549698656 0x25b62c482ba92d7) (w 0x92c2c185d70519 0x175e346861c8b07 0x187618483bd0bf6 0x17ec306c68d0c19)))) (q (q (q (w 0x11924b7c30906ba 0x8e4364497186d2 0x10ac2ae49738ea6 0x83c11d897292eb) (w 0x25ce3ed897292ef 0x15aa4bcc18b0521 0x10cc18b497b8a22 0x25f6211841f0652)) (q (w 0x25fe21b83290841 0x193a4c0c3cf08c9 0x125c09e49838d0a 0x6a40dc829e930b) (w 0x262623b8462930f 0x117a4c5c477062d 0xfac18b498d88ee 0x264602a839e931f))) (q (q (w 0xc5a4c9c07b08c1 0xaba4cac433086e 0xf9c18b499782fa 0x266e02887da9333) (w 0x4f24cec4751315 0x10ac2ad499f892a 0x268e24a813e9343 0x161626685850521)) (q (w 0x13f2496c92d0ad5 0x69c26a49a58cc2 0x26a60dc81a8934f 0x2044d5c9870545) (w 0x1eca4d6c0b1027a 0x15aa4d7c799090e 0x17ea2c5c58b0d22 0x24fe1848005127e))))))) (q (q (q (q (q (q (w 0x154a4d8c24d1281 0x121c3ad49b3850a 0x121c36f49b58ebe 0x126c29e49b78db6) (w 0x26ee13482a29373 0x22843ca84850f25 0x1e9c2458798937b 0x270613482cc937f)) (q (w 0x270e3ce848b0f55 0x271635e848b0d75 0x271e3a2848b0e8d 0x27263d6848b0f3d) (w 0x272e3b884850ee5 0x27363d484850f69 0x273e3a384850e91 0x274636e84850dbd))) (q (q (w 0x274e3d684850f71 0x129a4eac167027d 0xd1419844a7896e 0x27661e7841e93af) (w 0x11844edc3f10a75 0x59446549dd8792 0x27861b4839a93bf 0x12943a783210e8a)) (q (w 0x15e40bd49e38632 0x11941bf84608af3 0x123404c812e93cb 0x27a6134854293cf) (w 0xa7a4f5c4d10951 0x1a542ca425d84ba 0x27be2a3881893db 0x11444f8c8e10d41)))) (q (q (q (w 0xd6449f49f38ada 0xdb422f49f586a6 0x27e617182f493ef 0xb22455c8ab05e9) (w 0x162c31849fb8202 0x144427c458b88a2 0x27f61a4801a8c63 0x186a319c9ed0c65)) (q (w 0x22061d883091102 0x24fa4f6c33f07b6 0x10f418b49ff876a 0x38c22a4a01887e) (w 0xa141634a0386ae 0x3840974a0584fa 0x1aac0a486cc940f 0x6e00d80708293))) (q (q (w 0x8b2504c32f0845 0x190c33c496592ca 0x50233cc6390a5e 0xd8c1cf4a0b82c6) (w 0x283e1208526941b 0x19042d4817b09c2 0x9d417083090c06 0x1a442b2856b07c2)) (q (w 0x9a429e4a118cce 0x285616f82f49427 0x285e07f80b30285 0x1440af80f3027d) (w 0x283e2748a0e9433 0x18aa50dc24b0a7d 0x151450d48b19162 0x287616782ca9437))))) (q (q (q (q (w 0xe722cbc597051d 0x6dc0d4439d805e 0x15b4353862a943f 0x1fb2510c4110d4f) (w 0x1a842b648099012 0x1a4c34a86a09447 0x1594350c56d0d27 0x18163028308944b)) (q (w 0x107a513c6910acd 0x22ec3284a29816a 0x28ae26488bb8ada 0x107a516c75309be) (w 0x1a1c2644a2f80fa 0x1434519c49b1463 0x1d4c28e84df0402 0x15141f6841b0632))) (q (q (w 0x28d63a783110e9a 0x137c26488130ab9 0x15aa51bc74f0ea6 0x1a942b6488d911a) (w 0x28b6516874e9473 0x14fc51dc07d12f9 0x28d6188874d146a 0xe6a51ec2d70e81)) (q (w 0x28d651a8a3f866a 0xc443a689950835 0x290e0a2813c9483 0x2882522c6430c55) (w 0x1a4c2b54a218142 0x126c5164a478ada 0x28aa525c53b1493 0x137c100850d0936)))) (q (q (q (w 0xc443a687530a3a 0x1d1c1908745090e 0x28d43a283331482 0x1aa251ac74f0e92) (w 0xb062b682c10b12 0xfc4520c0810a7d 0x28d651a846508be 0x29363a788210ea5)) (q (w 0x11b434f86910ac9 0x4742b686f10d3a 0x1474040820b041a 0x1d244e7850f0e9a) (w 0xfd42a285430622 0x20cc280853b07e2 0x150c1f683f1145e 0x140651a85010a76))) (q (q (w 0x1aa4419c5f90bb9 0x26c51ac56d051e 0x29460b78498949f 0x159a529c6951445) (w 0x18d2349c56d0d26 0x1d02341c6830d0a 0x207c26a4a55858e 0x129440fc17d09de)) (q (w 0x2966419829294af 0x1d341888a570a39 0x140628084a50a86 0x106a52bc08113b9) (w 0x109420d4a5b8666 0x297e05a829e94bb 0x1c32530c26d03d1 0x149c2b684891336)))))) (q (q (q (q (q (w 0x1a7c33786670d4a 0x137c264864b0ca2 0x1d4c530850d0936 0x137c518464b8e9e) (w 0x14fc2a185450936 0xe6c1cf83190c96 0x154a325c74f0ea6 0x28c63a6899b84fa)) (q (w 0x1094190841f0e8d 0x19fc327855d0992 0x1a8c04a869f0d0a 0x1cfc2b68a350d3a) (w 0x57c08d464f89be 0x37c07586f10e1a 0x15ac15e87db08da 0x199c34885e90a4e))) (q (q (w 0x1a74354869f0bf2 0x1d0417482d70ada 0x137c327825f04d2 0x92c518853b0936) (w 0x121c3a787530712 0xe1428c864b0e8a 0x14043a683170702 0x1514413464f8a1e)) (q (w 0x121c327853f09be 0xe04287864b0e8a 0xc5c3a787530a32 0x1d22325c74d0a02) (w 0xe04325864f88be 0x1d342808317070a 0x150c530850c8c97 0xe0428c864b094a)))) (q (q (q (w 0x14063a68501062e 0x192e16782d714a9 0x4ba351c3cd062d 0x203c2ae4a318142) (w 0x5bc1d586b2901f 0x29860b786d294ab 0x17ea531c67f0ab9 0x17ee18486450d1a)) (q (w 0x13241d3854d0946 0x190c33f86531006 0x102c312862b0d3e 0x1b4a312c32109be) (w 0x1094215849914aa 0x1d144e386250c57 0xe141e98747147e 0x1c9c3a183730702))) (q (q (w 0xecc27885290e96 0x18963a787530a02 0x1d3431286a30a01 0x295626f84c88c4b) (w 0xa7a532c16f0d65 0x7a42864a6780fe 0x146618b83810a32 0xc22534c0850a79)) (q (w 0xcc426945ff8bfe 0x136a536c4dd14d7 0x1782417c4d3105e 0x294e15f85e194a6) (w 0x14f42a982850591 0x140428c8083010a 0xf34312874d094a 0xd9451f45018a02))))) (q (q (q (q (w 0x2632312c3170a33 0x29c63a48a6f86ce 0x1152539c5450ad1 0x180c1844a7581d6) (w 0x107c2128a368c07 0x15b251bc70d0166 0x26343a44a778912 0x19bc3528a3714ee)) (q (w 0x126c18c84c90ca2 0x137c1b285070736 0x14ea328c74f0ea6 0x266c2a1466f8936) (w 0x121c40746a58a76 0x29c43a7875309be 0x19443a28a5b084a 0x19463a683170a02))) (q (q (w 0x18943a283211455 0x1d3c3a984df090a 0x1d1c3a686a50936 0x1d3418b8a710ca2) (w 0x26360aa82f48ca3 0xa3a31cc6430c71 0x10cc52d499b8142 0x28b251bc9c71457)) (q (w 0x1572538c74f0642 0x29de39f828f0806 0x58453cc0b10279 0x39407586f10e1a) (w 0x1d0416b82bd01be 0x17742f48a7704d2 0x1aa434f85f90cfe 0x1d4c26f856d0d3a)))) (q (q (q (w 0x1776125874f145a 0x1d1a2f4c505147d 0x14ec24d853f0bba 0x1a761b585068bbb) (w 0x209a34fc0fd0279 0x15143a7875309be 0x178415e45dd8bba 0x28bc52485428bc3)) (q (w 0x1944219841b0632 0xc8452545dd8bba 0x1d3c23a88250e8a 0x17743a486511497) (w 0x299424c4a778e8e 0x23fc4554a658756 0x1b4c0a2816d0856 0xeac53284990d66))) (q (q (w 0xfc441287450ea6 0x1d243288a770a8a 0x292a53bc7470bba 0x19443a38a7707da) (w 0x296a525c5dd0e92 0x292c2198475104a 0x177632885dd0e92 0x292e4e784751049)) (q (w 0x292c188874d1475 0x15145194a3b946e 0x150c26f83191467 0x28ec3a9841b0a7e) (w 0x177451b8a4b0866 0x114a2eec74f0ca2 0x27c4229465181be 0x207c0f449f18ada)))))))) (q (q (q (q (q (q (q (w 0x12943a6854304da 0x177628085dd11b6 0x106a40fca570a85 0x1d343514a3b865e) (w 0x12f44384a578bba 0x154e25e855290e3 0x13ba276c4b909d9 0x12ec28e44ef8972)) (q (w 0x146e25d851a8a3b 0x7724d9c3f11365 0x12c427541dd82e6 0xd8617f836089d7) (w 0xd721afc2ff06bd 0x5cc0ef435d85fe 0x9660ba825883bf 0x66a12ac17504a9))) (q (q (w 0xc041e0419b82e2 0xef618083bc8783 0x76a1dfc301077d 0x5c40ce41db82e6) (w 0xc9e17e8326833b 0x1282192c2fd0649 0x5dc24f44a182ee 0x128e0bb84a2893f)) (q (w 0x1fb2485c0a91215 0x5d412b47ed8912 0x27b618089ec84af 0x27d24a1c1731285) (w 0xc044ff49f585fe 0x15ee2bd800493ff 0x122bec57d0009 0x15d400245738ae6)))) (q (q (q (w 0x162bb80048aeb 0x5ea2bbc5a102f5 0x16940bd45a18b46 0x16962d3817a8b47) (w 0x6d20bdc5a902f5 0x173c13b41b58b66 0x9de2e882768b4f 0xc222d4c5fd0611)) (q (w 0x18fc24843098c02 0x15b6354856c8923 0x6d22d3c6950b4d 0x190c2c741b58d0a) (w 0x9de2fc82768b1f 0x181a2d9c68d0c89 0x1a342d645cf8d1a 0x16d634685b48b5b))) (q (q (w 0x15ca2e8c68f0c3d 0x1a3c2d045738d1e 0x16a634785a88b43 0x168a2bac67d0ae9) (w 0x19f42ff45a38cfa 0x17f633286108bf3 0x1692002c6650009 0x199418445a58cca)) (q (w 0x167e320859e8613 0x180a2bdc6410af5 0x17ac2dd45ff8c82 0x15f62f5857c8b77) (w 0x127a250c3030941 0xc0c251449f8606 0x128625784a08947 0x128a24fc4af093d))))) (q (q (q (q (w 0x12dc25544a3895e 0x17ae25e89b28957 0x2882300c48d1461 0x109c2ff4603891a) (w 0x191c20586078852 0x28b444e84a30c52 0x13c429487430e96 0x177452b83730766)) (q (w 0x1d1c31287450642 0xc443a7874d139e 0xf4c2ee461194ae 0x4b41cb46118c22) (w 0x18a430a84570826 0x288c44e8a3911c2 0xd9c52485068c3f 0x189428389e3138e))) (q (q (w 0x18441e783670e8e 0xc442ee85010e9a 0x20c164461194ae 0x154c0c1828503d2) (w 0x1a8c18880850a7a 0x129446d85dd0e9a 0xa3a308c6110a02 0x1cfc345863f9066)) (q (w 0x1c3404a80b70ab2 0x209c4e7848910da 0x1d4c125854509be 0x1d3c25385430a76) (w 0x18443a4874d062e 0x10ac53087da8c83 0x12643368a630a4e 0x144426f8a39101a)))) (q (q (q (w 0xf943a389cf0ea6 0x1d3c32083e7078a 0x1d3418b86110ea2 0x190e1e4881e8c83) (w 0x129c3a683170c82 0xb5417a46418c22 0x199603f89aa8c8b 0xb3416481fd03d5)) (q (w 0x17b2342c0830cfb 0x1fcc229468d901a 0x288c34888e10ad2 0xadc27e468f901a) (w 0x17362bd85cc8d2b 0x137c413854514d1 0x1a8c1e989ce8d47 0x129c3a687530d4a))) (q (q (w 0x190418886110e9e 0x156c45c840c8d47 0x8fc120817a8d53 0x298c2a785270c0e) (w 0x1d2c40688270cce 0x28fa40fc7270e86 0x271c40f486d86c6 0xf3c26f874710da)) (q (w 0x1a8c35287530a22 0x1d34320831106e6 0x18443a8874f094e 0x1a8e1f389da8c83) (w 0x26ce29e83e90a85 0x276e1cb85990261 0xe6a510c0df027d 0x28ec3a24a3186de)))))) (q (q (q (q (q (w 0x18c43308a3894af 0x1d22531c7510ea6 0x271c24383c513ee 0xf144e74a778e8a) (w 0x24ac3184a7b8792 0x23fc24d83570ad6 0x11d423f86a30e92 0x209a53ec51108ce)) (q (w 0x14ec535854509ba 0x135253fca630936 0x209c39f84dd0536 0x15141258095146a) (w 0x298c24d89b30a76 0x1d241ab8a7f083e 0x1d4c3a28a7d13ee 0x1d44320874d062e))) (q (q (w 0x126c531429b8c22 0x2a04198882e9503 0xf241e2874906ae 0x1d4432087450e9a) (w 0xd5c53f4a838c22 0x27dc14d87490866 0x1d443a28a7d1506 0x1d3418b86410c22)) (q (w 0x23fc523429b8ea6 0x2a0e233847f14ff 0x2a16099809f0af9 0x584543c9f90de1) (w 0x139c3028a850e1a 0xd6c1cf881f005e 0x1d0c3a5835106aa 0x161c2f683d90e4e)))) (q (q (q (w 0x1d4c288880d100e 0xb842bf481f828a 0x209c2b384e9150b 0x14ec50a86490a8a) (w 0x1c9c3a5849b0942 0x203434885ed0a52 0xd4440f864e9513 0x12640a28a8914c6)) (q (w 0x2a0c25f8a3b0e8e 0x193e3a887530a22 0x92c527826b0e7d 0xfb43a386d30a7e) (w 0x193e3278433087a 0x193a40fc351073d 0x23fc17b464f879a 0x193c14d4a838fb6))) (q (q (w 0x18443a683170c82 0x1d1453e8a768537 0x28ec4e7464f8ea2 0x23aa53bc3eb08ea) (w 0x28ea53ec9cf10be 0x193c53b8a7d0866 0x18443a9829b14f6 0xa6e3a683170c82)) (q (w 0x3942b5889b08a9 0x24fa327c2dd08da 0x205a53bc3230636 0x280a53dc4e909ce) (w 0xecc3374a0388da 0x2a2e342853e8cdf 0x29fe233848114fd 0x1bc447f846d148d))))) (q (q (q (q (w 0x2a3e34682f8951b 0x2a34548c16d0fb6 0x144453f8499028a 0x18443a8829b0ea6) (w 0x29b624d8a6c94ff 0x2a3609e8073022d 0x159a549c57d0c91 0xb8c523465b8cb6)) (q (w 0x9b429f4a9588da 0x159416b85450e82 0x102c1d984490ad6 0xd5c3a2839b0632) (w 0xecc4274a9786a2 0x213e24d86a5105e 0x23045228a970c62 0x1d1c51188070cba))) (q (q (w 0x2a5e3a985110e9a 0xd441ab882d0e89 0x2a2420a882e9533 0x12fc3a68a630936) (w 0x53c3a887530a22 0x2612544c7511532 0x1c3254cc0f10166 0x10e43698a991512)) (q (w 0x190454a86f1152e 0x29fc212829b0622 0x18443a887530a22 0xbe43fb855c94ff) (w 0x2a562be86229513 0x2a3a54bc3b30a7d 0x92c4dc4a9b92e6 0x1d4c2888a469373)))) (q (q (q (w 0x2c414f4a478ea2 0x941ae4a9d84d6 0xe3c27c4a9f89f6 0xe6c41787450936) (w 0x117c1d9840b0632 0xe3e3a985110e9a 0xe3c1a8884f14c5 0x288c32e87470e9a)) (q (w 0xe3e3a88807148a 0x1b4c0a2816b150d 0xe3c212842b0932 0x19043a3880d0bda) (w 0x29fc3a484770622 0x1d021c7c6110536 0xbd437882d701f6 0x3d4386484f93f2))) (q (q (w 0x213c0aa814f0de2 0x1a941a88a80909f 0x1d341c783cf08be 0x1d2423b83110c22) (w 0x205a1c7c29b14fe 0xf4c211461187c6 0x1c3419780b314ff 0x273c24384890e8a)) (q (w 0xf5422f4a878e92 0x23c2550c9c706c6 0x279422f836301fe 0x2a1c23b8aa1079e) (w 0xa6e320829b071e 0xe3e4038587025d 0x15a2320c8c10ad1 0x2a8647f8a878d42))))))) (q (q (q (q (q (q (w 0x1d542a3847f08ce 0x2a8e14d874d062e 0x12244be80b30e19 0xf9c5518a37139e) (w 0x1d3418b84750e92 0x2a962fb82f4946f 0x295a553c89b08a5 0x295e3a489cf090e)) (q (w 0x2a8a354c09b0d51 0xf9c1f58a3714ae 0x28de3a6831708ea 0x162e28883570b15) (w 0xbd2329c6390ca5 0x2a9c2b44a578d1a 0x14ca551c2dd01ca 0x288c34789490496))) (q (q (w 0x10342cd82f88d1f 0x1b4c386842b0132 0x5b40b581610fb6 0x143c283459b828a) (w 0x2aa651b8498954f 0x11b4171888f0ad1 0x192c2b34aab8a8e 0x1a74287851d0402)) (q (w 0x14cc297824b0936 0x55c555464b8886 0x2abe100851c955b 0x2ace2838ab18a1a) (w 0x5142a3846d1249 0x2ad454886f0956b 0xa6c3aa8aa9028a 0x20bc4d44a918ea6)))) (q (q (q (w 0x126c39f829f0546 0x25404d83190496 0x103420585330a5e 0x156c33f88b71236) (w 0x10f436984250a8e 0x2a4421987470776 0xa6c3aa874d062e 0x2ad618d89f49523)) (q (w 0x29b62978a6d0aad 0x1182549ca93093d 0xda42314ab78796 0x200c48a86309573) (w 0x213a48ac547093a 0x51454d4abb8d1a 0x264e4c9841e9537 0x5bc54d43c38786))) (q (q (w 0x2a6e2308abb0da6 0x1a4e3a885110d25 0xc5c55483cb1535 0x2a443a48a370e9a) (w 0x1b4c55d84609537 0x1d2454d83e5087a 0x28dc3a683171522 0x273c059841e9523)) (q (w 0xf1c3a484890e1a 0x59424c49cf939e 0x1a6c2fb884f0da6 0x1d4447f85110ace) (w 0x23ac2308a4b01ea 0x1d4c2a383cb138e 0xf0e3aa89cf0786 0xf0c21983e514f9))))) (q (q (q (q (w 0x1d3418b829b1522 0x11b455143c3946e 0x145c28a8816938f 0x28de16b88aa939f) (w 0x1d1a525c2e31155 0xda45594a7d8776 0x38c23684529523 0x199604286649537)) (q (w 0x5b40a287db05f1 0x2aa612582c89547 0x19dc31a4ab381be 0x19e633c84508c6b) (w 0x46e08f80750235 0x227433b87f514d9 0xd5c4f94a6d949a 0x2aee0c584d493e7))) (q (q (w 0x114255ec0ad083d 0x72c46d4abf8766 0x2b0e46085649583 0x106a562c5110ac9) (w 0x14c2563c42100fe 0xb840bd4ac98936 0x2b36152829e9597 0x141a567c4a50d49)) (q (w 0x17fc5654ad1894a 0x2b261258ac89597 0x14ba569c95d08c1 0x2b5e48d8ad5877a) (w 0x1d5256cc0f908c1 0xddc27c4adb93de 0xcb420d4add86fa 0x2b3c18685dc95bf)))) (q (q (q (w 0xb2451e45dd8e9a 0x2b862a38ac4947b 0x1404100830b0a39 0x14062528ad10a1a) (w 0x2b8e26d834709a9 0x1a72572c2850aa5 0x2b9e2528ad106fe 0xb32574c24b051d)) (q (w 0x20c2314aeb84da 0x2bbe1b38a6f15db 0x20414f4af188ee 0x1bc416e8a8695e7) (w 0x2bd62a3846708f2 0x2bd43a9862b1031 0x18ae3aa85470e8e 0x29b457ac4250931))) (q (q (w 0x151c1c687530b36 0x166e3a387490776 0x288c33b88c10c95 0xe342cd830b113a) (w 0x1d1c3a483bb0a8e 0xeec2a389c70de2 0x15a22cdc7470e92 0x23042998453056a)) (q (w 0x2274511867711c2 0xeec2cd84670c97 0x151c3a3862b0e92 0xb5c2b3459b8eaa) (w 0x1d542a387530a22 0x166c3a88a231182 0xe94239459b8e82 0xa6c19c87430e96)))))) (q (q (q (q (q (w 0x904437462b8886 0x29b62908558938f 0x1d4c57bc56705e6 0x15fc11f886e95f3) (w 0x15ac31584710c0a 0x2be42a7854d139e 0x1fd446082d7138e 0x15b444e8a230bee)) (q (w 0x1c9c3a1874b0ea6 0x1d042cd829b0672 0x2be616b87ea8c57 0x2afa57dc3b30d49) (w 0x14042ee8abf86a2 0x7bc0d7857e8bbb 0x143c28e88750a4e 0x128c26686490d3a))) (q (q (w 0x29c419084df0936 0x1d2c27885dd0e9e 0x1d043a3838d0e4e 0x166c14d830b0a52) (w 0x22744c1862b0e92 0x19b451188c111c2 0x115257ec7531472 0x291c1ab85110d2a)) (q (w 0x1d243a08afd0ea2 0x288c32e88e10c56 0xdac28046958ea6 0xe3427884a314e2) (w 0x191c18585290e8e 0x1d0c3a584690bfe 0x18ac3a4869508d6 0x2bf62cd829b0672)))) (q (q (q (w 0x21d427e81d102f5 0x2bf43a883570a22 0x17dc3a08727138e 0x288c460865d0ada) (w 0x1d2c23485ff0ea6 0x1d2434a846b0e86 0x166c14d83390c56 0x18ae24d8afa8b37)) (q (w 0x102a34ac09f13e9 0x2143424afb8642 0x2bf621289ee8d0b 0x5bc37887db11f1) (w 0x27ba3edc14502d6 0x2bf424c4aff8856 0x2bfc36987db1603 0x23fc2b447db8e8e))) (q (q (w 0x23043ed846708f2 0x1d542a387531446 0x1a3c2338a648fb7 0x1b4c3ed87490776) (w 0x1d542a38afd15fe 0x1f6e3a9859b0e8e 0x263637888ff1319 0x1acc37881571505)) (q (w 0x29944c68a6094cb 0x298c2d984a094c3 0x1d4417083570aee 0x1d3c4e785dd0ad6) (w 0x137c274854f0a9a 0x1d2c212855d1032 0x22743fa87270e86 0x1d4c51188c111c2))))) (q (q (q (q (w 0x298e14d83390a52 0x1d3c3fe8a8109a5 0x157423184df06a2 0xd141a586d3109e) (w 0xa6c3a98425087e 0xbcc11f817a909f 0x158c274854f0bfe 0x157440c846b08d2)) (q (w 0x1094427874914c6 0x1c9c3a1874b0932 0x22743fa856d0bee 0x158e14d83390ea6) (w 0x273c427c24105e5 0x15ac2b4854f0a9a 0x27cc315863094c7 0x18ae511865d06ae))) (q (q (w 0x143434e81e50a39 0x1774538836b0936 0x11e43a4862b0ea2 0x1d342338a6311fe) (w 0xe3439387430e96 0x23842b685f70e8e 0x166c3a98a231182 0xa6c19c830d0616)) (q (w 0x2a8c530459b8fb6 0x1f6c2cd856314c3 0x158e3a9856d0bee 0x166e2a383bb0d1d) (w 0x1d342808459159d 0x1a3e21c84988a03 0x1d4c3edca610931 0x1d542b685f715fa)))) (q (q (q (w 0x119c23c8aa094cb 0x29c63aa854714ca 0x2b1a3edc5f70fb5 0x12a434e4a81865a) (w 0x143c24083c31502 0x15a42b2875111fe 0x288c57e88c115c2 0x29c453284670ea6)) (q (w 0x158c1c687550a8e 0x12643468a6094cb 0xa6c21b875314c3 0x2922538c56314ca) (w 0x1f643528319065a 0x10dc186874d079e 0xf4c20f4a498536 0x15642b08a109507))) (q (q (w 0x1d3c26f83a50aba 0x23043a88a630bba 0x18ac2fb87f511c2 0x15b444e8a23101a) (w 0x1c9c3a1874b0e9a 0x1d2418684670672 0x29c414d87531492 0xa722b1c56314ca)) (q (w 0x1cc06e45dd84d2 0x11ec18b462b81b6 0xe14557474d88fa 0x117a508c5070a1a) (w 0xb5c17a4a4995da 0x29c616b82f694cb 0x76e2bb85b503b5 0x2a8644e86770a5d))))))))) (q (q (q (q (q (q (q (q (w 0x2a9a557c03b0be9 0x99c1514aa786a2 0x2c0e00a80da95ff 0x2c1618683110785) (w 0x2bea1dcc3b913e9 0x37c09e4afb8776 0x2bee3538afa960f 0x2c2613481e5058d)) (q (w 0x1282585c3d50a85 0x9a41644b0d8bf6 0x126c40d84c8961f 0x17ee2fd84a29623) (w 0x15da534ca690a75 0xe6a589c4a30b66 0xd444154b1586ca 0x1440af813e962f))) (q (q (w 0x102c58b84509633 0x292258dc8b71126 0xcbc2694b1d9422 0x2c86028813e963f) (w 0x2c8e1cd8345147d 0x7a2592c3631491 0x18341af42018402 0xcbc563435f918a)) (q (w 0x2c9e03e82c88c1b 0x2c721afc02306bd 0x1d342314b1d86d2 0x2cae1948ac69653) (w 0x1562596c32b0735 0x2cc626f8b2f8a8e 0x2bb61b48aed1049 0x1822599c5470ad1)))) (q (q (q (w 0x2a420f45a98b52 0x8fc120857e8c13 0x13940c884ca966b 0x2cde050813289cb) (w 0xe8258dc3bb1635 0xdfc4c74b39805e 0x2cf626e84d89677 0x2cfe403863908a9)) (q (w 0x28a254fca9f0c61 0x40c2324a2987a6 0x10541cd4b4187aa 0x146618585189687) (w 0x1fb25a2c36f1059 0x151429f47ed8142 0x26661bf8998968f 0x192e2cd864b0e81))) (q (q (w 0x13fa12ac5cb04a9 0x14f25a4c49b0396 0x94c4af4b4b8496 0x2d3e1ea8ad8969b) (w 0x28225a8c07f1475 0x20ba5a9c08300f6 0x69a5aac4d30696 0xeec2064b57836e)) (q (w 0xcbc53e845696b3 0x29f61cf83a106a2 0xcbc225840b0e8d 0x29141d08a7d0632) (w 0xeec205444b8c72 0x1a44570875094fb 0x1d1c1e18b1b06ca 0xe841cf832f068a))))) (q (q (q (q (w 0x4623a8c4250ea6 0x3dc5adc2c900ee 0xbd416782d70e82 0x2d760b6880d0bda) (w 0x151c526844b100d 0xe841a2829b0eaa 0x112e21285630e8a 0x29325afc5471155)) (q (w 0xa6c3aa85470ea2 0x1d141d0844b068a 0x2b6a225c4250ac6 0x53c369843f0536) (w 0x109422580510e1a 0x158c3a2816d0932 0x1d245a78ada8897 0x12642128b5d0896))) (q (q (w 0x166c3a0444b82da 0x17b43488a6305ae 0x1c9c3a1874b1636 0x28f22cdc5630e8a) (w 0x1ec03e8923059e 0x1b4c045801701aa 0x2cac3a3859b0856 0x5b42b187450a8e)) (q (w 0x106a2cdc7490672 0xb223a8c32907a6 0x2b6e07b8a3d84da 0x1d0616782d70e82) (w 0x17b458dc69114c5 0x1d543a0c741101a 0x1c9c3a1874b0b36 0xce424984670ea6)))) (q (q (q (w 0x112c23c84810786 0x15844f68a4c8b37 0x149c53184510a2a 0x17b433386910c72) (w 0x137c4068807045e 0xd241a8874f00de 0x1d2c1d0839f0656 0x158c3a287270e86)) (q (w 0x1d3e19c875300be 0x1144341c6830ab1 0xe6c1a7835109ba 0xc64353841293db) (w 0x1d542a383bb13da 0x1f443887470a7e 0x37404a80a900fe 0x1b4c045801701aa))) (q (q (w 0x1d3c028870d029e 0x124c1e187490b36 0x112c233848108f2 0x158c3a28b0502da) (w 0x114447184128897 0xeec2a3864a8b37 0x12041e18b2b0e8e 0x1d1457e849908ce)) (q (w 0x2a3a325c7490ac6 0x1a9e21f86d302b2 0x1d2c3a0474f8536 0xce43a987270e86) (w 0x25cc3a7849908ce 0x192c3aa829b0d66 0x1a34551464b8896 0x192e3a9864b0e4f)))))) (q (q (q (q (q (w 0x20342f68aa31601 0x1c9c24c47418ea6 0x1d043aa829b0d4e 0x1d4c4b9864b08f2) (w 0xafa225c44b0d66 0x11b454345e78bce 0x112c47f86f10e92 0x1a4c3a9464b8a8e)) (q (w 0x1a9e19584a88d27 0x11dc1cd8a110786 0x192c3498aed06d2 0x1d1429488ff0a8e) (w 0x28b21e1c44b0ac6 0x1404548849b13c6 0x1b4c346898c8a03 0x1d5414d844b087e))) (q (q (w 0x120c530464b8786 0x1d5414d830b160a 0x192c22587530786 0x1c9e19487d88d27) (w 0xc2c582850115d9 0x192c34987270e8e 0x1d141e187550536 0x119c3ed43c38ac6)) (q (w 0x192c1e18a470ada 0xf0e22588ff0ea6 0x502225c8330521 0x1440a045018156) (w 0x192e0e584fa8ac7 0x1a4e1a581c309dd 0x1d062a7854d139d 0x20ba3a5c3830055)))) (q (q (q (w 0x60c28e474f894a 0x29436a47db8aa6 0x2636165875691ff 0x142c3b349e3859e) (w 0x278a4f6c50f0a22 0x1da24f1c2f714e2 0x72c10d4a2d8756 0x293621c8420948f)) (q (w 0x29863ad83ab0d69 0x278a543ca2d0d69 0x278e2fb85c7148e 0x5140ac88ff0279) (w 0x55c2f68a7091ff 0x1bcc454880d0eae 0x29c607880ff01fa 0x2572551c3d508c9))) (q (q (w 0x2bf62318465092a 0x137426f84d30ec9 0x144427c85270936 0xd441b483990ece) (w 0x19c42b688a915fa 0x29c447f89e30cc6 0x8e41fb802f0ed2 0xbca47fca2d0eb6)) (q (w 0x122c2b689e38bee 0x8ec3b44a7185aa 0x3f4379875714e2 0x72c4c64a7181e2) (w 0x2c0629f876a931b 0xb3c4c64b058a8a 0x171c179886f0436 0x1da411d856d0bee))))) (q (q (q (q (w 0x1443ad848b14e2 0x23fe01788ff0d6a 0x221a4c6c2e30de5 0x1cfc02786b5145a) (w 0x1d9a47fc8ff110f 0x2ab43af4a2d83ce 0x1bcc1e983d10ed6 0x59c0b0841f0d6a)) (q (w 0x29c6059813d130a 0x2aac582cb051245 0x11b421c86d502aa 0x1bcc3af841f05c6) (w 0x3c407f80810106 0x2cc3b4823b14e2 0xb3247fc8ff0eba 0x23fc4434a7183ce))) (q (q (w 0x23fe252850c910f 0x21a25aec2dd0ad5 0x2d8635a888700f6 0x1cfc2888a2d13d9) (w 0x139c27489ce93db 0x2d8e4aa8764945b 0x2040418aad1609 0x3c4379846d05c6)) (q (w 0x1d7c5b087690486 0x55c3794b0581fe 0x2c165b08b0501e2 0x156c2a285471601) (w 0x1d74215807f00fa 0xbec2f887f50286 0x1da412181650daa 0xb8c0a281670d6a)))) (q (q (q (w 0x2c1409f81610de6 0x2c140a180b3110e 0x8d42bb42fb910e 0x3a42bd48878462) (w 0x120423f83169603 0x8c411a817a960b 0x2d961b287f096c3 0x2d9e165827b0599)) (q (w 0x14ba5b4c7630311 0x88c5ab4b6b8a8e 0xe761a8839c8447 0x2d5e1f683e50a75) (w 0x2d5a5b6c1e70595 0x6ac1164b6f894a 0xfac4c54b7192ca 0x8ac408822c9317))) (q (q (w 0x2dce0d084d49023 0x3cc5bac161027d 0x2de602a83a096ef 0x238e22b88e30815) (w 0x1434284838106d5 0x2df607b811896f7 0x1ac03681c113f9 0x2dfe029822a93fb)) (q (w 0x2a22047c08f16f9 0x204c2664a8989be 0x2b442528ab09027 0x19be33786309563) (w 0xaa5bec1a1044d 0x2e0608b81190412 0x25ea5c1c32b062d 0x2e1616e891712a2))))))) (q (q (q (q (q (q (w 0x2e1e18b83eb08c1 0x132a5c4c17f0aa5 0x151c4924b8b9306 0x2e3e1298530971b) (w 0x14fa2c0c5810a5d 0x28bc4d94b9180fa 0x9ec1774b9396ae 0x2e5e5938142972b)) (q (w 0x7b2457c8af05f1 0x2dc40d581ed82fa 0x2cc46f41ab9022 0x107c1a2833291bf) (w 0x2e6e1e88b998846 0x150a5cec7f50ab1 0xd145c34b9f879e 0x2e86211841f13ca))) (q (q (w 0xa825c3c9e5170d 0x2c40a14ba3834a 0xb243b84ba580aa 0x154a5d3c2cf05ae) (w 0x6f40d34ba987da 0x107a5d5c4d309b6 0x55c17b4bad8106 0x5643fd4baf85aa)) (q (w 0x2ece059813c9763 0x80628682010a0d 0xd2c26c4bb58936 0x2ee605986dc976f) (w 0x2eaa5ddc32d062d 0x63c4a04bbd865e 0x12742974bbf832e 0x2f0e12985329783)))) (q (q (q (w 0xc925e2c50f0a15 0x14ca2d4c2fd0b52 0x171c10c4bc79292 0x2f2e129828c9793) (w 0x12dc25c8b1f0f7d 0x2f3e20a83a0979b 0x25022dec5bd0431 0xe825e8c303095e)) (q (w 0xcb45d54bd3882e 0x2f5e105851c97ab 0x108c20f832d170d 0x72c1678672970f) (w 0x2f6e1e984aa97b3 0xfae1e383eb083d 0x2f761668bd90591 0x2f7e07f807f0285))) (q (q (w 0xa725f0c2530801 0x2f961508be380fa 0x14fa5f3c9390acd 0xb6415d4be980fe) (w 0x26c45742d9849a 0x1afc4e8823917d7 0x22440a2816702ca 0x5645f54bed890a)) (q (w 0x29404580d697d7 0x2fbc078898497df 0xbc0a04bef814a 0xbdc2f68801043a) (w 0x2fbc37e815705c6 0x22445f586df014a 0x5025f5cbed090a 0x2fce0288bf1814a))))) (q (q (q (q (w 0x1442b188511121 0x26f44488beb0d7e 0x274a428cbed090a 0x2122428c8510476) (w 0x1bf45f789d102b2 0x2ebe11e8891175e 0x16aa5f5c32b176d 0x272c1678bed8396)) (q (w 0x171c5d782f30436 0x2ebe11c89d30bee 0x126c3db894309f5 0x28b43dd84d5094a) (w 0x151c2a7854d09ba 0x198c345855b0aba 0x1ec421289d3175e 0x6340c987850e66))) (q (q (w 0x14435f802f0316 0x21440ca89cd10a6 0x2fbe2428891137a 0x149c2ac84290e81) (w 0x109c5164bf58aba 0x1d042b4855b05be 0xeb45654bf789ce 0x15942b5854f0a9a)) (q (w 0x8e45fa84e717ee 0x274c338868b0d36 0x2fbc24c8baf08ce 0x214c01780510d7e) (w 0x1ccc3d889bd1122 0x21440c684850f0a 0x144c2fe835c9597 0x13ec27f86210066)))) (q (q (q (w 0x103c4a183c10ce6 0x129418c849b0f6e 0x13743dd84d909aa 0x15745af854f0a9a) (w 0x1e143d8842b0ab6 0x17b448988b7090a 0x8e417c85f10fea 0x274404d88a105c6)) (q (w 0x59c0b286fd0d7e 0x2734565814502c2 0x62c0ca8193031a 0xd76242889110a2) (w 0x1bf416a823911b9 0x1440a281610d7e 0x272c0a1813d005e 0x2c414f82670102))) (q (q (w 0x2f940c58891137a 0xd76242835d0ebe 0x1eea207c0b11121 0x55c45245138a8e) (w 0x3c437e82a30316 0xbc02880810d7e 0x22442078141027a 0x1eda2fec485137a)) (q (w 0x150c0ea89cd094a 0x55c3dd86731252 0x272c37e8be105ae 0x20c04080fd01e2) (w 0x50409e86bf005e 0xaac11d80a517e6 0x12144de889113a6 0x17f62fe88a906ba)))))) (q (q (q (q (q (w 0x103c151826b0a25 0x7344e548518556 0x50c2b780fd0aee 0xbc019803704de) (w 0x6e410e8219055e 0x274c42884e90316 0x10ac207855d0ab6 0x17c440087f50556)) (q (w 0x274411c82f90bda 0x5140b381650d7e 0x1ec4448835d0bfa 0xce24287850e66) (w 0xcd201bc5110acd 0x227c42942ab868a 0xcc44888a1090a 0x22ac5a387ba86bb))) (q (q (w 0x1214171842b16be 0x51403e807f081f 0x5944e881610dfa 0x17f6242889106ba) (w 0x103a428c0fd0285 0x17f40a180810106 0x27440b086fd028a 0xcc44f835d02ca)) (q (w 0xce45084851122 0x14321aec42b1511 0x1ada207c5090702 0x21122fec76f0756) (w 0x23c41e148458476 0x2286025880a913f 0x2622452c0a10819 0x3cc09e48a986ce)))) (q (q (q (w 0x1c8c07087069253 0x2f5c16549898efa 0x15b24e5c40f0a12 0x273616b896d92da) (w 0x6243bb89df0e39 0x2a2608082cc93a7 0x622565c0ff1191 0x12625a3c71d118e)) (q (w 0x1c740c44baf87e2 0x11b4447897a97af 0x1562447c2e302ae 0x26cc4384be797ce) (w 0x2944284bef8a7a 0x50402a81a890a3 0x2fd6042846497e7 0x29e25fbcae30661))) (q (q (w 0x136a5fcc2a30102 0x129426a4bfb894a 0x2ffe13f82c697fb 0x89a600c0830a7d) (w 0x136a601c1bf0372 0x1541b64c058632 0xb2a603c46513ca 0x2ffa604c1e112c6)) (q (w 0x5940a04bff84f2 0x30360d2805a9817 0x15fc607c6490941 0x304e0788bb29823) (w 0x2eca60ac3d31731 0x27941b64bb381fa 0x301c50b4c1788ca 0x285e0f3810107a2))))) (q (q (q (q (w 0xb2a1e3c3c7062d 0x246c2994c078202 0x306e2a387a09833 0x1d9260ec5470d95) (w 0xd4c4ff4c1f893a 0xeac36d4c2186b2 0x309600a806e9847 0x14325bdc1e716f5)) (q (w 0x151454b4c2783ce 0x1ab41d58706952f 0x6ec0374c298df2 0x30b64ae8c169857) (w 0x30be185830d0905 0x1c82600cc011479 0x137c2934c318a22 0x35261ac23b1867))) (q (q (w 0x108c4534c37802e 0x30ee1bc88169873 0x30f6511865d09f5 0x115261fc3570e31) (w 0x3ec2304c4186ae 0x16062c084c89887 0x13ba199c333158d 0x75427d4c458696)) (q (w 0xd2c1a287fc988f 0x109c214835e9893 0x224c205845108a6 0x11b42b28691116e) (w 0x1c64448811d0dda 0x1c6c38983d50106 0x154c14283b30e2e 0x1a9403c8a690a8a)))) (q (q (q (w 0x2b4428783850712 0x1c74188837306ca 0xd7e1c684a509e2 0x1bb245bc18b0519) (w 0x193c106820b023a 0x269a08ec50f0a3a 0x5f40f1864f89de 0x13540e1822a9897)) (q (w 0x312c5eb81e90342 0x204388811d11b6 0xd441cc826d04d6 0xfd438c88911562) (w 0xf3429d88250aa2 0xd7c18b86a31366 0x129438e832f0656 0x121c413411d8632))) (q (q (w 0x14ec2a2811d0e2a 0x2e1c38c435f894a 0x2b8c26e833106be 0x2f5c0f481a109aa) (w 0xd7e08e84a50e3a 0x2e1c1b583110d49 0x78c4d383470662 0x20403e835f02fa)) (q (w 0x1c74042826504d6 0xd1e136811d094a 0xcc418583d50d39 0x140c1a3854307a6) (w 0xdaa1a3c11d094a 0x1c7418686a507aa 0x12941a3840f023a 0x1f45c3833086bf)))))))) (q (q (q (q (q (q (q (w 0x26cc08e83c90102 0xd1c207835f062e 0x103c1b584a50e3a 0xd1e08e84a5068e) (w 0xf4c35283111561 0xcc41a384a50e3a 0x10ac3544347823a 0x1aa414f870e86bf)) (q (w 0x1e406c86cf0856 0x21c41d9808500fe 0x229c53485450d4a 0xd1419683490e2e) (w 0x129438e8347061a 0xc2c55840d9823a 0x136c0de850309de 0x47606c87fd094a))) (q (q (w 0x1a9403f829f1755 0x9f4140871d0aa2 0xd1e25280d914d2 0x119c376816b0231) (w 0x1a0c22b845101ca 0x1c5c448835f0d9e 0xf541e980830e32 0x1c3c1a3820f10b2)) (q (w 0x1a941d9807f053e 0x9f41428281050e 0x1c7453485450aa2 0x3643fe84dd094a) (w 0x47608e8ad106a2 0x14f408e83e90aa5 0x2eaa13ec4a5010a 0x9f42a1428784d6)))) (q (q (q (w 0x4745eb81e3050e 0x1ff425284db037a 0x83c5d5411d81b2 0x1a94186874e84fb) (w 0x129406c871d010a 0x14f44d987da81b3 0x474284840f01b2 0x60c17640d9894a)) (q (w 0x207451c411d85d6 0xeec2cd4287893a 0xbb60728b3e85d7 0x1b521a3c42b0dad) (w 0x2c45fc43e98856 0x1546444856687eb 0x1c9213bc25104ed 0x6f4115459b81b2))) (q (q (w 0x3f443546838386 0xc2c1b7839e8d53 0x222604880dc903b 0x262a59fc04b0eb5) (w 0xfdc019498b886e 0x2bf607f8afc8067 0x23a53ac48914e9 0x1234452408f85ca)) (q (w 0x2d662428b58914b 0x280a54dc4891535 0x12244304a03890e 0x2cde2468b3690c3) (w 0x2f422b1c15f0ac5 0x24243524bd182ee 0x2bee2438afa8d4b 0x21b25fcc0ff1859))))) (q (q (q (q (w 0x12cc4e7486d8616 0x238e24288e2939f 0x1d02516c4b11459 0x5c45df47418966) (w 0x187e247861e977f 0x300253ec48514f9 0x121c4f94c0184da 0x223e121888e93e7)) (q (w 0x132175c48505d5 0xdba026c5750b1a 0x154c29e448588ba 0x151c344458d9366) (w 0x1274265468994fa 0x66e008819a985b 0x128a626c3210999 0x12ec34e4c4f8c92))) (q (q (w 0x314e13d829e98a3 0xa8a62ac0f114f1 0xcd262bc0b104d6 0x2b8c277481d903a) (w 0x2bcc53c4c5989aa 0x226c5994af38162 0x2ae055813c9137 0x21a262dc4ab09a5)) (q (w 0x103c28e4c5d809e 0x137c3e84c5f8a12 0x318e26f87cc98c3 0x1eba5fbcbf709b5) (w 0xd5c27f4c658a8e 0x31a6057829e98cf 0x129a635c26917dd 0x9a42ee858d0346)))) (q (q (q (w 0x31be1dd852e98db 0x1f2a638c4811329 0x31d60c48c738a8e 0x6221d7c3af0bfd) (w 0x96c0c44c77896e 0x31e62a387d684b7 0x40c4b080850591 0xfa61f4875c98f7)) (q (w 0xb2263ec4df0ab1 0x16aa5fac10317ea 0xf3c29d4c7f83ce 0x320e07d84629903) (w 0xb32642c53f0e49 0x2cd43024c8780f6 0x108c1a2898e9913 0x3ec376498f883e))) (q (q (w 0x32361d286049917 0x323e0d2807b0545 0x1422648c42b16b1 0xb22649cc5f040e) (w 0x69414e4c9584ce 0xa840d1825a992f 0x1a845994c99853e 0x114c54b85689937)) (q (w 0x203431c8691152f 0xc8438a4c9d900e 0x328606c8720993f 0x10a42ab4ca38e4a) (w 0x2952652c9cf145a 0x159c34887e30726 0x94c1474ca78a8e 0x15462a885309953)))))) (q (q (q (q (q (w 0x32ae5ff8c0318ed 0x154616b82530aa1 0x13540e38be31931 0x185c1cb4c998346) (w 0xb8c2b54cad900e 0x1443554caf8a22 0xb8c17b885302ae 0x17dc11d8cb1892a)) (q (w 0x32ce2338caf0d36 0xe6c4ca84591475 0x1b7436f832f08ee 0x32d6371848d0912) (w 0x72c27e83511321 0x154658822f0452 0x1a4436985f71226 0x119c6578cb30d36))) (q (q (w 0x32c62888cb50d9e 0x11e42408b4513a1 0x32c63738cb10d9a 0x20b41bf89950c19) (w 0x32c43744cb38dc6 0x11dc18b832b13c2 0x1b8c65989d108ea 0x72c1678c069963)) (q (w 0x219c10d856b0dae 0x19c433485c71182 0x137c288823d0a4e 0x14436986ab0dd2) (w 0x1b3c372802f00aa 0x268c37386dd091a 0x32c4233845d06d2 0x2bf436e848d0d9e)))) (q (q (q (w 0x301e36e848d0d9e 0x32c620d84590735 0x11d418b8329132a 0x301e3718c0708ee) (w 0xdfc4cc8bb9131d 0x8e45564cb38dc6 0xc5c37584810d9a 0x2ee420f83eb07a6)) (q (w 0x1b4c19480510d56 0x1b8c4c8839b073e 0x1b7c24486cf0066 0xfae603849313a2) (w 0xfac6598bb912fd 0x122436789d10066 0x267a1f5cc070dbe 0x116c24786cf0832))) (q (q (w 0x1b6c24586dd136e 0x2ee4210499f87d6 0x26dc23b8995133e 0x123c36786dd0dc6) (w 0x267e1f586db0916 0x26544cf8bb9083d 0x123c23b86dd0d9e 0xfac36d89b70916)) (q (w 0x1f0c0c443eb8dc6 0xa9c0cf82a0933f 0x27463cc81888543 0x2ab63cd81950eb5) (w 0x259a5dcc0e10df9 0x12743da496783aa 0x2ee60758bb8980f 0x1b72659c1cb044d))))) (q (q (q (q (w 0x161236ec0a1012e 0x3ac3764585832a 0x122438a4cb581ca 0x2643ae4cb7890e) (w 0x13f265cc6dd0daa 0x1efc0c44cbb8cba 0x32fe1a884fc997b 0x2e825e4cbc90ad9)) (q (w 0xde449f4ba1879e 0x276e24789da9983 0x330e190804b072d 0x26e2662c0a10521) (w 0x156414684cb0a8a 0x26e63fa888b1306 0xbda663c1cb0431 0x53c17a4cc98476))) (q (q (w 0x15fc28b85669997 0x128c29e86490a8a 0x840ee4ccd8936 0xa7a0eec2bb057a) (w 0x2fa2667c26b17d2 0xe2428e4be980fa 0x8e401c85f499a3 0x2f0e1dd8bc299a7)) (q (w 0x219c3b381950f99 0x22344374cd5843a 0x335e0df8248911b 0x92266cc511188d) (w 0x336e036806b0382 0x3376372814f0e3d 0x28ba66fc2690a7d 0x60c4cb4ce1810a)))) (q (q (q (w 0x179e2f38454932f 0x8640be818b18b1 0x1eb2671c1cb03d2 0x14645484ce5986a) (w 0x151c2a78b1299cf 0xb5c63f87709627 0xb7c5424ce9859e 0xcfc28a85fa950b)) (q (w 0x156429385470a9a 0x17c42f987f50cda 0x339c45345fb85e6 0x1e0c2fd4ce79122) (w 0x1fdc1794ceb8f4a 0x137c67587f78aba 0x1eac6748ceb8f5a 0x33be027885299db))) (q (q (w 0x19b461a85610ab1 0x17c42f98cf18fea 0x33c444e4cf389be 0x4f2678c4df1472) (w 0x33d60798b27964e 0xbe40a28cf119ce 0xb5c3b882cf097e 0x33c667982e30df6)) (q (w 0x1eb43d5849b19d6 0x1fda675cced0e8e 0x21e42ac45fb8bf6 0x339c0a28cee8fef) (w 0x19fc2fb880d05ea 0x1e9458985590d16 0x21e63d5849b0e62 0x339e4488b1d114d))))))) (q (q (q (q (q (q (w 0x1d1c12188790d79 0x137c11f82410476 0x33a467587ad097e 0x33ac11d87470f56) (w 0x82c2d548798f5a 0x33ae0f3850918be 0x33b62a28a1318c9 0xa3c0958cf50e2d)) (q (w 0x1bec29e875d0496 0x1dc42a28ced028a 0x156417c82cf05c6 0x27a2679c2f310de) (w 0x210e4218cf580fe 0x20cc40687f519e5 0x19c4333866b0bee 0x2bd2679c5270ce3))) (q (q (w 0x15145344cf788ce 0x1dc416b8be719f3 0x14f267dc51109be 0x2f9c2a28cfd84da) (w 0xdd419f85fe99ff 0x1fd42a684fd0aba 0x28e444e88270cc2 0x1fc43c94d018a22)) (q (w 0x244c27e83510722 0x33f42a285590cfe 0x16ac0bd81cb1a02 0x33ec67f82cf05be) (w 0x137c39887a50f06 0x13c38b4cfb8a22 0xaf40e581270452 0x33f616b82f50576)))) (q (q (q (w 0x8fc1208cfb0d79 0x144426f8cf30486 0x8ec3388c3499f7 0x1ebc24d8cfb0e8e) (w 0x21e428884df093a 0xe7c0e58cbe8ce3 0x1eb243cc0530452 0x7c0ef46718ce2)) (q (w 0x1a444898878803f 0x72c62f4cff8f26 0x7760ee82bb03de 0x6945f1cbe31745) (w 0x69405882a29a03 0x126c1298ce70eba 0x340e12586710f52 0x9bc66684e90ab1))) (q (q (w 0x1ebc29e858d0a8a 0x774125880d1a06 0x17c42ef88c10fea 0x83c43785ed0bde) (w 0x1eac24d87310f4a 0x19c424f86490b76 0x33363b882d70f5a 0x17fa671cce30a11)) (q (w 0x149c2a684e706f2 0x338c28785670ad6 0x17cc40088c10cda 0x21bc671c5ed0bde) (w 0x1dc416b8ccd0e8e 0x1ea424d87a50f06 0x19c424f86470f56 0x251426a4ccd8f5a))))) (q (q (q (q (w 0x14240e582190316 0x200433887a90936 0x340e2f887f50bda 0x143c43b8a850acd) (w 0x192439887a51a06 0x1d1c3d68671093e 0x126c3d58ccd19d6 0x17cc33685ef1182)) (q (w 0xb8426e85fa9a07 0x6340c58b1309aa 0x14f43ae824b051a 0x1e0c2a28c6519da) (w 0x19c43d487310f4a 0x1eac6668ceb0e8e 0x340c2fdc7ad0936 0x872681c5ed0ba6))) (q (q (w 0x156200fc219003e 0x17043fa888b0bf6 0x13a462c818b003e 0xb7c170857f035a) (w 0x33ac3a38d0305e6 0x1cc43d28ccd0562 0x16ec3d587a90936 0x1eb4338849f0c92)) (q (w 0x210e63588428bf7 0x92c666c18d0519 0x21d2681c53d0eba 0x90459a8b1314da) (w 0x1cc43d287ad047e 0x17ec338849f0c92 0x17c43fa85ef1182 0x33ac11d87469a0b)))) (q (q (q (w 0x1eac2fd8d078f5a 0x341668287710936 0x135412588630eb9 0x16240d081dd05b2) (w 0x72c0f1868b1186 0x143c29085090ab2 0x16ec3d587a90936 0x1d1c338849f0c92)) (q (w 0x1d72431c26f0f5a 0x162431e81dd049a 0x21d45f3869b09ba 0x8fc59a8b1310c6) (w 0x1cc43d287ad138e 0x16ec3d587a90936 0x19242fd8d0505ae 0x7763a38671093e))) (q (q (w 0x17ec0ee823b0f59 0x774683877083bb 0x7762fd87ab0936 0x2c322fdc6470941) (w 0xd041bc83e30a8e 0x14444bd85670a4e 0x2cd42a38c0e90c7 0x144443188750ace)) (q (w 0x1e943c182d70f5a 0x17bc46086710e62 0x2c360ee85f30cda 0x1e943c188630f59) (w 0x19b42f788c10ce2 0x3042431c1dd0be6 0x159c589c5470a9e 0x3046288823f0482)))))) (q (q (q (q (q (w 0x1cc43d288630f5a 0x7742f788c10ce2 0x2264554853290c7 0xde4302846907ba) (w 0x19242508ae10a8e 0x149c27384e90afe 0x139c30245338a22 0x156c2ac837707be)) (q (w 0x72c570854709fa 0x2cd432485ab0942 0x1bec3d685110a66 0xb3c16f82e305c2) (w 0x19b4586877110c6 0x244c48d88c10fea 0x17b42f785f10be6 0x19c439887a50f06))) (q (q (w 0x2c36437886383ba 0x7b662c81ed044d 0x12841268b350c91 0x6943ae8bcb051a) (w 0x1a6c41981ed0316 0x8bc11d87471822 0x1cc43d287ad161a 0x13c433887a90936)) (q (w 0x7b63b882d703ba 0x3262586c86305e5 0x34160d28c5902fa 0x2540958c5d0e2d) (w 0x137426a818b0522 0x34143ae82f517ce 0x1a6c3488833101a 0x30443a386bd1626)))) (q (q (q (w 0x8ec1218241047e 0x1e943d68511161a 0x1ea424d87310f4e 0x77443181ed0ce2) (w 0x2c4c2748cf2961b 0x126c39887a518ca 0x14443388b0d05c2 0x2ec2184c1183ba)) (q (w 0x62c3ae862f0522 0x13a426a863d0afe 0x15641ef84dd09ce 0x126c39887a50ab6) (w 0x19ac3fa86710f52 0x1e943c185330aca 0x304428882b10e62 0xb8c37d82f90f5a))) (q (q (w 0x2c3416782df05c2 0x218c33881dd03da 0x26f2218c91b0ba6 0x120423c83170656) (w 0x1094269849908fe 0x1fd4293855b09ba 0x10c434c86970cda 0x1eb46088511101a)) (q (w 0x126c3d482f9028a 0x2c3417186fb0f4e 0x10c6431867103ba 0x1a442ad8cf70ac9) (w 0xbe40a284310cfe 0x1eb428888631822 0x340c589443183ba 0x1e942a28c6519da))))) (q (q (q (w 0x18be338849b0e62 0x119c0a28af50ab5 0x1d1c2e9862f0aca 0x19ac3fa85110862) (w 0x1bec15887ad0a66 0xb3c16f82e105c6 0x77448d81ed161a 0x1e0c3d287310ce2)) (q (w 0x862317c86305f2 0x137426a818b17da 0x18bc34c866d0a4e 0xb3c3d4849b1002) (w 0x144433881ed161a 0x10c43a381dd0f5a 0x11a444c82ca8c5f 0xde410c86050396))) (q (q (w 0x13542b285c70316 0x139c589857f0cf6 0x149c43b853309ba 0x1d1c31786670d22) (w 0x1e0c3d685110862 0x1ea424d87310f4a 0xb8417186fb0562 0x7b458682cf05be)) (w 0x218c67103ba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741068806),(13,60452784991338113027678348),(15,747805852612901954708832616486),(25,14630510679),(27,1711431637659377724),(38,193138595101796550231355113478),(71,990894734506721437),(85,824246703410593945),(108,1094503917570736158),(141,990895282853224588),(142,12685099164),(156,932356184345927835),(164,5756068777307792465944),(189,14905419600110310195234),(205,10847005300604660940839),(206,10847144907794660253702),(213,8634112156677162000526),(218,15532626910815719833608),(237,2028384577127457100133599765872650),(238,117654858522710),(239,10994736881380184383498),(246,117660227231830),(256,1058470170803519662),(273,100067437764751),(298,1801471740409708595),(299,34458075451054643992690728),(300,1378164162030895155),(301,8412557571359201657000),(302,101167352160406),(315,130870500135855655234215956),(318,1040455772025569327),(323,4243233078744483151910),(333,133604085973038),(336,824254950418882710),(341,126458401571015),(342,175925014822929),(352,423370803921633306),(364,1414162722278776874),(373,34760011924705551143452694),(374,3468402267055859392541),(381,12215115830),(388,14794739153262386675778),(402,12027664488512367419398),(403,12027736546106405347334),(409,1035946675981107400),(419,837753099548024890),(430,4169428079251955122201),(431,4280068011299847987225),(432,12175328519691929477130),(455,423355959239458838),(462,113812741644303),(471,122407908650548009623896081),(476,2332724719933924086383570313297926),(478,1522266157846528083),(479,1522279351986061395),(480,1522279352254496851),(481,11677712430),(483,1026938926702100680),(500,963870386016690230),(501,121506236194840),(506,100616455323807),(512,517966189788848178),(515,11142315338119445266446),(519,129207784546474),(526,972895731106103367),(536,117654388654128),(549,238047958712342),(569,247616118703174372530829410332),(578,1053963822531436699),(584,14462675245236683915294),(591,194620672491619),(592,194621209362531),(593,194621209395299),(595,15705358563),(596,16242229475),(597,16242262243),(626,1612345298024587305),(629,13282160193960348811304),(630,15638249640),(631,15638003880),(640,824246703410585742),(649,133055537651802),(652,1058472370632253645),(653,15906717868),(654,15906472108),(680,4280162598437968633911),(681,16443408564),(689,932332544577421457),(694,3539038),(695,1751936541212622854),(696,1860046026913366058),(697,1769950939722104838),(698,1787965338231586822),(699,14315123789751604543522),(700,282280554242613596177798856738),(701,1823994135250550790),(702,1842008533760032774),(703,15089887040847405711394),(704,35063091988392191936053318),(705,231459210584102),(706,3837386676579804241942),(707,3514655),(708,3547451),(709,279806791112572900514021892156),(710,133605830852786),(711,3514649),(713,3383583),(715,157783609982998),(716,2744607),(717,1058472916629209118),(718,3547423),(719,3318049),(720,14499591230488700059682),(721,14647165183078376472610),(722,14794739135668052885538),(723,15385107008019447037972),(724,247614002861602096447494873094),(725,12617998506),(726,3186983),(729,3187043),(730,3186987),(733,3350827),(734,1445681871819456550),(737,2482270),(739,3547439),(740,3186995),(742,1382641371768242182),(743,3187015),(744,3219795),(745,3383607),(746,2974007),(747,3187027),(750,1094477526137757862),(751,3383611),(752,423371354281492506),(754,32644945174212514352021530),(755,232760536037143348928926007322),(756,71032878427068147458179243),(757,16443482301),(762,3468204076233776087054),(763,3547457),(764,14647165200672710262850),(765,222109000056931),(766,927843787484307514),(767,14942313105852063088706),(768,10551929453568162258970),(769,396364600662482975),(770,15052993570294320398402),(771,14942313108601580388418),(772,118761685926041),(774,127008090284239),(776,19441987909594579362542394847122489378),(778,3481935),(779,3514703),(782,247615211861235712817831149634),(783,27506272499040244306853919),(786,71032878431571747421151432),(788,3449175),(789,972878685320454280),(792,1630365194696540234),(793,2842911),(794,3039579),(796,3514715),(798,1044962122311065775),(799,238047958810646),(800,229255959773244),(801,133605831172309),(802,175925820129309),(805,1630397080600928354),(807,8523413685532976595112),(808,12765845008632473411666),(809,2941275),(813,202867680837692),(814,3416427),(816,3481963),(818,126457998663854),(822,3481969),(823,109416789780668749611425866),(824,117654657196118),(825,2213825487468602064910),(826,203417369329714),(827,3449203),(828,287236849347507371761057022026),(830,1053945129088696474),(833,128104850071694),(834,128657021952174),(835,24093032552),(836,517963990832963654),(838,2629726),(839,120960708771993),(841,15638143153),(842,16617195862012337906097615701350277143),(846,8707921672962785788108),(847,102815075917974),(848,3121246),(849,133605831188693),(850,133605831114962),(851,1089995918286594247),(852,968376736504078478),(878,963853886832238615),(915,8966104026902922125513),(928,35365249678820507950317602),(933,111611974123661),(934,1026942225773822109),(935,8966176092744169619654),(936,1094493471136932041),(1004,1094495120471548102),(1005,134706080940236),(1006,196819561537603),(1007,196819561537571),(1008,11142049619144025038865),(1009,3383655),(1010,2629919),(1011,11843233051280771596310),(1012,1400645325454360590),(1013,51681073430560),(1014,86441553801713007995387935),(1015,103366643826839),(1016,113813010899089),(1017,102816283074587),(1018,3449209),(1019,522479686430556208),(1020,3088753),(1021,175929444007953),(1022,1094503917638443206),(1023,1026940026482163865),(1024,3383599),(1025,1693417239149863000),(1026,8486484160886587252763),(1027,3506270),(1028,3468397745861227175958),(1029,423355959239426062),(1030,3383390),(1031,6980091992),(1032,1053944579131490446),(1033,1697914241036107814),(1034,4280153588489935061062),(1035,2028448957264014187371642338213922),(1036,7785398360),(1037,3481959),(1038,70730646931632093518160014),(1039,13892698187),(1040,522479686094930008),(1041,27649802344),(1042,1058466873409683663),(1043,7785480286),(1044,522474738292637734),(1045,13893189703),(1046,127008023109834),(1047,1040456873416392902),(1048,1094495670428688586),(1049,3547447),(1050,133603012305049),(1051,8523418188582915293334),(1052,8966158066798841749654),(1053,129206509478030),(1054,129758144512043),(1055,1058448728514674830),(1056,11142297321521979711530),(1057,133605830910135),(1058,4169450606595873783822),(1059,1094478076094898346),(1060,175929444130848),(1061,85769423659067),(1062,13892698183),(1063,175929444237353),(1064,102815008759950),(1065,10738720910),(1066,11806898077660827050016),(1067,133603280773279),(1068,8670739917045080899614),(1069,100617260548135),(1070,108205613165563492789141574),(1071,120960977617055),(1072,10551947470165694996494),(1074,1040440377856114857),(1075,11142315338119512449038),(1076,87421241925774),(1077,968374535870169230),(1078,1035948325181448397),(1079,21475319856),(1080,16443408569),(1081,508939196640346150),(1082,208914457518133),(1083,1657386792527454249),(1084,109415424419900207481585771),(1085,508966138500808752),(1086,508965588677886000),(1087,270248416590954522),(1088,30226244894692669781458960),(1089,28411970586423007132172302),(1090,932341340871843994),(1091,14315123789751940145186),(1092,65288783476248604570755208),(1093,3449143),(1094,486439341317906480),(1095,508965587872096273),(1096,119861130018911),(1097,3383643),(1098,3416379),(1099,2580767),(1100,86322065391674),(1101,190772985692220),(1102,3440734),(1103,113261375897646),(1104,3468343696068628963350),(1105,3481903),(1106,12617969311018801094687),(1107,117661569892447),(1108,129207314784410),(1109,63777580482592),(1110,2629943),(1111,247724370334842902),(1112,2810167),(1113,157783609884694),(1114,2810143),(1115,170435509936178),(1116,3088727),(1117,2941022),(1118,423364756406321166),(1119,1040432131183337622),(1120,3416445),(1121,963869287847886934),(1122,14315123807345938333762),(1123,103366643802285),(1124,87971601793177),(1125,102815075917977),(1126,133606032556210),(1127,16309330098),(1128,986391133402873998),(1129,120411020517526),(1130,1058448728581857446),(1131,1062978718233223343),(1132,932341340804694166),(1133,1094504467595583658),(1134,2213825487468333629454),(1135,120410952958111),(1136,3416411),(1137,27506309415048039130251290),(1138,1094503917571162290),(1139,127008023109774),(1140,1896072624640409638),(1141,963865988372881454),(1142,932353986195079312),(1143,125908443971679),(1144,927837191353917486),(1145,1044962120432017583),(1146,1040432130981970062),(1147,8486484121853924925523),(1148,51680267993117),(1149,1035930179346415677),(1150,1089973374874959933),(1151,1094503917571096746),(1152,128653330300989),(1153,1612350795918393382),(1154,8633787858466026315806),(1155,8929278060856559296542),(1156,16309330130),(1157,14430150809),(1158,8486340030308973068315),(1159,102816686727318),(1160,102816686727321),(1161,3383659),(1162,4243260102541874757706),(1163,11585037195888474431514),(1164,24361468008),(1165,3383667),(1166,3039553),(1167,12416630957),(1168,25568968736),(1169,63777848918048),(1170,63777848688669),(1171,8486484158686758821927),(1172,842261101920100502),(1173,3121515),(1174,3984978658963636174908),(1175,3039543),(1176,103366643761203),(1177,103366642786347),(1178,87971601817750),(1179,102816753819802),(1180,3121529),(1181,63778923020380),(1182,27649343520),(1183,247613398103517356855681695750),(1184,247607957051759260403119505414),(1185,264949393987766175309473579014),(1186,25234841716),(1187,102816283836477),(1188,3416435),(1189,4280162592937524740118),(1190,2580783),(1191,13208332681418425950255),(1192,3121467),(1193,129207314800782),(1194,206715770167384),(1195,1058448728581857422),(1196,13651108582383788974135),(1197,120410953302203),(1198,116009215451290),(1199,270246217567698966),(1200,120960977617083),(1201,103915594293390),(1202,96218677321870),(1203,32644945066126123295170586),(1204,127007486189710),(1205,788222854663643278),(1206,423371354281492522),(1207,2028463814962558657141726528421898),(1208,1058466323049865370),(1209,11678122033),(1210,206715166056473),(1211,9664077871),(1212,170435509936150),(1213,1711429987989159996),(1214,8412683686994054316182),(1215,118211393167510),(1216,1094495120404332698),(1217,3449191),(1218,119307683184790),(1219,8486326530506415726742),(1220,837756402579406875),(1221,1026942225773961431),(1222,100066027610166),(1223,8412710711340798935190),(1224,113813010899103),(1225,990912329042026706),(1226,125358889951436),(1227,12416557208),(1228,1026942225236975816),(1229,1396163716932059167),(1230,125359158419656),(1231,1053941280395296874),(1232,206715971362841),(1233,121506706440334),(1234,1914089222441615402),(1235,8560329705972183711912),(1236,126456253759655),(1237,1035928531555958934),(1238,1035928531287408799),(1239,125908712800351),(1240,16616688732438838669006218255830958086),(1241,133605831123122),(1242,981897980679020598),(1243,981897978665754648),(1244,15533252941954410799142),(1245,1094477526070509718),(1246,119861130412127),(1247,125908444364895),(1248,1094477526070542490),(1249,1053959974374162527),(1250,963883579619401744),(1251,175929444229161),(1252,117661569515615),(1253,1058470169796755610),(1254,51681006338090),(1255,279807395206457740615961870370),(1256,927840490828922958),(1257,6641602578040591171614),(1258,87421510361230),(1259,119311374598343),(1260,1094495120471548054),(1261,23879015370781403396653070),(1262,1094498968963555482),(1263,12550660249),(1264,129207314800838),(1265,29058629680),(1266,120410617782426),(1267,10551929440923711389721),(1268,1094498968359362743),(1269,133056142303399),(1270,61057653792539602598674478),(1271,7718289496),(1272,423388948615282714),(1273,481935743771099215),(1274,247615514018881117783834509318),(1275,8634067138824709456076),(1276,21475098653),(1277,986391685037965471),(1278,7342524800849396482188),(1279,2028466291749516060052333485178886),(1280,125358889861273),(1281,12765628834200219279389),(1282,134702725243050),(1283,86441664356061815668711446),(1284,1040449725517127830),(1285,716156463458951310),(1286,120410416455822),(1287,202317723697193),(1288,129207784677578),(1289,1099011914909311159),(1290,21475270688),(1291,8080642281020750913695),(1292,932347937874485393),(1293,133604756594739),(1294,102815746965565),(1295,126455716888743),(1296,87971601694747),(1297,3407966),(1298,63778922938460),(1299,226507180834876),(1300,133605160050871),(1301,8486470664938361307336),(1302,34156176267245487659581474),(1303,118761685926067),(1304,1053962173465329862),(1305,1103506710255689798),(1306,51680737902614),(1307,63777580474400),(1308,3473502),(1309,1040450275608510671),(1310,133603280773274),(1311,1035945575932575944),(1312,134156727763099),(1313,87421510402081),(1314,3514711),(1315,1360181098931675150),(1316,14765744330),(1317,63777580253213),(1318,118210788794518),(1319,423386197420032025),(1320,120960775823505),(1321,423371354281426970),(1322,1612350795918622790),(1323,6308724768),(1324,1950088878576943126),(1325,8486475169637500305608),(1326,118211594469465),(1327,118209849516210),(1328,927841588461051958),(1329,7708107965168621571774659590324258),(1330,21475319840),(1331,116010826260658),(1332,16376553698),(1333,8560329705974331457736),(1334,1693417239149912113),(1335,129207314825421),(1336,1058448728716075162),(1337,208923651702844),(1338,12765561280205473407007),(1339,2028456387322359838346025126608906),(1340,100616052662426),(1341,2292172282847133573443739837628450),(1342,12618090910408166268998),(1343,133605092802710),(1344,127008090284233),(1345,133605160050838),(1346,1842027227269890082),(1347,100065222451254),(1348,986391134678106271),(1349,9003105611335123484846),(1350,8117288055794293751948),(1351,6308626464),(1352,1058470171944542412),(1353,32040297801471359153422342),(1354,1526756559844098054),(1355,7708172377343631250118097261527066),(1356,119311441322141),(1357,1558295504352436253),(1358,133603012305055),(1359,7343049351103972427222576074965068),(1360,522480785271013458),(1361,133605361270938),(1362,29058629664),(1363,129207783759947),(1364,103366643630131),(1365,517963988148158493),(1366,8486430115490425069607),(1367,28412671562697808095133713),(1368,1094503917571113162),(1369,103366642786331),(1370,2028466291749552967052931537059846),(1371,120960977641626),(1372,1058466873409659034),(1373,127558852821031),(1374,972895731106177177),(1375,12766097270135124099163),(1376,1094504467595583531),(1377,229255959904348),(1378,1711431637659377756),(1379,14497276102),(1380,1666456668710273139),(1381,120407261962393),(1382,824258249557745814),(1383,8966176092744169717970),(1384,1094504467595583690),(1385,990912325283471514),(1386,916177787583101432530488442964),(1387,1022640630961644136171813126228),(1388,120960977617053),(1389,133603280773277),(1390,1630361895557636173),(1391,1040450275608510665),(1392,1711431087903563868),(1393,127008761258150),(1394,16443408573),(1395,73450951463264434129682638),(1396,170436315242518),(1397,133603213525146),(1398,129207382008015),(1399,129207382008013),(1400,15772377293),(1401,101167351988383),(1403,14021219025408796532796),(1404,51681006321696),(1405,4243215057748501389391),(1406,14698496159),(1407,102816619479190),(1408,122407096840658888262115334),(1409,65288783422205408773849233),(1410,125359158263965),(1411,87971601760283),(1412,8966176069101918019757),(1413,133605831172274),(1414,117654388654140),(1415,1094478076094898330),(1416,1914154643182379078),(1417,35364843809933331624427554),(1418,129206509478086),(1419,13892149319),(1420,932332544577454225),(1421,8357145072485475025340971631476770),(1422,129207784661199),(1423,1044962122311327951),(1424,932333094467485841),(1425,1035947225669820618),(1426,120960977592525),(1427,846779545021571226),(1428,8412701696994047139994),(1429,118761685901513),(1430,127007486197961),(1431,25233875048),(1432,206715904467047),(1433,208914927550524),(1434,15089945614031377539106),(1435,10551929453568162258958),(1436,13893156879),(1437,1026942225639629000),(1438,127006881923177),(1439,7600878243190485016591),(1440,133605361270971),(1441,977399330801049802),(1442,8634116677871190270156),(1443,56826413414915290053197854),(1444,1630427871154364490),(1445,134156727894067),(1446,4243021385370123370518),(1447,133605428519069),(1448,1040450275608486039),(1449,127008023109787),(1450,1040456873416532166),(1451,133605831155925),(1452,12618090910408166268950),(1453,8117414171977224265882),(1454,1711427238203187229),(1455,63227824668704),(1456,14905419600110645796898),(1457,13872987471407020179510),(1458,1058459725644292241),(1459,102816485294234),(1460,819754099772031030),(1461,203417369460818),(1462,1058449279075868826),(1463,1094503917571219669),(1464,1035927981598785678),(1465,1044962122311000233),(1466,87421711761550),(1467,102815008792718),(1468,113812742463647),(1469,8670987648019868377263),(1470,1040428282691272873),(1471,932341891634348177),(1472,66498447071048940483936400),(1473,8523422699330979070151),(1474,34156102421708652494954522),(1475,69823878784448976383066262),(1476,16443408553),(1477,1896072624640639014),(1478,63228092874781),(1479,13651113095330338922551),(1480,134156727763095),(1481,1094498968695120082),(1482,103915862720668),(1483,846779544954421390),(1484,1035946125889749142),(1485,1035948325248549014),(1486,28253782120),(1487,1094498968963571890),(1488,8966144560948835467414),(1489,1040432681274695830),(1490,932345739924988058),(1491,963868187127627837),(1492,16443449524),(1493,1040455772025569454),(1494,118761685475478),(1495,134704671662240),(1496,175929443950609),(1497,118210050654367),(1498,1058456975590146147),(1499,1040450824424702118),(1500,981870484633411611),(1501,8523422700980582056135),(1502,8523413693780991590574),(1503,255045873673483133110347685898),(1504,13651113095330943262802),(1505,111829918476942290041921591),(1506,129206173646957),(1507,1878064824006098994),(1508,423364756406353958),(1509,1396179110363324454),(1510,125908511481958),(1511,977399330801049742),(1512,3652689537967054733318),(1513,977399330532155534),(1514,8523413693780588937390),(1515,810742502202261534),(1516,6973639401789924311054),(1517,128658095923411),(1518,56523849801454888566390798),(1519,120410684514446),(1520,517966189788880951),(1521,1040432681274695846),(1522,12349530278),(1523,63778923020348),(1524,16376553623),(1525,1040450824827379878),(1527,133605830893746),(1528,87971601784974),(1529,69520872336584250657857686),(1530,120410080772283),(1531,1040455773099507878),(1532,1053962723153674399),(1533,1094503917571063974),(1534,1094503917638443174),(1535,102816753819818),(1536,134156727582907),(1537,101716571013289),(1538,127008760971335),(1539,8486484121854260568154),(1540,842269349196808334),(1541,87421443293326),(1542,8523323604193573470351),(1543,224308023312483),(1545,118208238706845),(1546,1094501167718318230),(1547,1053962723422486682),(1548,1860050425496617010),(1549,133054732345422),(1550,133050571595792),(1551,8486321992267675230262),(1552,2028466291749516073564784185065478),(1553,927825093705531409),(1554,6494015110253986848910),(1555,1058470170803527855),(1556,113260167823388),(1557,6494015114102747308174),(1558,13208386729564038815782),(1559,121510666248348),(1560,1053929181807484958),(1561,1657386792527913008),(1562,1657386792527913007),(1563,65289410570967669760229521),(1564,7748560361343505580127),(1565,2028471242602572963445848871862306),(1566,486447590205538346),(1567,8043492043707663343646),(1568,104576031423286146071388186),(1569,990912328639144093),(1570,15638143144),(1571,13355929156955920621615),(1572,1094503917571219657),(1573,71032915316044996990574763),(1574,13208337187767973437478),(1575,224308023345251),(1576,8671001163217602461900),(1577,851281496925184150),(1578,100616052662429),(1579,133602945056927),(1580,127008760987814),(1581,1089999768255258822),(1582,96217938968721),(1583,129207784276138),(1584,1089997561312190569),(1585,1053968764226060393),(1586,133055269216342),(1587,13355924648408021327914),(1588,968375087236792473),(1589,1094498966815842487),(1590,73450877460089516103991465),(1591,13651113095330339184727),(1592,1026942225639727261),(1593,16242221173),(1594,1089970077414260853),(1595,124806650757288),(1596,16241303664),(1597,120960977436859),(1598,206715971575911),(1599,129205234262191),(1600,1099011914909573335),(1601,990912328102273181),(1602,9002956961759147999262),(1603,102816283967639),(1604,2292159898610742275262896285294626),(1605,8080516164286922604572),(1606,123314603015258981706301506),(1607,1040432131183337627),(1608,12618090910408098652182),(1609,129207784317098),(1610,103366643867802),(1611,1040432681274720431),(1612,69823878815958778800079017),(1613,63228227584060),(1614,73448811005867911578877978),(1615,7600770183740147687454),(1616,1094501713648107550),(1617,1040418382992457758),(1618,62476068841212464937440357968072998946),(1619,284760365175002221066312081468),(1620,1396179110363324438),(1621,8375664084311025746090),(1622,423381800648753166),(1623,1711429987989159965),(1624,8154447287659701854406),(1625,96768768655403),(1626,711654509138894875),(1627,113260301639771),(1628,963870386016215063),(1629,1878060425422651434),(1630,1035926881885814886),(1631,1630414672786972714),(1632,247616118481759394950677610502),(1633,826975079550868842794516340767),(1634,1396163716931960863),(1635,1360181098931675174),(1636,1441214007192444960),(1637,175925887229977),(1638,1396146124410445865),(1639,134156727550135),(1640,15906209933),(1641,3468199572634148716561),(1642,747786514375139103323181146126),(1643,101716705263788),(1644,13355951674954057474095),(1645,6420241644757493858444),(1646,1035914785915191329),(1647,1099011913835569335),(1648,14497276083),(1649,36997839784446655230390570624650147479409586995247),(1650,13577767467951028092975),(1651,1058470171608596575),(1652,1058463571920994365),(1653,129207784399023),(1654,8338892194453593694294),(1655,96218006151313),(1656,4766925870437600318973222374998063),(1657,601707171297218469835534155824),(1658,1094498966815826071),(1659,10738180185),(1660,16309305461),(1661,601707171297497695761411661910),(1662,53175489037903717547884703165515784242),(1663,7728127950527293650832368373252174),(1664,127005942538415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564808,get4 s2564808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320a299c04f16ed 0x13f4448835108f2 0x1262317c913101a 0x33dc570466b88ce) (w 0x19fc348855b10c7 0x12840e585330c5e 0x2c4c32485ab02da 0x90459a87470d7a)) (q (w 0x1eb4288823b0486 0xb8c37d87310f4a 0x7b416782df05c2 0x2c34218867103ba) (w 0x7b613082c883bb 0x14ce461843181ee 0x16b4007c00f0339 0x3162317c28d051e))) (q (q (w 0x2f92338c4d50d06 0x2bd626a8c59038e 0x2f8a586c02503b5 0x18f40d28c59038e) (w 0xa8c0588ce696ef 0xaec265824b0316 0x7742ef87e3101a 0xbca5f1c5090396)) (q (w 0x137c5f18bed8bda 0x1dc46748b770f52 0x319432d4c1199d6 0x30442878cf30a4e) (w 0x2ddc3d484df19d2 0x119c22f87a28cb7 0x2b841d9844d06a2 0x246c4608bc10c62)))) (q (q (q (w 0x199c33488271226 0x33ec29387af18ca 0x77432d87ab0a22 0x11365bb87a909be) (w 0x196e2a28a6918c9 0x273c28481cb05b1 0x139c274850f07be 0x15642b385690ab6)) (q (w 0x177c46087f50cb6 0xbcc2f685ef0be2 0x1e0c6758ce90ee2 0x29ea2efc75d0e62) (w 0x21d429381d10a9a 0x19b427d8add0ace 0x17bc2f989131182 0xb5c437888d0bda))) (q (q (w 0x139c4b741d18a22 0x111c1bb854d0722 0x25ec2b38527004a 0x2304336863109f6) (w 0x17bc2f98913101a 0xe4628882f30bda 0xb2c07980fb1121 0x244c40684fb0396)) (q (w 0x18c458684fa8cd3 0x3dc164488d8a22 0x198c419828d0496 0x1ea426a818b111a) (w 0x149c26e84df09d2 0xb8437d86690cce 0xe4416782df05c6 0x1eac28881d10ee2))))) (q (q (q (q (w 0x1cc43d287830bbe 0x11343ae820f03ba 0x157419e8740889b 0x137c52a818f0ab2) (w 0x17c43fa8af50f52 0x774398878305e6 0x14240e582190316 0x177e3f188010a1e)) (q (w 0xac443a8ce302f5 0x19b443b85ef1182 0x16ac3b8496f8be6 0x317c0f7820b12de) (w 0x62c10c81cb0a12 0x19b467287a915ea 0x1cc43d287830be6 0x20042ef82f30e8e))) (q (q (w 0x14ca0f7cbed0e8e 0x1ea2299c7a71932 0x14240f2853319e2 0xb8c37d82cf0e8e) (w 0x14ce0f782d70ee2 0x3ce0798161164d 0xf7427384e91875 0x339c51288271542)) (q (w 0x1ebc299850f01e6 0x1dc437d8ced1086 0xb7c16b82e305c2 0x1e943c181ef059e) (w 0x7be22681dd0e62 0x5f40c58cc718bd 0x1d02299c9a709aa 0x13742ac855d067e)))) (q (q (q (w 0x6540c687a90a66 0x143c28481cb0432 0x1d743a387310f06 0x14ca2efc5f10fea) (w 0x339429387a909ba 0x1d1c2f9866d0bbe 0x11e407d8ab88bbf 0x20343d3c891114e)) (q (w 0xb8c3b886fb01e6 0x177c179886f059e 0x158429345df9002 0x170c299496f8ab2) (w 0x25bc26e84df0f52 0x1dc437d80f30f4e 0xbcc43782cf05c6 0x177c2f686670cfe))) (q (q (w 0x11343a387ab03de 0x1e943c1839083df 0x19a437d453383ba 0x14cc2efc2cf05c6) (w 0x7744898cd90ee2 0x99c5d345338a22 0xde42ff84691132 0x1dc437d8ced0aca)) (q (w 0xb5c17182e102f6 0x21dc273839105be 0x14cc33386910a4e 0x77439887a50f06) (w 0x7bc288844d0e8e 0x5f40f585aa8a67 0x339426e87a9134e 0x1bec33486670a4e)))))) (q (q (q (q (q (w 0xe443b882cf05c6 0x1cc43d2878303a2 0x13c4226874703ba 0x7be29981ef0a22) (w 0x132a226c0f11191 0x29c2299c4df032a 0x19a61338aff00f6 0x159c2ac83dd1459)) (q (w 0x23043fa8b331193 0x94417985ef0be2 0x1ebc632852f0a62 0x7743988783094a) (w 0x27844484a7b85ae 0xc641c9879316f2 0x2c363d48ab994aa 0x1f8c0ee880d14f6))) (q (q (w 0x6943344a7b9236 0x132c0c586689823 0x77460887a909be 0x1eac53d87710fc6) (w 0x31945c746698e8e 0x12945864a7b8f5e 0x7744068a7b161b 0x1d7448d87e303de)) (q (w 0x304607d86fa971f 0x23043fa88c90ad1 0xb3c17985ef0be2 0x14c4125824f058e) (w 0x1e0c3d78c650a5e 0x1e9a464c1dd0e62 0xb3c17186fb01e6 0x203458688c88f4f)))) (q (q (q (w 0x79c48d87e303ba 0x1d740f78b8f0ee2 0x1eac0f787470cd2 0x1e4c1d383088cd3) (w 0x1e8c1de88250c42 0x1454233844507ba 0x17bc46085670ad2 0xbcc1d987a50f06)) (q (w 0x7743d78c650a5e 0xc2616b880d1236 0x16a42ab83df0ad1 0x145419d83930e82) (w 0x23043fa866d19ca 0x1e0c2f785f10be6 0xbcc26f87310f4a 0x29542658011031e))) (q (q (w 0xcee25287a909be 0x1f8c0ee82d70612 0xf7430e4309901a 0x147c2b28379088a) (w 0x23043fa855909ce 0x14bc17985ef0be2 0x1e943c187af18ca 0xcec3b887a703ba)) (q (w 0x203418487710f4e 0xc2648d87e303ba 0xcee1718c11174d 0x1eac334830903dd) (w 0xe442ef87708613 0x1cc43d2878303a2 0x746184851103ba 0x2042184c3d512c1))))) (q (q (q (q (w 0x207a1c9c1a500a6 0xda445343bd805e 0x17b443743dd9492 0x28922efc1d1088b) (w 0x147c212849908ce 0x15642ad87a7028a 0x129463282f305f2 0x74433f85ed03de)) (q (w 0x147e3d585df0ee2 0x2fb22efc8bb0995 0x137c33f896f03a2 0x147c3d481d10cce) (w 0x72c4488c3c8a3f 0x77413488470676 0x17ce16b8771059e 0xec407d83570f45))) (q (q (w 0x18c40e583750596 0x187628881dd09f6 0x22440958ae90675 0x198c32e88331446) (w 0x1dc416781510c3a 0x1c5c17186fb05ae 0x186c2f9875d05f2 0x1dc437d85a301e6)) (q (w 0xb7c16b82e305c2 0x13a41c884e7059e 0x1e943c185110a4e 0x199c2f681dd0e62) (w 0x7bc27884ab03a2 0x148441141d18a3e 0x1d7453d85511236 0x7be63287af03ba)))) (q (q (q (w 0x15642878be30cfd 0x2ddc3d484df17ce 0x8ec3a38c6503de 0x15621c8c2d703a2) (w 0x147e44e87f50cb6 0x1c5c2a8c04f027d 0x49e0a280df024e 0x14f42bb824b0c5d)) (q (w 0x222c2ac85450a9e 0x143c56045a38fea 0x196c0938567057e 0x17c42f1869705ea) (w 0x1cc43d2851f0b46 0x12fc3b882d70e8e 0x196c2b345e38eba 0xbd22f9ca231182))) (q (q (w 0x25462e87170256 0x1a6c2fb88330522 0x62c2f9865b0ace 0x178c26e852109aa) (w 0x90411f8b770eba 0x90c35e823b0e8e 0x1dc41c882d703a2 0x29540cd84ca8257)) (q (w 0x49c15f419b89be 0x17dc2c481cb05ea 0x1564287868b0a12 0x137c28f8cf917ce) (w 0x1d1c1c8812b0f52 0x74412186bd0476 0x4ae3b882d70f56 0xafc52480eb0f45))))))) (q (q (q (q (q (q (w 0x15b464d858908ce 0x14c0278717114e 0x8ac3d781cb0a0a 0xe460d284a5044e) (w 0x15642d7854f0b41 0x227440d87f50336 0x33f228fc4df1472 0x19542fb858904ae)) (q (w 0x8bc2bb85ad0336 0x147c12186bd0e8e 0x74411f823b0482 0x66e3d2873103ba) (w 0x49c0c58cb3057d 0x16243f182f50996 0x1564345867f0bee 0x1e9428f819b0a9e))) (q (q (w 0x8fc11781dd0e62 0x1af411d87470482 0x137c16b81d10486 0xe443d484a90a52) (w 0x8ec3a3822f0516 0x1eac0e882430d7a 0x66e095877105ae 0x2cd453183790c09)) (q (w 0x15742a7854d067a 0x23043fa8a550ab2 0x288c44e881b0bee 0x137c16b8a390ada) (w 0x17b43f18ab88723 0x2dfc3c9451f83ba 0x2954265831d0316 0x7422f1c4df03ba)))) (q (q (q (w 0x13c45345238a46 0xc94115838d0be7 0x132c2f1818b0332 0xc9626f81dd14aa) (w 0x19fc2b58cf712a9 0xc9432687e31182 0x147c17a81450a46 0x8bc2a78b350c16)) (q (w 0x90c35e823b0e8e 0x1ea41c8875d05ae 0x4ac3d581ef094a 0x7740e887710336) (w 0x147e3c187a50e62 0xc941268b350c15 0x17dc2c487e319fa 0x147c2ac868b0cfe))) (q (q (w 0x12943d484df0722 0x4ac0cd875d03de 0x1cc43d287830ee2 0x8ec3a3822f03ba) (w 0x1eac0e882430d7a 0x1fd453685668257 0x3194511889d1182 0x137c2ef419b894a)) (q (w 0x13c453819b0f52 0x8a4167818b00a6 0x33ac0f385ab044e 0x1d1c11781dd0256) (w 0x74412186bd0476 0x14c198412b8f56 0x66e1158ae309b6 0x209c2b38ca719fd))))) (q (q (q (q (w 0xb5c67d87af18ca 0x1d1c11781dd0a22 0x74412186bd0476 0x1ea4192c12b09be) (w 0x74411d874716ee 0x147e2888be68723 0x147c16f89191119 0x77439887a519da)) (q (w 0x1dc4120823b047e 0x2ddc3d484df0722 0x744095823b0e8e 0x139c1bb86108723) (w 0x18c42b588750ace 0x227433088c10b46 0xb5c2888a391446 0x148e02985f28a3f))) (q (q (w 0x179433181271549 0x148c11481cb09f6 0x144416b81ef0a3e 0x77439887a50f06) (w 0x1d1c120823f045e 0x74412186bd0476 0xc9409583910eba 0xb7c2a78566824f)) (q (w 0x288c33088c1111a 0x159a0f7c5111472 0x31742a388910676 0xa442e5809504b2) (w 0x20cc34885a5051a 0x198c489826f04c2 0x72c0f084fb1186 0x14440f785230452)))) (q (q (q (w 0x8fc0ee87310f4a 0xe443ae812b0482 0x6840c581270ee2 0x8bc12186bd0336) (w 0x66e0e8823b0e8e 0x15640e585710cfd 0x33ec2918c650452 0x1cc43d2851103de)) (q (w 0x90411f822f03ba 0x90c35e823b0e8e 0x137c093812b03a2 0x1e4a093c19b0f52) (w 0xf8c3f88605074e 0x159c1a88377166a 0x230431888750ad6 0x1e0c51c8a230cc2))) (q (q (w 0x1d1c0ee87310f4a 0x74412186bd0476 0x66e16b812b0a22 0x179445380df13a9) (w 0x8a426881cb0742 0xb5c0cd85230456 0x1d1c11781dd0a22 0x74412186bd0476)) (q (w 0x4ac2788127094e 0x229c0b388528337 0x148c11584d10742 0x77439887a503de) (w 0x1d1c120823f045e 0x74412186bd0476 0x4ac2788127094e 0x198427d41278336)))))) (q (q (q (q (q (w 0x66e26883a08257 0x2bfa093c1270f59 0xb320e8c1a50162 0xf5429f41dd84ce) (w 0xc96073856e83df 0x30f219dc0e10df5 0x24ac2b343918a22 0x229c1b488908a3f)) (q (w 0x15c602a89528a47 0x168e46088e1152d 0x2c922d2c02f0455 0xeac3c945cb88ee) (w 0x178e04e856e8bbf 0x15da2f2c0171609 0xda410045f38b5a 0x184611d886e8c17))) (q (q (w 0xa4a30ec7f51289 0x15da310c21f025a 0xb6c0c9818d064a 0xb0415d82d90c42) (w 0x15b42c488330b8e 0x18860ea896c864b 0x14c2317c4a3099d 0x191c0bd849f0a92)) (q (w 0x11401f857a8cb7 0x1cc665c87168cd3 0x2fda3a3cbef053d 0xd5c53a47a7894a) (w 0x21d60ea82ba9047 0x14d2446c1cb11e9 0x197427f48bb893a 0x2be2464c49d1446)))) (q (q (q (w 0x9ac58549198476 0x25160cf8be49257 0xafa1dec3bd09f9 0x25360ea8867129a) (w 0x1c224b6c2a51111 0x173412c4a6d8a8e 0xb340fe82ee8b9b 0x16440774a7b8592)) (q (w 0xc0420940ef8aea 0x8ac1e1459185fa 0x8bc017818b042a 0x17360ba85cc952f) (w 0x165e05085970c01 0x253a552c2e30df1 0x11c0774ab98642 0x9141144ac18082))) (q (q (w 0x2cfc3874ae983c2 0x32e404d86ce9617 0x12c0994b0d87ee 0x1faa5bfc099167f) (w 0x65445e4b8f8476 0x2e9e48487ca917b 0x8e611c803d0ce5 0x1ee25f1c2e30e0d)) (q (w 0x1e325f6c70701c6 0x3046180878513e6 0x10e02480430add 0x2f92024c24b0bc1) (w 0x84c430456f8346 0x201c57c8a530b0e 0x1d7a109c0eb05ae 0x2f8a61dc7a30142))))) (q (q (q (q (w 0x1d5a61ec2f51092 0x9c08b4c9981d6 0x2c0e1538b02994f 0xa4a659c23b151d) (w 0x94c2f042938fd2 0x11541dc84528fd3 0x24ce499828c8773 0x133a626c1951899)) (q (w 0xb945eb44cf8642 0x14443cf4cc785ce 0xeec29a4ce38f3a 0x1e1440b4ce584a6) (w 0x45a40bc7b10e66 0x1a72673c2e90412 0x6ec06d4ce9894a 0x33c61db893e99db))) (q (q (w 0xd6e074835b08ad 0x30b2679c1fb0311 0x31f43e94cf9832a 0x31f43be4cfb8f9a) (w 0x38448b4cfd8ef2 0x1df40ea87d2922f 0x1dbc025871099ff 0xcee19d87709a07)) (q (w 0x622623c49d188d 0xc843e74d058f8e 0x34263d981889a0f 0x12a2685cce30ad5) (w 0x1344211456f8ade 0x343e5aa84209a1b 0x343a688c9ef0fad 0x2d42687c32f179a)))) (q (q (q (w 0x12fc1978bcd16aa 0x343e25f8d0e96a3 0x1b2c35b8511188d 0x134a623c6c70d92) (w 0xcbc2104d138972 0x345e26f880e9a2b 0x35a12ec0a704b9 0x31a60578c6900ee)) (q (w 0x28920d4c1a917c9 0x1c040c44be58a22 0x346e4bd87b89a33 0x121268ec0ff14f1) (w 0x834668448586fe 0x10c61728430841b 0x2c320aec15d0899 0x12241ad4b0d8516))) (q (q (w 0x1fbe03e87ee86b7 0x314a661c48b1985 0x5cc0ed4c5384fe 0x2c4e0bb8b1283b7) (w 0x2dfa545c26d1515 0x5446694b7f8916 0x26c60ba89b099a3 0x31b2450c48f1141)) (q (w 0x121c6564c6d82fe 0x334e252853a995b 0x2c4a620c4871881 0x121c1dc4b13896a) (w 0x1eb463c89a08773 0x7ec0f54d1f8dd2 0x327e64f871e9a43 0x1ab21a3c3470ee1)))))))) (q (q (q (q (q (q (q (w 0x524367414d829a 0x1c8c0a387068293 0x5240a3814c9a47 0x2d6419087b4828f) (w 0x308c355414d8822 0x16462c887829a4b 0x1b9a5c2c0e51709 0x200a693c7ab0856)) (q (w 0x23523fccc330ff2 0x151c63048d5833e 0x1600282549a53 0x95640789ef18c1) (w 0x31863d4842b0dc9 0x15ac2b3846d14d9 0x3442695c5670a26 0x348c374425584aa))) (q (q (w 0x132c00885a89a23 0x156426f8cbc8023 0xeba2d4cd0518ea 0x2d4468743af875a) (w 0xb7407082bc96a3 0x1c642368b849a47 0x1c8c38887210dda 0x2b7e56f8316970b)) (q (w 0x1c243bf89170fa9 0x34b62368794922f 0x52437681530d5d 0x72c15d4147828e) (w 0x54e04485a68293 0x622697c26714bd 0x9ac52f4d3183c2 0x234e05a88d294bf)))) (q (q (q (w 0x26ea699c23b0431 0x29e24c3c269130e 0x20741d04d3582be 0x99c05a89aa9a6f) (w 0x58e0b188ca9a73 0x34ee39c878d139d 0x1dfa505c04f1415 0x151c69ec2f505ae)) (q (w 0x350604282a29a7f 0xbda6a1c66508c1 0x2d457f45bd8b7a 0x351e0b481149a8b) (w 0xe7c1a8884d11c5 0x2bfc0cf81889a93 0x27a4509807f097a 0x62c24d88289a97))) (q (q (w 0x14fc15185430a8a 0x5c035482989be 0x353e13589aa9a9b 0xab26a8c3210f41) (w 0x5dc29a42ad8d1a 0xeec45d468d82ea 0x10446a887d09177 0x12c4334d5196b2)) (q (w 0x17b469f85649aa7 0x2145334d3f8d22 0x14fc1f8887094cf 0x150a6aac26b153a) (w 0x34726abc0810106 0x12746334d59828a 0x35764f084aa9ab7 0x1eaa6afc033024d))))) (q (q (q (q (w 0x1e523d5c721091a 0x32de65b8719091e 0xfe61fc83ff0b01 0xffe38e848f0f31) (w 0x160638f848f0f35 0x1e7a6b0c14f0db5 0x12626b1c723091e 0x6fc6984d65828a)) (q (w 0x1b6a6b3c22b045a 0x2d7a6b4c6cf091e 0x1c943768d6b85c6 0x1ed4244871e9adb) (w 0x1c7424487b29adf 0x1ed4243879a9ae3 0x1ee4243879e9ae7 0x35de24386be9aeb))) (q (q (w 0x144e60d84870a25 0x24aa6bcc2d710e9 0x1ec5514d7b894e 0x20a2551cd7b06d2) (w 0x1c8c38f826b07aa 0x353c02a8127091a 0x20a65518d7b12a6 0x3fc53c849508c1)) (q (w 0x20a641488a707aa 0x129c53789951451 0x20a41e789091256 0x1ee424487229053) (w 0x1d24244870c9547 0x353e20b839a8e1b 0x19fc6bdc96f05e5 0x19543f185f70cce)))) (q (q (q (w 0x20a405a8d5e9afb 0x126c18c88149aff 0x150c21184250a8a 0x9ac1e98a290a7e) (w 0x357c6bf8aa31ade 0x10cc4384d7f9052 0x28a454e853f1b03 0x357c54ec26b07a6)) (q (w 0x1c8a414cd7f1052 0x35fe38f8725122a 0x1ea63d4848d0e3d 0x360e3d6848d0e45) (w 0x19fc202891b1781 0x151c1fc8803102a 0x123426f8725120e 0x1ea44148127080b))) (q (q (w 0x12a458e87ab1b06 0x361645388911052 0x25f2202c4050f55 0x29721e3c97f078e) (w 0x2f042ab83190766 0x1f8c48d87f514aa 0x137c24e86910d2e 0x1f2c48a87c292fb)) (q (w 0xd8c1e387bf0f8e 0x124c5244a5d86a2 0x234c5cc842514ba 0x361441480b507a2) (w 0x35fc24487ba94bb 0x2f065518d6f122a 0x295443c849d0d95 0x90c3f189130e1a)))))) (q (q (q (q (q (w 0xc6433f822f0476 0xd441cd895510fa 0x32dc6b784251782 0x30726bfcaa30a22) (w 0xbe42ac822f10f2 0x17dc32e867f0ff6 0x133432a864d0fc6 0x26ac18c81450316)) (q (w 0x338456384990546 0x2d441485111afe 0x2a8c26f8cb71b0a 0x1224390464d9ade) (w 0x51c69f4d7f8f6e 0x133416680d50fc6 0x62c0cf82250032 0xa8c04180790fe2))) (q (q (w 0x338420f83191356 0x1254249839b073e 0x1934233848106fe 0x25fc6b7882909be) (w 0x36146b880b5078e 0x2a8c6bf8511196e 0x2a445cc464d94ba 0x12a405a83d114de)) (q (w 0x25fe3268d851052 0x90c6b684890d7d 0x125c08b887b028e 0x20403b84250872) (w 0x8946a082a3083e 0x137c422870d16ca 0xbc2878389070a 0x103c1cf85070396)))) (q (q (q (w 0x35c405a83c706ca 0x25fc6b78cb71546 0x361441484a90c9a 0x19364be8ae08713) (w 0x1f1c3e587c318e6 0x25f42b248458f7e 0x25fe28887cb18e6 0x1e7252ec48f0f41)) (q (w 0x1c9269fc721091e 0x151c3264a5d94ba 0x361621b8b2a8c9b 0x361e3dd84890e49) (w 0x245440acb171029 0x1f2c3e18c73093a 0x2ade07f8ab6922b 0x1b6a1c0c3811491))) (q (q (w 0x122c36d4b1786ba 0x3fc5d28d429b13 0x125468e4d438712 0x350e6a183891b17) (w 0x2c5e2458b170f35 0x59c4e282430bbe 0xe2468e814502ca 0x2e6a2efcd431392)) (q (w 0xe246a185df016e 0x26aa6a1cd5f0bbf 0x2dc5d2898519c2 0x125c0cf8bf29b1b) (w 0x20420f89ab0546 0xe2405b8d8d0106 0x204c2ac4bf39a86 0x108428984df0632))))) (q (q (q (q (w 0x29e40c589bd092e 0x2e6404280830546 0x26f46b98d75016e 0x20a41c485df17e6) (w 0x1e846b586f88713 0x5140b081270916 0x10ac09345df914e 0x5940938d890bbe)) (q (w 0x2d45cd45df914e 0xb5c247876e9027 0x20a652e8b5f1ada 0x1be43b7846d16b9) (w 0xb744b34a798f2a 0x123419d87710df6 0xb7428f84fc8677 0x1c9437681d50a8e))) (q (q (w 0x2d5219dc33b0e22 0xf5418b84ab0656 0x694475451f87ca 0x20416b82a312ce) (w 0x118438880df00f6 0x1eac1a8838912c2 0x259e4488a490a46 0x1a14476816d0675)) (q (w 0x12645bb832b11d6 0xf2c28f84ab062e 0x1eac288896707aa 0x29241a8852306c6) (w 0x23bc4488127091a 0xcee6c18389114e 0x62c28fc23b0439 0x2ddc57185c711d6)))) (q (q (q (w 0x24b42b5849b0d36 0x49c24686ed05c6 0x1eac1a8802f0a22 0xcac4f0839b0742) (w 0x11dc23a8479062e 0x22446c1833b08ce 0xcee1c488a711de 0x1b4a291cd1316a9)) (q (w 0x20043fa821d12ea 0xbe426e85ed0be2 0x12ac15184d30316 0xf54042802f0732) (w 0x5940b3897306d2 0x292442f8143028a 0x2c407f8d1d174a 0x362c1c4833b024e))) (q (q (w 0x2a7a475cd5f0676 0x17e4323860f0942 0x23046858471075e 0x17bc273854d1226) (w 0x2d7c43d88ab0bda 0x10ac17182430ff6 0x59c36d86f9138a 0x110c0a2816502c2)) (q (w 0x1e043cb89c9137a 0x21ee2458ce31386 0x24aa4b3cd1d1379 0xb8c5af87a1094a) (w 0x21ec36d86f90856 0x259c0a2816502c2 0x122c4de8389097e 0xcee475833b024e))))))) (q (q (q (q (q (q (w 0x12ac475c0b514fd 0x10dc4ca8b15105e 0x12fc5e6832f0c1a 0x25824b3c33b0712) (w 0x12ac417497587a2 0x29fe1e789c3882a 0x2a7e3b7848f0e21 0x2d5619d849711a5)) (q (w 0x20a4124801b028d 0x20e44cb81a3034a 0x3e461c829f0546 0x117c1c180b50102) (w 0x265453f897508c2 0x12642128439086e 0xffc19d838916aa 0x2bbc4ca414792ce))) (q (q (w 0xcec0a38b550932 0x149a0a3c96707fe 0x137433688298476 0x2ddc269869911e2) (w 0x34fc255851115c2 0x1a6652e8d630712 0xb7c37786f71459 0x15942b4842d05c6)) (q (w 0x19fc348855b0ab2 0x284424d852f1236 0x11646b485470d32 0x106c0578a5d0766) (w 0xc5c19684210fb2 0x11dc23a8479132a 0xffc6b1814708ce 0x51e4b3833b0712)))) (q (q (q (w 0x3fc05b898511a5 0x1afa0a3c1470676 0x1d2234cc4870756 0x1aea3a2c745090e) (w 0x338c53c48d39aee 0x21ac60682a291e3 0x107c05b808319c2 0x2dc1c48167092e)) (q (w 0xcec4b38147196e 0x1d240ea887294f3 0x23c424387b70ee6 0x6944f581e9081e) (w 0x2ecc46084230316 0x1a0404180f107ea 0x10e44ca855b132e 0x2bcc24c813d084a))) (q (q (w 0x26bc6ba851314f2 0xcec1c48cb7016e 0xcec54e8967028e 0xe264b38147196e) (w 0x107c439c0830279 0x2dc1c48493092a 0x259c19d8147196e 0x1be424386fc828f)) (q (w 0x1dc424687108677 0x1c3c247875a8713 0x25c376448f828e 0x2a7c07c8ca905ba) (w 0x10dc53f89e512ea 0x1a2c41983ff132a 0x156c34088c10ace 0x123c45384391ad2))))) (q (q (q (q (w 0x358c69f8511084a 0x62c26b47718a8e 0x24842b348f189ba 0x2a7c4ba88a69243) (w 0x248453cc2d712cf 0x151c3b88499028a 0x1dc66b18d3f0a22 0x160426f8a7917cd)) (q (w 0x358c69f85110ee2 0x30623b8ca5d0a8e 0x156c537867f0766 0x19d253cc425132a) (w 0x17b420f891b0766 0x5145a682f5012a 0x94c16b8a790932 0x24742974a798a8e))) (q (q (w 0x1dc453c8966923b 0x123c52e83ff114e 0x259e2fb886e8ee3 0x265253cc993114d) (w 0x2f843874a7f86c6 0x1f1a54ec147091a 0x109453f87bf122a 0x117a577c4ab16a2)) (q (w 0x1dc45778af39686 0x278420a882495df 0x264a577c77115de 0x1d72577caef07a2) (w 0x1d760a3870f091a 0x1c925a1c48d0e49 0x49c1c4848d153a 0xc5c1f28960953b)))) (q (q (q (w 0x2f8429183890656 0x123420287250e3e 0x1d7425581271b06 0x2bbc47787710b96) (w 0xb221c4caef07ba 0xf9616782e31916 0x109c2f88a2d1739 0xf9449088ab05ea)) (q (w 0x151c200824b049e 0x2a74389870b0e4a 0x49c0a28d83091a 0x2bbc3ae83890932) (w 0x31942a38b428713 0x1af424686ae87cb 0x1c3c244875e8803 0x20545e04405828e))) (q (q (w 0x12745518547196e 0x205a35ecd871ade 0x18c456e833d088e 0x1f8c48984c909ca) (w 0xb7c17085590cfe 0x19344be83df0ace 0x35bc26f849d0d7a 0x22445518b510a22)) (q (w 0x361c2a38405196e 0x111e25583891afe 0x183435ec3651329 0x1fec35b4771905a) (w 0x1fe42b382f1146e 0x141c286850f03ce 0x240c0ca870d16ca 0x17dc3f188c1132a)))))) (q (q (q (q (q (w 0x1a2c33f86810632 0x109435e88030736 0x32dc2028d711122 0x1dcc24487108a1b) (w 0xb3c16b8c7f0913 0x17dc42482f50e1a 0x12640a285590d16 0x35bc25484df0a1a)) (q (w 0x32dc4488aa30ee2 0x111c6c385471ae2 0x151452043898712 0x109432f87f50ab6) (w 0x111c3188d62888f 0xf3c230845f06a2 0x1a9424d89930712 0xf3c69f89f70622))) (q (q (w 0x29fc4c944478712 0xf3c22f8909088e 0x175427c44478712 0x134c0c5849b0522) (w 0xd2e1a5834517d6 0x13e4125863f0cc5 0x2d5c1f6849b0a7e 0xf54352445f8792)) (q (w 0xd2c2eac4a70a1b 0x2804586845f062e 0x1444524835106c6 0x229c1c481271b06) (w 0x111c3d5875d11de 0x10040b686ec8697 0x10060a287fb13f2 0x126c22fc6430a19)))) (q (q (q (w 0x10042f689130c62 0xe2424c8a4906a2 0xd2c093848d1b06 0x1cc21a5c4470f56) (w 0x265453c4401961a 0xf3c484882514de 0xd2c1ee834b0712 0xf4c04a8a088697)) (q (w 0x137426c818b0522 0x197c41987f50aba 0x126c318832f0cc6 0x20b4197852306a2) (w 0xf4c35243dd884a 0xf74286c4a7088f 0x101465b84331546 0xd2c4488d7f0712))) (q (q (w 0xf4c670854287bb 0x32dc1ee860d094e 0xf761a583891122 0x1f8c52a849b0d49) (w 0xc6420a89550cfe 0x1af4416839b1ade 0x2a8c1c484250866 0x224465b8d7107ba)) (q (w 0x28cc2a1463f8696 0x137c20f807d17d2 0xe2431f860d1ade 0xe6c18c88911546) (w 0xe241e9834b196e 0x1c32321c34b1122 0xe64282858516e2 0x25420d85430632))))) (q (q (q (q (w 0xd941e383d319c2 0x18346b784df0c86 0x35c40a38aa30c7e 0xf741c48891080a) (w 0x15621a5c34b196e 0x20cc3fa829111e2 0x2b8404a869b0d2e 0x119c1968d630842)) (q (w 0x151c69f848f0696 0xe2432685808713 0x119c2558d3f1ac6 0x11dc18b899514ba) (w 0xe261ff834b08ea 0x1a4454f89471665 0x252c48d824b04a6 0x254508849b0a5e))) (q (q (w 0x10841d9845908b6 0x265424784670836 0xd2c2a3847707fe 0x2a7c538889e87bb) (w 0x20cc04a8ca90b0a 0x1174345898f00fa 0x137c508855908b2 0xc6419685810952)) (q (w 0xe246b1854707ba 0xffc52e848f062e 0xe261a5847508ee 0x12a418b8a911089) (w 0x124c658860d0652 0xf7623a847708ce 0x1f0c2d4893915c1 0x6040c287c70f96)))) (q (q (q (w 0xf741c443ff830e 0x286c2ac43898696 0x1f8c419867f051e 0x137c24d84c90caa) (w 0xcb42c086a51ac6 0x265418b87d90632 0x263c04a8475091e 0xf3c484834b08ee)) (q (w 0x1c9c18b43dd8712 0xf741e78909132a 0xd2c23a84770712 0x1bec24686ec8713) (w 0xf761c4834b08f2 0x1eac34085111585 0x12a426f8b1d0ab2 0xf9445384670f52))) (q (q (w 0x12361c48d830696 0x134c28884dd1275 0xcac4f084ab0f56 0x119c1f28d83091a) (w 0x11dc4778317114e 0xf961c4834b08ea 0x24b2246c4930695 0x1164352849b05c6)) (q (w 0x119c195839b06a2 0x11dc4778317114e 0x14441f283dd08ea 0x17541a583891b06) (w 0xf941a584750f56 0x290423243dd8712 0x19fc2ac854507aa 0x1ea452a84df0fc6))))))))) (q (q (q (q (q (q (q (q (w 0x2784558849b0632 0x360c1ee83691522 0xf94453834b08ee 0x19346b743898712) (w 0x35fc2558aa316a2 0x224465b8d8708ce 0x28421eec3890696 0x12221f2c34b06fe)) (q (w 0x1c344198a711952 0x1ec2ac85850d16 0x106c04a831900fa 0xc5c4ca83e7131e) (w 0x35bc25484df07ca 0x35c42a384050ee2 0x36141ee8aa30696 0xe246c38891196e))) (q (q (w 0x129c351844687bb 0x32dc1a5848d0c1a 0xf961c4889107ba 0x1a8c35289991421) (w 0x15143438a54880b 0x338420d853f0632 0x35bc26f848d07a6 0x2a8c202849b094a)) (q (w 0xf744488d710696 0x1d421a5c38907ca 0x22441ee834b086e 0x1c0a1a5c389196e) (w 0x22aa1c4c7d11ad6 0x5840a28c7917c6 0xeac60e43dd8696 0x144c52543e59836)))) (q (q (q (w 0x12260ca828c888f 0x12362b586991a59 0x153c24685111a75 0x2c9a247c2e30a9a) (w 0xf9445545818202 0x190e0ab86aa8c7f 0x111a326cbf90695 0x3c4546465f82aa)) (q (w 0x1a1e19d8663804e 0x17dc5d888d30cbe 0xd2c289855b0d16 0x265421c89b7084a) (w 0x2a6419d465f935e 0x156c27484e7091e 0x17c446087f50aba 0xd2c4698bb10bde))) (q (q (w 0x35d421c89b7084a 0xf4c5208984891f 0x55445585450166 0x26dc212834b05c6) (w 0x125c6ba865f0872 0x26bc4ca848f0d0e 0x123e1a584970c9a 0x19361a5849711bd)) (q (w 0x111c56784150ff9 0x35cc4d78433084a 0x1fd42ae895509ba 0x10940aa89f90be2) (w 0x2b3a343c439136e 0x10944aa8d7307a6 0x234a34bc9af0866 0x1a2c2fb8bb10cc6))))) (q (q (q (q (w 0x197c343833b0d2e 0x26dc4ca84971aea 0xd2c247864d135e 0x121c3db448f8872) (w 0x35d46718511090f 0x121e243879c8c9b 0x18fa247c493091d 0xd2c0b3814505c6)) (q (w 0x285c166463f87ba 0x2f2c07f824b0efa 0x8e40d88753051a 0x2b5424e84f309d6) (w 0x23142ff85d70cae 0x2ccc2ac892106fa 0x1f143e986c918f2 0xd2c3eb879f0f1e))) (q (q (w 0x1f520d8c44307ee 0x175c288849f15aa 0x137c46289210b66 0x1562279c4b10aaa) (w 0x1e3427943e587ca 0x155449085110a2a 0x23043fa81b107ca 0x17bc2f885d31236)) (q (w 0xfdc4fc82e30bda 0x18fc216842f0886 0x6c61a58167028a 0xb8c1f2c5471241) (w 0x1ba437584f38a22 0x5940a281b10dce 0x4dc23041b18696 0x6c41e789d9026f)))) (q (q (q (w 0xbec0b081671852 0x123c1a581470932 0x2af422d813c8363 0x5140aa86e3015a) (w 0x32041718c731246 0xc5c25b84bd0e02 0x119c23b847508f2 0x6c6247834b0362)) (q (w 0xf441a58137083d 0x123c22dc499026f 0x18fe0a288de8baf 0x1c0463982e31246) (w 0x296a32bc3170696 0x195c1e78909159e 0x119c23b847508f2 0x6c624781b10bae))) (q (q (w 0x1eec4e7824f02a5 0x11b427487850e66 0x15a42ac842d085e 0x23041718513088e) (w 0x27e42f887f50bde 0x2d2a0a9c147136a 0x154c2d38447894a 0x137c13780891ae6)) (q (w 0x1e143998559145a 0x226236846f0abe 0x13940c58bfd1ae5 0x4c25184ef036a) (w 0xebc4e78647035a 0x1cbc516855d085e 0x90c0a389b50f02 0x35d428884b30fea)))))) (q (q (q (q (q (w 0x153c2a685290c9a 0x35ca1d7cd750756 0x22426f831119d2 0x54c1d785690ab2) (w 0x1fd4246850f0c9a 0x17bc2f887e31182 0x234c17189f90bda 0x59c6ba833b136e)) (q (w 0x12640a2816102ca 0x2260d8848f0696 0x234c14d80ad1415 0x5540ab823b136e) (w 0x1a6c2fb89f905e6 0x54e1a582e312f6 0x8ec0568a0b0e89 0x55c17989b711a6))) (q (q (w 0x1a6c49185f702aa 0x35d40a9897b0a26 0xb8c233834b090e 0x26bc0448b050676) (w 0xf4c52d41538362 0x123c20284a5075f 0x54c0d889af0112 0x2b44398abc82a7)) (q (w 0x5140aa89b708df 0xb8c0a985131246 0x2242338b050676 0xd2c24781b1135e) (w 0xc441e489f68113 0x6c6121835c82a7 0x59c43d86db138a 0x27241a5814502ca)))) (q (q (q (w 0xd2c5fc835d8916 0x121e0448127137a 0x257c58b8545088d 0x26c21582431156) (w 0x1be436d89c505c6 0x5140b0816502ce 0x1b6a223c48b0696 0x2adc18b448f8856)) (q (w 0x26742438af10b4f 0xd2c04489bf137a 0x121e44786c48113 0x175e0aa81590d59) (w 0x12263b484890f9d 0x31e43ea888f0f75 0x195e5368547183a 0x1c0c28884df1275))) (q (q (w 0x248c1718be30e0a 0x3f40d5465f8cae 0x1545bc841711b2 0x1c0a0d5c34b028e) (w 0x2a0a243c7b5090e 0x1a1e1a586638166 0x11b432f4697892e 0x1a6e38387b90cbf)) (q (w 0xb8c2fb87fb0d59 0x195c2ac8be70d16 0x1a6c24384df0a22 0x1c1432f87b6890f) (w 0x183434b8487890e 0x5140b08167092e 0x261232bc34b0112 0x197e1a580b316a6))))) (q (q (q (q (w 0x22434384330a1a 0x11be237834a8a1b 0xe7a34bc5d7090d 0x1a6e1a5813f090a) (w 0xfac34d80510d2d 0xd2c24c8b0508de 0x12ac0448b510cae 0x190c366446f8a1a)) (q (w 0x121e34b84870c87 0x156c2ae8d2918f1 0x1b240ac86e88d2f 0x1b9c43e86e48e1b) (w 0x1b1462386b28e4f 0x3cc38687271762 0x121c17c82f3059e 0x502243c34b12e6))) (q (q (w 0x121a359c34b17a6 0x1a2c33f85f71226 0x1442558b510d2e 0x109421c81ab0d66) (w 0x14342558b5108de 0x6ae32b834b0112 0x11be34384151211 0x11bc4228cf71229)) (q (w 0x2f343e38b451462 0x22432b81ab0626 0x307449286ac8357 0x27f42b1802c88df) (w 0x59c02883a1082e 0xf1a20bc4390696 0x26441b283c78166 0xf943aa44878696)))) (q (q (q (w 0x5141648bdd059e 0x126467080fd12e6 0x284401780510a1e 0xd941cf85070402) (w 0xf9630684a90696 0x121c1f283c70695 0x25cc55543c78d0e 0x59c38087b30f96)) (q (w 0x5140b083c711b2 0x2cc20f8083027a 0x23ea1f2c34b0d0e 0x171c179821d032a) (w 0x1a2c2ad44878bee 0x20429f8545090e 0xd2c14d8bb301e2 0x2ecc100448792e6))) (q (q (w 0x261420a84870952 0x353c1cd802f00a2 0x109435e86b31322 0x6ac1f2865f092e) (w 0x51c1a582fb0112 0x1a2c2fb8bb0890f 0x1f1c20b89550d86 0x61418986e3179a)) (q (w 0xf942128439090e 0x116a0d5c0890356 0x2b5a1f2c1ab133a 0x31cc33f83df093a) (w 0x16a44bf89150f96 0x2a44640899f163e 0xc4c25c8bcd0f8e 0x12dc0c084bd030a))))))) (q (q (q (q (q (q (w 0x110c24885d1030e 0xd2c09083f7071a 0xf9453f8af2882f 0x2240d58417133a) (w 0x4c0c881b48357 0xd2c09c84628027 0x6d61ea885e8273 0xd2c4ce85cb0b4d)) (q (w 0x6ac09380330112 0x105e03f846087cb 0x3fc02a88d91346 0x2241a58147134e) (w 0x12dc0d581270066 0x116e1f284b90302 0x119c22c890907fd 0x121e0da834a87ff))) (q (q (w 0x31cc48a849d07f1 0x137c1ff84870f96 0x1f0c22d87bf147e 0x12dc18987c71522) (w 0x6ac093803307ca 0x10dc54040898112 0x1d020d5c089137a 0x1cbc2ac848d0026)) (q (w 0x1a6446087f50f02 0xb8c12185ef0be2 0xcec4db88d313f2 0x5140b0816502ce) (w 0x137c0a389b50696 0xcee21b86868027 0x12a449d8a110c99 0x119c1b5833b0a26)))) (q (q (q (w 0x35cc26f80130932 0xce41858d750356 0x4e04489bd086e 0x10dc19483c71461) (w 0x224187830b024e 0x15a2009c0130066 0x4da019cbe318f2 0x22421b8013092a)) (q (w 0x4de009834b11be 0x27220d5c35d024d 0x51c09382fb088e 0x122c37c433b8696) (w 0xcec0d5435d8df6 0x6ae09b85df026e 0x1bc19dc2050059 0x28b42ae43c780d6))) (q (q (w 0x17c446087f50ad6 0x27e42a6854f0bde 0xf9621581551156 0xf941fccacb07d5) (w 0x272424587810e5e 0x11e41ae82e3024e 0x4dc0d5834b08ce 0x4c1a581b50026)) (q (w 0x1ebc24587a087cb 0x248c0aa83f887ff 0x119c23c835d05c6 0x151c0d580130696) (w 0x404569435d826e 0xbec2458be10ede 0xf941ff835d024e 0x6ac009834b028e))))) (q (q (q (q (w 0x6c438141ab826e 0x5141718be30df6 0xb8c356834b02c2 0xd761a5816702c2) (w 0xd2c00984950369 0xcac5bc8baa87cb 0x6ac044834b028e 0xf740d88c1c828f)) (q (w 0x10ac1ae88ab0712 0xd2c0b38161028a 0x1ba427986cc8363 0x5140d886e70dd6) (w 0x51c1a5816502c2 0x4e41b483e50956 0x6ac0098127092a 0x12243a94139826e))) (q (q (w 0x26842a28be88363 0x17c43fa8127027a 0x4dc1f585d705f2 0x11844b984790272) (w 0x4c5bc80ff07aa 0x22419583a100a2 0xd2a1aec1ab0696 0xe2609c80131596)) (q (w 0xc342ea435d86ba 0xd761ae80130112 0xd2c1ae836915f9 0x51a1aec1ab0026) (w 0x4c044832b1aba 0x11ba0a3c35d0356 0x14401985d71762 0x1a0434d85f71182)))) (q (q (q (w 0x12a434b8a910d16 0xd2c093842b028e 0x4dc0d580890616 0x11e4233835d0272) (w 0x2b4a019c3eb0026 0x4c1a5803301fe 0x1f62009c3890272 0x32bc3be40339776)) (q (w 0xe8a044c6f50ef6 0xc0c549413786de 0x51e2eb86428273 0x1aaa0d5cd1b0f6d) (w 0x4c52b434b8756 0x5440a586ac86bb 0x1d8c04b86e28713 0x4c07584528747))) (q (q (w 0x90c04b8aae87bb 0x5ac0b686d70d6e 0xd721f2c013028a 0x37c62043eb85ae) (w 0x1b7c0aa86fc87f3 0x1c640a586fc87ff 0x116e0a786cc888f 0x13f462082b712f5)) (q (w 0x203433086390d22 0x4c2888a39100e 0x121e16b81aa88df 0x122e3dc88230e45) (w 0x12600980491939 0x12941c286a30905 0x25c3f3448d95ce 0x3142248c0131996)))))) (q (q (q (q (q (w 0x4c57c44f3896e 0x144e1d989f28a1b 0x4c0ca85c3043d 0x169e16b8d0a8ac7) (w 0x11ba2d4c2d70091 0x90c363446f86ae 0x1c8c23787208ba3 0x288c46085a70cc6)) (q (w 0x2b7a2d3c01308ce 0x4c2c545d59212 0x169c07585a88b17 0xce453145a788ce) (w 0x1a8424345a9960a 0x169e00984670b4e 0x177e16e80e50091 0x17dc46085a90df1))) (q (q (w 0x119c2b68a230bbe 0x1e6439787810f2e 0x16a63cf801305ae 0x12407586630e45) (w 0xeba024c46705ae 0x169c1d7cc2f091a 0x2c1419c89ce8c87 0x19363df878b0e6e)) (q (w 0xc7432484a314a9 0x1f7c3ee8a630afe 0x119c4e3864d09be 0x153457385170966) (w 0x15ac2b4850f0a9e 0x17dc278852908ce 0x260c51188c10ada 0x2ac218ec013113a)))) (q (q (q (w 0x19360098acf157e 0x169c2d482d70639 0xa42024c6430092 0xe9c531431d8322) (w 0x15b451185f71182 0x1ccc3d8878508ce 0x1ee400982d70f2a 0x30c439140498092)) (q (w 0x116e0a5845a8b4f 0x1f4a024c4930091 0xd5c318448b8916 0x60425c89a68b53) (w 0x2a406a4643896e 0x55c35f46578116 0x1a0611d82f28cbf 0x1c7a343c4a517a9))) (q (q (w 0x32d415e469794aa 0x242428987c28d33 0x126c2d445138f32 0xecc34dc9130d4a) (w 0xb8c044858b0d22 0x1dbc3bd86f50efa 0x1b3c0aa86ec8113 0x32ec51146b388b6)) (q (w 0xb8c38283570a22 0xb3c2d581cb154a 0x224009835d17c6 0x1aca35ec4670092) (w 0x22424a86bd1766 0x342a393c4670092 0x32ba398c0130d42 0x52c39087230d42))))) (q (q (q (q (w 0x151433747458026 0x288c5f289f30cba 0x1be4382870706ae 0x277c35e80130e8a) (w 0x12423380890e4e 0xfc45c8898e8113 0x22418a831107ce 0xc561f38a2a8113)) (q (w 0x22624983af0111 0x1c6436f80ad0d3d 0x6aa1d7c14b02aa 0xb8c23381ab8d42) (w 0x19be00980890dfa 0x1a7e0098145171d 0xa6c34f83af171d 0x120c1c2837f11ae))) (q (q (w 0x19bc24683150f72 0x2243b986fd05c6 0x2260098c2f0092 0x1ad214dc04b0ac5) (w 0x34c218ac6c5032a 0x4c2e143af84c6 0xb2c1d782c8891b 0x170e05a82a2875f)) (q (w 0x1072337c26d0cf9 0x3dc587441d8766 0x15945078b128d3f 0x19b433086910b52) (w 0x114417086371126 0x4c28883570b16 0x120463885d48d43 0x1a841d985d588fe)))) (q (q (q (w 0x1ddc3b7877b0efa 0x194235ec4bf08ce 0xb3c51182c911c2 0x298a328c0130e62) (w 0x23042f684530fe6 0x1f4c511880d11c2 0x27cc3c687390f82 0x14e458283390ca2)) (q (w 0x4c1d98467096e 0x2b8c44588b68e4f 0x1944582889d0496 0x4c23387990eb6) (w 0x124c5408b048ca3 0x1f0c35087c68e8b 0x1752328c6510e8a 0x1942350c4b70e4e))) (q (q (w 0x1a941d984bf08ce 0x1a7a328c47f0d42 0x1a843288a130bd6 0x194602480890d7a) (w 0x19443d983d30ba9 0x27cc3bd45d58112 0x2b6c328c4670ede 0x129c35186a50766)) (q (w 0x1a7e02480890baa 0x15a439c87410fa5 0x27cc19c81ad0ad6 0x304458281891182) (w 0xb9c2898a230e62 0xecc23382cf05ca 0x4c25386a30d4a 0x1a941d986510d3e)))))))) (q (q (q (q (q (q (w 0x1242ea84a70d46 0xb3c0d545138112 0x1dcc56d801308ce 0x6ae04480490a26) (w 0x15846198b351919 0x33f43bc82750a9a 0x199c33f864d14c6 0x203447088c10bda)) (q (w 0x1dd439587771446 0xce4009877d0eda 0x119c23f8481160a 0x1dbc0d587770112) (w 0xb3c2d545138092 0x43457545d585ea 0x6ac0f3808915b6 0xe141bf88d68c9b))) (q (q (w 0x1a7e32685128ca3 0x129432186870809 0x1a8e26f896e8d43 0x1e7c3cd8a630476) (w 0x23043cb87810e5e 0x19fc33385ed1446 0xb1a35ec013101a 0x87c0e582cd021a)) (q (w 0x12240ca804b0496 0x4363e787690e46 0x54436280170cad 0x126c299871f19ba) (w 0x224659836b1422 0x4c44e89830356 0x1d943518a628913 0x12243ac87290ec2)))) (q (q (q (w 0x119c35e810d0476 0xce463884810a26 0x288c46083c3160a 0x203433f86670bda) (w 0x28e4451889d1116 0x2240d5869f0d42 0x31c424a86630026 0x12040d584f30112)) (q (w 0x31c4514410d8112 0x43413488cf0913 0x337a086c5130112 0x1da224ac3e707e2) (w 0x1c8a279c7cf032a 0xa6e3e787690536 0x65426f89b91139 0x1a1c3a487b90f6a))) (q (q (w 0x6ac0448b050c9a 0x1d7c02487730f66 0x1222024c013021a 0x43402480890f66) (w 0x4c4598b3e8093 0x1bb40ab86ae8113 0x6ae00989f0821b 0x432244cc3f0e41)) (q (w 0x2544599410d8712 0x92c43f4389857a 0x4ba289c1a50546 0x4c099412f8026) (w 0x102e009840a8267 0x4d2098c0130261 0x4c22a41358026 0x114e009845288ab))))) (q (q (q (q (w 0x1042228c01308a1 0x4c20944118026 0x1036009840c8827 0xe5a22bc01308ad) (w 0x4c44143978026 0x1936009880a8a67 0x23e22fac0130be9 0x4c4f746878026)) (q (w 0x1a860098a068d3f 0x293a351c0131469 0x4c40646bd8026 0x1cc600988188e4f) (w 0x15b23a0c013104d 0x4c44e456d8026 0x1d4e0098a228e93 0x28e23aec013100d))) (q (q (w 0x4c33c47718026 0xd7e009835e8cf3 0xe3a160c0130581 0x4c1e1438f8026) (w 0x1ea600989cc8787 0xa1a176c01305d9 0x4c55042878026 0x1f7600988208f57)) (q (w 0x326a3f3c0131449 0x4c2f047f38026 0x179e00985e68bc3 0x2a3a3fcc0131939) (w 0x4c1c847fb8026 0x188600986208723 0x1faa403c0131231 0x4c2d147eb8026)))) (q (q (q (w 0xc9600983248b47 0x2f22405c0131191 0x4c45e480d8026 0x205e0098a96902b) (w 0x334240cc01314a5 0x4c10948218026 0x208e0098cb28427 0x1fa2412c013171d)) (q (w 0x4c12a47e98026 0x209e0098d1684ab 0x532422c01317c9 0x4c407414d8026) (w 0x16460098590901f 0x3542156c0130559 0x4c404485f8026 0x4e0098b3e9013))) (q (q (w 0x1d7243dc0df08ad 0x8a41e1487d8c72 0x23f4072894c90ff 0x1042441c7090efe) (w 0x1004387488f948a 0xecc20944019972 0x224e11583c29123 0x4ca44ec8b50825)) (q (w 0x34041e1403b8076 0x2fdc0f184aa913f 0x25ea0f1c245044e 0x6fc4a248a788ce) (w 0x22d62fb82f89167 0x15ec0bd82d105e5 0x6340c981cd03a6 0x17dc2e3821d0436)))))) (q (q (q (q (w 0x22f62c3875c916f 0x44c03848c9826a 0x1c9c2fb8b1a91a7 0x1c2246bc2d70ada) (w 0x5440ab872502ba 0x2f145ae48ef8d96 0x23e64f1856c91e3 0x282c3aa88fb8476)) (q (w 0x113438482e3014a 0x50247ec14511de 0x1f406a490980f6 0xb3c07b808b0592) (w 0x17dc348877f14c6 0x5c2b6872711ae 0x1c2458284930672 0x1f2c47e87250296))) (q (q (w 0x51439e87910f92 0x23f63eb88ef08ce 0x1c22489c7270bd9 0xbcc16782e30236) (w 0x142c3ea49159226 0xbc3aa888303d2 0x2940a08a0b02c6 0x29240a587bb0e4a)) (q (w 0x9c01483830e12 0x1f2c50088fd028a 0x23f40a28499122a 0x4d43f2886e82c7) (w 0x9fc14f876b0142 0x3dc040877f05d2 0x46c08b820b01be 0x1ec08b48838116)))) (q (q (q (w 0x834017808b1106 0x15b416789e29107 0x1ac066811f122b 0x1c940a587091106) (w 0x58c10684390f5e 0x8360a288fd0932 0x34ac441c8c10ea5 0x834226870905c6)) (q (w 0x28040b183810a1e 0x51447e84990f96 0x8364198cc482c7 0x13643b5856d0316) (w 0x3444eb84ef1746 0x1b40388053002a 0x1c940a58709004e 0x209c3e8807b1416))) (w 0x10e4500843f0f5e 0x8bc0a28499084a 0x23f43eb823b0786 0x3b5c1630f96))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425616602537183590800769030),(7,10847144907794660253719),(8,487301631484064890391735115939970007236679),(9,10551893420373096783894),(13,60452784991338113027678348),(15,747805852612901954708832616486),(25,601708682971479263127449272524),(27,1711431637659377724),(29,10551893412126692392977),(33,14351922710003631538191),(36,1094496220117393614),(38,193138595101796550231355113478),(68,23878314290927109606203414),(71,990894734506721437),(85,824246703410593945),(108,1094503917570736158),(119,222849156487367541195838406662),(121,103366643671197),(134,86871888756769),(141,990895282853224588),(142,12685099164),(147,1753174),(149,1914089222441812010),(151,1288047087694594070),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,8634058125027982229646),(156,3911169165216524091398),(163,85772108693537),(164,1414224295265525810),(166,846820508149126327687409426454),(169,8966171583096624423118),(174,10671595673),(177,8928913262140654485537),(189,14905419600110310195234),(205,1040456322385240206),(206,10847144907794660253702),(212,1035929081647317160),(213,50583642456090),(216,11438017253681453203506),(218,133605428519071),(232,1040434330542137503),(237,247605539200129040543652315146),(238,102816619511962),(239,10994736881380184383498),(241,599232802376341099175820443793),(246,103366643851418),(247,134156727836850),(256,1058470170803519662),(262,1950106471098531871),(265,409860004838113311),(273,100067437764751),(284,2914855805465093472273),(298,16242229336),(299,34458075451054643992690728),(300,1378164162030895155),(301,8412557571359201657000),(302,101167352160409),(315,130870500135855655234215956),(318,1040455772025569327),(323,517972787932479526),(329,16624574905800796888285198),(333,69519949954314326900072490),(336,824254950418882710),(341,126458401571015),(342,3154378769),(352,32438948806682),(364,1414162722278776874),(373,34760011924705551143452694),(374,414381198463688733),(381,12215115830),(388,133605428519099),(394,8486322008206566809616),(398,1396172513025007638),(402,2028404386284037918960722901221407),(403,12027736546106405347334),(409,1035946675981107400),(413,112162065580173),(419,963872585039945786),(421,684626315781464088),(429,12765628834200420605963),(430,491552),(431,522465391034163225),(432,12175328519691929477130),(448,130306893635789),(452,4243165501108223623194),(455,17594266632214),(456,62129588420650),(457,70730683775565250262589585),(459,1504245711217672206),(462,113812741644303),(465,1031424380426772503),(471,73450656103665879947215002),(476,57491443542417847953778846112267059206),(478,13356375013869389955087),(479,1522279351986061395),(480,1522279352254496851),(481,1425454),(483,7526992243785515253896),(494,12765561280206010277919),(498,460562359671187540424050270239),(500,963870386016690230),(501,483360),(506,100616455323807),(508,12765845015779298992207),(511,981870490875019297),(512,963870386419859479),(514,8966176091094768132296),(515,11142315338119445266446),(517,1540279456911474758),(518,1540279456911474710),(519,129207784546474),(520,1540279456911376406),(521,1540278906820018198),(523,120960977158295),(526,972895727079022663),(536,12550840477),(546,27649335344),(547,981871590655082529),(549,238047958712342),(550,87971601817753),(552,1558296054712647754),(553,1558296054712647706),(554,1558296054712582170),(555,1558295504352788506),(557,85772107784223),(559,16309305563),(567,4169446096402129739835),(569,247616118703174372530829410332),(578,128657693171867),(579,14020579458185006104635),(580,8634058098081557733406),(581,856725237389422652494229135419),(582,303),(583,927825092095434830),(584,2213857004418918203417),(586,1094496219781619895),(591,194620672491619),(592,194621209362531),(593,194621209395299),(595,15705358563),(596,16242229475),(597,16242262243),(615,13208332681419566997542),(626,1612345298024587305),(629,13282160193960348811304),(630,15638249640),(631,15638003880),(633,1035927977369919527),(640,824246703410585742),(646,3959816224),(649,571983612963129055019895357466),(652,1058472370632253645),(653,15906717868),(654,15906472108),(655,1360149213027287054),(657,127008761389254),(665,2213825479221526577166),(680,788217906391629969),(681,16443408564),(689,463901001343385614),(694,432),(695,1089995916742942889),(696,1058466322848276639),(697,1769950939722104838),(698,1787965338231586822),(699,14315123789751604543522),(700,282280554242613596177798856738),(701,1823994135250550790),(702,1842008533760032774),(703,15089887040847405711394),(704,986391685037818015),(705,231459210584102),(706,3837386676579804241942),(707,3514655),(708,3547451),(709,34156102421726247030218812),(710,133605830852786),(711,3514649),(712,188030850195478),(713,3383583),(715,3209981194294905790490),(716,2744607),(717,1058472916629209118),(718,3547423),(719,3318049),(720,14499591230488700059682),(721,126039482614136231619428378),(722,96768768655375),(723,128653464543262),(724,13355951674954057736271),(725,12617998506),(726,3186983),(729,3187043),(730,3186987),(733,3350827),(734,2213825487468602114080),(737,118209782366374),(739,3547439),(740,3186995),(741,14698537165),(742,34456821090472030252384262),(743,3187015),(744,1053921485226065969),(745,3383607),(746,175934411194400),(747,85771570913305),(750,1094477526137757862),(751,1094425293093298205),(752,32989308665882),(753,117570471175457090184601610),(754,8412710679451136041097),(755,27808651491857247890653210),(756,71032878427068147458179243),(757,16443482301),(761,10884029392041627942946),(762,216190376380383246),(763,3547457),(764,14647165200672710262850),(765,222109000056931),(766,927843787484307514),(767,14942313105852063088706),(768,10551929453568162258970),(769,396364600662482975),(770,15052993570294320398402),(771,14942313108601580388418),(772,118761685926041),(773,8670987648569691291822),(774,127008090284239),(776,175929444229167),(778,3481935),(779,3514703),(782,28254740596),(783,27506272499040244306853919),(784,481918149437308975),(786,71032878431571747421151432),(788,3449175),(789,972878685320454280),(791,108211921663782136048042022),(792,1630365194696540234),(793,2842911),(794,3039579),(796,3514715),(798,1044962122311065775),(799,120410952949793),(800,229255959773244),(801,127008962429102),(802,175925820129309),(805,1630397080600928354),(806,17594266599438),(807,8523413685532976595112),(808,1058467422225785007),(809,2941275),(811,7969961801733878521992),(813,67133518563449852033142546417290903586),(814,3416427),(815,981863889644036125),(816,3481963),(817,133605160050847),(818,126457998663854),(820,14942159963120948469775),(821,14496825437),(822,3481969),(823,1094503364862263450),(824,1040455770481934478),(825,2213825487468602064910),(826,203417369329714),(827,3449203),(828,35063091961364546388115530),(830,1053945129088696474),(832,175929444237359),(833,128104850071694),(834,128657021952174),(835,3221487645),(836,517963990832963654),(838,203417369329699),(839,120960708771993),(841,15638143153),(842,16617195862012337906097615701350277143),(843,108207347069414087638695966),(844,94906506713487256108621874),(845,1022611922515631001093226061903),(846,8707921672962785788108),(847,942168),(848,10551803340134145040406),(849,3691397142),(850,133605831114962),(851,1089995918286594247),(852,968376736504078478),(857,86871888822305),(862,47832447205401),(878,963853886832238615),(902,83572548304929),(915,413),(920,950360),(928,950376),(930,1040456873080971421),(931,1094498966547349654),(932,420),(933,111611974123661),(934,1026942225773822109),(935,8966176092744169619654),(936,1094493471136932041),(937,416),(942,428),(949,8928922273740036653089),(952,424),(979,8966176092743230144678),(980,3959832618),(981,63779392733266),(1004,1094495120471548102),(1005,134706080940236),(1006,63779258556504),(1007,196819561537571),(1008,11142049619144025038865),(1009,3383655),(1010,2629919),(1011,7785513052),(1012,517946946456313882),(1013,4026925088),(1014,86441553801713007995387935),(1015,12617998487),(1016,113813010899089),(1017,7718273084),(1018,3449209),(1019,522479686430556208),(1020,8965919311140156309530),(1021,393248),(1022,1094503917638443206),(1023,1026940026482163865),(1024,3383599),(1025,1693417239149863000),(1026,8486484160886587252763),(1027,62126366777376),(1028,409860003831472150),(1029,517972787932512298),(1030,26391433527334),(1031,852056),(1032,1053944579131490446),(1033,1035948325248549047),(1034,463901001410535438),(1035,3288653839),(1036,32989308600346),(1037,3481959),(1038,70730646931632093518160014),(1039,13892698187),(1040,25840603807761),(1041,7583686688),(1042,62126433886240),(1043,7584145496),(1044,1657386792527921199),(1045,13893189703),(1046,127008023109834),(1047,1040456873416392902),(1048,1094495670428688586),(1049,3547447),(1050,133603012305049),(1051,8523418188582915293334),(1052,8966158066798841749654),(1053,129206509478030),(1054,129758144512043),(1055,1058448728514674830),(1056,11142297321521979711530),(1057,133605830910135),(1058,63779258589276),(1059,1094478076094898346),(1060,175929444130848),(1061,85769423659067),(1062,13892698183),(1063,175929444237353),(1064,102815008759950),(1065,10738720910),(1066,11806898077660827050016),(1067,133603280773279),(1068,8670739917045080899614),(1069,100617260548135),(1070,108205613165563492789141574),(1071,846824135369716858559388114966),(1072,10551947470165694996494),(1073,14020246135189141282905),(1074,1040440377856114857),(1075,11142315338119512449038),(1076,87421241925774),(1077,968374535870169230),(1078,1035948325181448397),(1079,21475319856),(1080,16443408569),(1081,116009215451286),(1082,11585037196439035723823),(1083,1657386792527454249),(1084,109415424419900207481585771),(1085,1558330689328922698),(1086,347),(1087,96768432914478),(1088,30226244894692669781458960),(1089,381),(1090,932341340871843994),(1091,14315123789751940145186),(1092,65288783476248604570755208),(1093,3449143),(1094,1040432130981740587),(1095,1932092624492609558),(1096,1540347076876484630),(1097,96768164479022),(1098,3416379),(1099,2580767),(1100,86322065391674),(1101,190772985692220),(1102,1292580927314640918),(1103,127005942538286),(1104,355810211233259542),(1105,3481903),(1106,12617969311018801094687),(1107,1711489362019835964),(1108,129207314784410),(1109,63777580482592),(1110,2629943),(1111,247724370334842902),(1112,2810167),(1113,100617193644201),(1114,29058531360),(1115,8782530966338483356790589680271374),(1116,3088727),(1117,111829881547431942942285874),(1118,287),(1119,1040432131183337622),(1120,3416445),(1121,963869287847886934),(1122,14315123807345938333762),(1123,103366643802285),(1124,17044175241230),(1125,102815075917977),(1126,133606032556210),(1127,16309330098),(1128,986391133402873998),(1129,66800125195689629997736072),(1130,8670811988390934077609),(1131,34155844167298768662126626),(1132,932341340804694166),(1133,1094504467595583658),(1134,2213825487468333629454),(1135,120410952958111),(1136,3416411),(1137,27506309415048039130251290),(1138,1094503917571162290),(1139,127008023109774),(1140,1896072624640409638),(1141,133605092802743),(1142,932353986195079312),(1143,1089955232127795233),(1144,114856623742925004478046237),(1145,1044962120432017583),(1146,1040432130981970062),(1147,8486484121853924925523),(1148,491568),(1149,7583793199),(1150,1089992616127119393),(1151,1094503917571096746),(1152,128653330300989),(1153,1612350795918393382),(1154,8633787858466026315806),(1155,8929278060856559296542),(1156,87971601801358),(1157,14430150809),(1158,8486340030308973068315),(1159,102816686727318),(1160,102816686727321),(1161,321),(1162,1548336),(1163,777499493317219479498038566943),(1166,1445719259778662482),(1167,12416630957),(1169,63777848918048),(1170,63777848688669),(1171,8486484158686758821927),(1172,842261101920100502),(1173,133605831172279),(1175,3039543),(1176,103366643761203),(1177,11437828105237896192038),(1178,87971601817750),(1179,102816753819802),(1182,27649343520),(1183,247613398103517356855681695750),(1184,247607957051759260403119505414),(1185,264949393987766175309473579014),(1188,3416435),(1191,13208332681418425950255),(1193,129207314800782),(1194,206715770167384),(1195,1058448728581857422),(1196,13651108582383788974135),(1197,120410953302203),(1198,116009215451290),(1200,120960977617083),(1201,103915594293390),(1202,96218677321870),(1203,29058621488),(1204,127007486189710),(1205,788222854663643278),(1206,65288746582760457151651976),(1207,13873608930221841948720),(1208,1058466323049865370),(1209,11678122033),(1210,120960977658043),(1211,9664077871),(1212,170435509936150),(1213,1711429987989159996),(1216,1094495120404332698),(1217,3449191),(1219,8966153550553756844182),(1220,837756402579406875),(1221,1026942225773961431),(1222,100066027610166),(1223,8412710711340798935190),(1226,125358889951436),(1227,12416557208),(1228,1026942225236975816),(1229,1396163716932059167),(1230,125359158419656),(1232,206715971362841),(1234,1914089222441615402),(1235,8560329705972183711912),(1236,126456253759655),(1237,1035928531555958934),(1238,1035928531287408799),(1240,2028404386284037923462673126735878),(1241,133605831123122),(1244,15533252941954410799142),(1245,1094477526070509718),(1248,1094477526070542490),(1249,599233709697994210938191503560),(1251,175929444229161),(1253,1058470169796755610),(1255,279807395206457740615961870370),(1256,927840490828922958),(1257,6641602578040591171614),(1258,87421510361230),(1260,1094495120471548054),(1261,23879015370781403396653070),(1262,1094498968963555482),(1263,12550660249),(1264,129207314800838),(1266,120410617782426),(1267,10551929440923711389721),(1268,1094498968359362743),(1269,133056142303399),(1270,61057653792539602598674478),(1273,481935743771099215),(1274,247615514018881117783834509318),(1276,21475098653),(1277,986391685037965471),(1278,7342524800849396482188),(1279,2028466291749516060052333485178886),(1280,125358889861273),(1281,12765628834200219279389),(1282,134702725243050),(1284,1040449725517127830),(1285,788217356233130129),(1286,120410416455822),(1287,202317723697193),(1288,129207784677578),(1289,1099011914909311159),(1290,21475270688),(1292,932347937874485393),(1294,102815746965565),(1295,126455716888743),(1296,87971601694747),(1299,226507180834876),(1300,133605160050871),(1302,34156176267245487659581474),(1303,118761685926067),(1304,1053962173465329862),(1309,1040450275608510671),(1310,133603280773274),(1311,1035945575932575944),(1313,87421510402081),(1314,3514711),(1315,1360181098931675150),(1316,14765744330),(1318,118210788794518),(1320,120960775823505),(1322,1612350795918622790),(1324,1950088878576943126),(1327,133605092688055),(1328,927841588461051958),(1329,7708107965168621571774659590324258),(1330,21475319840),(1331,14161477815),(1332,16376553698),(1333,8560329705974331457736),(1334,133051376902172),(1335,129207314825421),(1336,1058448728716075162),(1337,208923651702844),(1338,12765561280205473407007),(1339,2028456387322359838346025126608906),(1341,842272098311438490),(1342,12618090910408166268998),(1343,8412701705241391390923),(1344,127008090284233),(1345,133605160050838),(1346,1842027227269890082),(1347,100065222451254),(1348,986391134678106271),(1349,1099011915446182062),(1354,1526756559844098054),(1357,1558295504352436253),(1362,113260167282749),(1363,129207783759947),(1364,103366643630131),(1366,8486430115490425069607),(1368,1094503917571113162),(1369,103366642786331),(1370,2028466291749552967052931537059846),(1372,108202661326189092844003375),(1373,127558852821031),(1374,972895731106177177),(1376,1825612478804273427332050008104975),(1378,1711431637659377756),(1379,14497276102),(1380,1666456668710273139),(1381,120407261962393),(1382,824258249557745814),(1383,8966176092744169717970),(1384,1094504467595583690),(1388,120960977617053),(1389,133603280773277),(1390,1630361895557636173),(1392,1711431087903563868),(1393,127008761258150),(1394,16443408573),(1396,842269349196734606),(1397,133603213525146),(1398,129207382008015),(1400,15772377293),(1402,127008761110694),(1403,14021219025408796532796),(1405,4243215057748501389391),(1407,102816619479190),(1408,122407096840658888262115334),(1409,65288746528717261354746001),(1410,125359158263965),(1411,87971601760283),(1412,8966176069101918019757),(1413,7600878300365559554063),(1415,1094478076094898330),(1416,1914154643182379078),(1417,526977238139502632),(1418,129206509478086),(1420,932332544577454225),(1422,129207784661199),(1423,1044962122311327951),(1424,932333094467485841),(1425,1035947225669820618),(1426,120960977592525),(1427,846779545021571226),(1428,8412701696994047139994),(1429,118761685901513),(1430,127007486197961),(1431,25233875048),(1432,206715904467047),(1433,208914927550524),(1434,15089945614031377539106),(1435,10551929453568162258958),(1436,13893156879),(1437,1026942225639629000),(1438,127006881923177),(1440,133605361270971),(1443,56826413414915290053197854),(1444,1630427871154364490),(1447,133605428519069),(1448,127008761372879),(1452,12618090910408166268950),(1453,8117414171977224265882),(1454,1711427238203187229),(1455,63227824668704),(1456,14905419600110645796898),(1457,13872987471407020179510),(1458,1058459725644292241),(1459,102816485294234),(1460,819754099772031030),(1461,203417369460818),(1462,1058449279075868826),(1463,1094503917571219669),(1464,1035927981598785678),(1465,1044962122311000233),(1466,87421711761550),(1467,127008761110703),(1469,8670987648019868377263),(1470,1040428282691272873),(1471,86441406191725022686732313),(1472,66498447071048940483936400),(1473,8523422699330979070151),(1474,70730204065628346663690270),(1475,69823878784448976383066262),(1476,16443408553),(1477,1896072624640639014),(1478,63228092874781),(1481,1094498968695120082),(1482,103915862720668),(1483,846779544954421390),(1484,1035946125889749142),(1487,1094498968963571890),(1488,8966144560948835467414),(1489,1040432681274695830),(1490,932345739924988058),(1491,15369650290),(1492,16443449524),(1493,1040455772025569454),(1494,118761685475478),(1495,134704671662240),(1497,118210050654367),(1498,1058456975590146147),(1499,1040450824424702118),(1500,981870484633411611),(1502,8523413693780991590574),(1503,255045873673483133110347685898),(1505,111829918476942290041921591),(1507,1878064824006098994),(1509,1396179110363324454),(1511,977399330801049742),(1512,3652689537967054733318),(1515,810742502202261534),(1516,6973639401789924311054),(1517,128658095923411),(1519,120410684514446),(1521,10469900349),(1524,16376553623),(1525,1040450824827379878),(1526,981870488190181403),(1527,133605830893746),(1528,87971601784974),(1530,120410080772283),(1531,1040455773099507878),(1533,1094503917571063974),(1534,1094503917638443174),(1535,102816753819818),(1536,134156727582907),(1537,101716571013289),(1538,127008760971335),(1539,8486484121854260568154),(1540,842269349196808334),(1541,87421443293326),(1543,224308023312483),(1545,118208238706845),(1546,1094501167718318230),(1547,1053962723422486682),(1549,133054732345422),(1551,8486321992267675230262),(1552,2028466291749516073564784185065478),(1553,927825093705531409),(1554,6494015110253986848910),(1555,1058470170803527855),(1557,6494015114102747308174),(1558,13208386729564038815782),(1559,121510666248348),(1561,1657386792527913008),(1562,1657386792527913007),(1563,65289410570967669760229521),(1565,8043744286519219970071),(1566,175932329812000),(1568,12765628834750780792858),(1569,990912328639144093),(1570,15638143144),(1572,1094503917571219657),(1573,71032915316044996990574763),(1574,108202698242195238399959087),(1575,224308023345251),(1577,103916131229846),(1578,100616052662429),(1579,133602945056927),(1580,127008760987814),(1581,1089999768255258822),(1582,96217938968721),(1583,129207784276138),(1584,1035945572240769113),(1585,1053968764226060393),(1587,13355924648408021327914),(1588,7969961814929762943129),(1589,1094498966815842487),(1590,8966171564952333508777),(1591,13651113095330339184727),(1592,1026942225639727261),(1593,16242221173),(1594,1089970077414260853),(1595,124806650757288),(1596,16241303664),(1597,120960977436859),(1598,206715971575911),(1599,129205234262191),(1600,1099011914909573335),(1601,990912328102273181),(1602,9002956961759147999262),(1603,102816283967639),(1604,2292159898610742275262896285294626),(1606,123314603015258981706301506),(1607,1040432131183337627),(1608,12618090910408098652182),(1609,129207784317098),(1610,103366643867802),(1611,1040432681274720431),(1612,6863008500583537827867),(1615,8486430102296889712670),(1616,1094501713648107550),(1617,1040418382992457758),(1618,62476068841212464937440357968072998946),(1619,66498483964537087903039633),(1620,1396179110363324438),(1621,8375664084311025746090),(1622,409871001766641678),(1623,1711429987989159965),(1626,711654509138894875),(1628,963870386016215063),(1630,1035926881885814886),(1631,1630414672786972714),(1632,247616118481759394950677610502),(1633,100949106358957323512569887),(1634,1396163716931960863),(1635,6973711525362110013470),(1636,1441214007192444960),(1637,175925887229977),(1638,1396146124410445865),(1639,134156727550135),(1641,1099011915513651410),(1642,747786514375139103323181146126),(1643,101716705263788),(1644,13355951674954057474095),(1645,6420241644757493858444),(1646,1035914785915191329),(1647,1099011913835569335),(1648,14497276083),(1649,128656685768782),(1650,111829881506892948957519927),(1651,544750745893543643508466991252),(1653,129207784399023),(1654,65288783422209257534333078),(1655,96218006151313),(1656,19109680895795185690677187267669344262),(1657,1026919682966642856),(1658,1094498966815826071),(1660,108203104088588605979025455),(1661,1693482118187745386),(1662,1693479916211699770),(1663,1053944574902657067),(1665,7600896314764337471503),(1666,98967590600816),(1667,1035889492785487943),(1668,981883686357368922),(1670,8523418197380820164758),(1671,1040455773166624918),(1672,711654513232969761),(1674,1040450275608486038),(1676,810742502202245148),(1678,120408805474463),(1679,1693486515160809584),(1680,128654740144299),(1681,1414162721943052317),(1682,927825095786635288),(1683,1053959970750283865),(1687,118210050850999),(1689,1360149213027319846),(1690,824246153520562321),(1691,8634112174271495790734),(1692,1035946124346056878),(1694,1441284934148702240),(1696,116010759012502),(1698,118210050842790),(1699,56825306493165181198278796),(1700,62567150450249943745183770),(1701,73450582312183786793984172),(1702,7416311777693990502540),(1705,91277847339953085911261215),(1706,1094496219580260511),(1707,16309305499),(1708,120408805466145),(1709,109412029908202684592807978),(1712,927825091356794911),(1714,14765719585),(1715,68915671633582329186009230),(1724,1414189110826254383),(1725,13873609044021899755568),(1726,197369921339440),(1728,134704738787513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebe08b80cd00e1 0x1f4624c8a01004e 0x1544392814b0e12 0x8bc11d83c30ed6) (w 0x5143e587d702c6 0x3ca0b1c8ef11fa 0x21bc179877f059e 0x33bc1e1476b9226)) (q (w 0x5143eb876b0476 0x56436581550e12 0x58c375814f0e4a 0x1bae0ea82c082c7) (w 0xe823b5c2e31991 0x14c116850913d6 0x8f43f047cb83ce 0x1f860b08928847b))) (q (q (w 0x321a477c20900e1 0x238422b491984ce 0x40c03f8c169237 0x24a611283a09243) (w 0x2682453c2cf114d 0x22e664885471172 0x136a496c1e716e1 0x151c4d04939834a)) (q (w 0x25161dd81aa9277 0x23ba4a3c3bb08ad 0x18cc22b48ef8406 0x252e1bf836a8c67) (w 0x7e60fc81f5057d 0x114a4a6c14f16fd 0x4b420946358c6a 0x192e32e864a92a3)))) (q (q (q (w 0x18ce075863310c1 0x33543bc88150ead 0x1dfc175877292bf 0x25fe1dd841292fb) (w 0x1d224c2c1590559 0x53c45749918cee 0x92c4cd48af812e 0x12460a784909327)) (q (w 0x10324cfc1e70ba9 0x177a4d1c42b0132 0x90c3fd45df88da 0x26d623685a2935f) (w 0x104a4dbc14f13cd 0x2841c749bd948a 0x4d42048396937f 0x2f1c3a949c58c2e))) (q (q (w 0x24fa4e6c3bb1393 0x2384235846906b6 0x1d4c4f983230636 0x1eaa1adc3570c3e) (w 0x13fa49fc4b5095e 0xd6a4ebc17302ee 0xeec30f893f05fa 0xd5c3a9865d13ae)) (q (w 0x187e025813486b7 0x329a49fc9a50ee1 0x1f9409749a58902 0x5fc0c182488fcb) (w 0x278e330877093af 0x279e2888727144d 0x2e0a4f5c953094d 0x27be1cf83a106c6))))) (q (q (q (q (w 0x15e24f8c32b13c1 0xbd414689f784e2 0x90411f85f71066 0x24fa503c7fb0ada) (w 0xb940c44a1786ae 0x30ec09a4a1b85ce 0xd5c22b4a238e32 0x1d9c513c3bb144b)) (q (w 0x1c92515c75f0eb6 0x1c5438c8721144e 0x20cc0508ca8944f 0x171c4af4a338c76) (w 0x28d6441856a92bf 0x323251bc37f0735 0x1f45384a39874e 0x55c16a87ea9483))) (q (q (w 0x223e447875c9497 0x9cc4a04a4f8642 0x2fc0d9800703ee 0x1e09980c105f2) (w 0x1f9a05fc2d71469 0x27fc20540c18a8e 0xe841a28b3a8367 0x12743e74273873e)) (q (w 0x341413f829e9283 0x96e0cf87c704b6 0x1b2251ac2cf06b9 0x52c0ab872318ba) (w 0x96c1738a350e0e 0x204529cc9504b7 0x295e12d81e1058e 0x34446008c791249)))) (q (q (q (w 0x243c38382a50502 0x341408187b908da 0x3f412d819f14ae 0x96e52980f70e0e) (w 0x89c60182031a09 0xa9c682490f84fe 0x96c57f4a53854a 0x17b400382f484b7)) (q (w 0xe3c00e858f0b0e 0x53c326875d0e4e 0x1f1439d878f0e46 0x2c4003c7ad0856) (w 0xa5c14c80950b86 0x163e52986e904b6 0xb1a3f2c7e505e9 0xa5c2c781e1121e))) (q (q (w 0x27a214bc25b0532 0x17740d2807f094e 0x1c374458f83ce 0x2c404a80a71a5e) (w 0x1a1a003c25b052e 0x1794037425b8296 0xb5c2f342978fa2 0x2dc421881cb0efa)) (q (w 0x5c19587b912da 0x12642338b0508f2 0x341404889a51402 0xd4414b8247048a) (w 0x1c1c3f880530742 0x53c0a586c90dd2 0xa5e3e3814502a2 0x222407589370ef9)))))) (q (q (q (q (q (w 0x2c1423c80170f72 0x2444d28a010932 0x34140a582970e0e 0x235a14bc8850e46) (w 0xbac3d887330f0a 0xa045f488fd12fa 0x22240938095126e 0xce400b832901aa)) (q (w 0x12642338b0508f2 0x62404889a51402 0xe8418c87f106a2 0xb403542eb80a6) (w 0x21a2f2c37f002e 0xa222f3c0d704f2 0x4742f380c500fa 0x242c19a8cd30f96))) (q (q (w 0x1ac02983a106de 0xfc41f98189005a 0x14744ce8999062e 0x1fc41bf82730bca) (w 0x47614b82eb00a6 0x102c139ca450eb9 0x21c13281628513 0x31c14483b30776)) (q (w 0x624223806b019a 0x28040938a0d0706 0x47424c84250872 0x1fc4442829705d6) (w 0x31e02983a10632 0x13fa08ec46d0e09 0x2ffc06b429793c6 0xbae5b281e71402)))) (q (q (q (w 0x14fc2a18b491409 0xeec22a8163023a 0x1dc447186390cc2 0x109421c81270eba) (w 0x20c17584850932 0x1ec0c4808100ea 0x1fc41a88447020a 0x37c02983a10632)) (q (w 0xbae5008498823b 0x1c62242c45d06c6 0x179653e84111876 0x20c29f816304e6) (w 0x34413d828504ba 0x49c013806b023e 0x109424984391402 0x121402983a10632))) (q (q (w 0x2c12048c0910fe2 0x24424c810b1a9a 0x2fc4242811d0312 0x1fec02987f1018e) (w 0x2461178247048a 0x1bca063c05110a5 0x109430187fb0296 0x96c53e86fc8217)) (q (w 0x15b45228589122e 0x2e140858ccf0eba 0x344066811f0b56 0x1ac18c81fb0406) (w 0x109411783a119b6 0x275c2a98439024e 0x15b2085c3c3087a 0x29c11184d912be))))) (q (q (q (q (w 0x95208ec02f045e 0x872242c4ab105e 0x179e151818b091a 0x6fc154848504d6) (w 0x1094117811d01a6 0x12160178693087e 0x12ac2b684db12bd 0x1e414f853f0446)) (q (w 0x4742428077019e 0x154c349822f0b56 0x269208ec02f087a 0xba4177808b01ee) (w 0x1a4500811d0406 0xf0c08583991a42 0x2cec1b2838313ae 0x31c048843f1402))) (q (q (w 0x25f416a82f28217 0x1bf453a86f4823b 0x11443dd42238dda 0x111c42a44858a6a) (w 0xbb43bf46878ee6 0x12141fe868714fa 0x314043824b023a 0x1d2433b8a45020a)) (q (w 0x18e411187270bda 0x111c3f540c58eba 0x2544be82d505da 0x18e411180c501ae) (w 0x14242d5849b0eba 0x1ac10381fb0406 0xcd4669833b19b6 0xfc41f9890b024e)))) (q (q (q (w 0x8bc5828999062e 0xdfc1b7846706a2 0x335a062c3190932 0x22c03580dd040a) (w 0xe640628c2f002e 0x42c24c80c70122 0x335c053891e818b 0x120a063c0dd01aa)) (q (w 0x1a406383f30116 0x12641bf80c50742 0x1152062c0910216 0x2384343822301c6) (w 0x42e2b687530bee 0x29c06380770bcd 0xbc66b891f0786 0xcec00b806b0c56))) (q (q (w 0x280424c8479133a 0x24411780c506c6 0xa8c040846480d7 0x247c50f80a70cca) (w 0x2674315832b19ae 0xe6c0348a490926 0x3160358091073e 0x36c66b85e7123d)) (q (w 0x124c063807300ee 0x58a063c3c3045e 0x1d743fd8a450bca 0x12942b78439084a) (w 0x335c28d81b709aa 0xaac1c582070492 0x10e45008693024e 0x19c18c80c70932))))))) (q (q (q (q (q (q (w 0xe6c017805100d2 0x1ac048822f073e 0x3ac3be4067818a 0x28d4164406b8f72) (w 0x31652c856c8123 0xb02063c5470a61 0x225c691411d84a6 0x32a44568a6483f7)) (q (w 0x81e02988e6840b 0x104420983db0781 0xaae0d384d88447 0xb060818685182d) (w 0x30da19dc0971011 0x3dc08a448582d2 0xa9c1528d08822b 0x179626f85848adf))) (q (q (w 0x224a2f3c04b072d 0x2cda343c22f0476 0x1d22349c0a1113a 0xb3c3f5477f9716) (w 0x1c8c2d385268f77 0x1f46190897e8f97 0x1c8a429c3830059 0x8ec3cf48558476)) (q (w 0x4c2cc85e69113 0x225e025871e8b33 0x49a44ec88312f5 0x79c28448e3865e) (w 0x243e45e886091fb 0x245e0dc89370311 0x22124afc09b0821 0x2bfa484c0551212)))) (q (q (q (w 0xdc390496d8346 0xde393864d0d22 0x23aa0fdc1fb0d41 0x245c15148eb865e) (w 0x7f41348be9199e 0x337c0418b0f1382 0x25fe40d877092fb 0x137c635849b0efd)) (q (w 0x1dfe0c5879b0f3e 0x284c66f84a50d09 0x275e14c8269117e 0x3f437c825b0e29) (w 0xf0c11d866f01ee 0x96e3cf8269117e 0x794584820b11b5 0x275c140818904b6))) (q (q (w 0x1e6414c81b90efe 0x24640fe87ee84b7 0x275e6b087148eff 0x8ec2de80b1106a) (w 0x24640e5858f0786 0xa7c0c5879f059e 0xa7c3f7826904b6 0x22aa12dc26904b6)) (q (w 0x15143c9814f0856 0x2c44be80b50e2a 0x1b6c3f782cf0f32 0x24640fe89d1054e) (w 0x26ec2ee87ef04fe 0x31dc466425b84b6 0x9a44e081fd122e 0x4da2dec27f0372))))) (q (q (q (q (w 0x258c4c388e509a2 0x6e41408c770a6e 0xc4415185bd0206 0xa7c25b897d10e2) (w 0x2394518413784d2 0x1c644da86ec919b 0x17b42f785930262 0x4dc0178d6505ea)) (q (w 0x40c07e887107da 0x16f42f582e701be 0x25f41408c77059e 0xa8c14f81b9096e) (w 0xc44466413784d2 0x40c4c384d110e2 0x31dc09b8b0f118e 0x12dc4be82810a6e))) (q (q (w 0x9a4151829f0372 0x4de134829f18d6 0x141451f830d0aa5 0x17742c781a303d6) (w 0x1dfc63b8919016a 0x33d425b897d050a 0x17a229bc1370fde 0xda0f5c1eb094a)) (q (w 0x14c0178b81028a 0x7ac0038d6703ce 0x17ac2a9830d0622 0xa1453d85370532) (w 0x2c4039877f0a8a 0x2d44be891900f6 0x1fbc1678cf5096e 0x9a412d8137012a)))) (q (q (q (w 0xa8c2de8b0e806f 0x129a039c269053e 0x4de5cf83cf1a1a 0x9720f5c23b19fd) (w 0x3c469a425b854a 0x14de0b689a484bb 0x19a1c0c3850701 0x7846a5406782de)) (q (w 0x16f60a28bb28b1f 0x272a2f4c30119e1 0x484085477f83ce 0xe8418c84128217) (w 0x24660e384d8919b 0x16924b1c8171989 0x151439845a5845e 0x1c7c64f890292fb))) (q (q (w 0x1c924c3c7170e46 0xeec33a49a58fe6 0x27a601e86c89377 0x28160a281190d65) (w 0x1dba506cce70231 0x287e38a879501d6 0x150a512c0eb1449 0x1c7a52bc3d304da)) (q (w 0x32d440c4a5998fa 0x297616b849094b7 0x29d639182430d5d 0x1e7a53cc7ff0cad) (w 0x21a546c7230096 0xb8c37a4a8f8152 0x9b40f74a9185ae 0x102e190840a83df)))))) (q (q (q (q (q (w 0x141a549c02f0ac5 0x1e7a54bc4991296 0x28438f4a999a0e 0xecc2064a9d8eca) (w 0x2a860178396953f 0x1faa551c9530edd 0x91c5eb4aab92e6 0x300c0694aaf848a)) (q (w 0x2ade03e80770586 0x321255fcaaf1849 0x1fc4f385450a8e 0x14dc3908a0101aa) (w 0x2adc07b808b14e2 0x5f438e82cf05de 0x32fc5fa4ab7802a 0x285c3a987190cba))) (q (q (w 0x169c02981cb0e2a 0x31fc55f85ab0e42 0x2ade0a28723156e 0x1dc06084671409) (w 0x3dc56d82c90e4a 0x1d22502c5a70d66 0x3dc0c58a710b06 0x216446a82270e1e)) (q (w 0x1ba2c1c2b1041e 0x2abc07b82cd044a 0x92c1728cc70376 0x1c3c3a4888b051a) (w 0x2356663818b033e 0x8fc55fcb1309f5 0xbcc39185a713ce 0x72c39081ad097e)))) (q (q (q (w 0x17b43a9865d044e 0xdf42394ac38e4e 0x319c217842d15a7 0x241c34f8b3309f6) (w 0x1c8438d87130e4a 0x2b562158a4e920f 0x295c2c787170802 0x129c0e586cf120e)) (q (w 0x19744608ac30e3e 0x8ac02987150ea6 0x2abc2c188d5044e 0x1acc0aa82e5198e) (w 0x160e3678145059e 0x20cc2b6458f940a 0x163c07b8b6c91ab 0x261a2c1c6b30b06))) (q (q (w 0x20c3b88b991036 0xa5414c81a514f6 0x269214ac18b123e 0x40c38c846d136a) (w 0xa341258a7b01be 0x1c3c3a987491116 0x14c0c582951222 0x7843768ae9044e)) (q (w 0xa56167858317ae 0x162c3f983b31909 0xd4449f429988da 0x72c44e846708c6) (w 0xa6438c8103059a 0x1c8c16787210b4e 0x14fc4d242998e2a 0x40c38c808308da))))) (q (q (q (q (w 0xa66167829914e2 0x14c2c7c85300d9 0x9ec14282990fe2 0x51437682950306) (w 0x14c574858e852b 0xa41b642998fe2 0x267463d436d90a6 0x1c74038801706e2)) (q (w 0x31fc14c836d18fe 0x11b444e87228533 0x31fc38c872105c6 0x1bb414a829917ea) (w 0x2ada14ac1450b06 0x1d4a14cc58302fe 0x14f4163849b0c96 0x15142a3872504c6))) (q (q (w 0x1c842d388830ace 0x2524063436d85c6 0x92c13187250ea6 0x216462f82c70936) (w 0x914158820f06da 0x8bc47c4263955e 0x98c2c1c2cf06db 0x98e14c86ed052a)) (q (w 0xa5627e83510fe1 0x98c6638431168d 0x29d43f542998532 0x14c171810d0b1f) (w 0x1c7458286ed0786 0x1c8c4418cae8c97 0x1c7458286ed08ce 0x1fca42ccca110a7)))) (q (q (q (w 0x2c14376846705c6 0x2164392c7250e3a 0x241e2ef871090b3 0x119c2a282e30ad1) (w 0x1c9c3488b050dda 0x192c1d0493f8e3a 0x29542658319032a 0xdc26f849b0e1e)) (q (w 0x177c1c684050e22 0x1bb44ce87190092 0x206c42c871f160a 0x1c9438e87230ee2) (w 0x192e1368a70880b 0xa424d2c7110786 0x26940ca89030812 0x32d438884950e1e))) (q (q (w 0xd44228845501be 0x1c642338625147e 0x1d7431c8b05133a 0x15b441988590e3e) (w 0x1c7439187711036 0x102620287170e4a 0x337a312c1951205 0x189438789070cca)) (q (w 0x1bb44ce8719041e 0x206c42c871f160a 0x24fc38e87230ee2 0x125418b46258e4a) (w 0x1c742ef87110ca2 0x28e41ac857c892b 0xc5c01783d9072e 0x1c4c38e8651107e)))))))) (q (q (q (q (q (q (q (w 0x26c21ecc71b0e16 0x2d740fc8455004a 0xb7465a8a5b0d32 0x6440cc83d90e22) (w 0x125438789030316 0x1c5464f86250786 0x1c4c20287170812 0x267438c84670e36)) (q (w 0x18e430b8b050dda 0x1a4442c871f0eba 0x206c2b685890e4e 0x1c9438e87230ee2) (w 0xf64429872087b3 0x10161f48b6287b3 0x1026190849d14a9 0x1dcc0718cb50de9))) (q (q (w 0xcdc1a744959772 0x18960ea879c866f 0x2062328c5871389 0xde4228469983aa) (w 0x216612585e090a7 0x1afa483c1510d69 0x32643af493f82a2 0x1b240a888b4934b)) (q (w 0x27343d049c592ee 0x17723c9c7930f2a 0x1c0a48cc1a31232 0x1c7a4e6c7070fba) (w 0x27340a587231006 0x88a4e6c7490fea 0x327c34b42238646 0x52c38346978e46)))) (q (q (q (w 0x194448d4a058e46 0x12c1ab87530eba 0x1e8c20487b49237 0x2acc4e447a38f6e) (w 0x1b3a52dc3bb128a 0x442644aaf8856 0xdd41bd84f88023 0x2ade1358c8e9567)) (q (w 0x1b2561c4a51aad 0x10d420f4ad7828a 0xf145c94435878a 0x11163938444878b) (w 0xe5a56fcc1f0ecd 0x18543b84ae78c2e 0x13dc4c18ab895df 0x2bbc1cb85630e92))) (q (q (w 0x16e40ef4af38642 0x2be645e81308b73 0xa4257ec18b0189 0x15b4419880f0806) (w 0x1b240a887228807 0x241e483870e9613 0x1adc53182cf15b5 0x1c9c46b85ed0d22)) (q (w 0x54435886b90d82 0x1b0c58284670672 0x1ac60868b0902a2 0xf72360c43f0931) (w 0xc5a1eec3bb1466 0x2b62519cb6f1892 0x2572586c3cb0e9a 0x3ac22b4b1781e2))))) (q (q (q (q (w 0x2cee4c885349637 0x1ec43e48c6f0f49 0x1afa3d2c4b5095e 0x24fc38c49bb9376) (w 0x29662a38a58927f 0x1c7c38c88bb0e41 0x1b2401c87229177 0x2cfe4b987fa8073)) (q (w 0x1ba2100c3650401 0x2d0e391806b136e 0x12a20eec10303b9 0x1ec4b8496d92da) (w 0x19e25a3c07f168b 0x58c22385470776 0x119c617872515f2 0x5bc0178a010932))) (q (q (w 0x23b41d08127132e 0x52c3804679830a 0x12540d547258e3a 0x119c041808514f6) (w 0x107c63482a50766 0x1264057899d088e 0x51435984390e4a 0x30bc196881291db)) (q (w 0x10e424c88ed0652 0x1acc0a280af149a 0x694276833691db 0x18743a4433780ba) (w 0x151c19b8399069e 0x11941e3853f02c6 0x1d443880790546 0x35406d8c2f00ee)))) (q (q (q (w 0x10fc00b8b030932 0x1acc0a2830b061a 0x19e203ac8ed021a 0x21c26980df0936) (w 0x42a19bc9ab11ca 0xfcc06b833704ce 0xdfc02983171462 0xe6c1d083511332)) (q (w 0x13bc24c899d08ce 0x2c0c12d818900ea 0x51439286b3021a 0x125431a410b91da) (w 0xcde12582670cea 0xd3e04380df1289 0x20e40b183bb066e 0x119c09383e707e6))) (q (q (w 0x51424c899d088e 0x1d408583350e4a 0x32c1a743c791da 0xf5c1dd8337053e) (w 0x1acc476812702c6 0x29a2065c44708ce 0x1c4065826b106e 0xf1c18b8553070e)) (q (w 0x267412d810b066a 0x1d447681450932 0x1c94359810d00ce 0x1c4068829e8197) (w 0x9ac0658a01070e 0x43403380a7028a 0x412085c7250d66 0x34419b80871222)))))) (q (q (q (q (q (w 0x111c03883bb019a 0x10f44ce838707ae 0x51406580751402 0x19c05388ed024e) (w 0x119c08686b30e4a 0x111a085c10b02c6 0x49c0b18b250d12 0x9ac41b8746866f)) (q (w 0x29c18c8335066e 0x316c0d443358d66 0x5406884ef106a 0x2c541c1805300e2) (w 0x280419a839b0742 0x32c03a810b084a 0x1acc0a280a700ce 0x32e08688ed0e4a))) (q (q (w 0x125437a8859010d 0xf9c1f981051522 0xc5c2d5849908ea 0xa410481ff1402) (w 0x29c0a5825b1a32 0x1b40378015002e 0x4343598725028a 0x126c5088704820b)) (q (w 0x206c1cb8a5506ae 0xc843ae87710c2e 0x252c47984470e06 0x2c0c24c84ef133a) (w 0x4343598725028a 0x42e37c8707005e 0x34441a8a6d1399 0x624479802900e2)))) (q (q (q (w 0x1c94086814509de 0xa8421286b304b6 0x1d4198810b1402 0x29c39288ed024e) (w 0x32c082805d0d66 0xa9c0c482450296 0x96c0868725106a 0x271c65240298d66)) (q (w 0x31f438140758ace 0x1c1c298849b16ee 0x22fc381410594da 0x41412580a718fa) (w 0x1d4c3a489490fea 0x1acc014816314da 0x2b7423940298e0e 0x1c1424d8ac50b52))) (q (q (w 0x13743818bfd09aa 0x156463e8429084e 0x1fd437b86ff0e62 0x2cd46bd41058e92) (w 0x10a42aa83a50c0a 0x153429f83b3114a 0x62c08285450a9e 0x20cc3fa86290522)) (q (w 0x15b43a488c10bee 0x1bdc37786ff0ea6 0x19744cd824b0142 0x20cc3b8866d0ea6) (w 0xb3c42341058ada 0x21bc17981cb0dea 0xf0c025823b0436 0x228c08286f30052))))) (q (q (q (q (w 0x1c1c2b685f70ee2 0x92c35140298242 0x4161f883e70a7e 0x1bd452d82cf0fe5) (w 0x1a9c4f0410b87ba 0x42c223899d163a 0x58c53688450e0a 0x32c379870108ce)) (q (w 0x18aa085c6f90dda 0x5c038802d123e 0x19c249899d08ee 0x2c94500402d8e02) (w 0xb6380802d0932 0x14c1cc8c450555 0xe0c038806d002a 0xe6c18c86028353))) (q (q (w 0x280441387030352 0x1c0437c8067084a 0x155429341a98de6 0x180c28888450cda) (w 0xc6411d87050ee2 0x28fc1cd83c315a2 0xc5c1c2837f0fe2 0x12642338c2f020a)) (q (w 0xfdc0a2802d0352 0x28422d8701021a 0x1be437680cb0de6 0x42c0d48498805b) (w 0x43422d80cb005a 0xb637c86ed028a 0xb3c54888c70785 0x15b2082c2f5187a)))) (q (q (q (w 0x2e545b6410b916e 0x8ec43f41a994e2 0x2a441ae41ff845e 0xaae5f48a828543) (w 0xcd618c802f0d25 0x4f437680290059 0x1fb43764029828a 0x17b406b859302ca)) (q (w 0xa44558a65084a 0xd7c37a8a910d9a 0x2b9438386f30592 0x1bf46ab8bef0e8e) (w 0x1e403f83b308be 0x15141e986fb079a 0xa8219bc0850a7a 0x1f46ab87070052))) (q (q (w 0x154c1e286fb04da 0xcdc2a182650a76 0x13540e38c588053 0xd340e484ee838f) (w 0xcde16789e68393 0x20cc17c8963166d 0x1c1a1a6c5f70b3a 0x14c37c434f98fa)) (q (w 0x1cc41ef856486ff 0xbcc54286050a9a 0x139c39386910bda 0xe0e39386670a4e) (w 0x15342a7833f1911 0xe0c2928741101e 0x1bdc37786ff1566 0x283c28887710cc2))))))) (q (q (q (q (q (q (w 0x126c28887270cce 0x28e41bf433f8052 0x1a1c59a86f10d5a 0x1bfc2938c350486) (w 0xdfe26f86f70dde 0xdfc4e78561109d 0x31f41f0833d0a9e 0x17b437b86ef104e)) (q (w 0x62c393867f0cce 0x1d244c18a550996 0x1c14252870309be 0x1c1c014849b067e) (w 0xb3c1648a908053 0xcfc3f78bac867f 0x3384150835d059e 0xd344ef86ec867f))) (q (q (w 0x1b34379856d0542 0x109419f86fb0856 0x271c4e7856686ff 0x1bdc37786f51522) (w 0x34621c2c02914da 0x2bfc48881b9020a 0x17b43488a15070a 0xdfc12d80a70e4e)) (q (w 0x1b3421384290e0e 0x109419f86fb0856 0xf7c5168558820b 0x19d43f9856704a2) (w 0x107c1d98a6d1522 0x109437b86ef0152 0x19dc39386910cfe 0xa438486f50e92)))) (q (q (q (w 0x17fc32d433f8e0e 0x5e41288515069e 0xe144e389e70ace 0x10a42138a6d1522) (w 0x19dc383833f0df6 0x1d242f6867f0d22 0x1bdc37786ff0e4e 0x5e601487090dea)) (q (w 0x17b434882770709 0x1c2437a87270ada 0x1c1c548802914da 0x1b3421680bd085e) (w 0x1aca05ec10502f2 0x1b3421581270b7a 0x7f448b4179820a 0x1e416682c901ae))) (q (q (w 0x1c0c26e84d50106 0x92c24d8c7d0ab2 0x107c1d986750f56 0x51421287010152) (w 0x19fc3838a6d020a 0x1c243a486770e4e 0x2f605e81790052 0x1e453d893701ad)) (q (w 0x23453d41058106 0x159a046c105010e 0x302082c2f30a42 0x273c302817986f2) (w 0x13a408282df150a 0x1bec21484270ab2 0x17b433f8691017a 0x1bfc53687070e4e))))) (q (q (q (q (w 0xa438486f70dde 0x41647183a0817b 0x2f4014869f0e11 0x210433485fa8053) (w 0x128205ec1d510ce 0x5ec2d986690ac6 0x2f411982370aee 0x290a05ec1d519b2)) (q (w 0x127c3d5423381be 0x15ec4fa86470a96 0x2fda11bc35906ae 0x58462a4277834a) (w 0xd3e0b38550867f 0x1ce2055c1650155 0xdfe0b9817718ce 0x1e82119c0950465))) (q (q (w 0x1d0443c854d1472 0x149459a87550d96 0x1cf4117823b0486 0x1fec28887c90f22) (w 0x58c50a87710cc2 0x27ca1c2c56d0bee 0x1f5a1c3c469076a 0xf1e0b187551046)) (q (w 0x1f521eec1690f5d 0x10ac4af4385870a 0x9e613c88be87c3 0x58c1e3899f1a79) (w 0xf1e171835c82c7 0x3ec62188a91385 0xe143eb43f3886e 0x10b61018caa870b)))) (q (q (q (w 0xe3c1ae82b50d45 0x1c9c2f68162885f 0x10b41634163870a 0xe160d28227192e) (w 0xb2a216c97710cd 0xd440e58463114e 0x10fe288863109f6 0x1dc222dc5470fb9)) (q (w 0x116c0b186a51622 0xc6420a86e509be 0x10941b28b15105a 0x1b6c21986e3132a) (w 0x132e212882688b7 0x18c2276c6e50dd2 0x198437485230936 0xd4419786e70ee2))) (q (q (w 0x152e36d84ed105a 0x116e2a5845b0dd1 0x58a265c4cb0dc9 0x2b3a2a5c4250d3e) (w 0x1b8c2a5874f082a 0x10562768433086e 0x27f221bc2dd0fe5 0x126c29183191542)) (q (w 0xd5c30a86610b52 0x13b637480270ee2 0x1a441d9869b02c5 0xb8c657858b0182) (w 0xd2a2a5c51108da 0x26542a586cd09da 0x125c22d84330dc6 0xd2e20a86e70dd2)))))) (q (q (q (q (q (w 0xfce62183cf07e5 0x58c22dc54713cd 0xfcc36b82d7169e 0x1ba424986e3132a) (w 0xd2c36f84150dce 0x126c4f184f887e7 0x20c41e783510d4a 0xa4171845b02c6)) (q (w 0x14441a586df07e6 0x1b9c21984930dd2 0xd2e37484cb082a 0xfce1f883e70a7d) (w 0x308a20ac24b192d 0x317435586a900aa 0x132e37486d5016e 0x1b9c28883ad0705))) (q (q (w 0x29540c8849b19d6 0x317418c86ab099a 0x1b8436c86d10842 0x137c2658d7d0696) (w 0x345461144cb8dd2 0x1aac12184cb0dca 0x1ba41a580b318ba 0x16c3068d388997)) (q (w 0x183440a86e4899b 0x1ba4369823b00b6 0x50c26686d5005e 0x132c059805f01fa) (w 0x59c5d9405f8696 0x42a02fc05f0d56 0x42e37086d90da2 0x4f4306816700b5)))) (q (q (q (w 0x42c36a841f0cca 0x2cc02f86d70696 0x349202fc20f005e 0x17c1e1834f11b2) (w 0x50c02fc0b30dd2 0x42e05986e90486 0x1b4c09d823b00bd 0x42c3558c5d02ce)) (q (w 0x2eb202fc0b30dd2 0x17e02f834b0166 0x1fcc2338d6507d5 0x1b5c1a5816305ae) (w 0x15642a282aa8217 0x19ac05f44cb8a42 0x19fc085886f0996 0x1b5c2b685f70e4e))) (q (q (w 0xfac374834b028a 0x40c32540bf8dae 0x25ec66486e70786 0x16542c988c10bda) (w 0x11e404a86b3025e 0x1b3c374834b13b2 0x42e23380bf00be 0x6ac3fc83b3145d)) (q (w 0x119c1a5810b0dbe 0x4be23387f28217 0x42e08584cb82c6 0x11e458287510091) (w 0x2482266c34b0dc6 0x16641e18a2f14e2 0xca404a83510db6 0x27644ce89810632))))) (q (q (q (q (w 0x38c36f87d9079e 0x1b3c37186cd0d66 0xd2c06f80bf00be 0x42e08584cb099a) (w 0x42c17184cd0d99 0x133624e85a88997 0x65c0bd8b010771 0x8ec025821d031e)) (q (w 0x13343738ceb0da6 0x1d4c31c85c70cba 0x12a436d875d0ada 0x58c3a28b2b0dca) (w 0x2c1436f83390996 0xb8416f86cd08f2 0x1b64368810b05c6 0x1ba41a586e30dc2))) (q (q (w 0x119c05f805f0d9e 0x42e5148162817f 0x5140b683c70d99 0x2fe1a580bf0932) (w 0x1aac0a889af0dd1 0x2fe02f86cf017e 0x20320c7cbfb02c5 0x27f20cbc81905e2)) (q (w 0xaea1a5c3a1004e 0xee61298bcb0422 0x2f2192c1d50649 0x171c3308253049a) (w 0x2f62b68771064a 0x1da2126cb9f02c5 0x1b7a192c6e90136 0x104420983bb0856)))) (q (q (q (w 0x132e04b80be8823 0x150c0b144cd8802 0x14861918bd089db 0xd72265c4cb0db9) (w 0x157c3d54543829e 0x1dc433084f913e6 0x37c57c454b86ae 0x155657581628aa7)) (q (w 0x28f22afcc1502c5 0x355c29e89b315ca 0x29d43fd456584da 0x16f60a580288b17) (w 0x2c8c1d98c9f0511 0x16f406c8a6f06ce 0x49c3928a01084a 0xbca06cc6b30872))) (q (q (w 0x203a144c605166a 0x17b414484e789ce 0x279c393854d0a9e 0x28041b980d90e42) (w 0x1c6c3598725084a 0xb8c391870b0e26 0x126206cc0290b7a 0x17ee0a28339133a)) (q (w 0x1a442fd866b14c5 0x1c6c0a287270bda 0x364171870b0e26 0xa42de87230e4a) (w 0x17ee34083c281b3 0x1c9c38885ed04c6 0xb8c06c84470bbe 0x43401485bd0e46))))))))) (q (q (q (q (q (q (q (q (w 0x98e0258af881b3 0x1c4230ec1510d89 0xd6c3dc462b90de 0x1aaa31ac7230fa6) (w 0x1b3a32dc6af029e 0x196e32d815902a2 0x5cc0ba81710525 0x19e663187d28527)) (q (w 0xeec344c5470f55 0x3ac16b82bc8d27 0x11ac28a87e68d37 0x3a41ac84568d4f) (w 0x1df452a87788d53 0x1b161728c768d5f 0x31215fc2d7057d 0x31608e8253042e))) (q (q (w 0x58a365c9e90f3d 0xf3c0b146cd91b6 0x97e12f8162879f 0x58a132c26502c5) (w 0x14ec0b1453d8a7a 0x14fe29f81628a77 0x58a2a0c54102c5 0x9b40b144a5894a)) (q (w 0x12ae29484aa84db 0x58a29cc53902c5 0xf340b143c98792 0xf5e29483d6879b) (w 0x58a1eac3d502c5 0x9a40b143d387a6 0x9ae135816284d3 0x58a369c85702c5)))) (q (q (q (w 0x14a425446dd9302 0x1bb64ee81628953 0x58a352c6a502c5 0x1ff40b146ef959e) (w 0x1bee4d981628de3 0x58a37fcad102c5 0x29a40b147098fb2 0x1d3e5a081628e7b)) (q (w 0x58a3a8cb4f02c5 0x28f40b147559562 0x1e8663581628f23 0x58a2c6c58d02c5) (w 0x14a463947af9902 0x1f562948c788f93 0x58a3ebc52918e9 0x211c0b147d99426))) (q (q (w 0x17762ee81628fcf 0x58a3f6cc6d02c5 0x27640b147f98ff2 0x20b65d081628ffb) (w 0x58a41bca8b02c5 0x168c0b1483997d2 0x211647f81628b47 0x58a3a3c74702c5)) (q (w 0x20d40b143098612 0x211e2948d1e906b 0x58a12ac52904a9 0x35540b1484f99a6) (w 0x2166294885e90af 0x58a42fc92b02c5 0x355c0b1487f94be 0x1260248162914f))))) (q (q (q (q (w 0x58a454cadb02c5 0x20c40b1415382a6 0xebe1d781629063 0x58a019c03302c5) (w 0x198c0b148ab9372 0x177e2ef81628cc7 0x306a337c66f02c5 0x6d40b148db8a52)) (q (w 0x238e4e08162836b 0x58a0f1c52903c5 0x2ff40b148e591ca 0x23ce587816291db) (w 0x58a47fc529144d 0x26d40b14037806e 0x1ce03981629257 0x58a09bc13702c5))) (q (q (w 0x23ac0b148cf919e 0x246648c816291d7 0x58a3c9c5290f25 0x7bc0b1494b94ae) (w 0x257e561816283df 0x1e924b1ca3302c5 0x14a44b647a58a52 0xaae15581628a53)) (q (w 0x58a325c64b02c5 0x10d40b143c5878a 0x25b655b8162886b 0x58a358c6b102c5) (w 0x117c0b148439086 0x260662b816288bf 0x58a3d3c7a702c5 0x15940b143f387e6)))) (q (q (q (w 0x36606c81628acb 0x115a0b1c84b0ef9 0x28d42d5499990fa 0x2ecc24b841e9367) (w 0x21404849b58166 0x3f45d98145136a 0x43c14180928123 0x107c04380c907de)) (q (w 0x2ecc136879107a6 0x55401440938166 0x43e0a28c128193 0x17c141c4391759) (w 0x504027810f0bae 0x17e0a280b3027a 0x43e3b8849d0255 0x13ea095c79b0f3a))) (q (q (w 0x1dc43308a17180e 0x1d9c50b875a87df 0x21d413a89c88baf 0x21d62b6858904a2) (w 0x1a8a4dac4df1859 0x27063b489b984a6 0x14fa375c2530dd5 0x11c09a497d92fa)) (q (w 0x273607289449387 0x159a4e7c2fb0e1d 0x27662a38b3315a6 0x2d624eec4250d3d) (w 0x52c4e749e384e6 0x14dc50049cf8de6 0x273c3b1807b13d3 0x22c0a280d301ba)))))) (q (q (q (q (q (w 0x20429f49f3939e 0x27744388a0f8106 0x27cc06789cf0a6e 0x9fc5b440cf8622) (w 0x33c5004a13837e 0x22c06a40cf8ec6 0x33c0a280a5144f 0x44424c4a29939e)) (q (w 0x3ac44d84528223 0x49c3ab83bb05ae 0x1d7c05487ef1072 0x1264233811308f2) (w 0x273c08880d510e2 0x11fc24c4453828a 0x514514870f08a6 0x114e06789f3139e))) (q (q (w 0x351c48f8a1300e1 0x30c4e7814500f6 0x51451389f308a6 0x283a061c9cf019e) (w 0xf7421e811f15ca 0x2c1424c80cd13ba 0x5143b1806900ca 0x1960618017139e)) (q (w 0xa1413d80830a7d 0x80c24c8b6913ba 0x514032801515ae 0x273c0618017160a) (w 0x33424c40658ec6 0xbaa034c017160a 0x33600b8b05004e 0x33408f8065022d)))) (q (q (q (w 0x5143b18b0500d2 0x1960618017139e 0x19603282fb120d 0x9c500811101a9) (w 0xbec0a7870e80d3 0x14ea032c0650daa 0x1941f540c38766 0x345420040cf8eae)) (q (w 0x19fc5984111812a 0x1d943b4811f8e4e 0xbae52d875684f7 0x1fcc09382cf05ae) (w 0x126423387450a8e 0x9ec4ee876302da 0xf763b48a610ebe 0x277424c816d150d))) (q (q (w 0xf761ee84790eb6 0x235c3af82cf05d5 0x1b0423384790fe6 0xbc326811102d6) (w 0x1d8419c832b0742 0x1c3c03287590e52 0x2774306812705f6 0xf742a3876904f6)) (q (w 0x5ac49d86d48223 0x19fc0888b050932 0xf7430681270e4e 0x44613d89dd0ec6) (w 0x143440c81cb03fd 0x2184017876905ae 0xbec387806501d6 0x11e43a8427b8eae))))) (q (q (q (q (w 0x9ec3af811105d7 0xd9c641427b917a 0xf762528cea8673 0x9ec0328a351151) (w 0x2f2c388427b8222 0x38c131443d998a 0x3c14644538296 0xd145db400f851e)) (q (w 0x31606288c88a77 0x1c02360c2f10771 0x20b236ac6e302aa 0x1d8612688a700fa) (w 0x204439f48618ec6 0x4dc4ed802f1616 0xc5c1b183670eb6 0x14fc18c834507da))) (q (q (w 0x20438784230ffa 0x37c18480ff00f6 0x194418846106a2 0x262a09bc3cf0ec6) (w 0x129a184c1370ec6 0x21841e78a3b168a 0x1ff21a2c3090ffa 0x16521b3c30900f6)) (q (w 0x1d5c35082dd0c82 0x1bcc2cc873f0c96 0x14fc387854504f6 0x1b741a8807d0166) (w 0x119c1e7806506ce 0x2543848319026e 0xd143ad83090ffa 0x129c196899c868b)))) (q (q (q (w 0x1d8c184870910c2 0x1eaa09bc345026e 0x1322184c3b707c6 0x622196c341063e) (w 0x12e453543418d06 0x26c6544345861e 0xede1f383d686cf 0xd121ebc83f0955)) (q (w 0x8945cb4345896e 0x1d721f3c0fd0b56 0x3f45b343ed937a 0x12ac02a86708b33) (w 0xb3c2e9893c8b57 0x62c17d8b970522 0x25448481450b56 0x15407e81431482))) (q (q (w 0x58409e41d183a2 0x3f453881a900fa 0x6a60e88bf70956 0x8941a285990311) (w 0x6a60e881a90342 0xb1409f814506b9 0xb3c1b682cf0452 0xdb61f3883e868b)) (q (w 0x10422cccc05111d 0x1a8c12589fb180a 0x1d24314859907d2 0xdb42558851024e) (w 0x5040a287fa86db 0xfa404a836c87d3 0xd141f3822b045e 0xf5c13b43458352))))))) (q (q (q (q (q (q (w 0x7440d48345034a 0x27e438041d18786 0x31f213bc14502d6 0x43a1b6c7490fea) (w 0x1f243d5410f8a22 0x230c65e849d0776 0x23f4048863d0f86 0x12e40c28181030e)) (q (w 0x12f43ec87b30976 0x3cc01443d7896e 0x17b434082cf05c6 0xf5c1e187c70e4e) (w 0x12f425b873c87af 0x11a4128807487cf 0x27243fa88c10bda 0x1d243a987270fe6))) (q (q (w 0x1f1c1dd87890e6a 0x1ecc46183e70fae 0x6041eb877705ae 0x315203ac185030e) (w 0x292c3f58701028a 0xf0c62e86c30486 0x1f1c05b82d711f6 0x1d61eb80750eee)) (q (w 0x1a4a1ebc23b0f8d 0x16663e183e9893a 0x12f43ec84bb11fa 0x13042ae45ab896e) (w 0x29f44d5824b0a6a 0x1f641dd89e3012a 0x1fd446184b7097a 0x32f43a486770c52)))) (q (q (q (w 0x13060c38181030a 0x12dc01f8a470a11 0x7d40ef46418976 0x86c02583b083eb) (w 0x186c32081f5047a 0xdec30285f90b76 0x12b43e187c71866 0x10a41f482b10f12)) (q (w 0xf0c1eb84c1084e 0x1dc433688a30b56 0x1ecc25e84b70fb2 0x230c65e807517ae) (w 0x7d60c08187030a 0x251c1a8850b0b31 0x1d4c40c88e10396 0x3ac16b8cbd0976))) (q (q (w 0x61c0c288c30eee 0x5ac506423d8302 0x6ac041870108ce 0x1b8c1d980791536) (w 0x161c12589b70a82 0x1d742f0823d11c2 0x1ddc16b80eb0ea6 0x12f425b88c303ea)) (q (w 0x61403a8bd70f66 0x14f20fac1870302 0x12f425b85e10496 0x116c3e1423d81d6) (w 0x72c28487c706f7 0xb5c075823d1032 0x1ecc25d84b70eee 0x6040c2807517ae))))) (q (q (q (q (w 0x23f469c423d830e 0x12dc11e81f50976 0x2b1c212855c8763 0x1f0c24e8a550632) (w 0x1fd40fa84df0762 0x8f43ec87491306 0x61465e84b7097a 0x7d63e381870302)) (q (w 0x12dc0258abb0439 0x25444a3423d8972 0xd441b786cd0776 0x8740e5802f073e) (w 0x230c0c58319101a 0x1e6458f84d509a6 0x18a447088a3047a 0xf5c3a487530ee2))) (q (q (w 0x2f5c0fa863d0786 0x12e418984b700ea 0x6140c381810976 0x2d6439e40758f66) (w 0x28466285db148a 0x61c21284391186 0x61425e8181096e 0x1e406b41f58f66)) (q (w 0xe8c0fa8277083e 0x17dc4198291012a 0x1d43b182a90ada 0x15b20fac1870302) (w 0x7d4461823d841a 0x61c0c080750ec6 0x1f242ac41f5830a 0xc6426b8cbd098a)))) (q (q (q (w 0x12dc0c383bb0826 0x62c25c81850302 0x12dc39e86290fea 0x230c05087b3097a) (w 0x1d240c08187030a 0x9de0fa80750ec6 0x31f421287c90555 0x61c26a8cbd104e)) (q (w 0x61425e8181096e 0x1d243fa818b0972 0x21bc40b88c88557 0x7d415587c68627) (w 0x25452141f584ee 0x32a4119835c84ef 0x7d438e82d70fd2 0x1d43b1856d1066))) (q (q (w 0x24ec4e986e28467 0xac40c28181030e 0xf9c3a487f503ea 0x6040c381851186) (w 0x15240f88bd08557 0x3b40d782bb0146 0x32a45e18ce511f2 0xb5c3f48bcb04a6)) (q (w 0x230c1f382ab0eee 0x6140c381810f66 0x19dc2b685891066 0x3b603a87630e92) (w 0x2af2119c2330eed 0x24411942ab8872 0x8ce07681f50e3a 0xe8e3f0807d119d)))))) (q (q (q (q (q (w 0xec61e180f1069d 0x1ddc16b88f907ae 0x7d438e82330746 0x2b400c80da8747) (w 0xc3e0c0830f0872 0x5643fd82430f8d 0xe8c361830f0dc6 0x61c0c082a902c2)) (q (w 0x3b40fa871d00ea 0x1d41e3870080eb 0x1b5421c866282b3 0x3b4119807502b2) (w 0x1dda03ac1f50e3a 0x23f41bd40ed87d6 0x1fac1eb83c30f8e 0x12f43d780ed0976))) (q (q (w 0x27220acc4b700ea 0x310c16483b30496 0xb8c380847901f6 0x3b43eb8159059e) (w 0x1ebc0c281870302 0x56625b8075097a 0x2f5c0508aa90d45 0xb8c38080fb01e6)) (q (w 0x1d4076835d059e 0x61c0c281591186 0x3ec21f41598302 0xb8c32e87010f8e) (w 0x1c9c1ae87530d22 0x23f465e87c3093a 0x1d425d84b90c7a 0x1d8c25b84bd0fb2)))) (q (q (q (w 0x6140c0818702b2 0xf0c41187c682b3 0x11e4621415982b2 0x3b60ac80ec83eb) (w 0x1f1a0acc3d5174d 0x1d40ac87d706da 0x8ce0c08187030a 0x2f2c38e83450eed)) (q (w 0x13540ac818b198a 0x8cc3df863d0ec6 0x60425c84b71186 0x222c03a8185030e) (w 0x11e424c41598e92 0x51402f87250467 0x1ebc34f842501da 0x56403a84b7097a))) (q (q (w 0x2054094829080bf 0x2f5c3218cbd032a 0xb3c16b87770b02 0x1d8c3a488f91116) (w 0xf5c03a80ed028a 0x61c0c0805f0786 0x34743924159830a 0xaa6076814500ea)) (q (w 0x3e404589150231 0x34745eb814f0dc6 0xf0c1eb80ed028a 0x11e40c281870302) (w 0x17c03a81590552 0x1d2431488cc80bf 0x3b6209812680eb 0x19d20acc8230e45))))) (q (q (q (q (w 0x1064076418184a6 0x3b61d980950632 0xc5a0c2cae50a7d 0x17c3ff418780be) (w 0xc3e02f89948553 0x280218bc05f105d 0x17c377437b80be 0x62602f81888747)) (q (w 0x2e1a1ebc05f0e99 0x17c4c743e780be 0x106602f882c87d3 0x29fa256c05f1651) (w 0x17c1d744b780be 0xce02f8032875f 0x31c225cc05f1339 0x17c58244bb80be))) (q (q (w 0x130602f8a1a897b 0x33ca033c05f00cd 0x17c48b44c580be 0x135602f89ee89a7) (w 0x2c3226bc05f12c5 0x17c3a2459980be 0x16ee02f89e88b57 0x1a2066c05f0199)) (q (w 0x17c53c406980be 0x17e602f87608bb7 0xd0230dc05f1315 0x26c148405f80be) (w 0xf6c54a83c08683 0x11c1908a4f07da 0xf06326838f003a 0xb221edc5450a7d)))) (q (q (q (w 0xbda31ec2cf1326 0xa64086464194ea 0x1db450e8cc88c87 0x37c27f81cb03aa) (w 0x19742c385ed0262 0xbfc2df85c51002 0xb3c41244ff8606 0x219c3b685530596)) (q (w 0x13fe27f821b0396 0x154e3c180a10b21 0xbfc1e181d5052d 0x16fe3b681d58606) (w 0x37c22b80ff0f09 0xc0418189588b8b 0x1a0e57785e68cc7 0x1b0e18082ff1635))) (q (q (w 0x1a0a331c9910cc5 0x1a22341c2ff05fa 0x253a344c3010606 0xa3236ac30305fa) (w 0x198431846dd9262 0xc0c17f86e38ee2 0xb3c49946ef8f1e 0x171c41986811082)) (q (w 0x65452a86550bee 0x1e3c11d830305fa 0x137413a87f68cab 0x62c0c688ed0aee) (w 0x9d63c7872d0f0e 0x23b44d381b71855 0x149c03084dd0d72 0x8742ec802f0cda)))))))) (q (q (q (q (q (q (w 0x1e3c11d828b0dba 0x1b342878145094a 0x6de3a186550f16 0x199c146887713ed) (w 0x6dc2e088011116 0x77c28785b504ea 0x1e1c0e581f30d9a 0x8ec15880030e5a)) (q (w 0x1e3432a878b0f1e 0x33b20dbc2cf0e86 0x23b44d386d90372 0x156c26e84250176) (w 0x92c29e85450ab2 0xa2c148828d012a 0x222c3fa8145094a 0x23b426e896e83bf))) (q (q (w 0x1fd433381df0316 0x7ce3c785c11002 0x36c14780bb0db1 0x213c29e80ed0496) (w 0x15642ae8545084a 0x12943fa888b0c52 0x1bc35c40bb828a 0x31640e481c300c2)) (q (w 0x86c0c5802f11da 0x8ec0db81f30432 0x19543c584a50f1e 0x1860a2878d0e86) (w 0x71c26e81c90175 0x77c0c5818f11da 0x8ec03082f30be2 0x19543c584a50f1e)))) (q (q (q (w 0x1e3c411878d0e86 0x25fc36a40618e86 0x1a2403040bb8f16 0x275435c40618dde) (w 0x115c017803d01be 0x185431c8713072e 0x1e143b8875d0d06 0x36e18082ff05fa)) (q (w 0x36c2fc84a50175 0x1842df878d0e86 0x36e030876d0cc6 0xbc01e88690d71) (w 0x185404a8713072e 0xbf43b883ed0d06 0x1e0c3a1830105fe 0x12945de40db81b6))) (q (q (w 0x1d0c14580bb8176 0x1e3434480db0f02 0x115a076c0610b7e 0x12943058785160e) (w 0x206c31c86d50f16 0x1b640b287710eba 0x1e0c2c880950136 0x1a24139878d01da)) (q (w 0x1d0c18082ff0b7e 0x3b606d878100c2 0x9cc3c680bb0aa5 0x3b438985bf0d12) (w 0x1d0c03080db0f02 0x21f436140618516 0x36e318878c8177 0xbf43a4898314a9))))) (q (q (q (q (w 0x3b63c7878b0606 0x23620dbc3d512e1 0x164438980950b8a 0x18418082ff0aa6) (w 0x70e3ae8639148a 0x18341978b15061d 0x7ce07681c303bf 0xcbc0f984ab0a45)) (q (w 0x70e07681c30c1a 0x1dc4330830301b5 0xb1a06dc2ff0f1e 0x36c0f389570b06) (w 0x19dc3b685350496 0xe5c3a48663005e 0xbfc17e81c30f02 0x185c03083010606))) (q (q (w 0x2dd437b40db8eba 0x1c4c0e1c0df01ca 0xc0417f86c308ae 0x26c60586d884eb) (w 0x154c2c88713012a 0x9d43c285f90f06 0x12943ae8639148a 0x3b406d83dd0eda)) (q (w 0x1e041cb802f00c2 0x185c17f82fd03e6 0x1b8c3c640618eba 0xc0c17f806101b7) (w 0x129442f40618f1e 0x13fa0f9c0610eb2 0x3ec38980d90096 0xdc134867d0202)))) (q (q (q (w 0x1d6411d81d50eda 0x7cc3c6874300c2 0x129406d41d58f1e 0xbfc0ea878f16ee) (w 0x3b403087590606 0x238443d807281b7 0xbf41f68753012a 0x1843ac830105fe)) (q (w 0x1e32076c0db0f0a 0x2954318878b094a 0x115c31b881b0cc2 0xbf4039874701be) (w 0x1e3c180830305fe 0x1e14030875904d2 0xb3c2a141d581b6 0x1fbc36c871303e7))) (q (q (w 0x1e0c0ea80af016e 0x3b6030875901da 0xc1c17e82730365 0xc000872d0f0e) (w 0x606d8785060a 0x2aa001c4a516ed 0x1d4c38988e110f6 0x421586d90176)) (q (w 0x1843ac830105fe 0x36c3c280ed0eda 0x239c3c540018f06 0x1b0c31b881b14aa) (w 0x34543c540ab8e26 0x1b6452a80af0872 0x18cc31b814f1036 0xc0c17f82fd0d86)))))) (q (q (q (q (q (w 0x1e1403087590602 0x3b43b6878f01b6 0x26aa057c0010f02 0x2dc02a826b11d6) (w 0x1d6401780af0e26 0x2be000878100c2 0x1e2c22b865314a9 0xbf443588e701be)) (q (w 0x1d64180830305fe 0x36c3c2878f00c2 0x2ac05780010f02 0xbf43c08001015e) (w 0x1e3c06d87850606 0xafa000c0ed0eda 0x162407588f50396 0x18542f387430c76))) (q (q (w 0x36c3c286c30c6e 0xbf400080ed0eda 0x2ae030875905fe 0x206c0558a550f15) (w 0xc0c17e86c30c6e 0x3b43b680db0f0a 0x70c3c240ab8f1e 0x1c4c076876d01b6)) (q (w 0xc0417f89990156 0x1bda055c0db0f0a 0xc0422b80e5067e 0x184c47086c30e26) (w 0x4055802f072e 0x36c3c282ff05fa 0x1843ac80ed0eda 0xbe42d281328003)))) (q (q (q (w 0x2030c5f70b3a 0x24a428440018d12 0x1d5439e836b0fb6 0x6f4277830b061a) (w 0x12945d5818f0de2 0x9ac0c1858c8157 0x694252884303d2 0x1bea057c18f0156)) (q (w 0x1f6c39e40b784d6 0x2dc05786cd081e 0xdaa055c4a50156 0x103c42281870656) (w 0x193a057c0ab094a 0x1474649822902fa 0x1b34135836b0732 0xc34055840f108a))) (q (q (w 0x2be25280af0df6 0x2de1958365030d 0x2ee1d183d30661 0x129405b869d0616) (w 0x2dca05bc6ff0156 0x312c0f4818900be 0xe64136826b04ca 0xc3418886fb0d3a)) (q (w 0x2ac25286ff016e 0xc443aa405f815e 0x2de057805f0a06 0x2ae05b80bb0155) (w 0x17c281830b0ea9 0x2e240d340bb815e 0x61c11282011086 0x2ac1cf84a50e7a))))) (q (q (q (w 0x2bc02f85030176 0x2e2462c405f816e 0x129405b805f0e7a 0x104074813080bf) (w 0x2be17281ec8157 0x92205bc6c5075d 0x1fea00dc01b0406 0x14d205dc24302a2)) (q (w 0x1df206dc4c9083a 0x225c55640e5800e 0x63e2f5849881db 0xc641978603024d) (w 0x6ce0aa8644834f 0x12941e983c50745 0x70e532877c837b 0x10a0eac8230f3d))) (q (w 0xb1c3be40438002 0x10c10f81cb0566 0x1fec1258271110e 0x1cec3b484f3051a) (w 0x222c0ea88230f8a 0xb3c3b888a30e92 0x4386ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1058472918307430514),(2,163425616602537183590800769030),(3,102816619552880),(7,93702598165046504173453352),(8,59485062437019639940397353020015870024),(9,10551893420373096783894),(13,495233143879352531547608719500),(15,747805852612901954708832616486),(20,1277980),(22,47758325767883441664434204),(25,69823546729544850863652978),(27,102816619053134),(28,711647913478316047),(29,10551893412126692392977),(33,1035941176207073312),(36,995415378846400626),(38,193138595101796550231355113478),(47,129208120197234),(48,15975668589028874379286),(50,12214255649),(51,113811332997265),(52,48362825751357527879164040),(53,981886980864598043),(57,842273745968218226),(58,932323194030407702),(68,23878314290927109606203414),(70,534846620821112814623561818262),(71,990894734506721437),(72,14429937823),(73,968376734893424754),(85,10551947481160811274251),(87,102816485187738),(91,562081301574764766021884788850),(93,7583555601),(94,2292177234606626555610944575389727),(95,14429650968),(96,7718404188),(97,134155586125907),(98,34758794277445106609111062),(99,203417369460786),(100,10469253145),(101,7637776292119451017247),(102,5903665252850925150345),(103,12483739702),(108,86871888511009),(109,61484056442545548688442607980019204146),(114,100617058910266),(118,569514684466311547505743290383),(119,222849156487367541195838406662),(121,103366643671197),(130,127007485706326),(133,118761685704818),(134,86871888756769),(135,517976086736068650),(136,100066095161398),(138,6936818032816577216652),(141,990895282853224588),(142,517946396431958042),(143,7718445159),(147,1753174),(149,70730646877534465519370282),(151,14832001084),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,986406528108871734),(156,3911169165216524091398),(163,85772108693537),(164,1414224295265525810),(166,846820508149126327687409426454),(169,8634067138824910782578),(172,86864572973086),(174,10671595673),(177,102265051283517),(188,7718404173),(189,14905419600110310195234),(192,1666395089549090871),(194,954878582408495218),(195,14228750536),(196,12081004712),(199,134704671465632),(203,2176927492972508094490),(205,1040456322385240206),(206,10847144907794660253702),(211,8523328116583991533599),(212,571992982581065577735075782771),(213,50583642456090),(216,11438017253681453203506),(217,175925820104729),(218,120960977199218),(219,1058466322848104562),(222,129208120172658),(225,175934343610400),(227,127008761127078),(228,1908873),(232,69823362131476081516896302),(234,113254932537376),(237,247605539200129040543652315146),(238,120409074098346),(239,129208120172751),(241,571992983282041853086264336499),(245,1053944570674798635),(247,134155116961906),(249,12683829273),(250,120410617634973),(252,1414190210337841178),(253,2176940998273362272278),(255,93468018745393),(258,517946396431876118),(259,1040449725315539089),(262,1950106471098531871),(265,409860004838113311),(273,846853145309220564802562342919),(281,120411020066973),(283,156546838469044241108743050036491812356102),(284,2914855805465093472273),(286,47832447107103),(294,1017933926738837618),(298,15435980888),(299,34458075451054643992690728),(300,1378164162030895155),(301,12282405017),(302,100615985537169),(303,100617462112370),(305,355810211233259546),(309,12282388594),(310,12550824050),(315,87421509443607),(316,8523229028602338467990),(317,12215099446),(318,1040455772025569327),(321,118207903113366),(323,517972787932479526),(324,53171411991295245658427545308035973154),(329,247723820377620494),(330,109415424415380112696762410),(331,58830449360938),(332,6899870500373311791134),(333,69519949954314326900072490),(336,12483526688),(340,119311441690777),(341,118211594150041),(342,3154378769),(352,1053962723153895598),(364,1414162722278776874),(373,14698127474),(374,414381198463688733),(381,12215115830),(388,517967839459205205),(391,14564384972),(393,11806181940994685222934),(394,8486322008206566809616),(395,127008761249990),(398,1396172513025007638),(402,819738702582046743),(403,12027736546106405347334),(406,1612345298024849481),(409,1035946675981107400),(410,60149335686491133622616095),(411,103911634378859),(412,8670960626971792859293),(413,3357573164031870754841),(415,12282224797),(416,1396163716931960857),(418,571992982581097104582607364211),(419,963872585039945786),(421,62569475050789542951002254),(422,1950106471098482719),(423,96217939001489),(429,4243233072146943696927),(430,491552),(431,522465391034163225),(432,12175328519691929477130),(435,11437499287489785290777),(438,7785554023),(445,14564294809),(447,1630431714076123171),(448,15906595021),(449,279807093565316661715614892066),(450,69823841746828046554751146),(451,481935193746874447),(452,4243165501108223623194),(455,17594266632214),(456,62129588420650),(457,70730683775565250262589585),(459,1504245711217672206),(462,113812741644303),(465,1058472920253874290),(471,6936818041063652671602),(472,87421711687726),(475,995415378779332723),(476,777520040665260331767813251119),(478,13356375013869389955087),(479,1522279351986061395),(480,18943588250979731433760804757630607382),(481,1425454),(483,262173),(484,120410819158130),(486,14295916658),(487,120410953375858),(489,14430134386),(490,14698569842),(491,121510733349021),(492,121509457936414),(493,115460667252850),(496,1540278906014588953),(498,460562359671187540424050270239),(499,8523382168583801094294),(500,995413729243398294),(501,483360),(502,47834259308566),(503,69521277926230652866912298),(505,121510330515570),(506,100616455323807),(508,12765845015779298992207),(511,981870490875019297),(512,963870386419859479),(513,468422194767519782),(514,113647513509919434833010742),(515,11142315338119445266446),(516,108203104115611853010952271),(517,12618036865563303231567),(518,1540279456911474710),(519,129207784546474),(520,103371201042077302919839766),(521,1540278906820018198),(522,1040432681274695731),(523,120960977158295),(524,986406526230118514),(534,11142481997694742421518),(535,265742616732360726),(536,12550840477),(538,968391028141899890),(539,63228093095965),(542,93698613920561149874987046),(543,940943845724080294948726726754),(546,483376),(547,981871590655082529),(549,238047958712342),(550,87971601817753),(552,1558296054712647754),(553,409870999954382877),(554,1558296054712582170),(555,1558295504352788506),(557,63229502775356),(559,15168397426),(567,4169446096402129739835),(569,247616118703174372530829410332),(578,65289410557456870878118033),(579,14020579458185006104635),(580,8634058098081557733406),(581,856725237389422652494229135419),(582,303),(583,927825092095434830),(584,270246216292581401),(586,8043618172539943247899),(591,194620672491619),(592,194621209362531),(593,194621209395299),(594,129208120270962),(595,15705358563),(596,15436898419),(597,15705333875),(598,986399382491603098),(603,986407629835854027),(604,14832853192),(605,121510599254173),(606,14832697501),(608,103916399558813),(610,98967926169768),(613,83566574952471),(614,6715326495137976279063),(615,13208332681419566997542),(617,842274846687944858),(618,1040451924674601102),(619,1058472920589369458),(626,1612345298024587305),(627,7584022601),(629,13282160193960348811304),(630,124258908258418),(631,15638003880),(633,1035927977369919527),(640,824246703410585742),(646,3959816224),(649,571983612963129055019895357466),(652,1058472370632253645),(653,15906717868),(655,1360149213027287054),(656,245138424829987260424484356106),(657,127008761389254),(660,8375664083211111284851),(665,2213825479221526577166),(667,923324245609709713),(668,124808731189362),(669,127008157278374),(670,134155586650226),(671,134154512908402),(672,1099002567986659442),(677,4243233075995502854223),(680,788217906391629969),(682,102815746965618),(687,1035946125620854898),(689,463901001343385614),(690,15168135282),(694,432),(695,8043613682685285965914),(696,1058466322848276639),(697,1769950939722104838),(698,1787965338231586822),(699,14315123789751604543522),(700,282280554242613596177798856738),(701,1823994135250550790),(702,1842008533760032774),(703,15089887040847405711394),(704,986391685037818015),(706,3837386676579804241942),(707,3514655),(708,3547451),(709,86871082532894),(710,124256894992498),(711,711647909988532254),(713,3383583),(715,3209981194294905790490),(716,120410819068061),(717,1058472916629209118),(718,3547423),(719,3318049),(720,14499591230488700059682),(721,126037084249176273226006554),(723,128653464543262),(724,13355951674954057736271),(725,127008425828509),(726,3186983),(729,3187043),(732,14905446625006609326090),(733,8006594077804106776721),(734,10469253151),(737,118209782366374),(739,3547439),(740,3186995),(741,14698537165),(742,34456821090472030252384262),(743,3187015),(744,1053921485226065969),(745,3383607),(746,175934411194400),(747,70729761325728686972256298),(749,7933018773990558343304),(750,842274297670320242),(751,62678270173213),(752,32989308665882),(753,117570471175457090184601610),(754,4169428069906576171030),(755,12322780866295170981919),(756,2332724718724998253256490438705158),(761,10884029392041627942946),(762,216190376380383246),(763,3547457),(764,124259512541298),(765,175933538312252),(766,927843787484307514),(767,14942313105852063088706),(768,10551929453568162258970),(769,396364600662482975),(770,15052993570294320398402),(771,14942313108601580388418),(772,118761685926041),(773,8670987648569691291822),(774,127008090284239),(776,175929444229167),(779,3514703),(781,121510733488343),(782,1035907085977788447),(783,10551893420373029634070),(784,481918149437308975),(786,8634004010904221769771),(788,3449175),(789,1441254145943535646),(791,108211921663782136048042022),(792,1630365194696540234),(794,70730203939503914644856911),(796,3514715),(798,93698650796019503876988959),(799,120410952949793),(800,11806627855084101566494),(801,6899870500374049988638),(805,1058448728514576498),(806,17594266599438),(808,1062178850905948235338357096462),(811,7969961801733878521992),(813,86871620321313),(814,3416427),(815,981863889644036125),(816,3481963),(818,126457998663854),(820,14942159963120948469775),(821,14496825437),(823,1053945128820097138),(824,1040455770481934478),(825,2213825487468602064910),(826,203417369329714),(827,3449203),(828,128658296356969),(830,1053945129088696474),(832,175929444237359),(834,128657021952174),(835,91268995489841),(838,203417369329699),(839,120960708771993),(841,63228496011351),(842,16617195862012337906097615701350277143),(843,108207347285611608764243998),(844,481918149437284378),(845,1414180314733232159),(846,8707921672962785788108),(847,942168),(848,10551803340134145040406),(849,3691397142),(850,124259042738290),(851,63779258458189),(852,12765556771658379026443),(855,13208904686951492796474),(856,8154172528493234233375),(857,86871888822305),(862,47832447205401),(864,777520040665255825968759955489),(869,927820695592099855),(873,103366643671154),(885,4243233054552609906714),(886,1017933926604423282),(900,986407080079966322),(902,83572548304929),(915,413),(920,950360),(928,950376),(931,1017914133046280306),(932,420),(933,111611974123661),(935,120410080764018),(936,120960977182834),(937,416),(942,428),(949,1441214006319906845),(952,424),(959,1058470169796796570),(968,103366643630194),(969,65894353303266140340469810),(976,1017916332539568242),(977,7261682063566961941832633420562511),(978,1666451723256750181),(979,8671010163818981802098),(980,3959832618),(981,63779392733266),(989,12683968544),(997,13577857567431432994846),(1000,103367400792108542871592982),(1002,7852679280),(1006,63779258556504),(1007,196819561537571),(1008,102815008792726),(1009,3383655),(1010,270233571908861974),(1011,846779546565165170),(1012,517946946456313882),(1013,4026925088),(1014,8633918500793740501106),(1015,12617998487),(1016,113813010899089),(1017,7718273084),(1018,3449209),(1020,6567554351181762887706),(1021,393248),(1022,986407080079573106),(1025,1693417239149863000),(1026,8486484160886587252763),(1027,62126366777376),(1028,409860003831472150),(1029,517972787932512298),(1030,26391433527334),(1031,852056),(1032,1053944579131490446),(1033,1035948325248549047),(1034,463901001410535438),(1035,3288653839),(1036,32989308600346),(1037,3481959),(1038,70730646931632093518160014),(1039,13892698187),(1040,25840603807761),(1041,7583686688),(1043,7584145496),(1044,1657386792527921199),(1045,13893189703),(1048,990912328974811250),(1049,3547447),(1050,101167351930994),(1051,1099006964489633906),(1052,16375799922),(1053,129206509478030),(1054,129758144512043),(1056,11142297321521979711530),(1057,124257364795506),(1059,1693471117836968048),(1060,175929444130848),(1061,85769423659067),(1062,13892698183),(1065,1558295504352813130),(1066,86864707313694),(1067,995410978652020850),(1068,846820507706404471567714803734),(1069,100617260548135),(1070,108205613165563492789141574),(1071,124259512279154),(1073,14020246135189141282905),(1074,1040440377856114857),(1075,11142315338119512449038),(1076,87421241925774),(1078,1035948325181448397),(1079,21475319856),(1080,16443408569),(1081,116009215451286),(1082,4243233067197262110767),(1083,1657386792527454249),(1084,109415424419900207481585771),(1086,347),(1087,118209849516146),(1088,30226244894692669781458960),(1089,381),(1090,932341340871843994),(1091,14315123789751940145186),(1092,113254932553775),(1093,3449143),(1094,1040432130981740587),(1096,1540347076876484630),(1097,96768164479022),(1098,3416379),(1100,86322065391674),(1102,62129588371516),(1103,127005942538286),(1104,355810211233259542),(1105,3481903),(1106,12617969311018801094687),(1107,15167873138),(1108,103366643654770),(1109,15532671977602480005158),(1110,2629943),(1111,247724370334834713),(1112,2810167),(1113,100617193644201),(1114,29058531360),(1115,8782530966338483356790589680271374),(1116,517963990765346838),(1117,7505070978810781734718419558088734),(1118,287),(1119,1040432131183337622),(1120,3416445),(1122,14315123807345938333762),(1123,103366643802285),(1124,17044175241230),(1125,102815075917977),(1128,986391133402873998),(1129,66800125195689629997736072),(1130,311),(1131,34155844167298768662126626),(1132,932341340804694166),(1133,113257550340174),(1134,2213825487468333629454),(1135,120410952958111),(1136,3416411),(1137,842273747041992818),(1138,1058472920119394418),(1139,127008023109774),(1140,1896072624640409638),(1143,851275448067432584),(1144,114856623742925004478046237),(1145,846779546565034098),(1146,1040432130981970062),(1147,8486484121853924925523),(1148,491568),(1149,7583793199),(1151,7018293144695921463842028973703194),(1152,128653330300989),(1153,1612350795918393382),(1154,8633787858466026315806),(1156,113811198836895),(1157,14430150809),(1158,8486340030308973068315),(1159,409860003831472142),(1160,102816686727321),(1161,321),(1164,8523287577596651708530),(1165,32342123373969347006685210),(1166,1445719259778662482),(1168,1053962723153895575),(1169,63777848918048),(1170,63777848688669),(1171,8486484158686758821927),(1173,126037084249175721389563930),(1174,8671005645374336917646),(1175,3039543),(1178,87971601817750),(1179,102816753819802),(1180,1040455772025577647),(1181,206715904253977),(1183,981871589849776161),(1184,1035891143730880611),(1185,264949393987766175309473579014),(1186,517964540790104090),(1187,12765664862997775466522),(1188,3416435),(1189,124259243876466),(1190,10551929466763308425241),(1193,129207314800782),(1194,206715770167384),(1197,120410953302203),(1198,116009215451290),(1199,129208119681138),(1200,120960977617083),(1202,96218677321870),(1203,29058621488),(1204,127007486189710),(1205,788222854663643278),(1206,1040432130981847154),(1207,13873608930221841948720),(1208,1058466323049865370),(1209,11678122033),(1210,120960977658043),(1211,9664077871),(1212,170435509936150),(1213,1711429987989159996),(1214,115460667228248),(1216,100616455315570),(1217,3449191),(1218,3154321425),(1219,108207347321666798088405022),(1220,837756402579406875),(1222,100066027610166),(1227,12416557208),(1229,1396163716932059167),(1231,1441281085925613600),(1232,206715971362841),(1233,1540278906819698713),(1234,8043618185727237677083),(1236,126456253759655),(1237,1035928531555958934),(1238,1035928531287408799),(1239,7583563793),(1240,2028404386284037923462673126735878),(1241,12550750240),(1242,13208386732862775025702),(1244,63225878470678),(1245,111833681743350910123655184),(1247,391843406298734618),(1248,819718361616703510),(1249,10551893411576601034759),(1250,1950137811005202463),(1251,175929444229161),(1252,63779392602162),(1253,1058470169796755610),(1254,4243165518152532975645),(1256,927840490828922958),(1259,927828394858102817),(1260,7707600405823136681204134921601052),(1262,1777779),(1263,12550660249),(1264,129207314800838),(1265,517963990832963606),(1266,120410617782426),(1267,63779258589244),(1269,1035952723563503758),(1270,61057653792539602598674478),(1272,1058472920723611849),(1274,247615514018881117783834509318),(1275,282280554353321082217820389410),(1276,21475098653),(1277,986391685037965471),(1278,7342524800849396482188),(1279,2028466291749516060052333485178886),(1281,12765628834200219279389),(1282,86871888494625),(1283,282284484801080869710603763744),(1284,1040449725517127830),(1285,788217356233130129),(1286,66497783078335928956305556),(1287,16375832690),(1288,129207784677578),(1290,21475270688),(1291,486447589735653418),(1292,932347937874485393),(1295,8043708259925788049435),(1296,87971601694747),(1297,708167596824432720079648669710),(1298,104576031409769848825667615),(1301,7018293144695921571928420030791706),(1302,34156176267245487659581474),(1304,1053962173465329862),(1306,1548320),(1307,121509928083654),(1308,15053052125886106165314),(1313,87421510402081),(1314,3514711),(1316,14765744330),(1318,118210788794518),(1319,463919145969901590),(1320,120960775823505),(1321,833266547921461360),(1322,1612350795918622790),(1324,13872987458213015068702),(1326,265742616665210905),(1329,7708107965168621571774659590324258),(1330,21475319840),(1331,14161477815),(1336,1058448728716075162),(1337,208923651702844),(1338,86871082672158),(1339,2028456387322359838346025126608906),(1341,842272098311438490),(1342,12618090910408166268998),(1344,127008090284233),(1346,1842027227269890082),(1348,986391134678106271),(1350,927828392173494287),(1351,7933045805483725889684),(1352,12483526717),(1353,644071375254183978),(1355,71335294344911141847285920),(1356,1035941171509780551),(1357,1558295504352436253),(1358,8486322015906839584791),(1359,1540347076943732758),(1361,8670956105225994879034),(1362,113260167282749),(1363,129207783759947),(1365,95667175784480),(1366,8486430115490425069607),(1367,711652309981650974),(1369,199018786078797),(1370,2028466291749552967052931537059846),(1372,108202661326189092844003375),(1375,896303953507817708089764036648),(1376,1825612478804273427332050008104975),(1379,14497276102),(1380,1666456668710273139),(1381,120407261962393),(1382,824258249557745814),(1386,463918595676774422),(1388,120960977617053),(1390,1630361895557636173),(1391,8634112154473641828406),(1392,1711431087903563868),(1393,127008761258150),(1394,16443408573),(1395,1932087675817869326),(1396,842269349196734606),(1398,129207382008015),(1400,15772377293),(1401,32342566095827116572925966),(1402,127008761110694),(1403,14021219025408796532796),(1405,4243215057748501389391),(1406,91812912316438),(1407,102816619479190),(1408,122407096840658888262115334),(1412,86871083188257),(1413,7600878300365559554063),(1417,526977238139502632),(1418,129206509478086),(1419,116009215451293),(1420,932332544577454225),(1422,129207784661199),(1424,932333094467485841),(1425,1035947225669820618),(1426,120960977592525),(1427,846779545021571226),(1429,118761685901513),(1430,127007486197961),(1431,25233875048),(1432,206715904467047),(1434,15089945614031377539106),(1435,10551929453568162258958),(1436,13893156879),(1437,63228495937586),(1438,127006881923177),(1439,11678122016),(1441,86446239720618525666967639),(1443,129207314800791),(1448,127008761372879),(1453,8117414171977224265882),(1455,63227824668704),(1456,14905419600110645796898),(1459,102816485294234),(1461,203417369460818),(1464,1035927981598785678),(1465,1044962122311000233),(1467,127008761110703),(1469,8670987648019868377263),(1470,1040428282691272873),(1472,66498447071048940483936400),(1476,16443408553),(1478,63228092874781),(1483,846779544954421390),(1489,1040432681274695830),(1490,932345739924988058),(1492,16443449524),(1493,1040455772025569454),(1494,118761685475478),(1495,134704671662240),(1497,118210050654367),(1498,1058456975590146147),(1503,255045873673483133110347685898),(1505,111829918476942290041921591),(1509,1396179110363324454),(1511,977399330801049742),(1512,3652689537967054733318),(1516,6973639401789924311054),(1517,128658095923411),(1519,120410684514446),(1521,10469900349),(1525,1040450824827379878),(1526,981870488190181403),(1531,1040455773099507878),(1537,101716571013289),(1540,842269349196808334),(1541,87421443293326),(1543,224308023312483),(1545,118208238706845),(1547,1053962723422486682),(1552,2028466291749516073564784185065478),(1555,1058470170803527855),(1559,121510666248348),(1561,1657386792527913008),(1562,1657386792527913007),(1565,8043744286519219970071),(1568,12765628834750780792858),(1574,108202698242195238399959087),(1575,224308023345251),(1577,103916131229846),(1578,100616052662429),(1580,127008760987814),(1582,96217938968721),(1583,129207784276138),(1584,1035945572240769113),(1595,124806650757288),(1598,206715971575911),(1601,990912328102273181),(1608,12618090910408098652182),(1610,103366643867802),(1617,1040418382992457758),(1618,62476068841212464937440357968072998946),(1619,66498483964537087903039633),(1620,1396179110363324438),(1622,409871001766641678),(1628,963870386016215063),(1632,247616118481759394950677610502),(1633,100949106358957323512569887),(1634,1396163716931960863),(1637,175925887229977),(1638,1396146124410445865),(1646,1035914785915191329),(1648,14497276083),(1649,128656685768782),(1650,111829881506892948957519927),(1653,129207784399023),(1660,108203104088588605979025455),(1661,1693482118187745386),(1662,1693479916211699770),(1663,1053944574902657067),(1665,7600896314764337471503),(1666,98967590600816),(1671,1040455773166624918),(1674,1040450275608486038),(1678,120408805474463),(1682,927825095786635288),(1683,1053959970750283865),(1687,118210050850999),(1689,1360149213027319846),(1691,8634112174271495790734),(1696,116010759012502),(1698,118210050842790),(1700,62567150450249943745183770),(1705,91277847339953085911261215),(1708,120408805466145),(1709,109412029908202684592807978),(1724,1414189110826254383),(1728,134704738787513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cfc0f4c05110d1 0x222c2798291012a 0x7b63b4820f0e92 0x19a410f80210261) (w 0x2d840f681590bc6 0x6c41488271110e 0x1fec44588a30b0e 0x1d243b8875d06ba)) (q (w 0x1cec3e2820f09e6 0x2f6a0d8c0010ed2 0x345419782a9162a 0x49c5048d0f0dd2) (w 0x193459b8095012e 0x7b63ae85870ed2 0xa342f182710aed 0x7b410a803f0522))) (q (q (w 0x1fec4458231046a 0x1cec3e2874906ba 0x6c600081b10ed2 0x1c340a78a190e45) (w 0x85410641ed8dd2 0x284326856d0ff6 0x132419e85568403 0xecc29f420389c6)) (q (w 0x115c00e8cc0842b 0x109c4fa8cad08a2 0x92600083bb0852 0x5c40bb84cf0e6d) (w 0x9a60008a7684cb 0x35a139c1650649 0x10e40b58657038a 0x25cc10d40d78116)))) (q (q (q (w 0x1c1a0e2c3c30d96 0x4c42c985ed13f2 0x58c1ae42758e46 0xaa610789aa82c7) (w 0x3fc15fca0502c5 0x157a07cc0f90206 0x20403d824d13d6 0xbce003867c849b)) (q (w 0x262217ec4791409 0x1c8c17e838f08f2 0x118420c80950166 0x14fa17ec3d501f2) (w 0x165412588c114e6 0xb7405086a103f6 0x119c23c8707140a 0x3e423087230efa))) (q (q (w 0xbf617e87ad07aa 0x1c1c0aa8acb0dd1 0xf542308479028a 0x1df416b835d01f2) (w 0x220c2b442fd85fa 0x9ac29f82d70a8a 0xbf43b442ff87aa 0x119c17f877c85fb)) (q (w 0xf5417e80f908c2 0xfc457282c885fb 0x118417e826d0a7e 0x13aa17ec3d501f2) (w 0x28140fd42ff8cb2 0x10dc38341fb8e0e 0x1df4230846708f2 0xc0617e808501f2))))) (q (q (q (q (w 0x1182181c3e71025 0x3e403e89e507d2 0x6940e34305810a 0x7ec39143079746) (w 0xc460fa870683f7 0x258423382fd171a 0x7d60fa8a04865f 0x1f407c88d9065e)) (q (w 0x266a197c0850602 0x1b221b2c7491116 0x1c8c4688051055a 0x4f40fa436586ca) (w 0xfa43d6436b828a 0xcbc1e1836b06ca 0x27944b0807d0496 0x21418082670ed2))) (q (q (w 0x284326432f81f2 0x26ca1b2c723151a 0x1f4042830106d6 0x59c09e43c581f2) (w 0x1dc445181c506ca 0xf140e581e70786 0x99c3b4807d06d6 0x3e4042832f182e)) (q (w 0x71618287ad0602 0x142c16e85890291 0x14d438383810cf6 0x27c424d84ad030e) (w 0xecc17e877d0c16 0x52607c84590796 0x8c182c56109f9 0x7dc0c6819317a2)))) (q (q (q (w 0x252443384070a6a 0x272443a88a30cc2 0x1bac31087710ea6 0xbc0a487d319fe) (w 0x94c1d98459073e 0x7de1e182fd0efa 0xbf44b884ab1755 0xdae07c84650732)) (q (w 0x1df41c0c26705e5 0xdac26d818b080e 0x11941e1802f0732 0x1dc445184ab0fa6) (w 0xdae17e80f912e2 0x2a446bc852b0ad1 0x13543be846708f6 0x1d4c14b8691112a))) (q (q (w 0xf0c1b58cff0e4e 0x1f4c232835108c2 0x3e44b8838105fa 0x2e9423c82be878b) (w 0x127414b8cff0786 0x3e44b887d30f9e 0xe6440843dd85fa 0xf741e28939034a)) (q (w 0x11941a884610702 0xbf407c89710956 0x25a41eb884a8733 0x1df407c846106d6) (w 0x118c1a8830486d7 0xdac1d981f71392 0x33fc31087710cc2 0x1df412980f90fa6)))))) (q (q (q (q (q (w 0x25c20fbc3c305fa 0x3e40fb8aed0292 0x52617e877d04a6 0x1eb41d980a100e9) (w 0x1fc46c872307a2 0x127459d407581f2 0x1d43b483070f9e 0x12ac3e9807f0766)) (q (w 0x1faa0fbc2fd12a6 0x34117804d02a2 0x76415982870452 0x2044405818b0396) (w 0xe0418380e50f9e 0x1c8c107838d0e76 0x12ac3e9807f11b2 0xd4417e80f912a6))) (q (q (w 0x396000802f03ee 0x72c40589690f9d 0x1da4129877d059a 0xd8c0c381f701ca) (w 0x1f4c04283cb06a2 0xbf407c802f12a6 0xa1a072c02f073e 0x1f3c408818b109a)) (q (w 0x1d43b488bf000e 0x21417e89530fa6 0x1f543d5407580fe 0x1f4a0ecc7cf093a) (w 0x22fc25481d9163a 0x1fc04283b305fa 0x394584864c83b3 0x1da4050807500a6)))) (q (q (q (w 0x3e446c872303b2 0x1d61e887ad00fe 0x1d402b89530d09 0xb3c03a8aaa80af) (w 0x396042805713f6 0x1a144a9833513c1 0x14446841d98766 0x34142948a1083ef)) (q (w 0xda40ee8aed03fa 0x3e41798c9518a6 0x776042807f05fa 0x11e429b837b14a1) (w 0x1c8c0ec8a0503da 0x1e403f80f903ee 0x1da403a83d10f5a 0x290c07241d983ba))) (q (q (w 0x1fc07c81d900ae 0x52440a87ce80af 0x39602b80750786 0xf0c0178bdf0071) (w 0x123443341d980ea 0x27820eec3c30fa6 0x12a43b482a309a2 0x25dc0ee860b01ca)) (q (w 0x1d41e1808500fe 0x76417e80570efa 0x1354017840681cb 0x1fc15186650316) (w 0x1f4c1e180850796 0x1d43b888a30efa 0x250429a41d980ae 0x7643b482530292))))) (q (q (q (q (w 0xecc3e987531292 0xbf402b877d00ea 0x28144c482748293 0x144254832b095a) (w 0x254c30589e1005e 0x15c072814906d2 0x15e17e80f900ea 0x94c3d440758732)) (q (w 0xf0c67f80750ed2 0x3e402b897105fa 0x2bf440840758efa 0x25c446c8055012a) (w 0x94c03a80f900ae 0x1df203ac2fd0efa 0x39617e80951372 0x52604b814f0409))) (q (q (w 0x394043808b0dd2 0x1d4391877d05fa 0xafc07c80570602 0xe643b4407580ea) (w 0x7d203ac05700ea 0x1d402b81451212 0x3e416482cf06ba 0x19f2072c32f00ea)) (q (w 0x25c40728075038a 0xb2202bc0f900ae 0x28d403ac0f9038a 0x1ba40aa831081cb) (w 0x76446581f483b3 0x2cda072c0e5028a 0x3520ecc769140a 0x3e417781690b76)))) (q (q (q (w 0x5a600a817d02fe 0x15b44e2807900fe 0x1c8c03a894d0dd2 0xf443d68a710786) (w 0x1e7c3ae858701ca 0x7620eec0f900ae 0x1fc03a8c5305ca 0x161c07283d10f5a)) (q (w 0xf0c54687230eba 0x79416641d980ae 0x29c40ee81d91a0a 0xb9c53d41d981f2) (w 0x28144fc41dd8306 0x77468282e50e0e 0x3e439385ed00ea 0x1b240d0896a83bb))) (q (q (w 0x193401d83c3005e 0x1d742c3879f06ca 0x1ba201dc7230142 0xec58481691996) (w 0x2842098a9903ba 0x1c8c0ec83810ed2 0x1fc1d98075059e 0x3941e887ad00f2)) (q (w 0x1d7452287270bda 0xfb201dc0f900ae 0x1c0d48a9904e6 0x1eb41d982fd00b6) (w 0x3e409e805707a2 0x7f40728bdf00fe 0x59c03a803b1512 0x39403f803b027a))))))) (q (q (q (q (q (q (w 0x1f3a01dc1c501f2 0x211a03ac79f15aa 0x2640d280610d16 0x396374814f0f5a) (w 0x1eb404c805700e9 0xf0c07287230dd2 0x1ba404c814f1142 0x1c8c17e80570f3e)) (q (w 0x9fc53340758f5a 0x11e40438119141a 0x3e415f808b02d6 0x39605381c50076) (w 0x1d2034c0cd00d1 0x1d2c231407581ca 0x46408b820900d2 0x105c045816b08f2))) (q (q (w 0x1df407c81fb08f2 0x5243b440e58076 0x94c05080e50dd2 0xec3be80750ed2) (w 0x1d63d6872305fa 0x15c07c80b50605 0x270202bc07507a2 0x1da439186e9012e)) (q (w 0x2a3c04582be81cb 0x1df407c805701ca 0xf440e282fd0076 0x59409e405780ea) (w 0x3e402b8075814a 0x51401d816281cb 0x34740b080571a3a 0x58446f40f980ae)))) (q (q (q (w 0xc940d987ad0e0e 0x39437480f91382 0xec3be87270bda 0x2eaa01dc05705fa) (w 0x58a02bc3190936 0x33fa072c0fd01e2 0x26a40cb89cd00be 0x55c3648a0b0786)) (q (w 0xaac0c587ad01ca 0x1df43dc829f0546 0x3f407880810e0e 0xec03a80df0106) (w 0xec3dc846d014a 0x39603a80f10e0e 0x1c1c01d846d0f71 0x150207cc07501e2))) (q (q (w 0xb742b4849b0a8a 0x52650583c31572 0x30842d981990c5d 0x52436483a9118a) (w 0x1f4c134895f0f9e 0x1154620835906a6 0xed434886391036 0x6ac393875d0ee2)) (q (w 0x1e7c15587ad139a 0x2943dc87c50e76 0x1df4041808101be 0x3c4383803b01fa) (w 0x3e4072876900ea 0xd4447840e58002 0xbb40e58cff0d22 0x37c3dc88190e4e))))) (q (q (q (q (w 0xf0c3be82dd0076 0x3f40b280e51212 0x3e403a80f10e0e 0x3960d2898080eb) (w 0xeec3b487d506bd 0x6cc38340f98516 0x17ba0a4c7270bda 0x52437441638b46)) (q (w 0xf6c4d0414980ea 0x4f403f807d1922 0x1c9c33f80f10dd2 0xec3dc875d148a) (w 0x1d460987ad064a 0x1da20b4c1610516 0x5260a48169067e 0xd720b4c1950681))) (q (q (w 0x1d4374815517c6 0x3e43dc41a98e0e 0x1da403a86e90367 0x1f8405987ad0162) (w 0xec0a4877d0352 0x19bc02f84f28167 0xa44386834f0786 0x2cc3c882cf06ba)) (q (w 0x2c43b4856d1066 0x3f40d487e1012a 0xec03a81490efa 0x3dc0f9879080eb) (w 0xcea059c0750e46 0x1ee4059877d029e 0x1d4391803b0167 0xf4c21c841e8293)))) (q (q (q (w 0x15b20d4c7ad0152 0x1c8c58481c5869a 0x1d40a486e90352 0x156c04183da83b3) (w 0x77604584250b76 0x23243be881710dd 0x1c9c2f680df01ee 0x1df4035831283db)) (q (w 0x20e20fac7270bda 0x62400a80d5031e 0x7d4218879105ce 0x331412581dd03da) (w 0x15b433f88330d46 0x6a405081d90e4e 0xec0a486e90116 0x1b20a4c0750e46))) (q (q (w 0x1b6033806f019a 0xf4c68282810a7d 0xa8c3d681b9132e 0x1c8c04a8099053e) (w 0x1be374826b00ea 0x42c43f8d810a7d 0x2d0a066c26b07a6 0x268c039862d0b3a)) (q (w 0x20e429f83b30106 0x1eb421587310a8a 0x1c8c01d86e9019a 0x5243b4826b00ea) (w 0x299423381628217 0x1df40358a0d05ae 0x14fc12d808300e6 0x1d4391803b0f72)))))) (q (q (q (q (q (w 0x1da4053808b04d6 0x61a0b1c10b0292 0xf3429b85bb090a 0x1d4584853f0106) (w 0x29c13581630116 0x58e08581490ed2 0xa944388ba9175d 0x5243b4883502c6)) (q (w 0x1ac52e410b8216 0x3343d641498efa 0x1c8c16b87e50132 0x1ac3be86e900ea) (w 0x51401d80750e46 0xf0a04cc10b02d6 0xdc16781cb0472 0x3dc47988e3000e))) (q (q (w 0x5b436481450132 0x2cc3b440998216 0x42c0b586e90132 0x26603a87230076) (w 0x1ba2059c3eb0ef9 0x1ee404a80a71172 0x45a085c0990076 0x22c0348087076e)) (q (w 0x1b240b689a30dd2 0x42c3ae82ad148a 0xf0c3dc83f70776 0x2cc07b8267000e) (w 0x1d439180990076 0x294c1738118810f 0x42e07b808b02d6 0x1b22047c08f055d)))) (q (q (q (w 0x1ba4047816d130a 0x34bc0d185ab0216 0x1eb405a8d451356 0x99c00383c3010e) (w 0x34447740878166 0x3dc174829f14a2 0x22c08b811b0102 0x96c0a280a700d2)) (q (w 0x2c24391814f0dd2 0x1212047c075010e 0x2c2404784bd0926 0x53c37480a70116) (w 0x21e03a8723010e 0x1f543be89491785 0x16ec45280f70c4e 0x1da403a8723084a))) (q (q (w 0x2641dd808b010e 0x1262047c03b0f72 0x5406e81bf11a6 0x560b582e71a0a) (w 0x22c3f780690229 0x3dc057801502d6 0x19ac1c440158116 0x1df403582d704a6)) (q (w 0x1d4391803b002a 0x2640b580870ed2 0x10e404787ac802b 0x2844f14015802a) (w 0x1ee421284390f5a 0x1da403a87230076 0x1262047c099010e 0xac08a40af8902))))) (q (q (q (q (w 0x248c1e182cf118e 0x1c8c58487d51042 0x119c364809900ea 0x22c04780af1702) (w 0x2840b580f7002a 0x1d439180870ed2 0x1df458482048057 0x1d439180a10056)) (q (w 0x5404387690132 0x641a48a4c8057 0x2a400cc65701ae 0x23c01587ad015f) (w 0xb2200ac16b002a 0x1d43918ce103e6 0x2d7c1678b5a8057 0x1eb2047c4250976))) (q (q (w 0xec0d940b581f2 0x1ba404387690132 0x23c01540d1802a 0x1eb40a7814901ee) (w 0xec03a872301a2 0x1ba404c80870ed2 0x3dc015408f802a 0x1ba401d84970292)) (q (w 0x23c0438769002a 0x1ba405a80750e46 0x2640438769002a 0x249200ac03b0f72) (w 0x1ee42368a050faa 0x1d401d80150e0e 0x21e05087e48057 0x12443f2806f0ed1)))) (q (q (q (w 0xec3918bed0172 0x2f8c03a802b01b2 0x9ac3fc406f802a 0x23c0438768811f) (w 0x11b403786e90352 0x2fb401580d917c6 0xec3dc80150e0e 0x250a00ac0750e46)) (q (w 0x4303406f8002 0x23e0008574810f 0x15f204cc0010af5 0x42ff40b58002) (w 0x35e00088c481a3 0x15ca06ec0010c09 0x453140f98002 0x45600084728217))) (q (q (w 0x2c0208bc0011459 0x45df41198002 0x58e0008ca48293 0x178a0b6c0010cd1) (w 0x44d8418f8002 0x3be00080ee8353 0x2b020d9c0010b99 0x446b41d98002)) (q (w 0x7b600088b683bb 0x28e20f9c0011101 0x402641f78002 0x7ee0008382809b) (w 0x120fec001046d 0x405e40058002 0x8260008288817b 0xf02114c00113b1)))))))) (q (q (q (q (q (q (q (w 0x112c2b640018002 0x8de3b483c309e6 0x2a6a11cc0f711c5 0x48424a425b90fa) (w 0x32e09080ca84e7 0x1ac213ac1210999 0x2441a2427f8242 0xbdc15b821a8503)) (q (w 0x161c2fb85c70262 0x1dea144c75d0ada 0xf3c23042a594ca 0xabe25e8498855b) (w 0xa3a15bc8110785 0x25ba15fc55b0a5a 0x1c9c47c86670cfe 0xbb653a862a85bb))) (q (q (w 0x1262179c22f0ff5 0x126c42e42fd86f6 0x30a180c26b0e8e 0x30e401840b0a8a) (w 0xaee15d80210579 0x1df412985970209 0x7e42b5430380d6 0x92c2d141f985b6)) (q (w 0xc16233894485b7 0x1d72183c511142d 0xf82188c32115ce 0x14c2197c6e91532) (w 0x9e45d143358986 0x2024023800484f3 0x1d742c380ab0c9a 0x7340e981a8800b)))) (q (q (q (w 0x15b42c482bd1032 0x1fcc2368028839b 0xcee0b6817a857b 0x13121a2ca590e45) (w 0x6fe115822d037e 0x1822115c66b0fe5 0x8b61e886b30872 0x8b41a9c47915b1)) (q (w 0x1fa2116c63f07a2 0x21cc155435f9522 0x322056c145015a 0x2b405f81451826) (w 0x328c0a886c6815b 0x126459584bc817f 0x196c08684390193 0x12f42de42ab828a))) (q (q (w 0x51424c8b2b07b2 0x14c1e14363815a 0xd8e21c836286cb 0x6c0bf817d05d1) (w 0x9c1a5811b00a6 0x32200dc30b0902 0xd8c359801b061e 0xaae05681450556)) (q (w 0x119c243846f0915 0x109424c8cfd19f6 0x18e4460867f0d3e 0x151c3ae87530e4e) (w 0xf4c35242e9828a 0xba402484990866 0x5144eb822d094e 0x20e2174c0ad0556))))) (q (q (q (q (w 0x157c08d836395ca 0x1264219830f004e 0x514155822d0092 0x126056865b0d66) (w 0x2a5c233850f0181 0x12a434f84250932 0x8b40a282e90092 0xd242ed40498556)) (q (w 0xccc1858c2f158e 0x8b40a284390932 0x329a024c0490556 0x242c20f81870106) (w 0x1212060c0a90116 0x10e406042ab8876 0x2a40a282ab097a 0x10e400c408b8116))) (q (q (w 0x6605481450116 0xa424c814b07b1 0x51400c84391502 0xf6200cc049015a) (w 0x126454085ab0b7a 0x22e02480ad028a 0xdc41c5820b0a35 0x6c08d869f00be)) (q (w 0xc3c21284bb004e 0x64359865b0116 0x51411680ad0092 0x23400b84bc8033) (w 0x21403c849901aa 0x514054841f0106 0x43200dc4390032 0x51421c801b015e)))) (q (q (q (w 0x107c11583d28037 0x234c110805c804f 0x44c595834913fa 0x106c1668499097a) (w 0xb24167802700fe 0x51400c80f719c2 0x9e00d86b30cb6 0x2ea403c89dd0a7d)) (q (w 0xc3c29b80770862 0x1acc00c80f7004e 0x1a7200dc01b0cb6 0x2ecc00d40278a1e) (w 0x304a00cc1450032 0x2f3c211401b82be 0x23a43a440498842 0x24241e1405d8806))) (q (q (w 0x23c30783608117 0x35c2e78326811b 0x2c00682868153 0x840118296815b) (w 0x3060f083c2815f 0xeba06acc090785 0x1c4205bc0b705ce 0x313c19640d7933e)) (q (w 0x1032089cc21016a 0x1fd44458629057e 0x57e61383c28237 0x152a0f0c0990b61) (w 0x241438c87210776 0xc1424c420b8e2e 0x29f41f684250246 0xeec3ae8a45028a)))))) (q (q (q (q (q (w 0x5cc0b8821e8443 0x56e2cf815a8457 0x35a116c27b0de5 0x180451540d794ca) (w 0xa5e11782f6850f 0xd720dfc1bf1745 0x9ac45f42ab85aa 0xb562f9800e857f)) (q (w 0x128c06180870c8d 0x1922061c3a50936 0x872174c4a3016a 0x6fa0f5c21f03d6) (w 0xbc0dfc1a504f2 0x161c1c78131012a 0x127c34942f78eba 0x144a182c0b50c92))) (q (q (w 0x3ac16b8809012a 0x49c40f89468617 0x243c470802f11ce 0x1dba187c0eb0ea6) (w 0xc2c1e1432794ca 0x9c40d942138426 0x19343518031006a 0x28dc518403186ba)) (q (w 0x18404a82be806b 0x25413c4061834a 0xc2e1f58772857f 0xf0a196c8230785) (w 0x2dda199c26305ee 0x141e185310936 0x22fa002c28b1142 0x208c1e18b771592)))) (q (q (q (w 0x151c50a8005012a 0x15b43a985f71292 0x84c395876f0efa 0x151c2928558800b) (w 0x1df43fd87270cfe 0x1fa408882bc8517 0x1414580eb05ae 0xa2e2fb8a64800b)) (q (w 0x1ada002c0050615 0x23d21a4c77d0176 0x14c25583618a0a 0xcb41b5c7f116ee) (w 0xfac002877d0692 0xc0c017890e8693 0xd2400287690efa 0x104c1a6862c8607))) (q (q (w 0xc6409383bb0142 0x1adc02983a111ce 0x1d5c41183c30176 0xc3c00283490606) (w 0x2ec3dc4303800a 0x239c61d8204861f 0xf0c18786bf00a6 0x1dcc3dc875f1046)) (q (w 0x1600283490606 0x72c2b3840f004d 0x1a4c40c86910936 0x18d416b80278e4e) (w 0x1df403587b90faa 0x6409381210f3e 0xc8c53e4205800a 0x127c32380870132))))) (q (q (q (q (w 0xd6c34986a70d52 0x1d7452286390a8e 0xeec3ba872b0ede 0x2ddc24d86928607) (w 0x3421380a8861f 0xfb44f18135067a 0xddc2b6859d0c3e 0xeec3ae863908ae)) (q (w 0x94182400d928a 0x4a404f821b10ce 0xc3c1e1823b001a 0x252422b87a50d1a) (w 0x1d743a985c70c72 0xc0c07583bb0ada 0x1400c8127040a 0x105429840a9897e))) (q (q (w 0x2ddc0f1849b0ade 0xb5c2a385fb034a 0x15b43a985f71292 0x2a43b9893f0dbe) (w 0x1400c814f0242 0x26e418140a9840a 0xc0e00c81270142 0x28418189b90ee5)) (q (w 0x12fc10280a900ca 0x2a60028019024e 0xc640388017062d 0x29c110849b00d2) (w 0x1adc36b80670d26 0x32c00c8127028a 0xd444158220802f 0x1d7431c845700cf)))) (q (q (q (w 0x3ac00c81270776 0x5440a780a9002e 0x15c1f64017800a 0x1b402985470f56) (w 0x26ea02bc6b70dae 0x640938ca9125e 0xaba034c06504a6 0x35241d084250656)) (q (w 0x3141e1806900a6 0xac016805701d6 0xeec00b80650142 0x54409381450242) (w 0x1400c814f0296 0xf0a00bc0a9071a 0x14c02bc2d711f6 0x111c49f86df00da))) (q (q (w 0x2a400b87730f72 0x4840028145029e 0xbc0508104800b 0xf0a00bc90f1012) (w 0xc1e14069837e 0x192459a87fa8007 0xd5c3188a150942 0xdfc07587750ef6)) (q (w 0x15b42fb84bf0666 0x84c3b7407180be 0x2cc3a9865d00e2 0x782038c30b000a) (w 0x27dc351800f013a 0xbd4411823f0482 0x17dc3ba87570ff6 0x15b42ce80ab1066))))))) (q (q (q (q (q (q (w 0x2a63a9865d06fe 0x2d432484a10b51 0x2a44878047054a 0x16742fb80ab06fe) (w 0xc9c3a9865d0ada 0x1c42b685f70616 0x1425f80b300be 0x2a640383c280e3)) (q (w 0x15b2062c2130ef9 0x14062832d00c2 0x12c4259852680c3 0x186030830a818b) (w 0x239c09389f71335 0x8fc12086b700a6 0xd7405d83c31066 0x1df4411856d0ff6))) (q (q (w 0x143ba872b0eae 0x1bca082c06100e2 0x41400b827b0556 0x1afa00bc06100e2) (w 0x2ec1e18c3b040e 0x1ee43af8823085e 0x1c403080170ee6 0x179c1918118802f)) (q (w 0x2ddc32383c31236 0x197427c849b0942 0x1d4c1ab85110c2e 0x1df402f877b0eba) (w 0x49c25f872b0ede 0x18600b80050032 0x2062038c18b0f4d 0x194416b802f111a)))) (q (q (q (w 0xd5c48d8a250786 0x64093879f0fa6 0x2ee3ae863901d6 0xa8a082c1a51021) (w 0x4d404a81e184d6 0x16740d28105005e 0x184075805f0ada 0x18441e14105800a)) (q (w 0x15b42fb80bb020a 0x5c002806100be 0x9ac05388be80c3 0xf0c11d8d528177) (w 0x1edc2b685c70176 0x1dcc3dc86df00be 0x53c00280610f2a 0x1c46624061802e))) (q (q (w 0x194002856d1066 0x1c600b8019024e 0x62c318849b17ed 0x1df43bd8cc506ae) (w 0x20cc09380650ede 0x643a9865d0ada 0x2ee00b806100e2 0x19405081f51989)) (q (w 0x642b68833024e 0x62c343886e820b 0x41400c8127198a 0x2ec07588c9005e) (w 0x17dc09380650142 0x18400c856d1066 0x72c1c840bb802e 0x8bc11f82271626))))) (q (q (q (q (w 0x21bc4e389e70786 0x33140c582d7017a 0x1ccc3d887730f72 0x17dc41980bb0f6e) (w 0x18403280710ada 0x5c00c8127097e 0x1c6002805e80c3 0x2ee214842703e5)) (q (w 0x9ac053885b0439 0xbc1e185c70476 0x1b5c03683930ada 0x1fc45f40bd8d6e) (w 0x15141e1824b0a7e 0xb5c4f386990bc2 0x48449f86c701d6 0xe4c02b41f582a2))) (q (q (w 0x1c400a80bd03ea 0x1409080d9028a 0x18400b814f02a2 0x1b5c029806c80af) (w 0xc4c66240bd8d6e 0x284090893f01d6 0x20cc2fb812700ca 0xdba0fac0190ada)) (q (w 0x1fc4029806d0696 0x3640a280bd03ea 0x1c40a781510242 0x1400b806100ae) (w 0x9c4170857880c3 0x1a8c6628681031a 0x17dc05087750e56 0x8ec437856d1066)))) (q (q (q (w 0x15b42fb80610786 0x41400c812700ca 0x16002801700ae 0x2dda00bc059037d) (w 0xbc02583c306c2 0x1865bb83c280af 0x25c2038c0df0665 0x69445f8d410102)) (q (w 0x2a443f94081968e 0x118a082c46708f2 0x1c63b7810500e2 0x38601480e10665) (w 0x2a4407088db1245 0x2924002846708f2 0x1182038c00500e2 0x25406f81a51a82))) (q (q (w 0x208c32683330786 0x1dbc3be8057020a 0x89a070c071000a 0x2ddc0d2850505e6) (w 0xa2411d803a837f 0x1c402b81bf0786 0x27420dfc0e1000a 0x22cc12285f5057e)) (q (w 0x89c0178059045e 0x2ddc0d2850511ea 0x6fc3cf80a90242 0x1262038c07101c2) (w 0xd742128a9107ca 0x1df43ab81050d3e 0xfac03880050ede 0x12944af86ec80e3)))))) (q (q (q (q (q (w 0x2a41ea83a28153 0x1c600280710153 0xda45768b2d0971 0x1c6002807101c3) (w 0x11e4082c2fd0dad 0xc241288162837f 0x1c9c33f85470a62 0x86a0b1c7490cee)) (q (w 0xf0c02b81cb0476 0x126c5bb85070a12 0x271c2b3850f02c6 0x15b42f686910b8e) (w 0xb5c2a387f30e4e 0x53c09386e90da2 0xbf202bc0710032 0x15c4eb416388f2))) (q (q (w 0x53c0a281bf02c6 0x2bc4090814b0052 0x41202bc00500e2 0x11e4578814f028a) (w 0x1c4002814b0052 0x15c03280a11372 0x2bb40388019024e 0x1c40a5802908f2)) (q (w 0xbac0144057800a 0x15c00280710296 0x1c6050842e80af 0x25406f8419024d) (w 0x1d5c45082630402 0x1a040ce41058ede 0x15dc31185ad0446 0x23e411f8241166a)))) (q (q (q (w 0x1d7452287270bda 0x5c4699873a837f 0x816411877c83eb 0x17b45bb83c314ca) (w 0x81e02b84ab0e4e 0x11d423b861b0065 0x11e454882f48067 0x1932109c7270bda)) (q (w 0x14e401788bf012a 0x2ddc06f84611022 0x812111c1a505ee 0x84c11183c30516) (w 0x1410380570ada 0x1df4681851e8447 0x12c3128196848b 0x48412281eb024a))) (q (q (w 0x7ea0f5c56d0b8e 0x2bd2122c3a510ee 0x2ddc1e181eb0316 0x7ae11180570956) (w 0x1df4288823b0489 0x199c3ba876f0ef6 0xbac06c42518e4e 0x484002822303d6)) (q (w 0xcac2cc844083d7 0x2c9424c852306f6 0x32c0a2847916a2 0x1402b82070956) (w 0xbac065420783d6 0x140f582070446 0x1cac0ec876e83d7 0x41c4dc864d071e))))) (q (q (q (q (w 0x81e548845a83b3 0x132c093816b0d1d 0x11e408881d90142 0x17b40e182a5040e) (w 0x15c00284430e4e 0x964007411183d6 0x9042bb85ad0b92 0x1fec17a8a1505c2)) (q (w 0x1dd43958757020a 0x222c0888005097e 0x1c9c2f681c30e92 0x10e43fe410583d6) (w 0x10bc09380950996 0x414150827b00e2 0x1c60f580050222 0x20c2082c05309a9))) (q (q (w 0x9ec1504111896e 0x71409341d983d6 0x764255807116a2 0xcc088420780ae) (w 0x7402640338c1a 0x19341c780310016 0x1cac3be8a070402 0x10bc050838d0eea)) (q (w 0x76401981270142 0xc60388005040e 0x1b5c34f842514a1 0xa423c89b90d6e) (w 0x2840a8814b029e 0x7ac0328019024e 0x13ba019c0050062 0xecc26c853f1712)))) (q (q (q (w 0x14ec30188a50632 0x33140c58233084a 0x1a8c522888b0496 0x2840a9875d0e92) (w 0xcc09080d908f2 0x51400c812700ca 0x15c0f580050062 0x48411980d8809b)) (q (w 0x1401881450066 0x14fc0bf8ba8800b 0x229426c83b309de 0x33140c58beb034e) (w 0x1a8c522888b0496 0x1094050875d0e92 0xcc026800500e3 0xc400c812700ca))) (q (q (w 0xfbc095400583d6 0xce24e80da8063 0x1363be811f0ef1 0x36e3bc836d0ef9) (w 0x44600283eb0099 0xecc15a812f08c1 0x19dc2a387ab0a62 0xa32097c0df0e92)) (q (w 0x4b400041538322 0x20ec0c341918622 0x69e12f8acc830f 0x766017881d1671) (w 0x2d431141eb8262 0x4440664201877e 0x5ec0cc8118840f 0xb840358241140e))))))))) (q (q (q (q (q (q (q (q (w 0x1dd439587790ee6 0x26943fd8a6505ea 0x88e39385ed142a 0xb842bb82410ef9) (w 0x1d5c3fd82f5031e 0x17b450a87750e56 0x17b40208a650e4e 0x88c098838f0e4e)) (q (w 0x81c3ae85870222 0x10d40c34259800a 0xca43ab80970dae 0xc9c53280950092) (w 0xe3c098802f04b2 0x1d742f685870446 0x44400282070e4e 0x1ac06186ae8093))) (q (q (w 0x19fc3ba87790642 0x260c3ae8a450e4e 0x13c453281270e92 0x12439385ed0222) (w 0x141429e40c3800a 0x1fec67e81ff0a8a 0x1c9c33f839f04d6 0x9043fd4187805e)) (q (w 0x4cc04f811902f6 0x1d742c38127030e 0x1cac3ba85ed142a 0xb843f541338e4e) (w 0x1dcc0358133047e 0x4840618a1f14ca 0x1402487270bda 0xc8418040c38222)))) (q (q (q (w 0xe3c04a87491306 0x1dbc0c3877c8267 0x161c09887790266 0x30c1f581270eba) (w 0x30e00280490222 0x266c07481990365 0x1dcc3ab8601198a 0x61e08880050ef2)) (q (w 0x222c50a80c314ca 0x1d743a485ed0b0e 0x12602481270e4e 0x310422b84690401) (w 0x2431c804106ae 0xe3c3ae85870262 0x2d40fb877c8013 0xe1c1888047016b))) (q (q (w 0x3a4395877506ae 0x76c14a86b68187 0xf0c11f82410486 0x1ac2888c351866) (w 0x48407480c3143e 0x28543b987750cce 0x2d2035c7270bda 0x1cac3ba80ab070e)) (q (w 0x2ac0ec876e8157 0x1ac1c78131013e 0x49c3bc87730ef6 0x19741f5875d0b0e) (w 0x12400282070ea6 0xc744fb828e80d7 0x6cc0a985768157 0x3a4055809d031e))))) (q (q (q (q (w 0x10e40b580c88157 0x2404b83270dae 0x2a4417080ab071e 0x1dcc3ab8a1505ea) (w 0x222c3ba872b0ef2 0x1c9c2f682a50e92 0xfdc0358049000a 0x1c9c2f68a650222)) (q (w 0x299450a81868013 0x161c4458009024e 0x1c9c3ae87490bda 0x84c156400980d6) (w 0x27c4fc80ee8093 0x110c0c880010046 0x217a000c7270bda 0x43b781b7094e))) (q (q (w 0x2406f8049024e 0x143bc872b0222 0xbc12684188003 0x1de40998aa28093) (w 0x2540248127005e 0xe3c3ae85870262 0x5b45b087fa8093 0x1ae39385ed142a)) (q (w 0x7dc35b88790edd 0x15341178b3500c6 0x144426f87411866 0x1dec03583c30efa) (w 0x285400081310092 0x17b433385870cba 0x444393875d0ea6 0x1de439587750012)))) (q (q (q (w 0x8c0464001800a 0x8e04f839706ea 0x12625a84b30acd 0x1aba000c3eb0001) (w 0xbd418c85ed0fc6 0x11e430d8a910e12 0x142fc82ad0936 0x18e06f81110012)) (q (w 0x222c170831d13ed 0x2843a4835d0d46 0x1dd40888063024e 0x1d5c00287790e56) (w 0x1ae1c780638002 0x25c3fe84390dad 0x24088806b012a 0x49a004c0010eae))) (q (q (w 0x1d5c0318009137e 0x922000c3eb0002 0x2bec19087d1013e 0x263ae8639148a) (w 0x1f443b982d70451 0x5342148427100a 0x49c0908123143e 0x291439386910296)) (q (w 0x1d2433b87a50eba 0x151c01340638032 0x23dc51287cd05ae 0x18e409387790f6a) (w 0x403180190eba 0x2cc43dc4027800a 0x49c13280270012 0x1e944c187270cfe)))))) (q (q (q (q (q (w 0x400c87490cee 0x47c3cf4027800a 0x9e00280270f36 0x88410e84c70d25) (w 0x1dcc3be83c30476 0x640938145017a 0x9cc092814f02a2 0x1f7428a80ba80c7)) (q (w 0x1ee416b85470ace 0x201403180eb00d7 0x1c9c3488151024e 0x19dc3d2856d0b8e) (w 0x400c80050e92 0x251a031c027071a 0x6409387b500ce 0x1b5c5918a5080cf))) (q (q (w 0x2c8c24c408d8d6e 0x119c1a88019028a 0x640938945128e 0x1dca04bc75d0c72) (w 0x18c033809700d6 0x19dc3d28027071a 0x1d743a486910c72 0x1400c81270e4e)) (q (w 0x27fa013c00102a2 0x11c0208a4f0852 0x49c22b83110252 0x10a434a40478032) (w 0x11c224840b07da 0x18e4522846b08d2 0x6409383210eba 0xd5c1bc804680c7)))) (q (q (q (w 0x14c5da40479882 0xe6c1cf831914aa 0x27fc005890280cf 0xff421483fb026a) (w 0x209c21481f28017 0x2bda035c46b08d2 0x10a427340978a9e 0x11ac23480970412)) (q (w 0xb5c34d824b0ff2 0x17b433f86910b12 0x2014393856d0f9e 0x1de43de87370f6a) (w 0x9c0028019024e 0x113c20940ab8002 0xb7205ac3210622 0x287c05e83c30476))) (q (q (w 0x3ac3be84df016a 0x49c0a28123024a 0x9c06c814f02a2 0x1d7452280ab0242) (w 0x44a05ac0010032 0x11c5278359013e 0x260c3ae863904ca 0x11e00c81270e92)) (q (w 0x2ee16b82db0d35 0x1df439d87c500c6 0x15b42c487530f3e 0x401380ab016a) (w 0xd640058046817b 0x161c00c8127074a 0x1d244c184df0fbe 0x1d7431c84550356))))) (q (q (q (q (w 0x2c05d876e8017 0x2d42b685890ea6 0x1400080270156 0x25c104400b817a) (w 0x209c3b7842905ae 0x2c235846900c6 0x1a4433f85ed024e 0x137c3ef80b50e4e)) (q (w 0x1d244c180ab017a 0x31f2005c0010032 0x2f40058047896a 0x2e05587270cfe) (w 0x11fc3528067094d 0x95a031c6b7011a 0x25c18f84290c06 0x271c34d81dd03f2))) (q (q (w 0xecc1a8806305ae 0x19fc2f681ab08aa 0x1d7431c87270d22 0x137c3ef856d0b12) (w 0x49c03587491306 0xe3400c814f02a2 0x2d40058015008e 0x2ac090802701b2)) (q (w 0x1400087270cfe 0x77421381148017 0x49c1d383a5149e 0x145c0a440478032) (w 0xf0c11d8c35043a 0x11c50f806d00a6 0x484091812501ce 0x171c333814b028a)))) (q (q (q (w 0x25c3d887330ada 0x19fc348877305ae 0x53c36f87270bda 0x4541ef8826808f) (w 0x18e1d383a503ba 0x4d451180951355 0x1e54036802f00a6 0x11c2f0824b00c6)) (q (w 0x24fc36f87b905ae 0x2c3b987330f62 0x640a2875d0b0e 0x3640a7814b000a) (w 0x2ac0008121004e 0x10421485e88017 0x4d452789c30826 0x109411940278642))) (q (q (w 0x48c44884608083 0x11e00c812701be 0x11c09785170a41 0x11e44e380970ace) (w 0x1e6c3e782d701ce 0x49c0908779121a 0x1a4433f85ed0016 0x643ae8a450e4e)) (q (w 0x11e2a380050002 0x49c0a28041149d 0x109c11440538032 0x1dbc3ee82d70852) (w 0x11c02987970f3e 0x1a4422181270246 0x52c01480190e4e 0x11e2a3800b0002))))))) (q (q (q (q (q (q (w 0x2064287883d0f99 0x1f3c16b856708b6 0x12a439386910ef2 0x14e0238547000a) (w 0x142418884f50fa5 0x143c0e580270252 0x159c40c806306fa 0x36c16b80490fe6)) (q (w 0x1a44221812704ca 0x1d7452285870e4e 0x52c00c87491306 0x14254800b0002) (w 0x9e02980470a8e 0x14c0138c7d0f3d 0x9e393867f0a8e 0xecc020c0410819))) (q (q (w 0x51406f812308c2 0x11e23c8019024e 0xa423c80270ea1 0x9e00580010296) (w 0x3374528886d06f5 0xa423c80190c3a 0x1ba2029c1210296 0x21b4212837b1006)) (q (w 0x19fc0a285470466 0x1d4401480190e4e 0xa423c802700a6 0x40a7814b000a) (w 0xe4439c40018016 0x203a005c17302ee 0xba2013c18b167a 0x2642dc406382ee)))) (q (q (q (w 0x158c40a802103e2 0x2552010c09d025a 0x19e3cf879b091e 0x1de43b987d10edd) (w 0x1de4413877c80d7 0x28c09c8ce4811b 0x2d61e886088157 0x156205dc3670dbd)) (q (w 0x94c2a38bcb066a 0x2361a3808c817b 0x1de43b784df1899 0x137c02e40c38efa) (w 0x1ba202ec1950efa 0x922064c16909be 0x1ac57d83210146 0x18e452287730ede))) (q (q (w 0x23dc0c0406b8eba 0x21c34f40db8ef2 0x1a4c353849f0c8e 0x39e3be87730a8e) (w 0xf0a075c19f0785 0x83c02d40ef83ce 0x44611383c280b7 0xf0a089c1a50785)) (q (w 0x8941e1404f809e 0x15602a83c2822b 0xf0a08fc1a10785 0x1fc41e1412d848e) (w 0x4d64b283c2825f 0x199209cc20f0d09 0x2dc41e14149841e 0x54e5be83c282a3))))) (q (q (q (q (w 0xf0a0b5cc030785 0x31741e1417796f6 0x61e43c83c28303 0xf0a0c8c20f106d) (w 0x83c4d6419995d2 0x6861d783c2833f 0x19ba0d2c20f0cf9 0x15441e141ab841e)) (q (w 0x6de53883c28367 0xf0a0ecc77f0785 0x22141e141db83c6 0x1e00383c283c7) (w 0xf0a0f3c20f0581 0x282c1e141f196e6 0x7de14c83c283e7 0xf0a0fcc64b0785))) (q (q (w 0x33ac1e141ff92da 0x81e1a783c28403 0xf0a109c3850785 0xa041e142238ce2) (w 0x89e32183c2844b 0xf0a05bc0b70785 0x3941e14229925a 0x83e107823681cb)) (q (w 0xf0a06bc0d70785 0x15c41e1423384f2 0x5e00b83c2846f 0xf0a120c36b0785) (w 0x4141e140818102 0x91e1c983c2820b 0x9a124c019024d 0x85420640278632)))) (q (q (q (w 0x268404d824b0a8a 0x19fc0938d270d7a 0x1b9c3ae8a450e4e 0x9360a2808a842b) (w 0x1f3c06488b1065d 0x260c0318ab88193 0x153c10440638e92 0xae4549813a84af)) (q (w 0x28c0e6813b81be 0x6541468291012a 0x23e411a856d1066 0x9661f58710839b) (w 0xde4104425f8002 0x17b433f81dd012e 0x1c9c21384291182 0x1c6c38588270ea6))) (q (q (w 0x1c8c0eec2d70e3e 0x4388825f0492 0x5960b28aca84e3 0x2994139c3b10d6d) (w 0x1fec1ae82431522 0x9c439385ed0386 0x1c9c2f681c31046 0x19dc05e8c608387)) (q (w 0x1d2412a867f1066 0x2b2c04687270ada 0x9c40e18019028a 0x9c412681c284f3) (w 0x2f4395806a849b 0x15b441987270cfe 0x1e9406d87490cee 0x9e412687490cee)))))) (q (q (q (q (q (w 0x1ae0e182490032 0x12d416b83a504ad 0x17b44138c7d084e 0x291419787270cfe) (w 0x1d244c182650eba 0xd0404b81be817b 0x1ef437282d70136 0xcbc1d38265017a)) (q (w 0x20cc522898300ce 0x1d242f6867f0d22 0x8dc393856d0eba 0x5142218acb011a) (w 0x9c40e182490032 0x151450740db80d6 0x1d40528c7d027a 0xcbc1d380bc837f))) (q (q (w 0x5140df808d00ce 0x9c40e182490032 0x2914393867f00d6 0x342033c24d0eba) (w 0x42c0bd846908d6 0x21bc04b83a7047e 0x1ed43cd82d7138e 0x1de439b87bd0f9e)) (q (w 0x17b433f869100ce 0x19e06d824d0e4e 0x19d2046c54719f9 0x94c65480bd87fa) (w 0x1c9c33f8255011a 0x1d2433b856d1066 0x23e41598218811b 0xa342e3897700ba)))) (q (q (q (w 0x1762b68833032a 0xacc03186810f3d 0x30c09d819703a6 0x254051805d03d2) (w 0x9c40ca828d0522 0x20cc39385ed028a 0x2343a489830ada 0x70c124806709e2)) (q (w 0x1de430887ce80bb 0x19c39385ed00ba 0x18e052818080bb 0x25404d81f30dad) (w 0x224c35b818b0522 0x20cc3fd822f0486 0x12bc29840678ada 0x13c35b408d896a))) (q (q (w 0x19e3fd80670486 0x49c121801b0d6d 0x27e403387fb0dea 0x96200dc7270bda) (w 0x2a42052c05d00ae 0x304a061c24304e6 0x34605282a102c2 0x2940688067024d)) (q (w 0x2c5c23040678efa 0x2960b0847901ea 0xb440d7817105a9 0xd743fd8bcb05a6) (w 0x19dc046856d1066 0x19a068c2530e92 0xb4c15d406787d6 0x6742d780f90b42))))) (q (q (q (q (w 0x28c2748549087a 0x203c39888951066 0x94c3a9856d0d46 0x36c4a480bc81b7) (w 0x1c2c12487530d46 0x1c8c38882530e36 0x17402b84bf017b 0x29407340db80ce)) (q (w 0x92425f84f1014b 0x17403380db0eea 0x81c07f80e681f3 0x3e437a81570d6e) (w 0x92425f84f10eea 0x39e02e806701b6 0x9dc06f82d70bc1 0x36c03382530d46))) (q (q (w 0x25449a406781ce 0x39e32f86fc81b7 0x85c04c801d0239 0x2f2c66681ed02f6) (w 0x20cc05182d305a2 0x15b4351824911f2 0x1c6c411823b04a6 0x7639187110e16)) (q (w 0x19c00e882300e9 0x7b207cc05d00ae 0x178408e82f1042e 0x2340b88a4301be) (w 0x20cc33b80951796 0x94c2b687490d46 0x23e40528a90811b 0x15c00e84bf09e2)))) (q (q (q (w 0x1dd407c824900ba 0x296033877d0476 0x20cc2c483b910dd 0x29207fc2d70bee) (w 0x15c033801d011a 0x17a00ec0f900ba 0x6e40c440578152 0x17400e805680cf)) (q (w 0x1760008710803b 0x23606f80f506bd 0x5140a080951371 0x2a616b8640814b) (w 0x9da07ac2430fd5 0x132046cca9011a 0x1362b6806b01fe 0x39a035c4bf01a1))) (q (q (w 0x9240a280bb089a 0x9427b80aa8177 0x18e408e89b9128e 0xeec3468ce50eba) (w 0x963a486770492 0x9406f82770d45 0x94c2b688330176 0x134035805c804b)) (q (w 0x134035877d0036 0x12fc00280bc8037 0x1a7a002c01b009a 0x1c9c348814510c6) (w 0x1df400e877b0036 0x12fc046802480d7 0x13c2b68833009a 0x1ac00d8005014a)))))))) (q (q (q (q (q (w 0x6e0b981f4800b 0x961f582050009 0x2b8443b837903f5 0x1dec3be823b0a22) (w 0x1c9c34886670eea 0x742b685c70036 0x1b04222804d800a 0x20cc2c48025009a)) (q (w 0xbd2002c0050ada 0x438887fb0186 0x8143be87270bda 0x2544bc82b6804b) (w 0x1ae0c0804f009b 0x22c3b783ab0d6e 0x1742b68833003a 0x9601281450efa))) (q (q (w 0x3c41d68b190d6d 0x21dc47c81fb1522 0x1c9c288866704a2 0x1df4012823b00ba) (w 0x7439587750ef6 0x22e03a8722804b 0x92046c7510911 0x64c14840a587d6)) (q (w 0x9e01383e08157 0x15400e804d1815 0x1b1c0ab8704809b 0x21c27380dc8177) (w 0x5ec1f18b1315ba 0x12fc11f89e7166a 0x271c16b809712f6 0x1c2c38d81dd0c56)))) (q (q (q (w 0x9400087230e42 0x17b43a988c10cba 0x29412487270cfe 0x18c2e84087803a) (w 0x18e39385ed10de 0x15b4419806b010d 0x134043406b803a 0x90c0ad817a809b)) (q (w 0x21bc4e38097047e 0x48408382d70092 0x2e4348867f0bda 0xe9c23882088173) (w 0xf8c12186bb0d5a 0x279c04b88f90092 0x13405c8a91113a 0x2c043806300d6))) (q (q (w 0x1a4433f85ed004a 0x2942b688330e4e 0x2c5c29f400b803a 0x92c16b89e70a8a) (w 0x1ac0a380db0d46 0x514002800b042a 0x29401280870032 0x2e0438075003a)) (q (w 0x1c9c2f686110049 0x28c05540498016 0x16cc25080af0352 0x1a641188235110e) (w 0x111416c87a9039a 0x1f143e98cff05ae 0x9400280870092 0x6c2c48833028a))))) (q (q (q (q (w 0x294124856d0b8e 0xada002c00b003a 0x8d42bc400b80aa 0xbd43fd828d05be) (w 0x15b441987270bda 0x5144ae84ec803b 0x20cc0138340804b 0x9e3ae8a450ada)) (q (w 0xbea024ca8505fd 0x2c4034404d800a 0x1a6058814080c7 0xd12035c005019d) (w 0x15403440878cfe 0x163c11781868147 0xb5c28685a70cba 0x438887210ea6))) (q (q (w 0x137c53a87ca814b 0xeec48e40ab8e46 0x90424d87190152 0x18404085470e22) (w 0x77c09380010006 0x18a040c24d00d6 0x1ac126808100aa 0x18e255806080ab)) (q (w 0x15400580550149 0x156126806b0226 0x126c29789670cf5 0x1842a383bb14ea) (w 0xc07087190482 0x514051805d0002 0x1402a80650492 0x91c1764003849a)))) (q (q (q (w 0x194000856d0bee 0xc126800500aa 0x19408980030016 0xe002824d00aa) (w 0x439188070e21 0x156411802a8017 0x9ac154405d8006 0x1ac001800b0162)) (q (w 0x8ec315400b80ba 0x17b4000872300bb 0x67c040c0030e4e 0xc035800b028a) (w 0x1ae1aa84fc8017 0x28e01780510859 0x1a2052c8070165 0x315405d4069828a))) (w 0x1460a2806900a2 0x1a61ea88570369 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,13893058606),(2,1523767),(3,102816619036718),(4,284757342565251230070105980959),(5,15436734650),(6,2332729674414459505956166010355734),(7,93702598165046504173453352),(8,59485062437019639940397353020015870024),(9,10551893420373096783894),(10,112),(11,69823066965548806469451822),(12,1761313),(13,20267261987),(14,2312442300355601242338571848007712),(15,747805852612901954708832616486),(16,2150190451166623591223145204506647),(17,454634856302950227096738079994153219055630),(18,8338730049471899385889),(19,1040379898273128473),(20,1277980),(21,942192),(22,47758325767883441664434204),(24,579425459663894030720105799722),(25,61484056442545548688442609629353795634),(26,1053963823470993606),(27,102816619053134),(28,711647913478316047),(29,1794160),(32,103371237971617337102188566),(33,1035941176207073312),(35,12618559321049605070875),(36,277330306866276256179238010914),(38,12483739807),(39,87420906364974),(40,8634008572234920968225),(41,8486488676031086731295),(42,7717904416),(43,15772475506),(45,113259362508847),(46,11806753963573806227486),(47,129208120197234),(48,127008761110574),(49,1053969318679568430),(50,12214255649),(51,101716906573991),(52,120408805466226),(53,13355929156955451007018),(54,7637672708778065272974),(55,32342455257719094366240774),(56,69823472901980625652080671),(57,842273745968218226),(58,1302640),(64,13893058718),(67,1855609500917981214),(68,23878314290927109606203414),(69,917534),(70,579422435135515028368579452958),(71,218255339896838),(72,14429937823),(73,968376734893424754),(75,14021219025408594772021),(76,222653386407942),(81,91281537049101981459111983),(82,102258541191200),(85,13577857567434117799966),(86,517972787932028935),(90,120411020517529),(91,68613440102104832433602606),(95,70730683554865774146175009),(96,102815948431406),(98,202317723639856),(99,203417369460786),(100,569514683359299739152263077935),(101,932345738648887327),(102,14429905010),(106,842268248410013742),(107,11806974639951050965022),(108,86871888511009),(110,1837523629186318408),(114,1040432129907769390),(115,981870490338148385),(117,100616656707630),(118,569514684466311547505743290383),(119,129205167022126),(121,103366643671197),(122,62126433763345),(130,8523382166934332252206),(134,86871888756769),(135,517976086736068650),(136,96768433111086),(137,127005875298350),(138,94019452526638),(139,4169455110747740078114),(140,14942272545964605792262),(141,15532676472404940611606),(143,127004935774254),(147,1753174),(149,70730646877534465519370282),(150,97318121644078),(151,113813010653230),(152,1288047087694594062),(153,453120512564729333329164492826),(154,93469830922286),(155,986406528108871734),(156,128657021952047),(163,85772108693537),(164,126457998663727),(166,846820508149126327687409426454),(168,1035927981263011886),(169,1040428282355720238),(172,86864572973086),(174,10671595673),(175,1058470170803527726),(177,986400479318876313),(178,14698143897),(180,11437445244293988343833),(181,101716235460654),(182,1823983689890258959),(187,8670987648019868377134),(188,7718404173),(189,14905419600110310195234),(192,87421241925678),(194,954878582408495218),(196,12081004712),(199,14351814606019314769930),(200,1099006964489142319),(204,842268247806033966),(205,1040456322385240206),(207,1035928530347876399),(208,6936818037214422122542),(210,1053945129088532527),(211,824258247879999602),(213,1053945127477592111),(216,7637771763223741333535),(217,720663361889640494),(219,1058448728715903022),(222,129208120172658),(226,47832447057951),(227,127008761127078),(228,1908873),(232,69823362131476081516896302),(234,113254932537376),(236,1058470169796624430),(237,571992983282032842037309366318),(238,8486213904775764205598),(240,100616455241842),(241,932333094467485742),(243,1053962723153895471),(245,5801348572104041671359003426545690),(247,134155116961906),(248,1044962122310950958),(251,6899793932026177134622),(252,1058448727104962606),(253,34156139351234942849056802),(254,19109721492803252088469610600157429766),(255,1040432129639333934),(256,129207784398894),(257,13873563895874768879689),(258,102258474082336),(259,87421510361134),(261,579421832738645061460455710750),(262,1950106471098531871),(263,1035927977369919510),(265,69823841746828046554710062),(266,8634040080386862432311),(272,4243161012352741285919),(273,1040455769877757998),(274,69822365984778103064256558),(275,6899793938073491087390),(276,8671005645374336647214),(277,166029410197518),(278,12214255644),(281,1040432131384459310),(284,842273747042017394),(286,47832447107103),(290,911158025053391118917871984674),(292,704545),(298,15435980888),(301,50033282244637),(302,100615985537169),(303,12483543072),(305,355810211233259546),(308,247614305093061503704348508170),(309,12282388594),(310,12550824050),(314,819738698756382743),(317,12215099446),(318,1040455772025569327),(319,995374690136760351),(321,118207903113366),(323,470998320466051795553780915749505871372314),(329,247723820377620494),(331,175933739204640),(333,69519949954314326900072490),(336,12483526688),(340,1035928531555762223),(350,85769625231420),(373,14698127474),(381,12215115830),(387,508965587872505898),(392,463918595677175822),(394,8486322008206566809616),(402,819738702582046743),(411,103911634378859),(412,8670960626971792859293),(413,247603725626923168463912689679),(415,12282224797),(418,1693479914332643358),(425,14698561693),(429,4243233072146943696927),(430,491552),(433,116560917356658),(434,113809185431598),(445,14564294809),(447,1630431714076123171),(451,481935193746874447),(455,17594266632214),(459,1504245711217672206),(462,113812741644303),(478,13356375013869389955087),(483,262173),(484,120410819158130),(489,14430134386),(502,47834259308566),(505,121510330515570),(506,100616455323807),(508,12765845015779298992207),(511,981870490875019297),(512,963870386419859479),(514,113647513509919434833010742),(516,108203104115611853010952271),(520,103371201042077302919839766),(521,1540278906820018198),(536,12550840477),(543,940943845724080294948726726754),(547,981871590655082529),(552,1558296054712647754),(553,409870999954382877),(555,1558295504352788506),(557,63229502775356),(559,15168397426),(580,8634058098081557733406),(583,927825092095434830),(592,194621209362531),(594,129208120270962),(595,15705358563),(596,15436898419),(597,15705333875),(603,986407629835854027),(604,14832853192),(606,14832697501),(608,103916399558813),(613,83566574952471),(617,842274846687944858),(619,1058472920589369458),(626,1612345298024587305),(633,1035927977369919527),(640,824246703410585742),(652,1058472370632253645),(657,127008761389254),(665,2213825479221526577166),(682,102815746965618),(687,1035946125620854898),(689,463901001343385614),(690,15168135282),(694,432),(695,8043613682685285965914),(700,282280554242613596177798856738),(703,15089887040847405711394),(704,986391685037818015),(706,3837386676579804241942),(707,3514655),(709,86871082532894),(710,124256894992498),(713,3383583),(717,1058472916629209118),(718,3547423),(723,128653464543262),(734,10469253151),(737,118209782366374),(739,3547439),(741,14698537165),(744,1053921485226065969),(745,3383607),(746,175934411194400),(747,70729761325728686972256298),(750,842274297670320242),(751,62678270173213),(754,4169428069906576171030),(755,12322780866295170981919),(762,216190376380383246),(763,3547457),(766,927843787484307514),(768,10551929453568162258970),(772,118761685926041),(774,127008090284239),(779,3514703),(782,1035907085977788447),(783,10551893420373029634070),(796,3514715),(798,93698650796019503876988959),(806,17594266599438),(813,86871620321313),(814,3416427),(816,3481963),(821,14496825437),(825,2213825487468602064910),(827,3449203),(828,128658296356969),(832,175929444237359),(835,91268995489841),(841,63228496011351),(843,108207347285611608764243998),(844,481918149437284378),(847,942168),(849,3691397142),(851,63779258458189),(852,12765556771658379026443),(857,86871888822305),(862,47832447205401),(873,103366643671154),(915,413),(920,950360),(928,950376),(932,420),(935,120410080764018),(937,416),(942,428),(949,1441214006319906845),(952,424),(968,103366643630194),(969,65894353303266140340469810),(976,1017916332539568242),(977,7261682063566961941832633420562511),(978,1666451723256750181),(989,12683968544),(997,13577857567431432994846),(1000,103367400792108542871592982),(1008,102815008792726),(1011,846779546565165170),(1013,4026925088),(1014,8633918500793740501106),(1015,12617998487),(1021,393248),(1030,26391433527334),(1034,463901001410535438),(1035,3288653839),(1037,3481959),(1041,7583686688),(1043,7584145496),(1044,1657386792527921199),(1049,3547447),(1052,16375799922),(1056,11142297321521979711530),(1057,124257364795506),(1060,175929444130848),(1065,1558295504352813130),(1066,86864707313694),(1068,846820507706404471567714803734),(1074,1040440377856114857),(1078,1035948325181448397),(1083,1657386792527454249),(1091,14315123789751940145186),(1092,113254932553775),(1093,3449143),(1097,96768164479022),(1100,86322065391674),(1103,127005942538286),(1104,355810211233259542),(1105,3481903),(1107,15167873138),(1108,103366643654770),(1109,15532671977602480005158),(1110,2629943),(1111,247724370334834713),(1114,29058531360),(1117,7505070978810781734718419558088734),(1118,287),(1120,3416445),(1124,17044175241230),(1125,102815075917977),(1130,311),(1133,113257550340174),(1134,2213825487468333629454),(1138,1058472920119394418),(1145,846779546565034098),(1148,491568),(1149,7583793199),(1151,7018293144695921463842028973703194),(1152,128653330300989),(1154,8633787858466026315806),(1160,102816686727321),(1161,321),(1164,8523287577596651708530),(1165,32342123373969347006685210),(1168,1053962723153895575),(1171,8486484158686758821927),(1173,126037084249175721389563930),(1179,102816753819802),(1181,206715904253977),(1183,981871589849776161),(1186,517964540790104090),(1188,3416435),(1189,124259243876466),(1197,120410953302203),(1210,120960977658043),(1211,9664077871),(1213,1711429987989159996),(1214,115460667228248),(1217,3449191),(1219,108207347321666798088405022),(1222,100066027610166),(1229,1396163716932059167),(1239,7583563793),(1242,13208386732862775025702),(1247,391843406298734618),(1252,63779392602162),(1253,1058470169796755610),(1259,927828394858102817),(1262,1777779),(1263,12550660249),(1265,517963990832963606),(1267,63779258589244),(1270,61057653792539602598674478),(1276,21475098653),(1281,12765628834200219279389),(1291,486447589735653418),(1296,87971601694747),(1306,1548320),(1314,3514711),(1320,120960775823505),(1324,13872987458213015068702),(1331,14161477815),(1346,1842027227269890082),(1348,986391134678106271),(1350,927828392173494287),(1352,12483526717),(1356,1035941171509780551),(1358,8486322015906839584791),(1359,1540347076943732758),(1362,113260167282749),(1363,129207783759947),(1366,8486430115490425069607),(1367,711652309981650974),(1369,199018786078797),(1370,2028466291749552967052931537059846),(1375,896303953507817708089764036648),(1391,8634112154473641828406),(1392,1711431087903563868),(1393,127008761258150),(1394,16443408573),(1401,32342566095827116572925966),(1407,102816619479190),(1412,86871083188257),(1413,7600878300365559554063),(1422,129207784661199),(1424,932333094467485841),(1427,846779545021571226),(1429,118761685901513),(1431,25233875048),(1435,10551929453568162258958),(1448,127008761372879),(1456,14905419600110645796898),(1459,102816485294234),(1461,203417369460818),(1472,66498447071048940483936400),(1483,846779544954421390),(1494,118761685475478),(1516,6973639401789924311054),(1531,1040455773099507878),(1543,224308023312483),(1547,1053962723422486682),(1561,1657386792527913008),(1562,1657386792527913007),(1565,8043744286519219970071),(1574,108202698242195238399959087),(1578,100616052662429),(1580,127008760987814),(1583,129207784276138),(1584,1035945572240769113),(1595,124806650757288),(1598,206715971575911),(1601,990912328102273181),(1610,103366643867802),(1628,963870386016215063),(1633,100949106358957323512569887),(1634,1396163716931960863),(1646,1035914785915191329),(1648,14497276083),(1649,128656685768782),(1660,108203104088588605979025455),(1682,927825095786635288),(1687,118210050850999),(1689,1360149213027319846),(1691,8634112174271495790734),(1698,118210050842790),(1708,120408805466145),(1709,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564808 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29600180a50409 0x2940328d590101 0x23ec01540a9800a 0x2a44054805f0006) (w 0x194040814518aa 0x2e0058005014a 0x1a62054c6810ef9 0x2a402880a31442)) (q (w 0x15b42f685c71522 0x315400580030e4e 0x2940a2800500ca 0x76c0c440038102) (w 0x44c00180170466 0x102446d87408017 0x5e3b8881b09be 0x17f2028c0b10301))) (q (q (w 0x123c42c40818006 0x31840a640a38f2a 0x28e20880a30642 0xa82052caaf104d) (w 0x13612f804d067e 0x438881dd0491 0xa9c00540a9809a 0x19400c80a7113e)) (q (w 0x24ec367400b800a 0x19fc00082490016 0x4054859b0e4e 0x1c9c2f6805d009a) (w 0x119c046400b8002 0xb5c4bd849b09f2 0x36444f81c70b4e 0x1c54388811300c6)))) (q (q (q (w 0x1984390800500ca 0x1343a988c10ee2 0x17b402e80010006 0x2a4000800b0e4e) (w 0x13402880648017 0x67a02ec00b000a 0x140268065028a 0x39a02ec00b00ba)) (q (w 0xb5c0b2833f057a 0x23619f814680c7 0x2c02e808100c6 0x18e002804d00ca) (w 0x39c0ab85df0d6d 0x18c034833f0052 0x13400280650016 0x16c280405d80ba))) (q (q (w 0x1a02001c1450006 0x97439385ed1522 0x134032800b00a2 0x44c1fa4051800a) (w 0x2c02e8003028a 0x144026800500ca 0x194046800a8007 0xc028804d000a)) (q (w 0xac4000c0010116 0x41b4874e8007 0xda40af84a9000b 0x7e4000400b8002) (w 0x19fc33c8b2e809b 0x21460b40518e4e 0xef202ec001059a 0x43c3b28b370a22))))) (q (q (q (q (w 0x1dc4330856d0b3a 0x9840004063824e 0x206172800080d3 0x2045c1e50001) (w 0x9b4000408d81de 0x2be08180008153 0x2059c0fb0001 0x3f400040b98202)) (q (w 0x2f607b80008177 0x2061c2c70001 0xb2400040cf8596 0x36e166800081a3) (w 0x2060c0c10001 0xb0c00040e184ce 0x3be173800081cf 0x2078c2c50001))) (q (q (w 0xc44c40f79196 0x3ee488800081f3 0x207ec9df0001 0x155400040ff8272) (w 0x40e4e580008203 0x2083caff0001 0x1e44000410b964e 0x4860bb8000823b)) (q (w 0x206ac0d50001 0x1e840004139926e 0x5064f680008277 0x20a6c7ef0001) (w 0x177400041578fce 0x57e3f6800082b7 0x200fc003003d 0x10c400041618322)))) (q (q (q (w 0x5ce0cc800082cb 0x20bbcd2f0001 0x22a40004181992a 0x3ce0798000830f) (w 0x20c8c5d50001 0x69400041978342 0x6760d580008333 0x20cfcc830001)) (q (w 0x6dc00041a19a8a 0x6a60ec8000834b 0x20d5c9210001 0x130400041af8b02) (w 0x1e0038000836b 0x20dbc8f30001 0x25d400041b983ce 0xde01b8000837f))) (q (q (w 0x20e1c4d30001 0x1cc00041cd972e 0x74e001857880e7 0x20ecc1f70001) (w 0x252c00041db9232 0x77e0f7800083bb 0x20f2c2010001 0x10fc00041e79086)) (q (w 0x7b62b2800083d3 0x20f7c2130001 0x2a2400041f396ce 0x24e049800083eb) (w 0x2048c0910001 0x74400041f7844a 0x7e619c800083a3 0x2100c7e10001)))))) (q (q (q (q (q (w 0x89c00042058c7a 0x2de05b80008413 0x2109c2390001 0x8a4000421992b6) (w 0x63698000844b 0x72010c0030041 0x4d40c440038006 0x1da407a86b4803b)) (q (w 0x7cc06a801c81eb 0x356253845e803b 0x34209ac0b30051 0x2b7c5b54227946a) (w 0x8ce1e380288453 0x5de0d081c302ed 0x30a0d0ca350301 0xa343b240c3859e))) (q (q (w 0x43c3b24235936a 0x4c40178224846f 0x1ee46ad879e844b 0x1e8c3dc42398f9e) (w 0x12a41dd81210f2a 0x193405080f48483 0x4ae671812a81eb 0x642123c4a90241)) (q (w 0x35a0c8c56d0bee 0x46409840d79226 0xa342d8809d102e 0x20cc2ce800f051e) (w 0x93616782f4801f 0x6fc25b8b2b0971 0x18c04341bf8432 0x6fc028803b0e4e)))) (q (q (q (w 0x2e0c8800b0396 0x17b4031c24d01a1 0x23460b8727010a 0x6a402e40878016) (w 0x2e00584a9010e 0x21e23a83c908c1 0x35207ac0f50b15 0x792005c00b009a)) (q (w 0x43c39040d58952 0x43c3db41a98e3e 0x2cdc11441bf8f6a 0x49c69b83bb005e) (w 0x1d2433b875d0b0e 0x109426f803283cb 0x1fec0b88255001e 0x6b40288237046a))) (q (q (w 0x92c034807d0312 0x6a40df81e5044e 0x20cc06081cb002a 0x19dc3b8881b0ada) (w 0x3e00580d50e92 0x8e2019c1bf0f71 0x72c02880310a22 0xc606a87710cc2)) (q (w 0x1c8438a8d5b0e31 0x3c01841718e3e 0xb3c067400f8016 0x1c9c2f6803185ea) (w 0x175a007c00f037f 0xd9407a41418282 0x49c69b80f5805e 0x3c08e82cf03ba))))) (q (q (q (q (w 0x796005808d094e 0x834017818b1125 0x5043af420d966e 0x77400a8127041a) (w 0x79404683710396 0x129c2b6875d0b0e 0x506005800f011a 0x1c5438c85a7142d)) (q (w 0x1eec08e420d8e42 0x7941068141045e 0x2340e5800f0016 0x30ec071822c8017) (w 0x49c3268131166e 0x1d6a071c75d0b0e 0x9ec3b386f31406 0x2c08041418ebe))) (q (q (w 0x8dc3b4400b801e 0x6a4391400f8ece 0x132c14181268353 0x37c1c78601012a) (w 0x234007875d0b0e 0x72c00581a90396 0x2bc00541e5811a 0x1d9c22d87688433)) (q (w 0x1a4c23480108453 0x137c57086a70406 0x151c3918719120a 0x4c438d871f0e42) (w 0x19fc34885871036 0xe34393875d0ee2 0x37c06a8151005e 0x4610c81e50016)))) (q (q (q (w 0x161c1438bad024d 0xe3c04a875d0c72 0x132c21c80df048e 0xa1c0a0838f024e) (w 0x18e42c3800b01be 0x86400882470eba 0x46393867f068a 0x4460e081bb0221)) (q (w 0x22f400580df0449 0x37c0f540d781ae 0x1d742c384a703ba 0xd44097858a8377) (w 0x6ec39085a709fa 0x443b886610432 0x6ee06b800b0396 0xd942c381310b15))) (q (q (w 0x37c0a8875d005e 0x157a0ddc1bb0016 0x4400581c180f6 0x18040a040118376) (w 0x49c3ae86390b0e 0x62c34387fa83bb 0xc440178015130e 0x77438f87150912)) (q (w 0x1dc440d8011024e 0x37c0dd80d70432 0x354026400b8016 0x13605e80d88023) (w 0x35e00880d50016 0xec0d4820508b5 0xcdc00a403b8492 0xec0e580cf0a8e))))))) (q (q (q (q (q (q (w 0x194028856d1066 0xac087861c8377 0x104c18c83a106ca 0x1d7405083bb148a) (w 0x92402881a90066 0x6ec087c1cb00ca 0x22ea0eec00b01ae 0x20cc33b81e59336)) (q (w 0x36c2b687490496 0x19412481bb03ba 0x29420ddc0d70016 0x4341bd812f08ba) (w 0x6443680b30d66 0xd9405e810c825f 0x6ec097810f02a2 0x7b2087c00b01ae))) (q (q (w 0x54606b812f894e 0xec028410f821e 0x2c032805d0396 0x35c087856d1066) (w 0x4ac1ad803280bb 0x2c124817100a2 0x35c08787710cc2 0x92c0f2417180ba)) (q (w 0x1740b881cb01b6 0x20cc00580650492 0x35c3a486770ada 0x4340a581d880bb) (w 0x1e6a0b8c0b30052 0x2a640288017072a 0x90405083ed1192 0x17406f817111fe)))) (q (q (q (w 0x1d743b886391036 0x2c03282490032 0x2aa005c0d7021e 0x54202ec71f03b2) (w 0x82c38a400b8016 0xd6c3e640ab8e3e 0x35e019812b0fa2 0xc9404d89af0d55)) (q (w 0x19fc0938325080a 0x10143b4410f8e4e 0xa3c125806282a3 0x19fc07e810f02a2) (w 0x15b439385f71066 0x18e00582070122 0x18e03180bb0015 0x92087c0fd0015))) (q (q (w 0x291408781ab0146 0x1f40d284a70eba 0x49c0f1813d012a 0x18c0a2800b0122) (w 0xda005c00b0176 0x96005838d01aa 0x1ed2031c0af0021 0x206c49586970266)) (q (w 0x9ac01b87710ea6 0x7040ab82cf024e 0x12a405e80d90052 0x2c03181210936) (w 0x4406f8025011a 0x960d0800a8023 0xd4c075807f020d 0x940d480cb036a))))) (q (q (q (q (w 0x60407080db0396 0x2c1c680370022 0xa74153865a80c7 0x62469b80eb06ca) (w 0x36a03fc01901ce 0x3bc03f80a381c2 0x17406581810102 0x18c01287270cce)) (q (w 0xa8a012c00b0022 0x3840d58a670386 0x4460b80c10016 0x18e00580a3004a) (w 0x1fe00580c102ed 0x115c1d3800903f9 0x35c1dd8123013e 0x1d7431c8a450492))) (q (q (w 0x4ac3b8866106fe 0x1d2433b87a50066 0x79c0e58007146a 0x2ac00580d1094e) (w 0x18c03f84a703ce 0x384008800b004a 0x1e00580a30016 0xb8c15e4025815e)) (q (w 0x9401980bd0052 0x229c00880070396 0x960038011094e 0x9601280c306b9) (w 0x52c01480bd000d 0x1c9c333802500ba 0x1e00580e10022 0x2c40a18115020d)))) (q (q (q (w 0x38406d80070016 0x1e00380bb0016 0x1c82005c2971125 0x4145c0401188b6) (w 0x11e41a983cb00f2 0x52c0164025800e 0x172c012802d8412 0x960a28015071a)) (q (w 0xc6449f82210021 0x47c11184db06ca 0x30400381650312 0xb3c01680150956) (w 0x9400a838d01a2 0x2d440938227034a 0x960d284ab000e 0x15b407a85f70015))) (q (q (w 0xf4c21981848017 0x66c005402d8c1a 0x49c0f682cf01ea 0x23e2005c0d1005a) (w 0x144427d402d8d0e 0xb41b280bf0067 0x2dc08f87710cc2 0x126c00a800b01b2)) (q (w 0x9406882cf03da 0x2e0e581a5000e 0x174435d83070d7d 0x33140c58bf6804b) (w 0x6425580070022 0x20cc16781a50492 0x19400a80d10ada 0x92008c00b044e)))))) (q (q (q (q (q (w 0x74a012c6c703d2 0xcc0ba87c1012e 0x90c01281d91336 0xb3c0e588f9047e) (w 0x20cc2fb80650492 0x1c9c348867f0ada 0x126c0d287710cc2 0x2040c481ad0b1a)) (q (w 0x5406080d101b2 0x36c0058011044e 0x4625c84608017 0xd9400880e30b15) (w 0x2d441118ae3005e 0x47c042808d0956 0x2c06080690312 0x10e46704011800e))) (q (q (w 0x1a8c4cd84cb024e 0x21460b820d0282 0x1d742b686391066 0x2c0e5824b0022) (w 0x34c32d4011811a 0x71c0e48365004b 0x62408f81f10446 0x1c03b806900fa)) (q (w 0x51404684ab0182 0x305c4cd820c805b 0xb42b68833010a 0x92c008824900ca) (w 0x2a4005808d0396 0x17dc01880118016 0x3bc086402d8ada 0x7cc00e818906ca)))) (q (q (q (w 0xc6008802d019e 0x16407785bd03b1 0x33c0f9801d0312 0x7601680110062) (w 0x4b403b807d0049 0x740a9816b0222 0x2c003802d028a 0x11b44a2400b8022)) (q (w 0x8a200ec7190023 0xa400e89bf05c6 0x2d4409380bd015e 0x37c04684ab000e) (w 0x2bc005401d8016 0x20c4ee841e804b 0x23fa016c00b00f6 0x940168127050e))) (q (q (w 0x743ae85870c72 0x76046800b01be 0x2f40148011088d 0x4612480df015e) (w 0x61a00ec00b003a 0x8cc00e800b01e2 0x940c380d8804b 0x64400580f1003a)) (q (w 0x74008800a803b 0x2c026801c8023 0x3840f7400b8022 0x2c03084ab011a) (w 0xc341b14011800e 0x4e40c481db0662 0xe340ad81e1036e 0x9ac2e180c1006e))))) (q (q (q (q (w 0x9ac0f781ff0226 0x1c00580610022 0x4607780ce8017 0x20e410a854513cd) (w 0xbec048815d0402 0x474167808d00ea 0x1c00580c103ee 0x3040fb811d05de)) (q (w 0x6fc00ec00b000e 0x6cc07e8146804b 0x7440088025028a 0x2c003801d0122) (w 0x4f2008c01d0202 0x17b417a81451072 0x65c16782850e4e 0x440bf818303ee))) (q (q (w 0x2a008c00b000e 0x2ec008401d8176 0x13c0b940118016 0x74406081be804b) (w 0x3bc0a3402d8122 0xb40a280f7019e 0x744060801d004a 0x3940058091000e)) (q (w 0x1e003800b0022 0x1a005c4a90205 0x13cc66240118086 0x2104076401d8e46) (w 0x9611d8d330436 0x194012829b0f3d 0x2c743b880111146 0x86a008c0070952)))) (q (q (q (w 0xb8416f80c50676 0x199c1ae801b0476 0x6c43b888a30e4e 0x32012c1590086) (w 0x249c38f8a9d024a 0x8ec699821b1082 0x19412487711146 0x1d4c4a480190f4a)) (q (w 0x19400e802d800e 0x1d2444580250492 0x22c0c481ad0022 0x6c2008c1cb000e) (w 0x960d480431046 0x222c028803b001d 0xc600380250e92 0x284018802d041d))) (q (q (w 0x3c0d480250492 0x3e0e580070022 0x4632680210261 0x7ea010c00f037d) (w 0x2b8443b87b508d6 0x1d4c4608c3300a6 0x1c288823b018a 0x1e6a012c7270cce)) (q (w 0x14440128017048a 0x31452c800b00a2 0x19400e823b0036 0x228c44580210492) (w 0x1dc43a486670cfe 0x2e003800f0e4e 0x7a007c24f0519 0x16dc5b087eb05c2)))))))) (q (q (q (q (q (q (q (w 0x11401f808f02da 0x1c8c39d84f10022 0x5e3b888a30f8a 0x7e12581cb01b5) (w 0x1d742c3822b0021 0xa42008c7711146 0x3c3fd8887031e 0x1d2444587970e5e)) (q (w 0x122010c03f0096 0xbd42ac855b0686 0x5ea012c5ed0cfe 0x33e404c84e50962) (w 0x2740eb81cf093a 0x193411585630022 0x3c3b8881b1146 0x3e3a4888b032a))) (q (q (w 0x5a008c1cb03e5 0x1f3c3ae8587032a 0x1c005826f1046 0xc64118768802f) (w 0x8200bc007002e 0x654411800f0362 0x3c42487ce801f 0x1ba007c7270bda)) (q (w 0x8ec6998815015a 0x1c840ca8cf909c2 0x3c38d871f0e46 0x1dc440d88a304de) (w 0x2c00380170062 0x5e0ca880c801f 0x863b888a30435 0x8f2008c011002d)))) (q (q (q (w 0x5940144017832a 0x2c007871f0296 0x3c00880648063 0x2e01880070016) (w 0x222c0328cc50491 0x65400588550e92 0x1c00780650062 0x3e41180068017)) (q (w 0x56400340118ed2 0xce02a80068063 0x1f12011c3210045 0xee25884b31052) (w 0xfe00380e10331 0x23e2006c00d0f29 0x141413e4045840a 0xfb418c808501b6))) (q (q (w 0xd4c23c83b3033e 0x19405080290166 0xcc0a580070492 0x1ee411d80448093) (w 0x15b44198249000e 0x7f43358450808b 0xeec1f6833d0646 0x51430f80df008a)) (q (w 0x6c3ae86390b0e 0x199c01d856d0b8e 0x46c21280070e4e 0x13612480a10e92) (w 0x93c0c6811703f5 0x33143538559084e 0x1e7c46d87950d46 0x6c01d804d1112))))) (q (q (q (q (w 0x20cc333867f0236 0x15b439387490b8e 0x92403280a10092 0x12600384bf0066) (w 0x7ea027c0070372 0x1e7c3ca8ce30d4e 0x33140c6804d1112 0x6c01d804f0a8e)) (q (w 0x1c9c2e388330cce 0x19400380490ada 0x12625f80330492 0xc8c1348ab510a5) (w 0x12c5568cc4809b 0x2842b688c91066 0x1c019824900ca 0x126024800b01be))) (q (q (w 0xd4c1d981450081 0x106124875d148a 0x148c25585050145 0x5142f383190932) (w 0x7c4e4404f86a2 0x13c44488db0042 0x1d7430b80410252 0xd4c23c83b3033e)) (q (w 0xcc0a581350052 0xca00fc0070092 0x126c063404f8b7a 0x6406d824b17ee) (w 0x8740e5818b01f2 0x171c3dc823b0042 0x1463a486770ada 0x1340fe83df08a1)))) (q (q (q (w 0x278c1f6833d0646 0x1361dd875d0c72 0x115c0fe831b0441 0x1aa40268123013e) (w 0x18e425f80510776 0x15b42e3801b0eba 0x9243a486770f4a 0x1c00f804f0032)) (q (w 0x71c14e40518066 0x14bc0c5824b0936 0x236c10e83bb0f26 0x6402888890f2a) (w 0x1d2433b856d0b8e 0x124003801f0492 0x49400640518066 0x1e94028804b0252))) (q (q (w 0x1c00f87490cee 0x12fc01982490032 0x13c0a48352801b 0x7e003800d0092) (w 0x1e8c6618aa71869 0x92400c87b50f72 0x7f422b40498952 0x1341d38123013e)) (q (w 0xeec35480090f9e 0x1d7431c86170092 0x1e944c187270cce 0x6c00c87490cee) (w 0x7c124856d0b8e 0x260038033001a 0x1e7c3cd88db18f9 0x34393867f0012)))))) (q (q (q (q (q (w 0x67c1b480fe8013 0x1c027835308f2 0xe7422b400d8012 0x7e3ae86391192) (w 0x111c01483bb04b5 0x126019800d0492 0xe6a022c0f90089 0x14d412580db0a0a)) (q (w 0x12ac3a486770936 0xc6400f80df04fa 0x1c02283bb07da 0x3412480650142) (w 0x7e02480330012 0x1b7c077856f01f5 0x11607c814f0302 0xcc12483190441))) (q (q (w 0x14d41258864809b 0x622027c49b18ee 0x13402784db0346 0x19dc0c080ef0102) (w 0x7c02283bb0e92 0xcc124800d0092 0x331200fc049017a 0x28406f88c9042e)) (q (w 0x194005801d005a 0x1c00f856d1066 0x2e019800d0492 0xbc00ec23b0041) (w 0x92411083190742 0x38405e80db0396 0x7e00380450056 0x2a016c0350931)))) (q (q (q (w 0xcc0048049003e 0x5e406e4009801a 0x109c27481170afe 0x156416f82e10852) (w 0x1c2c2a386810d3e 0x19fc2b685f70e36 0x1c00487230e4e 0x82004c0330492)) (q (w 0x2f64068400b805e 0x72c005400d83ea 0x1fac16780cf039a 0x7e55682908017) (w 0x4f4010ca350299 0x50a019c00902ce 0x1c019805b0042 0x59c59040218012))) (q (q (w 0x1c4bb800a8067 0x2e01080090066 0x36c0e5801d0055 0x4fc03e802f000e) (w 0x240058145027a 0x7a004c0090176 0x17d42e98b0b0096 0x2e424823b0bda)) (q (w 0x4c404a80df00e5 0x2401b80070026 0x2401b80070096 0x22840034021917a) (w 0x242cd800703aa 0x7e426b84988057 0x17c0a280d908f2 0x100401580338012))))) (q (q (q (q (w 0x1bca01ac009037a 0x222022c27b13f2 0x164c2f6804509e6 0x1d7a005c0130016) (w 0x9ec09b86f308a6 0x1c00582751972 0x2224457400b8012 0x2c36d875b155a)) (q (w 0xa005c035000e 0x654001c7fb0462 0x1c2c38d870f0e3e 0xd400380090016) (w 0x16142f280c88017 0x275c2008cdd0642 0x2c00c824900ca 0x299a005c007006a))) (q (q (w 0x9ac25288e50276 0x8401840138012 0x7437440358016 0x1c01b804b029e) (w 0x7600482130396 0x337400e80a50e45 0x4c01a824901b2 0x52005c0090016)) (q (w 0x2aca00ec0071046 0xe5c32382690942 0xe1c1ab811901d2 0x11c66286df0326) (w 0x185c52288330cba 0x15b43a98af31192 0x53c37086e70eba 0x275c200804b0526)))) (q (q (q (w 0x6412480d900ca 0x1c0058009003a 0x291454f897c806b 0x2abc35e875d0496) (w 0xc400c82490802 0x2401a86cf0e1e 0x6400480cc8033 0xdc13180068063)) (q (w 0x246c36f40358012 0x53c0a581350dce 0xdc00380350492 0x6401f80df0012) (w 0x15140b040198016 0x6438b8aaf0e62 0x24003800b0062 0x6600481bc8017))) (q (q (w 0x15a018c0b90125 0xf400640358012 0x7c148824b062a 0x3605c8007051e) (w 0xf6192809b1a49 0xf417c88ad0019 0x36003800b12ee 0x6bc01ecae503bd)) (q (w 0x2e4043800d02ce 0xd40048031024e 0x17c021400d8016 0x340048031800e) (w 0x6bc043803c801b 0xd60a280090172 0x1c0c37c83210bc9 0x3cc12481550136))))))) (q (q (q (q (q (q (w 0x83c2f68681059e 0x1c124809b0e4e 0x137c4c18c4c807b 0x1b6c37486e50e92) (w 0x1c124800b007a 0x24006803500be 0x3600582fb0016 0x42a01ac0070372)) (q (w 0xb3c552890107f2 0x3cc1ff80290212 0x18e400a8681059e 0x514393875d0bda) (w 0x1c006800b003a 0x2ec0cc400d806a 0xa6004826b000e 0x9ac00980b10551))) (q (q (w 0x2c0148009000e 0x129458e400b801a 0x1c6c3858002801b 0xe3878009000e) (w 0xbaa009c71f032a 0xcac25e40298012 0xa40388499005a 0x36412481450066)) (q (w 0x2c1c6803700ca 0x3372014c01d0012 0x9240038029002e 0xe3401b801d00ca) (w 0x5a2014c0090016 0x2abc0138cdd11aa 0x92403280290d9e 0xe3401b8007003a)))) (q (q (q (w 0x2005c0090016 0x2c004835d059e 0x51405d810a8003 0x52000c00b0002) (w 0x4167800b8d02 0x600387270bda 0x1e7c27980a10111 0x7e2013c0070e46)) (q (w 0x8c098402988fa 0xae050802a8047 0x17b402585d3003d 0x7e11d88490bea) (w 0x4e387859b0025 0x284003801f004d 0x31640be8c5e803f 0x2374339818b0396))) (q (q (w 0x2c2c379823b05c6 0x34015827b0ed2 0x1c2528019024e 0x10e405a400d8012) (w 0x164c01140198002 0x14cc45a85ed0c32 0x1da4171823b0ed6 0x1d94585875b0de6)) (q (w 0x1c00f872904f6 0x6409380050886 0x162788009001a 0x1822006c0090062) (w 0x10e4004800107a6 0x1b424140198002 0x8ec2fa83f3005e 0x2a41bd801514a2))))) (q (q (q (q (w 0x17c000816f0a32 0x1c00481270142 0x17d44118038802b 0x34003801512ee) (w 0x6409380a1000a 0x2400380130022 0x140108158800b 0x29c0004005800e)) (q (w 0xa7c0d38066801b 0x84c045800d03c2 0x46000800904d6 0x40a2802902c5) (w 0x4e004800501b2 0x5626f88ab0e91 0x222c47c80bd0409 0x1943e787490476))) (q (q (w 0x2402f82490022 0x1c0098017000e 0x364008824900ca 0x52009c009000a) (w 0x166c38f8723032a 0x36400880650026 0x160048007000a 0x19740128561157d)) (q (w 0x6340ca82110462 0xd743a987271046 0x1c6c38580030ff6 0x14390870f000e) (w 0x2a146078ab28007 0x340f0401183f6 0x24003821f0316 0x363b888a30396)))) (q (q (q (w 0x400482a702bd 0x5606f819c8027 0xd740e2827b1319 0xe0018019024e) (w 0x24001804101b1 0x1c9c2f6800a802f 0x232406f8205000e 0x92405087491116)) (q (w 0x1aa005c00300ca 0x331443b81fb042e 0x1e544448ce30f3a 0x1974005804b151a) (w 0x6c3a4888b0ea6 0x199c01d87711146 0x92405080170e4e 0x1c002800300ca))) (q (q (w 0xbc00a88c88017 0x14003800b00da 0x36412480650142 0x240008003028a) (w 0x12641b9837a8017 0x3314288818d03f6 0x2c2413f8977017e 0x228c00d803b0016)) (q (w 0x1d243b886671116 0x400481450e4e 0x9240328005000e 0x14004812f0006) (w 0x21dc00888f88007 0x197433387cb09be 0x169c11d87530e4e 0x1c2c38d87210e46)))))) (q (q (w 0x1400480070006 0x6da005c0210007 0xa008c0b3036a 0x2c06c8213001a) (w 0xc01b80070096 0x4410640078012 0x36410980130396 0xdc1c68723001e)) (w 0x1c00280030012 0x51407b80008007 0x3003a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h28 h31 h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h95 h96 h112 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564808 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1109 82),Z2177,Z3637⟩,⟨(R u73 (R u65 Z449 65) 73),(R u82 Z1329 82),(R u112 Z2370 112),Z3859⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),Z2732,Z3954⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z3331,Z4079⟩⟩,⟨⟨(R u1 Z211 1),Z1158,(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),Z2512,Z3882⟩,⟨Z724,Z1763,Z2872,Z3976⟩,⟨Z950,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3488,Z4111⟩⟩,⟨⟨Z315,(R u32 Z1200 32),(R Z2273 u124 124),Z3756⟩,⟨(R Z590 u28 28),(R (R Z1473 u31 31) u61 61),Z2597,Z3910⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),(R Z2963 u125 125),Z4018⟩,⟨(R u82 Z1008 82),(R Z2089 u9 9),Z3539,Z4143⟩⟩,⟨⟨(R u40 Z362 40),(R u73 Z1267 73),(R (R Z2325 u111 111) u125 125),Z3806⟩,⟨Z621,(R u62 (R u32 Z1515 32) 62),Z2654,Z3932⟩,⟨(R u112 Z807 112),Z1877,(R u62 Z3195 62),Z4042⟩,⟨Z1051,(R u34 Z2131 34),Z3591,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),Z2185,Z3644⟩,⟨Z471,Z1337,(R u63 Z2398 63),Z3863⟩,⟨Z687,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3958⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1950 98),Z3339,Z4088⟩⟩,⟨⟨Z289,(R (R Z1179 u95 95) u119 119),(R u60 Z2231 60),Z3719⟩,⟨(R u73 Z542 73),(R (R Z1442 u96 96) u124 124),(R (R Z2538 u81 81) u97 97),Z3886⟩,⟨Z729,Z1777,Z2912,Z3983⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 Z2018 40),Z3495,Z4118⟩⟩,⟨⟨Z319,(R (R Z1230 u96 96) u120 120),Z2281,Z3774⟩,⟨Z604,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3914 u120 120)⟩,⟨Z779,(R u98 Z1829 98),(R u60 Z2969 60),Z4024⟩,⟨(R u82 Z1012 82),Z2096,Z3553,Z4147⟩⟩,⟨⟨Z385,Z1274,(R u62 Z2335 62),Z3827⟩,⟨Z633,(R (R Z1548 u96 96) u126 126),(R u60 Z2665 60),(R Z3936 u120 120)⟩,⟨Z814,Z1892,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4046 u120 120)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2151 98),Z3596,(R (R Z1070 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1130,(R Z2195 u59 59),Z3666⟩,⟨Z497,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2404 u48 48),Z3873⟩,⟨Z715,(R u98 Z1739 98),(R u62 Z2755 62),Z3965⟩,⟨Z926,(R u40 Z1960 40),Z3445,Z4097⟩⟩,⟨⟨Z302,(R u32 Z1184 32),(R Z2245 u48 48),Z3733⟩,⟨(R u73 Z550 73),Z1447,(R u34 (R u18 Z2557 18) 34),Z3898⟩,⟨(R Z748 u31 31),(R (R Z1794 u67 67) u97 97),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨(R u18 Z974 18),(R (R u40 Z2033 40) u48 48),Z3505,Z4125⟩⟩,⟨⟨Z335,Z1242,(R Z2297 u61 61),Z3789⟩,⟨Z611,(R u32 Z1501 32),Z2636,Z3920⟩,⟨(R u32 Z785 32),Z1852,Z3001,Z4029⟩,⟨Z1032,(R u73 Z2103 73),Z3570,Z4155⟩⟩,⟨⟨(R Z405 u104 104),(R u18 Z1293 18),(R u62 Z2349 62),Z3832⟩,⟨(R u73 Z645 73),(R u32 Z1620 32),Z2700,Z3943⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1904 u69 69) u97 97),Z3318,Z4054⟩,⟨(R u18 Z1077 18),(R u98 Z2160 98),Z3616,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1151 u31 31) u55 55),Z2211,Z3688⟩,⟨Z519,Z1375,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3877⟩,⟨Z720,Z1746,Z2789,Z3971⟩,⟨Z937,Z1997,Z3464,Z4107⟩⟩,⟨⟨Z308,(R u32 Z1190 32),(R u112 Z2256 112),Z3739⟩,⟨Z565,Z1464,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨Z752,Z1799,Z2958,Z4007⟩,⟨(R u82 Z998 82),Z2070,Z3524,(R Z4129 u120 120)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z1260 u9 9),Z2307,Z3800⟩,⟨Z615,(R u62 Z1507 62),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R u32 Z794 32),Z1867,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4036⟩,⟨Z1043,Z2117,Z3577,Z1043⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1316 82),(R u112 Z2359 112),Z3840⟩,⟨(R u73 Z651 73),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u18 Z894 18),(R u40 (R u34 Z1916 34) 40),Z3324,Z4059⟩,⟨(R u18 Z1094 18),Z2171,Z3620,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1113 82),Z2179,Z3639⟩,⟨(R u73 (R u65 Z450 65) 73),(R u82 Z1331 82),(R Z2380 u126 126),Z3860⟩,⟨(R u73 Z663 73),(R u34 (R u1 Z1669 1) 34),Z2736,Z3955⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z3333,Z4081⟩⟩,⟨⟨(R u1 Z212 1),Z1161,(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),Z2513,Z3883⟩,⟨Z725,Z1764,(R u40 Z2875 40),(R Z3977 u120 120)⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),Z3489,Z4114⟩⟩,⟨⟨Z316,(R u32 Z1202 32),Z2276,Z3763⟩,⟨Z594,Z1478,Z2598,Z3911⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1813 34),(R (R Z2964 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1009 82),Z2091,Z3540,Z4144⟩⟩,⟨⟨(R u40 Z363 40),Z1268,(R (R Z2326 u111 111) u125 125),Z3809⟩,⟨Z622,(R u62 (R u32 Z1516 32) 62),(R u60 Z2655 60),Z3933⟩,⟨Z808,Z1880,(R u62 Z3196 62),Z4043⟩,⟨Z1053,(R u34 Z2134 34),Z3593,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),(R Z2191 u59 59),Z3651⟩,⟨(R u73 Z486 73),Z1341,(R u63 Z2399 63),Z3864⟩,⟨Z706,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3961⟩,⟨Z917,(R Z1955 u104 104),Z3341,Z4091⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1180 u95 95) u119 119),(R u60 Z2233 60),Z3722⟩,⟨Z544,(R (R Z1443 u96 96) u124 124),(R (R Z2539 u81 81) u97 97),Z3895⟩,⟨Z731,Z1778,Z2921,Z3985⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 Z2021 40),Z3496,Z4119⟩⟩,⟨⟨Z320,Z1235,Z2283,Z3784⟩,⟨Z605,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨(R u32 Z780 32),(R u98 Z1839 98),(R u62 Z2971 62),Z4026⟩,⟨Z1023,(R u73 Z2097 73),Z3559,Z4148⟩⟩,⟨⟨(R Z401 u104 104),(R u73 Z1277 73),(R u62 Z2337 62),Z3828⟩,⟨Z634,(R (R Z1549 u96 96) u126 126),Z2670,Z3937⟩,⟨(R u112 Z816 112),(R (R Z1900 u69 69) u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4047⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2154 98),Z3613,(R (R Z1072 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨Z158,Z1132,(R Z2196 u59 59),Z3682⟩,⟨(R Z511 u66 66),(R (R Z1367 u31 31) u59 59),(R u128 (R u112 Z2473 112) 128),Z3874⟩,⟨Z717,(R u98 Z1740 98),(R u62 Z2761 62),Z3967⟩,⟨Z934,(R u40 Z1963 40),Z3460,Z4103⟩⟩,⟨⟨Z303,Z1186,(R u112 Z2250 112),Z3735⟩,⟨(R u73 Z551 73),Z1452,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨(R Z749 u31 31),(R (R Z1795 u67 67) u97 97),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u18 Z982 18),Z2064,Z3510,Z4126⟩⟩,⟨⟨Z336,Z1248,(R Z2299 u61 61),Z3791⟩,⟨Z612,(R u32 Z1502 32),(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨Z788,Z1854,(R (R Z3017 u124 124) u126 126),(R Z4030 u120 120)⟩,⟨Z1037,(R u73 Z2106 73),Z3572,(R Z4158 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u18 Z1305 18),(R Z2351 u48 48),Z3833⟩,⟨Z647,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2707,Z3944⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3319,Z4055⟩,⟨(R u18 Z1081 18),(R u98 Z2161 98),Z3617,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1153 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3691⟩,⟨Z522,Z1381,Z2488,Z3879⟩,⟨Z721,Z1751,(R (R Z2801 u120 120) u126 126),Z3973⟩,⟨Z938,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3465,Z4108⟩⟩,⟨⟨Z309,(R u32 Z1191 32),Z2258,Z3741⟩,⟨Z572,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R Z772 u111 111),(R u40 (R u34 Z1800 34) 40),(R (R Z2959 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u82 Z999 82),Z2076,Z3525,Z4130⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1262,Z2309,Z3801⟩,⟨Z616,(R u62 Z1509 62),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R Z799 u48 48),Z1872,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4038⟩,⟨Z1044,(R u34 Z2119 34),Z3578,Z1044⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1319 82),Z2362,Z3841⟩,⟨Z654,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1917 34) 40),Z3325,Z4060⟩,⟨(R u82 Z1103 82),Z2172,Z3632,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1114 82),Z2181,Z3641⟩,⟨(R u73 (R u65 Z452 65) 73),(R u82 Z1332 82),(R u63 Z2394 63),Z3861⟩,⟨(R Z668 u69 69),(R u34 Z1714 34),Z2745,Z3956⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3335,Z4083⟩⟩,⟨⟨(R u1 Z213 1),Z1167,Z2223,Z3716⟩,⟨(R u73 Z539 73),Z1423,Z2525,Z3884⟩,⟨Z726,Z1768,(R u40 Z2878 40),Z3978⟩,⟨Z961,(R u40 Z2014 40),Z3491,Z4116⟩⟩,⟨⟨Z317,Z1211,Z2277,Z3765⟩,⟨Z599,Z1481,Z2604,Z3912⟩,⟨Z777,(R u98 Z1827 98),Z2965,Z4022⟩,⟨(R u82 Z1010 82),Z2093,Z3542,(R Z4145 u120 120)⟩⟩,⟨⟨Z380,(R u73 Z1271 73),(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z628,Z1532,(R u60 Z2656 60),Z3934⟩,⟨(R u112 Z810 112),Z1881,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4044⟩,⟨Z1058,(R u98 Z2145 98),Z3594,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1121 82),(R Z2193 u59 59),Z3661⟩,⟨(R u73 Z488 73),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2401 63),Z3866⟩,⟨Z707,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨Z922,Z1958,Z3385,Z4093⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1181 u95 95) u119 119),(R u60 Z2239 60),Z3724⟩,⟨Z545,(R (R Z1445 u96 96) u124 124),Z2541,Z3896⟩,⟨Z735,Z1780,Z2922,Z3989⟩,⟨Z970,(R u40 Z2027 40),Z3498,(R Z4120 u120 120)⟩⟩,⟨⟨Z323,Z1236,Z2287,Z3786⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z782,(R u98 Z1841 98),(R u62 (R u60 Z2977 60) 62),Z4027⟩,⟨Z1025,(R u73 Z2100 73),Z3560,Z4153⟩⟩,⟨⟨(R Z403 u104 104),(R u73 Z1280 73),(R u62 Z2339 62),Z3829⟩,⟨Z638,(R (R Z1550 u96 96) u126 126),(R (R Z2695 u120 120) u124 124),Z3940⟩,⟨(R u112 Z818 112),(R (R Z1901 u69 69) u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4051⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2157 98),Z3614,(R (R Z1074 u69 69) u81 81)⟩⟩⟩,⟨⟨⟨Z184,Z1135,Z2198,Z3684⟩,⟨Z512,Z1369,(R u128 (R u112 Z2477 112) 128),Z3875⟩,⟨Z718,(R u98 Z1742 98),(R u62 Z2767 62),Z3969⟩,⟨Z935,(R u40 Z1965 40),Z3462,Z4104⟩⟩,⟨⟨Z305,(R u32 Z1187 32),Z2253,Z3737⟩,⟨(R u73 Z554 73),Z1453,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨(R Z750 u31 31),(R (R Z1796 u67 67) u97 97),(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨(R Z995 u28 28),Z2065,Z3517,Z4127⟩⟩,⟨⟨Z346,(R Z1256 u9 9),(R Z2300 u61 61),Z3792⟩,⟨Z613,(R u32 Z1503 32),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R u32 Z789 32),Z1860,(R u60 Z3085 60),Z4031⟩,⟨Z1038,(R u73 Z2109 73),Z3574,Z4159⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u18 Z1306 18),(R u112 Z2356 112),Z3835⟩,⟨Z648,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2710,Z3945⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1906 34) 40),Z3321,Z4057⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3618,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1154 u31 31) u55 55),(R Z2218 u111 111),Z3697⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),Z2499,Z3880⟩,⟨Z722,Z1752,(R (R Z2805 u120 120) u126 126),Z3974⟩,⟨Z940,(R (R Z2007 u104 104) u119 119),Z3467,Z4109⟩⟩,⟨⟨Z310,Z1192,(R u112 Z2262 112),Z3745⟩,⟨Z578,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨(R u82 Z1000 82),(R Z2086 u9 9),Z3536,Z4141⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u73 Z1264 73),Z2311,Z3803⟩,⟨Z617,(R u62 Z1510 62),Z2647,Z3929⟩,⟨Z804,Z1874,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4039⟩,⟨Z1046,(R u34 Z2122 34),Z3579,Z1046⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1323 82),Z2364,Z3854⟩,⟨(R u73 Z656 73),(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3327,(R Z4061 u120 120)⟩,⟨(R u82 Z1107 82),Z2174,Z3633,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1115 82),Z2183,Z3642⟩,⟨(R u73 Z455 73),(R u82 Z1334 82),(R u63 Z2396 63),Z3862⟩,⟨Z671,(R u34 Z1715 34),(R (R Z2747 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z3337,Z4087⟩⟩,⟨⟨Z288,(R (R Z1177 u95 95) u119 119),(R u60 Z2226 60),Z3718⟩,⟨(R u73 Z541 73),Z1428,(R (R Z2537 u81 81) u97 97),Z3885⟩,⟨Z728,Z1769,(R (R Z2881 u55 55) u64 64),Z3981⟩,⟨(R (R Z964 u67 67) u81 81),(R u40 Z2017 40),Z3493,Z4117⟩⟩,⟨⟨Z318,Z1214,Z2278,Z3773⟩,⟨Z600,(R (R Z1495 u95 95) u125 125),Z2610,Z3913⟩,⟨Z778,(R u98 Z1828 98),(R u62 (R u60 Z2966 60) 62),Z4023⟩,⟨(R u82 Z1011 82),(R u73 Z2094 73),Z3543,(R Z4146 u120 120)⟩⟩,⟨⟨Z382,(R u73 Z1273 73),Z2329,Z3826⟩,⟨Z632,Z1534,(R u60 Z2664 60),Z3935⟩,⟨(R u112 Z812 112),Z1886,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4045⟩,⟨Z1064,(R u98 Z2148 98),Z3595,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,(R Z2194 u59 59),Z3665⟩,⟨(R u73 Z491 73),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2402 63),Z3868⟩,⟨Z709,(R u98 Z1737 98),Z2753,Z3964⟩,⟨Z924,(R u40 Z1959 40),Z3437,(R Z4095 u120 120)⟩⟩,⟨⟨Z300,Z1182,(R u60 Z2243 60),Z3732⟩,⟨Z548,(R (R Z1446 u96 96) u124 124),(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨(R Z747 u31 31),Z1789,(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨(R u18 Z971 18),(R u40 Z2030 40),Z3500,Z4121⟩⟩,⟨⟨Z334,Z1239,Z2294,Z3787⟩,⟨Z607,Z1500,(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R u32 Z783 32),(R Z1850 u104 104),(R u62 (R u60 Z2978 60) 62),Z4028⟩,⟨Z1027,Z2102,Z3564,(R Z4154 u120 120)⟩⟩,⟨⟨(R Z404 u104 104),Z1288,(R u62 Z2348 62),Z3830⟩,⟨(R Z643 u9 9),(R (R Z1552 u96 96) u126 126),(R (R Z2699 u120 120) u124 124),Z3941⟩,⟨(R u112 Z821 112),(R (R Z1903 u69 69) u97 97),Z3317,Z4053⟩,⟨Z1076,(R u98 Z2158 98),Z3615,Z1076⟩⟩⟩,⟨⟨⟨Z185,Z1141,Z2205,Z3686⟩,⟨Z518,Z1370,(R u128 (R u112 Z2480 112) 128),Z3876⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2768 62),Z3970⟩,⟨Z936,(R Z1984 u55 55),Z3463,Z4106⟩⟩,⟨⟨Z306,Z1189,(R u112 Z2254 112),Z3738⟩,⟨Z557,Z1455,(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨Z751,(R (R Z1798 u67 67) u97 97),Z2946,Z4005⟩,⟨(R u82 Z997 82),Z2067,Z3521,Z4128⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z1259 u9 9),(R Z2302 u61 61),Z3799⟩,⟨Z614,(R u62 (R u32 Z1504 32) 62),(R Z2644 u123 123),Z3924⟩,⟨(R u32 Z791 32),Z1866,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4034⟩,⟨Z1039,(R Z2111 u97 97),Z3575,(R Z4162 u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1311 u28 28),(R u112 Z2357 112),Z3837⟩,⟨(R u73 Z650 73),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2719,Z3947⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z3323,Z4058⟩,⟨(R u18 Z1087 18),Z2170,Z3619,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1155 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3699⟩,⟨Z530,(R (R Z1390 u95 95) u123 123),Z2511,Z3881⟩,⟨Z723,Z1754,(R u40 Z2871 40),Z3975⟩,⟨Z948,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3473,(R Z4110 u120 120)⟩⟩,⟨⟨Z314,(R u32 Z1197 32),(R u112 Z2267 112),Z3752⟩,⟨(R Z588 u28 28),(R (R Z1471 u31 31) u61 61),Z2594,Z3908⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1007 82),(R Z2088 u9 9),Z3538,Z4142⟩⟩,⟨⟨Z353,Z1265,(R (R Z2323 u111 111) u125 125),Z3805⟩,⟨Z618,(R u62 (R u32 Z1513 32) 62),(R u60 Z2652 60),Z3930⟩,⟨Z805,Z1875,(R u62 Z3194 62),Z4040⟩,⟨Z1048,(R u34 Z2128 34),Z3589,Z1048⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1325 82),(R u112 Z2368 112),Z3858⟩,⟨(R u73 Z657 73),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3328,Z4062⟩,⟨(R u82 Z1108 82),Z2175,Z3635,(R u82 Z1108 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
