import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1640593 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443449557) (lf 16912449632) (lf 9518817198302440800262)) (node (lf 1859747) (lf 132507057856721) (lf 1859747) (lf 1859747)) (node (lf 132504104607917) (lf 3424567) (lf 132504104607917) (lf 132504104607917)) (node (lf 16980123835) (lf 136349911810076) (lf 16980123835) (lf 16980123835))) (node (node (lf 909820593553113227) (lf 139103053717661) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 100617059360903) (lf 136905641320661) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213631667) (lf 3391835) (lf 133603213631667) (lf 133603213631667)) (node (lf 12953526449) (lf 15436374118) (lf 12953526449) (lf 12953526449))) (node (node (lf 119307817394327) (lf 127558852821158) (lf 119307817394327) (lf 119307817394327)) (node (lf 32438747488267) (lf 136904768684216) (lf 32438747488267) (lf 32438747488267)) (node (lf 1396146674501828630) (lf 3391859) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638012103) (lf 138550679928886) (lf 15638012103) (lf 15638012103))) (node (node (lf 53328528793617) (lf 1630361895557480490) (lf 53328528793617) (lf 53328528793617)) (node (lf 1360113478899417126) (lf 3293443) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 136902151184565) (lf 131951059927056) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832738445) (lf 786499) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 1204363) (lf 1540278906820018198) (lf 131957099724906) (lf 1204363)) (node (lf 1482921) (lf 132506990543024) (lf 1482921) (lf 1482921)) (node (lf 132503030800529) (lf 3391803) (lf 132503030800529) (lf 132503030800529)) (node (lf 12953493661) (lf 16107044894) (lf 12953493661) (lf 12953493661))) (node (node (lf 5570224147) (lf 12986944727638820388896) (lf 5570224147) (lf 5570224147)) (node (lf 1384489) (lf 139104933028053) (lf 1384489) (lf 1384489)) (node (lf 8929061900174174208146) (lf 3318163) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 614467) (lf 16644333688) (lf 614467) (lf 614467))) (node (node (lf 50031738740763) (lf 108807751488355205353373736) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816082649227) (lf 139104597410012) (lf 102816082649227) (lf 102816082649227)) (node (lf 100617327796375) (lf 3539315) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270217) (lf 136351925076026) (lf 14564270217) (lf 14564270217))) (node (node (lf 53328528777233) (lf 129758144315562) (lf 53328528777233) (lf 53328528777233)) (node (lf 11812593834) (lf 3514795) (lf 11812593834) (lf 11812593834)) (node (lf 136902151184537) (lf 100065759117336) (lf 136902151184537) (lf 136902151184537)) (node (lf 1712209) (lf 16643981398) (lf 1712209) (lf 1712209)))) (node (node (node (lf 4764917767) (lf 136903761928345) (lf 136355548954736) (lf 4764917767)) (node (lf 30239724216359) (lf 1666395090623021106) (lf 30239724216359) (lf 30239724216359)) (node (lf 32439284441139) (lf 3522875) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980123805) (lf 12215148598) (lf 16980123805) (lf 16980123805))) (node (node (lf 30238650343447) (lf 128658297348258) (lf 30238650343447) (lf 30238650343447)) (node (lf 15637749927) (lf 2039929) (lf 15637749927) (lf 15637749927)) (node (lf 1482931) (lf 3506535) (lf 1482931) (lf 1482931)) (node (lf 1745097) (lf 131953073193006) (lf 1745097) (lf 1745097))) (node (node (lf 1318945) (lf 136904835915945) (lf 1318945) (lf 1318945)) (node (lf 8633913990596238000266) (lf 1024065) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1515577) (lf 3187075) (lf 1515577) (lf 1515577)) (node (lf 15772246155) (lf 12885639232) (lf 15772246155) (lf 15772246155))) (node (node (lf 106113677893777) (lf 132507057873069) (lf 106113677893777) (lf 106113677893777)) (node (lf 106114751783085) (lf 3440927) (lf 106114751783085) (lf 106114751783085)) (node (lf 172627285393450) (lf 131951596797976) (lf 172627285393450) (lf 172627285393450)) (node (lf 1080978823225868432) (lf 16643981402) (lf 1080978823225868432) (lf 1080978823225868432)))) (node (node (node (lf 110512261177481) (lf 1558296054712647706) (lf 138555109113976) (lf 110512261177481)) (node (lf 100617059377319) (lf 134156727763122) (lf 100617059377319) (lf 100617059377319)) (node (lf 100617462112403) (lf 3424599) (lf 100617462112403) (lf 100617462112403)) (node (lf 1135012671697354908) (lf 1335363) (lf 1135012671697354908) (lf 1135012671697354908))) (node (node (lf 100615582834835) (lf 958565) (lf 100615582834835) (lf 100615582834835)) (node (lf 15637749897) (lf 136905641107641) (lf 15637749897) (lf 15637749897)) (node (lf 2007221) (lf 3441003) (lf 2007221) (lf 2007221)) (node (lf 13490512007) (lf 12214517814) (lf 13490512007) (lf 13490512007))) (node (node (lf 53328528793629) (lf 1080992019110232232) (lf 53328528793629) (lf 53328528793629)) (node (lf 15906250925) (lf 925793) (lf 15906250925) (lf 15906250925)) (node (lf 106115288719513) (lf 85771570872336) (lf 106115288719513) (lf 106115288719513)) (node (lf 13758980237) (lf 131954281152576) (lf 13758980237) (lf 13758980237))) (node (node (lf 811043) (lf 1080994218401956012) (lf 811043) (lf 811043)) (node (lf 106114751783057) (lf 3326245) (lf 106114751783057) (lf 106114751783057)) (node (lf 12550824107) (lf 102265050841116) (lf 12550824107) (lf 12550824107)) (node (lf 14228807826) (lf 15704342624) (lf 14228807826) (lf 14228807826))))) (node (node (node (node (lf 1138823) (lf 1540279456911474758) (lf 131956831289446) (lf 1138823)) (node (lf 10773348927599370633250) (lf 132507057660081) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132503030833297) (lf 3473719) (lf 132503030833297) (lf 132503030833297)) (node (lf 16980074677) (lf 138548935098396) (lf 16980074677) (lf 16980074677))) (node (node (lf 918828892453707914) (lf 139103053652125) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 127005875364007) (lf 136905641320629) (lf 127005875364007) (lf 127005875364007)) (node (lf 133602945163411) (lf 3440987) (lf 133602945163411) (lf 133602945163411)) (node (lf 12953526433) (lf 15704809578) (lf 12953526433) (lf 12953526433))) (node (node (lf 32437673631771) (lf 127558852591782) (lf 32437673631771) (lf 32437673631771)) (node (lf 58827831894059) (lf 1121530463204868280) (lf 58827831894059) (lf 58827831894059)) (node (lf 1396146674501730326) (lf 3424627) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14564335817) (lf 105565599039546) (lf 14564335817) (lf 14564335817))) (node (node (lf 53330676293663) (lf 129207851638955) (lf 53330676293663) (lf 53330676293663)) (node (lf 97318524510375) (lf 3350935) (lf 97318524510375) (lf 97318524510375)) (node (lf 136901614280857) (lf 136349106503696) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906480269) (lf 15704342595) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 1335435) (lf 1777753) (lf 136355146301546) (lf 1335435)) (node (lf 1482925) (lf 132506722107568) (lf 1482925) (lf 1482925)) (node (lf 132504104607889) (lf 3440955) (lf 132504104607889) (lf 132504104607889)) (node (lf 16980123829) (lf 16643981342) (lf 16980123829) (lf 16980123829))) (node (node (lf 12013723795) (lf 1859683) (lf 12013723795) (lf 12013723795)) (node (lf 7046832169) (lf 139104933028021) (lf 7046832169) (lf 7046832169)) (node (lf 1482805) (lf 3375457) (lf 1482805) (lf 1482805)) (node (lf 811075) (lf 16912769148) (lf 811075) (lf 811075))) (node (node (lf 102265051635858) (lf 136905372803303) (lf 102265051635858) (lf 102265051635858)) (node (lf 129205167055019) (lf 1024121) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135846) (lf 3309941) (lf 101167352135846) (lf 101167352135846)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051))) (node (node (lf 53328528744465) (lf 1941613) (lf 53328528744465) (lf 53328528744465)) (node (lf 11812593830) (lf 3547567) (lf 11812593830) (lf 11812593830)) (node (lf 136901614182553) (lf 105563317338136) (lf 136901614182553) (lf 136901614182553)) (node (lf 16174948557) (lf 16912449622) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 11208417415) (lf 119311240331416) (lf 138554572243056) (lf 11208417415)) (node (lf 30239724199943) (lf 134706483716275) (lf 30239724199943) (lf 30239724199943)) (node (lf 32439284424723) (lf 3522881) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980025501) (lf 12483584058) (lf 16980025501) (lf 16980025501))) (node (node (lf 47830836387863) (lf 133056343859362) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416589993) (lf 8121131065) (lf 12416589993) (lf 12416589993)) (node (lf 16443154611) (lf 3539303) (lf 16443154611) (lf 16443154611)) (node (lf 1745101) (lf 136351119769646) (lf 1745101) (lf 1745101))) (node (node (lf 18144022470681) (lf 136905372803273) (lf 18144022470681) (lf 18144022470681)) (node (lf 11879686315) (lf 991345) (lf 11879686315) (lf 11879686315)) (node (lf 106115288719541) (lf 3416479) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315497035) (lf 12885688384) (lf 7315497035) (lf 7315497035))) (node (node (lf 106113677861009) (lf 139104396091597) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030849709) (lf 3490079) (lf 132503030849709) (lf 132503030849709)) (node (lf 172627285393434) (lf 136349643374616) (lf 172627285393434) (lf 172627285393434)) (node (lf 1728595) (lf 16912449626) (lf 1728595) (lf 1728595)))) (node (node (node (lf 900812294652502150) (lf 1558296054712582170) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 127005338443943) (lf 2007157) (lf 127005338443943) (lf 127005338443943)) (node (lf 133602945179827) (lf 3473751) (lf 133602945179827) (lf 133602945179827)) (node (lf 1135012671697289372) (lf 786467) (lf 1135012671697289372) (lf 1135012671697289372))) (node (node (lf 100615582834823) (lf 1612345848116297766) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400875) (lf 136905574121688) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 3457387) (lf 1499191) (lf 1499191)) (node (lf 126457260597382) (lf 12214599734) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 18144022437905) (lf 1117024664621220008) (lf 18144022437905) (lf 18144022437905)) (node (lf 1941677) (lf 925761) (lf 1941677) (lf 1941677)) (node (lf 136902151184567) (lf 9663922192) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832771277) (lf 133053792796736) (lf 14832771277) (lf 14832771277))) (node (node (lf 1368227) (lf 1135037413930401964) (lf 1368227) (lf 1368227)) (node (lf 132504104607919) (lf 3457327) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953542837) (lf 105563585773596) (lf 12953542837) (lf 12953542837)) (node (lf 7852433491) (lf 16107044960) (lf 7852433491) (lf 7852433491))))) (node (node (node (node (lf 1204359) (lf 1540279456911474710) (lf 136354877866086) (lf 1204359)) (node (lf 1482915) (lf 132506990739664) (lf 1482915) (lf 1482915)) (node (lf 106114751733905) (lf 3506487) (lf 106114751733905) (lf 106114751733905)) (node (lf 16980074669) (lf 12885426206) (lf 16980074669) (lf 16980074669))) (node (node (lf 3154370577) (lf 121510263619740) (lf 3154370577) (lf 3154370577)) (node (lf 6715398561535624495238) (lf 139104664576213) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6863008549520194945170) (lf 3490139) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12953460897) (lf 16107462768) (lf 12953460897) (lf 12953460897))) (node (node (lf 50029859676187) (lf 127008761233574) (lf 50029859676187) (lf 50029859676187)) (node (lf 58827831861259) (lf 2072701) (lf 58827831861259) (lf 58827831861259)) (node (lf 1396146124410372118) (lf 3473779) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638077641) (lf 12483035194) (lf 15638077641) (lf 15638077641))) (node (node (lf 53328528777241) (lf 129758144512202) (lf 53328528777241) (lf 53328528777241)) (node (lf 96768768688294) (lf 3449251) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115288604825) (lf 138548129792016) (lf 106115288604825) (lf 106115288604825)) (node (lf 1712331) (lf 786518) (lf 1712331) (lf 1712331)))) (node (node (node (lf 1335443) (lf 53332287348761) (lf 138554169589866) (lf 1335443)) (node (lf 98967590600866) (lf 1666395641519816786) (lf 98967590600866) (lf 98967590600866)) (node (lf 7084346957107568115856) (lf 3473723) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12953428125) (lf 16912449566) (lf 12953428125) (lf 12953428125))) (node (node (lf 14161436819) (lf 63229100089443) (lf 14161436819) (lf 14161436819)) (node (lf 11879653543) (lf 136905641074869) (lf 11879653543) (lf 11879653543)) (node (lf 7852204085) (lf 3514795) (lf 7852204085) (lf 7852204085)) (node (lf 11953940565911115726914) (lf 105564793733166) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 102265051635850) (lf 132506789404841) (lf 102265051635850) (lf 102265051635850)) (node (lf 129204361715851) (lf 1024113) (lf 129204361715851) (lf 129204361715851)) (node (lf 101167352135830) (lf 3342709) (lf 101167352135830) (lf 101167352135830)) (node (lf 58829979607051) (lf 12885450816) (lf 58829979607051) (lf 58829979607051))) (node (node (lf 53330676293657) (lf 139104396091627) (lf 53330676293657) (lf 53330676293657)) (node (lf 11745444006) (lf 3359007) (lf 11745444006) (lf 11745444006)) (node (lf 7084382990303170461848) (lf 10201251864) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16174948553) (lf 786522) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 13355901063) (lf 50033349713947) (lf 136355683172466) (lf 13355901063)) (node (lf 56628540203047) (lf 134156727894226) (lf 56628540203047) (lf 56628540203047)) (node (lf 63225878470707) (lf 3547567) (lf 63225878470707) (lf 63225878470707)) (node (lf 16979959965) (lf 12885426211) (lf 16979959965) (lf 16979959965))) (node (node (lf 47832447000599) (lf 133056612294818) (lf 47832447000599) (lf 47832447000599)) (node (lf 15637815465) (lf 8121032761) (lf 15637815465) (lf 15637815465)) (node (lf 1515701) (lf 3309929) (lf 1515701) (lf 1515701)) (node (lf 14228750536) (lf 138550143057966) (lf 14228750536) (lf 14228750536))) (node (node (lf 18144022470673) (lf 136905372803241) (lf 18144022470673) (lf 18144022470673)) (node (lf 1417387) (lf 991329) (lf 1417387) (lf 1417387)) (node (lf 136901614297269) (lf 3383707) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027432139) (lf 126456722931776) (lf 14027432139) (lf 14027432139))) (node (node (lf 88521156264080) (lf 139104396091565) (lf 88521156264080) (lf 88521156264080)) (node (lf 106114751783081) (lf 3522847) (lf 106114751783081) (lf 106114751783081)) (node (lf 172627285327898) (lf 138548666662936) (lf 172627285327898) (lf 172627285327898)) (node (lf 63228026216531) (lf 827488) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 13624254603) (lf 1810525) (lf 13624254603) (lf 13624254603)) (node (lf 100616656707719) (lf 112434676557187076642734132) (lf 100616656707719) (lf 100616656707719)) (node (lf 133603213615283) (lf 3490135) (lf 133603213615283) (lf 133603213615283)) (node (lf 1135009372759752860) (lf 1335392) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 83573018345606) (lf 1612345298024710182) (lf 83573018345606) (lf 83573018345606)) (node (lf 32438747504683) (lf 136905574121656) (lf 32438747504683) (lf 32438747504683)) (node (lf 31339772796951) (lf 3539307) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047028807) (lf 131953610063926) (lf 7047028807) (lf 7047028807))) (node (node (lf 35736342749209) (lf 1630362445917470794) (lf 35736342749209) (lf 35736342749209)) (node (lf 15906218125) (lf 794689) (lf 15906218125) (lf 15906218125)) (node (lf 136901614297257) (lf 105562780467216) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906513101) (lf 136352327729216) (lf 15906513101) (lf 15906513101))) (node (node (lf 1400995) (lf 1974385) (lf 1400995) (lf 1400995)) (node (lf 132503030849681) (lf 3522863) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953542829) (lf 10469769244) (lf 12953542829) (lf 12953542829)) (node (lf 14564368595) (lf 16241279072) (lf 14564368595) (lf 14564368595))))) (node (node (node (node (lf 1335431) (lf 1540279456911376406) (lf 138553901154406) (lf 1335431)) (node (lf 1417385) (lf 132506990739632) (lf 1417385) (lf 1417385)) (node (lf 132504104607913) (lf 3522871) (lf 132504104607913) (lf 132504104607913)) (node (lf 16980074653) (lf 786462) (lf 16980074653) (lf 16980074653))) (node (node (lf 936845489248239752) (lf 6510321753) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8486285992611741450374) (lf 139104664576181) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929061901273753084066) (lf 3539291) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 106115221553312) (lf 16241680498) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 50031738724379) (lf 1908841) (lf 50031738724379) (lf 50031738724379)) (node (lf 129205167038635) (lf 16980549869) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107957911) (lf 3506547) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638143177) (lf 131953878499386) (lf 15638143177) (lf 15638143177))) (node (node (lf 35736342732817) (lf 129758144512170) (lf 35736342732817) (lf 35736342732817)) (node (lf 96768768688294) (lf 3482023) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184553) (lf 10200793112) (lf 136902151184553) (lf 136902151184553)) (node (lf 13960298694) (lf 16107044950) (lf 13960298694) (lf 13960298694)))) (node (node (node (lf 89070240874630) (lf 136903762026649) (lf 133057014022256) (lf 89070240874630)) (node (lf 1368103) (lf 1666395641519816754) (lf 1368103) (lf 1368103)) (node (lf 1466419) (lf 3506491) (lf 1466419) (lf 1466419)) (node (lf 16980123821) (lf 11678277678) (lf 16980123821) (lf 16980123821))) (node (node (lf 1237015) (lf 133606435250403) (lf 1237015) (lf 1237015)) (node (lf 12416524455) (lf 1135041812513849524) (lf 12416524455) (lf 12416524455)) (node (lf 12416622771) (lf 3457383) (lf 12416622771) (lf 12416622771)) (node (lf 1679561) (lf 11677728814) (lf 1679561) (lf 1679561))) (node (node (lf 1288047087694594070) (lf 136904835915977) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 6862972516324592599178) (lf 1024097) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101167352037526) (lf 3449251) (lf 101167352037526) (lf 101167352037526)) (node (lf 15772262603) (lf 12885606464) (lf 15772262603) (lf 15772262603))) (node (node (lf 106113677893785) (lf 132507057873101) (lf 106113677893785) (lf 106113677893785)) (node (lf 1450033) (lf 3408159) (lf 1450033) (lf 1450033)) (node (lf 1531963) (lf 10201333784) (lf 1531963) (lf 1531963)) (node (lf 16174948497) (lf 16107044954) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 13356032135) (lf 1558296054712647754) (lf 138554706460786) (lf 13356032135)) (node (lf 56628540137479) (lf 134156727894194) (lf 56628540137479) (lf 56628540137479)) (node (lf 102816619602099) (lf 3293509) (lf 102816619602099) (lf 102816619602099)) (node (lf 864793395117523100) (lf 12886237248) (lf 864793395117523100) (lf 864793395117523100))) (node (node (lf 47832447049751) (lf 860261) (lf 47832447049751) (lf 47832447049751)) (node (lf 15637881001) (lf 136905641238745) (lf 15637881001) (lf 15637881001)) (node (lf 16443187381) (lf 3391851) (lf 16443187381) (lf 16443187381)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279))) (node (node (lf 35736342749213) (lf 132506789159081) (lf 35736342749213) (lf 35736342749213)) (node (lf 1450157) (lf 991297) (lf 1450157) (lf 1450157)) (node (lf 106115288719529) (lf 83572547584016) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832738507) (lf 128655746220096) (lf 14832738507) (lf 14832738507))) (node (node (lf 352291) (lf 132507057627309) (lf 352291) (lf 352291)) (node (lf 132503030849705) (lf 3178789) (lf 132503030849705) (lf 132503030849705)) (node (lf 1414162721943142426) (lf 10469228572) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 63228026183699) (lf 15435874400) (lf 63228026183699) (lf 63228026183699)))) (node (node (node (lf 13624500363) (lf 53332555816989) (lf 13624500363) (lf 13624500363)) (node (lf 127005875314855) (lf 139104933028083) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816619585683) (lf 3539287) (lf 102816619585683) (lf 102816619585683)) (node (lf 1441187618644951072) (lf 1335397) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 1253401) (lf 127558852821190) (lf 1253401) (lf 1253401)) (node (lf 58827831877675) (lf 136905573990584) (lf 58827831877675) (lf 58827831877675)) (node (lf 1396146674501828646) (lf 3482023) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14564270279) (lf 136351656640566) (lf 14564270279) (lf 14564270279))) (node (node (lf 53328528793625) (lf 1630362445917470762) (lf 53328528793625) (lf 53328528793625)) (node (lf 1433647) (lf 3162371) (lf 1433647) (lf 1433647)) (node (lf 136901614297241) (lf 9664462864) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906611405) (lf 138551351017536) (lf 15906611405) (lf 15906611405))) (node (node (lf 1466531) (lf 7584194609) (lf 1466531) (lf 1466531)) (node (lf 106114751766673) (lf 3408183) (lf 106114751766673) (lf 106114751766673)) (node (lf 12953542813) (lf 131951865233436) (lf 12953542813) (lf 12953542813)) (node (lf 14832836821) (lf 16643981408) (lf 14832836821) (lf 14832836821))))))
set_option maxRecDepth 65536 in
private def p1640593 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb220dc1c30369 0x12402742ed86aa 0xc4e175831286ab 0xcba176c2ed0655) (w 0xbac17a432b85ce 0xec050814e85eb 0x107601b8354865f 0x49220fc0f301d1)) (q (w 0x9b41424421825e 0x109614f82988847 0x109e1ef817f0795 0x109c0c881870785) (w 0x109e08381a6830f 0xc22172c2e50601 0xc26177830186a6 0x10a61e182dd0789))) (q (q (w 0x3a215c2d10801 0xe740074397872e 0xe4e1c9800e873b 0x12a173c2e705f5) (w 0x5ca025c04d0012 0xba4182404d821e 0xc661a7831885f7 0xb94178442d85e2)) (q (w 0xe461c8800e885f 0xbca17ec2eb05f9 0x57c0a642e985d2 0x10c6078808c85e7) (w 0xbe21d5c3ab0119 0xafa171c08305c6 0x3d421842f9853e 0x10ce18082fe8863)))) (q (q (q (w 0xa5a21ac14502e6 0x28c0754437853e 0xc861a983208873 0x10ee1da80fb0825) (w 0x10f616782cb07fd 0x10fe1c382d50715 0xb4e16982d907fd 0xf761e982d507b9)) (q (w 0xf7416e82d707fd 0xeec16a83be87bb 0x1ec03f814a877f 0x110e098814a8883) (w 0x10c2010c04b0041 0x12e22080a30886 0x3b2218c0a30485 0xe3c00744418146))) (q (q (w 0x110e11683f8871f 0x11161be804507d9 0x10161fb82d50809 0x3aa053c07b014d) (w 0x1042223c09901ea 0xb4e16983fb05aa 0x10460e181c70515 0x112606a80db04d1)) (q (w 0x7c60d881b303e1 0xc2c225c34f0685 0x77413d444d851e 0xb7a13dc28b050e) (w 0x20c00082f706a2 0xb7e1a983408107 0x4540b884330289 0x34606980d085ef))))) (q (q (q (q (w 0xd0604380890339 0xd461e480c30765 0xc42227c1ed0369 0x20411942eb85d6) (w 0xc4613682668467 0x4fa228c0cb01d1 0x9b416444338866 0x1156012835e88a7)) (q (w 0xcfc19d4457870e 0xcfe09c82c88677 0x116606a80d701d1 0x5ca22dc0ad01d1) (w 0xd4c19b445d822a 0xa0c13c433785fe 0xd0c1a7833884f3 0xce60ff81b48507))) (q (q (w 0xaec1608137055d 0x33606680ec826f 0x4921a1c135034d 0x44c041434f8262) (w 0x35c0d341118222 0x6600c81b48227 0xd4e16782dd07bd 0x2de15d80b7057d)) (q (w 0x5d21efc033009d 0x11861ef845f8612 0x41c14344638086 0x119e021804e88cb) (w 0xc7222dc45b01d9 0x10bc0a042fb85f6 0xc76196831c885f 0x514183c315060d)))) (q (q (q (w 0x11a616c83ae862b 0x79a235c15d0581 0x11b600181bb8376 0x52c0a68013014d) (w 0x11c601b804e88df 0x11ce151811b052d 0x11d61da82cf075d 0x9a223bc29f0591)) (q (w 0x5da23cc0bb0396 0x2c412c41778092 0x6b223ec2c108f7 0x4c414c41ad862e) (w 0xc961968324862f 0xcb61d982d5075d 0x52a23fc24b0509 0xafa240c14d0026))) (q (q (w 0x204118448382b6 0x4a603f81288463 0x8d2052c07b0149 0x1f406742358102) (w 0x49e03f8126819f 0x1082092c07f0249 0x1f4068442180fe 0x92611b824881a3)) (q (w 0xd3a14ec2390539 0x684025434f80fe 0xca417080008097 0x68619481ac8003) (w 0x3a03dc07b001d 0x2040074085810a 0x1f603e800e8103 0x3a03fc07f001d)))))) (q (q (q (q (q (w 0xe7c00741ad8732 0xca61d0800e85c3 0x3a1ccc3a7001d 0xea4007439f874a) (w 0x3e1d1800e8743 0x232003c0070119 0x34046400b8016 0x2360ee8278801b)) (q (w 0x1fa0eec05308c5 0xa5a13cc00b000e 0x11c21d1c1f9005a 0x1c1c743a5808a) (w 0xf7a1c7c00b001a 0x59c1c743a7808a 0x68419a43a982c2 0xcd613882868343))) (q (q (w 0x6d2231c15b0581 0xa5a110c2210446 0x42c0d34223854e 0x33a038c071054f) (w 0x704120448581aa 0x4840a541c1848a 0x122614d82bc890f 0x90411f80170149)) (q (w 0x2961378264802f 0x6d2245c2530369 0x69a107c211041e 0x76c20d421182d2) (w 0x94c09b441b83fe 0x2cc16041378362 0x12361368255050e 0xa52247c031009d)))) (q (q (q (w 0x2d412c43a38746 0x124e13781b48923 0xa22156c2ad057d 0x73c05241038206) (w 0x63c0c5838e814b 0x75e0eb8338839f 0x119219cc1eb089d 0x744067444f849a)) (q (w 0xd1a067c26504ce 0x7d410241d1863a 0x80e0fa8202892b 0x73a24bc10f0295) (w 0x41c0e7449984aa 0xb741d684990516 0xb641d882d50766 0xb0a24dc2cf076a))) (q (q (w 0x41c1d4838f0556 0x1264142828b04ea 0x73e23281ce893b 0x6d41d482010579) (w 0x12640e7827304ea 0xecc16e83ad0386 0xed416c83b105aa 0xaea1d9c49b059e)) (q (w 0xea215dc2c90836 0x12640e782c304ea 0x7ac0f681b50552 0x59c16041cf893a) (w 0x6000834a83d7 0xeba161c3b3075d 0x11d40e783ad05ba 0xcb416184690762))))) (q (q (q (q (w 0xb0e10082ae839f 0x4e415e432d857a 0xea605d825e8697 0xe421d8c0470431) (w 0x39a1c8c00d0016 0x1c1c843b381f6 0x8040fe82948723 0x3ac06880ec876b)) (q (w 0x4140b281a681a3 0x11d606b828888d3 0x3b2034c06906ed 0xfe224cc07d00f6) (w 0x5ca24dc3c50186 0x45409f44338866 0x5c40478496893b 0xbf617e82eb01c2))) (q (q (w 0x124a24bc29907f9 0x94c14244938822 0xed414f83a2893f 0x4bc0c282788943) (w 0x128415f80b70842 0xa7c14b8295005a 0xe8e1da83a28943 0x99a251c0370409)) (q (w 0x4bc13c80c701b6 0xb415f8421016e 0x31e14a83a3052e 0x4be00580070731) (w 0xe6607a80f1000d 0xe4e00580070725 0x1c03e807b01cd 0x341c943a38016)))) (q (q (q (w 0xe8e00683a28727 0xe5a076c0a101d9 0xe5e003800b001a 0x1a210c26d050d) (w 0x69a252c16102ce 0x71c23d44a782ce 0x11f223dc2bd057e 0x11ec15782010362)) (q (w 0x12a6125828688fb 0xce2255c2dd070d 0x59c15e44ad8552 0x12c6061825e895f) (w 0x22e0cc808b0335 0x10f420082d50831 0xd4c21583d28333 0xe9c17682288337))) (q (q (w 0x52a114c20d043e 0x71412d42ed82b6 0xd4e0ab81a6838b 0x4a220cc1330295) (w 0xae0a7814b0056 0x9ec15e82010925 0x74414842018582 0x3aa0e8c1f5092a)) (q (w 0x124e05a842b8162 0x123a13dc25504f5 0x34007448f80a6 0x59c0b084a50016) (w 0x8c404d83a2894b 0x7600e80228967 0x11a2046c0d90119 0x3413c446980e6))))))) (q (q (q (q (q (q (w 0x7b60f6849e84f3 0x8a21d3c053074d 0x21c13d422980a6 0x12de116823a896b) (w 0x53225cc08f01d5 0x1405344bb8262 0x70412d40058252 0x92c15e40a78482)) (q (w 0x7060e581e68253 0xe64005800d0931 0x3c607880f581ea 0x1c005800d0741) (w 0xfb424a83e48397 0x7bc03a439987fa 0x78e0f180228743 0x12660be817b0745))) (q (q (w 0x1c005800d0101 0x12f608b82788103 0x4e009809d029a 0xafa04ec0a101d5) (w 0x79a050c2a903fe 0x45c15741b98372 0x28c0a542af8242 0x53c04f84bc897f)) (q (w 0xcb423144c1829a 0xe1a261c255065b 0x604262c38d059e 0xaf416182c0898f) (w 0x12bc0b080808587 0x1c00744af857a 0xa1a007c00d0016 0x52a264c2bd058e)))) (q (q (q (w 0xa0c14741198232 0x5a141c22d0962 0x91c24440178496 0x112c11d828f0913) (w 0xc2c11680950656 0x5c0b88329061a 0x45409d80df0186 0x132c1d9838e8997)) (q (w 0x6041c98311001e 0x9e421b812f00fa 0x2c003807b0102 0x3e0c5818f001a) (w 0x1ec007814b0721 0x2c13c800d000e 0xaf2007c18b031e 0x41c26443b3853e))) (q (q (w 0x4fa007c00f04aa 0x8b404a84b1066e 0x7ec0d04337822a 0x6f4055824903a6) (w 0x8f41308291051e 0x30c19b80e10476 0xcec19582e7045a 0x4fc17f82df0606)) (q (w 0x1292055c095022a 0x6041c980ab0622 0x6b41948437025e 0x9f403f807d05c2) (w 0x56c1c881510562 0x3c0b081670102 0x3c0b38161000e 0x3c0b081670016))))) (q (q (q (q (w 0x3c0b38161001a 0x2040ad80df002e 0x1f6007816102ce 0x1f41c780fb0745) (w 0x63c007816702c2 0xdc018836c801f 0x34003839c8063 0x1241bb407d8016)) (q (w 0x1141bc40ab808e 0xda401983b881c3 0x17c1af40318062 0x7bc145405b80b6) (w 0x4fe01b8142825f 0x88a0a1c043091d 0x9440f5411d823a 0x66c15583dc8343))) (q (q (w 0x6f616783e4835b 0xafa0e9c08f01c9 0xf3a111c2a302c2 0x74a124c3e505ba) (w 0x87c1d841d38176 0x9f60fd829c84c3 0x9cc12a820f0581 0xb541f242a382d6)) (q (w 0xb641f242df87d2 0xfac16f800f07ce 0x6d20dec249037a 0x77e144841103be) (w 0x44216fc10b025d 0x2f406080930122 0xa3c13e82908123 0x2f611784a08127)))) (q (q (q (w 0x492060c251095d 0x9b41444111805a 0x34c06c8268824b 0xa2c13b848a81b3) (w 0x4cc23e42778512 0x48c0fc427d88f6 0x1242091c295076a 0x7e617c83b3038e)) (q (w 0x7e132801f0909 0xb860ba84790435 0xa22173c24d025d 0x12b415d42ff83de) (w 0xca610582f88607 0xcde09881350295 0xe32100c201050d 0x940e74369804a))) (q (q (w 0x32e06584b486db 0xdde01b842f08e1 0x12a21bcc2550401 0xd821c7c0db01ae) (w 0x941b24391804a 0x4a414982408727 0xde608383788527 0x10ec24c84510969)) (q (w 0xb642098393039e 0x6642638073059e 0x3c41d1439d8336 0x92c14940f1888e) (w 0xde40bd807c8527 0x5f4166843d07f6 0x68c0cd839d0802 0x941b141a38336)))))) (q (q (q (q (q (w 0x7fc0e38212873b 0xb020ffc2bf057a 0x42414543b98426 0xd9a217c1ef04aa) (w 0xafa018c031006a 0x9e221dc2ab02c6 0x10b424a443d830a 0xf6c14983d488a3)) (q (w 0x5140fa808f012a 0x54419082e50432 0xe941bb82ef05e2 0xa4e022810f006e) (w 0x7cc0fa842507b5 0xedc01782f286ef 0xc9c17a83a5009e 0x87c02283770432))) (q (q (w 0xbe16e838506f6 0x8660c2818300f9 0xa8c12a8109050d 0x2c03d814a85e7) (w 0x1141f74377800e 0x9d403e404586fe 0xca425143a58546 0xa6409f81f302a2)) (q (w 0xff40878091053e 0xc6422e817302ea 0xbbc178830105ca 0xfb422283c5083a) (w 0xfd41cd83e10776 0x9240e7819b05ba 0xbc10f82928123 0xb641ec838506f6)))) (q (q (q (w 0x43605a810c805f 0x1f210fc09f0055 0x11ba081c3a50206 0x40c15581290262) (w 0x11540af82f303de 0xa4e25e846e8493 0xf02172c1830015 0x95416042f1859e)) (q (w 0xa2408682848653 0xbe4058802a821b 0x9e41bb439b8582 0xd461a8840a86ef) (w 0x64c17981ef0205 0xb6c12483fa8207 0x40e08184548493 0x941af82f30431))) (q (q (w 0x73c0cd82db07f6 0xb9a1d2c2dd07fe 0xb5c1d241098212 0xf74081840085af) (w 0x73c16882db07f6 0x2441ee410385ba 0xb5c081837d00ae 0x9240e7405785ba)) (q (w 0x15c081808b07ba 0xafa02bc2dd05ae 0x5ac194408b855e 0x7e00f82668123) (w 0x40e14a8111052d 0x40a02bc0570955 0x44614f84370262 0x58c0b5838f072d))))) (q (q (q (q (w 0xaec21141638766 0xdea0b5c24b04da 0x70410b4187830e 0x12541048227036e) (w 0x706192831d03ea 0x44421b811d0879 0xa340a884888223 0xcc41a3813f0476)) (q (w 0x7d411681c1060a 0xbcc0f7811107b6 0xf6404a802506ba 0xf3c01b83d105b2) (w 0xe141eb8231076e 0xf4c1ee819b07aa 0x123406983968223 0x79410781250876))) (q (q (w 0x9b41888265014a 0xdec02c802e814b 0x29411984770442 0x9b40f683cf07a2) (w 0xf7416c83d90222 0xedc1d683d30336 0x58a017c057070a 0x2b425440d38496)) (q (w 0x92c00b82410546 0x5ac2568422802f 0x92c0698017046a 0x66c1ee82d907b2) (w 0x5e02b83d3005e 0xaf4237825508f5 0x432017c15f0296 0x21c21782a30672)))) (q (q (q (w 0x57c017846f0552 0x34e0618176805f 0xd7421781850979 0x34c1e18385004a) (w 0x7d4148834905d6 0xf3c1d683d5045a 0xbc087838507a2 0xf741e982d907b2)) (q (w 0x34e02b80170336 0xf6c17c829f0245 0x57c1eb823101a6 0xf4c16c83d9005e) (w 0x15c00b819b07ba 0x77c06c819681a7 0x106c11081d70142 0x11dc17c81210236))) (q (q (w 0x294136823303da 0x57c1ec802f01a6 0xf4c0cd83dd05b2 0x11fa017c01700ae) (w 0xaa4107833904e6 0xf6412581290582 0x57c1e9819b05b2 0xf74017801700ae)) (q (w 0x1024007840a802f 0x62c040402f881a 0x1841ac4057831e 0x62c0e5405980b2) (w 0x4e414b40a5831e 0xb3c20940d38262 0x30c20440d985b2 0x341bb410d878e)))))))) (q (q (q (q (q (q (q (w 0x47603982a68223 0x16602c806906b5 0x1ea02ac05506f9 0x5340a584810072) (w 0x1f416a80a48073 0x1a60c7818b001e 0x1ce03982110331 0x296167836906c9)) (q (w 0x5c0348073039e 0x73c034807308ae 0xb3c1d54073802e 0x73c03480a48247) (w 0x115c00b80730216 0x5c0e780730216 0x3416c839e80d3 0x1ce03e800b000e))) (q (q (w 0x4fe0c780a58316 0xb34200416381b2 0x4fc0b1816b87f6 0x10fa034c01700d2) (w 0x115209fc2d5073a 0x1342124163823a 0x9840f981f5081e 0x107417783010642)) (q (w 0xe241f7804506fe 0x3c16c83c7077a 0x1a4234819100b2 0x73a022c1bd002e) (w 0x1a4234804d827e 0x5c0c08045002e 0x1a423481cf08ae 0x68c0ce4045802e)))) (q (q (q (w 0x22408381a700de 0x1a406c8165010e 0xe22022c045002e 0x11422b413f8722) (w 0x5c0e7806908d2 0x63c0c58110808b 0x4fe16c813e80d3 0x5c022815900d1)) (q (w 0x11a4007804c80d3 0x4fa026c01700d2 0x13400b806908d2 0x11a422a404d839e) (w 0xebc00b838700d2 0x4741c9404d809a 0x56416780d9071a 0x1a60268017008a))) (q (q (w 0xfec1c3815902c5 0x73c0348401059a 0x5e00b8045009a 0x116031805f06d5) (w 0x136031806d06cd 0x27c12883b30055 0x1a6136844e80c7 0x11cc08d822f08dd)) (q (w 0x27e1d0828880db 0x2b405a84870659 0xd9a09fc1570112 0xd5a030c06100d6) (w 0x186030835b00be 0x10da035c157084d 0x9b4067415984f2 0x22410f8232819f))))) (q (q (q (q (w 0xf2c02483f282c7 0xf2c061840c82cb 0x56c0be829282ef 0x55c04484c2832f) (w 0x68e14f847a833b 0xbb2055c0ab02e5 0x118a03dc00d00f6 0x1401541c18496)) (q (w 0x11bc098800588de 0x37606e81e283bf 0x672018c13b0061 0x5741cd419d801e) (w 0x18e0ae806283c7 0x78a104c00f06f1 0x22403141e38112 0x846154821280c7))) (q (q (w 0x100210bc10506a5 0x1ea10fc3ff0596 0x1e13c80070016 0x2e06b817b027e) (w 0x29a03dc11f00fd 0x10c1ef407f8146 0xd7c02a8386814f 0xd0c1d1405580b2)) (q (w 0x16603581cf01f6 0xe1209fc18d00f9 0xb92022c045009a 0x354188404d830a) (w 0x26407340cf819e 0x16c1c3418581ee 0x98202dc06106de 0x5d40f9830f064a)))) (q (q (q (w 0xb6416e83d880c3 0x1f416a81ca844f 0xd4416a83f88397 0x5be0b781cf0186) (w 0x8be1f882d507d9 0x5aa124c0c10461 0x2cc0fc40d981b2 0x566040815882d7)) (q (w 0xb3c207800f082d 0x9540f5426785b2 0xa360b082ac83d7 0x77a13bc10104ed) (w 0x4cc0024197832e 0x56c0e0848308de 0x59c0b083a2800b 0x13c1aa80e08383))) (q (q (w 0xf40bd800c809f 0x12f40a682ed0026 0x4e0ad817d033a 0x3860aa8419057d) (w 0x79c12282630469 0xc004803c82ab 0x67613a84748013 0x55200dc1c90035)) (q (w 0x99c20a415581c6 0x3b401e41c985aa 0x77e0ae814c81db 0x79e113812907b9) (w 0x25c0fb81cd0001 0x8ec130821b0126 0xc2c19583250896 0x1174116830d061e)))))) (q (q (q (q (q (w 0x8c406983db022a 0xb141ee82b107ae 0xf541e983cd072a 0x64c1bd80470256) (w 0x18414c40018336 0x99413482330176 0x75c1e880470002 0xcfc15f837b043a)) (q (w 0x4e409a81930262 0x6741238255072e 0xf7423f8285093e 0x61e982270336) (w 0x4d419f841b057d 0x95418140618272 0xf4c113819b07ba 0x66c25683dc8127))) (q (q (w 0x5a04bc3d3044e 0x106c15f816d083e 0x18409d80970592 0xf4c11380d5010e) (w 0xf3a043c19b07ba 0x57c1b583850452 0xb2420d83d1057e 0xdec1ee83d303d2)) (q (w 0x21c1db819b032a 0x66c1e98227095a 0x24c1cb408787ba 0x66c1ee8061010e) (w 0xedc24081ba810f 0xf0c15f800103ae 0x4e409a8131067e 0x67412a83970306)))) (q (q (q (w 0x21c23f8285093e 0x66c1ee83d3044e 0xe407180208003 0x860988135066e) (w 0xe60f981f5092d 0x67c0b9813d0409 0xc8c18982eb0632 0xeec01c83b1064e)) (q (w 0x3f41af80670042 0xfec1f281ff002e 0x4c410e80ef05b6 0xb741be83ed008e) (w 0x78409a82bf0416 0xafc05081d7036a 0x884214807d026a 0xa241648219033a))) (q (q (w 0xa1412a849f0336 0x416e82db07f6 0x35c03e402187ba 0xa1412a80210556) (w 0xfec0cd83dd0512 0x8600082dd05b6 0xe1c1af841f06d9 0x2dc03e80d503de)) (q (w 0xf7411282a900c2 0x76c16d83fb0336 0x8400082dd0836 0xe425682c88073) (w 0xf7416d83fb032a 0x8400082dd0336 0xaa400b83b88073 0xa1c15d80f70166))))) (q (q (q (q (w 0x18401c807d04aa 0xfec0cd83dd03da 0x416e802105b6 0xd7c075836c8003) (w 0x1f4057812f070e 0x9d41ee82bd026a 0xa040cd826d011a 0xf4c16d83fb0002)) (q (w 0xb6c1fd83dd095a 0x1f2010c19b07a6 0xe610780910876 0xa2c1af80f706d9) (w 0x1861c38255085e 0x64c027842d0731 0x82c118818301a6 0xcc1f682bf0252))) (q (q (w 0x6b409a836f07ca 0xe1c02e806100fa 0x9b4010803906de 0xb6c1fd827504e6) (w 0x40cd83dd07a6 0xbd405383848043 0x1940fa8261064e 0xf0c1ed837b07a2)) (q (w 0x6d40c183b50326 0x94c11883cf06d6 0xafc15e81e7041e 0x9cc1ee81ad026a) (w 0x66c000822704da 0x81a01cc02105ba 0x43c0db814105f6 0x7f411882990486)))) (q (q (q (w 0x104401a81b5076a 0x2bc0ae80b7076e 0xecc14f81510166 0xe5c12a826d04e6) (w 0x40cd82750072 0x8341ee822705ba 0xd540c340358042 0xe140228033074e)) (q (w 0xbd401f819b058a 0xd41ed8203063e 0xfe010820d05ba 0xeb419d83a908b5) (w 0xcc24a80250636 0x10bc116838506ba 0xfc0db823f07aa 0xf4401a83db046a))) (q (q (w 0x9b41eb826b041a 0x9d401c839704aa 0xf7411380010336 0xd601082dd079e) (w 0xdaa01fc20f0121 0xe41cb803f006a 0x89c16e827504e6 0xf740cd80010042)) (q (w 0xcc22883de8003 0xd609c83168043 0xd2a01cc24d0515 0x5c109403f826a) (w 0x13e0bd8000808b 0x39a02ec1810001 0x3ec07440618346 0x19e089800080cb))))))) (q (q (q (q (q (q (w 0x21e000818f0331 0x2e0ad800b034d 0x6a40d5825d07c5 0x640e18026811b) (w 0x2d42114019836a 0x71c0454091824a 0x48416182590362 0x3cc13c408b822e)) (q (w 0x24e08b818501ce 0xd8204bc0170079 0x286012835f05b2 0x2be1c482d9070d) (w 0x362059c44307ed 0x400980b78302 0x4e090807b0076 0xff41f281d107d9))) (q (q (w 0x760ec801c8077 0x11203dc0c90125 0x47c04b40938366 0x524009807b0006) (w 0xff4059803a80f7 0x39405a808a8077 0x45c09082c30882 0x32403d8149028e)) (q (w 0x116c04b407b8026 0x4c0018179009a 0x1ec04b404d823e 0x47c0098003009a) (w 0x57412a82c28007 0x53c260827c8027 0x48413c815d0026 0x662001c003022e)))) (q (q (q (w 0x60400180138302 0x264088400382fa 0x5ec088404d82f6 0x8c00c407b82b6) (w 0x2403a81af0033 0xaf4150817f0426 0x2c405682c308d6 0x534005807b0112)) (q (w 0xbb40be804d002e 0x4c0c0815b0006 0x55c0a981ca8007 0x63c0c580f08017) (w 0x1041d040138332 0x120c02c80fb0512 0x13622c80df08f6 0x33408d823500fd))) (q (q (w 0x54c05184bf01c2 0x1fe0a984ba80f7 0x11ec0268281004d 0x1d400481b30046) (w 0x94c020801b0426 0x4c01f847b0906 0x27403f808908b2 0x69409c83370312)) (q (w 0x1ec042401b82a6 0x1fc044832f0082 0x28c21c80fb0232 0x6e2011c1530036) (w 0x55201fc25b038a 0x120c127821303e2 0x10c41228263007e 0x24076801501a2))))) (q (q (q (q (w 0x4640448003007a 0x12fc08d813301f6 0x10e407c807f0046 0x560a9801b0146) (w 0x4e4025847b0025 0x5402c81a7066e 0x5622c80df02a6 0x111c00a8459000d)) (q (w 0x82406c40078026 0xaa009c15b0222 0x5603180ad02d6 0xfb405383090155) (w 0xdbc1f2837d070e 0x8a41b8401b878a 0xe241f383ef06fe 0x9c0f4801b05b2))) (q (q (w 0x7fc05c847701ba 0xa7c1d9800900ea 0xbb40a7802b021e 0x69c0288007002e) (w 0x44400780150322 0x6e009815b0006 0x69c004801900e9 0x84c0d7815b0322)) (q (w 0x1c00b800303c6 0x9fc17e83488013 0xa0c059828f0186 0xfec1fb83fd07f2) (w 0xc00381cf078a 0x5c4116844c8033 0xf1c201810d0812 0x43c00c82d904ce)))) (q (q (q (w 0x1c0e7800903be 0xc0ad8063001e 0xaa41638163003e 0x6c23d81a30536) (w 0x4c0078063002a 0x56c00180070222 0xd5401983e48013 0x63406d809e8027)) (q (w 0x1c03380170202 0x36200ac00902b6 0x2400a8019831e 0x14410b805a8013) (w 0x6e00482d2802b 0x14c00a813f06f9 0x5c1b78009087e 0x2c42104015800e))) (q (q (w 0x43c061814b07f2 0x1c41a0817302ea 0x42c043800b00fa 0xbbc18080490036) (w 0x2421f83ed0026 0xf1400b836f002a 0x11540018007039e 0x1c0e78009087e)) (q (w 0x41c0f781248027 0x5c0cc819100ea 0x21c005811100d6 0x2e00d8009000e) (w 0x2c0b781dd07d1 0xf241b981910702 0x10fc00982d50332 0x1c00b80030012)))))) (q (q (q (q (q (w 0x43c08d803a8013 0x4a4241846f0416 0x4e41f280330332 0x22400b836f070e) (w 0x1c004818b02a6 0x5dc02f84608017 0xf2c1ba83eb02ca 0x62c00582cf071a)) (q (w 0x240038017039e 0x62c004400b8006 0x56044806c8027 0x105c105802107d5) (w 0x17c0b28015000a 0x6641ba83f3071a 0x54c0448017059e 0x1c00580130012))) (q (q (w 0x4a40cb40038006 0x87c0a98089002a 0x1c00480030272 0xf12001c00b0026) (w 0x161a8816f05aa 0xc004818b01b1 0xd7c16a83628007 0x260e48000800f)) (q (w 0x9a2005c29f0529 0x124c210401383ca 0x6e1a6829c802b 0x416a82cf005d) (w 0x1dc03c825e8043 0x2600483fc8047 0x73a015c45f0285 0x74c0b8402f80ca)))) (q (q (q (w 0x45418382eb093a 0xdcc00783708067 0xb3c1ba82d505b2 0xef416c83ba8077) (w 0xee01d836e807b 0x3c08682d90935 0xd82002c1cf000a 0xb5416c8363001e)) (q (w 0xfe0e7802506be 0x861fc82d90041 0x141e282cf02ed 0x8406180df0002) (w 0x106091807c800b 0x2dc000404982f6 0xb3c203404b800a 0xb3c1af404d87ee))) (q (q (w 0x104083827a80a7 0x664000817d009e 0x16025800500ba 0x122025c05306c9) (w 0x2024c00102fa 0xbc41dd403b8076 0x10fa027c0010006 0xfe00780df007e)) (q (w 0x3600081070019 0x8c414482c70205 0x49c0e5800d0072 0x6040c7800f069e) (w 0x3609880010006 0x10bc17f80db0081 0x1314012804b0216 0x1a01cc0010332))))) (q (q (q (q (w 0x3421f802503de 0x4c40008039001e 0xf1416a83c8800f 0xf1416783ca801b) (w 0x8c4060808080a7 0x49c016829f0016 0x3640c0818f069e 0x4c4000800305a6)) (q (w 0xdf2003c0070017 0xaa016c383059e 0x624029802d0086 0xe4027800102f6) (w 0xae00284c50076 0x5a4012811d0095 0x13140cc80010056 0xe6000803f0057))) (q (q (w 0xfe000818b0055 0x9c06e801d08d9 0x95c05c80010322 0x9d401f81cb0212) (w 0x42c16f82ff03de 0x4015800f0072 0x63c0c581ca803b 0xb641e240278002)) (q (w 0xb641be402b878e 0x284057403986fe 0x3fc0828072807f 0x63c03940598002) (w 0x16e06c8001094e 0x17e1fb82d90805 0xf2031c043015d 0x196000801d0006)))) (q (q (q (w 0x10dc14f824902b1 0xfe00e803e80cf 0xba40a184690075 0x2bc08a8171061e) (w 0x1cc01c80670012 0x7400380050056 0x6440c0818b031e 0xb4c01f80650002)) (q (w 0x1600e80d9003a 0x88c14681370369 0x5840394007801e 0xee0df8242803b) (w 0xfe1f982cf07d9 0x400780250989 0x5f4119801e804b 0x6d402082a104e2))) (q (q (w 0x94c1258255000e 0x4007800501be 0x40808334800f 0x59c0b08040803f) (w 0x7c16080658002 0x40078005000e 0x42c012804a800f 0xae415b801f0402)) (q (w 0x40078005000e 0x7e09c8040800f 0x1122012c001001e 0x6cc000827703aa) (w 0x9412a84648097 0x14003826f0096 0x19415e40078002 0x96000800f000e))))))))) (q (q (q (q (q (q (w 0x51408a804900a5 0x25424a831f060e 0x1c0328129009a 0x40078255009e) (w 0xc52025c0250416 0x8ec14c8333021e 0x31c022822b03fa 0x25400280df0006)) (q (w 0x1c0328129009a 0x91c000800f009e 0xfa022c02504a6 0x3c02280090096) (w 0x24a01fc1bd0002 0x9606f802504a6 0x9410780310379 0x4007804f007e))) (q (q (w 0x40078065057e 0x3540094007800e 0x1c13881010512 0x72003c001000a) (w 0x2009c00102ce 0x7e200cc0070032 0x11c4057401d817a 0xccc01c82f500c6)) (q (w 0x25411d819100a2 0x17c1158247034e 0x2f425083b3003a 0xc0de803d000a) (w 0x406c81810056 0x7600380190026 0xac23381910071 0x2bc01b80d90302)))) (q (q (q (w 0xc0de8007007a 0x16402a40258002 0x1440d381910316 0x51418282e9004a) (w 0x4c0de80af006e 0x7400481150032 0xf406c81810056 0x760008003000e)) (q (w 0xc01e805f012a 0x292012c001000e 0x400c824104a2 0x364012801d011e) (w 0x93c01d4031800e 0xec10882bc8077 0xc402b81a104a2 0x9400b801d011e))) (q (q (w 0x1c06c80190026 0x9a003c0df0002 0x664169800100d2 0x33a009c005000e) (w 0x1406f80010302 0x5e003819905a6 0x1c1be82d50701 0x8bc02382e08033)) (q (w 0xbac02e800d043a 0x8ec19883250666 0x9b402b8465048e 0xefc04a82d3000a) (w 0x101400b822b0006 0x6640c880190026 0xce200cc001000e 0x24400c8453054a))))) (q (q (q (q (w 0xb4c002819900ae 0x5c1198001000e 0x5416940058026 0x40c5818f0396) (w 0x6f2003c005039e 0x4e17480af08e2 0xc01e84a700a2 0xac0c8803900c6)) (q (w 0x56000800f0302 0x2405d80bd00c1 0x54187845d02ea 0xf4015803900c6) (w 0xe8c003800f0382 0x62c0c8818f0006 0x140e780010302 0x63c00281cf01ea))) (q (q (w 0x73a003c0010316 0x62c0c7800501ea 0x4b404140158002 0x4406280bf0052) (w 0x234148828f046e 0x12dc11e825f0046 0xc2c195833b0896 0x11742198435061a)) (q (w 0x454047826b0152 0x26c2028021045a 0xb4c215828701d6 0x140e78015000e) (w 0x10c1c04011804e 0xcac25b82b50716 0x6a00bc0010322 0x8e4159812d05c6)))) (q (q (q (w 0xa3c03b80bf03f6 0xc341a281710522 0x5e11682c5002e 0x9741488215045d) (w 0x5c019833d0692 0x8408a822d0022 0x1014047826b0152 0x10ac14380eb0136)) (q (w 0x73c00a800705a6 0x22008c027000a 0x12cc16380110206 0x9c215828701d6) (w 0x73c0c7801505a6 0x62c0c08007000a 0xc3a008c0010006 0x19c004845d0026))) (q (q (w 0x16c02880070016 0x62c0c78011001e 0xe403180150002 0x40c88011001e) (w 0xefc007803c800f 0xe00380010006 0x604001800f0055 0x604001800d0002)) (q (w 0x1e0cc80038002 0xba005c0030989 0x362006c001000a 0x36006800f8006) (w 0x1c0d380d50381 0x73c00080fb001a 0x3540064011800a 0xafc0f5801e8027)))))) (q (q (q (w 0x3c003800300ca 0x12e417b40158002 0x407d800d0176 0x13c01b8005039e) (w 0x32c02440178006 0x5600980148033 0x3ec00680030031 0x1c00281cf0002)) (q (w 0x95401a80408033 0x7f400980650402 0x5400184110426 0x117c2334007800e) (w 0xb400c80530086 0x13c262806f006e 0x3c008800700a2 0x6f400680bb0006))) (q (w 0x3ec06c40078002 0xc0008005039e 0x5c0054001800e 0xc00c8053037a) (w 0x780010012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640593 : (runProg 5 (evenMask 217) (s1640593,get4 s1640593 0) p1640593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h64 h79 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s1640593 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z2157 98),(R Z4140 u112 112),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2897,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1223,Z3575,Z1223,Z1223⟩,⟨(R u94 Z1530 94),Z3959,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R Z244 u71 71),Z2374,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z960,Z2994,Z960,Z960⟩,⟨Z1274,Z3735,Z1274,Z1274⟩,⟨(R u94 Z1643 94),Z4006,(R u94 Z1643 94),(R u94 Z1643 94)⟩⟩,⟨⟨Z598,(R (R Z2642 u119 119) u123 123),Z598,Z598⟩,⟨Z1037,(R (R Z3122 u123 123) u128 128),Z1037,Z1037⟩,⟨(R (R Z1364 u31 31) u59 59),Z3835,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z4049,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z786,(R (R Z2726 u55 55) u61 61),Z786,Z786⟩,⟨(R (R Z1151 u31 31) u55 55),Z3325,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1433,Z3914,Z1433,Z1433⟩,⟨(R u98 Z1949 98),(R Z4085 u112 112),(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2196 u47 47) u59 59),Z4158,(R u65 Z28 65)⟩,⟨(R u82 Z907 82),(R (R Z2909 u119 119) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1227,Z3591,Z1227,Z1227⟩,⟨(R u94 Z1538 94),(R Z3977 u79 79),(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2457 u47 47),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z970,Z3003,Z970,Z970⟩,⟨Z1286,Z3756,Z1286,Z1286⟩,⟨(R u34 (R u1 Z1666 1) 34),Z4014,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z634,Z2673,Z634,Z634⟩,⟨Z1063,(R (R Z3224 u125 125) u128 128),Z1063,Z1063⟩,⟨Z1381,Z3841,Z1381,Z1381⟩,⟨(R u98 Z1840 98),Z4063,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z792,(R (R Z2750 u119 119) u125 125),Z792,Z792⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z3337,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1439,Z3923,Z1439,Z1439⟩,⟨Z2011,(R Z4122 u107 107),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2269,Z4163,(R u1 Z103 1)⟩,⟨Z922,(R (R Z2938 u59 59) u61 61),Z922,Z922⟩,⟨Z1236,Z3596,Z1236,Z1236⟩,⟨(R u94 Z1542 94),Z3984,(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩,⟨⟨Z518,(R (R Z2537 u97 97) u114 114),Z518,Z518⟩,⟨(R u82 Z1000 82),Z3071,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z3791,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R u98 Z1736 98),Z4030,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z777,Z2682,Z777,Z777⟩,⟨Z1074,(R u64 (R u63 Z3268 63) 64),Z1074,Z1074⟩,⟨Z1394,Z3866,Z1394,Z1394⟩,⟨(R u103 Z1894 103),(R Z4069 u109 109),(R u103 Z1894 103),(R u103 Z1894 103)⟩⟩,⟨⟨Z817,Z2783,Z817,Z817⟩,⟨Z1210,Z3463,Z1210,Z1210⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3936,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2063 u112 112),(R Z4131 u109 109),(R Z2063 u112 112),(R Z2063 u112 112)⟩⟩⟩,⟨⟨⟨Z186,(R (R Z2299 u47 47) u61 61),Z4167,Z186⟩,⟨Z948,(R (R Z2961 u123 123) u125 125),Z948,Z948⟩,⟨Z1264,Z3719,Z1264,Z1264⟩,⟨(R u94 Z1549 94),Z3991,(R u94 Z1549 94),(R u94 Z1549 94)⟩⟩,⟨⟨Z541,(R u34 (R u18 Z2561 18) 34),Z541,Z541⟩,⟨(R u82 Z1012 82),Z3113,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u94 (R u82 Z1332 82) 94),Z3805,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨(R u103 Z1779 103),(R Z4039 u107 107),(R u103 Z1779 103),(R u103 Z1779 103)⟩⟩,⟨⟨Z781,(R Z2696 u114 114),Z781,Z781⟩,⟨(R u82 Z1115 82),(R u64 (R u63 Z3272 63) 64),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1426,Z3896,Z1426,Z1426⟩,⟨(R u98 Z1938 98),Z4075,(R u98 Z1938 98),(R u98 Z1938 98)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z2802 u114 114),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1216,Z3496,Z1216,Z1216⟩,⟨(R u94 Z1478 94),Z3945,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z4136 u112 112),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2191 u47 47) u59 59),Z4154,(R u65 Z24 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2901,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1224,Z3577,Z1224,Z1224⟩,⟨(R u94 Z1533 94),Z3960,(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩,⟨⟨(R Z298 u66 66),Z2375,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z961,Z2995,Z961,Z961⟩,⟨Z1277,Z3737,Z1277,Z1277⟩,⟨(R u94 Z1644 94),Z4008,(R u94 Z1644 94),(R u94 Z1644 94)⟩⟩,⟨⟨Z621,(R (R Z2645 u119 119) u123 123),Z621,Z621⟩,⟨Z1038,(R Z3123 u128 128),Z1038,Z1038⟩,⟨(R (R Z1366 u31 31) u59 59),Z3837,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z4050,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z787,Z2745,Z787,Z787⟩,⟨Z1156,Z3328,Z1156,Z1156⟩,⟨Z1436,Z3916,Z1436,Z1436⟩,⟨(R u98 Z1950 98),Z4093,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2223,Z4160,(R u65 Z29 65)⟩,⟨(R u82 Z910 82),(R (R Z2910 u119 119) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1228,Z3593,Z1228,Z1228⟩,⟨(R u94 Z1539 94),(R Z3979 u79 79),(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩,⟨⟨(R u65 Z446 65),Z2488,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z983 18),Z3004,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1288,Z3758,Z1288,Z1288⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4016,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R (R Z667 u79 79) u109 109),Z2678,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1064,(R u64 (R u63 Z3265 63) 64),Z1064,Z1064⟩,⟨(R (R Z1389 u95 95) u123 123),Z3848,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1852,Z4064,Z1852,Z1852⟩⟩,⟨⟨Z795,Z2753,Z795,Z795⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3339,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1440,Z3925,Z1440,Z1440⟩,⟨(R u103 Z2040 103),(R Z4123 u107 107),(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2271 u107 107) u112 112),Z4164,(R u65 Z128 65)⟩,⟨Z934,Z2947,Z934,Z934⟩,⟨Z1247,Z3619,Z1247,Z1247⟩,⟨(R u94 Z1545 94),Z3986,(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩,⟨⟨Z519,(R (R Z2538 u97 97) u114 114),Z519,Z519⟩,⟨(R u82 Z1007 82),(R u64 Z3084 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z3792,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1739 98),Z4032,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z778,Z2690,Z778,Z778⟩,⟨(R u82 Z1103 82),(R u64 (R u63 Z3269 63) 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1421,Z3875,Z1421,Z1421⟩,⟨(R u34 Z1911 34),(R Z4070 u112 112),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z820,Z2793,Z820,Z820⟩,⟨Z1212,Z3465,Z1212,Z1212⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3938,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2064,(R Z4132 u109 109),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z2300 u47 47) u61 61),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z950,Z2965,Z950,Z950⟩,⟨Z1265,Z3721,Z1265,Z1265⟩,⟨(R u94 Z1550 94),(R Z3999 u112 112),(R u94 Z1550 94),(R u94 Z1550 94)⟩⟩,⟨⟨Z546,(R (R Z2616 u55 55) u59 59),Z546,Z546⟩,⟨Z1023,(R (R Z3118 u123 123) u128 128),Z1023,Z1023⟩,⟨Z1341,Z3806,Z1341,Z1341⟩,⟨(R (R Z1796 u97 97) u107 107),(R Z4041 u112 112),(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩⟩,⟨⟨Z782,(R Z2699 u114 114),Z782,Z782⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u64 (R u63 Z3273 63) 64),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨Z1427,(R Z3897 u79 79),Z1427,Z1427⟩,⟨(R u98 Z1942 98),Z4076,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z2804 u114 114),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1217,Z3540,Z1217,Z1217⟩,⟨(R u94 Z1527 94),Z3946,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u34 Z2125 34),(R Z4137 u112 112),(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2193 u47 47) u59 59),Z4156,(R u65 Z25 65)⟩,⟨(R u82 Z903 82),(R (R Z2906 u119 119) u128 128),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1225,Z3578,Z1225,Z1225⟩,⟨(R u94 Z1535 94),(R Z3966 u79 79),(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z2377 u109 109) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z964,Z2997,Z964,Z964⟩,⟨Z1282,Z3739,Z1282,Z1282⟩,⟨(R u94 Z1646 94),Z4010,(R u94 Z1646 94),(R u94 Z1646 94)⟩⟩,⟨⟨Z622,(R (R Z2646 u119 119) u123 123),Z622,Z622⟩,⟨Z1043,Z3177,Z1043,Z1043⟩,⟨(R (R Z1367 u31 31) u59 59),Z3839,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),(R Z4056 u112 112),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z790,(R (R Z2747 u119 119) u125 125),Z790,Z790⟩,⟨(R (R Z1176 u71 71) u95 95),Z3333,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1437,Z3917,Z1437,Z1437⟩,⟨(R u111 (R u103 Z1986 103) 111),(R (R Z4115 u107 107) u112 112),(R u111 (R u103 Z1986 103) 111),(R u111 (R u103 Z1986 103) 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2230,Z4161,(R u65 Z31 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2933 u59 59) u61 61),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1229,Z3594,Z1229,Z1229⟩,⟨(R u94 Z1540 94),(R Z3980 u79 79),(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨(R u65 Z452 65),Z2499,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z997 82),Z3007,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),Z3763,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4019,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R (R Z668 u79 79) u109 109),Z2680,(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1065,(R u64 (R u63 Z3266 63) 64),Z1065,Z1065⟩,⟨(R (R Z1390 u95 95) u123 123),Z3849,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1872,Z4065,Z1872,Z1872⟩⟩,⟨⟨Z796,Z2781,Z796,Z796⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z3460,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1441,(R Z3929 u107 107),Z1441,Z1441⟩,⟨(R u103 Z2043 103),(R (R Z4124 u109 109) u112 112),(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2294,Z4165,(R u65 Z129 65)⟩,⟨Z935,(R (R Z2959 u123 123) u125 125),Z935,Z935⟩,⟨Z1248,Z3620,Z1248,Z1248⟩,⟨(R u94 Z1546 94),Z3987,(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨Z522,(R (R Z2539 u97 97) u114 114),Z522,Z522⟩,⟨(R u82 Z1009 82),(R u64 Z3089 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),Z3799,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4033,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z779,Z2691,Z779,Z779⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u64 (R u63 Z3270 63) 64),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1424,Z3881,Z1424,Z1424⟩,⟨(R u98 Z1932 98),Z4073,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z2794,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1213,Z3467,Z1213,Z1213⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3939,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2076,(R Z4133 u112 112),Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z2329,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z951,Z2991,Z951,Z951⟩,⟨Z1268,Z3722,Z1268,Z1268⟩,⟨(R u94 Z1551 94),(R Z4000 u112 112),(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R Z2620 u55 55) u59 59),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1025,(R (R Z3119 u123 123) u128 128),Z1025,Z1025⟩,⟨Z1344,Z3809,Z1344,Z1344⟩,⟨(R u34 Z1802 34),Z4046,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z783,(R (R Z2721 u55 55) u61 61),Z783,Z783⟩,⟨(R u82 Z1121 82),(R u64 (R u63 Z3274 63) 64),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1429,Z3903,Z1429,Z1429⟩,⟨(R u98 Z1943 98),Z4077,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z2859,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1218,Z3543,Z1218,Z1218⟩,⟨(R u94 Z1528 94),(R Z3952 u112 112),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u98 Z2145 98),(R Z4138 u112 112),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2195 u47 47) u59 59),Z4157,(R u65 Z26 65)⟩,⟨(R u82 Z906 82),(R (R Z2907 u119 119) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1226,Z3579,Z1226,Z1226⟩,⟨(R u94 Z1536 94),(R (R Z3972 u79 79) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩,⟨⟨(R Z402 u71 71),(R u64 Z2447 64),(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z966,Z2998,Z966,Z966⟩,⟨Z1283,Z3741,Z1283,Z1283⟩,⟨(R (R Z1657 u95 95) u128 128),Z4012,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z628,Z2647,Z628,Z628⟩,⟨Z1058,(R u94 Z3221 94),Z1058,Z1058⟩,⟨Z1370,Z3840,Z1370,Z1370⟩,⟨(R u98 Z1839 98),Z4061,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z791,(R (R Z2748 u119 119) u125 125),Z791,Z791⟩,⟨(R (R Z1177 u95 95) u119 119),Z3335,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1438,(R Z3919 u79 79),Z1438,Z1438⟩,⟨(R (R u103 (R Z2007 u71 71) 103) u119 119),(R Z4120 u107 107),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R u103 (R Z2007 u71 71) 103) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2265,Z4162,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z917,(R (R Z2934 u59 59) u61 61),Z917,Z917⟩,⟨Z1235,Z3595,Z1235,Z1235⟩,⟨(R u94 Z1541 94),Z3982,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨Z512,Z2525,Z512,Z512⟩,⟨(R u82 Z998 82),(R Z3016 u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),Z3789,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1735 98),(R Z4025 u112 112),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z2681,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1070,(R u64 (R u63 Z3267 63) 64),Z1070,Z1070⟩,⟨(R (R Z1392 u95 95) u123 123),Z3861,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u103 Z1881 103),(R Z4068 u107 107),(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨Z815,Z2782,Z815,Z815⟩,⟨Z1182,Z3462,Z1182,Z1182⟩,⟨Z1447,(R Z3931 u112 112),Z1447,Z1447⟩,⟨(R u103 Z2047 103),(R Z4129 u109 109),(R u103 Z2047 103),(R u103 Z2047 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2297 u47 47) u61 61),Z4166,(R u65 Z130 65)⟩,⟨Z937,(R (R Z2960 u123 123) u125 125),Z937,Z937⟩,⟨Z1262,Z3639,Z1262,Z1262⟩,⟨(R u94 Z1547 94),Z3988,(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩,⟨⟨Z531,(R u34 (R u18 Z2557 18) 34),Z531,Z531⟩,⟨(R u82 Z1011 82),Z3111,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z3803,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1746,Z4035,Z1746,Z1746⟩⟩,⟨⟨Z780,Z2692,Z780,Z780⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u64 (R u63 Z3271 63) 64),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1425,Z3895,Z1425,Z1425⟩,⟨(R u98 Z1936 98),Z4074,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z2795,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,Z3488,Z1215,Z1215⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z3940 u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2083,(R Z4135 u112 112),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2333,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z952,Z2992,Z952,Z952⟩,⟨Z1273,Z3724,Z1273,Z1273⟩,⟨(R (R Z1627 u30 30) u31 31),Z4003,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩⟩,⟨⟨Z565,(R (R Z2641 u119 119) u123 123),Z565,Z565⟩,⟨Z1032,(R (R Z3120 u123 123) u128 128),Z1032,Z1032⟩,⟨(R (R Z1363 u31 31) u59 59),Z3830,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z4048,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z784,(R (R Z2722 u55 55) u61 61),Z784,Z784⟩,⟨Z1129,Z3317,Z1129,Z1129⟩,⟨Z1430,(R Z3909 u112 112),Z1430,Z1430⟩,⟨(R u98 Z1948 98),Z4078,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R u64 Z2874 64),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1222,Z3574,Z1222,Z1222⟩,⟨(R u94 Z1529 94),Z3957,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u98 Z2154 98),(R Z4139 u112 112),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640593 ok1640593)
