import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138555109113976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906349229) (lf 6241853525) (lf 3350935)) (node (lf 82209907429036952849072136) (lf 66524279136309) (lf 123709890863261) (lf 3408215)) (node (lf 3959644179) (lf 103916399599773) (lf 132506789404873) (lf 10201096216)) (node (lf 319523) (lf 1679563) (lf 68727329415253) (lf 131953878499386))) (node (node (lf 11208302727) (lf 92487031319405306755432466) (lf 1540278906820018198) (lf 3522845)) (node (lf 14161191059) (lf 106115288719513) (lf 123710025212121) (lf 3211625)) (node (lf 51129237069845) (lf 1581121) (lf 15839346858) (lf 10469687324)) (node (lf 1482925) (lf 14027432077) (lf 9298262528114529304756) (lf 15033172035))) (node (node (lf 1006739467) (lf 4094107701) (lf 136903761928345) (lf 3244331)) (node (lf 1677910035) (lf 9150449853405433495704) (lf 958565) (lf 3424633)) (node (lf 157232310435854) (lf 1679561) (lf 24562761830) (lf 1335382)) (node (lf 1384489) (lf 53331750395921) (lf 136905641238745) (lf 1785957))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 68725987057741) (lf 3522875)) (node (lf 101715094462613) (lf 35738222026797) (lf 135805190037703) (lf 105562780467216)) (node (lf 53330676293661) (lf 5436416071) (lf 1666395641519816786) (lf 14631223350)) (node (lf 1417387) (lf 132506252353681) (lf 139104127525053) (lf 16108003440)))) (node (node (node (lf 1204363) (lf 1392782) (lf 14564368595) (lf 3383707)) (node (lf 936836693155233932) (lf 31339772715033) (lf 9298167940976811344076) (lf 3244381)) (node (lf 120407060603027) (lf 139101174472885) (lf 136905372803273) (lf 15369175064)) (node (lf 1368227) (lf 1663115) (lf 139104933028083) (lf 12885450816))) (node (node (lf 13355835527) (lf 102816485367955) (lf 66526963769431) (lf 3473695)) (node (lf 12013756563) (lf 136901614297241) (lf 123709622460577) (lf 3285391)) (node (lf 121506840682651) (lf 1441187618913386528) (lf 68726792233005) (lf 15369207836)) (node (lf 1368103) (lf 14966989003) (lf 16712130743) (lf 16643981379))) (node (node (lf 10403029131) (lf 12416622771) (lf 122610379350219) (lf 3277107)) (node (lf 3691175955) (lf 1414163272303001626) (lf 2007269) (lf 3219847)) (node (lf 2214830097) (lf 1876173) (lf 7584194609) (lf 15436374118)) (node (lf 3288670217) (lf 16174948557) (lf 1121531563521933496) (lf 16242131058))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 123709890978005) (lf 3440961)) (node (lf 119309428007063) (lf 68723570860077) (lf 1108013067185963206) (lf 123154966773776)) (node (lf 106113677893785) (lf 7047159881) (lf 135806129692851) (lf 126456051843126)) (node (lf 1400971) (lf 12470386349580669698066) (lf 139104060407996) (lf 16644874360)))) (node (node (node (lf 1006706695) (lf 62126769446957) (lf 14832836821) (lf 3375385)) (node (lf 1543675923) (lf 66524816023605) (lf 1843423) (lf 3408225)) (node (lf 120409073868947) (lf 139100905971869) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 368681) (lf 7315529805) (lf 139104664576181) (lf 15369502784))) (node (node (lf 22541666230281) (lf 133602945163411) (lf 66526963769417) (lf 3195173)) (node (lf 1220629) (lf 106115288604825) (lf 1013431976446263456) (lf 3391859)) (node (lf 6936696433977169445004) (lf 12953551032) (lf 16175177901) (lf 136349911810076)) (node (lf 11342766215) (lf 14966939791) (lf 1117028513516142774) (lf 827478))) (node (node (lf 13624270987) (lf 12416622741) (lf 122610245066907) (lf 3506487)) (node (lf 5838921751) (lf 103916399648923) (lf 7047274535) (lf 3441021)) (node (lf 4362346521) (lf 56630687899719) (lf 132507057856721) (lf 16241680498)) (node (lf 15637749927) (lf 14027399313) (lf 2072701) (lf 15369764960))) (node (node (lf 1215980696489771014) (lf 135801968320663) (lf 139103053766869) (lf 3178821)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 1108012517094375590) (lf 133050571571216)) (node (lf 123708011454621) (lf 13490512009) (lf 1108019665061036242) (lf 138550679928886)) (node (lf 7315234859) (lf 133605361344659) (lf 3162371) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 14832803989) (lf 3244315)) (node (lf 5570453523) (lf 106115288719541) (lf 1585320401323098192) (lf 3539297)) (node (lf 981886983818403986) (lf 9298023808194401697948) (lf 15906463915) (lf 100066027552796)) (node (lf 1482915) (lf 14832738507) (lf 136905641074869) (lf 136352327729216))) (node (node (lf 110512261243017) (lf 8929043885775664726162) (lf 136903762026649) (lf 3326245)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 1089997568963535010) (lf 3342709)) (node (lf 8117414157133615890572) (lf 581699) (lf 139104396091597) (lf 12483584058)) (node (lf 15503646887) (lf 122059750981774) (lf 1693419988130267192) (lf 16241279062))) (node (node (lf 7453250302387237781643) (lf 16443154581) (lf 990912328639266970) (lf 3359035)) (node (lf 100065692762246) (lf 103366643761306) (lf 128108608643239) (lf 83572547584016)) (node (lf 6510092321) (lf 13490512007) (lf 16175169744) (lf 102266795671606)) (node (lf 1400875) (lf 132506252353741) (lf 1711436585663037500) (lf 136354475212896))) (node (node (lf 1187983) (lf 1107986675685179542) (lf 139103053766813) (lf 3342661)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 66527500754985) (lf 10939990040)) (node (lf 123708011454609) (lf 15638143177) (lf 1108019114164240562) (lf 14631256122)) (node (lf 7315365933) (lf 133055538421906) (lf 3260675) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 5973385237) (lf 3449251)) (node (lf 720655664502898824) (lf 35737953558569) (lf 139103322218653) (lf 3424599)) (node (lf 3959644171) (lf 139100906021037) (lf 132506789404841) (lf 10201251864)) (node (lf 352291) (lf 14698520779) (lf 68727329415221) (lf 133053390143546))) (node (node (lf 13355786375) (lf 102816619602099) (lf 1777753) (lf 3359007)) (node (lf 10403111059) (lf 136902151184567) (lf 123710025179345) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 129757540335786) (lf 14631010332)) (node (lf 1876141) (lf 15906611405) (lf 9298276040562678857908) (lf 15435874371))) (node (node (lf 2885787659) (lf 3825639445) (lf 1008925627771322520) (lf 3309867)) (node (lf 3691192343) (lf 1531963) (lf 1876195) (lf 3449251)) (node (lf 157231907782670) (lf 1745097) (lf 1974385) (lf 1785891)) (node (lf 3825541159) (lf 53331750363153) (lf 136905641238713) (lf 1876186))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 68725987057693) (lf 3350935)) (node (lf 101715631349911) (lf 35738222026781) (lf 135805190037671) (lf 9664225296)) (node (lf 53328528744465) (lf 5973352521) (lf 1666395641519816754) (lf 123157516910646)) (node (lf 12550774955) (lf 8855446076609772716176) (lf 139104597410012) (lf 16241279077)))) (node (node (node (lf 1335435) (lf 1360014) (lf 14832804051) (lf 3244303)) (node (lf 936836693155233928) (lf 66524279136297) (lf 8265136760400524181660) (lf 3277149)) (node (lf 102814874558603) (lf 106115557073053) (lf 136905372803241) (lf 126454038577176)) (node (lf 1400995) (lf 14698504331) (lf 136905641320661) (lf 12885606464))) (node (node (lf 11208417415) (lf 133603213615283) (lf 53332287348761) (lf 3490079)) (node (lf 14161240211) (lf 106115288703129) (lf 1013431976714764496) (lf 3309935)) (node (lf 103914654638221) (lf 1441187618644951072) (lf 13429734148748914294828) (lf 126454307012636)) (node (lf 56628540137479) (lf 14027415695) (lf 16577880295) (lf 16912449603))) (node (node (lf 13624254603) (lf 12685058227) (lf 121510733439179) (lf 3359031)) (node (lf 5838659603) (lf 1414163272302936090) (lf 1892455) (lf 3375485)) (node (lf 4362346525) (lf 1876181) (lf 7584161873) (lf 16107044899)) (node (lf 7046832169) (lf 14027432081) (lf 1121531563521802424) (lf 16644784248))) (node (node (lf 1171471) (lf 135802102669491) (lf 123709890977997) (lf 3506497)) (node (lf 101715094446217) (lf 68723570860061) (lf 1108013067185963174) (lf 15369109520)) (node (lf 123705863938201) (lf 14027399367) (lf 134706483716275) (lf 131953610063926)) (node (lf 12550758539) (lf 133605361361107) (lf 1139544861982818492) (lf 16912449637)))) (node (node (node (lf 2617319431) (lf 35737416572945) (lf 16443449557) (lf 3424537)) (node (lf 1812111379) (lf 66524816023593) (lf 1827035) (lf 3440993)) (node (lf 120409073868939) (lf 139100905906333) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 134706483601589) (lf 126456722931776))) (node (node (lf 84122371432583) (lf 133603213598867) (lf 66526963769369) (lf 3227941)) (node (lf 10182981059645284720658) (lf 136902151184553) (lf 1859683) (lf 3424627)) (node (lf 8117288054694580748428) (lf 106115490054304) (lf 16980484301) (lf 138548935098396)) (node (lf 15503532199) (lf 14966907023) (lf 2039929) (lf 1876054))) (node (node (lf 11476885643) (lf 16443187381) (lf 999920078253867210) (lf 3522871)) (node (lf 100615582834835) (lf 103916399583387) (lf 6913024071) (lf 3506557)) (node (lf 6509830169) (lf 56630687883271) (lf 132506990739664) (lf 16643981347)) (node (lf 15637881001) (lf 16175079633) (lf 68727329235005) (lf 126458870415456))) (node (node (lf 9731956875) (lf 828762948696850582) (lf 121510733455517) (lf 3227973)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 1908841) (lf 136349106503696)) (node (lf 106113677861009) (lf 14564335817) (lf 1108019665061036210) (lf 105565599039546)) (node (lf 4094042157) (lf 133055538430163) (lf 3187075) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 1540279456911474758) (lf 3375389)) (node (lf 10134659219) (lf 101717107974297) (lf 1585320401323098144) (lf 3162467)) (node (lf 981886983818403978) (lf 9298023808194401632412) (lf 15235375275) (lf 102265050841116)) (node (lf 1417385) (lf 15906480331) (lf 139104664330421) (lf 138551351017536))) (node (node (lf 900803498022609030) (lf 8929061900174174208146) (lf 136904298930377) (lf 3162407)) (node (lf 117108525703317) (lf 9150449853405433594024) (lf 827491) (lf 3252619)) (node (lf 1288047087359016974) (lf 680003) (lf 139104396091565) (lf 12886237248)) (node (lf 15503515783) (lf 122059750949006) (lf 1693419988130136120) (lf 16643981398))) (node (node (lf 15944059559947) (lf 9002857885867424759956) (lf 999919527894007962) (lf 3391803)) (node (lf 1253401) (lf 102816283967642) (lf 135805324288199) (lf 85771570872336)) (node (lf 53328528777241) (lf 15503777927) (lf 16175136976) (lf 105565330604086)) (node (lf 1342096881098178570) (lf 123709085556881) (lf 1711436585662906428) (lf 138553498501216))) (node (node (lf 1171595) (lf 1107986125593821334) (lf 139103322218709) (lf 3342663)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 66528037642313) (lf 100065759117336)) (node (lf 864779649611399312) (lf 14564270217) (lf 2007157) (lf 123157785346106)) (node (lf 12684992683) (lf 1744981) (lf 3285391) (lf 138554572243056))))) (node (node (node (node (lf 1204359) (lf 11476983951) (lf 6241820693) (lf 3514795)) (node (lf 7674566190327676371080) (lf 35737953558553) (lf 139103053717661) (lf 3490135)) (node (lf 10404224881745549475850) (lf 139100906021021) (lf 136904835915977) (lf 14630977560)) (node (lf 417827) (lf 1794251) (lf 68727597867061) (lf 136351925076026))) (node (node (lf 10134610055) (lf 100617462112403) (lf 53332287348821) (lf 3408159)) (node (lf 12013723795) (lf 101717107875993) (lf 123709890961617) (lf 3342701)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 15168258218) (lf 123155772080156)) (node (lf 1876149) (lf 14832738445) (lf 16712130803) (lf 16107044931))) (node (node (lf 1812062219) (lf 7852204085) (lf 1117012018828214424) (lf 3326251)) (node (lf 5838675991) (lf 33539064487963) (lf 1908965) (lf 3539321)) (node (lf 1318945) (lf 1876169) (lf 7584194665) (lf 1786019)) (node (lf 7046766631) (lf 62128917192721) (lf 136905641107641) (lf 15436824678))) (node (node (lf 112711552966797) (lf 1396146124410372118) (lf 12839366271999003951132) (lf 3375425)) (node (lf 119307817394327) (lf 68723839311931) (lf 127008828350631) (lf 9664380944)) (node (lf 53330676293657) (lf 7047094345) (lf 1666395641519685682) (lf 12214640694)) (node (lf 12550758539) (lf 1728595) (lf 139104597409980) (lf 16242221170)))) (node (node (node (lf 1335443) (lf 11409866894) (lf 16443416787) (lf 3457297)) (node (lf 936836693155217544) (lf 66524279136281) (lf 9298154428528259072156) (lf 3318163)) (node (lf 120407060603019) (lf 139101174472877) (lf 132506789159081) (lf 131951596797976)) (node (lf 1466531) (lf 1679437) (lf 136905641320629) (lf 14631305280))) (node (node (lf 13355901063) (lf 102816619585683) (lf 66526426882073) (lf 3522847)) (node (lf 14161436819) (lf 136902151184565) (lf 1013431976714764448) (lf 3482023)) (node (lf 121508719730837) (lf 106115557171361) (lf 16980517101) (lf 131951865233436)) (node (lf 10847144904496058220550) (lf 14966988999) (lf 16577880247) (lf 1785942))) (node (node (lf 10403045515) (lf 16443154611) (lf 121510733439131) (lf 3408183)) (node (lf 3691175943) (lf 1414162721943142426) (lf 7047274595) (lf 3391869)) (node (lf 6509830173) (lf 125358554317000) (lf 7584161841) (lf 16107462768)) (node (lf 12416524455) (lf 15101206729) (lf 1121531562716496056) (lf 16913219708))) (node (node (lf 1140973579) (lf 101717107859607) (lf 139103322218715) (lf 3522881)) (node (lf 119309428007061) (lf 68723839311925) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 106113677893777) (lf 14564270279) (lf 134706483585203) (lf 133053121708086)) (node (lf 3288703019) (lf 120410819158163) (lf 2023647) (lf 16913309820)))) (node (node (node (lf 1543626759) (lf 62126769446953) (lf 14564368533) (lf 3490073)) (node (lf 3422724115) (lf 66524816023577) (lf 1843297) (lf 3490145)) (node (lf 837755303000948874) (lf 7084401006900703232156) (lf 15906660555) (lf 10469269532)) (node (lf 1384611) (lf 7315628109) (lf 139104933028053) (lf 131954281152576))) (node (node (lf 92919001391241) (lf 6863008549520194945170) (lf 136904298930389) (lf 3260709)) (node (lf 86321931657363) (lf 136902151184537) (lf 13060754226330580041762) (lf 3506547)) (node (lf 8117414157133615939732) (lf 12953551008) (lf 16980484269) (lf 12214255651)) (node (lf 127005875314855) (lf 122059750981830) (lf 66528305946681) (lf 15435874390))) (node (node (lf 13624369291) (lf 12685058197) (lf 999920078253867162) (lf 3211577)) (node (lf 100615582834823) (lf 103366643826858) (lf 6912794663) (lf 3539325)) (node (lf 4362346513) (lf 12027736542807803314182) (lf 16175169768) (lf 16644333688)) (node (lf 15637749897) (lf 15101206673) (lf 68726792364093) (lf 131956428636256))) (node (node (lf 9731956875) (lf 1107986675685277862) (lf 139103053766861) (lf 3260741)) (node (lf 7969822190145161576596) (lf 106115557187765) (lf 66528037642343) (lf 138548129792016)) (node (lf 123705863905425) (lf 15638077641) (lf 1108019665060905138) (lf 12482797626)) (node (lf 3288702989) (lf 119860996235410) (lf 3195139) (lf 138553901154406)))) (node (node (node (lf 4764917767) (lf 63225878470707) (lf 1540279456911474710) (lf 3391773)) (node (lf 10403094675) (lf 136901614297269) (lf 1585320401323032608) (lf 3309923)) (node (lf 981886983751221386) (lf 9298010295745849426076) (lf 15839543498) (lf 105563585773596)) (node (lf 1482921) (lf 14832771277) (lf 9298276040563618513076) (lf 704579))) (node (node (lf 900812294115631238) (lf 8929061901273685835922) (lf 123709622395033) (lf 3211559)) (node (lf 954862087519248530) (lf 9150449853405433594008) (lf 860261) (lf 3375481)) (node (lf 157232310468630) (lf 811075) (lf 9298240007367613317292) (lf 1335363)) (node (lf 127005875298439) (lf 122059348295822) (lf 1693419987324829752) (lf 16912449622))) (node (node (lf 42333143965709) (lf 1499191) (lf 1810525) (lf 3440955)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 135805324288167) (lf 10939924496)) (node (lf 35736342732817) (lf 126457260597382) (lf 1990771) (lf 12214362166)) (node (lf 12550774955) (lf 132506252353737) (lf 1711436585126035516) (lf 15436914790))) (node (node (lf 1171591) (lf 1515577) (lf 123709890928797) (lf 3162451)) (node (lf 1269787) (lf 103916399665309) (lf 108807456308923179341512744) (lf 102264782405656)) (node (lf 1008894837687255184) (lf 15638012041) (lf 68727597867123) (lf 15369453626)) (node (lf 15906218155) (lf 6241820755) (lf 3293443) (lf 136355683172466))))) (node (node (node (node (lf 1335431) (lf 1392806) (lf 7852433429) (lf 3547567)) (node (lf 936828446616682632) (lf 66524816023607) (lf 139103053652125) (lf 3539287)) (node (lf 102814874558611) (lf 106115557138589) (lf 136904835915945) (lf 123155503644696)) (node (lf 811043) (lf 14698504331) (lf 112434676557187076642734132) (lf 138550948364346))) (node (node (lf 11208351879) (lf 133602945179827) (lf 53332287348809) (lf 3440927)) (node (lf 14161207443) (lf 136901614297257) (lf 123709890896033) (lf 3162479)) (node (lf 103914654638235) (lf 1441187618913452064) (lf 1941613) (lf 10469810204)) (node (lf 1026919682631073954) (lf 15906480269) (lf 16712130791) (lf 16241279043))) (node (node (lf 2885902347) (lf 4094074901) (lf 122610379350227) (lf 3162419)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 1941733) (lf 3187075)) (node (lf 2214830105) (lf 1745101) (lf 7584194641) (lf 15033720928)) (node (lf 3825606697) (lf 15101206733) (lf 1121531563521933528) (lf 16107913328))) (node (node (lf 918828891648401546) (lf 101717107957927) (lf 12839492372788570325020) (lf 3408193)) (node (lf 101715094462601) (lf 33539064438813) (lf 135805189808295) (lf 14630912016)) (node (lf 88521223381137) (lf 5436416009) (lf 1666395090623021106) (lf 15369420854)) (node (lf 1532075) (lf 63227757764691) (lf 139104597278908) (lf 16643981413)))) (node (node (node (lf 89070240874630) (lf 35737416605713) (lf 14295916693) (lf 3277077)) (node (lf 1204243) (lf 35737953542169) (lf 15101321435) (lf 3375457)) (node (lf 120409073885339) (lf 139101174472861) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 1859747) (lf 6241787981) (lf 139104664576213) (lf 123158187999296))) (node (node (lf 13356032135) (lf 133603213631667) (lf 66526963769429) (lf 3178789)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 1013431976714698912) (lf 3359091)) (node (lf 121508719730829) (lf 106115490054304) (lf 16175177933) (lf 133051376877596)) (node (lf 12282306727) (lf 14966988943) (lf 16577781943) (lf 15033172054))) (node (node (lf 11476787339) (lf 12685090997) (lf 122610245066955) (lf 3424567)) (node (lf 5838659591) (lf 103916399648939) (lf 7047274567) (lf 3416479)) (node (lf 2214797329) (lf 1630279) (lf 7583965233) (lf 16241279011)) (node (lf 11342766217) (lf 16174948553) (lf 1121530463204868280) (lf 15033213024))) (node (node (lf 1140973575) (lf 100617327796375) (lf 123709890977949) (lf 3547567)) (node (lf 119309428007049) (lf 35738221912093) (lf 1108013067185733798) (lf 131951059927056)) (node (lf 123705863938193) (lf 15638012103) (lf 135805995344083) (lf 136351656640566)) (node (lf 3020251149) (lf 133604958691475) (lf 2015454) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 16443482325) (lf 3522841)) (node (lf 5570256915) (lf 94300641436780481642561560) (lf 53332555800657) (lf 3514795)) (node (lf 981870491076804746) (lf 9298023808194401697964) (lf 15906660523) (lf 10940022812)) (node (lf 1417379) (lf 14027432139) (lf 139104933028021) (lf 133053792796736))) (node (node (lf 110511187435657) (lf 8929061901273753084066) (lf 123709622493337) (lf 3309861)) (node (lf 99516071190675) (lf 136901614182553) (lf 16309346531) (lf 3539315)) (node (lf 8117414155484147122316) (lf 12953518240) (lf 15906480301) (lf 12215148598)) (node (lf 12282290311) (lf 114362766901390) (lf 1693419988130267224) (lf 16107044950))) (node (node (lf 13624500363) (lf 16443220149) (lf 999920078253801626) (lf 3277113)) (node (lf 83573018345606) (lf 103366643826842) (lf 128108608643271) (lf 3383707)) (node (lf 6509830161) (lf 15503794375) (lf 132506990739664) (lf 16912769148)) (node (lf 1044936279962468488) (lf 16174948497) (lf 1711436585663037532) (lf 133055940280416))) (node (node (lf 9731956871) (lf 1107986675685277846) (lf 121510733389981) (lf 3293509)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 66527500755017) (lf 85772107743256)) (node (lf 123708011454617) (lf 14027399305) (lf 1099011914909499570) (lf 12482953274)) (node (lf 7315267629) (lf 133055135768722) (lf 3227907) (lf 133057014022256)))) (node (node (node (lf 4765048839) (lf 92487031301390908245950482) (lf 1540279456911376406) (lf 3490077)) (node (lf 12013707411) (lf 106115288719529) (lf 1585320401054597152) (lf 3342691)) (node (lf 1286173) (lf 9298023808193998979228) (lf 15839543466) (lf 10469531676)) (node (lf 1876137) (lf 15906513101) (lf 9150688575524852891828) (lf 1785923))) (node (node (lf 900812294652502150) (lf 1482805) (lf 136904298930329) (lf 3309863)) (node (lf 1237015) (lf 9150418326558640242840) (lf 893029) (lf 3408249)) (node (lf 157232310468622) (lf 11953940565911115726914) (lf 925799) (lf 704547)) (node (lf 8486322021408760414342) (lf 1712209) (lf 136905775554793) (lf 15034171488))) (node (node (lf 86321394720907) (lf 1396146674501828646) (lf 68725987057749) (lf 3506491)) (node (lf 84628054252200188107210760) (lf 35738222026805) (lf 128108608413863) (lf 100065222246416)) (node (lf 53328528777233) (lf 1646665) (lf 64329148424243) (lf 12214517814)) (node (lf 11611234443) (lf 123709085524113) (lf 139104664527037) (lf 16107044965))) (node (node (lf 26939175854093) (lf 35737953558581) (lf 139103322218701) (lf 3359063)) (node (lf 3959660571) (lf 139100906021045) (lf 136905372803303) (lf 105563317338136)) (node (lf 1008911880453062800) (lf 14698520779) (lf 66528306159669) (lf 126456320278586)) (node (lf 12684992653) (lf 7852433491) (lf 3326211) (lf 138554706460786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200e29f80790dd9 0xee2402c3730699 0x188a403c3bd06d6 0x202633286238dae) (w 0xf2c1dc480b827a 0x181c336480d80f2 0xcac302866a8cdb 0x3f416b480f8c56)) (q (w 0x204e36186c09023 0x181c36248158cd2 0x13a240bc62d0b76 0x1b0c3494819896e) (w 0x16ec24f86c18d82 0x20760ac849e9037 0x1af240fc6230d1d 0x1b5c32c48218dae))) (q (q (w 0x1bb2412c68f1047 0x18da413c7ef078a 0x20a60c986770d1a 0x2084325482b867e) (w 0x20b61c284529043 0x2012417c27d04ed 0x20c61dd8397872e 0xf2e1e583d10699)) (q (w 0x832316c6070c59 0x6dc13c483383ce 0x8bc16a483581aa 0xf140b1849e906f) (w 0x20c641883bc9073 0x20ee0ac81550dd1 0x20f60c68233001d 0x191a41fc3d50775)))) (q (q (q (w 0x64c10f862f0d8e 0x2106143825e8c8f 0x210e1b784df0a21 0x168a192c2e50649) (w 0xf241a6484584a6 0x144290484786d6 0xb7440848498412 0x54c06181409023)) (q (w 0x213612482349097 0x213e0fd81fd0bc9 0xb1c428c8230cc9 0x214e0ac82e5064e) (w 0x1e343c7846d0f35 0x215e296855290ab 0x155242cc3850e45 0x10241cb485b89fe))) (q (q (w 0x115c22a84ad095e 0x1aec3394397891e 0x2176232833f0d12 0x147242fc1b909d5) (w 0x1aa433a48618a5a 0x1b3c348460f8c1e 0xf4c25848638d9a 0x219e3a0800e90cb)) (q (w 0x1a52434c6090d95 0x21b6335886b8d2e 0xf74258486f893a 0x180e301864e90e3) (w 0x4ec327c81f0939 0x1b3436786668277 0x424086800e90e7 0x196e367865a90eb))))) (q (q (q (q (w 0x21d43bc48778c4a 0x1d1400748798e72 0x43c083810b0e8b 0x11e43ed487990f2) (w 0x21f63ab800e90f7 0x3a39dc73b001d 0x1ce400747478e8e 0xcfc30780b28e73)) (q (w 0x183e1e6834c8167 0x12b4258847f08f6 0x183e235860e90ff 0xd3423f83c7095d) (w 0x124443f843d086e 0x11fc23d834c9103 0x221618683349107 0xca2443c1b9040d))) (q (q (w 0x1f0c440488990da 0x46c00481189117 0x46e1e3834c8233 0x1b5c325488d8f22) (w 0x223e40a85ba8c97 0x1942448c64b0cc9 0x18ac13188938c0a 0x131c26485e2912b)) (q (w 0x1a0e3618682912f 0x226e20f88998c4e 0x189a33fc6d70cfd 0x28c06c489d8c06) (w 0x1cde39b800e913f 0x1e2c3af82870f75 0x228e0dc827a9143 0x1dba452c4750699)))) (q (q (q (w 0x229e3b1875f0852 0x1b32454c67f0d1d 0x181431546cd8d9e 0x1e3c14387d88c0b) (w 0x1b24318462b8ec6 0x192232ac1930caa 0x88631a82210bf6 0x17ee3d98741034d)) (q (w 0x179231ac671067d 0x69a3a0c4c70992 0x18e23abc7ed0eae 0x20a2300c1930c02) (w 0x17ba121c33f0486 0x16242e546398b5a 0x22ae17b83309053 0x22b626184c90ae5))) (q (q (w 0x81a457c05305a9 0x79c29048b183ce 0x22d632d864c9167 0x16242b948b78592) (w 0x22ee25b851e9173 0x220a45ec4910bdd 0x16242e348bf87ba 0x14e42ac48c18b4a)) (q (w 0x23160bb83369187 0x4b405e48c78542 0x502464c2550832 0x26c46448cb9136) (w 0x23360dc820c9193 0x233e17282e30e65 0x23463bf82e30e55 0x502469c1fd040d)))))) (q (q (q (q (q (w 0x13242b8480f901e 0x79410448d58986 0x211c2ad48d780f6 0x15541ba8510908f) (w 0x6bc10548d98ab2 0x1dfc07f872a91b7 0xbd411182d491bb 0x131426485c891bf)) (q (w 0xdcc1bc855a91c3 0x239602a852091c7 0x239e0fd82010a41 0x23a6263839f0a79) (w 0x23ae1a1834707c5 0x196630486590595 0xaf6160819d0579 0xb060cd81a1057d))) (q (q (w 0x1ace32e86c30d65 0xaea36bc6d70d5d 0xc9a476c19b0342 0x1aba477c5db10e6) (w 0x93c18e486990d2 0x1ed42d587b891e3 0x92412782d691e7 0x23de36686be91eb)) (q (w 0xb2247cc665064d 0x23f619388fb90a2 0x18bc47fc6c70be1 0x16e2480c1930002) (w 0x10cc2dd490389e6 0x1ac636786b0920b 0x158a483c6d70d79 0x2f2304c6090d5e)))) (q (q (q (w 0xdec01e46af882a 0x1eec2d387b49213 0x1eec2d287b89217 0x1d7c2d687b8921b) (w 0x17cc2f88000921f 0x17ce1b5835c8be3 0x994146821d1219 0x15f42b2490d84c6)) (q (w 0xb1c45a82649223 0x98c41085bc9227 0xef42f983b8922b 0xa1414387108be7) (w 0x246642882ca922f 0x66c0ce831d0661 0x21d603e88749237 0x198248ec3cf0699))) (q (q (w 0x15f42ed46078c0e 0x241614689048cc3 0x247e0c784c30971 0x1492490c8230d95) (w 0xef2491c05300aa 0x1442924925870a 0x14b428f4927809e 0x24ae017820a9253)) (q (w 0x178a496c1e70411 0x16a43ec492f8a5a 0x16a43af49318ec6 0x24d610e85669267) (w 0x24de2d385a50971 0x12e62d685af0971 0x114c452c4711149 0x24ee44882609273))))) (q (q (q (q (w 0xb1a49ec57b0bcd 0x82245ac90d116a 0x7ec104493f83fa 0x250e029820c9283) (w 0x114a4a2c21d0591 0xa7c198494787d6 0x252e1e783ba9293 0x17a24a6c5010aa5)) (q (w 0x1b1c33e494f882e 0x11a4307467d8ce2 0x17b425684b10c1f 0x254e1e984aa92a3) (w 0x75a4aac5950bcd 0x98a4abc37106de 0xa343cc49598352 0x25761ab84e892b7))) (q (q (w 0xd32446c3cd1119 0xbac38e495f88d6 0x258e208834c92c3 0xd324b2c46b08a5) (w 0xf4c2ac49678826 0x25ae21d834c92d3 0x16824b6c5270ab1 0x25be2e385cd04a6)) (q (w 0x16ea4afc46912bd 0x86416d4971885a 0x172c0e9850e92e7 0x7a410649758b8e) (w 0x46e1e6811a92ef 0x3a4bcc3d30769 0x93c19a46f98df2 0x23fc338497b866e)))) (q (q (q (w 0x3a338c33f0002 0xf741a64195832a 0x171c264896e87bb 0x12c41ce84ac91ff) (w 0x25fe11782da92fb 0x260625783730959 0x114a4c1c4130bc5 0x255c1ae49858812)) (q (w 0x2226444849a92af 0x9ea4c3c3c5093d 0x115a4c4c22f0b5a 0x15c223ac4750706) (w 0x1694414498b882e 0x26361c283b49053 0x172a4c7c46d0bcd 0x64a4c8c5c703a6))) (q (q (w 0x207c24d42218442 0x2656062813c9327 0x9da4cbc4e5123d 0x21dc09f4999844a) (w 0xb940aa82c91337 0x267e43b82ca933b 0x5024d0c0ff132a 0xc9a4d1c261113a)) (q (w 0x223c19349a585e6 0x25e62488978911f 0x127a4d3c4ff0ab5 0xcca454c41f1152) (w 0x169c2e449a982d2 0x10f421b834c9357 0x26be279855a935b 0x26ce14a89b18b7a))))))) (q (q (q (q (q (q (w 0xf724b5c43512d5 0x77c0d343d987b2 0x77e0dd81b3001e 0xf76126825705a9) (w 0x4fc4dac81f093d 0x26e607f813c936f 0x26ee02a804d0771 0xe044dec5330a39)) (q (w 0x27060a28326937f 0x1a124e1c3890a49 0x227413048939126 0x5024e2c13d113b) (w 0x272620e89c79132 0x4f24dac9b50279 0x272e068889b9136 0x26a24e6c1eb12fd))) (q (q (w 0x19e419f49a985f2 0x273e03581408cf3 0x17ba4e8c1771101 0x15442e349d38b4a) (w 0x1a1634b868493ab 0x75a4ebc1750961 0x19b44d2403b8076 0x19bc32941d78d32)) (q (w 0xd3c1df83b48ca7 0xee401483b493b3 0xcca4eec3d313b7 0x1b4c2ee49df82ee) (w 0xd7234ac6950d2e 0x4fa4f0c3b513b6 0x108c25549e3903e 0x279e068813c93cb)))) (q (q (q (w 0x27a61d1839f0955 0x27ae34986830839 0x15ca4f6c0a704ed 0xcfa4f7c58d044e) (w 0x13fc2e346738ce6 0x27ce2c485e293e3 0x25924fac38113c1 0x74428749658706)) (q (w 0x15d24fcc5cd13ef 0xcfa4fdc58d044e 0x9342d146778cee 0x17ba4fec5710af2) (w 0x19f419f49ff8926 0x2806089845a8cfb 0x4da501c0d104c1 0x11c42f14a0580ce))) (q (q (w 0x75e0eb849a940f 0x178a504c815064d 0xcc2505c58f08f6 0x10442584a0d85ba) (w 0x11a44164a0f895e 0x284e44185e29423 0x254a50ac48f0bdd 0x16ac2f749538922)) (q (w 0x28661df849e942f 0x154a490c9210bb5 0xac13a4a1b89fe 0xa8c2e54a1d84ee) (w 0x8ee0c6823a943f 0x16822cfc4c90b3d 0x63411c45a18992 0x6fe0c481be8473))))) (q (q (q (q (w 0x210a11ec18d0479 0x13242ce4843898a 0x8de0c682368b3b 0x211211ac18d0469) (w 0x13242d148458992 0x143e262850e8b47 0x14f2289c4c50a25 0x1314288453d898e)) (q (w 0x21360c6884c8a23 0x12e249bc18f126d 0x169c4f844b9831e 0x76e0c181da93e3) (w 0x161a27ec4bd09f9 0x61410f45878982 0x14ae25f852a843f 0x6b21f4c33b07d1))) (q (q (w 0xce41aa41ad8302 0x61e0c384b486ab 0x20b225ac49113b9 0x124443f482d8926) (w 0x6160c2864690ff 0x77a323c18b10e9 0x17f400041df8316 0x17fe2ff80008bfb)) (q (w 0x22fac5f50001 0x17e400045f78bee 0x17e631781928003 0x64a317c6310325) (w 0x18dc0c946318c66 0xcfe33a833e8327 0x1502319c6ab0a81 0x1b3c30e45418d4e)))) (q (q (q (w 0x184e36186128c3b 0x1852306c6ad0c19 0x1a5c30f46158d2e 0x185e33786168c3f) (w 0x1a6a310c66f0c41 0x1b1c31d46378d8e 0x150636385408c77 0x18ba2fac6c90be9)) (q (w 0x1aec2fb462f8d92 0x18c635d86308bef 0x2337c6bb0ce5 0x1aa419f40018d52) (w 0x17f634685fc867f 0x1912339c68d0ced 0x198c2ff46458cc6 0x6260c4800e8bff))) (q (q (w 0x3a0ccc199001d 0x62c007418f831e 0x6360c6800e8317 0x3a0cbc197001d) (w 0x1d2400746638e7a 0x19de3a8800e8ceb 0x3a346c74d001d 0x1d5400746978e2e)) (q (w 0x3e36e800e8d37 0x69a003c007034d 0x340d3400b8016 0x12ec19e8186801b) (w 0x69e0e88842830f 0x268225dc05311c9 0x196c16446a7828e 0x2c003818c8d53)))))) (q (q (q (q (q (w 0x1ab617183268d57 0x15ca35dc3a30ab1 0x20aa361c3f5015a 0x278227bc4f709f2) (w 0x1aa431244f986fe 0x1b1e205898a8d53 0x1b262b9840d0af1 0x26ca367c30b0669)) (q (w 0x6f413c46dd885a 0xf6c0b784ae837b 0x20542de47178902 0x864417473d8656) (w 0x1d3613e8a0c8e93 0xcd23a8c3d3095d 0x19b4193475585ba 0x20be2d385ee902b))) (q (q (w 0x14f2421c21d1389 0x1474292887583fa 0x262e013818891cb 0x10b4062814f1391) (w 0x27762d785ee9343 0x1a8e29586730d45 0x13f631786a109f9 0x16ea350c38508ad)) (q (w 0x3da2afc2610abe 0x53c4ca4a0d807a 0x189c40989b29443 0x289617b83349447) (w 0x178a513c0fd08ad 0xe144724a298b2a 0x28ae07e89e691cb 0x17a2516c5310aa9)))) (q (q (q (w 0x95c2cf4a2f84ae 0x1562518c5e30bd2 0x121c1a64a33873a 0x10444c14485890a) (w 0x260e0b28326890f 0x154a51ac30f0669 0x155251bc36f06d6 0x27f21bac55906ea)) (q (w 0x15ca4fec5ab096e 0x5b419a4a398b22 0x19bc34484669477 0x158404c83e8947b) (w 0xe0c28e40998ac6 0x218c24d43e98a5e 0x126a520c5db147f 0x1a62521c32710da))) (q (q (w 0x19f404c4815902a 0x44c1c584568133 0x13c41b784ea8cfb 0x27ae4f5849a948b) (w 0xb6c16c824b0471 0x2926327813c948f 0x292e1b9837910ad 0x7ae0f5810b05b1)) (q (w 0x293622b80ab07ed 0xd1c235838312ca 0xf642574a4f891e 0x20662d5881894a3) (w 0x149428e81e30a79 0x3e446480fa94a7 0x78c16c48c98666 0x295e280855a94ab))))) (q (q (q (q (w 0x2f252cc5391461 0x26e07c80fb0136 0xd3252dc4630939 0x21d2239c47708e6) (w 0x11de28e85250746 0x18c6318864103b5 0x1272151c2a30661 0x118c17586418d2a)) (q (w 0x9e4124823a90eb 0x108c2e54a5d84f6 0x2986297851c94bf 0x13a2531c5090699) (w 0x10e41a64a658a0a 0xe744024a678882 0x14244b748058822 0x3fc165496f8686))) (q (q (w 0x2936526845294d3 0x29ae2f485330699 0x1152536c2e5064d 0xb941944a6f8212) (w 0x165c14e85c894e3 0x26f61c189bc94e7 0x29d62cb82ff0bcd 0x8e253bc63d0359)) (q (w 0x8e616a82d90152 0x22a60a980c51151 0x166453cc29d0b95 0xc4c2f44a7b8bda) (w 0x142c2aa4a7d8a6a 0x215a540c52d14ff 0x163453c485787b2 0x78c16a4a798b4a)))) (q (q (q (w 0x8042f34a83845e 0x2a1e061813c950b 0xd320dec0d50379 0x11745134a89873a) (w 0x2a2e11782d6944f 0x2a362c6822b0ae9 0x1792547c5a50b8d 0x1b0c2b84a918a76)) (q (w 0x11dc1a38a4c8d87 0x14bc1a64a9391ca 0xed41b689e0952b 0x2a66204882c952f) (w 0x172a54dc8050bc5 0x14d42f24a9d8b32 0x105c206882c953f 0xd324eac9d51543))) (q (q (w 0x2a4a514c8a51452 0x15ec2e74a93870a 0xb401180f69547 0x11cc22b402386ba) (w 0x106c00e8354954b 0x15142eb401d883a 0x2a621aac57d0b6e 0xd5c1da4a998822)) (q (w 0x1b344098354954f 0xd5624c86910d26 0x12662de854d0655 0x126a530c38114c1) (w 0x85430046c18d82 0xbec16a42118422 0x175c47b85b6842b 0x15f41aa85470a96)))))))) (q (q (q (q (q (q (q (w 0x2aa6068814086ab 0x2aae4528aa1125d 0x258a556c16d0665 0x162c2b84aaf8732) (w 0xfc4088845a9563 0x24761e4891c9567 0xf3c55ac5090ab5 0xd044fa4ab7869a)) (q (w 0x292c243834c93eb 0x14044ae44878a5a 0x257611982da8a03 0x273a422c84504ed) (w 0x10a424f4ab98c5a 0x2af61ad83bc9577 0x29ba55fc493105d 0xd1c52c4a6f87e2))) (q (q (w 0x141c15b85cc94b3 0xd5c5324ac18b4e 0x2b0e1cf834c94cb 0x223a562c3590775) (w 0x20f416b4ac78afa 0x25ac2358a4c9593 0x2b362cb85ca9597 0x12c4257843b1105)) (q (w 0x2b3e06189a28877 0x14e42a985c10bc5 0x2b4e1e3896a95a3 0x172456ac4130b41) (w 0x2b662d485ee95af 0x290256dc4631481 0x175a0afc46302be 0x16a42e64add947e)))) (q (q (q (w 0xac053818895bf 0x2b8e0f282d895c3 0x7d41c984030485 0x90e0928123038e) (w 0x22220ebc46303ad 0x1dba572c2f308c6 0x79c16d4ae7852a 0x2bae25b852495d3)) (q (w 0x822576c2eb0bb9 0xa545214aef83b2 0x40c2ff4a438866 0x9142ed4af18202) (w 0x2bd6176832715e7 0x2bde172891914e1 0xd3257cc0790411 0xc9a57dc48108fa))) (q (q (w 0x2032147c2df051e 0x92c16d480d8702 0x2c39b4afd85b2 0x158257fc767001a) (w 0x124c4c64b018afa 0xdcc1b68761131b 0x2c1624987609607 0x2c141da4b078bde)) (q (w 0x2c2e1c287609613 0x2bfa02bc0570411 0x13741034aff800e 0x10242b844dd8bde) (w 0x7441034b0d8826 0x2c462978558961f 0x822584c3811611 0x2a643b04b138a32))))) (q (q (q (q (w 0x2c0c5848b15869a 0x1dc1054b098ece 0x1660f48058962f 0x2c3258cc1e705b1) (w 0x1f439b4b1b896e 0x115c418804d0156 0x124c54c8385105a 0x1d843b38b09100a)) (q (w 0x24fe49f85549063 0xe1c584c07b0779 0x2c7e20483f4963b 0x822590c4e50419) (w 0x2c9603d8b2383d2 0x2c6a590cb210a49 0xf245884b1b8b56 0x1da429f876b164f))) (q (q (w 0x14bc26b85529653 0x2c1a26bca610792 0x832583c51d09c2 0x145c27285ef0766) (w 0x2a4c3b044e589c2 0x14cc2728b05142e 0x2ca426b8381160e 0x1d9c5818b151062)) (q (w 0x13964b685dc89af 0x114a418c55d132d 0x1b72581c4570156 0xc442f346dd8d7a) (w 0x232e06288ca960f 0x2bfa58ac1b309d5 0xf542574aff8ece 0x2cae15883369653)))) (q (q (q (w 0xc1c596c2ab0665 0x2cc638b89ac965f 0x10cc21589330edd 0x2cce03c820a9267) (w 0x2cd6185830715fd 0x17b426d836f13c1 0x2cde27381be89b7 0x81a59cc1d1037d)) (q (w 0x2a416a4b3b8366 0xac457f4b3d85b2 0xd5c1a64b3f8556 0x115645284549683) (w 0xed25a1c21d0ac5 0x6a448a4b45879e 0x13a627484f109e6 0x15825a3c19b11b1))) (q (q (w 0x24641944907920e 0x2d26125831e9233 0x2a225a5c0a50319 0x2a2622d84570816) (w 0x15e42b8824d0469 0x2d3e0dc8278969b 0x2d460c581890419 0x576171815d0651)) (q (w 0x3ca5a9c3c50dc9 0xdac5444b5586e2 0x14925abc3bd0772 0xf942b34b59870a) (w 0x1ace359856496b7 0xf8a5aec5270a41 0x87412f4b5f873a 0x2d8e100853c96c3)))))) (q (q (q (q (q (w 0xa6013802909e1 0x2d72483c9070b6d 0x102c22b4b5d83b2 0x17621fbca0107ee) (w 0xd644a548f791ee 0xd341f5845486b3 0x280627f84ea9297 0x12c45b2c47d0235)) (q (w 0x2a564718a9496cf 0x8ea5b4c36f06b9 0x14242a94b6b8496 0x148c16782348aa7) (w 0x178c2f283990496 0xb3c29143998a66 0x2db62f185e50896 0x179a5b7c44f0bdd))) (q (q (w 0x149416785ef088e 0x1b0c2e4884d16de 0x2b41cc834d06f2 0x2c342c485730ae2) (w 0x2db436143998b4a 0xe640d284c7046a 0x15cc2b880ad161a 0x17921ccc5890b4a)) (q (w 0x131435585350606 0x26442e3884d0492 0x15c405683990b96 0xe662d285890ae6) (w 0x2db628f839b0a49 0x143c0ce81e70469 0x15cc2b880ad06f2 0x34420e4b718b4a)))) (q (q (q (w 0x1e3c0ab86e096e7 0xd345b88b6c96eb 0x169458684c506f2 0x2dde2d28a1496e3) (w 0x1aac29b81e30a45 0xd241c18443056e 0x294a291c2490682 0xe645bb852316de)) (q (w 0x2dc42e4884d161a 0x16942b98571015a 0x148e2d28b0d0d86 0x14de3c080ff0e59) (w 0x1b0a529c4630935 0x16945868a170926 0x238c1a645238a46 0xfa4227851d098e))) (q (q (w 0x2c3429185ef0d86 0x147a227c5a50ae2 0xa410445238a62 0x149416c8055031a) (w 0x148c4ba851f0402 0x264412486ab03c6 0x15cc05685cb109a 0x15c422785c7098a)) (q (w 0x3444d149758b4a 0x15c45b786c296e3 0x78c29289750686 0x172c12486ab109a) (w 0x113c2e384c51322 0x16942b98571015a 0x147c5b182d8889f 0x1c33b484d96da))))) (q (q (q (q (w 0x81a4bac7e50016 0x2c0038b638316 0x2dbe00580070312 0x1df400580070e71) (w 0x81c026898a96ef 0x2cf40ee898b8412 0x2de60ee82d903ba 0x262a5bbc00d16ed)) (q (w 0x345b74b7b967a 0x2dee5bd82d896df 0x17a42f284170b3d 0x23de47b85b896fb) (w 0x1c005800d0e75 0x1b042dd4b7f8f22 0x2e06214878a8d83 0x2e0e16d81fb05ad))) (q (q (w 0x81a5c2c24f05a9 0xc0c11c4b87839a 0x167e4a7859e9713 0x2d1a4a7ca850bc5) (w 0x14d428f4a858a76 0x2e125c6c1e11717 0x167c2ce4b858492 0x167e0db820c8b3b)) (q (w 0x2e3e3e584330e09 0x15525c8c3d90ab5 0xe8409c4b938a5a 0x1f321d0c481095e) (w 0x1f225cac72308c6 0x16242f24b978afa 0x3e435780f09733 0x2e6e0f385248d5f)))) (q (q (q (w 0xbdc17a8b8716dd 0xd041a1848c973b 0x2e865ca87be973f 0xcda5d1cb9f1301) (w 0x108c2564ba58566 0x82a5d3c5bb08ba 0xa60148ba98376 0xf6e1ed83df0699)) (q (w 0x2eae012802b0415 0x9e413a8bad9696 0x22942454baf8bda 0x105c242839d1106) (w 0x148e0f085229763 0x8c4112800d123e 0x172c1bc89f69767 0xd0c4fc49f78b92))) (q (q (w 0x16864fb85a10826 0x27e61a183d914ad 0x28be2968a2f125d 0x295e2f28bb10bd1) (w 0x81a5d8c53b06e9 0x1ac1044bb589b2 0x2ee6285855a976f 0xf642554bbb900a)) (q (w 0x2efe29685e4977b 0x1472461c8c30699 0xdb440c4bc1873e 0x141c58a481986f2) (w 0xe240f485249787 0x29c13b8b38978b 0xe141dc4bc7800a 0xf5403c83b89793))))))) (q (q (q (q (q (q (w 0x68418d4bcb8922 0xc4c2f543198632 0x10b437d431b890a 0x10b43834bcd8ede) (w 0x10ac3ec4bcf8852 0x1c0a5e7cbcf0e22 0xcda5e8c7af0866 0x2b411d4bd3853e)) (q (w 0x1eea2b6c24d0ada 0x17625e8cbcf17a2 0xc34198486990d2 0x13e027820697ab) (w 0x9e413a80a50475 0x81c0dc88d897af 0x2f660cd81fb0402 0x2e062d48b810f31))) (q (q (w 0x82a424c1e91091 0xe9c033404f809e 0xd044d6887097b7 0x17242098a9497bb) (w 0x7441054a958b9a 0x2f860a38a8697bf 0xf24efc2b513bd 0x79c1ee4be386e2)) (q (w 0x2f9e05c80fa97cb 0x3ea2cdc59b0699 0x2fa6288837906fa 0x2fae1a083470885) (w 0x12e249bc4c3126d 0x16a453944b98986 0x29962d38a6494e7 0x2dd259fc2a1167d)))) (q (q (q (w 0x5a4597483b9076 0x2dd60b98b2a965f 0x22e259bc02f166d 0x16a44fd48b98b4a) (w 0x281e2c78a0693f7 0x154a355c00d0d55 0x16a450f4553879e 0x2a160d18a84943f)) (q (w 0x25ba5f6c1e10411 0x10ac454496f868a 0x27de47089f69153 0xc6a572c16115c9) (w 0xd0427c431b8346 0x2d5e2498b5689f3 0x2b2a27bc4bd09ed 0x123c4b24acb886a))) (q (q (w 0x28462488a1092cb 0x13e25a3c1a3168d 0x59452144f98926 0x2a4e2498a929487) (w 0x1c2565c48f1595 0x2dda038c5f70c16 0x168c2b9460b8efa 0x6dc52e4b778d92)) (q (w 0xc002811497df 0x2fce1c28bca97e3 0x2d5a5fac46d1605 0x137c59c4bf7870a) (w 0xc2419844df805e 0xcc25fdc29917f3 0xa645b74bfd8532 0x2e7c5de4bff853e))))) (q (q (q (q (w 0x131426385549803 0x6e40d788d89807 0x9cc2d68b6a980b 0x2dae002802504f2) (w 0x144a603c0531315 0x57a289c4eb148a 0x95c2e4415f8afa 0x2d3e2d78b4e948b)) (q (w 0x14f2604c385100d 0x2d42605c51f16da 0x3434d4b51801a 0x30363f480070016) (w 0xc607c3890be5 0x1ee42be87bc9823 0x30560f38b7a9827 0x81a60bc0a3022d))) (q (q (w 0xdf401f4c1983c2 0x307624784569837 0x307e1eb83d302f9 0x21a1d3c3a700d1) (w 0x69c1dd4c2180f2 0xbd45b74c238416 0xeac28e4c2585ee 0x28c16b4c278ab2)) (q (w 0x30ae28b85549853 0x2a42616c53b0bd1 0x2ffa617c53b0b3a 0xcd2618c32d16f2) (w 0x2ffa618cc31184a 0x79c28f4bff8986 0x2c006818e9867 0x144a61ac4c3000e)))) (q (q (q (w 0x1aaa61bc5af0372 0x340c44c398446 0x1f449583bc9877 0x30f62be876e9257) (w 0x45a61fc2b30661 0x310659e82d900aa 0x16e2621c5ed1255 0x1f455e4c4589ea)) (q (w 0x116a623c5ed157b 0xf1424e4c498926 0x31360a283369897 0x81a627c5ad0ae9) (w 0xf1440d4c5183ba 0xb6c026894098a7 0x28c16d4c5585aa 0x316611682d498af))) (q (q (w 0x316e2d781b904e9 0x198262ecc1f0ab5 0x156a431c49b10c6 0xeac2924c5f87a6) (w 0x318e088898a98c3 0x3196249838513c1 0x141c4d58ad50b99 0x2cea56ac2b30b4e)) (q (w 0xac44624c6783ce 0x10b40638914918b 0x8741304915851a 0xca4439866098d3) (w 0x2c00686f890e7 0x1be638480070e12 0x3f41f286b30599 0x9e2359c45708a6)))))) (q (q (q (q (q (w 0x1c262f682a5035e 0x62a635c1dd1679 0x9d2636c00d000e 0x3fc3914c6f844a) (w 0x2d8a639c13f18e3 0x300c0034b638312 0x31d6198830d0612 0xc245b18c030015)) (q (w 0x2d8e63a8331061a 0xc345b18c030019 0x17225b1c3310612 0x173a63ac5a50b12) (w 0xf242aa85df14ce 0x67c187817d0ab6 0x2d8c2858331174a 0x5cc1878c5c98ef))) (q (q (w 0x2d8c2858ba518ee 0x12a42e74c5d8662 0x31742aa855b0bbe 0xcc45b1850b174a) (w 0x131c29d8b6e8953 0x2d8e25482b3055a 0x2dba62ec2fb0bc9 0xacc1568c779806)) (q (w 0x7641034c798952 0x170c5484c7b8352 0x31e418684a90aaa 0x2b3c3af44a996c6) (w 0x30c3814a918e06 0x1c3a34b6381a2 0x19a63cc00b001a 0x12609c81350092)))) (q (q (q (w 0x2d8c37d80c50ebd 0x53c0a986e896c7 0x31fe005800e98fb 0x19d263cc7d118f1) (w 0x1f74005800d000e 0x320e18483329903 0x1d624bac00d12e9 0x16b4642c77701a2)) (q (w 0x205e40b8be0990f 0x2f82644c0d104c5 0x3545a54c8b81fe 0x323e1158a38991b) (w 0x279a5c5c1e31715 0x5441934c919012 0x11c0ed4c93850a 0x122264ac2c70592))) (q (q (w 0x122609a813100c6 0x1eb439084790bcd 0x15ec52f4c978f7a 0x32662ed849b14bf) (w 0x326e26484c50b8d 0x1c2a64ec4811359 0x99c1034c9f82a2 0x8bc627426785aa)) (q (w 0x32862968558989f 0x82a5e4c4931791 0x2d8c4214ca380d6 0x6e446948438ebe) (w 0x6c60d8820a91a7 0x25e41a6836f0ab5 0x19ca652c7b307b2 0xa544c14ca788be))))) (q (q (q (q (w 0x118422f86789953 0xe2e1c585249957 0x2f5a653c461194d 0x8a416b4cad8aba) (w 0x32540c881ac8453 0x31a410e8b610036 0x18020c8c8230c96 0x3152140c28b0502)) (q (w 0x114c3d6428b83ca 0x3156083886688a7 0x1b9264acb0310cd 0x304c5a14caf80f2) (w 0x13d43da4b438f72 0x17e431d81ac89eb 0x78445d463b8036 0x1eb453787209963))) (q (q (w 0x822537c45d08c6 0xe145814cb380f6 0x32de4ed8866996b 0x82a65cc1a116ed) (w 0x6dc1054cbb80fa 0xe144ed4cbd80fa 0x118436b809893b7 0x23bc332842f0862)) (q (w 0x116a04cc327158e 0x15d42bb85ed0a36 0x1eb4084842f87e2 0xe1403e8b568a37) (w 0x17c22bbc7b30f5a 0x14fc3da4cbf8206 0x23ca661c4b71983 0x228447c4cc58a7e)))) (q (q (q (w 0x27fc16585a51046 0x5642bb87ad01fa 0x15de0ec878b05ca 0xf4c5f48a0f1721) (w 0x324c1938703028a 0xb943d988230cca 0x3f41c28c1c91f3 0x23e416587ad08de)) (q (w 0x12d25f4c1d905ca 0x22845f444b5870a 0x22f42f685ab0b4a 0x22f2663c78b0ebe) (w 0x1ebc66387b7198a 0x7a428d88670aee 0x124c3d6451b8aba 0x331e27f89aa998b))) (q (q (w 0x67418c851b0eed 0xc5c12b8255049e 0x1eda28dc1fb0ba2 0x20741df854f1622) (w 0x22842e5842314ce 0x1ecc0ac88530652 0x324c381865f10d6 0xb9416388230cca)) (q (w 0x1eba664c75f0f16 0x8746648ccb917a 0x1982666c75f0f72 0x1eec4508c13174e) (w 0x172a5d3c7b90ba2 0x15446324ccf887e 0xe142e7851d0a12 0x1edc53087ad14ce))))))))) (q (q (q (q (q (q (q (q (w 0x24dc417890b0a7e 0x1ecc42988a1050e 0x208c3328c930e06 0x1d7c3c582e5058e) (w 0xddc1a64cd18bda 0x12b45f384b108fa 0x5ac5d3843f12fa 0x33342f68cd10f5e)) (q (w 0x1b2c32e88130f66 0x208c3328c930e06 0xb943dc821d058e 0x146c4bec75f0f16) (w 0x7ec18b8257049e 0x7643bb85d10632 0x2f9e4ff87ac8a37 0x502666c53f0f6d))) (q (q (w 0x2bc40668263002e 0x188c32588230596 0x23bc21886651956 0x1eec450888f064e) (w 0x1d7c39f87b10f3a 0x334e3c5815905ca 0x1c8266ac4b71785 0x23e65f488f914d2)) (q (w 0x104c20b89530f6d 0x1ed42e885a30a7e 0x22844e08ba694d3 0x3f421749c18f16) (w 0x1eb441188670596 0x56419386650aee 0x7a40ec878b05ca 0x3fc32c442f9142)))) (q (q (q (w 0x5ac19387210cca 0x1ecc4d684b1028a 0x1eb423789528aef 0x3744dc84230e42) (w 0x19a405886230c26 0x544649825b0cca 0x15dc38182bd16c6 0x1e2c3af83d313ea)) (q (w 0xaf63c582e51142 0x1564286851913c1 0xaf42fd83d30ab6 0x7840ec853f0f6e) (w 0x16ac2f6842f0f5e 0x2f9c2d2855d11e6 0x96447c87b6857b 0x29a429f819d04a6))) (q (q (w 0x22843c582e50ebe 0x7642bd8cd30f5e 0x16ac2d288f3057a 0x9665f385ed0aba) (w 0x1e2c429827d19a1 0x254c22e84e4857b 0xb9429f87b707a6 0x1c0c2d8843f0f6a)) (q (w 0x10be3af82e51926 0xb9421785a71381 0x1eda217c5ed0f16 0x176429f85270aaa) (w 0xa1c2bd85bf1216 0x1ebc42982bd1142 0x204c33286cb085e 0x874163865d1046))))) (q (q (q (q (w 0x1d7c5f382590f72 0x146c0ec878b05ca 0xe143d642598eee 0x115c0868cb6885f) (w 0x24743d6845d14de 0x1eb4390849307d6 0x17742bd84630aea 0x10bc29085270bb2)) (q (w 0x56419386670d9a 0x329228dc2e50f66 0x12441e989e10686 0x16fe28d8cca8aef) (w 0x1edc6618cb91815 0x1e2c2e888a10b7e 0x15de21785768b7f 0x19661e9849113ea))) (q (q (w 0x14fc3db851b0f5e 0xe04290451b8f6a 0x162c53148f98a5e 0x23e453385cb0b9a) (w 0x146c13e82850e06 0x1ed43d9853f0f6e 0xdbe1b7898c8a37 0x2db43648a650699)) (q (w 0x1ecc2df851b096e 0x114a28dc78b0ebe 0x15bc29385dd08ba 0x1b3421785250a42) (w 0xb940ac83270cce 0x15dc3d744538bda 0x14fc3db88f908a6 0x22842ae88f30b56)))) (q (q (q (w 0x146e3c5851b0b4a 0x15de48f842f0a49 0x6c0c38af10d3d 0x210463482c91686) (w 0x1e7432588230dae 0x87417285d10e7e 0x1524351458b8f72 0x7dc2008369072a)) (q (w 0x16ec2dc86610bb2 0x199435e86cb064a 0x1eec4508c130b16 0xb942e887b10f3a) (w 0xc963af87b90f16 0x17f431f86430321 0x6e00d80c9008e 0x208c12f8c690592))) (q (q (w 0x214c19386650c96 0x332c10e82e502b2 0x132c3dc873f0f3a 0xe0c29041918aee) (w 0x173453387ad0a5e 0x31221c1c7b309fe 0x14943d684b316b6 0x1b5c164842f01fa)) (q (w 0x297c2ec442f9046 0xca42a78549103a 0x10bc332868f0d96 0xb940ac83830f6e) (w 0x9f414287031996 0x15dc26583250322 0x1d7c3dc821d0f16 0x12441ea84b08323)))))) (q (q (q (q (q (w 0x132c2d383248707 0x146c0c8c1910aee 0x10be5988382864b 0x12c4256847d07b5) (w 0x1b9421787208a37 0x108c22e89528aef 0x964192458b91de 0x15dc3d742598eee)) (q (w 0x5140ac81550296 0xc960a887030f66 0x12742ee83bf12d9 0xb2400d82c68aef) (w 0x192c4118c6916c2 0x6e10e83270cca 0x16fe2bc86c907e9 0x1b341658b5d0bb9))) (q (q (w 0x3f409f86250cb6 0xfc4581845b08ba 0x17cc035807b10ce 0x285c3d683851886) (w 0x18fe66287770bde 0x219c1f8810908b5 0xe1462185f300f6 0x33142f78a170f5a)) (q (w 0x18fc17586438e42 0x5a419a463f8eee 0x25b618585fa90a7 0x2706165806b15dd) (w 0xac42fd4a5f827e 0x2cbc19a83370616 0x5c41cb4a6382d2 0x3f407f872108de)))) (q (q (q (w 0xf1c27c4a698f66 0x5dc4d6895089f3 0x2bbe0d4820694df 0x180c1658c7b04c5) (w 0x2cc631286270cb6 0x2d0e316860714bd 0xcd44bd8ba512d9 0x25044784b5b82e2)) (q (w 0x2e9e19a8a63066e 0x2fa65b1806b02ee 0x1ecc652c06b17ed 0xb1c63d890c996f) (w 0x1894313865b0c06 0x7640d488b4921b 0x212c03582090416 0x1d7c3818b63121a))) (q (q (w 0xe4404880b2916b 0x4f41b185810b06 0x126c2ed85dd0246 0x1b5430f8605093a) (w 0xb245a1865f0d32 0x298c39080ff08c6 0x2ce3d8879d01b6 0x87405988b513fd)) (q (w 0x2fa409f40b38ebe 0xb2432f8605027a 0x174405987af14d2 0x1eb43bb875f043a) (w 0x3f465b40b38f72 0x298c13e88431522 0x1d7c3dc821d0662 0xbac06dc7210eee))))) (q (q (q (q (w 0x1ddc3d680b305ba 0x7640d489128167 0x25b21c8c2090416 0x7ec5774581860e) (w 0xcdc13e88f104be 0x18fc0594583866a 0x298c381463f84b2 0x22d60a681530e42)) (q (w 0x2e9c3908149195d 0x50a478c14514c6 0x2cca0a1c2cb10ee 0x1b943908581039a) (w 0x23c4381814f028e 0x23c60a28335066e 0x1c842c180ff116d 0xcd416e87770ba2))) (q (q (w 0x18fc2e888f08b07 0x29a43d6425984b2 0x160e53185828c7f 0x22de2c682ad0b95) (w 0x23c63d78bd118a5 0x17bc2d288a108a5 0x112429044538f16 0x17743d7852708a6)) (q (w 0x199c366845d08de 0x1c843d682c703b2 0x199441182c901fe 0x982224c78b05ca) (w 0x12443d7490d850a 0xaf2489c159064a 0x17bc229856903b2 0x9643d684930432)))) (q (q (q (w 0x1ac4d144538eee 0x1c0c5b182850722 0x169445043918ebe 0x208c3328327117a) (w 0x5ac39080ff0592 0x1d4245ec78b05ca 0x14fc19387b70892 0x17bc2d288f31142)) (q (w 0x12442ae878b05ca 0x114c3d78391117a 0x1e2c17282590432 0x24ec64944498eee) (w 0x1d7c3818b63050a 0x1d46489878a88a7 0xa0c13f820f1201 0x4f419383290192))) (q (q (w 0x1bc03686050cca 0xb244ce865f1046 0x1d4422448bd85ca 0xaf615e8cc88893) (w 0x1ebc0ba843f01e9 0x22f445086e5057a 0x199407f814b064e 0xb1c4be88230e42)) (q (w 0x934124819103b2 0x8f411b80a5013e 0x1ec43ce84530892 0x96410c875f0e7e) (w 0x6463bb878b05ca 0x19c215ec3c71359 0x101c048801506c6 0x12742ed83930082))))))) (q (q (q (q (q (q (w 0x48c09f813d0936 0x181443586cb024a 0xb2432f88230c3e 0x24617580ff08c6) (w 0x190a1e3c6730c65 0x1ec439f88b50122 0x1ddc12c82190f3a 0x64445a80b30322)) (q (w 0x18fc354813c8167 0x2d8c19a82dd080f 0x8643bb8a6302e2 0x2cc3d7819104b2) (w 0x92c4a0831c887f 0x2d8c0358177066a 0x6442e88407027e 0x197c30280b30f5e))) (q (q (w 0x1c8417580ff0592 0x96410c8777087e 0x298c5b18260880f 0x160c381443f8ebe) (w 0x180c21f8721028e 0x9f431f82c90cba 0x51419a833705ba 0x1d7c05987af080e)) (q (w 0x64412c82190eee 0x92c12483308167 0xc4418985fa8323 0x188c4118a5e84b3) (w 0x10fe2818b92880f 0x1126059852d0f79 0x114e2f483750909 0x14d465845838a76)))) (q (q (q (w 0x160c3db853f0f6a 0x14b422946338f66 0xecc27844538f66 0x6cc25b84f18416) (w 0x14fc3da88f3142e 0x163c48e463f8f6e 0x15641ba84850bc6 0x157431f87b30a5a)) (q (w 0xdf41bb855a8c7f 0x23cc25b8a388c87 0x11243db853f0f6a 0x18cc2fd85910bca) (w 0x1ef42ae863f04b2 0x26b425644498166 0x3c401089088ce7 0x1d46127825501ea))) (q (q (w 0x177c45ec3d90ab1 0x101c332493b8b1e 0x25f61ba88a492db 0x24ba4cec0271671) (w 0x172c533852d1466 0x9f445085890b4a 0x25b41934a398f66 0xb8c05987bd1472)) (q (w 0x1e2c3bb872101fe 0x12dc45c88a092db 0x14fc33287b5064e 0x25b43db878b080e) (w 0x1e2c17180b30f7a 0x11243bb872101fe 0x1ef431f8258880f 0x11e43d644498166))))) (q (q (q (q (w 0x17ec2c885e712db 0x1ef4224863f0c66 0x18cc2fd44498166 0x18ce2f385910c7e) (w 0x3fc5f082851661 0x2d8c224872105c6 0x1d7c3bb84070e06 0x2e4c3db44078f16)) (q (w 0x6cc0e887b50a7e 0x18fe08d84aa8893 0x1ed4249882f1141 0x1cfc3ce853f0036) (w 0x6e3dc875f0f16 0x18ea1ffc3ff0b0d 0x210463484d1038a 0x1ec43dd88a10b72))) (q (q (w 0x1d7c3dc821d0e7e 0x7163c582df05c2 0x17ea2c3c16b1101 0x228464b85830b2e) (w 0x6c5b082590f6e 0x1eb410381a90892 0x192c41182c703b2 0x1ee410e87bd0f66)) (q (w 0x32ba00dc11f0ebe 0x11243db820b042e 0x179c2f182590a5a 0x9642ef8a7e8c77) (w 0x2b042fd445388a6 0x207453e84231473 0x297e29f854f0f6a 0x165c52f84530f6d)))) (q (q (q (w 0xc9c19488a10c76 0x1ddc00d86650d1e 0x6e3c580b30f7a 0x1ecc00d85870f5d) (w 0x29aa00dc0b30f7a 0x1edc29f87b514ca 0x71425984530b2a 0x204c2f3857b0ac6)) (q (w 0x1994334864b0dae 0x87405987bd0f66 0xb743bb875f0f72 0x1af40c38608838b) (w 0x153410885b90d3e 0x1ec43dd88a10656 0x114e29f878b0e7e 0x114c53385971471))) (q (q (w 0x1edc29f87b50a66 0x1ef43d98a7d0a5a 0x1d7c3dc821d0166 0x179c2f4857b0eee) (w 0xb7405987bd038a 0x1ddc3c5801b05be 0x114e53385cc838b 0x153615b85390a16)) (q (w 0xef20e2c4070389 0x8242f78b370a32 0x2cc3de820b0892 0x14e42a787b68b0f) (w 0x1ebc2118a67103a 0x17b4304cccf0b96 0x1ef43d985e30b0e 0x7f42f445878166)))))) (q (q (q (q (q (w 0x161c2cb85fb03f6 0x1ef410584490412 0x18242f145878166 0x14ec2fd46098f66) (w 0x15363d9854d0c77 0x9f4450806b0b0d 0x21ac1938329027e 0x197c30288230cca)) (q (w 0x1d7c3dc821d0592 0x1e2c39082e301fe 0x101c0e285878eee 0x207663d82c6838b) (w 0x199432588231082 0x1ddc3dd88a1064e 0x210610c878b0ebe 0x2b43db8cc30ae1))) (q (q (w 0x179c18882350a9a 0x21042c485a513e6 0x6e05987bd0036 0x22842c485a50c11) (w 0x1994193832904fa 0xb2432f882310d6 0x6c390858701fe 0x1e2c05987bd0eee)) (q (w 0x2f6a00dc1c50432 0x4d409b85eb02ce 0x2a404f81a1049a 0x8de11e82370012) (w 0x4dc0b3820317b5 0x24054809f026a 0x15ac2b4856d169a 0x1c8411b85e70bd2)))) (q (q (q (w 0x71400d82dd05c6 0x1e2c05987bd0eee 0x87420387b88037 0x4d63af87770432) (w 0x1c8416e86330f79 0x6c3c5839105c6 0x7163bb80b3026a 0x1ac07e8b1308b1)) (q (w 0xf943d689a31086 0x1934358857b0aca 0x1ddc3af8b6318d2 0x7143dc85e70bd2) (w 0x1c0c142839105ba 0x1ef43af87770036 0x6e09a878b0166 0x17c20e2c0ff11f5))) (q (q (w 0x4fc06480cd0082 0x17e4020c0ff1372 0x187c302812503ea 0xa0c13f82c90cbe) (w 0x1ec43ce8329064e 0x11743c5875f0e7e 0x14245c840c981fe 0x1c840e280c8819b)) (q (w 0x25b439040c992da 0x1e2c06482e3038b 0x1ef43bb81350036 0x6e3c589130166) (w 0x32652884350959 0xf6a09ac57b125d 0x7d625684af086e 0x251211bc5890bcd))))) (q (q (q (q (w 0xee211ec6651046 0x1c0a126c80716be 0x9f4146833302ee 0x101e12985e68723) (w 0x23c221ac1d31725 0x17ec21a87b7127a 0x9f416086e5080e 0x298c19a833102da)) (q (w 0x1eec05987bd061e 0xb0600d87af116a 0x101e18484070661 0x1a645998b530939) (w 0x325222ccb430892 0x13c105838500fa 0xc342fd87ad0892 0x2cc3de801b080e))) (q (q (w 0x153621a863a8893 0x205a2b4c5350bf5 0x15a4158870317a2 0x1d7c2f385e90af6) (w 0x1c8407f84070f76 0x1ddc05987bd0582 0x112400d833104fa 0x333449d892e8583)) (q (w 0x210c3dc8a170f6a 0x51c3bb80ff0f66 0x1c0c146830f0e42 0xc2418685fb118a) (w 0x6c16080b30f7a 0x31122b6c75f0f76 0x179c3da87b70af6 0x189c50b84351026)))) (q (q (q (w 0x101c5f087b9057e 0xcc405987bd1086 0x5143af87bb0722 0x1c8407f81770e06) (w 0x6c2b6833502e2 0x1eb2160c7770582 0x1ecc1ba8391914a 0x22d407f8458880f)) (q (w 0x1c8420387b70f5e 0xc3418785e10bf6 0x1ef43bb82dd0612 0x6c160845d0166) (w 0x18b464581c4880f 0x1c0c5e8849b0d32 0x7163d7845d0ebe 0xdd421aca570ab1))) (q (q (w 0x15b63d9853b08b3 0x16742dc8a1709e9 0x1a4c2f288130af6 0x1edc2b483c5093a) (w 0x5cc2fd86e50ada 0x9f40e282ab0562 0x22d420383350662 0x6c05987bd0eee)) (q (w 0x1eec3d782c108ba 0x101e23687ac838b 0x2cc3de82c1038a 0x331422441c5998a) (w 0x3fc06d87ac8583 0x9f415a87b91086 0x22d41608331046e 0x1ef40e287af0eee)))))))) (q (q (q (q (q (q (q (w 0x1ee206dc01b0166 0x277c0a2827d1086 0xb0419a8331046e 0x36c5ad872101fe) (w 0x1ddc05987bd038a 0xc342fd40db8036 0xe4c1b186348583 0x126c24e84030082)) (q (w 0x18144358123024a 0xe42020c0ff0c3e 0x1ee44148c7506f2 0x3fc020865f128a) (w 0xc3c2fd87210566 0x1e7416e8309061a 0x1d7c39f87b30f62 0x36c3d788b508ba))) (q (q (w 0x2cc3de801b038a 0x213c57c40418eee 0x3fc42187b90b12 0x17ec4b6872102fa) (w 0x30fc13e82ad056a 0x22d402083350662 0x6c0e287770f5e 0x101c05987bd01b6)) (q (w 0x6e06d80b30f7a 0x156447183a30699 0x2ce40989028083 0x219206dc101197d) (w 0xab419941c58922 0xe4e4b584b08723 0x12bc258848112d5 0x101e2ca891c8807)))) (q (q (q (w 0x61c2b183ff0acd 0x17e430086370d72 0xe6625b839887ff 0x8d2160c3090581) (w 0x163c2f34235815a 0x13d60bc8b288893 0x6a020c4110081 0x61a2b4ccc50c72)) (q (w 0x329c2dc869d099a 0x26433484311026 0x56419388ef158e 0x1ddc3d782e50f72) (w 0x15a4609879d0f62 0x82a04cc7bb0f7a 0x14c5ab44cd8372 0x26322b6c525124e))) (q (q (w 0x161e611807d16d2 0x2d3c13a804f1919 0x161c2f5c5af0372 0xefc2a787b70ab6) (w 0x21cc369886b093a 0x1ddc17287af0cc2 0x24922c3c01b0f76 0xd0c54c80bb0046)) (q (w 0x149452684570c8e 0x1c844ee891f070a 0x1eb42c3845d08c6 0x6c3d781590f72) (w 0xa543818569198a 0x1ef43dd809904fa 0xa7415385fa8047 0x15a60f085208133))))) (q (q (q (q (w 0x2f9a2c3c5a913dd 0x8e00d80230b52 0x2d3c13a804f1759 0x8c3c546098372) (w 0x187e55c820a8047 0x328460283ab0415 0x2f9c25c852d0a3a 0x2eba319c01b0f66)) (q (w 0x18ee0d78637809e 0x18ce01186330f6d 0x21ac24e845d129d 0x1c8417183270cd6) (w 0xdd42e183bf0636 0x2642a685550ab2 0x6c3bb827d053a 0x247c1f48a288133))) (q (q (w 0x26d421188290f5a 0x2ecc07f8277017e 0x6dc12c88670e42 0xefc2858baf14ae) (w 0x32845c9884906ea 0x1ecc2f7852d0c12 0x26400d85a90eee 0x1e2c3d786330f6e)) (q (w 0x16bc66040238046 0x96606988668133 0x8c00d809917cd 0x8e3c587af02b2) (w 0x266125824f04e9 0x1ed466686590045 0x1eb424789dc8637 0x8e011831b0036)))) (q (q (q (w 0x2f5a18dc52d12d1 0x25ac256454d835e 0x7d60ba81f48c67 0x3ca192c4910649) (w 0x2a542aa464786ee 0xa7c2c083348cb3 0x8c19b801b0046 0x1cbc2be87328b03)) (q (w 0x1ae614383268d3b 0x1af419385d30b75 0x1cfe0db86368da7 0x126a3d8c5ed1069) (w 0x62413d45d38ba6 0x30e400680070016 0x186408248178bda 0x14fc39641058bee))) (q (q (w 0x17b464c45f78e56 0x188c34786250d9a 0xce419d84208c33 0x210603e8ba8906b) (w 0x3da421c2130655 0x22744f3484983aa 0x142c32c484f81a2 0x21ce0558b1e90cb)) (q (w 0x79c16c8b4905b5 0x2316100885a916b 0x2aa2478c4930f99 0x1f410648fb9326) (w 0x244e214849a9207 0x21921bec37d0079 0x141c27748658bda 0x10441bc84429277)))))) (q (q (q (q (q (w 0x822208c5cb0b92 0x2b9c37d493d83ba 0x256c37f4969922e 0x17b450e4917922e) (w 0x25b60058c6c92b7 0x165c4d1c2af0b95 0x162436149df8bda 0x34005811693df)) (q (w 0x14d46208520943b 0x31e20f1c49303c6 0x205a51cc30305fe 0x78a52fc2a50536) (w 0x297c13b41e38606 0x23543f24a5f8bda 0x25d63f2897491ab 0x30b252ac30314a9))) (q (q (w 0x14342ad4a698606 0x29ae0c482748a1b 0x45a53ec0070016 0x287416d4a7f809a) (w 0x30e452f4a1d92da 0x108c47d84d694bf 0x2a4627f85cc91f7 0x2a563d680d10ec1)) (q (w 0x287255cc10b18a9 0x3463f4a1d8d56 0x1408e4ae7800e 0x142c2e6411d8006) (w 0x17b43558a7c95df 0x29ae0c68a6a94fb 0x212589c45d145d 0xadc577405f80be)))) (q (q (q (w 0x16342e540858bda 0x10a42de4aef855e 0x16644d14b31850e 0x2cde17e85fa9347) (w 0x2c003800d0d2d 0x2d262978a1a9687 0x2c003800d0d19 0x1d0c3cf882a969b)) (q (w 0x80428f482b8f82 0x195632a829696a7 0x1c725adc58d0b91 0x8042aa4b5f829a) (w 0x2ea60a6871a974f 0x1b6a5d6c30d185d 0xcd25d7c14d02ae 0x1aac2df4bb382e6))) (q (q (w 0x92c12b857297b7 0xc2459645738bda 0x29f60068a7c97d3 0x26e2611c173066d) (w 0x5243924c2d829a 0x314e20885e6988b 0x31560ac81530dfd 0x2f6e0068c3517b5)) (q (w 0x3400580070e89 0x141c63a8bd698db 0x1bda63dc5ed036a 0x2d3263fc153029a) (w 0x1f0c6364b4d8fc2 0x8564b6821498db 0x2e92646cc1f0ab1 0x54c36c4c9582da))))) (q (q (q (q (w 0xc1c6364c9782ae 0xc3c5564c998616 0x22e635588b8955b 0x30425d6c1a11759) (w 0x5b42c04ca7924e 0x32be0b686ce8b03 0x30ee00580071875 0x14d42ce830d153d)) (q (w 0x2cbc5734535861a 0x16760ab8baf0dd6 0x2f5a4ccc0d31331 0x16862d488e10b42) (w 0x1492470c9b90e45 0x1ca45a14a9f8316 0x1c3421587b695cf 0x2e9e5d383349687))) (q (q (w 0x306a4d8c3bf1361 0x80c1d34bd783aa 0xe9e2c080228407 0x24922c0c34513f1) (w 0x124427a49258926 0x27e62d38cd489eb 0x14d25d6c4a91759 0x9c5b545358342)) (q (w 0x306e0528c2896d7 0x1d4256ac19d15a9 0x300c46c4751833a 0x30a60d08c2e91b3) (w 0x332351c4bf0d45 0x59c21740cd8686 0x30be1538c7a885f 0x242423cc03108d)))) (q (q (q (w 0x68c2c14091829a 0x196660186588b07 0x31ee25b85ab0ae1 0x2a3242fc5af10bd) (w 0xd145ee4a8d8b4a 0x18262d7860897bb 0x30ba5e3c0ad178d 0x300c0204c2f833a)) (q (w 0x5860b081d68083 0x21920ebc3130b05 0x57c43e4583833e 0x19dc34b800f0d36) (w 0xb5426386aa82bf 0xb6a432c8df0a3e 0x7f44b648df831a 0x85635582149963))) (q (q (w 0x105c245ca330915 0x14ec2ac4a338bca 0x320e14c8c82996f 0xb5265cc0c51371) (w 0x283c222426b84d6 0x53c38244458962 0x51c3964cbf8dce 0xbdc17a89749987)) (q (w 0x332e4d684b09993 0x7d4234846b07b6 0x12b421b8a5088d7 0x333641a879c886f) (w 0x1fca667c2011815 0x334e3fc8cd18a7e 0x63266ac1af1161 0x14fc3e94cd7845a))))))) (q (q (q (q (q (q (w 0x79c4324cd98faa 0x336e29f87c490cb 0x10a43bd4cdd8f8e 0x2a4c66e47778eee) (w 0x1c3266fc9dd123e 0x1c2a670c7b7085a 0x338e29f87b5085a 0x302a052c0a501ad)) (q (w 0x1cb2672c2f703ce 0x17ba673c70d1972 0x14c45b7426b84d6 0xcc414c88d91806) (w 0x33a64ee8cdf1292 0x300c675ccd51849 0x1a72676cce919be 0x33be2ee85d908c6))) (q (q (w 0x33c610485190be5 0x2ccc0db817d00f2 0x33b448d88d902fa 0x33ce66f8ce9065a) (w 0xed42a883cf0075 0x2dac4ab8c270a32 0x2dbc0d788db040e 0x33cc0b683070616)) (q (w 0x33b44ee891f1806 0xee66f8ce9065a 0x34c0afc15f0e8d 0x82c027827316d6) (w 0xd0c1f9495785ba 0x4642ad80af0a22 0x34c29283850756 0x81403d815f123e)))) (q (q (q (w 0xb744ab81b719e2 0x2364100831d04aa 0x3fc0a1411993ba 0x2fc06987390d2e) (w 0x9cc0ec806b16d6 0xb74103820b009e 0x190e321803c82bf 0x190c07b82710bdd)) (q (w 0x464211815f036e 0x80418e819104aa 0x5cc0b4891b11b2 0xcb467689dd0076) (w 0x9aa01dccdf19d2 0xcc45fe8b6f03ba 0x300c6758c031292 0x57e5b4855a8233))) (q (q (w 0x14645b58979183e 0x3002135c2070416 0x14444c6834311c6 0x300c60f855b034e) (w 0x238e5cb85d884e3 0x15f44abcb030ced 0x2dae2ee85d908ba 0x246c46c827104d5)) (q (w 0x464674832d13ba 0x337c01d817102ee 0x247c67283348077 0x1ba208cc03b13ba) (w 0x147a135cbaf188a 0x7ec1008271923e 0xcd418e81fb110e 0x14fc640432d92f6))))) (q (q (q (q (w 0x2ffc5a68c37172f 0xcd419b830b053e 0xec08c832d12f6 0xcb603d8c108233) (w 0xa7c5cbcb971699 0x2f4c4bd8c7697fb 0x68c5ec833497ff 0x18e401d811917fe)) (q (w 0x1c2c65c872a8077 0x1e0208cc7b50efe 0x1ef25ecc7b719ce 0x1f4a600c7db0852) (w 0x330c3864c118852 0x31160a38724986f 0x82463bc1d90595 0x15360ce854c9903))) (q (q (w 0xb2265cc30b0661 0x337e1758cc381fe 0x339638781470e5d 0xbec29a8cd510c9) (w 0x219631c803b123e 0x33563c0853f0efd 0x339e16e81d9058d 0x76437c86a715cd)) (q (w 0x82416e83090582 0x5f403c833111b6 0x50403589248583 0x1a641a7862d0f8a) (w 0x209c06288391152 0x1ed438587d30dda 0x32943e346a78a7e 0x1f844ca814101fa)))) (q (q (q (w 0x11744164827818a 0x1f1c675c3e519d3 0x1a0c347841d0936 0x31441386270c46) (w 0x1a9c3db87d50e1a 0x219466a82c1155a 0x2f4401d8535028a 0xb0414c8bfc8583)) (q (w 0xf8a160c03b0a6a 0xf8e1c28bc9100e 0x4fc03587c5137a 0x1bb44c386990c5a) (w 0x247c29f87d311ba 0x1a342f08b028a6b 0x14741f1807d0662 0x14d43e389bd070a))) (q (q (w 0x5a4150891f194e 0x21940a282c102e6 0x10a43ea42a18076 0x1fca160c7f90f6e) (w 0xb0429f87b51822 0x11b441642a18542 0x10743e283e387ca 0x189c341870b018a)) (q (w 0x5c40a2853f0232 0x1f1a08cccc102ee 0x314341841d07c6 0x1edc5ec870d0c4e) (w 0x5dc0b881450232 0x466150803b10ca 0x1fe21f1cce319a1 0x5dc08c83e319c2)))))) (q (q (q (q (q (w 0x1ddc3c241198542 0x46631c81188543 0x320c4428bd3172d 0x309a08cc03b0232) (w 0x2dbc48f88db0a5a 0x2a146018bfb0c72 0xee4ee803b0232 0x13a08cc157130d)) (q (w 0x1cc59143e3835e 0x1a9e0c58c0a80e7 0x1dde045812b010d 0x1fce3c9853f0f29) (w 0x19d2413c2011679 0x219634686758a7e 0x1f12426c9231099 0x14fc0f38525070a))) (q (q (w 0x79442648dd923e 0x302c413868c909b 0x237442681e70a3e 0x1f12413c639123e) (w 0x19d41aa845d196a 0x14fc59287f50fe2 0xe1423b8b028ceb 0x2c9434687c7109b)) (q (w 0x8a33ac91f0cea 0x26f601d88dd8852 0x2ab613d80ad14b9 0x18e441389bd0ce9) (w 0x209e0868aa48ceb 0xb6416b822d0315 0xf9422e89ea937b 0x22224f5c45b08ae)))) (q (q (q (w 0x234622e847911a2 0xb6a591c04d181d 0x14d25e9c1e7045a 0x312423c807907e2) (w 0x336c1c28b0316ae 0x2f4c29f87dd092a 0x19b440984988a6b 0x1cf224cc6990d26)) (q (w 0x126424f854f0a96 0x2f4c46e85348933 0x2c9433a803b10ca 0x21940888cda8a6b) (w 0x200a2a5c535164a 0x20b42f988d1042e 0x2ac46e8cdb070a 0x14fc3c9853510ca))) (q (q (w 0x152c01d8675164a 0x152e13e84988a6b 0x1e4a39ec15916bd 0xec29f880382b2) (w 0x242407845358a6a 0x181c64048d181ea 0x14d45e9868c9213 0x2f6629a87c696bf)) (q (w 0x1ac24d853713c5 0x115c5ab845d08f2 0x2d7c3f08bd9070a 0xb0433a8535164a) (w 0x270a5afc535092a 0x2c8c5af4bfd923e 0x126c03589e2981f 0x20b449c845d100e))))) (q (q (q (q (w 0x2ac1608bd9070a 0x19d424a8c0f0d1a 0x2d7c07e85350fc2 0xec29a879502b2) (w 0x247c653453599a6 0x79c46f4675939a 0x19d633a88df97a6 0x82a421c2931085)) (q (w 0x1d124e6c1af184e 0x6bc10349e3964a 0x2f662988b4696bf 0x4dc5998a6100cd) (w 0x8943558317035e 0x59c01e40678012 0xd0c20480f501ee 0x9cc05781af07e6))) (q (q (w 0x11745d080b500ce 0xa5438280d31482 0x15f41728ac704fa 0x1f0c3c684950f9a) (w 0x8c21487c90ef2 0x14b44e688d880cf 0x278c5ec8067015f 0x247c33a803b0a6a)) (q (w 0x2b8c4de40678c72 0x59e5c085ee826f 0x247c46f81e70715 0x17844be438b80ce) (w 0xd3448e850c87e7 0x149c22e8adc8a1b 0x15f41c2851d08ae 0x1e5c0b3879b0ceb)))) (q (q (q (w 0x28fc5b54167923e 0x147422b852708ba 0x1e0c1728385164a 0x59e0b3891f0cea) (w 0x102c48e815f0769 0x1fb41c2845b08ae 0x2b44f6415f82ce 0x19c1c5815e82cf)) (q (w 0xe2c46e803b0a6a 0x149c51b415f8076 0xdb41b880f68717 0x14b41c2851c8ceb) (w 0x19c29a891f02be 0x24741da40678c72 0x1e6c231871c82bf 0x25f60048c068fdb))) (q (q (w 0x149c16e8cef0f99 0x1b340f3851f167a 0x41c5ca849b0d22 0x26f648f89230e8a) (w 0x19c4de84290f59 0x27362148862937b 0x1cec43382f308c6 0x44434b867710fa)) (q (w 0xec49189bd021e 0x19a087c91f00ce 0x301243ec91f1246 0x13da4dec20519e2) (w 0x29c416585b703da 0x1b4433686071026 0x147c29385d90daa 0x118422f8273137a)))))))))) (q (q (q (q (q (w 0x223c520827d0522 0x1f343bc857d05ca 0x1d0c3e187c50f92 0x247c07e878d0f3e) (w 0x1d1405180a90a6a 0x19c01d810f10fa 0x117e087803b11ba 0x247c27bc385153d)) (q (w 0x26f6175886290fb 0x1e5c3cd871d0fda 0xbcc56d49e38ee6 0x233c6748a4093db) (w 0xb2a4f6c9ed0e36 0x244303818503da 0x1d3c3c186990526 0x294c57281610f4e))) (q (q (w 0x1a742c2857d05e6 0xb2a2c2c9ed0982 0x11740ec849b104a 0x233c1c2882d0a4a) (w 0x4244f185850f0e 0x3f443e808f0156 0x117c46e891f1246 0x19c01d825d021e)) (q (w 0x43e13e827280cf 0x14d4033891f015d 0x2ac2bc40678c72 0x2da42ab40af8152) (w 0x1e41eb83bb19e2 0x14d403384951076 0xdc1ae40678076 0xc9c3a482c8806f)))) (q (q (q (w 0x25aa22fc66b0cbe 0x5c451a453586fe 0x1616093898e8aaf 0xfde004811307ed) (w 0xe6e1a3839b1499 0xfda34ec4c50ab5 0x208463443f7870e 0x208662085248e93)) (q (w 0x1a9e0c781970d4d 0x2f2412c7e10699 0x2f607980f904a2 0x1b6a07cc9170eb5) (w 0x1c1a128c1550296 0x1e3243ecc9718fa 0xc1c1c848dd82b2 0x245e0a587228723))) (q (q (w 0x248e38e81470dfd 0x202a4c7c1510ded 0x1efa405cc930186 0xe7435d48dd91ba) (w 0x278e4bd8c788d77 0x100a4f6c3df0961 0x52c4c74a3f82e2 0x290610c82c6931f)) (q (w 0x2cbc3678b2b1869 0xf7c4eb4adb82d2 0x1e3c0a5872493af 0x225409e473d8e7a) (w 0x2b762968374912b 0x27b2571c2910bf1 0x2dd457349ed82f2 0xcd2572cbe9110a))))) (q (q (q (q (w 0x25a41954b6b828a 0x248e4c789229703 0x62a4c7c1eb1591 0x20dc5458053020e) (w 0x2b26083818e9517 0xb5249dc1b31275 0x263c41e81070316 0x42c56441eb83d6)) (q (w 0xc9c16e8b7a931f 0x301e0ac87629593 0x10d63a0852d0869 0x2a0a45ccc351171) (w 0x86447e4c0f8606 0x6e45a7827b04fa 0x167e012859e91fb 0x2a72568cad112d5))) (q (q (w 0x1a7429a4a9d855a 0x14d624783d3152e 0x1dfa44cc8990841 0x1b3a3bfc72b05d6) (w 0x169445b4a9782e2 0x82401381be916f 0x31f64af84aa9823 0x320615982ad16dd)) (q (w 0x2676103899d0411 0x2e42410c1e71041 0x9f43044c838b2a 0x202409f4c97864e) (w 0x336e07f815d194f 0x35a670c0ff027d 0x19c2004c0030012 0x19c204bc3fd012e)))) (q (q (w 0x27c2202c4050126 0x14c442d46718b2a 0x33a624987c899c7 0x30406e80930279) (w 0xac415589748127 0x1cbc367833719db 0x5643cb8145029a 0x3cc402808c99df)) (w 0x33bc0a9870e99e3 0x19df 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,10201784459),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,12483739734),(14,103375185313602399407587400),(17,12886425686),(20,135255434215559),(27,8486398574354611904646),(29,136354341593271),(32,132505983983824),(36,544755279439118145865691332752),(39,1360011),(43,13624262795),(44,909811796654784651),(47,62870046285209169762017416),(51,74961887318280646809296993),(56,19948530483311984024567814),(57,1187979),(66,9187564038827596390553),(72,309515236545801054768156917789),(73,86448526675474819022266387),(75,16617236416925606785221221818539524102),(76,1107989424464371878),(77,534854176828936409132123234440),(82,98416492470406),(87,1108019114163789971),(89,1896143544348737592),(94,534854175943384603354314457224),(100,75264524628598619127906464),(102,1121528813669064905),(109,14351864159359312551942),(124,9150449851754151936057),(130,163425615864559321056148537350),(135,824256599484973113),(140,1585329197751664657),(141,125359426797777),(142,119859250946183),(154,139104395952245),(155,846779546565034118),(157,29319845686869884164816910),(161,2213875024314650247182),(174,11806208973588706598929),(175,8892357586303063769286),(176,4612122915974116999197),(179,1108001519159402643),(194,282280554095039643588122443794),(195,23757373539),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,12953493683),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,136355079839911),(214,1324114368224616454),(216,11342561415),(222,9076838516946373910663),(223,1035927981128999046),(226,132506252411040),(235,139104395567261),(237,163830185680906),(239,8523422681736376803474),(241,1139533313822007452),(245,1094478076094685318),(250,8412728729588269785233),(257,130302598029450),(264,123616834470152191827386402),(266,76472970675220451356410024),(271,11289920813158069854226),(272,2312442300355490579888528234397714),(276,846779546430816403),(282,950361788171845811),(283,1139547611231649980),(284,8929070911221921120426),(285,1089973376486105234),(286,11843327642267988451354),(289,212523165492200682788326650029407069528578917757329434),(294,72543814318143399229784206),(296,85771571175457),(300,6752197464743073595478),(307,846779546699489450),(309,123155772473377),(312,133056746537130),(320,123617129618052973334986786),(325,102816283992203),(327,11806208973589042167833),(336,1117015865373171770),(337,136902151209143),(350,1026944424662933657),(352,1117024664016519257),(396,1135012671898730652),(397,16980517089),(402,123700830019617),(406,15436857483),(415,14794739153262386675778),(426,37783396492999085485949016),(428,1085489569477017735),(439,128107803181257),(442,16175169737),(446,1049431081818857606),(449,123709554950289),(453,132504641658989),(456,1121502422235349149),(457,75264044999740253590356128),(459,8412728728488691105946),(460,1139547611231740086),(461,8929291606847666217165),(464,68010268631032906560807060),(467,102265118662742),(483,33853686535406800966582338),(485,125358554357905),(492,1085492869623087313),(493,1026944424327389329),(494,134702725243050),(497,12282306699),(500,132506319544525),(505,9335137994166387826877),(507,1089993170312716427),(511,503638508511097501600358499547805483597858),(513,75264044999740253589995677),(514,16617236399593237087901235419493253126),(515,9335174032310597877969),(520,75264709168096400438132888),(535,8412728729584041926801),(538,139104395788476),(539,72846193360510996045889689),(541,76473745596118427655340192),(543,139104396042409),(546,74961702850853658038632600),(548,1139544311153205436),(551,1121530463943147702),(553,75264709114055402792091801),(554,76472970805842434749694106),(556,1139543212715442364),(559,8681480432176133911903036615426074),(565,68917073752786556794642577),(569,1026942225773822109),(570,1139532766213939354),(571,1135039062661112010),(578,1139536064882999453),(579,1139543212178481356),(580,41875225666782005104206695762565955729),(581,72846488503912025881739420),(588,36574175444400737622622240),(596,139104932995265),(602,132506252435591),(604,16577749175),(605,15838961803),(614,15503646862),(619,14564114486),(621,1112517215025447111),(622,128108608602282),(623,128106460790951),(626,14020610977887054168124),(628,4990044759108075033841701747089430),(632,1108012517094580390),(634,123709823656081),(635,1017933922107998342),(636,126458938482893),(638,2271889873848535090615370251567138),(640,1108018014988288201),(646,1085492868750606505),(647,1080992019110232232),(648,1117020816129196200),(649,74962477695182193261084838),(653,68917073752784907527233681),(657,16175087789),(661,1639371844329504812),(666,9187564042676491477209),(667,1080966175620202523),(670,1135039063399170220),(672,26106265702),(677,55917283778202527154577440),(678,9076888057641853968553),(681,136905372827849),(683,139103321989277),(687,7626953570371634206016490371997718),(692,15839346861),(694,1026944974552907915),(697,1094498969231794357),(699,940940824220908743104622198816),(704,132506655137993),(705,1121528813333184681),(706,76473561115163589048770715),(707,1121529913046130869),(709,4888617825280942901733359482241056),(717,9335156008563756302517),(718,58337017233056073467568161),(719,100616723685511),(720,5111783787408652625982233968566452),(721,1135043461982617780),(735,9076892583233995554962),(745,106390084339080283384422432),(757,127005942538393),(760,14351864145614343323654),(761,1035949973643051142),(762,14499438098204019736582),(763,131956831649820),(764,14315123789751604543522),(765,98967590600790),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(769,3449143),(770,3514655),(771,3547451),(772,15503655095),(773,837768498281513018),(774,3481873),(775,1026944424931451089),(777,3449113),(778,3514649),(779,3547417),(780,5821668117791996939387748397580320),(782,3416349),(783,238055407747094),(784,3547421),(785,3383583),(789,9150593972441799458873),(790,3547423),(791,14499591230488700059682),(792,30225064149931420949954570),(793,75264044999740254395662496),(794,14315123807345938333762),(795,122607896027302),(796,16309272759),(797,122607896027305),(799,8412728729588270301396),(800,37782916796576829731733536),(801,1085459878837821574),(802,3350827),(803,65289705903524282327285908),(805,3383607),(807,1292586425543950368),(809,3547447),(810,2434136759790973803798492227059736),(812,1121531563320606904),(813,3416379),(816,14020088512500852293692),(817,80273610948675),(822,3547457),(823,14647165200672710262850),(824,9335174030110903435477),(825,68917073752787109503303833),(826,7416487435122425118868),(827,1089951383434608754),(828,15052993570294320398402),(830,999920078253678731),(831,3383639),(833,3449175),(834,3514711),(838,1080944184179867760),(842,1589839395187032124),(843,702641815480746012),(845,1116972981198831736),(846,16175112400),(848,122060556427418),(849,33853944717761840547381292),(851,1135039057291722886),(852,1292566082363998234),(853,1026919683100868776),(854,11806208973589243494429),(855,455616342022563348727372857480),(856,3416435),(857,4503239691824098032424754027577386),(860,11806461178467179749408),(861,16175046861),(864,36574286124867380446691360),(865,9076897096180008960212),(867,1108019114164330709),(868,1108019114164265138),(870,3416445),(871,106114483224733),(873,8357145076113027251948350610014240),(875,3383667),(878,124528251687765581784162329),(892,810742502202212376),(900,1004403333560213654),(907,1013431975707648145),(923,819735405792378934),(924,837749804301860922),(925,864771402066083904),(926,123158188490785),(927,122607896027271),(928,16980418748),(930,119856566452358),(931,1008886590141939808),(932,13909362977973501091862),(934,12952510521),(936,57128423450335020332531856),(938,12953321533),(939,1135006073687965820),(955,7674696801314141225096),(959,8486340029207381065789),(984,1004403884255551623),(1014,9298023790046486437952),(1017,131956831944768),(1025,1035933474257379361),(1026,125359158403281),(1027,122059348320398),(1028,2629919),(1029,2398346975798601400345),(1030,14899847313),(1031,2398328957551801188366),(1032,102816283074587),(1033,3449209),(1034,1589806406616678432),(1035,564568062428483462197262221462),(1036,133606166700233),(1037,36574286124865180886564896),(1038,1414163272303001639),(1039,2892063),(1040,1017933375171158172),(1041,3383611),(1042,1080980472493310064),(1043,68916963058801972490772619),(1044,1139547611231617208),(1045,65889556564314830814937128),(1046,14765744338),(1047,16711999710),(1048,124807925784691),(1049,12550717582),(1050,188022327369750),(1051,1094478076094898346),(1052,12987016787981636935697),(1053,123158188392481),(1054,1094477525801844870),(1055,1013431975237787790),(1056,1892487),(1057,11806461178465904492561),(1058,623996742277549348292310483094),(1059,132506722140359),(1060,70427898814747242390536340),(1061,1288082823433101326),(1062,9298240001319896834195),(1063,3209985700644520198170),(1064,2629947),(1065,106115489833113),(1066,995401079087431744),(1067,9335137996365880893652),(1068,13624377372),(1069,136905372827879),(1070,247617025508219547944967749660),(1071,127558852821175),(1072,139104396001482),(1073,309521584070576447957808676896),(1074,1080990364205138054),(1075,80273610948694),(1076,1670904189016703036),(1077,3514721),(1078,2892097),(1079,1445708812874547232),(1080,8892344075504450085024),(1081,119861331779739),(1082,37782916796570231252451357),(1083,2580767),(1084,86322065752122),(1085,8265136760946588352608),(1086,123155504037921),(1087,1139536065151565984),(1088,1139536065151107225),(1089,1139536065151606984),(1090,139101174341792),(1091,15503646890),(1092,29319845722916825407553568),(1093,1139534415413903513),(1094,1013426478418231360),(1095,36574286084320138514333728),(1096,2629943),(1097,2810167),(1098,2066283055127843782678),(1099,16980418780),(1100,1292580927314640918),(1101,3247018808625516986390),(1102,1292563883072307222),(1103,100065961238662),(1104,1116998272918667321),(1105,1108012514208530582),(1106,1139536064883155144),(1107,1117015865104736310),(1108,436896997980028953),(1109,106115422945453),(1110,135256239546546),(1111,846779546229497995),(1112,1532070),(1113,15839346875),(1114,9298023807093950349466),(1115,1121529912375124149),(1116,76473745663674068514472104),(1117,133606502359210),(1118,1085497267871031508),(1119,9335137994166656278737),(1120,1139547611231748312),(1121,9335137994165783757000),(1122,1121528813870096557),(1123,123708011634841),(1124,66801121396443998319747208),(1125,3247018808625516978190),(1126,127005875323022),(1127,1134992872366907451),(1128,455612715245090992391564951686),(1129,130307631538349),(1130,135255299866738),(1131,1532043),(1132,1117025214578606248),(1133,12282306702),(1134,123159933616161),(1135,842273745968119942),(1136,10552519480646496944150),(1137,114856882069374893384630332),(1138,1135039062661095628),(1139,13557538989),(1140,1135039063399211180),(1141,1080987070167130256),(1142,1116998273120780461),(1143,37783211921949166198521888),(1144,16913260668),(1145,135797337276502),(1146,102816753819802),(1147,37783396497499936803749944),(1148,16174915754),(1149,65590940765836210233147406),(1150,4990044746110351333336389907644442),(1151,76171514222288910174322900),(1152,2028404384168011861222355525255174),(1153,11409866887),(1154,13872496542762679066649),(1155,36574286205938771480477778),(1156,1950136708004012058),(1157,135797739929686),(1158,11437274089915626496022),(1159,135797337145398),(1160,13651153631026661179442),(1161,12987052816778924843040),(1162,4464580488031405129753),(1163,119857236942881),(1164,19647258443765338347929626),(1165,9298028310144627318940),(1166,132506453704913),(1167,16242229475),(1168,1418702609883824188),(1169,105563586494497),(1170,14698463374),(1171,15167774859),(1172,139104396001450),(1173,14899822727),(1174,1532046),(1175,139104597450972),(1176,1112512261316673590),(1177,9113511280876987007001),(1178,13651108582383788974135),(1179,16712130787),(1180,76472970805842434749710536),(1181,1121531562649239721),(1182,12550774926),(1183,132506721820814),(1184,12684992654),(1185,91269868142731),(1186,11585073225236054728730),(1187,8966117539901095977162),(1188,106115490046121),(1189,626471110534659224960367132826),(1190,1085497268072218825),(1191,139104597278893),(1192,9113718516837315707040),(1193,132506252443864),(1194,1139547609688088764),(1195,599230082514666456780905693298),(1196,1396207697464320022),(1197,1004403884255756423),(1198,1094477525197996179),(1199,1026944424931451080),(1200,7084252354570109820987),(1201,1026942225639637192),(1202,123709756686541),(1203,1103507267595632840),(1204,1116992773347090489),(1205,1121521666642092236),(1206,1026919682631098536),(1207,76171514222288910778302665),(1208,13872496542762007986201),(1209,102815746965555),(1210,1089970077414260850),(1211,11141234827),(1212,132506252296390),(1213,12953493664),(1214,1269899),(1215,1094477526070542490),(1216,1013431976714641568),(1217,11806353092076122865689),(1218,8191345281056150036682),(1219,12987016787981636993041),(1220,1094477526070509718),(1221,11409776786),(1222,14698545350),(1223,1022419930287661190),(1224,1121531563521802409),(1225,1292586425544015904),(1226,1288077324331466777),(1227,133056142303399),(1228,9076626847213997465747),(1229,173175229071374),(1230,128108541165738),(1231,1292566082363932698),(1232,4464503924086947323918),(1233,9187586552977241317529),(1234,11806479192865420607517),(1235,136905372786896),(1236,869297544769020057),(1237,1121530463204991160),(1238,1026944424662892697),(1239,16174940265),(1240,13873036977466138828856),(1241,113647919311233919278915609),(1242,3579064711049474424854),(1243,3579064711049474424846),(1244,1288061931168702486),(1245,122059750596747),(1246,2535600816706162261670368614023197),(1247,16980394189),(1248,1414163272302805007),(1249,15167996043),(1250,2066283061724913549334),(1251,188568391827470),(1252,3247018815222586720270),(1253,3247018808627060539418),(1254,309521584070576447957741568032),(1255,157239759601686),(1256,1139536065151377561),(1257,16712098014),(1258,616568497394423793644719481041),(1259,8302034751047320412305),(1260,122059347337287),(1261,122060489228423),(1262,15503966391),(1263,9335174020214291865753),(1264,1035949974046195912),(1265,8265010634319237218400),(1266,1013431976714698841),(1267,1288077325875019802),(1268,1067476821644869837),(1269,4503237210804313755287719671758870),(1270,8302034751047320739985),(1271,76473745677193116821176532),(1272,1121530463808970968),(1273,1139547611231781084),(1274,126458737066189),(1275,75264709168105197135134887),(1276,136905507004585),(1277,1121529911972389045),(1278,76171477315283916290687186),(1279,2015451),(1280,9187586566722344992934),(1281,1396163716999209010),(1282,4462635249165255837419295248351370),(1283,1139544312226996437),(1284,1697892797673570336),(1285,1139544312227045589),(1286,4381495706021261461097490666356870),(1287,1013431976244936864),(1288,123709756711122),(1289,9335151509363786260680),(1290,16510623963),(1291,16309346526),(1292,1585381974309797920),(1293,1121528814205984976),(1294,68916815340722098231640220),(1295,1121530462130938039),(1296,1288077323928805393),(1297,86749319824808420141703193),(1298,106115422855328),(1299,999919527356243995),(1300,76473745632148873740386504),(1301,1288114711418036256),(1302,16175136941),(1303,139104395952309),(1304,9335169527061367455956),(1305,626470506366906331124838400156),(1306,139101174235293),(1307,132506990485703),(1308,9335061411529963667552),(1309,106115489833105),(1310,307039356319737415769300418588),(1311,75264044999740253590266013),(1312,1414228693312036906),(1313,4464548965583463874585),(1314,9187586561771723751605),(1315,8929066404872709161106),(1316,3579082725447983906838),(1317,139104395927753),(1318,8929224051753676865738),(1319,133056008249549),(1320,72846193360510996046315680),(1321,12987070831177165439005),(1322,139100771688602),(1323,9335115476167445512380),(1324,9335169527061703000269),(1325,12987070831176628568093),(1326,74357866968201516813566098),(1327,564568062428483457798947152022),(1328,16175087821),(1329,106113409425494),(1330,136904701657289),(1331,1121521666105114777),(1332,1139543211641364653),(1333,9076626847211648532614),(1334,11806479192865622130720),(1335,74659582089931289467035801),(1336,11806479192865622065184),(1337,1139547610493149365),(1338,1139547609687875765),(1339,1765467131706925062),(1340,1121529912375042229),(1341,9187482970185811812533),(1342,68916999794653686249390248),(1343,981870491076804751),(1344,139104932995241),(1345,1094478076094898349),(1346,1139547061341700269),(1347,1288059732145422361),(1348,68916963058805820916039834),(1349,8965964399369407144070),(1350,1121529911972421813),(1351,1121530463943196888),(1352,9187586566722344911032),(1353,1135040163112304859),(1354,14631223319),(1355,123708011552925),(1356,14698619093),(1357,9335151509363786195153),(1358,9187586552977241415861),(1359,1017924576259162246),(1360,16443465941),(1361,1121523865061097589),(1362,68916963058801972490772634),(1363,1040453573673566409),(1364,1288077325875019790),(1365,9335137994166253560008),(1366,74357867080793157906251926),(1367,1026942225639629000),(1368,9187586567821520969938),(1369,8966117539350199099539),(1370,136905372598473),(1371,1121528813668958412),(1372,842259452384034902),(1373,12987052816778589241376),(1374,127008492830855),(1375,16711999707),(1376,1121523315305160857),(1377,1067478470241165512),(1378,999913479975583879),(1379,309521584070535900715876286496),(1380,11806758473767282212896),(1381,75264561522086766345658570),(1382,9335174032858675609781),(1383,2066283061724913541134),(1384,626472924403031017717950521552),(1385,1121521666642092241),(1386,9298280542513239957673),(1387,623997044508990752148120076468),(1388,16711925943),(1389,124807523049625),(1390,16980517065),(1391,1121523865061097655),(1392,116009685147786),(1393,960678044181140015910979174434),(1394,76471679254499459742179356),(1395,810742502202245148),(1396,12550815898),(1397,133606166577322),(1398,14020088505352482938909),(1399,9187586567820849619097),(1400,15089733922307694616582),(1401,14020088496554242416693),(1402,114859759342597481028821024),(1403,37781330205425513064038426),(1404,1392785),(1405,1026944424931295389),(1406,102816485294234),(1407,819754099772031030),(1408,13651153631026661310546),(1409,999920078253801619),(1410,14966767670),(1411,1139544860908757149),(1412,122059348295819),(1413,13624590390),(1414,1108019114164297941),(1415,15637758121),(1416,16174940365),(1417,139104395632733),(1418,1108013067185963177),(1419,11141259399),(1420,12617998490),(1421,133606166700245),(1422,122060489146507),(1423,119861331779730),(1424,1040442577953046670),(1425,1035949970488909958),(1426,139),(1427,1974477),(1428,1013431976714305681),(1429,106114214789273),(1430,869298094323531929),(1431,106115020071065),(1432,113643491624268673533354039),(1433,1360017),(1434,7121294492848293650486),(1435,6973711527561804357718),(1436,1049465169229701254),(1437,15503540393),(1438,103366643761299),(1439,869296444452053046),(1440,1040456872476901575),(1441,1080947480969617497),(1442,1085489569544609990),(1443,1117025214578606253),(1444,1121528813870252237),(1445,98416425255046),(1446,1080962878159519856),(1447,127005942538390),(1448,68915413320611902811881606),(1449,124257498931370),(1450,65289410746611903719719060),(1451,1026941125120966798),(1452,15168397482),(1453,9187586567821923385525),(1454,13556883499),(1455,12282314921),(1456,11437499272096421175334),(1457,12215058455),(1458,1026944424931369117),(1459,68917073752787660064424093),(1460,128108541304966),(1461,12953550881),(1462,15168282794),(1463,125356406571176),(1464,3209985700644520198158),(1465,1540279456911474743),(1466,106114214731921),(1467,76171477328801312108085426),(1468,12617998509),(1469,12617998506),(1470,9335169527061367193780),(1471,864790096045736000),(1472,96723215973969593341706272),(1473,102816283992218),(1474,102816753819818),(1475,12416532649),(1476,76473487157030168680571050),(1477,139103389049005),(1478,16980394157),(1479,1117012564556652633),(1480,1085495068847775956),(1481,16980517096),(1482,1135026963334570077),(1483,1080990366487117992),(1484,1139547611231781052),(1485,15168258235),(1486,8412584596256037740714),(1487,1135028616763613340),(1488,1135030266030686301),(1489,76170628670473784838586524),(1490,136902151053472),(1491,1085495066498539680),(1492,837755299107913761),(1493,1237127),(1494,1139543762806513837),(1495,85771571437601),(1496,139104395796653),(1497,106115489800337),(1498,128108608643242),(1499,1392655),(1500,136905372598441),(1501,9187564041576711397545),(1502,72846193360510996046348500),(1503,139104597450940),(1504,124258841370826),(1505,1121531562649469097),(1506,1851531),(1507,74357535124981968016826515),(1508,14698545294),(1509,15101149329),(1510,9150404799260976144438),(1511,1117015863091470423),(1512,136354475475033),(1513,102816619380883),(1514,139101174431917),(1515,128103306305670),(1516,136355616964781),(1517,74357904050860090975420584),(1518,8892344075503443116185),(1519,15637749902),(1520,1288059731944095769),(1521,896308694488260742),(1522,16443203765),(1523,2015318),(1524,1139516820744831129),(1525,123159866613912),(1526,1417358),(1527,74357866968201515739791495),(1528,102265051635847),(1529,15101288593),(1530,9335065933273680658579),(1531,125359023669390),(1532,139101174431925),(1533,139101174423733),(1534,133056343392395),(1535,1085473625350701216),(1536,1135030259722166361),(1537,1974501),(1538,9150670557827808288935),(1539,1008906376451637281),(1540,122060489171086),(1541,1135039062660710570),(1542,1116991675178483832),(1543,1139544308938367149),(1544,1035927981263224999),(1545,1135040155125456982),(1546,1540283),(1547,981870491076845706),(1548,1417382),(1549,103366643605651),(1550,1013430877135913114),(1551,1085482419967197336),(1552,114358941221000),(1553,106115221364881),(1554,1026926830597660840),(1555,132506990690447),(1556,9335169527061702738093),(1557,132506722263211),(1558,1288082823701569558),(1559,76473745609628124609700009),(1560,8412584595156391878824),(1561,15839543483),(1562,124806650757288),(1563,1080949682677350433),(1564,8412557571359201657000),(1565,1026919682631073959),(1566,9150404784419448447030),(1567,136902151209129),(1568,8043694750228364476572),(1569,16577544327),(1570,1008892084880678937),(1571,135805189832839),(1572,120410617757850),(1573,12987016787981905428497),(1574,12953518113),(1575,1099011913835569335),(1576,12550774950),(1577,626472924587570515497180397720),(1578,105563317608481),(1579,842270998262898835),(1580,846779546565165203),(1581,127005942538418),(1582,1139544861982597307),(1583,16175136993),(1584,124258841084047),(1585,120409073991835),(1586,126458535739592),(1587,15503679657),(1588,11437499272096421175318),(1589,103366643785875),(1590,119858848432296),(1591,9076626847213997572243),(1592,119857236893723),(1593,10552519480646496944142),(1594,1139547611231748280),(1595,1414224295265525786),(1596,1008905284121591904),(1597,134156727935186),(1598,68917073752786560553189576),(1599,85772108308513),(1600,1121521664494346412),(1601,76473745672688418084913377),(1602,102266795671575),(1603,1112522711106011159),(1604,1396163716999208998),(1605,1288061932712206361),(1606,1085497263374172312),(1607,9335160520411197169845),(1608,1445703312832987162),(1609,1441187618913443865),(1610,1121502421430018193),(1611,11806956639297712128032),(1612,981890834323800221),(1613,136905708314840),(1614,8412728729038312677529),(1615,1035911484024561697),(1616,16980517072),(1617,1359887),(1618,125359023669263),(1619,176473763954702),(1620,11806461196059701379097),(1621,123315045737123898500644930),(1622,74355800923858063028699251),(1623,106114483200145),(1624,1067478468093370536),(1625,1392779),(1626,122060556427411),(1627,139104395853997),(1628,106115221528733),(1629,1360007),(1630,1499271),(1631,119856969154593),(1632,15435964502),(1633,1414163272303001629),(1634,1826902),(1635,1121530463808970936),(1636,8929093430319905046642),(1637,68917073752780512433537177),(1638,22951780374),(1639,9298240007367478976682),(1640,136354877866097),(1641,136355549855864),(1642,131956831895610),(1643,842273747645841542),(1644,131956832206944),(1645,19647221500728798062190606),(1646,16108011738),(1647,1414199006430904349),(1648,1288061931168702478),(1649,136905372786861),(1650,1089956881932107809),(1651,1414234198319259698),(1652,16242172018),(1653,14697603155),(1654,8929093428119875035250),(1655,133048558166049),(1656,4624936607492623158634518515122312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b625689ed15f5 0xcd2679c041095d 0x12bc1bd808d025e 0x5144f6896b088a) (w 0x1f9467787d70e2e 0x4be67787d707aa 0x1c3c097814f0de1 0x33c40fa412f99ca)) (q (w 0xc2c39781490de2 0x3b4077833503fe 0x33bc3eb81450fca 0x7fe0978c4d19da) (w 0x1cbc0a483830de1 0x27b619a81450616 0x5146268ced03fe 0x7fe0978cef0fae))) (q (q (w 0x51467680e913d9 0x7fc0978cef0fae 0x1e5a097c145066e 0x7fe378812f02aa) (w 0x1cba02fc07500bd 0x1f5c3f2814b085e 0x7fc097879719de 0x1d40a8870e80eb)) (q (w 0x50203ac12f0f2e 0xdec01f412f8c5a 0xdcc1b6898c807f 0xdce1f28c4e83ff) (w 0x27b6481807b0319 0x1bfa627c22d18ad 0x9bc1034c57829e 0x33be033879899cb)))) (q (q (q (w 0x25c21b9c57b06e5 0xa6c13b4cf58afa 0x33e607f884e99ef 0x171a042ca670109) (w 0x2b422e3c50b1906 0x17b42e384a10946 0x8c53a85fa8943 0x2c0038b508947)) (q (w 0x80a53acbed0b8f 0x12e1dc80870096 0x21e15b82af12d9 0x24741a68a1b13e9) (w 0x154452b42038aa6 0x304410342b78b9e 0x286e43b89e68aa7 0x7e60fc81f10595))) (q (q (w 0x296207cc96901f1 0x16944f74a5988fe 0x120c0b784ac93df 0x31540a8878e95a3) (w 0x132448e89a696a3 0x179a338c9f10ce2 0x267c4704c11914a 0x12743df4c8398e2)) (q (w 0x1e34193866b10d6 0x326c51482dd1076 0xf4c1e483cf077e 0x1e3267dcca107ae) (w 0x251267ec7911452 0x1dec3eb8a2918e2 0x127451c89310fa2 0x1994335882310d6))))) (q (q (q (q (w 0x33ec2d28cfd064e 0xf241e783bf0b66 0x32841eb83d31076 0x21bc193493185ba) (w 0x24c41898b7f18f2 0x20ec29682dd077e 0x21be65083d307ae 0xc4c601896d1251)) (q (w 0x28a450e4931923e 0xf241e783151806 0x172c2d4899c9473 0x7ec48e85550b2a) (w 0x14b44988a390346 0x3284437827d1052 0x14ec52b45958ce2 0x24a2437c3cf0346))) (q (q (w 0xb8c07f82cb03b2 0xb52498cc350c16 0x24c43a086ab12da 0x2b9c24e86990c0e) (w 0xefc4378b7f18f2 0x21be1eb83d31076 0xf3c48e848512a9 0x165443787411263)) (q (w 0x1de22caca811942 0x1efc524886f98e2 0x2ce4015875116c6 0x15445148c270416) (w 0x173c0bf891f0b52 0xc4417f88290b96 0xf241e783bf049e 0x6941eb83d31076)))) (q (q (q (w 0x23843bc402b8b2e 0x292407e88f50ea3 0xefc24e86990c5a 0xabc14e8b630f7e) (w 0xac4988c11056e 0xf3c2ca81a50b2e 0x19c41eb83d31076 0x1324203402b9942)) (q (w 0x250215bc45d125e 0xadc015440780d6 0x14b452b402b9942 0x16565c285ca856f) (w 0x18ea338c1511015 0x79c564480b854e 0x10b4062841c9263 0x28a60a8899492ab))) (q (q (w 0x19b431683271022 0x92c2ba481182a2 0x2d4a51cc5ed04ae 0xf5c2ac4a8183c2) (w 0x2dec5ce833695cf 0x12743d74b3983ce 0x2dfe1c28c4896a7 0x2cec26c8a2d0bf5)) (q (w 0x22a516c1e7040e 0x1c0a03bc0770066 0x2e7639082b1028e 0x1c0a608c1590f5d) (w 0x5340a387af118e 0xe9e1d387210036 0x2e72463c14512f5 0x17ec19a833705f2)))))) (q (q (q (q (q (w 0x5141d38a25118e 0xe9c192878a874f 0xc961d3878b1822 0x1b940aa8a630f15) (w 0x52439043a7864a 0xe9e19286e5074e 0x1b941d3814f0e05 0x2bec21b4325864a)) (q (w 0xac44d443a797ba 0x1b961808b36886f 0x2862463c24f1489 0x128c4608bb90846) (w 0x2dea251c32514d2 0x2d6a4d4c1dd05ee 0xbdc2fd4a19855a 0x11441fa4a2585ea))) (q (q (w 0xb5c2bc86c90156 0x305216bc22b0ae6 0x2cec2fd44518402 0xb5c0f388bb08a2) (w 0x6c2d584b7142e 0x299c41445799982 0xeec1bf8b409177 0x26321bfc3cb0772)) (q (w 0x275a522c34d06ae 0x7d444189d7887a 0x14fc4858be694c7 0x29a63c5875f050e) (w 0x219a59bc6651261 0x44c4ff8385188e 0x6ec4814b418222 0x2ba45a087ac8377)))) (q (q (q (w 0x97c29f82190f6a 0xc9449886650c96 0x6c3af878b14d2 0x302c633891e8f6b) (w 0x26a40f382fb144a 0x150c3da8579182a 0x22c400d45798036 0x14922bcc5790352)) (q (w 0x79c49447b58762 0x16062c088829207 0x69e0d383ad0ab5 0x6a0e5c1cb09f9) (w 0x13f62bc87b71206 0x17ec5c283dd198d 0x242c5e1852303ce 0x6c2bc87b70f76))) (q (q (w 0x228447b490b8996 0x13cc5bd82dd144a 0x23de29385b30036 0x79c29283ab1259) (w 0x147c59d88f70ab6 0x15e43db801b03ce 0xe9e0b583a691ef 0x1ef44858c1311ed)) (q (w 0x79c2a944fd89fa 0x824630855a91ef 0x29a60f3890b933a 0x13f42bc87b70036) (w 0x2ba463187ac89fb 0x247c5168b7b0496 0x13f40f385790f6e 0x2cc33444fd8036))))) (q (q (q (q (w 0x1a64316884a8167 0xc943d78bd1093e 0x1122381c06b0e06 0xefc3818b91094e) (w 0x12a43d9820b0ab6 0x7340e982b1066a 0x1d7c2fd82fb0662 0x15e43db801b09fa)) (q (w 0x6c17d8b788893 0x16442968c5c894f 0x15e43db84a70892 0x6c2224c01b09fa) (w 0x14e428644a780fa 0x17ec22c858f0f66 0x13f43d98bbf0b22 0x264222cc5790f6e))) (q (q (w 0x2054251450d9776 0x1284286827d0f5e 0x169428585ef18ea 0x12863c587b3064a) (w 0x128e2bc892f0f6d 0xdd41df8a1316a5 0x128c22e85e10ab2 0x2284193866b10d6)) (q (w 0x13f43d983250942 0x6c16e84490f16 0xc9a250c5790f6e 0x1eec45085550166) (w 0x12842bd85890bbe 0x116416e82ff0bf6 0x15e43db83250036 0x2ce224878b09fa)))) (q (q (q (w 0x6c059830316f1 0x113405583f48167 0x79c4ce44498816 0x15e43db8a250a06) (w 0x23dc00d44598036 0x2a042b9831e8943 0x1b942508a17096e 0x116400d80b309fa)) (q (w 0x2ce00d81e7161e 0x2ce0598c150035 0x1eb222cc1e705a9 0xebc1d588671566) (w 0x824013855b11ae 0x13f405981e7040e 0x6e00d85790f6e 0x2dba059c2ab0661))) (q (q (w 0x2fd2250c30105fa 0x2d7416544a38bda 0x278227ec2eb15da 0x14362f685590a2a) (w 0x145621284270cf1 0x211a2bcc6bd1365 0x91c48045e18686 0x3740e4801103e6)) (q (w 0x50406f832b0126 0x7ce29688b28393 0xc9c107821315c5 0xf0c31a42138652) (w 0xdb455742478782 0xf0e1dc83bb06db 0xeec257836d0961 0x16bc451436d8772))))))) (q (q (q (q (q (q (w 0x19e60a586ac8c6b 0x2cf441b8bfd0d19 0x1ab60f381b70372 0x1ab417f83031699) (w 0xb4c60546ad835e 0x93c13b84b915d2 0x6bc3f08c39169a 0x12e428f42d38d5a)) (q (w 0x4fa25cc1fb0402 0x26943328623080e 0x52c25c827704fa 0x1ab43fd80fd05a2) (w 0xc0439682f70f2a 0x52c39642d185a6 0xb444bf8270880f 0x6e4169820103f6))) (q (q (w 0x9c40db813684e3 0x2a44e1868c826f 0x6e448f81b7026e 0xb540ee8271106e) (w 0x3162168c27103ba 0x30e4457868d03ce 0x9c40d787e105a2 0x79c10381b7026e)) (q (w 0x7260e48326826f 0x4dc627898b05b5 0x4de0f3813719ca 0x1e32138cad715bd) (w 0xf0c1c142d1922e 0x12bc24883d500f2 0x107a169c49107aa 0xa1c3b944b9952a)))) (q (q (q (w 0x1d455446ad8f0a 0x169c54846e58eda 0x1d7e43b8cde8e07 0x99a3d9c21d1916) (w 0x99e45581dd05ee 0xbde20f889318d1 0xaa40ac42d018e 0x2244536484b890e)) (q (w 0x14bc101486798d2 0x64e16f81928407 0x1c3c3fe8a670e05 0x1f9413e8285050e) (w 0x224606887b885bf 0x224e1e78aab1239 0x1bc22b6c3850ad9 0x138458448a19476))) (q (q (w 0x96606a82589147 0x258a455c0a914fd 0xdee07880f506f6 0x2aa2457c519076d) (w 0x10247bc0d11132 0x16a41384041900a 0x9be137804e84e3 0x9a6134873f19ad)) (q (w 0x245e62a8b510e0d 0x18ca134c26915b1 0x18ce57d871702de 0x9a2497cb430fa9) (w 0x2524355426984de 0x99c11182fb0e82 0x252629f87dc84df 0xb3c5af8c031849))))) (q (q (q (q (w 0x2d7c61a8c0a92c7 0xcc416789630446 0x30ca137c26f04ce 0xa7c3558c35098e) (w 0x99e133822304de 0xb6a137c0a317a5 0x9bc0c481e512fa 0x256c2f6827704ea)) (q (w 0x14fc3f0418984ce 0x217c0f2c7dd1806 0x30c2133c4c3098a 0x6260c48267053e) (w 0x1b1c2b884470d85 0xa7c31b42678bda 0x124c3e5426f835e 0x6460c88276853f))) (q (q (w 0x1f1a167c1b91831 0x2f643e344478a7e 0x124c16787c50a7e 0x1e1c6708732859f) (w 0x25041d888e6898b 0x502151c2a30ae3 0x124c3d68705018a 0xa8e15182ce8c6f)) (q (w 0x1562167c53f0fa9 0x39460f46c7875e 0x27dc50f8bff0ab2 0x1efa3eec2a30bda) (w 0x17b40c848e78926 0x124c47041918532 0x294c249872291c3 0x10a447086230d1e)))) (q (q (q (w 0x1de2470ccc511e2 0x514470895b8926 0xc1c4738189053e 0x64405f8bfb0662) (w 0x154461041898532 0x1a42f689f70fba 0x110c0be8009068e 0x287c28480e5007e)) (q (w 0xa8c0c488c713ee 0xc1c39f8191033a 0xcc412b85ed0132 0xcdc14c86090532) (w 0x124c636403f8532 0xfc151826f00d3 0x3960bc8336807f 0x10ac0bcc0c7083d))) (q (q (w 0x57c270850c8313 0xd1c53083810792 0x233459141918682 0x16a401d405380a6) (w 0x26e201dc5ef0bda 0x292c441426f8ebe 0xf4c34e887f095e 0xa7e03c83ba8533)) (q (w 0xee01d8491007d 0x1a7201fc26904f1 0xf9420d426987a6 0x313c0fd8c1a8547) (w 0x329c193878c8683 0x110e0d08b888793 0x2cc2270c1130ced 0x444270450d9026)))))) (q (q (q (q (q (w 0x1a76181897489c3 0xfe2d4803f04e9 0x32c239fc48f14c5 0xfac2ba475f898e) (w 0x524370458f8b1e 0x24ea128c2510e3a 0x12a401547dd8b4e 0x3361a280cc8057)) (q (w 0xe6a470c29b1331 0x124c1fb439b8746 0x2160cf80848747 0xb4a16bc5ed05ad) (w 0x1144619417582ea 0x106601804085a7 0x295a14cc4910531 0xacc2c143f78e82))) (q (q (w 0x60e0c186308567 0x72a228c14b19b5 0xa3440a41cb897a 0x160e254884a897b) (w 0x14a0c8c3490321 0xcec04b4053809a 0x18c62d28a18812f 0x2132033c5b300cd)) (q (w 0x17b40c848158926 0x14e00180528323 0x23f2278c5ed09e1 0x13fc32c484b8b5e) (w 0x213621486c089ff 0x23f618182ff1869 0x882436c86d1225 0x2b0c1dc4095812a)))) (q (q (q (w 0x5c42564221900e 0xbec3a08214900f 0x1bc4510870e842b 0x258e0a487229277) (w 0x25f63fa853f0ff5 0x118c22b88790e35 0x10ac382497f88ba 0x31143834999893e)) (q (w 0x30c3b049a598fe 0x5a436749b38e0a 0x27de18281ea9387 0x284e638899f18e5) (w 0x225250cc1e10aa5 0x1ab43ac48958186 0x168e20985a28d5b 0x287e11b820113e5))) (q (q (w 0x2672510c28714d9 0x28962ac855b0a2e 0x1e1a357c17f0d5d 0x233e467871b05e6) (w 0x832516c591160d 0x2cbc13549ed93da 0x7a44f64a4b90fa 0x316c0dc80d31696)) (q (w 0x183c4a34a53969e 0x251e4c683850236 0x295e28e875f0a49 0x29aa413c387104d) (w 0x17b414d88e10f62 0xb9410e87fe94d7 0x26a53fc2cb059a 0xec00d40398072))))) (q (q (q (q (w 0x2cac41d40238046 0x161c227409b828a 0x1694577444f8b1a 0x2bd40fb85f88b0f) (w 0xca419381c70bba 0x11c0f6818283ef 0x90a023c2c9058e 0x26c43e424386c6)) (q (w 0xb261ca885c8137 0xd8e20183df0c65 0xe0c0fa89d7155d 0x259a201c4911796) (w 0x17e62418ad11302 0x317a29ac53518f9 0x11b466e4633933a 0x259e5b48c5e90bb))) (q (q (w 0x220a42ec31b10b9 0x67c15889ad0072 0x11fc23d8483033a 0xb6445582d48073) (w 0x120c394888288f7 0x26062c489909157 0x196c634874d1289 0x1d3631386030c4a)) (q (w 0x264638282850f19 0x2a063ad81550dbd 0x2a463c681550dcd 0x1c620dac1b5007d) (w 0x2444259821d10be 0xec38e485f8ac2 0x244614682950e32 0x6f615485af0379)))) (q (q (q (w 0x2aae2aa8bb50a3d 0xc9c24e82430935 0x1874332868f0652 0x90e17186250c46) (w 0x297a557c9e70045 0x244437b47098e12 0x25be2ae896e9223 0x22e2101c3470405)) (q (w 0x20a44c08c9b049e 0x12dc0574237846e 0x2a640ff834c9173 0x297e0358ace9303) (w 0x309a1b3c3670809 0x248416544058a32 0x134084873a9243 0x2b3e41e8ae89587))) (q (q (w 0x2b0e03e8ac316fd 0x2b0c1f8807b0e75 0x275c4af4ac380fa 0x1cec1f88b7e93af) (w 0x257a568c07d00f6 0x251c4b289ad16aa 0x1e440a2873d1246 0x13f43cd4965905a)) (q (w 0x244c21187990056 0xe2c57644fd8936 0x1e3c42a894712be 0x1b3434787f309fa) (w 0x338431286230cb6 0xe14416845d12ca 0x44404e80a30ee6 0x3f4026873b07e2)))))))) (q (q (q (q (q (q (q (w 0x1ac561871d15a2 0x124c265807d0f22 0xfc445c8b7e8717 0x16ac25b89270e76) (w 0x1e2c03e838b0f26 0x8de50f82368717 0x1bba0eac1d506f9 0x315a1bec79502aa)) (q (w 0x13f63c886e1074e 0x55436c86eb074d 0x1e3227ec4fd02a2 0x4f403580fd17ee) (w 0x1e2e06887911552 0x206658d88190699 0xfac5f884731059 0x1cea1f5c34317ee))) (q (q (w 0x3ca42ac03b197a 0x10a420d44098812 0x251e0028bee924f 0x102211dc5ad0475) (w 0x8ec1394409881e 0x124c4ed423b84f2 0x14e029845692cb 0x276e05380a316fd)) (q (w 0x1e463c8814b0e51 0x248c39e817504a1 0x2b4601d8ac38f22 0x1272531c49114c5) (w 0x23da56bc5dd0a8e 0x144a56fc34f00d6 0x6fa275c4eb03a6 0x6fe01081cf00ce)))) (q (q (q (w 0x1a1c33f866d0da5 0x2b8e06a89468da7 0xa0601d82810e31 0x22cc2908c770e35) (w 0x1c722eac5270baa 0x1c6c46782e90502 0xa062e887150e4e 0x19f40f381bb0d2d)) (q (w 0x13ec483467d8926 0x1a7c65581870862 0x17542ec41878afa 0x1b1435f86070d9a) (w 0x1514434885e8863 0x14fc395857d09e6 0x1756214872089f7 0xa0421884fb0b6d))) (q (q (w 0x19f438d81870baa 0xf9422b8b0301fa 0x21643958493105a 0x15f438f87270a7e) (w 0x12cc549418788ba 0x1b5c41683e50ac2 0x17442a185bb0d7a 0x1754398857d0aba)) (q (w 0x174422e8ba1030e 0x1cc20c3c7250e62 0x61c1aa87250baa 0x29120c3c7310e4a) (w 0x15841f28a110236 0x15745278a930966 0x1b5c218c7230503 0x16dc2a285d70d96))))) (q (q (q (q (w 0x15f42e885430e52 0x10c6394843089f7 0x17dc27d86bd0dae 0x15f40c385d10a86) (w 0x29c438d44fb8e62 0xfb435b867d0cda 0x1c7410b87230502 0x102c256814502ee)) (q (w 0x1ca408d85d10a86 0x1c8a140c3d50db6 0x1ca408d82811422 0x1bdc29f872b0922) (w 0x15f42118721085a 0xa0627d8731030e 0x1c8c4c6835712bd 0x124439482810956))) (q (q (w 0x61c211853f0e56 0x33d437b428189f6 0xa1c50144fb9222 0x1af427d81770e3a) (w 0x158635b86d70ca6 0x10c62be85d10861 0x12b425782bd09f5 0x10c436b85610d7a)) (q (w 0x10c63908729043a 0x1c642d789ff0e45 0x150c248871b0862 0x147a218c53f0e56) (w 0x2c0c33e44fb999e 0x1cac218872310b2 0xa0422e853f0922 0x302a0c3c731030e)))) (q (q (q (w 0x822140c1e705a6 0xaf425642d38762 0x153c32042bd895e 0x30d450044318a92) (w 0x76416645619876 0x17de11385be8bab 0x50409e806f01b5 0x19060f381ba80df)) (q (w 0x25dc4748997076d 0x63c02680550976 0x332459e82d90376 0x247c0f389a918ce) (w 0xa3444e40558502 0x1ff225dc0c317c2 0x255a33ec8f30852 0x1a5e249838512ca))) (q (q (w 0x17ba34fccf30389 0xabc22946bf89c6 0xf742e444538bda 0xf762f681e7170a) (w 0x148a36dc99d0ab5 0x21dc67046bf8d7e 0x22444dc46f799be 0xb2c3b6865f0c0a)) (q (w 0x82410581d90372 0x1c5607f82eb028a 0x181438dc9e70f71 0x8240ec82cb0cbe) (w 0x1e0c3ff82eb01fe 0x3012393c72f028a 0x17b42d485f30a32 0xc9c112827d04ee)))))) (q (q (q (q (q (w 0x6bc3cb867712ea 0x1c9c3b6803b036e 0x181433289b9017e 0x208c0f481e10fee) (w 0x764165853f0cbe 0x5143f282090416 0x1c543f880ff05d6 0x1c563c187ff0e5e)) (q (w 0x1f5c05583cd1511 0x20b434b8493070a 0x1f9422e87c908c6 0x1c3a1e6c72f0ffe) (w 0x5dc0c180810062 0x7bc02185470a92 0x312c09285dd0fae 0x1ffc0a287e3079a))) (q (q (w 0x191435240318e5e 0x10c02e81db0a56 0x10e09285dd03de 0x19dc018805d879a) (w 0x187403c807b0de2 0x1a3c314860d0d9a 0x7643118207004e 0x3fc312865b0596)) (q (w 0x1db410d8ce105d6 0x1cbc03586f70076 0x172018c1450ffe 0x1ec3788677042e) (w 0xc43cb832900f2 0xb2c0ec8207004e 0x187432d86cd0cca 0x1ac67086250c46)))) (q (q (q (w 0xbac0a280ff0e2a 0x9e3ff87830e5e 0xc630e86cd0085 0x1f2202ec42d02f1) (w 0x30c07e8141194a 0x19da040c7e50ce2 0x1a720bcc109021a 0xe143e441db85fe)) (q (w 0x13820f7c91f1736 0x7be3e481ef0c82 0x1fc410dc53f0fed 0x241421985d2879b) (w 0x1ff438781710fae 0x1db46408ced066a 0x1e5c397803b0662 0xb2c16e82e505d6))) (q (q (w 0x188c32d88130d1e 0x10ce3f286250c4e 0x138624881770579 0x1ee2295c171004d) (w 0x1f9427a84e11276 0x1f9430787c88a8f 0x174e035813e8a93 0xf0e24883c30961)) (q (w 0x1f942a385d30a92 0x18142e882c30a56 0x14ac3aa82cb0cbe 0x1f222a3c5d10586) (w 0x1e5c10b86f117e6 0x1fdc1e9836c8a93 0xdb624887e50a92 0x5403680c11201))))) (q (q (q (q (w 0x4fc09e828f041e 0x5ac0b7870f0de2 0x1f8c3d3874f004e 0x174c1b640158586) (w 0x199419381c7002a 0xb2c32f88230c0a 0x151c3cb8af705ca 0x18b438d40158ba2)) (q (w 0x2b5a060c49d0d32 0x197c411886b0d96 0xf14450428f8596 0xb74175872f0182) (w 0x1db400a87d7051e 0x5e435040c18076 0x118c39787c90926 0x543eb80c108ba))) (q (q (w 0x338c15f40c19082 0x6840cd8cb91386 0x1fdc01d85d30866 0x216c15f428f8182) (w 0x68465c89c303fa 0x10cc38d41fd8076 0x82c10481b303fa 0x1fdc01d876d051e)) (q (w 0x18142e940c18182 0xb2c18e865f1282 0x9c175833512f6 0x174416180c10e5e) (w 0x66c0fd85528183 0x9c19a897b063a 0x66c50c41fd8076 0x1c3a1b6c03b051f)))) (q (q (q (w 0xcc4429827d112a 0x1c3a2a3c03b0eda 0x73419b8169150e 0x6a42a3830712ea) (w 0xdb421985d30416 0x1db42e882c303fa 0x5e2060c0c10076 0x1f945fb8925005e)) (q (w 0x1cbc1df8a5a805f 0x82c3e4802f1792 0x197c302886b0ba6 0x3043cb82e50596) (w 0x1272017c0150fae 0x7441df89751626 0x8240f08b931942 0x21ac30285d30416))) (q (q (w 0x5e618d87d68183 0x1ffc165865f0182 0x2b7415b40c1805e 0xb743f281d19942) (w 0xbe01787ff0182 0x3061ba83f70ab1 0x1fc20fec2950ff9 0xbc1e643f78a7e)) (q (w 0x151e2988aaa8867 0x1e0a2a4c7b50411 0x560ec81e7002a 0x17ba306c2490c69) (w 0x1ac372462999d2 0x132c2d3867c8c83 0x24c453687828c8b 0xa1c338cce900ea))))))) (q (q (q (q (q (q (w 0x1a5e0b48b2a8cfb 0x2ccc1dd84e707ed 0x33a41e286f100f2 0x6e403343f7877e) (w 0x137c1dd41b7836e 0x33a432044df8416 0x137e26f855a8d3b 0xf1a350c6bf040d)) (q (w 0xd841fb838f07fa 0x107c20e849f1226 0x189c31186830d1e 0x33a403a87e30f4e) (w 0x24943e443c791e6 0x504035820b09ce 0x1ff43b680d1078e 0x169c2d7864511e6))) (q (q (w 0xf1e2658ce900ea 0xfde3f28bf70f91 0x1b6a322c3c70c51 0x16c2202c4050756) (w 0x1f245528343156e 0x76421980ff0e5e 0x1e0c1fb84050a4a 0x33a403a87e514d2)) (q (w 0x14fc3fb8191123e 0x101631486450fe2 0x16a465e80670ff9 0x191431484050867) (w 0x33a4219440599d2 0xbc0ec890a8867 0x1d42198a690f06 0x247c20280fd19d2)))) (q (q (q (w 0x18a43f8853f0fee 0x2d121e3c629078e 0x293c3e4440586ae 0x2602219c3c70fae) (w 0x17bc4a887c90fca 0x33a43f2852b0f92 0x10ce21983c70fae 0x265c07e80150419)) (q (w 0x1d43f2892517ee 0x14ae1e387d719d2 0x6e422d89db1559 0x1a7407e86770b5e) (w 0x188c29585d300f6 0x1bc410b8a710cca 0xe145f98a931082 0x1e0c3dc83c70fae))) (q (q (w 0x1d421987970ffe 0x10ce3e487f719d2 0x128c33b88a30ad9 0x17bc3e48841070a) (w 0x1f5c67487e50866 0x138c4584433878e 0x128e67485ef1736 0x19dc59e8b3b03b5)) (q (w 0x79c42084a30712 0x188c34e44a38866 0x138c33e88330cca 0x1ee441785ef0ffa) (w 0x1e5c14087ff19d2 0x1db421984a300aa 0x15621981e7110e 0x10ce67480751455))))) (q (q (q (q (w 0x10cc57e86a112e9 0x1e5c33e86650c46 0x30540ed8cc90ffe 0x277459d87fd0eda) (w 0x1ee467481e7105e 0x6a464441db80aa 0x10cc320820c8867 0x199432586230f72)) (q (w 0x20bc3fe8287064e 0x1e5c16e80750eda 0x3f41fb443399d2 0x15421981d9005e) (w 0x76c3c18ce900ea 0xc9c33286230c82 0x1d441787fd050e 0x1e5c16e87b919d2))) (q (q (w 0xbe67489dd0eda 0xc1c4ba850318bd 0xbc1e387d7152e 0x10fc4ba43f780aa) (w 0xfdc02a81db063a 0xc24013897a8867 0x10cc0f086a0887f 0x33a401783f7087e)) (q (w 0x147a017c1db00aa 0x1b921fbc55509b2 0xb7c19386650c46 0x1ac3b683f70a5e) (w 0x1d410382090372 0x1ffc17587b919d2 0xcd43cb872f0f06 0x76c3f281d1004e)))) (q (q (q (w 0x21c216fc02f00aa 0x1f241cb895f0082 0x9c16f801501fa 0x1d43f281d10ffe) (w 0xf1c3eb805519d2 0x2bea00ac02f03b6 0x151a16fc04110e2 0xf84024839783c2)) (q (w 0x12bc2568347082a 0x33a43f282df14a2 0xbc1e387d700aa 0x20240404049802a) (w 0x277414a876d064e 0x1ffc172882f0ffa 0x1240b8879703a2 0xbc00a83a70e1e))) (q (q (w 0x1f9402a81db0f06 0xf1c3eb8ce900ea 0xbe0bb8cca802b 0xed2024c1291631) (w 0x1f44ce851916d2 0x33a426f8c5f0ab2 0xf1c3eb83d304ba 0x543f8853f0fee)) (q (w 0x26b42bc870e80ab 0xf1c3eb87e50846 0x1543b6803b0f2e 0x86c1e3817880eb) (w 0x1db2040c0150fe2 0x4a6674805515b2 0x27d20bcc0150799 0x238a0edc01519d2)))))) (q (q (q (q (q (w 0x149c39782f30736 0x15e4387855902d6 0xec3cb86cb00ea 0x2043ff80550eda) (w 0x1f5c25781790846 0x4a43fe8ce9078e 0x133c062841e80eb 0x19c433488130b7a)) (q (w 0x76c4d6870f052a 0x1ff403a867f0f72 0xf1c3eb87e50252 0xec3cb80150fe2) (w 0x2043ff80550eda 0x1fc410d80410846 0xf4c0bc4075802a 0x1d61e387d700ea))) (q (q (w 0xb9439780490f05 0xec3cb82dd05e6 0x2043ff80550eda 0x1f5c03a81c512a6) (w 0x2adc0fe4049878e 0x1f941d3847d0e1e 0x2043ff87970ce2 0x1543b6803b0d76)) (q (w 0x1f5c03a895319d2 0x7bc45a4129878e 0x15642988129004e 0x20402a876d0076) (w 0x1f5c03a81c507a6 0x1b342724027878e 0x117402480270cce 0xf1c3eb83d312a6)))) (q (q (q (w 0x86c03a80810ffe 0x221a00ac0150fe2 0x276c39d402783ce 0xec31a888703d2) (w 0x2152024c03b0f1a 0x1260248003000a 0x2a40568b7f0f19 0x2152024c03b0092)) (q (w 0x1260dc8049009e 0xfa027c3e51341 0x20745b040558372 0x1d610e86530c0e) (w 0x325465783910df1 0x4a617d8c148103 0x5e638680c70ed5 0x520edc64b0c21))) (q (q (w 0xf4c34f41ef942e 0xf4c1dc41fd8922 0xb7e3a6813c8437 0x5217dc6c90029) (w 0x100c379439193a6 0x5340a487110fb2 0x1cc43f48145028e 0xee608887ca8737)) (q (w 0x81c0d4897304c9 0x1a6c31383b90c06 0x82403d807d139e 0xee45e943c78ede) (w 0x82403d807d0d36 0x3443dd43c7878e 0x53c0788710879b 0x194430289cf028a))))) (q (q (q (q (w 0x2d2c04f83cd04ca 0x1bcc5c382db0432 0xee40e781a900f2 0x32cc104807d0d36) (w 0x27e10381af0ede 0xc041cd83cd078d 0x2bf41168c0d0ede 0x27c1dc8b3d05b6)) (q (w 0x32cc03e819681e3 0x2bf416c8c0d1282 0x3c44c580f1013e 0x3c64ae8014813f) (w 0x1e440a2848f08d5 0x1e32116c92304a2 0x23f45bc42d98926 0x54c040439b986a))) (q (q (w 0x12540a28c7f10fa 0x1bb40aa87928103 0x5540a886d88773 0x25541b9897082ab) (w 0x8bc40886870d8a 0x61c396422f802a 0x27f42c98c7a830f 0x87413f804686e7)) (q (w 0xa9431d41c7838e 0xf3625b844e878f 0x521fbc5ad0029 0x89c00a44038b4a) (w 0x8ae1158014844f 0x52219c58d0029 0x15d400a443f8b22 0x11ae25b8014889f)))) (q (q (q (w 0x52251c83d0029 0x15bc00a44b78ad6 0x147e2c4801489cb 0xfe21f7c3ef0029) (w 0xfc400a43f98aba 0x14ae2d5801487e3 0x522b5c55d0b61 0x8c400a42338466)) (q (w 0x15b62ae891e8463 0x522b7c55d11fd 0x27cc00a45758c72 0x16264c480148af3) (w 0x522c6c9fb0029 0x157451845919416 0x169650380148b27 0x522d5c55d1499))) (q (q (w 0x29e400a45ad8d86 0x16c655980148b5f 0x522e9c55d149d 0x15745654611961a) (w 0x18e62ae8a928c53 0x5231dc55d14b9 0x2ddc00a46419296 0x19c62ae8c288c8b)) (q (w 0x5233bc8370029 0x15745be467d9732 0x1a862ae8ad48d3b 0x52352ca8d0029) (w 0x2a0c00a46bf990e 0x1b2664780148d87 0x5236cc8290029 0xe6400a45bf8b7e))))))))) (q (q (q (q (q (q (q (q (w 0x1b9657580148733 0x8e2376c9f90029 0x15cc00a42398aba 0x16862ae85a08ae7) (w 0x2eb2378cc7b0029 0x15742a646f78aba 0xe8e2ae83a28a9b 0x52057c0af0029)) (q (w 0x2a2c00a41eb83d6 0x1c3e60780148df3 0x5238ac55d14b1 0x27bc00a471b97b6) (w 0x1cbe46080148e4f 0x5239dc8b70029 0xb5c00a474d9176 0x18c6318801485af))) (q (q (w 0x523a7ca390029 0x1574138426784ce 0x1d562ae8a4684e3 0x522c7c58f0029) (w 0x1574221476d915a 0x1e0e55880148887 0x523c8ca1f0029 0x28b400a479393ee)) (q (w 0x1e9e2ae8a7e8f2f 0x522fbc5f70029 0x206400a47b99172 0xe2e1c580148f77) (w 0x2b8a3e4c55d128d 0x8dc00a455d8aba 0x1f5e5678014846f 0x521f5c3eb0029)))) (q (q (q (w 0x161c00a47e3951e 0xdce1b980148b0f 0x7d200ac3cd0029 0x124425643cd93ae) (w 0x20944a4834c8fcb 0x1a623f8ca570702 0x166a3fbc49b1212 0x6942f485e70a72)) (q (w 0x1efc21487ca8a73 0x1ff64c285aa8b37 0x17623ffca630dbd 0xb262be86610592) (w 0x1c64330c30f1475 0x58c0ad875b0dbe 0x51c38c415b82ca 0x56c3b1848302c7))) (q (q (w 0x1ffc3b1415b8df6 0x5963b3814d0292 0x55c3b147ff82b6 0x1ffc38c84831023) (w 0x20766578b3e9033 0x301c3ad830f0666 0x1c6424188190dbe 0x56e0a2815b0ffe)) (q (w 0x298c60386610eb5 0x59438c46618ece 0x58c37d41658cc2 0x17e42f3416382ca) (w 0x1d6c2488717061e 0x58c0a981510ec6 0x5143b381650df6 0x3b41d0416382b6))))) (q (q (q (q (w 0x1f941998491135a 0x55c18786fb0ec6 0x5143b38a81029e 0x56e0b186df02b6) (w 0x1b7c0ad81490e31 0x5343b1415b82c6 0x1b7c24881f482c7 0x5340a486fb0ec6)) (q (w 0x59638c8767028e 0x1b7a0b1c1630e31 0x5140b181490706 0x39436f41f58e32) (w 0x3960b187190292 0x3a407680ef19e1 0x7d44d683a501ca 0x51c0a486fb0dbe))) (q (q (w 0x5143b3816502c6 0x10641bd40e58e32 0x52c3ad40ef868e 0x1d6a072c71901ca) (w 0x2dd459a4163980e 0x10bc603875b065e 0x5963b3814501ca 0x28c0fac0250e6d)) (q (w 0x10bc603404d809a 0x33c409c43838eb6 0x5143b382b1166a 0x3a607680e901ca) (w 0x1d9c046c3db0119 0x1d6c6038347028a 0xe864d68c06868f 0xd1e3ad8767068e)))) (q (q (q (w 0x1d6c1a380630741 0x3a21a3c0e50ece 0x3941a38b3f00c2 0x2cfc1c140e982ca) (w 0x594072876700c2 0x42c0fa8082868f 0x4e4051824f062e 0xd8c23e88ed0266)) (q (w 0x3940ad81450ece 0x3841a38321180e 0x134098413382ca 0x5141588b350106) (w 0x301a026c0e101ca 0x514041c767011a 0xd1c026875b0266 0xd1c041404d82ca))) (q (q (w 0x51402680f30176 0x2eca026c0e501d2 0x1343ad82b1166a 0x58a026c0e502ca) (w 0x10bc0724083966a 0x20c072408d8ece 0xd6046804d006a 0x301c3ad80e7065d)) (q (w 0x13401a8145011a 0x135c40e80f48107 0x20c0468c070eb6 0xcba041c14501ca) (w 0x1d6c041814501d6 0x1340468035180e 0xccc5958b34806b 0x20e0728145009b)))))) (q (q (q (q (q (w 0x1940ab86730ec5 0x20c59f830b0272 0x1b7c07281450ece 0x19601a8a81006a) (w 0x2cfa041c0351501 0x204436f408d9386 0xd4072876716ca 0x120401740bb80ca)) (q (w 0x19404180bb1022 0xd436f80e50ece 0x4b4046833280cb 0x1d8c54081450fca) (w 0x19401a86df02ae 0x3b4026408381ca 0xd40a28a810106 0x2bfa01ac0e500ca))) (q (q (w 0x1d6c59786cf1656 0x3940a28491180e 0x53c36f4035806a 0x12b42588afb07be) (w 0x1bec07281450ece 0x11ac133404d806a 0x135c248804c80cb 0x1340a98762809b)) (q (w 0x146a01ac0350df6 0x1d9c24884d702de 0x20e2378760809b 0x3f40358bf70ec1) (w 0x188c5b1813d101e 0x1dac10b8b810cca 0x201c4a9875b01f2 0x13436f80350ece)))) (q (q (q (w 0x13604184d70922 0x1daa041cb670fc9 0x1762046c7690a7e 0x20a05dc6670d9a) (w 0x12440b88a3f15a6 0xaf464e808281c3 0x12443b3804d02d6 0x3962358280809b)) (q (w 0x1e143bd86ad1099 0x68c5d888a481cf 0x3ae2958a8481d3 0x16940d1891d196d) (w 0x170401540ed8a76 0x253c29d80f38aaa 0xa6439e40e981d2 0x286c00d40f5828a))) (q (q (w 0x97422a80fd128a 0x164c20680f50926 0x1bdc0d188a5129e 0x14ec1ba831305ba) (w 0x3e607680e90ce2 0xf4c2bd82a1111d 0x1ab41f9894f01ea 0x97407c87850ee6)) (q (w 0xc0c16e86f70346 0x3a43388cb70626 0xc4c33840e981da 0x514442873c81db) (w 0x3b60768cb707a6 0x3d60d083030d39 0x221424883130e79 0x14ec06040f9828a))))) (q (q (q (q (w 0x3ac2f740c181f2 0x20ea060c0ed0182 0x514442853b15ce 0x32445f843a81d7) (w 0x3040758491028a 0x5dc51940c18346 0x6842f48bd5057e 0x2214254853b0336)) (q (w 0x75c074825d061a 0x3ae0ee85528193 0x3cc2ac8a9b0055 0x3b629d81a3168e) (w 0x1dea079c53b10b5 0x178c22e8581093a 0x204c43585b90af6 0x1dcc19386690cd6))) (q (q (w 0x155427987850d5a 0x4b650485b881f3 0x15540fd849109b9 0x14ec07680f30ce2) (w 0x1e3428687be8267 0x31c44a2865d0f96 0x13cc07c81330036 0xb7465b8555077e)) (q (w 0x3b4079867101ea 0x3a429d81a304ba 0x3b606481d70182 0xaa079c2870259) (w 0x1e32020c7910082 0x30407487cb01e6 0x14ec2aa84f30192 0x32dc402802a81eb)))) (q (q (q (w 0x3b40d180f50f22 0x204c598878c8057 0x117424e86930f96 0x13cc1df80c10192) (w 0x178c2ac801b0aaa 0xac2bd80e90a76 0x10407487bf04ba 0x68c45e402b81da)) (q (w 0x3b4015853b0b22 0xf644a68a848057 0x3b433e81a31106 0xb742f485e5082e) (w 0x105c245853b0056 0xac16e85e90bca 0xae29d80e903ae 0x1f4a020c5290bb9))) (q (q (w 0x292c41d40c19006 0xaac158800c8193 0x53439440e986f6 0x55c00740ed8fa2) (w 0xc3c5b5400f8e8e 0x51451a80ec81eb 0x1c8c0a3870481db 0x245a07cc9a508da)) (q (w 0x3d607c848301ea 0x21ac3df88390dcd 0x9440a2888481f3 0x23241558c6c825b) (w 0x51401c846d06ee 0x1294096825101ea 0x524375403984d6 0xba096c8ab1106))))))) (q (q (q (q (q (q (w 0x94409683450072 0x3d4135849108fe 0x11b43e18a628073 0x1efa096c03901ea) (w 0x31e2099c723029a 0xcd44428b2b0612 0x5145728145029a 0xe407a812d0e7a)) (q (w 0x42408687368073 0x4365ef85c681eb 0x4b62cb830918a5 0x1efa0a3c2e107fd) (w 0x15ba0adc86b0936 0x1e6a0b1c3430a0a 0x225a0b2c8cf12c2 0x23943e141d788da))) (q (q (w 0x150c0fac3490986 0xa6413487e08533 0x9a40eb87c284d3 0x792076c0ed03af) (w 0x3fc4a242698a56 0x17ec48986990c0e 0x9a40f285a70fd2 0xc3c3b3872901da)) (q (w 0x68c0cf81a50076 0x179416e81d70fa2 0x225c22e84c70992 0x11e43e140ed8efa) (w 0x68c0d280ed062a 0x225c26384c90bca 0x79643686b881db 0x131c2618c3301d9)))) (q (q (q (w 0x14ac31c87c281db 0xd2c1a284c30fe2 0x3b460181a5033e 0x9a63258b6081db) (w 0x19a14cc4790629 0x8d446a430d997a 0x3b607681a50eda 0x8d614384290931)) (q (w 0x6943a08299112d 0x7d214cc7c30346 0x30ca14cc2991806 0xa6614c84c70986) (w 0x1ca461680ff0d51 0x1d0410e82dd061e 0xec3b380d101da 0x17ec14c82150efa))) (q (q (w 0x7d40cf81a50346 0x75c3e840ed9806 0xe8c1fc40ed81da 0x32f406b419f8aea) (w 0x63c27b41a3814e 0x68e05381a301aa 0x2b8406b80250415 0x2d2c2df4025814e)) (q (w 0xfdc01280d5031e 0x9605381a307f2 0xf407d826d0415 0x2c7c001807307c6) (w 0x29c1fa840f0686 0x3ee012800900f6 0x96c095812700b1 0x144449f800b044e))))) (q (q (q (q (w 0x23ac0bf83e30c12 0x1cc07683430076 0xedc07d80e30b96 0xfd4206840f163e) (w 0x1ec05383f907ee 0xe2401284910012 0x14402b4059804a 0x9402c8b09004a)) (q (w 0x1442498b1c80a3 0x1ac4e34025804a 0xd3c1f28b570842 0x3b42268023070e) (w 0xdc402f883a80a3 0x2b44413846f06d6 0x124c01d8051028a 0xe1c249805301da))) (q (q (w 0x29c05f8493033e 0x1ec2664051804a 0x1441fa834306ba 0x14601280a7005a) (w 0x6541fc83f70e35 0xb40288199032e 0x2d6407680a7004a 0xb4028818b031e)) (q (w 0x17ba012c0a7004a 0x2eac06c402d8ad6 0x2002012c025014e 0x233c3b940519802) (w 0x100c11b405382ca 0x1660a986fc80af 0x149202fc1530e09 0x2dba071c18b031e)))) (q (q (q (w 0x14207dc0ed1386 0x1462dc85bd0afa 0x2202093c0ed0699 0x3b443f412b81da) (w 0x67e07688a482cb 0x77a08dc0ed0235 0x3b41ec41a381da 0x75e076896a834b)) (q (w 0x320efc0ed1359 0x3b4005400d81da 0x1e07680068017 0x121a0fac0ed156d) (w 0x3b442b421581da 0x9b60768472846f 0x18a214cc0ed14cd 0x3b4242431381da))) (q (q (w 0xc5e0768a88862b 0x1aaa197c0ed16ad 0x3b4320434581da 0xd260768938868f) (w 0x2ef21a5c0ed13a1 0x3b4307434d81da 0xdae076891c86c7 0x30921b8c0ed16dd)) (q (w 0x3b4537437581da 0xe0e076881686f7 0x25b21d0c0ed1439 0x3b453e43a381da) (w 0xf660768aa4874b 0x57a1edc0ed1185 0x3b44af415f81da 0xf8e0768afa87bf)))))) (q (q (q (q (q (w 0x21a1f9c0ed14e9 0x3b42e3408781da 0xfe6076871a87eb 0x320215bc0ed056d) (w 0x3b425043ff81da 0xe9e07683a6881b 0x5d2207c0ed0e99 0x3b459c417581da)) (q (w 0xf2e07683ca882f 0x160a210c0ed1125 0x3b461d442f81da 0x1136076873e8877) (w 0x1c22110c0ed0441 0x3b429a445581da 0xdfe076837e88e7 0x2fda101c0ed0405))) (q (q (w 0x3b41e1447d81da 0x11fe07687ba8787 0x18fa240c0ed0ac1 0x3b415e448581da) (w 0x121e07684e0857b 0xfaa229c0ed08a5 0x3b44c043eb81da 0xf3607683cc8917)) (q (w 0xdca1c9c0ed0725 0x3b40e8437381da 0xbe076802e83a3 0x20a077c0ed01dd) (w 0x3b4070408381da 0x3a607680e881c3 0x822076c0ed0219 0x7aa086cc3f19ce)))) (q (q (q (w 0x20244dc44a19082 0x12960a580d10cf2 0xe3c06e836701bd 0x130e271820686cf) (w 0x3332263c4d913d9 0x13363ce84c981a2 0x137619d833d1601 0x159c35a86850991)) (q (w 0x132619d833d043a 0x28a4270c2c51405 0xc9a27bc2851926 0x1e840ac89e7058a) (w 0x1294501871f074e 0xb163c484f70e02 0x3ea282c4930f3d 0x2c5207dc697165e))) (q (q (w 0x17b42818b3b1856 0x10362068c148a07 0x742286c8f70f39 0x3ca28dc6b905ba) (w 0x13cc16e8315026a 0x14b42aa81d115ba 0xcec19e8934826b 0xa1c38187a88a53)) (q (w 0x18b432982c504fa 0x34441a86870cda 0xb163c485050f3a 0x11fe2358a6108fd) (w 0x11fc264c4c90f39 0x2cec206447f858a 0x103623f877503ce 0xce4496806b0a19))))) (q (q (q (q (w 0x272c3ce447f8676 0x1dd407f82c50846 0x103438f814b08fe 0x13320a5c3390f12) (w 0x13240f742c58d0a 0x11fe1ba8c14881b 0x52c206877518ce 0x26c424f414b8a0a)) (q (w 0x106c33f868f0d7a 0x103619d83390852 0x1ac07e847d0f3d 0xcec19c88f7027a) (w 0xfac1b544cd81a2 0x124c1c28bc90be6 0x1e8229ac8330f3e 0x1e4371815703fa))) (q (q (w 0x6a426681450a6a 0x1a1c31686531912 0x1e740a580d1199a 0x31a4068879c899b) (w 0x14d629486b70ca6 0x52c36d453b899a 0x97429d877503ce 0x1dd41d48b9a8a77)) (q (w 0x52c266856d0a6a 0x15b453445358a76 0x149407e85d48ac3 0xc5e1c283170adf) (w 0x1adc30383cf0f3e 0x15843ba821d0a52 0x13342b6853b0a6a 0x1432266c14b04ba)))) (q (q (q (w 0x1ac03c8c5f0136 0xce4496899d0aa6 0x79c0a5825d0676 0x173426484028a1b) (w 0x14ee12e899c8a6b 0x7841d184c90b0d 0x9f40a585350a76 0xa642868775099a)) (q (w 0x2a742f689e08993 0x154c28c875f0a12 0x2ee42ac855b03ea 0x15865dc84c88a77) (w 0x246c288836f0f3d 0x32842ad833702d2 0x15843d482870f12 0x1434266827d0296))) (q (q (w 0x149c43a87aa86df 0x15861b888d90612 0x158448d84210f3d 0xcdc0a281690e3e) (w 0x2f6414387890662 0x133413e814b0f52 0x1e841df850d0eea 0x142c264456187a6)) (q (w 0xdbc2b082990a6a 0x14343ba84cd04fa 0x1e84454879c86df 0x1c0419c83bf07a6) (w 0x14ec54c879e8993 0x1ea43c481f50992 0xdbc380828d050a 0x2c9c266814b04ba)))))))) (q (q (q (q (q (q (q (w 0xcec19c89268297 0x1e9429f87a286df 0x10ec28944c98296 0xe643648b8b1676) (w 0x11ac29580e503ce 0xe661f8879e81cb 0x1ee41cc8b7f0f3d 0x11ac0148bc50cc6)) (q (w 0x1ad429484c90a56 0x2ba4088879e8733 0x132407285670432 0xcec19e86b504ba) (w 0x52e1cc87750296 0x6ec0a58cb30cc5 0x13241cc877503ce 0xa54380414b858a))) (q (q (w 0x1d742498574858b 0x14c42b443998296 0x14945af8c348993 0x18442d644cd8992) (w 0x144e10a872e8a1b 0x2d3a1ccc3990f3d 0x10ac3d487010552 0x333420d836f017e)) (q (w 0x1d7419d83390f3a 0xb8c66145298296 0x1e741b787a88a63 0xdbe0a5875d0b52) (w 0xdbc29ac5050bdd 0x43c206436f8f42 0x16a43ce87a9036e 0x159c10c85050bde)))) (q (q (q (w 0xcf41b786810d62 0xec3c481590676 0x14fc3d283990f42 0x43e0a5875d0f46) (w 0x19c20680d50589 0x5642d4879d0f52 0x52c3ae803b0f12 0x1e8c29f87a50f42)) (q (w 0x43e28285ef021e 0x9409e80fd16fd 0x1a1429442c5817e 0xcf410c85670d6a) (w 0x43c3d083990676 0x187c3438528867b 0x56419e8635017e 0x6e43d0803b0f12))) (q (q (w 0x43e087814b0eba 0x1e8c29f831b0f49 0xbcc38f431b821e 0x1c0422e83a70bb6) (w 0x106c211842d12a6 0x1ad436b86850d96 0xc6c3d5857d09ba 0x14fc3d284910f3a)) (q (w 0xec3c4833b0672 0x1ea4087814b0eba 0x1d72179c7a30732 0x1244179814b13ba) (w 0x16a429a410f821e 0x43e0a5875d021e 0x9c20a5c2fd0451 0xc9a114c507054e))))) (q (q (q (q (w 0x1e02138c13d1012 0x15fc0e542f3826e 0x49a0e5c5bd0b76 0x2f044b2431b8b32) (w 0x45219cc8e5070a 0xe8a19dc4571606 0xcf62a9897b03f6 0x824382827d14bd)) (q (w 0xdbe0f089c31972 0xcc464c830f0d41 0x14fc3e2836f07fe 0x87416f87c718e2) (w 0x15240f0837086df 0xe66376846b002a 0x284c58f8bc71945 0x1cec31883070e9e))) (q (q (w 0xec2a983f903b2 0xffc19882dd0bda 0x10364cf813c8747 0x2c7c20dc3ef024d) (w 0x231c3a785cb0a12 0x93e2f68433049e 0x10b629f86ed0f89 0xb9417682f10129)) (q (w 0x260c06e82610f9a 0x19b430b86530a26 0x10ac063849f0d32 0x1efc04287051322) (w 0x1d841df8491073e 0x1e344058bb90aaa 0x10b43e382b30a16 0x1eb43e087430382)))) (q (q (q (w 0x2e9424888dc812b 0x1b8204ac095028a 0x5560aa86ff029e 0x7062f686110e4d) (w 0x24b2176c5ed0a19 0x2b121cfcb9b0762 0xf7c247836300fa 0xdcc21f86f0885b)) (q (w 0xbf418083f886e7 0xfca26ec5ed0df2 0x6843f984c90762 0xb4c26445058336) (w 0x10ac24f42d383c2 0x142e23189bc8a0f 0x1436554806b1259 0x1f540bc892f13d5))) (q (q (w 0x144e29587b882f3 0x5243ea844d0ddd 0x11363968c37029a 0x1cb425d8abf0ff1) (w 0xb7a25dc781043a 0x1e0422687b701a2 0x279c3db452981fa 0xf3437781490a6b)) (q (w 0x1f5432f848f0c0a 0x14a43fd809119be 0x87439687df0e96 0x42425d870d0f02) (w 0x24608780fd0222 0x14c432f86050a69 0x3f40488795080e 0x1e0410e81090e5a)))))) (q (q (q (q (q (w 0x3382048c76b0222 0x7843328623176e 0x94c0e6843b0cf2 0x1e5413b827b04fa) (w 0x28c1fb844f0076 0x4443c080ab0152 0xec3ca84070e5a 0x90c09f41cd8212)) (q (w 0x8843ea806b0487 0x11c428e845d10ba 0x124c40a8385105a 0x1e5420381cd0ada) (w 0x3f43ef874b0076 0x1cb408887810156 0x266a0e6c10f0212 0x76411082cd00d6))) (q (q (w 0x113423885250a3a 0x124c40a8385105a 0x87408480ab01fa 0x7343b581110f02) (w 0x123c1e6427b8ada 0x5340a487d50dde 0x18920a6c72d186e 0x3444f3840d0062)) (q (w 0x1fec37782eb0f6e 0x1e0407e846d17e6 0x7343b5872d0222 0x534055882d08ba) (w 0xe4416040318212 0x1f54311868f0936 0x20b422e80310a6a 0x1dac13d814d0926)))) (q (q (q (w 0x42405580fd039a 0x2420e6c1ef0063 0xc405480a30c6a 0xc424981cc8063) (w 0x43c03782468063 0xfc40188b7e80df 0x46c24e87d48123 0xddc1da40a9877e)) (q (w 0x23ec13e867501ee 0x1bbc0ab8b7102f2 0x11bc19787d500f2 0x124c22e844b04da) (w 0x13b43f7411b84ba 0x75425984d30352 0x180c07b856704ca 0x189c1a784230d62))) (q (q (w 0x2aa447b89c90c4a 0x121c3ea417981a2 0x5e40abc37d02ae 0x2841f28091000a) (w 0x5e637780a70f6e 0x27242118485125d 0x53e3db870d029e 0x5e413e815716e1)) (q (w 0xf9424986ef029e 0x53e3db80d107da 0xed20abc07908f9 0x188c1a7868f0152) (w 0x46c0a68aa911ee 0x124c0a7845d0896 0x29c3db80a107ca 0x2a601883ed02ae))))) (q (q (q (q (w 0x11f208dc49308ad 0xc4054814d80d6 0x53e018814c8153 0x1f520abc03108f9) (w 0x11b439685370486 0xe1423b845d08f2 0x1e541be856d196a 0xec31a813705e6)) (q (w 0x124c04887df0e96 0x1e40a780a7015a 0x2a2053c10f02ae 0x1dac0488781043a) (w 0x2b40188ae9014e 0x11f456f898c8123 0xc40488b7e814f 0x30c0a888668063))) (q (q (w 0x21dc2984091850a 0x17b40b140a9985a 0x4de21e83e2815b 0x53e35c88091551) (w 0x20e04181370579 0x20a09bc0310f8d 0x1244594408382d6 0x14343118b3682af)) (q (w 0x1fe03f812482c7 0x17f2000c10f0001 0x43c2ff416b821e 0x7360878a3c82f3) (w 0xcfa121c10f0cdd 0x43c2f8427b821e 0xcfe08785f4857b 0x1a8a1bbc10f15e1)))) (q (q (q (w 0x43c65543cd821e 0x36e08780da87db 0x722082c10f0209 0x43c28a41c9821e) (w 0x91e0878246880f 0xb22038c10f00e1 0x43c1b342c9821e 0xd9e0ac8794821f)) (q (w 0x8a21ec07b0d19 0x2ae4011444b8586 0x11c62498c08889b 0x1202243c4030f05) (w 0x169c27f44818b4e 0x12162488484891f 0x11ca25dc3f70bed 0x124c18b44738926))) (q (q (w 0x20ec27e8250862f 0x139c4a1832e89a7 0xc03d85f31612 0xcbe4ff8493070e) (w 0xe1e068889913cd 0x29c55483bf0c9d 0x124c65a8a9e814f 0x2c0c197818f065e)) (q (w 0xa3408744e78926 0xa740b38b1e89db 0x15b20b3c5af0b1a 0x7a45e2807b119a) (w 0x250403583c883d3 0x13f647885748793 0x124425683630961 0x13fe143855e8963))))))) (q (q (q (q (q (w 0xabc2e580ad0635 0x2782056c5a70532 0x14642ac4515968a 0xca2294c4ab0ffa) (w 0x1814557423d847a 0x7e42ee45318cbe 0x44082453585d2 0x4602280df0126)) (q (w 0x25ec2ad81d3057d 0xe142734093866e 0x16720e9c965020b 0x21f40a286cf1656) (w 0x20ec15fcbaf092a 0x10b43464337892a 0x271209bc137065e 0x188c09e40c38186))) (q (q (w 0x30e14680c2885b 0x30a29bc60d169d 0x214435c40c3843a 0x6a412f453b928a) (w 0x764198820704fa 0x197c4a282cd05ba 0x14e2103c21d0ca2 0x6d212fc311062a)) (q (w 0x6d61148c2f054e 0x8a61298249089d 0x278a124c2f91829 0x61c39942f9995e) (w 0x1c005800e830f 0x2e2998578800f 0x9ea007c3cd15d9 0x195432b82e90082)))) (q (q (q (w 0x9045794041852e 0x70c21284270082 0x31a413289130936 0x188c36686030d1e) (w 0x10610e86250c4e 0x125c1dd834f05ed 0x6404b4241877e 0xbdc5b9849f06c2)) (q (w 0x213c5b8804501a2 0x280c328886b0d0a 0xd8424f4297843a 0x11841f68407083e) (w 0x2aa400b826485d3 0x5e06886230c96 0x254a17bc34f00b9 0x874132431190ba))) (q (q (w 0x125e2498704862b 0xe6c47a84490d49 0x235c66b426784ce 0x295422681e28893) (w 0x2e9417c41e38046 0x99a17cc9a510fa 0x1eb2133c6d90a3e 0x15a24bc4970856)) (q (w 0x32f40f1426784ce 0xebc49641e38036 0x124c24b87be8a3f 0x79c5f28594892f) (w 0x124424b45338bda 0x7361c781cc892f 0x19b431686170391 0x141c4da86990206))))) (q (q (q (q (w 0x14e41df8ca08a73 0x1d0c3e087790f8e 0xec3c682950932 0x157e1728ac68aab) (w 0x125c14a87790f9a 0x125c2aa878d0ac3 0xea42ac45558076 0xea62b688610a5a)) (q (w 0x33143e580c50aa9 0x14b428f85588aab 0xa5424c87c70a3f 0x240c3f94567892e) (w 0xec2b380490ada 0x26522b3c5550f96 0x18b430b86370022 0x1f3467a81610d8a))) (q (q (w 0x15fe24b82950e86 0x331401d85670f1a 0x3142aa82c30f96 0x155624987bf198a) (w 0x14e432583bf0db9 0x147c3bc456798d2 0x1f043b087c70ace 0x147e24c801b0e86)) (q (w 0x147c2b082c30afd 0x2d8c00d849712d2 0x158614687608a3f 0x56c283838f052d) (w 0x1de4634865110d6 0xa5e3a187c10ec2 0x118c4f380111551 0x1b14360862d0c2e)))) (q (w 0x1d843e68cf50afa 0xb0c3c681290e86 0x2d8c28f8561052e 0x1f2c2aa801b092e) (w 0x231c4930f7e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,67706487500997273905659937),(4,10201784459),(5,1139547609688023154),(6,98967590600851),(7,63140865378310337614905464359412400157),(8,3189387694263515032369334541522557368159879183),(10,136904701288562),(11,15237402448291596337159),(13,1491030),(14,103375185313602399407587400),(17,1523798),(18,1728663),(19,15503679671),(20,135255434215559),(21,139104395567159),(22,1117019166324736115),(23,8302034746649475555481),(24,131956093378672),(26,12214255649),(27,8486398574354611904646),(28,139103053250593),(29,1581239),(31,1121499123901980838),(32,214770315859922824072605582366658976892848930784739350),(33,517276387849255355810583870719605722005521),(35,777456570030584208179836887080),(36,15503646784),(37,71637046103369999774236808),(38,1117016414861107254),(39,7785070982490776281102),(40,931007081019835621766788350008),(41,1135012671697158205),(42,1121523313359126711),(43,1139547609688113266),(44,837753100084658209),(46,12618117929805699014681),(47,119856968769569),(50,1099005317638496370),(51,8486502173637977514081),(52,122607627501736),(55,47521929330456865675567448686057406481),(56,1254459670602641915910),(57,1187979),(58,15975398314778928021559),(59,936836693692129415),(63,5760432126539998129641394700165135),(64,1121502420288675873),(65,123709957578905),(66,9187564038826791084185),(67,1121498023584948377),(70,131956831862838),(72,4612203968122623287321),(73,74962293083605374415929496),(74,1121518917392867442),(75,2028471242300489109506482273075206),(76,1107989424464371878),(77,123156644888609),(79,136351992594552),(82,98416492470406),(83,4442229018051661438391688255242254),(84,3578961116714380795926),(86,623997043955502846148334526579),(87,1108009763550158962),(89,106115490029721),(93,1445724207648178236),(94,534854175943384603354314457224),(96,1035951072483262497),(97,36574249060222102464053273),(100,123157450194977),(102,136905372737737),(109,1751932692922064902),(112,136904298733725),(113,111060473430150),(114,1080990916712775794),(115,41210611604508806885528399841291878432),(116,4482917660280064795871778228568211),(117,1035930730847641768),(118,128105185640590),(119,8154420248466060157078),(120,842266599142613106),(121,36574286156377732552253472),(122,8080493645739030790198),(124,129665559276877892054351897),(125,12953297049),(130,14765744262),(134,94909864187584743916134450),(135,25577393817150391245278141298661327990851740188678),(140,1585329197751664657),(141,120960977551514),(142,119859250946183),(147,14228750536),(148,16980123835),(149,139103321718937),(150,626472924587480426461934297240),(151,238046415077390),(153,123159933321249),(154,76473450128400489617219616),(155,1080987620459896944),(157,29319845686869884164816910),(161,2213875024314650247182),(163,33798608172834084725638244826812549374981865537570),(165,842272646657949843),(166,14698102799),(167,36573216069578322816008206),(170,105563317993505),(171,123709823385745),(173,15828315341412268441632),(174,11806208973588706598929),(175,1085489570215706822),(176,4612122915974116999197),(177,6899474132472839987232),(178,139103322177696),(179,9187586554074739679346),(181,1823976541990764550),(186,15100747921),(188,1841990940500246534),(193,3689583026114675408906),(194,282280554095039643588122443794),(195,9298276037809067155484),(196,12618009843414642122777),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,16577863885),(201,1000285777286429109445917474850),(202,92918531571846),(203,95117554827398),(204,99515601338502),(207,139103053766856),(209,1040430481446068370),(210,132506252378321),(211,1117025213705937063),(214,1324114368224616454),(216,11342561415),(218,75264155671176054236848243),(219,999899733798363233),(221,15503540359),(222,1121523313090437255),(223,8486502164842085818465),(224,76473745587110128620609650),(226,132506252411040),(227,6368961371981203987926392372650033),(228,3568508561317665567577431767834423961730596874),(229,511804786755282129721090455014657052999714),(230,37480390175749196596445212),(232,16980517052),(233,14765744336),(234,128102769434758),(235,136904298930380),(237,2547993),(239,123709622419609),(241,139103187607638),(242,299610809352780439751368302624),(244,12282060915),(245,846779544820039794),(247,15503966322),(249,139104395804859),(250,136905372631244),(251,64475265903537215234865257122017591328),(252,1414190210337841178),(254,16175079584),(255,14698619081),(257,136905372713165),(259,15791282185049337159706),(264,123616834470152191827386402),(265,7870367244415686452791706793541649),(266,139104395927756),(269,1085491220154237070),(271,11289920813158069854226),(272,1067475171706224782),(275,100617462112370),(276,1108000969470681202),(277,102816485367922),(278,1013430325567782945),(279,463044887513605116125365338137),(280,100617327632498),(281,102816350888050),(282,36574175444400187866800160),(283,1139543212446982356),(284,6936818044912748806259),(285,56221839838157080735432850),(286,284745856294081232413839851546),(288,302194337955435830710519560834957418356758),(289,1787984033285242952),(291,14315123814493300858897),(292,12953542813),(294,72543814318143399229784206),(295,616566985572980912063637790834),(296,105563586428961),(300,824242854582894678),(303,1139543210299138205),(307,76473745573595479367024754),(308,15237528551280588808230),(309,123155772473377),(310,121510733349021),(311,4611951758295341178902),(312,2398346976348357214230),(317,1805998431794724936),(320,138554573078715),(325,102816283992203),(327,15436529837),(331,2497980219367627435494827892006888455023042582),(332,136903761952921),(335,122059750949009),(336,1117015865373171770),(337,1540347076943732806),(345,1121528813333258409),(347,1139543210903273660),(350,1751918947952836614),(351,106112536551457),(352,1117024664016519257),(354,157244860850208),(356,63140865400600210235890982374546571292),(359,131956428562528),(360,119859653607457),(361,16175063213),(363,1017936123883069554),(364,14966849600),(367,58334913813285427608764438),(372,67797768039999964398932169738355474454),(374,9003029044096224927858),(377,131953677172794),(379,12618469229269472436249),(380,75263897281638387218645025),(381,1108009767442727026),(390,1035949972367810657),(392,1139543212312764632),(393,9187491979034602586227),(394,11437499272096353927190),(395,94909015754472937713262642),(396,1135012671898730652),(397,1121531011081502901),(402,704545),(406,15436857483),(407,1794187),(411,9664471073),(412,1135039062661095559),(413,67103500542403732950974602),(414,8486371572550540263584),(415,1769933346462318598),(416,842273747243294867),(418,98968060395688),(419,76472749431394504344289394),(420,9335052420824927125704),(421,139103321989273),(422,8892344075504718643412),(426,37783396492999085485949016),(428,1085489569477017735),(433,123709890978001),(435,1080969471202172961),(437,16174973137),(438,15436619949),(439,5050914268421701048250955490131990),(440,12081004712),(441,1117019715275235442),(442,106115557187752),(443,1842004685469474822),(445,9113705002738891890841),(446,1080969473349779489),(447,8523395681581840605326),(449,67404514350056843261575318),(451,3210102802481504583706),(453,986393881107906624),(456,16711925874),(457,9187491980683266064544),(459,16175128749),(460,136904701632626),(461,1139535512845320360),(463,15168430267),(464,8043622688235273388188),(465,41376886875201497527995026468474675232),(466,8228076619823291138216),(467,1085491220153868441),(468,1139543212312748147),(476,1035933477075992609),(481,1013431426153185422),(483,122607828803737),(484,539799892541415717643256856602),(485,14228791441),(486,4132561611054912176172),(492,8191340768109532520602),(493,1139543211104665800),(494,1121523865530884277),(495,123709890977992),(497,123709890822301),(500,132506319544525),(501,8080633273269525471346),(502,15053106169082507141192),(503,117112149532786),(504,120410684416114),(505,12080971918),(506,98967590600846),(507,16577388658),(508,9076779967951456764018),(511,136902151184556),(513,16712130674),(514,1085494518689120457),(515,15052993577442018517068),(516,7859263322892843270280),(518,2213875024315052933142),(519,9335174009766783688818),(520,75264709168096400438132888),(523,12953542816),(525,950371684984184946),(528,139104395944145),(534,227051298832406),(535,139104932995276),(536,37783101264017565484982304),(537,136905640812658),(538,139104395788476),(539,869297543762387097),(541,98967590600871),(542,1080944184515412080),(543,139104664068210),(545,9334894774494520754291),(546,74961702850853658038632600),(547,16107913319),(548,102816619585670),(549,704571),(550,86322065752150),(551,1108019662846050418),(552,2398342468350481932302),(553,9187523506430144848025),(554,8228090130621636223126),(556,12617998514),(559,8681480432176133911903036615426074),(561,74961665961838318216019993),(565,15504007282),(568,14698487950),(569,75264524637605818181222600),(570,1139532766213939354),(571,1135039062661112010),(573,8043627195683057139855),(574,14698102926),(575,12953542824),(576,9187564043223227007144),(578,123709823844564),(579,1121520566325100658),(580,41875225666782005104206695762565955729),(581,14698619084),(583,136905372786872),(587,14966521945),(588,36574175444400737622622240),(592,1040434880566239346),(593,842271545871089778),(594,3210026235240592629789),(595,1384583),(596,139104932995265),(600,123709756735648),(602,132506252435591),(603,134705409581170),(604,12618554831197564493894),(605,8338910206652945940594),(606,36574249186331140179812377),(609,135805190037674),(610,86447494099214436525146126),(611,8597223194669157269650),(612,16174891181),(614,1085478573153091754),(617,1085489568873054241),(619,14564114486),(621,1112517215025447111),(622,552187150878355134563725918322),(623,1085489569947107470),(624,93694961028354603122876443),(626,135804921471090),(627,120960977551494),(628,4990044759108075033841701747089430),(629,74962477695182193261224102),(630,209531928449054416897175884165599798392596960473333766),(632,127008761438374),(634,123709823656081),(635,792375327445592968764011765785),(636,126458938482893),(637,1135039062660849834),(638,138550747037810),(639,7626953570371634206016490975977494),(640,1108018014988288201),(641,132506655121577),(642,1035950522728030272),(643,12986944724889504055321),(645,309521584070576445756839034909),(646,1288132303604080672),(647,1080992019110232232),(648,1117020816129196200),(649,127003996086386),(650,8892366593502050074822),(653,96723400707105666021908512),(657,16175087789),(660,596755109204251896448000811123),(661,16577781874),(664,1418736140894339098),(665,1121518917258797237),(666,114859537981668596111482906),(667,127005875413142),(668,1115169304108169202560255507446465353964789782),(669,299616248522722925113529073690),(670,1135039063399170220),(672,26106265702),(675,132506654711978),(676,15168430250),(677,55917283778202527154577440),(678,9076635854963142369395),(681,126456052400296),(683,139103321989277),(686,9076635854411373011059),(687,309521584070535900715809177632),(688,981884782445535257),(692,15839346861),(693,1117028512710443123),(694,15436898419),(695,11585573202866460909618),(696,14966825133),(697,1017936124017287282),(698,14899667058),(699,940940824220908743104622198816),(700,1139547610761887858),(706,76473561115163589048770715),(707,1121515066619011186),(708,842273746773524594),(709,4888617825280942901733359482241056),(711,9335160507216185147506),(712,1139540463198052466),(717,1117015867520655447),(719,100616723685511),(720,5111783786803820583133962007117939),(721,1135043461982658740),(722,1139540462795399282),(725,8191345281055814402163),(728,8191340768108660023410),(745,123709756645491),(752,132506722050247),(757,127005942538393),(761,1035949973643051142),(768,15089887040847405711394),(769,3449143),(770,3514655),(771,3547451),(772,15503655095),(773,837768498281513018),(777,3449113),(778,3514649),(779,3547417),(780,5821668117791996939387748397580320),(782,3416349),(783,238055407747094),(784,3547421),(785,3383583),(789,9150593972441799458873),(790,3547423),(791,14499591230488700059682),(792,1121523863517569138),(793,1085493969134469290),(794,127005875388566),(795,1288152099175268366),(796,1135039062661095539),(797,74355800919345115539062899),(801,1085459878837821574),(802,76171477328791963172225138),(803,65289705903524282327285908),(805,3383607),(809,3547447),(812,1121531563320606904),(813,3416379),(822,3547457),(827,846779546565165170),(831,3383639),(833,3449175),(834,3514711),(842,1589839395187032124),(845,1116972981198831736),(847,1085491220154286240),(848,9298280536463375671411),(850,1121511768487010418),(851,1135039057291722886),(854,9150449853955188408377),(855,37222278560237887437003879249375002760),(856,3416435),(857,4503239691824098032424754027577386),(860,11806461178467179749408),(861,16175046861),(863,1112491370192781335),(865,846779546565189746),(867,132506990665871),(870,3416445),(871,106114483224733),(873,849264650346164774728439889952),(878,124528251687765581784162329),(882,127007150391410),(897,1121528813870317752),(903,1139513522344271986),(906,9335169526510873321587),(924,837749804301860922),(925,1121515067424546930),(926,123158188490785),(930,119856566452358),(931,1008886590141939808),(932,13909362977973501091862),(936,10552519497145680920598),(938,6899902032168378056819),(939,1135006073687965820),(943,130304208887976),(955,7674696801314141225096),(959,8486340029207381065789),(965,10552402349123369885728),(969,1139513520599122034),(971,1139531664151781490),(979,777502511240898437642916806682),(984,1004403884255551623),(985,4612203964823819755545),(986,124259780608143),(996,9076635854411171684467),(1003,842257801975742578),(1006,136904701427881),(1009,1121530463204868210),(1014,9298023790046486437952),(1017,131956831944768),(1019,351604291002770912147912523802),(1025,1035933474257379361),(1027,8302034753247350628509),(1030,14899847313),(1031,2398328957551801188366),(1033,3449209),(1034,1135039062661095571),(1037,36574286124865180886564896),(1039,2892063),(1040,1017933375171158172),(1041,3383611),(1045,65889556564314830814937128),(1046,14765744338),(1047,16711999710),(1048,124807925784691),(1049,12550717582),(1053,123158188392481),(1055,1013431975237787790),(1056,1892487),(1057,11806461178465904492561),(1058,623996742277549348292310483094),(1059,132506722140359),(1060,70427898814747242390536340),(1061,571983612040409045366091284506),(1063,3209985700644520198170),(1066,100615112966208),(1069,136905372827879),(1070,139103657795805),(1072,139104396001482),(1073,309521584070576447957808676896),(1074,1080990364205138054),(1075,309519768837001462063827255318),(1077,3514721),(1079,119859250954267),(1081,119861331779739),(1084,86322065752122),(1085,8265136760946588352608),(1086,123155504037921),(1090,139101174341792),(1091,15503646890),(1092,29319845722916825407553568),(1093,1139534415413903513),(1094,1013426478418231360),(1101,3247018808625516986390),(1103,100065961238662),(1107,1117015865104736310),(1108,436896997980028953),(1111,1067467474185052302),(1112,1532070),(1113,15839346875),(1122,1121528813870096557),(1125,3247018808625516978190),(1128,455612715245090992391564951686),(1129,130307631538349),(1131,1532043),(1132,1117025214578606248),(1133,12282306702),(1134,123159933616161),(1135,842273745968119942),(1136,1107986125795041427),(1138,1135039062661095628),(1139,15034212448),(1140,1135039063399211180),(1143,37783211921949166198521888),(1144,16913260668),(1147,3210102802481504583694),(1148,16174915754),(1154,13872496542762679066649),(1157,1085493969201578154),(1158,11437274089915626496022),(1159,135797337145398),(1161,12987052816778924843040),(1162,4464580488031405129753),(1163,123158188458017),(1164,19647258443765338347929626),(1165,9298028310144627318940),(1168,37783211921946417352228890),(1169,105563586494497),(1170,14698463374),(1172,139104396001450),(1173,14899822727),(1174,1532046),(1176,1441254689458290720),(1177,9113511280876987007001),(1179,16712130787),(1182,12550774926),(1184,12684992654),(1186,11585073225236054728730),(1193,132506252443864),(1196,1396207697464320022),(1197,14966800442),(1201,119857236680721),(1203,1085493969134608518),(1204,1116992773347090489),(1207,76171514222288359344644211),(1212,132506252296390),(1213,12953493664),(1214,138554573111420),(1215,4503237210805494513561964932472890),(1219,12987016787981636993041),(1222,14698545350),(1223,1022419930287661190),(1224,981890282084048951),(1225,1292586425544015904),(1226,1288077324331466777),(1228,106393515591103980252037152),(1230,128108541165738),(1233,9187586552977241317529),(1234,123155772538913),(1235,136905372786896),(1236,12953542829),(1237,1121530463204991160),(1239,16174940265),(1241,119858982486039),(1242,3579064711049474424854),(1243,3579064711049474424846),(1244,1288061931168702486),(1245,122059750596747),(1247,16980394189),(1248,1414163272302805007),(1249,106114483200153),(1250,2066283061724913549334),(1252,3247018815222586720270),(1253,3247018808627060539418),(1254,309521584070576447957741568032),(1258,616568497394423793644719481041),(1260,122059347337287),(1261,14698078355),(1262,15503966391),(1263,9335174020214291865753),(1266,1013431976714698841),(1267,1288077325875019802),(1268,1067476821644869837),(1269,4503237210804313755287719671758870),(1270,98417700552850),(1272,1121530463808970968),(1274,126458737066189),(1279,2015451),(1281,1396163716999209010),(1282,4462635249165255837419295248351370),(1286,4381495706021261461097490666356870),(1287,1013431976244936864),(1290,16510623963),(1293,1418681715068764186),(1296,96718677800160054364004384),(1297,86749319824808420141703193),(1298,1085493969268900022),(1299,999919527356243995),(1301,1288114711418036256),(1303,139104395952309),(1307,132506990485703),(1312,1414228693312036906),(1313,4464548965583463874585),(1316,3579082725447983906838),(1321,1040432681274515590),(1323,124258371403944),(1328,16175087821),(1330,136904701657289),(1333,1004403334365520010),(1334,11806479192865622130720),(1336,11806479192865622065184),(1337,1139547610493149365),(1339,1765467131706925062),(1341,9187482970185811812533),(1352,119859653509153),(1354,14631223319),(1360,16443465941),(1361,1121523865061097589),(1363,1040453573673566409),(1364,1288077325875019790),(1367,1288131751700594714),(1370,136905372598473),(1373,12987052816778589241376),(1374,127008492830855),(1376,1121523315305160857),(1377,12886179873),(1379,309521584070535900715876286496),(1380,11806758473767282212896),(1382,9335174032858675609781),(1388,16711925943),(1389,124807523049625),(1390,16980517065),(1395,16175169681),(1396,12550815898),(1404,1392785),(1406,102816485294234),(1410,14966767670),(1413,13624590390),(1416,16174940365),(1419,11141259399),(1423,119861331779730),(1424,1040442577953046670),(1426,139),(1427,1974477),(1429,106114214789273),(1430,869298094323531929),(1431,106115020071065),(1432,113643491624268673533354039),(1433,1360017),(1437,15503540393),(1438,103366643761299),(1439,869296444452053046),(1442,1085489569544609990),(1444,1121528813870252237),(1452,15168397482),(1455,12282314921),(1457,12215058455),(1460,128108541304966),(1462,15168282794),(1464,3209985700644520198158),(1465,1540279456911474743),(1466,106114214731921),(1468,12617998509),(1471,14698561690),(1473,102816283992218),(1474,102816753819818),(1475,12416532649),(1478,16980394157),(1479,1117012564556652633),(1481,16980517096),(1482,1135026963334570077),(1483,1080990366487117992),(1485,15168258235),(1487,1135028616763613340),(1488,1135030266030686301),(1489,76170628670473784838586524),(1491,1085495066498539680),(1492,837755299107913761),(1499,1392655),(1500,136905372598441),(1506,1851531),(1508,14698545294),(1510,9150404799260976144438),(1511,1117015863091470423),(1512,136354475475033),(1515,128103306305670),(1516,136355616964781),(1519,15637749902),(1521,896308694488260742),(1522,16443203765),(1524,1139516820744831129),(1525,123159866613912),(1526,1417358),(1532,139101174431925),(1541,1135039062660710570),(1542,1116991675178483832),(1547,981870491076845706),(1548,1417382),(1550,1013430877135913114),(1553,106115221364881),(1561,15839543483),(1562,124806650757288),(1566,9150404784419448447030),(1568,8043694750228364476572),(1569,16577544327),(1572,120410617757850),(1573,12987016787981905428497),(1574,12953518113),(1576,12550774950),(1577,626472924587570515497180397720),(1581,127005942538418),(1583,16175136993),(1586,126458535739592),(1587,15503679657),(1588,11437499272096421175318),(1589,103366643785875),(1590,119858848432296),(1591,9076626847213997572243),(1592,119857236893723),(1601,65892212823396703455674390),(1602,102266795671575),(1606,1085497263374172312),(1608,1445703312832987162),(1611,11806956639297712128032),(1612,981890834323800221),(1615,1035911484024561697),(1616,16980517072),(1620,11806461196059701379097),(1622,74355800923858063028699251),(1626,122060556427411),(1629,1360007),(1630,1499271),(1631,119856969154593),(1640,136354877866097),(1641,136355549855864),(1642,131956831895610),(1643,842273747645841542),(1644,131956832206944),(1646,16108011738),(1647,1414199006430904349),(1648,1288061931168702478),(1649,136905372786861),(1653,14697603155),(1655,614087780911395617997314596928),(1658,113643639274792352479641625),(1659,9076622342514657140886),(1660,26296313544650701335167005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118e231815311cd 0x32a228fc03b0f19 0x141c16e86990cda 0x15641df83cf056e) (w 0x126401187c70a5a 0x8a15bc295092e 0x6408743cf818a 0x184c0818637083e)) (q (w 0x290c1388a230cfe 0xb941df86650cd2 0x1f343e3853914da 0xf3c3a187c10ef2) (w 0x147c14a8499056e 0x43e24b87cb0046 0xb643d68295045d 0x118c3e5803b021e))) (q (q (w 0x245c24987bf0926 0x11ac274410f8076 0x23641d78bde845f 0xade2968ca11726) (w 0xf3e26784d51229 0x98c24d801309d9 0x185c329868f01be 0x22a4343867f0206)) (q (w 0x8ba009c1891396 0xf3c3e240df8bda 0x1de4009834f01be 0x15843b087430f82) (w 0x1f2c00d849716c6 0x6a117c10f08c6 0x25a4117876102c6 0x11ac1cf44cf821e)))) (q (q (q (w 0x1e4124817c89ab 0x133c3c6892d082e 0x126a0bec7bf045e 0x1a3c06e80110242) (w 0x1a1c33f862d0c2e 0x6244e588cb0026 0x124c0be4011851a 0x24a06ec1530027)) (q (w 0x48629f87d507ae 0x49c130821905f5 0x22434380630ca6 0xd5c1d983ad00ba) (w 0x1f4c23580df069e 0x245c4d2887d0242 0xa3406381450bda 0x4c01a80dd0fb2))) (q (q (w 0x125c231810f0036 0x1b1467a87cc8027 0x1c14248801280bb 0x1a0c27f841c8027) (w 0x189c031c8130c06 0x4e2498012818f 0x113413e81610e41 0x1ebc2248b8304ee)) (q (w 0x125c2f68491197a 0x3763de80230036 0x316a06fc5ed02cd 0x6e428740a5814a) (w 0x314c1bc8a2f0132 0x2b342cb8a730822 0x26600985ed074a 0x10ec00680d70c75))))) (q (q (q (q (w 0x29429b410f8bda 0x296009829d197a 0x107c174835306ed 0x188c30c86830d1e) (w 0x48600984970c4e 0xefc03787770dcd 0x7da037c7c10e86 0x1b340bc80db07da)) (q (w 0x1a441a883530cda 0x1bc28388a90d32 0x81420681030242 0x96c18c854903b2) (w 0xfec53d8413082a 0x3142848bd7024e 0x298414e8cbd0046 0x1d0c00988f105ca))) (q (q (w 0x31bc11286590f82 0x17b43e28745011e 0x4c14e851f197a 0x33740f4856d0ef2) (w 0x43c14e8099014a 0x1532037c013197a 0x1efa047c5ed054e 0x1244009808f00de)) (q (w 0x18242b68b8c80df 0x15b429185a0811f 0x684009808f0c12 0x153c3e3408f80de) (w 0x1efc24f880f134e 0x82c34c806b075e 0x4c24b81b90c3e 0x31404cc04904fa)))) (q (q (q (w 0x148c22340db8046 0x4862b6810f8f8a 0x1244037808f01b6 0x8c42e1844e80df) (w 0x27240cb84ef07ca 0x82c035807b0766 0x125c2f686090372 0xfe40118013197a)) (q (w 0x4c04a85ed01be 0x1f4c16982ce811f 0x1f14169844681b7 0x2542f680df07f2) (w 0x8c062808f0026 0x19940e4406f80de 0x192c08186150c0a 0x87463489c50ca2))) (q (q (w 0x1e343b08779050a 0x23e06287430f82 0x135a0a9c9590c3d 0x113c2e58219121a) (w 0x1a0c20e83e50452 0x10cc24b85ed0c06 0x76c0e441618026 0x1d843bc899109ee)) (q (w 0x265402287430f82 0x19a431380c50282 0x23c062878d02c2 0x11624b802300de) (w 0xa3c0b0c3990025 0x25402285ed07f2 0x125c011806f011e 0x35c1c140458026)))))) (q (q (q (q (q (w 0x2940da806f801a 0x35a047c013197a 0x78c06e40a58682 0x31404c860881bb) (w 0x12404780a501ba 0x28c46f408f997a 0x88c13b800901ae 0x4c65e85ed053a)) (q (w 0xfc0d783a48013 0xfc153806e807f 0x4840098cbd0012 0x262488045011e) (w 0x19943c689911261 0x14cc26b850d0c46 0x2400d80450026 0x1be59d8480807f))) (q (q (w 0x30d41d083050501 0x1f741d98208811f 0x79c11c806f011e 0x114009803f00df) (w 0xe7c022403f8012 0x50201fc03f0ada 0x2e843e6806b0c32 0x8e416e83011282)) (q (w 0x2d8c00981dd0886 0x66c3df82b90342 0x24022803f0342 0x10c444440098922) (w 0x4c0048398807f 0x13f401f87c6811f 0xb4c06d8ba105ba 0x1374361870f0a0a)))) (q (q (q (w 0x17b406f8cbd07f2 0xfe0098095092e 0x1a9457488730a65 0x3ac1fc40998456) (w 0x1142f6803f0132 0x23c0098009012a 0x6403840098922 0x245c24980088033)) (q (w 0xab409640098922 0x1de201fc0130bda 0x4a43b0804586de 0xec5b180130952) (w 0x4c156848e80e3 0xcfc1448a76811f 0x31a413281030202 0x1a3c32889b5002e))) (q (q (w 0x1b9c08c80f9078a 0x1c8c64c833302da 0x1d0c00d821d0f66 0x26601d87610f7e) (w 0xbd416a8b3d098d 0x1de40f383dd0502 0xab404787c70132 0xec5b184cb092e)) (q (w 0x1c43e680130d42 0x26a4022408f8012 0x1d840478c6d19c6 0x2d8c00980710d42) (w 0x124c0b080090076 0x135c0ad8206808b 0x2e843bc85cb18e2 0xcc418382f504ae))))) (q (q (q (q (w 0x4c15684970bda 0xfe004803b007e 0x4c159810f06e1 0xdbc3b040718ada) (w 0x15b4009839f19aa 0xfc038803b16c6 0xfe24980450012 0xde4287824f0661)) (q (w 0x1cec31882ad17d6 0xfe2038c013012a 0x24022807106da 0xfc00980950bda) (w 0xbe201fc4910926 0x51400480130102 0x124c3828491007e 0x4e063850c8013))) (q (q (w 0x27c4381825307e5 0x11619181c6807f 0x5c1bb407198d2 0x844538823d0cca) (w 0x115200bc2e5043a 0x206004802304b2 0x17b465682a50c15 0xec4266408f8012)) (q (w 0xb4c04781e71066 0x1e142a58cac811f 0xbcc01385ed0542 0x1240f48a6b011e) (w 0x4a013c0090372 0x10a43b0878d01a2 0x124c3bc81e7013e 0x1f2a009c0270036)))) (q (q (q (w 0x3032013c78d00c6 0xa940344049854a 0x7a452982d314d6 0x17b4161855d0012) (w 0x234c2b440698012 0x13ac1058c350762 0x7a45298a6b054a 0x1a42f681b90012)) (q (w 0xb0c00485ed0aba 0x23e2cd844a80d3 0x19a4510851b0f99 0x34401387cb0f1a) (w 0x23c013c7610896 0x23e00980690926 0x1f1a04cc5ed0a01 0x1d843e5878d046a))) (q (q (w 0x4c034844b0926 0x4e24987bf011e 0x1a615481bd14a5 0xebc4d3408f8012) (w 0x2d2201fc503007e 0xfc21c829906d6 0x15c4037403f8012 0x256c0f385330472)) (q (w 0x119a037c4930846 0xca434582ef05e2 0xe3c2a7827b1056 0xd843e3827f0506) (w 0x24c424d849f07ce 0x1f045b984b90f1a 0x188c34186650d1e 0x1de43b0850d0c4e))))))) (q (q (q (q (q (q (w 0x23c00d849300de 0x4c24987bf007e 0x2960478b0480df 0x1f341c68017080d) (w 0x2411f89df015a 0x5e3e087430846 0x19443028bb71551 0x78460c81a904ca)) (q (w 0x1e343e3801718da 0x2b0405280d1043a 0x6c24980090846 0x29c200bc03f011e) (w 0x19b4329860700e2 0x4040818018815b 0x4f455484b9130e 0x344302868510d6))) (q (q (w 0x29c40a383288033 0x31a4038827f0506 0x19ac328865f0d6a 0x1d0c3e087c70032) (w 0x294068821d0f1a 0x16cc24984cb002e 0x1efc01f808f0036 0x4e009849300de)) (q (w 0x15200bc1070295 0x124c46e40198552 0x69c45740138026 0xf5c5998ae70412) (w 0x20400d403f80f2 0x29ac1e3837080ab 0x34418a406f8012 0x172c284831a80e3)))) (q (q (q (w 0x154c1b8808708a6 0x242f680850532 0x148c5e2806e8103 0xea2037c0130ada) (w 0x166c01340878026 0x148c02a849312b6 0x1bc009856d178a 0x49c4d18c6c804f)) (q (w 0x9c042829912de 0x298424985ed010e 0x24009856d0a46 0x9e009856d073e) (w 0x242f682a50a99 0x1be0f0854880ab 0x15452b83b107e9 0x2f140048a6b073e))) (q (q (w 0x10a466882c080ab 0x9c2498cdc810b 0x80436340278026 0x21e0ee8b790412) (w 0x20ec03c8bed00a9 0x15601380130ada 0x2fb45308081007d 0x14fc1b3808f80f2)) (q (w 0x4c2b683371006 0x1f52052c055004e 0x1f4c41d853f011e 0x15b40138055014a) (w 0x1de2009c4910026 0x21bc3b08a9505be 0x140c23f8493004f 0x4c01d800901f6))))) (q (q (q (q (w 0xedc474852080ab 0xbd423d8c411642 0x26a46338adb0742 0x24094828103ce) (w 0xec013408f8026 0x2cac63640278026 0x9c59789c302d2 0x1540098009011e)) (q (w 0x25ec1f940278926 0x1560048b2b00f2 0x9ac4e1800d000d 0x240a28b2b0192) (w 0x9c003c14500aa 0x13c2013c4910026 0x320c3bc40558366 0x3ec05982dd152a))) (q (q (w 0x4c2a481d90076 0x23e00480270ada 0xc741b882b10661 0x298404082b7011e) (w 0x9c2b6803b06da 0x206004801301f6 0x7ec46c82b50661 0xec2a983710ebe)) (q (w 0x5cc4bd808f8012 0x202052c00916ea 0x3ec052826b0926 0x20600480270026) (w 0x7640d487b50419 0x196c30182cd00e2 0x279c10e86250c4e 0x6c4378cd5011a)))) (q (q (q (w 0x9c2b680130076 0x2cac5cb40a58102 0x29459789c302d2 0x20400480270026) (w 0xcf419a40818926 0x2401d81451656 0x2042b6839e814b 0x12440098027014a)) (q (w 0xa6c11382748027 0x4c00485ed0372 0x1f2c14384a4804f 0x8c040c7610e46) (w 0x9c3bc8015014b 0x1562063c01305b2 0x82c1fc83af11a6 0x242f68609054a))) (q (q (w 0x17aa064c1b90026 0x1cc4214849904fa 0x2416c80230e5a 0x199405f842c81af) (w 0x1c941718c971096 0x35413e8a5281b7 0x1f2c2cd884b0932 0x8c06b82e30f8e)) (q (w 0x31c3bc80c901b6 0x1a400482d910de 0x2943bc40698012 0xe6403482d9018f) (w 0x2c940c740698026 0xa6c47084bb0f62 0x32600980090bda 0xfe206bc3c70011)))))) (q (q (q (q (q (w 0x4c2f680d705a6 0x2c42064c0c919ba 0xa642e4850f06d6 0x161c21984410872) (w 0x1de405280d7855e 0x3242f68009033a 0x29600982d900d2 0xb6403480c9018d)) (q (w 0x36e14783f8818f 0x32405280c7012a 0x1a600985ed00d2 0x65c11880d30c69) (w 0xfe465e820b00f6 0x240dc80270026 0xa9430440278bda 0x9e0648009004e))) (q (q (w 0xa404c841b0331 0x11ac1b98bc514c2 0x54a04cc0130bda 0x10fc03240a58ca6) (w 0xfe2032c0130f2e 0x17b4235806f00aa 0x7c04b40558026 0x2dcc131849f06c2)) (q (w 0x40c325886b083e 0x199433586d308c2 0xb9451081e504e2 0xff40e6406f850e) (w 0x2dcc24f891306c2 0x2943438699083e 0x1f2c2cd828700de 0x1efc3b08a950ef2)))) (q (q (q (w 0x8c3c687430f82 0x1a60138069023e 0x5602a80130029 0x35c004409780d2) (w 0x36c00980950bda 0x9c0348095012e 0x29aa013c0130bda 0xfe2034c00900e6)) (q (w 0x236c034807397da 0x20ec03c80130bda 0x144c1f7848880d3 0x15cc6058bc50316) (w 0x17b423583730052 0x2405c81a10026 0x2b0c0a2809900ca 0xf2a032c0271076))) (q (q (w 0x4e4044889f01de 0xaec03089410262 0x68c0d9843b016a 0x19442082090416) (w 0x20ec03c8ac3028a 0x18601380690012 0x30416781590fe5 0x20ec030803f00cb)) (q (w 0x5600a803f804e 0x17241e58a250a1d 0xabc220843905da 0x17b406f85870866) (w 0x1cc00980950012 0x1e401f8095002a 0x4c2f680271076 0x11ac2b98330802b))))) (q (q (q (q (w 0x5400482ab0026 0x145c2b9402780aa 0x4c059855311b2 0xfe0ce803b0012) (w 0x15600482ab17f1 0x1a3c66c80850935 0x2e8404689e70c46 0x2cbc437803f00aa)) (q (w 0x9c01d80230012 0x246a01fc015000e 0x3ec04782b70562 0xfc00a80270012) (w 0xfc0138cdc807f 0x2cbc4e183f8807f 0x15600980090bda 0x9c1b683a30ef1))) (q (q (w 0x540038013012a 0x1ec0c54007807e 0x1624105888701a6 0x4c00481b9197a) (w 0x26404383a0802b 0x392013c0070a06 0x234201fc007002a 0x9c01f406182fe)) (q (w 0xbf425040278026 0xfe0098027000e 0xfc1fc830116f1 0x1c00985ed0a06) (w 0x6ec0f54027804e 0xfe1fc81dd0602 0x4c00a802701c9 0x1e40304015800e)))) (q (q (q (w 0x2dc26c820b004f 0x9458f85c9000a 0xb5c2c38433055e 0x25400385ed0d4a) (w 0x18600480150026 0x254133839b0381 0xb741e440698026 0x12dc5c182d501fa)) (q (w 0x17b42e687e304fa 0x1ce0ee80131586 0x45c04e80271281 0x2e0c14582d5182e) (w 0x2b2413e89ab096e 0x108c24d86990cda 0x2b0c62884d900e6 0xfe40ee81bb05b2))) (q (q (w 0x2e8400980950bda 0x54004806100d2 0x10242434027800e 0x4c00480d9017a) (w 0x17b405780f080d3 0x171417640738026 0x5fc01e80690d5e 0xfe40ee807301b2)) (q (w 0x2400980950bda 0x1e449e403d800e 0x6ec0138a65007a 0x17b403083f903ba) (w 0x25400480070032 0x161a00cc013002a 0x243528017163e 0x1c00c803f0026)))))))) (q (q (q (q (q (q (q (w 0x4c00a80950bda 0x2ac46b8116802b 0x8ac5f28ae9089e 0x19da00bc0130bda) (w 0x154c0ee80130ae2 0x662f683f903ba 0x113a013c0170026 0x22cc18f80ab0bbe)) (q (w 0x11ec0ca87d70946 0x79c496807d0762 0x66c00b80130bda 0x54003802711ae) (w 0x9e0138006807b 0x4c11582fd08b1 0x5401e8019007f 0x1f5a00ac013000e))) (q (q (w 0x66496807d131e 0x5446b84a70329 0x1e4c3224061800e 0x6403080050466) (w 0x17b400a809511ae 0x1c01e803f0026 0x4c26a40158f7e 0x2421b80548033)) (q (w 0x6600c8006807b 0x73c22785a301ed 0x22c460b80ab013a 0x129c0ca84a315d2) (w 0x9c00b80950562 0x4c2f6801911ae 0x1c00a803d0252 0x1a5448940078012)))) (q (q (q (w 0x4e214806e8013 0x1e2488493000d 0x1c4ee40158aea 0x20041728944802f) (w 0x7ba00cc7990ede 0xe9c3824027800e 0x1c3c682d102a2 0xfe0688022807b)) (q (w 0x1c145c78295158d 0xf446e40558f96 0x18600385ee807b 0x84c42182e10325) (w 0x16da034c2bd02d6 0x17643688813135e 0x15f417285590a4e 0x2aec1b281ca80df))) (q (q (w 0x1d0c3df859b1662 0x1c12039c7cb050e 0x1cc1e983a70dba 0x1af435c832b05c2) (w 0x1944325886b0cca 0x132c01180811406 0x1e343e582870a86 0x1de400b8761043a)) (q (w 0xf400381ef000e 0x1ce03589b6807b 0x1d8403dc2350045 0xf43e587c70f7e) (w 0x2a546344085802e 0x85c19586650c96 0x1c12043c7610f8e 0x12f40b787cd1116))))) (q (q (q (q (w 0x2a541a7808110ce 0x1b9c03c883f0046 0x1f2c3b08287010e 0xf400b80850ef2) (w 0x21646e803d800e 0x21454881750e09 0x9c3c6803d02a2 0x21603e843c807b)) (q (w 0x1012043c48302ad 0x286c00c4089800e 0xf640e980fd0842 0x344054873104da) (w 0x1dbc3ec821d0046 0xe1404480170f0a 0x28aa00cc007007a 0x34403189eb0c4e))) (q (q (w 0xe1415087590046 0x67c0e9408f800e 0x3f442740958842 0x1dc41ec821d050e) (w 0x25e00382e500a6 0x10a443181e50ee1 0x2960038abc8133 0x11740cf80970131)) (q (w 0x22401180a509ce 0xf400b808f070a 0x34443340198032 0x18ac04a80230fb6) (w 0x22400c877b0ec6 0x6600b803d070a 0x116c03583e5014d 0x1cc4136810908e2)))) (q (q (q (w 0x117401180d10152 0x874052869b09ce 0xe143c2876f0fb2 0x18a044c007065e) (w 0x1ac238406381a2 0x11e438c8ce1033e 0x1d643b583550ee2 0x1a64349862d00c6)) (q (w 0x117401184291226 0x25e05284e6811f 0x1c92047c385011e 0x34467c886710f6) (w 0x87405284e70046 0x23c3bd87630c56 0xe1400b80190112 0x144c5bf4019807a))) (q (q (w 0x1b94014818b07e2 0xcbc00c852b08d6 0x272a00cc03d070a 0x27ac07e89b513b2) (w 0x1d6c011842901a2 0x643c78799002e 0x66003803d070a 0x307419d8aa10b09)) (q (w 0xe142368165090a 0x2a9a014c007065e 0x22600383df06c6 0xf400c8385012e) (w 0xd5c1e883b48033 0xcc204408f800e 0x20b427385ab004a 0xf41c2808f04da)))))) (q (q (q (q (q (w 0x20ec39e8917028a 0x1c0f780070032 0x11bc1c280968067 0xf400c8033045a) (w 0x244c1208aba8033 0x18c5b8869300d6 0x157c3b8821d01a2 0x137a019c0070852)) (q (w 0x1e41bf403d80f2 0xe143bc4063800e 0x25e00c856d10c2 0xb7422e886f0fed) (w 0xfd421a8a2f04be 0x19c03e81b106b2 0x8c3e587bf0b36 0x15b443083850a46))) (q (q (w 0x2c2c43040af800e 0x1f2a057c0af0ada 0xb3441186650a36 0x4d43e540b390de) (w 0x25c057821d0166 0x24a443081d9070a 0xc3204bc0190ada 0x6466e40af800e)) (q (w 0xa8a05ac0970167 0xd241a780230582 0xc40428471124a 0xc5a05ec007070a) (w 0x11c45e486870c0e 0x1ec0188085017a 0x3354057808d043a 0x2d466c856d19a6)))) (q (q (q (w 0xa7a03dc0970032 0x181c5204097800e 0x177410286d504e6 0x139c4ed845d0be6) (w 0x29b413e8cbd0316 0x7641c2832f05ca 0x289c2ee40b5800e 0x199c41186cd0596)) (q (w 0x2aba060c0070cca 0x177422e845701fa 0x197c41186050d96 0x29c405a876f008a) (w 0x149c0ec80c114da 0x1f2c1c2851d0a4a 0x1f9c3c2880105ca 0x11600380190ada))) (q (q (w 0x39c3698ceb0839 0x1d6401182a101a2 0x15f43bc80af0d5a 0x1ec02280190f0e) (w 0x32603d87cc818f 0x2c5c05c824b1409 0x64460c823b04e6 0x117406a87c9036e)) (q (w 0x218c02a827d0e46 0x8c214855f0a16 0x19c0018005023a 0x9a2001c00705ca) (w 0x2884079866509a2 0x15f43e28761050e 0x64064800305ca 0xe063807b008a))))) (q (q (q (q (w 0x1614380330045 0x115c22e80090045 0x1b5430382cb01fa 0x1dc461e82e50bb2) (w 0x149c05781d9000a 0xc1c2851d0a4a 0x642b68045018e 0x1efc001c00700f6)) (q (w 0x29b405a862a800b 0x149429381d90182 0xb9400283850a3a 0x15b4001877b0fb6) (w 0x2192001c07b0032 0x2cc40a8339065e 0xc03d80190ada 0x1c5410a83108007))) (q (q (w 0x2004002c0190006 0x2d62004c01919a6 0x15b43e6846f0a52 0x3da019c00707a6) (w 0x2fc0cc80b703be 0x1d5c1c0838917c6 0x2d7c10d83bb1372 0x19940ec806b0c46)) (q (w 0xf4c194891908a2 0x5d437a8cbd01fe 0x2fc2064045800e 0x2c402d80f70306) (w 0x15607f8123024a 0x1314165806d0305 0x15430d86231046 0x14bc0ef895308ba)))) (q (q (q (w 0x83c62f855903aa 0x1c4c0ba86f5008a 0x9f414882950526 0x1ccc07f83d30fd6) (w 0x1312022ccbd0f0e 0x199431188231382 0x14ec3b88045064e 0xcc029873301fe)) (q (w 0x64002878717b2 0xa2002c0030012 0x26fc66e80098916 0x64002897d0ada) (w 0x1e402540058006 0x317c2ac817b17ae 0x1c65e83d303fa 0x11623781048067))) (q (q (w 0x1dbc65e80330f96 0x1f2a019c7110122 0x188c670806b1792 0xcc002404b8cca) (w 0x3382019c0030f0a 0x1b54316862100fe 0x77c4a9845d0bba 0x5742ac85270a5e)) (q (w 0x1cc437980ff0096 0xf4c01983a702ea 0xc002878505ca 0x2ec1934033800e) (w 0x11a426d88468097 0xe144ff81d3131a 0x16e3bc805587a6 0xa03dc5270095))))))) (q (q (q (q (q (q (w 0x154382405b80b6 0x47c164407f852a 0x16e41f0836902f6 0x12b436688130956) (w 0x19a422e8401097e 0x23bc02584230cce 0x125403f855f14da 0x1fe00382e50afa)) (q (w 0x2c600389e500dd 0x2fc20c88490a21 0x1543a8848d173e 0x14bc2ec86d50c5a) (w 0x2c42ad84230a4e 0x15f42e8806f0ab2 0x1fc1e9827d05ca 0x64001800500b6))) (q (q (w 0x1c1d340558066 0x1542c5855e80df 0x16c172807f00de 0x1400180330afa) (w 0x219440a8cdc8067 0xa1c0468cbd164a 0x15666985d10ada 0x7e434480ff08c9)) (q (w 0x15141b483cd0486 0xe5441188130b72 0x10043328669097e 0x157c53688ef0096) (w 0x15f466a82e500aa 0x1254002803319a6 0x1e32001c0190006 0x642b68861070a)))) (q (q (q (w 0xc3f980030f36 0x23dc01140058032 0x33bc5a2875b069e 0xf94035807d07b2) (w 0x2dfc23e83850e3a 0x1dcc07e878d01fe 0x1c00180190fe6 0x208c36585d68067)) (q (w 0x87435982cd08ba 0x76429380af0eb6 0x1e341c285250a3a 0x15f43b9856d0066) (w 0x640018799000a 0x11438e4033800e 0x1dcc3c680ff096a 0x14c0ec89208097))) (q (q (w 0x74c022852508ba 0x12c3c684b5070a 0x1fcc019878f07a6 0x1e6400285d10afa) (w 0x642b680030ee6 0xfdc0db82788007 0x2b741a34005800e 0x17ba019c00708ea)) (q (w 0x1994311813d0d7e 0x12e00387590a36 0x33da02ac06d00d1 0x74a02dc3f7044e) (w 0x244c55d845d077e 0x2627c800880d3 0x1c2ba81350eb1 0x1b4019886e80db))))) (q (q (q (q (w 0xc2ba804b01fa 0x1c00c8cd50f0a 0x12e17b83ba8067 0x11f41f8807d0e71) (w 0x3f43bc832f16fe 0x279c40f806880db 0x53c011407f8046 0x86c022806b00a6)) (q (w 0xe1403f877b096a 0x543ac806d0ef2 0x643c28cd50066 0xd32019c0070006) (w 0x1b6003885d0b22 0x2542d28a3702bd 0x334c29687cb070a 0x1d8203fc0071002))) (q (q (w 0x1d82057c86f026a 0x15436f40b1850e 0x32c067866d0e6a 0x26dc34c84c101a2) (w 0xefc55d881b136a 0x146a02ac4290ab2 0x2c402a87631922 0x5429680af15ce)) (q (w 0x15601180030066 0x69411b837907b5 0x154296859100da 0x1fc66e80030032) (w 0x1563e680190006 0x2542108a370a29 0x1b600383850a5a 0x1204ac0550032)))) (q (q (q (w 0x1264046827d058a 0x18b433f80bd046a 0x1a421486990d1e 0x254011800919b2) (w 0xc02a801900fe 0x1ae427089e6800b 0x194c00a8771050e 0x1a434c866d0c5a)) (q (w 0x14c0a78770812b 0x86c022857500d6 0x8c04a87db096a 0x1fd429f83850ff6) (w 0x6403f8055000a 0x1600380330006 0x1f043b08a950025 0x1f2c00a87bf0e86))) (q (q (w 0x8c01980050006 0x1c1433f804a8027 0x53c037866500d6 0x8c3b080811442) (w 0xb9400185750f96 0x4c1e98033000a 0x4e00c8cdd000e 0x11f41f8807d0d35)) (q (w 0x63a022c32f16fe 0x117c29280a30b3e 0x4f4206860503b2 0x6bc1a2404b81fa) (w 0xfdc13b8279044e 0x14c02d804880a7 0x12c05f80c50e22 0x132419783f70046)))))) (q (q (q (q (q (w 0xba2024c045070a 0x149c0f685dd0c02 0x1994347852114e2 0x9fc0ec86cd0d06) (w 0x189431386230506 0x3444f38271081a 0x3f4024876f0046 0x1d4c3ec8385008a)) (q (w 0x2dfa024c2e50fce 0xcbc05f80250096 0x3f44f54025870a 0xb2a025c007027a) (w 0x19240f680010206 0x32c067821f030a 0x181c53880470096 0x1a434c866d0c5a))) (q (q (w 0x18ac3b28735114e 0xb9414982870522 0x3f40a64001870a 0x1d8c4f38aa9008f) (w 0x19ac311886b00d2 0x8c0008a6d0cca 0x140098049002a 0x25e2000c0030066)) (q (w 0x641c284b512ce 0x8a000c0010026 0x2884335886b00d2 0xcc66c8575011a) (w 0x46698003000a 0x12600380130032 0x8c42348845089d 0x9435384e707e2)))) (q (q (q (w 0xe1419783f7197a 0x53c02389e6804b 0x288433286230046 0x334c0248025011a) (w 0x174417280130002 0xc00c8033000a 0x17ca002c78d0003 0x1c1c5838507d6)) (q (w 0xf941c3875a8027 0x32d4416802310aa 0x4c1b583cb049a 0x24945e480fd069e) (w 0xe2c197838508fa 0x640008003000e 0x4c4464025800a 0x64012838b1792))) (q (q (w 0x600280010006 0x22c03b8037012d 0x20ec66c83d700f2 0x5640a28019122e) (w 0x5d464f40038002 0xf5434f40058772 0x1c0a281550e1a 0x1c0ba84d28027)) (q (w 0x940ba837c804b 0xc002853f0026 0xe00081510032 0x1a7c04581bf0f1d) (w 0x134c1eb80790416 0x51400187990fe6 0x600380190002 0x2b62001c007105d))))) (q (q (q (q (w 0x1ec42d4005800e 0x27c4172827d0af6 0x4e26b87710e06 0xdc2012c0070721) (w 0x5cc595888517d2 0xde40f804a8067 0x72023c1770961 0x2dfc33d835f07ca)) (q (w 0x3f41bb871907b2 0x50409f8ce1019e 0x1a64347862d0cfe 0x8c265838500d2) (w 0xec453876f0e6a 0x1dc200ec007092a 0x2ac38c83490a16 0x11c41ad80f5022a))) (q (q (w 0x1ac1c2892508fa 0xec3b788a7003a 0x760038495065e 0x1264e48ceb0935) (w 0x12746258541048d 0x12c01986f28097 0x139c22e80411002 0x2f3c212842b014a)) (q (w 0xe1403487e70092 0x180c34780710302 0xc8455486270c46 0x8c06884950996) (w 0x11745244033803a 0xd6c1df80fd09ce 0xe144928bc908fa 0x74068803300d6)))) (q (q (q (w 0x224416401d8046 0x1a0c20e83e5070a 0x2f3438c89b90c4e 0x1d8c023804d16c6) (w 0x18ba019c03b09ae 0x18f44a2872505ce 0x31240d680fd0212 0x272420f83e5003e)) (q (w 0x1a0c312865b01a2 0x180c03881c30302 0x8745b88aa90c4e 0x15bc624401f8f9e) (w 0x15942b183e50966 0x16d400f4041870a 0x91419787d90e8e 0x104044821d16e2))) (q (q (w 0x196c35880a509ce 0x8742658aa90c4a 0x196c66f401f870a 0x9b431287db0e4a) (w 0x139c4f38089033e 0x11f4238835b01fa 0xe1400f806b124a 0x8c00e8033043a)) (q (w 0x10a401b401d804e 0xcea00fc38500d2 0x174c044848b100e 0xcbc1c2801f0ef6) (w 0x8c01d875901a2 0x743c28027000e 0xce01d8760803b 0x12543a88ba11325))))))))) (q (q (q (q (q (q (q (w 0x1c141468296806f 0x1f2c437842901f6 0x34424a803b05be 0x1de4011801d0066) (w 0x1d244824041803a 0x1c143e6857d051a 0x1040f740478f96 0x194c02e4041800e)) (q (w 0x20c382828d18d2 0x8743e6826f0e46 0x21ba025c00701a2 0xd2c38280c30aae) (w 0x8c3e587bf0096 0x1de400e80410066 0x20bc00381ef003a 0x26cc097401d800e))) (q (q (w 0x12c2019c49f0d32 0x1060a285d30916 0x29427384790071 0x191a01cc3850c72) (w 0x2dfc4c6887d0142 0x4241ab81ff011e 0x276c1c2814504da 0x18c20c80e88097)) (q (w 0x9ac03c880d17da 0x63c4ed804b134a 0x5141c280a509ce 0x7401c8007065e) (w 0x2cb201cc01d0082 0x82c0d9843b1932 0xafc02f807917da 0xdc2020c1450f7e)))) (q (q (q (w 0x5143678b2f1656 0x7402081328097 0xf541e140418072 0x61a026c07909ea) (w 0x1b9c1a580830292 0x20a029c007197e 0xe40294055800e 0x740208145009a)) (q (w 0x1b9c070896280a7 0xe4020804d00a6 0x1cc201cc01d028a 0x231418584f300a2) (w 0x2cec1b8802b174e 0x251416380ff03b2 0x1d432686c50cb6 0x25ec13e82dd18d2))) (q (q (w 0x51410e8c4d066a 0xc9401d803501a2 0x162015c039003a 0x1dec020cba90096) (w 0x7f2015c01d0056 0xac01c801d028a 0x8a00ec00703de 0x115c1f2845d014e)) (q (w 0x11f41c28b7f00d6 0xec3e987690f8a 0xae00380fd003a 0x3374018808508f9) (w 0x7407e802b0a7e 0x76429882cc8057 0xe142b6821d0a4a 0x8c068801e8063))))) (q (q (q (q (w 0x234018839119a6 0x3374003803b003a 0xae00e802b19b2 0x1e41c2892b0be5) (w 0x1c015801d057e 0x3372015c01d19b2 0xae0158039803a 0x249409383eb06b9)) (q (w 0xfc16f404b88e2 0x1c1eb803c809b 0x115c20581f4807b 0x17bc1c28b7f0ad6) (w 0xac028c03b07d2 0x1c00e856d01fa 0x16618781d080a7 0x1ac34c86070219))) (q (q (w 0x2ee41df8033093e 0xcc40118c990856 0x1c1402c804707fe 0xdb401d886f01f6) (w 0x14c00e803f043a 0x7c02240338056 0x1c141e78010808b 0x1f043e5859b01f6)) (q (w 0x11443787c50e86 0xcc01f83910046 0x46003801d01fa 0x14644ce4033809a) (w 0x1cc41e0800e807f 0x1094213849d0a6a 0x12422e81091002 0x1ac273869b00da)))) (q (q (q (w 0x7c0258c430de6 0xe141968045164e 0x150c00e803b007a 0x1c2f780230722) (w 0x156c01f8514801f 0xfe1df834f0ab2 0x8c5e889991136 0x166c01b4045800e)) (q (w 0x1b34007804501f6 0x1a3c06886250cb6 0xe4401189e70c46 0xac00e80110066) (w 0x1032007c0070076 0x2e4c16e899d03b2 0x8c068800f03a2 0xac00e803b0022))) (q (q (w 0x2d8c1c289ea801f 0x1bec49980fd0046 0x17bc07f871901f6 0x3c003803b0ec2) (w 0x190c0108cba8023 0x246c18e825501ee 0x2cfc611833101f6 0xec254802c8043)) (q (w 0x845b1402d800e 0x1032010c03b017e 0xffc0ec833105ba 0x1d842f7856b16b2) (w 0x15b426b802d0042 0x74007836d0056 0xb600380110076 0x8601d84d70041)))))) (q (q (q (q (q (w 0xc241df807301d9 0xcc40108b931942 0xdb401d8b63167e 0xfc4da4021803a) (w 0x243c45380211136 0x4401685ef0722 0xac00e803b001e 0x1174053400f800e)) (q (w 0x15b4028401187ca 0x7407e87bf000e 0x1d8a010c02b001e 0x84007803b009a) (w 0x1ba4035804e8043 0x8c01e847d16fe 0x3ec1c887070fb2 0x1efc39280070076))) (q (q (w 0x3c01580fd01fe 0x10c206402d8042 0x2dfc084872505d6 0x1d1c27383f108ba) (w 0xe140368c430fb6 0x1efc003832d0a86 0x279c312861d0d9a 0xf401186e901a2)) (q (w 0x3c01d87630bde 0x84015802d003a 0xf404d400f800e 0x5141b6897b06e2) (w 0xac00e80218076 0xec642400f801e 0x7466a402b801e 0x1de2019c00f005b)))) (q (q (q (w 0xe443c28023003e 0x1c007877b0056 0x7c0108032803f 0xffc3c2401f803a) (w 0x175c16e857d0662 0x149c3c3897f0bba 0x17bc28e88611886 0x1b343bc8007070a)) (q (w 0x7c2b6877b0c4a 0x74007828f0066 0x11f43bc401f8076 0x4f40a080fd00d6) (w 0x104007802b003e 0x2392007c00f0ef6 0xe1428e802913d2 0xc4c2b5401f800e))) (q (q (w 0xec1c28a15003e 0xe400e856d001e 0x14fc3bf87f4803f 0x20b407e81370286) (w 0x1ac0ec817116fe 0x14842588b6309ca 0x122c1bd88e50096 0xe1400484f90a7a)) (q (w 0x741b6802d0076 0x1c007801f0bde 0x384049401f8072 0x861e9803b02e2) (w 0x1f428c8b6912f1 0x317c26f8c8d133a 0xf4c00e803b03fa 0xbc0108007001e))))) (q (q (q (q (w 0x7c00783d3164e 0x1c255400f800e 0x7e00384ae803b 0x26ea010c0070779) (w 0x1c4fa4023800e 0xae00385b08053 0x283a016c0071745 0x1c222402f800e)) (q (w 0xde00380668067 0x88201cc00712fd 0x1c101403f800e 0x10e003869e8083) (w 0x11ca003c0070725 0x2022c3d3156a 0x122c2464047801e 0x71400f802f0d76))) (q (q (w 0x3c3c5401f87a6 0x12600787f2805f 0x2dc407e814d0f89 0x3f408d404b909e) (w 0xc61c2803108f2 0x1f1a026c72b0f8a 0x13429f872d0062 0x335410e80d10152)) (q (w 0xfa018c25d0036 0x163c273857900fa 0x3374201838508f2 0x1294025872b0432) (w 0x2a01fccd5008e 0x1c2a005c029073a 0xfc13e8285081e 0x122c3e34029808e)))) (q (q (q (w 0x11e466e403f80ae 0x3354252872d007e 0x11c005825d0036 0xa14207870c807f) (w 0xa429f803f04fa 0x3364018801b0016 0x194024804704ba 0x2466e400b801e)) (q (w 0x11dc27340098016 0x2466e83850672 0x1ac00840098ada 0xe1423e8b7f0236) (w 0x11c00480248017 0x279c07e800a8013 0xa64df842e8023 0xefc24e8c430071))) (q (q (w 0x319426d85e08063 0x188c3478031131a 0xa43c383850022 0x97400d80470012) (w 0xc62b6877b0ef2 0x25bc09389d518c9 0xa41c2848b0a3a 0x2c9c01887790ada)) (q (w 0x1e9a018c0470012 0x2c31280fd0cb6 0x2e3cd87db0022 0x199413e8a6d005d) (w 0x197c41185cf0c0a 0x2a8463283170aa2 0x122c12e801b0686 0xe1428e8047164e))))))) (q (q (q (q (q (q (w 0x76400581f50012 0x15b4014800f16b2 0x11c5938031043a 0x2e004825d0036) (w 0x19740d5860300e1 0x87420682c706ee 0x2674551401181a2 0x440ec81f10bb2)) (q (w 0x1b542bb82e90c02 0x2b414c86870d32 0x1f043df87c50e0a 0x2441728b270e86) (w 0x219c13f828304fa 0x1e3412e801b01a2 0xa4007800b0f9a 0x11c00480310ada))) (q (q (w 0x20ea005c047004a 0x974007800b007a 0x3341f1400b8012 0x34430287508023) (w 0x4463889450cbe 0x1de43c687cd05ca 0x514217825d0036 0x75c4a983d3000e)) (q (w 0x240058045164e 0x11c012800f008e 0x260078019000f 0x1e0048003000d) (w 0x10a004c16f010d 0x1bc128400b87c2 0x66003808c8023 0x64014c005008d)))) (q (q (q (w 0x173a00cc0470006 0x2a8413e8c650aa2 0x3040fa8a6d0686 0x2d6428e81d90a4e) (w 0x1dc41728761070a 0x640008b27085e 0x15b4007875b0eb2 0x4012800709ae)) (q (w 0x10bc0094025801e 0x3c3ad80190082 0x401280070eb2 0x60238005001e) (w 0x1c00080290069 0x55400489228003 0x2003c1450256 0x4a400040098586))) (q (q (w 0x2e6c03e818e801f 0x235c1c282090056 0x2e6c2b6800103ce 0x2009c001070a) (w 0x79c000401985fe 0xa60898000804b 0x2015c1110001 0x41c000402f8216)) (q (w 0xd616a80008063 0x201cc3050001 0xc0c000403d85b6 0x260048878807f) (w 0x2020c0f10001 0x2cf400040439162 0x11e5c28000808b 0x2024cc410001))))) (q (q (q (q (w 0x31ac000404b86ea 0x13e46f8000809b 0x2028c3a10001 0x208400040538472) (w 0x166574800080af 0x202dc4170001 0x7cc000405d9866 0x18e496800080bf)) (q (w 0x2032c7550001 0x11ec00040678886 0x1b6140800080d3 0x2037cafd0001) (w 0x335c0004071813e 0x1d6124800080e7 0x822000c1630001 0x10401e818d00fa))) (q (q (w 0xa1c000801a807b 0x10657c883a8003 0x328203bc01319b9 0x9402f82090756) (w 0x942b6890a80bf 0x2a541df813a80f3 0x1d42ad806b172a 0x18e0128063133a)) (q (w 0x1d8403180010f19 0x2c9401e80fd00be 0x4c03b8079004a 0x242a000c02500e2) (w 0x940008061126e 0x600987bf00ee 0x40a2805b0081 0xdc0384001804a)))) (q (q (q (w 0x1efa01bc025197a 0x1400080370026 0xfc02640018002 0x18cc03b4005801a) (w 0x1a006c001004a 0x440aa4007801e 0x9ca005c1450016 0x305c02881af170e)) (q (w 0x9401a80390032 0x11c5cf8a0c8023 0x45c028801d013a 0x1540ef8175182e) (w 0x5ec00f401d87a6 0x2d7c00e8af90012 0xd4100801100da 0x2db45e28073009e))) (q (q (w 0x4c00a856d00ba 0x340008cbd0076 0x2cec0024001804a 0x94032806f0002) (w 0x1842718042800b 0x9c000800500da 0x1fb44e640058002 0x1efa006c79b0f1e)) (q (w 0x365d0800d0132 0x16403785470689 0x9400080051676 0x36006801a800b) (w 0x1e00780070e79 0xe14015802901c5 0x1a9c01c8052801f 0x46018802f0332)))))) (q (q (q (w 0x1244f688310041 0x15c01a804500d2 0x6459d80508027 0x3c008801300ce) (w 0x9400280010376 0x18426184fa802b 0x4400980150033 0x1400081bb001e)) (q (w 0x6ec0044015804a 0xb401940098002 0xe5c011801d02f6 0x23e457c8b3b07a6) (w 0x9400081bb001e 0xb74025800d000a 0x3c02f80090026 0x2cec00281bb00e2))) (q (q (w 0x360008025002a 0x4400380190025 0x1400081bb001e 0x1cf2003c00d004a) (w 0x1c02d800b0012 0x94002800d028a 0x400b8001004e 0x10006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h45 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4167,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3328⟩,⟨Z378,Z1398,Z2370,Z3718⟩,⟨(R u15 Z630 15),Z1534,Z2679,Z3926⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 (R u103 Z1881 103) 117),Z2971,Z4061⟩⟩,⟨⟨(R u65 Z117 65),Z1260,(R (R Z2196 u47 47) u59 59),Z3458⟩,⟨(R u65 Z441 65),Z1426,Z2462,Z3794⟩,⟨Z678,Z1606,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3950 u107 107)⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),Z3016,Z4085⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1299 18),Z2269,Z3521⟩,⟨(R u15 Z513 15),Z1445,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1735 98),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),(R Z3996 u107 107)⟩,⟨Z970,Z2026,Z3111,(R Z4125 u45 45)⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),Z2343,Z3596⟩,⟨Z594,Z1502,Z2634,Z3903⟩,⟨Z793,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),(R Z4040 u45 45)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2057,Z3223,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R u98 Z2145 98),Z3341⟩,⟨(R Z403 u88 88),Z1402,Z2376,Z3745⟩,⟨Z651,Z1539,Z2690,Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 (R u103 Z1894 103) 117),Z2992,Z4065⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2229,Z3464⟩,⟨(R u65 Z449 65),Z1430,Z2479,Z3823⟩,⟨Z701,(R (R Z1630 u31 31) u64 64),Z2773,Z3954⟩,⟨Z917,(R u103 Z1986 103),(R u127 Z3051 127),Z4099⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),Z2304,Z3559⟩,⟨(R u15 Z524 15),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u15 Z779 15),(R u98 Z1740 98),(R u55 Z2863 55),Z4006⟩,⟨(R u18 Z982 18),(R u103 Z2040 103),(R Z3119 u128 128),(R Z4130 u45 45)⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2356,Z3616⟩,⟨Z601,Z1509,(R Z2641 u119 119),Z3909⟩,⟨Z815,(R u34 Z1813 34),Z2942,Z4044⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z2086 u45 45),(R (R Z3227 u125 125) u128 128),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1197,(R u98 Z2154 98),Z3432⟩,⟨(R u1 Z408 1),Z1407,(R u127 (R u103 Z2416 103) 127),Z3759⟩,⟨Z663,Z1545,Z2697,Z3938⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),Z2998,Z4072⟩⟩,⟨⟨Z158,Z1277,Z2240,Z3489⟩,⟨Z459,Z1437,(R Z2486 u128 128),Z3835⟩,⟨Z718,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u117 Z2783 117),Z3959⟩,⟨(R u87 Z949 87),(R u103 Z1999 103),(R Z3068 u107 107),(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2315,Z3578⟩,⟨(R u15 Z531 15),Z1479,(R u55 Z2601 55),Z3876⟩,⟨(R u15 Z783 15),Z1754,Z2897,Z4012⟩,⟨(R u82 Z1000 82),(R u103 Z2044 103),Z3177,Z4134⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1387,Z2361,Z3632⟩,⟨Z612,Z1515,(R Z2646 u119 119),Z3915⟩,⟨Z819,(R u98 Z1829 98),(R Z2959 u125 125),Z4049⟩,⟨(R u18 Z1083 18),Z2109,Z3317,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,(R u98 Z2161 98),Z3445⟩,⟨(R u1 Z426 1),Z1421,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨(R Z667 u79 79),Z1549,(R u117 Z2736 117),Z3944⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z3007,Z4077⟩⟩,⟨⟨Z187,Z1285,Z2265,Z3496⟩,⟨Z497,Z1441,(R Z2538 u97 97),Z3849⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2793,Z3986⟩,⟨(R u87 Z961 87),(R (R u103 Z2008 103) u119 119),(R (R Z3093 u59 59) u64 64),(R Z4121 u107 107)⟩⟩,⟨⟨Z244,(R u82 Z1334 82),(R Z2327 u125 125),Z3589⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1497 u95 95) u125 125),Z2624,Z3895⟩,⟨(R u15 Z787 15),(R u103 Z1779 103),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4034⟩,⟨Z1023,Z2051,(R (R Z3199 u61 61) u64 64),Z4139⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R Z1392 u95 95),Z2365,Z3641⟩,⟨Z616,Z1529,Z2656,Z3921⟩,⟨Z823,(R u98 Z1839 98),(R Z2964 u125 125),(R Z4055 u45 45)⟩,⟨(R u18 Z1094 18),(R (R Z2116 u97 97) u107 107),Z3323,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),(R u34 Z2132 34),Z3333⟩,⟨(R Z400 u88 88),Z1399,Z2371,Z3719⟩,⟨(R u15 Z632 15),Z1535,Z2680,(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 Z1886 117),Z2972,Z4062⟩⟩,⟨⟨(R u65 Z118 65),Z1262,Z2223,Z3460⟩,⟨(R u65 Z443 65),Z1427,Z2466,Z3816⟩,⟨Z694,Z1617,(R (R u117 Z2751 117) u125 125),(R Z3951 u45 45)⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3017,Z4091⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1302 18),(R Z2271 u107 107),Z3524⟩,⟨(R u15 Z518 15),Z1447,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1736 98),Z2859,(R Z3997 u45 45)⟩,⟨(R u18 Z972 18),Z2029,Z3112,(R Z4126 u45 45)⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2345,Z3613⟩,⟨Z597,Z1503,Z2635,Z3904⟩,⟨Z795,(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),Z4041⟩,⟨(R u117 Z1058 117),Z2063,(R (R Z3224 u125 125) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R u98 Z2148 98),Z3385⟩,⟨(R Z404 u88 88),Z1403,Z2377,Z3746⟩,⟨Z652,Z1540,Z2691,Z3934⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 Z1898 117),Z2994,(R Z4068 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,Z2230,Z3465⟩,⟨(R u65 Z450 65),Z1432,(R Z2482 u128 128),Z3824⟩,⟨Z711,(R (R Z1631 u31 31) u64 64),(R Z2776 u53 53),Z3955⟩,⟨Z937,(R u103 Z1988 103),(R u127 Z3055 127),Z4101⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2307,Z3572⟩,⟨(R u15 Z525 15),(R (R Z1471 u31 31) u61 61),Z2594,Z3873⟩,⟨(R u15 Z780 15),(R u98 Z1742 98),(R u55 Z2865 55),Z4009⟩,⟨(R u18 Z983 18),(R u103 Z2041 103),(R Z3120 u128 128),(R Z4131 u45 45)⟩⟩,⟨⟨Z300,Z1371,Z2357,Z3618⟩,⟨Z605,Z1510,(R Z2642 u119 119),Z3911⟩,⟨Z816,(R u98 Z1826 98),Z2947,Z4046⟩,⟨(R u117 Z1069 117),Z2096,(R Z3229 u128 128),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1199,(R u98 Z2157 98),Z3434⟩,⟨(R u1 Z411 1),Z1412,(R u127 (R u103 Z2422 103) 127),Z3760⟩,⟨Z664,Z1546,Z2699,Z3939⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),Z3001,Z4073⟩⟩,⟨⟨Z172,Z1280,Z2242,Z3491⟩,⟨(R Z483 u2 2),Z1438,Z2488,Z3837⟩,⟨Z719,(R (R Z1655 u95 95) u128 128),(R u117 Z2787 117),Z3960⟩,⟨(R u87 Z950 87),(R u103 Z2002 103),Z3071,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R Z2323 u125 125),Z3579⟩,⟨Z541,Z1481,(R u55 Z2606 55),Z3878⟩,⟨(R u15 Z784 15),Z1766,(R (R Z2906 u119 119) u128 128),Z4013⟩,⟨(R u82 Z1011 82),(R u103 Z2045 103),Z3196,Z4135⟩⟩,⟨⟨(R u87 Z329 87),(R Z1388 u95 95),Z2362,Z3635⟩,⟨Z613,Z1516,Z2647,Z3916⟩,⟨Z820,(R u98 Z1836 98),(R Z2960 u125 125),Z4050⟩,⟨(R u18 Z1087 18),(R (R Z2111 u97 97) u107 107),Z3318,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,(R (R Z2191 u47 47) u59 59),Z3451⟩,⟨(R u65 Z434 65),Z1423,(R (R Z2458 u47 47) u64 64),Z3765⟩,⟨(R Z668 u79 79),Z1550,(R u117 Z2745 117),Z3945⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3010,Z4078⟩⟩,⟨⟨(R Z189 u66 66),Z1286,Z2266,Z3498⟩,⟨Z498,Z1442,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R (R u15 Z746 15) u47 47),(R u34 (R u1 Z1668 1) 34),Z2794,Z3988⟩,⟨(R u87 Z962 87),(R (R u103 Z2009 103) u119 119),(R (R Z3094 u59 59) u64 64),(R Z4122 u107 107)⟩⟩,⟨⟨Z249,Z1337,(R Z2328 u125 125),Z3591⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2628,Z3896⟩,⟨Z790,(R u103 Z1791 103),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4035⟩,⟨(R (R Z1046 u23 23) u53 53),Z2052,(R (R Z3200 u61 61) u64 64),Z4140⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R Z1393 u95 95),Z2367,Z3651⟩,⟨Z617,Z1530,Z2664,Z3923⟩,⟨(R Z824 u79 79),(R u98 Z1840 98),Z2965,Z4056⟩,⟨(R u82 Z1107 82),Z2117,Z3324,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1167 87),(R u34 Z2135 34),Z3337⟩,⟨Z401,Z1400,Z2374,Z3722⟩,⟨(R Z643 u45 45),Z1536,Z2681,(R Z3930 u45 45)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 (R u103 Z1892 103) 117),Z2978,Z4063⟩⟩,⟨⟨(R u65 Z125 65),Z1264,Z2224,Z3462⟩,⟨(R u65 Z446 65),Z1428,Z2472,Z3817⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3952⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R u127 Z3045 127),Z4095⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),(R Z2273 u107 107),Z3525⟩,⟨(R u15 Z519 15),Z1453,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z777,(R u98 Z1737 98),(R u55 Z2860 55),(R Z3998 u45 45)⟩,⟨(R u18 Z974 18),Z2031,Z3113,(R Z4127 u45 45)⟩⟩,⟨⟨Z293,(R (R Z1367 u31 31) u59 59),(R Z2351 u45 45),Z3614⟩,⟨Z598,Z1504,Z2636,(R Z3907 u107 107)⟩,⟨Z796,(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z4042⟩,⟨(R u87 Z1063 87),Z2064,(R (R Z3225 u125 125) u128 128),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2151 98),Z3395⟩,⟨(R Z405 u88 88),Z1404,Z2380,Z3756⟩,⟨Z653,Z1541,Z2692,Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z2995,(R Z4069 u45 45)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2233,Z3467⟩,⟨(R u65 Z452 65),Z1433,(R Z2484 u128 128),Z3830⟩,⟨Z716,Z1644,(R u117 Z2781 117),Z3957⟩,⟨(R Z940 u23 23),(R u103 Z1989 103),(R u127 Z3057 127),(R (R Z4114 u45 45) u107 107)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2309,Z3574⟩,⟨(R u15 Z529 15),(R (R Z1473 u31 31) u61 61),(R u55 Z2595 55),Z3874⟩,⟨(R u15 Z781 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2866 55),Z4010⟩,⟨(R u82 Z998 82),(R u103 Z2042 103),(R Z3122 u128 128),(R Z4132 u45 45)⟩⟩,⟨⟨(R u15 Z302 15),Z1375,Z2358,Z3619⟩,⟨Z607,Z1513,(R Z2643 u119 119),Z3912⟩,⟨Z817,(R u98 Z1827 98),Z2948,Z4047⟩,⟨(R u18 Z1077 18),Z2097,(R u127 Z3258 127),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1200,(R u98 Z2158 98),Z3437⟩,⟨(R u1 Z414 1),Z1413,Z2435,Z3762⟩,⟨(R Z665 u79 79),Z1547,(R u117 Z2732 117),Z3941⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z3003,Z4075⟩⟩,⟨⟨Z184,Z1282,Z2261,Z3493⟩,⟨Z486,Z1439,(R Z2511 u53 53),Z3840⟩,⟨Z720,(R (R (R Z1656 u88 88) u95 95) u128 128),(R u117 Z2788 117),Z3983⟩,⟨Z952,(R (R u103 Z2005 103) u119 119),Z3087,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R Z2325 u125 125),Z3582⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),(R u55 Z2613 55),Z3879⟩,⟨(R u15 Z785 15),(R Z1769 u39 39),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4014⟩,⟨(R u82 Z1012 82),(R u103 Z2046 103),Z3197,Z4137⟩⟩,⟨⟨(R u103 Z330 103),(R Z1389 u95 95),Z2363,Z3637⟩,⟨Z614,Z1527,Z2652,Z3917⟩,⟨Z821,(R u98 Z1837 98),(R Z2961 u125 125),Z4051⟩,⟨(R u18 Z1088 18),(R (R Z2112 u97 97) u107 107),Z3319,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1248,(R (R Z2193 u47 47) u59 59),Z3452⟩,⟨(R u65 Z437 65),Z1424,(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨(R Z670 u79 79),Z1551,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3946⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),Z3013,(R Z4081 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1287,Z2267,Z3500⟩,⟨(R Z510 u66 66),Z1443,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2805,Z3991⟩,⟨Z963,(R (R u103 Z2010 103) u119 119),(R (R Z3096 u59 59) u64 64),(R Z4123 u107 107)⟩⟩,⟨⟨Z262,Z1341,Z2329,Z3593⟩,⟨Z588,Z1500,Z2629,Z3899⟩,⟨Z791,(R (R Z1796 u97 97) u107 107),Z2912,Z4036⟩,⟨(R u87 Z1051 87),Z2054,(R (R Z3201 u61 61) u64 64),Z4142⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1394,Z2368,Z3697⟩,⟨Z618,Z1532,Z2670,Z3924⟩,⟨(R Z825 u79 79),(R u98 Z1841 98),Z2966,Z4058⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3325,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u34 Z2137 34),Z3339⟩,⟨(R Z402 u88 88),Z1401,Z2375,Z3724⟩,⟨Z650,Z1538,Z2682,Z3931⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1893 103),Z2991,Z4064⟩⟩,⟨⟨(R u65 Z126 65),Z1265,Z2228,Z3463⟩,⟨(R u65 Z447 65),Z1429,Z2476,Z3818⟩,⟨Z700,(R (R Z1629 u31 31) u64 64),Z2753,Z3953⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),(R u127 Z3049 127),Z4097⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1305 18),Z2303,Z3553⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u15 Z778 15),(R u98 Z1739 98),(R u55 Z2862 55),Z4000⟩,⟨(R u18 Z981 18),(R u103 Z2039 103),(R Z3118 u128 128),(R Z4129 u45 45)⟩⟩,⟨⟨(R Z296 u66 66),Z1369,(R Z2354 u45 45),Z3615⟩,⟨Z599,Z1508,Z2640,(R Z3908 u45 45)⟩,⟨Z814,(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z4043⟩,⟨(R u117 (R u87 Z1064 87) 117),Z2067,(R (R Z3226 u125 125) u128 128),Z4149⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1196,(R u98 Z2152 98),Z3417⟩,⟨Z406,Z1406,(R u127 Z2411 127),Z3758⟩,⟨Z654,Z1542,Z2696,Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2997,Z4070⟩⟩,⟨⟨(R u65 Z130 65),Z1274,Z2235,Z3488⟩,⟨Z455,Z1436,(R Z2485 u128 128),Z3833⟩,⟨Z717,(R (R Z1653 u88 88) u95 95),(R u117 Z2782 117),Z3958⟩,⟨(R u87 Z948 87),(R u103 Z1993 103),(R u127 Z3062 127),(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),Z2313,Z3575⟩,⟨(R u15 Z530 15),Z1478,(R u55 Z2600 55),Z3875⟩,⟨(R u15 Z782 15),Z1746,(R u55 Z2869 55),Z4011⟩,⟨(R u82 Z999 82),(R u103 Z2043 103),(R Z3123 u128 128),Z4133⟩⟩,⟨⟨(R u15 Z305 15),Z1381,Z2359,Z3620⟩,⟨Z611,Z1514,(R Z2645 u119 119),Z3914⟩,⟨Z818,(R u98 Z1828 98),Z2952,Z4048⟩,⟨(R u18 Z1082 18),Z2100,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R u98 Z2160 98),Z3439⟩,⟨(R u1 Z424 1),Z1420,Z2446,Z3763⟩,⟨(R Z666 u79 79),Z1548,(R u117 Z2733 117),Z3942⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z3004,Z4076⟩⟩,⟨⟨Z185,Z1283,Z2262,Z3495⟩,⟨Z488,Z1440,(R u117 Z2525 117),Z3841⟩,⟨Z722,(R (R (R Z1657 u88 88) u95 95) u128 128),(R u117 Z2789 117),Z3984⟩,⟨(R u87 Z960 87),(R (R u103 Z2007 103) u119 119),(R (R Z3092 u59 59) u64 64),(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R Z2326 u125 125),Z3585⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1496 u95 95) u125 125),Z2623,Z3881⟩,⟨(R u15 Z786 15),(R u103 Z1778 103),(R (R Z2908 u88 88) u119 119),Z4016⟩,⟨(R Z1021 u88 88),(R u103 Z2047 103),(R (R Z3198 u61 61) u64 64),Z4138⟩⟩,⟨⟨(R u87 Z332 87),(R Z1390 u95 95),Z2364,Z3639⟩,⟨Z615,Z1528,Z2655,Z3918⟩,⟨Z822,(R u98 Z1838 98),(R Z2963 u125 125),(R Z4054 u107 107)⟩,⟨(R u18 Z1089 18),(R (R Z2114 u97 97) u107 107),Z3321,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1259,(R (R Z2195 u47 47) u59 59),Z3456⟩,⟨(R u65 Z440 65),Z1425,(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z671,Z1552,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3947⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),Z3015,(R Z4083 u45 45)⟩⟩,⟨⟨(R Z191 u66 66),Z1288,Z2268,Z3505⟩,⟨Z512,Z1444,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2811 55) 63),(R Z3995 u107 107)⟩,⟨Z967,Z2011,Z3099,(R Z4124 u45 45)⟩⟩,⟨⟨Z275,(R (R Z1363 u31 31) u59 59),Z2341,Z3595⟩,⟨Z590,Z1501,Z2630,Z3901⟩,⟨Z792,Z1799,Z2922,(R Z4039 u107 107)⟩,⟨(R u87 Z1052 87),Z2055,Z3221,Z4145⟩⟩,⟨⟨Z356,Z1395,Z2369,Z3716⟩,⟨(R u15 Z621 15),Z1533,Z2678,Z3925⟩,⟨(R Z827 u79 79),(R u103 Z1880 103),Z2969,Z4059⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3327,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
