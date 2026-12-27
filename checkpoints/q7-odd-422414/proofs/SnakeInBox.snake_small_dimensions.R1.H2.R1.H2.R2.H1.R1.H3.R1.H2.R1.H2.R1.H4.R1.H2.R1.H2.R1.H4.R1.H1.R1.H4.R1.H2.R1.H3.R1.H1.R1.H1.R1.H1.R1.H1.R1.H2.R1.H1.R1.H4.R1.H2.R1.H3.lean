import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s1319548 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58829979639883) (lf 3309867) (lf 9518817198302440800262)) (node (lf 118209782145171) (lf 16443449557) (lf 3219847) (lf 118209782145171)) (node (lf 8486285992611741450374) (lf 123709622460577) (lf 15033811040) (lf 8486285992611741450374)) (node (lf 100617260679318) (lf 16175169744) (lf 131956428636256) (lf 100617260679318))) (node (node (lf 900812294652502150) (lf 12322785372643846045710) (lf 3457359) (lf 900812294652502150)) (node (lf 102814874558611) (lf 66526426882073) (lf 136349106503696) (lf 102814874558611)) (node (lf 129205167055019) (lf 1908965) (lf 15436529766) (lf 129205167055019)) (node (lf 12685107379) (lf 8121131061) (lf 136355548954736) (lf 12685107379))) (node (node (lf 96216999387271) (lf 62128917192721) (lf 3490145) (lf 96216999387271)) (node (lf 53328528744465) (lf 51133398278219) (lf 113260167282716) (lf 53328528744465)) (node (lf 62125695672337) (lf 62129454243913) (lf 16644522104) (lf 62125695672337)) (node (lf 12617973920) (lf 1990843) (lf 12617973920) (lf 12617973920))) (node (node (lf 10134659219) (lf 63228026200147) (lf 3441009) (lf 10134659219)) (node (lf 1384611) (lf 6241820701) (lf 14630469667) (lf 1384611)) (node (lf 7852171285) (lf 15772442795) (lf 15369683030) (lf 7852171285)) (node (lf 118211393167559) (lf 3547567) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1335435) (lf 1053962173398221003) (lf 3244349) (lf 1335435)) (node (lf 1253401) (lf 1540279456911474710) (lf 3441021) (lf 1253401)) (node (lf 3825606697) (lf 123709555343520) (lf 15704899690) (lf 3825606697)) (node (lf 12416639157) (lf 1666395641519816754) (lf 15705350250) (lf 12416639157))) (node (node (lf 9597722763) (lf 114912858267791) (lf 3473751) (lf 9597722763)) (node (lf 1286173) (lf 123709622509781) (lf 12483493912) (lf 1286173)) (node (lf 3288703019) (lf 57731273482311) (lf 16644489336) (lf 3288703019)) (node (lf 4094074909) (lf 2039929) (lf 4094074909) (lf 4094074909))) (node (node (lf 113811198697607) (lf 132505178595529) (lf 3359079) (lf 113811198697607)) (node (lf 10805780625) (lf 1558295504352788506) (lf 126454307012636) (lf 10805780625)) (node (lf 1378130076700524562) (lf 66528037642281) (lf 117661569302606) (lf 1378130076700524562)) (node (lf 680003) (lf 7852499005) (lf 680003) (lf 680003))) (node (node (lf 14161240211) (lf 63228026183699) (lf 3359091) (lf 14161240211)) (node (lf 1876137) (lf 123709890863261) (lf 15704809578) (lf 1876137)) (node (lf 12685090997) (lf 7584194637) (lf 136353804124246) (lf 12685090997)) (node (lf 118211393151111) (lf 3359007) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 4764852231) (lf 14832738507) (lf 3178821) (lf 4764852231)) (node (lf 101715631349911) (lf 118761685926086) (lf 3383707) (lf 101715631349911)) (node (lf 15637749927) (lf 106994141352965631956762658) (lf 1523894) (lf 15637749927)) (node (lf 136901614297257) (lf 16443662515) (lf 128658296356966) (lf 136901614297257))) (node (node (lf 13624270987) (lf 113813011087502) (lf 3473755) (lf 13624270987)) (node (lf 221199) (lf 136903762043081) (lf 15369175064) (lf 221199)) (node (lf 15906218155) (lf 1612345298024710182) (lf 14631256154) (lf 15906218155)) (node (lf 12685107373) (lf 1693419987324829752) (lf 12685107373) (lf 12685107373))) (node (node (lf 44531361898509) (lf 132506252353741) (lf 3539303) (lf 44531361898509)) (node (lf 352291) (lf 1810525) (lf 1425443) (lf 352291)) (node (lf 133603213631667) (lf 8855486620552901755048) (lf 15369617486) (lf 133603213631667)) (node (lf 1745097) (lf 208914457788476) (lf 1745097) (lf 1745097))) (node (node (lf 46731190542357) (lf 133605092909203) (lf 3375481) (lf 46731190542357)) (node (lf 1368103) (lf 995415378645057692) (lf 16643981347) (lf 1368103)) (node (lf 101717107957927) (lf 1080994218402152652) (lf 126458467762266) (lf 101717107957927)) (node (lf 15638012103) (lf 3178789) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 11208417415) (lf 15906611405) (lf 3211591) (lf 11208417415)) (node (lf 6107144219) (lf 1777753) (lf 113259361976336) (lf 6107144219)) (node (lf 102816082665643) (lf 827491) (lf 14631223386) (lf 102816082665643)) (node (lf 16711622825) (lf 8121131123) (lf 131957099724906) (lf 16711622825))) (node (node (lf 1140973575) (lf 62127843434513) (lf 3375457) (lf 1140973575)) (node (lf 6509830169) (lf 136903762026649) (lf 10940022812) (lf 6509830169)) (node (lf 96218677297294) (lf 1044962122311188646) (lf 15436562534) (lf 96218677297294)) (node (lf 851282596235411612) (lf 136905573990584) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 936828446616682632) (lf 8265082710607389065360) (lf 3539307) (lf 936828446616682632)) (node (lf 1400995) (lf 6241869853) (lf 1523747) (lf 1400995)) (node (lf 3825639475) (lf 1630362445917470794) (lf 133054732320846) (lf 3825639475)) (node (lf 47834058006599) (lf 3350935) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 47830433718279) (lf 14564368595) (lf 3473785) (lf 47830433718279)) (node (lf 127005875314855) (lf 1585320401323032608) (lf 1425475) (lf 127005875314855)) (node (lf 828762948696850582) (lf 1657386792527724592) (lf 136354072559706) (lf 828762948696850582)) (node (lf 15638012041) (lf 3309861) (lf 15638012041) (lf 15638012041))))) (node (node (node (node (lf 1204359) (lf 58829979607051) (lf 3211569) (lf 1204359)) (node (lf 118209782145159) (lf 16443482325) (lf 3375485) (lf 118209782145159)) (node (lf 8486322021408760414342) (lf 123709823844560) (lf 1425509) (lf 8486322021408760414342)) (node (lf 1515577) (lf 16175136976) (lf 133055940280416) (lf 1515577))) (node (node (lf 1138699) (lf 1504246261309063182) (lf 3359063) (lf 1138699)) (node (lf 102814874558603) (lf 66526963769417) (lf 10939990040) (lf 102814874558603)) (node (lf 129204361715851) (lf 1941733) (lf 15704965226) (lf 129204361715851)) (node (lf 12685107371) (lf 136905641320629) (lf 136355683172466) (lf 12685107371))) (node (node (lf 113809185431687) (lf 123709085573325) (lf 3514795) (lf 113809185431687)) (node (lf 10805813401) (lf 1558296054712647754) (lf 119857237147676) (lf 10805813401)) (node (lf 62125695639569) (lf 62129454243881) (lf 14630469699) (lf 62125695639569)) (node (lf 1540256) (lf 1925339) (lf 1540256) (lf 1540256))) (node (node (lf 10403111059) (lf 63227623530515) (lf 3457393) (lf 10403111059)) (node (lf 1417379) (lf 123709890978005) (lf 15033720928) (lf 1417379)) (node (lf 12416622771) (lf 1062978719843958954) (lf 128657222615126) (lf 12416622771)) (node (lf 113812943986823) (lf 3383707) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 1335443) (lf 1053962173263995018) (lf 3277117) (lf 1335443)) (node (lf 48932092846101) (lf 12617969311018801217558) (lf 3473789) (lf 48932092846101)) (node (lf 7046832169) (lf 1859683) (lf 16107552880) (lf 7046832169)) (node (lf 12416639145) (lf 1666395641519685682) (lf 16108003440) (lf 12416639145))) (node (node (lf 11476770955) (lf 114363102478534) (lf 3359067) (lf 11476770955)) (node (lf 85837127663781805736280084) (lf 136903762043093) (lf 113259898847256) (lf 85837127663781805736280084)) (node (lf 4094042157) (lf 1612345848116297798) (lf 1523779) (lf 4094042157)) (node (lf 4094009373) (lf 1693419988130267224) (lf 4094009373) (lf 4094009373))) (node (node (lf 783705509597364358) (lf 132506252353743) (lf 3408231) (lf 783705509597364358)) (node (lf 15100813465) (lf 14832853203) (lf 131951865233436) (lf 15100813465)) (node (lf 102816619602099) (lf 136905372803303) (lf 119860592590926) (lf 102816619602099)) (node (lf 811075) (lf 208914994790492) (lf 811075) (lf 811075))) (node (node (lf 14161436819) (lf 120410953392339) (lf 3391859) (lf 14161436819)) (node (lf 1482925) (lf 1008927827197329612) (lf 16107462768) (lf 1482925)) (node (lf 12416622741) (lf 7584194605) (lf 123159932829786) (lf 12416622741)) (node (lf 1035941177416278150) (lf 3440927) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 10134610055) (lf 15906480331) (lf 3195205) (lf 10134610055)) (node (lf 119307817394327) (lf 118761685926038) (lf 11678122000) (lf 119307817394327)) (node (lf 15637881001) (lf 1053968771944571042) (lf 1491011) (lf 15637881001)) (node (lf 12416622745) (lf 16309313715) (lf 131956831289446) (lf 12416622745))) (node (node (lf 15944059559947) (lf 1712209) (lf 3490139) (lf 15944059559947)) (node (lf 1288047087359016974) (lf 136903762043033) (lf 131951596797976) (lf 1288047087359016974)) (node (lf 15906349229) (lf 128108608413863) (lf 15033909344) (lf 15906349229)) (node (lf 12685107357) (lf 136904835801273) (lf 12685107357) (lf 12685107357))) (node (node (lf 44533509398537) (lf 132505178579089) (lf 3359083) (lf 44533509398537)) (node (lf 417827) (lf 6510321755) (lf 1425571) (lf 417827)) (node (lf 133602945163411) (lf 9150634525732254580904) (lf 126457662455886) (lf 133602945163411)) (node (lf 1745101) (lf 3162371) (lf 1745101) (lf 1745101))) (node (node (lf 1237015) (lf 1089990970819895442) (lf 3408249) (lf 1237015)) (node (lf 100617059377319) (lf 1843297) (lf 16644333688) (lf 100617059377319)) (node (lf 101717107957911) (lf 1067481769849749676) (lf 128657491050586) (lf 101717107957911)) (node (lf 14564335817) (lf 3195173) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 13355901063) (lf 14832738445) (lf 3359055) (lf 13355901063)) (node (lf 50029725442067) (lf 66526963769431) (lf 119856431841296) (lf 50029725442067)) (node (lf 96218878664843) (lf 893029) (lf 15033876576) (lf 96218878664843)) (node (lf 16711622809) (lf 7852679253) (lf 133056611369066) (lf 16711622809))) (node (node (lf 5301739535) (lf 62127843418129) (lf 3408225) (lf 5301739535)) (node (lf 6509830161) (lf 136904298930377) (lf 11678220316) (lf 6509830161)) (node (lf 11745444006) (lf 127008761233574) (lf 15704997994) (lf 11745444006)) (node (lf 12685090977) (lf 136904768684216) (lf 12685090977) (lf 12685090977))) (node (node (lf 936836693155233932) (lf 8855378520966094717072) (lf 3285391) (lf 936836693155233932)) (node (lf 1466531) (lf 6510321749) (lf 1523875) (lf 1466531)) (node (lf 4094074931) (lf 1630362445917470762) (lf 136353267253326) (lf 4094074931)) (node (lf 56630687948871) (lf 3449251) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 100615582834835) (lf 14832804051) (lf 3506553) (lf 100615582834835)) (node (lf 100617059360903) (lf 1585320401054597152) (lf 13825851470) (lf 100617059360903)) (node (lf 101167352135846) (lf 1657386792259289136) (lf 15369764960) (lf 101167352135846)) (node (lf 1663051) (lf 3326245) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1335431) (lf 113813212455051) (lf 3162419) (lf 1335431)) (node (lf 819738705199775878) (lf 9003002018649834406036) (lf 3391869) (lf 819738705199775878)) (node (lf 1384489) (lf 123709823844512) (lf 1876142) (lf 1384489)) (node (lf 66524279119897) (lf 1990771) (lf 136354475212896) (lf 66524279119897))) (node (node (lf 5033385995) (lf 1504246261309030414) (lf 3408215) (lf 5033385995)) (node (lf 120409073868947) (lf 66526963769369) (lf 11678187544) (lf 120409073868947)) (node (lf 8633913990596238000266) (lf 2007269) (lf 16107618416) (lf 8633913990596238000266)) (node (lf 846779546229620890) (lf 136905641074869) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 113811198713999) (lf 132505178595533) (lf 3162467) (lf 113811198713999)) (node (lf 10805813393) (lf 1558296054712647706) (lf 123155772080156) (lf 10805813393)) (node (lf 1369121227708629008) (lf 66527500754985) (lf 16241279043) (lf 1369121227708629008)) (node (lf 1507488) (lf 1925307) (lf 1507488) (lf 1507488))) (node (node (lf 12013723795) (lf 63228026216531) (lf 3482023) (lf 12013723795)) (node (lf 1417385) (lf 123709890977997) (lf 1876131) (lf 1417385)) (node (lf 12685058227) (lf 1941613) (lf 131955757547606) (lf 12685058227)) (node (lf 127008023060679) (lf 3522841) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 89070240874630) (lf 1679437) (lf 3350935) (lf 89070240874630)) (node (lf 84628054252200188107210772) (lf 1540279456911376406) (lf 3506557) (lf 84628054252200188107210772)) (node (lf 89464347826477860678582280) (lf 63229100089443) (lf 16241770610) (lf 89464347826477860678582280)) (node (lf 12416639129) (lf 1666395090623021106) (lf 16242221170) (lf 12416639129))) (node (node (lf 10403045515) (lf 114363102478478) (lf 3391835) (lf 10403045515)) (node (lf 85837127663781805736280076) (lf 123709622509769) (lf 117657945423896) (lf 85837127663781805736280076)) (node (lf 12684992683) (lf 1612345848116297766) (lf 13825949774) (lf 12684992683)) (node (lf 1423171020843745308) (lf 1693419988130267192) (lf 1423171020843745308) (lf 1423171020843745308))) (node (node (lf 927820697673220230) (lf 123709085573265) (lf 3457383) (lf 927820697673220230)) (node (lf 15100813457) (lf 14832853195) (lf 133051376877596) (lf 15100813457)) (node (lf 133602945179827) (lf 136904835915977) (lf 123159127523406) (lf 133602945179827)) (node (lf 11953940565911115726914) (lf 208914994790460) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 7748434236364146507923) (lf 133605092925651) (lf 3424627) (lf 7748434236364146507923)) (node (lf 1876141) (lf 1008927827197329564) (lf 16241279011) (lf 1876141)) (node (lf 16443187381) (lf 132507057873069) (lf 14630559834) (lf 16443187381)) (node (lf 1035945575462789254) (lf 3473695) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 11208351879) (lf 14832771277) (lf 3293509) (lf 11208351879)) (node (lf 119309428072601) (lf 118761685827734) (lf 12214992912) (lf 119309428072601)) (node (lf 1400875) (lf 1089997568963535010) (lf 13825917006) (lf 1400875)) (node (lf 16711622837) (lf 1099011914909499570) (lf 133056342933606) (lf 16711622837))) (node (node (lf 918820095555379338) (lf 62128917192783) (lf 3539291) (lf 918820095555379338)) (node (lf 1318945) (lf 136904298930389) (lf 133051108442136) (lf 1318945)) (node (lf 1062952877763674252) (lf 127558852821190) (lf 1523813) (lf 1062952877763674252)) (node (lf 12685058205) (lf 136905574121688) (lf 12685058205) (lf 12685058205))) (node (node (lf 88520417992845) (lf 132506252353737) (lf 3391851) (lf 88520417992845)) (node (lf 811043) (lf 53332555816989) (lf 1490979) (lf 811043)) (node (lf 8929043885775664726162) (lf 9150666052578913616040) (lf 128656685744206) (lf 8929043885775664726162)) (node (lf 125358554317000) (lf 3293443) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1677910023) (lf 1744981) (lf 3424633) (lf 1677910023)) (node (lf 96218610196615) (lf 1585320401323098192) (lf 1491118) (lf 96218610196615)) (node (lf 101717107859607) (lf 1657386792527921232) (lf 131956025983066) (lf 101717107859607)) (node (lf 15638077641) (lf 3227941) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 13356032135) (lf 1695823) (lf 3408207) (lf 13356032135)) (node (lf 50029725442059) (lf 53332287348761) (lf 131951059927056) (lf 50029725442059)) (node (lf 129204361732267) (lf 958565) (lf 1491045) (lf 129204361732267)) (node (lf 9150418326558640242840) (lf 7852679221) (lf 136355146301546) (lf 9150418326558640242840))) (node (node (lf 5301723147) (lf 62128917192777) (lf 3440993) (lf 5301723147)) (node (lf 53328528777241) (lf 9150562459341049888920) (lf 12215091228) (lf 53328528777241)) (node (lf 11745443982) (lf 1908841) (lf 16107651184) (lf 11745443982)) (node (lf 12617973920) (lf 1990891) (lf 12617973920) (lf 12617973920))) (node (node (lf 1204243) (lf 1728595) (lf 3375473) (lf 1204243)) (node (lf 1859747) (lf 6510321741) (lf 13825761358) (lf 1859747)) (node (lf 7852171315) (lf 1630362445917274154) (lf 119861129461846) (lf 7852171315)) (node (lf 47834057990151) (lf 3482023) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 118207768879251) (lf 16443416787) (lf 3539321) (lf 118207768879251)) (node (lf 127005875364007) (lf 12986944727638820388896) (lf 14362722390) (lf 127005875364007)) (node (lf 101167352135830) (lf 132507057856721) (lf 126458870415456) (lf 101167352135830)) (node (lf 58829979623499) (lf 3424553) (lf 58829979623499) (lf 58829979623499))))) (node (node (node (node (lf 1204363) (lf 120410416439435) (lf 3309875) (lf 1204363)) (node (lf 963853893275631750) (lf 1540279456911474758) (lf 3416479) (lf 963853893275631750)) (node (lf 3288670247) (lf 123709823778976) (lf 15436464230) (lf 3288670247)) (node (lf 66524279021593) (lf 1666395641519816786) (lf 15436914790) (lf 66524279021593))) (node (node (lf 5033517067) (lf 1504245711217672206) (lf 3424599) (lf 5033517067)) (node (lf 981870491076804746) (lf 66526426767385) (lf 12215058456) (lf 981870491076804746)) (node (lf 1417261) (lf 1892455) (lf 16241836146) (lf 1417261)) (node (lf 1548349) (lf 1103514964915290292) (lf 1548349) (lf 1548349))) (node (node (lf 113811198697611) (lf 123709085573321) (lf 3342691) (lf 113811198697611)) (node (lf 15100813469) (lf 1558296054712582170) (lf 15369207836) (lf 15100813469)) (node (lf 1466419) (lf 66528037642313) (lf 16643981379) (lf 1466419)) (node (lf 581699) (lf 1794235) (lf 581699) (lf 581699))) (node (node (lf 14161207443) (lf 50033618214931) (lf 3506545) (lf 14161207443)) (node (lf 1482921) (lf 123709890928797) (lf 15436374118) (lf 1482921)) (node (lf 16443154611) (lf 7584194667) (lf 133055269191766) (lf 16443154611)) (node (lf 127008023109831) (lf 3522845) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 4764803079) (lf 14027432139) (lf 3547567) (lf 4764803079)) (node (lf 84628054252200188107210760) (lf 1540278906820018198) (lf 3539325) (lf 84628054252200188107210760)) (node (lf 12416524455) (lf 106993846205060452603936802) (lf 16644423800) (lf 12416524455)) (node (lf 16711622839) (lf 16443662547) (lf 16644874360) (lf 16711622839))) (node (node (lf 11476787339) (lf 114363102445710) (lf 3440987) (lf 11476787339)) (node (lf 8117414155484147122316) (lf 136904298930391) (lf 123155503644696) (lf 8117414155484147122316)) (node (lf 11611234445) (lf 1612345848116068390) (lf 14362820694) (lf 11611234445)) (node (lf 12685107381) (lf 1693419988130136120) (lf 12685107381) (lf 12685107381))) (node (node (lf 1187857) (lf 132505178595473) (lf 3506535) (lf 1187857)) (node (lf 1008894837687255184) (lf 990912328639266970) (lf 136349911810076) (lf 1008894837687255184)) (node (lf 102816619585683) (lf 136905372803241) (lf 13825253454) (lf 102816619585683)) (node (lf 1679561) (lf 208914994659388) (lf 1679561) (lf 1679561))) (node (node (lf 15944596496403) (lf 133604958691475) (lf 3252619) (lf 15944596496403)) (node (lf 1026919682631073954) (lf 1008927827197264028) (lf 16241680498) (lf 1026919682631073954)) (node (lf 16443220149) (lf 132507057627309) (lf 15369715802) (lf 16443220149)) (node (lf 14027399367) (lf 3522847) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355835527) (lf 15906513101) (lf 3342661) (lf 13355835527)) (node (lf 1269787) (lf 118211594469526) (lf 12483428368) (lf 1269787)) (node (lf 1342096881098178570) (lf 1089999767986790562) (lf 14362787926) (lf 1342096881098178570)) (node (lf 12416524441) (lf 2007157) (lf 136354877866086) (lf 12416524441))) (node (node (lf 1171471) (lf 53331750412305) (lf 3318163) (lf 1171471)) (node (lf 6509830173) (lf 123709622493337) (lf 136349643374616) (lf 6509830173)) (node (lf 96218744414351) (lf 127558852821158) (lf 1876154) (lf 96218744414351)) (node (lf 12684992669) (lf 136905574121656) (lf 12684992669) (lf 12684992669))) (node (node (lf 114909770817679) (lf 132506252353681) (lf 3441003) (lf 114909770817679)) (node (lf 1368227) (lf 6241869901) (lf 1491107) (lf 1368227)) (node (lf 8929061900174174208146) (lf 59930565173323) (lf 131955220676686) (lf 8929061900174174208146)) (node (lf 1630279) (lf 3326211) (lf 1630279) (lf 1630279))) (node (node (lf 5838675991) (lf 5973385299) (lf 3449251) (lf 5838675991)) (node (lf 127005338443943) (lf 1585320401323098144) (lf 1523886) (lf 127005338443943)) (node (lf 100617327796375) (lf 1657386792527921200) (lf 133055537627226) (lf 100617327796375)) (node (lf 15638143177) (lf 3260709) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 22541666230281) (lf 1504246261309063238) (lf 3440975) (lf 22541666230281)) (node (lf 6107127819) (lf 48934106505241) (lf 133050571571216) (lf 6107127819)) (node (lf 102816082649227) (lf 1876195) (lf 1876150) (lf 102816082649227)) (node (lf 103916399648939) (lf 8121131093) (lf 133057014022256) (lf 103916399648939))) (node (node (lf 96216999387275) (lf 62127843385361) (lf 3473761) (lf 96216999387275)) (node (lf 53328528777233) (lf 9150593986187708924056) (lf 12483526684) (lf 53328528777233)) (node (lf 11745411214) (lf 66528037642343) (lf 16241868914) (lf 11745411214)) (node (lf 1540280) (lf 1990875) (lf 1540280) (lf 1540280))) (node (node (lf 1812127763) (lf 50033618231379) (lf 3408241) (lf 1812127763)) (node (lf 10773348927599370633250) (lf 6510321693) (lf 14362632278) (lf 10773348927599370633250)) (node (lf 7852236853) (lf 15906726091) (lf 123159664394326) (lf 7852236853)) (node (lf 98530627489893313900199942) (lf 3514795) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 118209782161559) (lf 14832836821) (lf 3187075) (lf 118209782161559)) (node (lf 127005338427527) (lf 123709890896033) (lf 14631157850) (lf 127005338427527)) (node (lf 101167352037526) (lf 16175169768) (lf 128657893703776) (lf 101167352037526)) (node (lf 58829040082955) (lf 3162411) (lf 58829040082955) (lf 58829040082955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b22d2c1f303a9 0x124422445a78466 0x16a624883e88893 0x16842c082a50965) (w 0x16ae23b84748967 0x16b623a847708c1 0x11d42d7c4770879 0xebc2d9c2fb0b63)) (q (w 0x16de19f83aa8b6b 0xfe22dcc44908e1 0x73406f8415086e 0x11361ee844c8b77) (w 0xfba2dec11106a9 0x75c11843e187c2 0x101623f840487df 0x16fe0f8833306a5))) (q (q (w 0xcfc1d885ad06ed 0x64c07745c186ce 0x1214243843a8b87 0x171e1f184828b8b) (w 0x10822e4c4430881 0x171c1f4442188ca 0x10ae248842a87d3 0x10ac24144658872)) (q (w 0x138e271800c8b97 0x8aa26dc4db0019 0x65c2e145cd83ce 0x173e07e813a8b87) (w 0x322e8c24303a9 0x109a272c1d509ca 0xfae1f585d388ee 0x11c4211c4910845)))) (q (q (q (w 0x322eac3af051a 0x174c20f45d789ae 0x176e08d813c8bb3 0x146c28b829b0a51) (w 0x177e21184388bbb 0xbe2242c4870909 0x170a1efc3df0882 0x144428f84d70362)) (q (w 0x158426f80ee89af 0x37c1ec83fa89bf 0x35c06d818087b3 0x1586090813a87f7) (w 0x106a2e1c5c70835 0x178621c841b8922 0x121c21645e3844a 0xfb22f2c425085b))) (q (q (w 0x113421445e78842 0x712226c28d065e 0x17ae0c685e98196 0x8bc11580310095) (w 0x17b60b2817a8097 0x322f7c33f065d 0xfec00644d389a6 0x137626e800c87f7)) (q (w 0x17c6023811f0279 0xd4a080c0d70201 0x17ce1c0837f03ea 0x17d60b3839102ad) (w 0xeda2fbc0f3027d 0xe0a2fcc321064a 0x7ce0f985fb83ee 0x15aa1eec3dd08c5))))) (q (q (q (q (w 0x114a231c4c505b2 0x17f623884c58922 0x16b61ba85ad0761 0x67607280eb0339) (w 0x11a2236c47708d9 0x85c1b944918922 0x3a4089838306fe 0x11a62e384688bff)) (q (w 0x12222e3c4710761 0xf6e23a83cf07b6 0x11ca300c32306e5 0x18161e58603890a) (w 0x11fc1e94607875a 0x37c00083f107a7 0x182e243846a8c13 0xe24306c49108e1))) (q (q (w 0x11ac243844a8c1f 0x18460d881be88d7 0xf8e1f1845306b5 0x752229c48508bd) (w 0xe641e7445f8492 0x37418f83148c27 0xbf42d883b0862b 0x185e096813c8c2b)) (q (w 0x8ba22ac48708a9 0xcfc30a44878492 0x92c18146198482 0x18761b383d08c37) (w 0xa4c0f082a903a9 0xd9c1bc461f852e 0x188e0f382308c43 0xcc2172c2e503a9)))) (q (q (q (w 0xab40ea4625861a 0x7a414b42ad8552 0xaee15d81d48c4f 0xed41dd816d074d) (w 0xb9617182e482db 0xed2314c2a1075d 0xd42315c33d072e 0x18b61da83b90226)) (q (w 0x8aa123c2470ba1 0x128c00645d18496 0x7140b481c28947 0x41e984108c5f) (w 0x38400643d3839a 0x104612a81d481c3 0x18c618482150609 0xbba189c31f0625))) (q (q (w 0xbea176c2ed03a6 0x110c23342ef8482 0xdce10c83728c67 0xbd231ac2650a2d) (w 0xbd611a82230bc2 0xe0a31bc36706b1 0x177c17d46398696 0x97c1e945df851a)) (q (w 0xad415d425f84ce 0xaee128841084cf 0x8041e9c099058d 0xf0c1de82728823) (w 0xa942d983b08c77 0xa5a31ec33f0b67 0x54025463f83ce 0x119417b404b845e)))))) (q (q (q (q (q (w 0x18cc2204641858a 0x109c2d782f68c67 0x16be11a8374884f 0x732321c2a505ed) (w 0x8cc1ba4417882e 0xa4400d82928c8b 0x8b400b822a8037 0x7a400982308c8f)) (q (w 0x60c0e242318c4e 0x192608981c48c4f 0x11d623a8477085d 0x1104221848d07a1) (w 0x6c0f582908883 0x8ac32381ec8c97 0x1936157862c8c8f 0x402327c2af0605))) (q (q (w 0x19460bd817d0032 0x194e27b815109e9 0xcaa32ac46505f1 0x174c144432b867e) (w 0x114c1e54657887a 0x16f419d445386ea 0x32c25245bd866a 0x196e0c7817e8cb3)) (q (w 0xd4232ec43905f1 0x19861dd865f8222 0x732331c3970795 0x16c41d54415882a) (w 0x88c2f082f88ccb 0x178c17d46678076 0x10ce22184328bc7 0x142a221c2a10cb1)))) (q (q (q (w 0x17ca32cc5070656 0x69c0df466981ca 0x19b60ed821e8cd7 0x13d2337c1e70521) (w 0xec2494671831e 0x19d60c783b88ce7 0x55a189c0dd0625 0xc941d3415781b6)) (q (w 0xc5e06e8316874f 0x4920aac0db02a9 0x35c081412581b2 0x16fe19085be8207) (w 0xd521a8c32106a1 0xc8c1b843558642 0xd4e190835286e3 0x5222fac0db0be9))) (q (q (w 0x34408b40d381a6 0x5260e381de822f 0xc3a0efc0d50621 0x63426b40d581aa) (w 0x7260e4825e861f 0x212fc3d50001 0xfc406f400187ae 0xf561f980de8623)) (q (w 0x37a1ebc3f501bd 0xfe406f43f187ee 0x4361fe810c81bf 0x4320e6c4130399) (w 0x103c1f2410d88ee 0xf9e20783e687cb 0xffa1f9c47f0889 0x12041ea43f588fe))))) (q (q (q (q (w 0x73624081cc87ab 0xfc21ebc46f07ad 0x10dc12f43f188b6 0xfde21b841484bf) (w 0x32000c40d0001 0x37400640d781ae 0x36606c800c81bb 0x3206dc0db0019)) (q (w 0x139c00640e381c6 0xff6277800c87f3 0x321ffc4eb0019 0x13cc006440d8972) (w 0x36274800c881f 0x3ba002c00501dd 0x2c07740098012 0x3be0e581de8017))) (q (q (w 0x3ba06ac1cb01a9 0xc6406a40ef8632 0x72e18f831681ab 0x8aa0efc1110b7d) (w 0x804336431783ae 0x104e216841c8633 0x8cc125831909f5 0x3941a983828633)) (q (w 0x13da20ac3810c02 0x1406d44378782 0x97c20344458012 0x116e2ec8226880f) (w 0x8bc11580310415 0x11de2e582c688df 0x70a23fc1d70b79 0xb5c0e44481836e)))) (q (q (q (w 0x88a0e4c2c70592 0x95e11982570ce6 0x105c0d382d707a1 0xd1c0a083d90386) (w 0xdd41bc84930692 0x140c1838233049a 0x7220a0c4d109f2 0x7740ec803d0162)) (q (w 0x104201ec21f0446 0x1426940b185b2 0xf2a0e4c0090016 0xc341b3838708d2) (w 0x69c0e141d98732 0x9360c684a483bb 0x99418c84130585 0xb2612584fb0402))) (q (q (w 0xf2c16bc4850895 0xc6618683670cb2 0xa2225cc5cb0589 0x1dc26bc2c50bca) (w 0xb12273c2650542 0x87a274c2650132 0xd9c10083cb0b86 0x6540cc81c889d7)) (q (w 0xf1427b44ef8a0a 0xd9c2dfc50909e7 0x141c19f84530b87 0x13aa2f2c50b0732) (w 0x141428481cb08fe 0x142c286850f0732 0x120c21584e888ff 0xf1428483670796))))))) (q (q (q (q (q (q (w 0x142c287839909ee 0x13ec279847e89d3 0x179427484fd0cde 0x143428782d10466) (w 0x7642df44e9886e 0x142c1cc831883b3 0x75c2df83198a0e 0x76413284fd0522)) (q (w 0xa1a0ecc50b0a0e 0x75c24184230886 0x72c1b385bd0796 0x99427b83c50a12) (w 0x143428783990a0a 0x124a275c50b086e 0xf1423f80cd0472 0x11fe285843709ee))) (q (q (w 0x13ea2f2c5c30795 0x13ac27e866f08fe 0x143c274830903b2 0x9fc16884370a1a) (w 0x13fc17384bb04f6 0x76628281d505c6 0x11b41b284890795 0xc3416483870702)) (q (w 0x99427b83c50a12 0x10dc286850f0732 0x3941a942c98a0e 0x13cc1c0838306e6) (w 0xb2427e864b0496 0x13fc13d827f05a2 0x76428281d505c6 0x10c421082568593)))) (q (q (q (w 0x13ec10082c304af 0xb4427e82650496 0xf2a236c4370a1a 0x1214161838706ae) (w 0x11c4239842b0922 0x110c1d543578732 0xc241c1833d06ae 0x13dc1e2850908da)) (q (w 0x9fc16884fd04ca 0x143c1cc82e309fe 0x14140ea84370a1a 0x10b405841d983b2) (w 0x804119821f083a 0x89e210822686af 0x2c424984310076 0xd5c1848201019a))) (q (q (w 0x75c27b83c50a12 0x764337829109f6 0x12ec13d827f0592 0x75417184ff05ce) (w 0x19c41dc41d98a0a 0x75413f828303b2 0x26427341d98a0a 0xa241f580b28593)) (q (w 0xd5e1a485ba85c7 0xa221f5c01501ad 0xf6c1d7444380ee 0x11b616c82c887b7) (w 0x32c25280c70976 0xec04c82e288ff 0x33425d849300ee 0x18da171c0b5018e))))) (q (q (q (q (w 0xe6418685b70bfa 0x13ae119830689d3 0x32c25282a105c5 0x8042df42e384ca) (w 0x2cc1f684210442 0x124c25d803b0132 0x1cc05a80cd018e 0x13f4148829303ae)) (q (w 0xc62110c4fb05c6 0x13dc1e2850905b2 0x75c33780c70976 0x186c23f84fd0522) (w 0xc0c11983050442 0x80412b80b08443 0x12ec27b83c50a12 0x95e06680c704b6))) (q (q (w 0x13ec0ec8303060a 0xb6425c85e485c7 0x31c25d80990732 0x974171861b0a16) (w 0x10dc286850f0442 0x13da110c1d9060a 0xc6627f82e3878e 0x10b401e42218442)) (q (w 0x10a421282010842 0x1dc1e282890a12 0xa64268850309ee 0xc1c11982b7094a) (w 0xaa427e826503b2 0x143428281d50442 0x110a01ec4fb086e 0x5641d743ed84ca)))) (q (q (q (w 0x121423881410716 0x108c1b383dd0c16 0xa242848429084a 0x99427b8077078a) (w 0xe64183824b0a16 0xdac1b485ba8283 0x143c13a814082b3 0x13f415b84a50532)) (q (w 0x14140ea82210552 0x76401e84370a1a 0xf1c27f403d8632 0xf427b847f0283) (w 0x75411082a909fa 0x10dc286850f0a0a 0x8860d881c2807b 0xc14181825709f5))) (q (q (w 0x76428281d5056a 0xe5c2294257807a 0xeec1dc82d9067a 0xd9c063818f0976) (w 0x13dc27a83c50a12 0x186c15a850b0466 0x764181830504ae 0xf428281d5056a)) (q (w 0x63c1dd403d8632 0x26416c82c483b3 0x9d60eb829684af 0xe020e4c5050391) (w 0x4241d642a98466 0xf2a084c34906f6 0x97414842b586ce 0x9ca15bc2c303ae)))))) (q (q (q (q (q (w 0xc1e14a829100ce 0xda61c081f506fd 0x221c5c3bd0a19 0x2d40e24421836a) (w 0x10a606281c4884b 0x10b61e785c505ed 0xad2221c0b50385 0x7c419b42b58732)) (q (w 0x195c17b44538676 0x16ee2fd830288ff 0x1422143c1db050d 0x79418345bf878a) (w 0x5440bd41e583a2 0x179e2f382228b8b 0x55a2fdc18f037d 0x17f60c0817f02c6))) (q (q (w 0x169613f82150b49 0x45a305c3a70771 0xdd232bc31107ea 0x10fc1ee83cb0c56) (w 0xe9a315c43b090a 0x74c01e465982de 0x844327466d83a2 0x39c1d34673841e)) (q (w 0x994143467786a2 0xc5e0fd8316850f 0xcd233cc1fb0455 0xf54201467b83ce) (w 0x100e33d850687ab 0x4061a7834b0201 0xfbe147803707dd 0x2fe12080bf05f1)))) (q (q (q (w 0x7860e881e1060d 0xa5a2d8c5b105ed 0x73420c467d84ba 0x9be13781d4839b) (w 0x117a20cc18f0381 0x5cc1ca4245848a 0x11bc0f8838288bf 0x9240e783bf077a)) (q (w 0xdd431982fa8493 0x9e613c82728c67 0x79c14a80670cdd 0xcd40fb85bc8cff) (w 0x199633282fa8d03 0xa2211ec23d068e 0xf04286468384ca 0x11d623a83ac8d0b))) (q (q (w 0x712343c14702f5 0x170c1e846898766 0x170e17b843b090a 0x19ac14c850b05a6) (w 0x2d41d982e309fe 0x1a2e0d984f685c7 0x110616f844105ed 0xb8e28082e30d11)) (q (w 0x1a2630881af0391 0xd9c1cc838b0a11 0x10ec24283d1079e 0x1a2c25d82df05ee) (w 0x7140df80b5034e 0x142c28783550226 0xb8c0fb82990a02 0xedc1cb85e485c7))))) (q (q (q (q (w 0x179614083a68717 0x12141c5468d876e 0x12ec16f82f70876 0x71428580b50d16) (w 0xb7c216438b8532 0x14041c581be885b 0xbda171c67105c6 0xf4424685c9016e)) (q (w 0x12ec16f85c2816f 0x69c0e280b50d16 0xe2e14c8501037e 0x102c16d81ad079d) (w 0x4240c283f102b2 0xf7424285ab075e 0xbbc21f843b087a 0x30c24984a50482))) (q (q (w 0x13e428180a9018a 0xe6411e836b09a2 0x98c0694109816a 0x101406a83870712) (w 0x5641ec8311088e 0x16dc0d4834901ab 0x12142d583cf0756 0x10e421d843d0922)) (q (w 0x42425d82df05ee 0x13e42818399047a 0xdac1b380b509a2 0x14241b380b68213) (w 0x8f61c5850a816f 0xf6a131c4370a19 0xef405b42db8732 0x12ec16f82db0a1a)))) (q (q (q (w 0xa640e181a70d16 0xe6434240b78306 0xbbc21e85ab075e 0xa64062849309ee) (w 0xe2e05b80b50306 0x18dc1ad81ff022d 0xfcc1fa841701de 0x14240d5831107b2)) (q (w 0x14340ac83bd07a2 0xd1c1cc83a1073e 0xec41d7833f0692 0x10f426284850b56) (w 0xb7c17b84390876 0x2dc05a838b0976 0xa6426884f90a06 0xb741e840b78306))) (q (q (w 0x5642058417035a 0xe7c09383f107b2 0x7241a483470742 0x6240c583b1075e) (w 0x10f427a84850b56 0x31424982ef0876 0x134427c85030152 0x8f2077c0b50306)) (q (w 0x142c171850f016e 0xe7c0ac40b78a02 0xd1c06a41ff8742 0x16dc0d581a90692) (w 0xf3c15a83cb0756 0x121421c84910732 0x35621e85ab0876 0x4261cc81090795)))))))) (q (q (q (q (q (q (q (w 0x8f61a481870761 0x2e4126c24d09e9 0xb7c34584ba85bb 0xe5c33583ce85c7) (w 0xbdc21d84850772 0x4243424347816a 0x121427b83470a1e 0x142c05a82f70876)) (q (w 0x42628080b7038a 0x5ea1a3c1a9079d 0xeec08883498342 0x6fc27b868909ea) (w 0xf3c0ff83d08717 0xbe4082843b090a 0x124c27b82410d12 0xa8c15284a50192))) (q (q (w 0x6fc0d3838b0a1e 0x134427c85030212 0x2dc0e280b50a16 0xb4c18c40b78a02) (w 0x98a05bc501016e 0x10f42d583af0732 0x13dc0d884ee820b 0x41416e82f68213)) (q (w 0x60c0e181090a1e 0x42417181c28213 0x7fe0c684f48213 0x19c428782a50499) (w 0x41417b41098212 0x19c428780b50306 0x41628080b70212 0x3bc126c6710a1d)))) (q (q (q (w 0x142c08282df0976 0x3be28080b70212 0x129407782a50499 0x2de28080b703fe) (w 0x3be00c806701ad 0x14a2082c41b0449 0xb9c0ea4109854a 0x242eb424d85d2)) (q (w 0x1902131c51f0016 0x1413142a385aa 0xb76092813a84c7 0xf2c17e83650551) (w 0x11cc23d84850b92 0xb8e21185c68553 0xb9e0ed845b050d 0xcba131c51f04c5))) (q (q (w 0x40a174c3b10b72 0x3dc09d42fd8222 0x6c40d7826281ef 0x12411185148633) (w 0x10c117438b806e 0x19dc316404383d2 0xf1c299416d82da 0xeae235838883d3)) (q (w 0xf6e2db860d070d 0x36a1f8c2790529 0xd2c17e43f380ca 0x102e07e817e880b) (w 0xa5a223c1e70675 0x17e42c743f187e2 0xc461fa831088b7 0x5260e381cd0291))))) (q (q (q (q (w 0xc7c190867b0b0d 0x736102822c838f 0x8160fb81f10529 0xfd600a80170675) (w 0x18fc19d82710395 0xafc149427183ce 0x134630183cc88d7 0xeba0f1c1e3090d)) (q (w 0x121e1cc82a50552 0x22277c1f103d9 0x8e41bd44f9826a 0x140e11a863286f7) (w 0xb1a2dcc2350445 0x14ca2e1c2d50caa 0x171e25485110bd6 0x97e08b825f0801))) (q (q (w 0x1634004800507f9 0x4ec096812487fb 0x32c0e14401837e 0xc3e0c6830f0a36) (w 0x2400280d90275 0x366004800501ae 0x14dc004800509b5 0x8e41c085248bd7)) (q (w 0x104c11146038466 0xbcc187460d858e 0x4ec01683ea8c5b 0x18ce08c83eb827a) (w 0x145c2ee82650c81 0xa4c29382d30c83 0x29403483c10a32 0x1902052c0970c66)))) (q (q (q (w 0xb7c03580990526 0xf1c29381550a32 0x12f405281a50782 0x2440618095061e) (w 0x6c408c81c3016a 0x66c0c9818d04c6 0x722048c62d032e 0x2440ff40958362)) (q (w 0x29600585ea8123 0x2460c680910a21 0x5520c9c2010b85 0x3620aac1a50782) (w 0x11dc30e40d98016 0x183c1d6419b8402 0xc3e26883ac83ff 0x11de09d81710349))) (q (q (w 0xc3e1b3833f061d 0xdfc1c182170c01 0x170e0d1813a842f 0x4ea2d8c5b1075d) (w 0x9042ab45eb821e 0x2f425f460f846e 0x8141a9462d8952 0x178e11b85e28c67)) (q (w 0x18f606082410c79 0x12fa1f1c3e30871 0x87a16ac53305aa 0x89c21846418402) (w 0x10c607d8180844f 0x19560ca81990009 0xece33f83b30cf5 0x19c60d2806b02a9)))))) (q (q (q (q (q (w 0x73c0e9827308d5 0x6940b1867088d7 0x2dc243850c8ce3 0x2440c184a50a1e) (w 0xb4c16f84c2890f 0x1a261cc849e8cef 0x1a2e15283990b61 0xbc21f8c3c107e1)) (q (w 0x135a182c3050c62 0x1a0a26bc2d904ca 0x89c1634427884e 0x2560d78094844f) (w 0xbc2318c1a30bd5 0x118a347c1cf03a2 0xf1c28c44638cee 0x85a349c2d90d23))) (q (q (w 0xc6234ac13b0242 0x71427a81c30c62 0xa4c00d80848c63 0xf040e583368037) (w 0x6409f4697878a 0x1a6e1f986998026 0xc561b183bd0629 0xedc1dc81f70cbd)) (q (w 0xa040e8866086c7 0x962330c363074e 0x8d417c425983a6 0x12342e484430d3b) (w 0x1a7e19f83768887 0xb1a0b1c163037d 0x1241f946a18402 0x4fc0bd817f008e)))) (q (q (q (w 0xc1c00181ea8d47 0x11411646a584e6 0x1a9e0c78610845b 0x191c0f6821108dd) (w 0x191e0c7817a83db 0x1aa62a082a10951 0x1aae29482a1094d 0x712356c1f506a9)) (q (w 0xa8425746af831e 0xa742c246b18536 0x12b2358c6b1096e 0x712256c55f054a) (w 0x74c12d46b38316 0x12b42b4425b83a2 0xb409e44ad8d62 0x11a623483cc8d6b))) (q (q (w 0x1ade03380fb010d 0x7c614881f10c95 0x4ea16bc2d70659 0x1940ab46b9805e) (w 0x6fa35dc17f02f6 0x3f42f946bd82de 0x39409681330276 0x1b0604885e88d7f)) (q (w 0x1aea35cc6b9027d 0x170c28843498692 0x1b161a484f50d87 0x11da363c111027d) (w 0x62c0c480d90232 0x76c2ef4477837e 0x1b2631885108bbf 0x197a1b9c32306e5))))) (q (q (q (q (w 0x2c222465f8642 0x10c60418430888b 0xd8a12fc0d104bd 0xc6c0ac43638bf2) (w 0x78615881e082b3 0x19a2158c3c707e1 0x5940b1431b81da 0x34c012840682c7)) (q (w 0xb0c02f807902ba 0x1a0c1c68387058a 0x1842012c30d04ca 0x14dc052405f833a) (w 0x144407d85fc80f3 0x34e13282a2814b 0x7600e833305f9 0xc8409980d90391))) (q (q (w 0xbda0aec3830702 0xa8e23d82df0b92 0x4ec35c81310249 0xe360c481be8587) (w 0xfc60df85ed0371 0x101e0c5818901b1 0x1802133c2670ce9 0xcf410b447b839e)) (q (w 0x6fc0b2817c8bdb 0x17ca2fec40701b2 0x3b409886170bf6 0x4fc07e85f7027a) (w 0x62c0c481c88cd3 0xc84191837e8d97 0x1b3602b83808647 0xe040e582290675)))) (q (q (q (w 0x60408e813102a6 0xa52114c0fd0276 0xab6156825503d6 0xc6a19dc39307e9) (w 0x173e099812d0b9e 0x1b3e07e80f30be5 0xd4a009c01302fd 0x3f41b1447b88f6)) (q (w 0x72a369c17f0da3 0x114c1aa46d586c2 0xb8c1464337866e 0x13aa171c1db067e) (w 0x1b2c0e0435585a2 0x165419f85a28383 0x24005840e88a7 0x159a275c58f000a))) (q (q (w 0xd9422045678732 0x4441e282168daf 0x674202813a8db3 0xa942d8419d8232) (w 0x4641f58154880b 0x4ea36dc00301d6 0x1b760d186d98db2 0x11dc0d881af0016)) (q (w 0x3cc03c46df8646 0x6ec0da81b70802 0x8cc16886148803 0xdfc1c080af067a) (w 0x5d409d82c3025e 0x6fc2a08183080e 0x1c19184010bf6 0xa7405a806100c6))))))) (q (q (q (q (q (q (w 0x1ec25480810a5e 0x5d408e813a815f 0x5ea097c323080e 0x6d40db807901e6) (w 0x1b7c057812f037e 0x14e2057c06300ca 0x4fc29680fd0bbe 0x2d41198057049e)) (q (w 0x6fc0d384408803 0x177e1c0836502ea 0xb0c097866b0dad 0x33c20083810bbe) (w 0x14cc14e80af097e 0x1b7c254852f016a 0x1ec03980630102 0x47409783f0815f))) (q (q (w 0x4be1c0813b0586 0xd7c109c2130c01 0x4cc0ed852d0ba2 0x14e427781bf089a) (w 0x4bc07880fd02ea 0x1cc1c18381067a 0x1e2161c52f0d32 0x19a42fb84070d7a)) (q (w 0xc0415d804d050a 0x334191824b05fe 0xee40b7815c850b 0x5d414c86a9037e) (w 0xa1409782c301e6 0x1b7c29780af018e 0x1c34c808100f6 0x186030806700c6)))) (q (q (q (w 0x6fc30886dd0631 0x1a4c1cc860680cf 0x98c29381950a52 0x60c089819d0782) (w 0xe0419e836500ce 0x1ee06585110706 0x2be05982010bcd 0x146409080990a46)) (q (w 0x1341e3803b027a 0x1ec119824b0a2a 0x1a6403980cd092a 0x18428880b5000e) (w 0x1a4404c819280f7 0x4f428a81210a46 0x2d40678057049e 0x8cc28d84bd0a22))) (q (q (w 0x4bc0488066825f 0x18425e807b0a22 0xd3c2ee8440825f 0x1f40df81a70632) (w 0x110203ec51b0122 0x69c18c834f0212 0x1a2c2944109837e 0xf1c0ca86770327)) (q (w 0x6741e082630a4e 0x129c08481830226 0xe0c1c0836500fa 0x12f403d851b025e) (w 0x18428880b50d32 0x98c0ca819280f7 0x85c28c811305a6 0x149c1e283c70232))))) (q (q (q (q (w 0x694253851b0306 0x30c06381bf0782 0x184288807b0366 0x1860328063016a) (w 0x1b24203818f0b9d 0x1ee19181c50386 0x4ec35c811909b5 0x1a64191840702ea)) (q (w 0x10e40ed810480fb 0xb7c03f82f90a5e 0x12fc05a8533019e 0x99c13e81f0820b) (w 0x94418082bb010e 0x14b429c81050196 0x8cc02b804701fa 0x136c01b813b06fe))) (q (q (w 0x4b409981b702ba 0x3940d886690b9e 0x6fc34c832301d6 0x41603d806100fa) (w 0xb6412b85cb079d 0x9ac29f85310732 0xa442a0825d04da 0xc0415d81eb04ce)) (q (w 0x4be12a82510496 0x7cc300863b0521 0x77c1a981cf03a2 0x64c15786748327) (w 0x21c09783830702 0x3f40d383230196 0x1e40da84bf02de 0x1a6426d86b901e6)))) (q (q (q (w 0x18403e81bf020a 0x7e4010412f80f6 0x75415586748043 0x1640fa825306a6) (w 0x48c01582170042 0x21c067803f027a 0x3f407986990646 0xa6c36b40218d72)) (q (w 0x14bc1dc85410d9e 0x14cc010807f0126 0x5bc0da84bf025e 0x136c35c80f300f2) (w 0x69c34c80b50646 0x1ec030807d037e 0x1ae40704021820a 0x840d780d901e6))) (q (q (w 0xc8c03e81bf020a 0x8603d80610d32 0x6fc30886d90631 0x175c042811f0122) (w 0x1a6403080210a22 0x4442e1402180f6 0xf441b2837f0057 0xc6406184bd05be)) (q (w 0x146c04881bf034e 0x16603d85110196 0xbe4119802b0705 0xb7c02c848d0b92) (w 0x6fc18c80c3097a 0x1444065851b0122 0x1a52015c07b016a 0x3d436181bf0226)))))) (q (q (q (q (q (w 0x16ca02cc51101ca 0xac428b4061846e 0x1a4203ec0030d56 0x180a042c5230402) (w 0x2141ae838b06ca 0xec4238841b098a 0x125434a833d00fa 0x48402080170a46)) (q (w 0x8409d813f022a 0x1b6c32a85290306 0xc640df802b0646 0x17ca00bc51100b2) (w 0x85c03ec32308f6 0xbec19483e2810b 0x212049c2370bc6 0x3fc00a813d0242))) (q (q (w 0xc8c36d8655002e 0x144402c8319037e 0x85c0f18352802f 0x4fc09e80ff0242) (w 0x195400b85150092 0x16418c81bf0db6 0x33a00bc5110646 0x8ba02cc24f0496)) (q (w 0x1b2042c13f03be 0x2cc144809704ba 0x11f423883e10846 0x145c35580770762) (w 0x21401b813704e2 0x1641c1833d00fa 0x129c010807b016a 0x60c0b581630056)))) (q (q (q (w 0xc8c00581950a52 0x46400b811f0bae 0x1b62888319037e 0xe6428c82d30551) (w 0xcf415283c70762 0x1b406382170a36 0x60c1e085290a4e 0xc6400581bf032a)) (q (w 0x129c03d80b50646 0x47c2eb81190056 0x6fa036c0170a22 0x144408c81b30bfe) (w 0xe0c089806680fb 0x1ec036807d00b2 0x2c2033c5110056 0xf1c28c839908ea))) (q (q (w 0x60c1e0806d8a4e 0xc641a581bf0a52 0x13409f86c70206 0x5c288807b019a) (w 0x14a2042c33d0a2a 0x2c0ca83c100da 0x1b619e81830226 0xc641b286cd0d8d)) (q (w 0x33c03681bf0212 0x2d419180850a36 0xac253851100f6 0x12f428a80170bae) (w 0x464291821700db 0x2160338511023e 0x65429485ed00c1 0x125428d800b0306))))) (q (q (q (q (w 0x314063807d037e 0x19c28a80850366 0xc8c08f81190bae 0x129c288807b016a) (w 0x692033c0170056 0x1c016815502c6 0xa7423f407d8a22 0x145c169826500ee)) (q (w 0xf1c31f85270a32 0x13405086710782 0x17ac081807d0bae 0x31406381bf0a36) (w 0x8403d80b50366 0x5c01584a70a22 0x84a042c13d0276 0xbf41a585d100be))) (q (q (w 0x33c1c18381003a 0x85a058c04500b2 0x1f418c81b10222 0x19c09e813b0a22) (w 0xbf41a5805e80fb 0x13402b838300da 0x4f404280b100fa 0x1ec29180670276)) (q (w 0xf1400b802b0a22 0x6bc0ae40178a22 0xdb41e3846e8057 0xd4c0ef8407039e) (w 0xe0401585fb037e 0x17e07e80f30646 0x132033c6a70bf9 0xac02f8477005a)))) (q (q (q (w 0x3ec079832306fa 0x16405083fa8057 0x11dc048802d009a 0xe0c07d807b037e) (w 0x3cc03386cf0056 0x4ec09e83230042 0x6bc06c402b802e 0xa1c2b4405f8362)) (q (w 0x165c2d1855b0af2 0x10f421185ab0762 0x139c2b5406d8872 0x12bc2af85830b0a) (w 0x118c256806d05ee 0xf041e3833d040a 0xdb41b78383082a 0x314066804500ae))) (q (q (w 0x60c0488407012e 0x17c0df84770056 0x3cc07e80670d9e 0x2d4191813b027a) (w 0xae00b802100f6 0x67c02f80f302f1 0xac08c8407037e 0xae00b80210646)) (q (w 0x3cc01083230bf9 0x914296405f802e 0xae4159852f03b6 0xcbc1e783970cea) (w 0x10e421d8449090a 0x2242e382df05f2 0x3f429c80f10646 0x1c2fa40678466))))))))) (q (q (q (q (q (q (q (q (w 0x164180804d0772 0x5f419e8067019e 0x5741bf84bf00ae 0x19a42e78133036e) (w 0x6fc0d3805f01d6 0xac010807b016a 0x17e00b80fb01e6 0x11bc11582cd0c35)) (q (w 0xe0c20a81df03e6 0x1660228059019e 0x76c35480770899 0x18cc29740678952) (w 0x14e419e806700db 0x8942ec828a80cf 0x9740ed86a900ee 0xc415682cf0a5e))) (q (q (w 0x33c02682ff005a 0x19c1c1823300ae 0xdc25485390646 0x1b41c140318a5a) (w 0x1834113823303b6 0x14c404c82d90402 0x12fc02c852d0062 0xdc048853901e2)) (q (w 0xe8418840318a76 0xd1404985b5022e 0x13403082370046 0xdc29a84d90a5a) (w 0x9ba011c2a5092e 0xe6429f83950492 0xc3429f4059872e 0x112419e832d077e)))) (q (q (q (w 0xb4c23883830a62 0x16d42d883af0466 0x8c02384db00b2 0x3140638533054a) (w 0xdbc29d83130062 0xc6c2a0836506da 0x5c425481270cd2 0x60c0488407031e)) (q (w 0x3ec07e853900be 0x2d419180f101e6 0xac00b802100f6 0x8a4098831a8047) (w 0x136c0bf8323080e 0x1ae409f813b0092 0x5c011817e8063 0xcec05240598042))) (q (q (w 0x17cc02b804d0006 0x62c09881810702 0xc8c0188059080e 0xac00b802100f6) (w 0x8c35c813f0276 0x8400b80230cb6 0xedc1408658802f 0x11141a785fb03b2)) (q (w 0x63c2fc816302a2 0x5c27b84f50d4e 0xa041e083a68043 0x6bc0c781d9076e) (w 0x5ec00c81010bf6 0x13dc0c7802102fa 0x13d2010c01709ea 0x5c27b81af071a))))) (q (q (q (q (w 0xae03f817c8047 0x1b2a018c01709e5 0x1660e280578442 0x17e00b84f509ee) (w 0x18600b86cb09e9 0xdbc17885bb0079 0x31c33682bb0702 0xf04243406781da)) (q (w 0x2d4033850105a6 0x8400b84f709fe 0x722010c06100be 0x5c27b80210c22) (w 0x44436240218046 0x6fc07283c1042e 0x13dc01880210316 0x86011801709ea))) (q (q (w 0x8e15282df0b61 0x5c27b83c70041 0xcf419f8402802f 0x16ac20883ad09f6) (w 0x13f424184890856 0xb6404c84e70796 0x14240e584ff06ce 0x861c283c5078e)) (q (w 0x8e4100803b0c19 0xeb415383568063 0x84285405f875e 0x31c25d84f7002e) (w 0x13d2010c4f70d0a 0x8601084f700ae 0x15e07c85c50691 0x15c283830f0b7d)))) (q (q (q (w 0x18440d381af0392 0x5c28584f7037e 0x1b04252802109ea 0x13fc04c84d68043) (w 0xedc088834880af 0x6bc0c7866d074e 0x1a9c0d781c9086e 0xb5c1e640618bf6)) (q (w 0x16fc033c367061a 0x3c407c8507067e 0x143c27a850b09ee 0xce2036c50d034e) (w 0x8941ba81d7067a 0x120c245841b07ba 0x1b41a4407b879a 0x18440d781c9086e))) (q (q (w 0x143c0108183037e 0x5c27b84f500c2 0xe1c16082b48043 0x1dc1e3805680c3) (w 0x19d414c82af09fa 0x12ec1cb83990a1e 0x16406584a5018e 0x13dc27a80210d0a)) (q (w 0x163c1cc858c8043 0x103c1cc83fc80af 0x15c00280090016 0x1d4101825e80b3) (w 0x115405982c706b6 0x113c22583e10866 0xd409a406d88a2 0xfdc106803586e2)))))) (q (q (q (q (q (w 0xcb41a1834101be 0xb642cb830d00da 0x3c407e803706ce 0x4ec09e859d0af2) (w 0x6941e283c7012e 0x49c207805d029e 0x151c27885a10232 0x6c423b407d899e)) (q (w 0xddc0868460810b 0x16b200fc143003e 0x37c1fb82a7047e 0xe841cf8367003e) (w 0x114c24f859b096a 0x167c2a284ed0b46 0x1f425b401f863a 0x7c1cc839b073a))) (q (q (w 0x3f41e28035041a 0x5c09d80f101f6 0x49c18e80910306 0x70c06680c7016a) (w 0x46402b80850d6a 0x62c1e080590362 0x7e0108189031e 0x4f4026800307d5)) (q (w 0x46407680850d6a 0x6c401081c3019a 0xd9c16c86048007 0x166c2668577075a) (w 0x15e2cf85a308a6 0x1f62b882d90991 0xaf414b81d705d2 0x22616883030532)))) (q (q (q (w 0x15cc2f78317058d 0x112421582b50b22 0x24e239848508e2 0x1f6044833f00f9) (w 0x226181829303d9 0x166203ec07d0125 0x112403e85930c4a 0xcc203ec3af08e2)) (q (w 0xb64186836700da 0x133c2cb859d0af2 0x1f42d08547096e 0xa6415e829703ae) (w 0x17403480570112 0x73c0e98243014e 0x5d41e28035078e 0x12409d80f101fa))) (q (q (w 0x31c06680370006 0x4f404b86b5016a 0x6c408c80850386 0x60c00b80ed024e) (w 0x841e0818f0122 0x163c2034003803e 0x18431b4035831e 0x11cc2628491090a)) (q (w 0xcfc18683ad08e2 0x16342b785870b12 0x5c1e284070b16 0xd400f83c10306) (w 0x37200fc0210006 0xc7c00280090016 0x7e1e3801e806b 0x7c02bc0fd066d))))) (q (q (q (q (w 0xd40c78021002e 0xe0c4818b0006 0x35a00fc14b0889 0xe642cf40218016) (w 0x1a604c80b280c3 0x1b626782d90af1 0x1f61eb84090359 0xbe4042c2d30d21)) (q (w 0xde423385c90113 0x31c28d84950482 0xdac0d584bd018a 0x144431880b50256) (w 0x222049c0170a4a 0x2261208631016a 0xf2c0a1815f00f9 0x146416983670c42))) (q (q (w 0x13541e283c70a46 0xf7424282410a3a 0x1254044843f0876 0x31404980170a4a) (w 0x18c425e80c70a36 0x1a4c288407d8a22 0xe64294408980fa 0x6640df40a58a4e)) (q (w 0x149c1f68516814f 0xf4c21785d3094e 0x14441e385190782 0x120c21583d28163) (w 0x2c433980a50796 0x83c10883030532 0x7ec065808900fa 0xd9c1e385190782)))) (q (q (q (w 0x144431883c50a46 0x82a058c0170a4a 0xf1c05882090be2 0x2c628884f5078a) (w 0x149c29482c90a2d 0xf1c28c83c1094e 0xe430440e18a22 0x1cc02f80b3030e)) (q (w 0x98430f81fd0406 0x14a412e8269058e 0x129c28f85270a2a 0x144c26a851d092a) (w 0xf8412b80990822 0x16ac241842b091e 0xe61b383cb0912 0x75c290830d0655))) (q (q (w 0x14a4121822b0b9a 0x104401c85270a2a 0x120c215844901c2 0x24c05a80a50796) (w 0x334044807d0352 0x14641e080b10196 0xf142918367078e 0x5c29285110c62)) (q (w 0x188c1fa85d68073 0x5c1dc864d0766 0x464131405f855e 0x18c0b681a5074a) (w 0x6c149866f07e6 0x10ac12b825d0462 0x17c1cb83cb0906 0xd9c0e580b10196))))))) (q (q (q (q (q (q (w 0x147c27a81a7014e 0xc428a81e1055e 0x1f404c80cd092a 0x18c41e285230a32) (w 0xe400b85250112 0x17c428883c1078e 0x1254018851509ea 0x146403e8099019a)) (q (w 0x18c41e28523078e 0x5c29280890a22 0x174c1f780b28037 0xb1421a842f07c2) (w 0x6c28b807704ca 0x129c29380310a2a 0x149405a8099092a 0x334044807d002e))) (q (q (w 0x148c1e080b10196 0xf1c28c8631078a 0x8e424a401b8a22 0xeb2018c0170a4a) (w 0x18d42934039867e 0xf14291405f84ae 0x2440df40b186ce 0x1f405481a7019e)) (q (w 0x24600d85110c62 0x2a608583d50289 0x2c411a85af06f2 0x135428e8091009e) (w 0xf7403e81a90126 0x18c405a869d087e 0x5c29280890a22 0xdd2070c01b0a36)))) (q (q (q (w 0x7ec2d383790152 0x454090852306ba 0x2440278045027a 0x10e421f84c507ba) (w 0x135403e81a90126 0x13d400b85250a3a 0x13e07085150a22 0x29c2eb867f0205)) (q (w 0xa9428b85290086 0x32409f84a7053a 0x8cc1208495008a 0x13c17b82f90532) (w 0x144431880b50be2 0x2240d380170a4a 0x38428a801b0a36 0x149428880b109ea))) (q (q (w 0x2c4288401b802e 0x146a021c0170a4a 0x16e4018c031019a 0x149428886310446) (w 0x8d4018404f802e 0x5c29285110c62 0x1f61e285108063 0x226291830d0a4d)) (q (w 0x1124196833f0a51 0x29416c83cb0906 0xf1c33080890a32 0x3a407b85210782) (w 0x6bc0d98263097a 0x144431881bb0362 0x1f402180170a4a 0x24627a813b01e2))))) (q (q (q (q (w 0xf040e5867b00bd 0x4ec0df810f0206 0xb6430e84830856 0x12404883c70a32) (w 0x148c28884f5027a 0x5c292801b00fa 0x8cc33c83d280bf 0x17c19e801d06ea)) (q (w 0x120c245842b07ba 0x5c29282d90c3a 0x1f429180430036 0x13d41e385190276) (w 0x90424a401d8a22 0x187424685c905f2 0x12f4063851b05a6 0x1141e38519003a))) (q (q (w 0x144431880b5027a 0x148c00d80170a4a 0x97a00ec4f500fa 0xd741bc80110252) (w 0x13141ee804f043e 0x122c04e809b0836 0xb6430e819b0906 0x10c00d80170a4a)) (q (w 0x7428a82010062 0x110a018c07d0a46 0x146c169861d0366 0x146401884bd018e) (w 0x14942888631078e 0x1f4291801b002e 0x76289801d0a2a 0x8cc120822d0929)))) (q (q (q (w 0x1a7417c81fb0a2a 0x123426285c906ba 0x18c405a861d0906 0x10c00d80170a4a) (w 0x740908523022a 0x144404284f50a22 0x105c03a80008063 0xcc03780710166)) (q (w 0xf9c05680ab00a2 0x8fc30e848f07c2 0x1a4c25e40018476 0x146c2888631018e) (w 0x26434840338062 0x149405a80330002 0x484291801b002e 0x135428984f5003a))) (q (q (w 0x125406384bd0a3a 0x146c06584a7019a 0x628886310062 0x145413281e70a2d) (w 0x14841008257066a 0xf1c29380890a32 0xdd4185833d0782 0x13141ee835b06ba)) (q (w 0x1874241848b0856 0x10c00d80170a4a 0x740908523022a 0x146c06384bd09ea) (w 0x428886310062 0x146c06384bd0d26 0x628886310062 0x6e0d980a10349)))))) (q (q (q (q (q (w 0x16d200ec2a10d05 0x4a018c2a50482 0xeac1964013802a 0xb6425c8612802b) (w 0xcfc033403384ca 0x2040be40438732 0x14607e817a809f 0x7a00ec4230039)) (q (w 0x17e0be817f01f2 0x19d2033c68d03b1 0x17941dd406f872e 0x65c2f44071876e) (w 0x1f6234838880eb 0x12c4004800b0945 0x32042c4b1000a 0x16240058009000a))) (q (q (w 0x2400284dc801b 0x15aa044c5510016 0x362048c54d0402 0x1427140938646) (w 0x14ba04dc0090016 0x26a04ec4a900ee 0x141fc409b8af6 0x2962c380090016)) (q (w 0xed2053c00b07f9 0x13e2054c3250642 0x1642014c02f0052 0x89411181db0402) (w 0x2b60ed8224805f 0xbe2007c00f0c11 0x81c07740b185a6 0x3a605e844081c3)))) (q (q (q (w 0x3ae1d181950771 0x752058c2410161 0x9fc1c081f30432 0x5ec35c869a81df) (w 0x198207ac0fd0816 0xb7207bc36302ce 0x5ea07fc0f30d72 0x1272080c16502d2)) (q (w 0x40e3078499046a 0x5ea053c58d014d 0xb4c2ba40d781ae 0x426169849a820b) (w 0x35a085c0f90d75 0xd9c2ab40d781b6 0x2c206410d8aaa 0xffa087c009000a))) (q (q (w 0x45e00480050016 0x150208fc3a3076d 0xe629c853d0072 0x45a094c017016d) (w 0xa942ad41178b16 0xa942a0412b8956 0xb7c267412f8952 0x4ac11a84b28263)) (q (w 0x4ae17982f705f2 0x13042a580d30ab1 0x3542bb41338a92 0x15e426184e10aea) (w 0x116c22240d58a86 0x5163408294826f 0x12020aac21505d5 0x20c06e415d818a))))) (q (q (q (q (w 0x6dc21040dd8102 0x79c0e3814482bf 0x79407085cc828b 0x1a042de86ad0cde) (w 0xc9c0f381c70cf6 0xc9c0a240e1866e 0x42e073810a828b 0x182a0b1c1d70cf9)) (q (w 0x19c1a881d103ee 0x5a60c786510296 0x820b5c0f90691 0x125a010c009000a) (w 0x150429c853d0c7a 0x5e616a853082e3 0x10ec242866b0c39 0x30c0af81bc8327))) (q (q (w 0x17e433086ba82bf 0x66606484a0832f 0x12a2087c4c7021d 0xe64011417182e2) (w 0x12a429f8541097e 0x164202419b8c5a 0x195a0cec08509d6 0x2f401140d181a2)) (q (w 0xc606080308047 0x1982033c18f00cd 0x17e407b40bd8bf2 0x3562b680d48183) (w 0x88a077c32301dd 0x74412c40f7846e 0x159406984ca8357 0x92069c59f0aea)))) (q (q (q (w 0x10e4211842b0922 0x12a429881790c86 0x14e429f84d90a82 0x12b429d852f0a56) (w 0x244173402585e6 0x14c2048c54d0ad6 0x184c24184a9003a 0x5e6354852e803b)) (q (w 0xb6425f41ad85b6 0x6b60d681bd8a62 0x1e200dc14f0035 0x6dc27541c78316) (w 0x6bc27541c9836a 0x76c2b841d18362 0x76611c80ac83ab 0x2dc0efc0f30691))) (q (q (w 0x7860c581bf01ce 0xc34078868700f9 0x1f6021839906ce 0x142c28785090a0e) (w 0x4c04341e38a1a 0x5fc0cf80650272 0x6e40f180f302f6 0x39c0f08075018e)) (q (w 0x62c0df81a701ca 0x62c07381bf02d6 0x15fc048857c80eb 0x16da048c55f0b06) (w 0x264019416b89a2 0x14c4169801c8067 0x14bc29f8533013a 0x30c1e18541034e)))))))) (q (q (q (q (q (q (q (w 0x3cc09d81210372 0x6fc07280e7016e 0xcc27f401d8316 0x1582019c50d0976) (w 0xf0c019412181e6 0x6e4090850f09fa 0x394073801d018e 0x62c0df81a700ea)) (q (w 0x960128532803b 0x60c019c19d0135 0x159c20d802e80eb 0x34c11a843901aa) (w 0x24409982f70b62 0x38c0a781a5012e 0xdc022803f0082 0x60c05a8119027a))) (q (q (w 0x12b405a802508c6 0x15e403b8426804b 0x168c2c28569096e 0x118c0678075004a) (w 0x960c684ad016a 0x18430c83990b29 0x212030c5b10d12 0xc602c81170062)) (q (w 0x16ac1d8839908a5 0xbbc120843d0b6a 0x1860308109020a 0xe64132830d07b5) (w 0x16042bf857d0ad6 0x1d6030855f0b06 0x99403b82d308fd 0x16142b484b70af2)))) (q (q (q (w 0x9406280750b46 0x6fc0c1818d095a 0x2dc00e80b5071a 0x1d61e38170804b) (w 0x8c08740918306 0x66a011c059010a 0x3140c68183078e 0x6fc0f4818d0122)) (q (w 0x740e58057004a 0xf0c0304025816e 0x2461e2853280c3 0x18406283c50335) (w 0x6340c180b50122 0x940df818d095a 0x18601283c50a82 0x3f419b83610275))) (q (q (w 0x2dc01280610123 0xc0df4025803a 0x19141154061804a 0x7ec23c81d707ba) (w 0x13a42db85d50a5a 0xd9c1cc833f05c6 0x14f429c809d0d52 0x60c29d852f0a7e)) (q (w 0x32c0308541037e 0xf0c2984061804a 0x16dc23884230d06 0x14e404e82a10732) (w 0x12a4297853f0a7a 0x3561e280d38a82 0x18601280cb00c2 0x143425d846d0281))))) (q (q (q (q (w 0x13f4252850f09ee 0x13da071c1cb00ae 0x18407183c50122 0x7401280c70196) (w 0x1861b38440804b 0x137c02c829b0859 0x6bc0d8809b021e 0x182048c1a70366)) (q (w 0x14f429984bf0536 0x2d4030c53b0a5e 0x6d40db807881c7 0x69c05a809101c6) (w 0x2fc0cc86b081c7 0xf4424685c90882 0x161405a8131099e 0x16842ce83670392))) (q (q (w 0x2fe0d380e30ad2 0x12fc14d83990859 0x244297853f0a66 0x34a048c0b5034e) (w 0xf142a080910186 0x4041a44091817e 0x7405b809101fa 0x292048c0250376)) (q (w 0xf3424485ab0b6e 0x45c04283670542 0x6c400684df00b2 0x5aa042c1a7035e) (w 0x14e41b386a90732 0x14ec297853f0a7a 0x2fe0d38085014b 0x35405f81d10a81)))) (q (q (q (w 0x25604a84f6817f 0x24406580bf01ea 0x5c00e80250376 0x12fc07484a8803b) (w 0x8c04d40258a66 0x2fe0c681c48123 0x72c34b8649066d 0x212069c3c501fa)) (q (w 0x1b2c27580d3078a 0x7140d8818d0316 0x21600e862f0386 0x14fc05283c30359) (w 0x71c0db8541034e 0x60c0e1862f010a 0x29600e81c5031a 0x3f4069c6d50275))) (q (q (w 0x62c05280d580ae 0x7404284f7038a 0x29604a81c0810b 0x1acc052862f0125) (w 0x70c35f84f68127 0x21404980ed0442 0xa8c25f401d803a 0x5c419f80c50762)) (q (w 0x2d429e85330a72 0x24e25680858a82 0x17041b3805306e9 0xf941ee853b011e) (w 0xec423e8479077a 0x27424b86a9067e 0x14bc29e85390952 0x24c06680538a82)))))) (q (q (q (q (q (w 0xf040df8183031a 0x1a8a049c01d016a 0x140c03c852d01e6 0x18429981b5036e) (w 0x14ec29e8367034e 0x14c401b8068814b 0x1a62d483bf0c2e 0x8fc11d839f082d)) (q (w 0x117423883750b6e 0x14d409383d900d2 0x14ec1b384d90a56 0xe52034c33f077a) (w 0x534080817d0d6e 0x61c03481b902de 0x2740298497030a 0x29406380cd097e))) (q (q (w 0x14e42548179067e 0xc4c05a85410a7a 0x741e084f7077a 0xfda029c0930376) (w 0x1842a04069847e 0x69c02980c30196 0x741e083bd0126 0x5840074053816a)) (q (w 0x8f4314828d013e 0x174c059808d011e 0x115c1f083e50b56 0x14c41b3835b08b2) (w 0x136425481790a76 0x14bc29e85350a56 0x1a64043805d0a82 0xc2c1c9818100e6)))) (q (q (q (w 0x6340c5812700ae 0x3d408a81250306 0x4fc09d86b9006e 0x2d402980fd077e) (w 0x741e084f7077a 0x14e0ee861c801f 0xb4c17b843b090a 0xef429d83bf0a62)) (q (w 0x18741aa837480bb 0x70c24283dd034e 0xd9c1d8847308f2 0x14f42a08627067e) (w 0x14e41de853b02f2 0x14cc05c805c80c3 0x12a429e800f00c2 0x17600e83c102f2))) (q (q (w 0x4ec0c5812d00f1 0x3f407a862f0386 0x741e084f700ba 0xf0429e401d801e) (w 0x3c05f801c80bb 0x3d427b400f802e 0x18633581e2803b 0xf041e280b70006)) (q (w 0x10c2c38008810f 0x3cc00680a701ae 0x10c4027817b01e2 0x2ba021c1a70342) (w 0x77c08b404f8132 0x77c0e840438086 0x3c0df81af0086 0x126a021c0870c22))))) (q (q (q (q (w 0xc416980c500ea 0x2d404d80330046 0x4ec0ba83fa8047 0xa2018c5f10092) (w 0x5d4235804d06e2 0xc409d83c701f6 0x62c0c480cf0036 0x46409e80ed0386)) (q (w 0xafc1e383068037 0xdc40e781d303d6 0x11402a8041026a 0x8c08c813d0036) (w 0x62c0c481830386 0x6cc04840238006 0x6240c180230362 0x1042011c0030316))) (q (q (w 0x133c2ad812b08ca 0x314022806d0af2 0x46400d83c7027a 0x167427580b90386) (w 0x8c2c284b703a2 0x10c0c4818b0006 0xf141e08087001e 0xac0a880608037)) (q (w 0x8e007801b031a 0x161c19f830d0029 0x29c08b8059003e 0x184407984eb001a) (w 0x3c40a581470046 0xac0a8807f02fe 0xf14007801b031a 0x14ec03e8538801b)))) (q (q (q (w 0xcba00ac53f0a7a 0x3c40bb806b04ea 0x6e0b286bb02ae 0x6fc2a081a70029) (w 0x9c0684015801a 0xd641ad869f020e 0x112426283dd065a 0x7fc238847902b6)) (q (w 0xc3418781270072 0x1e41cc833f06ce 0x14f429a853b0a72 0x6240c1800d0a7e) (w 0x342a080150316 0x20c35c83f2802b 0x7e079817b02fe 0x12a401282a50a65))) (q (q (w 0x8e402785308047 0xdc023852d077e 0x4e4039808307e6 0x6f2012c17b02fe) (w 0xf4a013c3d1077e 0x8ac29881bd03f6 0x8cc11c852d077e 0xf74197837503ae)) (q (w 0x120c245842b0892 0x125c01280f1004e 0x6dc25f8023019a 0x69c00f8079025a) (w 0x540e281bf016a 0x13dc29d8367067e 0x95a00fc00f001a 0xe54241825d0856))))))) (w 0x6d40b784bf004e 0xefc29881bf034e 0x54189801f029a 0x7e006853b06ce))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,182),(1,123707608998071),(2,1026919682631073927),(4,1026919682631073931),(5,1026919682631073939),(6,1117024664419786935),(7,16644751543),(9,101167351849095),(10,9150675063626861953207),(11,241),(13,59487861686870414517395828986201571431),(14,127006076764343),(15,41210936227062726870331637467263672423),(16,1026919682631073959),(19,14020619972993761509436),(21,968375087236792473),(23,827014676888993628745944915982),(26,124806650757288),(28,113648177709826069249294392),(30,123708749971630),(37,7674777888649368625296),(40,1040432681274720431),(41,1711455826915188828),(43,74962256293718160435437736),(46,16309420144),(47,69823878640316744065187990),(51,1121529363692970164),(52,1002765587665289297588407255057),(55,136903694671989),(56,1121529363692978356),(60,102266662387880),(61,38386042613891027168578909860843192334),(66,5030631862445970854615120901505080),(68,927840490828922958),(74,12685000872),(84,16711983320),(86,12322888959833724805134),(88,12987016787981838319633),(91,16107962542),(94,75264561576132708304060583),(96,75264561576132708304052391),(105,133056142106790),(106,74962330121229600699048104),(107,828762946549137542),(108,1026919682832433320),(109,98416089710726),(110,1022435325195247754),(111,14905419600110310195234),(112,5030636817228700979763500968902807),(117,136905506881717),(119,132505983983824),(122,127005942538415),(123,12322861933837510909966),(127,8633913996643820470441),(128,103916131229862),(129,1080977169931051089),(133,8929264565456276480169),(134,1080992567254687822),(143,1121529913448792245),(148,1835182),(151,1116994972370608217),(155,6789212565475876470904),(162,74962256293718162583183510),(164,247614002861602096447494873094),(170,1008927827197329617),(172,279807395206457740615961870370),(174,11611119761),(175,8412544052312505786507),(177,118207566995527),(180,616567288431679148076333121704),(182,616567288431679170618536394952),(201,1589871831115718748),(203,616567288431679147526644490420),(213,1008923428546789520),(222,119859250954333),(229,16242262243),(230,936862535705018507),(234,8486484108109022879815),(236,100949475365900790123339790),(248,8597218685024632193230),(267,132506856521900),(291,1026944424327389391),(294,1026944424931295389),(299,190221619183645),(301,1080981022584717456),(316,1089990971155439762),(347,104580053358429769665429575),(370,1026944424931451080),(374,123160135155868),(378,34155733486843123370377230),(386,8302016736649549185180),(393,15705358563),(394,1062978720112394410),(401,1974501),(411,9150666051479267508390),(419,1711431636249649181),(424,1080992019110232232),(433,9187577558973266985127),(436,16175169737),(441,130307833176236),(445,13577312602188029493265),(492,15089887040847405711394),(494,3481969),(495,1932097572630560800),(496,3547423),(499,3547421),(500,3121439),(505,98416425255046),(517,1040432681274695830),(520,12765628834750780792861),(521,2842959),(523,15052993570294320398402),(524,136901815623840),(525,3383631),(530,1507361),(532,12349317265),(533,3383643),(534,4280081522647009329181),(539,1990830),(546,1026919683100868776),(547,1040455773166624934),(548,3383655),(557,15369437304),(559,73753441132041179422449815),(561,123159933321309),(576,11611144349),(578,3416445),(617,95667310641286),(622,927821796849270862),(626,7822338331537795268742),(722,125359158403281),(725,3449209),(731,13872496542763753201752),(736,36574175489444981777039408),(739,12483035160),(745,3449175),(749,96218878427275),(752,2892111),(765,16711647415),(776,12550865069),(777,1711434386572542012),(779,103915594293390),(789,106696891032379381192032336),(791,1482912),(796,136905372786896),(800,12322906976431257542726),(803,136901480038566),(805,8486475169637500305608),(807,1121520017039089872),(809,16308920494),(814,1855536378965262368),(815,1080992019110232231),(817,208923651833948),(818,36574286156395326617550880),(819,29319845686895725909377041),(822,15101239470),(826,136905573990583),(829,1044962122311327951),(839,121510666248348),(844,11745288327),(846,12987016787981905813536),(847,13577348635934797389872),(848,12765628834750780792858),(849,932346290217803942),(850,4908912642396202648349303235002568),(851,136901748514989),(855,16711606432),(860,11745411211),(862,16443179189),(872,75264635363083714307678375),(873,75264635363083714307678358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1319548,get4 s1319548 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1319548 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x123416f824107bd 0x12fc01384970a66 0x2d406480cb034e 0x36c0e281bf02be) (w 0x5fc0a980fb01e6 0x13dc00f807f0056 0x3c29b853b06ce 0x3429c8015001a)) (q (w 0x21200fc00d0a7a 0xa4a011c533025e 0x14c412b825d08be 0x16ac1d68397077e) (w 0xa6422e84610856 0xcfc0c185c10d3e 0xb841e5402586ce 0x8ec0344029873e))) (q (q (w 0x2640fe82c68063 0xa9c1df84170a62 0x16ac1d683b10792 0xdd422e84610856) (w 0x6a406f83d90062 0x1364295853506ce 0xa401380250286 0x3340638497097e)) (q (w 0xd9c19f81830046 0x1e4093818d0952 0x9a011c18b0312 0x8c0e181a7036e) (w 0xd9c00a8313001e 0x7c0c5818900f2 0xc406f4015801a 0xc2406684970286)))) (q (q (q (w 0xe8414c82a50a66 0xeb41d88233073e 0xf742d5837706ea 0x49c00a848b0912) (w 0x14ac26c80790952 0x6240c1800d0a6a 0xcfc00f818b031a 0x14e4006853b06ce)) (q (w 0x1504006853d001a 0x6c0154015801a 0x10b4241812f0892 0xb7c0df81a70c26) (w 0xcfc29f8399001e 0xe404585b68037 0x12241f385ab0156 0x6fc0d38613091e))) (q (q (w 0xf0c29881bd0132 0x6c29980cb0952 0xe6425f8015016a 0x3429c853d0a7e) (w 0x6e00a83bd038a 0x14c4197816304ad 0x4ec1e180f102ea 0x10ac22484f7023a)) (q (w 0xe6419f803908e2 0x14fc29c84bf00f2 0x6240c18015001e 0x14f400d800d0316) (w 0x6e00a83bd001a 0xcfc15282410cc9 0x12a429984970732 0x6fa00fc53f0a72))))) (q (q (q (q (w 0x6d40df4023836e 0x314061801e804b 0x71400fc0b5018e 0x1e2013c00d0036) (w 0x3400d801f0902 0x14f4013818b0312 0x5600a83bd001a 0x3600a800d0a81)) (q (w 0x111c0a2811101c1 0x69c03d40158cf6 0xe641b380f9037e 0x2540df401b8472) (w 0x334249803b0036 0x142405b850d09f6 0x341e281cb002a 0xc05b4015801e))) (q (q (w 0x5628580150007 0x15c00dc18b01e9 0x341e281cb002a 0x42a00fc4f7002b) (w 0x34c02b40278316 0x9c06a801e8053 0x10dc00ac00d002a 0xe4c06e8180803f)) (q (w 0x62c02b80278d72 0x5400f80fd01ea 0xc0e2800d001e 0x6c014400389ee) (w 0xc006801581fa 0x3f400d8057004e 0x143c006800f0006 0x9c00680150007)))) (q (q (q (w 0xc07e801b066e 0xe00b800f001a 0x22006c4130c81 0xdcc1c0400f8bb6) (w 0x9ec1418394802b 0x14ec00686a08037 0xa42006c5310a5a 0x7d40f783b5071e)) (q (w 0x9e1e08510803f 0x18e4325838f0ce9 0xa014c00305fe 0x14f41b383cb00de) (w 0x104421584830052 0x14c4296853b097e 0xf041de82d1004e 0x26400640298d1e))) (q (q (w 0xa440eb8531097e 0xc24182823304f6 0xf041de82d10052 0xc2400f8002801b) (w 0x9c29b824d018e 0x552006c3c1001a 0x120400a401f8356 0x10ac15b8640802b)) (q (w 0x1392013c2010836 0xda422282150036 0x2c00280350012 0xdcc10b8113002a) (w 0x10a406283230c5e 0x1972002c3bd02ba 0x120c0294009804e 0x2405a80148017)))))) (q (q (q (q (q (w 0x1424b801f046e 0x14b429882ed05a2 0x3429983bd0a76 0x2d400540058782) (w 0x14f411a8009004e 0x14c4296853b000a 0xef4168800d0a66 0x31402d40058782)) (q (w 0x14dc2d280ee8013 0x1442005c3c1000a 0x125a006c2af0006 0xbd401b803b0012) (w 0xbb417585330436 0x804005853d001a 0x14c4296853b0b4a 0x1414c827f0a6e))) (q (q (w 0x161e083bd05a2 0x199a004c10d0795 0x28426e400b846e 0x2ec005400d8146) (w 0x9ec13f864a8017 0xb94002864b0d4a 0x8040178562800b 0x6e0d781be802b)) (q (w 0x8dc17c85e101ed 0x5600a8222803f 0x18aa005c2010015 0x65408f40278532) (w 0x193c15780048053 0x6241b18002800b 0xbe35e86d08057 0xd42018c19305ed)))) (q (q (q (w 0x65c1db80e703ee 0x5cc0d081be8067 0xee413e8272806b 0xd3c038403984f2) (w 0x17c06040418322 0x11140c8804102fe 0x10601a814b02a2 0x19b401e82470399)) (q (w 0xd040a4403d8a0a 0x44132826103fa 0xb14163832d0662 0xf8421584490166) (w 0xb64004848f0906 0x25c006830d0982 0xe5c05a85590a96 0x15541e083c7034a))) (q (q (w 0xf140d7802b0832 0x18442a980890006 0x13ec2ab80fd01e6 0x2607880170a9e) (w 0xf2006c1750035 0x3f405b84d3005a 0xc03380bd069a 0x5c031800d0782)) (q (w 0x640bb81750012 0x3f404a400980e6 0xc03380bd0222 0x241e081a5035e) (w 0x68c0ba8177002e 0xa004c175037e 0x2601a80090c8e 0x2427b86a30a59))))) (q (q (q (q (w 0xba006c003031e 0x5c27b8003031e 0xf2c1f480b28023 0x14c40de83670132) (w 0xef41df80370a76 0x65c25f80b50c2e 0x1e401181c5037e 0x3cc36883970022)) (q (w 0xc0c7800d01fa 0x13dc00b853d00e6 0x2f2004c0010012 0x102c0bf817d02ce) (w 0xf04001818f0da6 0x360008009002e 0x19a008c0030001 0x39402581690666))) (q (q (w 0x19b406682470082 0x5f4329814b0252 0x440c786af02fe 0x5c00684fb0a0a) (w 0x65a006c0010012 0x102c0be81670722 0x13dc001818f0da6 0x5c0048001001a)) (q (w 0x3607f80d88013 0xa432381f70cbd 0x5fa008c14d01d6 0x2200cc647006a) (w 0x2a40b6401b803e 0x8940ea855c803f 0x840bd4015802a 0x63c1d4845b026e)))) (q (q (q (w 0x1abc00140218006 0x3940dc85fa8053 0x7d400f83510022 0xeec004821d04b6) (w 0x1a3a00fc003031e 0x193c00281f10596 0x50c1a38158800b 0xc0c1bd837505a2)) (q (w 0xeec00f8397067a 0xa6414f82770cea 0x174c22e828f051a 0x107420f841b090a) (w 0x63c03b81db03b2 0xbcc2e380c7097e 0x14e429584d90006 0x33424b803b0472))) (q (q (w 0x12015c0290012 0x14bc15783bb003e 0x63c1d4845b0056 0xa406380cd0006) (w 0x1629e8009043a 0x14001818f0039 0x17ec0d78020800b 0x3e400ec0030d4e)) (q (w 0xc0c780050032 0xa62fd8002803f 0xa40d783c10179 0x63c0028019003e) (w 0x7e05b80058006 0x102c1f98013027d 0xc0c780fd00a2 0x5fc34c801e8027))))))) (q (q (q (q (w 0x19406b8003031e 0xc0c7864702fe 0x10e420d80148053 0x204299869d046a) (w 0x118c0be80d700ba 0x2f40118391077e 0x740b780b5001a 0x116c01b85fb038a)) (q (w 0x3ec07980090752 0x4c0c7802906c6 0x36001801f000a 0x4401086170bf5) (w 0x4c01480f30006 0x2f2006c00d003e 0x63c1b1800d0d7a 0x7c01480030026))) (q (q (w 0xf1435e8196801b 0xa41b1800d077a 0x7c001818f0026 0x460028532801b) (w 0xa441b286630065 0x14bc0eb8039062a 0x2b411283bd0246 0x106c24281fb0a76)) (q (w 0x10e421d801b0016 0x63c29880b105a6 0x2dc00680070006 0xec29c853d000a) (w 0x9c01840078012 0x12fa005c36705f2 0x65c00582df004a 0x14f4001818f077e)))) (q (q (w 0x125c00383c30a76 0x2410e80110206 0x7c079801c800f 0x63c00380098032) (w 0x63c00440078006 0x5bc00740098006 0xea422d836301e6 0x63c2fd800d007e)) (q (w 0x6e2005c0070006 0x2c08081390236 0xfc2fd81c5018a 0x1c0068003031e) (w 0x109400280b70012 0x7a002c003031e 0x14001818f01ea 0x1002e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h15 h23 h31 h55 h59 h61 h62 h79 h88 h95 h96 h97 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have good : Claims4 f s1319548 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1866,Z3524,(R (R u1 Z18 1) u2 2)⟩,⟨Z554,(R u98 Z2157 98),Z3868,Z554⟩,⟨Z966,Z2479,(R Z4025 u23 23),Z966⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4137,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1980 u47 47),Z3684,(R Z191 u66 66)⟩,⟨Z650,Z2233,Z3916,Z650⟩,⟨Z1064,(R u98 (R u82 Z2583 82) 98),(R Z4044 u27 27),Z1064⟩,⟨(R u125 Z1480 125),(R u62 Z2978 62),Z4163,(R u125 Z1480 125)⟩⟩,⟨⟨Z332,Z2031,Z3762,Z332⟩,⟨Z795,Z2281,Z3949,Z795⟩,⟨Z1198,Z2653,(R Z4063 u29 29),Z1198⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u127 (R u125 Z3163 125) 127),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z2070,Z3828,(R u65 Z434 65)⟩,⟨(R u82 Z901 82),(R u62 Z2348 62),Z3997,(R u82 Z901 82)⟩,⟨(R u18 Z1308 18),(R u125 Z2744 125),Z4117,(R u18 Z1308 18)⟩,⟨Z1777,Z3339,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1899 u97 97),Z3601,(R u65 Z29 65)⟩,⟨Z565,(R (R Z2193 u47 47) u59 59),Z3876,Z565⟩,⟨(R u18 Z981 18),(R (R Z2486 u111 111) u128 128),(R Z4029 u23 23),(R u18 Z981 18)⟩,⟨(R u96 Z1421 96),(R (R Z2934 u59 59) u61 61),Z4144,(R u96 Z1421 96)⟩⟩,⟨⟨(R u65 Z221 65),Z1991,Z3721,(R u65 Z221 65)⟩,⟨Z671,Z2250,(R Z3924 u29 29),Z671⟩,⟨(R u18 Z1077 18),Z2597,(R Z4048 u27 27),(R u18 Z1077 18)⟩,⟨(R u62 Z1519 62),Z3071,(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨Z345,Z2043,Z3784,Z345⟩,⟨(R u96 Z820 96),(R (R Z2302 u47 47) u61 61),Z3955,(R u96 Z820 96)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2665,Z4103,(R (R Z1256 u27 27) u29 29)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u62 Z3196 62),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2083,Z3833,(R u65 Z450 65)⟩,⟨(R u82 Z909 82),Z2370,Z4008,(R u82 Z909 82)⟩,⟨(R u82 Z1325 82),(R u62 Z2767 62),Z4122,(R u82 Z1325 82)⟩,⟨Z1790,Z3460,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1936 98),Z3632,(R u1 Z101 1)⟩,⟨Z597,(R (R Z2217 u111 111) u123 123),Z3881,Z597⟩,⟨(R u82 Z1000 82),Z2512,(R (R Z4034 u27 27) u29 29),(R u82 Z1000 82)⟩,⟨Z1429,(R u125 Z2945 125),Z4153,Z1429⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2010 u111 111) u119 119),Z3738,(R u65 Z233 65)⟩,⟨(R u31 (R u15 Z738 15) 31),Z2257,Z3933,(R u31 (R u15 Z738 15) 31)⟩,⟨(R u82 Z1109 82),(R (R Z2620 u55 55) u59 59),(R Z4055 u29 29),(R u82 Z1109 82)⟩,⟨(R u96 Z1528 96),(R (R Z3096 u59 59) u64 64),(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨Z357,Z2051,Z3792,Z357⟩,⟨(R u18 (R u1 Z836 1) 18),Z2329,(R Z3981 u23 23),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1274,Z2696,Z4107,Z1274⟩,⟨(R u98 Z1736 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z472,Z2106,Z3858,Z472⟩,⟨Z917,(R Z2380 u126 126),Z4013,Z917⟩,⟨Z1369,(R Z2800 u126 126),Z4127,Z1369⟩,⟨(R u98 Z1828 98),Z3488,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1948 98),Z3644,(R u65 Z128 65)⟩,⟨(R u15 Z622 15),Z2223,Z3906,(R u15 Z622 15)⟩,⟨Z1051,(R u34 (R u18 Z2551 18) 34),(R Z4040 u27 27),Z1051⟩,⟨(R u96 Z1438 96),(R u62 Z2966 62),Z4158,(R u96 Z1438 96)⟩⟩,⟨⟨(R u15 Z305 15),Z2021,Z3758,(R u15 Z305 15)⟩,⟨(R u15 Z784 15),Z2265,Z3942,(R u15 Z784 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z2644 u123 123),(R Z4059 u29 29),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z1551 u126 126),(R (R Z3120 u123 123) u128 128),(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨(R Z402 u88 88),Z2059,Z3809,(R Z402 u88 88)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u62 Z2339 62),(R Z3985 u29 29),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1290 18),(R (R Z2721 u55 55) u61 61),Z4111,(R u18 Z1290 18)⟩,⟨Z1751,Z3328,Z1751,Z1751⟩⟩,⟨⟨Z521,(R u98 Z2145 98),Z3862,Z521⟩,⟨Z952,(R (R Z2459 u47 47) u64 64),(R Z4020 u23 23),Z952⟩,⟨(R Z1388 u95 95),(R (R Z2883 u55 55) u64 64),Z4131,(R Z1388 u95 95)⟩,⟨(R u98 Z1841 98),Z3495,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1872,Z3546,(R u65 Z25 65)⟩,⟨Z558,(R u98 Z2160 98),Z3873,Z558⟩,⟨Z967,(R (R Z2482 u111 111) u128 128),(R Z4026 u23 23),Z967⟩,⟨Z1394,(R (R (R Z2910 u88 88) u119 119) u128 128),Z4138,Z1394⟩⟩,⟨⟨Z194,(R (R Z1982 u47 47) u55 55),Z3716,Z194⟩,⟨Z652,Z2240,Z3921,Z652⟩,⟨Z1065,(R u98 (R u82 Z2586 82) 98),(R Z4045 u27 27),Z1065⟩,⟨(R u125 Z1482 125),Z2995,Z4165,(R u125 Z1482 125)⟩⟩,⟨⟨Z333,Z2039,Z3763,Z333⟩,⟨(R u96 Z815 96),(R (R Z2297 u47 47) u61 61),Z3951,(R u96 Z815 96)⟩,⟨Z1201,Z2654,Z4083,Z1201⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R u127 (R u125 Z3164 125) 127),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z2074,Z3829,(R u65 Z443 65)⟩,⟨(R u82 Z902 82),Z2356,Z4000,(R u82 Z902 82)⟩,⟨(R u82 Z1316 82),(R Z2749 u119 119),Z4119,(R u82 Z1316 82)⟩,⟨Z1779,Z3341,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1903 u97 97),Z3602,(R u65 Z31 65)⟩,⟨Z581,(R Z2194 u59 59),Z3877,Z581⟩,⟨(R u18 Z983 18),Z2488,(R Z4030 u23 23),(R u18 Z983 18)⟩,⟨(R u96 Z1425 96),(R (R Z2935 u59 59) u61 61),Z4146,(R u96 Z1425 96)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z2005 u111 111) u119 119),Z3733,(R u65 Z226 65)⟩,⟨Z694,Z2252,Z3928,Z694⟩,⟨(R u18 Z1087 18),(R (R Z2615 u55 55) u59 59),(R Z4051 u29 29),(R u18 Z1087 18)⟩,⟨(R u62 Z1520 62),(R (R Z3092 u59 59) u64 64),(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨(R Z347 u79 79),Z2045,Z3786,(R Z347 u79 79)⟩,⟨(R u96 Z822 96),(R u125 Z2308 125),Z3957,(R u96 Z822 96)⟩,⟨Z1262,Z2678,Z4104,Z1262⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2091,Z3835,(R u65 Z452 65)⟩,⟨(R u82 Z910 82),(R Z2376 u126 126),Z4010,(R u82 Z910 82)⟩,⟨(R u82 Z1328 82),(R u62 Z2768 62),Z4124,(R u82 Z1328 82)⟩,⟨(R Z1795 u97 97),Z3463,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1937 98),Z3633,(R u65 Z125 65)⟩,⟨Z598,(R (R Z2219 u111 111) u123 123),(R Z3900 u23 23),Z598⟩,⟨(R u82 Z1011 82),(R Z2537 u97 97),(R Z4036 u27 27),(R u82 Z1011 82)⟩,⟨(R u96 Z1432 96),(R u125 Z2956 125),Z4154,(R u96 Z1432 96)⟩⟩,⟨⟨Z249,Z2011,Z3739,Z249⟩,⟨(R (R u15 Z746 15) u47 47),Z2259,Z3936,(R (R u15 Z746 15) u47 47)⟩,⟨(R u82 Z1120 82),Z2630,(R Z4056 u29 29),(R u82 Z1120 82)⟩,⟨(R u96 Z1529 96),Z3117,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z372,Z2053,Z3801,Z372⟩,⟨(R u18 (R u1 Z838 1) 18),(R u62 Z2332 62),(R Z3982 u23 23),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1277,Z2697,Z4108,Z1277⟩,⟨(R u98 Z1739 98),Z3317,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z512,(R Z2115 u97 97),Z3859,Z512⟩,⟨Z948,Z2435,Z4014,Z948⟩,⟨Z1370,(R Z2804 u126 126),Z4128,Z1370⟩,⟨(R u98 Z1836 98),Z3489,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1949 98),Z3680,(R u65 Z129 65)⟩,⟨Z625,Z2229,Z3908,Z625⟩,⟨Z1052,(R u34 (R u18 Z2560 18) 34),(R Z4041 u27 27),Z1052⟩,⟨(R u96 Z1439 96),(R u62 Z2971 62),Z4159,(R u96 Z1439 96)⟩⟩,⟨⟨(R u15 Z309 15),Z2027,Z3759,(R u15 Z309 15)⟩,⟨(R u15 Z786 15),Z2266,(R Z3943 u23 23),(R u15 Z786 15)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R Z4060 u29 29),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u96 Z1644 96),(R (R Z3122 u123 123) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z403 u88 88),Z2060,Z3823,(R Z403 u88 88)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u62 Z2341 62),(R Z3986 u29 29),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1293 18),(R (R Z2722 u55 55) u61 61),Z4112,(R u18 Z1293 18)⟩,⟨Z1763,Z3333,Z1763,Z1763⟩⟩,⟨⟨Z541,(R u98 Z2148 98),Z3863,Z541⟩,⟨Z960,(R (R Z2460 u47 47) u64 64),(R Z4022 u23 23),Z960⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2884 u55 55) u64 64),Z4134,(R (R Z1389 u95 95) u123 123)⟩,⟨Z1852,Z3496,Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1882,Z3553,(R u65 Z26 65)⟩,⟨(R Z559 u79 79),Z2166,Z3874,(R Z559 u79 79)⟩,⟨Z970,(R (R Z2484 u111 111) u128 128),(R Z4027 u23 23),Z970⟩,⟨Z1410,Z2912,Z4139,Z1410⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1983 u47 47) u55 55),Z3718,(R u1 Z212 1)⟩,⟨Z663,Z2242,(R Z3922 u23 23),Z663⟩,⟨Z1074,(R u98 (R u82 Z2587 82) 98),(R Z4046 u27 27),Z1074⟩,⟨(R Z1494 u95 95),Z3007,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z336,Z2040,Z3765,Z336⟩,⟨(R u96 Z817 96),(R (R Z2299 u47 47) u61 61),Z3952,(R u96 Z817 96)⟩,⟨(R (R Z1203 u23 23) u32 32),Z2656,Z4097,(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R u127 (R u125 Z3165 125) 127),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z2076,Z3830,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),Z2357,Z4004,(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),Z2753,Z4120,(R u82 Z1319 82)⟩,⟨Z1780,Z3439,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1905,Z3613,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z588,(R (R Z2195 u47 47) u59 59),Z3878,Z588⟩,⟨Z995,Z2499,(R Z4031 u23 23),Z995⟩,⟨(R u96 Z1426 96),(R (R Z2938 u59 59) u61 61),Z4148,(R u96 Z1426 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2008 u111 111) u119 119),Z3735,(R u65 Z231 65)⟩,⟨Z695,Z2254,Z3929,Z695⟩,⟨(R u82 Z1107 82),(R (R Z2616 u55 55) u59 59),(R Z4053 u29 29),(R u82 Z1107 82)⟩,⟨(R (R Z1521 u29 29) u32 32),(R (R Z3093 u59 59) u64 64),(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩⟩,⟨⟨(R Z348 u79 79),Z2046,Z3789,(R Z348 u79 79)⟩,⟨(R u96 Z823 96),(R u125 Z2310 125),Z3958,(R u96 Z823 96)⟩,⟨Z1265,Z2681,Z4105,Z1265⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z455,Z2093,Z3837,Z455⟩,⟨(R u82 Z912 82),(R Z2378 u126 126),Z4011,(R u82 Z912 82)⟩,⟨(R u82 Z1329 82),Z2783,Z4125,(R u82 Z1329 82)⟩,⟨(R Z1796 u97 97),Z3464,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1942 98),Z3639,(R u65 Z126 65)⟩,⟨Z610,(R (R Z2221 u111 111) u123 123),(R Z3901 u27 27),Z610⟩,⟨Z1023,(R Z2538 u97 97),(R Z4038 u27 27),Z1023⟩,⟨(R u96 Z1433 96),(R Z2962 u123 123),Z4155,(R u96 Z1433 96)⟩⟩,⟨⟨(R Z295 u66 66),Z2019,Z3741,(R Z295 u66 66)⟩,⟨Z777,Z2261,Z3937,Z777⟩,⟨(R Z1126 u88 88),(R (R Z2641 u119 119) u123 123),(R Z4057 u29 29),(R Z1126 u88 88)⟩,⟨(R u96 Z1538 96),(R (R Z3118 u123 123) u128 128),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z381,Z2054,Z3803,Z381⟩,⟨(R u18 (R u1 Z840 1) 18),Z2333,(R Z3983 u27 27),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1285,Z2699,Z4109,Z1285⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3325,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u15 Z517 15),Z2117,Z3860,(R u15 Z517 15)⟩,⟨Z949,(R (R Z2456 u47 47) u64 64),(R (R Z4017 u23 23) u27 27),Z949⟩,⟨Z1375,(R (R Z2880 u55 55) u64 64),Z4129,Z1375⟩,⟨(R u98 Z1837 98),Z3491,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1958,Z3682,(R u65 Z130 65)⟩,⟨Z627,Z2230,Z3914,Z627⟩,⟨Z1053,(R u34 (R u18 Z2561 18) 34),(R Z4042 u27 27),Z1053⟩,⟨Z1444,(R u62 Z2972 62),Z4160,Z1444⟩⟩,⟨⟨(R u15 Z315 15),Z2028,Z3760,(R u15 Z315 15)⟩,⟨Z790,Z2273,(R Z3944 u27 27),Z790⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2647,(R Z4061 u29 29),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u127 (R u125 Z3161 125) 127),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩⟩,⟨⟨Z406,Z2064,Z3826,Z406⟩,⟨(R u82 (R u65 Z866 65) 82),(R u62 Z2343 62),Z3994,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1297 18),(R (R Z2724 u55 55) u61 61),Z4114,(R u18 Z1297 18)⟩,⟨Z1764,Z3335,Z1764,Z1764⟩⟩,⟨⟨Z542,(R u98 Z2151 98),Z3864,Z542⟩,⟨Z961,(R Z2461 u64 64),(R Z4023 u23 23),Z961⟩,⟨(R (R Z1390 u95 95) u123 123),Z2897,Z4135,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1860,Z3510,Z1860,Z1860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1893,Z3560,(R u65 Z28 65)⟩,⟨(R Z560 u79 79),(R (R Z2191 u47 47) u59 59),Z3875,(R Z560 u79 79)⟩,⟨(R u18 Z971 18),(R (R Z2485 u111 111) u128 128),(R Z4028 u23 23),(R u18 Z971 18)⟩,⟨Z1414,(R (R Z2933 u59 59) u61 61),Z4142,Z1414⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1984 u47 47) u55 55),Z3719,(R u1 Z213 1)⟩,⟨(R Z666 u79 79),Z2243,(R Z3923 u27 27),(R Z666 u79 79)⟩,⟨Z1076,Z2594,(R Z4047 u27 27),Z1076⟩,⟨Z1500,(R Z3016 u126 126),Z1500,Z1500⟩⟩,⟨⟨Z342,Z2042,Z3774,Z342⟩,⟨(R u96 Z819 96),(R (R Z2300 u47 47) u61 61),Z3954,(R u96 Z819 96)⟩,⟨Z1235,Z2664,Z4099,Z1235⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3166 125) 127),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2077,Z3831,(R u65 Z447 65)⟩,⟨(R u82 Z907 82),Z2368,Z4006,(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),(R u62 Z2755 62),Z4121,(R u82 Z1323 82)⟩,⟨Z1789,Z3458,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 Z1932 98),Z3620,(R u1 Z92 1)⟩,⟨Z590,(R (R Z2196 u47 47) u59 59),Z3879,Z590⟩,⟨(R u82 Z998 82),Z2511,(R Z4032 u23 23),(R u82 Z998 82)⟩,⟨(R u96 Z1427 96),(R u125 Z2944 125),Z4150,(R u96 Z1427 96)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2009 u111 111) u119 119),Z3737,(R u65 Z232 65)⟩,⟨Z722,Z2255,Z3931,Z722⟩,⟨(R u82 Z1108 82),(R (R Z2619 u55 55) u59 59),(R Z4054 u29 29),(R u82 Z1108 82)⟩,⟨(R u96 Z1527 96),(R (R Z3094 u59 59) u64 64),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z353,Z2047,Z3791,Z353⟩,⟨(R Z825 u79 79),(R Z2324 u111 111),Z3959,(R Z825 u79 79)⟩,⟨Z1273,Z2691,Z4106,Z1273⟩,⟨(R u98 Z1735 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z460,Z2100,Z3854,Z460⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2379 u126 126),Z4012,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1332 82),Z2795,Z4126,(R u82 Z1332 82)⟩,⟨(R u98 Z1826 98),Z3467,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1943 98),Z3641,(R u65 Z127 65)⟩,⟨Z618,(R (R Z2222 u111 111) u123 123),(R Z3902 u29 29),Z618⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z2539 u97 97),(R Z4039 u27 27),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u96 Z1437 96),Z2965,Z4156,(R u96 Z1437 96)⟩⟩,⟨⟨Z300,Z2020,Z3756,Z300⟩,⟨(R u15 Z781 15),Z2262,Z3938,(R u15 Z781 15)⟩,⟨Z1167,(R (R Z2642 u119 119) u123 123),(R Z4058 u29 29),Z1167⟩,⟨(R u96 Z1540 96),(R (R Z3119 u123 123) u128 128),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z388,Z2057,Z3805,Z388⟩,⟨(R u82 (R u65 Z859 65) 82),(R u62 Z2337 62),(R Z3984 u27 27),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1286,Z2706,Z4110,Z1286⟩,⟨Z1746,Z3327,Z1746,Z1746⟩⟩,⟨⟨(R u15 Z519 15),(R u34 Z2119 34),Z3861,(R u15 Z519 15)⟩,⟨Z950,(R (R Z2458 u47 47) u64 64),(R (R Z4018 u23 23) u29 29),Z950⟩,⟨Z1381,(R (R Z2881 u55 55) u64 64),Z4130,Z1381⟩,⟨(R u98 Z1839 98),Z3493,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1979 u47 47) u55 55),Z3683,Z158⟩,⟨(R u15 Z633 15),Z2232,Z3915,(R u15 Z633 15)⟩,⟨Z1063,(R u98 (R u82 Z2577 82) 98),(R Z4043 u27 27),Z1063⟩,⟨Z1478,(R u62 Z2977 62),Z4162,Z1478⟩⟩,⟨⟨Z329,Z2030,Z3761,Z329⟩,⟨Z792,Z2275,(R Z3945 u29 29),Z792⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2652,(R Z4062 u29 29),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R u127 (R u125 Z3162 125) 127),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u1 Z417 1),Z2065,Z3827,(R u1 Z417 1)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u62 Z2345 62),Z3996,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1306 18),(R u125 Z2734 125),Z4115,(R u18 Z1306 18)⟩,⟨Z1768,Z3337,Z1768,Z1768⟩⟩,⟨⟨Z548,(R u98 Z2154 98),Z3866,Z548⟩,⟨Z962,Z2476,(R Z4024 u23 23),Z962⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4136,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1862,Z3517,Z1862,Z1862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
