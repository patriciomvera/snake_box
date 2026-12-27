import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2539076 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685107381) (lf 9150666052579048063144) (lf 102264245534736)) (node (lf 14698127515) (lf 1053955576194228362) (lf 134706483716307) (lf 16107044899)) (node (lf 3288670247) (lf 14698586323) (lf 3424537) (lf 128657491050586)) (node (lf 1080961229026328720) (lf 14832738461) (lf 3318163) (lf 1080961229026328720))) (node (node (lf 5033287691) (lf 11806492702015035408416) (lf 15772442795) (lf 442392)) (node (lf 1269903) (lf 15906611405) (lf 16712114357) (lf 131953073193006)) (node (lf 58827026554891) (lf 1728711) (lf 3457327) (lf 16108003440)) (node (lf 7852171315) (lf 123709823778976) (lf 3228009) (lf 7852171315))) (node (node (lf 43433863553039) (lf 1630279) (lf 1974507) (lf 10469425180)) (node (lf 123156108116112) (lf 62127843434573) (lf 16443613405) (lf 113262180548666)) (node (lf 7315267629) (lf 12765570287955624935450) (lf 3408193) (lf 7315267629)) (node (lf 1515577) (lf 1908965) (lf 3482023) (lf 1515577))) (node (node (lf 5570453523) (lf 5973286921) (lf 13577380161132188991568) (lf 1335350)) (node (lf 1876137) (lf 132506252353743) (lf 1056881) (lf 16107044931)) (node (lf 11142112669538808283150) (lf 51133398229021) (lf 3162443) (lf 11142112669538808283150)) (node (lf 33539064422427) (lf 66528037642343) (lf 3187075) (lf 33539064422427)))) (node (node (node (lf 2617368583) (lf 12684992669) (lf 1925227) (lf 123154966773776)) (node (lf 12550627467) (lf 6241755211) (lf 133605831098546) (lf 16643981347)) (node (lf 7046832169) (lf 133055538430163) (lf 3195173) (lf 15033213024)) (node (lf 63225878454323) (lf 6376087631) (lf 3514795) (lf 63225878454323))) (node (node (lf 10403045515) (lf 680003) (lf 1941613) (lf 14630469656)) (node (lf 2214830105) (lf 44535523106831) (lf 66527500640313) (lf 548918)) (node (lf 90068884532266470469812234) (lf 66526426865689) (lf 3408183) (lf 16644874360)) (node (lf 7852236853) (lf 106993846205060452603936802) (lf 3391851) (lf 7852236853))) (node (node (lf 13892722831) (lf 12027736542807803314182) (lf 1925351) (lf 119857237147676)) (node (lf 417827) (lf 62128917192783) (lf 16376496316) (lf 15369453626)) (node (lf 15906218155) (lf 121510733373595) (lf 3522881) (lf 15906218155)) (node (lf 8120639543) (lf 57731273482311) (lf 3391859) (lf 8120639543))) (node (node (lf 46731190542357) (lf 15638012041) (lf 16175177961) (lf 13825064995)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 3219847) (lf 123159127523406)) (node (lf 3288719401) (lf 123709890977997) (lf 3490127) (lf 3288719401)) (node (lf 11584834534455803985946) (lf 66528037642313) (lf 3383707) (lf 11584834534455803985946)))) (node (node (node (lf 40133852274697) (lf 516143) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 1286173) (lf 5436448781) (lf 13724904574675183108148) (lf 11677491246)) (node (lf 12416524425) (lf 7852433491) (lf 3326245) (lf 131956428636256)) (node (lf 63225610002451) (lf 106390194929471084095537232) (lf 3342691) (lf 63225610002451))) (node (node (lf 13624369291) (lf 11953940565911115726914) (lf 13429734148748914294828) (lf 15435874328)) (node (lf 2214797329) (lf 12322848423038629232654) (lf 13872528070709319761976) (lf 827446)) (node (lf 8633859947400709554314) (lf 12691900403601361141784) (lf 3359035) (lf 136354877866086)) (node (lf 12685090997) (lf 1053968771944571042) (lf 3539307) (lf 12685090997))) (node (node (lf 82209907429036952849072140) (lf 126457663258823) (lf 1892527) (lf 126454307012636)) (node (lf 1466531) (lf 62127843418129) (lf 1056863) (lf 133053390143546)) (node (lf 15906218125) (lf 120960977617050) (lf 3227973) (lf 15906218125)) (node (lf 3825541145) (lf 1612345848116297766) (lf 3539315) (lf 3825541145))) (node (node (lf 32437539397651) (lf 58829979639883) (lf 132507057856721) (lf 15033172003)) (node (lf 56628540153895) (lf 132506252353681) (lf 3449251) (lf 128656685744206)) (node (lf 7583703085) (lf 14832853197) (lf 3211609) (lf 7583703085)) (node (lf 103366643761306) (lf 108807751488355205353373736) (lf 3506559) (lf 103366643761306)))) (node (node (node (lf 13423149193) (lf 11806195463340117327904) (lf 15906726059) (lf 10469212184)) (node (lf 121508719763613) (lf 15906480331) (lf 136905641320629) (lf 11677769774)) (node (lf 1400875) (lf 7852499029) (lf 3309867) (lf 15436914790)) (node (lf 133052988022946) (lf 106390194929469984315408416) (lf 3457383) (lf 133052988022946))) (node (node (lf 24740957921293) (lf 1745101) (lf 16175177933) (lf 16643981336)) (node (lf 10805813393) (lf 13893197967) (lf 16712106168) (lf 16107044918)) (node (lf 3020251149) (lf 52232909840411) (lf 3522875) (lf 133057014022256)) (node (lf 11437260579666835947558) (lf 860261) (lf 3285391) (lf 11437260579666835947558))) (node (node (lf 7674638256168252850316) (lf 7047028807) (lf 62129722695761) (lf 136349911810076)) (node (lf 1417379) (lf 123709085573325) (lf 8658034801) (lf 15033172035)) (node (lf 25841409253391) (lf 53332555817045) (lf 3162439) (lf 25841409253391)) (node (lf 16644513972) (lf 128108608643271) (lf 3252619) (lf 16644513972))) (node (node (lf 50031738707987) (lf 120410416455883) (lf 1666395641519816786) (lf 15435874339)) (node (lf 56628540137479) (lf 63227623530515) (lf 3383707) (lf 123159932829786)) (node (lf 132503030849709) (lf 15101305037) (lf 3473755) (lf 132503030849709)) (node (lf 4094124077) (lf 128108608430249) (lf 9663963152) (lf 4094124077))))) (node (node (node (node (lf 1335435) (lf 12685107373) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 102814874558603) (lf 1053962173263995018) (lf 134156727894226) (lf 16107462768)) (node (lf 3825541159) (lf 16309199059) (lf 3391773) (lf 131956025983066)) (node (lf 1080961229026295952) (lf 8265136760400524181660) (lf 3375457) (lf 1080961229026295952))) (node (node (lf 2885902347) (lf 11806492700915523780640) (lf 15772246187) (lf 12482723864)) (node (lf 10738679950) (lf 14832738445) (lf 9150688575524852891828) (lf 133052584837166)) (node (lf 58827831861259) (lf 1720518) (lf 3506479) (lf 16241279077)) (node (lf 4094107701) (lf 15101198496) (lf 3309929) (lf 4094107701))) (node (node (lf 9731956875) (lf 56630151028807) (lf 1974503) (lf 102265050841116)) (node (lf 1335331) (lf 44535523155985) (lf 16443482301) (lf 119859250413626)) (node (lf 7315365933) (lf 12765561280206010400794) (lf 3440961) (lf 7315365933)) (node (lf 3825655861) (lf 1941733) (lf 3506545) (lf 3825655861))) (node (node (lf 10109185075051814354963) (lf 14027399367) (lf 13577380161132188991536) (lf 12482723875)) (node (lf 1482925) (lf 123709085573265) (lf 1056865) (lf 16241279043)) (node (lf 792729753094504590) (lf 53332555702301) (lf 3244363) (lf 792729753094504590)) (node (lf 32439015923739) (lf 62129454243913) (lf 3219847) (lf 32439015923739)))) (node (node (node (lf 4764852231) (lf 851282596235411612) (lf 59930565173291) (lf 9664503824)) (node (lf 14698111115) (lf 7315497035) (lf 2007157) (lf 16644333688)) (node (lf 7046897705) (lf 1744981) (lf 3227941) (lf 15369764960)) (node (lf 63225475784723) (lf 1843297) (lf 3539297) (lf 63225475784723))) (node (node (lf 11476787339) (lf 811075) (lf 62129722712141) (lf 15033171992)) (node (lf 53328528777241) (lf 12322848423588720623686) (lf 13872528070710125199448) (lf 13825065014)) (node (lf 102815948431499) (lf 66526963769417) (lf 3424567) (lf 128658296356966)) (node (lf 12416622771) (lf 106994141352965631956762658) (lf 3441003) (lf 12416622771))) (node (node (lf 11745222795) (lf 13893181639) (lf 1925327) (lf 123155772080156)) (node (lf 811043) (lf 53331750412305) (lf 16376365244) (lf 126456320278586)) (node (lf 12685025453) (lf 120410684874907) (lf 3547567) (lf 12685025453)) (node (lf 66524279136281) (lf 57731273482279) (lf 3424627) (lf 66524279136281))) (node (node (lf 10330573028833030774804) (lf 1044949476249747592) (lf 16175177937) (lf 13825761358)) (node (lf 1368103) (lf 132506252353737) (lf 3293443) (lf 13825253454)) (node (lf 3288719377) (lf 15101305051) (lf 3539279) (lf 3288719377)) (node (lf 11584834533905444192282) (lf 66528037642281) (lf 3408255) (lf 11584834533905444192282)))) (node (node (node (lf 9740205152083657170950) (lf 4228309039) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 33537319477275) (lf 7315628109) (lf 13724918087123332661300) (lf 113261375242286)) (node (lf 15637881001) (lf 6241853525) (lf 3162411) (lf 133055940280416)) (node (lf 63225878437907) (lf 106390194929471084095537184) (lf 3359079) (lf 63225878437907))) (node (node (lf 13624500363) (lf 1679561) (lf 16175177963) (lf 15704342552)) (node (lf 53328528744465) (lf 114912858300615) (lf 136905641238713) (lf 1876022)) (node (lf 1417261) (lf 1794139) (lf 3391803) (lf 131957099724906)) (node (lf 16443187381) (lf 1089999767986790562) (lf 3178861) (lf 16443187381))) (node (node (lf 82209907429036952849072136) (lf 1646665) (lf 1695919) (lf 128653330300956)) (node (lf 1859747) (lf 62128917192777) (lf 1056831) (lf 136351925076026)) (node (lf 8707709976289488486540) (lf 120960977551514) (lf 3260741) (lf 8707709976289488486540)) (node (lf 8120639529) (lf 1612345848116068390) (lf 3277173) (lf 8120639529))) (node (node (lf 50029725442067) (lf 50033081278475) (lf 1085497268139327664) (lf 15033720928)) (node (lf 30239724199943) (lf 8855378520966094717072) (lf 3482023) (lf 131955220676686)) (node (lf 3288670225) (lf 14832853149) (lf 3359067) (lf 3288670225)) (node (lf 102816283967642) (lf 136905372803303) (lf 3539327) (lf 102816283967642)))) (node (node (node (lf 1138699) (lf 11806492702015303909424) (lf 130307900334251) (lf 286744)) (node (lf 1319067) (lf 13758980237) (lf 16443662549) (lf 15369355310)) (node (lf 58827026571307) (lf 14832804051) (lf 3359023) (lf 15704342629)) (node (lf 1482805) (lf 123709890896033) (lf 3506535) (lf 1482805))) (node (node (lf 918828892453732493) (lf 1876173) (lf 16175177901) (lf 10469269532)) (node (lf 15100813469) (lf 936862535504150670) (lf 136905574121656) (lf 16241279030)) (node (lf 7315234859) (lf 50033349713947) (lf 3277117) (lf 136355548954736)) (node (lf 1396149973103861810) (lf 893029) (lf 3375473) (lf 1396149973103861810))) (node (node (lf 7674638256168252833928) (lf 5973352521) (lf 62129722695729) (lf 11677319203)) (node (lf 1482915) (lf 114912858316945) (lf 8658034785) (lf 827459)) (node (lf 11142112670088899674150) (lf 53332555817037) (lf 3211591) (lf 11142112670088899674150)) (node (lf 16644513960) (lf 15504007367) (lf 3375481) (lf 16644513960))) (node (node (lf 50031738707979) (lf 120410282221707) (lf 1666395641519816754) (lf 15436374118)) (node (lf 95668787273890) (lf 63228026183699) (lf 3293449) (lf 14630559834)) (node (lf 132503030833297) (lf 123709890863261) (lf 3490139) (lf 132503030833297)) (node (lf 4094124061) (lf 136905372803273) (lf 10939924496) (lf 4094124061))))) (node (node (node (node (lf 1327242) (lf 12685107357) (lf 9150634525732254580904) (lf 113259361976336)) (node (lf 120407060603019) (lf 1679437) (lf 134156727894194) (lf 16241279011)) (node (lf 7046766631) (lf 133605361361107) (lf 3490077) (lf 133055537627226)) (node (lf 1466419) (lf 6510338139) (lf 3440993) (lf 1466419))) (node (node (lf 5033385995) (lf 581699) (lf 129207851638955) (lf 548888)) (node (lf 1318945) (lf 15906480269) (lf 2039929) (lf 136351119769646)) (node (lf 90067113590792198824411146) (lf 66526963769429) (lf 3522863) (lf 16242221170)) (node (lf 3825639445) (lf 1859683) (lf 3342697) (lf 3825639445))) (node (node (lf 113809185431691) (lf 56630151012359) (lf 1974479) (lf 10469531676)) (node (lf 319523) (lf 53331750412361) (lf 15906611389) (lf 123157785346106)) (node (lf 11879686315) (lf 12765570287405265141786) (lf 3473729) (lf 11879686315)) (node (lf 3825655849) (lf 2007269) (lf 3539313) (lf 3825655849))) (node (node (lf 15944596496403) (lf 15638012103) (lf 13577380161132188794928) (lf 12483584058)) (node (lf 1876141) (lf 132506252353741) (lf 3162371) (lf 16643981379)) (node (lf 1450033) (lf 12839352759550854397980) (lf 3359055) (lf 1450033)) (node (lf 11584834534455804051498) (lf 62129454243881) (lf 3416479) (lf 11584834534455804051498)))) (node (node (node (lf 4765048839) (lf 516155) (lf 59930564976683) (lf 15369109520)) (node (lf 14698373275) (lf 6241787981) (lf 66528306159701) (lf 11677384750)) (node (lf 12416524455) (lf 5973385299) (lf 3260709) (lf 126458870415456)) (node (lf 32439284424723) (lf 53332555800657) (lf 3162467) (lf 32439284424723))) (node (node (lf 13624270987) (lf 696387) (lf 62129722712109) (lf 827416)) (node (lf 2214830097) (lf 12322848423588720623630) (lf 13872528070710125199416) (lf 14630469686)) (node (lf 102816082649227) (lf 53332287234073) (lf 3473719) (lf 131956831289446)) (node (lf 12685058227) (lf 106994141370980030466244642) (lf 3457387) (lf 12685058227))) (node (node (lf 13892706443) (lf 15503794375) (lf 1925295) (lf 10469810204)) (node (lf 1368227) (lf 62127843434513) (lf 15839494332) (lf 128655343566906)) (node (lf 11879686285) (lf 120960977617098) (lf 3178821) (lf 11879686285)) (node (lf 3825639449) (lf 56631493189671) (lf 3473779) (lf 3825639449))) (node (node (lf 10330573028833030774792) (lf 1663051) (lf 16175145169) (lf 14630469667)) (node (lf 30239724216359) (lf 123709085524113) (lf 3326211) (lf 15369617486)) (node (lf 7583703087) (lf 123709890977949) (lf 3162451) (lf 7583703087)) (node (lf 103366643826858) (lf 108807456308923179341512744) (lf 3441023) (lf 103366643826858)))) (node (node (node (lf 11275468937) (lf 4094107697) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 85837127663781805736280084) (lf 14027432139) (lf 16712114419) (lf 119858445107246)) (node (lf 15637749897) (lf 7852466261) (lf 3195179) (lf 136354475212896)) (node (lf 133603213615283) (lf 106390194929471084095471648) (lf 3408231) (lf 133603213615283))) (node (node (lf 7453250302387237781643) (lf 1745097) (lf 15906726093) (lf 16107044888)) (node (lf 6509830169) (lf 14027448519) (lf 16712106216) (lf 15435874358)) (node (lf 3288703019) (lf 51133398278219) (lf 3473723) (lf 133056611369066)) (node (lf 16443220149) (lf 1876069) (lf 3244397) (lf 16443220149))) (node (node (lf 7674566190327676371080) (lf 5436416071) (lf 1080992568866095278) (lf 131951865233436)) (node (lf 10773348927599370633250) (lf 62127843385361) (lf 778303) (lf 13825065027)) (node (lf 1433647) (lf 120410617757850) (lf 3293509) (lf 1433647)) (node (lf 8120639513) (lf 1612345298024710182) (lf 3309941) (lf 8120639513))) (node (node (lf 50029725442059) (lf 58829979607051) (lf 1990771) (lf 1335397)) (node (lf 56628540203047) (lf 1728595) (lf 3514795) (lf 133054732320846)) (node (lf 7583703081) (lf 15101305045) (lf 3391835) (lf 7583703081)) (node (lf 1548349) (lf 136904835915977) (lf 9663873040) (lf 1548349)))) (node (node (node (lf 1812062219) (lf 11806492702015303909408) (lf 130307900137643) (lf 1335320)) (node (lf 10805797007) (lf 14832771277) (lf 16443662517) (lf 126455514972206)) (node (lf 58827831877675) (lf 16443416787) (lf 3408175) (lf 15705350250)) (node (lf 3825639475) (lf 15101296848) (lf 3539303) (lf 3825639475))) (node (node (lf 1171471) (lf 1876181) (lf 15906480301) (lf 10940022812)) (node (lf 15100813457) (lf 1712209) (lf 16712007864) (lf 16643981366)) (node (lf 4094042157) (lf 12765570287955625001034) (lf 3350935) (lf 136355683172466)) (node (lf 1396149973103861798) (lf 958565) (lf 3441009) (lf 1396149973103861798))) (node (node (lf 3422773267) (lf 7047094345) (lf 62129722499121) (lf 11678277678)) (node (lf 1417385) (lf 123709085573321) (lf 1056889) (lf 15435874371)) (node (lf 11142112670088899674126) (lf 53332555816989) (lf 3293511) (lf 11142112670088899674126)) (node (lf 1531963) (lf 1044962122311188646) (lf 3424633) (lf 1531963))) (node (node (lf 10537361547) (lf 120410416439435) (lf 1666395641519685682) (lf 15704342563)) (node (lf 126455112851618) (lf 12470404363979179180050) (lf 3375377) (lf 15369715802)) (node (lf 132503030800529) (lf 15101304989) (lf 3539291) (lf 132503030800529)) (node (lf 4094074909) (lf 136905372803241) (lf 95667175669776) (lf 4094074909))))) (node (node (node (node (lf 2617319431) (lf 12685058205) (lf 9150666052578913616040) (lf 119856431841296)) (node (lf 120409073885339) (lf 5436448843) (lf 134156727763122) (lf 16241680498)) (node (lf 3825606697) (lf 16309248211) (lf 3178789) (lf 136354072559706)) (node (lf 63225610018867) (lf 6510338127) (lf 3490145) (lf 63225610018867))) (node (node (lf 11476770955) (lf 614467) (lf 1062978719843958954) (lf 13825064984)) (node (lf 18143888220177) (lf 1695823) (lf 66528305946681) (lf 12482723894)) (node (lf 90068884478223274941366282) (lf 53332287332377) (lf 3359031) (lf 16643981413)) (node (lf 7852204085) (lf 63229100089443) (lf 3359083) (lf 7852204085))) (node (node (lf 11745239183) (lf 12027628456416746422278) (lf 1974447) (lf 113260167282716)) (node (lf 352291) (lf 62127843434569) (lf 16376496348) (lf 12483076154)) (node (lf 12684992683) (lf 121510733439179) (lf 3506497) (lf 12684992683)) (node (lf 3825655833) (lf 1892455) (lf 3359091) (lf 3825655833))) (node (node (lf 29139004497941) (lf 15638077641) (lf 13577380161131920359472) (lf 548899)) (node (lf 1876149) (lf 123709085556881) (lf 3187075) (lf 119860592590926)) (node (lf 3288719405) (lf 123709890978005) (lf 3457359) (lf 3288719405)) (node (lf 11584834534455804051482) (lf 66527500754985) (lf 3359103) (lf 11584834534455804051482)))) (node (node (node (lf 13745036271623) (lf 516151) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 120409073868939) (lf 7315529805) (lf 66528306159669) (lf 102266258800686)) (node (lf 12416589993) (lf 6241820755) (lf 3309861) (lf 128657893703776)) (node (lf 63225878470707) (lf 53332555735073) (lf 3309923) (lf 63225878470707))) (node (node (lf 11476885643) (lf 696393) (lf 13429720636300764741676) (lf 1875992)) (node (lf 6509830173) (lf 12322848423588720590862) (lf 13872528070710125068344) (lf 15033172022)) (node (lf 129205167022219) (lf 66526963769369) (lf 3522871) (lf 133056342933606)) (node (lf 16443154611) (lf 133606435250403) (lf 3506539) (lf 16443154611))) (node (node (lf 13892968591) (lf 15503843527) (lf 1892559) (lf 15369207836)) (node (lf 1400995) (lf 62128917192781) (lf 134156258083004) (lf 131953878499386)) (node (lf 15906349229) (lf 990912328639266970) (lf 3195205) (lf 15906349229)) (node (lf 8120639541) (lf 1612345848116297798) (lf 3506547) (lf 8120639541))) (node (node (lf 1269787) (lf 58829979623499) (lf 16175145137) (lf 14631067738)) (node (lf 56628003282983) (lf 132505178546321) (lf 3350935) (lf 126457662455886)) (node (lf 62125695688721) (lf 14832853205) (lf 3342675) (lf 62125695688721)) (node (lf 103366643826842) (lf 108807751456828358694338600) (lf 3473791) (lf 103366643826842)))) (node (node (node (lf 13422952585) (lf 3825606689) (lf 15906726115) (lf 136349106503696)) (node (lf 85837127663781805736280076) (lf 14832738507) (lf 136905641320661) (lf 123156980039726)) (node (lf 8560118009301034123400) (lf 5973385237) (lf 3244331) (lf 15435874405)) (node (lf 102266662445218) (lf 106390194929471083827036192) (lf 3424615) (lf 102266662445218))) (node (node (lf 15944059559947) (lf 1876169) (lf 15906726061) (lf 16241279000)) (node (lf 6509830161) (lf 14027448463) (lf 136905574121656) (lf 15704342582)) (node (lf 4094009387) (lf 51133398212635) (lf 3506491) (lf 136355146301546)) (node (lf 31339772796967) (lf 827491) (lf 3342701) (lf 31339772796967))) (node (node (lf 7674638247921714299016) (lf 5973286983) (lf 1974385) (lf 133051376877596)) (node (lf 1384611) (lf 62128917192721) (lf 210015311609918) (lf 14630469699)) (node (lf 26941189349391) (lf 1810525) (lf 3342661) (lf 26941189349391)) (node (lf 12416614568) (lf 15638257891) (lf 3342709) (lf 12416614568))) (node (node (lf 50031738724379) (lf 99739700883462732043010058) (lf 64329148555347) (lf 1876131)) (node (lf 56628003266567) (lf 63228026200147) (lf 3547567) (lf 136353267253326)) (node (lf 7583703057) (lf 123709890928797) (lf 3440987) (lf 7583703057)) (node (lf 4094124085) (lf 136904835915945) (lf 85771570872336) (lf 4094124085)))) (node (node (node (lf 2885804043) (lf 11806492702015303843872) (lf 15772442827) (lf 11677319192)) (node (lf 1319055) (lf 15906513101) (lf 16712114389) (lf 128654538260526)) (node (lf 58827831894059) (lf 16443482325) (lf 3440943) (lf 16107044965)) (node (lf 4094074931) (lf 15101296800) (lf 3211625) (lf 4094074931))) (node (node (lf 25839664226311) (lf 125358554317000) (lf 8855504637150434525356) (lf 95667980976156)) (node (lf 123705863938193) (lf 53331750412365) (lf 136905574121656) (lf 12482797626)) (node (lf 3288702989) (lf 12765570287955625000986) (lf 3375425) (lf 3288702989)) (node (lf 1396149973036711974) (lf 1876195) (lf 3457393) (lf 1396149973036711974))) (node (node (lf 5570256915) (lf 7047159881) (lf 62129454063665) (lf 442403)) (node (lf 1482921) (lf 114912858284177) (lf 8657969249) (lf 15704342595)) (node (lf 11142112670088899641358) (lf 51133398294557) (lf 3342663) (lf 11142112670088899641358)) (node (lf 33539064487979) (lf 1908841) (lf 3449251) (lf 33539064487979))) (node (node (lf 12550643867) (lf 129207314768011) (lf 1666395090623021106) (lf 15704809578)) (node (lf 1384489) (lf 12470512450370236071954) (lf 3522835) (lf 126458467762266)) (node (lf 797232803100295312) (lf 14832803997) (lf 3244381) (lf 797232803100295312)) (node (lf 11658617006051033448476) (lf 136904835670185) (lf 9664118800) (lf 11658617006051033448476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba39fc3070645 0x5b42fe47418776 0xe1c155474382ee 0x8ac1e747458592) (w 0x32c1e84747844a 0x1d0c2334749818a 0x1d362f485928e97 0x177c28f474f8a7e)) (q (w 0x1c341f087148ea3 0x1d5619786308ea7 0x18d23abc5e90a7d 0x1d6639d8711065e) (w 0x1c322a4c4f70a91 0x17723aac7310eaa 0x5dc110475b8bbe 0x1d7e2f4851a8ebb))) (q (q (w 0x1d86108820f0d19 0x17762ee85df0b09 0xf842554763872e 0x13e42f384d68ecb) (w 0x1da62f485828ecf 0x160c3b5c5e90bcd 0x1dbe1cb876d89ae 0x143a298c5e90a61)) (q (w 0x1dc606a85550b02 0x13cc2cc47738462 0x176a3bbc3d50eeb 0x1de626b876b8ed6) (w 0xd3228dc7570a35 0x17a42dd477b860e 0x8fa3bfc5e70efb 0x16d216dc2db05be)))) (q (q (q (w 0x8c421785510bb2 0x1e0607a815a885f 0x135a3c1c16d0441 0x7ec32a45f18be2) (w 0x83410786a68f0b 0x1e261f0874a8f0f 0x1a3a3c5c11f02b9 0x119a3c6c211041a)) (q (w 0x8841cb84a98952 0x1e3e29f85830b76 0x6e23c8c0d10009 0x1df42c947938392) (w 0x1df60d581968b27 0x12d23cac5310a7d 0x15c4198479787f6 0x12c00244e989d2))) (q (q (w 0x87a3ccc68d0cc2 0x16242c3479b841a 0xe543cfc5470f3b 0x159e2e085668f43) (w 0xbac1d147a38bde 0x15a62c485688f4b 0x13c429545238a46 0x15ce2f485728f4f)) (q (w 0x14ca27ac4f50a6d 0x13d42bd45378bca 0x1ea627186c489eb 0x123d5c4e30df1) (w 0x1e8410f466f8cde 0x19ce33980048f43 0x8fa332c6650009 0xde41ba87ad85ba))))) (q (q (q (q (w 0x1ec61cf83a30f5f 0x135a3d6c3690f59 0x1ece27885ed8bda 0xde43dac375047d) (w 0x1a5402786e68f6f 0x19bc02686e68f73 0x1ef61b5839e8f77 0x57c3dfc4f30a41)) (q (w 0x82c26447c18a8a 0x39407383c3078a 0x19cc02686e88f87 0x1f1e0e081bc8f8b) (w 0x123e4c2d9047d 0x149a33bc23f0cee 0x1f3629f87cb8bd2 0xf1426347cf837a))) (q (q (w 0x198400247d18786 0x1f562e085ee8fa7 0x57c290c4d70a42 0x149627b85248faf) (w 0x1c523ecc371047d 0x1f7635787db8392 0x13223efc54d0461 0x14423f0c3c3078a)) (q (w 0x1dc2277c0d509de 0x28a0d2c231034a 0x125425c45118096 0xefc1e284848ee3) (w 0x234044866e8fc7 0x22410787d28fcb 0x1fa610786ae8fcf 0x12123f5c5370a51)))) (q (q (q (w 0x1f0410f47ed892a 0x15962f485648fdf 0x17942ba47f18b06 0x8fc172839c8fe7) (w 0x12f424f83fb0f6e 0x125425a47f58972 0x138c26e87148fef 0x1d463a8852a8ff3)) (q (w 0x13a611884e90a9d 0x179a3fdc27d0699 0x1d5e26b821f0eae 0x1ff636581fb0ca1) (w 0x1ffe32b81fb0da1 0x119a400c3e107a5 0x197400245938b26 0x19ae33580049007))) (q (q (w 0x120a402c3a70e1d 0x12da403c3bf078a 0x16fa404c3c1078a 0x17a42d3480b89e6) (w 0x76c06f81d88b4f 0x76e0b5822083b3 0x13440b587c10441 0x177c2e547c189aa)) (q (w 0x171e2f485c6901b 0x5fa407c4f70ba1 0x1f04303417f821e 0x1b9c3dc804901ea) (w 0x1ee601e8387070a 0x204635680f50dfd 0x8fa3e0c0f50f81 0x179429448138602)))))) (q (q (q (q (q (w 0x12c240bc5c9102b 0x6c40f748198bb6 0x14fc10e481b8356 0x1ba41c486f8903b) (w 0x20862f084e4903f 0x208e06a80010a0e 0x12ba090c11b0242 0xcbc2574825891a)) (q (w 0x20a62f285c8904f 0x16562e485e50b29 0x87a2e4c1c90e6d 0x228dc15d0a36) (w 0x6fa272c4e709ca 0x179428e44e78fd6 0x72431c451d8a66 0x1e540f44533838e))) (q (q (w 0x47c3524795843a 0x724346482b8da6 0x1c4c1c386f4905b 0x1abc1c386aa905f) (w 0x1c541c386f69063 0x20d604683509067 0x207c1c283870dcd 0x20de07a81bc903f)) (q (w 0x20e626a818f03d5 0x209a27bc4f70a71 0x3d41ea45398396 0x20ee279852c904f) (w 0x20f60c781f30d89 0xf2c0dc483f830a 0x21060e482208797 0x17761cc85dd0961)))) (q (q (q (w 0x1512421c3e10961 0x122c263484589e6 0x16fe42285be908f 0x7d426548458442) (w 0x10cc26348498916 0x21360c7847e9097 0x6ea3ecc36f0fb1 0x214610e884f8f9a)) (q (w 0x214e23c8429108d 0x16b242ac24b0fb1 0x105429a88578b82 0x13340da84c68a6b) (w 0x20ee41d859890b3 0x133426381b50945 0x21760c781e690b7 0x16a242fc11f0825))) (q (q (w 0x218629485a98bca 0x218e33983870cd5 0x172e2e585df0b55 0x792432c479081e) (w 0x134002486789ee 0x1b12330c6611062 0x1eea434c6c1070e 0x207c15387c5070a)) (q (w 0x1c341c286fe8f77 0x21b618f84cc90d7 0x21be38683870ddd 0x15b2419c1c91065) (w 0xf842ee456d8bc2 0x17842b045dd85ae 0x158611882770a9a 0xe8c3d6c3670f59))))) (q (q (q (q (w 0xb841ce4871873e 0x13e027880290e7 0x1d7626a84d10eb9 0x21d6350816b0c25) (w 0x21d243bc15502da 0x134442148758e86 0x21e618383549087 0x8fa2cbc5df0b2d)) (q (w 0x203c23f487b86d2 0x203e0df83a70a5e 0x56c1e8840b08c5 0x21f605d83a08817) (w 0x21ea2bac8150ae9 0x3740c0481586ce 0xacc19141818306 0x21ee08781d68307))) (q (q (w 0x6f2429c853081d 0x12d21e9c3d31076 0xf7c25e487f8916 0x166420548818382) (w 0x13c427985bb0a3e 0x149c295852d09f2 0x13440e583e1037a 0x75a205c0f509aa)) (q (w 0x44c20144f18356 0x1f22201c4b50972 0x187400244f385ba 0x1bb41c486fc8a3f) (w 0x15600c80548c3b 0x15323a8c7510379 0x153611880011042 0x1a40328011001e)))) (q (q (q (w 0x3e053806b00da 0x46228844d0761 0xf8407a859307a1 0x1bdc1c4870680d3) (w 0x1a6268806880d7 0x12036c31b073d 0xe2433540d781ae 0xbac11f45938cde)) (q (w 0x208602180a28f93 0x220e35683890d55 0x221631383890c51 0xe7a443c3a50909) (w 0x11ca444c3a3053a 0x7d4266488b82ca 0x1cbc07a86a2911b 0x149c0dd81bd031e))) (q (q (w 0x1344110853f09f2 0x5ac34944f989aa 0x223e43a84450c0a 0x28a1ffc3ff0969) (w 0x224e0218891817a 0x1c3a1d8c3bf0761 0x1a5a44ac6f1070e 0x170a44bc693070e)) (q (w 0xc7c24148998b12 0x22761b584ca9137 0x44e25a81130971 0x1f360dd87cd0441) (w 0xa8e14e82a300ad 0x227e1aa829706a1 0x1dae26b876b095d 0x17aa450c76d0725))))))) (q (q (q (q (q (q (w 0x135c19e88a38fe6 0x229e0a784c6914b 0xd441a680310501 0xe7c05f82f29153) (w 0x22ae11c8235073a 0x22b620a81e308fd 0x2341aa842503e5 0xab43f88390884b)) (q (w 0xb943e447f18592 0x16b42e085788f93 0x16b61388415067a 0xf8419787630961) (w 0x11e42c485ce8b83 0x1d0c11047638af6 0x161e44c8586915f 0x22661f182d308c1))) (q (q (w 0x14aa458c0810145 0x7c2295c1bb0f66 0xb2423047b383ea 0x2ac03e863e9167) (w 0x22d616283968157 0x135a45bc32f0725 0x81431f45eb8bd6 0xd5c26588b986ba)) (q (w 0x155e2ab82309177 0xf3c26b87d50b31 0x149a2ccc6a107c2 0x11c425a45278ed2) (w 0x179c3b483908fab 0x22f609787908ed3 0x17ca45fc2bd0555 0x135c0f588c189ee)))) (q (q (q (w 0x231612883229187 0x152c29748c78896 0x232605a88a08a5f 0x1192463c449118d) (w 0x1de43b248cb8592 0x10d4181823e8ef3 0xe72466c8c70d36 0x100a467c2a1053e)) (q (w 0x135a468c23f063a 0xf841e7477f8efe 0x15462a8823091a7 0x12d246ac3f30969) (w 0x125426348d7863a 0x137c34b87b711b3 0x155411848db8d36 0x23761ab84c68aab))) (q (q (w 0xfc2217c141085d 0x4161e783d5020a 0x15ea3b4c76909ad 0x230426b457b8b12) (w 0x237e3bc86a09183 0x1a722ccc5990d39 0x23040f348df91be 0x23861ba84c69183)) (q (w 0x1db41ca48e38936 0x239e15e846691cb 0x228e26b88a3067d 0x1edc26348e980ee) (w 0x93e127832291d7 0x2334463848111d5 0x1e8c26b48ed8d36 0xe72477c2ab0f47))))) (q (q (q (q (w 0x109c14bc297052a 0xc0c11f88ed119a 0x8fa213c69b118e 0x1a6c463830306f2) (w 0x1e34097800491db 0x71c110465d8cba 0x1d0c30f868d11e3 0x135c2f385e90a7e)) (q (w 0xe7c173865d014a 0xe2422086a1073a 0x23b422586930d2a 0x1a6c181823f084e) (w 0x109e4638307118e 0x179e46d84d90d49 0x233422086a1084e 0xaf41718788884f))) (q (q (w 0xec606983b08bd3 0x128a07dc0cd01f5 0x34c1d944a3878a 0x66606881988767) (w 0x3f2098c0cf0261 0x3440cb40cd819a 0x65e1e1843e81fb 0x101a200c3c10801)) (q (w 0xf0420244078782 0x346068877c880b 0x42027c04d009d 0x31c093401181a6) (w 0x10fe26c8764824f 0x12421f6c3b907d9 0x8941244491877a 0x9de11382768493)))) (q (q (q (w 0xfba094c0c70251 0xee41f843ef8772 0x124e1de849287e3 0xbf2218c3bb0861) (w 0x8a417f42fd8452 0x496063812485ff 0xeaa123c225048d 0x32c1d443ab8196)) (q (w 0xeb606583ac8753 0x1e4a29cc4db0a71 0x137c3f8465d841e 0x1df61bb88aa8ecb) (w 0x1fd2090c0c70241 0x136c2e047939012 0x1e3e26e878e8b83 0x22eec4df0bb9))) (q (q (w 0x13b400044eb89d6 0x18e27f80628003 0x352276c50701a9 0x142c06a44ff8a12) (w 0x142628680d48a0f 0x8c206ac50f01a9 0x154c118450b8a9e 0x14362f984d68463)) (q (w 0x140a26bc5ef09ad 0x177c28045038bca 0x14162c485048a03 0x1632031c54b00c5) (w 0x17842ac450f8bc2 0x144e2f085128a97 0x13fa28ac5e30a29 0x178c28544ff8bc6)))))) (q (q (q (q (q (w 0x153e2ec85a08a17 0x1542283c5d90a0d 0x16e428445518bb2 0x8c62dc82308a13) (w 0x157227dc58109f5 0x160427545538b02 0x15562c0855489d7 0x12000c53d0001)) (q (w 0x34c00240db81b6 0x30e061800481a7 0x12067c0cf0009 0x19d400240d981b2) (w 0x156633d80048a7b 0x122aec6870009 0x18f400245818d06 0x163634580048b13))) (q (q (w 0x122d0c67f0009 0xc07440058bf6 0x3a611583aa8007 0xeb21d4c22b0751) (w 0xedc07443ab8456 0xea61db83a881d3 0xeca1d5c3b70755 0xefc00843ad877e)) (q (w 0xece1c387648023 0x120a2dcc4d90f11 0x126c21385d98762 0x8fc181869b047e) (w 0xc3c845df8d36 0x178e0fd821c8bc3 0xe722f2c2711149 0xb6422a45ef8f6e)))) (q (q (q (w 0xbc09845f385ca 0x18f634d85ee8bf7 0x177e21385df0be6 0x4c22f9c69b0f6d) (w 0x51e0f981ef028e 0x119233ac7670a7d 0x16fc232467b8efe 0x1a0e26e86a48cff)) (q (w 0xa7c17285e70d41 0x1a1e29781ba8bcf 0x28a345c31b1135 0xab41a0803d00de) (w 0x135c2f885670af6 0xf6c191476584e2 0x11923c4c31b0d16 0x90447747f182ee))) (q (q (w 0x22a434a82710646 0x1d841ce82bd0d26 0x1a6c11f85df0f12 0x177c12784270d3e) (w 0x226e0a781968feb 0x22ae47088a58996 0x1a6c11f83030fe9 0xc0c45486948feb)) (q (w 0x93a46dc6930712 0x1e243fa88db0606 0x1a6c11f85df084e 0x125e24b88d48f13) (w 0xab23fac4430d41 0x2fc1d047a38f46 0x19fe33f821e91b7 0x1a4a470c6750441))))) (q (q (q (q (w 0xc40148ed889e 0x2943a1875691df 0x133435081f51112 0xde4173829f05ca) (w 0xde41ce87890ec2 0x61444348f38f12 0x1bc17a8350910f 0x23de14a834c91eb)) (q (w 0x23e634a838911d9 0xc1c1a6827b1005 0x1e2447988f906d2 0x109c45547898bbe) (w 0x1a6c11f83750936 0x18f2213c5df0886 0x109e3c484270bce 0x170e19e857b0b85))) (q (q (w 0x1ed22efc6750439 0x2f417945e78d36 0x18f62f3839f073a 0x16e43c4c44f0d39) (w 0xe7415e863d05c6 0x1d9c2dd86a10bce 0x11e231ec6a50ec2 0x15542d147b58916)) (q (w 0x231418e84c68b47 0x21cc479c44308d6 0x110c46248f9873a 0x13fc2cf83ec91f7) (w 0x23f6221869c89ff 0x179c34d88f9047d 0xc04462463d8c7a 0xd44018880291f3)))) (q (q (q (w 0x240618088ff869a 0x17a43a181d51089 0xe7405280bd0c3e 0x21cc35084d5073e) (w 0x1a4c3c483890d26 0x18f448086950712 0x1a942f3869b047e 0x18f604588028bd3)) (q (w 0x23123c4c46d11ad 0x1a6c220844911a2 0x1f5444d48d18bd2 0xe7424f84c70996) (w 0x1a6c11f85e90bce 0x229426348d191a2 0x112c481c49f1203 0x17a42f388d110e6))) (q (q (w 0x131a2f3c69b047e 0x122c25c45e9893e 0x16fc23348d18382 0xa7c42d49058442) (w 0x109c34d839d120f 0x17ce2f985e70472 0xcf2484c1b50945 0x241c1d047638ec6)) (q (w 0x8e4213869b06f2 0x242426649078bce 0x233444d4909898e 0x126c1ab88dd0996) (w 0x1a8c3b4869b047e 0x922466c6a10592 0xfa4005850b0ab6 0x15a42558745055a)))))))) (q (q (q (q (q (q (q (w 0xb242f685f10eb6 0x1a84348869906b2 0x1a9446f83c7050a 0xbfa485c69504e2) (w 0x157c2b78249045e 0x2c00e805f0002 0x15cc3a2833d0682 0xe441d985830aca)) (q (w 0x196c34882711216 0x1a5446686a10592 0x8be35288df078e 0x8bc17fc4490d3d) (w 0x8be34986a511be 0x9c402c803d0559 0x119434f816510ea 0x10a41528435053e))) (q (q (w 0x1e742dd839111ba 0xb242f887670ad2 0xbd419140598d42 0xcf42b7c2410767) (w 0x8bc24580589217 0x16634a8693119a 0x1054207813b0861 0x2336416876a845f)) (q (w 0x1a7a477c69b11dd 0x2334352490d8882 0xc0c22185d8921f 0x23744258439047e) (w 0xcf22ecc69b06ae 0x231434f82f504e2 0x110c2f584410fe6 0xec22ecc6930bb2)))) (q (q (q (w 0x122c2ec484b8886 0x1a8c34a8059121e 0xd5c45c84cc80b3 0x22e600582488bb3) (w 0x243e16482ad0e8a 0x1a3c0fa813503d1 0x123c45d84cb01aa 0xd5c32d86990916)) (q (w 0x244419a84789223 0x243c13883370752 0x142c2aa855b0b1e 0x11941f083eb07d2) (w 0xd6c348869908c2 0x143427b82c906b2 0x17c42b485ed101a 0x23322c7c7670b76))) (q (q (w 0x163c21488cd908e 0x23f2488c3570d4a 0x9c4214840f074e 0xd5c46686a491fb) (w 0x10cc47e869e919b 0x17ac2d488cd11fb 0x1a4c34b89110d42 0x1da61648768919b)) (q (w 0x1dac255810b07d9 0x17b43ad83a708ee 0x15442cf85b5045e 0x9c42f282f70a16) (w 0xafc48685eb0b52 0x17c43ce8391058a 0x1a84117c6910d32 0x1a5c46686a50ed2))))) (q (q (q (q (w 0x1a5434b80590d26 0x2c000855e80b3 0xab448782fb003a 0xb2419e83410e8a) (w 0x11de197861e87db 0x157e1bf8381047d 0x1a9434b847700b1 0x167e27785b680b3)) (q (w 0x8ba17fc27105fd 0x22b41a2422f88ae 0x233605a861e915b 0xccc1c582a700b1) (w 0x29423b8396921b 0x242e48587449223 0x244e35284770ed1 0x11d448484290b1d))) (q (q (w 0x1e74488890d046a 0x244c1ab82c90be2 0xc24191458f8d4a 0x1a82489c24d121b) (w 0x11dc35249158882 0x1a84352822f122f 0x994486422f8b1e 0x246e18e88c49233)) (q (w 0x110c42d84c7046a 0x11d4153869b11fa 0x8bc1ab85eb0b52 0x882117c58f0d42) (w 0x22e4155458f82ca 0x2334450485b855a 0x88247ec9171173 0xbfc42d491d905a)))) (q (q (q (w 0x156c35082c90d3a 0xbfe34886990a16 0x69e25881a70921 0x174c17f83e1087e) (w 0x244402c82530462 0x17c43ad85690f3a 0x1a6435082c90bda 0xe2c35282a70d22)) (q (w 0x23f41ac835b0666 0x120a02cc917045e 0x110c02c42ff8606 0xbfe24d82fe887f) (w 0x8720d3c1a70955 0x15243b584910352 0xaac1c7882d0a1a 0x8c42e981a70792))) (q (q (w 0x103c17f823f04a6 0x10e434f83b104e2 0x1a6434d84290866 0xd641ad86a30d22) (w 0x17ac2d485ed0eb6 0xe3e34e85f10ad2 0x222a416c82d0d49 0x20b43b5488b857a)) (q (w 0x10fc1c788dd0916 0x8bc47e86a500b2 0x12742424059922e 0xa3414482aa845f) (w 0xe3e22088a8851b 0xa0221fc9090472 0xc74484449d8532 0x200a21fc43f098e)))))) (q (q (q (q (q (w 0x20b60518353005a 0xd9246ec20711dd 0x120a1b2c5510afe 0x18417e457f85ea) (w 0xd4a030c47b08f2 0xe9c207826d0c7a 0x10cc34f84430d3a 0xd5c153843f0852)) (q (w 0x16434a85eb0b52 0x85c23242fd88ea 0x2bc1b28293042f 0x1a643b584ab07d2) (w 0x202c2f6875b0d22 0x17c43ce839709ae 0xf842a9885a887f 0xd94144817101aa))) (q (q (w 0x11941f583e9015e 0x123c423842908c2 0x196c3488699087e 0x135c405856906ae) (w 0x17c43ce82c9072e 0x2424214821687d3 0xe5c1f4830b104a 0x11d417e86a10592)) (q (w 0x17b43ad83570d4a 0x135c40585f10f3a 0xd5c47f421780b2 0x1a5435182fd860e) (w 0x10ba02cc059042e 0x85e23084670526 0xa2420743e987c2 0x11dc02c42898526)))) (q (q (q (w 0x153c2da40598d4a 0x10fe27785a48527 0xc8a255c0af0c7d 0x16445c454f849a) (w 0x8743cf839280b3 0x1a9423b80588aa7 0xf413682ac80b3 0x121c26181ee904b)) (q (w 0x216e0d68198908f 0x23fe0f988fd83e2 0x6ea488c1850375 0x245e0c2868d0396) (w 0x882041c08303e1 0xb942f3491f8a7e 0x2432172c39d05d6 0x241a490c23504c6))) (q (q (w 0x8d448949078f4a 0x248e49083a29227 0x248a492c2f508f9 0x1a6c1cf87b706d6) (w 0x1a5a491c0590d2e 0x19ea2f9c0590be6 0x8d448484290e86 0xbb417286a1057a)) (q (w 0x16434b85f3073a 0x4643d9821c8be7 0xe9c30f841503aa 0x1bc03b869d0d1e) (w 0x16a42a483411226 0x17c42f5850d0af6 0xd5c05286a504e2 0x18fc491869b0f6e))))) (q (q (q (q (w 0x17cc1b5869506fa 0x19ee35180590d2e 0xb34493c17708cd 0xf8405e85fd1253) (w 0x135c40589130d3a 0x19ec34f84410d42 0x248c2f987b706d6 0x1a9402c86970d36)) (q (w 0x16448386968be7 0x11242dc869c8cf7 0xaf417687650d3e 0x1a541ab86a50746) (w 0x17cc213839f06d6 0x135c40580590d2e 0x8722dcc67b0d42 0x1a5a33dc76b1092))) (q (q (w 0x2472172c05905ca 0x15241ce82ed0e86 0x17cc21386a50a1a 0x16e405280590d2e) (w 0x1222172c2e50d42 0xec42f282f5122e 0x21d422184410d3e 0x2f430f81d50442)) (q (w 0x1a541ab80a50d4a 0x15242f687a706d6 0x17cc2dc82e50a1a 0x200a02cc0590d2e) (w 0xb2447242e584fe 0x10c05985fc8b73 0x29405188030c3e 0xb9617283528be7)))) (q (q (q (w 0x24523b2c6950c7a 0x2bc1ca476b8592 0x17c43ce876b1093 0x1d941ab83730c7e) (w 0xfba3b2c6950d2e 0x2e4416476b8b46 0xf4051482d8102 0x245621c84c6920f)) (q (w 0xd4c17a826d10a5 0x16a431e885386a2 0xe9c2f685eb101a 0x1a8422189178d3a) (w 0x119248ec69f0592 0x20b41b287430856 0x1a5434886990122 0x1f7c2a5890e905b))) (q (q (w 0x95c416863f06c6 0x1a641a9826d0e8a 0x1a8418983c70d22 0xe5c31e86950886) (w 0x159c405879d072a 0x245c34a84d70be2 0x1a5434f86a3123a 0xd4c41280a286c7)) (q (w 0x209604084aa8c7b 0x110c35082c90c7a 0x18f605284d70ace 0x20342d4882510a5) (w 0x1a741d385ed0bd6 0x1a5c35183630c7a 0xd8e3b2869f0d2a 0xb242f8879d1091))))))) (q (q (q (q (q (q (w 0x7042c784728c7b 0xfec25a84bd0982 0xe5415e82c90d42 0x17c43ce805906ae) (w 0x18fc057850d0a92 0x1a6c1b187d906e6 0x23ba1b1c6950d2e 0x4243b5458f8362)) (q (w 0xf7408680fa8ecb 0x132a412c4bd0ed7 0x7b2416c4a10402 0x144c09248498332) (w 0x26c172490f89da 0xd8c34a836b073e 0x245e04d835285cb 0xdac1ce839f052a))) (q (q (w 0x11e248ec3630d2a 0xe9c491c5ed101a 0x12f4245876b0d3a 0x99c13182f5096a) (w 0xeb448e85e71152 0xdac1ce82e50d3e 0xd8c02c86a3054e 0x82426642e58d2a)) (q (w 0x237248ec43706c7 0x12d246ec4cb0226 0xf2c23d492b893e 0x5c410e80d5033e) (w 0x12f40e0861f016a 0x1184346855507be 0x1a64214889908ca 0x1a8407f865b0d22)))) (q (q (q (w 0x49c0f443cb8882 0x16cc13983370a26 0x118412187410e8a 0x5c425e83df042e) (w 0x1a6410e821f0382 0xb241ac835b0d22 0x133434781f5119a 0x1a8416483cb0bb2)) (q (w 0x122c25088ef0882 0xd7431f891d11ba 0x10241ab835b06b2 0x16ec29f80590d2e) (w 0x1e9c2f885690ece 0x17ac29b85ed101a 0x112434e86a305ca 0x85e4668394824f))) (q (q (w 0x110435082c90b06 0x49e34b8767024e 0xf2e11a82390bcd 0x17f43b385bb124d) (w 0x1a841ce82bd05ce 0x99422085e70f6e 0xccc486869b07be 0x226609383cb05ca)) (q (w 0x133405281f50439 0x179c3db84351112 0x22ba21ac1c10d36 0x24841d180a5017a) (w 0xccc3b3853f086a 0x16425e81c105ca 0x49c44c84410d42 0x81c10488ee824f))))) (q (q (q (q (w 0x133c24f890c840f 0xd5c1ae863f040e 0xfb221ac2410666 0x10a421a876904ae) (w 0x1a84164874508c2 0x1a441e383f307ee 0x1a5c13880590cb6 0x15a43b385bb07be)) (q (w 0x49c34f85f10af6 0x21f6c6a305ca 0x1a3c456812305f6 0xd6c1ac85d90aae) (w 0x105432d86910d32 0x1792000c40f0852 0x91412180010766 0x1a741d383cf0482))) (q (q (w 0x165c40685a907da 0x17c42f685eb0af6 0x49c34f82710d46 0x48e1ef869705ca) (w 0x119423082590ec9 0x110c35082c90e8a 0x129434886990852 0x4341ee43ed878e)) (q (w 0x1a843a28241086a 0xd6c25e83ed0886 0x63c34643ed86b2 0x1a3c25a848b08f6) (w 0xe9c20784290bb2 0x20342d483ed0d3a 0x17b42f585bb0ad2 0xeb435187670be2)))) (q (q (q (w 0xb94093869f04e2 0xfb609180590d2e 0x15a42bd890b0fe9 0x49c34f82710be2) (w 0x10d61f6869705ca 0x6140f181f30d1d 0x46425a848b08f6 0x16a41a0841500de)) (q (w 0x17b42f5857b101a 0x10d434e83a70be2 0x1a8c02c812307da 0xb94093869f04e2) (w 0x78e120890c8247 0xaac2b285bb0e95 0x243415e82e70482 0x1a842f387b7073a))) (q (q (w 0x1a6c1ef83f307ea 0x49c34f82710666 0x16409183cb05ca 0x90445f839c87db) (w 0x15a4489876b0f6e 0xeb4199869b0be2 0xb94093869f04e2 0x16409183ed097a)) (q (w 0x414149843087db 0x97414784590276 0xaac1e7840f082a 0x17ac2b485970b52) (w 0xe9c0f185f10bda 0x48c1e583ed0d3a 0x1a64093869f04e2 0xb941998059094a)))))) (q (q (q (q (q (w 0x99419141058d46 0x5ec2394123918e 0x15942b9890a824f 0xa4e21484c883c7) (w 0xd32172c2070955 0x8fa14cc2a10532 0x65424343ed853a 0xb9414944358932)) (q (w 0x160c2dd839508c2 0x132410283828527 0xa4a172c49511b2 0x44c34b82c90ece) (w 0x41424a84b507be 0x10ec264449980b2 0xec42bf85e48957 0x126435083f30d3e))) (q (q (w 0x1640828495096a 0x8fc21c88d88bb3 0xc1618287d90bcf 0x120c18285d90d29) (w 0xfcc1fd84410762 0x12d434d84990d42 0x126602c8105092a 0x2364265814f0b1d)) (q (w 0x44c25c849906ae 0x126602c8105092a 0x7ca2c7c77f08cd 0x1bc03b868f0842) (w 0x15ec0c2833f090a 0xbd434685f10a56 0x18fc25c81c10246 0xe741b5869506fa)))) (q (q (q (w 0x109c24a84b504ce 0x115424c8059020a 0x12d41fa83fb054e 0x41424c8427092a) (w 0x99c1ce835700b2 0x12642138495096a 0x28a02cc059020a 0x18fc082c0490172)) (q (w 0x200a091c06f00ee 0x28a055c5f30156 0x127c20144218092 0x3e43464499846a) (w 0x117e22f82208bb3 0x22e419880ab072a 0x70417b850b0ae2 0xa1424584bd08f2))) (q (q (w 0x8fc20183df07c6 0x2434120824b079e 0x1a7435083a70932 0x112c22784450d3e) (w 0x14fc2c18597101a 0x1a6434d87670bda 0x129402c86930d22 0x2ae34b86a30666)) (q (w 0x124a198c0451005 0xf8e23c847f0342 0x8fa2b8c05911d9 0x9f440145f39206) (w 0xf3c12083310576 0x17b42cb80590d26 0xc8c42a834c8e97 0x122c136847905ea))))) (q (q (q (q (w 0xf7c22c84b5081e 0x1a8416b85fd0e96 0x16a410b82bd088a 0x17b42f58583101a) (w 0x112c34f83a70ece 0x1a5402c86930d36 0x17a411f42178d46 0x85c34e45e98fb2)) (q (w 0x2ae34b80ab0ae2 0x85e02c844b0d25 0x1d2e11a824b1219 0x142c006855b048d) (w 0xb4c167848d07a2 0x1a842cc88df07c2 0x1a7402c86910d32 0xe4422285ed0b2e))) (q (q (w 0x160c1d380590d26 0x11dc352869d0ece 0x10423b2c6a30d4a 0x3542168463026a) (w 0x12c41e885550206 0xb4c167848d091e 0x1a6435088df07c2 0x16ec1d3865b0d22)) (q (w 0x17b42cb87670bb6 0x40e34e85eb0b52 0x156a09ac7650d3d 0x15c409a448d8a16) (w 0x2ae0558697042e 0x13ba09ac2350705 0xf42285c17102ea 0x1a5a1f3c3e701e2)))) (q (q (q (w 0x229446c47659172 0x9e624a8279068e 0x9b413c833d0d29 0xb5c2fe83310576) (w 0x1d9c2f882930af6 0x125435080590d26 0x994133848305ea 0x85c2b884030762)) (q (w 0x125425a811307be 0x2ac34b869b0d4a 0xf4400682468157 0x1d9423b80aa84f3) (w 0x6b407e40ab8d2e 0x1a4c22280aa8527 0xfd425a40ab80b2 0x11de2aa85d48663))) (q (q (w 0xf3a3b2c25d079d 0x422c83d1001a 0x40c1f18335081e 0x17c42bd869d074e) (w 0x165c2f588290b52 0xb4c2aa85d50bda 0xd6434886990d42 0x40e055869706b6)) (q (w 0xe5c081844b0d3d 0x1a4c34b87670b06 0x1a8c2b8844500b2 0x40e02c86930d2a) (w 0x1dae1c6832b07d1 0x11e419a85d90001 0xf7c12f84b50916 0x16641e783d50d4a))))))))) (q (q (q (q (q (q (q (q (w 0x15ec1d380ab0d2e 0x17ac41485a90be2 0x634e85ed0b2e 0xf441f083b307c5) (w 0x152c2ea8247001a 0x90412b87df0aaa 0x1a4434c86a10002 0x1a5c055835906b6)) (q (w 0x17ac41483a700b2 0x111434e85ed0b2e 0x40c10b869f089e 0x1a5435180590d26) (w 0xd1409187428003 0x17c429f857b0f36 0x40e02c86930ece 0x1a92091c7fb1005))) (q (q (w 0x90412585990806 0xd2c23c82bb0916 0x1a4c34d812305ea 0xa7c44d421780b2) (w 0x11e424584cb098e 0x13c091821705ea 0x17ac2d4882910a6 0x112c222869f074e)) (q (w 0x1a8c00085710d3a 0x2ac1ab80590d26 0x125446f86a48003 0x9e41e741238916) (w 0x1dac1d585bb0e9a 0x13ba10bc3e10656 0x122c07f84ad039e 0x10b426684c7040e)))) (q (q (q (w 0x1d6c2dd84610852 0xf8410b85ed0ece 0xd5c02c865b0d42 0xd7431f800108ea) (w 0x143c34e8557071a 0x1a4419587df0a96 0x1a5c1ad83590d32 0xcdc0f342078156)) (q (w 0x6142f581030a6e 0x12140fa868f05ea 0xd5c26588bb0906 0xec434b80ab0002) (w 0x81c35241038d42 0x40c00084950246 0x1a4c225844f088a 0x12c2081c69500b2))) (q (q (w 0x1d6c29f839708be 0x17c42f687670f3a 0x417e80aa8247 0x161c23340018206) (w 0x1a5c46680008157 0x40e3c881ee8003 0x1eda0f3c4f503d1 0xf2c279839d0e96)) (q (w 0x402c86930d36 0x9b402782ba840f 0x92c19182f5067a 0xe741ab85f10af6) (w 0x16434983cb09e6 0x81c21386950d36 0xdac1ce42078002 0x41e584f3040e))))) (q (q (q (q (w 0x634d80590d26 0x202cc4e30d2d 0x130425a420789c2 0xdd423884c6842f) (w 0x12d434d87c9093e 0x9e634d87c9093e 0xbf6260887b08e5 0xfec19ac4b50942)) (q (w 0x1edc10386a10f26 0x402c839d0d36 0x7a2103c0010d06 0x1384350433789ee) (w 0x402c820704f2 0x1a1a000c0010d06 0x11e434785d1031e 0x26c17a819903de))) (q (q (w 0x1a3435182630646 0x81e03b833e80b3 0x9e627685130251 0x6921c6c4250911) (w 0x41c09f8291062e 0x572083c097012a 0x75435e413f8232 0xa461978620834b)) (q (w 0x4bc0f943178d7a 0xcbc0ea85528757 0xdec1bb823e8797 0x7dc0e6821c86f7) (w 0x7c40d681f2839b 0x1acc00187d2884b 0x21e04381f088bf 0x1fc230c0bb0145)))) (q (q (q (w 0x144e04487d289eb 0xd420d3c477034d 0x165423c44778fb2 0x154e0d781988a97) (w 0x6f22b1c5070ac5 0x122c0e08479102e 0xf522b8c4b5097a 0x16660de85959076)) (q (w 0x1c522ecc52502b9 0x71c3e0463f8ae2 0x13440e388508d07 0x1a3e0fd868789aa) (w 0x8823a1c1c70f99 0x224339476b8f9e 0x1f3636280a30eff 0xd541a9831b07d9))) (q (q (w 0x120c0d780fc8feb 0x1f3c10e47fb8912 0x135426881fb038e 0x205e04588628f9f) (w 0x218a41dc81f0146 0x214e41d88518096 0xf4a428c45310a1 0x43425e87db0ea6)) (q (w 0xf4e26a80eb019a 0x614244883d0e25 0x88429f87cb0376 0xf4c0b18165038e) (w 0xc8413283550066 0x1354268824104a2 0x1c44228886f0022 0x18ac42980a5088e)))))) (q (q (q (q (q (w 0x207c431808b1062 0x58a1e9c45310a2 0x71c0dd47db82ca 0x20f623f88290a52) (w 0x20c431584d5107e 0x21bc2268895074e 0x20f2428c45308a2 0x214409686c5031e)) (q (w 0xc8c41782f5074e 0x114443784d50e7e 0x20c4315844d112a 0x114c40f88630116) (w 0xc1c24443d387a6 0x120c0d7848890a3 0x3f42444855860e 0x191a42ac30710aa))) (q (q (w 0x2941a883730d1e 0x207c335808b0c4e 0x214e1e9838710a6 0x135442982f51079) (w 0x113444a83a70c4e 0xf4c1c3845110de 0x214e09688fe907b 0x214c360818f1079)) (q (w 0xf4c1c3866b0116 0x1d0a1e9c82f103e 0xa023a1c4d509a2 0x23444f8791071a) (w 0x442618482871b 0xd441c6812d03e2 0xe36183808d10f2 0xf4c1c6801110a9)))) (q (q (q (w 0x205c40f438d903e 0x2e43e7864687a7 0xcbc2ee4817814a 0x1a1e0fa86868bbb) (w 0x20f60f981f1030a 0x1daa1c6c38d1061 0x16540df487b838e 0x114c1c64595874e)) (q (w 0x2226227881e871b 0x18a244cc0b50c51 0x1f3c324489b838e 0x1f94314807d0d86) (w 0x22643dc80a30cde 0x1a5437c80f51136 0x1ee6444886b071a 0x1ab228ec51d03d1))) (q (q (w 0x2a43e747b98f72 0x1f407a864b0f9f 0x1f34339862b0d5e 0xe1434b87bb0146) (w 0x2224435838d0f72 0x7ec056879a8f73 0x1f36058875c8f77 0x1f12444c08b0ce5)) (q (w 0x1ee2452c0a3054e 0x1d0a444c8a51112 0x5ac058882f107e 0xb4015860910f2) (w 0x20c431588630086 0x1ee4444883b07a6 0x20e21e9c38d0d2e 0x1982273c18f09ce))))) (q (q (q (q (w 0x156405b851f0d06 0xf41e9804f000a 0x1a0e2278049009a 0x6140c781f30d81) (w 0x223c43c8743105e 0x10c016802b016a 0xe3433586610c4e 0x1ee41e983870d06)) (q (w 0x22c05140a18142 0x47c273855c87a7 0x23407a866510aa 0x28c2d0855900de) (w 0x1f4c069844b089e 0x20ec26a83d31006 0x28605087b9071a 0x1a5a273c16d02b5))) (q (q (w 0x208a330c38d02da 0xe0a341c0f701de 0x1ee626584c90542 0x28241cc3a708f1) (w 0x13443b5483b8136 0x72c2ee483f89aa 0x89424682468bbb 0x12360b6887a848f)) (q (w 0x158420a488981ea 0xe6408f842b064e 0x215c3ce86a708ca 0x17342e781ef1016) (w 0x128426184790332 0x1ac435484b50916 0x1f6412983570d76 0xe622b0c6ad0d66)))) (q (q (q (w 0x1af418b83e10156 0xb7c2ff816f0ac2 0xe9c15d82bd04ce 0xd5c3ec82f50642) (w 0x21e41a983550d76 0x112c00d827d0d6e 0xe1435687d30c42 0x134435986af0d1a)) (q (w 0xa9c05080a5071a 0xe9c2b845619076 0x2296414847c8b9f 0x29426a84d10919) (w 0x1a2456c0f50142 0x17d431c806982de 0xe9c13382df0ae2 0x18bc31986370fb2))) (q (q (w 0xaf426a80f5115a 0x130c0e080588ae3 0x12d425e848b0942 0xb7c2fe85dd0d4a) (w 0x1a7c3ec83a704ce 0x15c434d861f0d46 0x284052838d09aa 0x99c31f405986ae)) (q (w 0x1f6407a840b074e 0x198431587130e1e 0x112c02c870b0d2e 0xd5417a83210576) (w 0x135413e887906a6 0x1662b0883b071a 0x1582205c52502b5 0x134426a80a51112))))))) (q (q (q (q (q (q (w 0xe1431445718142 0xe1434a45dd8c56 0x1642ee85710d2e 0x222428f4059871a) (w 0x135426880591006 0x158405080a5071a 0x15860c781b880b3 0x13e22b8c44f0e31)) (q (w 0x12f439845dd838e 0x13e231cc1c10396 0x13e634e816f014a 0x2640f781850e85) (w 0x13e436580c1014a 0xb7c307816f0c72 0xc8415d87f504ce 0x9f443c835306aa))) (q (q (w 0x156435a869d0c62 0x20ec050838d089e 0x23c204cc0590ae2 0x113c43542df82da) (w 0x1c0a02cc0590132 0x14d204cc711070a 0x111404c44f9874e 0x149c0de409980b2)) (q (w 0x1cec3ac81cb0732 0xaf43fa82670b9e 0xd5c17a83210576 0x21e41a983550e72) (w 0x18d439980f504fa 0x1c8439686a10b02 0x134422287110d72 0x164225844f09aa)))) (q (q (q (w 0xe3405080a51076 0xe1c38540598132 0x11041d840998dda 0x1040af43998886) (w 0x14d6221886e8a4f 0x173e11f824d0e7d 0x6ec0c28487063e 0x20c404c84d51066)) (q (w 0x16440f889f06a2 0x12ea31cc0a10136 0x8fc18f848701a2 0x18e439f83d9049a) (w 0xec420a85b10a5e 0xd4404c8855074a 0x47c0ee826d113e 0x9fc44a838d112e))) (q (q (w 0x218c050809b06aa 0x18aa25dc059103e 0x11da2d8c627070e 0x28404d881f049a) (w 0x18e602c80990646 0x18e443780f50b29 0x225c26a83230482 0x20c4417818f071a)) (q (w 0x9fc44a84bb00b2 0x218c050809b06aa 0x21a225dc059103e 0xd5401984bb107a) (w 0x28404d881f014a 0x1642d888631062 0x110c0cb84c88977 0x135407a880e8b2b))))) (q (q (q (q (w 0x8cc25c84068c73 0x21bc1ee85950886 0x4bc44a83ad0c72 0x6ac0d780fb03e2) (w 0x66406f80e3035a 0x26c1c68897030a 0xbd443188310142 0x12ec183882f0642)) (q (w 0x207206fc059103e 0x29426a84d10f96 0xa07dc1f50142 0xf743ec820107f2) (w 0x20cc07d81bd01d6 0x6be04c881f09aa 0x44c1fcc1b103ad 0x20dc43744078972))) (q (q (w 0x135441981af01f6 0x130c203838d112e 0xcc09583ad06a6 0x37c0f981ef025e) (w 0x218c41880a10136 0x207c25d83070642 0x63c34340df80b2 0x16c40528831105e)) (q (w 0xfd441240fb8142 0x104c2148908835f 0x20cc0dd852d10ae 0x47c31c886f035e) (w 0x9fc11f8895075a 0x13541a9826d04f6 0x26c04c838d112e 0xc8417a88630142)))) (q (q (q (w 0x37c434818f0602 0x207c25d8307105e 0xd20d7c0591062 0x14d20a4c14902a2) (w 0x225c44a81970c72 0x63c17a8371071a 0x20bc41880df10d2 0x6bc1a38149060e)) (q (w 0x164431881f0976 0x192a0a8c0a10136 0xec40b83870d1e 0x1064437803501ea) (w 0x13240a481510892 0x16c41c68897014a 0xd1c04d886301f6 0x11f41b983710916))) (q (q (w 0x20cc0dd85291052 0x63c17a84d50142 0x20bc41880df10d2 0x16440f84bb060e) (w 0x234423e4035835e 0x13543d3880d0376 0x12f41fa886e8077 0x6ec0df81c101ea)) (q (w 0x3ee1c6889709aa 0xfec34782df0ca9 0x20a423e848b096a 0xdcc3ec80fb0a52) (w 0x6bc01a803b0a86 0x20bc06f8869031e 0x134425d82f5060e 0x225c40f80a509aa)))))) (q (q (q (q (q (w 0x20c40508099071a 0x7c201ac0590b62 0x27c01a403b8986 0xdcc1a940358142) (w 0x4fc0f940598102 0x1d0c29f81850ebe 0x5b426a84d105be 0x26607a870c8103)) (q (w 0x2861d1837709e5 0x208a06fc3a70e01 0x25201bc0370072 0x11ea01cc07300ca) (w 0x80c26440fb874e 0x6ac1e085e1086e 0x12e408984b501a2 0x58209fc495090a))) (q (q (w 0x3d43eb41498a42 0x26604c86ae82a3 0x22ca0d7c3070905 0x219c286438d89be) (w 0x49427585188827 0x1c94001855c8833 0x1b2400186648977 0x148604681f28a33)) (q (w 0x3360b184510199 0x212229ac1b103d9 0x21b425145958406 0x14d60d585348b63) (w 0x58e087810d02c5 0xb5e16582d70de5 0x1b1231cc5b10991 0xcbc30c463f8efe)))) (q (q (q (w 0xcbc31446618cb2 0x159415646878e0e 0x1a5e13882aa8d1f 0x28a066c1630199) (w 0x227c140477f8fce 0x83c2ff47d786aa 0x1fd610786b68fcf 0x1e1c401c12d019d)) (q (w 0x5541078798901f 0x75a3bfc77f0f33 0x203c3cc81630a6a 0x83c35647998f0e) (w 0x205e04681f0901f 0x7ba3ccc7990ec1 0xf7422a481f8332 0x206e40d881e904b))) (q (q (w 0x224051802b03e1 0x20be0cc81f2903f 0x1ad2418c4950991 0x207c0814833874e) (w 0x207e15081968207 0x1ad23bfc77f0ec1 0x83c22f483b841e 0x132440f84ca907b)) (q (w 0xb9c176823e903f 0xfb618f83ec9093 0x21613f808506a5 0x1e13080070025) (w 0x4e400384fb01a9 0xe52003c05100a6 0xf8423140138592 0x21a029c16d00a3))))) (q (q (q (q (w 0xfb42664087840a 0x9c43d141398992 0x110c20242618712 0x203423f43ed88e6) (w 0x138c10788c889f7 0x11ca3d1c38b006a 0x1f241ce4863821e 0x133c0d884b690cf)) (q (w 0x9c41a048698942 0x21b6177823e90d7 0x10422a5c54b079d 0x71c470486f823e) (w 0x135a444c0b509c6 0xbca3bbc3a70eee 0x231244ac2350472 0x12f244bc32304ca))) (q (q (w 0x1aaa456c32304ca 0x1e42457c453041e 0x22ce0f781f1025a 0x22e635c82c90d55) (w 0x1e8245dc36d073d 0x7323d0c1fb015e 0x137c00941cd841a 0x14e26c80528027)) (q (w 0x106224cc23d0931 0x83c16f4419818e 0x1de626c877885bf 0x1da22d6c3890b59) (w 0x136c1e5476989be 0x146e108851a8797 0x1a0a43dc20f10f5 0x83c4444683818a)))) (q (q (q (w 0x1236108848c9113 0x4a45fc4e31191 0x138416f4013870e 0x1da61c3876885bf) (w 0xf2a2f2c3890bc9 0x138424643cb816a 0xfa626c83e8891b 0xf42463c1fb0ead)) (q (w 0x10fc1f748c9874e 0x182416686e887df 0x1cac1f08736919b 0x1ca4001858c91a3) (w 0x237e138841491bb 0x133200cc2690031 0x16c425542698876 0xca412344ab8876))) (q (q (w 0xefc00180d28b63 0x14ee284853a91db 0x2540328067006d 0x142c2ab4037812e) (w 0x2560fa81ec80cf 0x12f204bc49f0971 0xc0443348ef84ce 0x240e0c781ba91e3)) (q (w 0xbe017803310f1 0xd228ec51d02b9 0x27c15d490b8746 0x242c48ec323068e) (w 0xd9c1b4823f0496 0x12e21b4c0350c5e 0x1dc4299490b83ae 0x188407a883f0382)))))))) (q (q (q (q (q (q (q (w 0x114c447874b0c3e 0x1ec405e80a5054e 0xda43db80350c5e 0x113c31880350c5e) (w 0xda601a862f0f5e 0xd41b4836b1109 0x18bc001851e86d3 0x229e45384ca8f5f)) (q (w 0x249e37680030cd5 0x24b637780f50d55 0x11ea3c6c78d0001 0x63c1d3886f0b96) (w 0x12de24a84b68b97 0x6e2497c7b7073d 0xe9c07a886f10c2 0x168a430c18f0426))) (q (q (w 0x4241f8828b0622 0x105423f847b04b2 0x21840ad83d107aa 0x1dd43df83a7023e) (w 0x14a4414852d10ae 0x84c07a818f0372 0x168e02086f48a5b 0x2186353811f0d6d)) (q (w 0x2282498c4db11c9 0x1b1431184db065e 0xd743374933806a 0x19ca49ac5890ce6) (w 0x136c3b749378006 0x158610685609273 0x24da49dc0030009 0xc2ac49378e16)))) (q (q (q (w 0x148c156493d8e32 0x102c286452382ba 0x1af407a87308817 0x2506132873e927f) (w 0x225a4a1c2630e7d 0x121c1ec879104fa 0x8fc18f868b0e7e 0xd4444f88791282)) (q (w 0x83446043d9860e 0x5b442280529183 0xf44245888680a7 0x1e9c2cb84ad0cba) (w 0x65411748458eb6 0x8be0b6821e832b 0x12d2443c4a10ff1 0x1cea4a2c3c50782))) (q (q (w 0x23824a3c4e109ba 0x213c16f48e18392 0x79c1a0484f838e 0x252628585d683cf) (w 0x41245ac32b1169 0x11c051410580fe 0x253642b84109297 0x14324a7c07d1041)) (q (w 0xddc4244337866e 0x1d9a1bbc3a3073e 0xd741034951841a 0x2556188849292a7) (w 0x2172492c48b1249 0x1254265485d841a 0x14fc298885c92af 0x8341ae88e492b3))))) (q (q (q (q (w 0xf5412c83f092b7 0xcac1c8495d87a2 0x83408f84128723 0x149e07a85268827) (w 0x255623d895508fd 0x13bc28785d70752 0xebc09f43a989da 0x257e24d84ca8a1f)) (q (w 0x258605e82f10741 0x21b246dc2f111b5 0x47c0f242e985d2 0x6cc0d884c890db) (w 0x12c418a849092c7 0x167c2184965895a 0x259e14584308b3f 0x25a627785a512b9))) (q (q (w 0x147242fc27110bd 0x4b4041451d823e 0x5ce0b982208107 0x184a0ffc53b03fd) (w 0xb5e16b86050592 0x69629981a50c41 0x1d5a29dc2110c3d 0xc067496b82da)) (q (w 0x80c100893692db 0x5ec0be85e092df 0x5ac020851a92e3 0x9a6101826892e7) (w 0x5ac30b81c90bfd 0x12724bac21f043a 0x232a20ec033083a 0x161c009449d82da)))) (q (q (q (w 0x161c1c648cb893a 0x2ac00945878026 0x19d40ed40ab8592 0x4c3cf87828ceb) (w 0x1b5c2f286de92ef 0x70425e49798452 0x1b9c03b864692f7 0x1fcc143834092fb)) (q (w 0x25fe1ad85eb11ca 0x1cda0a9c1f502a5 0x67c32e482b9056 0x824418498183fe) (w 0x5b44704983886e 0x13844b5498589ba 0x261e0c788c092d7 0x17da4c4c1850a55))) (q (q (w 0xf524c5c0af016e 0xb141c8498d874a 0x1aac0e486f68723 0x117c0e488dc931f) (w 0x264e05780129323 0x13323f7c2110fdd 0xc2c0499586e6 0x26660578646932f)) (q (w 0x266e27180af118d 0x1bec33686d70ee5 0x1c7c3708772933b 0x344242499f8d02) (w 0x1e403d84ea9343 0x1ee0a2896c80f3 0x1cda275c0f51191 0x1cca4b6c6d3023e)))))) (q (q (q (q (q (w 0x35a4d1c6cf023e 0xc33749a584fe 0x265e3908996934f 0x26a6313832f0ded) (w 0x269a4d5c2c90edd 0xcbc36949a78dfa 0x24ee306893a935b 0x1d624d6c9ad0c45)) (q (w 0xe4c1ca89a90592 0x1db63b689af8716 0x26c637380410c0d 0x69a4d9c5e10fd9) (w 0xb2c34741a78632 0x1d9c40c43198b06 0xc74454468f87c2 0x132c26684a3087a))) (q (q (w 0xb3c16981a6887b 0x24e445087790bb6 0x163a0d3c3e10ece 0x10c1e942cf87c2) (w 0x185c02086f687a7 0x163e2d186148947 0x1d8200cc1150031 0xf041ec45a3915e)) (q (w 0x7a610681e887b3 0x7920f5c20d03d5 0x8343c541e5841a 0x1a5e1c486968ef3) (w 0x254a3c5c4e11251 0x2e44a74385870a 0x1e0e27087829033 0x142457c3871169)))) (q (q (q (w 0x83428e405189b2 0x76e10881da8a3b 0x22aa1c8c4db0721 0xee41f748ab86ea) (w 0x12ae07184aa87df 0x79a45ac0c7121d 0x84c0a841e7841a 0x243e109898482a3)) (q (w 0x230a2cfc3bb0b3d 0x138c3d048c3841a 0x14e27080528f43 0x2382427c213109d) (w 0x138c4bb48e1841e 0xcde10683369253 0xda463c20d118d 0x31c0034037814e))) (q (q (w 0x240e1068902800f 0x22ba3c1c2110f05 0xe1c1c848af89b6 0xe461c4886a870f) (w 0x22aa435c20d10d9 0x137c055486d8936 0x1276270849c8157 0x14a3d0c20d0f41)) (q (w 0x137447040538422 0x232e27088ca9157 0x11ca470c2111251 0x194a494c2a1053a) (w 0xf7c239494f80ee 0x25de40c867292a7 0x261632880770dfd 0x15524dac36b0741))))) (q (q (q (q (w 0x3412349b785aa 0xb444db400d87a2 0x1986330864a848f 0x8fa4dbc3071189) (w 0x1dc1c8454f8a9e 0x26ee05a86229373 0x146a4dec07f0205 0x7cc0f7811903ea)) (q (w 0x22403f85888a37 0x27060448580937f 0xb240b687670f1d 0x25264a489648f1f) (w 0x7ca243c303090d 0x67403349c3819e 0x25fc46082d3061a 0x256c1c2821d1142))) (q (q (w 0x7ec1ae899b00ee 0x17c42bd87670a7e 0x84433a4067841a 0x5ce0e98172833b) (w 0x18cc2fa816b0ef1 0x1d9c29f867a83a7 0x19d63c88146861b 0x17d233dc1b10415)) (q (w 0x237a460c0b7016a 0x624341495b874e 0x21c64388034938b 0x12c2467c8cf1211) (w 0x1d343ad83cf0b62 0xb4416a853f0a86 0xf840bb89050eba 0xb560ea84d509a2)))) (q (q (q (w 0x16c637f83890ddd 0x271e38183890de5 0xd4a4e4c3890c0d 0x126c243427b84f6) (w 0xf840ea8904890f 0xd224dc4d509a2 0x112c1d849cb8bde 0x60e0c1834c939b)) (q (w 0x65c071814f0879 0xdac45483011212 0x9aa21ec8cf006a 0x20e200ac401002a) (w 0xfc3f7426b85ea 0x22c13d440181ee 0xdac1ce803484f7 0xe2436147ef806a))) (q (q (w 0xdac01a48398d82 0xe241668606919f 0x1a4c1c486949213 0x27264e48604939f) (w 0x274632383890c91 0x22a24e9c0eb07b9 0x10f401a48f791ee 0x3d441f443d8f92)) (q (w 0x126c35a49d58392 0x24124ebc6b90c42 0xc7419149d982ee 0x23da15ac2b51202) (w 0xd4183839d0306 0x276e12587b68307 0xc6c18f824f0805 0x277e07a865c93bb))))))) (q (q (q (q (q (q (w 0x17d24f0c08d0205 0x2c430c49e3815a 0xe2438049e58bee 0x13444bc86d493cf) (w 0x18743db49e989aa 0x279c37849eb806a 0x19760c3865c93cf 0xd41b587d11395)) (q (w 0x27be05283a293db 0x27b64f6861d1395 0x27c605480b10bed 0x114c3e589df084d) (w 0x12143ae81850a7e 0x1acc2b8860d0e42 0x6943db8445078a 0xec401a80a5017a))) (q (q (w 0x1edc22787290746 0xd41ce89ed006a 0xb5407c887a884f 0x2f4317860d02ee) (w 0xed401a84d1014a 0x1c841d383a30d66 0x1c9422784450e32 0x109c4e587290e3a)) (q (w 0xb564f682a7006a 0xb521dac9e30c31 0x163a16ac9ed0896 0x3d43e083d5074e) (w 0x1bd41c48704884f 0x25cc4be81e88713 0x10523e0c1fb023e 0x121401b83a50672)))) (q (q (q (w 0x1040fa84c30dd6 0x2040f789b102b2 0x3b407987c11072 0x61429885a70a06) (w 0x14fc2a0883f0192 0x21d43ae809b109e 0x271c4f389e9139e 0x244c221844908a2)) (q (w 0x2941ab888309a2 0x2f44e480bb13a2 0x5ac43d4081806a 0x134422389cf01ea) (w 0x3e40dc40ed9106 0x124401c81a109ca 0x1f7c26485d503ea 0xca42458429048e))) (q (q (w 0x1b9c42184ad00a2 0x202c37586d50cd2 0xb443e585030eb6 0x15042a185451212) (w 0x1d741f0849b0a7e 0x6c07689c702ee 0x135426884750b26 0x27244e8888304a6)) (q (w 0x76c3a784268073 0x110422389e7139e 0x3b64e4888309a2 0xe9c4e7844d0de1) (w 0x1d3440088d3125a 0x1d7424d853f1212 0x90407689c702ee 0x16c401c890d0712))))) (q (q (q (q (w 0x2ec05e89c90102 0xe8c4428357014a 0xd403581a5073a 0x1b2a01cc2d5046a) (w 0xd0c0c2898503e6 0x1bfc396869d109e 0x6843b940818d6a 0x12b41688329085a)) (q (w 0x126c42180510e86 0x1a4432d869907c2 0x1d6c350869f0d1a 0x8842a2880b0a86) (w 0x1002028c4d509a2 0x1f7c06a84e503fa 0x1cc194842d0aaa 0xd0c421805305a2))) (q (q (w 0x1adc32086b913ae 0x1aa432f86b10d5a 0x14fc2b9805113aa 0x134411085430eb6) (w 0x24fc41f405189aa 0x17f2029c6bd0d4a 0x14c02885ff13aa 0xcc29f85730102)) (q (w 0x35c13682210036 0x5415d888f01fe 0x29405d80bd05ea 0x26c04f835706d2) (w 0x92c1ce83a30646 0xa9c12984d509a2 0x114c225844f088a 0xb5401a81a50072)))) (q (q (q (w 0x5dc24d40158fde 0x1461a3839c8073 0x1212029c0410a35 0x20625c811309e2) (w 0x38c1fd8417032d 0x2040eb84c90f6e 0x1dc408984b5080e 0x125401a894506f2)) (q (w 0x56600a8035073a 0x63c41c809b1165 0x16c44f3845501f6 0x271c3ae853f0b8e) (w 0x71c05e89c9014a 0x65e01a83691106 0x61408c81ed1071 0x3d40dc815b0ac2))) (q (q (w 0x1f2c0cb844d139e 0x5dc3ae853f0ebe 0x122c26180ed138e 0x90413285b1096a) (w 0xdd43db890d1226 0x27244418389038e 0x2f405284d50c3a 0xd41b5803506d2)) (q (w 0x17fc3c586b881db 0x3b400a415b8d56 0x3b601a839d02b2 0x3b40ac874b1395) (w 0x24720acc015128a 0x56407688150496 0xe7400a8035128a 0x5601a83a3006a)))))) (q (q (q (q (w 0x3c02e83290a99 0x3cc4e881f5006e 0x12044e7837d0992 0xf7422884290856) (w 0x16c41dc83eb08ca 0x140440580eb018a 0x126c3a189050a06 0x15042a18545107e)) (q (w 0x221400d87cd0162 0x272419181770b26 0xbb41338263138e 0x27ac12982eb1242) (w 0xaf426a84d10392 0x5401a888313ce 0x3e035835713d2 0xde00a82bd0071))) (q (q (w 0x27ac49082670fed 0x1f22007c015001e 0x187400a803511e6 0x45c075883e8073) (w 0x1f0441c82030006 0x187422889cf0302 0x24141ef89d11106 0x5415e89c902ee)) (q (w 0x164c26884d5138e 0x23ac29881b5002e 0xa7c29f85b10272 0x272417987cd006e) (w 0x5405280bb017a 0x72c01a89c70c3a 0xe40ec839f1106 0x279c007806b006a)))) (q (q (q (w 0xc0c4624017910a 0x101c4ab4039892e 0x1f5426740ed892a 0x543e4849f080e) (w 0x61c4114117806a 0x6ec36a86690322 0x66428d803f0082 0x82c2c9801b0112)) (q (w 0x2ec22884cd139e 0x1f2c1dc80ed0712 0x202c232842d0a7e 0x3744f387cd0a8a) (w 0xa7c43481d701fe 0x24141ef84bd05e6 0x29405e89c902ee 0x22140e38015057a))) (w 0x187408b89c71106 0x5c1cf84d109aa 0x1fc035001e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,1026919682631073931),(2,9664806928),(3,24846642993039092099235815724867576661325478240270),(6,59485062437019639940388342522091995207),(7,1053963823470985311),(8,1859759),(9,12987016787981905813536),(10,1704031),(11,9150639022733335789663),(12,1908873),(23,133605361016971),(26,1835103),(27,36574175471426181462695953),(28,9187573055922254758088),(29,1103503417291391130),(31,8634116677870586232927),(39,13892706350),(40,1013430326843277515),(41,3793251349085214742112854945824785),(42,62871522074282908965781644),(44,14698496157),(48,111838108835827811588194388),(49,15975249690491451768851),(51,174243349237442104375855337083061368258589),(52,2454451367624186462040841685164049),(53,1117012568180719711),(54,123709354041504),(60,122407096840672632358789126),(61,1026919682966642856),(64,136905574211810),(65,846779546028187787),(66,1058466873409249419),(67,120409073991837),(74,102816283967549),(75,16711852216),(76,1035951066040360999),(80,8412728729037641613469),(85,34155991763780352463994912),(97,1130531),(102,833262699832230030),(103,1400970),(104,12483764403),(105,1859722),(106,14905419600110310195234),(107,1384586),(108,1417354),(109,1482890),(111,8634058074443668545626),(116,194621209362531),(118,16712098012),(125,13651113095330943262770),(126,12483723443),(129,103366643679386),(130,113812004118673),(131,212523165492200682788326650029407069528578917757329434),(137,16712106153),(139,1121528813669023839),(144,2170465435547780508135207559380998),(145,2596448044912654372142095236792352),(146,10994520702001000833034),(147,8892393620597372199057),(148,10994736881380184383498),(152,1053937981860438154),(154,8265136760399987286172),(156,1062974870412394684),(159,136905507037410),(163,8633918497494601515146),(164,38689094494803009225408526),(168,38689426680315922522431502),(169,8707655931444491026493),(173,13577884615420161097782),(177,833262149740863630),(185,96718788480622846145724433),(191,833263249520951440),(193,1094503367077224543),(202,133605830910133),(204,16241819827),(206,4722789852024097996817),(210,2031673),(211,1427412408315340722540740887767088166741721120),(215,134156727894235),(230,11806492700365566509081),(233,91282533105681783849156622),(237,11806492698715896414225),(241,1022572628183219959589130330186),(242,1414163272303001642),(243,232760536037143348928926007322),(244,1414163272302936090),(245,1414162721943142426),(255,247606446115881701997610811420),(259,104575551798932480008347677),(267,136905104359645),(279,96718788444594050401951776),(280,14794739153262386675778),(292,1468229558448218118),(295,15503868111),(304,38689574240771459292577806),(308,132505916629165),(309,13651540937845836177511),(315,12175256455500821782538),(316,2150183023526277184971203076702218),(317,120960977576075),(324,1630361895557636173),(326,12322848430735546228806),(328,66526963769398),(329,12685099187),(331,15101173963),(332,130306826453197),(337,8154384215269987958920),(346,72544183244013276589842636),(359,316949224232528776009104212016),(363,1080977169931051089),(365,1026937277300465809),(367,11806425144171730042905),(370,616567590515533094590562795707),(372,1085492868750647441),(382,74055598826996188499615924),(383,16309305557),(386,75264598474123358187970760),(390,544732307376330441674562404384),(395,136345952133174),(396,106691282672723124969152526),(408,136905574113481),(410,9187564043775734579385),(411,4722789854223926640666),(433,129757137445021),(434,247616118703174372530829410332),(436,14831837208),(443,1026944420837302417),(445,1026944424931295389),(450,12765583798204147130397),(451,12987052816778924777545),(452,1089990970416447583),(454,13577312604388730871887),(455,8892321555856643178700),(456,12765628834750780792858),(460,1974499),(468,503637843795665278203456558679590902759458),(469,1058448728715903115),(470,16242262243),(472,15705358563),(473,1622099),(474,85771570913304),(485,36573585135081778856820761),(489,120407261847691),(492,133606300934298),(497,112443752355270242096283730),(499,13208413748962376736809),(500,500915750973232424705161973518060919259202),(502,74962293209714411527602344),(503,297137347494716228791800496162),(504,13282196226605859799080),(508,12685090984),(511,136905573867689),(513,9187577558973267345608),(514,1117020816129196200),(517,38689094494803559316799526),(521,38689574254271261716135983),(524,163425616307353245215308726278),(526,130305953980587),(528,113810192154769),(530,102816485294234),(535,269902968788159846498022473777),(536,1639371844329504812),(538,1121529911972421813),(542,337600321879091865383422870465102281818207),(543,13318999609771288756258),(559,98967590600758),(560,123705595478158),(571,1026941125658214554),(579,16309199026),(582,4169211884478937694233),(585,1675405039931916340),(588,136905305669845),(589,299615645461923304932227940377),(590,13577312604388260962351),(593,9150512881256066572303),(596,911162559004888571988586995760),(597,1117025764669620397),(603,136905507012792),(605,1089970077414260850),(619,233105055793214),(626,14351864145614343323654),(627,11142342361366476963878),(628,297135835857880420980431011864),(629,108203104088588605979025455),(630,14315123789751604543522),(631,15089887040847405711394),(632,12416606376),(633,1026944424327389391),(634,123707608768654),(635,3547451),(636,11621966739224950030378),(637,1896078671618916402),(639,2271889873848535090615370251567138),(642,3514653),(643,14647165183078376472610),(644,14794739135668052885538),(645,15089945614031377539106),(646,237503102304318),(647,136905507037415),(648,96218006110347),(649,12550627382),(650,3219755),(652,837768498281513018),(653,463043377573878735656825651214),(654,32340979549718945017839630),(655,1130520),(656,120409074057386),(657,1906744597028558015456429025345550),(658,3547439),(659,747746916483089579803117215761),(661,4722789855323237048370),(662,163354646046384696539016463816118745096239),(663,3547447),(665,16643465271),(666,102816753819818),(667,3416379),(668,13872496542762679066649),(669,11677458456),(670,1130597),(676,3547457),(677,35063091988392191936053318),(678,2028448957264014187361744988487686),(679,1040456872476950732),(680,14647165200672710262850),(681,16443654323),(682,14942313105852063088706),(683,15052993570294320398402),(684,15436169318),(686,16241475698),(687,125359158263965),(688,11437499272096421175334),(689,12212194965348715659298),(690,3383631),(691,3481935),(692,3514703),(694,3187027),(695,680007),(696,15369625702),(698,2842935),(701,3514715),(703,134156727894099),(704,16107257968),(707,34156139369260889183739936),(708,10470113308),(710,16644128888),(711,8929151952371149299727),(713,119860592984159),(714,1089973926241869994),(715,3449191),(716,31133455732201210855743526),(719,33853944681719847509622818),(720,15704604778),(721,639039),(724,3416427),(726,32342381650910976496230442),(728,1035947774887903327),(732,316946805790553202895824076832),(735,3023169),(736,2454451367624149564049094705676313),(737,13614120515346264375370),(739,3383667),(740,1117021357562339383),(741,287236849716500806075570118703),(743,8966158076695788814540),(748,15975159617400802197518),(750,4908912629093553817874680128995353),(751,4722789855323505492000),(752,1026919683100868776),(753,96718788214908819870056477),(754,38689574245281106435366974),(755,75264598474123358255087816),(756,9187541523578440220872),(757,228707009282110),(758,230906032537662),(759,125359426765000),(760,235304079048766),(761,75264487762133718606119112),(765,1053937981860438171),(782,125908712800351),(796,1117025764334076084),(798,316946805790553202895824076829),(799,123155704971322),(814,11437526324480443850790),(816,1117015863359905820),(818,12483379258),(821,13825556558),(823,14630862938),(825,15033516128),(826,1053945128820097162),(827,116561924391050),(829,851282596570955932),(831,316946806196318505628701425696),(833,2089335797133173826439968242941962),(835,1117012560865607769),(837,133605831188693),(839,316949224232528776009641082936),(843,12322906976431257542726),(927,16309248198),(928,1639370194860736556),(930,12322934001327489499206),(931,196819561537603),(932,196819561537571),(933,133055538389193),(936,1364624775712268326),(937,9150621011627119288416),(938,1117019166458298457),(939,4722789855323505426464),(940,1117024664016519257),(941,3449209),(943,3383599),(944,1425471),(945,287236849347507371761057022026),(946,13208332681419164295238),(947,227057741840446),(948,4169401060405654708286),(949,38687913876165092499046432),(950,5030631855188873761207989117108256),(951,38689205319405182097276960),(952,16712097976),(954,3481959),(955,316947410622438425180156444710),(956,11142315338119512449038),(957,133605428519114),(958,1080987619922919581),(959,12550668351),(960,91277699689437103546294314),(961,1441214006924009504),(962,1080949679992578107),(963,1523775),(964,1121528812662317265),(965,1657386792259280913),(966,102266259095598),(967,2596448044912654372137147434393632),(968,1466506),(969,136905372737720),(970,316931390621136409138689212442),(971,136905574195401),(972,1515583),(973,11806492700915725107232),(974,3514721),(975,2892097),(976,29319919527915765025341469),(977,436899747295846425),(978,132506252288160),(979,3449143),(980,123157785616442),(981,123159933100122),(982,8412728729038447321295),(983,98967590600728),(984,125359426756768),(985,102815746965565),(986,1666466560019808338),(987,125359426871496),(988,9003020034147788226716),(989,11806492700365230940177),(990,15101288608),(991,3481903),(992,427430878494146503401610378293721925132305),(993,15369453724),(994,123154899664974),(995,1396217593471623206),(996,1085492869623087313),(998,11806425166162566520849),(999,3505147116621949804569),(1000,1876188),(1001,1130550),(1002,1121530463809020113),(1003,8634062630277010899082),(1004,125359158419656),(1005,788223404419432497),(1006,136354475016249),(1007,14315123807345938333762),(1008,1876156),(1009,16309330098),(1010,12550627418),(1011,9664192528),(1012,15033172031),(1013,2580791),(1014,136905506963634),(1016,13577380161132188794897),(1017,3416411),(1018,15704342591),(1019,16712098024),(1020,16644833409),(1021,133605831098554),(1022,1035930179346415677),(1023,1089973374874959933),(1024,13208413754460270542886),(1025,12550791339),(1026,8634085096041432768608),(1027,16309330130),(1028,16711983288),(1029,3481969),(1030,3449203),(1031,14630469695),(1032,1035947767102824487),(1033,1026941125725356232),(1034,1026944424931451080),(1035,120409141239978),(1036,10537279627),(1037,1089974476467544218),(1038,15200693611577861406752),(1039,1099010266178748588),(1040,87971266175115),(1042,594281949577737164738304262310),(1043,13208332681418425950255),(1044,3416435),(1045,9150639005139001606187),(1046,136903963140277),(1047,1089973926241845402),(1048,136905507045564),(1049,1035891143395270710),(1050,120960977617083),(1051,11437445230550160171055),(1052,981897980947456058),(1053,15435874367),(1054,98967590600767),(1056,96718788480622847085379616),(1058,8539496120686536751460354921783334),(1059,8966113030801762697370),(1060,1026944424327389329),(1061,16175153379),(1062,13651108582383788974135),(1063,4169211886128809115673),(1064,133605831172274),(1065,1089973925906169995),(1066,133605831172282),(1067,3481963),(1068,15839494325),(1069,16241893555),(1070,11585073225236054728730),(1071,109411771653779054783848495),(1072,1053944571010342955),(1073,8892393620597372297385),(1074,35063092006408789468790858),(1075,1085492869623152852),(1077,11585037196439035723823),(1078,8966198612391372693708),(1079,13355929156955920621615),(1080,1026941125456560223),(1081,132506252443855),(1082,131953073455153),(1083,131951059410991),(1084,133605361270938),(1085,4722614207239980056601),(1086,123709823778973),(1087,16712007797),(1088,16710967353),(1089,119860592631862),(1090,119860592631832),(1091,134705208270977),(1092,436900844592824345),(1093,1085497268138287153),(1094,15839494205),(1096,123705394077838),(1097,123705394077835),(1098,1080981022584717456),(1099,128108541395150),(1100,119853277724705),(1101,119852807692343),(1102,134155519877308),(1103,120410617782426),(1104,38689205319407381657403424),(1105,38689094629935189986885658),(1106,1878064824006098994),(1107,16376365229),(1108,8634067138824709456076),(1109,544987235649716256),(1110,136903292166328),(1111,12987052816778052313120),(1112,120407261945998),(1113,103366643802266),(1114,247605539200129040543652315146),(1115,871548477747684348347361263641),(1116,1080977166776803382),(1117,123709756276893),(1118,129205167087787),(1119,3579091739248066805785),(1120,9664471073),(1121,4722789853673566847002),(1122,126457931743432),(1123,4722789853673432547357),(1124,13208386729564038815782),(1125,34156139337732942140399648),(1126,8265069165717538734161),(1127,14832853087),(1128,9150639029324163661929),(1130,136905574195431),(1131,136904768659667),(1132,136905507045596),(1133,1085491220019650705),(1134,1116991675178483832),(1135,13355924648408021327914),(1136,34155733486838174024327200),(1137,133606502310101),(1138,38689205319407381120532512),(1139,13577744960948678754352),(1140,316941063208429076372567580701),(1141,1099008066753142984),(1142,124806650757288),(1143,136903225057464),(1144,8892357587952868221139),(1146,120960976576539),(1147,8634067138824709480654),(1148,1035948325114331336),(1149,132505245696200),(1150,1089973926174736538),(1151,133053457711258),(1152,1099010266179010764),(1153,1396179110363332663),(1154,316946806048744553038756577312),(1155,10738679823),(1157,136905573695656),(1158,133055538430150),(1159,4464621024276342235168),(1160,1396214294936748087),(1161,133056410894537),(1162,134156593627341),(1163,120960977551521),(1164,1089999217559765193),(1165,1103508366838841544),(1167,15200693611577592905760),(1168,133055538405577),(1169,38689906390261073732845630),(1170,1666466566462398514),(1171,927840490828922958),(1172,1085495068377850032),(1173,16712007893),(1174,1035941169227751463),(1175,125359426699424),(1176,36573585135081780064796704),(1177,67706708632200790344679456),(1178,1008926173768532061),(1179,1008905284121591904),(1180,36573585135079581041541152),(1181,810742502202146832),(1182,1035926881885814886),(1183,1117019159478525991),(1184,133606300934345),(1185,133605361328329),(1186,2040037),(1187,16644964481),(1188,511805949951477854229682835761996606349346),(1189,96218006110353),(1190,1914089222441812010),(1191,8633778846318163615771),(1192,227057741840443),(1193,1085497266528452713),(1194,112443752355270242096021554),(1195,136905506914492),(1196,11843327642267988451354),(1197,109412029908202684592807978),(1198,891425031574052344718489354278),(1199,133605428469948),(1200,132506252443793),(1201,15839207605),(1202,931043344366741608341088698420),(1203,1639371844329496620),(1204,487304290122605574901487157182466651111458),(1205,4169387533112218869792),(1206,9150639005135377129515),(1207,1008910232930549856),(1208,8892357563211104788625),(1210,792356583856698271013812953120),(1211,123155839590496),(1212,70730203804383279225266238),(1213,16712007737),(1214,8043708243427744768027),(1215,316941969976580760890507526170),(1216,421970241583791948128575766526049615364124),(1217,1121529913650028701),(1218,8486484144393913065499),(1219,38689869402176441069002778),(1220,6604510890821530615863),(1221,85771571437601),(1222,1612413468081176614),(1223,136353266909241),(1224,1116991675178483769),(1225,12987016787981905813533),(1226,129757070459037),(1227,1080962878159519856),(1228,927827291655487521),(1229,3579091722753446117405),(1230,539769061058762446553242501160),(1231,594245071879327059109264850984),(1232,1099011914909302969),(1233,8855491099955487432747),(1234,129207314768041),(1235,981883686357368922),(1236,1117005963795832910),(1237,316946805790553200696800821280),(1238,1116994968679555130),(1239,7140022271288023349795986162286624),(1240,8043708236831480209423),(1241,75264598415575460902961320),(1242,123709756670112),(1243,1094501167986753736),(1244,104576031414278396255363101),(1245,102261091418145),(1246,103366643679389),(1247,12550627356),(1248,131953945960560),(1249,102816283836554),(1250,156547004622481810268906287430199360503818),(1251,1080983771161690207),(1252,981897978128883728),(1254,15436898511),(1255,981897980142149678),(1256,981897978934190108),(1257,1044962122311188519),(1260,316946806048744553038756446225),(1261,1026944424931352775),(1262,75264487735108272081461448),(1263,11437526317883374059567),(1264,120409141239968),(1266,85771570913308),(1267,1053962173397418079),(1271,15101198369),(1272,85771570913305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539076,get4 s2539076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc2d8826b1189 0xf7c2e384b50916 0x5dc3e689050a7e 0x3b41c48117138e) (w 0x29405e89c9038e 0x134400b839f110a 0x5415e803509aa 0x3c441861d13ce)) (q (w 0x16c44e9887a802f 0x294240803702ee 0xc8c442839f1202 0x3c44184d11242) (w 0x271c13182670466 0x5c17689c905d6 0xfe0358035002a 0x5c01f80ed1241))) (q (q (w 0x126a007c015001e 0x114c43a836913e2 0x1c842b8837d057a 0xb8c1cd87b105c2) (w 0x1ec43948015006a 0x3c00a80350736 0xb8416c82b4802f 0xd400a8017001e)) (q (w 0x183401b862e807f 0x13cc39485710e42 0xb8c17080a5007e 0xe7c01a800f002a) (w 0x1a200bc017006a 0x277201bc015057a 0xb642f9403f928a 0xb744a284f3007e)))) (q (q (q (w 0x5c007801505c2 0x98c191400f806a 0xc1c180843c802f 0xd41b587d111ee) (w 0xd201fc00f002a 0x21c2034c0150f5a 0xc8c159834f0136 0xb7416c823f0602)) (q (w 0x1a60348015006a 0x1a6a035c03f001e 0x1c641d3803708a6 0x18340d784bb089e) (w 0x1ca4359871d0e42 0xefc07083c501ca 0xb84171806b01ce 0x3c00a8035007e))) (q (q (w 0x4340b18824806f 0x99c47784a103ae 0xa0401982f31202 0x27c1908353052e) (w 0x2f40c183ad0136 0x5447b8117073e 0x233c01a894500d2 0x8fa007c00f006e)) (q (w 0x22444940378e42 0x7cc09780ce807f 0x108c40b800f10b6 0x2722034c00f011a) (w 0x21ec4e880b11032 0x5b426885930f9e 0x273c07a8441138e 0x11242d88883089a))))) (q (q (q (q (w 0x224c4e4406b801e 0x21ec41c80b10112 0x5b407a859300d6 0x11342d889c7139e) (w 0x3c26884490882 0x1ae4428883006a 0x26da07fc39f0069 0x112403580151286)) (q (w 0x17743e94015801e 0xd4c13f851f0cca 0xdac07f80a50136 0xd4a08bc035001e) (w 0x21d404d811700d2 0x2f4220844d0892 0x3c035836b01fe 0x217200ac015006a))) (q (q (w 0x3a01ac9030fd6 0xed2007c0150896 0x2a4321401593e2 0x3c3b340698c46) (w 0x3fe17a85e480d7 0xe5208bc0b50c65 0x3c16580410632 0x18ac058860882b3)) (q (w 0x9c40f341819182 0x3c07a81488307 0x65e0bb86108293 0x1e320d0c8070a9d) (w 0x90434b41b588a2 0x7664a284028397 0x6d20f3c00f12a1 0x3c0f1424782da)))) (q (q (q (w 0x92e00788e483c7 0x1e52135c57f0bc9 0x7ec05481d5023e 0x25f432386270de2) (w 0x194a13fc20d0dee 0x3c10685e5040e 0x3c10685eb0fe6 0x1c043e08606852f)) (q (w 0x17ac14b85370c92 0xec43fd82f50567 0xe8c05280bd0886 0x1e3413f820d06ae) (w 0x3c1be81dd088e 0xdf43e183750f92 0x5dc463427f83ba 0x3c32386f30c0a))) (q (q (w 0x3c10682b2856b 0x68422882f50f1a 0x1e2a159c00f03ba 0x1bfc381860707c2) (w 0x1d9c14b85bb0e0e 0xbd4168c00f041a 0xad415983b10ff6 0xace0ee80a5017a)) (q (w 0x191c31380a90569 0x19243dd8606856b 0x83428682970a92 0xb4216ac877001e) (w 0xad416a878d08a2 0x2124131832305ea 0x7743e182b30746 0xde41ab827f001e)))))) (q (q (q (q (q (w 0xdf43e187b706ea 0x137437b427f83ba 0x1dc0fd81828567 0x137432c87371056) (w 0x1c1a0c1c00f03ba 0x111c0c142b589ba 0x9fc15982b5128e 0x18ca13fc35706fa)) (q (w 0x1e743878737116e 0xb4600785f10bca 0x3c37c86871141 0x26a445f862685ab) (w 0x83416cc3570dd2 0xd5c1684319801e 0x18a434388be85a3 0x1c3a194c00f0df2))) (q (q (w 0xb442f28117822e 0xb463fc83570652 0xec43fd82f50632 0x9fc0ee820d0886) (w 0x1bcc05780668633 0x1b5433486e70c8e 0x3c3fc86e90dd6 0x1c3c4dc864a8653)) (q (w 0x17c43f9879d135e 0x1fe4007820d0bd6 0x91c3d043398652 0x192437c87030592) (w 0x3c19481dd0672 0x19543a2864a848f 0xe4419180770482 0xa5c3f9856905ea)))) (q (q (q (w 0x9c410685eb0be2 0x1be219cc117001e 0xce41a1c649015e 0x91e3fc8329048e) (w 0x1ba437383850c8d 0x1be44c987028653 0x1e7419482970c92 0xbd42f585f10fe6)) (q (w 0xd5c12383b10ff6 0x9fc3fc81dd041a 0xb62123c00f0632 0x45c0094297801e) (w 0x17943ce870f0e66 0x1fe400783570be2 0xe041bf81a105ea 0xb5208bc20d052e))) (q (q (w 0xd5c08b86f91132 0xc6413f87f9041a 0x3c4d74117848e 0x91c05a8626848f) (w 0xd5c37485f10f3a 0xb4400787f9041a 0xbd418c827f041a 0x77408b83b10ff6)) (q (w 0x91e1648930822f 0x6943c187850439 0x8342868549041a 0x11343c68441001e) (w 0x9fe007811703ba 0x9fc14bc441128d 0x1d4c4a4427f822e 0x8840fb84410e22))))) (q (q (q (q (w 0x19c4384820d043a 0x15242ed87dd0e2a 0x11d4224850d0ece 0xdf43fc8117041a) (w 0x4d213fc27f001e 0x11044d741358466 0x1fe41ab85f10f3a 0x45c106800f0716)) (q (w 0x23a4325427f84fe 0x1eda168c00f041a 0x231417a82d10f86 0x2792168c1dd06ae) (w 0x8342f8857b040e 0xbd411b82351092 0x2941d182630646 0x11241688135001e))) (q (q (w 0xb4613f811706ae 0x3d416782a91001 0x1e34357816d02a2 0x17b42cb81dd089a) (w 0x1104388800f041a 0x1ba438a84490e1a 0xaa608b82d106fa 0x192442480ad0c0d)) (q (w 0x1be41ba837d0746 0x29414b82a90dfa 0x119a154c11704fe 0xf84192838d085e) (w 0x19441c382c90ed2 0x196432686450caa 0x16ec2bd82070652 0x8343b385f10b06)))) (q (q (q (w 0x1922103c00f0716 0xe0c1428207015e 0x4d446282f50636 0x10241ab84410892) (w 0xe2c08b827f052e 0x206428f41178552 0xe2c05a8181040f 0x45e13f82a9022e)) (q (w 0x9fe1fa83b10101 0x125425a89450f6e 0x121c1fc87b8852f 0x1254089877101a2) (w 0xb3e1d889a08553 0x45c14b81dd0551 0x157c1fa82ce8553 0x25143b881dd0552))) (q (q (w 0xaa608b8495096a 0x4fc0eb841712c5 0x1dc424a8113059f 0x4d422081d885a3) (w 0x45c16882a885ab 0x1fec0d083b0822f 0x1aac3d186268553 0x201c07f871c85a3)) (q (w 0x69411040ff8dda 0xc66007875685b3 0xca600781a50bbd 0x2b428f803f0be9) (w 0x224c4f8403f8152 0xfc30c85890112 0xd1e16689048673 0x17fa117c211045d))))))) (q (q (q (q (q (q (w 0xb421a7c60f01ea 0x1c3a168c6e91352 0xbd446243698bca 0x12221b4c369070b) (w 0x33c0f643898f22 0x2aa041c0830f22 0x15bc15843b582da 0xf7600782710bca)) (q (w 0xfae36289bb1265 0x21121fcc31b1189 0x3d435c44018392 0x71c47044038e5a) (w 0x44c4854407816a 0xc7e18d831f086a 0xa5c36984dd0bc9 0x1b3436183570f0e))) (q (q (w 0xde41ba82a905ea 0x150c03482208553 0x1b3c1f0816d0802 0x112436580f50882) (w 0x13740e4844d0f1a 0x3c3c386a70da6 0x1dc41ff82ce80d3 0x1edc0348495059f)) (q (w 0x1b04154837d0d92 0xfac3694069822e 0x9aa154c78706ae 0x6d2135c6cd0762) (w 0x23540e086cf11c2 0xd5c32180af0ee2 0x6d600784950d8a 0x9ac0da83310abd)))) (q (q (q (w 0x1e1c3d482a9092a 0x1b0436186c906ae 0x16f20dac11700d2 0xf840b684670802) (w 0x3d422086cf0592 0x136c360844d0f1a 0x45c22486cb0da6 0x1b140da86a7001e)) (q (w 0xb52135c11700d2 0x161c36742a9892a 0xf7c1fd84291376 0x23b43b884b512c6) (w 0xaa42af898307fe 0x125436286c906ae 0x6d4135850f027e 0x1a608b86c100d2))) (q (q (w 0x2940ce80bd0c09 0x83c22387a50002 0x86a0dac00f0d56 0x243c0b6833f0126) (w 0x11440d0800105ea 0x1532049c00f041e 0xcf403a807304de 0xc5424182f5067e)) (q (w 0x100425680f90916 0xec4377868f07c2 0x15243ad87f30126 0x1bcc28685ed0bd6) (w 0x1edc1078253036a 0x1bc4159898f0d56 0x1bb437386f70c8e 0xd5c37586d50cd2))))) (q (q (q (q (w 0x1ce007837506f2 0x1bf439484dd01fd 0x3c0ce860e80eb 0x3e600785ec8127) (w 0x3e407fc7a70379 0x14cc049c09301ea 0x1e9400080a5017a 0x1d8422180750f6e)) (q (w 0x6d60078357088e 0x128c0b5875102bd 0x14cc26e893f0c2e 0x40da826b817a) (w 0x110c03a87b70f4a 0x3c1ab84470ec2 0x1bc44985fe836b 0xf741c883890082))) (q (q (w 0x17942b387f305ea 0x1adc26e84d70bd6 0xec40da86ad0d7a 0x111c3b080010886) (w 0x6d6007807306ae 0x213c308818500a5 0xfc044889302da 0x194c31985a10e66)) (q (w 0x6144d8851a80a7 0xfc0b6884f1126 0x1c0c33786290fca 0x402985e50c92) (w 0x1d844a3800f08a2 0xce416c403f88a2 0x68417a803e80a7 0x1cc1ba837906ae)))) (q (q (q (w 0x14a01fc069036a 0xbd419e857d0a92 0x1ae4138816d0342 0x401f86ad0d6e) (w 0x1a41ab84510ec2 0x251c039837506f2 0x244201fc00f036a 0xbd428684890a5e)) (q (w 0x14e00783570bca 0xe2426180891165 0x2f430841a18906 0x9be15e82cd0746) (w 0xaa617680bd0745 0xf8413780a913b1 0x1cac39986330c22 0x5dc1a3426f8ca6))) (q (q (w 0x1c0c30383e1015a 0x9bc2f286490dfe 0x1c1c029873684df 0x68417a82a904de) (w 0xec44a3853308aa 0x9be1ab80750f6e 0x1a216ac00f1155 0xfc03981b504de)) (q (w 0x202c154815a84df 0x1ad435c83e109ae 0x1d43db826f0d7a 0xfc0da894706ae) (w 0xbd42e14075801e 0x1ae41f081a102b6 0x9c405e820f0d7a 0x203c3b0877f1076)))))) (q (q (q (q (q (w 0xfc1d880750fea 0x1a41ab8073036a 0x160c4d7403f801e 0x1fe448787670e22) (w 0x11440004073801e 0x1ce007835700e6 0xe440378989108d 0x179417a85eb0fe6)) (q (w 0x1c3a03ac00f06ae 0x1cc03a8653015e 0x1c52039c7f90392 0x3c32c873b0c7a) (w 0x238422886948343 0x192438186f9015e 0xd5c0d081c900e6 0x1a41ab82d10ff2))) (q (q (w 0x1ae2039c443007e 0x1abc0578443048e 0x1cc35586bd0c82 0x1ce007803f06ae) (w 0x17b40b289530801 0x1bbc49689991156 0x1fe437486f70d56 0xe142f241a1801e)) (q (w 0x72407a876a836b 0xa8c02185a0848f 0x11cc1f68611022a 0xa74123816502d6) (w 0x1cdc00780010542 0x9be1ab81b50e56 0x194a03ac53300e9 0x9bc03a8315815e)))) (q (q (q (w 0x9be3fc835706d2 0xa8c3f280430ce9 0x11cc1f68607022a 0x2bc123816502d6) (w 0x192438386ff0df2 0x40d0806904de 0xa741508135088e 0x1fe41d882ff0706)) (q (w 0x4560078073007e 0x45435681b50d6d 0x1fe422380010342 0xa8414e8357026a) (w 0x1cc1d882ff0706 0xda208ac00f007e 0x170431941a18ff2 0x1cac39981c90592))) (q (q (w 0x1fe40d081b50e6e 0xc944ce41b5801e 0x87425881fd0656 0x5c40ba85490eb6) (w 0x4c055858b0b0a 0x1c0c37c83e10392 0x6d432487070dfe 0xc540d040ab8ff2)) (q (w 0xd0c3fc835700ea 0xe0c14281350156 0x45416883b105fe 0xd5c034803f00e6) (w 0x1abc31e86b880e7 0x45416880730c82 0x3c01f87f906ae 0x4c0f1858280e7))))) (q (q (q (q (w 0x83c35c407584e2 0x29422385a300ea 0x1fa440787610efe 0xd5c01f80730fea) (w 0x10042a1403f80d2 0x1aac496878300e7 0xe8a03ac6ef07c2 0x100405285bd11ce)) (q (w 0xf840b6892d00ea 0x263c35586f30dde 0x882055c9470dee 0x264407a83e100e6) (w 0x39438c872902da 0x1edc01b80e701c2 0x184a039c37506f2 0x156a08ac72d0a4e))) (q (q (w 0x9cc12481290a2a 0xabc0ae813b01e6 0x104232815f055a 0x4a6007860f059a) (w 0x57a0d0c3e10801 0x4a407a81a10946 0x1d7c2b2880b022a 0x88429f85430a8a)) (q (w 0x251c154853310ea 0x45600782530002 0x3d43c181a10a85 0x1c1c37f87030392) (w 0x102408b8073022a 0x113400080ab128e 0x3c01f84490882 0x6941a385fe80e7)))) (q (q (q (w 0x1edc1f0816d0552 0x1af435986b50d72 0x4055894700e6 0xfc2248441089a) (w 0x2a43174073801e 0xce403940ab8c9e 0xfc226876100d2 0x263c03a86f280e7)) (q (w 0xc944cf40758dee 0x8741c9838703fa 0x3fc00785430b0a 0x3d4123816902ce) (w 0x195439687110392 0x1d414283570e76 0x3d420040ff8ff2 0x1e0c38687530a86))) (q (q (w 0x238208ac1c911c2 0x3fc08a87150a66 0x3fe3fc807506ae 0x1ad435c83e10769) (w 0x1d407f86bd0d5e 0x11341c180010882 0xfc224835707f2 0x3c03981350ff2)) (q (w 0x192c054862a80eb 0x2bc05a861881ff 0x1cc03a80ff81fe 0x1cc226876080e7) (w 0x110c379403f807e 0x1ce00786f7121e 0x3c38a890f0e21 0x1ccc1d985e480eb)))))))) (q (q (q (q (q (q (q (w 0x4560e488e10e06 0x1d408a85b90e75 0x1fe41ab80730886 0x1f842af824d06fa) (w 0x1144000803f040a 0x1ae2039c00f00d2 0x1af435784430f1e 0x114400080730d56)) (q (w 0x3c01f837d0ff2 0x14bc4c0821c80e7 0x14340b481670a7e 0x263c49688ab0ece) (w 0x3c37586690dee 0x1be4029870e80eb 0x40c05c809280a7 0xdf43fc820500fe))) (q (q (w 0x111c00781c90002 0x13044b884728127 0x185c2418489112e 0x23940ac82f5057a) (w 0x1cdc38a82710bca 0x403a80930e0e 0x24408b8357088e 0x8143f0837d0ff2)) (q (w 0x1cc1d88195007e 0x14a03ac00f00d2 0x1fe41ab85330eda 0x1d4168800f0762) (w 0x1cc01f837d06ae 0x1abc18b88a080a7 0xdf43fc835700a6 0x7ba029c00f007e)))) (q (q (q (w 0x81403f81f1117a 0x14e01f806900a6 0x81402980a51379 0x1db2029c03f00d2) (w 0x20c3b04073801e 0x1a401f820500a6 0x14e00788a2807f 0x1254223845103b1)) (q (w 0x1d601f8297026a 0x17841fe8863096d 0x20e22183b10fda 0x1eba049c4950225) (w 0x117c4cb8927080e 0x24c101820112de 0x804101829d0106 0xc7c3dc8383098a))) (q (q (w 0x12540348357128a 0x1d4000803f052e 0x23b44d94075801e 0x1d43cc87708107) (w 0xb3c3db4075807e 0x1d409f83bf092a 0x44c4764103807e 0xfe43dc82010406)) (q (w 0x12540348103026a 0xfc03a813f0892 0x125413f84b480eb 0x106c29a88ec8207) (w 0xffc081813f086e 0x1f842af84950ee2 0xdfc1be82e5040a 0x1a401f80750702))))) (q (q (q (q (w 0x23141fc8308807f 0x244c1bd4069807e 0x40e007839680eb 0xd0208ac00f0725) (w 0x3c19e4117801e 0x4fe00783948253 0xab20acc00f0689 0x3c1574195801e)) (q (w 0x6d600782aa8343 0x22820f1c00f0561 0x3c2e04247801e 0x936007852a8493) (w 0x17aa137c00f0a19 0x3c2f84273801e 0xa1600784d684ff 0x230a14ec00f0ec5))) (q (q (w 0x3c14642a1801e 0xa8e00783ca851b 0x1dba000c00f0001 0x3c3bb42ab801e) (w 0xabe0078922855b 0x231a158c00f1111 0x3c29142cf801e 0xb96007878c85a3)) (q (w 0x104a18ac00f1271 0x3c205431f801e 0x54600781508663 0xcda19ec00f12fd) (w 0x3c4cd4337801e 0xd06007890e867f 0x261a1a1c00f12d5 0x3c0d34345801e)))) (q (q (q (w 0xd1e007868e834f 0x26aa0cec00f0339 0x3c0914369801e 0x19e00780668247) (w 0x12ea007c00f0619 0x44c25c84cb0362 0x10e421d823f093e 0x2054034430d8e4a)) (q (w 0x127c18684c686f3 0xe8c175892e861b 0x1ffc03b851c8703 0x103a1c2c6570da2) (w 0xf3407782c30b3e 0x57c0f1819503fa 0x14942b388570432 0xe442be85790a92))) (q (q (w 0x163c1c281f100de 0x4cc0a2817b0c2a 0x11cc0b2810f0976 0x7040d984c30982) (w 0x195c3c984b504e2 0xdf41cd83fb0e0a 0x134c1ab87b706d6 0x111437a868508ae)) (q (w 0x110c39784410e6a 0xe0405284470d46 0x8d4186417b8e4a 0x5ee392817b10ce) (w 0x219a10cc7d10bcd 0x1e5c10c42c3928a 0x21cc01c4219892a 0xe60bd82c3046a)))))) (q (q (q (q (q (w 0x251425a83fb0f6d 0x5ec01c82c3892a 0x11b446b88a88073 0x2514433839d0472) (w 0xfba0bdc441088a 0xc3623384650286 0x155a03ac36d00e9 0x75a193c327065a)) (q (w 0x47c16841b38366 0x1e7c081432d84e2 0xafc1ad813e870b 0xafe0bb8614827f) (w 0xfba1c2c38503b5 0x10c2ae43878216 0xe4e05a86368713 0x195a1cac0890755))) (q (q (w 0x2c4054861506ee 0x2941c987130c6e 0x113400043938e4a 0xd0e1088342872f) (w 0xd4a1d5c11f0541 0x3ac3ed43b3811a 0x219c3c4839c81d7 0x111422188c506f2)) (q (w 0xed6271893686f3 0xefe27184e10e21 0xdac22582971219 0x251c4a284f3073a) (w 0x13cc1ce89db077e 0x11144a38945077e 0x251c2278498852f 0x1c4c29686ae8797)))) (q (q (q (w 0x1c2436c870d0e1e 0xf2a1eec4e3079b 0xed214bc297088a 0xf2e07380e101ca) (w 0x1b4a1f5c4e30e1d 0x137439e43ed89ba 0xfe6271870c87df 0x1aba1ffc4e10e71)) (q (w 0x13844cb440189c6 0x102e0c786ce880f 0x1cda209c4e30e25 0x137446e441789ba) (w 0x2ec26e86588837 0x21ac4a7442380ee 0x10be27086ce884f 0x1952213c4270e01))) (q (q (w 0x1384381443589c2 0x117e2708634887b 0x11b614b84e30dd1 0x1fb2240c4e30e11) (w 0xfaa068c7f901a2 0x7d422081e9023e 0x20f4c7a9077e 0x39420d4487888e)) (q (w 0x1af220dc0e701c2 0x1374398449189ba 0x2f442483a0892f 0xf5e1eb83b08743) (w 0x126e14b84e10de5 0x128e1be80bf073d 0xaa605e82a9125d 0x6843998041072d))))) (q (q (q (q (w 0x10416844ad8d2e 0x443a811904e2 0x112422881f30e66 0x240c0c28251085e) (w 0x6ec1ff890d1242 0x1ae4076852f038e 0x2254256809b0ad6 0x251c14b84d30c26)) (q (w 0xefc1cf839d057a 0x946270845f087a 0x20b42658203080d 0x10dc203445f928e) (w 0x132c26385f30362 0x127c25c8113128e 0x251c17682e71092 0xb9e1df839d0e42))) (q (q (w 0x94412080ed1219 0x251c14b82e7112a 0x9461df839d09c2 0x75c25081b11139) (w 0x6c64a383bf04a2 0x23bc179827b0b01 0x9444a382970362 0xefc1ce87211092)) (q (w 0x245c1cf41b189c2 0x33441241d7877e 0x43c08683ad0066 0x99c47789a50b02) (w 0xa5401b809f04c6 0x12541cf829703ae 0xefc1ce89470226 0xde0d884e104a2)))) (q (q (q (w 0x12e4089845f0cf5 0x1df424f889d114e 0xefc4a38297006e 0x1dc01a403784a2) (w 0x1ae440d842f03f6 0x12f426181c10136 0x248413283a3096a 0x10d401f83ff121a)) (q (w 0xdac1ba837d087a 0x138439080370f6e 0xd614b8947077e 0xe0c0c183350f25) (w 0xde199803506ae 0xf34066c1c11159 0x115c01b839d0ff2 0x138c2698001006a))) (q (q (w 0x8d4119889709ba 0xccc14b88c51242 0x6f42ba8116806f 0x71c07a827106ae) (w 0x188c36686cb10ce 0x8d401b87a90d4e 0xa5c2208443118a 0x1f0c2698001006a)) (q (w 0xe9c07a8598806f 0x10041f583f9038e 0x43627184d30c56 0x12d4089c4c31035) (w 0x9ac2484117915a 0x1e94433809b022e 0x90411a8237021a 0xa5c19188c5112e))))))) (q (q (q (q (q (q (w 0x134c223800108ea 0x45e01a84430882 0x6c61be80bb073d 0xde01a8447006e) (w 0x7ac08f844107d5 0x63c48185290a6e 0x1ea43158401038e 0x11d417a8117006e)) (q (w 0x134c01a84470002 0x225c25a403789c6 0xfb2128c8d503af 0x106c1c08423022e) (w 0xbf208bc0350ff2 0x1e4c3e488670966 0x98e24f84a1128a 0x23ec22089130219))) (q (q (w 0x11d426984470002 0x94413183230482 0xdc08b810d852e 0xde19982f5006a) (w 0x104c24a83990905 0xfc43341178072 0x106c1f7829711c6 0xccc01b81170ff2)) (q (w 0xe72131c03505ea 0xfbc131803f08d6 0xccc01b81170ff2 0xde17a8035052e) (w 0xd341ce8295071d 0xa5c3fc82b506d6 0x4341b5817a84c7 0xbd401b82630072)))) (q (q (q (w 0x13e40f4417b806a 0x47c10c84cd0826 0xfac1fc82390872 0xa5c22084431152) (w 0xd44037834d04da 0x20d422380010f52 0x7041ee421989a6 0x110422384bd0002)) (q (w 0x129422b84d30886 0x1f641fd82658fee 0x99e3d483cb0432 0x9ae4438963097d) (w 0x98c0bd82670f55 0x9ee01a82f5006e 0x1f5a14ac033105d 0x2341aa82950882))) (q (q (w 0x1fdc14b826b04f6 0xf2c10c87d907f6 0xdc131817b0f56 0xfec10b803505ea) (w 0xf2c3d582190fb2 0xbd401b826302f6 0x99c01a4037806a 0x5ee1aa808d0ff2)) (q (w 0xa5213dc4410069 0xf2c3ec83fb0fee 0x99c3fc82190692 0xf2c3ec83fb04d6) (w 0x8641b8827b0502 0x5ec14b80350ff2 0x8643ec83fb042e 0x5ee1e587f9006a))))) (q (q (q (q (w 0xfe424583a710c9 0xfac2148443096a 0x9b43fc87f70826 0x12d43fc42198866) (w 0x10042e5800084cf 0x110c3d4844707f2 0x99c24584c10766 0x134c3fb84130432)) (q (w 0x10cc1f584290ff2 0x8641fd88128433 0x1fe401b80350872 0x271210cc17b0796) (w 0xf4420a805d004a 0x1dd442b81e903ca 0x8942e885cd09ee 0x42a58479023e))) (q (q (w 0x111c1d381330f52 0xfac1da81f50406 0x216426684130916 0xc141fc89150882) (w 0xff41f985e90fb2 0x1fe426983df07f6 0x1fe202ec4810796 0x86402e87a904ca)) (q (w 0x7a601a803702f6 0x11042238553028d 0x1fdc26383b3052a 0xdc0bd805d04d6) (w 0x2343fc8219006a 0x44c25e426583d2 0x23413287f7096a 0x5ec10c805d03d2)))) (q (q (q (w 0x1763fc8037006a 0x131c089c49f0611 0x5ee3fc805d11b2 0x5ec18d803f0611) (w 0x1dc20bdc05d052e 0x1e2068c7f901a2 0x1d243a38159048a 0x165c2bd85d5079e)) (q (w 0x21942d585af0926 0x34420983a7081e 0xc6c0cd882d0f52 0xed41fc83b10616) (w 0xfec1fe83f3047e 0x12941e5803507be 0x3461f582710ff2 0x9c41d3887f10c9))) (q (q (w 0x66e3fc87f70826 0x3440cd844307f1 0x10ec21c843307d6 0xdc01a817b0852) (w 0xd2068c05d0f56 0x43408b417b8886 0xd402e87f901a2 0xfec23885ee80bb)) (q (w 0x85c43340d18786 0x17401a83c301a2 0xd402e80d11256 0x12d41e2886681a3) (w 0xc2408641179256 0xdac01a803908ea 0x17408b892b00ba 0x12cc3c9410d806a)))))) (q (q (q (q (q (w 0xfec1e088ea822f 0x174068810d022e 0x26c0f940d1806a 0x16b423f8119030a) (w 0x125c0c183a707da 0xe040d88443088e 0x203401a805d0836 0x105c13881290aee)) (q (w 0x11041ab803701a2 0x43606882b5006a 0x4341ce846b098d 0x246a086c03500ba) (w 0xd5c1ce886705d6 0x105c13883a7053a 0x122c2218441092e 0xd414b82b5021a))) (q (q (w 0x34420d805d006e 0xdac4788262806f 0x34420d80370666 0x219a01bc05d006a) (w 0x17401a841b05fe 0xec4068803707de 0xdac01f410d82f6 0x17414b810d022f)) (q (w 0x436068803707de 0x10cc471811710cd 0xa5c01b83ef021a 0x17401a80d10836) (w 0xde10b8472806b 0x219a02ec43b06c5 0x11b437684c7093e 0xd424d82970566)))) (q (q (q (w 0xe74433849f0faa 0x11b414b86ed0566 0x126a068c0350936 0x1652086c035088e) (w 0x14b449386c1028a 0x12d40e0810f0942 0x1aac08680010f26 0x137436a86eb09a6)) (q (w 0xfec1cd803709c2 0x34422086f10f6e 0xe04159803908ea 0x1bbc24d86ed08da) (w 0x126c2218297006a 0x1ac48f4035806a 0x192a068c0350073 0x43601a86c50bc6))) (q (q (w 0xd408bc06b1039 0x8720a2c1f50253 0x1d84000417b806a 0x66e058819c8307) (w 0xf441ef87c70979 0x1bbc2238693125a 0xd407c85970f4e 0x1114355820f0886)) (q (w 0x20624a808083d3 0x20437a83a703d1 0x111437784090762 0x110437840818886) (w 0xa12040c4450102 0x202c25441e99016 0x9ca10bc2850072 0x6cc25e4219914a))))) (q (q (q (q (w 0x215c14241b3896a 0x40e1648102847f 0x98e07184a1103d 0x2572132c10909fd) (w 0x15a413f4267836e 0x7bc2fd81ec84d7 0xa06174847284f7 0xa5616382c10aad)) (q (w 0x7ec14bc0350631 0xdac1a9429d815a 0x33617a80cc8567 0x105215ac1650071) (w 0x724369423f847e 0xe5409788fc8583 0xa860c782a0858f 0x89c115840f0dbd))) (q (q (w 0x8bc2df849c85cf 0x926164824885d7 0x13ca176c8050e19 0x3ec32942f38932) (w 0xbf60fa831881f7 0xc2217fc35d0495 0xcd625c8305863a 0xb5e16b88cd0e21)) (q (w 0xe1a1a4c16d0071 0x38c2ca425d84ba 0x1ccc1408610869b 0x268a140c16d02d6) (w 0xf4c2d0436382da 0xe3e11c886c86e3 0x21f2117c4e1045d 0x84c3c0439586fa)))) (q (q (q (w 0x40e26f81028737 0x139a1d6c20d0bc5 0x13740b943b58422 0x4e63f0813882e7) (w 0xcb219fc20d067d 0x83414e432d841a 0x9961dc8264853b 0x25d2175c4e305d5)) (q (w 0x138c09143bf8422 0xa060b282808247 0x3a033c0af00cd 0xd410f400f89ba) (w 0xd1e26c8346843f 0xda20a4c2130291 0x1c74140436989be 0x44e24a81128503))) (q (q (w 0x2033c4e300cd 0xee41e843cb88a6 0xf7611a88f8879b 0xd7e1b0835f0aa9) (w 0xf0c392803f098d 0x10430943eb878a 0xfbe0bb821687db 0x1cea160c2c10d4d)) (q (w 0x1cea1f9c6b90392 0xfe637b871506d2 0x53e4ab814f11b1 0x262c32580ad0c11) (w 0xff616486ce815b 0x41a1ffc8750631 0x210439b410784b6 0x9c40ca425b8d6e))))))))) (q (q (q (q (q (q (q (q (w 0x101e1fa87b68803 0x1fc2209c11f066d 0x341e74417859a 0x106e43c803e801b) (w 0xcde03b81fb066d 0xa1e143828f081d 0x12e2211c37f12bd 0x2bc315442f9342)) (q (w 0xe9c36544338c32 0x20cc35b44358d9a 0x10e608f839a886f 0x237c01182450a99) (w 0xa1c12a82fb05ee 0x17941d3839103c6 0x215c2b382710802 0x95613f857b050a))) (q (q (w 0xa1e17182e110ed 0x9da0f4c1e908cd 0xeec14581430ac6 0xb8e43a803884ef) (w 0x54a21ec1770539 0x54e110821d02ca 0x5b410882170629 0x1fec01d81ae842f)) (q (w 0xb5a01dc30706a2 0x1210ec2bd073a 0x2312002c51f0166 0xa4c2424017802e) (w 0x252a059c957092a 0x241c0ca4293817a 0x105c18c840d014a 0x159c40582cd02ee)))) (q (q (q (w 0x14cc08b445f850a 0x117c30b894b014a 0x1cec22986f7128e 0x1cdc10686bd088e) (w 0x20ac36981e100de 0x2fe05f82be83c3 0x9bc15fc20f0d75 0x5b415886ba88bf)) (q (w 0x1aec0e3883688d7 0x14bc15f84430e5e 0x18dc351803508be 0x11b4235873888db) (w 0x1ce2235c6370d46 0x155a236c349088a 0x91c1558359058a 0x9fc3ce813f064e))) (q (q (w 0x5a40e88038858b 0x754197838483a3 0xd40ce4327816a 0xe160e386ba833b) (w 0xafc22083490e71 0xe141c980350d46 0xe1431b44718c6e 0x1bc1c480a288f3)) (q (w 0x2f44b083570722 0x76c1a486150e72 0x117c2a4839308f2 0x1a8c39a827f0af6) (w 0x1c4c15f803508e2 0xafc236438988d6 0xe1435180350726 0x18dc38283890dea))))) (q (q (q (q (w 0x27841b687fe870b 0x1ce40fa80bd12c2 0x76c1a481170c2a 0xe4c15f838508f2) (w 0x117c2a4846b0e26 0x11341c2c6a3006a 0x107620e84cc8713 0x23fa22fc4470e71)) (q (w 0xe142ae812d0112 0x11b6223838488d7 0x9fa089c113112d 0x2fc1bb4471806a) (w 0x11ac3ff40bf8e4a 0xe40bb8615017e 0xbfa05fc4e1057e 0x114c37a42ff815e))) (q (q (w 0x1bd40e5890c86ef 0xe1422884530932 0x18dc197873d0666 0xa142b383890e6a) (w 0xe4c01a82bf0556 0x22c2ae41cb88ae 0xcce3a2826d06a6 0xd5c14285670482)) (q (w 0xe4c01a82bf0496 0xe3223cc1cb0e0a 0x10ac14682890792 0x1940c68062851b) (w 0x157400d84e500e2 0x13a43ef83650d76 0x1b8c3428257048a 0x1b4437a83130e46)))) (q (q (q (w 0xc8c17a833308d6 0xd5c155826f08f2 0x114c37a828d094a 0x72c38284510e5e) (w 0xe4c1258735070a 0x16ec142856710ae 0x6e15f803500d6 0xaac39e832f0c6d)) (q (w 0x6c1c98035057e 0x11b439c401b8712 0xb241bb401b8036 0x6c1c284470e72) (w 0x18e22883848037 0x159c032c0350509 0x2fc08b40718d2e 0x10a44778138817f))) (q (q (w 0xc6423281c103ea 0x16ec15e83930072 0xe615f803500d6 0x5dc30a84991091) (w 0x6c38987250072 0x2fa01cc45700c6 0xe439e863703aa 0xd400d87130726)) (q (w 0xe61c2845f057e 0x1c4c1c982bf017d 0x18da031c0350036 0xdac48c40bf83aa) (w 0x25c1ce84bd0f6e 0x18c0e080bf0e7a 0xe400d87130e4a 0x11fa00dc38508be)))))) (q (q (q (q (q (w 0x13942a8818b05f2 0x10c42cf85b30b6a 0x504084845b0073 0xcc412c80210016) (w 0x9bc29288c902c2 0x9cc41482850eea 0x861d3823f0516 0xe744338303002d)) (q (w 0x9ac34b401790e6 0xdac222803e80c7 0x5e3178443002e 0x17d401a804104a9) (w 0x18b4312861b0552 0x111c30f853b0c5e 0x18a41ab86310036 0x1d2c22086330c4e))) (q (q (w 0x219c1b580170f6e 0x21cc1ee40978c5e 0x231205fc09706ea 0x25c1ba8873046a) (w 0x103c09d8038822f 0x9141b0801f02e6 0x152440688570486 0xa1403185e504c2)) (q (w 0xe9c11f826f01f2 0x111c29d403984e2 0xd7c2ea83e28273 0x179401c880d0486) (w 0xbd409c80f900c6 0x110431983a7022e 0x186401a80bf0c52 0xaf417885f50362)))) (q (q (q (w 0xdd4439839d0c4e 0x186c31880970616 0x29422b862d0c4a 0x5c00d862f0702) (w 0x83c31040178886 0xa4c044851e8073 0xce417e88b2812f 0xd4025808908c2)) (q (w 0x25c2fa81770a3e 0x25e01c80170c6a 0x18c205fc36b0765 0x18ca08bc62102a2) (w 0x105c20681398892 0x15a42dd815d032a 0x9bc13f806b0a4a 0x13431382cd022e))) (q (q (w 0xd401c80a3007a 0x18d404b861f02da 0x22444985f5002e 0x1ecc18c41178a3e) (w 0x18d40b68039006a 0x2fc314413b802e 0xb3402082d104e2 0x2fe01c80170c6a)) (q (w 0x113c31880f50661 0x4bc31980bf0c4e 0x188409d81190066 0x224c2fa8117014a) (w 0x187c0b6851f0112 0xe400b8635012e 0xa742fa4097806a 0x5b40d882a90c32))))) (q (q (q (q (w 0x188c00b86350c5e 0x10f430c40bf812e 0x414984610bea 0xe400b8635017e) (w 0x1fda05fc0970c46 0x173a08bc0ed080e 0x4be227803f06ce 0x114c01f809b073d)) (q (w 0xa7415485f48277 0x4ec30f816d0c5e 0x18640fd83450036 0x2fc037808b00fa) (w 0x25c31180350c42 0x21205fc0170c6a 0x1efc30c81d300ea 0x18bc43c8285053a))) (q (q (w 0x54431885f50072 0xcb409c4039806a 0x54431880390c52 0x187c43a82cd0c42) (w 0x12c01485f50c4e 0xf40168043009a 0xd400b8635017e 0x5e28f80970c46)) (q (w 0x1aa014c0350651 0x6bc01f402d806a 0x217a01cc4530022 0x81c219406b8852) (w 0x214400d40758302 0xa8447a8218810b 0x237c4d34097831e 0x122400d40bf924e)))) (q (q (q (w 0x4ee4a1801a8273 0x6c3f683d7096d 0xfc4a088148317 0x72e01f88d8831b) (w 0x9320e9c4850035 0x7cc0c286bd034a 0x75635e820f006a 0x9142a8876500c5)) (q (w 0x8fc09284190a2e 0xd407c859704e2 0x49601a81e880c7 0x24b20f4c8d10e65) (w 0x1bca122c34f0082 0xc1c00d426187da 0x9fe1d7801a84d7 0x88a110c0350441))) (q (q (w 0xd410d4223806a 0x66623a81988437 0x452142c4750611 0x125400d4115806a) (w 0xa7601a84ae851b 0x1192150c0350961 0xd423142bf806a 0xb4601a8466859b)) (q (w 0x6a17cc0350f35 0xd412342fd90f2 0x93601a824c848f 0x6a181c8d90035) (w 0xe3c00d430791c6 0xc2e23a890c8613 0x3e2137c03504dd 0xd413940f9806a))))))) (q (q (q (q (q (q (w 0xc66345801a84e7 0x6a194c4751225 0x11d4490432d8e7e 0xd7e23a874a8667) (w 0x7320f3c03503cd 0x215400d41cd806a 0xaae01a82aa86c3 0xab21b2c47510a5)) (q (w 0xd415742ad806a 0xd9e3f6801a855f 0x6a167c035059d 0xd412541af835e) (w 0xdd623a84aa8497 0x18e21bbc8310035 0x12dc00d438588ea 0xe3e3fd801a8713))) (q (q (w 0x6a017c02f0035 0x250400d439387b2 0xc7e01a831e875f 0x6a1e4c9570035) (w 0xd44b243d78ee2 0xcc601a833087b3 0x76a1eec03512f1 0xd40a841db806a)) (q (w 0xcf601a833c82a3 0x69a1a2c0350689 0xfc00d41a7806a 0x52601a8148807f) (w 0x6a16cc03505b1 0xd402943ed8ef6 0x4fe01a813e80a7 0x6a186c0350619)))) (q (q (q (w 0xb0c00d44078fee 0x66e01a819a8587 0xefa1d6c0350759 0xd411f43bf806a) (w 0xb1e23a82c6847f 0x23fa19ac4750669 0xd410c440d88ea 0x105e3f1801a8433)) (q (w 0xd32182c4750609 0x53c00d434d88ea 0x1ce01a8072829f 0x6a041c0830035) (w 0xd41ff44198836 0xcde01a833687ff 0x19fa1f7c03507dd 0xd41d5441b806a))) (q (q (w 0x24e049801a8757 0xad212dc03504b5 0x2cc00d42b5806a 0x108e211801a8167) (w 0x104a0e8c03503a1 0xd41934413806a 0xd2601a8348864f 0x952171c03505c5)) (q (w 0xd410b4255806a 0xb1601a82c4842f 0x54a076c0ed0035 0x10bc00d4153806a) (w 0xee01d801a885f 0x8217fc03505fd 0x4bc00d4021806a 0x45e08b801a825f))))) (q (q (q (q (w 0x25a01cc0390035 0x63400d4035806a 0x6e0e5801a812f 0x4a20c6c7850d9d) (w 0x144c41e81c70152 0x7d406b89bf0a3e 0x7b404480db01b2 0x72e04488030f22)) (q (w 0x270a0f6c26b0fad 0x4a2218c1cb0f22 0x130c01c4433838e 0x7c41b2826b106a) (w 0xe60e58431025a 0x88a21ec165052d 0x56c0bb85c50a92 0x92435782930fce))) (q (q (w 0x20ec31086b907c2 0x69409485a3041e 0xc0b183d703aa 0x294229845107d6) (w 0xe421283650a22 0x80c025844703ea 0x72c218812d03e2 0xe60d280d08007)) (q (w 0x12e03283a71299 0x62443581a90431 0xb32096c26f09ee 0x1a9a0adc2bf04ba) (w 0x58e36686cb09d6 0x24dc03ac0b500e9 0x72e2e989548353 0x1b3c36283690d81)))) (q (q (q (w 0x88e0c783aa83ab 0x1ae2124c0030ec1 0x2a4320425d86d2 0x128c35742938c42) (w 0xa4e1498621016a 0x17fc05b81b10d5d 0x29c31040b78526 0xa4c2ff80b70c82)) (q (w 0xdb4199803e814f 0x1acc1cf837b05ba 0x22ea05bc0bb0746 0x90418542938176) (w 0x286050839e8617 0x7921b2c36d007d 0x23c3c841e183c2 0x130c1c7807b03e2))) (q (q (w 0x4ec0d7808508e6 0x1f641cc826b075e 0x10ec07280dd01c6 0x9a41cc83608277) (w 0x7040a9413b8276 0x11cc03d814d097a 0x374071824b057a 0x9bc2a483fb01ca)) (q (w 0x11cc4bd82b480f7 0x5420a6c3fb0876 0x5940bc81830082 0x60c0e081da82a7) (w 0xba43048447097a 0xfec1b7807b029a 0x3941ab836b0fb2 0x83c13785490876)))))) (q (q (q (q (q (w 0x49e177812680f7 0xfec09380ad00f5 0xdac21d80e50fb2 0xbd423b407b86e6) (w 0x63c1a2847d00de 0xfec223818302c6 0x165c24580e507be 0x110410780f9101a)) (q (w 0x13340fa88a70886 0x4ec03d82690876 0xbe418f828082f3 0x5ac14b41af831e) (w 0x2b40c181af0c02 0x11cc17487c9088e 0x1104137854902f2 0x229c0fa814b093e))) (q (q (w 0x1ec266805d04d2 0x4ec107843b01ca 0x2bc1c086c480f7 0x190c1608129014a) (w 0x20ac4ef872a815b 0x2b40c781e5063e 0x60c137852f09ee 0x83c07284470882)) (q (w 0xdd4104820303ea 0x1ee221813b00f6 0x2b607182030709 0x3941c0820901fd) (w 0x111401f413b814a 0x10ec1ba814b899a 0x1b1209dc07b0276 0x109a0bcc643015e)))) (q (q (q (w 0x63c1a28441063e 0x9bc27b81790036 0x10ec22284470306 0x8240fa820f00f6) (w 0xe020bcc13b0406 0x3940bc81af814a 0x133409a806882f3 0x1ec0bc84450886)) (q (w 0xfec09340698876 0x49c2af805c824f 0x11ca093c43b01ca 0x7c61fd83770666) (w 0x7c40a983290e19 0x182402e855f0102 0x394034812700ea 0x4ec21d817906ee))) (q (q (w 0x1a607281af00f6 0x82421d837d0999 0x3940a6855e824f 0x4ee02e820f00d2) (w 0x1be4387830b00e1 0x10ec1bb84410496 0x2041bf83570412 0x1a403d813b057a)) (q (w 0x17602e8127041e 0x20636984390e61 0x17602e820906e9 0x174093c07b0295) (w 0x93202ec43b0412 0x7ec4ac413b841e 0x194c3668077075a 0x7ec1a2414b8e02))))) (q (q (q (q (w 0x16941338954829b 0x71428484ef0ba6 0x55c12a41538386 0x111c360818311be) (w 0x7d42668357088a 0x1b0c0a980d10252 0x1b1c35f86630d9a 0x1a421d813308ae)) (q (w 0x215c07c880d0b2e 0x5e603d820f00ca 0x3d40d7c16912d1 0x111c0c180f5079a) (w 0x165c099845701a2 0xf320f8c20f01f2 0x61c0f88153036e 0x1324245847b0192))) (q (q (w 0x4cc22b81790406 0x20342cb80690876 0x1bc2064c20f01f2 0x44c1404179888a) (w 0xa9c1a681190662 0x127c0c180f502f2 0x10d410184c9088e 0x83c21d80c9074e)) (q (w 0x32603d8441094a 0xdd405682c10289 0x44c23940ad8876 0x674307844505d2) (w 0x132424f80e5056a 0x18c2089c2030876 0x60c0898145838e 0x2b406486cb088e)))) (q (q (q (w 0x2b603d820f00d2 0x3264c2814d0ca1 0x1bec22080df02a5 0x7940e48077018e) (w 0x115c0fd83ad10ba 0x15240c780690266 0x20342cb826f09ee 0x2b4064820f01f2)) (q (w 0x194a06fc07b00ba 0x110407d4113874e 0x3ee21d84c90916 0x11040e4811302a5) (w 0x193407d81f50252 0x203406480df0c76 0x2b40c780f90b2e 0x174034813308ae))) (q (q (w 0x432056c07b041e 0x72409440c98fba 0x3ee03b870681bf 0x1962056c4430159) (w 0xe6421740fb81f6 0x3ea089c28d021b 0x1a403d811301be 0x774056820f00ba)) (q (w 0x104c2e4812881bf 0x1a422381830882 0x43206fc0df041e 0x2b406f828d03ba) (w 0xe0c21e892881bf 0x83c09a8319080a 0x9a4160812881f7 0x374221839901f6)))))))) (q (q (q (q (q (q (w 0x83c02e806900f6 0x44a02ec0df015a 0x10ec02e83770406 0x7041eb405d815a) (w 0x11cc222809680f7 0x10ec18380e50f92 0xa5a04bc0ad00ba 0x25c0b2820f00d2)) (q (w 0x10ec18380e510ce 0x49a02ec0ad00ba 0x2b421d805d03ea 0xd8404787d280bb) (w 0x1f4c017803a80d3 0xc43e9403b80d2 0x1a613583ed06a2 0xec135824f1399))) (q (q (w 0x106404587d2812f 0x25c1ed83b1083e 0xee01d8069065a 0x29c355825d0d5d) (w 0x25e40680f880d3 0x5ea056c1f90751 0x152410d40dd8392 0x22c33240df84de)) (q (w 0x39c070883c81f7 0xbc449d410d81ca 0x39c0b2816b08e6 0xf0c1e080e501c2) (w 0x121c089c16d0e42 0x20244c84127821a 0x38407381338382 0x14bc481813581ca)))) (q (q (q (w 0x1b2408686b304de 0x24ec4498676829b 0x18bc19c80b100fe 0xc000811305aa) (w 0x8f411d8237029a 0x43407280e701c2 0x44e4a287290d66 0x44c40c8791082d)) (q (w 0x49c0bb87208227 0x183431780b101a2 0x44e09a810d0226 0x4d409481f50fc1) (w 0x2ae08980ab021a 0xdcc13985a9017d 0x1f4449e820b074e 0x39c22184450fc2))) (q (q (w 0x47c08680e501c2 0x43400084410e3a 0xfaa05fc44703ba 0x1f841058373088a) (w 0x39c0ee80bf098e 0x2fe1e180e5078a 0xf0414b888b0495 0xd5c0fa810d0786)) (q (w 0x81432780af0fa2 0x1c2c05f86c90fc2 0x3840d440af8156 0x2fe05580e501ce) (w 0x37a089c3570025 0x384000816d0266 0x1c8408680e501ce 0x3863f081f5015e))))) (q (q (q (q (w 0x1bb416480bf0495 0x1f441ab80e108a6 0x1c84055870b021a 0x5243e940ab815e) (w 0x2be027804d007a 0x47c057844f1279 0x7cc28c844b0b42 0x33c06c80db01ae)) (q (w 0x13e026804f0f22 0x11602282db0575 0x112057c3490d9d 0x38c0cc40458156) (w 0x2fe20681470262 0xe9c07c818f09f5 0x3862d085590cca 0xc0427980510575))) (q (q (w 0x1b427940518156 0x76401c406d8156 0x29415385a3089e 0xc7417082dd00da) (w 0x114c00084f3050e 0x1b605582a70b46 0x2f405281a505c5 0xf5a072c2a70b46)) (q (w 0x3941b3809309e2 0x1441d88285088a 0x27c22784530636 0x1b419083a3073a) (w 0x3d424640518896 0x114c3e985590002 0x168c2c0844f0a3e 0xcd41eb406d854e)))) (q (q (q (w 0x6f4049c1c1034a 0x100c16f8630813f 0xd2204fc09f01ea 0x1e9c04f86b90126) (w 0xf2c016853f01f2 0x9f422782a70b46 0x342036c44500da 0x38417e4093838e)) (q (w 0xbd415385a30fa6 0x5bc21c409f889e 0x182438686c50e22 0x92c29286af0e1e) (w 0x1b404f40e184de 0x2fc135409f8896 0x27e229844b013e 0x2641ea80210821))) (q (q (w 0x1c2438782ed0e1a 0x165c2d486710db2 0x3e413981190496 0x9ac15d840d057a) (w 0xd4c1ab80510642 0x168c22980010896 0x2fe036844f054e 0xaec02282bd01c1)) (q (w 0x14415385a30642 0x2fc18d835700da 0x113c2228001013e 0xa9c2d1844b08a6) (w 0x116027806d06a6 0x3ec2d082230109 0x403787910fa6 0x22c22982a70b46)))))) (q (q (q (q (q (w 0x113c22583b1011a 0x1ec2c64045808a 0x1d6c3d38539037a 0x74c28f848b01f2) (w 0x34c339855901ea 0x402887910fa6 0x113c15385a308a6 0x6140c587dc809f)) (q (w 0x2640de81bf0382 0x3e43d380010d5e 0x10a44468342810b 0x16ec000816d057e) (w 0xaf41258357005a 0x3b43ac82a70b46 0x21412582ab06ae 0xaec15e82a70b46))) (q (q (w 0x113c02684450896 0x144036832108a6 0x112c4804001809e 0xc6c11c8305088a) (w 0x60228001050a 0x19cc00280d700a9 0xc414182330536 0x29402882b90146)) (q (w 0x2018c44b0002 0xa9c3e28049000a 0xc8415d804d00a2 0x28a018c031000b) (w 0xc400282b90696 0x3fa002c001014a 0x6a2018c00100a2 0x11606c80d701b6)))) (q (q (q (w 0xadc051803100fa 0x14400080a5000a 0x9bc12285d88003 0x2ac3db40058662) (w 0x12605587d88063 0x219a026c0ab1091 0x2ac1bd404f8156 0x15605582e880a3)) (q (w 0xe82036c0ab0551 0x2ac1bc407d8156 0x27e05582f2810b 0x45a041c0ab0105) (w 0x2ac09740bf8156 0x28605580a081a7 0x8fa055c1f50685 0x8ac11382e5023e))) (q (q (w 0x93a06bc6bf041a 0x8ac42640d98002 0x19204bc0970452 0x36e07a83d50eea) (w 0x36a070c22b044a 0x1b7422386910426 0x36e11582250886 0x3961158225104d)) (q (w 0x7d428481c501bd 0x12941f184c90ba6 0x5b411686670db6 0x11fc0c382af0916) (w 0x36c37080f9101a 0x39e114822b0426 0x1b940e4809501bd 0x4dc13c409581ce))))) (q (q (q (w 0x191405482de81bf 0xf436c84f50c4a 0x14942b4815f0e8a 0x3942ce859b0a92) (w 0x112c36e86d501ea 0x84c11382250892 0x36c370869102da 0x38610980e081cf)) (q (w 0x180c36c80bd1369 0xd5c1ee40fb857a 0xc2405e807d0f7a 0x1d1402086d90c06) (w 0x1b54032856703c6 0x89407086dd089e 0x36c3708213044e 0x614214809480fb))) (q (w 0x203442b847f081e 0x3e403281190236 0x39c36f807d047e 0x84c114822b044e) (w 0x36c370869102da 0xfb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1728719),(1,1532079),(2,69520835334951980304293930),(3,24846642993039092099235815724867576661325478240270),(6,7261360160768999016160686343028808),(7,8117112376369787371552),(8,1859759),(9,12987016787981905813536),(10,10470162465),(11,1843224),(12,1908873),(13,1121526064218751090),(16,1282441229808002139230268479771888431241936930),(20,136343603085344),(22,3383358),(23,120407999996018),(24,15101305032),(26,544759810254353795049513738282),(27,9187564043775734579376),(28,136343602987040),(29,14697775158),(31,121510666289266),(34,15033516065),(36,14832853192),(37,4243237584543737692202),(38,123709286916241),(39,132506252443860),(40,123709890822301),(41,414381199000584218),(42,132505379938449),(44,14698496157),(46,16174653495),(48,111838108835827811588194388),(49,655985174376424807583278212126523752513143075622105530378),(50,3473470),(51,279804675603064522010156875805),(52,8855446074952719515702),(53,109416530913750071848165423),(54,1843345),(56,3948013103325702045758),(57,74962256181057245143351328),(58,15033180193),(60,122407096840672632358789126),(61,16711041081),(62,102816014688311),(64,6125901788082387373775800200724527),(65,1121495274805854322),(66,136905372737736),(67,120409073991837),(73,279253416688222233),(75,517950794948370487),(76,1035951066040360999),(79,9187559539076864024783),(80,123708950970525),(83,442401),(85,103911432511520),(86,4125801216374089959042716460785138797541392418),(87,72542411644928236928229408),(89,1121520566794666098),(91,15100780598),(95,136904701649010),(97,1130531),(100,792356586808438583265191247904),(102,136902687219769),(103,1400970),(104,34088618950688),(105,1040455223813439602),(106,14905419600110310195234),(107,102266259202115),(108,1892559),(109,16173785143),(110,11806461176817912307744),(111,2150183024433192946639856491315210),(114,1612345295944212527),(116,194621209362531),(117,788223402808057895),(118,16711909490),(124,3440702),(125,986341100388638736),(126,12483723443),(127,15033663521),(129,12987016787981637378080),(130,113812004118673),(131,25942769225122153660669548427196984680334556897306),(137,12987503185538090393632),(138,1585320401323098144),(144,2170465435547780508135207559380998),(145,36574175444400737421295648),(146,508963937866727472),(148,34088887451680),(150,34760565286481620881547311),(152,1053937981860438154),(156,124258908258418),(157,3758546994),(159,12986944727088460570656),(162,126450682765367),(163,8633918497494601515146),(164,463901001343385614),(165,4746623645332425819207001845456928),(167,136903963025522),(168,463901001410535438),(169,4126125166018348756271647798104106132606124066),(172,1558295504352788506),(173,61146921975065661993044060364001869858),(177,886435798775119739300476305455),(185,11806461176816637050897),(191,833263249520951440),(192,15033565217),(193,1425454),(198,1080966175620202557),(202,1504246261309063182),(203,1053921485226065969),(204,12081062003),(205,30789479899153),(206,30789479956497),(208,1504246261309030414),(210,2031673),(211,20106885910747251276235142890544152608),(215,3991996744684384869592982791661288652735299618),(216,1843357),(217,16712007848),(218,1504246261309063238),(229,120906233092572646318964786),(230,1441184319908610073),(232,279249018171949081),(234,594278926303777227467062198304),(235,1121530463070601422),(236,1121530463741853896),(237,1441182670238515217),(240,6369290704535133238451958136061979),(241,1504245711217672206),(243,3383355),(244,9150666053128802877545),(245,1414162721943142426),(246,8634062628074497851506),(255,247606446115881701997610811420),(259,10537279512),(267,4464621025927287398432),(268,522480784197009458),(270,1080984870673580113),(271,1441185969645944864),(272,1441185969377509408),(273,4243233054552609906714),(279,1441214007192444960),(280,14794739153262386675778),(287,481939041164967978),(291,436899747295903776),(292,1531967),(293,436899746759032864),(294,34088619008050),(296,1121530463808798926),(301,96723216208131484996206624),(304,8855364976076176875535),(305,1121528264315601077),(306,277330306866150144393750085666),(309,14698569842),(311,3539006),(313,3407934),(315,2211005499581924213504224828604426),(317,8633923006042299809964),(319,129208120270962),(324,1630361895557636173),(326,16712114290),(328,66526963769398),(329,15101288605),(330,123314603015258981840576578),(331,34088887386144),(332,130306826453197),(334,1693419988130136120),(336,1693419987324829752),(337,4464548965583262547993),(341,436897547735777312),(342,4243233078742872473638),(343,522480785270915134),(344,53330005327897),(345,123709756620954),(351,1657386792527724592),(352,136351924568121),(353,1121528813467705458),(354,8275470735617547397922289581555737),(355,1058448727105167475),(358,1657386792527921200),(359,32438814507037),(360,1657386792259289136),(362,66524144861216),(363,1080987069696835665),(364,1441288224361545760),(367,11806425144171730042905),(369,8855220860884745650208),(371,199027308986435),(373,34156139337725794039750688),(374,8634112177563386011744),(380,1441184870067208224),(383,436899197003218973),(385,136905037152370),(390,500915584819723041118006952914951292125218),(394,4464548963385447268384),(395,136345952133174),(399,481918149437308975),(403,4464548958985185861649),(408,279249568330498086),(409,119860794826867),(411,50031738830877),(414,3579078220201102409754),(415,53330273763357),(416,544997681010171936),(417,62126433886240),(418,517946946456313882),(419,4464621029226359275576),(420,508940846511808544),(423,1035907082286850064),(431,119860660609139),(432,124259512303730),(433,8855491099951259574315),(434,1013431426018943090),(435,136904365719666),(436,4169401058206027333664),(440,1053962720066543722),(443,136905036890226),(451,297137347494716231541116469282),(452,136904768422002),(454,13577312604388730871887),(456,12765628834750780792858),(457,128107802738802),(458,15101198493),(459,15771090990),(461,11142297321521979711530),(469,481917599077490714),(470,1441184320109936669),(472,15705358563),(473,120960977551547),(474,1360149213027319846),(479,11807033179050565034016),(484,136903963148402),(489,120407261847691),(492,113652751966364216383176756),(497,112443752355270242096283730),(499,13208413748962376736809),(500,500915750973232424705161973518060919259202),(503,36574175408367542355623953),(504,13282196226605859799080),(505,136355548889145),(508,614090803299794646622169186336),(510,8855274878243026100282),(511,8855220860884745682976),(512,12322906976431257542670),(513,1080990361922691111),(515,16712007794),(517,8855274888140710928435),(518,102815746965619),(525,34156139261155254525624352),(526,990905181343809707),(528,113810192154769),(529,117110606110834),(535,1121530462801969266),(537,279256165937053721),(538,8634112156672665083962),(539,1053968764360220726),(540,91277847448039477437923375),(543,13318999609771288756258),(568,3506238),(593,15100780689),(626,14351864145614343323654),(628,297135835857880420980431011864),(629,108203104088588605979025455),(630,14315123789751604543522),(631,15089887040847405711394),(635,3547451),(642,3514653),(643,14647165183078376472610),(644,14794739135668052885538),(645,15089945614031377539106),(649,12550627382),(655,1130520),(656,120409074057386),(658,3547439),(663,3547447),(670,1130597),(676,3547457),(683,15052993570294320398402),(684,15436169318),(688,11437499272096421175334),(691,3481935),(692,3514703),(694,3187027),(695,680007),(701,3514715),(704,16107257968),(708,10470113308),(715,3449191),(719,33853944681719847509622818),(720,15704604778),(724,3416427),(740,1117021357562339383),(799,123155704971322),(814,11437526324480443850790),(816,1117015863359905820),(818,12483379258),(821,13825556558),(823,14630862938),(825,15033516128),(826,1053945128820097162),(833,2089335797133173826439968242941962),(843,12322906976431257542726),(928,1639370194860736556),(930,12322934001327489499206),(938,1117019166458298457),(940,1117024664016519257),(954,3481959),(956,11142315338119512449038),(961,1441214006924009504),(963,1523775),(968,1466506),(969,136905372737720),(974,3514721),(979,3449143),(986,1666466560019808338),(990,15101288608),(1001,1130550),(1006,136354475016249),(1007,14315123807345938333762),(1010,12550627418),(1022,1035930179346415677),(1030,3449203),(1032,1035947767102824487),(1035,120409141239978),(1036,10537279627),(1040,87971266175115),(1050,120960977617083),(1061,16175153379),(1067,3481963),(1072,1053944571010342955),(1079,13355929156955920621615),(1083,131951059410991),(1088,16710967353),(1096,123705394077838),(1099,128108541395150),(1101,119852807692343),(1102,134155519877308),(1103,120410617782426),(1111,12987052816778052313120),(1112,120407261945998),(1114,247605539200129040543652315146),(1116,1080977166776803382),(1122,126457931743432),(1124,13208386729564038815782),(1125,34156139337732942140399648),(1133,1085491220019650705),(1135,13355924648408021327914),(1152,1099010266179010764),(1170,1666466566462398514),(1174,1035941169227751463),(1178,1008926173768532061),(1194,112443752355270242096021554),(1197,109412029908202684592807978),(1203,1639371844329496620),(1206,9150639005135377129515),(1211,123155839590496),(1213,16712007737),(1222,1612413468081176614),(1223,136353266909241),(1226,129757070459037),(1231,594245071879327059109264850984),(1233,8855491099955487432747),(1238,1116994968679555130),(1247,12550627356),(1248,131953945960560),(1271,15101198369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b6403788910c05 0x1d140ac803d0082 0x11c42b3857b03c6 0x89c11286d700ca) (w 0x10407d40958452 0x15a40f18745036a 0x9fc36e80e50b36 0x89c112809506c2)) (q (w 0x36c37086910426 0x25c03e80d70dbe 0x1f435f86910426 0x35c22586de812b) (w 0x1f604a86d500fa 0x1134173409588a6 0x215c1e781b508b2 0x3e403285970ace))) (q (q (w 0x1f41158227044a 0x1b7410680950daa 0x25635f80db0dc2 0x114404a800300f9) (w 0x3b203ec6a900fa 0x123c1324095807e 0x167a04bc2a1053a 0x35e0a0816d02d2)) (q (w 0x7440b3819f09dd 0xac4162824d0252 0x2d603e80b5038e 0x76a06dc0a90759) (w 0xfcc09440b18162 0x844016853f045e 0x1bcc4c7834881c3 0x39e0d2834881cb)))) (q (q (q (w 0x1ae420183f30379 0x39e07c87a701ce 0x11c407dc2490f0d 0x23e0478580821b) (w 0x45e07d818d0251 0x49e07d80e7072d 0x24a097c0fb0865 0x1cca049c0fb10ee)) (q (w 0xb2099c6f30802 0x3ec123402d81f6 0x2c60e380b0826b 0x57a06dc1c701b5) (w 0x3ec0ae414d81f6 0x57e07d816082bb 0x87a0b0c0fb0441 0x3ec0de416581f6))) (q (q (w 0x5e607d81b882df 0x4820bdc0fb037d 0x3ec137412180fa 0x3e607d80f88317) (w 0x1920c6c0fb04e5 0x1f41f4406581f6 0x6a603e8230833f 0x155a0dac07d0fbd)) (q (w 0x1f427241b980fa 0x6fe07d82a2837b 0x1a0a0e9c0fb0555 0x3ec15641e380fa) (w 0x7c607d82ae83cb 0xc520f9c0fb0495 0x3ec14b420381f6 0x82e07d83308413))))) (q (q (q (q (w 0x1e2106c0fb0679 0x3ec0d3407980fa 0x3ec1a341a780fa 0x84607d8368841f) (w 0x19a091c0fb0245 0x3ec007406780fa 0x84e07d82d8801f 0x342029c0fb00a5)) (q (w 0x3ec0b940d181f6 0x86e03e84e882e7 0x8fa10fc07d0529 0x3ec10c422181f6) (w 0x89607d83f88433 0xffa039c0fb00e5 0x3ec094422781f6 0x8a607d83ee8253))) (q (q (w 0x106a083c07d020d 0x3ec12d422b81f6 0x74607d81d0845b 0xb8a118c0fb0691) (w 0x3ec162423381f6 0x3ec092423780fa 0x8e607d82fe824b 0x8603e80fb0041)) (q (w 0x18e03e80fb00c5 0xd2014c0fb0051 0x3ec038403581f6 0xe607d803880e3) (w 0x372002c0fb0009 0x3ec0ea407d81f6 0x12e07d804a81bb 0x6ea096c0fb0259)))) (q (q (q (w 0x3ec03441bb81f6 0x2be07d80ae80d3 0x2d2064c0fb0191 0x3ec07240b581f6) (w 0x39e07d80e681cb 0x3ee0c5852f02dd 0x75635c81830806 0x8ee35c81c70006)) (q (w 0x7d40df84070e75 0xe4c38888170c6a 0xbc135835106ae 0x8ea047c08f0b02) (w 0x20d444f863501a6 0x23e047826b1382 0x2632069c4530305 0x61419181390482))) (q (q (w 0x3e43d3859702f6 0x1cb422981830806 0x4e622786b90002 0x1c7c38880b50c69) (w 0x1ae404787030d02 0x4e437980030306 0x18d405e8092837f 0xfc0df839f014a)) (q (w 0xc0c186b9011e 0xe2c03a408f8272 0x24e170809e80eb 0xd5204fc1930755) (w 0x6045827d0002 0x22e0b5804102b9 0x4e6464877500c9 0x16ec08581f70619)))))) (q (q (q (q (q (w 0xb409280d10412 0x64e223818282bb 0x54a0dfc44d0305 0xe9c0fc8775101a) (w 0x82403280f901a2 0x1a0438f873305aa 0x36606c83b08477 0x1ae2010c0210095)) (q (w 0x97c1c3423d8816 0x5940b081030346 0x50c0b2c53f0b06 0x60a11fc2d1057e) (w 0x3d40b7424188a2 0x18fc4108672848b 0x2640b7424783ba 0x14419983648493))) (q (q (w 0x1624054851e80a3 0x2a41e980148153 0x114054c293014a 0x2941e98180808b) (w 0x3fa022c0a9008a 0x1d60c0807512ee 0x540508051073d 0x1d402289ef014a)) (q (w 0x1140368074808b 0x14605a866e808b 0x30c29e80030306 0x2963c8852080eb) (w 0x19ac3e98075040d 0x206406780a5020a 0x3ea03ac0b9048e 0x156428f80f5038e)))) (q (q (q (w 0x114c2278183014b 0x14428f40a98fa6 0x146061853d1162 0x47c2c084410b41) (w 0x15640a8814902da 0x3ec01e805081f7 0x19aa07dc66b0cca 0x20643e980a900a2)) (q (w 0x95c0d040518172 0x5b4164821102ba 0x3fe08685690682 0xf407f84430b01) (w 0x60c07d83c700a2 0x30c33287d3008a 0x2e440c80a90cd6 0x14bc075816e807b))) (q (q (w 0x81c0c581c70562 0x1f4c067803d008e 0xf603a89771032 0x6ca023c1c702dd) (w 0x6600c84bd0222 0x26004800b03c9 0x2e01180250441 0x3b420383f50091)) (q (w 0x960fc82f88047 0x12637782110e59 0x1ada028c2d303a5 0x1d611080d10b92) (w 0x2a60af83630299 0x1b4c16081230d89 0xb240b282d08187 0x3ee2b7869681d7))))) (q (q (q (q (w 0x14fc01285bb01d5 0x19040fd8028804b 0xee41dd838c8053 0x3141da868081ff) (w 0xd62458034820b 0x4c4578325033d 0x3fe07f82c90422 0x48e0c781c90375)) (q (w 0x57607c87a70d6a 0x77c20889670441 0x13bc2db85d712aa 0x3e440681f703f2) (w 0x4740a0841082bf 0x4240808138823b 0xe9c09480d102be 0x4e612b81b88203))) (q (q (w 0x50627785d707b1 0x1b020b0c17502c1 0x7140b0416587fa 0x9ac146825082c3) (w 0x9ac14681d68303 0x1ee03d8230833f 0xe9c080811d02a5 0x16ec11f82088203)) (q (w 0xbd43da41a1805a 0xf420ddc8c503b2 0x32c33c85611102 0x3e42cb87a7018a) (w 0x32e080823a818b 0xbd44808299098d 0x40623d847f0916 0xd9a0e2c48b0431)))) (q (q (q (w 0xcac02840fd81fa 0x4b419d81ea80a3 0x4b60c584f70312 0x3540f18079013d) (w 0x10542168275025a 0x197c35884370096 0x3dc077818d0b52 0x144006404b8d6a)) (q (w 0xe9c1f0835b06b2 0x1bac37386f30dee 0x3607c85970dde 0x11fc24582f503ad) (w 0xbd41f1405188f6 0x18204fc4a503ae 0x27c24581f101f6 0x6d40d4856d0ba6))) (q (q (w 0xc4c14481bb04a6 0x10d406e81650026 0x1e742b486c70d9e 0x16a407c880d021a) (w 0x212c1b04061831a 0x3760c78100813f 0x1152077c1550261 0x5540bf40f782aa)) (q (w 0x46008818281f7 0x19d2096c155028d 0x55413d413182aa 0x5960aa8226828f) (w 0x60a0bfc1550465 0x5540ea40038006 0x1104022812682ab 0x1b144d6820e824f))))))) (q (q (q (q (q (q (w 0xb0436986cf0d96 0x5c40fb81408307 0xb5409485db02ea 0x45a0a0c1c9005a) (w 0xd040b8c17f007a 0xf430b41758392 0x6260fa820882ff 0x185a0dac03d0c01)) (q (w 0x5dc1ca8423009a 0x4a4068865903ea 0x136016853f075a 0x12f425c8925112d) (w 0x3b40cf803e83a7 0xe6c00f80de81db 0x37e33186cb02a2 0x67e1de83b708f5))) (q (q (w 0x37c2da80c50a0d 0xeec0a1828f0e82 0x25ec1ef8125059a 0x62c292802d0b76) (w 0x58411881a302da 0x316016853f0686 0x158406fc1c103a5 0x3143678403047a)) (q (w 0x3e4406818b0a5e 0x6fc204844b01da 0x5ea062c045024e 0x282093c18b0a5e) (w 0x110406240a18176 0x7e407884ee818b 0x71c09781cd0ac2 0x14bc016853f046e)))) (q (q (q (w 0x3e4406819f0316 0x5dc06840f1831e 0x31622480c48287 0x8c20bdc18f0275) (w 0xf430941a3808a 0xc6018839c83ab 0xd0c0b081c30159 0x18436040ad8462)) (q (w 0x34c36280c50d9a 0x3fc39540618306 0x1c3c39987370de2 0x3fe01685bb0b06) (w 0x37607c880d01b9 0x3220c1c15d0e61 0x3741ab837300e6 0x14fc07f8183074e))) (q (q (w 0x31403080d3005a 0x194c05c83708193 0x70406883ad032e 0xb429f873303a6) (w 0x14205cc0f9101a 0x37607c880d031e 0x5161d3814502f5 0x63c06480b901ba)) (q (w 0x2e603080d3018a 0x1c1c10d824300e1 0xb240bd84a7038e 0xb42c1800d0206) (w 0x11ec23f8311033e 0xa240c780f9101a 0x60c1d3818d0b52 0x22bc08e899e801b))))) (q (q (q (q (w 0x8ec37983e7091e 0x1cc144800d0e76 0x16a42cb802d0b06 0x11ec23f8311031a) (w 0x3e44068183074e 0x1f740bd400d831e 0x18ca006c0ff001a 0x1bc4395870101e2)) (q (w 0x142064c70f0cfa 0x3e4406818f074e 0x1c41ac813881bb 0xb24009850b027e) (w 0x1bbc01286ff0386 0x37433c817b0092 0x63c0cf802d0b06 0x32425280f9101a))) (q (q (w 0x1a04065872c8027 0x67c0c685a90b2e 0x12607c880d031e 0x12400982ed00a1) (w 0x2e400684a50192 0x31407c880d01a6 0x360228061031e 0x188c30081c70285)) (q (w 0x1b3c00687bd017a 0x18cc06d86528027 0xdac08080bb028a 0x2034016853f0f7a) (w 0x63c00680c501f2 0x62426740138026 0xe440ca835708ba 0x122c031800b003e)))) (q (q (q (w 0x11fc23d831105f6 0x2034086857b0ad2 0x10b4214895b01f2 0x16a4138840f0856) (w 0xc3c10f4051831a 0x7c1c88159032a 0x61c45a84ef0016 0x9c4207842d00a2)) (q (w 0x15a406986c112b6 0x6342d4810d0af6 0x10d436586c70cc6 0x58400986c30d9a) (w 0x314016853f0d9e 0x52c2518196803f 0xb429f85c9045a 0x7040a54051818a))) (q (q (w 0x14406281d30362 0x14607c880d031e 0x174c4aa81c902f5 0x14fc0b0819f0a12) (w 0x3e440683a7005a 0x1860fc81f7031e 0x31c336895b0cd1 0x1f40f0834480c7)) (q (w 0x62c27b802d0a7e 0x18c030818f018a 0x1860c685a90306 0x14403080df02f5) (w 0x34c0c780f9101a 0x360068013003e 0x3439981230091 0x7c062818b0a5e)))))) (q (q (q (q (q (w 0x6440e5400d808a 0x24009c1210a12 0x70c05483b5026e 0x3d41f083e5045e) (w 0x58c36686cf015e 0x198c36386cb086a 0x62c292802d0a7e 0x31407c880d0b2e)) (q (w 0x3d4093401f801a 0x7c0c7872b0093 0x1582028c0c5001a 0xc7c07a8439042a) (w 0x26544084061831e 0x354079842900f2 0x8c40b083b502b6 0x1cb40ae87fd02da))) (q (q (w 0x7d40fb81f900c2 0x47c111831f020a 0x7c0c7819f00a2 0x149401685bb0a7e) (w 0x3e4406818b0a5e 0x904006c045001a 0x1460638104803f 0x14fc36782df0c45)) (q (w 0x2272031c01f005a 0x8b201ac36b006a 0x392054c73302da 0xd043ee80eb089e) (w 0x14fc1e3816d0f06 0x1494028802d0b76 0x2be07081f90316 0x1cec16a803d10ed)))) (q (q (q (w 0x3840fd80af0caa 0x14fc0568732815f 0x20340c7819f005a 0x62c292805101f2) (w 0x17c0e284c8815b 0x3cc00e8429037a 0xed43bc84ed02b6 0x14fc0b681610f06)) (q (w 0x20340cf802d0b76 0x62c292805101f2 0x7dc0fa8223023e 0x760c7831f03f2) (w 0x113c379808b03a9 0xc7c0fd801d0caa 0x2bc25280ad023e 0x63c0c58525078e))) (q (q (w 0x761a0801c80bf 0x1cec251887705a9 0x2a40fd801d0caa 0x2be016853f01c2) (w 0x1c0c15e82610265 0xd41ca80a10946 0x740fa81fb0caa 0x1294056811f063e)) (q (w 0x341e3805f015e 0x31400f810d0ad2 0x360228063031e 0x7636289ad0185) (w 0xd9c07e81ad04c5 0xd600680c5003f 0x1b3c00e80118022 0x17e0368600803b))))) (q (q (q (q (w 0x18e36982d502ee 0x28601a80bf0761 0x1b3c062800d00c6 0x1b4a00ec01d00c7) (w 0x1b3c00e816d05aa 0x1e740898302815b 0x8bc17585470852 0xd5c21488ca815f)) (q (w 0x2bc0fa83c906ee 0xec422786c1015f 0x31400680ad006a 0x18c362801d0d9e) (w 0xf840a0401d808a 0x7a40a0873680c7 0x18a056c71b0cfa 0x5dc307860b0bf2))) (q (q (w 0x19340d340b985aa 0xf4328864b0cc2 0x14fc0e483ad0172 0x5dc15840b9805a) (w 0xf412186170436 0x4fc1ac865900e2 0x1bdc03980670592 0x1a2438a82250e0e)) (q (w 0x34c05c87270e62 0x2b4016858306c2 0x314006801d0762 0x22bc0b9899e80cf) (w 0x1bcc1ad83590c26 0x34c039803d0e06 0x160c1d8800d06c2 0x4f41f981170e22)))) (q (q (q (w 0x1cec03e81f705aa 0x74062802d0a7e 0x5b4040406780ce 0x740068341015a) (w 0x19c062818b0a4a 0x1c40ba873a80e3 0x904033c04500ce 0x2c03c827680e3)) (q (w 0x6dc07483ab00ea 0x56c06a859101e6 0x7e42778025076a 0x1c9c38a896d0386) (w 0x8c41a180a902c2 0x1494028816d0682 0xb40c5853f0b76 0x7400680c500e2))) (q (q (w 0x902005c067078e 0x19c00583f302e2 0x46008800b808a 0x31400580d90069) (w 0x237c0118702804b 0x1ec39989a30de6 0x34012818d0b52 0x2c01a83b1074a)) (q (w 0x2e02280c50022 0x18a008c04d0e75 0x45c3fe864d0c76 0x4a41d680110362) (w 0x904016853f034a 0x284005800d003a 0x46005800d018a 0x36005800d0141)))))))) (q (q (q (q (q (q (q (w 0x8c443b84a30ca9 0x3840fd81a50426 0x2c00e802d0a7e 0x7d40b2400b8022) (w 0x314006800a8023 0x360c9800b808a 0x197200ec37d11b5 0x1b1c36581ff01ea)) (q (w 0xf41a740258cc6 0x4a40ce80250ac2 0x59c0c5852f0392 0x24400682d502d2) (w 0x1ff2012c00b0886 0x72401ac129048a 0x94221818b0a5e 0x2a012c00d0016))) (q (q (w 0x1ac266404d888a 0xfc30886050c0e 0x34062803d06c2 0x16a406283b1009a) (w 0x940da81f5031a 0x724094800d033a 0xd2012c00b0886 0x94006818b0a5e)) (q (w 0x9600584430392 0x1c1a01ac16b02fd 0xd432c8337013e 0x1b4c040873100c2) (w 0x1494006896d0e6e 0x314012818b0a5e 0x11400584430016 0x17da01ac05f004b)))) (q (q (q (w 0xd41d681b100da 0xb429f81c9033a 0x185a01ac00d004a 0x1494040816b00da) (w 0x9400687370316 0x2c01a8443018a 0x61c0ff4025808a 0x13621f83f0806b)) (q (w 0x5e409e81690069 0x62c297812901a2 0x46c0b3839a806b 0xd40fe81ae80bf) (w 0x10d40a9812901a2 0x198c252800b08ae 0x20342cb80f50d8e 0x62c292805f01f2))) (q (q (w 0x31436686cb004a 0xd4146842e806b 0x17e01280c50762 0x17a030c1810129) (w 0x17e005800d0886 0x3d4307803d0ca1 0x14fc2b0819d075a 0x340c5852f005a)) (q (w 0x63c024406380be 0x17c03181c70c62 0x11a41c44049801a 0x3f40d681ab06ee) (w 0x3141d8804906ce 0x2c22180250016 0x2c01a81928093 0x183c00e87fc806b))))) (q (q (q (q (w 0x340ed80f50252 0x14fc024800b0ac2 0xd40c5852f005a 0x1243c9800a801b) (w 0x36012800d0382 0xec400682c30165 0x124012800b018a 0x2e022800b0886)) (q (w 0x361af80930061 0x1ae400ec1a50461 0x96069800b014e 0x1dc11c81070229) (w 0x7ec19f83ad06ba 0x14fc086879d0a0a 0x11140124031805a 0xd600586a6804b))) (q (q (w 0x12c13680590d59 0xb3c10582210c82 0x10dc43086b702da 0x112c069800b0d72) (w 0x7c0124035806a 0x113c22583b1006a 0x3b200fc045088a 0xa4403440258892)) (q (w 0xd600f800b0d7a 0x1262ff803d0c81 0x142c1f180cd01a1 0x6e40d481cd0ba6) (w 0xa240dd82530436 0x1ac432f84a5086e 0x14fc18986b70d72 0x3e440686a703ce)))) (q (q (q (w 0x7c005818d0b52 0xd403481f30482 0x2c00f88b9037e 0x12e00586ae806b) (w 0x22040924035806a 0x85c35e816d0462 0x1ae400f80351172 0x1a240d040358016)) (q (w 0x17e164816d042e 0x12201ac0350095 0x22e403482390452 0xd401d86ad003e) (w 0x12600586bd0016 0x124120801f01d9 0x2bc355404b806a 0x12c024801f0016))) (q (q (w 0x1abc00586b9006a 0x1b42ff40358016 0x19040fd820902ee 0xd400586a7016e) (w 0xa201ac00b0d72 0x2c3538029816e 0x12e00580a68093 0x64c01ac0450069)) (q (w 0xcfc0e780d680c7 0x1ab402c8641075a 0x10544ad828b04da 0x10dc35b886110de) (w 0x19429f88570882 0x1aac35a86bd03ce 0x2c353865f0d5e 0x110c031801f006a)))))) (q (q (q (q (q (w 0x1260228049006a 0x105414580d70411 0x1adc430886f02be 0x7440e68441086e) (w 0x19429f88570c42 0x12c2528457005a 0x124358865f0d4e 0x110c031800b006a)) (q (w 0x1c1014049806a 0x22c0fb814d064e 0x1040b581730596 0x1af435885ff077e) (w 0x149401684fd0a7e 0x1aac353803d0316 0x18c00586af003e 0x1a9c01886ac800f))) (q (q (w 0xec00586b10cbe 0x12435780070c82 0x2c35380290016 0x18401a4007808a) (w 0x1e00f80070092 0x23c003400b83ba 0xa61008006803f 0x1a018c08d000d)) (q (w 0x1fc00340358112 0xf60f780068077 0x1a020c205000d 0x1f9400340498256) (w 0x18e28980068097 0x1a032c12d000d 0x2c31f4067902e 0x1a604380068017)))) (q (q (q (w 0x1a035c131000d 0x27040034071937e 0x1d61d9800680e7 0x1a03bc147000d) (w 0x10340034079858e 0xe001800680fb 0x1072003c247000d 0x106020805906e6)) (q (w 0x1ad4356895b0d55 0x106020806880b3 0xf202cc0590d6d 0x70c0bc406983ea) (w 0x46c026407f830e 0x1360a881490212 0x4a010c02103c9 0x55c16a80d10216))) (q (q (w 0x165c275880d0012 0x1fc010811b01f2 0x260c5852f01ea 0x5b402681c902dd) (w 0x149403f8009029a 0x13ac12c818b0a5e 0x3d40f280f90b2e 0x4e01482628013)) (q (w 0x1aa010c0cf00f9 0xc05180298086 0x8e416480728087 0xd402580710cd6) (w 0xf2003c0070086 0x4c00181990156 0x1a409740438892 0x13631a86b90332))))) (q (q (q (q (w 0x10e22480130086 0x1e22480070136 0x147a034c0790041 0xd4031807305be) (w 0x1a40c5854900ff 0x1e003800301ee 0x2c025823900e1 0x1c16b804300e3)) (q (w 0x464038807c8087 0x10c16b8877000a 0xf2002c003000e 0x1e00181990022) (w 0x1f40cc80e301dd 0xd0c026401180ca 0xf40fa80130006 0x1422580130332))) (q (q (w 0xbdc158821a800b 0x8340b682d3026a 0x1c429e893500a6 0x2c031804b00e6) (w 0xc401d803500de 0x11400184a5000a 0x8c402f87dc800b 0x2e07383c701ca)) (q (w 0x3440b38759012d 0x1c441f9873b115e 0x39c07283c70016 0xb42ed810d0f3a) (w 0x140c5852500a2 0x8c40aa400b8006 0x1400181a5089e 0x6ca002c0450016)))) (q (q (q (w 0x15402b817d08de 0xc0400c80410182 0x9c01583550146 0x1403e80210066) (w 0x110c05287d28017 0x1bfc05a86308033 0x189a013c7170cf2 0x18ca015c92d008e)) (q (w 0x5bc44d81c712b6 0x164015802701ea 0x6342d4818b0a5e 0x9c08c807c804f) (w 0x11a015c079004f 0xac357862b0132 0x64221818b0a5e 0x2e00580050006))) (q (q (w 0x4d418b82450ea9 0x1aba015c18b0a5e 0x14bc221802b0492 0x1d41ab818b034a) (w 0xc03e80210066 0x110c0024021800a 0x1a401380028057 0x2e015800b0042)) (q (w 0x1c3417680090e1d 0x2c33887090d5e 0x2603480030056 0x600180010021) (w 0x2600284450011 0x15ec22083910b41 0x12c3358935021a 0xc401d803500de))))))) (q (q (q (q (w 0x1422280050012 0x2f42104005808a 0x1e00980068013 0xfec07d8037009d) (w 0x2143c982350666 0x140368003000e 0x2c41a7816e800f 0xe443b844300b2)) (q (w 0x6342a4852f0b52 0xacc00381a50316 0x1f408c80490066 0xc034806b00da) (w 0xe2003c005002e 0x242228877001a 0x1a40018001089e 0x60228005000e))) (q (q (w 0x1fa002c06d0009 0x152401d8005002a 0x6400180010316 0x60018001006a) (w 0x11240734005804a 0x260008022800f 0x140018045000d 0x15c04e80288017)) (q (w 0xe24088810f00b6 0xa7c11583f7043a 0x24040fa8083054a 0xfc21484cb029e) (w 0xa3400980090036 0x400f816d008a 0xc07b800b0006 0x68c00140098016)))) (q (q (q (w 0x400f8009034a 0x2400080608013 0x19c01781ec8017 0x61409d400d8062) (w 0x46001805d00ee 0x114094801383ea 0x1af4197800e802b 0x3401f80150c42)) (q (w 0x1104022812903ea 0x44357400d8002 0x110409481f5001a 0x2c0d28009008a) (w 0x11040038002801b 0x17fa002c045000a 0x1b40cd81290026 0x2c0d28003002e))) (w 0x114002800d0012 0x7c03d8002800b 0xc00f801d0002 0x11400284450002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u79 (R u75 Z545 75) 79) 107)
  have u73 := (R u107 (R u79 (R u75 Z551 75) 79) 107)
  have u67 := (R u107 (R u79 (R u75 Z556 75) 79) 107)
  have u91 := (R u107 (R u79 (R u75 Z557 75) 79) 107)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539076 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u126 Z1533 126),Z2695,Z3902⟩,⟨(R u79 Z648 79),(R Z1901 u97 97),Z2946,Z4009⟩,⟨(R u18 Z971 18),(R u107 Z2091 107),Z3434,Z4128⟩,⟨(R Z1232 u96 96),(R u126 Z2375 126),Z3756,(R Z1232 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1631 32),(R u119 Z2739 119),(R (R Z3923 u76 76) u91 91)⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z1948 98),(R u126 Z3004 126),Z4030⟩,⟨Z1039,(R u107 (R u75 Z2211 75) 107),Z3540,Z4146⟩,⟨(R u18 Z1297 18),(R (R Z2485 u111 111) u128 128),Z3795,(R u18 Z1297 18)⟩⟩,⟨⟨Z310,Z1746,(R u127 (R u119 Z2834 119) 127),(R Z3944 u91 91)⟩,⟨(R (R Z829 u76 76) u96 96),Z2014,(R u126 Z3220 126),Z4053⟩,⟨(R u18 Z1089 18),(R Z2300 u61 61),Z3615,(R u18 Z1089 18)⟩,⟨Z1394,(R u98 (R u82 Z2583 82) 98),Z3830,Z1394⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1814 34),(R Z2880 u55 55),(R Z3984 u91 91)⟩,⟨(R u82 Z909 82),Z2045,(R u63 (R u32 Z3273 32) 63),Z4095⟩,⟨(R Z1155 u55 55),Z2338,Z3661,(R Z1155 u55 55)⟩,⟨Z1455,Z2652,Z3866,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z1546 126),Z2700,Z3909⟩,⟨(R u79 Z658 79),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨(R u18 Z983 18),(R (R Z2115 u73 73) u97 97),Z3489,Z4133⟩,⟨Z1242,(R u63 Z2396 63),Z3763,Z1242⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3930 u76 76)⟩,⟨(R u32 Z789 32),Z1965,Z3091,(R Z4036 u91 91)⟩,⟨Z1048,Z2239,Z3574,Z4150⟩,⟨(R u18 Z1306 18),Z2511,Z3803,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1770 u43 43),(R u127 (R u119 Z2843 119) 127),Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),Z2019,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4058⟩,⟨(R u82 Z1109 82),Z2311,Z3619,(R u82 Z1109 82)⟩,⟨(R u32 Z1401 32),Z2597,Z3835,(R u32 Z1401 32)⟩⟩,⟨⟨Z472,(R u98 Z1841 98),(R u119 Z2886 119),Z3993⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,Z3320,Z4105⟩,⟨(R u32 Z1187 32),Z2357,Z3686,(R u32 Z1187 32)⟩,⟨(R Z1471 u61 61),Z2664,Z3881,(R Z1471 u61 61)⟩⟩⟩,⟨⟨⟨Z159,(R u63 (R u32 Z1562 32) 63),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z671,(R u34 Z1918 34),(R Z2990 u62 62),Z4020⟩,⟨(R u82 Z1010 82),(R u34 Z2125 34),Z3496,Z4137⟩,⟨Z1251,Z2456,Z3774,Z1251⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R Z1729 u2 2) 34),(R Z2779 u62 62),(R Z3934 u76 76)⟩,⟨(R u32 Z794 32),(R Z1984 u55 55),(R Z3096 u59 59),(R Z4042 u91 91)⟩,⟨Z1072,(R Z2247 u43 43),Z3589,Z4156⟩,⟨(R u82 Z1325 82),(R Z2537 u97 97),Z3809,(R u82 Z1325 82)⟩⟩,⟨⟨Z377,(R (R Z1795 u67 67) u97 97),(R u127 (R u119 Z2850 119) 127),Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),Z2027,(R u63 Z3235 63),Z4062⟩,⟨(R u82 Z1121 82),(R (R Z2325 u111 111) u125 125),Z3635,(R u82 Z1121 82)⟩,⟨(R u32 Z1411 32),(R (R Z2616 u55 55) u59 59),Z3841,(R u32 Z1411 32)⟩⟩,⟨⟨Z624,Z1866,Z2897,Z3999⟩,⟨Z926,Z2057,Z3333,Z4109⟩,⟨(R u32 Z1197 32),(R u126 Z2363 126),Z3726,(R u32 Z1197 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2673,Z3885,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u32 Z1627 32),(R u119 Z2730 119),(R Z3918 u76 76)⟩,⟨Z713,(R u98 Z1937 98),Z2995,Z4026⟩,⟨Z1023,(R u34 Z2134 34),Z3524,Z4142⟩,⟨(R (R Z1285 u73 73) u91 91),Z2461,Z3789,(R (R Z1285 u73 73) u91 91)⟩⟩,⟨⟨Z261,(R u98 Z1739 98),(R u126 Z2793 126),(R Z3938 u76 76)⟩,⟨(R u79 Z805 79),(R u119 Z2000 119),(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4046 u91 91)⟩,⟨(R u18 Z1082 18),Z2291,Z3596,Z4162⟩,⟨(R Z1363 u59 59),(R u34 (R u18 Z2557 18) 34),Z3823,(R Z1363 u59 59)⟩⟩,⟨⟨Z403,(R u34 Z1802 34),Z2871,Z3959⟩,⟨(R u82 Z902 82),Z2039,(R u63 Z3269 63),Z4085⟩,⟨Z1141,Z2330,Z3642,Z1141⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z2623,Z3854,(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z637,Z1880,(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨Z937,Z2074,Z3341,Z4124⟩,⟨Z1212,(R u126 Z2369 126),Z3738,Z1212⟩,⟨(R u32 Z1502 32),Z2683,Z3898,(R u32 Z1502 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 Z1535 126),Z2696,Z3904⟩,⟨Z652,(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),Z4010⟩,⟨(R u18 Z972 18),(R u107 Z2093 107),Z3452,Z4129⟩,⟨(R Z1233 u96 96),Z2377,Z3758,(R Z1233 u96 96)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1632 32),(R u119 Z2742 119),(R Z3924 u76 76)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1949 98),Z3015,Z4031⟩,⟨Z1043,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3542,Z4147⟩,⟨(R u18 Z1299 18),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3799,(R u18 Z1299 18)⟩⟩,⟨⟨(R u79 Z328 79),Z1752,(R u127 (R u119 Z2837 119) 127),Z3945⟩,⟨Z830,Z2015,(R u126 Z3222 126),Z4055⟩,⟨(R u18 Z1094 18),(R Z2301 u61 61),Z3616,(R u18 Z1094 18)⟩,⟨(R u32 Z1395 32),(R u98 (R u82 Z2586 82) 98),Z3831,(R u32 Z1395 32)⟩⟩,⟨⟨(R Z429 u11 11),(R u98 Z1826 98),(R Z2881 u55 55),Z3985⟩,⟨(R u82 Z910 82),Z2046,(R u63 (R u32 Z3274 32) 63),Z4097⟩,⟨(R Z1176 u95 95),Z2344,Z3665,(R Z1176 u95 95)⟩,⟨Z1464,Z2653,Z3868,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1547 u96 96),Z2707,Z3910⟩,⟨(R u79 Z659 79),(R u34 Z1911 34),Z2965,Z4014⟩,⟨(R u18 Z985 18),Z2117,Z3491,Z4134⟩,⟨Z1245,Z2435,Z3764,Z1245⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1669 1) 34),Z2756,(R Z3931 u76 76)⟩,⟨Z790,(R Z1979 u55 55),(R Z3092 u59 59),(R Z4038 u91 91)⟩,⟨Z1057,Z2240,Z3575,Z4153⟩,⟨(R u82 Z1316 82),Z2512,Z3805,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z340 79),(R u107 Z1777 107),(R u127 (R u119 Z2846 119) 127),Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),Z2020,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4059⟩,⟨(R u82 Z1113 82),Z2320,Z3620,(R u82 Z1113 82)⟩,⟨Z1404,Z2598,Z3837,Z1404⟩⟩,⟨⟨(R Z588 u11 11),(R Z1850 u108 108),(R u119 Z2888 119),Z3994⟩,⟨Z917,Z2054,Z3325,Z4106⟩,⟨(R u32 Z1190 32),(R u126 Z2358 126),Z3688,(R u32 Z1190 32)⟩,⟨(R Z1473 u61 61),Z2665,Z3882,(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u63 Z1571 63),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨Z674,(R u34 Z1922 34),(R Z2991 u62 62),Z4022⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3517,Z4138⟩,⟨Z1254,Z2458,Z3784,Z1254⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1735 98),(R u126 Z2781 126),(R Z3935 u76 76)⟩,⟨Z795,Z1985,Z3112,(R Z4043 u91 91)⟩,⟨Z1076,Z2276,Z3591,Z4158⟩,⟨(R u82 Z1329 82),(R Z2539 u97 97),Z3810,(R u82 Z1329 82)⟩⟩,⟨⟨Z378,Z1799,(R u127 (R u119 Z2852 119) 127),Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,(R u63 Z3236 63),Z4063⟩,⟨Z1126,(R (R Z2326 u111 111) u125 125),Z3637,Z1126⟩,⟨(R u32 Z1412 32),(R (R Z2619 u55 55) u59 59),Z3847,(R u32 Z1412 32)⟩⟩,⟨⟨Z625,Z1867,(R Z2911 u128 128),Z4000⟩,⟨Z934,Z2060,Z3335,Z4110⟩,⟨(R u32 Z1199 32),(R u126 Z2365 126),Z3733,(R u32 Z1199 32)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2678,Z3886,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z194,(R u32 Z1628 32),Z2733,(R Z3920 u76 76)⟩,⟨(R u79 (R u75 Z751 75) 79),(R u98 Z1938 98),(R u126 Z2997 126),Z4027⟩,⟨Z1027,(R u98 Z2148 98),Z3536,Z4143⟩,⟨Z1288,Z2476,Z3791,Z1288⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1740 98),(R u126 Z2794 126),Z3941⟩,⟨(R u79 Z807 79),(R Z2006 u111 111),(R (R Z3121 u108 108) u123 123),(R Z4047 u91 91)⟩,⟨(R u18 Z1083 18),Z2294,Z3602,Z4163⟩,⟨(R (R Z1364 u11 11) u59 59),(R u34 (R u18 Z2560 18) 34),Z3826,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨Z405,(R u34 Z1810 34),Z2872,Z3981⟩,⟨(R u82 Z903 82),Z2041,(R u63 Z3270 63),Z4087⟩,⟨(R Z1151 u55 55),Z2331,Z3644,(R Z1151 u55 55)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R u119 Z2632 119),Z3858,(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z638,Z1887,(R (R Z2934 u59 59) u61 61),Z4006⟩,⟨(R (R Z964 u67 67) u91 91),Z2083,Z3357,Z4125⟩,⟨Z1224,Z2370,Z3739,Z1224⟩,⟨(R u32 Z1503 32),Z2690,Z3899,(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R u126 Z1536 126),Z2697,Z3906⟩,⟨Z653,Z1905,(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨(R u18 Z974 18),Z2096,Z3456,Z4130⟩,⟨Z1235,(R u63 Z2385 63),Z3760,Z1235⟩⟩,⟨⟨(R u1 Z212 1),(R u34 (R u1 Z1663 1) 34),Z2745,(R Z3926 u76 76)⟩,⟨Z777,(R u98 Z1950 98),Z3071,Z4032⟩,⟨Z1044,Z2235,Z3543,Z4148⟩,⟨(R u18 Z1302 18),Z2488,Z3800,(R u18 Z1302 18)⟩⟩,⟨⟨Z330,Z1765,(R u127 (R u119 Z2840 119) 127),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),Z2016,(R u126 Z3223 126),Z4056⟩,⟨(R u82 Z1103 82),(R Z2302 u61 61),Z3617,(R u82 Z1103 82)⟩,⟨(R u32 Z1399 32),(R u98 (R u82 Z2587 82) 98),Z3832,(R u32 Z1399 32)⟩⟩,⟨⟨Z460,(R u98 Z1828 98),(R Z2883 u55 55),Z3986⟩,⟨(R u82 Z912 82),Z2051,Z3317,Z4099⟩,⟨Z1182,(R Z2354 u62 62),Z3680,Z1182⟩,⟨(R Z1469 u61 61),Z2654,Z3875,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 (R u32 Z1557 32) 63),Z2710,Z3911⟩,⟨(R u79 Z660 79),(R u34 Z1916 34),Z2968,(R Z4017 u91 91)⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3493,Z4135⟩,⟨Z1247,Z2446,Z3765,Z1247⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1716 34),Z2757,(R Z3932 u76 76)⟩,⟨(R u32 Z791 32),(R Z1982 u55 55),(R Z3093 u59 59),(R Z4040 u91 91)⟩,⟨Z1063,Z2241,Z3577,Z4154⟩,⟨(R u82 Z1319 82),Z2513,Z3806,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z341 79),(R u107 Z1780 107),(R u127 (R u119 Z2847 119) 127),Z3953⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4060⟩,⟨(R u82 Z1114 82),(R (R Z2323 u111 111) u125 125),Z3632,(R u82 Z1114 82)⟩,⟨(R u32 Z1406 32),Z2610,Z3839,(R u32 Z1406 32)⟩⟩,⟨⟨(R Z590 u11 11),Z1852,(R u119 Z2891 119),Z3997⟩,⟨Z922,Z2055,Z3327,Z4107⟩,⟨(R u32 Z1191 32),Z2359,Z3697,(R u32 Z1191 32)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2670,Z3883,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R u32 Z1617 32),(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z694,(R u98 Z1932 98),(R u126 Z2992 126),Z4024⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3519,Z4139⟩,⟨Z1268,Z2459,Z3786,Z1268⟩⟩,⟨⟨Z244,(R u98 Z1736 98),(R u126 Z2787 126),(R Z3936 u76 76)⟩,⟨(R u32 Z796 32),(R u119 Z1990 119),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4044 u91 91)⟩,⟨(R u18 Z1077 18),Z2281,Z3594,Z4159⟩,⟨(R u82 Z1332 82),Z2541,Z3813,(R u82 Z1332 82)⟩⟩,⟨⟨Z401,(R u34 Z1800 34),(R u119 Z2855 119),Z3957⟩,⟨(R u18 (R Z900 u2 2) 18),Z2030,(R u63 Z3246 63),Z4079⟩,⟨Z1129,(R (R Z2328 u111 111) u125 125),Z3639,Z1129⟩,⟨(R u32 Z1413 32),(R (R Z2620 u55 55) u59 59),Z3848,(R u32 Z1413 32)⟩⟩,⟨⟨Z627,Z1872,Z2912,Z4003⟩,⟨Z935,Z2064,Z3337,Z4111⟩,⟨(R u32 Z1200 32),(R u126 Z2367 126),Z3735,(R u32 Z1200 32)⟩,⟨Z1500,Z2681,(R Z3895 u76 76),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u32 Z1629 32),Z2736,(R Z3921 u76 76)⟩,⟨(R u79 Z752 79),(R u98 Z1942 98),(R u126 Z2998 126),Z4028⟩,⟨Z1032,(R u98 Z2151 98),Z3538,Z4144⟩,⟨(R u18 Z1290 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3792,(R u18 Z1290 18)⟩⟩,⟨⟨Z300,(R u98 Z1742 98),(R u126 Z2799 126),Z3942⟩,⟨(R u79 Z812 79),Z2011,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4048 u91 91)⟩,⟨(R u18 Z1087 18),(R Z2297 u61 61),Z3613,Z4165⟩,⟨(R (R Z1366 u11 11) u59 59),(R u34 (R u18 Z2561 18) 34),Z3828,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1811 34),Z2875,Z3982⟩,⟨(R u82 Z906 82),Z2042,(R u63 (R u32 Z3271 32) 63),Z4091⟩,⟨(R Z1153 u55 55),Z2333,Z3649,(R Z1153 u55 55)⟩,⟨Z1447,(R Z2644 u123 123),Z3860,Z1447⟩⟩,⟨⟨(R u79 Z646 79),Z1893,(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R (R Z967 u67 67) u91 91),(R Z2086 u43 43),Z3392,Z4126⟩,⟨Z1227,(R u126 Z2371 126),Z3741,Z1227⟩,⟨(R u32 Z1512 32),Z2691,Z3900,(R u32 Z1512 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u126 Z1545 126),Z2699,Z3908⟩,⟨Z654,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨(R u18 Z981 18),(R u107 Z2102 107),Z3488,Z4131⟩,⟨Z1239,(R u63 Z2390 63),Z3762,Z1239⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),(R Z3928 u76 76)⟩,⟨Z788,Z1958,Z3087,(R Z4034 u91 91)⟩,⟨Z1046,Z2236,Z3572,Z4149⟩,⟨(R u18 Z1303 18),Z2499,Z3801,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1768 u43 43),(R u127 (R u119 Z2841 119) 127),Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),Z2017,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4057⟩,⟨(R u82 Z1107 82),Z2307,Z3618,(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),Z2594,Z3833,(R u32 Z1400 32)⟩⟩,⟨⟨Z471,(R u98 Z1837 98),(R Z2884 u55 55),Z3989⟩,⟨(R u82 Z914 82),Z2052,Z3318,Z4104⟩,⟨(R u32 Z1184 32),Z2356,Z3684,(R u32 Z1184 32)⟩,⟨(R Z1470 u61 61),Z2656,Z3880,(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨Z146,(R u63 (R u32 Z1560 32) 63),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨Z664,(R u34 Z1917 34),Z2969,Z4018⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),Z3495,Z4136⟩,⟨Z1248,Z2450,Z3773,Z1248⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1720 34),(R Z2778 u62 62),(R Z3933 u76 76)⟩,⟨(R u32 Z793 32),(R Z1983 u55 55),(R Z3094 u59 59),(R Z4041 u91 91)⟩,⟨Z1069,Z2242,Z3579,Z4155⟩,⟨(R u82 Z1323 82),Z2525,Z3808,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u107 Z1789 107),(R u127 (R u119 Z2849 119) 127),Z3954⟩,⟨(R u82 (R u65 Z862 65) 82),Z2025,(R (R u126 Z3229 126) u128 128),Z4061⟩,⟨(R u82 Z1120 82),(R Z2324 u111 111),Z3633,(R u82 Z1120 82)⟩,⟨(R u32 Z1407 32),(R (R Z2615 u55 55) u59 59),Z3840,(R u32 Z1407 32)⟩⟩,⟨⟨Z618,Z1860,(R u119 Z2892 119),Z3998⟩,⟨Z924,Z2056,Z3328,Z4108⟩,⟨Z1192,(R u126 Z2361 126),Z3706,Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),Z2671,Z3884,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u32 Z1623 32),(R u119 Z2727 119),Z3916⟩,⟨Z695,(R u98 Z1936 98),Z2994,Z4025⟩,⟨Z1021,(R u34 Z2132 34),Z3521,Z4141⟩,⟨(R (R Z1282 u73 73) u91 91),Z2460,Z3787,(R (R Z1282 u73 73) u91 91)⟩⟩,⟨⟨Z249,(R u98 Z1737 98),(R u126 Z2788 126),(R Z3937 u76 76)⟩,⟨(R u32 Z797 32),(R u119 Z1994 119),(R (R Z3119 u123 123) u128 128),(R Z4045 u91 91)⟩,⟨(R u18 Z1081 18),Z2285,Z3595,Z4160⟩,⟨Z1343,(R u34 (R u18 Z2551 18) 34),Z3817,Z1343⟩⟩,⟨⟨Z402,(R u34 Z1801 34),Z2859,Z3958⟩,⟨(R u82 Z901 82),Z2031,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4083⟩,⟨Z1132,Z2329,Z3641,Z1132⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R u119 Z2621 119),Z3849,(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z628,Z1874,Z2920,Z4004⟩,⟨Z936,Z2070,Z3339,Z4112⟩,⟨(R u32 Z1202 32),Z2368,Z3737,(R u32 Z1202 32)⟩,⟨(R u32 Z1501 32),Z2682,Z3896,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1630 32),(R u119 Z2738 119),(R Z3922 u76 76)⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z1943 98),(R u126 Z3003 126),Z4029⟩,⟨Z1038,(R u98 Z2160 98),Z3539,Z4145⟩,⟨(R u18 Z1293 18),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3794,(R u18 Z1293 18)⟩⟩,⟨⟨Z306,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,Z3943⟩,⟨Z818,Z2013,(R (R Z3123 u108 108) u128 128),Z4051⟩,⟨(R u18 Z1088 18),(R Z2299 u61 61),Z3614,(R u18 Z1088 18)⟩,⟨(R (R Z1367 u11 11) u59 59),(R u98 (R u82 Z2577 82) 98),Z3829,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1813 34),Z2878,(R Z3983 u91 91)⟩,⟨(R u82 Z907 82),Z2044,(R u63 Z3272 63),Z4093⟩,⟨(R Z1154 u55 55),Z2336,Z3651,(R Z1154 u55 55)⟩,⟨Z1452,Z2647,Z3861,Z1452⟩⟩,⟨⟨(R u79 Z647 79),Z1898,(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨Z970,(R Z2088 u43 43),Z3410,Z4127⟩,⟨(R Z1229 u96 96),(R u126 Z2374 126),Z3745,(R Z1229 u96 96)⟩,⟨(R Z1525 u62 62),Z2693,(R Z3901 u91 91),(R Z1525 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
