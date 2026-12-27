import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 548871) (lf 1466419) (lf 8255152155) (lf 136349106503696)) (node (lf 114909770817679) (lf 549472143847800858) (lf 132506789404873) (lf 126456051843126)) (node (lf 3959660571) (lf 927851487757353094) (lf 133605898215603) (lf 136354475212896)) (node (lf 319523) (lf 132505178595533) (lf 8658034785) (lf 319523))) (node (node (lf 11208351879) (lf 1548467) (lf 15101304989) (lf 10469269532)) (node (lf 10403111059) (lf 1423171021246398492) (lf 130307900137643) (lf 136351925076026)) (node (lf 86322065875085) (lf 15638012041) (lf 16712114389) (lf 86322065875085)) (node (lf 126456052375686) (lf 1728595) (lf 3195173) (lf 126456052375686))) (node (node (lf 11476787339) (lf 531455546046595094) (lf 15101206689) (lf 11677319203)) (node (lf 3691192343) (lf 106115557171377) (lf 7584210991) (lf 15033172035)) (node (lf 2147696654) (lf 14832738507) (lf 4722911483302723125304) (lf 2147696654)) (node (lf 1433647) (lf 16443482325) (lf 3211591) (lf 1433647))) (node (node (lf 5301723143) (lf 11511308765289750265880) (lf 1892455) (lf 11677646894)) (node (lf 3246879176145877778440) (lf 598083) (lf 132507057856689) (lf 126457662455886)) (node (lf 53330676293661) (lf 14027448463) (lf 16443613373) (lf 53330676293661)) (node (lf 35737416622125) (lf 66526963769431) (lf 3219847) (lf 35737416622125)))) (node (node (node (lf 1204359) (lf 11289920815357025861650) (lf 67076383916058) (lf 102264782405656)) (node (lf 114910844559497) (lf 102816351084699) (lf 136355549880550) (lf 136351656640566)) (node (lf 221203) (lf 5436416071) (lf 133605831098546) (lf 128658296356966)) (node (lf 1368103) (lf 132506252353743) (lf 8657838145) (lf 1368103))) (node (node (lf 13356032135) (lf 1515669) (lf 1843407) (lf 105563585773596)) (node (lf 14161240211) (lf 12685107357) (lf 129758144315562) (lf 12885606464)) (node (lf 121506840682645) (lf 7181295691) (lf 8121147479) (lf 121506840682645)) (node (lf 32438747504683) (lf 133604958691475) (lf 3162407) (lf 32438747504683))) (node (node (lf 13624500363) (lf 101167352135830) (lf 1859683) (lf 548899)) (node (lf 5838659603) (lf 106115490054320) (lf 7449927759) (lf 15436636262)) (node (lf 2214830105) (lf 15906611405) (lf 136905574121688) (lf 2214830105)) (node (lf 495422350444281894) (lf 48934106587159) (lf 3162467) (lf 495422350444281894))) (node (node (lf 96216999387275) (lf 106115288719513) (lf 128108608643239) (lf 128654538260526)) (node (lf 119307280507017) (lf 1679555) (lf 132506990739632) (lf 136353267253326)) (node (lf 88521223381137) (lf 936862535504150670) (lf 16376496316) (lf 88521223381137)) (node (lf 62125695688721) (lf 66526963769369) (lf 100065222246416) (lf 62125695688721)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 6510321741) (lf 113259898847256)) (node (lf 7674638256168252850316) (lf 103366643761306) (lf 1925227) (lf 113262180548666)) (node (lf 102814874558603) (lf 14564270279) (lf 16712114419) (lf 131957099724906)) (node (lf 88859811120682653817520134) (lf 123709085556881) (lf 3227907) (lf 88859811120682653817520134))) (node (node (lf 110511187435657) (lf 2007189) (lf 576514084792107040) (lf 10469687324)) (node (lf 10268876947) (lf 1581245) (lf 16175177963) (lf 128655746220096)) (node (lf 121508719730829) (lf 129206509478091) (lf 7986896951) (lf 121508719730829)) (node (lf 129205167055019) (lf 6241820755) (lf 3350935) (lf 129205167055019))) (node (node (lf 112159850864778) (lf 35737953558569) (lf 133606435250403) (lf 16241279011)) (node (lf 100615582834835) (lf 581699) (lf 1974385) (lf 16107724912)) (node (lf 2214797329) (lf 61028331806795) (lf 1121530463204868280) (lf 2214797329)) (node (lf 97318524510351) (lf 396364601467912214) (lf 3211625) (lf 97318524510351))) (node (node (lf 113811198713999) (lf 16711688377) (lf 127558852821158) (lf 102266795671606)) (node (lf 119309428007049) (lf 1745101) (lf 1990771) (lf 15704342614)) (node (lf 123708011454621) (lf 62128917192783) (lf 1056891) (lf 123708011454621)) (node (lf 106114751783057) (lf 136904298930377) (lf 13087408144) (lf 106114751783057)))) (node (node (node (lf 4764917767) (lf 133603213631667) (lf 15101305045) (lf 128653061865496)) (node (lf 5570256915) (lf 35738222026797) (lf 4501501009324950503466) (lf 126456320278586)) (node (lf 102264984453258) (lf 15638077641) (lf 2007283) (lf 136355548954736)) (node (lf 127005875298439) (lf 132505178546321) (lf 3178773) (lf 127005875298439))) (node (node (lf 2885804043) (lf 31339772796951) (lf 15101305041) (lf 128653330300956)) (node (lf 117108525703317) (lf 576496490458316848) (lf 131957302051020) (lf 13825065027)) (node (lf 8117414155484147122316) (lf 1679437) (lf 2039929) (lf 8117414155484147122316)) (node (lf 128654538793098) (lf 16443416787) (lf 3260741) (lf 128654538793098))) (node (node (lf 5301739535) (lf 66524279136281) (lf 827491) (lf 105564793733166)) (node (lf 100065759912070) (lf 1630403) (lf 4722875450107926216752) (lf 16644595832)) (node (lf 6509830161) (lf 495439944778039310) (lf 1007723) (lf 6509830161)) (node (lf 96768768688270) (lf 1777753) (lf 3277173) (lf 96768768688270))) (node (node (lf 927837190347636870) (lf 1531963) (lf 1908841) (lf 113261912113206)) (node (lf 7969822186296669536392) (lf 98531217785703672605851654) (lf 4501537042520553046066) (lf 126458870415456)) (node (lf 123708011454609) (lf 62128917192777) (lf 1007727) (lf 123708011454609)) (node (lf 105564995960976) (lf 1117015867454554312) (lf 126453501706256) (lf 105564995960976))))) (node (node (node (node (lf 548875) (lf 32439284424723) (lf 8255070235) (lf 85772107743256)) (node (lf 97316510998665) (lf 549471593488007194) (lf 136904835915977) (lf 128655075131446)) (node (lf 237595) (lf 1035937878814244998) (lf 134156727894226) (lf 15435874405)) (node (lf 417827) (lf 114912858316945) (lf 8658034753) (lf 417827))) (node (node (lf 13355835527) (lf 1466517) (lf 14832803997) (lf 95667980976156)) (node (lf 12013723795) (lf 12953559227) (lf 129207851638955) (lf 12885450816)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 2007253) (lf 121506572230805)) (node (lf 3825541159) (lf 5839167571) (lf 3260709) (lf 3825541159))) (node (node (lf 13624270987) (lf 531454995955236886) (lf 123709890961569) (lf 12214255651)) (node (lf 5838675991) (lf 106115557171361) (lf 7449960551) (lf 15033983072)) (node (lf 2147663886) (lf 15906480331) (lf 136905641238745) (lf 2147663886)) (node (lf 61026184060967) (lf 14832803989) (lf 3342667) (lf 61026184060967))) (node (node (lf 43433863536647) (lf 12953526455) (lf 4353927054535982596166) (lf 123156980039726)) (node (lf 88520954929301) (lf 630851) (lf 132507057660081) (lf 128656685744206)) (node (lf 53328528744465) (lf 13893198023) (lf 16443482301) (lf 53328528744465)) (node (lf 35737416622121) (lf 53332287348761) (lf 83572547584016) (lf 35737416622121)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 67075712827418) (lf 105563317338136)) (node (lf 114910844690577) (lf 846779546229620890) (lf 131957033582792) (lf 105565599039546)) (node (lf 221195) (lf 5973352521) (lf 2007157) (lf 131956831289446)) (node (lf 30239724216359) (lf 123709085573265) (lf 3162371) (lf 30239724216359))) (node (node (lf 7305658333200028598407) (lf 2007225) (lf 1835214) (lf 10469531676)) (node (lf 14161436819) (lf 1548475) (lf 129207784521898) (lf 123158187999296)) (node (lf 103914654638221) (lf 5302214667) (lf 8121147447) (lf 103914654638221)) (node (lf 32438747488267) (lf 116562394103954) (lf 3162419) (lf 32438747488267))) (node (node (lf 7453250302387237781643) (lf 101167352037526) (lf 63229100089443) (lf 13825064995)) (node (lf 3691175943) (lf 106115490054304) (lf 7449927727) (lf 15704342595)) (node (lf 2214830097) (lf 14832738445) (lf 136905574121656) (lf 2214830097)) (node (lf 495422350444281870) (lf 65426915254295) (lf 3195235) (lf 495422350444281870))) (node (node (lf 113809185431691) (lf 136902151184567) (lf 128108608413863) (lf 131953073193006)) (node (lf 119307280490633) (lf 1745091) (lf 132506990543024) (lf 15033172054)) (node (lf 106113677893785) (lf 1712209) (lf 16376365244) (lf 106113677893785)) (node (lf 35737416572945) (lf 136904298930389) (lf 102264245534736) (lf 35737416572945)))) (node (node (node (lf 106662426919046) (lf 16308986035) (lf 6510321693) (lf 10201251864)) (node (lf 7674638256168252850312) (lf 846779546229620890) (lf 61030076604459) (lf 12482953274)) (node (lf 85772310036618) (lf 15638012103) (lf 136905641320661) (lf 133056611369066)) (node (lf 100617059360903) (lf 132505178579089) (lf 3326211) (lf 100617059360903))) (node (node (lf 109960827576454) (lf 1098981675520901268) (lf 576514084792041504) (lf 123155772080156)) (node (lf 117108257235091) (lf 12953559197) (lf 132507057873101) (lf 131954281152576)) (node (lf 6936696433977169445004) (lf 129206509461643) (lf 7986798679) (lf 6936696433977169445004)) (node (lf 129204361715851) (lf 7852433429) (lf 3178821) (lf 129204361715851))) (node (node (lf 112160656171146) (lf 35737953558553) (lf 128658297348290) (lf 16643981347)) (node (lf 100615582834823) (lf 614467) (lf 62129856913457) (lf 16241279043)) (node (lf 4362346521) (lf 61028197556239) (lf 8255332459) (lf 4362346521)) (node (lf 97318524477583) (lf 531473140380483606) (lf 3342701) (lf 97318524477583))) (node (node (lf 113811198697611) (lf 16711622809) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 6789122479188201341064) (lf 116561924391106) (lf 67627817787443) (lf 16107044950)) (node (lf 106113677861009) (lf 53331750412305) (lf 1056887) (lf 106113677861009)) (node (lf 132504104607919) (lf 123709622395033) (lf 113259361976336) (lf 132504104607919)))) (node (node (node (lf 11208302727) (lf 133602945163411) (lf 123709890928797) (lf 131951596797976)) (node (lf 10134659219) (lf 35738222026781) (lf 4501501008774590709802) (lf 128655343566906)) (node (lf 1286173) (lf 14027399305) (lf 16443662549) (lf 136355683172466)) (node (lf 100067236438150) (lf 132506252353681) (lf 3277077) (lf 100067236438150))) (node (node (lf 5033287691) (lf 65424633258023) (lf 15101304993) (lf 131951865233436)) (node (lf 14295441557) (lf 576496490458316832) (lf 7584211051) (lf 13826023502)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 4722911483303528562776) (lf 8117414157133615890572)) (node (lf 128655344099466) (lf 14295916693) (lf 3293509) (lf 128655344099466))) (node (node (lf 43433863553039) (lf 35737953443865) (lf 860261) (lf 11677491246)) (node (lf 100065692762246) (lf 1663171) (lf 4722875450107926020144) (lf 13825130574)) (node (lf 6510092321) (lf 495439394686681102) (lf 8255266875) (lf 6510092321)) (node (lf 96768768655502) (lf 53332287348821) (lf 3309941) (lf 96768768655502))) (node (node (lf 1187857) (lf 32439015923739) (lf 66528037642343) (lf 12214517814)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 4501537042520552914994) (lf 128657893703776)) (node (lf 1008894837687255184) (lf 53331750363153) (lf 974959) (lf 1008894837687255184)) (node (lf 131954281685166) (lf 1008925627771322520) (lf 128652524994576) (lf 131954281685166))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878470707) (lf 67076383981642) (lf 95667712540696)) (node (lf 114908697043081) (lf 103916399648939) (lf 136905372803273) (lf 131953610063926)) (node (lf 32437539397651) (lf 1035941177349128326) (lf 134156727894194) (lf 16241279077)) (node (lf 811043) (lf 132505178595529) (lf 8657969249) (lf 811043))) (node (node (lf 11208417415) (lf 2007219) (lf 14832738461) (lf 100066027552796)) (node (lf 14161207443) (lf 106115557187741) (lf 129758144512202) (lf 13087801408)) (node (lf 103914386186381) (lf 1663051) (lf 8121147507) (lf 103914386186381)) (node (lf 7046897705) (lf 7718232147) (lf 3309861) (lf 7046897705))) (node (node (lf 11476885643) (lf 100617327796375) (lf 123709890896033) (lf 12482723875)) (node (lf 47832447000599) (lf 106115557105825) (lf 7449960527) (lf 827459)) (node (lf 1745010702) (lf 14832771277) (lf 136905641107641) (lf 1745010702)) (node (lf 61026184060943) (lf 16443416725) (lf 3244369) (lf 61026184060943))) (node (node (lf 5301985295) (lf 12416639129) (lf 4353927054535982596134) (lf 11677769774)) (node (lf 101715631349911) (lf 11953940565911115726914) (lf 132506789224625) (lf 131955220676686)) (node (lf 53330676293657) (lf 13893197967) (lf 15906611389) (lf 53330676293657)) (node (lf 35737416622097) (lf 66526426882121) (lf 85771570872336) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 12282388627) (lf 1810525) (lf 10201096216)) (node (lf 7674566190327676371080) (lf 103366643826858) (lf 136355080093896) (lf 12482797626)) (node (lf 483355) (lf 7047028745) (lf 1675403390463279188) (lf 133056342933606)) (node (lf 30239724199943) (lf 132505178595473) (lf 3187075) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 1548437) (lf 1843297) (lf 13087506460)) (node (lf 1243039678521843730) (lf 12685107357) (lf 1941613) (lf 12885729344)) (node (lf 121508719763613) (lf 7181262859) (lf 7986896999) (lf 121508719763613)) (node (lf 58827831894059) (lf 133055068520594) (lf 3211577) (lf 58827831894059))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 106993846205060452603936802) (lf 704547)) (node (lf 5838659591) (lf 106115489988768) (lf 7449731119) (lf 15705071722)) (node (lf 4362346525) (lf 15906480269) (lf 136905573990584) (lf 4362346525)) (node (lf 495422350444249102) (lf 65426781003799) (lf 3309923) (lf 495422350444249102))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 127008828350631) (lf 133052584837166)) (node (lf 119309428007061) (lf 1679561) (lf 132506722107568) (lf 827478)) (node (lf 123705863938201) (lf 53331750412365) (lf 15839494332) (lf 123705863938201)) (node (lf 62126769446953) (lf 123709622493337) (lf 105562780467216) (lf 62126769446953)))) (node (node (node (lf 2617319431) (lf 16308920467) (lf 53332555767837) (lf 123155503644696)) (node (lf 7674638256168252833928) (lf 102816283967642) (lf 4501501009324950700106) (lf 123157785346106)) (node (lf 102265051635858) (lf 13490512009) (lf 16712114419) (lf 136355146301546)) (node (lf 127005875364007) (lf 132506252353737) (lf 3350935) (lf 127005875364007))) (node (node (lf 109961364447366) (lf 1499191) (lf 576514084523606048) (lf 10469810204)) (node (lf 10537312403) (lf 1548445) (lf 15906726093) (lf 133053792796736)) (node (lf 8117288054694580748428) (lf 927853687049044106) (lf 7986798647) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 14564368595) (lf 3195205) (lf 129205167022219))) (node (node (lf 1171471) (lf 66524816023607) (lf 133056343859394) (lf 100067235512366)) (node (lf 83573018345606) (lf 680003) (lf 62129856716849) (lf 16241942642)) (node (lf 6509830169) (lf 495439944778072134) (lf 1007731) (lf 6509830169)) (node (lf 96218744414351) (lf 531473140380385302) (lf 3211631) (lf 96218744414351))) (node (node (lf 113811198697607) (lf 136902151184537) (lf 127558852591782) (lf 12214362166)) (node (lf 7969714099905612644488) (lf 1630279) (lf 64329148424243) (lf 16241279062)) (node (lf 123705863905425) (lf 62127843434513) (lf 1056879) (lf 123705863905425)) (node (lf 132503030849681) (lf 136904298930329) (lf 9664380944) (lf 132503030849681)))) (node (node (node (lf 13355786375) (lf 133603213598867) (lf 15101305037) (lf 133051108442136)) (node (lf 10403094675) (lf 33539064438813) (lf 130307900334283) (lf 131953878499386)) (node (lf 103914654638235) (lf 15638143177) (lf 16712114389) (lf 103914654638235)) (node (lf 126456052433063) (lf 8265082710607389065360) (lf 3293461) (lf 126456052433063))) (node (node (lf 10403029131) (lf 531455546046693414) (lf 15101272273) (lf 133051376877596)) (node (lf 954848893111279762) (lf 576496490458251296) (lf 7584211047) (lf 704579)) (node (lf 17593931055118) (lf 7315497035) (lf 4722911483303528562744) (lf 17593931055118)) (node (lf 1053944579064422538) (lf 14832836821) (lf 3342661) (lf 1053944579064422538))) (node (node (lf 3154239499) (lf 66524816023593) (lf 893029) (lf 13087653934)) (node (lf 1253401) (lf 1728707) (lf 4722875450107657584688) (lf 123159127523406)) (node (lf 35736342732817) (lf 14027448523) (lf 1007675) (lf 35736342732817)) (node (lf 96218677297294) (lf 66526426882133) (lf 3252619) (lf 96218677297294))) (node (node (lf 79724190736521) (lf 549472143847866410) (lf 108807456308923179341512744) (lf 123157516910646)) (node (lf 7969822190145161560200) (lf 113812943986823) (lf 4501537041969656250418) (lf 131956428636256)) (node (lf 1008911880453062800) (lf 62128917192721) (lf 70376932425838) (lf 1008911880453062800)) (node (lf 131953275027600) (lf 1117012018828214424) (lf 131951059927056) (lf 131953275027600))))) (node (node (node (node (lf 1138823) (lf 11289920813158002606098) (lf 67076383981594) (lf 100065759117336)) (node (lf 114910844559501) (lf 103916399648923) (lf 1117024664621465800) (lf 133053121708086)) (node (lf 3959660571) (lf 1646665) (lf 134156727763122) (lf 16643981413)) (node (lf 1315106069726691362) (lf 114912858284177) (lf 8657969217) (lf 1315106069726691362))) (node (node (lf 13355901063) (lf 1548473) (lf 1008927826794610844) (lf 102265050841116)) (node (lf 12013756563) (lf 12953559227) (lf 129758144512170) (lf 113262583201856)) (node (lf 121506572230797) (lf 5302231115) (lf 8121147495) (lf 121506572230797)) (node (lf 1400875) (lf 5839151123) (lf 3326245) (lf 1400875))) (node (node (lf 13624369291) (lf 101167352135846) (lf 1013430876934635680) (lf 12885426211)) (node (lf 3691175955) (lf 106115288670369) (lf 7449960495) (lf 15435874371)) (node (lf 1318945) (lf 15906513101) (lf 136904835801273) (lf 1318945)) (node (lf 61026049810447) (lf 9003002018649834406036) (lf 3318163) (lf 61026049810447))) (node (node (lf 81605370723237347941498886) (lf 16711622839) (lf 128108608643271) (lf 126455514972206)) (node (lf 119307817394327) (lf 1646787) (lf 132506990739664) (lf 133054732320846)) (node (lf 53330676293649) (lf 13893165199) (lf 16376496348) (lf 53330676293649)) (node (lf 62126769446959) (lf 66526426882073) (lf 95667175669776) (lf 62126769446959)))) (node (node (node (lf 1597579) (lf 16308953267) (lf 6510321749) (lf 13087473688)) (node (lf 7674638247921714299016) (lf 103366643826842) (lf 136355549880520) (lf 13087752250)) (node (lf 102814874558611) (lf 14027399367) (lf 1675405039932047444) (lf 136354877866086)) (node (lf 56628540203047) (lf 132506252353741) (lf 3195139) (lf 56628540203047))) (node (node (lf 110511187370119) (lf 2007229) (lf 576514084792107088) (lf 113260167282716)) (node (lf 86321931657363) (lf 12953559197) (lf 13429734148748914294828) (lf 126456722931776)) (node (lf 121506572181645) (lf 99740291179273090748661770) (lf 7986896983) (lf 121506572181645)) (node (lf 102816082649227) (lf 1744981) (lf 3277117) (lf 102816082649227))) (node (node (lf 112710479126669) (lf 1515577) (lf 106994141370980030466244642) (lf 15435874339)) (node (lf 5838921751) (lf 106115221553312) (lf 110620845065368920025317422) (lf 16107044931)) (node (lf 6509830173) (lf 1695823) (lf 136904768684216) (lf 6509830173)) (node (lf 97318524510375) (lf 531473140380483654) (lf 3178857) (lf 97318524510375))) (node (node (lf 113809185431687) (lf 12953526425) (lf 127558852821190) (lf 136351119769646)) (node (lf 119309428072601) (lf 1745097) (lf 1085497268139327664) (lf 15435874390)) (node (lf 106113677893777) (lf 53331750412361) (lf 134156258083004) (lf 106113677893777)) (node (lf 62126769446929) (lf 136903762026649) (lf 9664225296) (lf 62126769446929)))) (node (node (node (lf 2617368583) (lf 102816619585683) (lf 53332555702301) (lf 126454038577176)) (node (lf 3422724115) (lf 1548349) (lf 4501501009324950700074) (lf 12483076154)) (node (lf 102265051635850) (lf 14564335817) (lf 16443662549) (lf 133057014022256)) (node (lf 127005338427527) (lf 123709085524113) (lf 3244303) (lf 127005338427527))) (node (node (lf 1138699) (lf 31339772796967) (lf 15101305049) (lf 126454307012636)) (node (lf 10537345173) (lf 1581121) (lf 16175177933) (lf 136352327729216)) (node (lf 8117414157133615939732) (lf 1053954476615417994) (lf 7986667575) (lf 8117414157133615939732)) (node (lf 102266259726474) (lf 14832804051) (lf 3227973) (lf 102266259726474))) (node (node (lf 3154255887) (lf 66524279136297) (lf 133056612294850) (lf 102266258800686)) (node (lf 100065759912082) (lf 811075) (lf 4722875450107926216784) (lf 16643981379)) (node (lf 4362346513) (lf 495439944778072078) (lf 8255332411) (lf 4362346513)) (node (lf 96768768688294) (lf 531472590289027094) (lf 3285391) (lf 96768768688294))) (node (node (lf 927820697673220230) (lf 1116998273120780440) (lf 127008761233574) (lf 13087719478)) (node (lf 7969822190145161576596) (lf 56630687948871) (lf 4501537042520553046098) (lf 16643981398)) (node (lf 123708011454617) (lf 62128917192781) (lf 1007735) (lf 123708011454617)) (node (lf 132504104607889) (lf 136903761928345) (lf 123154966773776) (lf 132504104607889)))) (node (node (node (lf 10134610055) (lf 1515699) (lf 123709890863261) (lf 136349643374616)) (node (lf 14161191059) (lf 35738221912093) (lf 130307900334251) (lf 133053390143546)) (node (lf 121506840682651) (lf 14564270217) (lf 2040053) (lf 121506840682651)) (node (lf 126455515504774) (lf 8855446076609772716176) (lf 3178789) (lf 126455515504774))) (node (node (lf 10403045515) (lf 531455546046693398) (lf 15101272225) (lf 136349911810076)) (node (lf 1237015) (lf 576496490189815840) (lf 7584211023) (lf 1597526)) (node (lf 2147696662) (lf 14027432139) (lf 4722911483303528431672) (lf 2147696662)) (node (lf 4094009387) (lf 16443449557) (lf 3162439) (lf 4094009387))) (node (node (lf 3154239495) (lf 66524816023577) (lf 958565) (lf 113261375242286)) (node (lf 3246879176145877778452) (lf 1859779) (lf 132507057856721) (lf 13825253454)) (node (lf 53328528777233) (lf 14027448519) (lf 16443613405) (lf 53328528777233)) (node (lf 1450033) (lf 53332287348809) (lf 3187075) (lf 1450033))) (node (node (lf 97316511015053) (lf 549472143847866394) (lf 136905372803303) (lf 12214640694)) (node (lf 1269787) (lf 127007486173319) (lf 134706483716307) (lf 133055940280416)) (node (lf 1008911880453030032) (lf 101553310987325458780586000) (lf 8658034801) (lf 1008911880453030032)) (node (lf 131954281685136) (lf 6241804315) (lf 133050571571216) (lf 131954281685136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c760f481ef0cb1 0x1c742f381e70bd9 0xdc425f83548e3b 0x12f425f86e086ab) (w 0x1c8618b82f28e3f 0x1372391c52708c5 0x130433347258e3a 0x132c33547278e16)) (q (w 0x72a393c727097a 0x79415f472980ae 0x1cb6086813e8e57 0x11ba397c6a102b6) (w 0x56c21a473188a2 0x1cd60f784dc8e67 0x8f239bc55d0af9 0x624232473984aa))) (q (q (w 0x93239ec2470e77 0xb7c252473f8e76 0x10d23a1c2db0e83 0xe1c179474582ce) (w 0x6c40ee47478706 0x34c0c9824a8e93 0x1d361b584348e97 0x1cb23a7c1e7057d)) (q (w 0x1d4e0ad8751819e 0x1d561be81630869 0x1d5e29385290ddd 0x1d6625d84c30e15) (w 0x1d5c38785330ded 0x1d6e08681408eaf 0x14a4330475d82b6 0x14dc344475f8cde)))) (q (q (q (w 0x14ac33d47618a52 0x1a023b1c7610dee 0x1c3a3b2c5270a56 0x1d963b286890a6a) (w 0x72a392c47b0e49 0x55c2fb4767835a 0x874009476982b6 0x16ae2ef85aa8ed7)) (q (w 0x81e0c382070b3e 0x1db6189846b0919 0x12a23b7c47b0a81 0x50a021c1d90086) (w 0x139a3b8c1550182 0x17742db47738962 0x1dd60ca84708b6f 0x196433986af08fe))) (q (q (w 0x141a3bbc6b70d66 0x12c425247798a22 0xacc156868a8ef7 0x1dfe24285488efb) (w 0x4a3c0c2ad051d 0xacc09d47838d7e 0xab434a47858842 0x1a2c2c486948f0f)) (q (w 0x1e2e35280128f13 0x4a3c6c6c30025 0x5c43c2478f8d1e 0x1e4620c82f28f0b) (w 0x10a436d4793883a 0x45c00681148f2b 0x45e05080da822b 0x1e5e35485370ce5))))) (q (q (q (q (w 0x1bda3ccc6770025 0x1e6e354867b04aa 0x1a223cec1950499 0x1e7e33e867b07c2) (w 0x19f435582550e01 0x16b42f085a08f43 0x14a438045a1830e 0x9b412445ad8dd6)) (q (w 0x1e962d982e48f47 0x1e9e34985290d41 0x169a3d4c3f50ec5 0x15322cac1870b2a) (w 0xa9c14745a78a22 0xa3c022828c8f57 0x1ebe25b84e68f5b 0x1ad23d8c1b10951))) (q (q (w 0x1ada3d9c6b70a4a 0x1c023dac6730a56 0x1ad23dbc67d0a56 0xb223dcc6a90a5e) (w 0x144428247bb83e6 0x1efe22884a68f7b 0x1ada3e0c5110a91 0x1bba3e1c57f0b0e)) (q (w 0x1c023e2c6f308fe 0x1ada3e3c57f0b0a 0x1c023e4c6ab0b02 0x1f263e485890b06) (w 0x1f2e33e85810d11 0x1f36333847f0cd5 0xb2c1fa822f0a99 0xc0a3e7c26902ee)))) (q (q (q (w 0x88412347d185b2 0x15642ae869a8fa7 0x1b2425e86d08fab 0x1f4e0ca87d28faf) (w 0x7723ecc19508e9 0xa6c31b47db832a 0xa6c34f47dd8d32 0x6bc0ee47df8c7a)) (q (w 0x1f8e1d286b48fc3 0x1f9632c84cd0d4d 0x1f9e16c82df08ed 0x4a130c5a104c1) (w 0x132437745a18cba 0x1aec00947e98db6 0x1fb608186328fd7 0x1fbe03981af03b1))) (q (q (w 0x13ac27483190919 0x130c25e87108fe3 0x14cc29686f48fe7 0x1bf42c087188feb) (w 0x82c14647f78f8e 0x9223fdc2a30ff3 0x13b23fec0d1042e 0x19aa3ffc317063a)) (q (w 0x19a2400c711098e 0x200640084c10976 0x3c02384a908ad 0x19841f0866e9007) (w 0x198c26386fa900b 0xe142408322900f 0xbbc178839e9013 0x203614786949017)))))) (q (q (q (q (q (w 0x9fa407c3e70a7d 0xfa429f4811840a 0x87c113828e9027 0x205e1028242902b) (w 0x167c40cc5df0b15 0x1240dc187000a 0x204a2c5c58d0b16 0x69c140458d84b2)) (q (w 0x20763cd82ba9027 0x8fa40fc1df0579 0xa5c15d48218402 0x20960c482409047) (w 0x187a413c1df057d 0x19ba414c25304aa 0xbca415c6a1035a 0x95415f482d870a))) (q (q (w 0x20c625884a6905f 0xaea419c50b09f1 0x6c40ec48358536 0x8f6102823c906f) (w 0x20e628582970ad5 0x1b6241dc4b10acd 0x73241ec6a504aa 0x30411f483f831e)) (q (w 0x210e102823e9083 0x21162b6822f0acd 0xaf2423c48109cd 0xa9c2b54849852e) (w 0x213628e856a9097 0x213e33581e50bf9 0x213a428c3e70a81 0x213a429c1c103ce)))) (q (q (q (w 0x96435b484f8e3a 0x215e17d846e90ab 0x139a42cc3bd05e5 0xfc4179485b891a) (w 0x217e1db82f290bb 0x13ea430c28f0d15 0x11ec26c44fb840a 0x2196245854890c7)) (q (w 0x772433c1df09b9 0x112424a48698366 0x21b60cf824c90d7 0xb32437c50b0a7d) (w 0x16ca438c2cf044e 0x16ce17280051032 0xbca101c2031035 0x8641264819872a))) (q (q (w 0x21ce23d84dc9037 0x17d443ac1e90399 0x21e610c829490ef 0x159a43dc2970ad9) (w 0x41c318487d877e 0x22061be843490ff 0x86414782270491 0x22161e085029107)) (q (w 0xaea443c29b0579 0x15c2f448898ae2 0x3fc09f488b8caa 0x1636295858c911b) (w 0x1422447c0c3027d 0x83412448918432 0x2256292857c9127 0x157444bc3a5080d))))) (q (q (q (q (w 0x226e22885029133 0x153244ec101111d 0x160c15d489f844e 0x228e2c3857c9143) (w 0x13b2452c50b0a75 0x5ac16548a788fe 0x22a6086840882d7 0xdfc17285b70b89)) (q (w 0xe9c1d185b286ff 0xfcc1f682f2874f 0x17161f5885c8b6f 0x102240cc38f1031) (w 0x21762ac83290206 0x22ae112822f0519 0x4fa456c0590281 0x56c0a048af8202))) (q (q (w 0x22ce266857c9163 0xcbc2c985b10b85 0x894284432f800a 0x83c28245938a06) (w 0x170e28b82f28b63 0x22d6228851b0a05 0xf5245bc2b10595 0x40c09f48b9818a)) (q (w 0x22f602c81429177 0xdac1ba84ed0cd5 0x230610f854c917f 0x15fc461c4b10cd5) (w 0x231e2c288c2918b 0x141a464c2b30595 0x9bc45b48cb9182 0x55432c8605119b)))) (q (q (q (w 0x10c2467c14702b6 0x33c09f48d18826 0x2356216842a91a7 0x230e391847b1185) (w 0x10c246bc7370cad 0x11e423148d987d2 0x2376299857c91b7 0x188a46fc40d0861)) (q (w 0x112446148e1829e 0x171446386629187 0x19bc28985071182 0x233c39648c7918a) (w 0x19842148663019e 0xbc432e88c691c7 0x2396264857c918f 0x1cb432b48e78cce))) (q (q (w 0x23ae156862291d3 0x23be2b588ed8826 0x30c0aa88e90862 0x23c607f888e91d3) (w 0xef433188e90c09 0x23041ec85c507de 0x197428985070cc2 0x83c28348e985e2)) (q (w 0x23ba47ac51711e7 0xa940b548ef881a 0x196431188f784de 0x5540ad814f0c0a) (w 0x195c28b88ef0862 0x201447a865511c6 0x140a471c4290cc6 0xb92461c5171186))))))) (q (q (q (q (q (q (w 0x238421845bd8b7a 0x23be159816a91c3 0x132433082f71185 0x23a433788e30cbe) (w 0xa423848c38cce 0x22d446388c291c7 0x231e0a3813e9187 0x19ac393847b0e45)) (q (w 0xdac21948e98cce 0x23e626f854891eb 0x23a247dc1590869 0x59421848fd8892) (w 0x23a417b865e91ff 0x240e136854c9203 0xda2482c1770595 0x940cf43038606))) (q (q (w 0xf52483c2470492 0x242e30289098186 0x197446184b505e5 0x243608684069187) (w 0xf3a487c3b910c9 0x1714487491185ee 0xc94202490f85e6 0x199c29986609227)) (q (w 0x15741558656922b 0xee41db856b0afa 0x19742c284b505e6 0x2454393866b1186) (w 0x111c0ba85e6922f 0x10a432f836b117e 0x181426b84d903be 0x121c23d83cf07ce)))) (q (q (q (w 0x243c1da83b70cde 0x12b432e84b505e6 0x1c9c33588c30742 0x10a432f82f7122a) (w 0x199c48b86630cc2 0x19bc25a890e890f 0x245c3318487118a 0x10c2243c8c30cba)) (q (w 0x12c424348bf900a 0x23161b8842e890f 0x16c2487c0a50491 0x227c2b545b18a2a) (w 0xbcc1da83b7113f 0x197446184b50a22 0x11c40148300922f 0xbfc23b491988de))) (q (q (w 0x2476247846e9237 0xf3a48fc10d0501 0xe84330875f100a 0x245c48e82f51186) (w 0x2462461c48708a2 0x245c32e8429091e 0x230c331848708a2 0x230e23f8548890f)) (q (w 0x159a243c4b1090d 0x30409f49178a22 0x198c3c989169243 0x15f2491c65d0b0a) (w 0x145447949258e4e 0x1c020830291e7 0xa1446281b70cbe 0x10741ec84a90cc6))))) (q (q (q (q (w 0x21942068341068a 0x144448b85690a0e 0x197417984871246 0x16ec17249278cd6) (w 0x24ae22485029253 0x140a496c2f70e45 0x149c2bf8449114a 0x23a4335866708f6)) (q (w 0x14ea474c65f05ee 0x24be23d85270afe 0x229428382850ad1 0x15fc19884a911ae) (w 0x2014474847b0a4e 0x19bc393866b0cce 0x113c39148a58cc2 0xb942dd85c70b9a))) (q (q (w 0x142c49783e507ba 0x197c17b87930ace 0x196c45286630852 0x124427886650c82) (w 0x19bc23d87270672 0x249c33086670cd6 0x16ee243865d05e6 0x141c320c2210ad1)) (q (w 0x10fc16547238a22 0x1c8e2438722914b 0x43408188eb0cad 0x1642b6814111af) (w 0x160421748e982b2 0x198c47485e691d7 0x20641a283930cbe 0x121c391885b0702)))) (q (q (q (w 0x16ee2dd865d05e6 0x22a2391c0cf047d 0xbdc23148a98aba 0x141c243864091d3) (w 0x10c2493c5bb0a26 0x12419a493182b6 0x159a499c4a7094a 0x24de28b89358832)) (q (w 0x140a49cc5810cc6 0x23f633382f711fa 0x23ac49dc40d0acd 0x201447e885b06d6) (w 0x19bc32f89350cc6 0x108c47048eb8cc2 0x201449c8567081a 0x19bc47584290cc6))) (q (q (w 0x145c24385bb124e 0xa9414745bb8b76 0x23ae3c9856691c3 0x16ea47ec285036d) (w 0x23f42b648b5916a 0xd043df85090092 0x129432e88b505e6 0x16ee2dd848708a2)) (q (w 0x19ba45ac47f09cd 0x94c15f48fd8a22 0x9240128246924f 0x248c2bf866e9273) (w 0x115616f84549247 0xc121d5c2dd0755 0xb64180430585b2 0xcd616d83348603)))))) (q (q (q (q (q (w 0xcda1d6c2dd0759 0xadc427433785b6 0x11f622d847c909f 0x1cca286c45f0a19) (w 0x117c28747338b12 0x8260c1820888bf 0x64222ec45d095d 0xb4417c41818302)) (q (w 0xbe60c2844c8323 0x20220c2c185089d 0x16042c6444d85f6 0x12be2c28754889f) (w 0x81a287c5851101 0xb043e941838306 0xb06169832e840f 0x10c2197c4bd0e49))) (q (q (w 0xb541d3458d8b12 0x1c961f188b8874f 0x123aac5370af9 0x1644002458f8b1e) (w 0x16462cf8186800b 0x61a2cfc5a3030d 0x16d417241878b4a 0xb962dc82e48b47)) (q (w 0x1722267c5d5099d 0x177c2df45a58bbe 0x16a62ef85a88b6b 0x163a2dcc5e10b95) (w 0x17842d1458f8bc2 0x162ee80048b47 0xb922cfc5d70b3d 0x171c2ce42e58bae)))) (q (q (q (w 0x16fe2e389288b3b 0x61217cc2d705f1 0x116417c418585ae 0x61622c818485af) (w 0x4a17cc2df08a5 0x1b24009445985be 0x172636a80128b8f 0x4a2e5c6d10025)) (q (w 0x1b6400945d58c5a 0x177636680128baf 0x1ce22efc5f10025 0x15fc19745e18a56) (w 0x17c60228802865f 0x22b239cc1491139 0x14dc39247d382b2 0xbcc1dc88ea9007))) (q (q (w 0x202632e84870b76 0x2206243865d11d5 0xf761f283dd0b7d 0x199c33084291201) (w 0xf942e6818487cb 0x1994335892f07ba 0x19bc33386610cb6 0x129419f851110b6)) (q (w 0x13c4440850b09fe 0x202419c84870922 0x33c1eb41858b76 0x8ac12443dd8caa) (w 0xc0428284770336 0xeac00480a50156 0x124214833505e2 0x61422887bf094a))))) (q (q (q (q (w 0x15f20c2c4870b76 0x15642be43e58986 0x20261a484ea89ff 0x15fc33584b711d5) (w 0x12dc42d48818cba 0x240602281b8913b 0x21b600480a510d9 0x3405481b90529)) (q (w 0x24f6086827e9253 0x19aa49fc3290815 0x248e1a3838f1246 0x19aa4a0c10311a5) (w 0xedc442489d913a 0x14141dc8508910b 0x198429983e49287 0x61433485590cce))) (q (q (w 0x15ac46b840a928b 0x221428b85030742 0xca432e845305e6 0x19a42ac84290cbe) (w 0x15fc44e4947830a 0x114c28188fd0a72 0x251c49181850cba 0x21b41ee489d928a)) (q (w 0x22741d083ab0156 0x14cc17b894705e2 0x199c21486610cbe 0x21b626284fe87bb) (w 0x15f244ec8010af9 0x1d7c2be48fd898a 0x251e294857c928b 0x24d24a4c25f0575)))) (q (q (q (w 0x3341d3494b8972 0x253e47e8668929b 0x102c24a83a11255 0x15ac49a88d7095a) (w 0x197417987930a2e 0x10a432f8329098a 0x24ae0c286690ab2 0xeaa4a8c0a50755)) (q (w 0x66412549538156 0x255e2ac894492ab 0xb2a413c82709d5 0xe84283495984de) (w 0x2464256886a92b7 0xa32435c47f09ce 0x223a4aec28f1202 0x1814311895f8206))) (q (q (w 0x25860a3817702e2 0x10a432f84c512ad 0x223a4abc1850cd2 0xacc31189638292) (w 0x259e0a9888e92cb 0xfd430289650cb2 0x235c1a38661088e 0x255c48b85110ad6)) (q (w 0x19624b4c92b083a 0x153412782c31046 0x15ac4b48147087e 0x24ac20e89570a22) (w 0x255e153856c9047 0x15f24b4c0cf0285 0x19743c9496b8ab6 0x24ac28c888092db)))))))) (q (q (q (q (q (q (q (w 0x5dc22348819046 0x235c4b2860507ea 0x161c32c85110ad6 0x25b4411892b1246) (w 0x2596440866f0cc2 0x19bc4b2886b0cd5 0x10a432f83291102 0xf740c286690cba)) (q (w 0x24ac49185750ae2 0x52c45641859046 0x21ae22484f69047 0x101a3c8c65d0f21) (w 0x130c4744881820e 0x248e2aa857c91d3 0xf4a26bc4ad09ad 0x25961f3892b8186))) (q (q (w 0x15ac31183c5026d 0x235e07f88d70206 0xb2c4b6c22b0ad5 0x25c62aa889492df) (w 0x10a432f8973897e 0x614336866b0cde 0x25de25f857c92eb 0x4a4bcc5251255)) (q (w 0x97c3b7497b8042 0xa8c4ac476f8cce 0x25fe28584f692fb 0x52c0a049818892) (w 0x235c15986231307 0x197c02c865d05e6 0x111c214839b0bce 0x259430289590f22)))) (q (q (q (w 0x19b42928661074a 0x235c0a04985830a 0x19640ab865d05e6 0xe6c2f38059130a) (w 0x1e4421484470cbe 0x25e246bc9750cde 0x19b433083a507b2 0x235c1f68605030a)) (q (w 0x235e337865d05e6 0x1644bac1030281 0x5b42f3862312f3 0xf9c302898582ea) (w 0x51c4c24987828e 0x262449586049313 0x197c29283a5130e 0x61433686610852))) (q (q (w 0x261e1d289109257 0x235e337892b11ad 0x15f224ac44b0929 0xe841e9492b8aa6) (w 0x262e12782be9313 0x4f24c6c5570af9 0x19aa09ec0590206 0xe9427b498f92ee)) (q (w 0x264e113856a9323 0x263a4cac51d113d 0x30c0a149978aaa 0xfac3c889949333) (w 0x1e4632e82f311ae 0x159a46bc52f0af9 0x234a4cdc51d0972 0x2fc09f499d81fe))))) (q (q (q (q (w 0x26862aa8404933f 0x268e152826902d5 0x149425a84b71139 0x1e440c2866d0cde) (w 0x21140c2866d0aaa 0x12924d2c791083a 0x5842c649a78682 0x244e48984a49353)) (q (w 0x23b620688ed0ad9 0x20ea462c8c50cd5 0x12c442249ab8a32 0x6960d2847c935b) (w 0x11f6258840d1089 0x26be211842505e5 0x196415989b18ada 0x19740a7815b0c46))) (q (q (w 0x26d611885689367 0x244a4dbc3a10809 0x244e2dd84510742 0x21f24dcc2f107f1) (w 0x26ee1fc887d877a 0x5ae159826f02d5 0xb324dec225051d 0x270615989bf83ee)) (q (w 0x139a4e1c2b30cb1 0x13a24e2c313061e 0x9224e3c4eb0632 0x12dc17949c984ca) (w 0x273622884a49397 0x14124e7c2b50ad9 0x274e10789d18a32 0x69429f49d588a2)))) (q (q (q (w 0x56c15d41a58a76 0x11dc189847093af 0x276615382908627 0x276e2838563051d) (w 0xf3a4eec24f0575 0xd0449949df8aee 0x10aa4f0c451139a 0x279621689e3869e)) (q (w 0x279e14a82210521 0x27a618b831d0ee5 0x27ae28c82130a09 0x44414849ed88a2) (w 0xa3a4f8c1b513df 0xfcc48549f3911a 0x2ac494490b87b2 0x27d6480828e9253))) (q (q (w 0xbdc33487310ccd 0x1641ab83590652 0xe5c18c830f0bce 0x30c45e435786d6) (w 0x27e630285e713ef 0x11524b9c9730cd5 0x12c43b989330902 0x19741ca894f13f7)) (q (w 0x2694176866f0a4a 0x27943318555069e 0x19b433789730cda 0x269610c824692e7) (w 0x27f615388670599 0x1dca3b7c76f0cd5 0x131433386690902 0xe544a289ff8992)))))) (q (q (q (q (q (w 0x27943318973030a 0x112449686669403 0x111c49989e108f2 0x19a44f484b10ee6) (w 0xe544ff8a010ab2 0xbb4337834f0cba 0x198c3308973030a 0xd5c0c2492d93ca)) (q (w 0x19ac25f894486af 0x12fc1ab4945925a 0x199c17b890a86af 0x614188831d0e62) (w 0xd5e1ab84469217 0x140c282821d0755 0x27fe4f084510abe 0x1dbe30283e70edd))) (q (q (w 0xcbe2f38375065d 0xeac07a822313b5 0x1c00480270226 0xbbc0188323060a) (w 0x1964197876f060b 0x27fc33384890872 0x108432e834f05de 0x195c334890b06ae)) (q (w 0x25142ac866f0aba 0x19843af892d0cd6 0x27943318973030a 0x179c1ba89fc865f) (w 0x18122f3c66b097e 0xcbc2f3830512c6 0x27fc333847b0912 0x108421c86230206)))) (q (q (q (w 0x195c334890b06ae 0x19ac4a2855d0ab2 0x1974330875f125a 0x614177866f069e) (w 0xcbe4f2866312e6 0x28042ac89ab0cd1 0xd5e3af898f12e6 0x51c4f289850cc5)) (q (w 0x100c44745e7865e 0x15dc197814707a6 0x1814061866f07ce 0xd5e33083570bce) (w 0x198c1ab843b065d 0x12c4413432f93ca 0x179e0fb82ce86af 0x1d7e333852d11c9))) (q (q (w 0x66a3b7c26b0591 0x2396238846f0052 0x242e126821f0495 0x502496c3d90a99) (w 0x12cc252494581fe 0x261624282f292e7 0x24624d5c48308dd 0xbca4edc46f0622)) (q (w 0x1c824f2c3f707de 0x139a390c3bd068a 0x147c41d49fd8966 0x139c4d9874c93ff) (w 0xf64258847f13d2 0x147c133854a8e9b 0x2806155856a9367 0xa5c4eb4a038a3e))))) (q (q (q (q (w 0x281e491866c940b 0x1484504c2670a99 0x2836105828e9417 0x147c4614a0f8552) (w 0x284e16b897e9423 0x15aa50aca11065d 0x286628f8a17856a 0x286e20684130c46)) (q (w 0x27fa4cbca15132d 0x12c425289330682 0xbc43c849ff8cba 0x12fc3e6479185de) (w 0x14bc4cb47cd8992 0x31432a49978cda 0x14bc4cb88e6942b 0x1dca4cbc66d0aaa))) (q (q (w 0x12fc5034a1d9032 0x265e4cb8660940f 0x92a50fc51f0a91 0x11fc4624a2188d2) (w 0x288e1ec858c918b 0x1982512c20b0491 0x2882513c66d0a5e 0x1f342be4a218a8e)) (q (w 0xcbc3368a298aaa 0x281c3a6866a9457 0x276a3a6c997065e 0x289c515874d08ae) (w 0x198c4cb834f0cba 0x261e29689868e9b 0x19b42aa874d0ebd 0x19842978a288e9b)))) (q (q (q (w 0x27f23afc66d065e 0x15544c789fd9032 0x14bc32e85c50f22 0x265c197874d0cc2) (w 0x14bc4a7875f0cda 0x1d3633685550cc2 0x1d7e48a84871225 0x244e32e845113b5)) (q (w 0x1d7a48ac5151411 0x15dc18e84871276 0x14d44d986548ebf 0xd3c3af89130cce) (w 0x24ee48a875f8a22 0x120c24389e1122d 0x24ec32a44878cba 0x152424386670a6a))) (q (q (w 0x1d34288834f0ebe 0x2314333475f865e 0x24ee4db8502918b 0x104c2b582b50c45) (w 0x14cc462894f881a 0x198429b86551366 0xcbc3a683d90a22 0x135c2b448c58cc6)) (q (w 0x15342bd8371044e 0x1d34288854908f2 0x114c49d498f865e 0x19744c7866b08fe) (w 0x152433483290aee 0x253c197874d0a22 0xcbc3a688c50a22 0x2552229c75f0cc6))))))) (q (q (q (q (q (q (w 0x864147475f81a6 0xd3c48988e6918b 0x141a473c4530e9a 0x244249dc5150426) (w 0x121c2dd86670742 0x19841ec834f063a 0x181410c8a149223 0xe842dd850707ee)) (q (w 0x15744ef865707aa 0x199c17b88e707b2 0x114c1a789111226 0x19843a6832f0a22) (w 0x131422984fe8b77 0x16ee2dd88e78cd2 0x245c2b482ad084d 0xbb417784d70a22))) (q (q (w 0x19a432b848710ca 0x152423c85590aba 0xdc42be84d10a22 0x1f342298663069e) (w 0x1d342dd85110a92 0x89c2b44453865e 0x19ac47384b1090f 0x16ec288854d08a6)) (q (w 0x1412229c32f0e9a 0x112426bc50312a6 0x14d42be45bb88c6 0xbdc29985ba8caf) (w 0x1f3423c87910cc2 0x14442a484830cce 0x1d34229818507e2 0x142c2a5432f865e)))) (q (q (q (w 0x16ee1d283ce88a7 0x118a3a6c33105e5 0x108c4ca47918896 0x239e1dc82f28f9b) (w 0x67a488c4550949 0x117c27b419f88fe 0x244e28e82f288bf 0x133c46185b91425)) (q (w 0x117a267c4610cd6 0x16fc2ec85cd05ae 0x9b4472445f85ca 0x266c17945b98a9e) (w 0x894117828e8b9b 0x9c00e80f88bb3 0x640c849538fa2 0x51200cc3d3079e))) (q (q (w 0x12d44224955821a 0x27a44dd498f85e6 0xcc44b949978962 0xf961f2866692e7) (w 0x24424cdc2ef084d 0x5bc1654911864a 0x26ee13582ca936f 0x135a4efc34110b1)) (q (w 0xe044164a078a86 0x27a443e82f2905b 0xbb44dc4a098962 0x215e24088569373) (w 0x16e2509c21d0529 0x18141f285b988fe 0x51c4ac4a1587c6 0x19640aa860512b3))))) (q (q (q (q (w 0x120c2a44a2782b6 0x1f34179851f1453 0x40c22f86230672 0x15f42038727097a) (w 0x155432d86650cba 0xf6c24885390cd6 0x14bc21883d907be 0x14bc44e445f874a)) (q (w 0x117c45f47cd8aaa 0x244222fc6610f9a 0xcbc2be8405099e 0x1344248866d0aaa) (w 0x10c41ec88050962 0x198433683a50a5e 0x133e10084fc880b 0x10c41ec8a151009))) (q (q (w 0x117c202866908ae 0x1974336852f0aaa 0x9cc2a644058cc2 0xf8c288860508bf) (w 0x198421883d9100a 0x198c4678663080a 0x1f360cc891a880b 0x22fe0cc82ff08e9)) (q (w 0x12942538333036d 0x2494467c4b111da 0x16d400c48ed88aa 0xcbc32d86650f4a) (w 0x10d2332c3a50a5e 0x103c208866506f2 0x19b4330866b08c2 0x20ea332c663080a)))) (q (q (q (w 0x103433288cf1302 0x14bc33184050aaa 0x197c3368661074a 0xcbc32f88ed065e) (w 0x14bc33184050aaa 0x2112332c66d0cc2 0x148c17948cf896e 0x1204488c94f11db)) (q (w 0xbec48849258cba 0x2274467892508de 0x1554206832f0cbe 0x19842978663080a) (w 0x197433284570cda 0x1554332866907ca 0xf9633686610a5e 0x20143318a1b0809))) (q (q (w 0x26aa1f2c66307ca 0x245c42d466585f6 0x253a402c2f3096e 0x198c20283e50a32) (w 0x22761d283d287cb 0x188c0ad89c3144d 0x198c1f284050826 0x10163ab857c87cb)) (q (w 0x2272488c76b051d 0x253e29789258186 0x197a4c0c793131d 0xcbe1f2832f0852) (w 0x15aa1f2c51f0a99 0x270e15889ab8a3e 0xbcc15883490ad1 0xef432e831d0a86)))))) (q (q (q (q (q (w 0x157c138854a942b 0x19644e18a1509ce 0x19ac2c0866f0b12 0x12dc48949c38b0a) (w 0x1214158856d0ad6 0x147c2a84a158cba 0x147c2b44a1b84e2 0xb22515c2b1144f)) (q (w 0xac451584e104e2 0x19644e18a1b9436 0x19ac2c0866f0b12 0xac42b649c38b0a) (w 0x9c41df854a945b 0x285451684b705e6 0x196432e83170e42 0x19ac2c0866f0b12))) (q (q (w 0xbca516c9c30b0a 0xac41a285690782 0x197418c84df142a 0x15442b082c88cbb) (w 0x197451584e304e2 0x162432c89c3145a 0x161433585810cde 0x147c2a545518cc6)) (q (w 0x159c39085488cbb 0x285625a85669387 0x15aa515c2051081 0x14642b44a2d8a32) (w 0x26861d289a0945f 0x139a518c85d0cd1 0x28ce25b85670a86 0x61430289250cd9)))) (q (q (q (w 0xf642b983f107ea 0x61619785510cc2 0x25ba51ac22b0595 0x19bc2c186590562) (w 0x10dc21f8185146f 0x27e20c2c32f0aa2 0x19640a3817702f2 0x10a432f85870aa3)) (q (w 0xcbc2c286630cc2 0x28e613888b693f3 0xcbc2c3865913f2 0x27fc3c8866893f3) (w 0xf7422a82f70cda 0x11e423f84850cce 0x10a432f85750ae6 0x19642c486630cc2))) (q (q (w 0x6144fc866b1436 0x6160c28a1f065e 0x10a432f85830aa1 0x19bc2c086630cc2) (w 0x15a21eec32f030a 0xb3416584e10456 0x160c32c83dd0562 0x614337857f0cd6)) (q (w 0x61451b43dd865e 0x160c32c8961065e 0x19bc2c086630cc2 0x188a2a8c32f030a) (w 0x10e421087731462 0x197c1ee8551081a 0x15fc331866b0852 0xcbc0c2866f0b02))))) (q (q (q (q (w 0xcbe117854a830b 0x10ca1eec31d091d 0x294009455186fa 0x23443124623804a) (w 0x104c15686248ccf 0x19ae2ac86828cd3 0x1632337c1b30951 0x69c0e547918826)) (q (w 0x27e612f868892c3 0xa524ffc4130865 0x69c0ec4a1b8362 0x28de1f184349463) (w 0x76251dc0650395 0x1940a04a3d903e 0x29060f382bc947f 0x189241bc071106d))) (q (q (w 0x56c0a786730566 0x107c20d82f29487 0x291620989a88837 0x61e0f081e3030d) (w 0x15b2523c52d1319 0x24c43394a498832 0x12fc3b986849263 0xc742628683062e)) (q (w 0x8841d585069497 0x146419b856b001a 0x11d422b81d306d2 0x1a043b9867708de) (w 0x1ffc26384c30caa 0xbbc17687730d06 0x19e418b8311063a 0x5642874a4d9496)))) (q (q (q (w 0x29460388a4f8bd2 0x294e26086550cf2 0x294c1b4849d1089 0x12ec341840d0cf2) (w 0x1a1425e868108de 0xc741ec840d149a 0x293652583170622 0x1c42f4837d085d)) (q (w 0x10be2ba84c10caa 0x294e01081d30335 0x294c276842f0d09 0x10be34084750cf2) (w 0x19cc32a81f10125 0x5640ad84c10bd2 0x139c2188685028e 0xf642178369093a))) (q (q (w 0x19e418f83170aea 0xc742378a4d1496 0x24c2217c6810622 0x15d41ec84ed03e6) (w 0x19545268317063a 0x1a0c25d8685098e 0xaa4148442f885e 0x29560ad858c9263)) (q (w 0x195427681f30ce6 0x10bc25e84cb0d0a 0xc5c18e83d9149a 0x10bc214867c885f) (w 0x11d2217ca4b0cf2 0x12ec34284ed14a6 0x292e34184c30d02 0x292c273834306d1))))))))) (q (q (q (q (q (q (q (q (w 0x12ec34289b908fe 0x19e421484c30d02 0x15aa525c683098a 0x295e2838a4d8442) (w 0x18940868413080d 0x15ac15582b50ce2 0x295c34383a50af2 0xbcc1de83bf076a)) (q (w 0x10a433e867b1496 0x19dc34184c50cf2 0x27043124a4b885e 0x56c0a785e90ce6) (w 0x265a52bc14702b2 0x21f433b842f1302 0x269c41d487d8962 0x21f423f854308aa))) (q (q (w 0x19dc3b984b11412 0xed4281487d9496 0xcc45044981877e 0x1a0426486790cee) (w 0x1dac3ad8670934f 0x19dc1df83b50a0e 0x13ac0e884a894b3 0x1d452c82f30966)) (q (w 0x269c1b4805500e6 0x1954214867d14ae 0x1a0426484cb0cf2 0x21f4525842f0cee) (w 0x73c2668654934f 0x25cc27587bf0cf2 0x11dc4c082f30966 0x19dc43e89a708a2)))) (q (q (q (w 0x23ea43eca4b085e 0x1c433e85e906fa 0x15d419883690852 0x12fc33c84c10caa) (w 0x13045288654934f 0x12fc33c84290cfa 0x104c50b862494a3 0x29661df83bd14af)) (q (w 0x7c404980f1059d 0x55433985e90c0e 0x10c40a3815b02b2 0x10a433e8a5114b2) (w 0xbcc26086550aea 0x19dc21783d9134e 0x1a1425f86791496 0x16dc33e487d90fa))) (q (q (w 0x1540a049a78c0e 0x294603681da9497 0x12a3e9c10d0fa5 0x1f4c338404b8366) (w 0xe3c2f4867d0f62 0x21f41c98347067e 0x133432a84bf0d0a 0x21f4390883a8fa7)) (q (w 0xbcc1df84bf0d0a 0x1f4e33b842f0fa6 0xa4252cc1f503b1 0x1d143394a5b8362) (w 0x1f4c214867894bb 0x1ec427181d894bf 0x11444c04a618362 0x15ac521843494c7))))) (q (q (q (q (w 0x1c841b5857507b2 0x297c33e83bf0cee 0x293c3424a4390fa 0x19dc17983810706) (w 0x19e443e842f07b2 0x297c33e8a430fa6 0x1f4e39686708707 0xdac2ba83d911f5)) (q (w 0xe342f483890cfa 0x19e443e84bb0d0a 0xe0e1c18683098a 0x1eba43ec3b50755) (w 0xf642dd47af88fe 0x19ec2bd838305ea 0x1894212880491f7 0x10a4339867d148a))) (q (q (w 0x12cc22a84eb03e6 0x1a1432a89730702 0x19dc34084bd0996 0x16ec33d480585e2) (w 0x290e17a84510d0e 0x1a1c527c51509ad 0xf6421489b90b76 0x19ec17882f50af6)) (q (w 0x20142bd8a430706 0x20161c183d9085e 0x181a47dc8fb0d0d 0x19dc2db867b1212) (w 0xe0c17a857b07b2 0x12f450486849213 0xbcc47d8a630d02 0x20164028677085e)))) (q (q (q (w 0xfe247dc1bb03b9 0xbcc1a488b50852 0x10bc33b83bd0e42 0x130c34084bb0d0a) (w 0x26e21fcc8050d06 0x295c21849b98852 0xefc1fc857507b2 0x10bc17989090cfa)) (q (w 0xd9c0ed49098cee 0x11ae0f984ed08d6 0xbcc1df83f90ad5 0x269a1fcc677085e) (w 0x19cc484815302b6 0xe0c33b89b908d6 0x12ec34284c70caa 0x201434184c30d02))) (q (q (w 0x24261af838288d7 0x147c2a5822707f1 0x1a0423f88b5096e 0x1a14484846b0986) (w 0xfe640286830976 0x11ae1f589fd0b89 0xe4c0f98a5d0bd1 0x12cc45a84e906d6)) (q (w 0x133432a857507b2 0x1a0423f846b0cfa 0x1a0c25f86850992 0x19dc1fc8679098a) (w 0x24260fa81da900b 0x127c0ee439d873a 0x8c014839d116a 0x11ac40283011232)))))) (q (q (q (q (q (w 0xe0c217867708fe 0x132434084c50d06 0x133432a84bf0d0a 0x1d121cec3f90cf2) (w 0x7d433985e906e6 0xefc41d446b83e6 0x1a0c33b82f3077a 0x12fc342842f098a)) (q (w 0x13aa3a2c3f90cf2 0x1a0c25f86850966 0x19542ba846b098a 0x201625f8685099a) (w 0x11ac27484670949 0x12cc1c18805067e 0x1a1426686550e8a 0x1a0c2648681097e))) (q (q (w 0x15d41fc8679098a 0x8c4475433f87b2 0xff4413824f01e6 0x19cc2f482f102ae) (w 0x119c0f981f51266 0x139c2758027003a 0x19dc21e843f0602 0x1a0c1c1842f0aea)) (q (w 0x19542648681098a 0xcfc33e839d099a 0xfe433c84bf0d0a 0x12fc34186850962) (w 0x761fc8679098a 0xa3219fc3b512a1 0xd0c19a43838426 0xa3a1cec4ab094e)))) (q (q (q (w 0x43c09b43f9843a 0x10be2c4857c87fb 0x1ef205ac0b507f9 0x29c14643fd8426) (w 0x14bc44e446b8522 0x14362ed850c8cab 0x7322edc1ad092d 0x25fc2a447458312)) (q (w 0x20964128476900b 0x4a267c4cf0499 0x6bc4f3489d8146 0x25fe0ca824a9267) (w 0x11da4d3c1890485 0x6b437d49b98336 0x290e0ae888693fb 0x79437e838d0bed))) (q (q (w 0x27f434a4a5783ce 0x29760db84aa93fb 0x80410282950d21 0x29961be85f494bf) (w 0x109a533c79b057d 0x15ac2b48a698692 0x29b60f3892694d7 0x9f2537c1df0391)) (q (w 0x8c23b4a71835a 0x1ffc1794a738042 0x29de443863094eb 0x1bfa53cc1890391) (w 0x80413e4a7b8a0e 0x144449a84d694fb 0x29fe24284e6926b 0x14144608981149d))))) (q (q (q (q (w 0xdd439a48c18a22 0x17ca540c4bf0b0e 0x1372541c06500ae 0x1940a144dd86ea) (w 0x2a1e2c382bc950b 0x2a26067853707a5 0x2a2e35581590bd9 0x2a3634881010c5d)) (q (w 0x254545c7691515 0x1943534a8f828e 0x17fc0f886b49523 0x75c01f897a9527) (w 0xa44235897b83b2 0x64c069824c952b 0x2a6617f802a952f 0x11da54dc3130601))) (q (q (w 0xbdc3544a9d88a2 0x89c1464a9f8d5e 0x2a8e05b81369543 0x141c552c3b70755) (w 0x2a8610f8aa0954f 0x2aa61b9837d0dc9 0x189a1acc37506b1 0x1892555c6950826)) (q (w 0x12c42744aad8826 0x2ac64688628955f 0xb2a559c5110ad1 0xc9c1d34ab58546) (w 0xd2425c4ab78656 0x15ac2b481b11573 0x2af61158aa11577 0x14255fc2ab0519)))) (q (q (q (w 0x2b0609981370696 0xb2a561c1b10739 0x12aa562c2a31542 0x2a42834ac78362) (w 0x2ae42b543f987f2 0xa9c1664ac98ad2 0xa8c55e82ca9597 0x76a566c1f3157b)) (q (w 0xe5c1794acf832e 0x940ed43918722 0x2b4644e8397803e 0x2062569c24b048e) (w 0x1e4c2134a499492 0x2b561e089af068a 0x152c2a6831d0915 0x22ac022828e95af))) (q (q (w 0x218a56cc225045e 0xb2256dc4cb03ce 0x15c421a4add854e 0x2b862c482be95bf) (w 0x2b562b48ad50ad9 0x2202571c47f09d1 0xaac2b448818aba 0x240440a4ae58a3e)) (q (w 0x2ba6258856895cf 0x249a575c2b10f75 0xe641794aed8b12 0x2bc6296846295df) (w 0x15f2579c4511181 0x12041794af58982 0x2bb257cc4b315ef 0xf9c3044aed82ca))))))) (q (q (q (q (q (q (w 0xc642474afb8d42 0x2bfe13188b695fb 0x2c061f083e70c29 0x2c0430f83e30e01) (w 0x1bac1f486129607 0x2c0e58186f7160b 0x91a583c4131101 0xf8c30c4b09844a)) (q (w 0xf8c37f4b0b8df6 0x1040eb4b0d8c3a 0x2c460ca87f0961f 0x76a021c1b30085) (w 0xd340284b0f961e 0x4ec2b6803d1627 0x7bc26d4b15826e 0x5244904b178b0e))) (q (q (w 0x2c6e13a89049633 0xa3c14881af1139 0x2c7e292898c963b 0x9fa590c7630af9) (w 0x2dc07e4b238202 0x2c9e263857c964b 0x2c923b3c4c70ecd 0x3f2594c9e504e6)) (q (w 0x123418e8b2b8642 0xbb417883fa965b 0x115e16f8456965f 0x2c12311c2dd0c45) (w 0xb6c4ef4b019602 0x2d615480b493bf 0x29fa279c4f30a19 0x14bc2dd450d870a)))) (q (q (q (w 0x2c160a4895e8b77 0x176a26ec4bf09b9 0x15fc56d45db8ab6 0x2cc62c2897695b7) (w 0x25224fdc2e713f5 0x160c41349498b02 0x209629588249667 0x36259ac5311009)) (q (w 0xcd206bc0d70012 0x36625284a70092 0x176a1fcc21d07f1 0x161c53645db898e) (w 0x2596294896494db 0x25224fdc2ed13f5 0x161c3a7494982ca 0x2ce6297892a966f))) (q (q (w 0x16002859700cd 0x242a033c22b0591 0x238c18045978326 0xb22471c73108a2) (w 0x6ea59dc2630562 0xb2259ec1d7161e 0x99c1244b3f84c6 0x2d0e0c481da9683)) (q (w 0x9225a2c47908c9 0x7c1254b478442 0x2d2e2888ad69693 0x92c5a6c19515ad) (w 0x11c4189848e969f 0x2d4644284d688e3 0x12945a9c049036d 0x2d4c4e64b55894e))))) (q (q (q (q (w 0x98c16547bf8f7e 0x2d5e23f854a96a7 0x15aa5acc3a50815 0x8341234b5b8842) (w 0x2a6e54d847696bb 0x44a5afc6550dd5 0x44c40a4b618142 0x5ea5b1c009000e)) (q (w 0x14a5b2c38d0712 0x1c40474b67869a 0x2dae050828e96d3 0x44a5b6c4b112ad) (w 0x6542384b6f8012 0x17fc1ba86e696e3 0x2dce0e782c886eb 0x16ba3fdc2a30ff6))) (q (q (w 0x11c089459f8b3e 0x2a52023c46b0522 0xccc25545af8362 0x2dde105829496eb) (w 0xa325bcc06d03b9 0x941244b7b8432 0x28925bec219134a 0x2c0c2184b7f804a)) (q (w 0x82c13382469703 0x125e22584969707 0x2b225c2c4e10ad1 0xef42a64b878456) (w 0x12ac25c4b898a3a 0x2d260108b489717 0x77217ec2fd06d1 0x2841244b8d8326)))) (q (q (q (w 0xa2a5c8c295171f 0x91a5c9c217171e 0x6541234b958416 0x2e661f08430972f) (w 0x23925cdc2ab051d 0x24a42834b9d88fe 0x15a4270854a9253 0x132c2638708973f)) (q (w 0x14b422588e89743 0x147c5cf82c891d3 0x114e23c8452973f 0x152a5cfc2b1173d) (w 0x131c24c4ba38a22 0xa0224cc55b035a 0x155c4084ba58ab6 0x2e9e19488a89023))) (q (q (w 0x15a25d4c2a70519 0x9c45cf4bab854e 0x19ec2988840975b 0x1a6a5d7c6f50c26) (w 0x1c325d8c5570aa6 0x3043094bb38a6a 0x14c411f4bb5819e 0x16042be4bb7840a)) (q (w 0x18742c088d89773 0x104c3c648d98dfe 0xf40284bbb8baa 0x7625dec13b026e) (w 0x2efe00380210376 0x6825e0c1030c4d 0x6760ce8bbf977e 0x2f0e30480c30d25)))))) (q (q (q (q (q (w 0x2ed430380c30cf5 0x5440aa85f6978b 0x2f2602b8974978f 0x1ca25e5c3e7129d) (w 0x13b25e6c4c7035a 0x4408c4bcf871a 0x33c1204bd1801e 0x2c660808b1897a7)) (q (w 0xaea5eac8d30dd5 0x92a5ebc25302a6 0x147c3e44b7f96fe 0x19f43d08bd297b3) (w 0x7743ed86eb0312 0x12f426086f90cc6 0x19f43ec81f897b7 0x211c4e282050732))) (q (q (w 0x26bc27c8481138e 0x112422a8341084e 0x12c441889ad0952 0x26424e2c6ff0d86) (w 0xd9425586eb0892 0x1bf425f8bdb0dba 0x142c1468695138a 0x1554291822f044a)) (q (w 0x1bfc28f87010a4a 0x11a425249918a32 0x20b40db84e70666 0x1b0c29189910962) (w 0x8ac1128907048e 0x1b7426086fd100e 0x1bfa4c8c663099a 0x15f42ab89c58a32)))) (q (q (q (w 0x26465ec86951322 0x8bc56c8b6b0025 0x8ac1238249004a 0x145437f4bdb844a) (w 0x264437585ad0a5e 0x7324c8c6c317b6 0x1cb25eec4cd00ca 0x26441658bdf828e)) (q (w 0x89412480bf045e 0x1b0c5ed86950456 0x1bfc28a87009323 0x27125f0c5310a56) (w 0x2f842be49c58aaa 0x27164e289910cfa 0x203607f810d1019 0x2bda5f0c4cb0af9))) (q (q (w 0x1be422888e512e6 0x133426586fd0dba 0x198c36188070982 0x8944068bd495ef) (w 0xb2c0a389910cfa 0x27125eac22f0456 0x50a4e2cbd517b2 0x11f42034bd580ae)) (q (w 0x15e437f83a517c7 0x203426086fd100e 0x198c3758225045e 0x146c57b480d938a) (w 0x146e4c889c5101a 0x1dca27dc3a509f5 0x1994179480d905a 0x14c429b86f49323))))) (q (q (q (q (w 0x214c38e86b2938b 0x133426386e28e3b 0x161c2c1871890a7 0x107c35f85b695ef) (w 0x7ec0484be58c62 0x82c3fd824697cf 0x2fa60f882cc8ff7 0x98c3fd4beb82f2)) (q (w 0x2fb610c85068ff7 0x25b25f7c55d0811 0x160c14b88ff081a 0x2c040a986eb0576) (w 0x223c2c1824f01ba 0x18c247fc153021a 0x4fa4b6c29b16b6 0x15c0a04b5b978a))) (q (q (w 0x1e525f9c10d17e3 0x15f25fac6f10652 0x34c12547e98fd2 0x246e0cb891a97ef) (w 0x7240e580170301 0x606108828e802f 0xa3a5fcc10f0f05 0xc4c1794bfb821e)) (q (w 0x16442d4801697fb 0x16a622886ee802f 0x1bd25ffc535138a 0x1bdc3ab852508a2) (w 0x300e0d981d89803 0x23ea602ca731535 0xfd42a64c0780ea 0x4d45f280f69813)))) (q (q (q (w 0x184a605c11b02da 0x1fa2606c67b17ae 0xcc42544c0f8852 0xeaa609c4b31823) (w 0x28c260ac5091286 0x28c60a0828100aa 0x17d23b8c7710c25 0x5c44384c17915a)) (q (w 0x306e59186309833 0xb240b5824f175d 0x1a4c33d86f5040a 0x18c40b58612975f) (w 0x307e0a78155183b 0x17d40a8814b1839 0x9c42a64c1d83e2 0x195c3774c218a2a))) (q (q (w 0x1b6c25f86f29847 0x1bac2fa842903ea 0x1cb2612c15b02ae 0x87c1654c27978a) (w 0x88410f87ba9853 0x28c62bc8a309857 0x674262844d0db5 0x30b625886f1167a)) (q (w 0x30be0ed836708ed 0x77c618c5891091 0x15ac1a489e49867 0x1e6c288854d1566) (w 0x77c61982bf049e 0x30ce35485890d7e 0x8ca61ac8ad0db5 0x15d428c80b71316)))))))) (q (q (q (q (q (q (q (w 0x13b261bc2b503be 0x1ffc61683210636 0x1bbc22889d08637 0xc6c37984b9097a) (w 0x15ac2b489af084a 0x1afc61b82b50a32 0x108461986ea8637 0x30b615a85190ad6)) (q (w 0x30ce35485871039 0x1204215882d09d9 0x15742c48c230d7e 0x108c4d784210dd6) (w 0x19ec34986bf145a 0x161c5598b209847 0x1d8c5dc4c378d52 0x2dc11982730dee))) (q (q (w 0x1bac2ae8c370abe 0x308c3798a2d0842 0x1a4c18d8c2d056a 0x15d415e431b8d52) (w 0x160c4174c238536 0x13845d186f7185b 0x30de28c81df0ace 0x1aa40fa817d0876)) (q (w 0x2a1e54386f29873 0x1aa414d82271872 0x30e60ef86930c62 0x10342588bf517dd) (w 0x5f428c856b0ad2 0x2a1c318810103ea 0x1aa414d867b1872 0x77c349831b0c62)))) (q (q (q (w 0x308e0ef8c2297eb 0x1bac61cc5890579 0x77c349829b1877 0xfcc59584e6987b) (w 0x30dc2b28793072a 0x8b411386bf187a 0x2fd40ef829b150e 0x19ec354831b0c62)) (q (w 0x15243b14b2b8d26 0x16244d4896b07b2 0x10a461a496b8dd6 0x138425886f112d6) (w 0x14642b58569081a 0x2a1c08081f50bea 0xa6c0ef8c231656 0x1a4c18d86310d52))) (q (q (w 0x2a1e2c1857c92d7 0x89c2d386f70ec6 0x12dc37885b70ab6 0x1aa435f85671076) (w 0x20642754b2b8d26 0x1afc59585170ac2 0x11442348b3c9657 0x2e8c2a6831d0916)) (q (w 0xa6c61987bd04e6 0x1bcc35486930c62 0x14443cd89d697eb 0x1a4c318829b13af) (w 0x308e37586a90b0e 0x15aa496c92d0861 0x1aa4375858913ae 0x141c1db842693af))))) (q (q (q (q (w 0xa6c4eb85690692 0x20724ebc6a90c62 0x16244eb8c338a22 0x1aa4318829b0dd6) (w 0x30d601081a093af 0x12c441d834509d5 0x11fc2a682f913ca 0x1e6c5d185110f7a)) (q (w 0xaec61bc6bf049e 0x162434986310536 0x2fd261ec6a90dd6 0x2fd661e86f31846) (w 0x2cac2b289c70f25 0x404354829b1462 0x25ac5fa86930c62 0x1532595c6bf0636))) (q (q (w 0x15742be87630f52 0x30ca3d4c693044e 0x1a4c31886a90536 0x161c5188bf50f52) (w 0x1aa414d8b2b0de6 0x1a4c18d86310202 0x230c0ce47a992d6 0x2acc1fa84b1167a)) (q (w 0xaec2c186f70a22 0x2c820cec6a9186e 0x2cae2b5855d0a22 0x1d8c440851112b5) (w 0x2cac206855d0afa 0x67437985871462 0x4044b587a913ae 0x1a4c18d86310536)))) (q (q (q (w 0x1cb4349419d8d52 0x24a0cec19d178a 0xad4516431b8062 0x77c61d86a88f53) (w 0x25ae15e86a892b7 0x111c15a84e31491 0x161c37b86f307ea 0x256c0b6896b0b06)) (q (w 0x256e0ef86a90d7e 0x77c15f89ab0f35 0x1aa43758589052e 0x275e1be8b1692d7) (w 0x131437989ad0de1 0x27142be4a49897e 0x2cae37a8557162f 0x111c4b685231031))) (q (q (w 0x161c37b86f307ea 0x1b6c5248b2b0b06 0xa5c4b5816d0852 0x256c354867b0d7e) (w 0x25ae0868a3092b7 0x1a4a518c4c30ddd 0xe14276496b92d6 0xbcc36d86ef0902)) (q (w 0x1bc429184c50986 0x292635f84b70962 0x1e6c15f84d30a79 0x147c2ba86a90dee) (w 0x19ec4e28a490de6 0xa5c2b5856d0a16 0x155c49e44d392d6 0x2cac33d453d840a)))))) (q (q (q (q (q (w 0x19ec29e86f492d7 0x27942a74b2b8d26 0x160c28f86f697eb 0x1a4c354856b12d6) (w 0x256c2698b2b052e 0x2c8a269c19d0d26 0x19ec37a82050aae 0x111a4adc6a90536)) (q (w 0xa6c591496b8736 0x155c35484d30c62 0x19ec0ce86f5040a 0x207435444d38d26) (w 0x2c8e2888a16903b 0x2932611cb2b103a 0x18c44ad881d0a22 0x207634984d31846))) (q (q (w 0x144448b88f9088d 0x161c3798b2b02da 0x1bdc2c486eb07ea 0x306c354881d0b06) (w 0x804349881d0ae2 0x8942b5481d89a6 0x134c40e829712b7 0x8140ce86f489a7)) (q (w 0x207633d86930402 0x94c6068573047d 0x2cae309867b178a 0x303637a89c51085) (w 0x2cac14b895b0339 0x303440e84d30d52 0x134c3098bc504a6 0x676354867b0d26)))) (q (q (q (w 0xa0a269c55d1279 0x31c065858b0072 0x4342ae813f0282 0x1af41288591018f) (w 0x1aa433d864d0dda 0x5a41cc831a8197 0x7ac0f685f50de6 0x50406380550b22)) (q (w 0x43432686ed0d7a 0x162406582bf03be 0x18c44d784210dd6 0x1afc26982990536) (w 0x67461386a90cf6 0x1bd2063c693103a 0x108433d82050f52 0x56c375814d0c62))) (q (q (w 0x9fc35480c70d26 0x32e349855d021a 0x1bdc37983f512d5 0x28b20cec5830b0e) (w 0x108406581eb852e 0x56c375814d0c62 0x15f20f6c0c70d52 0x55c2fa819d184a)) (q (w 0x56c37581530c26 0x29243794251828e 0x9442be856d097e 0xa5c4b681ed138a) (w 0x1b6c2ae819d0196 0x17d431884290842 0x55c0a686eb0c26 0x31c0a3815b02a6))))) (q (q (q (q (w 0x31e354867b0d26 0x306a065c50b1075 0x15aa0cec557040a 0x130c52341ed8a22) (w 0x5ac581850e84a3 0x7c42fa81f30de6 0x184a13fc6eb183a 0x93c12c82cb02ee)) (q (w 0x134e13789048637 0x307c349816b184d 0x2d6a40ec0c70dd6 0x256e15882c904de) (w 0x256a4b5ca650865 0x307c40e86310202 0x207606386930dd6 0x1bac2c0840d1701))) (q (q (w 0x27fc318495b8dee 0x1bac1be827f1493 0x1bcc2bf81f10bea 0xb2c0a386f703e6) (w 0x9fe158856b0456 0x29960b8887f16b5 0xb2c0a3827f09a6 0x9fe158856b0456)) (q (w 0x207258ccb190c25 0x207634980c704fe 0xb345f58147182d 0x10a436d810d0562) (w 0x31c349827f103a 0x103460e843284ff 0x1bac1be86f70afe 0x7c42fa81f30de6)))) (q (q (q (w 0x1b6c60e88ac903b 0x2074210842910fe 0xb2240ec1f10bea 0x256c158887f84de) (w 0x31c13f881d183e 0x21c24adc6eb0d26 0x9fc40e895b0876 0x1baa13fc0c70d26)) (q (w 0x2c6c532481d8a1e 0x51c2a683d9103a 0xac428f82710596 0x2eb437981f10bea) (w 0x256e15880c6903b 0x2d6c0808baf0c61 0x256c16481ed04ea 0x1bac349881d183e))) (q (q (w 0x2d6a532c0c704fe 0x256c1668b1b028e 0x299460c86310202 0x31c349827f103a) (w 0x10340f8896a903b 0x307c5d686f30b0a 0x9d4613496b8dd6 0x307c4b5895b0592)) (q (w 0x31c13f86930dd6 0x2c6c58c495b903a 0x256c21086310562 0x9fc063867b0d26) (w 0x14d45f040c7903a 0x72411d827c84ff 0x198426687948393 0x1ffc1a482f28477))))))) (q (q (q (q (q (q (w 0x2f14120479589d6 0x8f611e86f4903b 0x10ba4adc2710595 0x1bac2ae84cb0a6a) (w 0x1baa4b5c67b0d52 0x132c29a8a65885e 0x19844b586929633 0x12c43df496b818e)) (q (w 0x130426386f30de2 0x15f43dfc0c70cc2 0x1a4c11e86eb0b12 0x70c15c423d8cf6) (w 0x31c330823d0afa 0x157437786eb0b12 0x1aa43cd896b0ec6 0xed44e5423d8d26))) (q (q (w 0x1bcc4618ae30ffe 0x6b40e481df03ce 0x1ef42838bff0de2 0x72628886bf0402) (w 0x1ffe33d8bff1181 0x7243ff8a710de1 0x1efc377867b0afa 0x198437585890dde)) (q (w 0x20b20e4c693018e 0x22d44e189cb8a3a 0x1f1436d8b2b8962 0x1afc26084cd0de6) (w 0x1bc42be8b5b8dde 0x30364e28baf964e 0x31c330867b0392 0x1bd20e4c6eb0b12)))) (q (q (q (w 0x156c2ab86f115e6 0x25ac377823d0392 0x2f820e4c6a90d26 0x1204406423d8b12) (w 0x12c42b68423135e 0x133437986f10db6 0x25ae35f84c1098e 0x198411e86ef0afa)) (q (w 0xa5c3758589018e 0x1a4c0e4829b0c62 0x1a4c2ae87630d52 0x11442ed86f0847b) (w 0x12b421184d70892 0x1bbc2888ab303da 0x131c5ad86f0982f 0x2c6460b8c0c96b7))) (q (q (w 0x18c414b86eb0b12 0x72411e855d0536 0x198433d86930d52 0xacc4b541c9818e) (w 0x1a4c3df86f5033a 0x72406386610cf6 0x19845f086ef0afa 0x1bdc2c08763018e)) (q (w 0x676349855d0dd6 0x161426086570cf5 0x176a11ecbad0de6 0xac45598657895a) (w 0x2c6637887bd0892 0xbbc17888850b99 0x1bc40d68a7c8b9b 0x31c330869315e6))))) (q (q (q (q (w 0x8f43778af31632 0x31c33086eb0392 0x19ec58b819d0d26 0x161406386610982) (w 0x7240ce8bad0de6 0x2d145d1423d8dd6 0x1124377818f04e2 0x1bc437a88c115e6)) (q (w 0x8f42bb855b0aae 0x6745d686f30982 0x31c330867b0d26 0x2ee437b419d8392) (w 0x8f626585350dd6 0x2eb437985850af9 0x14d40e486eb047a 0x31c330867b0996))) (q (q (w 0x1042338368847b 0x25cc1988885836e 0x203441684271826 0x12c42b685690782) (w 0x25ac37986f10db6 0x1afc26084c7099a 0x67414b80c70cc2 0x2c5e28b856a94fb)) (q (w 0x1d8c2c08a7d0af9 0x8f437786eb0dee 0x2acc55c81ec94fb 0x67414b8af31573) (w 0x1bbc53e81c9175a 0x8f45d7419d847a 0x1bcc2c280c70cc2 0x1bac0e48a7d175a)))) (q (q (q (w 0x7240ce89c48393 0x676349855d0cf6 0x2a1a0e4c4b109d5 0xe6c0e4423d8996) (w 0x79c0f286f30bea 0x160c37882b903be 0x1bd43df8a8694fb 0x1aa411e86ef040a)) (q (w 0x31c33086f70ec6 0x29f258cc6930cf6 0x1aa43cd8b1914e2 0x31c330819d0dee) (w 0x145c5fe4a718d26 0x13e437a4a7d88a2 0x16442d282d714fa 0x1bb42f081890316))) (q (q (w 0x1bc437786bf0c9a 0x15b42b584b50a16 0x2c9c210823d0de2 0xa6414d86311632) (w 0x1aa42c18a71052e 0x31c330867b0d26 0x8f63b186f7033a 0x198426587bf0ddd)) (q (w 0xac451742d7818e 0xef43ca44f98962 0x1bc40d6891e8b23 0x15f42bf86f309f2) (w 0x169633d82050dea 0x13e4379857f0af9 0x207433d44f98dea 0x1e5614b84d30ec6)))))) (q (q (q (q (q (w 0xa74101832d1151 0x1af420684210c62 0x62c516864d0dda 0x13e43788795031a) (w 0x1d8c37b85a5052e 0x62e33d82050dea 0x5dc1278a6f059d 0x5120c6c2590c26)) (q (w 0x6a413d820300c6 0x1bb435e818d0356 0x8e411b82570c9a 0xb5c0c584290db6) (w 0x19ec34982050dea 0x1bdc0ce80c70cc2 0x2f1411f4063847a 0x24f414b84d30cf6))) (q (q (w 0x1a4c49e82970636 0x1d8c37b819d0cf6 0x20ca031c063047a 0x12c441885690892) (w 0xa0c0d381ad0de2 0xe24276418b852e 0x14441398c08831b 0x2f140a9813e8353)) (q (w 0x1aa408681a90c26 0x4340c5853c8353 0x8142be85870de6 0x6a437a89c50cf6) (w 0x198433d86930476 0x1aa4031819d018e 0x107415881ec818f 0x1afc13885a70b8a)))) (q (q (q (w 0x62e0638063033a 0x6a608688110cf5 0x210c12788c70595 0x6a414b8b1b178a) (w 0x1bd44e2867b021a 0x1a4c03180c70316 0x1a4c2ae819d0cf6 0x31e1948bee80c7)) (q (w 0x1cb20c5c39315dd 0x12f4377897f017e 0x1f6a0d4c0630d26 0x2b420d5c055034e) (w 0x6544bf8247161e 0x8e63fa8b268407 0x1a4c47f82650c25 0x28ba11dc6f700c6))) (q (q (w 0x2b4a11ec4b1052e 0xaf2021cb110086 0x73c418423d847a 0x8945cb824708aa) (w 0x8f461d82970ad2 0x1afc258804303be 0x10e03186eb0b12 0x88422b8b850ee9)) (q (w 0x80c123820f044a 0x1bc426186ef032a 0x18c35f823b0086 0x8f611584868087) (w 0x254212bc8950de9 0x14642838249076e 0x155c5dc427b841e 0x26b413d86f50a4a))))) (q (q (q (w 0x1bdc03186eb0d26 0x27445cb82f8853b 0x149453242d7841e 0x1bc42ad82d70dea) (w 0x18c349823b053a 0x10e37980430dee 0x1aa214ec9c715a9 0x99c03140438086)) (q (w 0xf644d486308637 0x12142a6840d135e 0x1afc4d9851f135a 0x15f2196c31b00c6) (w 0xbe42d884878fea 0x26cc3e2847f0986 0x156c03186f30b12 0xeaa27cc6930de2))) (q (q (w 0x14f628189810436 0x169628885050b4e 0x10c379832d09f1 0x1a4a021c6a90dd6) (w 0xcb62c487570e6e 0x1e0a27cc5250de9 0x162420245b181a2 0x12ec349855b0f2b)) (w 0x8ee11d86a88f7f 0x40ec55d085d 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(11,18278953995426495849550566622847369250),(12,807172572689278726433099333704),(14,119309226336310),(33,67706930285909283726606368),(35,914334090999971996),(37,71031845175179849388621963),(49,12483739734),(51,134703127953584),(90,990894733097410707),(99,481935742965604378),(101,132506923532405),(107,12215058583),(108,1062978719843991756),(138,12483526811),(139,100065961238662),(158,355801964694650897),(181,12953297049),(192,103366643630227),(193,34458075451054093767082002),(194,1425454),(195,14905419607257471377442),(197,1085484072456175761),(198,1085495068646301872),(200,12027736546106405347334),(206,123157786050646),(207,9187564044322335940742),(210,7301984406539018407394448899768392),(212,56221839802091446385426464),(213,1040432130980929551),(228,132506923434160),(245,16309256253),(246,136905506914492),(257,8523269561548874842287),(259,8523265060698026549423),(260,1378164162030886930),(284,8928800659505117192239),(285,9150593972442068623446),(286,1933497),(296,576523981403512891),(299,8928800659506056773718),(304,297135834677153674679864803352),(317,133605495341239),(319,576527829425381423),(334,8892393607952049078448),(352,262466865186225991416331452422),(363,1094503364661010607),(370,14794739153262386675778),(380,15705358563),(382,7674777890850203615367),(384,113263121064070),(385,569515289851756770775348134022),(386,22199143316502619494665345939691455377325937598609),(393,127008761258150),(397,136901681422422),(406,74961887156110925566230593),(407,136904768463032),(410,113263389532298),(411,128656552321162),(415,14564352151),(426,508960089509019718),(427,72846451538315146865082400),(428,4169459600052776476686),(442,8929151952371149840465),(447,2028478670243140771177216585777168),(449,133603280773290),(456,1013426478418247825),(459,96768768532615),(462,1058470171071824010),(467,247614305056154502556540813318),(469,14228807826),(470,16242073746),(494,136355549880537),(498,16711876792),(508,1099011912359174291),(510,136905506963643),(514,1117019160016011374),(525,1013431425616593053),(535,549504033108009025),(550,8892371093803075444872),(551,544999333096251417),(553,136901546647657),(554,16242229475),(555,16242262243),(556,124804368777350),(558,1639371844329504812),(559,136905573990553),(565,103366643761299),(568,1117024664487215270),(574,16175161437),(579,1089941486756020327),(586,36876480744838482845556810),(587,36876480744838482845556778),(588,486447588594638895),(599,508960090112598033),(615,453136230334535913870138818642),(617,123708011675801),(619,134156727894228),(622,4722875446807444717585),(633,1819521877275213875),(636,133049028108374),(637,36876591452328369815248951),(639,70376663924843),(646,1121528814205788361),(647,508960090112655377),(653,134705208213600),(670,9003105606939090280627),(680,4722875442960026304529),(709,14351864145614343323654),(710,436899747295928352),(711,14499438098204019736582),(712,8892326058356624605360),(713,16309305554),(714,1842027226129039394),(715,100617059221639),(718,3318037),(719,1427696060410953762),(720,783706608773414958),(721,14499591248083033849922),(722,1121529913046139063),(723,136905506881720),(724,1094503917301842006),(725,3186995),(726,136354475204704),(727,8670843516337842946223),(728,6752197464743073595478),(729,2028448957264014187361744988487686),(730,3187015),(731,1013429226861772953),(732,75264524642109967362801817),(733,63227824889926),(734,15052993570294320398402),(735,14942313105852063088706),(737,1103515513060393154),(738,1121520016837673154),(739,1035908187906162790),(740,1089951383434608754),(741,1080944184179867760),(742,75264598469623057565262018),(746,702641815480746012),(747,1116972981198831736),(748,16443203738),(749,486447590205251631),(750,1053922586415644778),(751,657604719695413264),(752,544971292731129894),(755,1085473625417711761),(760,1090000867430719627),(785,116009685147786),(800,16376496307),(810,63227824889878),(811,1067411942136045615),(814,16712007864),(818,1121523315976560841),(819,55011880753130709352628256),(820,6973711533054597242934),(821,128655075270710),(823,1062978718233125003),(910,8855301942176215605295),(911,126457662546031),(912,121510599205058),(913,531472588544073778),(914,4353868498392762998809),(915,131956831797359),(916,495422350444281873),(917,4722659247634904252433),(918,3959685142),(919,9150422796067836272662),(920,1094503917638443206),(921,53332220182593),(922,38689795687281930933903377),(923,70376663924795),(924,47832715468825),(925,6161744005855139651682),(926,455617249380839685924370309218),(927,453139857111976738960368787554),(928,129758144315587),(929,15839617219),(930,752161614132011022),(931,954878033860771985),(932,1058448728514674830),(933,828762948495417479),(934,8670924591577570017474),(935,4722875425365424463904),(936,47832715681824),(937,436896996973305911),(938,576527829895405623),(939,16644882551),(940,131956831281259),(941,3959685134),(942,53330676506638),(943,1040432681274515591),(944,136351656632407),(945,16644489335),(946,136354878374007),(947,481917598943272974),(948,123154966519841),(949,8965991420966902775942),(950,136355079839911),(951,1121502422705299632),(952,684600475446075406),(953,132506923630800),(954,1044962122311065775),(955,559606930624056423382736355374),(956,136905506832562),(957,132506923581642),(958,103914385440826),(959,1121530463808848073),(960,102816283861146),(961,80273610948694),(962,1013416029567746188),(963,1008910230916694074),(964,1008911882130563130),(965,864771402066083904),(966,1008886590141939808),(967,837749804301860922),(968,436897546728898589),(969,123709890822338),(970,9150620955551824879681),(971,105565331054656),(972,819735405792378934),(973,1116998272918667321),(974,1040432131183337622),(975,1117015865104736310),(976,9150593972441799458873),(977,1121496924475826326),(978,14315123807345938333762),(979,136351925067834),(980,16309256349),(981,106115422896282),(982,103366643826827),(983,1121528813870252237),(984,1062978718233223343),(985,1117025761380720704),(986,1116998272918937664),(987,1117015865104982112),(988,133053792837696),(989,1085473625686343855),(990,136905506963634),(991,614087779582874218535739637825),(992,136905507012824),(993,136352327802993),(994,1121524407836917846),(995,136354475286641),(996,136354475802753),(997,1117015865105063990),(998,1040455772629557383),(999,1121520015226888345),(1000,126457260597382),(1001,837769589873180694),(1002,15704998011),(1003,131956831969391),(1004,1044962120432017583),(1005,1040432130981970062),(1006,8486340029205837258813),(1007,8929061886975671803965),(1008,842269348726947979),(1009,1089976668779077696),(1010,927847088032440384),(1011,15503745190),(1012,8486430085806564491350),(1013,927821796849270862),(1014,123155772080155),(1015,932347939015483531),(1016,1117025214578606256),(1017,131957099716711),(1018,16241320039),(1019,136355549806721),(1020,103366643867818),(1021,106115422937263),(1022,842274297670213779),(1023,9187573052621638787158),(1024,131957100232815),(1025,436896997308817433),(1026,616564265231199969267866681426),(1027,1053965469784858720),(1028,1085489020191482032),(1029,1080987070167130256),(1030,8892389116998013542594),(1031,38690090871222504845148185),(1032,517946946456313882),(1033,770182610516664346),(1034,12550873242),(1035,4353949547791886106646),(1036,1085491219483205826),(1037,1094477526070509718),(1038,531485235679338555),(1039,797207507151323168),(1040,806209208243904534),(1041,43432655667217),(1042,69823804902845401987997718),(1043,72846488431803294284185632),(1044,1116976274834137143),(1045,9150422825756194070571),(1046,1085484072456282306),(1047,4722911454162376327200),(1048,132506923581610),(1050,4722659249284775673885),(1051,8670902062582504743057),(1052,14764908605),(1053,134156593750236),(1054,1116999922856960055),(1055,4058747597217511890958),(1056,531455546046693401),(1058,1933532),(1059,1085497268072218825),(1060,851250702679670816),(1061,134155184119995),(1062,136903963353276),(1063,1080959577744744497),(1064,38690090871215907775381529),(1065,128656685785135),(1066,9150449786876590481433),(1067,1085494518957596873),(1068,995414828352340162),(1069,9150670557827942711496),(1070,58830046748701),(1071,995411529817456834),(1072,7084396498901283635258),(1073,38690090848701209583083568),(1074,9187577558973267247304),(1075,6530723924975274491984),(1076,1058442130840731787),(1077,8375371313497647243346),(1078,70376663900239),(1079,9039481123398356762680),(1080,12953452704),(1081,38690090848701209247350832),(1082,4169459582458442948622),(1083,43525498965730549813264398),(1084,1094477526070542490),(1085,15839494205),(1086,14564352146),(1087,106115489988761),(1088,50583038287901),(1089,1094477526070411414),(1090,4726373434563204095487767806853291),(1091,4722659249284238802973),(1092,553978492321464352),(1093,819750799357165583),(1094,10402136086),(1095,47830903504921),(1096,1094498968359362743),(1097,101167351906451),(1099,549502382632525850),(1100,517964540521439258),(1101,1099011915513651410),(1102,873796744135131270),(1103,136905574023384),(1104,544971293066723360),(1105,549504033309442113),(1106,1013429226123526328),(1107,1121528813870252208),(1108,6174621755),(1109,16443203754),(1110,43432856993809),(1111,32437740740630),(1112,53330676236302),(1113,576527830432210991),(1114,1121528814205984976),(1115,12953518240),(1116,4353827965996116664345),(1117,2147721238),(1118,43432856961041),(1119,1044962121035997319),(1120,16712098018),(1121,1121530463808970968),(1122,1094478076094898330),(1124,106115221422237),(1125,1121530463943065810),(1126,12953321625),(1127,16175038669),(1128,576514084523212829),(1129,47832447057946),(1130,1687649),(1131,576527830231138391),(1132,73148276912643758413807648),(1133,8596714223584733315142),(1134,576527829895536727),(1135,995365892903338016),(1136,869297544366366874),(1137,8966176093294126809288),(1138,1044962122311057582),(1139,1103497920874348738),(1140,4243233079294843084879),(1141,1099008066551611586),(1142,134703866249410),(1143,106115221397657),(1144,85217989885977),(1145,136905506832567),(1146,941322697374924832),(1147,106115422724249),(1148,9187577559523492823249),(1149,8633913992245169733770),(1150,576527830432440399),(1152,128654538793115),(1153,1121530462130856089),(1154,1013416031648415897),(1155,1035929081647349934),(1156,1085463728604979342),(1157,12282282134),(1158,67076383981627),(1159,950360688727310483),(1160,73449401725068866288173190),(1161,1121531011081502914),(1162,136905506881719),(1163,136905507045596),(1164,8560329705973794537666),(1165,1040455772629491847),(1166,9150666051479267770566),(1168,30238717460505),(1169,70376663965806),(1170,531487983854608409),(1171,4722659247085215547417),(1172,73753441168057331587858579),(1173,576525631207882859),(1174,75264635110851343077310496),(1175,544999334170386520),(1176,102815746990234),(1177,102816082509963),(1178,1121529913717571809),(1179,133606502310101),(1180,101167352135815),(1181,136905506832571),(1183,549497983914860570),(1184,47832447057949),(1185,133605831123122),(1186,10402136078),(1187,576527830633791575),(1188,544988885588344857),(1189,9003092100538791796940),(1190,247614305056154502556540919818),(1191,63227824889881),(1193,69521204522110359302250644),(1194,3959603214),(1195,129757137608891),(1196,106115489800225),(1197,136902151209120),(1198,1053945679448522926),(1199,47830903529497),(1200,770176012641493006),(1201,47830702178329),(1202,66526292623385),(1203,47833118097433),(1204,47832447057934),(1205,8523242525102871068719),(1206,73752776878049562263527483),(1207,120959232606368),(1208,70376865292398),(1209,1085496717980852429),(1210,2147721230),(1211,576527830432489551),(1212,43432857018385),(1213,7158129430352400441490),(1214,106115422748825),(1215,1040432681274695830),(1216,133605831155925),(1217,15944663572494),(1218,9187564044324886380738),(1219,517970587902730319),(1220,950324398467506198),(1221,833236304170188832),(1222,576525631207882811),(1223,1058466872939839682),(1224,75264155684702797849788610),(1225,16376365241),(1226,136903963377877),(1227,1117025214511448281),(1228,47830903496718),(1229,1008927826257715356),(1230,85217990074400),(1231,10133700634),(1232,63228093325386),(1233,869297544701911193),(1234,1094477526137757862),(1235,752166012648308758),(1237,16711909564),(1238,16175161564),(1239,121509458231453),(1240,1062959476242874525),(1241,16712007863),(1242,15839232149),(1243,869298094524833937),(1244,8523413684433464967302),(1245,1121502422705299616),(1246,134702792401050),(1247,1085473625686147217),(1248,1085473623807074449),(1249,9187577556774378152130),(1250,16241319991),(1251,132506990485680),(1252,100617260572822),(1253,9187582063121241071810),(1254,1094504467595583690),(1255,15839494301),(1256,16309305522),(1257,16309305527),(1258,133606435250359),(1259,4169459615997507411985),(1260,106115422830746),(1261,8560329705974532784322),(1262,833236304170287136),(1263,121510599155912),(1264,73450951463264434129584322),(1265,1835087),(1266,1121515617918664857),(1267,12550750362),(1268,132506923507913),(1269,16309305531),(1270,133606435250363),(1271,846779545692643467),(1272,1058449279075721355),(1273,846779546228490262),(1274,8633923006042299809963),(1275,391856600438218769),(1276,9150404751430072582169),(1277,8929309628392195866825),(1278,8634085135073625366571),(1279,576514083986341917),(1280,16376365243),(1281,16711909563),(1282,851250704827293752),(1283,9187573051525080752340),(1284,1085496717376848066),(1285,136903694917815),(1286,103366643867802),(1287,102816619405466),(1288,136905372786904),(1289,1094477525197996179),(1290,134156190974157),(1291,16376365213),(1292,16711909533),(1293,1058448728716075162),(1294,8892389116998885998786),(1295,16712007896),(1296,75264229494205337832972438),(1297,977334451627892768),(1298,102816686727318),(1299,16712040636),(1300,1121530463137759433),(1301,4353949547791953354777),(1302,16309256380),(1303,16309387452),(1304,126451287154774),(1305,9187564037178396377293),(1306,134703127953568),(1307,4722803379867624931353),(1308,16711688352),(1309,495439392941662250),(1310,52896777140706607834300448),(1311,43433863675930),(1312,4722875425365692899360),(1313,4722659249284238778385),(1314,53332220059677),(1315,576523981604839483),(1316,5755960665081769492512),(1317,9596829722),(1318,16376365235),(1319,136905506963668),(1320,792729752825897095),(1321,100067437764751),(1322,53332488683585),(1323,67707557569739948162424879),(1324,1085463728873414798),(1325,1058449279075868826),(1326,8670987639222433071242),(1327,62265952296756033513513011),(1328,72846451542859436610936974),(1329,1094503917571219669),(1330,8264690849054987042881),(1331,614076294640081469416294187040),(1332,1067476271821914268),(1333,1099001468609331356),(1334,4169256924873861890073),(1337,127008760782983),(1338,8892308041209067618480),(1339,47152829718798713500336160),(1340,752161614132011050),(1341,9003020029747459407968),(1343,1121528814205796553),(1344,508963937799643153),(1345,113259361722383),(1346,43433863675926),(1347,549505682912428097),(1348,48384350765111),(1349,123158188392481),(1350,927843788289327131),(1351,67707520608741791831752737),(1352,927847080649941007),(1353,8929021365024385925136),(1354,7158183480145401471146),(1355,824256600088977543),(1356,69823103782471361639809159),(1357,1040455772562309254),(1358,1094503917571063974),(1359,1035933472713662528),(1360,12550873258),(1361,8117414157133615939737),(1362,14832787602),(1363,1099011914573693074),(1364,1080977166776803345),(1365,1008908581582118970),(1366,819740900598718518),(1367,132506923630768),(1368,58034195302167282289475616),(1369,136905507045564),(1370,106115422945440),(1371,247614305056168015007240699910),(1372,1121529913986072764),(1373,9003092075247473909931),(1374,1080970025991790752),(1375,12550815914),(1376,56825417187140972093505674),(1377,8670987641421523443850),(1378,106115422830752),(1379,1058470170803527855),(1380,134156526633148),(1381,106115422879904),(1382,869297544299405472),(1383,1040428282691043463),(1386,1062964424447901884),(1387,1121530463741853880),(1388,16443203723),(1389,4464621031976145002543),(1390,106115422945456),(1391,553996086386753568),(1392,436884901741330464),(1393,1121528814205984944),(1394,16712040635),(1395,1053945129558458539),(1396,134156593750204),(1397,132504104665263),(1398,436884901674221593),(1400,4243246590093725286470),(1401,136905507037415),(1402,576527830432489519),(1403,136355549028417),(1404,72846525446946367144100034),(1405,9150422813659485626426),(1406,136355549880529),(1407,12953510048),(1408,123155503849561),(1409,136354475475033),(1410,5838708761),(1411,53331817357341),(1412,134702523932838),(1413,8634085116382599127127),(1414,8929233021562488823895),(1415,96768768655499),(1417,130301792723082),(1418,8117414157133615890576),(1419,133605428469948),(1421,1121520015226929305),(1422,58639839069350577686372486),(1423,576527280475324475),(1424,1116992771736944750),(1425,136905506914461),(1426,7969822190145430036616),(1427,576527830432440367),(1428,75263159416379038799962248),(1429,75264524660127665414070466),(1430,74961998034774437586477204),(1431,123159866613912),(1432,549504033309335631),(1433,72846488431799445993488416),(1434,616564265231199967617458257975),(1435,508942495779250208),(1436,576523981604872279),(1437,12953510064),(1438,1053944579198673062),(1439,106115490046128),(1440,136901480038550),(1441,96768768458791),(1443,103916198355094),(1444,101167351849095),(1445,1121529913986039992),(1446,75264635363083714307678375),(1447,75264635363083714307678358),(1448,134156727894237),(1449,106115490046112),(1450,1062978719843827886),(1451,1121530463808970936),(1452,549502382296875034),(1453,1121457336956403759),(1454,101167352037523),(1455,1008869544892760086),(1456,85772310077578),(1457,102816753614983),(1458,8892272009660383592600),(1459,130302598029450),(1460,62871780364736984255660168),(1461,846779546229465235),(1462,1085496717578084539),(1463,85772309971079),(1464,9150666051479267631279),(1465,7121289990348647784615),(1466,1058470171138932875),(1467,102816619511962),(1468,788223404419457159),(1469,1094478076094898346),(1470,1094477526137757831),(1471,842274297670189191),(1472,74961665642069549325713440),(1473,136901748514982),(1475,131957100347577),(1476,136904030462136),(1477,8855504632750777385130),(1478,824254950485901447),(1479,828762948696760467),(1480,6899911046516069187731),(1481,6936818046012461760659),(1482,102816686727334),(1483,1040432681274720431),(1484,4722911471757045719072),(1485,12550815898),(1486,9187564043226314096814),(1487,136905372475576),(1488,128658296397871),(1489,136905507012792),(1490,481918149437243418),(1491,58830046748731),(1492,106115422896298),(1493,134156257861819),(1494,16712081601),(1496,128655343706227),(1497,1089997561647743031),(1498,10200997911),(1499,517946396499173398),(1500,549505682912428129),(1501,8264843986837359870045),(1502,66498447197151379519078544),(1503,70730646787499311175688359),(1504,102265050841115),(1505,102264782405655),(1506,12215058455),(1507,123154966257689),(1508,25840670973969),(1509,66528171712537),(1510,481917598943272977),(1511,1085495067438088337),(1512,13087752347),(1513,531472588544073766),(1514,25840670916625),(1515,576496490458308633),(1516,134705208361089),(1517,134703195054263),(1518,43433930907686),(1519,10805010454),(1520,576527830432407599),(1521,1085496711000506394),(1522,8302030247994227081244),(1523,594274090083935931278956806284),(1524,869298093920878737),(1525,1013416031648342161),(1526,1099011913835569335),(1527,50582501416986),(1528,25840670949393),(1529,32438747398161),(1530,9187523495984113320089),(1531,828762947891437703),(1532,6899789433930282745942),(1533,846779546229514387),(1535,1058470714988478519),(1536,1117021915438833750),(1537,1058442681200525451),(1538,1040455772562309263),(1539,70729798237268071574225031),(1540,1121530462734844057),(1541,4563997770212103571511408359211094),(1543,8486515654199484530774),(1544,1062978718568915114),(1545,1085496716705767594),(1546,133605830836370),(1552,136905506881729),(1556,106115490013344),(1557,132504104624303),(1558,544971292731113504),(1559,8523413689380864647334),(1560,851233660249440288),(1562,126456052375695),(1564,436884902009765920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300437a855714c9 0x6a41968b7108a2 0x18c33086eb0d26 0x1efc375432d89a2) (w 0x2dc416b84568f7f 0x1bc43df806309a2 0x10c354823b065a 0x6a4217423b8cc2)) (q (w 0x2d2c37a87f50aae 0x6a637784d10d26 0x2e8c0f6831d135d 0xc6c0d442d78b4e) (w 0x2e244d784268353 0x120c2b4856b096a 0x2e5c4d9851f0442 0x1bac35f831b0352))) (q (q (w 0x291c37a41a980c6 0x1a4c2688b4b065b 0x2b222abc6ef0976 0x654123851f0442) (w 0x6a4378831b0aae 0x198402184d10476 0x1aa4375858900c6 0x6a661886ea8087)) (q (w 0x1bac349855d1771 0x1bdc02186ef0996 0x26bc53b423b8eae 0xe64423431b8d7e) (w 0x77c0fc831b0aaf 0x72218dc4b10d52 0x26b4206831b11ea 0x1aa437585890d26)))) (q (q (q (w 0x1b6a18dc0430382 0x8ea3dfc57d099a 0x79c0d4423b8636 0x13043ab881c8353) (w 0x1aa437586f30d26 0x18a18dc23b0086 0x2c7c37a483393aa 0x1bcc260831b1066)) (q (w 0x1bac2c486930476 0x8ee37b80430d52 0x1a4c2ad87950dd5 0x15a218dc6f1098e) (w 0x274c2248c310cae 0x195e03186930a32 0x176c24d833d08b9 0x95c32b86ea867b))) (q (q (w 0x156c37b86eb0b12 0x60a22ec693098e 0x18c413e8281020a 0x18c11a86ed056a) (w 0x13c434981ad0ab6 0x12041cc84ec820b 0x15ac25b885e8307 0x146408285070ad2)) (q (w 0x60c03186bf041e 0x15ac25b85c2820b 0xa6c31889af0ada 0x1a4c08286bf052e) (w 0x7842fa82570306 0x11740ef81e503c6 0x156c37b86eb0b12 0xc6c34986f1098e))))) (q (q (q (q (w 0x95e46f856c820b 0x5e0d684c7002d 0x79c00b825d057d 0x16242308a410532) (w 0x18c11a86f70de6 0x414376864d0d26 0x1aa411d86f10636 0x2aca00bc0430dd6)) (q (w 0xcb425885891092 0x41637785890d26 0xdac56a82b51491 0x4140ef81c9138e) (w 0x132c2c486bf0962 0x99c16b41058dde 0x18c4243823b8d7e 0x18c15e82970536))) (q (q (w 0x9f6349855b0996 0x8e403189dd0b49 0xcf211cc6930ab6 0x8ec2e986f50896) (w 0xa5c14d86310b2a 0x9f40f181e10472 0x1bc417c855b035a 0x1bb437784cb020a)) (q (w 0x162403186930c9a 0x11fc4d9410589a2 0x1bac031810503c3 0x4140d486f2820b) (w 0x6a602186a9002e 0xa6c31882d70659 0x1a4c35f82671872 0x1bbc03186eb0b12)))) (q (q (q (w 0x41437981e70982 0xbcc4d7884c83c7 0x289c25a89b30906 0x1afc15e829b0c62) (w 0x1bac2c480630d26 0x1bcc0f381a903c6 0x10c3548017020a 0x78e0f38c308353)) (q (w 0x2b2211cc5cd09ad 0x1bcc0f1823b8a3e 0x5c0d486eb020a 0x26c200bc6a90086) (w 0xfdc2a740438aae 0x5a082c26d0906 0x5e35486eb02b6 0x6a61108227048d))) (q (q (w 0x5045d281ab0ddd 0x6ae031869304a2 0x132c5ad41e38dea 0xbe41ca884684a3) (w 0x1afc288893511d6 0xa663ab87e884fb 0x6544bf821f0499 0x2fc33082990637)) (q (w 0x18c3ad872d00ca 0x160c349855d0db6 0x5c21486a90dee 0xcb651f86608533) (w 0x24dc13e84851439 0x9f635f851111d6 0x26b43c9843913f5 0xcf613e84290d7e)))))) (q (q (q (q (q (w 0x1bd419e81ab0de1 0x1a4c00b810d04fa 0x99c5a541ab8532 0x303a13ec93508a2) (w 0x159a19ec6ef0fea 0x120c4d943998a3e 0x9f419e83990f26 0x1a4c2ae80630d7e)) (q (w 0xbe421b8a2884fb 0x144449a891711d6 0x9f437881e30d7e 0x1a4c00b810d0356) (w 0x14744c241ab8532 0x99c2a6854f03c7 0x9f635f84b70b8a 0x12d413385c507c9))) (q (q (w 0xa6400b80630d7e 0x1afc11c433d8356 0x207c59e42398a22 0x1bd21ccc063032a) (w 0x1bbc17c8239092a 0xcf437883290732 0x12b413e86f3097e 0x1b6c35480630356)) (q (w 0x1a4c00b855d0852 0x147c4b641ab8532 0x1aa434981ab052e 0x1dfa0d5c299002e) (w 0x147c2b38793086e 0x6ac2c386f304fa 0x5c35480630d7e 0x43436d832d0532)))) (q (q (q (w 0x6ae00b86930852 0x2c9211cc7670de1 0x12dc4e7427d84ca 0x10841cd84470b6e) (w 0x54c31885f50c26 0x1aa435f814d02ae 0xa660d58147002e 0x74c12480e90119)) (q (w 0x2dc09d81a90442 0x29c3c1432d84ca 0x3ac03482491816 0x244078802d01d2) (w 0x16dc027832d012a 0x263a053c6bf088e 0x198403282390d7e 0x111c05383f307da))) (q (q (w 0x1b6c0a3801700c6 0x17d40a686310d26 0x6ac0a9861302ae 0xad409d40e98d52) (w 0x2e413280fd010a 0x3ae35f843d0722 0x29c33081e701d1 0x18c42fa861301d6)) (q (w 0x10a40a6815702a6 0x51c00b86a900c6 0x29e14c86f30356 0x1084074c14d0c61) (w 0x6ac00b86a9014e 0x29e0318263002f 0x22da075c0171192 0x1c22053c017014e))))) (q (q (q (q (w 0x1b9a078c7590fe6 0x1c6a0d5c713098a 0x25a211cc5290a5e 0x8042f0429980b2) (w 0xcf65898138865b 0x25a21ccc1e5105d 0x6bc4f743ed80ae 0x117605f865487e7)) (q (w 0x1a22241c8d30d0d 0x267a243c63f1282 0x288c2a64495828e 0xb4416a83d68937) (w 0x170e0f282bc8b4b 0x4fa2e9c075159d 0xa821e5c4310796 0x1d7c2e442a18b3e))) (q (q (w 0x167e299852f0e1a 0x1a1a2edc8d30039 0x21f22f0c5370a5e 0x1454496464d8152) (w 0x1bb60d88b788caf 0x1c8a280c5011181 0x1944b447598a6e 0x1fa603a81dc8f2b)) (q (w 0x51c3f9c9410c65 0x20ce5ab86fc903f 0x92408880d30f19 0x18ea421c7fd0f02) (w 0x15c2f2484d9282 0x10c242fc94112d2 0xf8430048958f3e 0x12ec37248c78862)))) (q (q (q (w 0xdc42fe48df898a 0x1b8247acaa90be6 0x18fa47fc4cd0996 0xf8432a491f9176) (w 0x24d635b86b5125b 0x8fe0678255047d 0x4b6096811f051d 0x24de29b85330d01)) (q (w 0xfea444c2531111 0x152c1de893d863a 0x66c3f349518a9a 0x27e4303496d8016) (w 0x215430549859052 0x11fc2a748299052 0x263e08f8a0290ab 0x17b222fc51f08bd))) (q (q (w 0x117a4d4c67307da 0x234c33349b187b2 0x273e0a380ff131e 0x26e40dc84b10915) (w 0xb7c00582d9001e 0x2b9428f89af0a96 0x117c1fb80ef1406 0x2aca4f7c2ad0522)) (q (w 0x2b924fcc1ed14d2 0x117c1f78a0314d2 0x28a625a8c10943b 0x26c44e789ef1439) (w 0x27be1f685f6939f 0x1fcc33e814702d2 0x51c4e78a1d8cfa 0x4b450149cf830a))))))) (q (q (q (q (q (q (w 0x15542ac8712947f 0x129416d874c948f 0x1fce3f9867c8e9b 0x1722524cba10af9) (w 0x29962aa8a4713e2 0x82c4e74a698afa 0x924073845e94df 0x273c1368a6f14e3)) (q (w 0x29be2c489a8939f 0x51c53789ef0cf9 0x12dc2b649ef82d2 0x1214537c9af05e6) (w 0x29de2a6854f0a3a 0x27944d7882d1465 0x29de53b83f707de 0x16242c286b30d4a))) (q (q (w 0x29dc37e4a7d84da 0x29f436186ab0b0e 0x27be15689ef04da 0x18a44a0820b0ce5) (w 0x82c3f94a778b12 0x27be0a389ef14ee 0xe841d287790d69 0x18a42098103080e)) (q (w 0x250253bc5710b12 0x1e8c33e4a7d828e 0x1eb4089881f0142 0x28fc53b82ab051e) (w 0x273e0c289cf13de 0xa4241fc4cb107d 0x15c0f2898f12c2 0x5a42fa82ad04a2)))) (q (q (q (w 0xa142544961830a 0x27944fc84b50662 0x1bd437885a707de 0x263e35f85550ab2) (w 0x263c2be82131389 0x117a4c7c67b04a2 0x1bac2c4898f01de 0x1aa40c289610416)) (q (w 0x24a443e40ef939e 0x1ffc28885a70a0e 0x1bd23ffc67b138a 0x9443ff89230cae) (w 0x18c41398413030a 0x195e3758147147e 0x3bc32b826d14e1 0x273c37586a90b12))) (q (q (w 0x195e11f870e81df 0x12c44e6835d1665 0x18042fe85fb04aa 0x132c263865717aa) (w 0x17fa32bc0cf0982 0x1ffe5ea8601125a 0x195e067857d0cae 0x12c4496c2250ad1)) (q (w 0x131c342868312c3 0x195c2be82ad0982 0x8043e48185028e 0xfb430046578ec2) (w 0x84c343498f847e 0x51c32b8555131e 0x26a43b08201030a 0x3bc0b48185028e))))) (q (q (q (q (w 0x8fc4a0863e8caf 0x199a11fc7610402 0x1f2411f89a98f3e 0x18a44a08672847f) (w 0x51c32b823f139f 0x12c438a423f81de 0x130426386578e32 0x1c6c2aa857d13df)) (q (w 0x17f425885fa947f 0x168c16a801894e3 0x116c2e785d10b6a 0x15ac285853b034a) (w 0x1034208840f06f6 0x131c53884310e66 0x661f084c10996 0x131c35984b10d61))) (q (q (w 0xccc25441a58982 0x116e468863886f7 0x116c25888d10c75 0x1c6a29dc65707c2) (w 0xbd42dd45a39246 0x173e468863c8b6b 0x8e42d183e11246 0x82c11f45d18432)) (q (w 0x29de1f0850e847f 0x33c12a82ff1049 0x1c9c34287190b96 0x195a554c4c1034a) (w 0x275e256860113ae 0x2b3e2ff850f0e2d 0x10d42f4837d0d09 0x20be4eb83e1105e)))) (q (q (q (w 0x1adc2f68a770d65 0x1c74554882f13af 0x6e424884b1093e 0xa3c14687ad021e) (w 0x5a409682ad0ada 0x2cca38ec185028e 0xf8422d482f871a 0x2136426868494ef)) (q (w 0x130453b8aa98962 0x244dc4ad1898e 0x11444e68c1506c6 0x2ccc12a866686c7) (w 0xe3424383e115a2 0x21360c284c1109a 0x1ac406783631269 0x213433981a50d5e))) (q (q (w 0x24d60c284cb098e 0x18e24e6c2550e9d 0x15f42ac89cd1552 0xf8433387611282) (w 0x20bc4e6863a9553 0x2aa433382551282 0x121e0c2848707c2 0x1c740be8935139e)) (q (w 0x8fc07787c9028e 0x1c7615587ac8ccf 0x2b3a1bdc1b506f5 0x28fc1f0801912e2) (w 0x127c60a89d70472 0x15b408781b90962 0xab4147828d0f5a 0x6140a38169025a)))))) (q (q (q (q (q (w 0x2a424f8508926b 0xa3c14687ad0226 0x1c524ebc2ab139f 0x168c4eb8a3f89fe) (w 0x15a24ebc18513de 0x15f24f7c2ab17b6 0x275c4f74aa98796 0x18fc20981030796)) (q (w 0x14ea4ebc1470db2 0x2b3e0c284c1098e 0x14a445d84ff0c71 0x1eb40f3884895a3) (w 0x12c445d85d50c76 0x2fc06980d115a2 0x2b3e0c28acf1392 0x116e0c284c708b5))) (q (q (w 0x272406980d10ba9 0x22ec05f89c895a7 0x116c1bd8ad315df 0x21be437856888b7) (w 0x2fc124824f140a 0x28161f0852915a2 0x28141bd88d115a5 0x275c56783e108b6)) (q (w 0x2bbc314445b828e 0x8fc333893508b6 0x3bc3e4834f028e 0x116e2ac86fa847f) (w 0x1bf2333c1471439 0x24d640384c10962 0x210e10582651085 0x275e105899f1391)))) (q (q (q (w 0x8fc33388430fda 0x17d211fc185028e 0x199e35481470732 0x1bcc378838d06ad) (w 0x14121abc4c1098e 0x1bcc2b08adb0b52 0x16a625684b1139e 0xbb417784271359)) (q (w 0x1d3c379838d10b6 0x1bc410985a906c6 0x248c2be86f50ab2 0x1d8c333816906ae) (w 0x1aa40a3867b0f36 0x3bc3e4823f0dee 0x25ac3774363830a 0x199e15684cb0b53))) (q (q (w 0x4b4421cbdb0ad5 0x199c4b886f50432 0x1bdc35f817d055a 0x61407787c9047e) (w 0x12c44f7412d86c6 0x130426386f30de2 0x40c24a46678d7e 0x8644e481690c62)) (q (w 0x4b433389710dea 0x1f2411f86f706c6 0x3be215818501de 0x214c26084b10dc9) (w 0x23d4219412d899a 0xd8e2ac86e2847f 0x1b9242dc9230bfd 0x172a4e7c4cd0982))))) (q (q (q (q (w 0x2dfa143c2871272 0x15f250ec26d01a6 0x14bc4914ad18f72 0x2c464ba862895df) (w 0xaa44de4a919522 0x170e14b85c2937b 0x16f21ccc3990ded 0x72220ac417082a)) (q (w 0x12c451743938726 0x2c4e10c89c8882f 0x7258cc20b1391 0xfb42f54b1f92d2) (w 0x4342ae8aa887db 0x33c39685ea968b 0x19c25adc88b00ae 0x2de63ad8b7192d2))) (q (q (w 0x17aa5bfc18516b6 0x222c02b85370e6e 0x5a5bccb79030a 0x3bc0a38b7f96fe) (w 0x2e9625888b4970b 0x1a6434d8baf871a 0xe343b94bfd8d3a 0x1a145d786829803)) (q (w 0x131c5fe87510d02 0x189a605c4c10996 0x303e3388c0d9282 0x157420987550c49) (w 0x16246058c0f168a 0x1d4434a4c0b830a 0x302e00b8c0b0cfa 0x3bc0a38b8502d2)))) (q (q (q (w 0x1e543484c0f8856 0x22bc31747958ce2 0x502608c0cf150a 0xfb43384c178202) (w 0x3066522862487db 0x502606c7511819 0x1e7c60c4c1b838a 0x5a400b8c0d0cfa)) (q (w 0x3bc0a38c0f170a 0x51c3a88672970b 0x279422f4c0d8d16 0x15ac2b48349181f) (w 0x303400b43498d4a 0x20b25c2c0ef170a 0x1dcc28e835d0e82 0x11fc5ab84b10e83))) (q (q (w 0x131c34e86990d36 0x922606c4c10996 0x169c0738c19841e 0x30342be85550d3e) (w 0x288426b4c1d84da 0x169c5d180e707de 0x14bc34c869f0a22 0x9b400b8c1d0a66)) (q (w 0x3bc0c28b850856 0xa7c0d18260983b 0x68e15e82bf039a 0x29c45ab847f0e81) (w 0x9862fe85f90bf6 0x132c263829f97e6 0x9b40c281470982 0x7b446b85fe8e83)))))))) (q (q (q (q (q (q (q (w 0x307e2ae82bd052e 0x17fc611c51116ad 0x15f4299852f0bf2 0x2d142068c1f109e) (w 0x6140a380570aba 0x14bc4c6484f84da 0xfbc16f84d6983f 0x30962d3851105ae)) (q (w 0x51c3a0884f0eb5 0x30745c280ef002e 0x213e5d786388e83 0x1f7614d87dd0c76) (w 0x4343ee8c1b0579 0x61426084cb098e 0x7b446b863c8fbb 0x306e2ae82bd052e))) (q (q (w 0xe3445388dd0c6d 0x306c0ef81e70c76 0x15745a2840d0826 0x1d040b487dd1837) (w 0x3bc00b8185028e 0x18f23a0c42b183a 0x272c45a4c1d8a5e 0x24d437e86f916ae)) (q (w 0x272e36184c10996 0x307c14b8c250dfd 0x17dc0be81e5057a 0x303a613c26d028e) (w 0x79c37e84eb096e 0xa6c15e81df14ae 0x272c61381690c66 0x9b400b8185028e)))) (q (q (q (w 0x1d0434a86c3170a 0x305c3194c2781de 0xb5c37f4c3382d2 0x79415e8c1f052e) (w 0x1b0c0a385f702fa 0x1b7426680651866 0x5c0c28147184e 0x1d0434a8b8504da)) (q (w 0x11f4218474181de 0x131c34e869b183f 0xf840c281470982 0xdac0fc81c8984f) (w 0x143c39987d50d3a 0x30ce0a385eb0afa 0x30cc0b48aab0861 0x1e9c35083e1184e))) (q (q (w 0x1d040778017028e 0x30ce0e2875a984f 0x7e41238469155d 0xad42b4822516aa) (w 0x30de5f985fc955f 0x29c42fd8aaf0bf1 0x132c2608c3717e6 0x30cc4c58185098e)) (q (w 0x309c5c2814702fa 0x2912557c0ef030a 0x30de38c863b07c2 0xf8461dc4b104ad) (w 0xa5c14d863f0c72 0x131c2608c37057a 0x2abc0b48c33030a 0x5c3a08c27028e))))) (q (q (q (q (w 0x15f2557c0ef030a 0x30de2588c338faa 0x15744a38bf30c01 0x104c4a3863e987b) (w 0x13aa61fc55d168a 0x5a461f4c37986e 0x51c6138aaf187a 0x1d040778017030a)) (q (w 0x309e5f985f6955f 0x30fe34a8185028e 0x30fc0b488870c65 0x221e0778695028e) (w 0x221c0ef8a570391 0x61426088070dfa 0x16b434a855d0afa 0x10ac3a080ef155e))) (q (q (w 0x241c25b86408e83 0x147c22f8b5713ca 0x1f24320c6c304da 0x221e2c485870dfa) (w 0x24e4073819f0a9d 0x2abe1368249048e 0x1d065c288870e81 0x221e0a38bf30bd9)) (q (w 0x1acc3578baf0d61 0x2d1426084cb098e 0x221c0b486290826 0x5c0c2842b028e) (w 0x3bc3a0868b0d56 0x221c0b48ab0975f 0xf843458185028e 0x3bc00b8baf0d6e)))) (q (q (q (w 0x11525d7c7410d56 0x22d45aa8c3f841e 0x6b41414c418962 0x221c1c68c410d62) (w 0x3bc3458185021a 0x1acc55782010ae2 0x1f243a086ab0b0a 0x3be2158b85175e)) (q (w 0x2b023a0c15b11a5 0x3fc15689f1016e 0x15c2fa85fb0e82 0x17ee0c284c71116) (w 0x9443a0c15b12d1 0x9cc2a74251830a 0x1a0400e868508fe 0x9440c284cb0982))) (q (q (w 0x1eb422c42518bf6 0x17ee10c8b7d182a 0x20044f8875f0b95 0x22c2443c7fd0e4e) (w 0x30c2445c18500ae 0x222c07f8a0d02b6 0x944136826103ca 0x3bc26084cb098e)) (q (w 0x69c4984251830a 0x5040f280ff0396 0x17fa445c05702b6 0x10ba458c555184a) (w 0x222c2fa85e90a6e 0x9cc4584a0d830a 0xab40c2888b141a 0x28360ad8c389117)))))) (q (q (q (q (q (w 0x1eb42cf4aaf83ca 0x167e13687fd0416 0x9b43fe8a1d14c9 0x4144d78a029583) (w 0x1fd42cf86bf0dde 0x17ec560cac10afa 0x1ff42c48aaf052e 0x167c2be4b8584da)) (q (w 0x9b43fe85fb1162 0x222c5c282ad0bea 0x9462c4818504a2 0x1e7c3428c3b0d05) (w 0x56c2c489690b3f 0x222e02b84c70982 0x162444583990cf5 0x56c2c485c302b6))) (q (q (w 0xab4538856c8b87 0x18041f08431081a 0x56c2c485c30bea 0x27ba2e1c4c70982) (w 0x95a445c6d90cae 0xab444583e10032 0x162426384c10af6 0x25aa00cc15b030a)) (q (w 0x132c00c86ef055a 0x660c282510b86 0x56c0e68237131d 0x167a11bc05703ca) (w 0x1e7c2be850f0ab2 0x162415682bf046e 0x299c0f2876302b6 0x8de0ad858903ca)))) (q (q (q (w 0x21bc2ac89cd14e1 0xf8412a82ad0afa 0x8dc2fa85e90c02 0x8de0ad85890ec6) (w 0x299412bc0d31631 0x1ff42fd82390afa 0x162415682bf049e 0x6140f2823702b6)) (q (w 0x93c3fe85fa8b3f 0x25c415686f5057e 0x16240f2859f0dee 0x167e0c2823702b6) (w 0x9943fe85fb10b5 0x17d43008529055a 0x94400c82370b3e 0x662158589030a))) (q (q (w 0x8de0ad85890e55 0x15c0ad8b1f08bd 0x15c3a04251830a 0x190c0d186248b3f) (w 0x167c0ad85890cfe 0x3740f2805704a2 0x94629c8019030a 0x614128885f0bd1)) (q (w 0x18c2128c01902b6 0x61412885f51792 0x217a128c01902b6 0x56c2c4839902b6) (w 0x17d44a085e48733 0x61412889a90732 0x94600c815b0b12 0x18ec31b8ba50c71))))) (q (q (q (q (w 0x10c4399841306d6 0x132c263845f07b2 0x56c2c481850982 0x167e2c48aee8733) (w 0x194431e87050345 0x2abc14b85fb0b3e 0x79411a80dd0732 0x56c0c2858900ae)) (q (w 0xe6613687fd0a72 0xe642e1c9750c61 0xe660ad818500ae 0x18e42fdc3e1183d) (w 0x56c2c4863f0c76 0x2242399c4c70982 0x1c6c387871508a2 0x10c41d083a507c2))) (q (q (w 0x1ccc0818413080e 0x16242bc84cb098e 0xdec569473382b6 0x18f410c8acf140a) (w 0x167c0ad85890c7e 0x15c4ba81850e66 0xe642e1815b030a 0xe660ad818500ae)) (q (w 0x130426584c704c1 0x169c43e8bec84c3 0x248c2ff85c38a22 0xf2c13687fd04c2) (w 0x231c20985f50206 0xe642fa85e50826 0x10ac0ad8589030a 0x11ba00cc01904a2)))) (q (q (q (w 0x98616f825185b2 0x10c21ccc40d1405 0xe640ad85891362 0x10c4200813e8733) (w 0x1d06109895c8e67 0x4cc2a6834b13c9 0x9cc15489bd026e 0x13c046434b816e)) (q (w 0x169c1f789f890b7 0x18ec427863690bf 0x21be0ad8ae0909f 0x1c5425882ad0085) (w 0x95441e87190e1e 0x132c26381c510de 0x1e9241ec1850982 0x10042c5843306ee))) (q (q (w 0x56c2c488d30212 0x10c21edc3db07be 0x194c1ed88d30802 0x10bc4e686d70e0e) (w 0x17402f815b0b12 0xab432b8a2e87b7 0x10bc2ac85550e36 0x15f21edc3db07c2)) (q (w 0x61441e83db0e66 0x25a4067815b0b12 0x25b402143db82b6 0x1a0434182ad0962) (w 0x130426584c70d0a 0x105a329c18507bf 0xde43d24707855a 0x1634208840f15be))))))) (q (q (q (q (q (q (w 0x3242c587070d0a 0x155434186870e66 0x174329857d0ab2 0x56c2c4818500be) (w 0x194e33a86430cfe 0x15f452a84010281 0xf6c3cf865307be 0x640ad8589030a)) (q (w 0xafa1edc3990ec6 0xf7e0ad8589038a 0xd5e0ad858906ad 0xe340e484ff0de1) (w 0xafc0ef81e70de6 0x6141ed879b06ae 0x1d8c00c815b0b12 0x162442643578732))) (q (q (w 0x162424343db82b6 0x25d21edc3db02b6 0x20ba1efc15b07be 0x156437884018962) (w 0x1d3c37983df0afa 0xf6c37b879b0c62 0x6141cc876306ae 0x10ac00c815b0b12)) (q (w 0x1ff4143888686af 0x67c12842878222 0x91c48384590026 0x444143820b143a) (w 0x1304507826d0ffa 0x116460a419f830a 0x29a2128c21916fa 0x30945604399855a)))) (q (q (q (w 0x9b42c4819f055a 0x289405f88ba833f 0x131c427826d07b7 0x56c0c284cb0982) (w 0xf7e00c8357033e 0x235c31e81031551 0x14bc209863c890f 0x56c2c48487085e)) (q (w 0xdec25a8c0e890f 0x9b43fe8113001e 0x194c52384868ca7 0x17240da8b768ca7) (w 0x121c5238a1d0aaa 0x121e13687fd0ca6 0x170c24383db0c61 0x9b43fe819f07be))) (q (q (w 0x9420cfc35702b6 0xf6e088810f04ca 0x175a1efcb990e1d 0xf7e1ef875f1732) (w 0x34c03781991531 0x4445fc4487805a 0x12c406985dc8ca7 0xf7c206856d144a)) (q (w 0x43c08882ad050e 0x131c26584c104ca 0x232143c667141e 0xf64090843506d6) (w 0x15f233fc0fb01e6 0x19fa383c5890472 0xe6401680d300de 0x16241328239021e))))) (q (q (q (q (w 0x25c437a439982b6 0xf6c1cc867f8dee 0x6141438a0f0b12 0x2dba143c15b0b12) (w 0x82c38e4399800e 0x3444e443db8226 0x67c14383db042e 0xf6e077801906ae)) (q (w 0x131c5d084870bb9 0x24e411180f28e3b 0xf7a3d2c02d01a6 0x2e6a1efc7fd1776) (w 0x29dc38a482f8432 0x20f429d837a907b 0x132c263866707be 0x25c42e443df8982))) (q (q (w 0x1c1a29dc2510bae 0x174414a4667948e 0x20bc33f8667036a 0x1ff43d283df0a76) (w 0xa1c0ad8589030a 0x3bc0cf83db04ca 0x6621583570032 0x67e14789f10ed5)) (q (w 0x200200cc9e30031 0x19e2143c72708a2 0x216c594435791a6 0x1b321edc013005a) (w 0xf6c16f82db0956 0x103451141b7836e 0x13406d813501ee 0x2dc0ad81b7000e)))) (q (q (q (w 0x8bc206849a836f 0x15321edc133026a 0x2ca44f280311226 0x441ed804f07bf) (w 0x131c0ad8055036e 0x19c20dbc0b7030a 0x1d4434243db821a 0x28ca24dc4c102b6)) (q (w 0x9cc22f83df084a 0x6dc58f45d197a2 0xe342e8827308be 0x56c5bf8bfd0936) (w 0x131c26584c1002e 0x64077842b030a 0xf7c212856a836f 0xf7e139851f056a))) (q (q (w 0x30ca24dc04f0269 0xb6c2c98a5d0bc2 0x174616f82dd001e 0x5c2e883df16fd) (w 0x3bc0db858902b6 0x7945e641b78032 0x29742ef878f0d9a 0x2c007801105b6)) (q (w 0xad458a45d185be 0x17446078425016e 0x2dc15a81368ba3 0x1c745a2840d0ccf) (w 0xb6c5e88a5d0f1e 0xb7c005800f0022 0x16240c285d107be 0x5c077842b02b6)))))) (q (q (q (q (q (w 0x2de20dbc1b70032 0x722e8c15b0b12 0x56c606845f0ea2 0x1d4411b85e88e0f) (w 0x2d6c3838b71049e 0x56c0c28c0b0ba2 0x8de00c81b7002e 0xd5e0ad8a8d06ad)) (q (w 0x1e546088c170c49 0x61411b835700ca 0x6dc00c801702b6 0x131c14f8c0c846f) (w 0x56c0c284c10996 0x15c0d1429f84da 0x1a5c2f5862703ca 0x68e0ad85890c8a))) (q (q (w 0xa6c42f859f0c79 0x2d121abc26d052e 0xd5c55785e50826 0x61406e829f0346) (w 0x8d429c815b0b12 0x6143ee8c0c8347 0x169a14fc15b0b12 0x2aa42aa869f1446)) (q (w 0x16243138aab0206 0x68c14f8c1b02b6 0x9b40ad8589030a 0x5c0db82370856) (w 0x100434d41a38032 0x10bc26084c70d3a 0x33c1f082550e66 0x16241f686710d42)))) (q (q (q (w 0x307c34141b782b6 0x131c3a9879f0d0a 0x1d8c0db85890982 0x20740ad8185002e) (w 0x1d8c00b8185036e 0x17ec34d41b78856 0xa0a11bc6a10d3a 0x1d741008579038e)) (q (w 0x93c39680bf0492 0x6140ad810d15c2 0x61426084c7046e 0x6400b81a3036e) (w 0x1d720e3c58902b6 0x131c11b81c7038a 0x56c2c481850982 0x71600c81a3002e))) (q (q (w 0x1ccc34f80bf1831 0x16241f0857d0aaa 0x56c570824f02b6 0x17ac1c68c36838f) (w 0x77c0f381e50d3a 0x16243d386a1038e 0x20ac38a41c7830a 0x15f40f58238846f)) (q (w 0x16245a2855d081a 0x8ca0f5ca0d02b6 0x145c13282b5041e 0x8e40c182f30172) (w 0x13ac25b881d0eae 0x77c0f38719071a 0x2d14209863f03d6 0x6142c48c3d0db2))))) (q (q (q (q (w 0x14a421741eb82b6 0x7ac294881c853f 0x6dc00b81c5038e 0x6621580190346) (w 0xf7a0d1c25510dd 0x17dc3f981b78d86 0x3bc33e896900ae 0x643758701030a)) (q (w 0x71e32086fc838b 0x235c37f41eb8b0e 0x1bac0c289cb0b86 0x64380826d0ffa) (w 0x1c040f5842b038a 0x19520e2c1c50032 0x3bc0db41eb87b2 0x53431987690e02))) (q (q (w 0x15a20dbc019038a 0x24d415581c58a36 0x14a400c8185150e 0x6de00c86eb036e) (w 0x27c43c6821717f5 0x444087878c86af 0x82c132890687bf 0x1b0c13982d687db)) (q (w 0x10be25881c48803 0x1e84217874f0df9 0x156437d8571030a 0xd5c06989c8885f) (w 0x1e1c200842f0432 0x1bec2aa86ff04f2 0x217a1abc0190ab2 0x155437f842f04e6)))) (q (q (q (w 0x10be00c81b706ae 0x295c0f381c90df9 0x344089459f83be 0x170e4e4828f0f5a) (w 0x155437f842f0432 0x212400c81b706ae 0x6142ac86fb0b3e 0x10ac0db85710032)) (q (w 0x26bc1c382fc86af 0x1bc24f84a30ada 0xa3408783df182a 0x1c8a1c3c6c3051e) (w 0x864100867d0f42 0x1bfc37d8401070e 0x1bac2aa85590f0e 0x18cc215857704f2))) (q (q (w 0x6dc1ab814d0ed2 0x146c2b541b78032 0xd5e3618c0f084a 0x16b42be89350389) (w 0x6141ab81c58f92 0x250437543578032 0x641ab8633029a 0x1bf42c38a40870f)) (q (w 0x1a5414d81850c82 0x19f40e28633029a 0x6dc0c28357070e 0xa6e15a81c58032) (w 0x18cc1abc14d1281 0x64375867d0536 0x11b440984aa870f 0x1e34199806b06d2))))))))) (q (q (q (q (q (q (q (q (w 0x8840d4824901a2 0x1be41c6848704ca 0x130426588070dfa 0x15f2200c297030a) (w 0x1004613442f8f92 0x71a200c10d030a 0x534200842f1146 0x7141c3829b0c66)) (q (w 0x71e00c81b70d2a 0xaf428881e71065 0x14bc13686f90dfe 0x71c2b985ad0a66) (w 0xe1c14d8633029a 0x1bac0c281c5052e 0x1a542ae842b0032 0x2b5200cc019036e))) (q (q (w 0x7244e381b78556 0x127c1c141c58962 0x17920e3cab31182 0x2d420b3c16102ce) (w 0xa6e2b4856b093e 0xe0e11c84f90ded 0xe1e17c819908b1 0x1502200c2730b4d)) (q (w 0x1564388442f87c2 0x3c00885c6890f 0x19e412a86e889f3 0x1bbc29a867a8b3f) (w 0x14bc38645d1926e 0x18c22fdc7f50dde 0xe9427e4641983a 0xae238ec2050e0f)))) (q (q (q (w 0xb6c52e472383be 0x92a393c2df001e 0x8841a4474f94f2 0x2e8a1a4c5110f7a) (w 0x1c7435a475384e6 0x1d762ae844908a2 0x11fc25889c30ee5 0x1dae3be86288ed3)) (q (w 0x15543c3caf30d69 0x156413f86588f2b 0x1aba3d2c6af0d62 0xa3a13fc67304fe) (w 0x8042848c150152 0x53c31482ad0486 0x230435b83e10e66 0x33c0c785350d56))) (q (q (w 0x1ad42ae868b0ce6 0x53c4a045098aaa 0x1df43f9c6290fbb 0x71e3458673038e) (w 0x11e423d8c010d65 0xf843998a8b08ca 0x142422481c70d6e 0x10ac2ae85550d6a)) (q (w 0x14d426586ab019e 0x9fc33986af031e 0x19cc32c87a50d52 0x93c22941c78032) (w 0x112c5e9846509ee 0x132c1a486b5074a 0x1aa42b8818f0a6a 0x1abc35882f90ce6))))) (q (q (q (q (w 0x25cc607427f8f92 0x26bc3f943498d4a 0x1aa41a48455122e 0x9fc258842b0a1a) (w 0x71c3e485850d66 0x19cc35286590d56 0x16e42e641c78032 0x140c26b80ab10fa)) (q (w 0x13fa13fc5110f7a 0x196435884c70f2e 0x1f942be44538032 0x1194298878688cb) (w 0x114c0e387950ce6 0x1ed423245098032 0x15744f5868a88cb 0x17362aa86b508a2))) (q (q (w 0x1204472446588ca 0x1e9610989428f2b 0x71c00c850908c9 0x279459a446588a6) (w 0xe3427384490966 0x1304359847f173a 0x1a9432c83a50afa 0x1e1c3cb86a90ce6)) (q (w 0x142632a86a88967 0x3f407b802d01b5 0x250c05d8215043e 0x25cc3ca82f314c6) (w 0x11442be84c10d66 0x1adc1f085090d6a 0x33c3cb86a50966 0x15c2f686730d52)))) (q (q (q (w 0x25cc4f244b38cb2 0x15f426086b30b72 0x18a22dcc6a50cb2 0x5140a780ff0696) (w 0x33c35286ab12d2 0x16e43ae868b0d52 0x12cc33986a90f2e 0x71c22984650b9a)) (q (w 0xd2e07780190d56 0x19cc2dcc0cf0ca9 0x1aa41a586b707c2 0x25521a5c0190d56) (w 0xbca3aec6a9019e 0x25cc35287950f4a 0x1acc3ae868b08a2 0xd2c35a857d0982))) (q (q (w 0x11943cb85cd0966 0x196435580ef08a6 0x3be0e380190ce6 0x1da21a5c47f0ea5) (w 0xd2c5ce845717b2 0x3bc3e485850d66 0x6435286ab038e 0x71e136890681df)) (q (w 0x1aa42998be10cb1 0x18a21a5c0190d5e 0xfb43454453829e 0x64077834b0aba) (w 0x14441f784d68697 0x112c38343ed8b4e 0x1aa42b985710d5e 0xd2c3e481c70402)))))) (q (q (q (q (q (w 0x14f2232c01901de 0x119435a85a70a22 0x71c13686b105f2 0x64077834b0f92) (w 0x119461f834888cb 0x1614359842b038e 0x64355834b0f92 0xf642da41c781de)) (q (w 0x131c568434988de 0xd2e35885590cb2 0x23ca232c14f1175 0x2e8c13f8a21067e) (w 0x1a94136834b0b4e 0x9fe00c80ef038e 0x14744f2882d0f5d 0x1acc23f8b570a9e))) (q (q (w 0x9b435286ab0b0a 0xd2e23f8b2a867f 0x130435a87b91245 0x1964352834b0d66) (w 0x12cc22883ec8967 0x10ac19f827f04da 0x9fe0e380ef0032 0x131c354852909fd)) (q (w 0x1adc3e486590d62 0x248a19fc01904fe 0x1ecc35a87c90fca 0x3ba1f6c01904fe) (w 0xcfc0e383ed13aa 0x1a2c0868be287db 0x1ad42aa86a9074a 0x1ff41bd878a8967)))) (q (q (q (w 0x13040d286b30966 0x14a432c875f0afa 0x1ad42aa86b70d52 0x4443c5437b84ca) (w 0xfb43e4837a8967 0x9fc07781c7067e 0x71c19f89d50032 0x14b4340401981de)) (q (w 0x2ecc34340ef8a62 0x156c38940ef81de 0x1bc20e3cbb10d3e 0x73213fc6f50aa6) (w 0x71c2be433f9506 0x1c445d6871486f7 0x14f6158801887db 0x17922dac0ff0289))) (q (q (w 0x2b222e6c14f02b2 0x9407a47538562 0x1d0615387408ebb 0x1416110822f0a09) (w 0x1c423b4c7631865 0x15aa3c3c69d035a 0xe0c13dc51904f6 0x1e5e0fe82c88f2b)) (q (w 0x25722f3c1730bcd 0x25f23d2c2a70416 0x4044c147b582e6 0x1d6c4ba86268203) (w 0x1f964e7857c8f7b 0xb2c164817303f9 0x20760a586328fe7 0x4a415c5290dd1))))) (q (q (q (q (w 0x20be124893901a2 0x131c34189410c71 0x1c545e686009067 0x1da2426c5810d42) (w 0x5ac2e6884d1066 0x61443f81df03ee 0x645d6853d033a 0x23340678bde8ed3)) (q (w 0x1da4419c67d0d2a 0x15f23b4c19d0032 0x23bc13a87630fee 0x9d4590484d8faa) (w 0x1d8442f85e0909f 0x200400c884f0afa 0x77c39485fc8bc3 0x9d416582c902e6))) (q (q (w 0x17842c287f70f0e 0x67400c8185109a 0x1da4400853d0faa 0x17860a388cc84eb) (w 0x67400c82751065 0xcc44428c12833b 0x5ac28c842708aa 0xf04416877316aa)) (q (w 0x12c4158856d0ad2 0x640ce82758e4e 0x9bc3f9419d8856 0x640ce853d0ed3) (w 0x14f65d68b20833b 0x14f629e8741148d 0x33c55483e10e65 0x225428c80ff0b46)))) (q (q (q (w 0x17342068569051e 0x1ed45b684b112c2 0x2eb43b182a70a7a 0x14f600c819d11ee) (w 0x1f2c4668a7d0c7d 0x23dc5d6853d0b02 0x1bc229ec019033a 0x15f433f8559082e)) (q (w 0xa9c29e86f70b02 0x640ce8bad0ec6 0x19f440f88cc882f 0x67447b84170dd6) (w 0x53c41e44178032 0x23dc5d686f10c72 0x105c2638575033a 0xca29ec019030a))) (q (q (w 0x45c21380f905da 0xa3c29182310732 0x265c4b0856904de 0xa9c3da8b6d0962) (w 0x1bea07cc8f7175a 0x105c26380f90a7a 0x3e60ce8019030a 0x1da208bc5191591)) (q (w 0x67400c80f9054e 0x1e5413a8c3281f3 0x3e41348bad0562 0x14ea0cec0190856) (w 0x2c6410580d30f5a 0xac45d6819d0ffa 0x67600c80f904d2 0x160431f8bc90c01))))))) (q (q (q (q (q (q (w 0x17340c28bad033a 0x6413488ef0bce 0x1eb4089419d81f2 0x25843fe8417851e) (w 0x9a447782b104ea 0x9d441e86f084eb 0x17340ce8575098e 0x23bc5d685e7030a)) (q (w 0x6407c82690856 0xac416581730f2e 0x67600c80f904d2 0x17840b98bc90bed) (w 0x23bc31982b10596 0x198c00c80f904d2 0x52c4ba4019833a 0x67605f8b4681f3))) (q (q (w 0x15aa13ac15917e5 0x14f628f853b92a2 0x157434f45a3856a 0x55430545e18aaa) (w 0x1cdc30445e782b6 0x19fe2ae86088cc7 0x1d06288895103d9 0x19c23b4c5550c39)) (q (w 0xf8c39947738aba 0x2312399c0c30afa 0x2d1407f868b0efa 0x2c8c35b43cb8796) (w 0x1ee41e58529081a 0x30c45d86290e66 0xe1442343cb8d52 0x1ac435989ad135e)))) (q (q (q (w 0x131c26081a50d5e 0x22ec31483cb0996 0x1aa435285e70186 0x10b40e080190c16) (w 0x1c5c25785fe834b 0x17d21e5c3e30a5e 0xf2e1e584af97aa 0x17d40c480570399)) (q (w 0xf2c05f80c30496 0x10b40e080190e82 0x1ccc25741cd83be 0x12be49186f48797) (w 0x1d040e683cb0186 0x73621681c10032 0x1da430988d70c39 0xb2c3a0816f039a))) (q (q (w 0x641358b9f0ede 0x736159842d0382 0xf2e218840d1459 0x6458182b30706) (w 0xf2a3a0c42d0382 0x1d0439984af0566 0x10b40e080191606 0x2dec28c829a8797)) (q (w 0x15f42ac867f0c32 0x184c30f85290566 0x1d0621681c10032 0x14a43a087690af9) (w 0x7341e586130c3e 0x73621681c10032 0x7341e5c14716a5 0xac429e41cd8566))))) (q (q (q (q (w 0x10b43a0c26b0a7b 0x14a445d86308efb 0x30c30f4795923e 0x234431847f38a52) (w 0x2c0c3ca87f30ffb 0x10b40e080190efa 0x1ff439986628efb 0x922331c42d1606)) (q (w 0x82c14787ad16c2 0x1d0433182a704c6 0x7340e080190efa 0x53c3014663885a) (w 0x734331874182aa 0x73621681c10032 0x186c379895f0c75 0x130421681c10032))) (q (q (w 0xb240fb817a8cc7 0xac433182630596 0x10b40e08019039a 0x10b40e080190e82) (w 0x1df60e081fc8cc7 0x9ee13d80c30ffd 0x2c0c13d8c1f0c31 0x16a421681c10032)) (q (w 0xb2c164816f0efa 0x98c15984c70996 0x168a0e6c663039a 0x640e6842d04d6) (w 0xf2c331842d0382 0x6940e6c6630566 0x9ee0328998834b 0xf920d2c1a511a9)))) (q (q (q (w 0x2a3444743cb84ce 0xcdc17e45a38c22 0x198e061872c8b53 0x1df60ac81550bc5) (w 0x18c23cac82b0db5 0x1c623f9c63f0a52 0x26da3fec6f30a52 0x12c45aa47ff8566)) (q (w 0x207e00f881a9003 0x17aa075c16f01d5 0x50c09f8057021a 0x1494293870c9057) (w 0x20f6296871a9067 0xdce37383730bfd 0x20f6419883d0e1d 0x213638b85250e31))) (q (q (w 0x1a42394c7290c01 0x157434e484f8aba 0x217e068889290b7 0x1bca437c0470955) (w 0x1bc243fc61b07c6 0x14cc31848859616 0xf8c34948878c6e 0x14dc5ff488b8c12)) (q (w 0x3ae07580169127 0x2f4a44ac0a316d5 0x14a440748a38a6e 0x218e2bf8862901f) (w 0x24a227dc55509f5 0x155438e421d843a 0x14fe2c0853e8e3b 0x252a431c4bd10c5)))))) (q (q (q (q (q (w 0x14dc27d48b18a2e 0x1c7629b871c89f7 0xb4436985bb0d79 0xac40fe8b3e9177) (w 0x17d42948600918f 0x23564c386dc91a3 0x235e30c855b0c11 0x18ca477c72d0d29)) (q (w 0xb7428148f78e72 0x22be0a488ae8a07 0x1a522d2c5a50d79 0x1b92349c69307c2) (w 0x244e38f870b0992 0x80a051c0a301a9 0x1c32494c1950fce 0x1bc249ac7130986))) (q (q (w 0x132436e49379462 0x20742fb494b8df2 0x7cc438481d8b9a 0x1a6c261869892bf) (w 0x25a60a4863292c3 0x17aa4b5c1df10c5 0x18f24b6c6271792 0x23224bec61d0292)) (q (w 0x9a416748c984c6 0x263e26286e09307 0x1a624cbc55d0d31 0x1bf24d4c69d097a) (w 0x26c638c86f307c2 0x2592349c6930d41 0x156c37d49b78742 0x112439d49c38d2a)))) (q (q (q (w 0x272e0348c028e77 0x2dea4e6c25f166d 0x1ac24f1c1af0556 0x43c25949f18ab2) (w 0x4a259c14f0c52 0x30524fcc28f042e 0x15543734a058432 0x287639b8690941b)) (q (w 0x3ca510c55d0f1d 0x244a0b4c0af02d2 0x18a2511c0f116ea 0xafa518c68b160e) (w 0x1a2a26ac43509aa 0x13542be4a338aba 0x114e0ad845289ab 0x1aba52ac15b0d4d))) (q (q (w 0xab44fc4a5782b6 0x1ac449f86a693f3 0x12ce0ad84b2927f 0x28ca531c15b0f15) (w 0x88c09c4a6582b6 0x299e2ae86a08273 0x1ac2534c2f70dcd 0x2962538c6af0986)) (q (w 0x130c2ee4a7780d2 0x29a43864a798b8e 0x1a42534c65507aa 0x243a53ec6990992) (w 0x89452640ab8156 0x293654f86a6921f 0x1b8a4c7c98f0e11 0x263e4c784c30992))))) (q (q (q (q (w 0x1aa20bfc17f1779 0xe945184a8d82b6 0x57c2f64a318d6a 0x290a0afc1670c52) (w 0x97c395416783be 0x2a660c98c069487 0x23aa554c1b91541 0xafa475c2ed096a)) (q (w 0x94c3954aab930a 0x148629088c2955f 0x164a559c6d105e5 0x3ea560c2df05ba) (w 0x362114c0f50452 0x20a43394acf8962 0x237c25f871095a3 0x55c0a685e495a7))) (q (q (w 0x1df45e3861495bf 0x295652a86dc95c3 0x1bec585c15b0d61 0x18a40a4860a9647) (w 0x2cfe0a686389657 0x1cb25a3c1530c05 0x14544614b538182 0x1a9c26286b096ab)) (q (w 0xd161a2880896b7 0x202635384c90d5d 0x1b8e46f8ad30dc5 0x1c2a46fc14d168d) (w 0x55c2f945278a4e 0x2bdc359470b8d4e 0x53431947c38f86 0x25fa229c4530d56)))) (q (q (q (w 0x149c38c49dd93ba 0x2b4e0fa89c68a4f 0x266a4e3c4b1138d 0x1574486499b85da) (w 0x16142c486b295ef 0x1de610f8778968f 0x2d86374857f0dc9 0x1b7636e85810dd1)) (q (w 0x6b411b85810df5 0x7325b5c279030a 0x5bc5f44b6f8b02 0x2dd612a8b3296e3) (w 0x18a25bcc9bf15c1 0x237c5954b7f90ba 0x18bc0a4861091bf 0x24461f989109657))) (q (q (w 0x29425c2c213051d 0x43c0094a51832e 0x2e725cfc111173b 0x2e965bd88c5008a) (w 0x2ebe345815b0d29 0x24421efc4b307bd 0x1faa259c3f3173a 0x4a088c111021e)) (q (w 0xa5c54a47eb835e 0x1192488c2bb03be 0x244415f4b9d8182 0x2ec60ad87009223) (w 0x18625d9c15b0cf9 0x9bc3dd4bbb8ab2 0x2ea25e3c2a7177b 0x1145bd4bc98426)))))))) (q (q (q (q (q (q (w 0x14c438d4bd3918a 0x14943444bdf8a56 0x1c52292cbdf0d0e 0x10ca5efc6e9098a) (w 0x9221a8c40906a2 0x7725f1c20b1542 0x85c1228013003e 0x2e3600f8b8c97e7)) (q (w 0x16145fccbad0e2d 0xfc42428a1e97f7 0x12dc4ca82f297fb 0x1b543c988450daa) (w 0x3141248686932b 0x15bc1108a69017e 0x139c45a85430a8e 0x17141fa84b70c3a))) (q (q (w 0x1e4c37a899507b2 0x10a436a857317fa 0x23e415a856e932b 0xfac1ca841b0a3a) (w 0x17fa1cac6d51032 0xe5431e839b01f2 0xe6c2ff8059132a 0x3e621486e7132a)) (q (w 0xbcc1cac2df0a05 0x140e48b8511096e 0x266228ec2df1031 0x2f140a148f982a2) (w 0x26661f88502932b 0x140e288877f0a05 0x140a3bfc4850f81 0x89c0f645039332)))) (q (q (q (w 0x140c1f585130a9a 0x26660a885ec8a07 0x232a281c50301f1 0x1dfa289c513076e) (w 0xe5420e87930b8a 0x12143c9477f8a22 0x1dfc28148cb8a92 0x10fc2a640f981f2)) (q (w 0x75c61a81d88a07 0x4fc3968bc094d3 0x2ff602b85f49783 0x280a5ffc27115b9) (w 0x2ffc163854d0886 0x6c443742c78a3e 0x30062b984348887 0x300e02c81510285))) (q (q (w 0x1a1a1c7c38f0f5d 0x7862fd89c503c2 0x77c0f482030309 0x6a43a2866c83d3) (w 0x15ec36a876f0406 0x1d164e2868704d6 0x2a023b7c0550285 0x9b41fa854f08f2)) (q (w 0x1a1c2ff827b0c3a 0x1b9c0f08717138a 0x9ec30e47af8852 0x1b9c0a387af02ea) (w 0x111a540c6f50852 0xf141c882f3083a 0x302454280bf01ee 0x1874082826d07ea))))) (q (q (q (q (w 0x271434386d504f6 0x2a0437a84290dce 0x111c5058390878b 0x18f408283f50836) (w 0xf140a9814d0c3a 0x2a044e286870daa 0x17fc0ab87ae878b 0x15321e2c6f5078a)) (q (w 0x15a23d7c2671612 0x6ec23b8a0b893e 0x3540038b8d004e 0x91c1fa820b044a) (w 0x2d740d487af12fe 0xf140c2819504ce 0x2a4a1e2c9c50d0e 0x25fc10180bf1806))) (q (q (w 0x1a1c35a826b0daa 0x7f43a24a81938a 0x1c5c36a807b03d2 0x7a64e2868704d6) (w 0x6a40ef818917b9 0x17fc0bc89bb059e 0x19b4032826b03d2 0x1ad43e7861d1502)) (q (w 0x7841e289c50d0e 0x7a62fd84290dce 0x19b215cc24f0571 0x7a41c143c5966e) (w 0x7340f386b483d3 0x1bfc4e286870ae6 0x117c586474583d2 0x8e61ec81e90472)))) (q (q (q (w 0x6430e47cf8dea 0x153424288e69503 0x6543d748e78a9e 0x51c2874b0d8bf6) (w 0x80c54982071376 0x15cc0e681850daa 0x1ad413581e90dfe 0xf642fd89c50d0e)) (q (w 0x7345868184840f 0x1ad40f486ff0ae6 0xe0c10389c50d0e 0x20f41318202840f) (w 0x81c38b81f30daa 0x1a1c2b981cd030a 0x1ad40f486ff138a 0x80c1038bf88407))) (q (q (w 0x1cb434f42038d6a 0x17ec0ca82470416 0x80c0ad89c50d0e 0x81e05f81e90dfe) (w 0x1a1c103897f0bf5 0x27143438267138a 0x128c22b42078706 0x352586c36908ee)) (q (w 0x1bfa5eec007001a 0x2fe610181e902b6 0x16ca0f0c1e10705 0x163a04cc3b10132) (w 0x1b4c0c885c10212 0x17404c83d10ca2 0x1c1409f814300be 0x2fc54286510da6)))))) (q (q (q (q (q (w 0xde421882070cda 0x8e42b9843506ee 0x1c5c0f486ff17f2 0x17637a87f503c2) (w 0x1a1c2bd81bf0e9d 0x174103866d138a 0xe0c23f8bce80bb 0x7942ff81df0bf6)) (q (w 0x17e10182070cda 0x2660f48c010dfd 0x4260ef88a70bf5 0xbcc1d785bf030d) (w 0x20f42758183096e 0x1b4c38286d50212 0x81c33682030ca2 0xdb41b7837306d6))) (q (q (w 0x7a437f80990dce 0x1d9c150410983be 0x7a437f8595082a 0x19b41018573057a) (w 0x1c143698651040e 0x1874607871a830f 0x80c36a825b04ba 0x61c0df81ca8323)) (q (w 0x15cc15f82bd0322 0x19b403282030af6 0x12c425b8713040e 0x1bfc04c86e706de) (w 0xaf20c3c10903d2 0x1034101857310f6 0x15cc2188109030e 0x2642084c1e90dfe)))) (q (q (q (w 0xefc25884b708ae 0x1b5445a8b5710aa 0x80c2b982bf049e 0x42404c836b0706) (w 0x1f3c084805f0bf6 0x42624284ec80bf 0x10c20c3c20b0499 0x6462ca85bd081e)) (q (w 0x1c140c8825b1501 0x1bfc2b986510da6 0x174103820303d2 0x81c3368745049e) (w 0x1bfc04c837706f2 0x2cdc02f871703d2 0x1c5c103866d0406 0x80c2b98a4100be))) (q (q (w 0x81c336805f0e2e 0x1bfc101815b0f9e 0x2bd438b405d83d2 0x26602e857c80bf) (w 0xb3a0c8c8b30dcd 0x49c04641bf84de 0x78603281448397 0xd6a0f2c4bb0af9)) (q (w 0x16dc22341e980ca 0x29b4343420382ea 0x79c0e28716840f 0x178452386d503be) (w 0x8e621486fe838b 0xad435a8a450c79 0xefc1de856b0562 0xf642e282f30dfe))))) (q (q (q (q (w 0x20bc58f424d8daa 0x5842be80550082 0x2c3437a83fb0b0a 0x178437f863d0d6a) (w 0x88438b846908ce 0x1c843c989af0562 0x159c2b48b570a96 0x1b54572851f047a)) (q (w 0x5540a1416180ba 0xc44062836900aa 0x93430e86f5062e 0x129212dc6d513ca) (w 0xbc425a8a2902c2 0x96e12d816185da 0x12c445a83811411 0x96e12d868684bb))) (q (q (w 0x19b4150c4c10e65 0x96c18e83110fb2 0x161437a805d049a 0x18740aa825d0e2e) (w 0x1b542e286ff13ca 0x96e2c282a0849b 0x18f435a82b3144d 0x1a1c0ef87dd124e)) (q (w 0x96c33687d903b2 0x5542c2805d06ca 0xc74188849d0946 0x1bfc12e87170cca) (w 0x1bd44f2861d0b8a 0x173a12dc24d0daa 0xbcc1df856b056a 0xf64126825b13be)))) (q (q (q (w 0x55412e87170b0a 0x171437f89e50c3a 0xcc40b0424d8daa 0x1ccc30e4161849a) (w 0x1bfc02e80190dea 0x16045fd871a849b 0x9761058abe84b7 0xa862f08a470362)) (q (w 0xc5e2bc85710499 0x10b400c861d02ca 0xa843368571034a 0x18f408189d68663) (w 0x9ec30e82030842 0x1bd421486e70daa 0x71426d836b06ea 0x12d42f085790ae2))) (q (q (w 0x1c5c19886ff0852 0x19b42568a470962 0x9a4482436d8542 0xa8413d866c86df) (w 0xa9c1b7861d0dce 0x10a42f0836d0d6a 0xdb619886ff0dea 0x18f415684211085)) (q (w 0x51c57f86b5029a 0x178419886ff06da 0x27bc2f043318daa 0x1d221b6c3310daa) (w 0x1cc009436f8326 0x28414a43738fd2 0x1f6454f4295842e 0x37585ea)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(11,12886425686),(12,15033811097),(14,119309226336310),(33,72846488535422377852641425),(35,914334090999971996),(37,71031845175179849388621963),(46,16241320050),(47,73148867100368276086997039),(49,12483739734),(51,134703127953584),(76,1089941486756053102),(81,98416492470406),(83,12483559510),(85,116010826260627),(90,990894733097410707),(99,481935742965604378),(101,132506923532405),(107,12215058583),(108,1062978719843991756),(116,85767678861345),(117,102265118662742),(119,133056343490679),(120,131957100691567),(124,1121528813466951794),(128,32437539315726),(130,1121523314298642585),(132,1121528812326690992),(136,7600900817820719300686),(138,12483526811),(139,133606770819260),(150,130305953226799),(156,8117414167578976403596),(158,355801964694650897),(175,864776900026572833),(176,75264561553615262137835634),(179,6530723898583572258833),(180,55616380669045303061651592),(181,12953297049),(191,4543804506497560939118584090755216),(192,103366643630227),(193,1085494517279621265),(194,1425454),(195,102816619479190),(197,1085484072456175761),(198,1085495068646301872),(200,73147612721771263837487151),(206,103916198354967),(207,601709890642780653209114591366),(209,544988885588303920),(210,824229107063062575),(212,12685074598),(213,1089999766509469807),(219,1062964424447901883),(223,106114684551321),(226,8928778137106114813999),(227,133056611958907),(228,132506923434160),(229,547232367410423296172934414472),(230,869295341987176495),(240,43433863626774),(241,9187582063122851659970),(242,576527830432489579),(244,495439394686681135),(245,119304729845782),(246,136905506914492),(257,68010194857576208979402897),(259,599217989345283109979578171417),(260,1378164162030886930),(270,9003105611335123452051),(276,972865490711134344),(283,9150639005139001606187),(284,133054799429728),(285,136905305702588),(286,1933497),(287,72543149884024840413478944),(294,73148277011726798506803232),(296,8965959894120512241802),(299,102816619372679),(301,1089977221353717857),(302,12550856874),(304,15571148995),(314,53330273755153),(317,391856601444909081),(318,7969817686545802666120),(319,133056611442774),(323,1094506666081501295),(330,842273747041968275),(332,391856601981779985),(333,1099011915513299115),(334,8892393607952049078448),(335,4501550550019692224577),(336,133053189316731),(348,833236304170287152),(352,262466865186225991416331452422),(355,1121520015226921121),(363,9187573030082053603485),(370,14794739153262386675778),(380,15705358563),(382,7674777890850203615367),(384,113263121064070),(385,569515289851756770775348134022),(386,22199143316502619494665345939691455377325937598609),(393,127008761258150),(395,8929233033657720913952),(397,127005875363990),(406,806210858115325990),(407,136904768463032),(408,1090001414233481330),(410,113263389532298),(411,128656552321162),(414,586850076478031976435410927754),(415,7600707137191037755430),(418,132505983885488),(420,8560329705974532038743),(421,9187564045425673101506),(424,316949526390169680674216476698),(426,508960089509019718),(427,47833118335005),(428,4169459600052776476686),(433,128656685883470),(438,133053188890738),(439,8670811988390866698375),(441,62569069289981063516536975),(442,70124781911627740979191872),(445,8929278076251399962734),(447,2028478670243140771177216585777168),(449,16644980855),(451,8634098644228005576842),(455,1121528813870391501),(456,1013426478418247825),(457,1085496716571312273),(458,16376553667),(459,96768768532615),(460,10470252679),(462,1058470171071824010),(467,247614305056154502556540813318),(469,14228807826),(470,16242073746),(482,73146432067095200283426848),(485,16711876791),(493,102266795638811),(494,136355549880537),(495,67706930290402990635401249),(498,16711876792),(502,1053948423730757738),(505,846779546028187787),(508,1099011912359174291),(510,136905506963643),(512,136905506881689),(514,1117019160016011374),(523,846779546229506194),(525,1013431425616593053),(535,38690090871215908446724152),(545,8670987631525918793884),(550,8892371093803075444872),(551,544999333096251417),(553,123158188490785),(554,16242229475),(555,16242262243),(556,124804368777350),(557,128657893843040),(558,83020846137431),(559,16711876761),(562,6509797398),(565,103366643761299),(568,1117024664487215270),(574,16175161437),(577,8929043849485605928986),(579,131957099815024),(586,10805764122),(587,36876480744838482845556778),(588,486447588594638895),(589,66498483964537087903039633),(599,1089941486487584854),(601,73449401725068867697614982),(615,453136230334535913870138818642),(617,123708011675801),(618,2596450522304480526742089292513312),(619,134156727894228),(622,4722875446807444717585),(633,1819521877275213875),(636,126456924520550),(637,522480784532529207),(639,70376663924843),(640,136905506840755),(641,1121530462734844065),(642,16309305533),(644,864754356279836694),(646,1121528814205788361),(647,508960090112655377),(649,1121529912710856917),(653,134705208213600),(654,1085492319867273425),(656,1121528813870317781),(658,136355683680375),(659,1117024664419229808),(669,9187577550174355390616),(670,1121519465471082648),(671,4464643554371925901368),(680,4722875442960026304529),(683,1085497268072161425),(709,14351864145614343323654),(710,436899747295928352),(712,8892326058356624605360),(713,16309305554),(715,100617059221639),(718,3318037),(719,9150512902143969075257),(720,783706608773414958),(721,62266542601593933043187744),(722,7919394838),(723,136905506881720),(724,579418810166048820720061988999),(725,3186995),(726,136354475204704),(727,8670843516337842946223),(728,6752197464743073595478),(730,10402054158),(731,1013429226861772953),(732,63227824889911),(733,63227824889926),(737,6936818045462370287769),(738,1121520016837673154),(739,1035908187906162790),(740,1089951383434608754),(741,1080944184179867760),(742,85771571437601),(744,15436529783),(745,1040445325188653191),(746,702641815480746012),(747,1116972981198831736),(748,16443203738),(749,8006706644150860906522),(750,1053922586415644778),(751,657604719695413264),(752,16241868923),(755,105563317608481),(760,1090000867430719627),(765,16242229367),(785,116009685147786),(800,133051376918556),(806,14564352155),(809,842259452384034902),(810,63227824889878),(811,1117023007769755754),(814,16712007864),(817,47832715493401),(818,1121523315976560841),(819,990879889489084569),(820,6973711533054597242934),(821,128655075270710),(823,1062978718233125003),(831,102264782938136),(841,1117015865373171770),(878,1117015866715676750),(881,131957100494959),(886,8670811983992216232071),(899,4501537041969656291378),(901,927847086018904097),(910,517967839056322615),(911,126457662546031),(912,121510599205058),(913,797207507151323192),(914,4353868498392762998809),(915,129205704016046),(916,74958714018892668828246058),(917,4722659247634904252433),(918,3959685142),(919,9150422796067836272662),(920,1094503917638443206),(921,38689980154718820208214041),(922,38689795687281930933903377),(923,70376663924795),(924,47832715468825),(925,8375573975480476172391),(926,455617249380839685924370309218),(927,453139857111976738960368787554),(928,85772108308513),(929,15839617219),(931,954878033860771985),(932,1058448728514674830),(933,828762948495417479),(934,8707921672962383143112),(936,47832715681824),(937,134156526633153),(938,576527829895405623),(939,16644882551),(940,47832514355250),(941,3959685134),(942,65288156192370657376403591),(943,1040432681274515591),(944,136351656632407),(945,16644489335),(946,136354878374007),(948,133051108515864),(949,864795036599402524),(950,136355079839911),(951,9596829718),(952,684600475446075406),(953,102266796204086),(954,1044962122311065775),(955,559606930624056423382736355374),(956,136905506832569),(957,132506923581642),(958,83572548182049),(959,1121529914053107933),(960,102816283861146),(961,80273610948694),(962,1013416029567746188),(963,8855491099955487432747),(964,1008911882130563130),(965,864771402066083904),(966,1008886590141939808),(967,837749804301860922),(968,436897546728898589),(969,123709890822338),(970,136353267245134),(971,8855306453475109748880),(972,819735405792378934),(973,1116998272918667321),(974,1040432131183337622),(975,1117015865104736310),(976,9150593972441799458873),(977,1121496924475826326),(978,1053948428227633326),(979,136351925067834),(980,16309256349),(981,106115422896282),(982,103366643826827),(983,136903694672038),(984,1062978718233223343),(985,1117025761380720704),(986,106115422691473),(987,1117015865104982112),(988,133053792837696),(989,1085473625686343855),(990,102265050628110),(991,7600635086198767534127),(992,136905507012824),(993,136355549544577),(994,1121524407836917846),(995,136354475286641),(996,136354475802753),(997,1117015865105063990),(998,1040455772629557383),(1000,126457260597382),(1001,837769589873180694),(1002,15704998011),(1003,131956831969391),(1004,1044962120432017583),(1005,1040432130981970062),(1006,53332152868893),(1007,8929061886975671803965),(1008,842269348726947979),(1009,1089976668779077696),(1010,8855364967280755523631),(1011,15503745190),(1012,932341341542989959),(1013,7158178969948368552070),(1014,123155772080155),(1015,932347939015483531),(1016,1117025214578606256),(1017,136349911801884),(1018,16241320039),(1019,136355549806721),(1020,103366643867818),(1021,106115422937263),(1022,136355548946544),(1023,106115221397649),(1024,1085496717980680366),(1025,436896997308817433),(1026,616564265231199969267866681426),(1027,1053965469784858720),(1028,1035941176878686272),(1029,1080987070167130256),(1030,8892389116998013542594),(1031,4722911482202070384665),(1032,517946946456313882),(1033,770182610516664346),(1034,12550873242),(1035,4353949547791886106646),(1036,1085491219483205826),(1037,1094477526070509718),(1038,123155772473377),(1039,8965959893569615552647),(1040,806209208243904534),(1041,43432655667217),(1042,69823804902845401987997718),(1043,72846488431803294284185632),(1044,1116998270905163831),(1045,837748698682490902),(1046,1085484072456282306),(1048,132506923581610),(1049,133056342990967),(1050,4722659249284775673885),(1051,8670902062582504743057),(1052,14764908605),(1053,134156593750236),(1054,136355684073591),(1055,463901001410535438),(1056,531455546046693401),(1058,1933532),(1059,1085497268072218825),(1060,851250702679670816),(1061,134155184119995),(1062,1117025764601946224),(1063,113262180917326),(1064,38690090871215907775381529),(1065,128656685785135),(1066,1121528813870317752),(1067,1085494518957596873),(1068,995414828352340162),(1069,131953878589552),(1070,58830046748701),(1071,101167351931027),(1072,7084396498901283635258),(1073,544997684567400496),(1074,9187577558973267247304),(1075,6530723924975274491984),(1076,1058442130840731787),(1077,8375371313497647243346),(1078,70376663900239),(1079,8670987631525918752924),(1080,12953452704),(1081,38690090848701209247350832),(1082,4169459582458442948622),(1083,43525498965730549813264398),(1084,1094477526070542490),(1085,15839494205),(1086,14564352146),(1087,1080947480969617497),(1088,50583038287901),(1089,1094477526070411414),(1090,1053965468308422745),(1091,126454307151900),(1092,4538191809097368862745),(1093,837753100084912186),(1094,10402136086),(1095,47830903504921),(1096,1094498968359362743),(1097,129207850950711),(1098,103366643605651),(1099,549502382632525850),(1100,517964540521439258),(1101,1099011915513651410),(1102,873796744135131270),(1103,136905574023384),(1104,544971293066723360),(1105,47832514355238),(1106,1013429226123526328),(1107,1121528813870252208),(1108,6174621755),(1109,16443203754),(1110,43432856993809),(1111,32437539381270),(1112,8966198612391372693708),(1113,576527830432210991),(1114,1121528814205984976),(1115,12953518240),(1116,4353827965996116664345),(1117,16241066051),(1118,43432856961041),(1119,1044962121035997319),(1120,16712098018),(1121,1121530463808970968),(1122,1094478076094898330),(1123,1080970025723347088),(1124,106115154313373),(1125,75264635367609856473891010),(1126,12953321625),(1127,16175038669),(1128,136349106495504),(1129,47832447057946),(1130,67707446474948190558421079),(1131,1053944577587634200),(1132,73148276912643758413807648),(1133,8596714223584733315142),(1134,576527829895536727),(1135,105563586494497),(1136,869297544366366874),(1137,8966176093294126809288),(1138,1044962122311057582),(1139,75264524574547725809893560),(1140,4243233079294843084879),(1141,1099007516795838658),(1142,134703866249410),(1143,1008908577555087382),(1144,85217989885977),(1145,136905506832567),(1146,1080977169931051089),(1147,8264843959346146009113),(1148,47830433669134),(1149,8633913992245169733770),(1150,576527830432440399),(1151,126457662529583),(1152,128654538793115),(1153,1121530462130856089),(1155,1035929081647349934),(1156,1085463728604979342),(1157,12282282134),(1158,67076383981627),(1159,1802419),(1160,480377258981920638682880475168),(1161,131956832059503),(1162,136905506881719),(1163,136905507045596),(1164,8560329705973794537666),(1165,1040455772629491847),(1166,9150666051479267770566),(1167,1116978477548175382),(1168,30238717460505),(1169,70376663965806),(1170,531487983854608409),(1171,4722659247085215547417),(1172,1040432681274704047),(1173,576525631207882859),(1174,15839232179),(1175,544999334170386520),(1176,102815746990234),(1177,102816082509963),(1178,1089999768120082543),(1179,128658296397910),(1180,101167352135815),(1181,136905506832571),(1182,1049461873043996824),(1183,70729761370772379223457818),(1184,47832447057949),(1185,133605831123122),(1186,10402136078),(1187,576527830633791575),(1188,544988885588344857),(1189,1035951073422860384),(1190,247614305056154502556540919818),(1191,63227824889881),(1192,9187577550176569983128),(1193,69521204522110359302250644),(1194,3959603214),(1195,129757137608891),(1196,106115489800225),(1197,136902151209120),(1198,1053945679448522926),(1199,132504104591520),(1200,1053968769125048378),(1201,47830702178329),(1202,66526292623385),(1203,47833118097433),(1204,1008892084880678937),(1205,797203662082244711),(1206,6862891436130552897568),(1207,120959232606368),(1208,70376865292398),(1209,1085496717980852429),(1210,2147721230),(1211,576527830432489551),(1212,43432857018385),(1213,7158129430352400441490),(1214,1089956881932107809),(1215,1040432681274695830),(1216,133605831155925),(1217,869295345208918169),(1218,1116992773347090489),(1219,517970587902730319),(1220,950324398467506198),(1221,833236304170188832),(1222,576525631207882811),(1223,128658297176175),(1225,16376365241),(1226,100065758937102),(1227,126456320450662),(1228,864770297587572761),(1229,123160135016604),(1230,85217990074400),(1231,10133700634),(1232,63228093325386),(1233,869297544701911193),(1234,1094477526137757862),(1235,752166012648308758),(1236,1080990366889271354),(1237,16711909564),(1238,16175161564),(1239,121509458231453),(1240,1117024664016519257),(1241,16712007863),(1242,15839232149),(1243,116006597615641),(1244,8523413684433464967302),(1245,1121502422705299616),(1246,134702725046426),(1247,1085473625686147217),(1248,1085473623807074449),(1249,1053965470590263392),(1250,16241319991),(1251,132506923376816),(1252,100617260572822),(1253,1058442681200550027),(1254,4464621008332886638617),(1255,131955220668463),(1256,16309305522),(1257,16309305527),(1258,133606435250359),(1260,106115422830746),(1261,8560329705974532784322),(1262,571983612963129092403693584416),(1263,121510599155912),(1264,73450951463264434129584322),(1265,1094477526070583435),(1266,1121515617918664857),(1267,12550750362),(1268,132506923507913),(1269,16309305531),(1270,133606435250363),(1272,128655746359360),(1273,846779546228490262),(1274,8633923006042299809963),(1275,391856600438218769),(1276,58639802157838136153030790),(1277,8929309628392195866825),(1278,8634085135073625366571),(1279,576514083986341917),(1280,16376365243),(1281,16711909563),(1282,1094498966815826066),(1283,9187573051525080752340),(1284,1085496717376848066),(1285,1099007516929917099),(1286,133054732394574),(1287,102816619405466),(1288,136905372786904),(1289,1094477525197996179),(1290,134156190974157),(1291,16376365213),(1292,16711909533),(1293,1058448728716075162),(1294,7600896298275690102862),(1295,16712007896),(1296,837749804301860987),(1297,8855473107551103574127),(1298,102816686727318),(1299,16712040636),(1300,129206509478058),(1301,4353949547791953354777),(1302,16309256380),(1303,16309387452),(1304,73147096474164668645695552),(1305,105565599522880),(1306,134703127953568),(1307,4722803379867624931353),(1308,16711688352),(1309,495439392941662250),(1310,52896777140706607834300448),(1311,9150638973249540505710),(1313,38690090632493787752112145),(1315,16242262139),(1316,8634112124787297796143),(1317,9596829722),(1318,1035941176878358592),(1319,136905506963668),(1320,1040428282691068039),(1321,100067437764751),(1322,1008919579114192929),(1323,1035933474257379361),(1324,1085463728873414798),(1325,1058449279075868826),(1326,8670987639222433071242),(1327,62265952296756033513513011),(1328,72846451542859436610936974),(1329,7084207325725359611937),(1330,864793391291703329),(1331,136351925100664),(1332,1035927981665935530),(1333,1099001468609331356),(1335,8892285516613189861533),(1336,1053968769527701568),(1337,127008760782983),(1338,8892308041209067618480),(1339,1085463728873414795),(1340,8634112134683976319087),(1341,9003020029747459407968),(1342,1035941176476033082),(1343,1121528814205796553),(1345,113259361722383),(1346,43433863675926),(1347,549505682912428097),(1348,48384350765111),(1349,123158188392481),(1350,105559626530849),(1351,67707520608741791831752737),(1352,7600923335262992719904),(1353,8929021365024385925136),(1354,7158183480145401471146),(1355,824256600088977543),(1356,70729798237272470224715911),(1357,1040455772562309254),(1358,1094503917571063974),(1359,1035933472713662528),(1360,12550873258),(1361,8117414157133615939737),(1362,14832787602),(1363,1099011914573693074),(1364,1053945129558458506),(1365,74960116115567355575533600),(1366,819740900598718518),(1367,38688024552121536008626193),(1368,58034195302167282289475616),(1369,1080980472493310064),(1370,106115422945440),(1371,247614305056168015007240699910),(1372,1121529913986072764),(1373,9003092075247473909931),(1374,1080970025991790752),(1375,12550815914),(1376,1990851),(1377,8670987641421523443850),(1378,106115422830752),(1379,1058470170803527855),(1380,134156526633148),(1381,106115422879904),(1382,869297544299405472),(1383,1085496717980844236),(1384,9150449851754151936057),(1385,1085497266058682513),(1386,1062964424447901884),(1387,1121530463741853880),(1388,16443203723),(1389,4464621031976145002543),(1390,106115422945456),(1391,85771571175457),(1392,123155504037921),(1393,1121528814205984944),(1394,16712040635),(1395,1053945129558458539),(1396,134156593750204),(1397,132504104665263),(1398,436884901674221593),(1399,70376462598231),(1400,4243246590093725286470),(1401,136905507037415),(1402,576527830432489519),(1403,6174687291),(1404,72846525446946367144100034),(1405,9150422813659485626426),(1406,136355549880529),(1407,12953510048),(1408,123155503849561),(1409,136354475475033),(1410,5838708761),(1411,53331817357341),(1412,134702523932838),(1413,1053947873035296801),(1415,96768768655499),(1416,864776894657331214),(1417,1094477526070403222),(1418,8117414157133615890576),(1419,133605428469948),(1420,102816619372694),(1421,1121520015226929305),(1422,58639839069350577686372486),(1424,1116992771736944750),(1425,1053965470992777249),(1426,7969822190145430036616),(1427,576527830432440367),(1428,75263159416379038799962248),(1429,927827295346475041),(1430,74961998034774437586477204),(1431,123159866613912),(1432,549504033309335631),(1433,72846488431799445993488416),(1434,616564265231199967617458257975),(1435,508942495779250208),(1436,576523981604872279),(1437,12953510064),(1438,1053944579198673062),(1439,1053928081825734689),(1440,136901480038550),(1441,96768768458791),(1442,38689684948264096920723488),(1443,131954281291873),(1444,101167351849095),(1445,1121529913986039992),(1446,75264635363083714307678375),(1447,75264635363083714307678358),(1448,134156727894237),(1449,32439284269081),(1450,1121529914053157080),(1451,1121530463808970936),(1452,549502382296875034),(1453,1053955575388168256),(1454,101167352037523),(1455,1008869544892760086),(1456,1117024662808698958),(1457,102816753614983),(1458,8892272009660383592600),(1459,130302598029450),(1460,62871780364736984255660168),(1461,74962034901235487602073643),(1462,1085496717578084539),(1463,869295341517414447),(1464,869298093920854161),(1465,7121289990348647784615),(1466,72846488431799445993480224),(1467,102816619511962),(1468,72846045642424522569351201),(1469,1094478076094898346),(1470,1094477526137757831),(1471,7084252344676384366656),(1472,74961665642069549325713440),(1473,136901748514982),(1474,133603280773274),(1475,131957100347577),(1476,136904030462136),(1477,8855504632750777385130),(1478,824254950485975175),(1479,828762948696760467),(1480,6899911046516069187731),(1481,6936818046012461760659),(1482,102816686727334),(1483,1040432681274720431),(1484,4722911471757045719072),(1485,12550815898),(1486,53330005172249),(1487,873801142584434822),(1488,128658296397871),(1489,136905507012792),(1490,73449401725068868234485894),(1491,58830046748731),(1492,106115422896298),(1493,134156257861819),(1494,16712081601),(1495,1008911882129981473),(1496,1117015860943790113),(1497,1008906376451637281),(1498,10200997911),(1499,517946396499173398),(1500,549505682912428129),(1501,128653062004760),(1502,1085473625686270105),(1503,70730646787499311175688359),(1504,102265050628118),(1505,102264782405655),(1506,12215058455),(1507,1085473625619161241),(1508,133603616317610),(1509,66528171712537),(1510,481917598943272977),(1511,1085495067438088337),(1512,13087752347),(1513,1094478076094898315),(1514,25840670916625),(1515,576496490458308633),(1516,134705208361089),(1517,134703195054263),(1518,10201784459),(1519,1117021364273741935),(1520,576527830432407599),(1521,102816619511958),(1522,8302030247994227081244),(1523,594274090083935931278956806284),(1524,869298093920878737),(1525,1013416031648342161),(1526,1099011913835569335),(1527,50582501416986),(1528,25840670949393),(1529,480377259277109102104450097290),(1530,9187523495984113320089),(1531,828762947891437703),(1534,79170608947215),(1535,136902151200944),(1538,1040455772562309263),(1539,70729798237268071574225031),(1540,1121530462734844057),(1543,136902889455769),(1546,133605830836370),(1552,136905506881729),(1553,1121529914053157048),(1556,106115490013344),(1557,132504104624303),(1558,544971292731113504),(1559,8523413689380864647334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e421bbc3a507ad 0x142c4074217842e 0xe0617a83d686f3 0x1aaa1d7c19508ed) (w 0x225c35a41a5834a 0x36420e856c8763 0xfcc221440f8852 0x67a20ac4291586)) (q (w 0x2d5c3e4419f973e 0x289c3e44467968e 0x141440886b48b1f 0x18a4083829705f2) (w 0x204c2544595856a 0x18a44ef81070b2a 0x89c15a88450a9a 0x15c445a8a7f045e))) (q (q (w 0xa5c3558b470f92 0x1c842a641078b1e 0x16561178227108a 0x16ce2c786a50f92) (w 0x241c0e983030855 0x277c33981a91272 0x2114345854d020e 0xaac11782270442)) (q (w 0x16cc27588b514fe 0x1a943558b470b1e 0xe9453d41078f92 0x103437588810742) (w 0x1e242c486330442 0x15a42b382ab135e 0x161c37e8a7f0d86 0x147c3e481070b12)))) (q (q (q (w 0x16542b445678f92 0x162436187c917b2 0x303a083c567020e 0xad45e045678d86) (w 0x25442b58a030b1f 0x165630a86eb0186 0x1cb434a88f11735 0x54c5ec8595043e)) (q (w 0x159c30a86eb0186 0x1aac2c386fd096e 0x21822b3c1070f92 0x162444780ff021a) (w 0x87c2f386a90ace 0x16243e482730c16 0x2c1a2cac2270ace 0xad451845b3874a))) (q (q (w 0xbcc2b58a031302 0x121417c86a912a2 0x15342a5846713ca 0x12dc3e48bd90b2a) (w 0x41c5a384b10d4a 0x2a7a083c5670b12 0x1daa233c2f508de 0x1ad22b3c10d0206)) (q (w 0x8842b3850716b2 0xbcc1df83b50ad6 0x13ac35884b70652 0x1aa435285710392) (w 0x10f421b84290d4e 0x138442243bf820e 0xc740838437077e 0xad45828628877f))))) (q (q (q (q (w 0x150c1fa856b0c16 0x1aa421b83bf0f86 0x147c44f43bf820e 0x16563e183bf0a87) (w 0x117c2decb050c15 0x1aa42ca84210c52 0x16563e183bf020e 0x16fe28f823d0a99)) (q (w 0x1a9a2e0c8230bd9 0x18a408184291046 0x10a454845cf820e 0x8b44da4705820e) (w 0x61438288df01fa 0x8f42e785ed15a6 0x10843c9843b0642 0xefc3528107108a))) (q (q (w 0x10845bf45cf8b2a 0x41c21486a7081a 0x16542e784b10d62 0x80c447860a8e0b) (w 0x15d41ad80590bda 0xe8449f47458d4a 0x15ac11683c70e9f 0x293424082f30a46)) (q (w 0x1aa435285710e8a 0x12c43588329096e 0x111c0a384290d4e 0x173c38284df020e) (w 0x15aa1dfc3bf0b2a 0x1a2c31483c7937a 0x3fc08681030ace 0x20121dfc705077e)))) (q (q (q (w 0x28522b3c5730ae2 0x159c21b85c50a8a 0x112435284f108ae 0x10a41df86a708ce) (w 0x1cc449f4567820e 0xefc2b885670d6a 0x41c2148a4d05ea 0xe943bc86b48acf)) (q (w 0x159e35485670742 0x41c1fa88df027d 0xdde1bb86b48b2b 0x159c2ca85490a22) (w 0x159e1df86a90ae6 0x33c305826d0ce5 0x159e35485670186 0x41c27384391089))) (q (q (w 0x10342044595877e 0x89c115856b0b9f 0x165425886b10652 0x1a9c2b885670f86) (w 0x173a2b3c1070852 0x12c435883290ae2 0x41c21486a70b2a 0xbe428283768b9f)) (q (w 0x126432c8375172e 0x1aa42b982ab0d16 0x1ac419484ad077e 0x41c21486a70962) (w 0x243c2b38249017e 0xf5a1bac5950b9e 0x1ad422b83a508ce 0xdd42b5851906ef)))))) (q (q (q (q (q (w 0x1aa42b98249017e 0xefc08384290d4e 0x173c48784b10ace 0x15cc1bb43758b2a) (w 0x41c21486a70d52 0x1d3c2834377877e 0x19cc06783770a32 0x12c42e7890f06ea)) (q (w 0x10a435485710b2a 0xfd42de4375820e 0x159c1ba87c30a9e 0xefc08386a90c52) (w 0x10842a2899286eb 0x10841df865d0a86 0x19ca1dfc375020e 0xddc05f80cf0492))) (q (q (w 0x243c2b585190456 0x1f0c2ca84b1056a 0x41c3548421077e 0xad41e3437586ea) (w 0x40c34586290842 0x41c1ba80ff021a 0x15cc2b884f686eb 0x187c06183d686ef)) (q (w 0x276c17a844702da 0x112c387848108de 0xbcc1d2845706ee 0x233c38d88190922) (w 0x1b6437b86570e32 0x142c28f85190a46 0x108442282b50ad6 0x160c08384290ae6)))) (q (q (q (w 0x187a1bbc3750b0e 0x18041cd8203160a 0x1b6442284b712f2 0x187a1dfc6e90dee) (w 0x211c3508b2d0e72 0x159411682ab09ce 0x112c38a422d844e 0x1c6c4fd82f715e2)) (q (w 0x211c28c84790e1e 0x1ba42ba856909ce 0xf1c42e8656878f 0x1e4c21d8439045a) (w 0x1bdc36c83bf081a 0x18fc0a684290dd2 0x2d62116c5870b06 0x5a1dfc3290ae2))) (q (q (w 0x17142a143c79406 0x119e21486bb0897 0x119c1df86cd0895 0x12dc2588565078e) (w 0xdd41bb822d01f2 0x10dc2df444b820e 0xddc1168499908a 0x112a2b3c10706ea)) (q (w 0x18da225c5670206 0x89c1ec8b57130e 0x12642b285610a86 0x10a4225862f0c62) (w 0xdd41bb822d01f2 0x23a42ee444b820e 0x1afc35d840f09f2 0x11e4005800f0022))))) (q (q (q (q (w 0x22d4273879308aa 0x10a42b6843914fe 0x23a4366440f89e2 0x152423c84850f26) (w 0x126625884370abe 0x8b21dfc103077d 0xefc31b45619356 0x157c24c88c30e12)) (q (w 0x103c2588561086e 0x232a1dfc22d01f2 0x1afc2e283c70a3e 0x119c2af88ca8933) (w 0x12dc21486bb0b8a 0x103c25b8499077e 0x41c11680f90896 0x186a07cc37706ea))) (q (q (w 0x1bcc22f822d960a 0xfd411643bf886e 0x1f0c1df86f30a86 0x41c1bb80f90c76) (w 0xcd207cc3750b0e 0x2f3437d41078682 0x31432a422d8bee 0xd0623f8260866b)) (q (w 0x2b421bac22b1611 0xab40f64377930a 0x9ee0a9827a877f 0x22d2207c7430d99) (w 0x2514148444b9032 0x179c0a986aa88cf 0x112e290844a8933 0x76c5e288df0edd)))) (q (q (q (w 0x13845b181a112ba 0x280c57289af0962 0x87c22f8a1f090a 0x147c2a68267044e) (w 0x158652481848a43 0x138407780f9167a 0x68429084b1038e 0x287c28f854d04ce)) (q (w 0x3e453485608acf 0x6ec28f854d04ce 0x3e42be45618a42 0x159c00385608b07) (w 0x17842df84b109c2 0x1534290826701de 0x29aa077ca1f0a3e 0x7b428989af0f26))) (q (q (w 0x147c2a6822701de 0x612077ca1f090a 0x284407745139056 0x2c53c857c81df) (w 0x1b242998011001e 0x12c43a145218aaa 0x1afc52786d50a42 0x3e407782df05d6)) (q (w 0x130c37d40ef9422 0x12c43a18ad485d7 0x15865d085828a43 0x249a2b3c8c11419) (w 0x2a84427458782a6 0x11542d3823d093e 0x15322b3c3630ace 0x28322cac51f1542))))))) (q (q (q (q (q (q (w 0x159e2b3836315e6 0x15f22dec8dd0dc1 0x6c448845cf86c6 0x19e42cf88a28caf) (w 0x624489865d832a 0x1b9c28b8a008d93 0xc6c33c47058aaa 0x1c2636d80bf019e)) (q (w 0x1cc648c830f08dd 0xc3c18080230e91 0x1b24353430188da 0xc0423a8ac5061f) (w 0x197c22086db0362 0x1aec57e8731139e 0xc0621489130dc6 0x1b9c3ec871d0cf1))) (q (q (w 0xc0434887090702 0x112422886e7074a 0x1b6c35d8afd0e62 0x197c48986e30f2a) (w 0x1b9a180c429139e 0x11442e746c99246 0x1e541808b610d92 0x2bf439846c98852)) (q (w 0x1b2621486bb0d92 0x1a9a220c44110e1 0xdac5b084410e6a 0x1b24370847b0602) (w 0x10a42f986e90dca 0xc041b58b6110ce 0x1ba437286e108f6 0x213a220c6c90852)))) (q (q (q (w 0x11041c8857d0e0a 0x1e5435d84390602 0x15f2180c42916c2 0x2b2a220c4290f2a) (w 0x1cec1ce46c982f2 0x197c0d889cb03ae 0xd8c36486a703ce 0x1ba423d8441109e)) (q (w 0x1b260ef84290f2a 0xd8c2aa89ed0dcd 0x1972382c429109e 0x228c33c465d8312) (w 0x15f2384c189032a 0x1e5436486e10e0a 0x157c26b46c98852 0x114421489e10832))) (q (q (w 0x213c4f683628e0b 0x2d843ca857d0852 0x25c4373471d8852 0x10a45b086e90e3a) (w 0x184238ec4290dc2 0x1e4c3178305160a 0x1b6c35d84370842 0x21cc38e47318852)) (q (w 0x2d8437486e50d92 0x122439846c98852 0x248c373843b0602 0x11842148b610f2a) (w 0x1b9c38285ce8e3b 0x1aec38e86e11246 0x28742148b610f2a 0x1c762148b610f2a))))) (q (q (q (q (w 0x33c3088b130cf1 0x1a9a398c0bf0186 0x1cc41ea459f8b3e 0xc2c184857d109e) (w 0x1b6c1d286e70f2a 0x24bc37043098852 0x2fb4448850b08a2 0x19e412c83788617)) (q (w 0x22221bcc6e90c22 0x15ac353829702a6 0xc2c33c83791096 0xf9c220884f06c6) (w 0xdfc19c82030c22 0xe941d186e70612 0x1b7c35d842d0742 0x10a437486db0d72))) (q (q (w 0x1464475430980f6 0xce621486bb0406 0xce430883e707a5 0xd8c2aa86e70e62) (w 0x1e5437486db109e 0x1c74184857d0852 0x2d843ca86e50d92 0x1b9a184c3010852)) (q (w 0xce642785550e62 0x1e5436d83d30afa 0xce409f437f8852 0x1e5436d83398afa) (w 0x18bc08181470852 0x19e21d1c42902da 0xe8c22344419282 0xce21bfc37f07b2)))) (q (q (q (w 0x1b6c210862f0206 0x18ba19cc4290f2a 0xdfc19c814b0842 0x170a19cc4290be6) (w 0x11045f682190ac6 0x17cc210862f0296 0xce41d286e70742 0x1b6c5b083010612)) (q (w 0x10a450e437f8852 0x2d84308879506fe 0x1e5450e437f8852 0x173a1d1c42916c2) (w 0x1e54156856d096a 0x111c21486bb0b6e 0x1cc409f444182da 0x1104317814b0206))) (q (q (w 0xe94373837f0746 0x2d8436d86110672 0x10a418485f30602 0xeac18583788603) (w 0x15ac0cf85170012 0x15543738421055a 0x1ba436d86bb06c6 0x2c14317857d0852)) (q (w 0xc0406e83e7143a 0x1e5437486db0dca 0x10520cfc42916c2 0x2dda180c4510a0a) (w 0x4460d886ed0222 0x268c088870b0285 0x40c0a2411180aa 0x44602a81110c5e)))))) (q (q (q (q (q (w 0x112408880bf099d 0x6c43ed8195180a 0x297a088c6db074a 0x301422487070b6a) (w 0x1b9c3ca874900aa 0x1b6c33c80cf0362 0x197c151830e8613 0x134c187430b939e)) (q (w 0x184408883090616 0x1b6c18086e71796 0x1b8c2bc87950dd2 0x67c4e7865f1226) (w 0x30140ee41118852 0x13f40c481a70892 0xe9410282430506 0x10a436d80cf021a))) (q (q (w 0xb3c0e7839c8603 0x184460a8177001a 0x1a9c12782590402 0x1ba432e87090486) (w 0x10a436d80cf0f2a 0x1144238818908a2 0x1e5433c83010dce 0x197c48986e30af2)) (q (w 0x444348819f139e 0x6a42b543098852 0x13dc285890d081a 0xe9422481950f2a) (w 0x10a436d84510dce 0x1a44184819508e2 0x1b8c489865f0222 0x10a40cf8579139e)))) (q (q (q (w 0x67e1338b968223 0x8040cf82050cf1 0xe94297844909fa 0x19e20cfc6db0dce) (w 0x2a6c013890b0602 0x213c088819f08ee 0x1b6c373852f0d22 0x33c40b419f8852)) (q (w 0x6240ca86790603 0x1b9c2978691033e 0xc020cfc4290db6 0x10fc2a143018a5e) (w 0xc2615889bb0876 0x19e42be830b81f2 0x213c08881890602 0x1c7c36d852f0d22))) (q (q (w 0x122a180c4290dca 0x8943d7854b07e2 0x13ec348430f848e 0x153219cc4290db6) (w 0x44419c850b03d6 0x19e406784290db6 0xc0408886db061e 0xc0621486e7033e)) (q (w 0x15f4187c27101f1 0x67c38f830106f3 0x14bc42781110dca 0x67e21486db0dce) (w 0x1b6c373852f1439 0x10a40cf8185139e 0xdfe0bc81fc8603 0xc2e088830b0601))))) (q (q (q (q (w 0x142c07c8503116d 0xc2c33c83390602 0xde421486e70222 0x14bc0cf8185139e) (w 0x213c08886db0dce 0xc3c088419f8852 0x19e413686108603 0xc2e0a988d3111e)) (q (w 0x184418582710d4d 0x43408886db04e6 0x168a185c4290d22 0x140c16582af1656) (w 0x44421486db0a2a 0x37606e830b033e 0x184219cc5151811 0x444214833901ba))) (q (q (w 0x16f206ec30b033e 0xce636d86e50e3e 0x67e0888511033d 0x67c60489670c21) (w 0x1a4408681110db6 0x10a406e86a70616 0x67e214833881bb 0x14443e088eb0b89)) (q (w 0xc2e21486bb06c6 0xc2c0cf83011745 0x22942a7419f8222 0xce607c82a704e2) (w 0xfd432a80c30c21 0xce42be439d87b2 0x14cc0cf86e70aaa 0x1b6c372871f0dc2)))) (q (q (q (w 0x67e06e81110852 0xe0423784491669 0xfd41368679019e 0x1b9c1d2852f0aaa) (w 0x11ba19cc4290db6 0x1b6c373852f0702 0x1b9c297850b10d6 0xe742a443818db6)) (q (w 0xce430880c30702 0x1b6c3738555074a 0xce60cf81110852 0x2fb43ec821d10f9) (w 0x2a241e8867905ea 0x19e210ec3d90db6 0x8741d08bed0eaa 0x184447180c30dc6))) (q (q (w 0x1b6c1fa83f10a8a 0xc2c0cf80dd0852 0x1f0419c83010222 0x1b9a0cfc1110672) (w 0x67c2a7839d1746 0x67e08884290db6 0x2624088893b01b9 0xfd430880c307b2)) (q (w 0x87621486db0222 0x1b8433c84691349 0x169a180c5330a6e 0x67c1808111043a) (w 0x87621486db01ba 0x8742d383eb140d 0x44210ec19f0222 0xe742a643018a3e)))))))) (q (q (q (q (q (q (q (w 0x87437381110602 0x61210ec4290db6 0xc2e0d883018fca 0x3e42b385370601) (w 0x2a8413886790362 0x37421486db04ce 0x67c088821d0a8e 0x19e429b837881bb)) (q (w 0xd8c088821d0db6 0x99c21480dd0dc6 0x101a06ec111043a 0x2e3c1284111881a) (w 0x884283419f8432 0x5c4464421d845e 0xc060bb88cc84a3 0x212c19cc1b11155))) (q (q (w 0x2b741bf82ca86c7 0x17944fb860286f3 0xdfe0a3817902ee 0x13aa1c0c2a516e1) (w 0xb4049439d871a 0x194c0c043a380da 0x7d41f983a30f06 0x2fa435480e9028e)) (q (w 0xab431843d1828e 0xa8c354814d07d7 0x260c03143d187a2 0xa8c4df43f1802e) (w 0xe6c3758a8d082b 0x7d40a383f107a2 0x54c20a86a887a3 0x29c1e88613028e)))) (q (q (q (w 0x52430943d1828e 0x7dc31882cf04d2 0x51c00b806301d6 0x51c0fb887081d7) (w 0x5240a986a88293 0x254093820284d3 0x194c4ae802d0726 0xe6c40a8227043e)) (q (w 0xf440a386bf0032 0x3a4134861301d6 0x1aa2074c1490d52 0xfc60a482cf829a) (w 0x13404880411261 0xc420d82028083 0x10560488093069a 0x10a4329804100f1))) (q (q (w 0x10635f8019082a 0x25407d834d0b6d 0x1054020802d003e 0x18c400c839b09d6) (w 0x9a430980e907e2 0x3ac1e881470d7e 0x4ec21b80f48083 0x1fe016807f003e)) (q (w 0x80c59281271029 0x234074c04f0b6e 0x2dc154802d00fe 0x4cc04180e880ff) (w 0x184c05b807f0ca6 0x1aa40a386bf02a6 0x3ac02082a90292 0x56c37540418736))))) (q (q (q (q (w 0x524354804100ff 0x1041f886308083 0x20e0a380a68083 0x2a840d38a3b01b9) (w 0x7c433084c103be 0xb2c02086f310e2 0x29e0a380830546 0x184c05381550dd5)) (q (w 0x51c15182cb04de 0x29e16780838106 0x2c74099807d01e9 0x5c0a386bf0552) (w 0x1f605386310106 0x3a621b849b0b6d 0x1e0c057807d00f1 0x29c31881530c26))) (q (q (w 0x126a03cc0830d52 0xaa4099407d883e 0xc458e80f481d7 0x3ac05a841b0262) (w 0x2bc35f80e9002e 0x1aa40a986130f06 0x51c05386310106 0x21415c80fc816b)) (q (w 0x1afc09b8203052e 0x3d203ec0af00fa 0x106c0988031112a 0x3a400b80f900fa) (w 0x54c3098783015e 0x1afc0a380a70c62 0x2d433086f303ce 0x1f602080830d52)))) (q (q (q (w 0x1f409a843917cd 0x2bc0748079016a 0x18c40a386bf0f06 0x184c2148041014e) (w 0x1e604186a902a6 0x18c4026814701d5 0x2dc0418017014e 0x184c053863100f2)) (q (w 0x1e604186a902a6 0x11d433d883f0ddd 0x7ea03ec3dd1692 0x216046809500da) (w 0x1e40168041028e 0x54c30980b90722 0x29c31880830d52 0x4bc10140b58d7e))) (q (q (w 0x2e41c880b5009e 0x184c05386310d7e 0x2d604186a902a6 0x2d4074881501f9) (w 0x54c3098079005a 0x1aa400b81470d7e 0x1e605386310106 0xe5c04382a90275)) (q (w 0x3d405f81e1030a 0x37407f8147087a 0x54c309802d0082 0x18c403c86530d52) (w 0x21e0418017014e 0x21c101804f0109 0xb402081470d7e 0x194c35481530c26)))))) (q (q (q (q (q (w 0x5c053863100f2 0x7c04640858106 0x2f9421c812701ea 0x184c0168147010a) (w 0x1e432986a902a6 0x20c00b80a70c62 0x3b403e8660810b 0x8c01081df07ea)) (q (w 0x254223805500da 0x4840918391011a 0x184c01680850172 0x1afc03c865302a6) (w 0x1aa400b8041028e 0x1fc05386310106 0x1aa2011c0830d52 0x8c2fa815702d6))) (q (q (w 0x1040a586308083 0x184a020c0230bea 0x8c2fa804102a2 0x15fc13886f68047) (w 0x3fc0118a4a8083 0x1e6013832280db 0xcba03ec0f90861 0x2a4009407f844e)) (q (w 0xefc31840839276 0x24ea042c40d0826 0x3fc2bb84070742 0x1d8c33d89c5170a) (w 0x15cc011884900c6 0x18c3b186eb010a 0x2b92042c67b138a 0x11e43e284d9095a)))) (q (q (q (w 0x14d42bd8573010f 0x153c1fa8612814f 0x29c15f824f04a6 0x1d8c2b98023010a) (w 0x2e8a042c0630cf6 0x271404286a904e2 0x3082042c7630cf6 0xa8c5c2893b0c9a)) (q (w 0x15cc0438084814f 0x19ec29a87630af6 0x641fd408580c6 0xfe43d68012810f) (w 0x294428a821300fe 0x77c35f81ef0bea 0x271405386a9010a 0x18c2e887630cf6))) (q (q (w 0x2d541da8a74816b 0x2b8c45383471276 0x20c5cd40b98d7e 0x84c1fe8469161e) (w 0x17d452880b50d7e 0x1aa405c86f303de 0x1d8c33d89c5014e 0x174404281df00c6)) (q (w 0x1f1403f895c8107 0x2ffc35440a78426 0xff444980a703ce 0x2140ef8083030a) (w 0x18c3b189c50a6a 0x134456440838cf6 0x18c1fe84510a2a 0x15f2042c0630556))))) (q (q (q (q (w 0x8c4ca40a78106 0x15fc04184fe816b 0x21437884bb0dee 0x2e605483aa810b) (w 0x21603189ed0109 0x2afa074c9eb00c5 0xbe403181b10426 0x161a074c08501d2)) (q (w 0x2b7435440eb83ce 0x642c2861301d6 0x18c03280dd0dd6 0x3ae33084d10cf6) (w 0x1aa4151821313e5 0x3ac01181df0b0e 0x642c28613178a 0x18c03280dd0dd6))) (q (q (w 0x3ae330867b09a2 0x1614076c0831245 0x3ee37a86610982 0x1baa090c06501b9) (w 0x1344075812101f6 0x8c4ff40eb8cc2 0x18c45e2846481f7 0xa8c165816f02e6)) (q (w 0x8c59b412180c6 0x4c60bc8ab4824f 0x19ec35481e7107d 0x5cc3b841358cc2) (w 0x4d40988ab50dd6 0x4d6075867b00c6 0x21da0a4c4c110e9 0x19ec0c780eb026a)))) (q (q (q (w 0x2b72075c6610982 0x4d603184d103fa 0x4d409881210dd5 0x3b437a412180c6) (w 0x1bbc260808501db 0x198409080f901d6 0x93c0938660810b 0x3fc40a40eb810a)) (q (w 0x2f140118121827e 0x21407586a904de 0x3a437a408580c6 0x12fc49140eb810a) (w 0x1652093c0f90106 0x18c04281358362 0x1bc413f81e4831f 0x28a44f2818e83c3))) (q (q (w 0x1e6c35f81270db6 0x1aa433d82530c26 0x3e427881e10362 0x3ac04280630106) (w 0x63e0cb87e8824f 0x78401186bf0cad 0x1aa407584f1024e 0x18c042808301f2)) (q (w 0x154c25d80a6824f 0x10416541e18de2 0x1bac37b82a7058e 0x78403185850afe) (w 0x212020c0eb024e 0x202c1b440e981d2 0x11b421d842b14d6 0x1afc54a81f10e92))))))) (q (q (q (q (q (q (w 0x296c1468c29023e 0x12ac5d5849d0362 0x47c268806d008e 0x6c41468c2914b6) (w 0x1b422a886e80db 0x30a4112890f023e 0x3a41538a5b051a 0x21409380410362)) (q (w 0x22ac2b4404180c6 0x8c616406d8556 0x3a60d88830810b 0x125a042c0850cf5) (w 0x1bc437a86ef126e 0x9fc2be40eb84fe 0x12040c6412781d2 0x2c04218418d8f26))) (q (q (w 0x212c206818d0dd6 0x49c26286db0456 0x69c11e84ad01d6 0x2f1c15382c9152a) (w 0x1afc04286a903e6 0x3a437880830046 0x21603180410de6 0x1afc0c6822b1095)) (q (w 0x3ae15381f30592 0x8c07588bd0db5 0x7cc16681790bea 0x125c37740eb854e) (w 0x69c5e284ad01d6 0x1bac1648a95047a 0x16040f98bc7054e 0x1bd435f857501f2)))) (q (q (q (w 0x1bcc074827f0de2 0x13b2075c0630082 0x6da093c76d06be 0x75454a418d89be) (w 0x12dc19b83690556 0x11bc240818d09d6 0x3a435f8c2f024e 0x18c02086f30fde)) (q (w 0x3ac04281df0a72 0x21447e86da810b 0x3a413f86f10106 0x3ac03180410de6) (w 0x63649b857c810b 0x9fc04180eb010a 0x18c02086f301d2 0x3e4041818c810b))) (q (q (w 0x3ae02086f3175a 0x10dc18883bd07f5 0x147c2a588c304e6 0x3ac23f846f078e) (w 0x9fc04286f7175a 0x104379806301d2 0x6c4258806c810b 0x18c042845701d7)) (q (w 0x271a042c0410de6 0x209c56a818b03f2 0x8c35f851f0f36 0x15b41e086a901f2) (w 0x10437984b10ad2 0x115c04280630556 0x2b54222899a831b 0x5ea0dbc4b10d7e))))) (q (q (q (q (w 0x6dc42387930032 0x8940fb8b9b023e 0x2eac11e82cb15ba 0x12c40c682a712ae) (w 0x115c04286bf00c6 0x63622a80410de6 0x1efa0dbc2551141 0x78604286610106)) (q (w 0x1bc40f083850a41 0x21433080a7098e 0xfaa0f2c0410de6 0x1bac1b5806301f6) (w 0x10437981e10712 0x3ee37a855503ca 0x198436d84cd01d9 0x2b9c55041e1810a))) (q (q (w 0x21447241e595ba 0x3b426586ef031a 0x209a076c0850cc2 0x9fc59341e78046) (w 0x198425881ef8de2 0x20c354879b03ce 0x3b423f80fb010a 0x7920fdc0410de6)) (q (w 0x1bcc03184eb0962 0x79607d80850082 0x79427085231755 0x1bcc076806303f6) (w 0x1d340f741fb8082 0x198404181e509c2 0x12040f0818d010a 0x7ec02086f301da)))) (q (q (q (w 0x9fc26380a6831b 0x1e6c0f38af90de2 0x11fc0fd818d0d52 0x198402086f30d7e) (w 0x29e07680fb010a 0x29c37784cb095d 0x20e04286610106 0x2a8440a84b11201)) (q (w 0x2ff405a40a7847a 0x198426980a70262 0x160437582a7010a 0x1bcc0318bad0dee) (w 0x10604180f90082 0x212c28383f91549 0xfe41098aa68107 0x146405ac56b010b))) (q (q (w 0x18c15580630082 0x18e1db80b88083 0x2e652387e3127d 0xf3a076c5550d69) (w 0xa5c14040fb874e 0x1acc1c080188263 0x56c2fe863b0c36 0x1bf40ac814f02aa)) (q (w 0x7860a68834831b 0x3e429384870af9 0x73c0788b3b0476 0xaac0ca87f90362) (w 0x79e078857c83cb 0x61a0f7cb731725 0x29cc3ed41e583ca 0x77403481fe83f7)))))) (q (q (q (q (q (w 0x23c440a4269961e 0x98c35986f302a6 0x2fca13fc2650c36 0xa4412281dd007e) (w 0xfe36882ab051a 0x2e5c0f342b983ca 0x3e414281b104fe 0xbe444842858572)) (q (w 0x6c44d281950c46 0xa8c14242c7835e 0xb1c38b8553109a 0x6c438881e504fe) (w 0x9fc5ca42858572 0x172c0f78582859f 0xb3c0ca819301e2 0x154c42681af050a))) (q (q (w 0x79413f82c70e2e 0xa1615c81b10e22 0x2df416382950b95 0x1c5a15cc27f03ca) (w 0xb3e38882b91256 0x11dc12382ff1139 0xb3c37180f1032a 0xae413f86d108ae)) (q (w 0x2e342e542cf83ca 0xa560f281b1052a 0x14bc14a80f9059d 0xa5615c87170de6) (w 0x91c5a6822f03dd 0x794368889d0b96 0x2e520f7c27f050a 0x9fc0f281ef004a)))) (q (q (q (w 0x6bc01f41ef852a 0x189a01fc1e503de 0x43434e41e59152 0x8be1f388b883df) (w 0x22ca13fcbe10e19 0x279442a428580ba 0x94c12a861d0e36 0x1bd214ac6d5049e)) (q (w 0x6cc25542b9819e 0xa5415f42cf8666 0x12f44188716852b 0xc8e3868455126a) (w 0x1a1a197c1790bfd 0x1bd41b6814d1282 0x1da21afc4210c7a 0xa9c165826f160a))) (q (q (w 0x10ec31e835f01da 0xd7e37a85e10842 0x51c0678a850309 0xcc451a868706c6) (w 0x283415389571096 0x291c1af86f50852 0x22ac2b543318bc2 0x18f41568aa28703)) (q (w 0x18740a3814d01fe 0x178413d8143028a 0xdb434380cf06be 0x19437a833101da) (w 0xe0213dc429141a 0x9ec33681b10556 0x9ee52385e106be 0x291c0d882ab08cd))))) (q (q (q (q (w 0x9ec37f815b0bc2 0x1c6c19686868663 0xaac501825d051a 0x1543a481890362) (w 0x9762f08a470662 0x12b425884db0e2d 0xcc62b882bc865b 0x291c2bc85710659)) (q (w 0x15c412e824c865b 0x9ec37f815b0af2 0x97606985b0849b 0x934076832d12ad) (w 0x1ccc37a432d8bc2 0xdf42ff81730ed2 0x15dc2bc8571065a 0x2db438b827b0dfe))) (q (q (w 0xa9c4258a35028e 0x1784523824d01da 0xcb40ef8066865b 0x93407682a71096) (w 0x248434340678bc2 0x1da431e81cd0206 0x16bc137816f030a 0x15c415382c9059a)) (q (w 0xdf42ff86d50bc2 0x1bfc1b581c90e2e 0x19b2126ca4704f6 0x93407681c5106e) (w 0xdf41b885ff141a 0x17841b581c90e2e 0x77c13d86ff148e 0x1b5415585ae838b)))) (q (q (q (w 0x15c40e28432849b 0x19c206827b0dfe 0x1bfc2b88432838b 0xcb6033840d04f6) (w 0x9341afc27b062d 0xc5a1b6c5e1148e 0xcb438b837d1526 0x1bfc523806d0962)) (q (w 0x1b62f0836d04f6 0x178403681b106bd 0xa84343406d948e 0x7142b882bf04aa) (w 0xa861af871b00da 0x1b603681c50661 0x3ae2f080eb148d 0x1154083818f0b91))) (q (q (w 0x6c425387b10be2 0x2b5c0b08594820f 0xcb41b88a0d1542 0x3ac38b81070abe) (w 0x1b414b8a5b08d6 0x17841af81b10542 0x19c13d86ff148e 0x640aa876880cf)) (q (w 0x1b6033827b0dfe 0x3ae0b281631525 0x1874466815b01d9 0x51c036824d01d6) (w 0x178413d86ff00ce 0xc7c42c4067948e 0x72a036c0f301ee 0x82c5a040eb823e))))))))) (q (q (q (q (q (q (q (q (w 0x41e250836881db 0x252033c55500cd 0x1c842c8409582e6 0x130c258840e82c3) (w 0x58e2e387d714f2 0x18520e2c0670af9 0x1720e5c5e70932 0x9ee2be824d8a5e)) (q (w 0x934150c0670b05 0xc7e1b58a36862f 0x160a196c5090d69 0x21fc37e43318996) (w 0x71612681c486bf 0x3521b6c5850399 0x6c425343718032 0x1e341b685a086fb))) (q (q (w 0x2eb43d688950b96 0x92449c87fb054e 0x175a135c20b04d6 0x22543c685a116de) (w 0x24e4124826b0f5a 0x98c3fd82a70416 0x71c0788bb884d7 0x73c4198455094e)) (q (w 0x8941238b970f76 0x15a428c823d1676 0x2e020e3c2b104d6 0x92c0a3858101a6) (w 0x91c487840d15fe 0x1cc11f424b84c6 0x1604125801310d2 0x2d7459d81f1028e)))) (q (q (q (w 0x1eec112875315fe 0x91c487840d0562 0x218c368424b84c6 0x92c00587e709f2) (w 0xac413187bb095a 0x92e59d81df038e 0xb7c16d82e91715 0x8cc2af833c85d3)) (q (w 0x9240bd80a10136 0x26e009820d10be 0xc0c07888f509b5 0xbb425a83470686) (w 0x64c0f881df0b02 0x73c17481d3032a 0x98c3dd8b3b0496 0xc0e0e382b1095a))) (q (q (w 0x146422a82cf0855 0x38c0bd433d8ad6 0xcf42af82330252 0xb3c11f40e38492) (w 0x83c4878455081a 0x160418184b901c6 0xba404d8195028e 0x92c0c987bb039e)) (q (w 0x2bfc1318b3b03e2 0x2632094c1c70562 0x83c22a87171446 0x45c1bd40e381c6) (w 0x1a7429380e301e2 0x73c174809b0252 0x7c41258193032a 0x2bfc1318b3b0f76))))) (q (q (q (q (w 0x9ac0e382b10b02 0x1c642a886008137 0x51c3dd81f10fee 0x26c57f82631676) (w 0x243c24a824881c7 0x98c57f80e3081a 0x9ac350810d0562 0x83c4e4409b8136)) (q (w 0x2fc13588ee81c7 0x1f1c4c64129828e 0x2d3c37f87f5097a 0x89410786f90dfa) (w 0x4a4124897f1856 0x9ac34a826315fe 0x8945a7809a8253 0x98c09482491856))) (q (q (w 0x26e04d8128838f 0xf2c28f80e70a75 0x71c13182c50136 0x1ca204dcaff1676) (w 0x7342c08575046e 0x8b434a40e7830a 0x2eb40ef81f701ce 0x26c13581851676)) (q (w 0x11a4406833e81cf 0x115412385750312 0x14641128523039a 0x2ba40ef81f70a36) (w 0x6141588b3b1002 0x9ac04d872704c6 0x160434a40e781ce 0x1b72094c23716d6)))) (q (q (q (w 0x2e2421341c7975a 0x15a42b587ff096a 0xac428f823b118e 0x39c131809b0fee) (w 0x65413389a4845b 0x99c2348ba2846f 0x92e1338c22847f 0x1a72162cbd50bd5)) (q (w 0x47c02342e98962 0xa9c5d489d9121e 0x17dc2c08600808f 0x51c0bb85a28607) (w 0x10a436d825110e2 0x10ec4d6433d81ce 0x18ba19fc0e715fe 0x17cc54182510202))) (q (q (w 0xcf40f981f7030a 0x40607384290d22 0xabc464816f0f2d 0x185437588f704c6) (w 0x61400c81cd0d2a 0x94604d822d039b 0x9ac080c10101ba 0xcfc3d2426381ba)) (q (w 0x40608082630ff6 0xa601480271035 0x2242010c021103d 0x2254009845905ba) (w 0x68e0d1871a84c7 0x2d6523822b0169 0x257405a82c70491 0x2d61558a4716f6)))))) (q (q (q (q (q (w 0x1ac2131cbd304c5 0x1f52157c68b0ab6 0x52c2f640b5816a 0x2c8a163cadf0c52) (w 0x28b219ec42d0ab2 0x1f5452382ad0842 0xcf422d86b1167e 0x2b340dc433d8ab2)) (q (w 0x2ea4166828f008a 0x1f540a3833d054e 0x96e12d80f8808b 0x3ba116c22d01f1) (w 0x2eb407c40ef975a 0x71e0e380f8867b 0x217a19fc2f11161 0x16142a8434384ca))) (q (q (w 0x7a626681e886db 0x6920b1c00b02c5 0x12fc1ac41a5845a 0xd661a0844a845b) (w 0x239a1b8c42906e1 0x554399437b85ba 0xe9e2bf85408713 0xd421dfc58909a9)) (q (w 0x3c0b143518aea 0x20e153808282c7 0x234c07f8b9b0fa9 0x11605a866b008a) (w 0x141a1e3c5590c71 0x11402043d18a32 0x26c0e64045816a 0x26e07387f704d6)))) (q (q (q (w 0x39e300857f0bf9 0x25d40b8837f0c61 0x736080809b028e 0x2d605a82190fa9) (w 0x17d21bfc2b11459 0x5dc2f18147111e 0x1640b885e50206 0x26c0bc8101039a)) (q (w 0x7c4438409b95fe 0x18fc2bf863a8203 0x7360c48b9482ef 0x26a1eec47909b9) (w 0x9ac12883098612 0x26e04d8bad0612 0x9463a089690c29 0x46408a803d0275))) (q (q (w 0x45615684b2807b 0x1d6a135c10d0d21 0x1da184c96d1506 0x1ada1f5c009001a) (w 0x2cdc37e43f19762 0x13ac24f8a6887f7 0x89c1fc841687fb 0x4da1fcc2130456)) (q (w 0x8ac4c9403d807a 0xdce1b981dc882b 0x107e570816b1039 0x109e0e9846909d9) (w 0x34444e81b306e5 0x10f64bf8b97032a 0x1aba21fca710af9 0x4a220c6b3097a))))) (q (q (q (q (w 0x111613283430e96 0x1a02225c80b0755 0x15dc3924467819e 0x5c04d804088d3) (w 0x1fc579848a802f 0x121e1fb845e88df 0x18cc355815d0bed 0x11443ea415d82be)) (q (w 0x57e033851116a2 0x1194535819d0ee5 0x117c13983bd0fba 0x19fc24389af0c4e) (w 0x1a4421486950712 0x15c40af869905ee 0x1a3c00b85770af2 0x16320afc0670a22))) (q (q (w 0x2eb40fa868b02ba 0x26bc34a848b02c2 0xfdc1fa80871746 0x117c13983d9077a) (w 0x1f54228868f081a 0x21e033851116a2 0x254413384690ee5 0x19c28880170d2a)) (q (w 0x1f02043c0870cfe 0x15e4043843711b6 0x114434c84490aee 0x19c2888b510faa) (w 0x89c2d3408782be 0x21e2ae808682bb 0x11ba0afc7790b4d 0x1fc022831d0962)))) (q (q (q (w 0x7b448b8543121e 0x299c03fc067010e 0x5860d98268810f 0x1c8a0cecadb010d) (w 0x15c43b98a6904aa 0x61439e808708c2 0xa5c224849f033a 0x1464487856b13a2)) (q (w 0x11ec25685770af2 0x15ac1588a33010e 0x243c4e8419d8a32 0x216c0ce899708a2) (w 0x83c30e419d8962 0xfd6086889884d3 0x237c234cbc51781 0x1404243829304e2))) (q (q (w 0x219424f826700c6 0x12c452785a702be 0x15942af84190842 0xa4e214891282bf) (w 0xa5c2ba8adf0579 0x7cc40485190ad2 0x14740e481df03ea 0x6142588acf08aa)) (q (w 0x106421088ff131e 0xa4e1498429083a 0xaf634e84bb0d35 0xa32237c2930af9) (w 0xaac10981170536 0x121e1838ab68537 0x7943c9806115ee 0x18d4310862f0c4e))))))) (q (q (q (q (q (q (w 0x5c210840d0852 0x220424388a8892b 0x1a2c3c98061090f 0x53435686470d4e) (w 0x10342148bc1092a 0x8a405f80170842 0x1540468053001e 0x10ec21c841d0842)) (q (w 0x25340a24061886e 0x4341958327060e 0x189c0f2879315ee 0x18d4310862d0c5e) (w 0x5c210840d0852 0x3342438792811b 0x1ab432386a70d16 0x40c0a681450d4a))) (q (q (w 0x5c03087bd011a 0x186210840d0852 0x112426b855f01b1 0x11e4299808d88c6) (w 0xa4c18286af149a 0x106421084290e0a 0x10dc21d8439083a 0x36635287930d52)) (q (w 0x1ac406c80670761 0x1aa4353810310ba 0x108420684290c52 0x12fc4fd863a81b3) (w 0x1084316862f0f26 0x1b9a0a2c4290872 0x10244ba83a506a6 0x796081814d080e)))) (q (q (q (w 0x514183c4c50c71 0x9342be81e50c5e 0x1084206842900ce 0x1fcc0828624828b) (w 0x13142be8537110e 0x18bc31c83c70f26 0x3e421084290c5a 0xcae05f8228864f)) (q (w 0x40c0a683b1827e 0x11e417b808c878f 0xa4c18288870c6e 0x18bc19387930e0a) (w 0x10a40a283c70c5a 0x10e420e84190842 0x36407c84370876 0xf1c318408d80c2))) (q (q (w 0x10ec21080d9011a 0x105a030c061086e 0x2054313408d912a 0x36607f8103021a) (w 0x4435d88ad0bbd 0x17a217bc00b001e 0x14dc46885f9020a 0x2c42082c5f50a66)) (q (w 0x40c1d8430580b2 0x108416384370876 0xcac45e432780c2 0x179416384370876) (w 0x1084214862f00c2 0x1f641494061864e 0x2a0c1e681850afa 0x10a43de8bc1080e))))) (q (q (q (q (w 0x4342ae8017081a 0x43431343278842 0x1d44312432b8206 0xa6433843b18c4e) (w 0xec444086910bd6 0x87c11585070742 0x108400b82c7081a 0x225c34f42998852)) (q (w 0xe940a286b48763 0xf1e07c840d1102 0xec41e383f50c79 0x1034195829900ce) (w 0xf1a14cc0170842 0x1e4c316868f1582 0x5c21082990062 0x1a943c9429980c2))) (q (q (w 0x108431687928763 0x1e4a1e6c835078f 0x5341e644098d1e 0x3e41d883c70812) (w 0xb1c07c8326879b 0x22b42f543278842 0xcac193869108c7 0xc840188315058e)) (q (w 0x10a41278299079a 0x118a14cc0610842 0x1a4420481030062 0x18421084290c4e) (w 0x2fbc1a9857c862b 0x103445681050eb6 0xc4086855d01f2 0x59c276410580c2)))) (q (q (q (w 0x41431780dd0be6 0x3e421c84210852 0xc5403080310642 0x2b3c06386cc820b) (w 0x31e35d82df021a 0x12fc2d38aef0b91 0x1aec0638ab3091e 0x1e4c005800f0022)) (q (w 0x107420c840d0852 0x98420240c7886e 0x10dc2a7855d0f26 0xa4c130879282cf) (w 0x3e408280c702ce 0x31e18a8299002e 0x1a9c1d880310b81 0xc5408680c70c52))) (q (q (w 0x31e03084210852 0xc41d8814d078d 0x612082c421058e 0x21b426686cd14b6) (w 0x27ac12685c915de 0x1afc35d81130556 0x1e4c16f800f0022 0x3e42108429005a)) (q (w 0x59e0308105018e 0xf1c081842905ed 0x18408281670f26 0x18c283814482cf) (w 0x10407b828f0456 0xd0c0588211112a 0x10dc21d80130556 0xb9c08280c701f2)))))) (q (q (q (q (q (w 0x2c60308167005e 0x82c10f80db00d9 0x3415584170446 0x10ec20e84210162) (w 0xbc1738105018e 0x1a9a017c06102ce 0xc401785ed060a 0x10a4030810502ce)) (q (w 0x120a017c3010842 0x10408883a512fa 0x19c210802f0136 0x10ec15882cb01b2) (w 0x258c31340618842 0xe84088855d0cfe 0x36403085070106 0x87c210802f0082))) (q (q (w 0x10ec15882cb0456 0x237c5e040618136 0x2c6210802f00c2 0x14a43d38ba70e29) (w 0x1b8c2be80c7802e 0x3663ea842901ba 0x296a082c5190535 0x3745428185111a)) (q (w 0xaac210806111be 0x1e4a088c02f178a 0x2ba4207851913f6 0x124421c84290962) (w 0x446155811102cf 0xf2c14683830615 0x41403381110416 0x3e421b842902ce)))) (q (q (q (w 0x18ba082c2ab00c2 0xc5c09f8103060e 0x44646f8041178a 0x25741c1879d08dd) (w 0x44410583cb011a 0x3e421b842900ce 0xaac210802f00c2 0x1464042408d820a)) (q (w 0x1e52046c2ab011a 0x3e4206857d018e 0x1e740c288530faa 0x29404f823304ee) (w 0x135c17c85070756 0x83c234409f8a32 0x10a408b877f013e 0x1084017806111be))) (q (q (w 0x36204fc419011a 0x89c2b285a7108e 0x10e420682f9013e 0x23403080f9086e) (w 0xe543c9841909ae 0x223c33f409f8a32 0x5c46f832b0b06 0x57c2df40c78eae)) (q (w 0x27c3828293018e 0x10dc2108519072a 0x27e0468061005e 0x182a058c08d0161) (w 0x3e405880c3028a 0x23400b802f00c2 0x223c00b402f813e 0x23646f832b00c3))))) (q (q (q (q (w 0x27e282823f0351 0x12fc30c89ad0c35 0x31e30880b1898a 0x7b404f85330c2d) (w 0x14a429b861f0c0e 0x19fc00b80c70b06 0x9340588582818f 0x234308867f018e)) (q (w 0x23600b802f0852 0x13ec4c78b970cf1 0x10a406e86e7135a 0x1a0a063c02f121e) (w 0x1c4c4c784fb172e 0x13ec5cb868481b3 0x36425887171226 0x8ac06384c5097e))) (q (q (w 0x15ac2858017121e 0x15b4214812d030a 0xba434d40c7805e 0x31c34884c5097e) (w 0x15f4017856d0852 0x5c126806701f2 0x36618b8016818f 0x32401c84930581)) (q (w 0xa04205833b019a 0x19c0f28bc10f7a 0xe94317814d0c96 0x26b44c740398dce) (w 0x5c2148038820b 0x34c54d40398656 0x534341819513ba 0x115c0d586391022)))) (q (q (q (w 0xa5c07c8105135a 0x5160ca81a88223 0x1c5c0a288110d09 0x12fc0c281111226) (w 0x10a401c84cd098a 0xa5c046832b005e 0x1a7201cc0d9018e 0x131425f869b135a)) (q (w 0x10a406c80390d22 0x25dc3594039805e 0xe435380b9135a 0xbc2148067049a) (w 0xe619580f9002e 0x2e642282270339 0x141460484510809 0xbc05c8519044e))) (q (q (w 0x2e601c808d01f2 0x2e448984510a09 0x2c8205cc0390852 0x89c1d58c090686) (w 0x23407c8519043a 0x1b8c01c833f0faa 0x80a05cc4290172 0x2e451640c78722)) (q (w 0x80a05cc039005e 0xb1c18440d98736 0x95426286828223 0x2f7c5ad82bb0b3e) (w 0x6145cb87630afa 0xdec06c82c70222 0xbe414b82270b6e 0x27442b583950a0e)))))))) (q (q (q (q (q (q (w 0x12dc3ea890f0a32 0x3e401784290962 0x211405c8039011a 0xbc1bf4039805e) (w 0x2c14313408d8072 0xe205cc0170c12 0x20e427d41118602 0x44405c41459022)) (q (w 0x1874457863c8173 0x234195802f028a 0xe404d8bc5002e 0x1892046c0b90222) (w 0x2e40468607115e 0xe404d8111178a 0x4dc5c786728073 0x8ac11882cb007a))) (q (q (w 0x51c48782b50ad6 0xbc0868967027e 0x4da046c039002e 0x8c4124803d0142) (w 0x243c15a856b0456 0x234303872d028e 0x15f201ec039005e 0x26c07c86110162)) (q (w 0x10a401e8bc50186 0x5c1268067005e 0x23604d8582807b 0xbc01c87a90079) (w 0xe401787a8807b 0x2e65db861c8163 0x2f5a088c5371455 0x6ac38b84b110f6)))) (q (q (q (w 0x10a425f81110d6a 0x182088c0f9005e 0x444353826b02a6 0x2c441482a10172) (w 0xf400b8537176a 0x5c44b7403d8852 0xbc01e80618566 0xbc50b851f0072)) (q (w 0x1fc2be403d8072 0x27c34c40b981f2 0x2e4126853303da 0x5c01787550ce2) (w 0x27e03f803d01f2 0xe3c2588a0906b1 0x131425f869b0d3a 0x1a44347809f14fa))) (q (q (w 0x1a7a04fc429007a 0x27c57d86550162 0x18401e8bc3002e 0x31a01ec039005e) (w 0xbc09d8b15009e 0x148c01c803d02da 0x199c05b856b17a2 0xf40b6802f056a)) (q (w 0xbc50140398072 0x73c276403d8072 0x206417983130902 0x15ac146804f8a46) (w 0x61422b890f0556 0x1aec01c812d0962 0xbc06e8105119e 0x18601788450852))))) (q (q (q (q (w 0xa3422b86cd009d 0x243c15589ad0ad6 0xbc21488cf020a 0x13340c284c50072) (w 0xd5c31d404f80c2 0x1a143598381055a 0x1bcc01f83630362 0x13340c2804f0dc6)) (q (w 0xbc2148061097e 0xe0c150804f8072 0xde401c4061807a 0xa3411581b10b06) (w 0xbc48782ab0ad6 0xf41c180670072 0x4f40bb409f809e 0x2fac0a381c501ce))) (q (q (w 0x1e144ae8bc50596 0x243c180822b0462 0xa9c02084b9069a 0x18404d884b12ae) (w 0xe401780dd013e 0x1eea030c04f007a 0x243a04fc95d0456 0x18401c809f005e)) (q (w 0x19c2c1802f0ad6 0x27e027803d0706 0xe404f82a70b05 0xf4027838300ce) (w 0x27c5b68582813f 0x19c1c1804f00c2 0xf601e8039005e 0x1a22027c2ab0071)))) (q (q (q (w 0x13c5164061819e 0x18a2017c02f007a 0x96412f86250136 0x9345ca8016807b) (w 0x27e136875e809f 0x12aa01ec03d0c05 0x2c60d882df05b6 0x9c455a40b78cae)) (q (w 0x2b8c1a388a68173 0xbcc4168108818f 0x4160ae81ec81cf 0x42610d80a10f39) (w 0x15f2088c423162d 0xf841e9412d96b6 0x3e446e86ae826f 0xbc215413b8d52))) (q (q (w 0x20244f8813a827b 0x9b45fb413b869e 0x576016875c828b 0x10a435583e30a1d) (w 0x182c45f847f0d66 0x1abc29486b7013e 0x182c0a8809b0a66 0x1adc29986af013e)) (q (w 0x57e04d85ed0a52 0x6940c2823711f5 0x2a740af806f0852 0x1adc357819905fe) (w 0x1aa429487b90a66 0xda20afc09b0f16 0xbfc23b84a3063e 0xe2425d84410d62)))))) (q (w 0x1acc222860b0396 0x64c3f481db03ea 0x10a40d286ab030a 0x1bc04d86a501f2) (w 0x1aa40af809b0f16 0x1678136 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(11,1523798),(12,15033811097),(14,119309226336310),(16,1094477526070321287),(17,704545),(20,1094484123408851079),(23,225),(28,1843386),(30,702645112874147868),(31,1080966727188471920),(32,1491030),(33,72846488535422377852641425),(34,15704932475),(35,914336839779041441),(37,71031845175179849388621963),(39,1089972277175697527),(46,16241320050),(47,73148867100368276086997039),(48,1116992771199787031),(49,14832787611),(51,1982587),(54,547231159739103878495264227476),(60,70125667467947568205463687),(62,864744460943818784),(63,16711630971),(65,1099011912694718642),(66,1099011914573775035),(67,12483256440),(70,100613502189678),(74,62871263855890825760309384),(76,1089941486756053102),(77,1581239),(79,1121523313090437255),(81,98416492470406),(83,132503702020270),(85,116010826260627),(88,129205704024239),(90,133606367748219),(91,71031291772843339282841632),(92,136902151200928),(99,1121528813870227632),(101,132506923532405),(107,12215058583),(108,72846082657518658302189713),(110,16107970638),(113,133602944950422),(115,75264524556531128277156016),(116,1085496717980688559),(117,66800826086393288456257672),(118,136901748514966),(119,16712081624),(120,131957100691567),(124,1572993),(125,19608141396691618147406492293270683654),(128,106114617442449),(130,136905506914520),(131,71637525718743957326094478),(132,8966158051953823932563),(136,133604958503069),(138,8965991420966634496134),(139,133606770819260),(144,102816752599062),(147,9150670541882943471783),(148,74962034901242087692312619),(150,70729761370775680443138112),(152,851247403742085146),(154,1121525514328563887),(155,4464643543925894299670),(156,8117414167578976403596),(157,1053968769527439424),(158,206),(162,1121496923670519943),(164,508932598966394894),(174,65288156192370657376477319),(175,7637776285521173995584),(176,8855495606857878519947),(177,126456924618863),(179,7637776285521643913280),(180,55616380669045303061651592),(181,12953297049),(191,4543804506497560939118584090755216),(192,103366643630227),(193,1085494517279621265),(194,1425454),(195,102816619479190),(197,1085484072456175761),(198,1080987068421505057),(199,1040445325121503367),(200,73147612721771263837487151),(207,8965959894120512315530),(209,74962329553702372451475504),(210,1008911881928704047),(212,12685074598),(213,1089999766509469807),(219,544971293066715168),(223,106114684551321),(227,1085490669324083278),(228,132506923434160),(229,123158188458017),(230,102816686727207),(240,576496490391207965),(241,9187582063122851659970),(243,8855491124145817600118),(244,43435675926575),(245,119304729845782),(247,131953878499355),(253,8523413676186657964167),(259,599217989345283109979578171417),(260,1378164162030886930),(267,842274297670353043),(276,972865490711134344),(278,508950193299922958),(279,4464643538427195088921),(284,133054799429728),(285,136905305702588),(286,1933497),(293,1121529914053157047),(294,16241320023),(296,123155772538913),(299,102816619372679),(301,133049564938337),(302,824242854582894678),(304,15571148995),(305,8965964399369407094918),(308,824257148300967960),(314,53330273755153),(317,1089941486756020311),(318,7969817686545802666120),(319,73148498165486801895964719),(322,8928800659505586757679),(323,1094506666081501295),(330,40214035505198143297438296917330493472),(334,8892393607952049078448),(335,4501550550019692224577),(343,1053947878404218944),(348,133048557821975),(350,1080992565912526906),(354,6862837345655286136854),(359,1058470171138973835),(363,9187573030082053603485),(370,14794739153262386675778),(373,1053965465556934752),(380,15705358563),(382,7674777890850203615367),(385,1117015862554927120),(391,16711622785),(397,127005875363990),(401,1089997565070295151),(405,12483526683),(406,1089976668846030870),(407,8929237547705258885136),(408,864758206584119343),(410,517962341498150937),(411,128656552321162),(412,134705946517679),(414,16712081537),(416,136905372786883),(418,132505983885488),(420,8560329705974532038743),(421,9187564045425673101506),(424,36876333112330300040675354),(426,508960089509019718),(431,1080987066072694873),(438,508960090381090833),(439,8670811988390866698375),(440,932340790511943814),(441,7637825841062141542546),(442,16443170982),(443,1116998272919207993),(446,1062978719843836079),(447,16309256385),(448,120958897053866),(449,16644980855),(451,8634098644228005576842),(452,4722897968105324732441),(457,1085496716571312273),(459,96768768532615),(460,10470252679),(462,1085497266461343889),(465,62870636662092568835793031),(467,4464643552723128221752),(469,14228807826),(470,16242073746),(471,1040455772025577647),(479,302093037066712476841127903264),(482,73146432067095200283426848),(485,16711876791),(488,16309174450),(493,102266795638811),(494,8596759261228663439377),(495,67706930290402990635401249),(498,16711876792),(501,113259563843727),(502,1053948423730757738),(504,1117015865776078881),(505,846779546028187787),(506,63228093325371),(508,133603213648028),(509,72543813750604074475446304),(510,596758131813980357348623253679),(512,136905506881689),(522,1802425),(525,1013431425616593053),(527,123158255501345),(531,72846304049974937956704399),(535,38690090871215908446724152),(542,4766938247725361725835215040094342),(543,70730646814491218501615680),(544,1080990367291924544),(545,8670987631525918793884),(546,873798944769122442),(549,8855446077709619445904),(550,8892371093803075444872),(551,544999333096251417),(553,123158188490785),(554,16242229475),(555,16242262243),(556,124804368777350),(557,128657893843040),(558,83020846137431),(559,16711876761),(562,6509797398),(563,1035927976699158551),(565,103366643761299),(568,1117024664487215270),(574,16175161437),(577,8929043849485605928986),(617,123708011675801),(619,134156727894228),(633,1819521877275213875),(646,1121528814205788361),(647,508960090112655377),(649,837765197866467350),(653,134705208213600),(656,1085496716839944380),(658,136355683680375),(669,9187577550174355390616),(670,1121519465471082648),(671,4464643554371925901368),(673,16711909592),(683,1085497268072161425),(688,8634112159971669884975),(705,105561304514670),(709,14351864145614343323654),(711,103916331335702),(713,16309305554),(715,100617059221639),(718,3318037),(722,7919394838),(723,136905506881720),(724,579418810166048820720061988999),(725,3186995),(726,136354475204704),(727,8670843516337842946223),(729,517967289300508701),(730,10402054158),(732,63227824889911),(733,63227824889926),(739,1035908187906162790),(740,1089951383434608754),(742,85771571437601),(745,1040445325188653191),(746,702641815480746012),(747,1116972981198831736),(748,16443203738),(749,8006706644150860906522),(750,1053922586415644778),(765,16242229367),(785,116009685147786),(800,133051376918556),(809,842259452384034902),(810,63227824889878),(811,581890458266250522592830488608),(817,47832715493401),(818,1121523315976560841),(820,6973711533054597242934),(821,128655075270710),(823,1062978718233125003),(831,102264782938136),(841,1117015865373171770),(886,8670811983992216232071),(917,4722659247634904252433),(918,3959685142),(919,9150422796067836272662),(923,70376663924795),(927,453139857111976738960368787554),(929,15839617219),(931,954878033860771985),(932,1058448728514674830),(933,828762948495417479),(936,47832715681824),(937,134156526633153),(938,576527829895405623),(939,16644882551),(940,47832514355250),(944,136351656632407),(945,16644489335),(946,136354878374007),(951,9596829718),(953,102266796204086),(954,1044962122311065775),(955,559606930624056423382736355374),(957,132506923581642),(958,83572548182049),(960,102816283861146),(961,80273610948694),(963,8855491099955487432747),(965,864771402066083904),(966,1008886590141939808),(967,837749804301860922),(968,436897546728898589),(972,819735405792378934),(974,1040432131183337622),(975,1117015865104736310),(976,9150593972441799458873),(977,1121496924475826326),(979,136351925067834),(980,16309256349),(981,106115422896282),(982,103366643826827),(983,136903694672038),(985,1117025761380720704),(986,106115422691473),(987,1117015865104982112),(988,133053792837696),(989,1085473625686343855),(997,1117015865105063990),(998,1040455772629557383),(1000,126457260597382),(1001,837769589873180694),(1004,1044962120432017583),(1005,1040432130981970062),(1006,53332152868893),(1007,8929061886975671803965),(1008,842269348726947979),(1011,15503745190),(1012,932341341542989959),(1013,7158178969948368552070),(1014,123155772080155),(1015,932347939015483531),(1016,1117025214578606256),(1019,136355549806721),(1020,103366643867818),(1022,136355548946544),(1025,436896997308817433),(1027,1053965469784858720),(1029,1080987070167130256),(1031,4722911482202070384665),(1034,12550873242),(1037,1094477526070509718),(1038,123155772473377),(1040,806209208243904534),(1042,69823804902845401987997718),(1046,1085484072456282306),(1053,134156593750236),(1054,136355684073591),(1056,531455546046693401),(1058,1933532),(1059,1085497268072218825),(1061,134155184119995),(1064,38690090871215907775381529),(1066,1121528813870317752),(1067,1085494518957596873),(1069,131953878589552),(1078,70376663900239),(1080,12953452704),(1084,1094477526070542490),(1086,14564352146),(1089,1094477526070411414),(1090,1053965468308422745),(1093,837753100084912186),(1094,10402136086),(1095,47830903504921),(1096,1094498968359362743),(1101,1099011915513651410),(1102,873796744135131270),(1104,544971293066723360),(1108,6174621755),(1109,16443203754),(1113,576527830432210991),(1115,12953518240),(1117,16241066051),(1119,1044962121035997319),(1122,1094478076094898330),(1126,12953321625),(1129,47832447057946),(1130,67707446474948190558421079),(1131,1053944577587634200),(1132,73148276912643758413807648),(1136,869297544366366874),(1142,134703866249410),(1143,1008908577555087382),(1145,136905506832567),(1148,47830433669134),(1149,8633913992245169733770),(1153,1121530462130856089),(1156,1085463728604979342),(1157,12282282134),(1159,1802419),(1162,136905506881719),(1165,1040455772629491847),(1166,9150666051479267770566),(1167,1116978477548175382),(1168,30238717460505),(1169,70376663965806),(1170,531487983854608409),(1172,1040432681274704047),(1174,15839232179),(1177,102816082509963),(1178,1089999768120082543),(1179,128658296397910),(1180,101167352135815),(1181,136905506832571),(1182,1049461873043996824),(1185,133605831123122),(1187,576527830633791575),(1188,544988885588344857),(1189,1035951073422860384),(1191,63227824889881),(1192,9187577550176569983128),(1193,69521204522110359302250644),(1194,3959603214),(1196,106115489800225),(1197,136902151209120),(1199,132504104591520),(1200,1053968769125048378),(1202,66526292623385),(1205,797203662082244711),(1209,1085496717980852429),(1213,7158129430352400441490),(1214,1089956881932107809),(1215,1040432681274695830),(1216,133605831155925),(1218,1116992773347090489),(1220,950324398467506198),(1221,833236304170188832),(1223,128658297176175),(1226,100065758937102),(1227,126456320450662),(1228,864770297587572761),(1229,123160135016604),(1230,85217990074400),(1231,10133700634),(1232,63228093325386),(1234,1094477526137757862),(1235,752166012648308758),(1236,1080990366889271354),(1238,16175161564),(1239,121509458231453),(1240,1117024664016519257),(1241,16712007863),(1243,116006597615641),(1244,8523413684433464967302),(1247,1085473625686147217),(1248,1085473623807074449),(1249,1053965470590263392),(1251,132506923376816),(1252,100617260572822),(1253,1058442681200550027),(1254,4464621008332886638617),(1256,16309305522),(1257,16309305527),(1258,133606435250359),(1260,106115422830746),(1265,1094477526070583435),(1266,1121515617918664857),(1267,12550750362),(1268,132506923507913),(1269,16309305531),(1270,133606435250363),(1272,128655746359360),(1274,8633923006042299809963),(1276,58639802157838136153030790),(1278,8634085135073625366571),(1280,16376365243),(1281,16711909563),(1282,1094498966815826066),(1285,1099007516929917099),(1287,102816619405466),(1289,1094477525197996179),(1292,16711909533),(1293,1058448728716075162),(1296,837749804301860987),(1298,102816686727318),(1303,16309387452),(1305,105565599522880),(1306,134703127953568),(1307,4722803379867624931353),(1308,16711688352),(1310,52896777140706607834300448),(1311,9150638973249540505710),(1313,38690090632493787752112145),(1315,16242262139),(1316,8634112124787297796143),(1317,9596829722),(1319,136905506963668),(1320,1040428282691068039),(1321,100067437764751),(1322,1008919579114192929),(1323,1035933474257379361),(1324,1085463728873414798),(1325,1058449279075868826),(1326,8670987639222433071242),(1328,72846451542859436610936974),(1329,7084207325725359611937),(1330,864793391291703329),(1333,1099001468609331356),(1335,8892285516613189861533),(1336,1053968769527701568),(1339,1085463728873414795),(1347,549505682912428097),(1348,48384350765111),(1349,123158188392481),(1351,67707520608741791831752737),(1353,8929021365024385925136),(1354,7158183480145401471146),(1355,824256600088977543),(1356,70729798237272470224715911),(1357,1040455772562309254),(1358,1094503917571063974),(1360,12550873258),(1362,14832787602),(1364,1053945129558458506),(1365,74960116115567355575533600),(1366,819740900598718518),(1367,38688024552121536008626193),(1368,58034195302167282289475616),(1372,1121529913986072764),(1373,9003092075247473909931),(1374,1080970025991790752),(1376,1990851),(1378,106115422830752),(1379,1058470170803527855),(1380,134156526633148),(1388,16443203723),(1390,106115422945456),(1392,123155504037921),(1396,134156593750204),(1397,132504104665263),(1398,436884901674221593),(1399,70376462598231),(1401,136905507037415),(1402,576527830432489519),(1403,6174687291),(1406,136355549880529),(1409,136354475475033),(1411,53331817357341),(1413,1053947873035296801),(1415,96768768655499),(1420,102816619372694),(1421,1121520015226929305),(1425,1053965470992777249),(1426,7969822190145430036616),(1427,576527830432440367),(1428,75263159416379038799962248),(1430,74961998034774437586477204),(1431,123159866613912),(1432,549504033309335631),(1433,72846488431799445993488416),(1436,576523981604872279),(1438,1053944579198673062),(1440,136901480038550),(1441,96768768458791),(1442,38689684948264096920723488),(1445,1121529913986039992),(1448,134156727894237),(1449,32439284269081),(1450,1121529914053157080),(1451,1121530463808970936),(1452,549502382296875034),(1453,1053955575388168256),(1455,1008869544892760086),(1458,8892272009660383592600),(1459,130302598029450),(1460,62871780364736984255660168),(1464,869298093920854161),(1466,72846488431799445993480224),(1468,72846045642424522569351201),(1469,1094478076094898346),(1470,1094477526137757831),(1473,136901748514982),(1474,133603280773274),(1475,131957100347577),(1482,102816686727334),(1483,1040432681274720431),(1484,4722911471757045719072),(1485,12550815898),(1486,53330005172249),(1487,873801142584434822),(1490,73449401725068868234485894),(1492,106115422896298),(1493,134156257861819),(1494,16712081601),(1495,1008911882129981473),(1497,1008906376451637281),(1501,128653062004760),(1502,1085473625686270105),(1503,70730646787499311175688359),(1504,102265050628118),(1506,12215058455),(1508,133603616317610),(1509,66528171712537),(1511,1085495067438088337),(1514,25840670916625),(1517,134703195054263),(1518,10201784459),(1520,576527830432407599),(1521,102816619511958),(1523,594274090083935931278956806284),(1524,869298093920878737),(1526,1099011913835569335),(1528,25840670949393),(1530,9187523495984113320089),(1539,70729798237268071574225031),(1546,133605830836370),(1552,136905506881729),(1557,132504104624303),(1559,8523413689380864647334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c0b6c951121d 0x67604d81ca82ef 0x6920e2c10d0815 0x2c9a0f2c09b0852) (w 0x26c15786b101f2 0x7b454c818483db 0x1ad20f6c09b0f16 0xe9435b83d9122a)) (q (w 0x11f457b8b990862 0x7fc21486ab1516 0x76c345809b01f2 0x26c3c5819300ea) (w 0x7940c241ed83da 0xdba0f6c1ed0407 0x1e2c101821d80ea 0x1aa40af816703da))) (q (q (w 0x1f3421f42318136 0x5fa11bc0f908ae 0xeec1fc81a905e2 0x2a5c21483ab076e) (w 0x26c5be821917da 0x26c11b417f8326 0x2df4115817e846f 0x26c4f8823702ff)) (q (w 0x59c0f682310406 0x26c354878b02be 0xbb418c85a882bf 0x26c2b04167800e) (w 0x80e1f083ce83db 0x2a2a118cbe10ddd 0x7b40c242378136 0x2d605a806683db)))) (q (q (q (w 0x28142fd41ed83da 0x64c0cc838703da 0x7b60038009030e 0x7b60f680251705) (w 0x2df211fc1ff03b5 0x1c3e684571552 0x9543ab8a4884ab 0x2d404d80f9030a)) (q (w 0x195449b426b83da 0x2d45be808d126a 0x262c05f8b030eae 0x61c0ef809b01f2) (w 0x23612b819303b6 0x2343e6817f08ad 0x57c0f6826b00ea 0x10a411b80070012))) (q (q (w 0x10a411b8120811b 0x5fe10589388243 0x6640c380bf0242 0x5fe133817e8243) (w 0x2fb4274844b06d1 0x2a845ed849f0946 0x8640148c1503f2 0x2c04d802116fa)) (q (w 0x24214808d043a 0x1c344a78616830f 0x3e40338be10dde 0x7b63ab8b030136) (w 0x1fc41c2849d05f9 0x7e460a848d0912 0x7b40108219030e 0x61400c812102fe))))) (q (q (q (q (w 0x26c214808d043a 0x128c17e408d8012 0x12342448aa1070a 0x4945f3412185f2) (w 0x2dec2738113023a 0xda4251849d10f2 0x1bc00480070136 0x10d41fd40298052)) (q (w 0x484014836b071a 0x30540ce8b0305f2 0x8642148019049e 0x57c04d80f916fa) (w 0x23403780070012 0x54c30f4029830a 0x26c19886168243 0x9fa092c0670eae))) (q (q (w 0x26c07c82311796 0x61e09280670eae 0x1c3c38084cb0711 0x49421481870dee) (w 0x1d5c0c2809b01f2 0xa621480190052 0xa445f838d15f9 0x2a841234125811a)) (q (w 0xda412a84a30416 0x66417f87cd024a 0xa6046806f0052 0x79a092c167091d) (w 0x2d409288bf0eae 0xa40c986ed1212 0x234037809b01f2 0x5da046c17f0053)))) (q (q (q (w 0x64c1338247044a 0x49600c8193028a 0x5b20a2c20f1271 0x24e42148125044a) (w 0x1d2c00c412584ce 0x21c127825f0cfe 0x12c411e814482cf 0x2a620a2c0b500ce)) (q (w 0x157434a416d800e 0x11ec45f899682ef 0x21c0a2885b08f2 0x5dc2178016828b) (w 0x28cc0a2842902ce 0x15dc04d80f9010e 0x220a014c1250052 0x3054054c0a9014a))) (q (q (w 0x67a0a2c2191122 0x187a0b3c00d0456 0x15e437b87010712 0x119430a417f8aee) (w 0x5fc450825f007a 0x27e40e580f90a22 0x34414b818503ca 0x220c4628a1b017e)) (q (w 0xa404d8bed02ce 0xb7c10c80450852 0xf6054800d028a 0x6d45f189e306e1) (w 0x1140a2803d08b2 0xf603380290432 0x274c28c82271415 0x19c10d80450492)))))) (q (q (q (q (q (w 0x2a601e80291442 0x265c2bb85790e7d 0x12c442d847b007a 0x265c22480870952) (w 0x288410d804508a2 0x2a601e80290152 0x11424e823d0491 0xa451080a90436)) (q (w 0x2a603389d3007a 0x640e589cd0cfd 0xf451980870852 0x12c442d81850136) (w 0xccc01e82cf094a 0x19fa0b3c0a9016a 0x15e400c817f8712 0x5c21481770aee))) (q (q (w 0x92412783a6830f 0x12c442d820f08f6 0xf840c381b30952 0x265c2148177002e) (w 0x21c199816708a2 0x3e40548067016a 0x2a601e85770136 0x1cc0d9896b03b1)) (q (w 0x2884068817e82cf 0x15e4256816702ff 0x21c05480290aee 0x10a40bb8187002e) (w 0x26c07c803d016a 0x15e407c817e810f 0x5c0bb809b0aee 0x5fe199866e82cf)))) (q (q (q (w 0x2a4014808702ce 0xf405a8429030e 0xf42043c09b01f2 0x5fc510889d014a) (w 0x21c42d84b10e86 0xa407c8997030e 0xf405a80670152 0x2d403389d50136)) (q (w 0x3e42c083ec8053 0x1e2c0a685d4807b 0x2a61908474810f 0x10205ac0d30b2d) (w 0xa0a0b3c2350a6e 0x88409c417f834e 0x61e58386388273 0x30520c9c1af0fb5))) (q (q (w 0xab45bd4199841e 0x67e46c871a833b 0x2620dac25b0af9 0x6d437f41e580ce) (w 0x7b60608bd4836b 0x15c2ff81f700bd 0x51c060805d0286 0x1a1c33682cb0592)) (q (w 0x87604d821f0442 0x96c02b832f0dfd 0x51c033821d0286 0x1a1c33680c10596) (w 0x87604d821f0442 0x62113c2ff0b91 0x87430e823189a6 0x52c5f8421d8442))))) (q (q (q (q (w 0x52c3da85fe8297 0x5ac31e414b8cda 0x40c31e414b8296 0x7920a5c14b02d6) (w 0x8de33687170982 0x95633684c10131 0x256c0bc81ed0bfd 0x96c38d86ff054e)) (q (w 0x26c34382370afe 0x19b438b814b0c3a 0x25f42da88e084af 0x187404d86870182) (w 0x8760a5821d04ae 0x10341538a351095 0x8dc12d823884af 0x19b410e80650dce))) (q (q (w 0x131c258871280cb 0x7960fb839d03ca 0x26c343814703d9 0x1940f285ff0c3a) (w 0x67a0f6c66d0296 0x52c15282cb04e2 0x2e74343419f83da 0x18f437f861d0136)) (q (w 0x7b412b814b033e 0x79421486ff0efa 0x644032814b0cda 0x196336805d00ce) (w 0x291c0a5cb270e25 0xbc37f419180ba 0x1bfa032c06504b6 0x67e032825b0072)))) (q (q (q (w 0xa1201cc0650071 0x10a437341e580ce 0x7dc258839c83db 0x131c26087130e2e) (w 0x19b4373805d0afa 0x17fa10ec19f00ce 0x1a7c336821d04ea 0x22cc01c86ff00ca)) (q (w 0x19c02e819f0cda 0x196142866c8073 0xf120cfc05d0369 0xe435a825f02ca) (w 0x87607c8098836b 0xe435a816500f9 0xe407c825480fb 0xe340e4814a846f))) (q (q (w 0x1743368af50e2e 0x2bb20a5c03901f2 0x22cc373814b03be 0x3e435a805d0cda) (w 0x3e4032414b8072 0xe410e40658072 0x19c0a5861c843b 0x64423e807c8297)) (q (w 0x17c01c80f90cda 0xe407c866d00ba 0xf2c38d405f80ce 0x187402f83d907d2) (w 0x52202fc14b0d0e 0x93c1298687039a 0x1cac01c86b50cda 0x8dc0da871b00fe))))))) (q (q (q (q (q (q (w 0x18740b280f900b6 0x17fc33680390d6a 0xa4103405b80be 0x19b401c86b502ca) (w 0x187402d86e7046e 0x1f60b28a4280b7 0x1c3403e834b0e35 0x1b5426384cb0e26)) (q (w 0x1ad430e80f90cda 0x1c5c02f85ff0072 0x1a1a02dc6e700b6 0x16c10e8029155e) (w 0x18740b280f90dce 0xe435a805f0bfe 0x794336405b8cda 0xe602d803901f2))) (q (q (w 0x16e033806503d9 0x6201cc0390dfe 0x1cda01cc03900b6 0x11c55e405b80ba) (w 0x1d22023c1b1158e 0x286a02fc025003e 0x1b542e4889d0142 0x2fd2032c03900be)) (q (w 0x22ac2a5407d84e6 0x4fa0a4c1b11542 0x248430e414b8572 0x6540a5868682cb) (w 0x72459e89350297 0x271c29041918072 0x292c0a581da836b 0xe40c881b5126a)))) (q (q (q (w 0x148c2b7414b852e 0x6461c2882d135e 0x2e5c0e6c2950d0d 0x1c3411e822505da) (w 0x6ac2648ae90a42 0x1b5427181910dce 0xe40f986b503be 0x211c2918a6e8323)) (q (w 0x13242588ae90e1a 0x79636a86e70356 0x1c6c0f6cb750d0d 0x8ac28f8225172e) (w 0xe44d6856f126a 0x89412381ec840f 0x1c6c0e78ae9047a 0x211c2868323126a))) (q (q (w 0x1ad436a8207135e 0x79601c81e503e6 0x115c49a87750399 0x79427084b1096e) (w 0x7cc35a87df0322 0xa0414b814b03be 0x2640a5c2790072 0x1eec13781648133)) (q (w 0x3e404d86870072 0x26603380990262 0x187434380370889 0x30c06780c9000a) (w 0x1bd409f8141019a 0x70436a86d30ca2 0x17437f8b310072 0x26438b8067005e))))) (q (q (q (q (w 0xde04c81ff00f6 0x1bd202ec40d06d9 0x147c38d850f07c2 0x26438b82b10ad6) (w 0xe401b82b71526 0x26438b86ff00ba 0xe401b82b71526 0x12f402d4037805e)) (q (w 0x3e404c87170e1a 0x1a1c0ed809b032a 0xe40a088d300aa 0xbc0cf4037806e) (w 0x1ad454981be80b7 0x5540ad81590c3a 0x16a02ec039028e 0xaa434f405b80ce))) (q (q (w 0x1ee081810d0c7a 0x24d42e982110b91 0x1fbc36a85af051e 0x3fc02d807b0072) (w 0x296a098c10d0d3e 0x1a7c09881ab00f6 0x3fc02d8039021a 0x1a1c132897e80f7)) (q (w 0x2fc06180cf0c3a 0x89c23b41318072 0x73c10884570356 0xa44147893314b6) (w 0x43431e869f0552 0x3fc02d80390206 0xaa452d407b80f6 0x40c086863d0d3e)))) (q (q (q (w 0xe407f807b126a 0x68c343407b80b6 0x1942708be30292 0x1bfc16781b106fa) (w 0x77c26486e70852 0x12f438b81f30d6a 0x16c49a80390e1a 0x69c191406588aa)) (q (w 0x1ec032869f0132 0x1bfc02e84bd0e2e 0x1c3426486e70852 0xd94255406580b6) (w 0x52c34f409983b2 0x19404c81a70362 0x1b9c21486ff00ba 0x24d425e84c90e2e))) (q (q (w 0x15d401c870d08aa 0x19603d805b0af2 0x69c0d880370d3d 0x17437a807b0072) (w 0x76201bc4290dfe 0x1ec01c80371496 0xde21486ff00ba 0x115c61781950905)) (q (w 0x1bfc37a805d006e 0x19403d80390852 0x4c6098813e806f 0x11f41a8414980f6) (w 0x6ac03d857900ba 0xdc37384bf0e2e 0x52437a414b80b6 0x106c06c414980ca)))))) (q (q (q (q (q (w 0x18742ff83930306 0x5340a981570c7a 0x5240a388710d6a 0x12fc38b814b0dfe) (w 0x1b5401b86e70356 0x52201bc06500b6 0x17fc0f986b502ae 0xde01b803903ea)) (q (w 0x1bfc37a805d0261 0xdc38b84bf01ba 0xde02d807b00ca 0x36a01cc1b50391) (w 0x174c0068b0f032a 0x1760cb86ec80b7 0x6c41058aa1172d 0x1944aa868a80cb))) (q (q (w 0x1e743ed8055017e 0xf9c19640658136 0x1adc44d86a90c16 0x29406882670456) (w 0x26c03281b30f16 0x1965cb879d017e 0x11e413388510d6d 0x11d430586a90f72)) (q (w 0x19401380d3153a 0x3e43ce8b97049e 0xda032c1950136 0x1aa4061807b8caa) (w 0x1ebc35b40d98136 0x65406c83d907ce 0x19206cc09b0d52 0x4c604d8659041a)))) (q (q (q (w 0x4c1108ae902c1 0x6543528131044a 0x36430580b500ca 0x19205ac09b0cb2) (w 0x26c32c80b5041e 0x6540e88b3c80cb 0x2d604d865900ca 0x1ddc25d8b390d51)) (q (w 0x118407c82350a72 0x19422b80370d62 0x2a2c39640d98136 0x1ecc0fa812d0852) (w 0x242c05f80d908e2 0x3e434580b503b6 0x19422b8a47032a 0x2d6105809b0cb2))) (q (q (w 0x1adc30583e70b75 0x26c13382650d52 0xebc17a80b5172e 0x196401b806508ae) (w 0x1c44cc40b58136 0x1cc54d40d98286 0x19422b81fb0fb6 0x26c32c8195016a)) (q (w 0x1aa447c860a825b 0x4b4009813181a2 0x1a9423881f50bda 0x115c0fd819503ae) (w 0x2d43ed805500ca 0x182a096c09b0cb2 0x26c0688a9b01b2 0x36605f8055032a))))) (q (q (q (q (w 0x1a4353822d0bd9 0x1ddc06c878b00e6 0x118411a812d0a72 0x115c0fd83af05ea) (w 0x2d43ed805500ca 0x196418d809b0cb2 0x4c43ce40698136 0x1d4039878b0436)) (q (w 0x2d6034809b0cb2 0x1dc06cc26517b9 0x251c3544077803e 0x1dc40d82af025b) (w 0x2d40328b5b01f2 0x19640ca80690bda 0x2e5a03bc09b0d6e 0x92c03b4131841e))) (q (q (w 0x26c03486590262 0x1acc07c83dc80ef 0xbd411641438bda 0x19640ef81430fb2) (w 0x2d435380770d66 0x6ea03bc09b0bda 0x75c587878b0042 0x1a41f5806500ee)) (q (w 0x17b405a8659032a 0x65411f80218136 0x4c203bc09b0cb2 0x83c3ce80b581b2) (w 0x36604d865900d2 0x23ec5f689b70d51 0x99435b860b01b2 0x1dc098824b0456)))) (q (q (q (w 0x19432c81950042 0x1a9a010c09b00d2 0x2054050815f00b2 0x26c47d89a51036) (w 0x1a42f680b500aa 0x19432c8021032a 0x83c3ce40218136 0x8404d865900d2)) (q (w 0x99c09686b68043 0x12ec1078b97008a 0x196407c81f50d66 0x1a404d80650d62) (w 0x20540dd40778042 0x1e2c03281091252 0x6540eb8b0f00d2 0x1964010807714a2))) (q (q (w 0xedc28340218136 0x7d45e740658782 0x1de54e803680d3 0x186a05ac15b0c29) (w 0x16042c2861f175a 0x186c260860481b3 0x2da2084c9bf17d2 0xbc33e412d806a)) (q (w 0xa2428c80828287 0xa9c1648a95102a 0x51c4ce8b848293 0xb340a4809b0cee) (w 0x526153809b0082 0x7cc5e485191575 0xe7a0a4c2a70292 0x11b41b484291336)))))))) (q (q (q (q (q (q (q (w 0x2c40d8837303a6 0x11c24e813d08aa 0x296c0d8811f08d6 0x2eac4258ac9096a) (w 0x2af40f88149054e 0x1fdc0f3404783e6 0x115c0e7802f08e2 0xce4455851f008a)) (q (w 0x9340f98047044a 0x11e04d80410292 0x5ec1cc8b650259 0x105408f899b16ce) (w 0xb2413782cd102a 0x2e1c0d7823d054e 0x11c1648aa10362 0x11e09e8429054e))) (q (q (w 0x2c634285850cf9 0x254206cc0d90c29 0x2b7416581fd02f2 0xa9c28f8047043e) (w 0x27405e412d975a 0x9c4119409d8786 0xa3c4ad811f013a 0x280c153851f025a)) (q (w 0x14641098082813b 0x7dc05382c88107 0x20c03d40a7854e 0x20e32a804080f7) (w 0x274581807b0081 0x1ee017809b178a 0x1ec02382a70461 0x1e1c2c289fc80f7)))) (q (q (q (w 0x2760c28129175a 0x16143008bad0bf9 0x6145ea85f70b02 0xf62c2803c817b) (w 0x4a601e802f0df5 0x2760e0809d01f1 0xbc04e8ac501f1 0x5e4162412d834e)) (q (w 0x4a40d680f9013a 0x276204ec12d028e 0x2740a380f9111a 0x3e204ec12d034e) (w 0x26c338812d80f6 0x33c020414981f2 0x4a40d68149013a 0x3e204ec0f90136))) (q (q (w 0xf437d40d981b2 0x26c06787ca807b 0x2eb404d804101f2 0x51c05e412981f2) (w 0x3e410f81c10596 0xbc09480f903ee 0x4a60608bc0817b 0x2f4017823b0fed)) (q (w 0x3e410f82c8817b 0x160435040bd817a 0x88405e41498d2a 0x645708994817b) (w 0x26c0e0830300ae 0xbc07c8bad00af 0x5bc09480d88297 0xac44df814702e6))))) (q (q (q (q (w 0x704053809b0f96 0x3e45d6802f0296 0x1b0c2c086d8814f 0x52e15880f88253) (w 0x2ea20a6c29d09d5 0x161434a415393ea 0x54c08681578d3a 0x29c07c81c1017a)) (q (w 0x15c40ab82050506 0x29c55c8037013a 0x3e40e080bd02a6 0xbc058409d805e) (w 0x27407c809b014e 0x1fda04ec0f90562 0x27604e80a7005e 0xf92053c5190ea5))) (q (q (w 0x2bcc5a540bd861e 0xf6419a80d882a7 0x54c01b80bd0032 0x10404e80b10382) (w 0xcf418780f90136 0x7dc02b40bd805e 0x1fdc07c814b0072 0x15e04e802f017a)) (q (w 0x1fdc0f981290299 0x27607c8057030a 0x6140f98a4b011d 0x2d0a047c0f900ae) (w 0x14c120808f0102 0xd43d587ad01fe 0x2d4c0608a510292 0x1f2c2b989af02f6)))) (q (q (q (w 0x51c12781290136 0x30ac25b81f3059a 0x3e45de80d90f76 0x2743fb8057030a) (w 0x2e6c4548148806b 0xb344cd8329023e 0x30ac0f98039007a 0x1fdc02b818501f2)) (q (w 0x13b41c281c7081a 0x3e40f980350902 0x15ac3fb8057030a 0x61407c87bb0456) (w 0x2cf201ac7f700ae 0x15c0c2809b177e 0xe401a812d01f2 0x15c0c280f903e6))) (q (q (w 0xc3c01ac02f0fee 0xb2c0a38bc0807b 0x5c403d8bc501f2 0x26c01a82cb1636) (w 0x1d44020405781f2 0x26c05882cb028e 0x55c07c8035175a 0xd45d6805700f6)) (q (w 0x3e4158803d01f2 0x1c0201ec57d006b 0x15e31f814f0852 0x1c045f187dd0d11) (w 0x18fc05086f70852 0xa5c51e4081821e 0x1dbc01a82a30d6e 0x77204ec7f9011f)))))) (q (q (q (q (q (w 0x274344876f134e 0x2234047828b0402 0x23c06786f6811f 0x2c604089e6813b) (w 0x2fc5f180610ded 0x1861548057011e 0x54435b81f10c01 0x6c079861f0242)) (q (w 0x15c1f985d7004a 0x88c344809d028e 0xdcc4bd820b043e 0x1b644f38061051a) (w 0x1f6c41e401b8162 0x6c039876310f2 0x63c50985d680af 0x15c00d87650a4a))) (q (q (w 0x15c43c838280af 0x63c3ab40578036 0x1d5c0ca876280c3 0x1842eb807303ba) (w 0x6e00d80570102 0x28fa02bc1b113cd 0xbc2294061806a 0x23e3ee86728103)) (q (w 0x20435580351561 0x182c13685a6813b 0xf641f083e30d6e 0xbc35586a9013a) (w 0x18a401786ab011e 0x2d4305408f8d52 0x64038842a813b 0x2f601a87548163)))) (q (q (q (w 0x93206cc15d0341 0xda079c757149e 0x85401b40f9841e 0x48628a8036823f) (w 0xda094c519006d 0x114401b412d8a0e 0x52e27884568293 0x10d20a6c035057d)) (q (w 0xd42184151806a 0x55e01a854082a7 0xeb20aec3a9006d 0xd4219416189e2) (w 0x5be10c803682cb 0xda0b8c4f108a9 0xd4436417991e6 0x63e4a1803682f7))) (q (q (w 0xda0c8c4d7006d 0x260401b419f922a 0x69e4e880368347 0xda0d5c035101d) (w 0x24ec01b41ad97da 0x71e2c98036836b 0xda0e4c5a7006d 0x275401b41cd85ae)) (q (w 0x74e60a803683a3 0x2d120ebc0350e6d 0xa1c01b41d9806a 0x796278838283b7) (w 0x17ea0f3c0350711 0x13c432041ed89e2 0x45e08b803683e7 0x22ea0fdc89b006d))))) (q (q (q (q (w 0xd455541fd89e2 0x8365d28036840f 0xda107cb55006d 0xd457742139582) (w 0x8666108036842b 0xda0f0c03503c1 0xd451b421b93d6 0x88601a8922843b)) (q (w 0x195a042c085006d 0xd45cc4227806a 0x13c401a827a845b 0x8de12580368463) (w 0x19a11ccb51006d 0x220c01b406789e2 0x91e1318036847f 0x13a125c4f1148d))) (q (q (w 0xd405b404f89e2 0x2de08a8036806b 0xda08ac37f006d 0x44401b424d8f52) (w 0x6760ce80368223 0xda0ccc199006d 0x51401b4105820a 0x4c60988036828b)) (q (w 0xda032c065006d 0x29c01b4255945e 0x95e2008036814f 0xda071c0e3006d) (w 0x27b401b408f811e 0xde579803684b7 0x592131c52d0079 0x243c147416586d6)))) (q (q (q (w 0x12dc476426b8376 0xf213ac56d0ad6 0x131c0c24277931e 0x1a0c25d868484f7) (w 0xa06209815284ff 0x76020801d0429 0x620a7c14f0285 0x2ecc33982b316e2)) (q (w 0x53c3124285805e 0x5540a1414f850a 0x50a0a7c14f0c0e 0x50e0a785e902b2) (w 0x1b0a0a7c1490471 0x3c008815994c6 0x1f7434a42858016 0xa1e11a80410c4e))) (q (q (w 0x2a2a144ca570df1 0x3c0ac428b883e 0xf6422e400f8016 0x95459281690046) (w 0xad40188147047a 0x29540bd8b2282b3 0x12c417c80f302d3 0x26bc011842302b2)) (q (w 0x3ce0e58a8b0022 0x56618880b106d1 0xa3600c80b11211 0x564226827d01b2) (w 0x62c00684b1066e 0x109401880af0846 0x2cb206cc011135e 0x155c273850d047a))))))) (q (q (q (q (q (q (w 0x62c4d7814701b2 0x2bc21180111516 0x12c40b440d98396 0x3cc1f880430a52) (w 0xc401182b51652 0x72c5458011135e 0x10e06c8147084a 0x1b6008826f00d9)) (q (w 0x14405781330142 0x10c15989c115c2 0x10e0068147084a 0x62c17980310129) (w 0xfd4096409583ee 0x3660fb8344815f 0x8c03d80af050d 0xedc1e0806d113a))) (q (q (w 0x103412880950166 0x36402980110012 0x50c0068147103a 0x2602184530136) (w 0x20740fb81bf04a1 0x2562021c14708a6 0x2de2029c0430566 0x14c0a380430566)) (q (w 0x1bc09d8a5480a7 0x2a3c049804d14c6 0x240a38183138e 0x2a2c0e580310086) (w 0x7d400c406d82b6 0x1b654581cb00da 0x8f406d84e100f1 0x2413e8229164a)))) (q (q (q (w 0x1be0a380430062 0x13407a801f0f19 0x1bc5478093025e 0x1b40e58031028e) (w 0x3c1798a8b0316 0x10c21184250012 0x23540c8403180a6 0x2f3c17c86f90abe)) (q (w 0xc741ec818309de 0x201c2c1406f93d2 0x16b4011806f03ea 0xc44f483f708b6) (w 0x3c179818b00da 0x240298a8b0396 0x2602184250846 0x542007c1090079))) (q (q (w 0x7d4063403186d6 0x24402680128087 0x82026c1f50746 0x146c2a64021834a) (w 0xf2029c3d907c6 0xbac37c406d897a 0x5c58183d280df 0x49404687570852)) (q (w 0x2941d080bf01aa 0x116444e81d280f3 0xb740b0807901a6 0x1cb434d4079814a) (w 0x1dc0b6803d04f6 0x1164046802902c2 0x1cb43d3407788ee 0x49404680770123))))) (q (q (q (q (w 0x2fc03c847708b2 0x72a03bc623014a 0x10a43c640798852 0x1dc0ad807901a6) (w 0x1de04d80a502be 0x22403cc26501f9 0x16c17c81988113 0x2f7400c80891396)) (q (w 0xcc03c405b8852 0xbbc43e800700b6 0x2940b083ab0776 0x12a019c07717ba) (w 0x8cc17c812b023a 0x5f409880f90332 0xbe40e9404b8136 0x272c494805b848a))) (q (q (w 0x394025808b161e 0xee41dd83690066 0x1cc05281610756 0x1dc2148bdd0032) (w 0x1f6c02d81dc8067 0x1cc01983330092 0x1dc5ee84290032 0x62019c0a502c2)) (q (w 0x5c01780498326 0x12621480488097 0x16e1dc89030121 0x1de1c58175088d) (w 0x26c48183f100b5 0xf5c29480490772 0xe8417a887d00ee 0xbbc3e8806b0096)))) (q (q (q (w 0x4c2025caa50756 0x26c545851304ca 0x16c1b3804880b7 0xbbc3e8804b0852) (w 0x35405f83ab02c2 0x12601980a5004e 0x9c02482dd0025 0xf2019c0a50066)) (q (w 0x10a44054049808a 0x4e45e0404b86d2 0x464028818f0516 0x643f4805f0946) (w 0x2fc02583370852 0x9c012800701ae 0x2a9401980db003e 0x2941d582f102c2))) (q (q (w 0x16e39786b680a3 0xbe410d406b826e 0x301c272847500f3 0xcdc1b48019072e) (w 0x7c0138025000e 0x35c02884291076 0x584552803301b6 0x2941d583b905e2)) (q (w 0x146012828c803f 0x1e0038079180d 0x6412b81f100d5 0x1b437e406b80ee) (w 0x1e60bb86f900db 0x11d4003805f00d6 0xe5c12b8763091e 0x7c03b80510032)))))) (q (q (q (q (q (w 0x2a941d5816105de 0x35c012802710fa 0xe8405f80db0082 0x102003c033014a) (w 0x87c024401f817a 0x1edc37d86fd0976 0x257c45b8a390136 0x2ef45a98614804b)) (q (w 0x2bac16181470d2a 0x11c04d867d004a 0x26c00f867c804b 0x270c37d86fd0976) (w 0x6da00fc025008e 0x1d64100828f052e 0x59c06785a4804b 0x7a432d40278d7a))) (q (q (w 0xb5416981c48067 0xb541688202808f 0x11e2ae80468093 0x14616a82d1079d) (w 0x14a421480490d81 0x83c36b813d0d7a 0x1af4294805080bf 0x8dc36b805f07b2)) (q (w 0x122028c0270cea 0x240c306405f8a66 0x9c33a83d907c6 0x1b5c09080fb00d7) (w 0x1b1417182d100be 0xb8400180010c92 0x602886c70a66 0x1af2001c1a30321)))) (q (q (q (w 0x601786c10002 0x18aa028c34f0279 0x2341238465055a 0x19d435c80dd0d82) (w 0x14405f8001004e 0x1ae4014840a8003 0x411f80ff00a2 0x9c33a82d505a6)) (q (w 0x4023868c8003 0x1b3a023c0670003 0x25fc42a865b0982 0xf8c36b860d04da) (w 0xf3c02480bf07b2 0xb5416886bd0b4a 0x17e2bd80270cea 0x183403582250f45))) (q (q (w 0x7f402480c30dae 0x14b436086bd0b4a 0x9c33a86c70002 0x1cb4074868c8093) (w 0x1b2c32d8049017e 0x12f426184cb0d9e 0x19d404d86a302b6 0x5c436386c1004e)) (q (w 0x98c00040498002 0x11e02486c7008e 0x1b02024c52f0d79 0x17ba02fc04700be) (w 0x16402a86cf1212 0xf202ac35b06aa 0x602f80010092 0x65416982d100a9))))) (q (q (q (q (w 0xa435c85790d82 0x9c33a8001008e 0x401486b90066 0x9c33a82d305a2) (w 0xaa40c04001805e 0xce01f869c804f 0x1d2201cc2ab0071 0x574179403f8342)) (q (w 0x1260178018808f 0x1faa02ac02f0395 0xf5202cc291004e 0x18c20a405f817e) (w 0x4a407c8249025a 0x1de09481fa80d7 0x15a044c2a90419 0xf2045c8d301fe))) (q (q (w 0x4172409181e2 0x256000858a8127 0x1aca000c0010009 0x29637e800582b6) (w 0x5a057c279002d 0x26c0d240b38ca6 0x8604d8020817b 0xbe2063c529045d)) (q (w 0x14a401e40d387fa 0x3660f6803c81ab 0x10206dc0cf04fd 0x1fc01e40dd8462) (w 0x396033826280ff 0x5e413380ab10f9 0x1f6c0b840ab833e 0x1ce0d982cf00e6)))) (q (q (q (w 0x2422074c99f0491 0x101a078c19500e2 0x824085841109ea 0x16ac04a809309e6) (w 0x2b42cc859b0b3a 0xc3400a80970766 0x9040aa80e101be 0x304420844f02ae)) (q (w 0x1954379401587d2 0x76c0f3409387d2 0x24c0a286f30ffa 0x14e408681ef0066) (w 0x2b82019c155027e 0x2a2c2e6842d02d6 0x6c44dc4093885a 0xb7422c81c6812b))) (q (q (w 0x33c12140978026 0x2b610285310312 0x116405682d908ed 0x1e3c3cc80970026) (w 0x6f2056c017046a 0x2b433b83af14ba 0x4c16d82d908b2 0x40c40a80e8815b)) (q (w 0x82c04d80870226 0x1dea043c5d5015a 0x8ca060c45905b6 0x280c28f82670246) (w 0xaa414780c1123a 0xebc0dc820b010e 0x4c16c82e708b2 0x25411d4087815a))))))))) (q (q (q (q (q (q (q (q (w 0x25615582d90682 0x1dec0cd848f08e5 0x116448e40c18362 0x5ec1b486ba81bf) (w 0x38616d82d909be 0x13ac206800902c9 0x73c3c680e1108a 0x98423b802f03aa)) (q (w 0x17743cc853101be 0x21c04a80c10372 0x4c17382d905b6 0x11640d380ad08b2) (w 0x754070892c8013 0xb9c1308477123a 0x6e4295800905b2 0x25436c80c10bba))) (q (q (w 0xb6417384590556 0x21c3cc801305b6 0x88c07b4009815a 0x4c0048162810f) (w 0x171c0728096812b 0x2ef2004c0950012 0x26bc13a40958562 0xec0004097856a)) (q (w 0xee086868a8003 0x1660cb82a900b1 0x2b6115821f0259 0x5b2060ca6502ed) (w 0xbd406340df811a 0x2fc18d8bc4818f 0x39610a861281c3 0x2a82074c51f1605)))) (q (q (q (w 0x12ec0c288850362 0x3bc445835f0982 0x153430a80e515ee 0xe941ec8b0301d2) (w 0x2c0c2a1840d0c26 0x86404e40e587b2 0x205403181b481e7 0x4341e4813e80c7)) (q (w 0x1824206861315ee 0x150c07280f300c6 0xf6458180e90a9a 0x99c5ed854c81cb) (w 0xf8c35f80170082 0x3a61ec8b0301ca 0x3ce07482150dd5 0x21c40f8827100a5))) (q (q (w 0x18c0e4405395c2 0x2c0c0cf804081eb 0x3cc07283e307b2 0x1bac331869481ef) (w 0x3de07b80e501f7 0xf6407b80f50209 0x72a07ac0f31606 0x3cc07a83d90432)) (q (w 0xf641e540f39606 0x72c39640f59606 0x51c02940f78186 0x30c58180f70e5a) (w 0x14e07486eb01ca 0x12ec0c2808b1109 0x3bc37586fd0982 0x3d433e8b0307b2))))) (q (q (q (q (w 0x3a407980530d2a 0x3ce03d86aa81cb 0x3940a380b90395 0x2c0c07480530d2a) (w 0x2e60f2822080a7 0x39640a85d90a99 0x3a630980d50c3d 0x283a029c02f00a5)) (q (w 0x3d600b80b38166 0x23407a82810c61 0x3d637580170856 0x874258836b1665) (w 0x30c029865481ef 0xe3453081f881fb 0x12c4599836106ba 0x79449240398072))) (q (q (w 0x20a07ac05301ea 0x223a082cbc500a6 0x3d4082403b8076 0x5540618b5e81eb) (w 0x3d602980f50046 0x119405f806b047d 0x10ac04680890c62 0x1ae07a80170d7e)) (q (w 0x30c04d852900b5 0x10ac014803d00d6 0x1194044863e820b 0xf40a282df0a52) (w 0xa40618105011a 0x1ae03580f50856 0xc625880311665 0x16e061809b00b5)))) (q (q (q (w 0x16c082c08d0111 0x10ac06184650c7e 0xea02dc6d90dee 0x2b201dc0170136) (w 0x426098831b000e 0x42413d86630d35 0x30c019410b802e 0x42e0e8810a8067)) (q (w 0x258207bc25f01ed 0x5c01980f70cc6 0x15e412f857b077e 0x16c01d80530216) (w 0xce07a842b00d6 0xee28583a10359 0x104c081853f080e 0x83414b89488207))) (q (q (w 0x1aa412f81030c62 0x40e0a282df0136 0x97c4b2803b0355 0x10ac04681030077) (w 0x29c2046c5790af6 0x840c2819d0362 0xcc04680bd011e 0x3d4035805b0136)) (q (w 0x116c01e402180a6 0xec01080fa8067 0x1aac38086eb01ea 0x26c0e5809b0042) (w 0xee0a488248043 0xa1c02dc11b0029 0x1cb433886450d2e 0x23612c87d280d7)))))) (q (q (q (q (q (w 0x1aa05ec72d0d41 0x1d845e280bd011a 0x79a035c0210082 0x23601080410ec2) (w 0x89c12081c30309 0x261436c8689040e 0x10407b8684817b 0x5207bc579077e)) (q (w 0x132c23287030c9e 0xbd401d8035030a 0x3dc13c80411006 0x3d40298bc5017a) (w 0x261403580410ec2 0x18200ac08d0042 0x31441040358ec2 0xd406a866b008a))) (q (q (w 0x844c280410ec2 0x2a45374035802a 0x1d40cb82ff0056 0xae15680b70222) (w 0x130c13d86250d02 0x19dc341827f08ca 0x35c5e280f50856 0x840358015006a)) (q (w 0xf4c1ff88d2802b 0x54020876102a6 0x560108053178a 0x19ca01ac07b0d6d) (w 0x54035802100f6 0x1ab402d808e808b 0x9e403d82590c8e 0x1d8407a8035008a)))) (q (q (q (w 0x5403580210082 0xf4c20188d2802b 0x31c01d4035818a 0x19f406288ee8077) (w 0x89c0c240458082 0x1b0c12d86f90996 0x1043b0803d01e6 0x1aac4ce802480b7)) (q (w 0x11402d8807003e 0x19f412c8035007a 0x3d402980150e02 0x5601080410ec2) (w 0x1ec0e5402582aa 0x257c37e403582ee 0x11626584bd030a 0x72c022803b0df1))) (q (q (w 0x31401a803d028e 0x50c012870104b2 0x840208761002a 0x7c0e5403581ea) (w 0x9401a8033100e 0x840208761002a 0x19543094015805e 0x1e0200fc01500a6)) (q (w 0xddc09f80ff1042 0x1cb430481050c0e 0x187c294860f003e 0x5423286030c26) (w 0x101c206890e8043 0x184c1d28609021a 0x93c1248a25002a 0x965e28029017e))))) (q (q (q (q (w 0x180c29f84230195 0x18245998b07105a 0xefc30d80390962 0x183c02983a5004a) (w 0x182c309861f0a52 0x965e28029002a 0x2fc12782690491 0x186a019c015178a)) (q (w 0x9401983bf0062 0x184c30f852900a6 0x2f1401480150c16 0x185405a842b0042) (w 0x8601780150c16 0x26c30387510c25 0x84012c07b0c12 0xacc0074031802a))) (q (q (w 0x51c33f825115c2 0x14a4017807b0062 0x5401086130c3e 0x9ec0708616801f) (w 0x185400f829f0986 0x186430f8613005e 0x54007824b0c16 0x13145dd803c803f)) (q (w 0x1864309861f0a52 0x2a1a010c015001e 0x182c309861f0a52 0xc600a800f1776) (w 0x35c396802b0c11 0x183c23286030212 0xbc05a8615003e 0x9ec01086110c16)))) (q (q (q (w 0x130c30b84bb0c36 0x5400786190062 0x2f1407c879c8043 0x9ec30b8021017e) (w 0x3c30c80310986 0x235a00fc01f002a 0x3c00f80e900f6 0x9400f4021802a)) (q (w 0x257c30d4025802a 0x186401084bb04f6 0x51c00f8015001e 0x2cc0f9400f804a) (w 0x10a409286eb08ca 0x10400780510db6 0x10200ac52f002e 0x5405f801701da))) (q (q (w 0x56110800f0a5e 0x119409280890c61 0x3c01786eb0856 0x7e35f80170082) (w 0x5bc00f80bf1681 0x54020800f002e 0x86055800e803f 0x7643384025802a)) (q (w 0x9340e6840d00c6 0x11943128677056a 0xbc00785370cfa 0x7c0618015004a) (w 0xed449e854a804b 0x223c07f80e5102a 0x3c090807f036a 0x9400f8015005e))))))) (q (q (q (q (q (q (w 0x147c2c7853a802b 0x28c5cb401f801e 0x30c00f40258636 0xbc0078267002e) (w 0x5340ef80e6803f 0x2d5c59780ad076a 0x1a2c15e8253041e 0x48410980150ce2)) (q (w 0x30c396800f006e 0x7c4a7842b002e 0x54a00fc053002e 0x25844d4802b88fa) (w 0x5c061872d0d2a 0xbc0298015003e 0xdc40508b9a803f 0x99c1058025144a))) (q (q (w 0x96215800f024a 0x6c416782170f05 0x99c37784cb030a 0x14c4a78125126e) (w 0x940b8842b001e 0x96017801f002a 0xc609a808b0039 0x9601280fd0081)) (q (w 0x3c02989890369 0x15ec0108bc50082 0x154012801f002a 0x3c138853c802b) (w 0x560178015003f 0x10342098a190c05 0x14c00a800f02a6 0x7c00a809d0c2a)))) (q (q (q (w 0x13c01e400f805e 0x3c00c826d032a 0x5603380dd0172 0x52c00fc0730889) (w 0x3c0ca80f108e2 0x5c12e8b188043 0x1f9c00f4025801e 0xce0078019032a)) (q (w 0x1f8400b86930ca9 0xd9c18d8445017e 0x1f9c019814b075e 0xd60078019032a) (w 0x1a4c01bc5b90ce1 0xf8401540398082 0x103433483808057 0x6c1f0808b02a6))) (q (q (w 0x3c00c80390362 0xee21580350082 0x1fac4468027123d 0xf8406786d90036) (w 0x10400780190f3e 0x43c5568406804f 0x1161088b9b01fe 0xfcc550817d010d)) (q (w 0x1e643f58a770f5a 0xaac04180bf008a 0x52c48d8039004e 0x15e400780190076) (w 0x1041d28677003a 0x11600a842b006a 0x1034499826b13cd 0xaac09f815301fe))))) (q (q (q (q (w 0x33c027c00f0032 0x246c0208027008a 0x3c00c803b0296 0x9e21580350072) (w 0x26c41f084bb0e29 0x9c06d804f008b 0xd4020803b0072 0x3a013c42b002a)) (q (w 0xd60ca87e7003e 0x13841ba81a90ad1 0x52c3ba8c2f0077 0x3c00c8195006a) (w 0x13c00f8044809f 0x640ca87e7015e 0x17c18d401f801e 0xd40a583af05ea))) (q (q (w 0x3c00c801f015e 0x1d443cf401f8af6 0xac3444035815e 0xac2dc80ae8057) (w 0x9c00f80af006a 0x1892015c0150856 0x19dc1d28b07012e 0xd442b80af0b72)) (q (w 0x9c00f802b0296 0x2d62015c0150856 0x3340a0850f0002 0xf6c34286550192) (w 0x2bc13c81c10c86 0x3c00c80350b72 0x7c057834f0af2 0xac00a842b004e)))) (q (q (q (w 0x12ec01d86fc8003 0x52c37d8775185e 0x3c00c81950066 0x1a5401a8654803f) (w 0x33c00780190116 0x4fa013c6eb0cfa 0x33c36180970fda 0x1bf442b86eb0cfa)) (q (w 0x9c0a586fb0976 0x10ac00a8001003e 0x5c0f587ae8003 0x6544bf8b95017e) (w 0x3a00fc00f04da 0xae1ec802788be 0x1040158031006d 0x3c00c8001003e))) (q (q (w 0x7c00e80268057 0xce4d78a188063 0x7c02087510061 0xd63a8867c8063) (w 0x6400080310055 0x3bc13f402b801e 0x22340724031803a 0x33c07782bd006f)) (q (w 0x7c020802b0062 0x3c00c80150002 0xac01880cf03d6 0x54000801f0082) (w 0x9fa018c00f0032 0x3ba01dc0410ea2 0xc401d847f0692 0x7c020802b0296)))))) (q (q (q (q (q (w 0x5400780190002 0x9b404f843c8003 0xf7c02b401f801e 0x114c007801900ba) (w 0x12aa015c0011516 0x13f4192844902fe 0xe94086820516b2 0x2ebc21580210286)) (q (w 0x15e400780190056 0x2a2c01180150af6 0x162018c001050a 0x640c6828d173e) (w 0x124c141403b801e 0x2ebc086820516b2 0x8448d81430076 0x52c26284bb14aa))) (q (q (w 0x3c00c80311646 0x114c01180150af2 0x8600082851516 0xc623f804300f9) (w 0x1bf201dc00f000a 0x295425f803b0062 0xa14545800f0032 0x112433280328063)) (q (w 0x50c1d2820509fa 0xac5d78031003e 0x15ec2bc800f0032 0xa142298023002a) (w 0x1a200fc0210002 0x12ec52a80a508fe 0x8400f8b23098a 0x2a2c00a800f0032)))) (q (q (q (w 0x49c08340018002 0xe34146839d14b2 0x3c00c807103ea 0x7e0128040802b) (w 0x1532010c445001d 0x2794139807d03c6 0x10344d04023801e 0x7c3bd8325135a)) (q (w 0x40b8842b059e 0x12aa012c00f0032 0x2c00882db0012 0x75a005c2cf0042) (w 0xf844d8870f097a 0x1a1425e82308023 0x4432a8467019e 0x7c033803903da))) (q (q (w 0x10ac012800b059e 0x3c00c800102e2 0xf642dc801c8023 0x2c167801f004e) (w 0x6400081710856 0x7b403c8011001e 0x3aa008c001004a 0xfc5008443005a)) (q (w 0x279c45582ab03fe 0x2b1c04c836506ba 0x9400580110362 0x5c400780190856) (w 0x243c4e4400b8002 0x760f682768023 0x101c05f840d0021 0x43400780118caa))))) (q (q (q (q (w 0xf841e5870e803f 0xe9434c801f07b2 0x92c06c401f802e 0x42010c0010016) (w 0xe94125800f07c2 0x25c0c34011821a 0x4438a89b3090a 0x130c4b086cd074a)) (q (w 0x92c000801f0042 0x852008c0170016 0x400b801100de 0x92c00e40118016) (w 0x7e49b803c803b 0x6e2eb81af0035 0x240c56c80091155 0x3441ec83e10036))) (q (q (w 0x2fc32a800f1632 0x7400f80df1632 0x3c00c81ed0496 0x24037803c8013) (w 0x92c00081ed0022 0x130c38a40098016 0x130c34140118e1e 0x1cb400dc467019e)) (q (w 0x2c010804112c2 0x4200ec0090002 0x741ec83e1006e 0x84005801b00de) (w 0x195400480410002 0x2402080210036 0x92c048800b0002 0x2600081ed0016)))) (q (q (q (w 0xe34026800d0375 0x52005c00f14b2 0x14006c9730046 0xa1426484bd14aa) (w 0x5c4010809314ae 0xa22002c0090002 0x1458580210986 0x1bf2002c0090002)) (q (w 0x1bc4a584bd001a 0x1b0c37c8a8b0042 0x40b88009000a 0x16cc0204001805e) (w 0x16000809b0cfa 0x19c4002816b0c49 0x16000809b001e 0x14067816b1781))) (q (q (w 0x404d8041001e 0x1403d8000800b 0x51c080828a800b 0x60178001000a) (w 0x122002c095001d 0x62000c00f0002 0x1a02004c00f012a 0x364698685097a)) (q (w 0x19c4312841303b1 0x5c29b857b0cfa 0x19c43ee86268023 0x1e4200dc0170d2a) (w 0x5c46986250f3e 0x784319401d8656 0x95a00ec01d0f42 0x6e00d801d0bb6)))))))) (q (q (q (q (w 0x4007899f01c5 0x6c007401d8656 0x4401e832b002e 0x46000808f003a) (w 0x4401488d30ee5 0x4621580170656 0x3e400381290259 0x10ac007800101c6)) (q (w 0x8b4206824c800f 0x215c02380128037 0x1dc16789731236 0x6a009c0010292) (w 0x1a5400b86a10002 0x109c1b4401b8022 0x12044548475064a 0x103411c82fb070a))) (q (q (w 0x41268129012e 0x4109800f0032 0x4a40a78116803b 0x7e000824d056a) (w 0x10ac008801b003a 0x2a241ff822c8037 0x19c4350869311a6 0x3200ec0170d2a)) (q (w 0x9540ec82f90962 0xad4094840d0472 0x440868001049a 0x1c00e801b002e) (w 0x1c00b801d006a 0x95c1fb8032800f 0x1c0008213001e 0x4c00540078022)))) (q (q (q (w 0x51c2158019003e 0x2a2c05882850102 0x2a006c007001e 0x2e0078019002a) (w 0x14a40ad84410079 0xa241f8852900da 0x10ac00b800d0016 0x3041428081028e)) (q (w 0x1c0078a8b0162 0x122c0fa80d28017 0xfbc001854b0e8e 0x95c090827307ee) (w 0x34000800f0156 0x1c54582850016 0xe215800f0032 0x29c08a8129029d))) (q (q (w 0x3c00c80050002 0x294c02540058006 0xef408f895306e6 0x127424f80bb00ca) (w 0x5cc164825514d6 0xac4094899b0472 0x40538115119a 0x9bc0b5809b0032)) (q (w 0x84c2158009001e 0xe00180050002 0xaac09480851401 0x1780030002) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h31 h45 h79 h84 h86 h90 h95 h107 h109 h119 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1235,(R u45 Z2286 45),Z3916⟩,⟨Z388,(R (R Z1471 u31 31) u157 157),Z2679,Z4044⟩,⟨(R u15 Z621 15),(R Z1794 u107 107),Z2958,Z4139⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,(R u63 Z3270 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1319 82) 90),(R u126 Z2371 126),Z3941⟩,⟨(R u65 Z443 65),(R (R Z1525 u26 26) u62 62),Z2736,Z4063⟩,⟨Z702,(R u98 Z1841 98),(R u90 Z3007 90),Z702⟩,⟨(R (R Z967 u81 81) u84 84),Z2064,Z3489,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u155 155),(R u111 Z2470 111),Z3981⟩,⟨(R u15 Z518 15),Z1643,(R u63 Z2815 63),Z4085⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z1936 98),(R Z3096 u188 188),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1129,(R u98 Z2160 98),Z3644,Z1129⟩⟩,⟨⟨(R u15 Z318 15),(R Z1418 u26 26),Z2594,(R Z4023 u107 107)⟩,⟨(R Z590 u140 140),(R u34 Z1714 34),Z2898,Z4108⟩,⟨Z793,(R u111 Z1993 111),(R u126 Z3221 126),Z793⟩,⟨Z1184,Z2229,Z3868,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1260 u26 26),(R (R (R u45 Z2300 45) u47 47) u173 173),Z3924⟩,⟨Z398,Z1490,(R (R Z2695 u84 84) u114 114),Z4048⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),Z4153⟩,⟨Z917,Z2045,(R u63 Z3274 63),Z917⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1328 82) 90),(R u127 (R u111 Z2416 111) 127),Z3946⟩,⟨(R u65 Z450 65),(R u90 Z1532 90),(R (R Z2750 u119 119) u125 125),(R Z4068 u107 107)⟩,⟨Z710,(R u45 Z1866 45),(R u63 Z3024 63),Z710⟩,⟨Z1025,Z2100,Z3498,Z1025⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),Z2488,Z3989⟩,⟨(R u15 Z525 15),(R (R Z1654 u95 95) u128 128),(R u63 Z2823 63),Z4092⟩,⟨(R u15 Z778 15),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),(R u15 Z778 15)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2174,Z3765,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z329,Z1426,Z2624,Z4029⟩,⟨Z600,(R u98 Z1731 98),(R (R Z2907 u119 119) u128 128),Z4112⟩,⟨Z814,(R Z2007 u119 119),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z814⟩,⟨Z1192,Z2242,Z3901,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1267 90),(R u45 Z2331 45),Z3928⟩,⟨Z403,(R (R Z1497 u95 95) u125 125),Z2700,Z4053⟩,⟨Z652,(R u98 Z1827 98),(R u126 Z2992 126),Z4158⟩,⟨Z941,Z2052,Z3321,Z941⟩⟩,⟨⟨Z185,(R u90 (R u82 Z1334 82) 90),(R (R Z2458 u47 47) u176 176),(R Z3950 u107 107)⟩,⟨(R u90 Z488 90),(R u126 (R u90 Z1539 90) 126),(R u126 Z2781 126),Z4074⟩,⟨Z717,Z1881,(R u63 Z3031 63),Z717⟩,⟨Z1064,(R u34 Z2122 34),Z3613,Z1064⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1399,Z2525,Z4011⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z2859,Z4096⟩,⟨(R u15 Z782 15),Z1961,(R Z3123 u128 128),(R u15 Z782 15)⟩,⟨Z1158,(R (R Z2192 u47 47) u171 171),Z3794,Z1158⟩⟩,⟨⟨Z336,(R u90 Z1433 90),(R (R Z2642 u119 119) u123 123),Z4034⟩,⟨Z611,(R u98 Z1739 98),Z2912,(R Z4119 u107 107)⟩,⟨Z819,Z2019,(R u63 Z3232 63),Z819⟩,⟨Z1216,Z2266,Z3905,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1274,(R u126 Z2367 126),Z3935⟩,⟨(R u1 Z424 1),Z1502,(R Z2724 u181 181),Z4059⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1837 98),(R u126 (R u90 Z2998 90) 126),Z4163⟩,⟨Z963,Z2056,Z3412,Z963⟩⟩,⟨⟨(R u1 Z206 1),Z1344,(R u111 Z2463 111),Z3956⟩,⟨Z498,(R (R Z1628 u31 31) u160 160),(R (R Z2802 u86 86) u114 114),Z4079⟩,⟨Z722,Z1905,Z3071,Z722⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2151 98),Z3637,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1404,(R u34 (R u18 Z2551 18) 34),Z4019⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 (R u65 Z1689 65) 98),(R Z2881 u184 184),Z4100⟩,⟨(R u15 Z786 15),(R (R Z1983 u47 47) u167 167),(R u63 (R u45 Z3138 45) 63),(R u15 Z786 15)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2223,Z3847,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z352 u79 79),Z1447,Z2647,Z4038⟩,⟨Z615,Z1769,(R Z2934 u185 185),Z4135⟩,⟨Z823,Z2028,(R u63 Z3238 63),Z823⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z2270 u107 107),Z3912,(R (R Z1229 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1247,(R u45 Z2295 45),Z3918⟩,⟨Z391,(R (R Z1473 u31 31) u157 157),Z2681,Z4045⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1796 u107 107),(R (R Z2959 u123 123) u125 125),Z4141⟩,⟨(R u18 (R u1 Z838 1) 18),Z2041,(R u63 Z3271 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 (R u82 Z1322 82) 90),(R u126 Z2374 126),Z3943⟩,⟨(R u65 Z446 65),(R u90 Z1527 90),Z2745,Z4065⟩,⟨Z704,Z1850,(R u126 (R u90 Z3010 90) 126),Z704⟩,⟨(R u18 Z972 18),(R u45 Z2065 45),Z3493,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u155 155),Z2474,Z3983⟩,⟨(R u15 Z519 15),Z1644,(R u63 Z2817 63),Z4086⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1937 98),Z3111,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1136,(R u98 Z2161 98),Z3670,Z1136⟩⟩,⟨⟨Z319,(R u90 Z1421 90),(R Z2615 u179 179),Z4025⟩,⟨Z592,(R u34 Z1715 34),Z2901,Z4109⟩,⟨Z795,(R u111 Z1995 111),(R u126 Z3222 126),Z795⟩,⟨Z1187,Z2230,Z3895,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z1262 90),(R (R (R u45 Z2302 45) u47 47) u173 173),Z3925⟩,⟨Z399,(R Z1494 u95 95),(R (R Z2696 u84 84) u114 114),Z4050⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1810 34),Z2965,Z4154⟩,⟨Z922,Z2046,Z3317,Z922⟩⟩,⟨⟨Z139,(R u90 (R u82 Z1329 82) 90),(R u111 (R (R (R Z2430 u79 79) u107 107) u109 109) 111),Z3947⟩,⟨(R u65 Z452 65),(R u126 (R u90 Z1533 90) 126),(R (R Z2752 u119 119) u125 125),Z4070⟩,⟨Z711,(R u45 Z1867 45),(R u63 Z3025 63),Z711⟩,⟨Z1037,(R (R Z2112 u107 107) u109 109),Z3553,Z1037⟩⟩,⟨⟨Z244,(R (R Z1392 u95 95) u123 123),Z2499,Z3993⟩,⟨(R u15 Z529 15),(R (R Z1655 u95 95) u128 128),(R u63 Z2824 63),Z4093⟩,⟨(R u15 Z779 15),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),(R u15 Z779 15)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2180,Z3767,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z330,Z1427,Z2630,Z4030⟩,⟨Z606,(R u98 Z1732 98),(R (R Z2909 u119 119) u128 128),(R Z4115 u107 107)⟩,⟨Z815,Z2011,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z815⟩,⟨Z1199,Z2261,Z3902,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1268 90),(R u45 Z2333 45),(R Z3929 u107 107)⟩,⟨Z404,(R Z1498 u125 125),Z2716,(R Z4054 u107 107)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1828 98),Z2994,Z4159⟩,⟨Z960,Z2053,Z3327,Z960⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 Z1337 90),(R (R Z2459 u47 47) u176 176),Z3952⟩,⟨Z489,(R u126 Z1542 126),Z2782,Z4075⟩,⟨Z718,Z1894,(R u63 Z3035 63),Z718⟩,⟨Z1065,(R u34 Z2137 34),Z3632,Z1065⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1400,(R (R Z2537 u81 81) u114 114),Z4013⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),Z2866,Z4097⟩,⟨(R u15 Z783 15),Z1974,(R u63 Z3135 63),(R u15 Z783 15)⟩,⟨Z1161,(R (R Z2193 u47 47) u171 171),Z3817,Z1161⟩⟩,⟨⟨Z342,(R u90 Z1436 90),(R Z2643 u119 119),Z4035⟩,⟨Z612,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2919,(R Z4120 u107 107)⟩,⟨Z820,Z2020,(R u63 Z3233 63),Z820⟩,⟨Z1217,Z2267,Z3906,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1277,Z2368,Z3936⟩,⟨(R u65 Z434 65),Z1503,(R Z2726 u181 181),Z4060⟩,⟨Z671,(R u98 Z1838 98),(R u90 Z3001 90),Z4165⟩,⟨(R (R Z964 u81 81) u84 84),Z2057,Z3417,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z207 1),Z1356,(R u111 Z2465 111),Z3957⟩,⟨(R u90 Z501 90),(R (R Z1629 u31 31) u160 160),(R u63 Z2808 63),Z4080⟩,⟨Z723,(R u34 Z1910 34),(R Z3092 u188 188),Z723⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2152 98),Z3639,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z310,Z1411,(R u34 (R u18 Z2557 18) 34),Z4020⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 (R u65 Z1692 65) 98),(R Z2883 u184 184),(R Z4103 u107 107)⟩,⟨(R u15 Z787 15),(R (R Z1984 u47 47) u167 167),(R u63 Z3139 63),(R u15 Z787 15)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2224,Z3848,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1464,Z2652,(R Z4039 u107 107)⟩,⟨Z616,Z1778,(R Z2935 u185 185),Z4136⟩,⟨(R Z825 u79 79),Z2029,(R u63 Z3241 63),(R Z825 u79 79)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z2271 u107 107),Z3913,(R (R Z1230 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1248,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3922⟩,⟨Z392,Z1478,Z2690,Z4046⟩,⟨Z624,(R Z1798 u107 107),(R (R Z2960 u123 123) u125 125),Z4147⟩,⟨(R u18 (R u1 Z840 1) 18),Z2043,(R u63 Z3272 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 (R u82 Z1323 82) 90),(R u126 Z2375 126),Z3944⟩,⟨(R u65 Z447 65),Z1529,(R (R Z2747 u119 119) u125 125),Z4066⟩,⟨Z705,Z1852,(R u63 Z3019 63),Z705⟩,⟨(R u18 Z985 18),(R u45 Z2076 45),Z3495,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1381,Z2476,Z3985⟩,⟨Z522,Z1646,(R u63 Z2820 63),Z4087⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1942 98),Z3113,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1139,(R u98 Z2163 98),Z3691,Z1139⟩⟩,⟨⟨(R u15 Z320 15),(R u90 Z1423 90),(R Z2616 u179 179),Z4026⟩,⟨Z597,(R u34 (R Z1729 u2 2) 34),Z2904,Z4110⟩,⟨Z796,(R u111 Z1999 111),(R u126 Z3223 126),Z796⟩,⟨Z1190,Z2231,Z3896,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1264 90),Z2329,Z3926⟩,⟨Z401,(R (R Z1495 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z4051⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1815 34),(R (R Z2990 u26 26) u62 62),Z4155⟩,⟨Z934,Z2047,Z3318,Z934⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1331 82) 90),Z2435,Z3948⟩,⟨(R (R Z484 u2 2) u26 26),(R u126 Z1536 126),Z2753,Z4071⟩,⟨Z713,(R u45 Z1872 45),(R u63 Z3029 63),Z713⟩,⟨Z1038,(R (R Z2116 u107 107) u109 109),Z3582,Z1038⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),Z2511,(R Z3995 u107 107)⟩,⟨(R u15 Z530 15),(R (R Z1656 u95 95) u128 128),(R u63 Z2826 63),Z4094⟩,⟨(R u15 Z780 15),(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),(R u15 Z780 15)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2186,Z3773,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z332,Z1430,Z2636,Z4031⟩,⟨Z607,(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),(R Z4116 u107 107)⟩,⟨Z816,Z2013,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z816⟩,⟨Z1200,Z2262,Z3903,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 Z1271 90),Z2342,Z3931⟩,⟨Z405,(R (R Z1499 u95 95) u125 125),(R Z2721 u181 181),Z4056⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1829 98),(R u90 Z2995 90),Z4160⟩,⟨Z961,Z2054,Z3328,Z961⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1341,(R (R Z2460 u47 47) u176 176),Z3953⟩,⟨(R u90 Z491 90),(R u126 (R u90 Z1545 90) 126),(R u126 Z2787 126),Z4076⟩,⟨Z719,(R Z1900 u109 109),(R u63 Z3036 63),Z719⟩,⟨Z1069,(R u98 Z2145 98),Z3633,Z1069⟩⟩,⟨⟨Z300,Z1401,(R (R Z2538 u81 81) u114 114),Z4017⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),Z2869,Z4098⟩,⟨(R u15 Z784 15),(R (R Z1979 u47 47) u167 167),(R u63 (R u45 Z3136 45) 63),(R u15 Z784 15)⟩,⟨Z1167,(R (R Z2195 u47 47) u171 171),Z3820,Z1167⟩⟩,⟨⟨Z345,Z1439,(R (R Z2645 u119 119) u123 123),Z4036⟩,⟨Z613,Z1746,Z2922,(R Z4121 u107 107)⟩,⟨Z821,Z2021,(R u63 Z3234 63),Z821⟩,⟨Z1218,Z2268,(R Z3907 u107 107),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1280,(R u126 Z2369 126),Z3937⟩,⟨(R u65 Z437 65),Z1508,Z2732,Z4061⟩,⟨Z700,(R u98 Z1839 98),(R u126 Z3003 126),Z700⟩,⟨(R (R Z965 u81 81) u84 84),Z2059,Z3418,(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1363 u31 31) u155 155),(R u111 Z2466 111),Z3958⟩,⟨(R Z507 u66 66),(R (R Z1630 u31 31) u160 160),(R u63 Z2811 63),(R Z4081 u107 107)⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u34 Z1911 34),(R Z3093 u188 188),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨(R Z1075 u81 81),(R u98 Z2154 98),Z3641,(R Z1075 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),Z1412,(R u34 (R u18 Z2560 18) 34),Z4021⟩,⟨Z565,(R u98 (R u65 Z1694 65) 98),(R Z2884 u184 184),Z4105⟩,⟨Z791,(R u111 Z1986 111),(R u63 (R u45 Z3140 45) 63),Z791⟩,⟨(R (R Z1181 u95 95) u119 119),Z2226,Z3854,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z380,(R (R Z1469 u31 31) u157 157),Z2670,Z4041⟩,⟨Z617,Z1779,(R Z2938 u185 185),Z4137⟩,⟨(R Z827 u79 79),Z2031,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R Z827 u79 79)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2273 u107 107),Z3914,(R (R Z1231 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1259 u26 26),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3923⟩,⟨Z395,Z1479,(R Z2694 u114 114),Z4047⟩,⟨(R u45 Z628 45),Z1799,(R (R Z2961 u123 123) u125 125),Z4149⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2044,(R u63 Z3273 63),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1325 82) 90),(R Z2377 u109 109),Z3945⟩,⟨(R u65 Z449 65),(R u126 Z1530 126),(R (R Z2748 u119 119) u125 125),Z4067⟩,⟨Z706,(R u45 Z1854 45),(R u63 Z3023 63),Z706⟩,⟨Z1023,(R u45 Z2077 45),Z3496,Z1023⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),(R Z2487 u128 128),Z3987⟩,⟨(R u15 Z524 15),Z1649,(R u63 Z2821 63),Z4091⟩,⟨Z777,(R u98 Z1943 98),Z3117,Z777⟩,⟨Z1145,Z2166,Z3756,Z1145⟩⟩,⟨⟨Z323,(R u90 Z1424 90),Z2623,Z4028⟩,⟨Z598,(R u98 Z1730 98),(R (R Z2906 u119 119) u128 128),Z4111⟩,⟨Z797,(R u111 Z2002 111),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z797⟩,⟨Z1191,Z2233,Z3900,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1265 90),(R u45 Z2330 45),Z3927⟩,⟨Z402,(R (R Z1496 u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z4052⟩,⟨Z650,(R u98 Z1826 98),(R (R Z2991 u26 26) u62 62),Z4156⟩,⟨Z935,Z2051,Z3319,Z935⟩⟩,⟨⟨Z176,(R u90 (R u82 Z1332 82) 90),(R (R Z2456 u47 47) u176 176),Z3949⟩,⟨Z486,(R u90 Z1538 90),(R Z2779 u62 62),Z4073⟩,⟨Z715,Z1875,(R u63 Z3030 63),Z715⟩,⟨Z1063,Z2117,Z3602,Z1063⟩⟩,⟨⟨Z288,Z1394,Z2513,Z4005⟩,⟨(R u15 Z531 15),(R (R Z1657 u95 95) u128 128),Z2829,Z4095⟩,⟨(R u15 Z781 15),Z1958,(R (R Z3122 u123 123) u128 128),(R u15 Z781 15)⟩,⟨Z1156,(R (R Z2191 u47 47) u171 171),Z3793,Z1156⟩⟩,⟨⟨Z333,(R u90 Z1432 90),(R (R Z2641 u119 119) u123 123),Z4032⟩,⟨Z610,(R u98 Z1736 98),(R Z2911 u128 128),(R Z4118 u107 107)⟩,⟨Z817,Z2016,(R (R u126 Z3229 126) u128 128),Z817⟩,⟨Z1202,Z2265,Z3904,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1273,Z2344,Z3934⟩,⟨(R u1 Z414 1),Z1500,(R Z2722 u181 181),Z4057⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1836 98),(R u126 Z2997 126),Z4162⟩,⟨Z962,Z2055,Z3385,Z962⟩⟩,⟨⟨Z194,Z1343,(R u111 Z2462 111),Z3955⟩,⟨(R u90 Z497 90),Z1606,(R u126 Z2793 126),Z4077⟩,⟨Z720,(R Z1903 u109 109),(R u63 Z3037 63),Z720⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2148 98),Z3635,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1403,(R (R Z2539 u81 81) u114 114),Z4018⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 (R u1 Z1669 1) 34),(R Z2880 u184 184),Z4099⟩,⟨(R u15 Z785 15),(R (R Z1982 u47 47) u167 167),(R u63 Z3137 63),(R u15 Z785 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u171 171),Z3823,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z348 u79 79),(R Z1445 u84 84),(R (R Z2646 u119 119) u123 123),Z4037⟩,⟨Z614,Z1763,(R Z2933 u185 185),(R Z4122 u107 107)⟩,⟨Z822,Z2025,(R u63 Z3237 63),Z822⟩,⟨Z1228,Z2269,Z3909,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1316 82) 90),Z2370,Z3938⟩,⟨(R u65 Z441 65),Z1514,Z2733,Z4062⟩,⟨Z701,(R u98 Z1840 98),(R u126 (R u90 Z3004 90) 126),Z701⟩,⟨(R (R Z966 u81 81) u84 84),Z2063,Z3488,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u155 155),(R u111 Z2468 111),Z3959⟩,⟨Z512,(R (R Z1631 u31 31) u160 160),(R u63 Z2814 63),(R Z4082 u107 107)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1932 98),(R Z3094 u188 188),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3642,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1413,(R u34 (R u18 Z2561 18) 34),Z4022⟩,⟨(R Z588 u140 140),(R u98 (R u65 Z1695 65) 98),Z2897,Z4106⟩,⟨Z792,(R u111 Z1989 111),(R u126 Z3220 126),Z792⟩,⟨Z1182,Z2228,Z3866,Z1182⟩⟩,⟨⟨Z382,(R (R Z1470 u31 31) u157 157),Z2678,Z4042⟩,⟨Z618,Z1791,Z2946,Z4138⟩,⟨(R Z828 u79 79),Z2033,(R u63 Z3269 63),(R Z828 u79 79)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u45 Z2283 45),Z3915,(R (R Z1234 u84 84) u86 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
