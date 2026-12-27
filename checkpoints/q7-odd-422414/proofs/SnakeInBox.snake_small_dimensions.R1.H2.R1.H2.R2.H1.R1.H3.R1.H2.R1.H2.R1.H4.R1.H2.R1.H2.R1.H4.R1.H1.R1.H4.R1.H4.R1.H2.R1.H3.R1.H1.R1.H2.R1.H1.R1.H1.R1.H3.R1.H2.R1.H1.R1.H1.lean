import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10200834072) (lf 90119) (lf 90119)) (lf 1417261) (lf 100948774286038799349235726) (lf 134706483716275)) (node (node (lf 7674566190327676371080) (lf 113261375242286) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 16443482325) (lf 3162371)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 121510733389981) (lf 3359031)) (node (lf 417827) (lf 13893181639) (lf 127558852821158) (lf 3359079))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 53331750395921) (lf 112434676557187076642734132)) (node (node (lf 14295441557) (lf 12214640694) (lf 14295441557) (lf 14295441557)) (lf 12685058227) (lf 12691900403601361141784) (lf 3178765)) (node (node (lf 8117414157133615890572) (lf 16242221170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 102816283967642) (lf 6376087631) (lf 3408193)) (node (lf 56628003266567) (lf 15638012103) (lf 9150666052578913616040) (lf 3482023))) (node (node (node (lf 43431850270727) (lf 95668115193886) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688294) (lf 132506252353681) (lf 1693419988130267192)) (node (node (lf 119307280490633) (lf 16107651130) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957927) (lf 12765570287955624935450) (lf 3490077)) (node (node (lf 18144022470681) (lf 136355683172466) (lf 18144022470681) (lf 18144022470681)) (lf 95509714816837451367415836) (lf 15101272225) (lf 3244363)) (node (lf 3825606697) (lf 129206509478091) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 95668115996815) (lf 12214255651) (lf 95668115996815) (lf 95668115996815)) (lf 132503030849681) (lf 1744981) (lf 1711436585662906428)) (node (node (lf 50029859659787) (lf 13825253454) (lf 50029859659787) (lf 50029859659787)) (lf 8120639541) (lf 68725718605901) (lf 3309863)) (node (lf 6509830169) (lf 581699) (lf 958565) (lf 3359067)) (node (lf 58827026571307) (lf 7315496973) (lf 8855504637150434525356) (lf 100065222246416)))) (node (node (node (node (lf 1543626759) (lf 10201096216) (lf 1543626759) (lf 1543626759)) (lf 7315234859) (lf 114912858300615) (lf 134156727763122)) (node (node (lf 7674638256168252833928) (lf 15369355310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16308953267) (lf 1769682) (lf 3227907)) (node (node (lf 121506840682651) (lf 128657893703776) (lf 121506840682651) (lf 121506840682651)) (lf 1414163272303001626) (lf 139103322218653) (lf 3506487)) (node (lf 1482921) (lf 126457663258823) (lf 66527500755017) (lf 3539303))) (node (node (node (lf 9887797121270329483274) (lf 10469531676) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 132505178595533) (lf 139104664576213)) (node (node (lf 954862087519273109) (lf 16107618358) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443187381) (lf 15101272265) (lf 3178773)) (node (node (lf 18144022421519) (lf 16913309820) (lf 18144022421519) (lf 18144022421519)) (lf 4094124061) (lf 53332555800657) (lf 3522881)) (node (lf 100617059377319) (lf 14027399305) (lf 58830516477995) (lf 3539315))) (node (node (node (lf 25840603750411) (lf 113260301500446) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 63228026200147) (lf 16712114361)) (node (node (lf 828750302635262088) (lf 13825065027) (lf 828750302635262088) (lf 828750302635262088)) (lf 12349530278) (lf 120410684874907) (lf 3440927)) (node (lf 2214846489) (lf 139100906021037) (lf 63229100089443) (lf 3457359)) (node (lf 12416524455) (lf 128656686547147) (lf 13429720636300764741676) (lf 3359103))) (node (node (node (lf 113261375897743) (lf 14630469667) (lf 113261375897743) (lf 113261375897743)) (lf 1080961228892078224) (lf 6241853525) (lf 16980549821)) (node (node (lf 10404369013426366930954) (lf 16107814990) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 94300641405253634983526424) (lf 68725987057741) (lf 3326251)) (node (lf 123705863954589) (lf 598083) (lf 2007269) (lf 3539291)) (node (lf 58827026554891) (lf 13758980237) (lf 16175177905) (lf 119856431841296)))) (node (node (node (node (lf 4764917767) (lf 10201374744) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 114363102478534) (lf 66528306159701)) (node (node (lf 1466523) (lf 133052584837166) (lf 1466523) (lf 1466523)) (lf 4094074931) (lf 1777753) (lf 3326211)) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (lf 103916399648923) (lf 8265136760400524181660) (lf 3391803)) (node (lf 1876149) (lf 5973352521) (lf 136905372803303) (lf 3342697))) (node (node (node (lf 112711552868493) (lf 15369207836) (lf 112711552868493) (lf 112711552868493)) (lf 1360113478899417126) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 30238650327047) (lf 12482797626) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796967) (lf 14564270233) (lf 3375385)) (node (node (lf 10551960966121102950414) (lf 138553901154406) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 33539064438813) (lf 12986944728738600517664) (lf 3227973)) (node (lf 100067236446375) (lf 50033081294923) (lf 1630361895557480490) (lf 3252619))) (node (node (node (lf 43432789794823) (lf 15369224222) (lf 43432789794823) (lf 43432789794823)) (lf 3288719377) (lf 16309199059) (lf 1121530463204868280)) (node (node (lf 7969822190145161560200) (lf 15435874371) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 120960977551514) (lf 3178789)) (node (lf 6509830175) (lf 1135011022429913260) (lf 133606435250403) (lf 3244369)) (node (lf 11879653513) (lf 5436448843) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 82209907429036952849072140) (lf 15704342563) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878454323) (lf 6241820693) (lf 3129438)) (node (node (lf 12550643867) (lf 123159932829786) (lf 12550643867) (lf 12550643867)) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3457327)) (node (lf 88521223381137) (lf 1679561) (lf 56631493189671) (lf 3408225)) (node (lf 90068884532266470469812234) (lf 15906611405) (lf 1990771) (lf 126453501706256)))) (node (node (node (node (lf 109961364504713) (lf 16107372568) (lf 109961364504713) (lf 109961364504713)) (lf 11611234445) (lf 1712209) (lf 68727597867093)) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (lf 7852204085) (lf 66526963769417) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 15705350250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103366643826858) (lf 9298167940976408625308) (lf 3522875)) (node (lf 56628003282983) (lf 5973286921) (lf 136904835915945) (lf 3244397))) (node (node (node (lf 17043571204107) (lf 133051376877596) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510375) (lf 123709085556881) (lf 66528306077753)) (node (node (lf 48932092846101) (lf 12483076154) (lf 48932092846101) (lf 48932092846101)) (lf 1396146674501828646) (lf 9150593986187708924056) (lf 3244315)) (node (node (lf 87971601793166) (lf 138554169589866) (lf 87971601793166) (lf 87971601793166)) (lf 8389107765) (lf 15101305049) (lf 3162439)) (node (lf 1384489) (lf 58829174300683) (lf 129207851638955) (lf 3506553))) (node (node (node (lf 96217938927759) (lf 133051511095326) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 16309248211) (lf 68727329235005)) (node (node (lf 50029859676187) (lf 16643981379) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 53332555817037) (lf 3309861)) (node (lf 53328528777233) (lf 175925887434800) (lf 1876069) (lf 3293523)) (node (lf 15637749897) (lf 6241787981) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 97316511015049) (lf 16912449571) (lf 97316511015049) (lf 97316511015049)) (lf 11289920815357093109794) (lf 16443416787) (lf 2040049)) (node (node (lf 14698143899) (lf 128657491050586) (lf 14698143899) (lf 14698143899)) (lf 1116994424628641944) (lf 123709890977949) (lf 3162419)) (node (lf 1008894837821472912) (lf 1630279) (lf 1612345298024710182) (lf 3539297)) (node (lf 129205167055019) (lf 44535523139655) (lf 1666395641519816754) (lf 136349106503696))))) (node (node (node (node (node (lf 1161964990027087878) (lf 95667712540696) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 3288703019) (lf 12322848423588720623630) (lf 133605898215603)) (node (node (lf 7674638247921714299016) (lf 119858445107246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16308936883) (lf 14564352199) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 15033213024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064422427) (lf 139103053766813) (lf 3408183)) (node (lf 811043) (lf 127007486189767) (lf 127558852591782) (lf 3408231))) (node (node (node (lf 5033287691) (lf 95667980976156) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 53331750363153) (lf 139104933028083)) (node (node (lf 12147990677) (lf 15369420854) (lf 12147990677) (lf 12147990677)) (lf 16443154611) (lf 15101272277) (lf 3244303)) (node (node (lf 1302559) (lf 16643981413) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 6376087583) (lf 3440961)) (node (lf 56628540137479) (lf 13490512009) (lf 1925227) (lf 3359091))) (node (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 8855446076609906966728) (lf 1693419988130136120)) (node (node (lf 119309428007061) (lf 133053390143546) (lf 119309428007061) (lf 119309428007061)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3522845)) (node (node (lf 2214846493) (lf 138554706460786) (lf 2214846493) (lf 2214846493)) (lf 103916399665309) (lf 15101206689) (lf 3293515)) (node (lf 7046832169) (lf 129207314784459) (lf 1941613) (lf 3391869))) (node (node (node (lf 113260302041231) (lf 12482723875) (lf 113260302041231) (lf 113260302041231)) (lf 132503030833297) (lf 5973385299) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 15369617486) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 68725718605853) (lf 3162411)) (node (lf 6509830161) (lf 614467) (lf 1876195) (lf 3391835)) (node (lf 58827831877675) (lf 14027432139) (lf 9298226494919463764140) (lf 102264245534736)))) (node (node (node (node (lf 2617368583) (lf 113259898847256) (lf 2617368583) (lf 2617368583)) (lf 4094042157) (lf 114912858300559) (lf 133605831098546)) (node (node (lf 1269909) (lf 126455514972206) (lf 1269909) (lf 1269909)) (lf 16308986035) (lf 14497235142) (lf 3260675)) (node (node (lf 103914386186389) (lf 16107962464) (lf 103914386186389) (lf 103914386186389)) (lf 1414163272302936090) (lf 139103053717661) (lf 3522871)) (node (lf 1876137) (lf 5436416071) (lf 66527500754985) (lf 3178857))) (node (node (node (lf 9887797121271134789642) (lf 113260167282716) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189349391) (lf 114912858316945) (lf 139104664576181)) (node (node (lf 17044108140551) (lf 133053121708086) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 16711950553) (lf 3277077)) (node (node (lf 17044242358287) (lf 16108011622) (lf 17044242358287) (lf 17044242358287)) (lf 8389107771) (lf 53332555800609) (lf 3547567)) (node (lf 127005338443943) (lf 15638143177) (lf 1630362445917470794) (lf 3277173))) (node (node (node (lf 43432789794827) (lf 119857371365406) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 1522266157712302146) (lf 16712016089)) (node (node (lf 972865490711117960) (lf 14630469699) (lf 972865490711117960) (lf 972865490711117960)) (lf 12282380454) (lf 120960977617098) (lf 3473695)) (node (lf 53328528793625) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 11342766217) (lf 128657491853515) (lf 13429788191944442740780) (lf 3383707))) (node (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 7852466261) (lf 16980353213)) (node (node (lf 10671595675) (lf 133054732320846) (lf 10671595675) (lf 10671595675)) (lf 101717107974297) (lf 53332555702301) (lf 3359023)) (node (lf 88521357598865) (lf 696397) (lf 1892455) (lf 3244381)) (node (lf 58827831861259) (lf 14832771277) (lf 16175145169) (lf 123154966773776)))) (node (node (node (node (lf 9740205152083657170950) (lf 15369175064) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315234829) (lf 114363102478478) (lf 66528306159669)) (node (node (lf 1728667) (lf 136351119769646) (lf 1728667) (lf 1728667)) (lf 7852171315) (lf 66526963769429) (lf 3350935)) (node (node (lf 121506572181645) (lf 15435874405) (lf 121506572181645) (lf 121506572181645)) (lf 103916399583387) (lf 9298167940976811344028) (lf 3440955)) (node (lf 125356406571176) (lf 7047094345) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 112161729937549) (lf 126454307012636) (lf 112161729937549) (lf 112161729937549)) (lf 1360113478899417102) (lf 132506252353743) (lf 9298276040562678857908)) (node (node (lf 1252030384833748998) (lf 113262180548666) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 31339772796951) (lf 16711884953) (lf 3490073)) (node (node (lf 88521357615247) (lf 16108044394) (lf 88521357615247) (lf 88521357615247)) (lf 68723570860077) (lf 12986944728738600452128) (lf 3260741)) (node (lf 126455515512999) (lf 58829979623499) (lf 130307900334283) (lf 3375481))) (node (node (node (lf 43433863536647) (lf 126454441230366) (lf 43433863536647) (lf 43433863536647)) (lf 3288702993) (lf 1745107) (lf 2072701)) (node (node (lf 1269787) (lf 15704342595) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 120410617757850) (lf 3195173)) (node (lf 2214830105) (lf 1135011022027194524) (lf 128658297356515) (lf 3260753)) (node (lf 15637815465) (lf 6241755211) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 82209907429036952849072136) (lf 1966115) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878470707) (lf 7852433429) (lf 2072825)) (node (node (lf 14698127515) (lf 14630559834) (lf 14698127515) (lf 14698127515)) (lf 136901614297241) (lf 123709890978005) (lf 3506479)) (node (lf 123705863938201) (lf 1745097) (lf 1612345848116297798) (lf 3440993)) (node (lf 102816082665643) (lf 15906480269) (lf 64329148555347) (lf 128652524994576)))) (node (node (node (node (lf 109962438246537) (lf 133051108442136) (lf 109962438246537) (lf 109962438246537)) (lf 15906218155) (lf 53331750412365) (lf 68727597867061)) (node (node (lf 1243039680132481045) (lf 113261912113206) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 7852236853) (lf 53332287234073) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 1966181) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643826842) (lf 6510338139) (lf 3277117)) (node (lf 56628540153895) (lf 7047028745) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 25839664226315) (lf 136349911810076) (lf 25839664226315) (lf 25839664226315)) (lf 97318524510351) (lf 132505178579089) (lf 66528305946681)) (node (node (lf 84628054252200188107210772) (lf 15369453626) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828630) (lf 1794139) (lf 3293467)) (node (node (lf 10738720910) (lf 16242311282) (lf 10738720910) (lf 10738720910)) (lf 4094009373) (lf 15101305041) (lf 3211591)) (node (lf 3288670247) (lf 99740291179273090748661770) (lf 129758144512202) (lf 3539321))) (node (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849709) (lf 1794259) (lf 68726792364093)) (node (node (lf 32437539397643) (lf 16912449603) (lf 32437539397643) (lf 32437539397643)) (lf 66524279136297) (lf 68725987057755) (lf 3326245)) (node (lf 6509830173) (lf 175925887434784) (lf 827491) (lf 3342675)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 132507057627309) (lf 86871082516496))) (node (node (node (lf 114908697059465) (lf 100067235512366) (lf 114908697059465) (lf 114908697059465)) (lf 102816619602099) (lf 14832836821) (lf 2040033)) (node (node (lf 120409073901723) (lf 16107913306) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424494424216) (lf 139103053766869) (lf 3277107)) (node (lf 1008894837687255184) (lf 56630151012359) (lf 128108608413863) (lf 3162467)) (node (lf 102266259734699) (lf 44535523139599) (lf 1666395641519685682) (lf 138548129792016))))) (node (node (node (node (node (lf 1006706695) (lf 100065759117336) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 12322848423588720590862) (lf 134156727894226)) (node (node (lf 7674638256168252850316) (lf 123156980039726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 14497235142) (lf 3195139)) (node (node (lf 85837127663781805736280076) (lf 15369764960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 32439015923739) (lf 123709890928797) (lf 3424567)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 127008761233574) (lf 3424615))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 12396576851988690042896) (lf 136905641320661)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 16711885013) (lf 3457297)) (node (node (lf 18144022454295) (lf 16644874360) (lf 18144022454295) (lf 18144022454295)) (lf 4094124085) (lf 6375989279) (lf 3473729)) (node (lf 88859811084653856798556166) (lf 14564335817) (lf 59930565173291) (lf 3391859))) (node (node (node (lf 43432789811215) (lf 102265185058846) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 8265082710607389065360) (lf 1693419987324829752)) (node (node (lf 119309428072601) (lf 136351925076026) (lf 119309428072601) (lf 119309428072601)) (lf 12349530290) (lf 121510733439179) (lf 3359007)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 1013430876934635680) (lf 3342667)) (node (lf 7046897705) (lf 129207314800843) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 113261375783055) (lf 548899) (lf 113261375783055) (lf 113261375783055)) (lf 132503030800529) (lf 6241820755) (lf 16980549869)) (node (node (lf 10404224882845128286218) (lf 126457662455886) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 8120639529) (lf 68725987057749) (lf 3244331)) (node (lf 88521357631641) (lf 680003) (lf 1908965) (lf 3473755)) (node (lf 32438747488267) (lf 14832738507) (lf 9298240007367613317292) (lf 9664225296)))) (node (node (node (node (lf 4764852231) (lf 119856968712216) (lf 4764852231) (lf 4764852231)) (lf 3288702989) (lf 114912858267791) (lf 2007157)) (node (node (lf 1466517) (lf 128654538260526) (lf 1466517) (lf 1466517)) (lf 1482805) (lf 1769670) (lf 3285391)) (node (node (lf 121508719730843) (lf 133055940280416) (lf 121508719730843) (lf 121508719730843)) (lf 1414162721943142426) (lf 139103053652125) (lf 3211577)) (node (lf 1482925) (lf 5973286983) (lf 13282128667113555558440) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 123709085573321) (lf 134706483601589)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 15101272217) (lf 3211543)) (node (node (lf 10551960966121102983190) (lf 133056342933606) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 33539064504349) (lf 53332555735073) (lf 3178821)) (node (lf 127005875314855) (lf 14564270217) (lf 1630362445917470762) (lf 3309941))) (node (node (node (lf 43433863536651) (lf 123155906297886) (lf 43433863536651) (lf 43433863536651)) (lf 3288719405) (lf 1522279351851835458) (lf 16711884985)) (node (node (lf 972878685320454292) (lf 15033172035) (lf 972878685320454292) (lf 972878685320454292)) (lf 1515577) (lf 990912328639266970) (lf 3490079)) (node (lf 2214846481) (lf 139100905971869) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 15637749927) (lf 128657491869899) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 44532435656719) (lf 1876003) (lf 44532435656719) (lf 44532435656719)) (lf 32439284441139) (lf 5973385237) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 136353267253326) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 68725987057693) (lf 3408175)) (node (lf 123705863954585) (lf 827477) (lf 57731273482311) (lf 3318163)) (node (lf 90067113590792198824411146) (lf 15906513101) (lf 16175145137) (lf 9664503824)))) (node (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 114363102445710) (lf 68727329415253)) (node (node (lf 1728691) (lf 138550143057966) (lf 1728691) (lf 1728691)) (lf 4094107701) (lf 53332287332377) (lf 3449251)) (node (node (lf 121508719730829) (lf 15436914790) (lf 121508719730829) (lf 121508719730829)) (lf 102816351084699) (lf 9298167940976811278492) (lf 3473723)) (node (lf 1368103) (lf 5436416009) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 112161730035853) (lf 128653330300956) (lf 112161730035853) (lf 112161730035853)) (lf 1360113478899384334) (lf 123709085573265) (lf 2039929)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 123709622493337) (lf 3522841)) (node (node (lf 87971601793166) (lf 133056611369066) (lf 87971601793166) (lf 87971601793166)) (lf 68723570860061) (lf 12986944728738332016672) (lf 3293509)) (node (lf 126456052383911) (lf 58829979639883) (lf 130307900334251) (lf 3424633))) (node (node (node (lf 43433863667727) (lf 128653464518686) (lf 43433863667727) (lf 43433863667727)) (lf 3288670225) (lf 133605361361107) (lf 68727329366109)) (node (node (lf 17044376608779) (lf 1966147) (lf 17044376608779) (lf 17044376608779)) (lf 3825655833) (lf 1810525) (lf 3227941)) (node (lf 53328528777241) (lf 4094107697) (lf 133056343867619) (lf 3162451)) (node (lf 12416524425) (lf 7315497035) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 79724190736521) (lf 16241279011) (lf 79724190736521) (lf 79724190736521)) (lf 11289668611578937106466) (lf 14564368595) (lf 2072817)) (node (node (lf 120409073885339) (lf 15369715802) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628740264) (lf 123709890977997) (lf 3522863)) (node (lf 123705863938193) (lf 1745101) (lf 1612345848116297766) (lf 3490145)) (node (lf 129204361732267) (lf 8707854109071898132620) (lf 64329148424243) (lf 16107307024)))) (node (node (node (node (lf 109962438312073) (lf 136349643374616) (lf 109962438312073) (lf 109962438312073)) (lf 12685025453) (lf 53331750412361) (lf 112434528969722038816768052)) (node (node (lf 1243039680132513813) (lf 119858981978166) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 7852171285) (lf 66526963769369) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 1966309) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103366643761306) (lf 6510338127) (lf 3350935)) (node (lf 30239724199943) (lf 14027399367) (lf 8855486620552901755048) (lf 3342701))) (node (node (node (lf 17043571204103) (lf 138548935098396) (lf 17043571204103) (lf 17043571204103)) (lf 96218744414351) (lf 123709085524113) (lf 66527500640313)) (node (node (lf 84628054252200188107210760) (lf 126456320278586) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3375389)) (node (node (lf 10671571086) (lf 16644964472) (lf 10671571086) (lf 10671571086)) (lf 8389107757) (lf 15101272273) (lf 3342663)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 129758144512170) (lf 3187075))) (node (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 1990867) (lf 1711436585663037532)) (node (node (lf 50031738724379) (lf 119860592590926) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 53332555816989) (lf 3162407)) (node (lf 2214797329) (lf 175925887369248) (lf 860261) (lf 3178841)) (node (lf 1400875) (lf 5436448781) (lf 9298240007368016167116) (lf 9663963152))) (node (node (node (lf 114908697043081) (lf 102266258800686) (lf 114908697043081) (lf 114908697043081)) (lf 12282405043) (lf 16443449557) (lf 1974497)) (node (node (lf 14698373275) (lf 133055537627226) (lf 14698373275) (lf 14698373275)) (lf 1531963) (lf 121510733455517) (lf 3309875)) (node (lf 319523) (lf 12027628456416746422278) (lf 127008828350631) (lf 3309923)) (node (lf 128654538801323) (lf 43435743043599) (lf 1666395090623021106) (lf 85772107743256))))) (node (node (node (node (node (lf 2617319431) (lf 102264782405656) (lf 2617319431) (lf 2617319431)) (lf 3020251149) (lf 12322848423038629232654) (lf 134156727894194)) (node (node (lf 7674638256168252850312) (lf 11677769774) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213631667) (lf 14497235142) (lf 3219847)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1414163272303001642) (lf 123709890863261) (lf 3473719)) (node (lf 1417385) (lf 15503843527) (lf 1908841) (lf 3457383))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 123709085573325) (lf 136905641320629)) (node (node (lf 117108525703317) (lf 128655075131446) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 14564368537) (lf 3490065)) (node (node (lf 18144022454287) (lf 16912449637) (lf 18144022454287) (lf 18144022454287)) (lf 4094124077) (lf 1843297) (lf 3506497)) (node (lf 88859811120682653817520134) (lf 15638077641) (lf 59930564976683) (lf 3424627))) (node (node (node (lf 43433863553039) (lf 10603749406) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 1728595) (lf 16712114393)) (node (node (lf 119309428007049) (lf 138550948364346) (lf 119309428007049) (lf 119309428007049)) (lf 101167352135846) (lf 121510733373595) (lf 3408159)) (node (lf 18144022437905) (lf 103916399599773) (lf 1859683) (lf 3359055)) (node (lf 11879653543) (lf 119860593524939) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 927837191354318991) (lf 13825064995) (lf 927837191354318991) (lf 927837191354318991)) (lf 1080961229026328744) (lf 7852433491) (lf 16980549853)) (node (node (lf 10404368998033204142090) (lf 128656685744206) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 8120639513) (lf 53332555767837) (lf 3309867)) (node (lf 88521357631633) (lf 811075) (lf 1941733) (lf 3490139)) (node (lf 58827831894059) (lf 15906480331) (lf 16175177937) (lf 113259361976336)))) (node (node (node (node (lf 2617434119) (lf 123155503644696) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 113813078204559) (lf 68727597867123)) (node (node (lf 1728661) (lf 16107552814) (lf 1728661) (lf 1728661)) (lf 3825639475) (lf 1720518) (lf 3293443)) (node (node (lf 103914654638229) (lf 136354475212896) (lf 103914654638229) (lf 103914654638229)) (lf 103916399648939) (lf 9298167940976811344076) (lf 3359035)) (node (lf 1876141) (lf 7047028807) (lf 13282196222757233557544) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 25841409253391) (lf 132505178595529) (lf 9150688575524852891828)) (node (node (lf 30238247673863) (lf 138550679928886) (lf 30238247673863) (lf 30238247673863)) (lf 1499191) (lf 16711885001) (lf 3277079)) (node (node (lf 10551960966121102983182) (lf 136354877866086) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 68723570860085) (lf 12986944728738600517712) (lf 3195205)) (node (lf 127005875364007) (lf 1663051) (lf 1630362445917274154) (lf 3342709))) (node (node (node (lf 25840603750407) (lf 10604027934) (lf 25840603750407) (lf 25840603750407)) (lf 3288719401) (lf 14698586323) (lf 136904835801273)) (node (node (lf 972878684850651272) (lf 1876035) (lf 972878684850651272) (lf 972878684850651272)) (lf 3825655861) (lf 120960977617050) (lf 3522847)) (node (lf 53328528793617) (lf 139100905906333) (lf 106994141370980030466244642) (lf 3178833)) (node (lf 12416589993) (lf 1679437) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 44533509398543) (lf 15435874339) (lf 44533509398543) (lf 44533509398543)) (lf 63225610018867) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 120407194837147) (lf 138552290541646) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 105180088500219139439820828) (lf 3440943)) (node (lf 123705863954577) (lf 11953940565911115726914) (lf 57731273482279) (lf 3375457)) (node (lf 90068884478223274941366282) (lf 14027432077) (lf 1085497268139327664) (lf 15369109520)))) (node (node (node (node (lf 110511187435657) (lf 128653061865496) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 113813011087502) (lf 68727329415221)) (node (node (lf 115460667555988) (lf 102266795671606) (lf 115460667555988) (lf 115460667555988)) (lf 3825639445) (lf 66526426865689) (lf 3482023)) (node (node (lf 6936696433977169445004) (lf 15704342629) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3506491)) (node (lf 30239724216359) (lf 7047159881) (lf 136904835915977) (lf 3178861))) (node (node (node (lf 1171471) (lf 16107405340) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 31337759301653) (lf 123157785346106) (lf 31337759301653) (lf 31337759301653)) (lf 30239992635415) (lf 123709622395033) (lf 3162395)) (node (node (lf 10738720922) (lf 136355146301546) (lf 10738720922) (lf 10738720922)) (lf 4094074909) (lf 12986944727638820388896) (lf 3342661)) (node (lf 126456052433063) (lf 50033081278475) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 81605370723237347941498886) (lf 16107421726) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11215841098488869093392) (lf 16309199059) (lf 68727329366077)) (node (node (lf 32437673631771) (lf 16241279043) (lf 32437673631771) (lf 32437673631771)) (lf 8120639543) (lf 53332555817045) (lf 3260709)) (node (lf 2214830097) (lf 4094107681) (lf 133056612303075) (lf 3277139)) (node (lf 15637881001) (lf 5167996941) (lf 130307900154029) (lf 83572547584016))) (node (node (node (lf 88520417992841) (lf 16643981347) (lf 88520417992841) (lf 88520417992841)) (lf 11289920813158069854242) (lf 14832804051) (lf 2072801)) (node (node (lf 12550660251) (lf 126458467762266) (lf 12550660251) (lf 12550660251)) (lf 1116994424628740248) (lf 139103322218715) (lf 3211569)) (node (lf 1008894837821505680) (lf 125358554317000) (lf 1612345848116068390) (lf 3514795)) (node (lf 129205167038635) (lf 1695823) (lf 1666395641519816786) (lf 133050571571216)))) (node (node (node (node (lf 1812062219) (lf 138548666662936) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 53331750412305) (lf 112434676543674628493180980)) (node (node (lf 10537345173) (lf 123157516910646) (lf 10537345173) (lf 10537345173)) (lf 12416622771) (lf 66526426767385) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 16241279077) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 6510338079) (lf 3375425)) (node (lf 56628540203047) (lf 14564270279) (lf 9150634525732254580904) (lf 3285391))) (node (node (node (lf 25839664226311) (lf 10603487262) (lf 25839664226311) (lf 25839664226311)) (lf 792729753094504590) (lf 132505178546321) (lf 1693419988130267224)) (node (node (lf 119307817394325) (lf 128655343566906) (lf 119307817394325) (lf 119307817394325)) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3391773)) (node (node (lf 1318945) (lf 16913399932) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 123709622460577) (lf 3162443)) (node (lf 7046766631) (lf 120410416455883) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 113811198828687) (lf 11677319203) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 16309248211) (lf 1711436585663037500)) (node (node (lf 32437673615371) (lf 123159127523406) (lf 32437673615371) (lf 32437673615371)) (lf 3825639449) (lf 68725718605909) (lf 3211559)) (node (lf 53328528744465) (lf 175925618933792) (lf 893029) (lf 3211609)) (node (lf 32438747504683) (lf 7315628109) (lf 9298240007368016167084) (lf 95667175669776))) (node (node (node (lf 114910844559497) (lf 11677491246) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 14564368533) (lf 138555110064352)) (node (node (lf 981886983952629915) (lf 136354072559706) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064487979) (lf 139103053766861) (lf 3326259)) (node (lf 352291) (lf 12027736542807803314182) (lf 127558852821190) (lf 3342691)) (node (lf 128655344107691) (lf 12322848423588720623686) (lf 134706483716307) (lf 86871619387416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdda4a3c4590909 0xe742094949874a 0x1174242494b882e 0x1e063e58780929b) (w 0x1c7c4a7c7cb0d89 0x1bba4a9c12d12a3 0x17fc24446ef8f6e 0xe041bb83c10b76)) (q (w 0x124433285690c52 0x255e24e881492ab 0x20624acc7cb0e3d 0x256e49e890b093a) (w 0x104a4aec0e30259 0x258602e895f8856 0x241a394c69b0e51 0x1c9a4abc92f12ae))) (q (q (w 0x258e366835f0d32 0x1ed24b2c0d30635 0x25a639189678f6e 0x253624889551299) (w 0x15fa4aac0e3116d 0x19dc485496b8aa2 0x25be22e848e92db 0x1baa4b8c4b106ed)) (q (w 0x1edc3b949738f96 0x190c29a87b58f6a 0x54428f853492eb 0x25e64a7876e92ef) (w 0x1a643e9c7d30ce1 0x25f6098897b8d9a 0x25fe34e87c90ce1 0x1f2c3b749818f66)))) (q (q (q (w 0x26164bc89769307 0x261e3b787cb0f91 0x262e29a89898ce2 0x1b624c6c7cb0e1d) (w 0x263e0c287350eda 0x2604321499186de 0x22a428d82d71303 0x19cc306893d11f6)) (q (w 0xf0433384cb0cea 0x199e2b4838106ee 0x15e44c9c6970f0d 0x265e0e482c4932b) (w 0x7240c981f50365 0x4b24ccc2cb058a 0x26643334985930a 0xf0433285bf070e))) (q (q (w 0x242c2b4838106ee 0xf042dd85ff0c02 0x25344b7838106ee 0x199433b86750ad2) (w 0x1baa300c62b0c52 0xf14265466592b2 0x253616682c48ccf 0x132a4ccc1cd0b41)) (q (w 0x244267499b88b2 0x267e1f18948933b 0x19d449949a1882a 0x10c41bb46018c02) (w 0x15f416549a38856 0x182a4d2c2890c16 0x1a6c36749a78122 0x1a9e3bb86a69353))))) (q (q (q (q (w 0x8c24d5c1f90491 0xa1c16249ad833e 0x26c61438318935f 0x26ce47d84dd106d) (w 0xc6a4dac329106d 0xb2a4dbc28b01ee 0x133a4dcc579032a 0x38c09749bb81f2)) (q (w 0x105a4dfc151137b 0x147c42549a19342 0x148c42649c18a36 0x8ca4e1c9c111e2) (w 0x5343f549c583ce 0xe1c47b49c782a2 0x272e0b7813a9393 0x1b4437cc7bd0df1))) (q (q (w 0xae24e6c18504ee 0x15ec2cf49cf85ae 0xcac1ac49d18742 0x2756154863293a7) (w 0x275e1ce83a50919 0xe244ecc42906ed 0xc8c4b249db873a 0x1b2c1ad812f12cb)) (q (w 0x1bc434e86970e3e 0x2b409846eb8dd6 0x263438f49dd8296 0xcac1ad830713bf) (w 0x1bc411a49e182a2 0x1ec439849e38d2e 0x13be277836f0ed6 0x24424f2c1af0b01)))) (q (q (q (w 0x254409849e78cea 0x1f143b849e986ba 0x1d7c25049eb8f86 0xd2c18d46878d0e) (w 0x27b609b88408ebf 0x270a4f7c16d026d 0x17c44d49f1826e 0x1a743e049f390f6)) (q (w 0x1dd63bb877493eb 0x1e843a449f78e4e 0x1d2e3bb874a8e93 0x1b1234ac6950e09) (w 0x1f1439046c593ea 0x27ee1ae89f98f86 0x1dbc3b0c7cb0ec1 0x27fe34c871693fb))) (q (q (w 0x1b1c500c7c50e21 0x27fe4ff87669407 0x281607880f31169 0x1b5a503c165026d) (w 0x26c0c286ab0f3e 0x282e1c384109413 0x25c23e7c7cf0ce1 0x17c46e4971894e)) (q (w 0x1a5c3784a0d9106 0x278e4f18724941f 0xdda508c55d0c81 0x146c47a4a13884e) (w 0x146c4804a15920a 0x1f2c3804a179222 0x28664b486428e03 0xc2250dc7010e3d)))))) (q (q (q (q (q (w 0x1a543644a1d84d6 0x1bc43d087d0943f 0x288611a86f18ce2 0xb2a37ac69b0de9) (w 0x13fc1bb4a23835e 0x289e3e287c2944b 0xc2234cc6990d99 0x1b3638f869d0e1e)) (q (w 0x227c387c2d7121d 0x1c343df86d29453 0x17c09e470d830a 0x28b602f82449457) (w 0x1b5c13c868d0df5 0x28be396836e8d1b 0x1b6a518c9290325 0x263a349c1850d26))) (q (q (w 0xc6236dc36f052e 0x7cc4c7c31d0122 0x28d607b81369467 0x158c51bc5690c0d) (w 0x28ee4c485329473 0x27dc1ae4a3d909a 0x290607d813c947f 0x902521c45b0911)) (q (w 0x1d1c2024a4583f2 0x7e42df469d8d3a 0x1a7634e876e948f 0x28043814a498a66) (w 0xc6a525c2bf0612 0x15442de4a4d84d6 0x29464f1835c949f 0x1d1a529c0f9026d)))) (q (q (q (w 0x29563b787478f96 0x182a52bc7c50ec5 0x1d243654a598aa2 0x1bbe377870494b7) (w 0x1a1e1b786870e5d 0x1c1619583291079 0x19c41ae89590f91 0x20ca52ec33f12b3)) (q (w 0x24e252fc8bd0652 0x4c2530c835067e 0x1c341744a6392c6 0x147c42942e99246) (w 0x152442a470d920e 0x2422533c85914cb 0x147c4868a698a92 0x147c4824a6b94ce))) (q (q (w 0x15a43024a6d90a2 0x176c2f74a6f8ac6 0x114c24445db8852 0xb12539c4a714e3) (w 0x138c4784a75850a 0x16fa53bc82f1222 0xc2a53cc2170446 0xbda53dc33503ce)) (q (w 0xd7a17bc2f90312 0x278c1af42f984a2 0x1edc3d349e384a2 0x1f2e3e587a28f4f) (w 0x16c0cf89e30fd1 0x147428d88dd141a 0x27e41ad4a0d806e 0xcfc53fc66114fb))))) (q (q (q (q (w 0x23da541c4ed1503 0x278a542c89d033e 0x56c5414a87833e 0x1e943e287029507) (w 0x19844fa87a29513 0x1e8e13983350bf2 0x19124fac0eb026d 0x159c2f14a8b8f66)) (q (w 0xa7c152831a8bc7 0x1b36366835a951b 0x2a3e46f852111e1 0x1b44548c7bd0d01) (w 0x7a4549c1850006 0x161c3204a9583c2 0x2a663088642952f 0x216a54dc49d0c85))) (q (q (w 0xc8c18d4a9d8c1e 0x1e963e287a4953f 0x6a550c1e7046d 0x2a7442e43ad875a) (w 0x8cc332835c953b 0x2a8e128832b0ccb 0x1a0634186810005 0x17ea341ca010f05)) (q (w 0x8540ff4aa58c1e 0xb5416b881c954f 0x2aae4ef830a9553 0x2ab646281e71125) (w 0x226a557c2d710f5 0x2372558c89f0a3a 0x2a3e547851b0a3a 0xdda559c379090d)))) (q (q (q (w 0x9cc1864ab5885e 0x1a6e34d8718956f 0x1c6627683350cc1 0x2a6a55cc3c50b75) (w 0x67c2bc4a9b85ba 0x15562b185549577 0xc2455ec98d0f81 0x1a5e34b8706957f)) (q (w 0x20bc19a8abf0cc1 0x22dc13980eb14ee 0x34c4e1891101ee 0x2afe16b835e8e0f) (w 0x2122560c5cd0b79 0x2132561c51d0a3e 0x2b0e56188df0a4a 0x1b32562c9c3078a))) (q (q (w 0x7e41224ac78652 0x2b1e1398ac69593 0x2b2e3ff851f101d 0x2b3644f851f1085) (w 0x132c27dc4fb1449 0x2b3e07c84d2944b 0x2b4607e845b09a5 0x121a569c47d0c5d)) (q (w 0x147c420448792e2 0x3f42674ad5910a 0x242428f885495af 0x1e563d0879495b3) (w 0x2b6e10b821d0489 0x1e1a0e3c1c70489 0x1a5e2bc82b90d2e 0x1a0e2bc8683156d))))))) (q (q (q (q (q (q (w 0x16ba3c3c2730611 0x1f143c94ab783ce 0x2b7634d83068f27 0x22da56fc19f0571) (w 0x3dc570c8b50a36 0x146c47b4ae381f2 0x146c47c4ae5920e 0x1ef43aa4ae79212)) (q (w 0x1cfa574c72d0eab 0x183c477473f8f7a 0x2bb607c88fe95d7 0x2bbe1d183a103b5) (w 0x223c578c2510fe9 0xe04251837695e7 0x123257ac48f0912 0x2be62548af78702))) (q (q (w 0x1e1257dc45909a5 0x150409b47858f6e 0x265e4cb81b28f6f 0xdda57ec387082d) (w 0x11ec1bb4aff89ea 0x275c581c4891603 0x17c2094b0587d6 0x2c261c08410960f)) (q (w 0x133a585c39f0911 0x3e409e4b0d87ca 0x9a60c68268961f 0x2c4625184a906ed) (w 0xbea589c26b0595 0x13cc57f4b15830e 0x2c5e206813a95ff 0x160258cc4090909)))) (q (q (q (w 0x10b45094b1b8362 0x284e02f8416885b 0x6ca58ec4330821 0x265c1654b1f8392) (w 0x238c29088f49643 0xc548872c9647 0x9b4549472d86de 0x19b415686329523)) (q (w 0x2c962a386068cdb 0xc82593c2870595 0x158c2a94b29850e 0x220428e88848aa7) (w 0x28fe51f85309657 0x144e28983750a29 0xa940fb81c90325 0xc6c19082c50596))) (q (q (w 0x11642444515850e 0x13fc1e184d0965b 0x2cc62408604965f 0x28d2599c455099e) (w 0xf142084b3582da 0x2c2e585848e966f 0x61259cc0430fc1 0x11f4319468d8d1a)) (q (w 0x134a59dc6090912 0x15f42aa4b0d961a 0x9f613e82c4967b 0x4ba59fc7c50d8d) (w 0xcac0a683091406 0x2d0e30789809683 0x1f325a2c9890a61 0x19c425e8b4794ae))))) (q (q (q (q (w 0x2d2e28d84db1693 0xec61d883b70e59 0x132a1dbc4ab0911 0x287c0984b4d8792) (w 0xcfc1ad4b4f8576 0x286650c835a96a3 0x7545a9c3a30039 0x1d8e59f876296ab)) (q (w 0x12de25b84b506ed 0x2cfe1da80d90981 0xd5e29883570c85 0x2d5e15182ad0631) (w 0x107c09789790a69 0x113c1e34979808a 0x740444b5986ee 0x2d761c3848e96b7))) (q (q (w 0x18225afc4db0981 0x71c12446018c02 0x2d8633b8352838f 0x2d8e25f89fd0a61) (w 0xeec348871d0e89 0x174c2dd47458006 0x4ea5b3c3c116cb 0xa1c3034b6982d6)) (q (w 0x2db6077813896d7 0x2dbe29a8a5507fd 0x2dc60d685950b01 0x25725b9c41d0a69) (w 0x1dc4298497b92f6 0x2dde3e6867096eb 0x2d125bcc4ed1689 0x1f143e64b7b89b6)))) (q (q (q (w 0x19743e1c6710f86 0x1cde39b836e8f9b 0x18225bec47d0911 0x12225bfcb7d0512) (w 0x19f44474b81894a 0x198a5c2c8851707 0xcac0b0835b13f2 0x225426d828b10fa)) (q (w 0xb742e1888f0b9a 0x182443d84a71006 0x1f443384b8796fa 0x224c5c384888fa3) (w 0x2dfe4418b7f1702 0x22245bf8af51109 0x4fc09b4b7f86ea 0x1f244c1852e9703))) (q (q (w 0xc3434d87d48f93 0xe2424749838ce2 0x11ec2444b7f96fe 0x2dfe5bf84cb170f) (w 0x16cc5becb7d0c09 0x1ca45a84b7f96fe 0x2abc4118b898ef2 0x4dc09f81650a62)) (q (w 0x1c2e395870a955f 0x2e2e33882bb0faa 0xc225c6c1611689 0x15445be4b8f866a) (w 0x2445994b7f96fe 0x2e461c484849667 0x2e4e3ef805b1081 0x2dfc1bb85cf111d)))))) (q (q (q (q (q (w 0x12442444b7f9112 0x2dfe22e8b7e972b 0x1eb25cbc45106ed 0xdbc30f87350eda) (w 0x1cc6398836e9733 0x26662bf89990b09 0x1c4638887c516ed 0x191c2444b9b8616)) (q (w 0x2e7e071830c973b 0x13022cec1cd0b39 0x1cd41b74ba181c6 0x2e8e1e184ca8e6b) (w 0x18ca5d2c5230ce1 0x2e9e302860b0546 0x163a5d4c3c31449 0x6fe2b98579037e))) (q (q (w 0x2e4a5d5c679111d 0x2cea5c9c15102c6 0xa2c04b88230146 0x4bc43e80d301b2) (w 0x2eb628d8889137e 0x222407b8515155d 0x8542cf85ee8a2b 0x12e428a81fb030e)) (q (w 0x1b3c5d688410912 0x2e5429887790e56 0x16fc20980371726 0xddc5bf83c10852) (w 0x224c329888f1112 0x221426d851b1756 0x1b3e3e486708a2b 0x27b442080eb1045)))) (q (q (q (w 0x1f2609f815102b6 0x2e4424889ed968a 0x146c26d8515110a 0x1456447867d110a) (w 0x1454557c6751129 0x29542994515911e 0x2cea5c9c0450806 0x3f404881fb031a)) (q (w 0x16fc5868ba90cf2 0xddc1e1888f16fe 0x145628a88831112 0x14d2574cae906dd) (w 0x1ddc3b3469d8d3a 0xc544c1887c8ecf 0x16fc26981dd01a6 0xf145c8487d84d6))) (q (q (w 0x128c5c84b3b8996 0x2e242984b2b9656 0x2ea61e385ba9713 0x2dea388c7110611) (w 0x12444b8880302c2 0x14541ba88890912 0xd6a5d6cb83110a 0x19d4447496992d2)) (q (w 0x2eb45d8c895175f 0x2e4423d899c975b 0x182428a8bad1106 0x26741e2887c933b) (w 0x18245d6888316fe 0x11f42408b3a90fb 0x14545d6888310fa 0x220c1e28ace90fb))))) (q (q (q (q (w 0x2e0c4428ad50a36 0x145628a887d1656 0x136c5d289870a65 0x19c45a384be90fb) (w 0xf1c599860a930f 0xe1c242499d86ea 0x181423e899d159f 0x14545bf85510b76)) (q (w 0x2cae55e8660933b 0x223c33a8679174d 0x14542a88889133a 0x2676022812e8a2b) (w 0x72599c3790809 0x15a4317401d8396 0x18c62b486308c5f 0x27524e8c56513a1))) (q (q (w 0x15a431949d58ad2 0x17862b385e08c67 0x17922d0c5650b41 0x159c2ee45e58ace) (w 0x177e2b385de8bbb 0x2b4a2cfc5650b3d 0x12043364ad38ad2 0x7be0bf81ee8cdb)) (q (w 0x187a2c6c55d0b19 0xd841bf461f8ac2 0xef61b183bc86ff 0x7c21ddc3630775) (w 0x15742c741f182fe 0x18862b086208b1f 0x9e230ec5610c39 0x60413b42798302)))) (q (q (q (w 0x9d60c0827484ef 0x17222e5c55f0b95 0xd9422545c98abe 0x11361b2844c8897) (w 0x69a0f6c17f03d9 0x5f40d241a782fa 0xdf61b0837c834b 0x152a2a6c1830a99)) (q (w 0x60c2a7454b8306 0x277628f89dc8a9f 0x2d7a4aec52312b9 0x147c4df4b3b8a36) (w 0x27360c089cc937f 0x1d12174c87705d1 0x28344e0474586c6 0x28360bf8a949383))) (q (q (w 0x2dba1d8c3630761 0x14944bc4a958a3a 0x2d1e28d8b7a92f3 0x2d8a4c2c51f1309) (w 0x147c43e4b5f8a36 0x1a3e347800290fb 0xa348c6910005 0x1a2400146858d0a)) (q (w 0xe34580028d13 0x612345c6d10309 0x1b540c246d18da6 0x1b5636b81848da7) (w 0xdba0c2c6d90309 0x1ccc1b746d78e5e 0x19c63ea867086df 0x1a9235fc7c50d7d)))))))) (q (q (q (q (q (q (q (w 0x1ddc35946a58f42 0x1b063bb86c08d67 0x1b0a35ac72b0d69 0x1ef43bd46c38e56) (w 0x1cae3de87388db3 0x1b7235bc7bd0d6d 0x1ef437146dd8f7a 0x1a163df86848dc7)) (q (w 0x1b5a368c7bf0da1 0x1ec434446d78f7e 0x1b4e3d886d28d13 0x1d4a397c7b10e61) (w 0x1e7c00147318f3e 0x1b563cf86d48007 0x1a7a1b7c79f06dd 0x1db435d469f8eda))) (q (q (w 0x1cce3b687428d77 0x1a3a39cc76d0eb1 0x1db439a468f8eda 0x1ba638e86e88e6b) (w 0x1a4237fc71d0dfd 0xd9c2a646918e3a 0x152e1b3854a8a9b 0x15322a7c3670a9d)) (q (w 0x156c2a5454d8ab6 0x153e2ad854e8a97 0x27422abc5630aad 0x15a4336471d839a) (w 0x1d0e0a789788cdb 0x1d4e28a8889172d 0xd6a3acc0dd171d 0xe444c8476d8652)))) (q (q (q (w 0x16242c589908eef 0xc6c10b81fc8ef7 0x1e86049879f8642 0x4ba3d8c97f0e3d) (w 0x1a3c37e47bd8ec6 0x1f1622e8ba68f7f 0x182a3eac4771661 0x4ba4bcc60708f2)) (q (w 0x10424e8c40714b6 0xcf43494a5b8796 0x2d8e2718b3e9663 0x1dfa5b7c7a10c11) (w 0x70c3494b7b8d22 0x2e5e3d8835e971f 0xebc1da8a0b1101 0x2eb62238608974b))) (q (q (w 0xc2a592c26b1649 0xa241624bb3957a 0x2ede135894c976b 0x2ee60698447099d) (w 0x4b25ddc38712dd 0x10125dec7d30d32 0x1e0a5dfc04106f6 0x1ca41ad4783944e)) (q (w 0x2f0e3d8835a9783 0x12fa5e2c749080d 0x2f1e33087590bea 0x19825e4c5f50cc1) (w 0x183c271833f13f6 0x2c5e58b848c93f7 0x17045e5c21b0bc9 0x2f3e13582c4979b))))) (q (q (q (q (w 0x2f462e487350f35 0x1e342c64bd38422 0xf543a24bd58da2 0x2f6613585f897af) (w 0x12225edc0d309a1 0x3745e34bdd888e 0x2545904bc789c6 0x484045811c97bf)) (q (w 0x2f8e1bc848e97c3 0x11325f2c15b147d 0xed45a44ae995d2 0x2f9e006837e9693) (w 0x18fc5f4c1c50b19 0x14341bb4beb9302 0x151c2fe450b8a16 0x2fbe5ee8b4897db))) (q (q (w 0x111c2dd83af0979 0x1e725f8c5150aa2 0x1cec5f34bf38d26 0x14a436b840307fe) (w 0x5841ad4be78932 0x2fde3e4853497eb 0x2f4a3ccc7990b91 0x14cc32e86610836)) (q (w 0x19d444a87c90c1e 0x289c447887f110e 0x224c249849916ee 0xe142c9857e97f3) (w 0x12445f78bf897f7 0x19825fcc7d30eea 0x19d444a860f06ae 0x259c5138bf906af)))) (q (q (q (w 0x1f4c3e78b770eea 0x2aba5fcc88f1126 0x2fe64478bf909b6 0x2fea5fec7570899) (w 0x2dfe5bf8bff8aa2 0x153422687390ef9 0x300622684bc8e73 0x30042a783f90ae5)) (q (w 0xdbc39a87570efa 0x197429986370836 0x1e1452b8a270eea 0x222c3e78b770fa6) (w 0x21fc44385c316fe 0x124c5f7888d1122 0xd7a5bfc4910932 0x161c31e85ef0496))) (q (q (w 0x106431ec3f90ae6 0x1dd45f885331116 0x2d2c394878514ae 0x19c43e78b770fa6) (w 0x1df42a78515088e 0x11441bb83cf0e6a 0x21fc44388890a2a 0x124c5f7888d1122)) (q (w 0x2fc65bf84910932 0xdbc3ab863d1801 0x1dd429984190836 0x1f4c394878514ae) (w 0x151c33887cf16ee 0xdc45ff8ba91116 0x2fbc4468b7f17e2 0x12ec1fb887f110e)))))) (q (q (q (q (q (w 0x124c24c84911122 0x223c33a88950f92 0x18f64f68bf91126 0x16ea5bfc551174d) (w 0x136c5d84bef8aa2 0xe14246463d8c7a 0x191414c861e97e3 0x2fe622886048c3f)) (q (w 0x18a45fc4bff88fa 0x187e30f863e97f3 0x2faa600c3850b05 0x1b5c3c687cf12ce) (w 0x18fc5f4864297d7 0x1b5e36b878d17d3 0x13c6397876b09e1 0x12223b5c44b0bed))) (q (q (w 0x222426583c312e2 0x173c1e185ba9807 0x301e22d84ca980b 0x183c5f5841d17ed) (w 0x1f4c3ba887f110e 0x3cc2674beb8ad6 0x2244604c45917ef 0x220c26a889317d6)) (q (w 0x208c27284e90c7a 0x83c1ae4beb89da 0xb840c2833d0cbe 0x217e42f88870a5a) (w 0x10141ff80230779 0x217c3b5856d0a92 0x1cd451787410eaa 0x18fc2c585890e5e)))) (q (q (q (w 0x21fc4438b430c1e 0x259c3d386710e52 0x1d2c5bb8a270f9e 0x15b627284e90fa6) (w 0x30223a0c3e90101 0x217e276882309aa 0x224c5f5856d1115 0x18f4441885f1122)) (q (w 0x301a2b6c88f155e 0x21fc4438be7075e 0x300a42fc4d50926 0x217c2a4888d08b6) (w 0x220c26a849d1006 0x1e9c3a5876b09d2 0x28bc3aa87cf0fa6 0x21fc44384e90c1e))) (q (q (w 0x15b45d884930932 0x16aa42fc63d1126 0x2242443c3df07a6 0x15b42488b2d10be) (w 0x1e422b6c63d1106 0x15b44f6485f8d26 0x19844f585308adb 0xd6c4fb853093db)) (q (w 0x2abe22d8b9493ef 0x15b62b6863d1106 0x160231ec01503b5 0x7f25d8c5850742) (w 0x2f925f3c3210692 0xab43194be58652 0x2fbc1f28ba897d7 0xa2c1904c038aa2))))) (q (q (q (q (w 0x303638f835e9817 0xb12607c09f012d 0xcac4ac4c118122 0x305631d86609827) (w 0x2e123d0c0950f41 0x1f0c330456d8ada 0x305e22e8488970b 0xb0a60cc3af09a1)) (q (w 0x1a4c3d74c1b850e 0x307e2748736983b 0x308628084fd06ed 0x16ec2e083f11795) (w 0x1b4c37281ee9797 0x15b633c856c9847 0x223a612c45b099d 0x19542d5456d8ada))) (q (q (w 0x123401b8b32984f 0x11d44cf4b33827a 0x30a62e785ba933f 0x30ae25784a506ed) (w 0x16ec2e085d703f5 0x30b62cb857e8baf 0x252623d83eb1291 0xd6a617c5d306ed)) (q (w 0x15ec1644c318656 0x116c5fb4c33891a 0x30de195835c986b 0x6fc1fc8c270ed5) (w 0x2d961e18b64984f 0x17da61cc0350105 0xb2a61dc7cf0f4e 0xab43184c3d850a)))) (q (q (q (w 0x310613d82c4987f 0x4da621c32b147d 0x7dc18c4c4581a6 0x117c3054c47850e) (w 0x312e056812c9893 0x31361f883e70995 0x2f6a627c3eb06ed 0xa1c18d4bdb89aa)) (q (w 0x2f1e19a8bc698a3 0x314e02d81670271 0x4ea62ac3870afd 0x21043ef8c5780b6) (w 0x57e09f814b02be 0x199a3efc05b0271 0xf041bb484188ea 0x316e10d81fa98b3))) (q (q (w 0x1bda62eca7306ed 0x123262fc2570da2 0x1cfc1dd4c61870e 0x11e433343bb945e) (w 0x106451d473f8902 0x3196156831a98c7 0x17e2633cc2109a1 0x123a634c61704de)) (q (w 0x1d84635c4bd088e 0x57c298876f18db 0xebc1e089711006 0x220444483871416) (w 0x2102637c4910ada 0x31bc630484188f6 0x1232637c56d1102 0x1b3e3678c718922))))))) (q (q (q (q (q (q (w 0x31be3e48c6318dd 0x200c62e83c11851 0x2d14248849d15ee 0x223c3e48c6f0aaa) (w 0x15b444088891106 0x1f265d58893110a 0x10641c386cf1109 0x22043e483c51416)) (q (w 0x2b440fd46cf8ada 0xf142dd85c10436 0x22043e486cf0aaa 0x24c26846cf8ada) (w 0xd5a3e4c3c50cce 0xd5e3b787b30f82 0xefc1bb844f16b9 0x22246308a0b0756))) (q (q (w 0x28605080969853 0x132a637c60f0cc1 0x31b41ab4c738812 0x31845d283ab1332) (w 0x3154638888d1112 0x220c4428893070e 0x17ac1d38998974b 0xe9c6148ba4874f)) (q (w 0xe9e444838718aa 0x22025d2c7b50a61 0x155c5d5856d074e 0x31aa1d3c8910d9e) (w 0x223a614c411075e 0x17da1abc97f06ae 0x19d444a860f17ba 0x1e9c1ab8491111e)))) (q (q (q (w 0xe9c44585490f9e 0x224c44286cf111a 0x14421abc8911756 0x66c2ba43a786e6) (w 0xa3c4e646cf8b16 0x22361d784129117 0x31ae39a87ad0c39 0x1872636c3e51601)) (q (w 0x265c5934c1d983a 0x3f42694997850e 0x12446304c7588be 0x257e1e0895e98ef) (w 0x145463cc4830821 0xf0420845158782 0x2ad62148ab498f7 0x224a584c42f1611))) (q (q (w 0xf2c5054bab9756 0x295c614888298fb 0x2e9c5bb848308b2 0xdd428a8bbb0aa6) (w 0x22041ab888906e2 0x14565d586350ada 0x25c4401815f1689 0x220444288890a2a)) (q (w 0x154a0afc4910ada 0x114423e860516ba 0x10a421783770ea6 0x223c1ab888902be) (w 0x17ba0afc56d1102 0x15b633185158b86 0x305a3a9c38114b5 0x223c33a835702be))))) (q (q (q (q (w 0xd5e37d827482bf 0x3152401c1dd0b61 0x103c26645918b22 0x135461a4881891e) (w 0x136c44184ed1046 0x57e442815f112a 0x1b5e31f83930dad 0x57a444c1eb0b61)) (q (w 0x24c5ae415f975e 0x27c0b8811a9757 0x15fc1d58998975f 0x30b61c18c2c9853) (w 0x46a63fc3ed06ed 0x2862640c31b011a 0xa2c18d4c838c1e 0x321e00b80ca990b))) (q (q (w 0x12120afcb8302bd 0x2d3a644c411098a 0x1ef45b14c8b815a 0x2d8e06e84be8f7b) (w 0x225a646c5511331 0x2092647c323063a 0x136c26e88af0696 0x310e26d8c429923)) (q (w 0x2e423682971411 0x41408181c1041a 0x1ca4361835b06ba 0x12fa05cc3290ef2) (w 0xa5e248876117ba 0x8341ee846d0db5 0x11b608281030382 0x1c7c35e835b06ba)))) (q (q (q (w 0x218444c80dd052e 0x22ba14bc3911142 0x27d442146db8cea 0x4fc0ad8151104a) (w 0xd7461b8c8e9413 0x324e0b289f4991f 0x123264ac1dd0465 0x32546474c97895a)) (q (w 0x2d1a647c7290dea 0x13b45c44c959412 0x3e464786709713 0x94401b8b47113a) (w 0x4dc07588249933 0x134a64dc13f02b2 0x327622d848f081e 0x326428d889d01f2))) (q (q (w 0x89c03580651936 0x327e17388ac9933 0x1ca44548b510cf2 0x209427685310ef2) (w 0x32860b58167100a 0x4dc0758b791049 0x16c5588a091942 0x2ac62938c990fc2)) (q (w 0x22bc64cc6751151 0x229a558cab11943 0x6f40d08b67141a 0x8cc11a88af052a) (w 0x1bd4647835d06be 0xddc4bf86710e3e 0x31841c088a50aaa 0x228c3f0806504a2)))))) (q (q (q (q (q (w 0x89c01b88a11132 0x146c09f8453091a 0x4dc22e845b113a 0x2ac424884890126) (w 0x22b433c88a896cf 0x2014651c49d191f 0x24c09b8b6702d6 0x2ac655884910912)) (q (w 0x227c5b3c67d1151 0x2922558cab1194b 0x227424784dd06f2 0x3ac07c8093104a) (w 0x27cc20f851d006e 0x21ec02c87e11936 0xde434e4a499562 0x1474244848f0922))) (q (q (w 0x329e0fc83208d3b 0xed406e88a7112e 0x1d1c3b08403097e 0x147426e85330ede) (w 0x27cc28e89889953 0x19cc45749899562 0x14cc24e84db115a 0x324c40289890a6a)) (q (w 0x116c44e8ca9104a 0x292434e8447012a 0xdc28e841f1936 0x21ec02c87e113e6) (w 0x170234ecca51562 0x19dc45749898aa2 0x1374271889f13e7 0x2ac619a86629493)))) (q (q (q (w 0x326e18581dd0489 0xb9c6474ca990f6 0x201409f872906b6 0x209444b832902d6) (w 0x1f8434e813b02ce 0x1de465185309957 0x146c52480f71956 0x227c09f80f9113a)) (q (w 0x20940b588051396 0x1f8434e813b02ce 0x146c07c889c9947 0x94434d8ca89957) (w 0x14c45f287790496 0x2e42994be58652 0x29241948be5052e 0x3dc412889d112e))) (q (q (w 0x228443080eb01f2 0x32ac65180d30d3a 0x55c41240b9994a 0x4f465180b901d6) (w 0xed444e40b98d3a 0x127417389f6852f 0x292606f869093ef 0x2f96170833906b5)) (q (w 0xce41ad82990cc1 0x934127868a9947 0x32a6070868e994b 0x1416283850506ed) (w 0xd6a655c3db0b95 0x612656c32505be 0xc82657c24d049e 0x64a658c31d0542))))) (q (q (q (q (w 0x183c2fb4cb39146 0x32de33e889e996b 0xc7265cc2610489 0x15445ff4cbb83f2) (w 0x71c0da824897ff 0x32fe2f88b3c997b 0x922660cc051795 0x1602553c247154e)) (q (w 0x2e44214cc38356 0x331e1f183ca998b 0x27f629889fd0979 0x17042de83e7078d) (w 0x332e078811a9993 0x20404281d116a5 0x332e0518cca999b 0x2f32667c1cd0369))) (q (q (w 0x9025e6cbef0aa2 0x8840194cd18356 0x29ea669c1190236 0x148c0974cd581ba) (w 0xfc42df4cd781b2 0x199c562837703ba 0x26342a9847d0616 0x243438f860b0c12)) (q (w 0x34c5368ac706b6 0xe042448bab0122 0x50c561845b091e 0x3cc4178329109a) (w 0x33664e180fd116e 0xb5451484b3101d 0x270c22d848919b2 0x7745d94cd9959a)))) (q (q (q (w 0x154c30685bf0cc2 0x67c5538ad49767 0xde42078697032a 0x270c2648ac3091e) (w 0xbf45628ad90a92 0x30ac42d82dd04e6 0x2b0c1df89711596 0x1a5e28f8a6d1386)) (q (w 0x2112565c67510ad 0x1324263869715ae 0x216234bc51f1386 0x15ac2a98697134e) (w 0x147c4e184c9158a 0x1a5c5d588528d2f 0x31ca34bc51f1586 0x113c561848f160a))) (q (q (w 0x10c44e18a6d06ee 0x270a218cac30856 0x134c4e14c738996 0x92c2c385ee99b7) (w 0x29ac119857319bb 0x1c543058a0f1326 0x168c0f38a7b0aa6 0x1f0438c4cdf8e1a)) (q (w 0x1824185860d131a 0x1c662df855503ba 0xfc466f8ad90bae 0xcd4265847b06ee) (w 0x3cc24488451042 0x336c06980fd0122 0x1745128ad510ba 0x104c1bc8381006e))))))))) (q (q (q (q (q (q (q (q (w 0x29b422d88570822 0x2b0c505884d1386 0xb3454145d78862 0x2a0e42e8a9d058a) (w 0x1a5c42c8acd0cea 0x122430588211856 0x116c426809101e6 0x105456283870aa6)) (q (w 0x175c2188a6d077e 0x133a56acac31386 0xefc1bb8ad9970e 0x116c20a838115aa) (w 0x270c56185d70862 0x11ec267443194da 0x103c2474ad586ee 0x270c2eb845b0862))) (q (q (w 0x2b32218c8571586 0x2a743d18c83129a 0x29ac42b867910b6 0x2114305833510b2) (w 0x154c42e80fd0122 0x20840ac84d50ad6 0x2b0c24783811842 0x1f6c4268a6d1386)) (q (w 0x124463984d30862 0x2c0a0acc4891386 0x5645368381077e 0x10c6561848f1386) (w 0x1a5c42c8a831599 0x208424489791856 0x10c426780f30122 0xddc2b58553109a)))) (q (q (q (w 0x5645368381077e 0x566561848f1386 0x1042218c2730bf1 0x116c0ac45d7885e) (w 0x116c4e141599386 0x2cdc4a484848d2f 0x1c642dd47a38cce 0x11ec19a8377189a)) (q (w 0x3f40488489108a 0x1e8c1c08c211042 0x1a5c33384d301a6 0x29b442e8159158a) (w 0x15ac42689c31586 0x2d7442941599596 0x56634b8ac302b2 0x279a38ccb5d1585))) (q (q (w 0x1ecc321890b0c1e 0x182419a8bb28f47 0x3f404888b70c16 0x244426a8c21105e) (w 0x313451284cb01a6 0x147c53683bf161a 0x123c1c0871902b2 0x1222541c9c31586)) (q (w 0xddc4e18ac59082 0x2b0c24783811506 0x154c5be4acd94da 0x29b45418377159a) (w 0x2b0c24783810e32 0x2b360488ad89507 0x6542bc87810f45 0x1e8e16282cb059a))))) (q (q (q (q (w 0x12446158ad9921e 0x2e1c2678cd90912 0xde44e18a6d159a 0xdd40ac851f121a) (w 0x1c643868a8314d6 0x2b0c4e18ac5091e 0xefc6608666958b 0x1e8c33c890e959b)) (q (w 0x2b34535890d06f2 0x1c345418555144a 0x124466c80910e32 0xddc1df84d30912) (w 0x29b42478381158a 0x270c56181590a3e 0x1a5c0ac851f1216 0x104458489d882b3))) (q (q (w 0x1c365868ad48d2f 0x1c662478489073e 0x17c547845b01f2 0x2a3a3d1c90502b2) (w 0x27660ac89c3961e 0x7741948aab06b9 0x4fc12382490496 0x5643d189c2944b)) (q (w 0x29ae15083529387 0x2b8c09e4a6d843a 0x313a541c1590f46 0x2aae26984d108ee) (w 0x61c0ff4ac3873a 0x2b165538cbd036a 0x2b363d18b0f02b1 0x269a56ac2f30589)))) (q (q (q (w 0x4f42a989a788ba 0x2b62581c7a302b2 0x122432683790922 0x24404982c5091e) (w 0x2b14581890d0a92 0x2a0c17e8bab15ca 0x2b344848159027a 0x1052566c7a31386)) (q (w 0x9844854ad9998e 0xb1424480c502f6 0x3ac0488093197a 0x4ec09e89c31756) (w 0x2c0e3d18159048a 0x267e20a899f0919 0x29cc0bd84371215 0x2c244ed890a9613))) (q (q (w 0x123c5d580eb0276 0x56409e89050126 0x5ea584c9c30f46 0x25c401a801d0106) (w 0xe0458484130782 0x8e40fa848f0912 0x4f458180eb0126 0x1e8c4e18acd0276)) (q (w 0x20ba4e1c159120a 0x34c4e180eb144a 0x1e8c0ac813d0276 0x171c32f47a39506) (w 0x2a0e305890c9387 0x562566c32b13cd 0xe7c1c44b0394a6 0x116c584c48f0912)))))) (q (q (q (q (q (w 0x31361028a929767 0x562627c45b0e31 0x238c6278a8f01f2 0x313e3d1851d151e) (w 0x2c3a639c1af0591 0x33060ac8c4f00be 0x3140bd826111f5 0x24465e8245058a)) (q (w 0x4ec04984891756 0x1e8c28d8cc101d6 0x564627805f027a 0xdd40c68c38998f) (w 0x2d5425c82fb02f6 0xb140d4864d018a 0x16dc2f788fa96ab 0x8e45aa8ac5199e))) (q (q (w 0x34c09d8a25198e 0x2eac04880f7116a 0xe0420480eb105a 0x4f40498489091e) (w 0x33040ac8c4f00be 0x23ea11cc7a30a36 0x2c1c09d817b086e 0x17c09e80eb0472)) (q (w 0x1e8c28d8159189e 0x179c47d44099982 0x18ca2f3c5550b76 0x1824300847d0c8e) (w 0x6d42d181890bce 0x2c1c07b805f158a 0x24c0488a13070e 0xb1406284088bcf)))) (q (q (q (w 0x20b42448a250bce 0x4ec07580910126 0x4f407b88b501a6 0x33040ac823900be) (w 0x8e662787a30a36 0x4da204c60b11f9 0x179e54781591756 0x15fc2c281cd0361)) (q (w 0x9cc5bd854e8363 0x15e40f381e50012 0x8c411a82bd0572 0x1c7c4b987010f02) (w 0x12223c0c19f06be 0x23fc4f884b30126 0x1e8e16a82d7101a 0x1fa24e0c9c10275))) (q (q (w 0x27064e0816318ae 0x123a4f8c1611019 0x1e8c4e04a138126 0x2b944788a8f02b2) (w 0x24459047a38bce 0x564512c1371383 0x22725aac5e70472 0x227a3d1cb550f46)) (q (w 0x8d40ca819f0596 0xca41ae871f12e6 0x1fac417825102ae 0x16c57180eb0122) (w 0x2b9409d8137006e 0x221454781590bce 0x179e11c87a30a36 0x1e8e194815706b9))))) (q (q (q (q (w 0x1e025aac45d181d 0x1e0616a825102ba 0x16ea5bdc5470b61 0x161261cc5c118b6) (w 0xde42bc4c4f870e 0x105c561841298af 0x316e1c283769587 0x6c22f3cb030bcd)) (q (w 0xf142e04b03870e 0x79c2a486829983 0x331e22385fc8d07 0x2a4a341c19f0d05) (w 0x2a0a66cc1a10332 0x2b942d186830aa6 0x1982541c239110a 0x151c30685790f06))) (q (q (w 0xae23c1c60b0c12 0x1a544078103016e 0x1c5c38984b30d82 0x183c3ac8a4b121e) (w 0x1e0c486870704e6 0x4fc32984e3066a 0x123c1bc848901a6 0x22140cf88f10bce)) (q (w 0x2b1c48640b78472 0x244433986011452 0x20bc44f8a83016e 0x2c8457280d3027e) (w 0x179c24783790472 0x23f416b8ac6816f 0x1c1e339860111fe 0x84c1c981c51321)))) (q (q (q (w 0x198c14e847307ba 0x41429b82b90cc2 0x1a543e085770206 0x26344c986c10eea) (w 0xc2438a87170e26 0xcd43c188fd04e6 0x4fc3838a1709da 0x21a447985e701a6)) (q (w 0x146c441819f1196 0x154c20441038472 0x227408185a30d06 0x2dc28d8883105a) (w 0x123c24483790922 0x2440498ae51642 0x3e45d58ae301d6 0x2de0ac80d30472))) (q (q (w 0x17ea081c6e30d15 0x1bd4118429d8f4a 0x1fac28d87e887bb 0x203c28d880c8813) (w 0x221428d88828a6f 0x1c1e13982b88d07 0x2de05b813d02b1 0x158c2b28c551229)) (q (w 0x227c28d889c8e27 0x1a0e11c86828e2b 0xe1c57e899f16b9 0x11d424189a08eb3) (w 0x242c28d88fa8f07 0x243428d88fc910b 0x1c3c28d88fe933f 0x156c549470f85ae))))))) (q (q (q (q (q (q (w 0x14744824a4b86ce 0xe842464a8391c6 0x2dc4ec4ac78756 0x27665d98a8e816f) (w 0x1c32571c2230bc9 0x1c362478489070a 0x2a0c4ec8afd88b6 0x56405b8133151e)) (q (w 0xc8c33249d98bce 0x19d44424a8383ba 0x27642f38133193a 0x155a442c159016e) (w 0x1c3c5434a8f88ba 0x1a0c2f38037027e 0x2dc4ec805b0812 0x4cc64e470f82b2))) (q (q (w 0x56405b89d90bce 0x337e128868299b7 0x12cc670c0950911 0x2b8419185370636) (w 0x2a1c61b835d05aa 0x8d44b9871f0e1e 0x4cc01b813f033e 0x102466f86830bce)) (q (w 0x56405b89d900b6 0x103c61c453799b6 0xa2404a8555091e 0x14dc34e8b21050a) (w 0x5644ec823915ca 0x19fa387c0b719b6 0x192c1bb8c7b0bd6 0x31842c18475158e)))) (q (q (q (w 0x2764387838716ba 0x221466d8a17142a 0x2d7454785848bd7 0x79c551470f870e) (w 0x1a74590828515c2 0x2b9c3878ae50a6e 0x1a0c2048a170bd6 0xdc09f823919b6)) (q (w 0x2dc4ec805b0bce 0x122229bc88502b2 0x114c5c345eb8972 0xdc44eb87528d3b) (w 0x1d4e1448b208e1f 0x1022442c251186d 0x56405b805b19be 0x2a0c18d49d793b2))) (q (q (w 0x9cc5708a158642 0xabc0d885470bfa 0xe1c099813f0472 0x11744cf8095088e) (w 0x179c0ac89d916ba 0x275c11a86ed0f4a 0xdc3418537032a 0xb344f146ed816e)) (q (w 0x2543768715058a 0x65401b813f16ba 0x102434185e70a6e 0x56405b89d900b6) (w 0x152461c8ae68ddb 0xa1457281950af2 0xde4144899f0aaa 0x2c8404a848f081e))))) (q (q (q (q (w 0x14dc11c86ed036e 0x8d20dbc0b713b2 0x6dc3c486f519be 0x16c01b86830812) (w 0x2dc4ec8537032a 0x4cc4ec8c9d02b2 0x2de2f38159016e 0x2232099cbe70635)) (q (w 0x67c48341598832 0x9b41978306836f 0xcbe0ca8b128473 0x1702204c5490bf1) (w 0x1f6a29bc5bd07ce 0x1f9a2f3c04700aa 0x179e2f388490086 0x227a341c05512f9))) (q (q (w 0xcfc41741b7836e 0x1c5656f815e8ddb 0x4da3c4c4590c09 0x35c415488d81da) (w 0x20da4cfc8b31092 0x275e460885701ae 0x16f24ecc4ed0a61 0x2b8c18e49e38ba2)) (q (w 0x19c250bc5370b7a 0x2a8e1958a8395ba 0x2b760f6868f0dcd 0x64a56fc0fb0641) (w 0x25e44ea4ae190a2 0x3dc09e4ae38c0e 0x1224062813a95cb 0x2c4e5d2864295cf)))) (q (q (q (w 0x2e1e09d805f0365 0x2e961658091026d 0xc625f3c5510b01 0x24c3044c9d854a) (w 0x73c0e4824099b7 0x338e1a4898e99bf 0x134c586805f0791 0x339e33a88c099cb)) (q (w 0x2b6c18e4ce9918e 0x13546124ceb83e6 0x327614f8c9c99db 0x20f2677c41f11d1) (w 0x22da678c4db09ba 0x5b409d4cf381ee 0x33de45d819299eb 0x33e658481af00c9))) (q (q (w 0x33ee41d849d0ff9 0x33f647f849d1019 0x230267fcac70b3d 0x340e45b8d018cfa) (w 0x341645b84dd104d 0x341e349877f0a99 0x2c22684c3b507fd 0x8f41904d0b88ba)) (q (w 0x101a686c2850596 0x2c341e44d0f86f2 0x339458743c989a6 0x2c3e0fc80fb08b6) (w 0x12f41bc8bc50ec9 0x31843278c548ecb 0x33962298376978b 0x2402688c0650279)))))) (q (q (q (q (q (w 0x33c6678882d09da 0x24c2689caeb11d5 0x183c30988790ef6 0x183c3fb4d158aba) (w 0x15244524d178ff6 0x33260fc8cc89a33 0x2eb268dc1f90b81 0xdcc28b4bad8c1a)) (q (w 0x33c453b451786e2 0x134c04a831a94ef 0x11743044d1d81fa 0x336e66d8c849a3f) (w 0x348621c843d06ed 0x4a691c1f513c5 0x612009c399000e 0x1cc10380130d3e))) (q (q (w 0xdd4222401380e2 0x1f4c3a5840280e7 0x9121ccc521076a 0xed42604445806e) (w 0x10fe21f83768d3f 0x1232692c0f5099d 0x2dc6214d278712 0x79c2d64c438a4e)) (q (w 0x34ae26d884a9a53 0x25aa696c42918f5 0x30e2697c3ab073e 0x16642c04d318356) (w 0x165469885808b33 0x2f3410d828b15c2 0x34c62a88bef0b82 0x7d4699c5a11635)))) (q (q (q (w 0x165442b4d35830e 0x2b840fd81ab0b02 0xdd45d34d378aa2 0x34d438683c70cea) (w 0x61c0fa8b1b0742 0xa0c14480911a6e 0xe1c2a88851012a 0x11743054d378516)) (q (w 0x34de2a88d371a73 0x25e422a80910e19 0x34dc29b838506ee 0x14dc1e3855110a2) (w 0x34de1c385511a6e 0x2fe4302862d1a61 0x15441ba897908a2 0x34ee57182c49a63))) (q (q (w 0x11746988c2f174d 0x34dc5f7855110a2 0x34c633e884c985f 0x215a617c385185d) (w 0xf1a617cc2f0cf2 0x11743024d3786ea 0x173c2c983769a7b 0x189e3138d3c8b27)) (q (w 0x34f4316862b0f89 0x189e2a888510c4e 0x7d469c82890361 0x16140e6862715c2) (w 0x189e617896b0aa2 0x25e20d8c2270361 0x278c2c98ae10506 0x25ac2c281cd10a2))))) (q (q (q (q (w 0x154431385bd185e 0xdcc3128c8c8b27 0x2e9c2cb83768c4b 0x181457085d50c4a) (w 0x73442880950506 0x16f4617896b0b0a 0x164c2a886270a6e 0x2b842ea86328c4b)) (q (w 0x63431585e48bab 0x25e41bb85970baa 0x14dc2c986250c0e 0x16140e686270b7a) (w 0x21442a88c2f12d6 0x165e1e284128b27 0x17560b082d5172d 0x18962a489950fa1))) (q (q (w 0x8fa313c3b51271 0x6a11fc1dd006e 0x11042f3462b8752 0x164c42c44418866) (w 0x74c0e682468c5b 0x1f160a08c4a839b 0x25ae26a84cf14ed 0x271c3ed81631099)) (q (w 0x271e1f685be932b 0x226a617c4f51621 0x15942ce4c4b80aa 0x2e862918ba08b3b) (w 0x2cfa646c3431995 0x14944ce4b3f8a42 0x26f629189bc933b 0x292a665c51f0fa5)))) (q (q (q (w 0x29bc5d34a4b8306 0x2ba61b28ae8974f 0xeea635c56118d5 0x5fc56e43bb86c6) (w 0x33660be8cd895bb 0x34523bdc55d0ef5 0x12bc57b4d158c22 0x336e1458cda895f)) (q (w 0x27da5a4c5211691 0xca44ac49f782c2 0x34fe10d85e09a7b 0x15e34486a300ad) (w 0x181a351c4c70795 0x15126a0c9790c66 0xdc09e4d439a42 0x351e26a84ce9a8b))) (q (q (w 0x2b0a6a4c5490ae9 0x15ec6674ac3878a 0x23bc20f87fa9a97 0x1f6420f882a9a9b) (w 0x354615082c49a9f 0x2c226a9c5671751 0x355e1628d55812a 0x16862c08bb10b41)) (q (w 0x4da2f9c5f30ae5 0x7ec2de4bb19822 0x272e02c89ca9ab3 0x356e2de85370bc9) (w 0x28aa6aec9250325 0xed42d84d5f9822 0x358e23c84889ac3 0x178a6b2c1f50481)))))))) (q (q (q (q (q (q (q (w 0x1740414d6787ce 0x2b8e1438ae28107 0x24a26b4c5071621 0x64c49289210c1e) (w 0x35b62b181929ad7 0x18c26b7c27b0325 0x183c49d447988f2 0x138c47f4631927e)) (q (w 0x1b5438d4d719076 0x35ce30788ac8e37 0x263a6bac3bf1621 0x3543484d7783f2) (w 0x35ee05586909af3 0x35ba6bec0f509a1 0x35fe190831d068e 0x307a014c029020d))) (q (q (w 0xe7c5804c1f8d26 0x16f2580c489091e 0xb0a6c0cd5b043e 0x111c6a342c3835e) (w 0xb240d68d6e9a8f 0x1f0c6374d83858a 0x12fc5d686608f87 0x25fc3b387c1175b)) (q (w 0x351c2fd4d858fa6 0x21642c988549a8f 0x361e13982ba8b27 0x362664e8cdf1ad9) (w 0x2daa6c5c3450635 0x19f405b4c6598ca 0x1f4c3a584069b1b 0x23940cf889a9b1f)))) (q (q (q (w 0x364e06b882c9b23 0x365646f83b511e1 0x9026c9c0e31b25 0x2d126cbc19503ba) (w 0x2dc45b8807093a 0x37407188209b33 0x148429188489b37 0x67c05688149b3b)) (q (w 0x368648281929b3f 0x19c26d1c9150325 0x67c49743dd87ba 0x116438c4da5915a) (w 0xe741d289468e33 0x274629289d09b4f 0x8d411880211899 0x15d43068b249b53))) (q (q (w 0x1a543c28641139e 0x19245b54b2592ce 0x11f44ea4b6b95c6 0x16fa6d6c6091b57) (w 0x10dc2f74daf8786 0xb540a4835a9b63 0x16f42f48d809b67 0x36d602a88de8bd3)) (q (w 0x46c08b802f0a1d 0xea403d801a9b6f 0x2040e882668753 0xb5c5cb4db9810a) (w 0x36ee1438608972f 0x17220c6c18d1629 0x139439a45c98f36 0x36f61738bf4962b))))) (q (q (q (q (w 0x2ba2598c3391661 0x318c2f74dbf8c32 0x196e6c685c30cb6 0x1cda631c02103e1) (w 0x8d26e0c4e909ca 0x2dca631c23118c6 0x13a458a4b738932 0x183c30d8d06962b)) (q (w 0x370e2ca8cc29a0f 0x3c46e2c2810635 0x69600781a49b8f 0x37262c081cd0b41) (w 0x6bc2d081d718e5 0x117c56b45a193ca 0x373602c81389b97 0x196a6e7c7950b59))) (q (q (w 0x25fc3d98657152e 0x327417d465b9b1a 0x37c3404a9799be 0x16660d58598993b) (w 0x2f0a369c6d30f31 0x274a28fc51f02a2 0xf042df47998496 0x173c6d74dd18b9e)) (q (w 0x374e20f8a3a9b5f 0x169e33185a70981 0x2eb65138a571759 0x1a026eac037048d) (w 0x7741214dd78162 0x376657484be8487 0x18825b1c4dd16c5 0x1b74345462188ce)))) (q (q (q (w 0x3776198868a9bb7 0x163a6efc4dd1475 0xe3c2c74de1883a 0x1b3a6f1c5750af2) (w 0x65c15c4de58a9e 0x4ac15f4de785b6 0x32743454de9846e 0xccc0ce81971bd7)) (q (w 0x260c18382391bd2 0x19c434d870b0dea 0x37b624c852e9bd3 0x152a541c1e71505) (w 0x1c7c1ac4def8db2 0x17e431085fc9be3 0x1b643d7854b0c43 0x17e26f9c68b0d26))) (q (q (w 0x1df40c2854b0c26 0x13c024868e9beb 0x37e60ef82309bef 0x287426d80e31759) (w 0xed45d04a1d81c6 0x37f60fa85be9bf7 0x87e10a821f0b7d 0xc1a21dc43b087d)) (q (w 0xb4042443f9116 0x2fce5f985ca9117 0x378a6ffc3d50b95 0x380e3498e018f22) (w 0x32ba702c0551379 0xa246244e079bee 0x382e0d482c89c13 0x383641c860f1079)))))) (q (q (q (q (q (w 0x9e2707c2d71049 0x136c47f4e118f7e 0x94455f4e13928a 0x38566548184957f) (w 0xc6c190821706a5 0x1a2435c80e89c2f 0x386e3478cae9c33 0x654116824702bd)) (q (w 0x384270ec24b006e 0x9541af4e118302 0xd0638d83409c3f 0x20aa38dc4db0cc1) (w 0xb3c3454e21867e 0x33be67787f49c47 0x2372712c04512f9 0x14d426d8e27883e))) (q (q (w 0x136c5c24e298a62 0x38ae12c8244970b 0x2012625cc4b1085 0x4c264fcaa9193e) (w 0x31642dd4e2d80aa 0xd241a28da098b3 0x28860cf8a209c5f 0x38c613182650325)) (q (w 0x64a537ca6f1241 0xb5c3f04e339242 0xd6c1288e358ff2 0x136c3f44e3786ba) (w 0x34ac42e4e398ff6 0x20dc19f893e9a57 0x20dc06c88fa9c77 0x38fe39a8cae9c7b)))) (q (q (q (w 0x1cda43ec41f10f9 0x122a273c4eb09ce 0x2d2446944eb9a1e 0x273a687c3651196) (w 0x335a377c2370dde 0xb945984e419352 0x39166a68a3a9c87 0xb22723c26b0e21)) (q (w 0x8ac4de4e49835a 0x1f4c6098b9b0d32 0x18fa725c0e30656 0x612726c5610aba) (w 0x1cd417082e5064e 0x65416682c89c9f 0x2f0a728c23506be 0x2f0e42d884305ae))) (q (q (w 0x2f4a729c69919ad 0x2f4e32e866107b6 0x1302445c2631115 0x2ddc51d8a5707a2) (w 0xb408e4e5589b2 0x396671d835a9caf 0x89272dcb311b81 0x38c44b4e5d8646)) (q (w 0x398601781189cbf 0x24da72bc34f1cad 0x235470d4aad955a 0x1ab40594e639236) (w 0xbac13f82c48d5b 0x329436e81a684ff 0x7dc2e882249ccb 0x9cc3884225805a))))) (q (q (q (q (w 0x1a2435c80e49ccf 0x56c0b187d881cb 0x37b620e8dec8d73 0x2b82734c0210d1d) (w 0x20ea735c3470686 0xb5c4764e0f9c1e 0xb5c6ae4e6d9136 0x56c4154cb39966)) (q (w 0x34f60ad8d3c9cdf 0x23cc43488cb1321 0x246c46a89909ce3 0xdc0424e7390e6) (w 0x136c47c4e758496 0x88408c4e779272 0x395439b4e7986a2 0x13c094812b0d22))) (q (q (w 0x79c5cf41298092 0x39ee26e8b3e973f 0x352210ac2150325 0x35c0974e7d833e) (w 0x51472087689cff 0x79c49b4e419cf6 0x335447f4e81918a 0x231449b89451076)) (q (w 0x216c06b8a7a99ab 0x29ee46289451076 0x3a0e46081e71265 0x3a1646389bd10b9) (w 0x3a1e45980551089 0x2062226c7550899 0x5843ff4e8982c2 0x24740c94e8b82a2)))) (q (q (q (w 0x202c24e88ec9d1b 0x230470288fa9d1f 0x3a4e47a81929d23 0x1f5a74ac49d1189) (w 0x3a3c20f87f9093a 0x251274bc5310a66 0x201a74cc81f093a 0x13b441d4e959d2a)) (q (w 0x20ac27688ee9d37 0x14c426d8d4c9d3b 0x13b441b4e9f8a6a 0x136c74c4ea1927e) (w 0x3a6c4a24ea39d2e 0x3a7e7518e9e9d37 0x3a8e293895b0a61 0x55640c8155106d))) (q (q (w 0x38a239fc73f13a9 0x3a7c71c890119fa 0x3a144804e299d2e 0x3a5e2be848e9d0b) (w 0x3a7e46380e31201 0x12e2752cc290919 0x29ec49b4ea786ea 0x24fc5a1893a9d53)) (q (w 0xe1c3898ea49d57 0x231c0f389389d4b 0x8dc012812e9d5b 0x3a962b58ea49d5f) (w 0x19c434c86f51d5d 0x15fa757c0490fa6 0x3aac49e4eb18aca 0x2a2e4bf8a8a9d57))))))) (q (q (q (q (q (q (w 0x15474380e311b9 0x12e2759c131025a 0x3ad6244848f073e 0x18ba682cd051169) (w 0x332317cad31ac6 0x30e2569c2c5011a 0x18c42044d63878a 0xf72204c93b1266)) (q (w 0x20c40c94eb799b2 0x35342768d4e9d73 0x3aee0aa8b449a9b 0x19275ecd991189) (w 0x3afe09b813b1756 0x1c62351c3e50d45 0xd0c6e34ec18aca 0x34262908d089b8f))) (q (q (w 0x31925b1c51b16c5 0x14745b94c6584f6 0x896131822496e7 0x2f426a8c2a51aa1) (w 0x60c6834bd18abe 0x2dbe1458b6e9a0f 0x2fca369c55f0da5 0x6045484bf38abe)) (q (w 0x1a0e29286829523 0x28726c7c5211b1d 0x5fc0094a1d8a36 0x3b0e2a886048027) (w 0x89228ec51d1bd9 0x148434f4225868e 0x341e2b08d068d3f 0x2e2228dc51b1709)))) (q (q (q (w 0x107c2014b8582b6 0x1ce1b980729713 0x102649e84091255 0xc2210dc21b0325) (w 0x37441e4ded8d36 0x244453b87c29d8b 0x20da763c90f121a 0x356a0a0c8570282)) (q (w 0x6a45224d5b8446 0xd5e0018356948b 0x198c32f84ed1c19 0x22dc5bc88269d93) (w 0x50440c4ecb918e 0x3b361bc848c8283 0xc2267dccfb105d 0x3b4619a8ecf81ae))) (q (q (w 0x2f72769c6f51389 0x39fc42e4ed58922 0x34a273fc8c7107a 0x6ec4e6855b0abe) (w 0xc2c11b820b0522 0x283c0f389c5173e 0x1b1c3658a010f26 0xcbc2bc46cb81c6)) (q (w 0x123422383790bfa 0x1b2c702432f8912 0x72c0d946cb80aa 0x34a60b088068367) (w 0x4da632cc651a81 0xa145904ed782ce 0x3b6e0b58a349db3 0x301a76ec05916d1))))) (q (q (q (q (w 0xb2a76fc3c51796 0x149c33f4ee1812a 0x3b9602c817a9dc7 0xd2c773c2850635) (w 0x3bae191851e9dd3 0x3bb604f81710191 0x3ada777c491182d 0xc2c14883271cc6)) (q (w 0x21cc4998e83173e 0x19c434d891b11aa 0xbe2731c8c101c6 0x5943fa881905ce) (w 0x2d1275bc1371dae 0x20dc4d98b631daa 0x25fc38f88c11d6e 0x2d8e47d87d30ece))) (q (q (w 0x18fc30f838b0be5 0x4a45ca85891316 0x2e8426184d7088e 0x398c3d685a30e8a) (w 0x13c0248df71caa 0x3a444bd89bf01c6 0x21cc47d8b6310ae 0x1ecc460891b11aa)) (q (w 0x1f4c3b3869912fe 0x2d12094c7cf0f0a 0x4a455785f399da 0x3ac4d941298ca6) (w 0xb9c059461f81f2 0x1abc21285891516 0x12434080030e9e 0x4bc0218055009e)))) (q (q (q (w 0xf6430f8857177a 0x1f4c4c58b450d32 0x2e5406988d510e6 0x3b8c15781290126) (w 0x2ce4958ed902be 0x54441b89f510ad 0x2cc094c13f02b6 0x1abe22886088167)) (q (w 0xd6c3d6c2cd14e9 0x25fc38f8ee70646 0x7e4142832096c7 0x12242488b4499db) (w 0x56c0a888209cc7 0x3ade0a888489d23 0x214a778c503099d 0xeb40644ef382a2))) (q (q (w 0x124459943ad819a 0x33bc3e9898b0e96 0x4f4515805911d2 0x1a6c64d40b38166) (w 0x24c30f8e629937 0xc9c3bd40b38166 0xb9c6de8cad1516 0xd7a30fc97f0e3e)) (q (w 0x1bc21189591c9e 0x147a037c97f0e3e 0x215c77383230f5a 0xb3400a8eec8f5b) (w 0xc8c1a6851f1d1a 0x27c0b88e570236 0x187c03788190fea 0x23ec4d989bf09ae)))))) (q (q (q (q (q (w 0x1a6448d88d510e6 0x262c1ec84d50fa6 0x2d1426a8c25168a 0xec401183ba984b) (w 0x26fc72a84c30012 0x152447d897b01c6 0x2e54197844708b6 0x124c24c8c171276)) (q (w 0x1e943c28c250922 0x2ddc3e786990ece 0x230448d88730fa6 0x25c457b8376865f) (w 0x1eb419743bb94e6 0x2cc42b892b1dc6 0x3f44d98b44865f 0x31c3a047ad81e2))) (q (q (w 0x2c2424484130776 0x20643fa8171058a 0x4bc30f803700de 0x262c34c84d70832) (w 0x3fc3e98e55168a 0x246c46a887311f6 0x34c0598857123a 0x2e543d688c10122)) (q (w 0x3fe495832f0126 0x1d060c280091cd1 0xb841728203025e 0x34f428f8b9b0d32) (w 0x20dc19487d3177a 0x1eb446080ff01e6 0x23544398093172a 0x34c05988571236)))) (q (q (q (w 0x12fa059c129065e 0x3fe3b38b451daa 0x30c17d41298fa6 0xb2c04b81a9054e) (w 0xa2422e8bb5182e 0x2ce059893c8187 0x250a153c7b105f1 0x82c1ad432f8cea)) (q (w 0x250c46d8d1506be 0x2a2c4c0871f09b2 0x1eb64bf8b45168e 0x7e42a9867518c9) (w 0x24023d8c2870642 0xb9470f4c258cea 0x135c26c806e98cb 0x21e446d87fb1d0a))) (q (q (w 0x262c34c8927118e 0x1be3e98b47168a 0x5fc0c0898310c5 0x2564721835e995b) (w 0xecc39b8735195e 0x25fc38f8be51696 0x18ec657835e8767 0x28ec1e88bd30e6a)) (q (w 0x1c7c26d8be51696 0x1264249897f0f82 0x387e5ef8b949a2b 0x281c0d98eed00dd) (w 0x207c2938a770592 0x136446388790c3e 0x24c446d8b4509ae 0x387c3d682cd168e))))) (q (q (q (q (w 0x1d4c0598b630cea 0x387e5a388c68367 0x64c67f82610bb5 0x355c705806f0776) (w 0x207c1668a0704fa 0x21e446d861f0f5a 0x136453b89311252 0x149c5a28b4709ae)) (q (w 0x19d4059406f9c3e 0x6cc059806f0777 0x17442f7406f96c6 0xbac45f8cf704b6) (w 0x230c74a89db0c4a 0x187e1bc88bb117a 0x82c1808e550ef5 0x17ec138835f06b6))) (q (q (w 0x15e431b818306ce 0x25fc38f84930aee 0x18de3e787a70f0a 0x1c7c31b8c311261) (w 0x1244246837912fe 0x289c2b64637859a 0xd6c719872104b6 0x276c26d832b05d6)) (q (w 0x18dc49089431036 0x1244246849d0166 0x1c7430f8675059a 0x3b8416281950352) (w 0x12342238453012a 0x2d8c0378491172a 0x6cc06180b30366 0x197c107877a80df)))) (q (q (q (w 0xcac6098be50c7e 0x1ecc38f84e50c1e 0x2d141ec897f0f82 0x6a412041b39316) (w 0xb94738456d84be 0x83c249849909d2 0x2f943e1835b0cbe 0x183c1958c130366)) (q (w 0x1f0438f88691196 0x23dc0598c2512fe 0x2d8c03788b511fa 0x39c41c585768c3f) (w 0x8a443488cb0ef6 0xd6c126824f087e 0xcac6098be509ca 0x1e144bf871f11e6))) (q (q (w 0xf64338869b0f9e 0xabc6128b451316 0x198231bc8f70be2 0xd6c657863b162a) (w 0x1c7c1958c1317ca 0x309624c897f0f82 0x18dc61283bb1201 0x21a447988cb02be)) (q (w 0x187c06180b3116a 0x1452037cb6300de 0x18fc32f83bb8b0e 0x187e30789ec8a2b) (w 0x1ba2f9c5f300dd 0x1be2f984911486 0x2d122f9c0950589 0x2e5403780f119e2)))))))))) (q (q (q (q (q (w 0x22d231bc06f0126 0x23dc47e89010366 0x1eb20d9c8cb10d2 0x1bc04881b3129a) (w 0x24c5ca41b38c6e 0x20d20d9c06f0366 0x2e6c0f38ead16f2 0x18de2938ecb0e0a)) (q (w 0xdc73f860f0a29 0x7741018245139a 0xd6c147824b0382 0x1c1438889591736) (w 0x1f0434c84191c9a 0x3b2c4c5871f0f66 0x57c293897f0fa6 0xabc07c80f30c6e))) (q (q (w 0x6cc55780fd01a6 0x91231bc06f0166 0x17a42e0848f081e 0x3b640fc8cc90126) (w 0x3f403785550c6e 0x37dc73f45e980de 0x3b2412b88db10ba 0x1b440c286d30dee)) (q (w 0x1ac101828f05ca 0x2e6c4ac871106b6 0x393433387051a9a 0x1f0434c84d507b2) (w 0x262c765871f0f66 0x32b44bf87d3168a 0x3e407985a30a4e 0x6cc55780d30126)))) (q (q (q (w 0x6ce03786370bd2 0x6ca12bce270fd1 0x1ba0d9c0b30cea 0x17a62a981b3134e) (w 0xf1a31bc9c100dd 0x9142f785bf0816 0x167c12d85d103ea 0x6a41b983751ada)) (q (w 0xb2c30482a913aa 0x24404989a7058a 0x2cc03786370cea 0x2c2231bc1b30bd2) (w 0x24c30482c50e7e 0x17a431b86750122 0x1be059806f0366 0x6ce0b181610fad))) (q (q (w 0x146a2f4ca9d1875 0x21744228a9d0656 0x19d40a8884b10b2 0x2cc5c08ed90c6f) (w 0x2d5237bc9c100de 0x2e047458e910512 0x1bde4e086f700de 0x133239fc13f14a5)) (q (w 0x25c426a8b09077e 0xcac3e1845b1486 0x2164422867510ba 0x2cc76c815110a2) (w 0x1bc37b873f1d16 0x117c1448c0e8f5b 0x1cfc7488e8b0f5a 0x3a44079806f0dee))))) (q (q (w 0x1bde03786f70e7e 0x143a3d6c5491ac1 0x299c2f449cd8faa 0x25c223815110b2) (w 0x3bcc67682851dd2 0x17a67488e8b013e 0x1bc37b8b810c6e 0x167c2f746378166)) (q (w 0x464287837107d6 0x36dc1a8802d0446 0xb1422b81a905d6 0x1ec414480970596) (w 0x98404f86370cea 0x2e0474589951d22 0x1bdc037813f0a4e 0x4578166)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(9,24846642993039092099235815724867576661325478240270),(14,109962371203209),(20,386605299826214757733571640212996262854666),(43,193138595101796550231355113478),(55,74961887142606173998137376),(57,1008923428546789520),(65,62871780364736984255660168),(80,959382181297471641),(89,9150666050926625431646),(91,1835103),(92,12215115830),(97,1117026310533013658),(114,163425615864568328805763072006),(127,129660873245408227255123994),(129,11031603344631304355874),(148,3579091739248267886618),(153,9335106446426121814170),(160,1080950782457741345),(170,1080949682677227553),(172,113808983597131),(175,11677712430),(194,14905419600110310195234),(198,136351858401432),(210,10847144907794660253719),(211,10847144912192706764806),(216,1040455772025569327),(217,83572548182049),(219,8486511180284925698087),(223,891425031574011810672575840326),(227,96218677321870),(230,128104850071694),(246,10994520702001000833034),(247,10994736874783114616842),(248,10994736881380184383498),(266,1026919682966642856),(269,1067478468093370536),(271,129206173704365),(274,8892389092256384262289),(284,11585118260682304167978),(287,792729752825061391),(289,792729752825872427),(299,8043708236831950323793),(308,1080963428250878096),(314,1378133375436881971),(315,1378164161762459699),(316,1378164162030895155),(318,12349530293),(319,133602945179801),(331,8043600130098720235574),(334,1878064824006098994),(339,423369154452783121),(353,1040432681274720431),(372,614054529363309102598229131288),(379,136351858475160),(380,1441182670238515217),(407,133057081213042),(416,2515266397298923014271456770277404),(427,163425616602537183590800769030),(439,14794739153262386675778),(446,1468216364308684806),(447,1468229558448218118),(460,481935193277063182),(467,8265136760399987286172),(468,114910240563337),(470,6789158511833712328848),(472,247615514018881117783834509318),(473,93547158588536098905307678843261641297928318999609376),(475,16711950546),(477,1085481871217631337),(478,12175328519691929477130),(484,1053962723422486682),(494,423364756406353958),(516,916151800548492188690220367922),(534,1026944424327389391),(536,13651113095330338922551),(541,1085492868750647441),(543,52174511276858908223245567086349860904),(544,8892344068353730928655),(546,96768768688143),(549,185823505580115),(550,213862662701139),(555,614087780763781117067200831582),(566,212523165492200682788326650029407069528578917757329434),(572,1135041812513841332),(579,1026936177453219993),(599,16711803081),(603,1026944424662892697),(627,123314123386407213708361757),(629,100953275877068982710779918),(631,2028478672963555933725056765018140),(632,2515266406971510306941989988876316),(637,1139536064883155144),(642,1026944424931295389),(645,1139536064882999453),(649,1135030266232520860),(650,63145956582544446563000423175684816956),(651,1135028616763613340),(653,563013731606028348),(654,12987052816778924777545),(655,53330340937759),(667,129207784546474),(677,194620672491619),(678,194621209362531),(679,194621209395299),(681,15705358563),(682,16242229475),(683,16242262243),(694,1085468127255675049),(710,1621353597059530792),(711,1621361843598065704),(712,1121528813870399695),(713,1040418382992457758),(715,1058466322915647630),(716,1121523315976298665),(718,1080992019110232231),(719,1117020816129196200),(720,9150666051479267631279),(723,63145347823023719496319548222385512474),(740,1819514179955556396),(741,1639378441399271468),(746,436900844592824345),(747,1085481323207401670),(749,8892375592454766067885),(750,1135039063399416012),(751,1135039063399415980),(752,1080994218401956012),(753,1135037413930401964),(754,1135039063399170220),(755,927828394320977935),(756,337600321797860703190213199915060730511393),(757,9150593983438795636888),(761,14161477815),(768,9335146991469098057834),(782,13724918087124272185396),(783,2535600816706162270679768838406176),(784,921139219441970303187357696050),(786,4243233078744483151910),(787,9298212923638247186507),(789,114910240571529),(790,1058472916629209118),(791,136355885498548),(792,1135040163111444597),(793,1135043461982617780),(798,70124486732194071539032209),(813,4888496507157277491996741264146464),(818,2213825487468602064910),(819,1058466873409683663),(822,136355885326525),(824,3539038),(832,1751936541212622854),(833,355810211233259542),(834,1769950939722104838),(835,297135835857880420980431011864),(836,1787965338231586822),(837,14315123789751604543522),(838,282280554242613596177798856738),(839,1823994135250550790),(840,1842008533760032774),(841,15089887040847405711394),(842,3449143),(843,8892357580805170086086),(844,3514655),(845,3547451),(846,1810645),(847,12765628834750780792858),(849,128657693171867),(850,3481873),(851,3514641),(854,1765440742353985542),(855,134156727787698),(857,3514649),(858,3547417),(859,3186971),(860,85771571437601),(861,3318043),(863,3416349),(864,3514653),(865,3547421),(866,3121439),(869,2312459641490674747247342876098591),(870,2213875032012842336282),(871,13208413748962376736809),(872,14499591230488700059682),(873,32947139636544433371283490),(874,14794739135668052885538),(875,62476170260686008290953803965177364546),(876,3187043),(877,132503365976118),(878,3186983),(881,3186987),(884,3350827),(885,750248187656471689896833310734),(886,1008892086827352125),(887,36572035410396463296200718),(888,2482270),(890,3547439),(891,74961887142635312666910814),(892,3186995),(895,3350835),(896,3383607),(898,138548934582331),(899,11437499272096421175334),(901,3547447),(902,1040456872946712730),(903,128657491878089),(904,423371354281492506),(905,15369625702),(906,93698170950993854387904562),(908,133605965389978),(909,14020088509750865256508),(910,136355079839911),(916,3547457),(917,3187015),(918,247613398103517356855681695750),(919,14647165200672710262850),(920,3285329),(921,3318091),(922,14942313105852063088706),(923,15052993570294320398402),(924,513466439257718867),(927,14698143777),(928,2028404384168011874736454016098319),(929,3579064710499651502097),(930,32039412254177977467748358),(931,3383631),(932,3481935),(933,3514703),(937,133606099312814),(938,3187027),(940,127008895525006),(943,1139513522008596634),(944,3383643),(945,2842911),(946,492728548786953075409384194062),(947,3514715),(949,111838108835827811588194388),(950,1441184320109936669),(954,3514721),(955,16617155289764583561958767352223170594),(957,2454431560583041301546289728946210),(960,2089261520731074994070952180129809),(961,1026940026213752974),(962,3449191),(963,11585073225236054728730),(964,134156727894235),(969,3416427),(970,3481963),(972,1441249195926708280),(975,1053945129088696474),(976,128657021952174),(977,1441184319573041169),(978,3416435),(979,3449203),(982,109412029908202684592807978),(984,614091710621456779331247661210),(986,3088737),(987,123709622050970),(990,20771357884727134605634768046089519118),(991,1382641371768242182),(993,4612231017210527318076),(994,86441664338046867269173273),(996,129207382008015),(997,3383667),(998,563013732344250460),(999,3440734),(1000,3473502),(1001,3506270),(1002,133605831188693),(1007,932333094467485841),(1025,1630397080533745738),(1056,1058466323519676623),(1071,13318999609771288756258),(1086,37782510941178460310331409),(1088,8117553796213210562703),(1090,11806479189566281744401),(1091,1630361895557636173),(1092,13355924648406880313355),(1093,72845455256526777952116878),(1094,102815075917981),(1187,133605361385670),(1188,125359158403281),(1189,113813011112078),(1190,12282380345),(1191,3383583),(1192,2629919),(1193,11843233051280771596310),(1194,8264979067335235330075),(1195,9150621011629736509529),(1196,51681073430560),(1197,1117024664016846937),(1198,10551947470165694996502),(1199,1058459725644046478),(1200,932357836364963985),(1201,157783677075488),(1202,102816283074587),(1203,3449209),(1204,207261968826400),(1205,9298167934925336166493),(1206,16980508768),(1207,1990854),(1208,125358889861273),(1209,3383599),(1210,299616551934922587820161171488),(1211,1585320401054597151),(1212,133605831123122),(1213,3468397745861227175958),(1214,423355959239426062),(1215,3383390),(1216,544999332895195192),(1217,423370803921633306),(1218,29319698112917294823981078),(1219,423388948615282714),(1220,1094503917571096746),(1221,436900846807679008),(1222,3383611),(1223,12617998506),(1224,2028448957264014187371642338213922),(1225,3481959),(1226,123155906691105),(1227,1094501165839081646),(1228,74962256293719262832951494),(1229,133605428519114),(1230,10551893412126692425745),(1231,7600896314770914394139),(1232,8412692695292820635790),(1233,1026937277300465809),(1234,1094501717138530487),(1235,16309305499),(1236,3547423),(1237,1058448728514674830),(1238,11142297321521979711530),(1239,133603213639863),(1240,1094478076094898346),(1241,1080983767806124125),(1242,131951864815675),(1243,133603280773279),(1244,13208693013371295645766),(1245,120960977617055),(1246,10551947470165694996494),(1247,10551974509357457203214),(1248,126456119541915),(1249,14020088509751536091181),(1250,11142315338119512449038),(1251,1058460825156141226),(1252,981898531575742554),(1253,123706803478673),(1254,76171292771278136769462476),(1255,1396182408629731366),(1256,23879015370781403396653070),(1257,1441220604195176496),(1258,1135043461982617785),(1259,1080966175754780699),(1260,106390084249006641569333277),(1261,8892366596800853450951),(1262,10551974489564368805902),(1263,2629947),(1264,37782510797050629058805791),(1265,1085496717980573866),(1266,1044962122311065775),(1267,132506184548448),(1268,28411970586423007132172302),(1269,3121505),(1270,309520072249205632218914324512),(1271,123705729695897),(1272,981868288160776225),(1273,123707272953910),(1274,10738720925),(1275,4464548966684787441689),(1276,3121473),(1277,37783396492986987569217565),(1278,240188780772735502628699062304),(1279,2842939),(1280,3416379),(1281,2580767),(1282,86322065391674),(1283,87421711761561),(1284,100062068129825),(1285,127007553347786),(1286,264949393987766175309473579014),(1287,3481903),(1288,1693419988130242616),(1289,1622171),(1290,56523849801454888566390798),(1291,76171182131347188388020378),(1292,4464634531777025081376),(1293,2629943),(1294,8458542304514273450104985848602655),(1295,2547999),(1296,3800452647788931833870),(1297,127005875388591),(1298,1035928531287408799),(1299,3416445),(1300,1117015865104793657),(1301,113811198828698),(1302,932341891634380959),(1303,14315123807345938333762),(1304,1135006073687965820),(1305,103366643802285),(1306,12550668447),(1307,133606032556210),(1308,16309330098),(1309,436900847076114464),(1310,67705675492935473878532126),(1311,29319919527920163138961440),(1312,120409073901710),(1313,1794264),(1314,8670811988390934077609),(1315,1062978718233223343),(1316,123615100291544634567647238),(1317,3652689537967054733318),(1318,103366643630131),(1319,1094504467595583658),(1320,2213825487468333629454),(1321,14698152095),(1322,2892111),(1323,3416411),(1324,1094503917571162290),(1325,8634058125577939419334),(1326,563001633689305117),(1327,1035930179346415677),(1328,1135035759427665981),(1329,28411823012470417455759374),(1330,8633787858466026315806),(1332,8634085096041432768608),(1333,1135011021960085660),(1334,1135011021960126620),(1335,15369650290),(1336,1769685),(1337,1745049),(1338,12550865079),(1339,1135030266030686301),(1340,129206173802669),(1341,6369300612286688061334925932847151),(1342,209460992081952),(1343,4612208486565724749856),(1344,4612208486565456117789),(1345,3948026603128125538351),(1346,8486484158686758821927),(1347,31131906138136776894717966),(1348,3039543),(1349,544992735825428536),(1350,102816753819802),(1351,15705333971),(1352,2028404386284037923462673126735878),(1353,247607957051759260403119505414),(1354,29319698112943136233275424),(1355,9150427335406826897560),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1359,102816283836477),(1360,11142315338119445266446),(1361,563001634427650090),(1362,13651153631026661179442),(1363,1053944579131490446),(1364,136349642858551),(1365,8412701700842472407194),(1366,9150639005139001606187),(1367,1794137),(1368,14020088505352482938909),(1369,14497235015),(1370,1085492868750647503),(1371,13355929156954310008879),(1372,1062978719844098255),(1373,13208332681418425950255),(1374,3121467),(1375,11806461172968749006865),(1376,1139543212648317098),(1377,8670996655768945770638),(1378,8634112156677162000526),(1379,1908937),(1380,1058448728581857422),(1381,16979836958),(1382,1085490661941551163),(1383,127008090243279),(1384,14698496187),(1385,972878686864015513),(1386,136901480038553),(1387,120960977617083),(1388,8634058125027915120782),(1389,103915594293390),(1390,19949416053143706691256326),(1391,986391134678106271),(1392,810742502202261534),(1393,76171477315281164759933111),(1394,12550660238),(1395,945857637244936334),(1396,4206308054953573843016),(1397,9298086821201158496334),(1398,1116980129165148250),(1399,7416487435123968778406),(1400,131951059410991),(1401,131953073455153),(1402,1026944424193155276),(1403,14497210569),(1404,15101190345),(1405,133605361270938),(1406,127008895623322),(1407,1026944424931451080),(1408,125359158345932),(1409,1040455772629549230),(1410,125359158345937),(1411,936862535503962271),(1412,15436759246),(1413,1720521),(1414,120410617782426),(1415,986391134476787871),(1416,125359426838732),(1417,299616551934922590019721297952),(1418,122408351372412926619615298),(1419,972892432369975455),(1420,972892982260392139),(1421,8560329705972183711912),(1422,1085491219147604166),(1423,126456253759655),(1424,126456119574702),(1425,125908712800351),(1426,1042418959786412277014991396902),(1427,133603213631654),(1428,1094477526070542490),(1429,1418702609883824188),(1430,16309248216),(1431,1139539913039519898),(1432,15089999657227509891106),(1433,100953275647418388070400079),(1434,123707608785049),(1435,1058466322915647686),(1436,6715263390866586460175),(1437,12765709902292852490266),(1438,133056142303399),(1439,104576031414278396255133725),(1440,309513421755047010233657466894),(1441,4612231017210527285304),(1442,436900847076180000),(1443,563003285842886688),(1444,481935743771099215),(1445,563003285842837578),(1446,8634067138824709456076),(1447,232749654376493142173167042574),(1448,1441220603993653277),(1449,109412682498185),(1451,134702725243050),(1452,8412665670396320243912),(1453,515043509127709532471063355532),(1454,15503868111),(1455,29319845736440270149648410),(1456,1013413832088191132),(1458,1139539913509396685),(1459,15100985398),(1460,87421443252366),(1461,9298253512116429856951),(1462,986376289995956366),(1463,1099011915446182062),(1464,1085494518957400233),(1465,12987052816778052313120),(1466,15348127970173423124512),(1467,3407966),(1468,4612122919274195189789),(1469,1630427866859126826),(1470,133605831123154),(1471,623996742166823858302160109778),(1472,10671570977),(1473,15100919854),(1474,4612122919274195386397),(1475,8486434611399444660383),(1476,100948885029553636389298190),(1477,423369154989801494),(1478,436900847076179993),(1479,123616539322239865447612450),(1480,1035946675645563080),(1481,1967626492089843368627883596832785),(1482,1720409),(1483,544987235649716256),(1484,2515308503280075497729613917339700),(1485,423371354281426970),(1486,16712114386),(1487,94904624852840169098043423),(1488,12765561280205473407007),(1489,1058466873409683661),(1490,100616455323807),(1491,9298276039463033012434),(1492,8707921672962785788108),(1493,15503843483),(1494,8458366497383650343857979038072858),(1495,8117414155484147163281),(1496,101167351988383),(1497,15436832974),(1498,16308961463),(1499,12281389107),(1500,120960976576539),(1501,16309346511),(1502,423355959239458838),(1503,100949106390483070995275783),(1504,238048294404128),(1505,74960116142570261306408990),(1506,1121523315976560825),(1507,7708172398800109287982643586490397),(1508,114852565067372739238002739),(1509,9298240006267967611082),(1510,76171292834334579537576138),(1511,12349530163),(1512,32947139672586426409041964),(1513,63140865388218089759925032312006836290),(1514,259998239548003133278107533346),(1515,32947139645564276338409478),(1516,1666430276203339874),(1517,120410079993883),(1518,1769555),(1519,126457998663854),(1520,990895282853224588),(1521,1720391),(1522,1441220608355901472),(1523,1094503917638443174),(1524,113652309244507546731610184),(1525,1135043461982617789),(1526,1666456664415027250),(1527,1094504467595583690),(1528,15503917257),(1529,37480722140563735033741346),(1530,1441205211099496473),(1531,120960977617053),(1532,139104530219221),(1533,132506655146185),(1534,219909976653907),(1535,1094503917571219669),(1536,127558852616358),(1537,73450951463264434129682638),(1538,1085496717980950733),(1539,14765744330),(1540,133605428519069),(1541,133603213525146),(1542,226503153811488),(1543,945853788820029593),(1544,12349530267),(1545,563001634427633696),(1546,114852565094394337404878905),(1547,1990872),(1548,120960977158219),(1549,1094477526137757862),(1550,2434178864865468816020628893401122),(1551,170157800778040556971716553478144728039458),(1552,1026942225773822109),(1553,2150183021712667094620374800023562),(1555,1247046469598402444111371694857564723497525701960879218163743306932296),(1556,74962256293719262833090758),(1557,136904500256972),(1558,1121523315976560841),(1559,1026944424931451097),(1560,1441220604195176480),(1561,1049465721267355831),(1562,14765744285),(1563,1441220604195110944),(1564,1058470170803519662),(1565,522480785271013458),(1566,12550856870),(1567,1135041812513849533),(1568,102816686727349),(1569,37782510941183409924735008),(1570,10738720795),(1571,8966176069101918019757),(1572,133605831172274),(1573,7600878300365559554063),(1574,2028404386888390116774549011906566),(1575,127008761307302),(1576,1094478076094898330),(1577,932332544577454225),(1578,127558852821199),(1579,1612398074918617126),(1580,71335294353922738880110792),(1581,1040456872476901575),(1582,125358017413273),(1583,247603725700719154157431570448),(1584,15503917263),(1585,747805852612901954708832616486),(1586,1441218403963764753),(1587,8412701696994047139994),(1588,13651153627726985224245),(1589,297140974714950986839901093940),(1590,1026942225639629000),(1591,14020088512500852293692),(1592,1622105),(1593,127005942538415),(1594,133605361270971),(1595,15503843417),(1596,977397131576467658),(1597,1058460275534569670),(1598,8634116677870720508108),(1599,1067478470241165512),(1600,8117414171977224265882),(1601,37783396492985339107278880),(1602,133603280773274),(1603,7969898751338826858641),(1604,8154447287659232092358),(1605,232749654376493142173167067150),(1606,990894734506721437),(1607,12214796342),(1608,57128644878783260614418486),(1609,10671595673),(1610,6715177846116119674934),(1611,15101116569),(1612,16980033590),(1613,130872714015405558066536474),(1614,117570471193471488694116358),(1615,136351656902713),(1616,12214829110),(1617,14020966716625668972576),(1618,14315123789751940145186),(1619,1058448728716075162),(1620,122407096840658888262115334),(1621,1639378441399312428),(1623,14905419600110645796898),(1624,102816485294234),(1625,9150404814659709632569),(1626,13651153631026661310546),(1627,132503365746742),(1628,1085463728873414798),(1629,1058449279075868826),(1630,1035927981598785678),(1631,124807925784691),(1632,1058470171944542378),(1633,1044962122311000233),(1634,12214255646),(1635,1666447868322136114),(1636,8670987648019868377263),(1637,28723388447),(1638,62871485144761566481203340),(1639,128108541165735),(1640,1040428282691272873),(1641,66498447071048940483936400),(1642,6369300612288459218998474782474287),(1643,10551947455322220896270),(1644,255045873673483133110347685898),(1645,134156727582907),(1646,1085497266527871025),(1647,101716571013289),(1648,1769651),(1649,139100771688618),(1650,125358487208136),(1651,16980066362),(1652,12483264570),(1653,842269349196808334),(1654,1058448729051619482),(1655,1080977169931051089),(1656,1135026963334570077),(1657,1008893738108059706),(1658,123705729687694),(1660,7748560353097772302479),(1661,9150593952648576835612),(1662,9150566928848098377817),(1663,136355080093864),(1664,15101018170),(1665,12483035194),(1666,8265123232005697019962),(1667,37783396502000237560561704),(1668,12322906976431257542726),(1669,16309338318),(1670,842273747377537167),(1671,1053962165746786371),(1672,927837191421509776),(1673,9298248997517256466510),(1674,11419330881028531043218062411377556080211228114976),(1675,9298248963432396005392),(1676,8486321992267675230262),(1677,1058470170803527855),(1678,120410080772283),(1679,16376553650),(1680,1026944424327389329),(1681,1085496717980590253),(1682,990912328639144093),(1683,126458334396616),(1684,837753100084658209),(1685,9298140884736309698590),(1686,1085496716705767622),(1687,1094503917571219657),(1688,132501755133982),(1689,614090803558139179633424580776),(1690,5030631863957386563715866889134251),(1691,119861063303371),(1692,16309305522),(1693,9298276039463032774834),(1694,436900844861259805),(1695,1080994218401956011),(1696,9298276039463032750258),(1697,68917073743777711762178193),(1698,10671570959),(1699,111833718681875605451677746),(1700,13208386729564038815782),(1701,128106460790951),(1703,7600761199081552486428),(1704,12685074613),(1705,8671001163217602461900),(1706,15436726451),(1708,8707921672960638042284),(1709,76171182140359338062487722),(1710,1116991675178483832),(1711,932346290217803935),(1712,13355924648408021327914),(1713,8670987648569691291822),(1714,1058442681200779430),(1715,1135037413930393772),(1716,1026944424931434653),(1717,76171477310752275358351477),(1718,124806650757288),(1719,8412557571359201657000),(1720,9150566931049000927325),(1721,9150404784419448447030),(1722,8412728727938801459403),(1723,129205234262191),(1724,123615100178952994481725446),(1725,123615100178952994213257226),(1726,990912328102273181),(1727,68915671624569631903293594),(1728,9298240006267967250602),(1729,8523422685585540047020),(1730,601692660903777071975251804186),(1731,11437499272096421175318),(1732,8375664084311025746090),(1733,1139513522210095258),(1734,1974367),(1735,409871001766641678),(1736,8486430115490425069607),(1737,981870484633411611),(1738,8265123242997524987979),(1739,96768767647783),(1740,67706708771828323725033504),(1741,711654509138894875),(1742,113260301639771),(1743,69518842685763405895426071),(1744,1008905284121591904),(1745,1035926881885814886),(1746,9150620988537844391975),(1747,133605361328329),(1748,411077715929231053555777641852316439298054),(1749,1135043461982658745),(1750,76171477315276218501111986),(1751,1085496717511073962),(1752,8892393620597305114769),(1753,1441184869798633497),(1754,8265069139324829949967),(1755,41875225666782005104206695762565955729),(1756,594274089419844137426158207116),(1757,1099011913835569335),(1758,1441218407722090521),(1759,309521584144439989844023279688),(1760,123315045737123898500644930),(1761,1085494518957334697),(1762,103366643851418),(1763,12550840477),(1764,74962256293718159898493070),(1765,133605428519099),(1766,788217906391629969),(1767,1914089222441812010),(1768,1085496716705767594),(1769,3579091739247462580241),(1770,96768768655375),(1771,117570471175457090184601610),(1772,57491423260008848801965767422439391258),(1773,10884029392041627942946),(1774,960671695881713977011655163933),(1775,3579091738697773875229),(1776,108807751456825608640258088),(1777,108816532174561988472799270),(1778,886472062527993705985995104297),(1779,11437526291494759424041),(1780,170157800717126471842226497721177003540511),(1781,16616688732437931716369072554770653190),(1782,1950091627960090650),(1783,213862125977699),(1784,226503422312496),(1785,4125806661722910743014263376384913609589063714),(1786,549957784193497929607120731413282958934050),(1787,14942159963120948469775),(1788,11142099159290017587238),(1789,104576031414278396255363103),(1790,1062978718233125037),(1791,1639378441399263276),(1792,123323642009937538569273382),(1793,59485386955573298366970991795922845730),(1794,86441553765684210439553055),(1795,247607957051781782249547227151),(1796,133605831172279),(1798,9298248970029465772060),(1799,1116992773615460380),(1800,34456821090472030252384262),(1801,9298276025712023183453),(1802,16617195810009183558124995084640542726),(1803,9298001285247925452954),(1804,222849156487367541195838406662),(1805,247607957051781782249547055110),(1806,51680335159311),(1807,76169189261416255499747360),(1808,927827293534535741),(1809,117269494108169190139822114),(1810,3468343687822224572433),(1812,58491143595840572172175143682689450016),(1813,788225053955334286),(1814,86441664446142054620454934),(1815,9335061411529963667552),(1816,1085492866602901649),(1817,1089970077414260850),(1818,1116992772810154000),(1819,96723215973965194959642656),(1820,9298140877039728304144),(1821,138554572505149),(1822,1080983767805583387),(1823,2028448957264014187371642673815586),(1824,32342344752912628957028366),(1826,623984044792762604866423717920),(1827,806196014372839450),(1828,127005942538409),(1829,37782400260703023943385119),(1830,206716307021912),(1832,96725208226775977787916302),(1833,15827716260403152658446),(1834,3579091738697572548634),(1836,11807051246232075173920),(1837,2535548817784198423396314847182882),(1838,8707655931444491026493),(1839,6863008500583537827867),(1840,66498483964537087903039633),(1842,16949685320931284633034605010952142854),(1843,4243174508307478405146),(1845,6973711525362110013470),(1846,1117005969499996217),(1847,927827291655487521),(1848,539769061058762446553242501160),(1849,72538648572195291275821096),(1850,7674566190327541407759),(1851,9298212975316300472413),(1852,5111711970866114490478215791067284),(1853,104576031436796394391986205),(1854,108203104088588605979025455),(1856,9150639005135377129515),(1857,1080992565912002603),(1858,708177872841491411418101317646),(1859,7600896314764337471503),(1860,131951596675105),(1861,86871619936289),(1862,131953476337832),(1863,9150512885652569923662),(1864,86871888371745),(1865,981883686357368922),(1866,9150422813660022513722),(1867,127008828440743),(1868,9298275989428407902297),(1869,9298275991627162722397),(1870,9298086840441269624910),(1871,9298140900131283918875),(1872,1135039057962475613),(1873,871584749912845576394383261728),(1874,1117024664487215311),(1875,9150593986187239162008),(1876,6369300612288459074867893543829551),(1877,76171477310785255472037944),(1879,3468199575932750782475),(1880,127008962789574),(1881,47524322924691855586246767918727815190),(1882,1117015867118993560),(1883,927828391167115297),(1884,810742502202245148),(1885,72541305245629223845724248),(1886,74961665795205130460020768),(1887,1040427182172922000),(1888,133606300934298),(1889,1099011915513651410),(1890,9297861642867312123931),(1891,5111781311527983705351631355494460),(1894,1769543),(1895,11584825526706189361181),(1896,11585118260681968443421),(1897,15975362285431414972430),(1898,729171),(1899,87421711761553),(1900,126456388051118),(1901,102815008759953),(1902,96217938993297),(1903,9298240006267967594703),(1904,14161469606),(1906,67706302984011993777897615),(1907,103366643867802),(1909,103910358843423),(1910,828748653367795848),(1911,1990745),(1912,1139531116342124698),(1913,1035914782559707169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac09d80590d71 0x1740434637827e 0x2c2453989db018e 0x984162848f0912) (w 0x1c742b38db093b7 0x123c58489db0596 0x17465c471d84c2 0x244049871c93b7)) (q (w 0x115c31b8e8b132a 0x1bdc037813f0a4e 0x54442844578166 0x1cfc3d885e88c6f) (w 0x2cc03786f708ae 0x1c7621b84148bd3 0xcac28a84371611 0x9847788a9d10ba))) (q (q (w 0x21644bf87c10f66 0x26547488151108a 0x17a405986f70a4e 0x116c03784570e7e) (w 0x145622b8aaf08ae 0x145422f8289012d 0x1cfc7488e8b013e 0x3a44079806f08ae)) (q (w 0x1be03784570e7e 0x221422bc6751289 0x4a228ac8c51126 0x59c41d84dd01ba) (w 0x3b6446285150ff2 0x2e04059897f0e3e 0x4a6037813711fe 0x2efc202838d0761)))) (q (q (q (w 0x262c3a584d71712 0x248c43b87d31476 0x1fe420f806f125e 0x4a4515805911da) (w 0x1bc47f813d006e 0x16c5d941299702 0x25fc38f85150ff2 0x4a45c080b31db2)) (q (w 0x262a28ac06f027a 0x107c0948b81155e 0x23b409e80590ff2 0x4a603785151456) (w 0x1456500832b1439 0x3b644628e4b08ad 0x216c0a880b311fe 0x17a603788930252))) (q (q (w 0xe042668c2114f5 0x16c424783af0cea 0x24dc556854908b6 0x25042aa89251ac6) (w 0x2ddc3c986710d36 0x3b645d9892f1126 0x17a403781290166 0x8f43c145e98ea6)) (q (w 0xde418b848f091a 0x65428f86250646 0x29d461e8937059a 0x1bde492828519da) (w 0x1c5c1ad8bb70611 0x136c07f87538e4e 0x38c33a89450656 0x54449786f7118a))))) (q (q (q (q (w 0x2cc2f4812910b6 0x3fe03788ff1282 0x3b9c462832b08ad 0x17cc166851f0646) (w 0x216c05980ff1612 0x17a4061806f0252 0xf145558b368187 0x212c29288dc81ff)) (q (w 0x52440541299b3a 0x215c29288e88bd3 0x23ec29088e88a4b 0x1bde33d8ba68a43) (w 0x148e47d852310ad 0x2bd2314c6290d5d 0x1abe213842d08a2 0x34e23d8c4a313a9))) (q (q (w 0xa140994a678512 0x2be46728af48267 0x2aae58c84ca94f7 0x2bd61df891d14f5) (w 0x2c2457a8539180d 0x2bd605b845b1486 0x33845904b198a46 0x2d8e51587b716ab)) (q (w 0xb2c2a081a9170d 0x24c04884891642 0x148458c80b716c6 0x2bd605b867d15ea) (w 0x155a58cceb11851 0x19f44cc4b6392de 0x12a45888c7b16c6 0x1c4c1c38c610956)))) (q (q (q (w 0x266657a856b016e 0x14925b1c45b15ad 0x1edc5214b879332 0x14845c380f9016e) (w 0x24c09b49999332 0x26625dbc489170f 0x290a4ccc0b70cfa 0x30964cc80b70a7a)) (q (w 0x2c4463041298252 0x109c2b58c298e26 0x2bd409480b71332 0x2b3e2288ace8253) (w 0x348475f81af1749 0x266405b84a30a7e 0x14fe5918af50252 0x2662094cb870251))) (q (q (w 0x14fc24481290a86 0x30a2094c0b7184a 0x15ac05b8129084e 0x197a094c99915ea) (w 0x19f4292453f94fa 0x24746ba4525816e 0x31e42654999816e 0x14946c689990997)) (q (w 0x247458849999486 0x24742164a7d816e 0x10cc53e8aab089e 0x2dc2928999084e) (w 0x148e6c68522885b 0xf04588442d885a 0x29f622e8ba69333 0x36945284aab8aa6)))))) (q (q (q (q (q (w 0x251441d8893067e 0x24741bb4af58252 0x19f429c8c890702 0x149405b84f309ea) (w 0x14ec2164525885a 0x31f2216c525016e 0x148a292ca0b07ca 0x1f5453e442d885a)) (q (w 0x67c4e745238aa6 0x148633e85208a77 0x15045294a7d816e 0x2dc290842d016e) (w 0x2c8e13789ce8a43 0x290a5c3c60f0a7d 0x2e42290ca7d0a42 0x11545a64a7d88ba))) (q (q (w 0x14ec495445586ea 0x38ec53f453b9152 0x3dc5624b4d8c62 0x10b4094805f1456) (w 0x2dc2a08c16958b 0x23ec2718b4c984b 0x19dc33e8837127e 0x2aa4612893d016e)) (q (w 0x19f409f816902da 0x2dc094842d0172 0x10b45d587b6969b 0x117437b4c25816e) (w 0x305c2518c250aa6 0x1bde05b86770a42 0x30a65a68bb70859 0x19f433b86310c85)))) (q (q (q (w 0x57440c4c79816e 0x19f4579835f0fea 0x4ec2164c7d816e 0x1eec3948c7c9913) (w 0x10b405c8aa918f2 0x5745434c798252 0x20743fc892f1126 0x322401b805b18f2)) (q (w 0x12442568ac51552 0x1bdc2ab8ea51852 0x10b405c867d0a42 0x1bde5a680b70252) (w 0x2dc58383c114f5 0x2e1c44a4893885a 0xc6c50a83231122 0x338407b8af3027e))) (q (q (w 0xdc02d85c30a8a 0x104c2dd8c391796 0x19f433b842d0782 0x22566308555016e) (w 0x2bd250aca7b016d 0x2cd45798aa9112a 0x104c61c803700b6 0x2e44498a150782)) (q (w 0x4dc0b4813f0252 0x305c2aa84890126 0x10b433b867d18c2 0x2bcc4fd4893816e) (w 0x23d449289211252 0x224c515816f1062 0x24c09b813f02d2 0x19dc2168c170912))))) (q (q (q (q (w 0x297a449c0b70cfa 0x1bd41ac8235033e 0x1e0449743598e52 0x21dc46c881d0ff2) (w 0xd643dd86431182 0x3ac04886090c1a 0x10b405b8b83146a 0x28d461c435995e6)) (q (w 0xde424183590aaa 0x104401b805b0f6e 0x19f44cc8c89160e 0x2aa461285410922) (w 0x148437b8893095a 0x2dc094842d0172 0x4a605b867d123a 0x35d426543599486))) (q (q (w 0x19f448e8aff06b2 0x4a629080b70252 0xf2222fc45f1375 0x12a41ac44cb88b6) (w 0x223a094c0b70252 0x316c4a343598a76 0x2dc33d81288953 0x14ee2568bb68253)) (q (w 0x247237bc3cb082d 0x150c58b47818cfa 0x4a405b842d0a7a 0x1a7c48040b78a42) (w 0x2402094c93911de 0x2dc5e1442d9d8a 0x5340a187d88a43 0x21245a488548a87)))) (q (q (q (w 0x38c25f47bb9096 0x1143fd488f816e 0x225602a8a209127 0x237a494c32b0a41) (w 0x54448449479d6e 0x28560a8884a9377 0x20b24ddc9bb10a9 0x1ff252fc84b0286)) (q (w 0x171c60e4a7b8292 0x704439891b08ce 0x328c618871b0cc6 0xed425e8c430656) (w 0x1dbc3b087790e52 0x2dc2988771144e 0x2a1e0a888568ee3 0x2b1647d8dfb10ad))) (q (q (w 0x361257ac13f13e9 0x254a583c0b71c8e 0x254e05b8db3015a 0x304a58bc5631aa5) (w 0xdcc2874b35816e 0x5743f54b4d86e2 0x1a7a0d9c1b3101e 0x289c60a4b838ec6)) (q (w 0x2dc5bb8b450a3e 0x67c3788236970f 0x171457446f1816e 0x28544784bc38a3a) (w 0x15441f889cc9797 0x38c58349cd9806 0x18645e186629827 0x1eec28d8a270eea))))))) (q (q (q (q (q (q (w 0x213c2f88b770fa6 0x213442d80b710aa 0x27fc1854bc38656 0x274a4ffc0e3111e) (w 0xdec10785730c72 0x198c28e83b117a2 0x289c3ba87850c32 0x1f3c28d8b4b0e52)) (q (w 0x214c3388b770fa6 0x211c41f884910b6 0xcac4ff884d109e 0xcac58343b1816e) (w 0x2f46146863293ff 0x350260ac2e71861 0xaf260ec1910ac6 0x2872612c2db0336))) (q (q (w 0x50c53d4a1d9402 0x30a629c8c1694f7 0x59409b80d313fd 0x21244a38b869873) (w 0x23b419588df1872 0x27fc0718bc29887 0x14540a88b7493ff 0x27fa5e1c90f10b6)) (q (w 0x144c26a8c431872 0x2d3423d84b9139a 0x2e1a4ffcc171852 0xcac649884b142a) (w 0x12e44ff88ff11e2 0x11ec5a6851309aa 0x20624ffcc29182e 0x2dc4858c39971a)))) (q (q (q (w 0x24cc74487709887 0x19e447488fb1216 0x27344ff86350966 0x305c24885f109aa) (w 0x311458347719852 0x27fe0b2832b09aa 0x21244a3851516e9 0x2dc26a88df13fe)) (q (w 0x11ec64984b88a2b 0x2c1e609884c93ff 0x186428e8ae90761 0x1f4c28d87750ac2) (w 0xcac05b85f1160e 0x186605b8bc28763 0x16fc2a381dd0761 0x27fc30c85a30b76))) (q (q (w 0xf3c24884d50a2a 0x11ec25c83e507e2 0x324c50a8b448763 0x12e455583b111e2) (w 0x2d34289849109aa 0x30a460b847b0a1e 0x310a1d8c0b70ee2 0x19e4259849109aa)) (q (w 0xec660b8c290762 0x217228acac51265 0x12e45a281511926 0x2444289849109aa) (w 0xec460b847b169a 0x207a30cc0b71852 0x124426a84b3171a 0x30a460b89110c32))))) (q (q (q (q (w 0x2c6a1d8c0b70762 0x18662b1818b0aca 0x21323b8c6750761 0x27fe748882f0286) (w 0x32a555c261048d 0x2fe42884ac5813e 0x1446601855107e2 0x1a2a1d3c371074d)) (q (w 0x19d44854b0785c2 0x20b60ad882c96eb 0x2dc5a2815b106d 0x124426a890b1787) (w 0x300e60b85390ee2 0x300c28487711215 0x124461c45098762 0x24744b84c13816e))) (q (q (w 0x305c26a85091826 0xec4601850d0ee2 0x142664f835e8763 0x29ec3ff81531041) (w 0x1dc671088ee8a1b 0x215a289cc290a25 0x20f253dc8370286 0x38f43de4c038286)) (q (w 0x1ef605b893310ae 0x1f82609c0550de1 0x12e2614c7f1033e 0x305c5a6847b0cf2) (w 0x30e6289867d02ca 0x21143f1887d116d 0x107c5c94c459166 0x4fc6428c449727)))) (q (q (q (w 0x5c46428ebc988b 0x4fc1d884d5188a 0x144c33e81090222 0x321445a4c399872) (w 0x42408883b11872 0x28f261cc5130cf2 0x32144634a3d816e 0xec408881091872)) (q (w 0x10407241098a26 0x1d84201869f003e 0x107c299876f0e8e 0x2e4a020c0b7076a) (w 0x106c57440e5816e 0x2d245c9c4930932 0x30e605b8b471476 0x135461c86791189))) (q (q (w 0x22dc46388b90be2 0x1f8a622c8bf0cfa 0x5440b188451dba 0x22cc45b8c451a52) (w 0x13aa622c3b10cfa 0x2d243e884470e92 0x21343f583b5008a 0x13ae05b88df1212)) (q (w 0x124c24c84211321 0x28ec19c833d04aa 0x1f9c5c38b97168e 0x219c47688491136) (w 0x264605b88e11192 0x211c41f80410fb5 0x1fb461c404190aa 0x10443e87f30ff2)))))) (q (q (q (q (q (w 0x385434f40419322 0x95452b80b10c36 0x3894248898104a6 0x28a42758b9716ee) (w 0x242442687eb113e 0x240c466886b11be 0x135405b8041121e 0x311451a81010be2)) (q (w 0xec4289867d0212 0x13ae1438a228083 0x13ac0208e451221 0x2dc622867d09aa) (w 0x124c57440418cf2 0x216c42787bb09d7 0x33441878d1e8f77 0x39ac5c38da090fb))) (q (q (w 0x19b443e8a311aba 0xd1c1a1832309aa 0x98433c80f1190a 0x28d433e80411323) (w 0x1062898109188a 0x21f40c986371b41 0xd0c1a386790cda 0x265413080f1190a)) (q (w 0x4246228a350082 0x1fa2020c5130cfa 0x237447884d51ba6 0x28d450a8991016e) (w 0x19f402088b511e2 0x10608485130762 0x42605b8b83025d 0x17c426a8c391189)))) (q (q (q (w 0x231c45988bf1172 0x19e41d8867d116e 0x3b4145879e90fb 0x3846518e1a9323) (w 0x424513871f0162 0x2e5c5bb897f0d06 0x243c426889f00aa 0x233443588df1212)) (q (w 0x3292574c0b71206 0x126419c83b3089a 0x2d1428f8b970926 0x239c4248e6d1136) (w 0x2384464886711da 0x2dc0af8ae90be2 0x10743dd8b448767 0x113605b8a3d0836))) (q (q (w 0x2d2420384471565 0x34523ddc0b7076a 0x21c448b893709d6 0xe4420d87490f76) (w 0x28ec3e88d0f0922 0x2dc02a85f1168a 0x28f601681fc8f77 0x122424684470ec9)) (q (w 0x1eec2264765816e 0x57c57485f10766 0x10443e867d1322 0xece05b84d50a26) (w 0x28ea226c4910ec9 0x25145a48b451726 0x249c47789391222 0x19f42f884d50766))))) (q (q (q (q (w 0x3c462843b3816e 0xd1c0fe83208ecb 0x7f61438765021a 0x21f402085130766) (w 0x328c73843b38cf2 0x126420d8a270e3e 0x25fc127824d0926 0x2e5c5a28a3b16ee)) (q (w 0x1eee05b88ff113a 0x1eec1438a050f3d 0x23c433c8883116a 0xecc46e89010cfa) (w 0x10428983b109aa 0x54457a88448767 0x11ec5e847bb916e 0x67424286091c22))) (q (q (w 0x2e2c15e837904d6 0x15409280e1080e 0x111c34f8991109a 0x2d2452b86950e92) (w 0xed45bb87cf0fa2 0x237c484889f1452 0x1eec2f884d5119a 0x49605b815f0cfa)) (q (w 0x2642242c991128d 0x36fa43ec5130082 0x12444b88981079e 0x1dbc223851d0912) (w 0x210c16b897f1692 0x217442a885b109e 0x21f405b8e8b02a2 0x17c426a8619024a)))) (q (q (q (w 0xec433e87bb090a 0x7f428980410766 0x10433e83b30f76 0x2852092c3b10a26) (w 0x49445a88f11322 0x1041d9867d0cf2 0x10629185130762 0x241c44f88951099)) (q (w 0x19e40204125816e 0x12546518e3e8083 0x27c42ea8b8d0936 0x21a447988cb101a) (w 0x3b450341fd816e 0x4bc0588e188767 0x285402a8eaf0d06 0x1a640fe83b31096))) (q (q (w 0x25fc3e98a270e3e 0x232c080819f16ee 0x7f605b88b510d2 0x23a4242cb491265) (w 0x14e45f885048a47 0x32123ddc91d0c33 0x1eec33f487d81e2 0x24ca3ddc5130082)) (q (w 0xa2c3044895876a 0x230422e8c170c8e 0x1eee3dd80410762 0x225605b8895080d) (w 0x148a072c14f01c9 0x1f545d3844709aa 0x23ec02087bb0aa6 0x1f5633d85238082)))))))) (q (q (q (q (q (q (q (w 0x264625984911885 0x26445c884470909 0x148c3ea88e9169a 0x121626a80410f76) (w 0x106242804111f5 0x135457a8eef1689 0x2dc1d888b70a26 0x1b646f28b30890b)) (q (w 0x106c2498a2f0e6e 0x54428f8a3b168a 0x1e1428e8485108a 0xb5c3e987cf0eea) (w 0x168c2f884d5112e 0x22c445c88b310c6 0x22f445b88c7118a 0x2dc1d88041139a))) (q (q (w 0x1be05b806e890b 0x19f44e688b7090a 0x23041d888c50082 0x11ec5c844858762) (w 0x3b4605452388ee 0xd6c191898e8f77 0x21f40868c0a8fab 0x43602081f90a26)) (q (w 0x26461f883e5148d 0x12124f8c5230a1d 0x35a460b410d821a 0x2c92559c513148f) (w 0x2c5c5594ae985ae 0x2ace28985070082 0x36440cf8ef30249 0x17bc12583dd172e)))) (q (q (q (w 0x2dc16b8a8b0b0e 0x22bc64a889e824b 0x216c0a88b44962f 0xecc58b8125121e) (w 0x135453e84910972 0x1baa092c0b70a46 0x1bae11b86ef04d6 0xf942df81dd0249)) (q (w 0x148c28783eb07e2 0x57c5a684850a26 0x10455989cd021a 0x367c4294125816e) (w 0x49433f46ef833e 0x273476c41259566 0x12046dd4a7d8082 0x29f4092448188ee))) (q (q (w 0x436242810d1566 0x432092c14d1339 0x19e446044858cf6 0x4f258bc10d0762) (w 0x67c4544b2581da 0xdc11b8b839256 0x57c3dd81dd164a 0x1eee05b86710dea)) (q (w 0x24ac4548c1310ad 0x7740af88e90f76 0x264433c85bf016e 0xfc40868513162e) (w 0x2734291850f07ca 0x12162428b4d0082 0x1eee60b864d1769 0x349a086c10d090a))))) (q (q (q (q (w 0x121629183b30972 0x212c50a80550dd5 0x220c0ee819f090a 0xfc41f289910b7e) (w 0x23c447b85230a1e 0xb5c5598b4d139a 0x22d446e80410a26 0x43447f889d0762)) (q (w 0x220a242c67b016e 0x13541e7899103fa 0x23c447b89f1116a 0x144c2428b4d139a) (w 0xec448088dd0082 0x291a0fec10d113a 0x264453e448591ea 0x120428984850a1e))) (q (q (w 0x1041d888b503fa 0x43633b8041821a 0x7f61d88ce70081 0x37621d8c29b0681) (w 0x39541c8849314ae 0x2dc51d8b4516ee 0x121633a80408903 0x7f4020866b136d)) (q (w 0x212406c84808a27 0x238446e88ed1056 0x2cfc41b448191be 0x2dc5bb8a5710ae) (w 0x27fc24088fb1266 0x17c426a84850a26 0x56c41a4481821a 0x10433b8510890b)))) (q (q (q (w 0x20840ab87da8a23 0x349c2488bc28a27 0xe9e1d384d51216 0x242a291ce6f11bd) (w 0x27fa335c83702b6 0x19d41d346eb946a 0x12040208511021a 0x243c0a8885a821b)) (q (w 0x227c0a88842874f 0x14461a5887c8903 0x43608681fd0082 0x4f20fec0b7130d) (w 0x43241ac1371dca 0x144a020c0410ce6 0x344c476410d8a86 0xc2455e8c6e8a27))) (q (q (w 0x220e05b8b128a87 0xb2c166826b0d99 0x4b2366c1af18e6 0x2dc098412d816e) (w 0x14d605b85348263 0x4ba298c0b70a61 0x2dc260412f816e 0x12fe05b84be8983)) (q (w 0x14ca25ec0b70979 0x2dc2974533816e 0x130e05b84c28a5f 0x1012201c0b70805) (w 0x2dc2004405816e 0xffe05b83fe8803 0x27a2203c0b7080d 0x2dc4be4987816e)))))) (q (q (q (q (q (w 0x264605b8a6292fb 0x2d3a4e6c0b714b9 0x2dc5a249e9816e 0x285605b8a3e93e3) (w 0x2d0a51fc0b71681 0x2dc5c54a47816e 0x25fe05b897e94bb 0x19c24c0c0b71301)) (q (w 0x2dc3e74671816e 0x298e05b8b768f9f 0x1f423e9c0b70fa5 0x2dc4c147d1816e) (w 0x29f605b8bbc9307 0x2efa559c0b7178d 0x2dc5994abd816e 0x27de05b89f69627))) (q (q (w 0x262a0afc0b702bd 0x2dc38a498b816e 0x2a8e05b8aa28e2b 0x30ea312c0b70c49) (w 0x2dc4ba4b17816e 0x175605b85d492eb 0x1f1251dc0b71475 0x2dc3e647c5816e)) (q (w 0x1f0e05b87c28f9b 0x2e5a388c0b70e21 0x2dc2d34b25816e 0x2a0e05b8a828b4f) (w 0x2eb24acc0b712b1 0x2dc6f44b33816e 0x2d0605b8dde967f 0x28821eec0b707b9)))) (q (q (q (w 0x2dc5c24a21816e 0x2d1605b8e1c9687 0x2e6a5a6c0b71ca9 0x2dc7514b4f816e) (w 0x2e1605b8d3c96ef 0x322a5c5c0b71c95 0x2dc7334b8d816e 0x2e4e05b8eaa9723)) (q (w 0x2e225cbc0b71d8d 0x2dc4ec4b89816e 0x2e6e05b8e2893b3 0x3aca545c0b71515) (w 0x2dc5bc4bad816e 0x2ef605b8eba96f3 0xa9a30fc0b70c3d 0x2dc4f642a7816e))) (q (q (w 0x2ce05b80b293db 0x38b24bdc0b712f5 0x2dc4fe4bbf816e 0x2de05b80c293fb) (w 0x1f4a061ce530fa5 0x9140af4bc38ece 0x2f4601b8047178f 0x378a609cccf0481)) (q (w 0xefc5054c39832a 0x310e6158c609877 0x1012622ca0b0856 0x19e449d4c5b9d9a) (w 0x125424d873698f3 0x322633e893a98fb 0x35c3d18951025d 0x106c26c85328f47))))) (q (q (q (q (w 0x1224151847892a3 0xa8e3288673058a 0x2c4a23cc0d7025d 0x3d46bf4b138922) (w 0x3256232872c9917 0x2502238c4710e59 0x6f46264cad8cf2 0x8d41198025001e)) (q (w 0x26a437a8131025e 0x116c5ae4c4d852a 0x3c01286909973 0x2efc09782350466) (w 0x25ce02a894f12e6 0x18f25dfc4db065d 0x18f60d6859505de 0x3b5a667cbdf1611))) (q (q (w 0x31341ae4ce581da 0x3942626c72906be 0xb2267bc7290dea 0x123415183a10b3a) (w 0x20e21d0c4b305e6 0x54442c815b13ea 0x1044475459d827e 0x32c4a480889a1f)) (q (w 0x34564d486709a27 0x24321d4c3a90195 0x298a2cec59d1912 0x12b42a24d1f944e) (w 0x46406080889a53 0x37c269ec02f1a73 0x77418b4d4d92fe 0x354e0fc81c6862f)))) (q (q (q (w 0x24ea6abc1e71305 0xe7c59b4d7f8cea 0x5a444643a5874a 0x361626d84bc911b) (w 0xb1256ccad9082d 0x29545c44d8d85e2 0x161252ac41f0a66 0x152449b4d91835e)) (q (w 0x1d8e3b184c29b3b 0x23026cfc3e5078d 0x8241854db384e6 0x9443fc4dbf8422) (w 0x38c3b189bc9ba7 0x30364bf8c0c9bb3 0x20ba6efc043025d 0xa9a6f2c8b70eda))) (q (q (w 0xf8c5d44de982ba 0x1e9c3e74df18b76 0x254e0a489529bf7 0x2cca705c1f90fa9) (w 0x7d47154b3389c6 0xa7614e8a629c2b 0x134a5e0cbc10ce1 0x136c2984e1b878a)) (q (w 0x3961da80e49c3b 0x4624b1c963025d 0x1e543e84e21813e 0x389e0da82409c4b) (w 0x2b02714c2910d19 0x70c5ea4e2b83f2 0x38b61588de297ab 0x28ea71fc74b0fa5))))))) (q (q (q (q (q (q (w 0xd0c0c94e4389b6 0x347c3314e45868e 0x171c2e287769c8f 0x198c51d89f10c2a) (w 0x1dde4bf87c10cc2 0x8400481e31525 0x1a6453e812f0616 0x2a4e5318a010fa6)) (q (w 0x2562725c4ed1475 0x391a727c1570652 0x183c3e64e478656 0x94c12a8b068f9b) (w 0x31b2583c35d06b6 0x39462098415073e 0x242a729c1430ed9 0x19cc33b8e558166))) (q (q (w 0xa941624e57835e 0x6a448e8d6f1d1a 0x4bc01b8ada9cc7 0xb345a8871f129e) (w 0x3dc42b8143058a 0x395c49f80d30622 0xc467318347106e 0x185c485896b0eed)) (q (w 0x17f42fc867b088e 0xb34162826b0812 0x1ca42ba835b0386 0x19c44e687850f4e) (w 0x235449985490f9e 0x24ac0ca891b10e6 0x24ec41b8323127e 0x215c4e587f48eef)))) (q (q (q (w 0x20dc0a1866b02ae 0x2ca42aa85bd0eee 0x88c10b83470622 0xc4672b81af1cc6) (w 0x272e04887779dce 0xb060f982c10631 0xc4416089cb0589 0x24f43188a808583)) (q (w 0xaa4176814119b6 0x20dc49f82cd05d6 0x3f447d84e3058a 0x24741608d6f1d1a) (w 0xc4472b893f0352 0x1ddc078883701ee 0xbac1778e8c8283 0x5060a08c3c8583))) (q (q (w 0x2312188ce250b61 0x50c41d477785ae 0x23ec07188c09397 0x38961ef86d2939b) (w 0x9cc4c14e578cbe 0x399e12f8cd09cc7 0x286e6c38a1b1861 0x22aa734c4470985)) (q (w 0xc940c24e6b9bae 0xc9c6f5812e9cdf 0x26a405882cf05a6 0x19c44be8c0d12b2) (w 0x39fe49087589bd7 0x375c18483250d15 0x32747114e918256 0x2a447488a7d14ba))))) (q (q (q (q (w 0x3892548c6710d36 0x1445484e23841e 0x37ac19382d30096 0x25fc38f835d06be) (w 0xae417f835a9523 0xf226f5c1bb0382 0x25ea748c0fd0f42 0x5c46434ea3815a)) (q (w 0xb540568990990f 0x33442aa8cc89323 0x354c0fc825d00ba 0xb540a48b8c9d57) (w 0x33c03b80cc9d5b 0x10ec55a806680ef 0x3abe078811680cf 0x3a4e17782eb1d25))) (q (q (w 0x101a758c13f0275 0xebc5ed4eb380aa 0x31061758c4097b7 0x64a75bc32312b1) (w 0x15b41208ebb84b6 0x1ef447d4ebf84f6 0x203c0a4884c8f7b 0x29a44834ec59d16)) (q (w 0xd744fc871a94d3 0x271e1f189c693f3 0x2132763ce3b06b9 0x18dc4824ec99a56) (w 0x33be677890a8c6f 0x16f2765c33f0fb1 0x11e442e4ecd83f2 0x26f2771c8c7107a)))) (q (q (q (w 0x136c0724ee59a2a 0x215c02a87bc81cb 0x1ef6474893f106e 0x3ba60e48a8d0325) (w 0x105277ac05f0275 0x1c4277bc41707c6 0xd1c3b24ef9979e 0xbbc5a18d6d1056)) (q (w 0x11646924efb859a 0x27dc26a84db11ba 0x2d0c41587650646 0x31c24fbc49d05ce) (w 0x35041658efb0afa 0x27dc405827f058a 0x237c47788ed00de 0x19e433a867d050e))) (q (q (w 0x154c0fc8dd093ef 0x9fc4b88d411642 0x2eec037881d182e 0x19e433a8287183a) (w 0x29e420585ee983b 0x28cc56d825b0ba2 0x2c842a98cff1b42 0x9fc1628d4105de)) (q (w 0x203c33a8679050e 0x29dc540427f983a 0x3f4306882f13fe 0x1e7c5b780f119e6) (w 0x34ec1628551059a 0x3074488827f1446 0x19e4143867505fa 0x2dbe5dd899684ff)))))) (q (q (q (q (q (w 0xb142a981f9152d 0xa1c5b78bbb1a76 0x9fc33c8675016a 0x2ed477482ca84ff) (w 0x31445948217050e 0x27da54bcdbb0126 0x23a413fc67d04fe 0x2dbe4d2848e93ef)) (q (w 0x28da2f4c5e91091 0x2ca410b8ee91ada 0x28de15281c9050e 0xa1c303866916d5) (w 0x29642be86f6983b 0x35b42ff8adb132e 0x28dc07e81c90552 0x19a44ea83750596))) (q (q (w 0xb142b18a970c92 0x10d452d46f7850e 0x10d65118a5900c2 0x212c4108b3310b9) (w 0x1c7c390894f025e 0xea42a24a5b86b6 0x1bdc01b8a5b027e 0x22c33f89d508fa)) (q (w 0xd1c06980fd01ee 0xc8c51b86690cda 0x35b432482fb059a 0x7242b18a970552) (w 0xea614382cb058a 0x19fc4ea83750869 0x4bc42b44358c92 0x1a6421a867713fe)))) (q (q (q (w 0x2b6401b82370de6 0x7740af89970afa 0x26dc62380d301fa 0x31444d887651466) (w 0xaa42ff8d6d0752 0x7240ca8563152e 0xea614382cb058a 0xea460e89a718a1)) (q (w 0x9fc4fb8287058a 0xb2c51b8c5084ff 0x17821d4c287058a 0x86a21acd3f19c6) (w 0x3a5c2a9421b8ace 0x27fa2f0cc4908b2 0x7dc4f145ff9de2 0x19b6175827c8c93))) (q (q (w 0x18f237bc0eb1dad 0x5244c8426584ca 0x26460918bac8c7b 0x308a4cbc13f1469) (w 0x50c3d149b782fe 0x278e2ae8bd48f47 0x325221ac4350bb9 0x5c469e45dd86ca)) (q (w 0x1be31a806e93ef 0x281a519c2230bc5 0xd146b64a3781de 0xb5c4214a978692) (w 0x2eb612689e29667 0x1c625eac24b1ba9 0xb744414c1d81f2 0x252c63f84129847))))) (q (q (q (q (w 0xcce19989c29297 0x209a449c89310b9 0x135427684d1140a 0x9443f549c38976) (w 0x2034056889c940b 0x207c54d88ae98a3 0x46a638c911128a 0xb744c04c7f9cf2)) (q (w 0x330c0e98cd085bb 0x237407188b283a7 0xa2c3054c959092 0x189c4804cf388ba) (w 0x53c20f8a3a8c4f 0x33fe599885a829f 0x24f23bbc777112d 0x34f64548d3b85ae))) (q (q (w 0x2ddc69fc7750fa5 0x18ce23e86329a83 0x23fc6eac2d71861 0x3b5e19589529cf3) (w 0x2b12577caef0711 0x73c60d4efb92e2 0x2132522c1a9148a 0x136c4774c1b9b6a)) (q (w 0x3bf602a88e89b6b 0xdc4ee4eff90ae 0x209c19f88c69e03 0x36d446e47058e0a) (w 0x3c0e3bd89e29b6b 0x47275dc25f1d75 0x1cac3c54f05805e 0x16ec10d85c09e0f)))) (q (q (q (w 0x15146cf85ba8437 0xcac13989429b3f 0x76a186c30b061a 0x1faa0edc1ab04be) (w 0x55e35c882f02ae 0x1222784c037080d 0x5945b64f0b8966 0x3c36579895896db)) (q (w 0x14c429a841d1b81 0x26de10189b69e1f 0x3c461848307004a 0x3c4e3ff82e710b5) (w 0x41a236c39108d9 0x1aac349809b041a 0x32204dc36f0e6e 0x41e046830f19be))) (q (q (w 0x16b2106c67d10ad 0xf7c2774d079a0e 0x3c5604f8eae89df 0x11745dd85530c15) (w 0xbcc6194f178512 0x3c665e1869e9867 0x209a78dc3b50805 0x364c45a80d91b36)) (q (w 0x366e194882a9b27 0x1f8278ec1e7169d 0x23408c4f1f829a 0x397c44e4f218122) (w 0x88410c89b09cbf 0x56c33b890e8433 0x3741948b4e8443 0x353c26e82569e47))))))))) (q (q (q (q (q (q (q (q (w 0x1ff212bc9f11316 0x37e43454f2585ce 0x37e616782d3194a 0x3c9e0f2804d0de1) (w 0xf461e883db0b55 0x3ca60e281bd0ae9 0x1222795c551134d 0x2df2796c451094e)) (q (w 0x2aa45fa4b7d88a2 0xac44e94bf5903a 0x25fc54183dd0e3e 0x292a4e9c32b03ce) (w 0x56c40740af815e 0x54c4174f2f8ffa 0xa941118da09e63 0x22fc2a488bc9e67))) (q (q (w 0x346668c88a69e6b 0x26b279bc05f1979 0xe941bb4f3983ce 0xe5423843a59082) (w 0x2cae595830a9e77 0x3ba279ec7910b1d 0x7c279fc32103ee 0xdec3964f418dce)) (q (w 0xe2c2248d61004a 0x152434f840707a2 0x1d241da8f1b1692 0x1f4c3b387d10f2a) (w 0x10141c6852e8e5b 0x28ec3a48775024e 0x49e20e87d10fa6 0x215a7a1c15b1429)))) (q (q (q (w 0x210a7a2c7f5029a 0x192c58c4f1f9e3e 0x34bc1bb457f8afe 0x10c6264bff97fe) (w 0xcfc4194f4784a2 0x2bcc6064f499262 0x20740a4885a9e97 0x215c0a8890a9e9b)) (q (w 0x77412583dc9e9f 0x3d1e7a386709ea3 0xd7c1ad824b1cb9 0x21440a188309cbb) (w 0x10f421c8c5c90a3 0x214428689ff021a 0x385c6c981fc887b 0x111c26a8093012a))) (q (q (w 0x297c2448ad305d6 0x19dc428854515fe 0x4fc28684ad087a 0xe145d9485193fe) (w 0x19dc42883810a2e 0x10f464b84ad0a8a 0x10f628689ff027e 0x32ea428c679106d)) (q (w 0x25aa52fcca714d6 0x9a2535ccf108b2 0x18ec28d42698312 0x1602569cbc113e2) (w 0x124467045ed8bda 0x1814305860d1302 0x214441d8e0f08ba 0xb342f98e0e9ea7))))) (q (q (q (q (w 0x4fc09b89fe9eab 0x3d564288f549eaf 0x117430582891ea5 0x72c03781b49ea7) (w 0x257c03c85ee9eb3 0x29cc21b83770b9e 0x2d4c2cf83890036 0x20825a9c48f0746)) (q (w 0x263c02d87050a3e 0x36c42d985b50826 0x36c633a8f53086e 0x2ad41bb85cf0bdd) (w 0x2bbc6d8801914e6 0x7641a9896f0746 0x6240c381d503a2 0x1bc22e8e0f16a6))) (q (q (w 0x154c41b86751062 0x214441d8f591ea6 0x3d5c53589f08033 0x260430686090122) (w 0x12244d284911c1e 0x117429388511076 0x20dc33a801912de 0x74633e88368033)) (q (w 0x6600c89a5905e 0x2f02535c45d16dd 0x29ac0374aef8e0a 0x19f441788511076) (w 0x36b40654b53906e 0x24404580930192 0x4fc0b08f570ffa 0x20bc33a801910a2)))) (q (q (q (w 0x1c1200cc8370cfa 0x286426a8a771b96 0x24c304860d1106 0x20bc33a883b1dde) (w 0x21445a98e0f0cfa 0x2bba3fec019106e 0x19d454fcbc1153e 0x20dc4288b531c1e)) (q (w 0x25aa3fec7fd0032 0x20dc33e86750122 0x27c47a987fd0c06 0x643fe8603172a) (w 0x20dc33e882f1ea6 0xc8c18d87048033 0x383453b8f5514fe 0x214441d8675107a))) (q (q (w 0x20dc00c845b0126 0x12445ca852719c2 0x12240498a9e8a4f 0x338416282cd0c07) (w 0x1ff470786028ffb 0x20bc33b885119c2 0x1f0a293c4910a4e 0x20bc41e87050a56)) (q (w 0x214441d867d0cea 0x20dc29380191072 0x4fc0e886ea8a57 0x30f2293c52b0a4e) (w 0x29d40c680f71dd2 0xa140f983208a57 0x29d417780f71d72 0x3cfc3cf46039882)))))) (q (q (q (q (q (w 0x3dc1428a75187a 0x20c429588310c06 0x4fc577452b90a2 0x14ac41a81370cee) (w 0x180e428883b1e4a 0x244511806f1349 0x214441d86030dd7 0x2144375883a8c07)) (q (w 0x19d470689748dd7 0x353c6398837059a 0x4fc0b6882f00de 0x3b743758a2b026e) (w 0x149c428883b0c06 0x1c1464146038032 0x20ec41b8675107a 0x6441c852710a2))) (q (q (w 0x25ac3828a148dd7 0x20dc7aa82510cea 0x5ac0b687d9105e 0x4dc09f86eb1e4a) (w 0x1bae29388511076 0x208c37582cd1821 0x20da295c52b0c06 0x291c41e86038cea)) (q (w 0x21443fec83b0dd7 0x14ac00c88390a4e 0x643fe88388a57 0x21442958e0f0a4e) (w 0x1c144b5861e8a57 0x20e4428883b107a 0x1ff641785270032 0x1ff2411ccf70ce1)))) (q (q (q (w 0x3d5416280910c06 0x7444288e0f059a 0x21441668e0f14ea 0x20ec00c88390dd6) (w 0x383a0e8c52710a2 0x7444288821087a 0x19dc41e8a470a56 0x20ec29581d113fe)) (q (w 0x149c00c883910a2 0x7466ad85bc8033 0xacc45088991525 0x29f412a828f02fe) (w 0x2cd45e08b4f0e22 0x16c3ac45278656 0x180e3238ec28a57 0xdda323c67d074d))) (q (q (w 0x19f425c46eb9dee 0x14946978c6c8ffb 0x1041c3841118c2 0x2ad44a48ace8a4b) (w 0xffa292c0410a4a 0x1baa41ac76f0e8e 0x22da375c3870e26 0x358443848518cfa)) (q (w 0x237a4b5c17f0306 0x9124d2c9091e32 0x25467c4a9f80b2 0x9041228bc1129a) (w 0x28b44628303153e 0x2ab442d81dd0496 0x107c4f7890e959f 0x6143478011080a))))) (q (q (q (q (w 0x236443b8c9f059e 0xafc0e088ad1246 0x9045e881950572 0x92c51688ed01a6) (w 0x1d24338870b115a 0x77454f4aef8fa2 0x4fc4ac4a9f90b6 0x1fe454f824b1b9a)) (q (w 0x216c462830301a6 0x2e044ac4a9f955a 0x2bbc5c08ace96a7 0x77442d8a9f16a6) (w 0x24dc0f18aad03d6 0x2314181830501a6 0x4b401e8c9c953f 0x7446bb403d8262))) (q (q (w 0xe4c78141d183f2 0x2a2c14d820b08de 0xf645e08c0d1302 0x21d469f85310a6a) (w 0x1274173816111ae 0x206e49d8cad1036 0x2b3e12782e31819 0x206c577c67d1219)) (q (w 0x28f418e481b9276 0x28f60b880f5023a 0x1244040811301a1 0x30844f889a3002e) (w 0x2b0c51e84d509fa 0x24d2068c0f502e2 0x3442cb88c3156e 0x13641ef883911fa)))) (q (q (q (w 0x247c46b8a2f09ce 0x243440d88911242 0x303416687d10f2a 0x32242ce89590646) (w 0x34424c8cac81a3 0x262c23486810d22 0x1f4c3ba890d0a66 0x24ec21b8413075e)) (q (w 0x235c626804f0092 0x21d4644859d0ce2 0x22aa068c891123e 0x12841c382d700de) (w 0x206c644890d016a 0xfdc1c8842506d6 0x153c10885ae86d7 0x15dc2b9822f19b2))) (q (q (w 0x10941c98387125a 0x1d741b5853107b2 0x37dc340877d0e9e 0x1f4c3ba806b121a) (w 0x1f443ca87cf0f0a 0xde420983af07ee 0xa5449d8437082a 0x13c0248c0d12b2)) (q (w 0x167433888d7189a 0x224448f88751912 0x2efc48640d181a2 0xe0462e42119912) (w 0x104c1df881b1242 0x38ca14ac437082a 0x222c04380151b8e 0x230c06c883902e2))))))) (q (q (q (q (q (q (w 0x23f41088ba10982 0xebc068824b052a 0x1f4c3b3881b0826 0x2f02068c93b086e) (w 0xb3475782118646 0x27c065807700ea 0x335c461883902e2 0x1a64486881b137e)) (q (w 0x167406880370fa6 0x308408c42959912 0x27c0658c8700ea 0x39ac652436b82e2) (w 0x21d419183371dce 0x1286448891f11ae 0x2340478e1b0f3d 0x128428f82cd00ee))) (q (q (w 0x20e406a84791186 0x248414a88fd06d6 0x235c626881b121a 0x247c43a86711122) (w 0xdc09780d312fa 0x1a64644859d01a2 0x276419740778fa6 0x32242ce890d0922)) (q (w 0x147c1668eec852b 0x46c08c832300ea 0xa5441c8171013e 0x1dc248853109aa) (w 0x34401b812f01a6 0x32242ce890d1036 0x1f4c3ba86991276 0x3460b88d3880ef)))) (q (q (q (w 0x92c49089f712e1 0x21d433888d7189a 0x15409780d3123e 0x106440d86991122) (w 0x135403b88eb1316 0x1f4c3ba890d0a62 0x84214acc890b3a 0x846066811b059a)) (q (w 0x14c426a8295013e 0x4bc0698775121a 0x224403b88eb00aa 0x1f4c34c8c890b3a) (w 0x1cda14ac81b02e2 0x106c5988db708c2 0x28ec09389430646 0x1354610850b1782))) (q (q (w 0x321c0668211059a 0x5c414a8491013e 0x93c486881b1242 0x21d433888d7189a) (w 0x15409780d3123e 0x1674448807711d6 0x8463e986991912 0x1a8404c83370051)) (q (w 0x1a0439b84e7195e 0x4420d8d790d1e 0x15475984030716 0x26a014c0d5049a) (w 0x328c19f866108d6 0x28ec093841b065e 0xebc26884d513e2 0x20e406c88fd0052))))) (q (q (q (q (w 0x4bc12780d30422 0x23ac02a8683189a 0x1d2c513871f00ee 0x25fc33886c10d32) (w 0x235c43a87d314c6 0x243405a8891123e 0x1ac40d8c890b3a 0x278c32040299276)) (q (w 0x235c43a8f4680ef 0x1fdc2ce8891123e 0x5ac4fa40298052 0x26601488591036) (w 0x216440d816b14a5 0xecc41c409b8052 0x206c195833f1186 0x230a06ac02910b2))) (q (q (w 0x1fdc1288b350766 0x206c2ce88910132 0x256204cc02910b2 0x386a093c59d01aa) (w 0x9444ac421188b6 0x1674448809b0fee 0x1b04236409b81aa 0x1f4c5bc8e4b1782)) (q (w 0x230c06e829589da 0x9443fb816b146a 0x20e404d88fd024e 0x235c43a80d50132) (w 0x16744868891123e 0xa442c881b1912 0x3032014c93b065e 0xb545e0409985aa)))) (q (q (q (w 0xb5c63988aa8137 0xcac0148bc1059a 0x1efa06ac8c31286 0x23ac14882790096) (w 0xdc5a28e7f0572 0x21d453e812f0162 0x19c438589a911ae 0xcbe0698a4c824f)) (q (w 0xdae7688a0308f1 0x2d0214fc29f1445 0x1a4463e446182b6 0x382c61888c28943) (w 0x1d3e16b859d0052 0x2cc43aec2d71781 0x20e461a88fc8f7f 0x35fc4a18e4b09b6))) (q (q (w 0x206e2ce8a3b09aa 0x2c944558c7300dd 0xb340148c791282 0x278a445c59d181a) (w 0xfe468748918726 0xfe61d7841906f2 0x2d4461883b51c31 0x1d3c16b80b1126a)) (q (w 0x9c2ce88d710ea 0x3540d78c3c91fb 0x23f406ac8ab00de 0x2164203812f12fa) (w 0xa402e805911d6 0x1d244bf871f0b3a 0x250c3e986990fa2 0xdc33c89411afe)))))) (q (q (q (q (q (w 0x1cd424989f091d7 0x108c2108185162a 0x1c7c5f28c6504a6 0x6bc03748fd92fe) (w 0xcbc093892c921b 0x317c42c81c30aee 0x230c191820b19ca 0x2d44618835b1072)) (q (w 0x243445582d7139e 0x89c4758247032a 0x92c3e787850d2a 0x25fc38f8be50052) (w 0x19e44a088fd0fee 0x206c4458d7f1286 0x21d446b891f0b3a 0x4bc0108adc824f))) (q (q (w 0x2c432b832f0b5e 0x216432089cf057a 0x317c67281c30376 0x20e446183230416) (w 0x24d45a88c3106b6 0x235c43a874f05ae 0x259c0148227123e 0x1f443ca87cf0d2a)) (q (w 0x16745f287d30d32 0x3543fb897f0e3e 0x250447e812707f2 0x247c46b88750cf2) (w 0x222c40d859d0052 0xa649d8d7f1286 0x3561238d4b0829 0x2bba093c3830bad)))) (q (q (q (w 0x109c63d40298052 0xa6014893a865f 0x7440fc8b3d0481 0x109e10e8d8887f3) (w 0x29f45e0830114b9 0x16be0228c5a8b3b 0xc622ebc6391781 0x6bc12082c3084e)) (q (w 0x172c3408796884f 0xf74011800d041e 0xf5433886f5046e 0x1f0a2e5c5490622) (w 0x19f440c474f866a 0x1fde71f8d088f2f 0x206e0328c611db1 0xa241cc2cd18e5))) (q (q (w 0x365c1834859982e 0x9cc385869b0e0e 0xffc29684c090eb 0x222e6fc87068a5b) (w 0x22ae26b84d9145d 0x3332297c8350a5d 0x10ae2158ef7005e 0x203c74589f51e5d)) (q (w 0x79c59f4835827e 0x235e62480289187 0x9cc7318bb90539 0x247e5ff8b2c91d7) (w 0x203a490ca1d0051 0x11444d492d8f2e 0x11447649358fc2 0x262c426493b8ff2))))) (q (q (q (q (w 0x250e3a684049283 0x133a4dfc0ad0f2d 0x182c01444f789ee 0x27661138b028c17) (w 0xa24fbcda70051 0x24c5f14a038c0e 0x28760fc89370c4a 0x3c4166843d1819)) (q (w 0x914125885b14ea 0xa461e8195143a 0x24bc07b83f704fe 0x3454097443d9756) (w 0x28f601b8cbc943b 0x4bc01b843d1979 0x216c06987d30d32 0x216c4e5856b01ee))) (q (q (w 0x24ba21ec0f101ee 0x216a21ec43d1756 0x293601b805f0262 0x5341258eb7131d) (w 0x1fe402f885b0482 0x20ea529c1c700ba 0x27c40618e130696 0x12b4586890f11fe)) (q (w 0x33c09f849112e2 0x2494056881d020e 0x2072067c08d012a 0x293409f81470192) (w 0x33c15f87090d32 0x263c190826b011a 0x17c42d803719be 0x72c0ca805d0ff2)))) (q (q (q (w 0x6a445681c7087a 0x2d7471340cf94a6 0xa1404a8d5d043a 0x10f44c783211962) (w 0x11f45f540cf819e 0x24dc1cc88fe820f 0x2540678b08828f 0x2d2432a8b168353)) (q (w 0xed43e887950b56 0x6a60d48320887b 0x32c418e83491ab9 0xd1c6b886608693) (w 0x32c418e8d5d0646 0x1cd232ac349128a 0x101c20183cf0716 0xa41d783c70c2a))) (q (q (w 0x29361118a4f14f2 0x101c1c5801106fd 0x293449b8147076a 0xb4c34581850e56) (w 0xafc15c86550532 0x25fc3a5870b0f82 0x248c46c87d30ce2 0x15ac06788ed10ee)) (q (w 0xc8413588ff0402 0x22b40ca8ceb006e 0xc7410e8241035e 0x354c6758d5c8403) (w 0x1c3214cc1f91962 0x35744a28201012a 0x32c40d489250692 0x18a100c1f90642)))))))) (q (q (q (q (q (q (q (w 0xa6418e832316a6 0x6a4668825d0496 0x8060fc80cf0402 0x1f4c34c89cb025d) (w 0x216c069803701e2 0x30f2100c20101ee 0xa1451181a9047a 0x370c497429981ee)) (q (w 0x23fc6b08549127a 0x25414081930792 0x155c3e887950636 0x24dc4928c850052) (w 0xd260f981dd11da 0x51c7258a371075 0x243c20f816317ea 0x1c7c33a867d128a))) (q (q (w 0xd24191893d12fe 0x17c47680f7006e 0x22b402c87f90402 0x25456f42998532) (w 0x19f448743498792 0xd240a3841f127a 0x23b407b80370532 0x1643fc820100be)) (q (w 0x80407e84ca8533 0x1fe40a6885a8693 0x1cae60580288cab 0x191e14c86471279) (w 0x28bc5a4846313e1 0x4407086811156 0x1d2434c8407025e 0x1f4c4be841d0836)))) (q (q (q (w 0x236401b81470fa2 0xa6442d88771246 0x24dc1a488ff076a 0x272e32388ed0402) (w 0x1cb451bcd0b0051 0x248c46c837f0ad6 0x1d24203801110ee 0x1cb647683b50fa2)) (q (w 0x28bc26f86771289 0x1a4439e872d07b2 0xe2c00880e10d02 0x1d2434c8407025e) (w 0x51c3e887d312fa 0xed443b892311b2 0x243c476893711fe 0xdc1a486471396))) (q (q (w 0x51e14c885b0402 0x25e4642866917d5 0xd2614589a70c0e 0x8041c3855319e5) (w 0x24f2303c96f028e 0x10342b985870bde 0x114c243440d86f2 0x104449e86970852)) (q (w 0x207411d8925081a 0x1e1461e88ad015a 0x16b42e183af0f9e 0x152418887d10f2a) (w 0x216c627892f0052 0x181c2ab823d0532 0x33c0ee8201126e 0x19544be423b828e))))) (q (q (q (q (w 0x51c02e823b10b6 0x14c211dc0370532 0x29ec4ac440d972a 0x2f22208c8c1136a) (w 0x25fc38881fd0f82 0x191e0a180188c0f 0x27fc32ac67d14f5 0x1cf602a8a1c8e5b)) (q (w 0x23bc46e8b8b1165 0x83c369496f8e7a 0x1f6c0a487d69397 0x5740a687fe8faf) (w 0xcac184415d8fae 0xb3c78847d781c6 0x3592526c1c104e6 0x293c0144a5384b6))) (q (q (w 0x116622c8028949f 0xa2141c2830051 0x182401446058c0a 0x15462a880288c13) (w 0x155a145c28b0051 0x188c01445578be2 0x114622880288c47 0xa222ec45d0051)) (q (w 0xa240144287850e 0x29e657d80288513 0xa22aac5f10aa9 0x2c9c0144ab7974e) (w 0x1806300802895df 0xa257dcb7f0051 0x2ed40144b2797f2 0x25e64bc8028967b)))) (q (q (q (w 0xa259fcbef0051 0x30240144b5398ea 0x2dfe5e6802896df 0xa25c0c5f1187d) (w 0x336c0144ba1990a 0x2ed62f88d16974f 0xa2571cae30051 0x17c431847898f12)) (q (w 0x2ee62f88d6a8c63 0xa24d8c9b10051 0x26bc0144bbf9b76 0x2f266238028935f) (w 0xa2596cb2d0051 0x1c640144bcd9d82 0x2dae5b580288e33 0xa24c4c9890051))) (q (q (w 0x17c45c94bd19b96 0x18be2f8862e9727 0xa25cbc5f1172d 0x17c42044bef9d86) (w 0x299e53380288813 0xa25fcce090051 0x1abc01446298c52 0x269e4d380288d5f)) (q (w 0xa2020c0410051 0x1154014487d90fa 0x266e4cd802888ab 0xa23b2c7650051) (w 0x2ba401444a98952 0x144e2f8851295d3 0xa222fc45f0051 0x17c41514b299652)))))) (q (q (q (q (q (w 0xe862f883a08547 0xa2604c5f11d55 0x2f9c0144a5994b2 0x9fe13f802897cf) (w 0xa21d4c3a90051 0x296c01445e18bc2 0x28e651c802894b7 0xa25ddcbbb0051)) (q (w 0x17c418645118a22 0x302e78b8028861b 0xa2608ccf30051 0x291401442198432) (w 0x14962928028948b 0xa260bcc1d0051 0x29ac0144c1d9e56 0x2ffe5ff802894d7))) (q (q (w 0xa25becb7d0051 0x1eec0144c359e5a 0x180e30180288f77 0xa21fcc5f107f1) (w 0xd2401445f1923e 0xd264da88c08053 0x244248fc05f0eb1 0x138c78c49b59d32)) (q (w 0x310622c83c8987f 0x19e4247867307f1 0xd7416b824b0402 0x1c7c07b813d1782) (w 0xc8c51a813f12fe 0x3dc1908095131e 0x24dc78588168403 0x8045e082d705aa)))) (q (q (q (w 0x263c1908323012a 0x80651a813f01ee 0x123c6e183791129 0x1d2c47380371612) (w 0x3dc09e8a2b0fa6 0x64c58788f90aae 0x7e448c81f30502 0x2fc0bd43f98402)) (q (w 0xaac0878b610912 0xfe418d8817812e 0x4f40f98059146a 0x24ca1fcc20101ee) (w 0x2f0416b89370cf2 0xfe404a831b0646 0x28d409f820103f2 0x7cc40b420181ee))) (q (q (w 0x1cac1458ba108ba 0x4f402c8a350402 0xaac054420181ee 0x25c05f847f021e) (w 0x3c6c47d40a98912 0x194205fccef11d2 0x242c5c0898b0922 0x19e4339867b19de)) (q (w 0x2f0416682d7028e 0x114c04a831b0646 0x2a418d410f88ba 0x262c4828e448153) (w 0x19e42598cef02f6 0x1f521fcc491027e 0x273c16b87010e3e 0x8f44c783f90532))))) (q (q (q (q (w 0x155c2c08cc3032a 0x1edc054826b0516 0x28ac0878b090912 0x168c02c8a35027e) (w 0x2a607b813d0402 0x19ec3e9874b017d 0xc8c3ae81470cf2 0x28ac22d80950636)) (q (w 0x16401b8a35027e 0x2a2a05fc0f7027a 0x1244325829905ae 0x3dc2c3813d0912) (w 0x2a610080a9017e 0x2a409e8d0d0171 0x169c18540a981ee 0x2fe06e84e3066a))) (q (q (w 0x62087c0f915f9 0x326c3bc414782a6 0x80650a85310496 0xa663e885491b9d) (w 0x47a1fcc32b0cbd 0x3b8424440a38146 0x36840b088348b4f 0x22dc68289f08c97)) (q (w 0x205e1398d568ca3 0x227a50ac4d513e1 0x291c5bc8c9f095a 0x2bf645688250922) (w 0x2094248815b16f1 0x54c57e4b0f9942 0x227c25584ad0f2e 0x2bf64128ca1161e)))) (q (q (q (w 0x1d3a587c3711d4d 0x13bc32f474f89da 0x327a277c60f18de 0x124431a8a47095a) (w 0x2d8425588ac96c3 0x23c08d44ab93e6 0x291a4f9cafd01ea 0x2d8624888ad193e)) (q (w 0x4645b083e91855 0x27cc1a588af011e 0x3d44518d7d1a4a 0x20140a58a1515fa) (w 0x27ce255889f0922 0x256431f8cdd1151 0xd2c4578d7302a2 0x25fc08e87b30646))) (q (q (w 0x22b41f183e707d2 0x12c4259850118ce 0x227c24888a312e2 0x27cc57e80f50956) (w 0x12ac0a8889e823b 0xf8c5a38ca087c7 0x210c255889f0922 0x476421811d113a)) (q (w 0x370432f820f0d25 0x19d4457832b166a 0xb8417286391152 0x225c44c88611142) (w 0x27c44bf87c1115a 0xe4c24884ab113e 0x27ce6188ca087c7 0xf8c31f860f1941))))))) (q (q (q (q (q (w 0x1c7c456889713e6 0xf8e248897f0f66 0x1cdc1938b8f1819 0x184430985d70c72) (w 0x5441f189768baf 0x227c248897f0ede 0x47608e88430956 0xf8e05c86770901)) (q (w 0x18e641281431989 0x1204075813f0269 0x12b44fa8480826b 0x1822240c639027e) (w 0x350a4bbc0930122 0x2b12089c0a70226 0x120631c8481027e 0x25da4f9ca09113d))) (q (q (w 0x34425a812117d6 0x2e42a280c1023a 0x1d44f9867b0a0a 0x4fc451807b00f2) (w 0x120400b863907c6 0x1e615282f480eb 0x4fc042853d0199 0x34403f8d2881a3)) (q (w 0x1d400a810b00f2 0x5c282813f0cf6 0x1e645186390902 0x141405380c11a85) (w 0x12dc2a2407f802e 0x5c282802f00fa 0x48403c811880fb 0x228c282807f00fa)))) (q (q (q (w 0x120400b8639027e 0x1d409a863880f3 0x2e478f407580f2 0x44c065407580ea) (w 0x182203cc02f096e 0x524421407f84d6 0x1d603a88050172 0x104c06a8d670bdd)) (q (w 0xc1a053c05d086e 0x10642f740c1953e 0x88441d40cb87fe 0x209c0ad88b681a3) (w 0x1e44716862081ab 0xb4c36a86930f56 0x93c701410b859e 0x61c0f98e268227))) (q (q (w 0x4d65148de4823b 0x1902110c0dd11fd 0x20ea17ac2d712d2 0x36439e42218442) (w 0x69415c41438286 0x12c464341a58576 0x20d40b08f3087c7 0x12d625684888903)) (q (w 0x1c6225bc4f70bfd 0x2a9c43d44f7934e 0x17844e880371896 0xddc1df83c31136) (w 0x18241bc839f08fa 0x244421848f165a 0xebc0698bd101f2 0x228c03a899b099e))))) (w 0x39f88b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(9,24846642993039092099235815724867576661325478240270),(12,1277980),(14,109962371203209),(20,136354609979506),(30,7890565457472423925014783756255249),(32,121510666289266),(43,193138595101796550231355113478),(51,72846193301957050977468559),(55,126456119107681),(57,1008923428546789520),(58,12214255649),(59,62476170260686007257792003055032827938),(60,564568665895151981096003018888),(62,564568665895151981096003018889),(63,134154512384051),(65,62871780364736984255660168),(76,30239791251481),(77,32989040082969),(80,959382181297471641),(81,8117414168678488031372),(83,5111763977948954719381432126767249),(84,12550791327),(87,245128752427184559622486941706),(89,1117024664419754081),(91,9150621008333282426977),(92,12215115830),(95,940939013525403961419945697309),(96,52177229451551811489398441050619756571),(97,409845160357371918),(101,827016792731173939707174797382),(103,9150517408498885935224),(104,1139547055636545569),(106,1008908581581832225),(114,37782879903088132489469969),(127,71032804604059206840533146),(129,11031603344631304355874),(131,1135043461982658749),(132,264946977058585738679398121486),(133,4126125166683064173639764228620411048397471778),(134,86871888756769),(135,127008895623327),(137,487304289940056460222226387314046782455842),(142,8486344547104082747565),(146,1288072926217846801),(147,1085494517682487497),(148,856730678146176996341057290266),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,9335106446426457358490),(154,792356586808438597562869219360),(160,131953946189999),(161,409870999954382877),(163,10469253145),(167,436899746691670033),(170,1080949682677227553),(171,123155772473377),(172,113808983597131),(174,86871620321313),(175,1425454),(194,14905419600110310195234),(198,136351858401432),(210,767611684168065468537604784168),(211,10847144912192706764806),(212,74961887160650264221007992),(216,1040455772025569327),(217,123155504037921),(219,8486511180284925698087),(223,891425031574011810672575840326),(227,96218677321870),(230,128104850071694),(232,9298240006267967332527),(233,1040455770481967273),(237,72846340961464289745772680),(246,10994520702001000833034),(247,10994736874783114616842),(248,10994736881380184383498),(254,50583642456090),(256,3549773284930045095102916887576602),(262,15100788766),(264,129207314800794),(266,1026919682966642856),(268,842273747243212914),(269,1058470170803470504),(271,129206173704365),(272,9150566931048664883227),(274,8892389092256384262289),(284,11585118260682304167978),(285,1116995523670302840),(287,792729752825061391),(289,792729752825872427),(299,65894057930196371574030368),(306,8892371075658583056529),(308,131953543487632),(314,1378133375436881971),(315,1378164161762459699),(316,1378164162030895155),(318,12349530293),(319,102816619053134),(321,12148170866),(323,102816619585650),(324,12282388594),(325,12550824050),(330,20771215915279992792381778674554478618),(331,8043600130098720235574),(332,517973337956999210),(334,63779392602162),(335,1040433231030558895),(337,9187523502580511989875),(339,30789479956497),(352,1080965627676819609),(353,1040432681274720431),(366,544999332492271641),(372,614054529363309102598229131288),(378,4464634540573118095392),(379,136351858475160),(380,1441182670238515217),(390,94909974516707936260407322),(392,58830449360938),(395,846779546229489707),(407,1058469621383405766),(409,14020088509751536082989),(416,2515266397298923014271456770277404),(420,131953878859837),(427,163425616602537183590800769030),(428,93700606493217123155779634),(437,37781108803955435071840270),(439,14794739153262386675778),(446,1468216364308684806),(447,1468229558448218118),(460,481935193277063182),(463,990912326759497782),(464,9187559539074044993651),(466,8670996655769617293516),(467,1117015863494377505),(468,102816619380850),(470,6789158511833712328848),(472,2515308499047396165929477815418908),(473,102815008792729),(475,16711950546),(477,1085481871217631337),(478,12175328519691929477130),(484,1053962723422486682),(488,1630361895557537869),(494,26391433527334),(497,905309847033118865),(508,1711436585663037499),(511,1504246261309063238),(512,12322785372643846045710),(513,1504246261309063182),(514,1504246261309030414),(515,1504245711217672206),(516,916151800548483178192161366066),(518,1585382524065644576),(520,1080966175754780720),(531,69823841746828046554751146),(533,62569475050789542951002254),(534,9298140883638609731611),(536,13651113095330338922551),(538,1080994218401956027),(541,1085492868750647441),(542,37783175096033157212422223),(543,52174511276858908223245567086349860904),(544,8892344068353730928655),(546,96768768688143),(549,185823505580115),(550,3394610786062217854990),(552,14295916658),(554,8634067138824910782578),(555,136355616096376),(556,14698569842),(558,1728626),(559,120960977199218),(560,53332421509149),(566,25942769225122153660669548427196984680334556897306),(568,2028471240184721324206693374050310),(572,10551803340134145040398),(576,123155772538913),(578,1053928081825996833),(579,1026936177453219993),(592,2028481147634192094949027329687558),(596,69823878784449526273507442),(597,1013429225384730678),(599,16711803081),(602,15101214873),(603,9335038905074752634913),(606,1558296054712647754),(607,1558296054712647706),(608,1558296054712582170),(609,1558295504352788506),(613,128657558978714),(627,123314123386407213708361757),(629,299615947582706756296670543944),(631,4237311749011185027091816076414821594164592668),(632,2515266406971510306941989988876316),(635,125359493963890),(637,1139536064883155144),(642,1026944424931295389),(644,11807033199947459985440),(645,1139536064882999453),(646,86871888822305),(648,139100771557490),(649,9298276019114752237646),(650,856727051368718126063106515003),(651,1135028616763613340),(653,563013731606028348),(654,12987052816778924777545),(655,53330340937759),(656,9150404802557564420126),(657,1008919576698273825),(658,8892371100401084874866),(659,450647957179610338971116322833),(661,1040456872140988561),(662,7018540696129529389610611375349786),(663,29319845722925073020043334),(664,1585320401323098144),(665,1585320401323032608),(666,1585320401054597152),(667,129207784546474),(669,123705796845721),(671,4612208495361817772064),(673,309521584070553912365539541018),(677,194620672491619),(678,194621209362531),(679,194621209395299),(680,129208120270962),(681,15705358563),(682,15436898419),(683,15705333875),(694,1085468127255675049),(703,1080990919330308294),(710,1621353597059530792),(711,1621361843598065704),(712,1121528813870399695),(713,1040418382992457758),(715,1058466322915647630),(716,1121523315976298665),(718,2176968032515577339926),(719,1117020816129196200),(720,9150666051479267631279),(723,14497013926),(727,12323397862743259471889),(740,1819514179955556396),(741,168799163856272483142405535100312119197730),(746,53330005327897),(747,164716107881909672765056276547289361956896),(749,8892375592454766067885),(750,247616118444883924500302872582),(751,1135039063399415980),(752,1053962721274683506),(753,1135037413930401964),(754,1135039063399170220),(755,927828394320977935),(756,927828394858102817),(757,9150593983438795636888),(758,1085494518957351078),(760,8671010171516435923058),(761,14161477815),(768,9334998371030180708458),(769,9187537021627946123378),(770,134155586912370),(771,37783175028475312430604314),(772,134154512908402),(773,124258908258418),(780,1040456873349456029),(782,13724918087124272185396),(783,309521584070576447957808676896),(784,921139219441970303187357696050),(785,139104933027954),(786,517972787932479526),(787,9298212975317508284491),(788,139102516559986),(789,114910240571529),(790,1058472916629209118),(791,136355884990579),(792,1135039055613829235),(793,1135043461982658740),(795,125909115060257),(798,247724369865023502),(803,10469253151),(804,1085496717980688557),(805,8264952087524081336353),(808,67707889516590669651984416),(810,123705662603297),(813,4888496507157277491996741264146464),(818,2213825487468602064910),(819,1058466873409683663),(821,131956428996641),(822,12282405017),(824,432),(832,1751936541212622854),(833,355810211233259542),(834,1769950939722104838),(835,297135835857880420980431011864),(836,1787965338231586822),(837,14315123789751604543522),(838,282280554242613596177798856738),(839,1823994135250550790),(840,1842008533760032774),(841,15089887040847405711394),(842,3449143),(843,8892357580805170086086),(844,3514655),(845,3547451),(846,1810645),(847,12765628834750780792858),(849,128657693171867),(850,3481873),(851,3514641),(854,1765440742353985542),(855,1026944424126046322),(857,3514649),(858,3547417),(859,3186971),(860,85771571437601),(861,3318043),(863,3416349),(864,3514653),(865,3547421),(866,3121439),(869,2312459641490674747247342876098591),(870,69822218379238736633528346),(871,13208413748962376736809),(872,14499591230488700059682),(873,32947139636544433371283490),(874,14794739135668052885538),(875,62476170260686008290953803965177364546),(876,3187043),(877,132503365976118),(878,3186983),(881,3186987),(884,3350827),(885,8523350638987691802726),(886,1008892086827352125),(887,69519064483545852848431127),(888,463901001343385614),(890,3547439),(891,10671595665),(892,3186995),(895,3350835),(896,3383607),(898,138550948626493),(899,11437499272096421175334),(901,3547447),(902,1040456872946712730),(903,128657491878089),(904,32989308665882),(905,15369625702),(906,11437765008663691845682),(908,125359023669362),(909,14020088509750865256508),(910,1085481322938507406),(916,3547457),(917,102815746965618),(918,10604478497),(919,14647165200672710262850),(920,3285329),(921,3318091),(922,14942313105852063088706),(923,15052993570294320398402),(924,513466439257718867),(926,355810211233259546),(927,14698143777),(928,2028404384168011874736454016098319),(929,3579064710499651502097),(930,32039412254177977467748358),(931,3383631),(932,3481935),(933,3514703),(935,4612231017210728374301),(937,15791237118816493502490),(938,3187027),(940,127008895525006),(942,66524480462880),(943,1139513522008596634),(944,3383643),(945,1292583126337929242),(946,846779546565058674),(947,3514715),(949,111838108835827811588194388),(950,1441184320109936669),(952,1135020366264647741),(954,3514721),(955,1116994974383554617),(957,2454431560583041301546289728946210),(960,1876193),(961,1026940026213752974),(962,3449191),(963,11585073225236054728730),(964,134155586986098),(969,3416427),(970,3481963),(971,15100739608),(972,1441249195926708280),(975,1053945129088696474),(976,128657021952174),(977,2176931990524217401358),(978,3416435),(979,3449203),(982,109412029908202684592807978),(984,9298276040562477572281),(986,3088737),(987,123709622050970),(989,16711606386),(990,5111761502069282085066998114803744),(991,1012672735531866478068896120864),(993,563016481593065532),(994,10551785325185745502233),(996,129207382008015),(997,3383667),(998,563016481593196636),(999,420),(1000,424),(1001,428),(1002,1441254696504721440),(1003,11585118278274758623263),(1007,932333094467485841),(1019,481935193277063238),(1022,9150670547381374222488),(1025,1630397080533745738),(1035,4243233054552609906714),(1037,7969835713589836644495),(1041,824185123242246158),(1046,981870487184031777),(1050,123155503128600),(1052,127005875363897),(1056,1058466323519676623),(1064,132503634182202),(1068,1769586),(1071,13318999609771288756258),(1082,1072109273214080734491128037431),(1086,103366643654770),(1088,8117553796213210562703),(1089,36574286124867380446691360),(1090,11806479189566281744401),(1091,1630361895557636173),(1092,13355924648406880313355),(1093,64473846090296095888964230058988584994),(1094,123707608785053),(1095,12765561280206010277919),(1096,31738066265495212992593954),(1097,9297870661063897899023),(1098,100954161428869262558674958),(1109,117269494288334069109948482),(1121,20771357899574858552920570202153041951),(1131,124259512238194),(1141,66499000275189672045895722),(1150,20771641853318679663114797128268120081),(1158,824254950284402785),(1167,1040456872141119647),(1168,1032479775902164654429017956383),(1172,74960116142587303669530654),(1174,10201333784),(1178,7600878292668978028559),(1181,9150512881256066441231),(1184,8264852962146884255774),(1185,1945599024791339022),(1187,1008919576832491553),(1188,125359158403281),(1189,8744783628215493673102),(1190,12282380345),(1191,3383583),(1192,12986944727088460570656),(1193,270246216292581401),(1194,8264979067335235330075),(1195,9150621011629736509529),(1196,4026925088),(1197,1117024664016846937),(1198,10551947470165694996502),(1199,1058459725644046478),(1200,932357836364963985),(1201,2066251526631850197006),(1202,102816283074587),(1203,3449209),(1205,1630431714076123171),(1206,16980508768),(1207,623987673857896909578877263898),(1208,125358889861273),(1209,8377647825138995449960361045000223),(1210,36574286124865180886564896),(1211,16375832690),(1212,124259109585010),(1213,409860003831472150),(1214,17594266599438),(1215,413),(1216,66528238829624),(1217,32438948806682),(1218,29319698112917294823981078),(1219,2213825479221526577166),(1220,1058472919582457970),(1221,53332220182560),(1222,3383611),(1223,12617998506),(1224,708167596529302768272017711126),(1225,3481959),(1226,123155906691105),(1227,12550660129),(1228,8670996659068152176843),(1229,120960977551474),(1230,10551893412126692425745),(1231,7600896314770914394139),(1232,8412692695292820635790),(1233,1026937277300465809),(1234,70730425516595134570651674),(1235,15167873138),(1236,3547423),(1237,1058448728514674830),(1238,11142297321521979711530),(1239,102816686727282),(1240,846779546565165170),(1241,1080983767806124125),(1242,9298276029012705771609),(1243,262473513392673069347169959946),(1244,13208693013371295645766),(1245,1053965468711075873),(1246,10551947470165694996494),(1247,1013393482733314071),(1248,126456119541915),(1249,66196141946244982651985978),(1250,11142315338119512449038),(1251,129206643695786),(1252,981898531575742554),(1253,32947139636544433706827810),(1254,1080983769818849307),(1255,1396182408629731366),(1257,4612167936026800947247),(1258,1135043461982617785),(1259,1080966175754780699),(1260,1040455772629549103),(1261,1085481321395208337),(1262,10551974489564368805902),(1263,2629947),(1264,37782510797050629058805791),(1265,31738066224962816346259490),(1266,1044962122311065775),(1267,132506184548448),(1268,16926990841650492131688462),(1269,3121505),(1270,37783211944482009621430304),(1271,123705729695897),(1272,53332488683552),(1274,10738720925),(1275,120410550640754),(1276,37783211944481457986469920),(1277,37783396492986987569217565),(1278,29319845736440270149992480),(1279,123155906789409),(1280,3416379),(1281,134155586650226),(1282,1008885487811043375),(1283,87421711761561),(1285,127007553347786),(1286,264949393987766175309473579014),(1287,3481903),(1288,1693419988130242616),(1289,1622171),(1290,121502545149984),(1291,76171182131347188388020378),(1292,4464634531777025081376),(1293,37783174879837282938126358),(1294,17594266632206),(1295,2547999),(1296,463901001410535438),(1297,127005875388591),(1298,1035928531287408799),(1299,3416445),(1300,1117015865104793657),(1301,113811198828698),(1302,932341891634380959),(1303,14315123807345938333762),(1304,1135006073687965820),(1305,1135037413930401981),(1306,12550668447),(1307,15436726386),(1308,15369388146),(1309,53332488618016),(1310,1035927981598785551),(1311,37781108803954884980383758),(1312,120409073901710),(1313,1794264),(1314,8670811988390866919538),(1315,563016481593032760),(1316,123615100291544634567647238),(1317,3652689537967054733318),(1318,52174531574135881641439197620817240110),(1319,1062978720179241074),(1320,2213825487468333629454),(1321,1085496714558021798),(1322,29319845682389374684241934),(1323,3416411),(1324,1058472920119394418),(1325,343040850929851255783342841529203555516430),(1326,30790016974870),(1327,76170997447705630625464474),(1328,1135035759427665981),(1329,416),(1330,8633787858466026315806),(1331,15168102514),(1332,8634112177563386011744),(1333,15503646834),(1334,1135011021960126620),(1335,15369650290),(1336,1769685),(1337,1745049),(1338,12550865079),(1339,1135030266030686301),(1340,120410080493682),(1341,131951999811617),(1342,17594266632214),(1343,4612208486565724749856),(1344,4612208486565456117789),(1345,481918149437308975),(1346,8486484158686758821927),(1347,131951999328289),(1348,3039543),(1349,66527433523256),(1350,102816753819802),(1351,15705333971),(1352,2028436574840827119644608366379039),(1353,145657469730896578290034604044681839108122),(1354,29319698112943136233275424),(1355,1139535512979595432),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1360,11142315338119445266446),(1361,68723436568618),(1362,13651153631026661179442),(1363,1053944579131490446),(1364,136349642858551),(1365,1085463728604979342),(1366,9150639005139001606187),(1367,1794137),(1368,14020088505352482938909),(1369,940939013525403965817992208413),(1370,1085492868750647503),(1371,9298276030116244635762),(1372,1062978719844098255),(1373,13208332681418425950255),(1374,12322888955985366491143),(1375,11806461172968749006865),(1376,1139543212648317098),(1377,8670996655768945770638),(1378,972865490979594376),(1379,1908937),(1380,1058448728581857422),(1381,16979836958),(1382,1085490661941551163),(1383,25841274978329),(1384,14698496187),(1385,37783396411922746918273056),(1386,136901480038553),(1387,120960977617083),(1388,1053962173465280654),(1389,103915594293390),(1390,19949416053143706691256326),(1391,986391134678106271),(1392,810742502202261534),(1393,76171477238698530483658866),(1394,12550660238),(1395,945857637244936334),(1396,127243907139973097386860582),(1397,9298086821201158496334),(1398,1116980129165148250),(1399,102816619479154),(1400,131951059410991),(1401,131953073455153),(1402,10671595553),(1403,14497210569),(1404,15101190345),(1405,623996741871657937073956601970),(1406,977381185167450166),(1407,1026944424931451080),(1408,125359158345932),(1409,1040455772629549230),(1410,125359158345937),(1411,960738189015586722443776229393),(1412,15436759246),(1413,1720521),(1414,120410617782426),(1415,1117015867454496920),(1416,125359426838732),(1417,12323141198247101071439),(1418,122408351372412926619615298),(1419,63779392733266),(1420,9150666051479267909830),(1421,8560329705972183711912),(1422,1085491219147604166),(1423,126456253759655),(1424,126456119574702),(1425,11437526324480443850790),(1426,66524144861216),(1427,139103389261938),(1428,842273747041992818),(1429,37783211921946417352228890),(1430,14698610802),(1431,1139539913039519898),(1432,15089999657227509891106),(1433,819742001720664094),(1434,68723436552224),(1435,1058466322915647686),(1436,6715263390866586460175),(1437,12765709902292852490266),(1438,12349530226),(1439,1062978720179503218),(1440,436899197002973213),(1441,563003285641297949),(1442,3288653839),(1443,563003285842886688),(1444,481935743771099215),(1445,563003285842837578),(1446,436899196801646618),(1447,32989308600346),(1448,1441220603993653277),(1449,120410080764018),(1450,126458334208174),(1451,134702725243050),(1452,8412665670396320243912),(1453,515043509127709532471063355532),(1454,15503868111),(1455,29319845736440270149648410),(1456,74961407522773702231875638),(1457,14765744315),(1458,1139539913509396685),(1459,15100985398),(1460,87421443252366),(1461,9298176929482153582706),(1462,986375740105891982),(1463,120960977182834),(1464,1085494518957400233),(1465,12987052816778052313120),(1466,16980377696),(1467,106394622792095407274688544),(1468,563003285641101341),(1469,1630427866859126826),(1470,15168348274),(1471,76171182131349938308202610),(1473,1080990366620311591),(1474,53330273763357),(1475,37783396411922744837668895),(1476,12322861933837510909966),(1477,4612095878432226017311),(1478,16926990841650492131713038),(1480,517946946456313882),(1481,9298276037806315470904),(1482,1720409),(1483,623996741465770981068261556284),(1484,2515308503280075497729613917339700),(1485,7140032177226632345236223594078240),(1486,16712114386),(1487,94904624852840169098043423),(1488,103366643630194),(1489,1058466873409683661),(1490,100616455323807),(1491,134153036587122),(1492,8707921672962785788108),(1493,15503843483),(1494,31738066224962816346284066),(1495,8117414155484147163281),(1496,101167351988383),(1497,15436832974),(1498,9297807598024261525520),(1499,14496825503),(1500,76171477031524700146016371),(1501,15503843442),(1502,8855139800491848597592),(1503,1098993770350174322),(1504,4026990624),(1505,347),(1506,1121523315976560825),(1507,96768432914478),(1508,8670816494190054449266),(1509,1008926173902356513),(1510,128107802738802),(1511,12349530163),(1513,63140865388218089759925032312006836290),(1514,96218407903247),(1515,32947139645564276338409478),(1516,1666430276203339874),(1517,120402764980251),(1518,1769555),(1519,126457998663854),(1520,990895282853224588),(1521,1720391),(1522,1441220608355901472),(1523,1058473471284396146),(1524,113652309244507546731610184),(1525,1135043461982617789),(1526,1666456664415027250),(1527,1099007517198532722),(1528,15503917257),(1529,37480722140563735033741346),(1530,96723215838844014482128951),(1531,120960977617053),(1532,124259512279154),(1533,132506655146185),(1534,219909976653907),(1535,8671010171516301705330),(1536,127558852616358),(1537,1134992876326101023),(1538,1085496717980950733),(1539,14765744330),(1540,71032435525044950306791539),(1541,128656753483890),(1542,3758489632),(1543,945853788820029593),(1544,15168135282),(1545,8597218666330316988586),(1546,11806479223651947511833),(1547,125359023710322),(1548,120960977158219),(1549,8265069173412978876431),(1550,129208119681138),(1551,170157800778040556971716553478144728039458),(1552,1026942225773822109),(1553,299616551934913580619228512281),(1554,11437526317883373985814),(1555,1247046469598402444111371694857564723497525701960879218163743306932296),(1556,8486322008206566809616),(1557,136904500256972),(1558,1121523315976560841),(1559,1026944424931451097),(1560,1441220604195176480),(1561,9187528014428624052377),(1562,14295441522),(1563,1441220604195110944),(1564,108816532386240517144068136),(1565,1040451924406165709),(1566,12550856870),(1567,4612167953620597448730),(1568,1053962723153625202),(1569,1121523316110778572),(1570,9187519005579498045585),(1573,7600878300365559554063),(1574,8782530966338077492384473463119886),(1575,127008761307302),(1576,8043600154838469697559),(1577,932332544577454225),(1578,127558852821199),(1579,1612398074918617126),(1580,71335294353922738880110792),(1583,247603725700719154157431570448),(1584,15503917263),(1585,747805852612901954708832616486),(1586,1441218403963764753),(1587,8412701696994047139994),(1588,13651153627726985224245),(1589,297140974714950986839901093940),(1590,1026942225639629000),(1591,14020088512500852293692),(1592,931007081019835655304376189044),(1593,127005942538415),(1595,15503843417),(1597,1058460275534569670),(1598,123314123386405014953541657),(1599,623988277582909994478114914452),(1600,8117414171977224265882),(1601,37783396492985339107278880),(1603,7969898749689559416977),(1605,68916852234211894783967389),(1606,990894734506721437),(1607,12214796342),(1608,57128644878783260614418486),(1609,10671595673),(1610,8043708259925788049435),(1611,15101116569),(1612,16980033590),(1614,117570471193471488694116358),(1615,136351656902713),(1616,12214829110),(1617,14020966716625668972576),(1618,14315123789751940145186),(1619,1058448728716075162),(1620,122407096840658888262115334),(1621,1639378441399312428),(1623,14905419600110645796898),(1624,102816485294234),(1625,9150404814659709632569),(1626,13651153631026661310546),(1627,132503365746742),(1628,15503941839),(1629,1058449279075868826),(1630,1035927981598785678),(1631,124807925784691),(1632,1058470171944542378),(1633,1044962122311000233),(1634,12214255646),(1635,1666447868322136114),(1636,8670987648019868377263),(1637,28723388447),(1639,126457663119534),(1640,1040428282691272873),(1641,66498447071048940483936400),(1642,6369300612288459218998474782474287),(1644,255045873673483133110347685898),(1648,1769651),(1649,139100771688618),(1650,102815008792721),(1651,16980066362),(1652,12483264570),(1653,842269349196808334),(1654,1058448729051619482),(1655,1080987069696835665),(1656,1135026963334570077),(1658,123705729687694),(1659,15975704552955713945614),(1661,9150593952648576835612),(1662,9150566928848098377817),(1663,1116992773749678110),(1664,15101018170),(1665,12483035194),(1667,60150102410084754279964678472482504744),(1672,927837191421509776),(1673,4624936612328584705020866029781128),(1676,8634112154473641828406),(1677,1058470170803527855),(1678,120410080772283),(1679,381),(1680,1026944424327389329),(1681,1085496717980590253),(1682,990912328639144093),(1683,126458334396616),(1685,9298140884736309698590),(1686,1085496716705767622),(1688,132501755133982),(1689,614090803558139179633424580776),(1690,5030631863957386563715866889134251),(1691,119861063303371),(1693,136355548438583),(1694,136355549462585),(1695,353),(1696,9150666008039900545056),(1698,10671570959),(1699,111833718681875605451677746),(1700,13208386729564038815782),(1702,4026990640),(1704,12685074613),(1705,1058448728514699406),(1706,15436726451),(1707,481917599077490714),(1708,8707921672960638042284),(1710,1116991675178483832),(1711,932346290217803935),(1712,13355924648408021327914),(1713,8670987648569691291822),(1716,1026944424931434653),(1718,124806650757288),(1719,8412557571359201657000),(1721,9150404784419448447030),(1722,8412728727938801459403),(1725,123615100178952994213257226),(1728,9298240006267967250602),(1729,8523422685585540047020),(1730,12765709902292852555850),(1731,11437499272096421175318),(1732,8375664084311025746090),(1733,1139513522210095258),(1734,136901480038569),(1735,409871001766641678),(1736,1040455772025577647),(1737,8043618172539943247899),(1738,8265123242997524987979),(1740,67706708771828323725033504),(1741,927827290380279867),(1742,9150638968851158327395),(1743,4787230566592869173743951543910560),(1745,1035926881885814886),(1746,9150620988537844391975),(1748,411077715929231053555777641852316439298054),(1749,1135043461982658745),(1751,1085496717511073962),(1753,1080966172868272179),(1754,9298140911124588765262),(1756,594274089419844137426158207116),(1758,1441218407722090521),(1759,1414190210337841178),(1760,123315045737123898500644930),(1761,1085494518957334697),(1762,103366643851418),(1763,12550840477),(1764,74962256293718159898493070),(1766,788217906391629969),(1768,1085496716705767594),(1769,1116971880478548015),(1770,11806479223651947700256),(1771,117570471175457090184601610),(1772,27506087995559712257204238),(1773,10884029392041627942946),(1774,960671695881713977011655163933),(1775,10551749296938616569873),(1776,108807751456825608640258088),(1777,108816532174561988472799270),(1779,11437526291494759424041),(1780,30789479899153),(1781,792375319070627035314632597536),(1782,1950091627960090650),(1783,213862125977699),(1784,8707921672962785812686),(1785,4125806661722910743014263376384913609589063714),(1786,549957784193497929607120731413282958934050),(1787,14942159963120948469775),(1788,7870322672225898957079418149060642),(1789,371),(1790,1062978718233125037),(1791,1639378441399263276),(1792,123323642009937538569273382),(1793,59485386955573298366970991795922845730),(1794,86441553765684210439553055),(1795,247607957051781782249547227151),(1797,11806974655902626807840),(1799,1116992773615460380),(1800,34456821090472030252384262),(1801,9298276025712023183453),(1802,1058442131310518414),(1803,9298001285247925452954),(1804,222849156487367541195838406662),(1805,1058466323049865370),(1806,12987070831177367224352),(1807,76169189261416255499747360),(1808,8117288054694580789388),(1809,32947139713105627372126242),(1810,32947139713105627036581922),(1812,282280554353321082217820389410),(1813,9335137998015013806255),(1815,9335061411529963667552),(1816,1085492866602901649),(1818,1116992772810154000),(1819,96723215973965194959642656),(1820,9298140877039728304144),(1821,138554572505149),(1822,1080983767805583387),(1823,335),(1824,32342344752912628957028366),(1825,563003285842821152),(1826,1026924631440031901),(1827,68726725247035),(1828,127005942538409),(1829,563003285104230429),(1830,206716307021912),(1831,32438814482449),(1832,8412710712440176369806),(1833,1441184320109928477),(1834,1117024664420090039),(1835,63140865388218089501526482497327923234),(1836,11807051246232075173920),(1837,2535548817784198423396314847182882),(1838,96722773211589328304013344),(1839,8043618185727237677083),(1840,66498483964537087903039633),(1841,517946396431958042),(1842,16949685320931284633034605010952142854),(1843,1085494515534741673),(1844,1558361475654434842),(1846,1117005969499996217),(1847,122105197404644304371384354),(1848,539769061058762446553242501160),(1849,72538648572195291275821096),(1850,7674566190327541407759),(1851,9298212975316300472413),(1852,792356586586802898517040226336),(1853,104576031436796394391986205),(1854,108203104088588605979025455),(1856,9150639005135377129515),(1857,1080992565912002603),(1858,708177872841491411418101317646),(1859,7600896314764337471503),(1860,131951596675105),(1862,131953476337832),(1863,9150512885652569923662),(1864,1053962723153895598),(1865,8043613682685285965914),(1866,9150422813660022513722),(1867,127008828440743),(1868,9298275989428407902297),(1869,9298275991627162722397),(1870,9298086840441269624910),(1871,9298140900131283918875),(1872,1135039057962475613),(1873,3357573164031870754841),(1874,1117024664487215311),(1876,6369300612288459074867893543829551),(1878,247725469376651278),(1879,6936818032816577216652),(1880,10671472673),(1881,12322780866295170981919),(1882,1117015867118993560),(1883,12683968544),(1885,1085492866602901679),(1886,74961665795205130460020768),(1887,596756014607177867081553363110),(1890,123155906756641),(1891,11807051246232075108384),(1892,9298167939323516395550),(1893,702640715096104976),(1894,1062978719843836079),(1895,11584825526706189361181),(1897,15975362285431414972430),(1898,729171),(1899,4611951761044053114905),(1900,126456388051118),(1901,102815008759953),(1902,96217938993297),(1903,9298240006267967594703),(1904,14161469606),(1905,708177871660773688811612012558),(1906,409860003831472142),(1907,103366643867802),(1908,8412557572458243481754),(1909,103910358843423),(1910,828748653367795848),(1912,1139531116342124698),(1913,1035914782559707169),(1914,113811198836895),(1915,113813212414094),(1916,828762940777127962),(1917,8412634119907006685320),(1918,1080977163420950543),(1919,1080977170870165519),(1920,10552181678238582693913),(1922,66498484090639526938230929),(1923,2957639),(1924,1504280895925338182),(1925,16711827609),(1926,1080959577744703520),(1927,8276094665860160089353458796740640),(1928,52174349017582079009859655311515041832),(1929,1116979579207491614),(1930,6936818032816577257612),(1934,481918149437284378),(1936,990890335050899596),(1937,50031738830877),(1939,3800385095994014294027),(1940,1612345298024603689),(1945,8744765601171123798112),(1946,8634112156672665083962),(1947,8486434619096563007647),(1948,91277847448039477437923375),(1949,16617236411973846406574649498386112518),(1950,1837534625711849512),(1952,14905446625006609326090),(1953,3579082729847909646365),(1954,131951999713313),(1955,30225580672271335360290833),(1956,1135033560404377661),(1957,1080959577744670752),(1958,1116979579208007713),(1959,131956429013025),(1960,97318255058982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27b4184860d00fd 0x22bc03a8897066a 0x2c0428084ff104a 0x1de434d845901a6) (w 0x228c617889f0a62 0xe7c26a849100ea 0x1c6203fc8a30e32 0x2d4c1cf88a3098e)) (q (w 0x30c203fcb2d00fe 0x3cc266439f859a 0x14041df86970906 0x131e57e88a306ea) (w 0x228c615897116c1 0x259c36b44c7898e 0x1f3c4c583d909ca 0x19e44568d7313e2))) (q (q (w 0x1d444c88a10ad6 0x22a4255889f0922 0x131e26388a88a7b 0x1b5a2ffc8a31855) (w 0x226445084e51ae6 0xf64255889f0922 0x175c1d84639915a 0x26040e1820b0726)) (q (w 0x327c2848dbd1516 0x1c7c4568971100a 0x262c2ff8b4709b2 0x124444e89f112fe) (w 0x1d444c88611142 0x227c57e81011146 0xe4c27843b18956 0x2d8464f8a991516)))) (q (q (q (w 0x2bf408088991142 0x262c1ec87cf12ce 0x1244255889f13e2 0x228c4b888ad00ea) (w 0xec62ff83b10976 0x1d5c3b585490c71 0x259c31f839306de 0xf3c450898b115a)) (q (w 0x13943e787a71132 0x227c5a38d7313e2 0x12ac1d880750922 0x229c60288a889e3) (w 0x1d5c3b5854709e2 0x1e9c31f839306de 0x262c44e84e512ce 0x35cc5a389f10f9e))) (q (q (w 0x22644508491115a 0xf3c255889f00ea 0x3462278cca10762 0xec42a38c050a7a) (w 0x12ac44f8b47113a 0x22a403a84911942 0x14f461388a48a13 0x1e142788635114e)) (q (w 0x298c3c987cf0f4e 0x1d5c58a878f0a12 0x131c44d841d06de 0x22844c58b47113a) (w 0x1d424889f109ca 0xf3c65084ab113e 0xfd2278c8990762 0xbc27883c30b9e))))) (q (q (q (q (w 0x131c44d841f0fc2 0x227426a84191152 0x12445a389f11316 0x12ac44f8afd00ea) (w 0x64a1d8cca10762 0x1e6443a41cd839a 0xcac4bf86710e3e 0x131e1938df28957)) (q (w 0xa9a278c2511c9d 0x203c44f87eb05aa 0x384c48741b38366 0x14f616b835a8a13) (w 0x16022e7c0a902bd 0x158c02a8235032a 0xb3477c45d78aca 0x159c2b18ab88bff))) (q (q (w 0x158c2b487888c73 0x1e264a68a468daf 0x19e41428925155e 0x63c0c58a310dae) (w 0x196c14c47998322 0x77419e824b13c6 0x1f541ad8be5181a 0x126432080a90c6e)) (q (w 0x25fc52389670e3e 0x1e04482886d0f9e 0x3b3448c89250dae 0x1b5c5dc85670ac6) (w 0x62c0c88cb31462 0x238a32dc18f0f32 0x18e47a883af0196 0x189448c85bd0436)))) (q (q (q (w 0x1d24248848d06f2 0x368c3e88a47033e 0x32cc32d815f1636 0x159c2b28563124a) (w 0x28c436b87991146 0x19e40c8818f0316 0x1fbc0b18c0c8197 0x1e04482824b04c2)) (q (w 0x1fbc0b18a3a8437 0x18e620c8781120a 0xdc3258b690c6d 0x10dc47183991c86) (w 0x86c2f784190c72 0x32c47a84db0aca 0x62c5188781120a 0x3b3448c8191031e))) (q (q (w 0x32ca10dc5670ac6 0x62c157821b0cf2 0x249210dc18f0322 0x1e04482867900de) (w 0x158c10d88a313ca 0x175c570421b8aca 0x190447183b313c6 0x259c40987131062)) (q (w 0x126419f833d0672 0x1f0c3e786f5093a 0x62c4368671148e 0x241426d818f0322) (w 0x57c48a89250f02 0x18dc1ed8a3a8733 0x20c432083b30ef6 0xcf419c89671026)))))) (q (q (q (q (q (w 0x1f3c24e8493067e 0xe6452387c30f9a 0x21b433c89251772 0x32c47a84db119e) (w 0x62c5188781120a 0x32e10d8191031e 0x62c33c8a751965 0x32c166818f0322)) (q (w 0x32c1458a388197 0x28e404a8a6e8197 0xe6603788a28437 0x1f0c26a856b11d6) (w 0x2414195851b11ea 0x9cc1cc43db8f02 0x16f448c85490bf2 0x1f3c3d383db03ba))) (q (q (w 0x159c2b1821b1772 0x32c45d8781120a 0x6440c7818b1462 0xe6633c89250ad6) (w 0x9c42498499183d 0x93450187890f86 0x2a0c1ee826b049e 0x21b42ac85690ac6)) (q (w 0xcac3c08905119e 0x356458d891903ce 0x32c45d856702be 0x6440c7818b1462) (w 0x16040ca8679124a 0x158c2b28399122a 0x32cc255821a87b7 0x24541ed89e51146)))) (q (q (q (w 0x15942b186790732 0x62c51880cb1176 0x32e33a8191031e 0x62e17984b30545) (w 0x26fa065c0cb1239 0x19cc49f418f895a 0x257407187628323 0xe66579835c8437)) (q (w 0xf6e3f58e390a65 0xdda255c67510b9 0x32c4b843778196 0x158e0658b048ab3) (w 0x121a27dc0cb09f5 0x32c58844878196 0x159e0658b588acb 0x2bea2b4c0cb1341))) (q (q (w 0x32c0c945818196 0x175e0658c2a8327 0x308231bc0cb1291 0x32c28546398196) (w 0x192e06587588a17 0x1e0a32dc0cb0e19 0x32c69046d78196 0x1c4e0658ab48e1b)) (q (w 0x35ba3acc0cb18d9 0x32c58047638196 0x1e0e0658d828f03 0x316238cc0cb0e31) (w 0x32c63347898196 0x1a5e06586968f33 0x3fa357c0cb0d5d 0x32c6ba40ff8196))))) (q (q (q (q (w 0x204e06589988fdf 0x12a2418c0cb1c61 0x32c57f44a98196 0x21d60658d6890db) (w 0x10ea282c0cb0a09 0x32c622443b8196 0x228e0658d1290f7 0x391245dc0cb1915)) (q (w 0x32c72848cf8196 0x856065821491c7 0x3afa475c0cb1345 0x32c77448f58196) (w 0x19e0658066920b 0x3aea48ac0cb1295 0x32c56149198196 0x14960658524923b))) (q (q (w 0x2ffa492c0cb182d 0x32c29549498196 0xe9606583a48a57 0x18622f8c0cb0be1) (w 0x32c62146198196 0x247e065891e9297 0x1f2087c0cb021d 0x32c03c407d8196)) (q (w 0x25360658efa80f3 0x30ba27bc0cb09ed 0x32c0e649698196 0x7362ab8c4e8197) (w 0x2a0c340832d1bb9 0x67440b827301b6 0x3cec05e40db832e 0x30324b8c3d90176)))) (q (q (q (w 0x19cc46c4999856a 0xd941b38cb49343 0x57c0f383109347 0x2746458836706c6) (w 0x1d2c0ee8445080d 0xd8c1b087d30622 0x19e446c444586ce 0x27ce33a88da93cb)) (q (w 0xffc0368b2513c9 0xd843e9874b080e 0x92c13087e506c6 0x3ac4592406d888a) (w 0xdc115867911b2 0x1d2c7598407108e 0xd8c1b087d30622 0x2324036815f06ce))) (q (q (w 0xc6477588cc80db 0x19e446c82d70cfa 0xd9c18881dd108e 0x2d2c466444586c6) (w 0x279633e88db1196 0x774222867515be 0xd941b383630622 0x31dc32144458516)) (q (w 0x183c4d187cb0f66 0x19d446c88db05ae 0x1116222806d0cf2 0x30ec01b8dd91195) (w 0x23342148ef702a2 0xd941b184ad0ab2 0x23624d1cc61070e 0x19e44f189670c8a))))))) (q (q (q (q (q (q (w 0x1f9413682530d92 0x174756863d13ba 0x15ac1b48865006e 0xb54630849113a2) (w 0x111445889a31012 0x334c414436980da 0x26140bc80d301ae 0x11ec23f8419086e)) (q (w 0xda42b48ef7082a 0x31842488387119a 0x20240a480ad0246 0x1b422288b11346) (w 0x5e43f78b1c82f3 0x524056821b1196 0xd941b189a31012 0x31841c384451162))) (q (q (w 0x247c423417980da 0x1b422289d102f2 0x5e6420869680db 0x17c210dce3f1d65) (w 0x86a1b4c551180a 0x5e210dc36306c2 0x5e61e28c61070e 0x2792222c21b1191)) (q (w 0xd941b183690cea 0x2c5a036c06d11a6 0x236446d847f8c1e 0xd9c03686790cea) (w 0xd9c23f406d86ca 0xd8c6c2447f86ca 0x2cb4465456986ca 0xd941b184911696)))) (q (q (q (w 0x19d446d867d119a 0x20c420f87e48be3 0x232465885ef0a5e 0x27dc55b85b90b66) (w 0x13f45e68a791c36 0x349407a84d50c72 0x14be22c836306c2 0x5840778a071011)) (q (w 0xcac28f8bc1108e 0x2d2c465852f1162 0x2d0c414836506c6 0x233433c85f111b6) (w 0x232a297c6750cfa 0x14bc2a98b4b09ee 0x19f4466836506c6 0xb5c23f867511b6))) (q (q (w 0x19e433a88d911b6 0x2c0a036c8d500da 0x37ec2fe45b38aa2 0xcbe19785648b73) (w 0x14ba2f8c67d11a9 0x156446c880905ce 0x235459683c30bae 0x29ac5d9452f9336)) (q (w 0x2264297863d9816 0x18f444c452f80da 0x2cac46d463d80da 0x36bc27f832903ba) (w 0x34c45888290c1a 0x3cc31e86090f02 0x1354144871901fa 0x235403688990a5e))))) (q (q (q (q (w 0x17446fe44ff88b2 0x17042b68d6c8a5f 0x97c123452f8a5e 0x1fbe26d8b868c7b) (w 0x15a2418cd8915c5 0x232c33a88db1786 0x235433e88cd09fe 0x136c22d88ca89ff)) (q (w 0x124424489a111b6 0x1f9420f8a55152a 0x4dc01b813f02ce 0x15a61b18361027a) (w 0x15a420f849d1529 0x281c404836306c2 0x4dc0b387e5027e 0x944411456981d6))) (q (q (w 0x15a4464805f10fe 0x1f9409f813d006e 0x2264075813702ce 0x16e22b4c8cd00da) (w 0x16e627f836506ce 0x27cc46a480984d6 0xb141668bc1067e 0x15a4414815b1012)) (q (w 0x15a6466806d1132 0x26e2404c3291d9d 0x16e43e7826b0f0a 0x22641b3836111a2) (w 0xdc325436780da 0xd941b18dd90b73 0x23342b4884702a2 0x10dc46a484186ce)))) (q (q (q (w 0xdc02185970fca 0x2352432c569108e 0x1e6427e83830d2e 0x4bc41480d309a2) (w 0x332c34c886508f2 0x23342b4884702a2 0x210446583c506ce 0x159c26743839162)) (q (w 0xe0c22245678786 0x211a1c1c569108e 0x282a10dc5690436 0x134431bcc610c6e) (w 0x86c46480fd078a 0x64a10dc38306ce 0x2a3441488db069e 0x137426d8ee7035a))) (q (q (w 0x30f414282c51756 0xd8c630849113fa 0x15a4423815106ca 0x1b444c8367119a) (w 0x1546c7434f9196 0x15a4423836306c2 0x23221b2c21b1196 0xe0c10d8365069e)) (q (w 0x274409988da8437 0x164446c847f1756 0x226411388d311aa 0x13fc2ab836700da) (w 0x15a442384450436 0xd7c5ea81308267 0x1f9210dc7291352 0x107c01b88d51556)))))) (q (q (q (q (q (w 0xd8c1b083ff080e 0x22640d788cd1c7e 0xd9c099887f00da 0x6bc7708b5c869f) (w 0x22641b3813310fe 0x1b61a788c900da 0x1b2099c8131415 0x2c64246406d8be2)) (q (w 0xd3e33d867d0aa2 0x14dc1b0c38506ed 0x34ca1b1c34f0aa2 0x17946c08245030e) (w 0xa241e3840f0cfa 0xd3c29b8989149e 0x15441b1897906e6 0xdda1b1c6770cf6))) (q (q (w 0x11742c043658782 0x330a1b3c6770cf6 0x34d40fd81930196 0xa2c33d82890506) (w 0x25e45d4867d081e 0x2cfc1b3837306ea 0x32e1b1834f0aa2 0x19dc1ba867d16fd)) (q (w 0xd9c1b180cb0b6e 0x12c070812e8197 0xd8e0368d7a869f 0x18f21b3c3431b89) (w 0x59c09d43738356 0x2d6c10e82668707 0xffe0a088c084cf 0x1914321861313c5)))) (q (q (q (w 0x9341278692888b 0x13fe386854488ff 0x6d2262c4c50f01 0x64a2b4c9ab1aa6) (w 0x7e46a98ceb1962 0x16de3c08b628b23 0x1e02050c4530141 0x3ad2229c50f08ee)) (q (w 0x1bb223bc48908f6 0x11ee191891110fa 0x136c70e89eb0cb9 0x1fd40b18b248a1f) (w 0x2e622f2c93d1152 0x17c603684d909ae 0xeae63083ab18a9 0x18f607586f71a21))) (q (q (w 0x1db23f2c14910b9 0x2d944a4415382a6 0x2fc2409c551165a 0x64a414c3771292) (w 0x19d469a8d590356 0x23c479188b69083 0x27c426e88fa908f 0xdc433a8d3490cb)) (q (w 0x1dd426e840c90ff 0x24f431f87b911f6 0x19a408f8019108e 0x7640eb80c9027e) (w 0x161c43f81930b2a 0x234306884117ce 0x299c3058bef0506 0x12444d3845d1822))))) (q (q (q (q (w 0xf943398859161e 0x174c0ee8b3f07d2 0x20a406583710a6e 0x3262a88b271026) (w 0x154422e8b7d0b01 0x24f46ea88c083af 0x180a0ecc93f1152 0x3240eb885908ba)) (q (w 0xfa669e8bc08193 0x5f44cc88a11899 0x19c43418055046a 0x160603687d1141e) (w 0x1b4029804d0d01 0x1cf40128dd68ba7 0xc64460460380da 0x8dc334c1dd05fe))) (q (q (w 0x9ac1488ca50ba6 0x24f469e82b9164a 0x246c43988a91706 0x283c3e7869511d2) (w 0x20a61f483230fa2 0x19a613583230cd1 0x5bc26089b31215 0xd24520813b11f6)) (q (w 0x1a04011801f0706 0x16c33486f10012 0x298c52b8f4b1256 0x32945c18d3d057a) (w 0x1f3c34a83590522 0x89c592891b07d2 0x1b4439893d1152 0x8dc012812e8707)))) (q (q (q (w 0xe0c42b8dd71bee 0xaf41488ca5195e 0x1a54507869906b2 0x1f443e983e9164a) (w 0x246c1138b830f9e 0x34f449e88a910e6 0x31ec547435980da 0xe1c23a855911d6)) (q (w 0x2d74752881918c2 0xe0e454897d015a 0xae46eb82910d15 0xe0c1168049057a) (w 0x1a541268af1049e 0x246c3e783e9164a 0x34f449e88a910e6 0x18fa1acc06d06b2))) (q (q (w 0xe0e2c48573071a 0x2f022b9c55309ed 0x375c45545898bfe 0x27c434c841d069e) (w 0x19a603687d31316 0x97c2f786750bc5 0x68c6f145e3830e 0x942d281a38d02)) (q (w 0x1c44183878d0cbe 0x9ac368868b0c1a 0x18d430582cf0c0a 0x2fe422c8d3d1152) (w 0x19c434d897f0f82 0x246c43987cf0f0a 0x1e340d1460580da 0x18d416786d10d16)))))))) (q (q (q (q (q (q (q (w 0x246c4398d3d1152 0x2f8c2bc41a380da 0x68c2f982c9032a 0x18142a4831103d6) (w 0x94c3e787851182 0x25645e082cd04aa 0xaec50f812c8347 0x18165638c0083d7)) (q (w 0x253c3b78e1d0321 0x31842598ea48323 0x2b140ea80cc8c17 0x75604f84ad02e6) (w 0x21061a381f7131d 0x211e6a98c0900c5 0x38ec09786c50cc5 0x1b1649f885714f6))) (q (q (w 0x41465183e10da5 0x38ec43986c507c3 0x7043638a270d7e 0x3b1c41b893f16a2) (w 0x215c097894f0e3e 0x1c7c76386c5041e 0x1b1642b812f129e 0x8c109868f0b91)) (q (w 0x414331800907aa 0x1afc513812d0982 0x1c7c390894f0ec2 0x1302109c06d09c6) (w 0xf822e4c4e317ae 0x1da43b086c30f82 0x1d121f0c4e30b92 0x1d8408284c107ae)))) (q (q (q (w 0x198c3e387c10d86 0x13c02484e307c2 0x2b240af824d00aa 0x2d4476381c10496) (w 0x138c36280370426 0x168c439893f1c76 0x41647d883710ae 0x20dc42b814512d9)) (q (w 0xf5e1a48bc0828b 0xf8642b834912a5 0x2d3c34c822b08f1 0x230442b87d30822) (w 0x34c53d8349106e 0x57c07980f901fa 0x198e1138b208b93 0x49447446bf8122))) (q (q (w 0x385410f87f5078a 0x253c23c8037048a 0x64c72981f50e3e 0xb2c16682a90392) (w 0x154c30489c1058a 0x24c04880d317f2 0x20dc07e88c110ae 0x49607980f914f6)) (q (w 0x80c0e0874108f1 0xf5c208869904e2 0x1f4c53e8711169e 0x230442b891b10e6) (w 0x1b453d8349106e 0x3e4069812503eb 0x24f2092c0f301fa 0x66c38382db1e16))))) (q (q (q (q (w 0x2c401086810d16 0x20640a28a7d08f2 0xcd419687c5127e 0x398c34c86950662) (w 0x9cc3e987cf0e22 0x24c069891b10e6 0x3f446080f910ae 0x22a449580f3106e)) (q (w 0x165a092c06d024a 0x154c1d2866707d6 0x24446b8b2d146e 0x49401b81458126) (w 0x3e442b80d3143a 0x49607980f90e5a 0x29f41eb82b30e21 0x22a4122c3491182))) (q (q (w 0x24406985c91446 0x29ec092885701fa 0x1c64092c0f901e6 0xd6c0e0843e865b) (w 0xcc6394869b06ba 0x24fa19ac1410f3d 0x1e442c643a59de2 0x10fe69e8b928823)) (q (w 0x17265868781099d 0x1b1604a86c3824a 0x30dc0d18f2918bd 0x54430b86571862) (w 0x19ec339890b127e 0x25fc38f891b10e6 0x1e542d589931182 0x68e19685490fa2)))) (q (q (q (w 0xcd22dbcb0d0b6d 0x275c0fa4335850a 0x2cc0d1866083eb 0x13e449f890b0656) (w 0x28ac42b81f51de2 0xc4474181e302be 0x24ac4bf85490f82 0x386c2ab893309aa)) (q (w 0x32e4460832d024a 0x134c1d784cf066a 0xf720d1c1251c36 0x1f445078aa11c0e) (w 0x116c0d1433580da 0x275c46183a48e83 0x230448d887310ae 0x2a8c49f43a580da))) (q (q (w 0x49422d8ef10e8b 0x36c6a28aa08ed3 0x205c1d28769106e 0x283c3a088a904e6) (w 0x21cc0af8e830fa2 0x386c499832d1236 0x1b4460812508b6 0x36c0928a2a81b7)) (q (w 0x2b40a48a1a874b 0x25c04f881905aa 0xe9442b88c1065a 0x116c778893f0d8a) (w 0x275c1f046c5824a 0x77451e847887c3 0x182c3e989830d32 0x9cc1578e1b0aae)))))) (q (q (q (q (q (w 0xf8440c88371182 0x215c3628a7b13ae 0xcb4092845b074a 0x68c45440db81b6) (w 0x16da06dc45b01b6 0x49606d812508b6 0x68e20c824b0111 0x1e2196c5491265)) (q (w 0x2b54059407980fa 0x116c361407d9446 0x2665788098874b 0xd221f0c16b0fbd) (w 0x5941cc806515ca 0x2d0223cc13f02d6 0x5b441b890b19de 0x3b7409b8a07027e))) (q (q (w 0x5b61d288fb1456 0x25fc38f8479026d 0x222c460447982da 0xec01f8ae50d02) (w 0x28845078695006e 0x24ac5c187d10f9e 0x246c439885918c2 0xee03688a902be)) (q (w 0x1dd42988a071365 0x34f40b182f90e4e 0x124425684b31216 0xf843fa8af30076) (w 0xe940b6815f08f2 0x3d0c53a83488077 0x26cc41b8491018a 0xe84059403f874a)))) (q (q (q (w 0x242c01f885918c2 0x4dc0b58a2b15e6 0xfe01d89ef140e 0xd2406e826b1bd9) (w 0x5041ff807d0ef2 0xfc67780650a66 0x4f448588371366 0x27bc503813f02d6)) (q (w 0xe9447d803b026e 0x14c43ba87528077 0x23044d9815b172a 0x242a01fc349106e) (w 0x3dc075803f096a 0xe9401d80d30126 0x26cc4b6893e807f 0x20dc1d288fb09c6))) (q (q (w 0x12d20adc03b01d6 0x21620b1c03b0126 0xd244f884911722 0x56c07b88c101a6) (w 0x3ac0b1866b1216 0xee01f88a90076 0xfe4d981550a61 0x28a0aac1671b99)) (q (w 0x111c5f640a39aa2 0x1c1a0adcb5d1606 0x57c0ad8b8305aa 0x1c2c139803b1032) (w 0x22a453187a50ce2 0x32f40ee8e6282b7 0x28ac02f891f01a6 0xf5a0adc8a902b6))))) (q (q (q (q (w 0x357c075813f059a 0x56c17e8a2b1dea 0x16c5798cf682c7 0x19c409f813d006e) (w 0x57c5908a250122 0x1fd41668de882cf 0x59c5ae852b0be6 0x20640ad816302be)) (q (w 0x18046d5415b8076 0x302c30485a30f76 0x117442c8b3d0512 0x77c0f280ae82c7) (w 0xb4437882bf0af2 0x1c5401b8b8305b2 0x244515813d02be 0x24ac01d881904d6))) (q (q (w 0x1c2c454848f06f2 0x58c3e889930ce2 0x2be0ad845d16ba 0x24fc01f8af5168d) (w 0x24f41db86231216 0x2bc304860d05ba 0x2164248803b1032 0x58c4bf876f1152)) (q (w 0xe9447d815b08ba 0x3742ff8152807f 0x1c7c17e88370692 0xb540a940af92fe) (w 0x242c589898a82a7 0x27d437b816919de 0x3ac3e9874b15ea 0x206201fc03f11d2)))) (q (q (q (w 0x23ec01f803b015e 0x1c7c0a940af874a 0x20dc01d881912fe 0xfe05788a9007e) (w 0x106c19b833b1ce5 0x2b3c04d84950936 0x20dc4d98bbd1476 0x2064474806519ca)) (q (w 0x3dc09e83a50076 0x28d409f80a902be 0x262057c03f1182 0xec40c80af00b6) (w 0x57c07b813d1216 0x230451a813f0152 0xc5c11b40af807e 0x19c45e086f50646))) (q (q (w 0x30f4166819502a7 0x2bc454828514ea 0x4f40af813f006e 0x230407b80a9146a) (w 0xb9c5e040a9807e 0xec40c8673127a 0x230407b831b0646 0x5bc1cc40af807e)) (q (w 0x1c7c45483ff026e 0x2bc71d897f0136 0x230407b803b1032 0x173a057c0a9007e) (w 0x4dc454816f0132 0xec40c80af050a 0x2a401f88c101ee 0x223401f88c1132e))))))) (q (q (q (q (q (q (w 0xee01f88c10152 0xfe0a483230135 0xec42b80f11742 0x23040a48ea28133) (w 0x215c1d288fb0132 0x117425a40998076 0x26604c80a99032 0x117474682a90c11)) (q (w 0xb1416581c9031a 0x1ec430440af8512 0xa2422e8859167a 0x59e33b867b02b7) (w 0x3b5a04cc0991152 0x24fa0b6c8c1139a 0x1d9446041c98cee 0x1622154c3230656))) (q (q (w 0xe9401d8857139a 0xb46460832b1182 0x5cc16083470235 0xbea160c0f1013e) (w 0x1fd216ccc8d0cf6 0x206416c81751bd2 0x6b430c82cd0582 0x57c61e8b2114ea)) (q (w 0x72416882850282 0xb345ca8b9282eb 0x4640488093058a 0x1e433b809f0132) (w 0x52440c813f0cf6 0xec0ba8f4510ae 0x141429c8c868393 0x206404f8f450392)))) (q (q (q (w 0xec42b81750292 0x27c03c8eae82eb 0x754746407982e6 0x3c41b38079068e) (w 0x135453984fe80f3 0x273419582730a86 0x215c1d280791182 0x24fc0ba88a90076)) (q (w 0x19dc0b9867b127a 0x325a03cc4ad0132 0x2b140ea801b0746 0x5cc03c801b895a) (w 0x338401f831a80f3 0x72601d8857007f 0x21d464183231901 0xfc45442c18922))) (q (q (w 0x3c4160803b10ae 0x24f40a4893f02da 0x215c33d8d3d0cee 0x5d445483a50076) (w 0xfe03c88190132 0x24fc0b680f10391 0x20641d286770a82 0xfc0ba88a900f2)) (q (w 0x2a0201fc03b10ae 0x34f449e8a7b0c62 0x19dc49f84e30cf6 0xe9401f883711f6) (w 0x3a9203cc03b055e 0x3b642ab87bd178a 0x5040828a7502be 0x29ec1d288571c7a))))) (q (q (q (q (w 0xec0fa40998076 0xfc03c88a90132 0x2bc45440798cee 0x215c71e80b512a6) (w 0x19ec01d8079074a 0x2a401f86771c76 0x192c77f403f80f2 0xdc72a8a2302be)) (q (w 0xd6c38f894f025e 0x54414482c5059a 0xfc485803b10ae 0x23a436589328133) (w 0xe9447d8bbb0192 0xec42b8151055e 0x2a60af803f1216 0x38ea057c28915a9))) (q (q (w 0x2ca082c93f0552 0x1d94460807d0152 0xc8c144803f1216 0x2c7a03ec0af0132) (w 0x29d461e814114d6 0x2bc04c807d0692 0x24fc08287ee80fb 0x1eec49e8eb50c52)) (q (w 0xa241d288fb08ba 0x242c01d885702a2 0x17c203ec07d007e 0x14c470e82930726) (w 0x259c3b786430c8a 0x26140f586c9129e 0xc244604099825a 0x17c4135828b0536)))) (q (q (q (w 0x14d430683930c12 0x259c3b786430c8a 0x1b1c364894f1402 0x136c49e845d1236) (w 0xe9447d803f1216 0xd3c01c84248153 0x22ac3978dd70ea2 0x2a2a057c06d09ae)) (q (w 0x21cc29a80af0726 0x34fc1e788fb1236 0x12242ac80a9025e 0x264056881908ba) (w 0x23ec01f890b127a 0xec42b891b074a 0x242a04cc07d1152 0x262054c03f13e2))) (q (q (w 0x54403e80a91a7a 0xfc485803b10ae 0x2e5204cc45d172a 0x64409640a988ba) (w 0x2062057c14b015a 0x26405480af1e16 0x23ec03e88a908ba 0x242c01d8857074a)) (q (w 0x1b4506407d807e 0x2a603686888133 0x1a3a001c06d0005 0x1b434840af80da) (w 0x5b6036836e820b 0x28ba0bac06d0e69 0x1b439b419180da 0x7d603686808393)))))) (q (q (q (q (q (w 0x31aa154c06d0d09 0x1b465442c180da 0xb660368a4885a3 0x336216ec06d15b9) (w 0x1b43bd42f980da 0xd260368b14862f 0x37021b3c06d1b51 0x1b46fb436f80da)) (q (w 0xede0368dd68733 0x139a1ffc06d1939 0x1b470c447980da 0x126e0368bd2892b) (w 0x313226bc06d1c21 0x1b463e44e780da 0x11c603684708a73 0x2a4a2a0c06d12e5))) (q (q (w 0x1b4548454380da 0x17c603686868b6f 0x11b202bc06d00ad 0x1b4787446d80da) (w 0x188e0368f468c03 0xa521abc06d06ad 0x1b401e429580da 0x172e03685ca807b)) (q (w 0x396a314c06d11f9 0x1b4455468180da 0x128603684a08d0b 0x25c2277c06d09dd) (w 0x3c4594406d80da 0x1a2619e83168d0f 0x1a3e0af824b048d 0x3a240a883b310ad)))) (q (q (q (w 0x24fa1d9c90b0cd6 0x21945a388370a22 0xecc48583a511f6 0xece42c8491007e) (w 0x2062335c9651781 0x48c6c9469185aa 0x1b166518cae8d87 0x1b2e25984ad1ca9)) (q (w 0xc0e1ae83030465 0x1a6439486f5025e 0x176a38ac7d30ce2 0x61c0da459f8b3e) (w 0x176e2768a7e836b 0x229c45f8dd5126d 0x392c42e472f9272 0x1fc239ac84d1042))) (q (q (w 0x1cde3f98c290c4a 0x133a3a0c20b13c5 0x7d40c8475188b2 0x13fc3fd47539532) (w 0x12b4601814d0a0a 0x217409f87e5103e 0x244227fc37506e2 0x13fe42e84ff02a2)) (q (w 0x23c6438a7306ed 0x156442e8c030912 0x23e27f87e5103e 0x2174047814d0ff5) (w 0x16ac10482dc811f 0x8ca0a6c3b51ac2 0x1f42104c251008e 0x167a27fcd491326))))) (q (q (q (q (w 0x7ec33c8187043e 0xdc42148dd11416 0x15ac03741fb8782 0x39042f08900843f) (w 0x2bbc1d480f1107a 0x87c49885511272 0x2dac49f8679128a 0x231c13f8055050e)) (q (w 0x24fa10fc8c7135e 0x87c2cfc9110cfa 0x28c410b8764843f 0x1a1c53a82eb05de) (w 0x48c0a4872d103e 0x1d9610f815e8293 0x1da646382871446 0x2b240af805504fd))) (q (q (w 0xea23bdc12f006e 0x1da42a9478181ee 0x231c3c0885d15c6 0x2b6c01b8a5a8ed3) (w 0x20c419180fd01a6 0x7e418c8ca70d0e 0xa1c091821f02be 0x87e3b482cd118e)) (q (w 0x87c343c78110b9 0x3dc594421f918e 0x1da43bd885c8ed3 0x34c1ad871f129e) (w 0x2f245948323043a 0xbf43b2421d83ee 0x24043138e688ecb 0x2bbc51185e11612)))) (q (q (q (w 0x34c1ad871f0ec2 0x87418c8b290646 0xbb41788a3103e6 0xfdc4d782cd043e) (w 0x9fc3b2828705fa 0x524343421d8d0e 0x3c47734149843a 0xc9c19d88c7107a)) (q (w 0xb94345421d8646 0x2f944ac8c0d067a 0x222210fc97f0e3e 0xaa436f42878772) (w 0x1d960fa868a8d0f 0x21cc48d88c1064a 0xc1c01283088ed3 0x1c441598a7c8613))) (q (q (w 0x264c3d3810a8ef7 0x1f3c6068549064e 0x2c9459a89590fa2 0x1e06439891b1266) (w 0xe5400284d908e1 0x2f405d85310a6a 0x7c38486b30eea 0x52c5c682bb03d6)) (q (w 0x3840364395815a 0x27742988535000a 0x1a643ba80bd025a 0x16056814b0d66) (w 0x38426c85f516bd 0x1be40fa816d04f2 0x11cc04e86a90d56 0x2f405d839b000e))))))))) (q (q (q (q (q (q (q (q (w 0x135a003c2930296 0x2c26c83930ea6 0x2774298853501c2 0x1ad44a78779025a) (w 0xaf414980070d62 0x1ee43848a9b0c8a 0x52c0568395000a 0x3b740af4005893a)) (q (w 0x1b60a88844800f 0xa6204ec15110b9 0x6d455340bb8b96 0xa544ac40bd83fe) (w 0x654312414b867e 0x7fe3858670836b 0x57a149cdb31151 0xa7c63941db83b6))) (q (q (w 0x1e1c4ef853c852b 0x2dcc1db8684853f 0x249c34c8775069e 0x201a1c9c4db10f2) (w 0xe564628e951846 0x147c4ac86c108d9 0xe6e66589f11476 0x2d1415a866b025d)) (q (w 0x11c63e986991332 0x106c20183d31475 0x2fea1e9c7d30e96 0x31cc0af44738aae) (w 0x23ea29accaf09b3 0xaa435645cb912a 0x26f44ae80510beb 0x136c3e6466b869e)))) (q (q (q (w 0x19a424981908d0b 0x1f4c34c834f076e 0xc9c0dd8c5e8d53 0x14f459289cf064a) (w 0x1ab612c89948d57 0x1ac622d80f31c35 0x1822359c2a90e75 0xd240c246b588ba)) (q (w 0x22dc76986708e77 0x3bcc48347539212 0x1b603688b68f63 0x91c12481cf0429) (w 0x3cc25b808e842b 0x2442047c9ff08b6 0x5c4a6409d813a 0x31fa123c5010c72))) (q (q (w 0x25c123811b0542 0x3b1409f809f08b6 0x3cc329899513fe 0x1432047c9ff011e) (w 0x2fda079c45b096a 0x23c22d80f309f2 0x6744e7408f8e7e 0x379c2b58df5015e)) (q (w 0x12cc0688e4d1612 0x1c2c4bf87b30922 0x57c3e787a70ce2 0x5fc0ef81e50e0a) (w 0x398c13988171722 0x3460af809301a6 0x1bd420281a30469 0xc43e986710e96))))) (q (q (q (q (w 0x6b406383790326 0x2ec4512848f032a 0x34403a866d174a 0x3b740af80d5027e) (w 0x12242ac8523006e 0x12040ab809300b6 0x101c1da84848063 0x123c1bc87d30e96)) (q (w 0x148c0188a37183a 0x24c0ab803700b6 0x2e42018c08f105a 0xc409d40c78e0a) (w 0x3c744844031827e 0x3460698a37183a 0x24242be8ac10075 0x2e94512848f03ba))) (q (q (w 0x2e5c03a8f231e3a 0x122425980d11722 0x20bc1948eb100b6 0x34c049803111e2) (w 0x57c06a808f027e 0x4dc24081571dba 0x14ea018caf5027e 0xcac3e140d1827e)) (q (w 0x4fc4fa814681ab 0xc601880d10f2e 0x10e4386856514e1 0x2b140ea862a81a3) (w 0x57408684ad027e 0x3882068c03101a2 0xdda079c3eb07de 0x27fc09f80f314e2)))) (q (q (q (w 0x3441ce80931d8a 0x1fda08dc4830062 0x251c0478bcb0832 0x4ee01880d106f2) (w 0x37c42be8f210595 0xfbc1f6813b1376 0x46c24485630ab2 0x23c4ff8ec5027e)) (q (w 0xe741c4803101a2 0x12cc21d867e8237 0x4ee4ca8ec5094e 0x1f043eb8ec918dd) (w 0x17ec3d487cb0d36 0x32422382730c1e 0x2f2c036832b0912 0xc404e8075011e))) (q (q (w 0x55e04980f2828f 0xe9c24486790886 0x27fc762813f028e 0x46c09d839d0712) (w 0x26ea09dc03101a2 0x2f2c20c813b0fee 0xc40688947011e 0x34c079413b86f2)) (q (w 0x110c4e381dd1cc6 0x4fc6f885510cea 0x1d43fb89bb00da 0x2f2c4a3841906f2) (w 0x3b144ff839d0712 0x3ce047803101a2 0x3cc1f685cd0885 0xde408d87f71376)))))) (q (q (q (q (q (w 0x23c5e589470832 0x3441ce813b0062 0x4fc0ab848e81e7 0x3cc762855913fe) (w 0x3cc246803101a2 0x23ac5398ec481e7 0x3440798031132a 0x151457c850481a3)) (q (w 0x265408684ad01e7 0x191a086c13f02ba 0x151457c820d0a0a 0x46e01880d1027e) (w 0x216209dc9db02bd 0xb1451441478f86 0x183c42c4157859a 0x197c1dd8640833b))) (q (q (w 0x55c6a6824b033a 0x27419587d704d6 0x28040a8890b0cea 0x25fc3d98a63144e) (w 0xcac0a3419d874e 0x51e426809d1a56 0x21340a38675150d 0x2f2c03680d1033a)) (q (w 0xc408d83a7011e 0x67c38388588237 0x2d540668075059a 0x51e0af813f013e) (w 0x664193832b17e5 0x189478e82990522 0x26ec60581e7173e 0x6660718a631402)))) (q (q (q (w 0xde40cc81fb0d95 0x1bc247886b109a 0xf3c0478bcb00da 0x57c25884a706ee) (w 0x46c25687b1074e 0x151c29b41998062 0xde4378857903ba 0x1e144af8c7b006e)) (q (w 0x2a820cec19f0f9e 0x6744dd8f391cea 0x1bd40cc8075033e 0x1b409f815f0ce2) (w 0x129c1bb802f0f62 0x27fc068810d0962 0x666018811b095a 0x2f840c9834d0cfd))) (q (q (w 0x238c00a82610d5a 0x66402e8081010a 0x129c1bb802f027e 0x27fc068810d0962) (w 0x206018811b095a 0x142c3b3888f1539 0x4643e98b1709aa 0x27c22e80930a92)) (q (w 0x111c2418c7b1376 0x1ec41bb802f0102 0x12c44ff806d1796 0x4fc08d84ad094e) (w 0xc4068810d011e 0x6240c383508103 0x10ac5f0805d04ce 0x1761b88507005e))))) (q (q (q (q (w 0x19f402e856501e5 0x204762850d0cee 0x344018813f021a 0x4361738a468103) (w 0x151446084d50a29 0x1f4c3b3810d0922 0x2ada08dc67d027e 0x1042a284a308ba)) (q (w 0x17a404785530236 0x34433b87970fca 0x3d340408ec5027e 0x20451b411b8062) (w 0x13542e187cc830f 0x43424885451b3e 0x3d3408d81870aaa 0x3b143cb86770fca))) (q (q (w 0x344018808f027e 0xe8c4a6410d8102 0x349c1b88517091a 0x4fc25685450cee) (w 0x43404080d1011e 0x46e30783f8821b 0x15545d483711a4d 0x1f0404e811b0b86)) (q (w 0x23c1d3808112fe 0x61e086803100da 0xc5c28d81570c81 0x1124135827105fe) (w 0x171c3d6843d0bf2 0x26ec4b585490b8a 0x183c53187a50f26 0x98c6ac4157874e)))) (q (q (q (w 0x161c33f85ef04c2 0x3440c384910c7e 0x170c30789950aaa 0xe9c3e0811b02ae) (w 0x1ec44bf87b3013a 0x23c5e58081128e 0x55e018810d00da 0x3d3a0c3c6930391)) (q (w 0x55c33a810d0062 0x3982040c081146e 0x29cc24483770126 0x1c2c0a3410d813e) (w 0x4341f289610ce2 0x123464383770712 0x1ec4259809f14e6 0x3b144ff899500da))) (q (q (w 0xc409f80810cf6 0x2d242df89ba8103 0x45c1528193042e 0x33400a84470126) (w 0x27c09f8ac50912 0xc44a3808f1796 0x12cc06a83a6819b 0xf9431b8041019a)) (q (w 0x1b404e802f07e2 0x23c282850b06ee 0x13540408a730062 0x16ac23287388083) (w 0x1d9c3c984c10986 0xfd42e187d314c6 0x30744dd83cd076a 0x251c5e580d30ad6))))))) (q (q (q (q (q (q (w 0x2742ec8db8819b 0x289c511811b00d2 0x88c5c88a6300ea 0x1a6191813f0b86) (w 0x1d2c3b3852d1835 0x1d204ec7d31b1e 0x2740af8a231722 0x33403483f5075e)) (q (w 0xe9c247894706f2 0x2eac191806d1796 0x12cc06980930122 0x43408c8121095a) (w 0xf8c1bb8041005e 0x344018808f027e 0x10604f808114e6 0x4fc020801b1329))) (q (q (w 0x6e018872d0062 0x4fc2a286190ca9 0x10604080d10062 0x1a61798c330545) (w 0x177a03ac26102bd 0x32c1e683f50446 0x1745f082e7148e 0x124443a802f0cfa)) (q (w 0x1042b287e51e9a 0x5743cb867b0cee 0x20400d8ec50a1a 0x4fc047803101a2) (w 0x2941a181168037 0xb41a38f148063 0x27fc762801b027e 0x73c4514041932a)))) (q (q (q (w 0x4640c980151dda 0x4fc078809f0062 0x26544ff8ec50036 0xa0405040318082) (w 0x321c00a83770326 0x15644a680f1013e 0x26540208031005e 0x6c09f8ec513fe)) (q (w 0xc633e803e802b 0x4fc00d8a35002a 0x107423582c0802b 0x1c6c3038ad31946) (w 0xcac26d8e43168e 0x1c7c5318a27169a 0x139c338401b92fe 0x123436b848e8083))) (q (q (w 0x20626483ca80bb 0x1aa2047cbdd03f9 0x25fc3b7897b12a2 0x27e02882d8813b) (w 0x2e005800d0c49 0x3601280270621 0x8c2050c2d1195d 0x57a052c1c1037a)) (q (w 0x7cc0af40cb84b6 0x3461668bc0819b 0x57a086cceb02bd 0xcac04d41199aa6) (w 0x51e1958c828243 0x21120abc59102bd 0x382c0af415d9c16 0x67668d815e8333))))) (q (q (q (q (w 0x29320d1c95511e1 0x73e6c381bd86aa 0x4720eac4c706b9 0x6f4618411d84b6) (w 0x28044bf871f166a 0x5f411b41df94c6 0x94411a41e582fe 0x5766ea815c83e7)) (q (w 0xeb20fdc21518e5 0xa24511417782ee 0x216c51f87f883fb 0x376c0d2420d918a) (w 0x88e494885c842b 0x1dfa118c24d0661 0x3292123c54f020a 0x9ac15c425b97ca))) (q (q (w 0x99e741823684c7 0x7ee0d7829503f5 0xa8651d83fb0981 0xa8e01b8aab1275) (w 0x1a64097803703f5 0x12442d342c18fa6 0x6bc33a8e9f168e 0x30c216cc2c10346)) (q (w 0x22d433a89011072 0xb66338872905b2 0x231444b8b730d51 0x1f4c3ba89511172) (w 0xd3613986aa85e7 0x2dcc03bc33d00ed 0x14f43078be5181a 0x3a7c4318777118a)))) (q (q (q (w 0x1dd40d180e31cbe 0x1ecc33887290fa6 0xe4c457435192fe 0x29f4150850909b6) (w 0xa863e98699025e 0xe2644f8dd51221 0xa8445b8393921e 0x295c2b5867506a2)) (q (w 0xb64338872914c6 0xe7624885ae86a3 0x82c3558445083e 0xb5c5b982730a7a) (w 0x22d447f889d0b6e 0xd4443488f311e2 0x1dd43a5856b05b2 0x19c438587290fa6))) (q (q (w 0x54113897f0f66 0xd460088d8e85b3 0x2cc41d1c4930391 0x3a1426d8b4715a6) (w 0x2dcc273824f0cea 0x68c45c88c512a2 0x1a64091873d137a 0x1540f287d30eea)) (q (w 0x19c437a82d902be 0xbd40d343ad802a 0x1b7c2c68611064a 0xaa43c881c9194a) (w 0x93c007810503ea 0xef40088eb28777 0xc146fa8733015e 0xeec5508305846e)))))) (q (q (q (q (q (w 0xc0c06f824f049a 0x2dcc1e9873d1322 0x23c45e588b511fe 0x1540f283ad11e6) (w 0x1ca437a82d902be 0x1e9434c874b0eea 0x48c53187d30ce2 0x22da16cc3f70ad6)) (q (w 0x19d40eb42f385e6 0x13ac5a441d785b2 0x22e446288bf0a3a 0x3a7c4a884db1c3a) (w 0xbca1d6c1a301c6 0x29f416082a10726 0xb640eb896b075a 0x1dd4531879314ae))) (q (q (w 0x19d433887290fa6 0x1cf406483ac83af 0x1f4c3ba81d702be 0x75e00a82d90cea) (w 0xb3444e83490a69 0x14f45c38b7317ca 0xcac3ba87290a3e 0x24043e98671166a)) (q (w 0x2f2c45a88ff0cea 0x75c43488f311e2 0xcac3c341d78246 0x26da16cc8ad128a) (w 0xc5fe43939142 0xef636186cc875b 0x7ea0ebc67d03ad 0xcac14f43cd80c6)))) (q (q (q (w 0x38c19586cc879f 0x33f41738c8287c7 0xb221f2c8ff101a 0xef21f6c1af1d26) (w 0x125c51384ef0202 0x30c450c8721093e 0xfb440683e505ce 0x294c480860f0656)) (q (w 0x22d447981af0cea 0x16e477243bd91fe 0xb044b7815e87db 0xfbe0eb8123192a) (w 0x4ce219813318c1 0xfc626d8c7713e1 0xfbc1f688c7116e 0x23ba1f7c67d0cea))) (q (q (w 0x22cc476889b1baa 0x1ddc52388c687eb 0x12441f683f9918a 0x19c439483f518c2) (w 0xfee0eb867507de 0x2c1c63283271cdd 0x57a215c1f5015e 0x31ea1f1cb8b07c6)) (q (w 0x207c25385590e26 0x9dc1cc86fc8873 0x10f633e88de84ef 0x2f021f1c3e311dd) (w 0x23bc19583e31cda 0xf8e33a81d71166 0x1c4c34b83e70bdd 0x129c2ac824b0b0e))))) (q (q (q (q (w 0x259c403835f0c8a 0x1de43b980050e52 0x22e42488e1d1686 0x225c3bb885110c6) (w 0x2d72002c8c5118e 0xebc01b8dd9088e 0xf9e1c38a0b082a 0xf9c389845116b9)) (q (w 0xfec6308387000a 0x161f783e30cea 0x2a821f1cb3b1451 0x161420a8195006e) (w 0x6bc1de81cc87cf 0x129c0338c7a877b 0x23c41f2864b0ab2 0x48c63083870266))) (q (q (w 0x4c2033c8b50656 0xcd41cc83ff001e 0x9c44d48caf194a 0x2a0c3388b351e3a) (w 0x57c03388f903ce 0xcac4798869077a 0x2cd2033c8b51202 0x2eea118c6710462)) (q (w 0x75c46e867500ce 0xcac5e04067800a 0xb5c33a890103af 0x22d447f8067113a) (w 0x57a002c015000a 0x1a2a033c73d0582 0x126433443bd876e 0x14460409d813a)))) (q (q (q (w 0xfbe41c815e87cb 0xcba1fdc3b118c1 0x25ea197cc61070e 0x19c454809d813a) (w 0x21cc46088e91216 0x273449e88fb1236 0x19dc0ec4443800a 0x19c222c6710e52)) (q (w 0x1447489cd0886 0x7ee0fd815e8887 0x23ec1f283ed0885 0x2e22002c015000a) (w 0x19c022814f17b6 0x1d2c45988b70fc6 0x48c1e6414f8fa6 0x37c1dd830487cb))) (q (q (w 0x7944be87d30e96 0x93412786710dea 0xc165b983d30e7a 0x1fac3f387f90fda) (w 0x57c2f3871504a2 0x1dbc3d2814f07ca 0x15ac091897f14c6 0x53e00285a30976)) (q (w 0xf9620d84e90a65 0x1a4c1f6c5390c01 0x2942221c3e505be 0xb8c16f81a7195e) (w 0xf94250860085bf 0xb7c61887270eea 0xd8c15480af0dbe 0x1902154c32b0156)))))))) (q (q (q (q (q (q (w 0x2f941af835b0e82 0x31cc46382cd0c1e 0xb7e431856b0cea 0x209c38284ed0f85) (w 0xd243e64481918e 0x231c5f28caf0da6 0xf4c127824d0cea 0xb7c0af8e8709ce)) (q (w 0x22cc46288b716e6 0x168c09188b910c6 0x1ecc3b786710e52 0xe7c4a242df92fe) (w 0x328a1cfc67518e6 0xba430b82711a8e 0x93c1268c310552 0x1a0c02a8715128a))) (q (q (w 0x37c1cf815f0cea 0x23b4487806701a6 0xabc2b5892310ee 0x25fc3e086710e52) (w 0x28c2241ca630f4a 0xc9462f82950372 0xd6c10e8879124e 0x294c1668c3106be)) (q (w 0x89c0d7867518e6 0x2d3a10ec72900d6 0x249c18244858456 0xc164bf876f11de) (w 0x1f0c32f84e90da5 0xc14195860f17ca 0x794181824f049a 0x1f0433886f50e52)))) (q (q (q (w 0x96c59a430592fe 0x238443388ef07fe 0x1f0a12dc055009e 0x183c24bcbe51cae) (w 0x93c12689110656 0x96c0f28303060a 0x1f0433886f50e52 0x121459a430392fe)) (q (w 0x19c09788ef0656 0x8740af86750606 0x26a43d282df0906 0x15ac0a7867114c6) (w 0x53e2d180050976 0x125a10ec54b0ed5 0x1b1c4a78a270e3e 0x10041d789c285bf))) (q (q (w 0x1d1c3ba83790a66 0xd7c38f8727091a 0x14cc3da8640860b 0x126419c868113c6) (w 0xd243c7440192ea 0x100417a8a7f0b1a 0x1264182825304aa 0x231c30789750922)) (q (w 0x218c45c80050ad6 0x1143bb8897118a 0x19d445b88b3083e 0xaa182c14f0fc6) (w 0x1c41f286a1040e 0x1a943ba83b7060e 0x1c9439380df131a 0x30dc10689870e3e))))) (q (q (q (q (w 0x9cc20f87a30656 0x22b43fc893b128a 0x22ba015c12310ee 0x872038cb35164a) (w 0x5b40ba87570efa 0xae038802a840f 0xae015807111d9 0x1a64241c3b70079)) (q (w 0x6f416787170d16 0x1b9a242c25504a6 0x7be0f78497815e 0x121450d89e10162) (w 0x9cc129820d01be 0x22b43fc893b128a 0x836091892310ee 0x1f4c4c5874b0739))) (q (q (w 0x37d454481a4873b 0x2abc3a144858dc2 0x2c424280af01be 0xb5c129825513d2) (w 0x21e449387fb04e6 0xe7224fc56b115e 0xec4521439d883e 0x1212250c14f000a)) (q (w 0xe5c0bf82030692 0x320c53f855d0386 0x9cc16b82f513c2 0x127c195860f0942) (w 0xac10680050ad6 0x168c0a783050cea 0xf3c0958a1a893f 0x127c49a889305ae)))) (q (q (q (w 0x19d4015820d0246 0xae2d1814f060a 0x238444d81df11dd 0xc140a785a30056) (w 0x289c277402b8cea 0x8363908469072e 0xdac6418a7f05ea 0xcac30782731baa)) (q (w 0x244444f8a29008a 0x240c48788df0fd6 0x21dc31187f8808b 0x1e94181436b9246) (w 0x1f9a181c73d14c6 0xc0c47088670c46 0x19d4022802b06d6 0x1425d856b060a))) (q (q (w 0x872015c14f0b46 0x1160c8877d0eaa 0xf945b98493040d 0x1f2c4b387750c86) (w 0xd7c38f87230e4e 0x22e400284bb0ad6 0x231430788b71166 0x126419c80768323)) (q (w 0x25fc1fc8bc10f66 0x231c307877710c6 0x231c0c88077918a 0x15ac3bb88b70cea) (w 0x77a0c8c14f0b46 0x22b44a289230b46 0x1bd43018df8840f 0x19c45e08aa3056a)))))) (w 0x9cc19582070d06 0x21dc47688ad128a 0x2079246 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220454363152390),(2,1117019715812147231),(3,87421443252270),(5,517972787932028935),(6,58830448975883),(9,24846642993039092099235815724867576661325478240270),(10,33),(12,1277980),(13,37782510941178462122278938),(14,109962371203209),(20,136354609979506),(21,337600155745882229210078027800917823455263),(24,225),(29,1966239),(30,963203790936997240536834424849),(31,1966305),(32,30224916589484681816432654),(34,549957784092085881588862379315539619709000),(43,23575750736071234615853062),(46,13893157006),(51,8523219964218478682138),(52,9187518998980817264755),(54,1008908581716049953),(55,126456119107681),(56,9297978734806208741408),(57,1008923428546789520),(58,132503030603822),(59,41875712365375260592899546652468453408),(60,16107970675),(62,16107061274),(63,120408737988662),(64,1053958324973297819),(65,62871780364736984255660168),(71,118753430560794),(76,32342455257719094366240774),(77,32989040082969),(78,20106601917395091343323788918999220255),(79,123615579906890551015989263),(80,2028466281170160629202035841130502),(81,8117391650680351178892),(82,1360118426701742121),(83,5111763977948954719381432126767249),(84,218255339896838),(87,222653386407942),(89,1117024664419754081),(91,9150621008333282426977),(92,12215115830),(93,2515303549404408793784615434502178),(94,70730646787499311108546702),(95,940939013525403961419945697309),(96,52177229451551811489398441050619756571),(97,409845160357371918),(99,76169189527141825707958298),(100,15772475506),(101,132503030833198),(102,102815948431406),(103,9150517408498885935224),(104,12415631392),(106,563016481593065531),(109,131956093870266),(114,37782879903088132489469969),(121,8302007725051912388765),(127,8670956116774760267930),(129,11031603344631304355874),(130,224852409663494),(131,1135043461982658749),(132,264946977058585738679398121486),(133,4126125166683064173639764228620411048397471778),(134,842268248410013742),(135,15503941791),(137,487304289940056460222226387314046782455842),(140,1058448728111824942),(141,14020088512500852424763),(142,8892366574258851537069),(144,562982392705581081),(146,16107921615),(147,1085494517682487497),(148,856730678146176996341057290266),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,1085496718316544207),(154,792356586808438597562869219360),(157,1085481321059459118),(160,131953946189999),(161,409870999954382877),(162,1035948321221492850),(163,37783396492985339040170016),(164,1135009922716500082),(165,37782621648639761320222746),(166,7342497225312352008643822783381510),(167,337600155745882229210078027822358300196895),(169,463043377573554475933295181838),(170,788217356501598353),(171,1058448727105191982),(172,113808983597131),(173,1135043460640202866),(174,53173886630980263990690768854676930590),(175,1425454),(177,13893034098),(179,15100993650),(182,1805998431794724936),(186,1824012830304206920),(187,554652754386370299376553853072),(188,1085496718316495055),(194,14905419600110310195234),(195,247613398103517349159771635746),(197,1121523862846251123),(198,136351858401432),(199,1013429216861216791),(200,337600155745882229210078027784971079647263),(201,12081004712),(204,11806974655894640771104),(206,1058470170803527726),(209,8265123232001669980187),(210,767611684168065468537604784168),(211,10847144912192706764806),(212,74961887160650264221007992),(216,1040455772025569327),(217,8264961083726608728111),(218,752164366870962246),(219,8486511180284925698087),(222,6368961373795883984928796530057262),(223,891425031574011810672575840326),(227,96218677321870),(228,1837523629186318408),(230,1053969320290599027),(231,52178486666293329288777659023614132246),(232,9298240006267967332527),(233,1040455770481967273),(234,2268332864237751696078384669001728166583506698423408803872),(235,68723436617760),(236,96723363845208145057464352),(237,72846340961464289342849070),(239,309519770349819125342000234528),(242,166029410197518),(245,16926990841650492131721238),(246,10994520702001000833034),(247,32038231518424479794544646),(248,10994736881380184383498),(249,1360112928539418638),(250,213857293385734),(253,127005875093550),(254,127005875363954),(255,311),(256,3549773284930045095102916887576602),(259,41875712486700640469729281933675069471),(260,1360130521329647633),(262,3579439765654531656797121927446583486213226524),(264,129207314800794),(265,436943330464079867606855939024829863378959),(266,421967084667289578646179748031015021772834),(268,842273747243212914),(269,130872677081337733121826838),(271,117270416733627991049125920),(272,9150566931048664883227),(273,76171477040524195503800350),(274,8892389092256384262289),(280,2535583481010775235092725908193312),(284,11585118260682304167978),(285,1116995523670302840),(287,792729752825061391),(289,792729752825872427),(290,72542412068264951022870554),(291,4206335084794386399238),(299,65894057930196371574030368),(301,53174231508684623505646620383992045583),(305,1396214294534086694),(306,8892371075658583056529),(307,91282754872004453815599118),(308,131953543487632),(314,1378133375436881971),(315,282266651374322593258453327887),(316,1378164162030895155),(318,12349530293),(319,102816619053134),(321,12148170866),(323,13355924648407215857675),(324,12282388594),(325,12550824050),(329,1080966177365057587),(330,127005875413167),(331,8043600130098720235574),(332,517973337956999210),(334,63779392602162),(335,36574249064727902658232346),(336,3858371965182265778337327209261927597938565146),(337,614091104867027177328385187855),(339,30789479956497),(340,766324105029919325252477855659216500709048525795237150730),(352,8523220016995036815386),(353,1040432681274720431),(360,14942272545964605792262),(364,777502516148259315945191202842),(366,2140029502325308604422),(367,390664928867130294257962794742765569982496),(372,614054529363309102598229131288),(377,337597330142431757359596737468186002448407),(378,4464634540573118095392),(379,136351858475160),(380,31133529438104465258635274),(385,23021148751836733640529007401326110076966850002975),(388,1414163272303001611),(390,94909974516707936260407322),(392,58830449360938),(395,299613227610234533879222730786),(406,1080992561147732067),(407,129208120254671),(408,8782565638935489725668479102959648),(409,14020088509751536082989),(410,2170465433432160323809056613744671),(416,2515266397298923014271456770277404),(420,14942425704640249831496),(422,435612939698094217199404732686791027720208),(423,10551947481160811274251),(424,3357663246469174509575),(427,17531416866987304116371462),(428,74962256185607570994757663),(432,127007821758663),(433,15089589791725851959306),(434,1058462474557808840),(435,50180385232885341968731617219062284294),(436,1085496718316494962),(439,15053106169082507141192),(441,1085494515534733454),(443,14228750536),(446,1468216364308684806),(447,1468229558448218118),(449,113652235457531251960594505),(452,792357795734240164254402961440),(457,3691661007475349764659511394893834),(458,5030498141343689653481935330533408),(460,1823983689890258959),(461,2028481148540296019733353320390682),(462,436892596711972881),(463,6490985164274323936077879095812128),(464,9187559539074044993651),(465,123314898163171308555829320),(466,1966299),(467,1117015863494377505),(468,102816619380850),(469,127008761307337),(470,4206235996806491226118),(472,119309226369078),(473,16107659378),(475,14351814606019314769930),(477,90553455116416544154235866884780719657412182260506634),(478,2028377149487147582856308617043978),(484,1053962723422486682),(486,8523323604194110455952),(487,37783396492969395852935194),(488,1630361895557537869),(489,436892599731879950),(491,1080966175619743776),(493,871585958248666644077842006032),(494,26391433527334),(496,932332544376119441),(497,7018327808829524591564149137809434),(498,12987070831176561827872),(499,6125859696912937899834266526113839),(500,1117024661197520928),(502,8276094665860160089348510792810521),(503,127005874397230),(504,8523328075902665580576),(506,792357796619792001923417751584),(508,76171477058551791911370810),(509,1040445325590814774),(511,14351832620417824284678),(512,93547158688892175056152168894401340796468004322033696),(513,1504246261309063182),(514,1504246261309030414),(515,1504245711217672206),(516,916151800548483178192161366066),(518,1585382524065644576),(520,1837526379173314600),(531,69823841746828046554751146),(533,6490670684883363956996053751906310),(534,9298140883638609731611),(536,13651113095330338922551),(538,1080994218401956027),(540,623994626251410549532305358872),(541,132505379938449),(542,132504976359502),(543,9298276037810811986008),(544,8892344068353730928655),(545,479138343840596640478122039811007288967193),(546,9150666048178048385056),(549,185823505580115),(550,3394610786062217854990),(552,14295916658),(553,1135030266232520908),(554,8634067138824910782578),(555,136355616096376),(556,14698569842),(558,1728626),(559,120960977199218),(560,53332421509149),(566,3166841946426044148029137236295895989476368410),(568,56523849355593576647745559),(569,1085496168560533619),(571,1117015867722973336),(572,15052993577442286829597),(573,9298167922278133399613),(575,15089887040847741313058),(576,76169189527145128001282106),(577,7890565455356656166736593024065546),(578,36904265694237312910972332772828237290134542024738),(579,115462412746905),(586,27202970916779489044283398),(587,164379270135814),(589,7707625169460216035147098670899272),(596,8523382169133691535474),(597,132501755363358),(599,16711803081),(606,1558296054712647754),(607,1558296054712647706),(608,1558296054712582170),(609,1558295504352788506),(610,121510733381835),(613,128657558978714),(619,4206118886174890213382),(620,127005942538286),(627,1072086298937728802744458010638),(632,32438747373585),(635,15168397426),(637,139103053766856),(639,517972787999858726),(644,9298276029017134923869),(647,37783211994024354503131168),(648,139100771557490),(649,9298276019114752237646),(653,563013731606028348),(655,53330340937759),(656,9150404802557564420126),(658,1085494518622142578),(659,450647957179610338971116322833),(661,127007485845649),(663,72846451511323793389117610),(664,1585320401323098144),(665,1585320401323032608),(667,129207784546474),(668,15052993577442018426905),(670,1441218405239021600),(671,4612208495361817772064),(672,1022662088029581465168818470943),(673,17780452833154253255857309269333631002),(677,194620672491619),(678,194621209362531),(679,194621209395299),(680,129208120270962),(681,15705358563),(682,15436898419),(683,15705333875),(684,14564294809),(690,15101272268),(691,71032509456153477933236378),(692,8671005645374336917646),(694,1085468127255675049),(697,128658297282674),(703,1080990919330308294),(704,6714970653592272502815),(708,824191721117319194),(710,1621353597059530792),(711,1621361843598065704),(713,1040418382992457758),(715,1058466322915647630),(716,1121523315976298665),(718,2176968032515577339926),(719,16912449632),(720,9150666051479267631279),(729,8671010159969080557682),(731,247611886318976968973818789919),(732,15503843343),(740,14698561690),(741,100954161428939081547038734),(743,12550660142),(745,1751943688910815247),(746,53330005327897),(747,16711885004),(749,37783211944464415287672861),(750,247616118444883924500302872582),(752,1053962721274683506),(753,72846414752957380297089193),(754,9150666024535729119280),(755,927828394320977935),(757,9150593983438795636888),(758,1085494518957351078),(760,36271464338120168576712728),(761,14161477815),(762,1992401495543645290502),(767,824191721117523994),(768,1010265462141132823407404638240),(770,15503794342),(771,37783175028475312430604314),(772,134154512908402),(773,1080990919330226329),(782,13724918087124272185396),(783,309521584070576447957808676896),(784,921139219441970303187357696050),(785,3689560502618242146321),(786,517972787932479526),(787,9298212975317508284491),(788,2535600812172690388554471153336337),(790,1058472916629209118),(791,136355884990579),(792,1135039055613829235),(793,1135043461982658740),(795,127008425763018),(796,121510733349021),(798,113261375905949),(804,1085496717980688557),(805,15503843470),(808,67707889516590669651984416),(813,127008291569818),(817,126456119574575),(818,2213825487468602064910),(819,1058466873409683663),(821,5800994475609989576861643159363608),(824,432),(832,309515236545922659105659748386),(833,355810211233259542),(834,4612231017211466883163),(835,162180246880262),(836,2535600813684069037527286237528098),(837,14315123789751604543522),(838,282280554242613596177798856738),(839,91268994965550),(840,131951596347447),(841,15089887040847405711394),(842,3449143),(844,3514655),(845,3547451),(846,1810645),(847,12765628834750780792858),(849,128657693171867),(851,3514641),(852,1349331213576606419231832020547063060069867543),(853,435612939698057066606588923758007199989776),(855,123709085573234),(856,129207314800797),(857,179772432924678),(858,16376021106),(859,3186971),(860,85771571437601),(861,3318043),(863,126456119386159),(864,3514653),(865,981886983817388059),(866,67133721895107046980672862445612843040),(870,69822218379238736633528346),(871,13208413748962376736809),(872,14499591230488700059682),(873,32947139636544433371283490),(874,14794739135668052885538),(876,3187043),(877,132503365976118),(878,3186983),(881,3186987),(884,3350827),(885,8523350638987691802726),(886,1008892086827352125),(887,69519064483545852848431127),(888,463901001343385614),(890,3547439),(891,10671595665),(892,3186995),(895,3350835),(896,3383607),(898,138550948626493),(899,11437499272096421175334),(901,3547447),(903,128657491878089),(904,32989308665882),(905,132505379938511),(906,2176931999320511864846),(908,14698102898),(909,14020088509750865256508),(910,1085481322938507406),(916,3547457),(917,102815746965618),(918,10604478497),(919,792357796619918102712984354848),(920,3285329),(922,76170591488721168286089246),(923,579425458335449234233570484240),(925,2535548817784198423388617124937762),(926,355810211233259546),(930,1135039051452530730),(931,3383631),(932,3481935),(933,3514703),(935,4612231017210728374301),(936,120960977158258),(937,70730425426523139070091278),(938,3187027),(940,121510599155912),(942,66524480462880),(943,1139513522008596634),(944,3383643),(945,842273747646120104),(946,30225064149929771279663110),(947,3514715),(948,72542411640416939645419526),(949,111838108835827811588194388),(950,1441184320109936669),(952,1135020366264647741),(954,3514721),(955,1116994974383554617),(957,18136064266755552825303066),(960,594281945260645027912400371744),(961,1040434330609311916),(962,3449191),(963,11585073225236054728730),(964,8707921672962383143112),(969,3416427),(970,3481963),(971,15100739608),(972,986399382491603098),(975,1053945129088696474),(976,128657021952174),(979,3449203),(982,109412029908202684592807978),(987,123709622050970),(989,16711606386),(991,1012672735531866478068896120864),(993,563016481593065532),(996,129207382008015),(997,3383667),(998,563016481593196636),(999,420),(1000,424),(1001,428),(1002,1441254696504721440),(1007,932333094467485841),(1022,9150670547381374222488),(1025,1630397080533745738),(1028,1414162721943052317),(1033,1139539913844940914),(1037,7969835713589836644495),(1041,824185123242246158),(1044,74962256289203565623631904),(1050,123155503128600),(1056,129205167038621),(1059,581897712522198554209873543283),(1064,132503634182202),(1068,1769586),(1071,13318999609771288756258),(1074,8855418993431571333149),(1078,123709890977992),(1085,1121523314701451409),(1086,103366643654770),(1088,8117553796213210562703),(1089,36574286124867380446691360),(1090,11806479189566281744401),(1091,1630361895557636173),(1096,31738066265495212992593954),(1117,8080516178031825715357),(1127,103916399558813),(1141,116562259992721),(1146,72844680538322124993282214),(1154,842274846687944858),(1158,824254950284402785),(1162,1067469673812541582),(1164,132503232192687),(1166,1058466322848104590),(1167,127007485976735),(1168,1032479775902164654429017956383),(1170,14698143858),(1174,10201333784),(1184,8264852962146884255774),(1185,1945599024791339022),(1189,136904701501644),(1191,3383583),(1195,9150621011629736509529),(1196,4026925088),(1197,1117024664016846937),(1199,1058459725644046478),(1201,2066251526631850197006),(1203,3449209),(1204,123709890978009),(1206,16980508768),(1210,36574286124865180886564896),(1211,16375832690),(1213,409860003831472150),(1214,17594266599438),(1215,413),(1216,66528238829624),(1221,53332220182560),(1222,3383611),(1223,12617998506),(1225,3481959),(1226,123155906691105),(1228,247724370401951767),(1229,120960977551474),(1230,10551893412126692425745),(1231,7600896314770914394139),(1234,70730425516595134570651674),(1235,15167873138),(1236,3547423),(1237,1058448728514674830),(1238,11142297321521979711530),(1240,846779546565165170),(1241,1080983767806124125),(1242,9298276029012705771609),(1247,1013393482733314071),(1250,11142315338119512449038),(1252,981898531575742554),(1253,32947139636544433706827810),(1254,1080983769818849307),(1255,1396182408629731366),(1257,4612167936026800947247),(1258,1135043461982617785),(1259,1080966175754780699),(1260,1040455772629549103),(1264,37782510797050629058805791),(1265,31738066224962816346259490),(1267,132506184548448),(1270,37783211944482009621430304),(1271,123705729695897),(1272,53332488683552),(1274,10738720925),(1276,37783211944481457986469920),(1277,37783396492986987569217565),(1279,123155906789409),(1280,3416379),(1282,1008885487811043375),(1285,127007553347786),(1287,3481903),(1288,1693419988130242616),(1289,1622171),(1290,121502545149984),(1291,76171182131347188388020378),(1293,37783174879837282938126358),(1294,17594266632206),(1296,463901001410535438),(1299,3416445),(1300,1117015865104793657),(1301,113811198828698),(1302,932341891634380959),(1305,1135037413930401981),(1306,12550668447),(1307,15436726386),(1309,53332488618016),(1313,1794264),(1314,8670811988390866919538),(1315,563016481593032760),(1317,3652689537967054733318),(1321,1085496714558021798),(1323,3416411),(1324,1058472920119394418),(1326,30790016974870),(1327,76170997447705630625464474),(1328,1135035759427665981),(1329,416),(1330,8633787858466026315806),(1332,8634112177563386011744),(1333,15503646834),(1334,1135011021960126620),(1337,1745049),(1338,12550865079),(1339,1135030266030686301),(1342,17594266632214),(1343,4612208486565724749856),(1345,481918149437308975),(1346,8486484158686758821927),(1349,66527433523256),(1350,102816753819802),(1355,1139535512979595432),(1358,9298275992726473170974),(1360,11142315338119445266446),(1361,68723436568618),(1362,13651153631026661179442),(1363,1053944579131490446),(1364,136349642858551),(1365,1085463728604979342),(1366,9150639005139001606187),(1367,1794137),(1368,14020088505352482938909),(1369,940939013525403965817992208413),(1373,13208332681418425950255),(1374,12322888955985366491143),(1375,11806461172968749006865),(1381,16979836958),(1382,1085490661941551163),(1383,25841274978329),(1384,14698496187),(1387,120960977617083),(1388,1053962173465280654),(1389,103915594293390),(1394,12550660238),(1395,945857637244936334),(1396,127243907139973097386860582),(1397,9298086821201158496334),(1398,1116980129165148250),(1400,131951059410991),(1403,14497210569),(1412,15436759246),(1413,1720521),(1414,120410617782426),(1419,63779392733266),(1425,11437526324480443850790),(1426,66524144861216),(1428,842273747041992818),(1430,14698610802),(1431,1139539913039519898),(1432,15089999657227509891106),(1433,819742001720664094),(1434,68723436552224),(1435,1058466322915647686),(1436,6715263390866586460175),(1437,12765709902292852490266),(1438,12349530226),(1443,563003285842886688),(1447,32989308600346),(1448,1441220603993653277),(1449,120410080764018),(1451,134702725243050),(1454,15503868111),(1457,14765744315),(1459,15100985398),(1461,9298176929482153582706),(1462,986375740105891982),(1463,120960977182834),(1464,1085494518957400233),(1465,12987052816778052313120),(1466,16980377696),(1467,106394622792095407274688544),(1468,563003285641101341),(1469,1630427866859126826),(1473,1080990366620311591),(1474,53330273763357),(1475,37783396411922744837668895),(1477,4612095878432226017311),(1480,517946946456313882),(1481,9298276037806315470904),(1482,1720409),(1483,623996741465770981068261556284),(1485,7140032177226632345236223594078240),(1486,16712114386),(1487,94904624852840169098043423),(1488,103366643630194),(1489,1058466873409683661),(1490,100616455323807),(1491,134153036587122),(1493,15503843483),(1494,31738066224962816346284066),(1495,8117414155484147163281),(1497,15436832974),(1498,9297807598024261525520),(1499,14496825503),(1501,15503843442),(1503,1098993770350174322),(1504,4026990624),(1507,96768432914478),(1511,12349530163),(1516,1666430276203339874),(1519,126457998663854),(1522,1441220608355901472),(1524,113652309244507546731610184),(1525,1135043461982617789),(1528,15503917257),(1529,37480722140563735033741346),(1530,96723215838844014482128951),(1531,120960977617053),(1532,124259512279154),(1533,132506655146185),(1538,1085496717980950733),(1539,14765744330),(1541,128656753483890),(1542,3758489632),(1543,945853788820029593),(1544,15168135282),(1545,8597218666330316988586),(1546,11806479223651947511833),(1548,120960977158219),(1554,11437526317883373985814),(1556,8486322008206566809616),(1558,1121523315976560841),(1560,1441220604195176480),(1562,14295441522),(1563,1441220604195110944),(1564,108816532386240517144068136),(1565,1040451924406165709),(1566,12550856870),(1567,4612167953620597448730),(1568,1053962723153625202),(1573,7600878300365559554063),(1575,127008761307302),(1576,8043600154838469697559),(1577,932332544577454225),(1578,127558852821199),(1579,1612398074918617126),(1583,247603725700719154157431570448),(1584,15503917263),(1585,747805852612901954708832616486),(1586,1441218403963764753),(1588,13651153627726985224245),(1591,14020088512500852293692),(1592,931007081019835655304376189044),(1593,127005942538415),(1595,15503843417),(1597,1058460275534569670),(1601,37783396492985339107278880),(1607,12214796342),(1608,57128644878783260614418486),(1609,10671595673),(1612,16980033590),(1615,136351656902713),(1617,14020966716625668972576),(1618,14315123789751940145186),(1619,1058448728716075162),(1621,1639378441399312428),(1623,14905419600110645796898),(1624,102816485294234),(1627,132503365746742),(1628,15503941839),(1629,1058449279075868826),(1631,124807925784691),(1632,1058470171944542378),(1633,1044962122311000233),(1634,12214255646),(1635,1666447868322136114),(1636,8670987648019868377263),(1637,28723388447),(1639,126457663119534),(1640,1040428282691272873),(1642,6369300612288459218998474782474287),(1648,1769651),(1649,139100771688618),(1651,16980066362),(1652,12483264570),(1654,1058448729051619482),(1655,1080987069696835665),(1656,1135026963334570077),(1658,123705729687694),(1659,15975704552955713945614),(1661,9150593952648576835612),(1663,1116992773749678110),(1664,15101018170),(1665,12483035194),(1667,60150102410084754279964678472482504744),(1676,8634112154473641828406),(1678,120410080772283),(1679,381),(1681,1085496717980590253),(1685,9298140884736309698590),(1686,1085496716705767622),(1688,132501755133982),(1691,119861063303371),(1693,136355548438583),(1694,136355549462585),(1696,9150666008039900545056),(1698,10671570959),(1700,13208386729564038815782),(1704,12685074613),(1706,15436726451),(1707,481917599077490714),(1710,1116991675178483832),(1711,932346290217803935),(1713,8670987648569691291822),(1718,124806650757288),(1721,9150404784419448447030),(1731,11437499272096421175318),(1732,8375664084311025746090),(1733,1139513522210095258),(1734,136901480038569),(1735,409871001766641678),(1736,1040455772025577647),(1738,8265123242997524987979),(1740,67706708771828323725033504),(1741,927827290380279867),(1742,9150638968851158327395),(1745,1035926881885814886),(1746,9150620988537844391975),(1751,1085496717511073962),(1754,9298140911124588765262),(1759,1414190210337841178),(1761,1085494518957334697),(1763,12550840477),(1764,74962256293718159898493070),(1768,1085496716705767594),(1769,1116971880478548015),(1770,11806479223651947700256),(1775,10551749296938616569873),(1776,108807751456825608640258088),(1777,108816532174561988472799270),(1780,30789479899153),(1781,792375319070627035314632597536),(1783,213862125977699),(1786,549957784193497929607120731413282958934050),(1788,7870322672225898957079418149060642),(1791,1639378441399263276),(1792,123323642009937538569273382),(1793,59485386955573298366970991795922845730),(1794,86441553765684210439553055),(1799,1116992773615460380),(1801,9298276025712023183453),(1803,9298001285247925452954),(1805,1058466323049865370),(1806,12987070831177367224352),(1807,76169189261416255499747360),(1809,32947139713105627372126242),(1810,32947139713105627036581922),(1812,282280554353321082217820389410),(1813,9335137998015013806255),(1815,9335061411529963667552),(1818,1116992772810154000),(1819,96723215973965194959642656),(1820,9298140877039728304144),(1821,138554572505149),(1822,1080983767805583387),(1825,563003285842821152),(1827,68726725247035),(1828,127005942538409),(1829,563003285104230429),(1833,1441184320109928477),(1836,11807051246232075173920),(1838,96722773211589328304013344),(1839,8043618185727237677083),(1841,517946396431958042),(1842,16949685320931284633034605010952142854),(1843,1085494515534741673),(1846,1117005969499996217),(1848,539769061058762446553242501160),(1849,72538648572195291275821096),(1851,9298212975316300472413),(1852,792356586586802898517040226336),(1853,104576031436796394391986205),(1854,108203104088588605979025455),(1856,9150639005135377129515),(1857,1080992565912002603),(1858,708177872841491411418101317646),(1863,9150512885652569923662),(1864,1053962723153895598),(1866,9150422813660022513722),(1867,127008828440743),(1868,9298275989428407902297),(1869,9298275991627162722397),(1870,9298086840441269624910),(1871,9298140900131283918875),(1872,1135039057962475613),(1874,1117024664487215311),(1876,6369300612288459074867893543829551),(1878,247725469376651278),(1881,12322780866295170981919),(1882,1117015867118993560),(1883,12683968544),(1886,74961665795205130460020768),(1890,123155906756641),(1892,9298167939323516395550),(1893,702640715096104976),(1894,1062978719843836079),(1898,729171),(1900,126456388051118),(1901,102815008759953),(1902,96217938993297),(1903,9298240006267967594703),(1904,14161469606),(1905,708177871660773688811612012558),(1906,409860003831472142),(1907,103366643867802),(1914,113811198836895),(1915,113813212414094),(1918,1080977163420950543),(1919,1080977170870165519),(1920,10552181678238582693913),(1922,66498484090639526938230929),(1923,2957639),(1924,1504280895925338182),(1926,1080959577744703520),(1928,52174349017582079009859655311515041832),(1929,1116979579207491614),(1934,481918149437284378),(1937,50031738830877),(1939,3800385095994014294027),(1940,1612345298024603689),(1945,8744765601171123798112),(1946,8634112156672665083962),(1947,8486434619096563007647),(1948,91277847448039477437923375),(1950,1837534625711849512),(1952,14905446625006609326090),(1956,1135033560404377661),(1957,1080959577744670752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc27283490089 0x289c3ba8c6f07ca 0x1c7c39087270f96 0x197a022c60f1142) (w 0x70462f820f1a3e 0x1145f28c371862 0x2184457832b0c1e 0x168c25d856b1142)) (q (w 0x8762b38798808b 0x34c4b1823f0619 0x20f43028639043a 0x26344e78809032a) (w 0x9cc1af871f0e02 0x7fc383421d85ae 0xc9c1928c5f0376 0x249c43c82d700d6))) (q (q (w 0x80c057848483ff 0x361c183800f0376 0x1c7c380898d139e 0x15ac06f81ff0a7a) (w 0x21e416b82730b46 0x12c0f741ff924e 0x1a64500812f061a 0x6ec38387090e06)) (q (w 0xc9c19280b118be 0x8740ff829f03d6 0x1ac2d18879124e 0xb5c139815f04c2) (w 0x1574082836e83d7 0x37c0bf80b10932 0x286c64182f514fe 0xcac30783cf13c2)))) (q (q (q (w 0x11413982d703d6 0x81c2d184bb0606 0xac03581910cea 0xae2b58005029e) (w 0x2a9424c84e90bb9 0x320c53f80df0162 0xcac1e78a1b0f96 0x144c477871f04e6)) (q (w 0x219c1fa889b1cda 0x19d4103802b11c2 0x832015c14f0322 0x320c17a8a7f01ae) (w 0xcac30783cf1baa 0x243c488889f1452 0x64433a802b1206 0xae00284bb029e))) (q (q (w 0xae01583a50009 0x12022c5a102bd 0x12035c02b06d2 0x1ac015867f1026) (w 0xf1431b8c068057 0x2fc2015c0050056 0x301c002886d12d2 0x290a035c0050056)) (q (w 0xac03583c30aca 0x13ea015c015000a 0x22dc240806b97f6 0x1aa0a7c557118a) (w 0x154771406b8aae 0x57c75487c311de 0x1a6434d82cd18e6 0x48c3e986711782))))) (q (q (q (q (w 0xac002806b0e0a 0x275c033406b89aa 0x366c1cd41918246 0x219c46f882b133e) (w 0x2304091819111c2 0x22ba035c4d500d6 0x1e1c16c81918f86 0x2f0434d8e0f01ae)) (q (w 0x7ae27d87050ce2 0xac2ab814f17f6 0x53e035800509aa 0x1244246838503d5) (w 0x1c7c3b781350a62 0x1ac0a788c112fe 0x11ca035c4d5000a 0x12c4246414f8056))) (q (q (w 0x1dbc1c2890b16ee 0x1ac31c814f12fe 0x2442035c4d5000a 0x27fc0a8850301aa) (w 0x1354035806d074e 0x27c2035c0050246 0x2fa206ac8b7155e 0x3541a4878f155e)) (q (w 0x183c45b88b90ad6 0x2dcc462897f0f66 0x22dc4638ccb0eea 0x35633a88b3118a) (w 0xe7a0a7c00f0be9 0xebc203874d0e52 0xde41518ee1099a 0x1b346c881af01a6)))) (q (q (q (w 0x2a84154814e82a3 0x5440af80550d06 0x2514033832b01be 0x21dc476890f126e) (w 0xabc2ab856b1246 0x133a0a7c6710dea 0xb0448680d31dc2 0x3c34381a682a3)) (q (w 0x37c4e281e50376 0x19c02a86831542 0x1bd4157856b0606 0x3c4be41eb8ce2) (w 0x329412d83ff066a 0xcac59a8be5169e 0x219c47388ef03ce 0x25fc38f81eb11c2))) (q (q (w 0xebc7848aa683d7 0xde477088df099a 0x36440d7815101a6 0x53c0f5815f0582) (w 0x1ac2ab86750976 0xac3e9874b000a 0x317a035c00501aa 0x70416781e3073a)) (q (w 0xcac6188a831546 0x243c4a282730b6e 0x248c43b88c5115a 0x25fc38f872f07ea) (w 0x2c9206ac06b0056 0x1de45b889700ee 0x22bc43c89270699 0x5461728c5e829f)))))) (q (q (q (q (q (w 0x2f9419988a110c2 0x53c3078dd51862 0x156c1b6876a83d7 0xc1dd87570ac2) (w 0x7941e9800f01be 0x1543418aa10e7a 0x1c7c5b9839d03d6 0x1a544bf87c10ede)) (q (w 0x19c437a87cf0f4e 0x35403b838900e2 0x15ac33a83f50e5e 0x25fc38f80050976) (w 0x2a82001c02b00d6 0x37c48d89330776 0x2dcc38a81e507a6 0x15ac02a80670d06))) (q (q (w 0x25fc3b786710dea 0x24f4460890b11d2 0xac2ab85a102be 0x1cf40d2406b8006) (w 0x6ec34586dd07fe 0x1c1c19383250162 0xa4c592853d0b3a 0x21cc48d88a91a7a)) (q (w 0x1a544bf871f11d2 0x1ac49e88c10f9e 0xe00a856b0006 0x2dcc0e484930c01) (w 0x32e4002406b87ca 0xd9c37081a681ab 0x1c544ac804f0732 0x6947328334834b)))) (q (q (q (w 0x6960f382e505c2 0x19c2001c0d50005 0x154332824d0662 0xcac0fe815f155a) (w 0x23144918675128a 0xe9c00188ed055e 0x2dba0f5c02b0246 0x7ac49e41ef8a06)) (q (w 0x394a0f5c0051972 0x1c7c06b83290ef6 0x34c62040d792fe 0x25141958c310ef6) (w 0x144bf871f0cea 0x231409183a70006 0x24f401581eb115a 0x7fe22c8b5c83d7))) (q (q (w 0x7ae00181eb000a 0x57a103c00314d5 0x34c38c41fd83fa 0x1bfc13c89ce841b) (w 0x1a5462f806b0376 0xe7419c820b0eea 0x2c9428f8ccb0f9e 0x218c45c8675118e)) (q (w 0x7ac3bb88971166 0x8761138003040e 0x2dcc24889e31515 0x1dd459688ef10f2) (w 0x332c105832b064a 0x1fc16b80710a3e 0x9860588130847f 0x8742b58675047d))))) (q (q (q (q (w 0x81c0f58003000a 0x22cc106873c843b 0x8740af8675047e 0x7ac00180050ad6) (w 0x2b345e0421d840e 0x81c10e88b71452 0x34c0f78244843b 0xc002807f0e32)) (q (w 0x23020f7c21d040e 0x142b581ef047e 0x87410381eb0006 0x7fc00a821d1216) (w 0x29f2001c0050006 0xa04fc97d013e 0x19dc00141eb8cfa 0x4c412d8a7c83df))) (q (q (w 0x1f4c34c897f0e3e 0x6940078aa083ff 0x24fc48d89331862 0x7bc0ff8efd03ca) (w 0x16840af893d1182 0x19c438f86f503d6 0x155c157856b12fe 0x25a425441a58056)) (q (w 0xb1a0ffc4f309ea 0xa244bb85e113aa 0x7bc0ff84550ea2 0x140d280030056) (w 0x762001c0d5002a 0x7ac4bf871f03de 0x23c2001c0150006 0x24c05b4005934a)))) (q (q (q (w 0x90c0af40d59612 0x2e7c7318037034b 0x1a6c13980e31dca 0x23cc34541eb8ce2) (w 0x6920f7c0e307fe 0x4bc7318037045a 0x5f400781bb03de 0x16741928327032a)) (q (w 0xb5c29e89cf0496 0x1bc4548273164a 0x1a644bf871f127a 0xc3e786950fa6) (w 0x69667386751216 0x66c4ce80df0ed1 0x1c1c35583270162 0x34f4149853d0b3a))) (q (q (w 0x24ac03788291152 0x1c7c47488731236 0x1a543e9869912fe 0x19d449e80030f9e) (w 0x19d40d2812519ce 0x124c24d41a596ea 0x136c7218b4716e6 0x231c45a88b30c1e)) (q (w 0x1f043b788b9118a 0x38c00d41ef92fe 0x7fe47f894511da 0x542103c1ef00de) (w 0x30c459a8be51b7e 0x237c702899d0236 0x21ac481890f1222 0x1c7c47881a3116e))))))) (q (q (q (q (q (q (w 0x1f4c34c897f0f82 0x5460d286710d36 0x1f4c3b380e30541 0x24046ea889c843b) (w 0x81c0ff83f5043a 0x25fc38f815103de 0x197a0a8c1a50006 0x2ecc0a841ef9396)) (q (w 0x388a0a8c0030b46 0x2f94330865f05ca 0x183c1958c31166a 0x22dc435890f1222) (w 0x384c071860683ff 0x301a103c94511fe 0x16ec2e18e4709aa 0x25141958207078a))) (q (q (w 0x126424d4207918a 0x136c7218b470926 0x1a0210ec97f0f82 0x14f432087cd0b16) (w 0x225c3bb85c30932 0xf1403785bb07f2 0x22f4307821d116a 0x155445c8863118e)) (q (w 0x25fc3d9871f0b46 0x846f583bc847f 0x14f41868325064e 0x25ec0378071115e) (w 0x3a7c49388791d0a 0x25fc38f81231202 0x1f3c34a87d30d32 0x1b4a121c6710d36)))) (q (q (q (w 0xb94274820f10d2 0x2f945c3865f0a36 0x183c1958b351862 0x25fc3e0871f0486) (w 0x2c41ff868a8487 0xc346328253064a 0x22bc0a7853d039e 0x77408d892710f2)) (q (w 0x16ec2e080710b86 0x358c1e2806f044e 0x1554103823f0486 0x25fc3e0871f0b46) (w 0x19c434d87cf0d2a 0x1c7c3e081ff0006 0x5442d181a512fe 0x1714314842482a3))) (q (q (w 0x1ac10f87cd1476 0x1bfc37c87310692 0x28ea0e7c6fb0dfa 0x1a04249831707a2) (w 0x1b3c1fc8641067a 0x9d415782d70a7a 0x2f941c185f9039e 0x1ecc3c287a70f26)) (q (w 0x1f3c53187290eea 0x19c430787d312fe 0x22fc46388bd1e6a 0x73e45c8863118a) (w 0x1a4c0f5875b0895 0xc94193819508ce 0x1b3c12585fd0bf2 0x9cc16b853d0e0e))))) (q (q (q (q (w 0x1e9c03788af00e2 0x1f3c394870b0f0a 0x21e449c86710a92 0x73c4988945124e) (w 0x7ae00181a502a2 0x7fe0f185c70b59 0x81e1668bcf0bf1 0x150c1ff80ab0079)) (q (w 0x185c174868b18be 0x21dc4918227040e 0xabc0e087cf0f4e 0x9c417c8334807b) (w 0x2ab478e8a8301be 0x24dc43b892302be 0xcac01e8bc0840f 0x120c62f403d966a))) (q (q (w 0xb6416780df0d16 0x81c113803d115a 0x1a6c3c981c103fe 0x298c59a8bc10d32) (w 0x24dc3e985490ce2 0xcac4918877125e 0x6940a881cf03d6 0xb940f7403d8006)) (q (w 0x2f043e084e905c2 0xcac4bf8b35170e 0xe0c0c341ef90e2 0x346445288a110c2) (w 0xb5c17082e50666 0x1f043c284e909ca 0x2e1c5e081ef0f66 0x183c195897f0f9e)))) (q (q (q (w 0x73c0f5803d00de 0xf600181a502a2 0x7044438465030d 0x1f0c5f283830666) (w 0x1f043c287931782 0x2cd458b871f0f66 0x25fc3e78a630656 0x243c48389110c1e)) (q (w 0x242445b886b1206 0x6940a8803d14d2 0x37fc188403d8006 0x1ebc31082ff0b5a) (w 0xc9419386930f3a 0x16b20a8c7cf0f4e 0x13fa0d2c1e3041e 0x30340a881c30376))) (q (q (w 0x2ba0a8c5491782 0x4bc18880090046 0x188418082ff14fa 0xc9c34981850f5e) (w 0x1e9c3e98699064a 0x19f401e41cf8f9e 0x24fc33b803c83c7 0x21cc369403d83c6)) (q (w 0xf7c5e082e10382 0x1f0432f820f0f86 0x24f4307832b12fe 0x119473941eb966a) (w 0x24ac2a48b170706 0x197c1ef820f03d6 0x1f043c281c105c2 0x2cd45e087c30f66)))))) (q (q (q (q (q (w 0xcac307897f0f9e 0xc0f1893d1182 0x5d43cd403d807a 0xf441c88cab0926) (w 0xc5a0f1ca3b13e2 0xe4424d41eb89ca 0x27320f7c5330a62 0x273a0ffce9f0cea)) (q (w 0x19f4483419b8336 0xf410681fe840f 0x83e22b893c83ff 0x10aa11fc677120d) (w 0xf403e40398072 0x244203ec1ff0cea 0x83c49f867d00de 0x167a121c07d0006))) (q (q (w 0x21e449388ef013a 0x5c1bb409d9202 0x23ac0428087005e 0x1fec61a8171013a) (w 0x92c41e8039103e 0x22bc03880d7015a 0xdc004871f0486 0x2404772897f14fa)) (q (w 0x83c03e892710f2 0x5e67481ff007a 0x4bc01b81450e31 0xc3e98699005f) (w 0x5e00b81ff007a 0x30c401cc2cd1679 0x243c490872100fb 0x21619588ff0cfa)))) (q (q (q (w 0x21e456877b1781 0xf449e80851189 0xcac47f80e3010e 0x68a042c017118a) (w 0x21e329806f02b6 0x340a04ec32b0b11 0xc043809d00de 0x21e01e8085002e)) (q (w 0x124422e8ce1181d 0x68c26d8b471d7a 0x27645a86c301a6 0x375404e867d1399) (w 0x2764bf871f1cbe 0x218c45a8d0105e5 0x2d3c1728392828b 0xcac0388c311baa))) (q (q (w 0x168c39e804b028a 0x29f44bf871f17ca 0xf4042809d025e 0x194c04387d30d32) (w 0x390c45b4145802e 0xf0420984190d5e 0x2b44038c3506ee 0x1741c088b5112e)) (q (w 0x218401085f482b7 0x30c46ea8b4f05ce 0x5141fa815b0656 0x29f409780370012) (w 0x1f4c38f8699013a 0x5c329808712fe 0x2562042c085007a 0x137c1d6409d867a))))) (q (q (q (q (w 0x12c1da869f0986 0x1a6409780090ece 0xaea025ca7d0fa6 0x1a2a0a2cc251c52) (w 0x2c41db84d70336 0x23a0a2c0e1028a 0x56e26d8b470922 0x12b40b986af01e5)) (q (w 0xfd4403815b116e 0x51453e804b015a 0x2f9429e8705067a 0x22f445a88970eee) (w 0x1a5445c8863118a 0x25fc38f872f0f9e 0x21400b86530006 0x39e2079c03d010e))) (q (q (w 0x22720b9ce5f01c6 0x8400480570cd6 0x4bc78e877b0302 0x149c53e8711169e) (w 0x30c464f80b502e6 0x1f4c34c80f30656 0x194c4bf871f0e5e 0x5e0438085002e)) (q (w 0x87a010c03d041a 0x1241cc81f5195e 0x15e4bf871f17ca 0x1f4c34c8021005d) (w 0x5e0018017007a 0x197a010ccaf06b9 0x3872017c5610abe 0x1dbc01ec4bf1daa)))) (q (q (q (w 0x136c363894f14ae 0x21e1c08364810b 0x2d62ac8af706ed 0x3ce06980371239) (w 0x19e400bc015002d 0x1bd40f284e682e7 0x22a41958b908337 0x68e4e6893f1182)) (q (w 0x23a4071801b127d 0x98200dc8fb1182 0x19cc00d40e380a2 0x5cc485801702e6) (w 0x7fe176827c8037 0xe92107c15b11dd 0x126a00dc01b02e6 0x77c49c421f8a52))) (q (q (w 0x2a8c4984243922e 0x96e48d85b6848b 0xb4c16782030ec9 0xcac6188aa30612) (w 0x21cc48d893f04b6 0x19c434d897f0e3e 0x9cc3e9869901c6 0x96e47488a91182)) (q (w 0x3062130c6790749 0xde41c28eb309f6 0x1234227836084e3 0x10644c542798912) (w 0x318425286ea84fb 0x156413c42938ad6 0xa862ab8ea4853f 0xa8e2ae855b0ae9)))))))) (q (q (q (q (q (q (q (w 0xaa647b815b1261 0x199c5d185591015 0x116424889f109aa 0x1cf453e80ad165a) (w 0x60c123420d841a 0xa4413b812e848f 0x1f4c6ab8f1d0d32 0xaee23289f084ef)) (q (w 0xb0605886b306f9 0xafc027826f0131 0xb1e3e7869512fa 0xafc15e828f09ad) (w 0x7e00f819f009e 0x9410180af1e81 0x2c409586f11442 0x4b400f8130851f))) (q (q (w 0x285200fc9a90e16 0x135451d42e98922 0xbb659b84190f92 0x22dc45a8c771c3d) (w 0xbd6307821c85e7 0x30ec1df83eb1335 0x28ec76e8cee85ff 0x124c0f743019a82)) (q (w 0x24fc05f883683df 0x1f4c3b388c111f6 0x25fc3e086710d36 0xc0e74a8650817f) (w 0xc162488c6112ad 0x2ac2183c4af0525 0x2acc47f430d89da 0x10c2198c8c5128a)))) (q (q (q (w 0x21144298a65153a 0x7e60fc815e8667 0x182032c22700c9 0x9040af4061844e) (w 0x97e12f815e8483 0x57a124c24902bd 0x1640af41af835e 0x8f611e815e80b3)) (q (w 0x57a02fc05f02bd 0x9740af41ab8356 0x96612c815e84bb 0x57a19acadb02bd) (w 0x89c3d041c7838e 0xd86668815e869b 0x57a1b2ccc902bd 0x26ac0af43679a46))) (q (q (w 0xdae515815e86d3 0x57a1b6cd5f02bd 0x36240af40838106 0xe266e1815e870b) (w 0x3b621c9c22717bd 0x89c6b1439d844e 0xe9e2b6815e873f 0x57a1d6cced02bd)) (q (w 0x89c3cf43bb8b32 0xfae609815e879f 0x57a1ffc227199d 0x329c0af44079976) (w 0x10ae516815e884b 0x57a0a0c14102bd 0x38ac0af44319d9a 0x11561138e90889f))))) (q (q (q (q (w 0x57a22bce6702bd 0xb0c0af44659986 0x11a647a815e8587 0x57a239c2271e19) (w 0x74c0af44839232 0x1216522815e83a7 0x57a24dc2271e95 0x2aac0af449f9e6e)) (q (w 0x7460e8815e8943 0x57a251ca5f02bd 0x6a40af4427884e 0x8ee11d815e8353) (w 0x57a067c0cf02bd 0x89c40d44a794a6 0x12c6486815e8953 0x57a25acdc902bd))) (q (q (w 0x247c0af42018402 0x47608e815e896f 0x16ca053c0a702bd 0x14bc0af44bf844e) (w 0x86e10d815e8987 0x57a1b9c37302bd 0x89c31e44c78ad2 0x13262f1815e844f)) (q (w 0x57a266c84702bd 0x5740af415582aa 0x2f605e815e82bb 0x57a14ac29502bd) (w 0xc040af44cf9dea 0x57e1e6815e8603 0x19d41e6c01710ad 0x3b2400a8a7e89af)))) (q (q (q (w 0x2f02272c85d0656 0x135c42e832b002a 0x5c157884519fe 0x30340ca868e89af) (w 0x13ae338870b0e0e 0x2aa4277c165099d 0x135a279c05f09d6 0xf5a27ac6750076)) (q (w 0xca400c43d78dee 0x1c4fa86b889f3 0x4fe09f8161106a 0x5860ee824b0855) (w 0x2d2215c4f50cfd 0x3ac1b540b5986a 0x13d45e0870509f7 0x2aea280c4d705ae))) (q (q (w 0x1c1c1bc877f0a9e 0x1e1419284150d26 0x16c126824f0e16 0x19c43e78bc1086e) (w 0xa9c0cf87fb164a 0x231c43c89271262 0x1bdc382450385ae 0xa9c3f18bc10a0b)) (q (w 0x168c280850303ae 0xb5c21584f509ae 0x140637b87e28857 0x1c1403587bf04aa) (w 0x2c944bf8bc10ede 0x218c45c88c71166 0x5944da425585ae 0x53c20f89f51316)))))) (q (q (q (q (q (w 0x1c2c4bf871f055e 0x1c1451b814f8ce2 0x95416b88ef1782 0x59626b84f50856) (w 0x592281c6f70fe1 0x10ac12a82d703ae 0x1fea0b2c4d709ea 0x1c1419585078dee)) (q (w 0x9540b282a71782 0x10ac16b84f509ae 0x22dc0eb891082cb 0x5427a82d702ca) (w 0x9560eb894482cb 0x168c24881df10b1 0x243c09f89451246 0x59426b84f5118a))) (q (q (w 0x94c211873a8857 0x108e59a898b13e2 0xb3c00387f90856 0x21dc12a8aa905a6) (w 0x13d44a288c51246 0x135c0b2890f027e 0x1fe402c8b6c827f 0x2d1c211883b11fe)) (q (w 0x956491887716f2 0x23b42bb8de10809 0x8ac52583e10022 0x2a8c15f830901a6) (w 0x378c2a782731722 0x93436c86d10f1a 0x38dc16982cf1bf2 0x21dc1578bc1166a)))) (q (q (q (w 0x25fc38f832b1246 0x19c434d870b0dea 0x1f3c3c287d30e96 0x25fc38f8bf5002a) (w 0x24bc195813f1b4a 0x594462890f128a 0x168c15784d709ea 0x5960eb885c827f)) (q (w 0x4fa0ebc677027d 0x25fc38f81d90cfa 0x4fe00a81d7055e 0x156c2fc41d78ce6) (w 0x77c49f42bf8ac2 0x168c3e787a7057e 0xc26460827303ae 0xe7c202c1a310ad))) (q (q (w 0x108e2aa81d7055e 0x108c215c01b10ad 0x34c1f044238612 0x4842398b911032) (w 0x23040eb893f0656 0xc3426d80e687c3 0xb3c35b86d31c8e 0x3c9c5c8824d049e)) (q (w 0x2cd46188df907ca 0x24ac5c188e90656 0x48c1f0893f10e6 0x1bd43d382bf0846) (w 0x9cc38f876f0f82 0x23044bf86710f9e 0x168c15783091216 0x4fc33d801503ae))))) (q (q (q (q (w 0x35c358883c81cf 0x3cc4be40d790ba 0x315c17640f38ef6 0xacc0798853109a) (w 0x7041678f110562 0xcac59a8c31005e 0x168c76f854701ae 0x1a6c4bf87c10e3e)) (q (w 0x35e3e787850ce2 0x1dea079c1d7127d 0x1c7c618832b139a 0x35c079885712fe) (w 0x380206bc8c103ae 0x23a4071809f048e 0x26a43bd80df1256 0xac40c087cf0f0a))) (q (q (w 0x1a6c1678f110566 0x30c459a81c10ce2 0x25fc3e0802f0e3e 0x168c49f88570656) (w 0x4fc0eb863501ae 0x23ea04fc8c101ce 0x83407980d79716 0x27c48588c110ae)) (q (w 0x27e09f867b01ce 0x27a06fc0f91239 0x86a04fc0150076 0x207a073c2d5015a) (w 0x19e404f40f3816a 0x12dc42b409f827e 0x215a091c09f0056 0x256a09fc09f0056)))) (q (q (q (w 0x33bc485898b1926 0x26cc51d41c18dee 0x327c27541d799de 0x4d40eb8059000e) (w 0x43c4bf871f0382 0x48c15788c1027e 0x5a44fa4123813e 0x1c1469d8bc0826b)) (q (w 0x48c09f8677026a 0x6ec0be82148247 0x30343838327064a 0xafc338870b1782) (w 0x4fe13987cf0f4e 0xb3c0de887703a9 0x77c09f82d705a6 0x1c7c34d87a7057e))) (q (q (w 0x9cc4bf86710f9e 0x6f654e84e48377 0x51a091c0150245 0x19d442e81bd155e) (w 0x54157885b1666 0x27c01588450cfa 0x1f2445941bd8246 0x135426d841f116a)) (q (w 0x324c74a839512ea 0x231445b86f70fc6 0x209a0e0c2af0eee 0x183c0e087050bb6) (w 0x23143bb8675118e 0x6ec09182af116e 0x6f404f856b0b46 0x48e091867d002a))))))) (q (q (q (q (q (q (w 0xf5c4858af10bc9 0x27c0158857055e 0x6ee49e812305ae 0x540dd82af0889) (w 0x19d403b88c48377 0x1de04f856b055e 0x2afc382850710b9 0x48c33a853d1baa)) (q (w 0xac03b897f0e3e 0x36bc14f41bd813e 0x2fd40ee86f70442 0x22141958aa30ff2) (w 0x243c33a894505b2 0x1c7c34d81bd10b6 0x1dc139897f0ce2 0x48c04f802b055e))) (q (q (w 0x19f40dd402b8376 0x135453f402b8056 0xae00a802a80ef 0xae01580c9013d) (w 0xaa091c49113e1 0x98401541bb8ce6 0x70600d8844837b 0x7020eac0f906d5)) (q (w 0xabc202406d80da 0x6ee0de803b0376 0x3240dd86790055 0x19cc1e6402b813e) (w 0x215c157825a813f 0x68a092c125013e 0x215c04f8125055e 0xdaa092c015013f)))) (q (q (q (w 0x127c0ee8e6301a6 0x69473941a3855e 0x23a4367861316e6 0xc04443893d0f02) (w 0x1e4c3c2897f0ede 0x17e42fe846714c6 0x1f3c3d3892b0a92 0x6ee499890b04e6)) (q (w 0x6ea0dec6f719dd 0x49401581a30ce6 0x3bc06341a39182 0xe4455e40c781a6) (w 0x39cc62f81f50c02 0xb4c345869308ce 0x17f42fc8287059e 0x152461881a507ca))) (q (q (w 0x24ac49f878111d2 0x25fc3b7871f10e6 0x298c3c987d30e96 0x90c3e787a7057e) (w 0x9cc09280c706d6 0x242c460802b0346 0x17c05e849e818f 0x2f6092802b055e)) (q (w 0x23ec05f81bd1c85 0x2f41218125127e 0x230401581a3018e 0x19dc05ec0151216) (w 0x31e196892a817f 0x2a72077c67b002d 0x19ec0ec4125802e 0x14f40608b908347))))) (q (q (q (q (w 0x19c434d897f0e3e 0x68a060c2730056 0x25fc38f82af017e 0x24ca05ec015017a) (w 0xd5438340bf8056 0x9cc541819f1e72 0x230405f892b0347 0x2f4338870b0dea)) (q (w 0x79c0d18244817b 0x3c0440340bf84e6 0x21140e0860b0526 0x19c44d480bd0aae) (w 0x20ea0d1c8b70056 0x2aa467f83291926 0xb5c15780030182 0x2062001c56b027e))) (q (q (w 0x30b40d141a58c16 0x5c015855700da 0x211407780bd108a 0x155c0d2842a80db) (w 0x15ac09f82d50056 0xc33d80bd00da 0x5401d80bd00da 0x2c9437b8af080db)) (q (w 0xfa41948837127a 0x27c0368673055e 0x79c3a2409f9182 0x2304139809f1266) (w 0x1b600a802b00da 0xc5a04fc46b0c39 0x215a05ec3d908de 0x318209fc0170076)))) (q (q (q (w 0x19cc09f41a38966 0x27320ddc93f034b 0xcac618877b09ee 0x154c460806d0376) (w 0x6f6015897f0e3e 0xe44210846b1ce5 0x2de4725866104a6 0x5ac41b8ea10fea)) (q (w 0xcac3e084cf09de 0x30c416982cf166a 0x48440c897f0e3e 0x23040d281bb10ae) (w 0x33bc72141c1837a 0x70427b800711f6 0x6ec09088571032 0x23040368553037a))) (q (q (w 0x68c40c41bd8056 0x6ec090813f037a 0x390c47d41bd9182 0x215c0038cef124a) (w 0x48440c81bd0036 0x242c46081bb00da 0x215c0b581388037 0x32bc01b80d30732)) (q (w 0x1bc45a784731032 0xcac59a81210472 0x246c495893f1d06 0x2304338869b10e6) (w 0x1b6015801b034a 0x32942e981a311d1 0x206413682b1046e 0x4845518bc10dea)))))) (q (q (q (q (q (w 0xcac48d88730ce2 0x24fc4998e8313a6 0x4fc0d288c100da 0x6e00a802b0036) (w 0x4d4382406d8cee 0x34f40b2801b1782 0x23040368017055e 0x4860b484ce80db)) (q (w 0x5400d867b00d9 0xac42e98aa08037 0x1bd44ac8a83194a 0x6a036c2cf0ce2) (w 0x217c2c741398cea 0x78412689ac82cb 0x3a54649848082d3 0xabc46283f9116e))) (q (q (w 0x13cc47741a38272 0x1c144888945029e 0xccc0d180c10656 0x4e43e787a7002e) (w 0x1404240414f8056 0x4e446288b7157e 0x1cbc199814f017e 0x25fc38f82af002e)) (q (w 0x1e9c338870b0dea 0x19e401581390f9e 0xce408940bf8036 0x25fc38f835b181a) (w 0x380a089c7cf0f0a 0x5405f414f85a6 0x6a05fc01b0cfa 0x19644c041a382e6)))) (q (q (q (w 0x1c146498e951b32 0xabc46287770a7a 0x4e4463897f0e3e 0x211433c81a5916e) (w 0x6a0d1c01b0346 0x68e0d181bb8cfa 0xae419c824f0d19 0x25fc38f835b181a)) (q (w 0x88a0dec6710e16 0x70609c82af002e 0x75e00d81a30cf2 0x76601580bf0ae5) (w 0x2a2c4c580bd13e1 0xc946498e9918e2 0xb5c29e83270e0a 0x21e44888931128a))) (q (q (w 0x25fc3d9871f055e 0x2f60eb81a30272 0x27c28d84f711fd 0x1fe412986d50f56) (w 0xb3c169800704aa 0x30c443b890f17ea 0xcac0178dd5166a 0x1c7c05f8553017a)) (q (w 0x68c015897f0f82 0x6ec00d867903ae 0x14f428287fa817f 0x1bdc66a41bb957e) (w 0x2f41958dd51c6e 0x25fc38f82af03b2 0xac09c86710d36 0x19e40eb80bf0346))))) (q (q (q (q (w 0x5400d867d0036 0x5c0e08844817b 0x6c33e81a4817f 0x224454541a3817e) (w 0xc946498e991316 0x14f403883270e0a 0x21e4488894505ae 0x1c7c05e856b055e)) (q (w 0x68c05f813912fe 0x23fc26a845e80e3 0x25fc3e0851b0cc2 0x1eac12986d48383) (w 0x704003809f0ff2 0x2fd416782d304aa 0x2cd4618890f10ee 0x1c4195802f1baa))) (q (q (w 0x2fc4bf87c10e3e 0x19f405e81a30006 0x69405f40038036 0x251455f850680e3) (w 0x5c060832b0e0a 0xc09c897f0e3e 0x6ea04fc071017e 0x4e44bf871f1baa)) (q (w 0x104c1d783108183 0x1b6421b805b0a9a 0x38dc0368ca507ea 0xcac59a8c310472) (w 0x304491894510ee 0x15ac03881e7013e 0x1cbc338869b017a 0x4e400d897f0e3e)))) (q (q (q (w 0x2fc00182af0056 0xe00a801b0cfa 0xa015cb310821 0x2132001c01b0cf2) (w 0xc421885b00de 0x13e45e0401b802e 0x2cc16688b701d6 0x6c05c836b06da)) (q (w 0xc454401b8006 0x1c600180b880db 0xf3402f81fb079a 0x3b9447d401b8036) (w 0x19cc00d409f806e 0x104c13e890a817b 0x290c24885d7077e 0x27340ad40bf8036))) (q (q (w 0x2fc48588fb127e 0xba444040bd817a 0x34c04f845b1486 0x2f401b812f1216) (w 0x215c46086711352 0x25640b08b4e813f 0x4f427d80d30e0a 0x27c33988c100be)) (q (w 0x154c5fc401b8036 0x6e00a801a813f 0x2f60018cc501de 0xf3405fc67b0035) (w 0x3be33b801a8183 0xcc41738cf51031 0x3bc38280191782 0x25fc34d87670f82))))))))) (q (q (q (q (q (q (q (q (w 0x75405f86710fa6 0x6c060805f0242 0x6e00a80bd02c6 0x210a05ec05f03f5) (w 0x2e4001801b02e6 0x216c03780bf8006 0x6c00b8d31002e 0x20a060c01b0cf2)) (q (w 0x5ec01a8075086e 0x3ac165801d031a 0x133c1b6809114e6 0x1741c0837706d6) (w 0x2b9c2f5401d80be 0xdb41c0809306ea 0x17c00d805d003a 0x19f405f80c106d6))) (q (q (w 0x7600d86790036 0x6a01ac06f1a61 0x3b2202fc01d02f2 0xcac53f80838cfa) (w 0x49402f83ef10ba 0x6c33a8017108a 0x2fc05e80bf003a 0x740d781cd003a)) (q (w 0x2eec00d8679017e 0x4f200dc015003a 0x6c03683cd0d7e 0x16c5788cf6803b) (w 0xf34338801d006e 0x7600a801b00da 0x198c069826b1aad 0xd400e405f827a)))) (q (q (q (w 0x5c001884310b6 0x11842368530817b 0x2e143b684dd01ba 0x1f4c3ba86c10652) (w 0x2f205fc97f0e3e 0x1bc42840c180e2 0x3be060801d118a 0x3ac090c0bf1075)) (q (w 0x2dc491887711fe 0x934712412580de 0x2f9408d87c305ca 0x24441958c31186e) (w 0x21ac48785a30cea 0x19d403e89108237 0x1f0438f801b0236 0x7406f812512fe))) (q (q (w 0x19f405e80c101de 0x94467b407d803a 0x6c03787f901bf 0x16c01b80c10ce2) (w 0x1faa08dc0bd00fa 0x16c08d867d01be 0x6c338807d006e 0x1f605e80c1003a)) (q (w 0xdc02d8dd31389 0x24dc25d8aed027a 0x19c437a806f024a 0x19f402f890881bf) (w 0x1f407780df003a 0x17e00d80bd0182 0x8ca08dca050ea5 0x4e674087f904a2))))) (q (q (q (q (w 0xdc02d867d0235 0x7407780df00be 0x6c03e80c1017a 0xcac30f401d802a) (w 0x5e442e8d2b00bf 0x213463b862d0cea 0x7442d884510ae 0x4cc42b407d802e)) (q (w 0x1f603e8017003a 0x282c1f383af16f5 0x106405ec1e7070e 0x298c4c586f50f26) (w 0x211403e88550ce2 0x5c00e8c770036 0x5400b88571a62 0xc1fd84be80fb))) (q (q (w 0x1f2060c01d0036 0x15f477040df8076 0x49c07c80ff1c36 0x7400d839f078a) (w 0xcc05140ef80fa 0x114c0bd818d05f6 0x6b409b8c7b018a 0x3b842f980930e26)) (q (w 0x31845ae84750a56 0x1f400e8675070e 0xce06f80c101de 0x72051c07100f9) (w 0xcc15040c19972 0x17c49c40df803a 0x31dc45f86751cee 0x7401980c101be)))) (q (q (q (w 0x37e33a80de80bf 0x106406f80bd05e5 0x298c4c586f50f26 0x6c63b805f0ce2) (w 0x4e202fc0c1003a 0x1bd40758c531a8a 0x23fc05f86711076 0x17c462892310ee)) (q (w 0x1f4019801b0182 0x221402d87ea80bf 0x3e433a8911027a 0xb9c0a389e6817b) (w 0x20bc6498305101e 0x242c05e88f11e46 0x242433881e70e52 0x6c02f88b7121e))) (q (q (w 0x1f400e80330ad6 0xce01980a31816 0x17e019800316cd 0x1f600e832f0065) (w 0xcc33e801d0542 0x5402f807d1816 0x72019c673003b 0x122202fc06d0cf2)) (q (w 0x1fec4af85d70726 0x1a6474280370086 0x7402f87d301ae 0x215c00d8555073e) (w 0x17a036c8c10066 0x1b6036801d0f76 0xc1c1e0887b00c1 0x1b400e801b1296)))))) (q (q (q (q (q (w 0x73c1854061802a 0x31c4e68151014a 0x246c4958e831266 0x28043c986f510e6) (w 0x7431a8a630ce2 0x36c460801b00c2 0x1b406b88c080db 0x1b606d88570036)) (q (w 0xcc74f82771265 0x27c43988c101ae 0x18402f801b0006 0x2732019c85700da) (w 0x1bcc34c812f1972 0xa4c0ca803704ce 0x742ab8c2d189e 0x6e03080330036))) (q (q (w 0x215c00d8bbb0065 0x6e00e8679002a 0x314a019c32b0461 0xec00d405f81d6) (w 0x10ac00dc01d0cf2 0x18667b8942803b 0x2eca00ec03b0039 0x19ec00e406d8036)) (q (w 0x3742ff876c803b 0x1f63f487d90652 0xe638280391781 0xffa04fc2e71031) (w 0x7409f40a38036 0xd24657401d802a 0x2f941958c6f014b 0xd400e40bd966a)))) (q (q (q (w 0xc00b884310b6 0x2440468116806b 0x64c10b82cb005a 0x1d426c824105d6) (w 0x210c132885b0962 0xb600e8003002e 0x2174048c6750039 0x1c7c3e08b73017a)) (q (w 0xb43e9897f0eea 0x213c41f884510b6 0x19f4426801b1092 0xb600e8017006a) (w 0x2114001803310b9 0x79c33a8017109e 0x2114016859303fa 0xc00b8843006a))) (q (q (w 0x19f400e402d803a 0x2f0419584aa8067 0x7442280bf9e26 0x72016c02d002e) (w 0x21140168171017e 0x124c0c3402d802e 0xb8417283270932 0x210c00d815e817f)) (q (w 0xd400b802d0006 0xf4c05f89588183 0x20fc42d8941181a 0x213420f884d109e) (w 0x2124422801d0cfa 0x304128801b0bce 0xb600b802d0fb6 0xc42180d109b1))))) (q (q (q (q (w 0x208401a88450652 0xe8a01ac017005a 0x11e451d89f10836 0x1a4c33e884d16e6) (w 0x1dd417082e5049a 0x743e98bc112b2 0xca4427883f10b6 0x6c00b8849108a)) (q (w 0x5c01a802d1042 0x19e400e4017802a 0xf941f64017802e 0xd60758154805b) (w 0x29dc5cb81251d79 0x24401a870500da 0x2fe00b800700e2 0x1c1400d80d5172d))) (q (q (w 0x306038806d1926 0x243c4888c15101d 0x1c7c3b78b9b116e 0x1b44bf80d18036) (w 0x5c05f80910182 0x2dcc05e86da80db 0x25fc38f876f0f82 0x228444f889b115a)) (q (w 0x74001889710c2 0xb8400940918036 0x319410482351316 0x11c128841f054e) (w 0x6c45c88b30fc6 0x25fc38f87d30d4e 0x20aa009c6710dea 0x24205ec7e709e2)))) (q (q (q (w 0x5a036c06d0146 0x31417d40a3821e 0x28e051806c817f 0xca426e80dd0401) (w 0x22744028825093a 0x6bc44b889f115a 0x16400380350942 0xe00b801d0006)) (q (w 0x16d42f780731d69 0xe9c2ca82ef16e2 0xa5477081930906 0x7400d84a709b2) (w 0x2fc5d24007835e 0x13647708489052a 0x6bc003855716e2 0x5c051800300e2))) (q (q (w 0x244001c01d00da 0x5ac2488bb6800f 0x11b201ac3030ca2 0x28ec4938879085a) (w 0x2e143a7876d13e2 0x19d400c8cf10e0a 0x25fc35e871f003a 0x5c05186f7006a)) (q (w 0x21dc09088fe80b3 0x1bdc01a80591246 0x2e5a01ac0a3002e 0x22dc41783290cea) (w 0x28c00e86f7006a 0x6c1134035802e 0x4a02cc0170006 0x182009c8c5093a))))))) (q (q (q (q (q (q (w 0xde40238251083e 0x25fc38f848d00fa 0x95c00980bd0922 0x28c00180590036) (w 0x279a003c035000e 0x22dc3f58251166a 0x740018035000e 0xe00a801d0cfa)) (q (w 0x237c4158b7911dd 0x7433c8002800f 0x4e03880168007 0x1bdc4bf8c9301a1) (w 0x249200dc01d0cea 0x5c00d80170006 0x7400186750072 0x19e400a80330026))) (q (q (w 0x4e17e8003803a 0x5e00183c516a5 0x5a00dc3b30005 0xc1e2819d0aaa) (w 0xf5419b8bf2802f 0xa6429e833b0622 0x20dc49980c70d9e 0x22a4439892b127a)) (q (w 0x1f444c9897f0e3e 0x1c7c69e87d4803b 0xce00189ff12fe 0xc19080950791) (w 0xe613d8002806b 0xa023c2810005 0xd0c0014059868a 0x1b60fb800280c3)))) (q (q (q (w 0xa038c1f90005 0x3f400140738516 0x24607a800280fb 0xa051c0fb0005) (w 0x3b400140bd862a 0x30607b8002817f 0xa062c0f10005 0xc7400140d18632)) (q (w 0x35e18f800281ab 0xa06dc31b0005 0xc8400140dd8696 0x3ae00981f081bf) (w 0x7b2076c01304e9 0x4c07440ef8026 0x336066800281d3 0xa078c2850005))) (q (q (w 0xd1c00140f5861e 0x3e6189800281ef 0xa07dca750005 0xd3400140fd96ae) (w 0x45e648800281ff 0xa08dcad70005 0x263c00141218e56 0x49e50b8002824b)) (q (w 0xa099c01305b9 0x2e84001413795ca 0x4fe1b280028273 0xa0a3cba70005) (w 0x434001415186d2 0x55661e8002821b 0xa0afca350005 0x1d8c0014161951a))))) (q (q (q (q (w 0x5ae4d8800282c7 0x318a0b9cd1d0005 0x2efc001417b8026 0x6363c18002830f) (w 0xa0cecd8b0005 0xe1400141a396d6 0x6ee6e38002834b 0x12520e0c0130681)) (q (w 0x38bc00141cd8026 0x7561128002839f 0xa0ebc39d0005 0xeb400141d99dce) (w 0x79e76d800283bf 0xa0f6c87d0005 0x385c00141f18faa 0x7e61e7800283ef))) (q (q (w 0xa0fdcb290005 0x10940014201880e 0x83645d80028413 0xa10ac8cf0005) (w 0x10c400141418282 0x86e2278002842f 0xa08cc1190005 0x664001422188aa)) (q (w 0x88e21a80028333 0xa112cb630005 0x2a5c001423184fe 0x90e23480028473) (w 0xa122c9050005 0x192400142478752 0x956671800284a7 0xa12bcc110005)))) (q (q (q (w 0x121400142198432 0x986009835684b7 0xa0e8c1d10005 0xa400142678946) (w 0x9b621380028053 0xa0d4c1a90005 0x8ec00142739962 0x33e06780028477)) (q (w 0xa13ac5110005 0x47400142778952 0x9ee2e78002823b 0xa13ecad10005) (w 0x55c001427f898e 0xa0623d800282af 0xa142c8410005 0x54c0014287899a))) (q (q (w 0x5260a4800282a7 0xa0a6c0130299 0x11c4001428b8ebe 0xa3e009828e8007) (w 0x38a20a2c0130289 0x4c00f42938026 0x4e00981bc803f 0x4340dec1c70325)) (q (w 0x71e03e80de821b 0x166c264429581e2 0x8945868639085e 0x474030819308b6) (w 0x116c04b42b180e2 0x19d415881f70556 0x2f0204bc3a501b6 0x35cc2fb42ab9452)))))) (q (q (q (q (q (w 0x132a158cd19115e 0x25e03e8071012e 0x5cc08d8b0d0989 0x25c07a80bd012a) (w 0x5ce6ce892e812f 0xd4c08a81110111 0x10ec27e82668113 0x46c12081cb0112)) (q (w 0x18c04a84830326 0x1f40ab820104e6 0x4742aa821b038e 0x5e00b8097074a) (w 0x25c00b8073038d 0xfac20584c8802f 0x64c0de84d3161a 0x9cc06f80950906))) (q (q (w 0xe9403e811d006a 0x29a00bc017012e 0x3ea03ac0750cea 0x334044c155048a) (w 0x5e03e8017052a 0xec442b8ead1031 0x103c04a848b090e 0x8242e0803704d6)) (q (w 0x1554038853702ae 0x194c145801c812f 0x47c00e40a783ba 0x1354337822307e6) (w 0x1244485865313e2 0x11c0468ce10c5e 0x25c0ee80a701ea 0x374019408d802a)))) (q (q (q (w 0x72019c08d01aa 0x36a046c65301ba 0x4fc0ee808d1aaa 0x5400b80330aaa) (w 0x27fc69e835a8067 0xcc06a832301ba 0x22a2019c6710e52 0xcc33f408d8a7a)) (q (w 0x124c1e886888067 0x24fc721826f0c82 0x34f4204843f018e 0x24ac47d88a90c62) (w 0x1e544bf87b310e6 0x2343e787a70fa2 0x25e33887291266 0x24f2053c26b01b5))) (q (q (w 0x3641cd40f5812e 0x227441281170223 0x14f429088611142 0x19c4394832301ba) (w 0x44208bc139022b 0xc8c06e883b09ba 0x23fc09c88771246 0x27fa06ec11710b6)) (q (w 0x374485411184ea 0x19fc0198111002e 0x774062801c8067 0x189200ec65300e2) (w 0xca06ec00306f2 0x1c400b80f5003a 0xce2a98256803b 0x7600a801d00e2))))) (q (q (q (q (w 0x33c088c1150249 0x46e2aa81d1022f 0x5c08d8117012d 0x34204bc01d019e) (w 0x5c067811500e6 0x5433f801d012e 0x22743d6889a803b 0x1eb44744097914a)) (q (w 0x1c4499892b11f6 0x5c3e8879503ba 0x2c944214115803a 0x454088893c822f) (w 0x155409f80f5002e 0x5400d801d002e 0x3d6339801d9216 0x12cc2468ce101b9))) (q (q (w 0x6fa06ec939103e 0xedc16081118f16 0x7d41bc8110822b 0x25f401b800b15b2) (w 0x390c5a38391022a 0x22a4063893f1266 0x384439891b1256 0x1f444c983f70c6a)) (q (w 0x44647d855503a2 0x56c45780ad01b9 0x26a4088812d0552 0x23ec2aa81d10ce2) (w 0x3d400e801710ae 0x4bc01b827e81bb 0x24c5ce89768223 0x7406e80710242)))) (q (q (q (w 0x53200ec0dd0066 0x31c474893301c6 0x15540e8815b01c2 0x1f443ca86711352) (w 0x215c454893f11f6 0x5c07a801d0036 0x34c01b8156803b 0x7206ec12d0262)) (q (w 0x7aa00ec90b002a 0x259c32e864109d2 0x1c8c19e8339144e 0xb5c0cc853f0e42) (w 0x21a447b89010c1e 0x103c0ab40f5913a 0x130422380d30916 0x121a08ac3af097a))) (q (q (w 0x55c104840f012a 0x156408a8a77018a 0x1d8406e80ad103e 0xb5c0cc871f129e) (w 0x45208dc0711ba2 0x197424887c10ec2 0x45630784db0a1e 0x3d408a811b115d)) (q (w 0x15542de85c10b86 0x3d603880cf0cea 0x253c06e80b518a1 0x227416b81990e3e) (w 0x3ca08ac0711ba2 0x1c7c4a780dd015a 0x442079c2d70332 0x33c0798085810a)))))))) (q (q (q (q (q (q (w 0x3744038812101a6 0x33c07a81150cea 0x3ce00b801d00e2 0x1c409080d30109) (w 0x3d408a80f3115e 0x33c00b801d0cea 0x1ca40ae408580e2 0x170c32e87c719fe)) (q (w 0x33c2aa85bd153a 0x19d442e884300e2 0x1d843ba803c81e7 0x33fc0ae871f0e4e) (w 0x2174079812101a6 0x214421884b1a56 0x7433a8071019e 0xf600e8679002e))) (q (q (w 0x190427084df062d 0xce451389670cba 0x14fc3908723067a 0x183c2e18a290332) (w 0x21ac48385550b7a 0x33c47886751222 0x2d4407408580e2 0x1c7c4a780dd015a)) (q (w 0x37440428a290332 0x213433c889f00e2 0xf600b801d007a 0x7401e813b1329) (w 0x155409f403d80e2 0xf600b803d146e 0x28ea042c6750039 0x18a4598838306de)))) (q (q (q (w 0x14f42a4860f18ca 0x23e448087e9164a 0x23fc43488f311ee 0x25fc3d986710e52) (w 0x70206ec7d11326 0x5f426d89810536 0xafc4e7840d172a 0x64c13580950372)) (q (w 0x40406281bb01b6 0x1e9c4bf876f0e16 0x2c9410582d70f9e 0x19c4394853d0646) (w 0xcfc2af81e281e7 0x3d2400c85490532 0x1f443ca8cf114c2 0x14f410580f381e6))) (q (q (w 0x19c439481dd164a 0x3d608e807501ba 0x1ca407a82d703e1 0x56418840f58ce2) (w 0x5cc49b81dd1c86 0x3d411d80cf128a 0x7408e807501ba 0x37600b803d010a)) (q (w 0x1ca45f28c650d25 0x171c24c84930392 0x2d1c72184210ce2 0x227445787e10d0a) (w 0x218445088a7115a 0x7408e807501ba 0x37600b803d010a 0x19e406e803d0065))))) (q (q (q (q (w 0x29c2fc40dd803a 0xa040628a690c1e 0x243c15583230dda 0x19e43e787a71222) (w 0x7401e808501ba 0x7408e8075132a 0x1b3c5984075807a 0x240429e854900d6)) (q (w 0x21a447988f711f2 0x1ca444e88dd11fe 0x264c4bf876f0ce2 0x77407940dd8fa2) (w 0x2c9429e820b03e2 0x19c4394811d05ae 0x38c1a7814c81e7 0x3cc476893702e6))) (q (q (w 0x1f443ca86711352 0x1ba407740f381ba 0xd3c035851b040a 0x226c4578d73012e) (w 0x3cc45088a7115a 0x1dbc33889a901ba 0x25e3e8879512fe 0x299403586cf0f7d)) (q (w 0x214c42d885d1092 0x25c421883f109e 0x264c4bf876f003a 0x1d400b80850fa2) (w 0xce01e8033007a 0x244419c81450095 0x82c09987ad0cea 0x1e5459280e3069e)))) (q (q (q (w 0x1f4451489a90e16 0x242448782ab0ce2 0x240c43588f111be 0xcc44f884d120e) (w 0xf403a801d002e 0x7600a801d0cf2 0x4fc019c06f019d 0xdc08c403d80e2)) (q (w 0x15540e881cf0186 0xe9c79982c480eb 0x3444ff882f00ea 0x740ef80f1018a) (w 0x21342aa821700e2 0x155401e801711e2 0x130a01ec01d002e 0x61c15289d51a6e))) (q (q (w 0x8e433f8093058a 0x96c0b583f7027e 0xf4118828903f6 0xf600e801700e2) (w 0x2b6416583790369 0x8ec4978937017a 0xce019806f016e 0x5b427085c50f99)) (q (w 0xe0c22480ed0df6 0x183c5f28b170bf2 0x1ca415786751222 0x264c4bf87b30ce2) (w 0x241c3e787a70fa2 0x29a448488f11206 0xcc4878141002a 0xce00e8017007a)))))) (q (q (w 0x77441d80c50351 0x23b449b87ad1cf6 0x1d9c42d892f11fe 0x1bc3e887950fa6) (w 0xcc01e801d002e 0x1441bd8d8e80df 0x237c00a834f029a 0x23c44848a691b2a)) (q (w 0x1e54037884d120e 0xcc33887d11352 0x28da00bc017007a 0x7400b823107ee) (w 0x5c33c8140802f 0xbc27b003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6567288609662730231831),(2,70730425570698803507068954),(3,76170591704893950937120800),(5,517972787932028935),(6,58830448975883),(9,20771499876439061652454516574141038624),(10,33),(11,15436873774),(12,1277980),(13,1966194),(15,1072090532207275337998464704534),(16,1000352269497775491762478137376),(20,16644849778),(21,309516747887696143326615240738),(22,1010265462141132823406800273433),(23,208915598712892),(24,225),(26,1053962723153756314),(28,12282405043),(29,1966239),(31,1966305),(32,30224916589484681816432654),(34,9150666051479267631150),(35,1482931),(37,2535583483127539207611893380538394),(43,2535600812170845502468571661459462),(44,16980091061),(46,13893157006),(47,113810125070481),(48,12685058205),(50,113259362508847),(51,8523219964218478682138),(52,9187518998980817264755),(53,1010265462141227400649450840096),(54,15772000427),(56,15771983918),(57,1466482),(59,8154023894308744527904),(60,16107970675),(62,1794203),(63,120408737988662),(64,1053958324973297819),(65,9298244500517181693982),(67,1058462474557808839),(68,12282331290),(70,11806997171148360744992),(71,118753430560794),(72,14698127515),(76,32342455257719094366240774),(77,32989040082969),(78,68722698330144),(79,131951596871737),(80,2028466281170160629202035841130502),(81,14698143899),(82,2535548817784198423388617460539426),(83,12617728051),(84,218255339896838),(87,222653386407942),(89,1117024664419754081),(90,113813144936562),(92,12215115830),(93,2515303549404408793784615434502178),(95,10671595675),(96,1302683),(98,1286299),(99,1080992568865349731),(100,15772475506),(101,132503030833198),(102,11611234350),(104,12617924778),(106,12617859226),(107,103366039781530),(109,12617924762),(111,11946770586),(114,37782879903088132489469969),(115,130872344540039350153633817),(116,1270064574820999178),(117,1342130966025822218),(118,168228903354419),(120,1499315),(123,12684992669),(124,12684976283),(125,1507511),(126,16443154602),(127,15705202735),(129,11031603344631304355874),(130,224852409663494),(131,1135043461982658749),(132,264946977058585738679398121486),(133,4126125166683064173639764228620411048397471778),(134,810741401750978606),(135,15503941791),(137,170161123969741812274508818131379560923168),(139,6715326478095076294686),(140,129203958825006),(144,11409768562),(145,119303521927200),(146,1540266),(147,9298240006267967193242),(148,856730678146176996341057290266),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(154,15100797085),(155,1302670),(156,12617728114),(159,1058470171877425198),(161,409870999954382877),(163,16376103026),(164,138550747037810),(165,37782621648639761320222746),(167,487304289940056460222410881779130421264418),(168,129203757498414),(169,53802880822253121022722062),(170,1499302),(173,563003285842427930),(175,1310879),(176,12416622746),(177,100617327837352),(178,297137347420929252496962289698),(179,15100993650),(180,11142315362309238022189),(185,9150639029324633497699),(186,1824012830304206920),(187,554652754386370299376553853072),(188,1085496718316495055),(189,91284894117780385517895718),(194,14905419600110310195234),(197,1121523862846251123),(198,127005942538412),(199,1013429216861216791),(200,76169041795563251288211510),(201,12081004712),(205,130869909538296972857040910),(206,139100369076378),(209,1135031363327942770),(210,1022418831782789166),(211,10847144912192706764806),(213,127004935774254),(215,127005875298350),(216,1040455772025569327),(217,8264961083726608728111),(219,8486511180284925698087),(221,1482909),(224,307039355139001662269479469084),(230,3320567071050024697862),(232,1135039063265132590),(233,1040455770146414638),(234,1085496714423672977),(235,15436537903),(236,12617965722),(237,72846340961464289342849070),(242,166029410197518),(243,10671562897),(246,12617752690),(247,517287686287241817771462964808039732551712),(249,1360112928539418638),(251,1135006074090520730),(252,128654807089199),(254,127005874864174),(255,16711606453),(256,129205233991726),(259,132506587021408),(260,129204562903086),(262,986388935117963421),(263,76169927131179203210510362),(264,129207314800794),(265,436943330464079867606855939024829863378959),(266,12684951709),(268,100616924930162),(270,309521584107510472900524859424),(271,63140865388218089759947553059124158536),(272,128657558978607),(274,1802459),(275,113260369256495),(280,12281856078),(284,139103456174248),(285,136349039394862),(286,94019452526638),(287,139103656788064),(288,96768433111086),(289,8892154900677513232430),(291,12282183794),(292,93469629595694),(297,132506923581613),(298,16979959978),(300,97318390079534),(302,97318121644078),(303,132503030800430),(304,1992482575181083131910),(305,1396214294534086694),(306,8892371075658583056529),(308,131953543487632),(310,8523418179786486661166),(312,6774951275103082976967594053328927),(313,12148097178),(315,972878134490816559),(316,127008291619020),(317,1302574),(318,1794250),(321,12148170866),(322,15772000413),(323,71032435610610043953504302),(324,12282388594),(325,139100167577754),(327,262474420197709230964178378775),(329,34458075482579291158675490),(331,8043600130098720235574),(332,517973337956999210),(334,63779392602162),(335,127008291520665),(336,9150666053128870813811),(337,196819494412326),(339,30789479956497),(340,76170813119836344769839130),(344,7505115550092952816780514607906870),(349,436897548071493664),(351,203417369485362),(352,193140409412957761349448032266),(353,1040432681274720302),(355,156547669236452464418905822690118446866454),(360,14942272545964605792262),(367,390664928867130294257962794742765569982496),(374,8670956116774625222688),(378,309521584070616984753105756192),(379,136351858475160),(380,31133529438104465258635274),(383,1040451924339040370),(387,136904701501582),(392,58830449360938),(407,129208120254671),(410,103915459821614),(423,10551947481160811274251),(424,3357663246469174509575),(428,74962256185607570994757663),(432,1040428282355720238),(433,15089589791725851959306),(435,1085496717980573742),(439,15053106169082507141192),(441,1085494515131858990),(446,1468216364308684806),(447,1468229558448218118),(449,113652235457531251960594505),(452,1085494518957285422),(460,1823983689890258959),(464,9187559539074044993651),(466,1966299),(469,127008761307337),(472,119309226369078),(475,14351814606019314769930),(477,1121523315976249390),(478,2028377149487147582856308617043978),(484,1053962723422486682),(489,436892599731879950),(493,871585958248666644077842006032),(494,26391433527334),(497,7018327808829524591564149137809434),(498,12987070831176561827872),(500,1117024661197520928),(502,8276094665860160089348510792810521),(504,8523328075902665580576),(511,126457663119407),(512,93547158688892175056152168894401340796468004322033696),(513,1504246261309063182),(540,623994626251410549532305358872),(542,132504976359502),(544,8892344068353730928655),(545,479138343840596640478122039811007288967193),(549,185823505580115),(550,3394610786062217854990),(552,14295916658),(555,1085494515199189038),(556,14698569842),(558,1728626),(562,1044962122310950958),(571,1117015867722973336),(575,15089887040847741313058),(587,164379270135814),(589,1080943079164600352),(592,1085458779393343534),(595,1085496714423746606),(599,16711803081),(602,74962256293718159294316590),(607,8671010159969080066095),(608,1558296054712582170),(613,128657558978714),(627,1072086298937728802744458010638),(635,15168397426),(639,517972787999858726),(641,1035915336006549520),(644,9298276029017134923869),(649,9298276019114752237646),(656,9150404802557564420126),(658,1085494518622142578),(667,129207784546474),(668,15052993577442018426905),(670,1441218405239021600),(672,1022662088029581465168818470943),(677,194620672491619),(680,129208120270962),(681,15705358563),(682,15436898419),(683,15705333875),(684,14564294809),(703,1080990919330308294),(704,6714970653592272502815),(710,1621353597059530792),(715,1058466322915647630),(732,15503843343),(740,14698561690),(741,100954161428939081547038734),(746,53330005327897),(747,16711885004),(750,247616118444883924500302872582),(758,1085494518957351078),(760,36271464338120168576712728),(761,14161477815),(768,1010265462141132823407404638240),(772,134154512908402),(785,3689560502618242146321),(786,517972787932479526),(787,9298212975317508284491),(790,1058472916629209118),(793,1135043461982658740),(796,121510733349021),(805,15503843470),(813,127008291569818),(819,1058466873409683663),(824,432),(833,355810211233259542),(840,131951596347447),(841,15089887040847405711394),(842,3449143),(844,3514655),(846,1810645),(849,128657693171867),(852,1349331213576606419231832020547063060069867543),(857,179772432924678),(858,16376021106),(861,3318043),(866,67133721895107046980672862445612843040),(871,13208413748962376736809),(872,14499591230488700059682),(878,3186983),(881,3186987),(886,1008892086827352125),(887,69519064483545852848431127),(888,463901001343385614),(890,3547439),(891,10671595665),(892,3186995),(901,3547447),(903,128657491878089),(905,132505379938511),(908,14698102898),(909,14020088509750865256508),(910,1085481322938507406),(916,3547457),(918,10604478497),(922,76170591488721168286089246),(923,579425458335449234233570484240),(926,355810211233259546),(931,3383631),(932,3481935),(933,3514703),(938,3187027),(940,121510599155912),(942,66524480462880),(944,3383643),(946,30225064149929771279663110),(947,3514715),(952,1135020366264647741),(954,3514721),(962,3449191),(964,8707921672962383143112),(969,3416427),(970,3481963),(971,15100739608),(972,986399382491603098),(979,3449203),(987,123709622050970),(989,16711606386),(993,563016481593065532),(997,3383667),(998,563016481593196636),(999,420),(1000,424),(1001,428),(1007,932333094467485841),(1022,9150670547381374222488),(1025,1630397080533745738),(1041,824185123242246158),(1044,74962256289203565623631904),(1068,1769586),(1074,8855418993431571333149),(1089,36574286124867380446691360),(1162,1067469673812541582),(1166,1058466322848104590),(1174,10201333784),(1191,3383583),(1196,4026925088),(1203,3449209),(1206,16980508768),(1211,16375832690),(1214,17594266599438),(1215,413),(1225,3481959),(1228,247724370401951767),(1235,15167873138),(1236,3547423),(1238,11142297321521979711530),(1242,9298276029012705771609),(1247,1013393482733314071),(1252,981898531575742554),(1255,1396182408629731366),(1258,1135043461982617785),(1260,1040455772629549103),(1270,37783211944482009621430304),(1271,123705729695897),(1272,53332488683552),(1276,37783211944481457986469920),(1277,37783396492986987569217565),(1279,123155906789409),(1287,3481903),(1288,1693419988130242616),(1289,1622171),(1294,17594266632206),(1296,463901001410535438),(1299,3416445),(1300,1117015865104793657),(1305,1135037413930401981),(1307,15436726386),(1309,53332488618016),(1315,563016481593032760),(1317,3652689537967054733318),(1324,1058472920119394418),(1326,30790016974870),(1329,416),(1330,8633787858466026315806),(1334,1135011021960126620),(1337,1745049),(1339,1135030266030686301),(1342,17594266632214),(1343,4612208486565724749856),(1346,8486484158686758821927),(1349,66527433523256),(1358,9298275992726473170974),(1362,13651153631026661179442),(1364,136349642858551),(1373,13208332681418425950255),(1375,11806461172968749006865),(1381,16979836958),(1383,25841274978329),(1388,1053962173465280654),(1396,127243907139973097386860582),(1397,9298086821201158496334),(1400,131951059410991),(1412,15436759246),(1413,1720521),(1414,120410617782426),(1419,63779392733266),(1425,11437526324480443850790),(1426,66524144861216),(1430,14698610802),(1431,1139539913039519898),(1432,15089999657227509891106),(1433,819742001720664094),(1436,6715263390866586460175),(1437,12765709902292852490266),(1443,563003285842886688),(1448,1441220603993653277),(1454,15503868111),(1459,15100985398),(1464,1085494518957400233),(1465,12987052816778052313120),(1473,1080990366620311591),(1475,37783396411922744837668895),(1481,9298276037806315470904),(1485,7140032177226632345236223594078240),(1493,15503843483),(1494,31738066224962816346284066),(1495,8117414155484147163281),(1498,9297807598024261525520),(1501,15503843442),(1504,4026990624),(1507,96768432914478),(1516,1666430276203339874),(1522,1441220608355901472),(1525,1135043461982617789),(1531,120960977617053),(1533,132506655146185),(1538,1085496717980950733),(1542,3758489632),(1556,8486322008206566809616),(1562,14295441522),(1564,108816532386240517144068136),(1567,4612167953620597448730),(1568,1053962723153625202),(1573,7600878300365559554063),(1575,127008761307302),(1576,8043600154838469697559),(1577,932332544577454225),(1578,127558852821199),(1584,15503917263),(1588,13651153627726985224245),(1591,14020088512500852293692),(1597,1058460275534569670),(1607,12214796342),(1609,10671595673),(1612,16980033590),(1615,136351656902713),(1617,14020966716625668972576),(1618,14315123789751940145186),(1623,14905419600110645796898),(1627,132503365746742),(1628,15503941839),(1631,124807925784691),(1632,1058470171944542378),(1635,1666447868322136114),(1648,1769651),(1656,1135026963334570077),(1661,9150593952648576835612),(1663,1116992773749678110),(1667,60150102410084754279964678472482504744),(1676,8634112154473641828406),(1685,9298140884736309698590),(1686,1085496716705767622),(1688,132501755133982),(1700,13208386729564038815782),(1704,12685074613),(1710,1116991675178483832),(1718,124806650757288),(1721,9150404784419448447030),(1734,136901480038569),(1745,1035926881885814886),(1746,9150620988537844391975),(1751,1085496717511073962),(1754,9298140911124588765262),(1768,1085496716705767594),(1775,10551749296938616569873),(1777,108816532174561988472799270),(1780,30789479899153),(1783,213862125977699),(1786,549957784193497929607120731413282958934050),(1792,123323642009937538569273382),(1799,1116992773615460380),(1805,1058466323049865370),(1806,12987070831177367224352),(1818,1116992772810154000),(1819,96723215973965194959642656),(1820,9298140877039728304144),(1821,138554572505149),(1822,1080983767805583387),(1828,127005942538409),(1836,11807051246232075173920),(1838,96722773211589328304013344),(1846,1117005969499996217),(1848,539769061058762446553242501160),(1854,108203104088588605979025455),(1863,9150512885652569923662),(1867,127008828440743),(1868,9298275989428407902297),(1869,9298275991627162722397),(1870,9298086840441269624910),(1874,1117024664487215311),(1881,12322780866295170981919),(1883,12683968544),(1890,123155906756641),(1892,9298167939323516395550),(1893,702640715096104976),(1915,113813212414094),(1918,1080977163420950543),(1919,1080977170870165519),(1922,66498484090639526938230929),(1923,2957639),(1929,1116979579207491614),(1940,1612345298024603689),(1950,1837534625711849512),(1956,1135033560404377661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43200ec0710995 0xfc00b403384e6 0x216a00bc0170cfa 0x2d44410403d822e) (w 0xfe42d8b3310ba 0x1a64097800914f9 0x3a9400b40098fa6 0xc8c1f440518aae)) (q (w 0x1d6082806a80df 0x1be00a806f01b5 0x39b2028c07100a1 0xde42488a8b0b96) (w 0x33842c380370476 0x6ac23284b50b0a 0x25402383c90326 0x1d2c2ab80cd002e))) (q (q (w 0x1bc02880710fa6 0x2d72028c06f00e6 0x9cc0c9406f812a 0x23411d408584aa) (w 0x14406a80330646 0xce00a86710e52 0xeac13e87590449 0x1c42ab805198c2)) (q (w 0x8f456c408d802e 0x25e0388387189e 0x5c04680710aae 0x52a046c0710996) (w 0x243c4a288ff01b2 0x64205bc92310ee 0x6453b80b70eba 0x23403080b78cfa)))) (q (q (q (w 0x64c06d83230a42 0x1c42ab86750712 0x23606680170066 0x227441280d9187d) (w 0x210c45388af1136 0xe240238192817b 0x3340198017011a 0x23600a80710aae)) (q (w 0x64c2538e9706cd 0x115c1048273012a 0x30e04680170066 0x2a7441084e314fd) (w 0x33e67f884b10ba 0xd62ab80510069 0x64c07b80b7019d 0x21406a82730646))) (q (q (w 0x234061803508ae 0xd600a80170066 0x117463081070c11 0xd433a813900e6) (w 0x1ad2028c033002e 0x1ec0ed4085855a 0x29cc51982f70bde 0x11743048beb06ea)) (q (w 0xdcc2ca825f00c6 0x5c33a80850326 0xd406d80cd0066 0xd4039805100e2) (w 0x1f4019c0350242 0x242c0c78a7c806b 0x12441d8886510ae 0x31404980190912))))) (q (q (q (q (w 0x5401a803301a6 0x155c04b801680a3 0x14203dc03500e2 0x48c00240858cea) (w 0x3140498a770912 0x1c401980d30cfa 0x21403d803500a2 0x21606289fe80f7)) (q (w 0xcc028807b0cfa 0x5c5d5803280a3 0x1244432896c80f7 0x7b404980190912) (w 0xd4028803301f2 0x19c407380bc811b 0x19fc256879710ae 0x24c244848f0afa))) (q (q (w 0x3e403e81ed134e 0x1ec00b80710066 0x7b2046c08d00a2 0x25e028803301f2) (w 0x2f400282d71105 0x5dc250823b14ee 0x15f44ea84b90312 0x183423e84910c66)) (q (w 0x51c5858489091e 0x25c4d380930116 0x1c401980f901a6 0x23433a867d00f6) (w 0x5401a801700a2 0x22e5d5801680a3 0xd8412e80630231 0x4fc11c8124811b)))) (q (q (q (w 0x14403d808d006a 0xdc50e408d802e 0x32fc50940978492 0x33c0698097016f) (w 0x144062807b027e 0x23401a83230066 0x492046c051024a 0x155c0e9819300b2)) (q (w 0x2340288255002e 0x1d74191812480b3 0x2f1c11d80c5017a 0x1ec04680510066) (w 0x20ea04bc059006a 0x24dc47f88ed187e 0x31405e8b25128a 0xd402c80970496))) (q (q (w 0xcc069808d00f6 0x15f45094035802a 0xd40288241134e 0x34202cc033002e) (w 0x9640c982831d6e 0x14402c824b04ba 0xcd4092408d806a 0x9a412481ab0326)) (q (w 0x1ec046806300b2 0x1cb2031c051002e 0x18e0198063018a 0xa0c07e80930c11) (w 0x115c02c80cb0326 0x14401a801700c6 0x3c413640338066 0xcc022855700e2)))))) (q (q (q (q (q (w 0xa241654035802e 0x5c01981af006a 0x2dc40b182ca806b 0x6bc03880cd0aae) (w 0x11600b8033006a 0x32c16181a50bd9 0x6bc02282410486 0x7f400b8033006a)) (q (w 0x1232019c0170066 0x155c00b80358afe 0x7400b838700e2 0x124406c808e803b) (w 0x215c485886511f6 0x6400e804594ee 0x11c0ce867b0376 0x1c42ab83bb0326))) (q (q (w 0x5406680170066 0x62028c07d003b 0x19cc02880c5008a 0x214019801d0cf6) (w 0x76019801d0cf6 0x5c06f80950cb5 0x1bc1044045803a 0xe1c2bf4051802e)) (q (w 0x1442ab801718c2 0xa14143819280a3 0x74c10a80d480b3 0x7400b80590aae) (w 0x123a028c051008a 0x2545368241197e 0x19cc0e882090402 0x166028801d0066)))) (q (q (q (w 0xcd401b8e3d025d 0x215c3e986990326 0x155c0e9805101aa 0x11402c801d002e) (w 0x22c00bc01d04e6 0xdc05b8150803b 0x34c3e98699025e 0x11633981d110ae)) (q (w 0x4a4002815b11f5 0x19ec3e9876714ee 0x1f4062804501a6 0xcc3398017003a) (w 0xcc33c801b002a 0x1bbc52e400584f6 0x5e3e786950572 0x215c00ec3591051))) (q (q (w 0x11600280150067 0x1464be828f025d 0x5ea02cc6730089 0xb3c15c40638206) (w 0xcf40bd406f84de 0xe643728caf12b2 0x14402780490152 0x215c439893f0b46)) (q (w 0x1c63e88a0f1236 0x24cc0b4814f0225 0x1bc038807b818e 0x1a6450789930d2a) (w 0x2e0c3e987d10f9e 0x246c454892b127e 0x18d4002805910e6 0x32ba022c015008a))))) (q (q (q (q (w 0x16643889170732 0xebc05d841710cd 0x1524312831106f2 0x26b401b805500b2) (w 0x1bc3e88a0f0de2 0x26202cc7cf0d2a 0x2c412784ff0aba 0x1a644be8a2100a2)) (q (w 0x1f3c34a806f0fa6 0x5cc085408582fe 0x256459282051246 0x5fc042822b181a) (w 0x1e9c3e8899300b2 0x8a40cd40598f9e 0x19d40224085845e 0x1241db8ca48117))) (q (q (w 0x2c94028806f057a 0x251443c892705ae 0x1f3c34a87d30d32 0x794028408d833e) (w 0x1f4450787d30d32 0x15740c1805680a3 0x1741bc85770af2 0xdc0cf87d11326)) (q (w 0x142d18051009e 0x32941db82bc80bb 0x2384433806f164a 0x1543e786951cda) (w 0x67c02e808f8092 0x168c028808b011a 0x32bc04e405d800a 0xde42bc83991496)))) (q (q (q (w 0x1bc0dc8437082a 0x21dc6ae88ed0ff2 0x124021805d1246 0x14401b804f00aa) (w 0x22c002819f011a 0x1142aa82530b46 0x1f3c34a87d11326 0xae1cb802a80bb)) (q (w 0x14f40dc8a470c82 0x24c46d1860f05ae 0x1744378913125e 0x22c4bf871f0f66) (w 0x1762aa804504a6 0x14f4320802b0c85 0xae16b871f0f66 0xc8c34a80a7139d))) (q (q (w 0x2ccc0cf8bc10f9e 0x1402e885310b6 0x3acc70d8e6c80bb 0xb440138641113a) (w 0x68417c856f0ae2 0x9e45688a110c2 0x9c11b802501d5 0x3b414e85f9088e)) (q (w 0x32bc65286e30df2 0x168c097819b049a 0x1a6433888a110c2 0x25fc3d987d30e96) (w 0x1f3c3d387d1141e 0x2560278056804f 0x25fc38f8be5004e 0x210c45788ad1ae6))))))) (q (q (q (q (q (q (w 0x17443088a1114a 0xb1a02ec08b000a 0x2ec0f481e1077a 0x24e42a486250d9e) (w 0x1f444c98879124e 0x1f3c34a819f1646 0x1b3c2ae8184812f 0x7842a48e7d015e)) (q (w 0x1bc402880b103d2 0x264c507897d03ca 0x1a540cf8b230fa2 0x41470040a98f9e) (w 0x1bc405881c303d2 0x67c2ba897d1442 0x112a05bc7d11326 0x1e2c3c7875505a2))) (q (q (w 0xa7423183970b1a 0xad415b8a470c82 0x183c4bf87b3032e 0x70c32040bd8162) (w 0x8d411b809905b6 0x15a05ec0bd1646 0x25fc3d982d71422 0x604054804f0c1e)) (q (w 0x1a5404b82d70572 0x23b204bc19f0f9e 0xde401b80550e3a 0x188c55d80b70ff2) (w 0x248c43b8173126e 0x25e3e88993012e 0x183c592824f0055 0x21bc489892f1262)))) (q (q (q (w 0x2a6002897f012e 0x2c2e380230ec9 0x8e37882990622 0x2640088cff0579) (w 0x1b3c55d8b230046 0x215442e8a65033e 0x20fc427885310b6 0x1a543e889930152)) (q (w 0x1772011c0050f9e 0xa443e1865f07be 0x4431240a984c2 0x4bc00680a90342) (w 0x1f043e9869912fa 0xe0c3e787a70bf2 0x25fc3d987d11326 0xa441b787c28153))) (q (q (w 0x19f41308105113e 0xe0c054804f0092 0x22b46b988a70bf2 0x210c15888af1a32) (w 0x8c43088a1114a 0x1f3c3d989930f4e 0x1402e897f0fa2 0xf6a02ec08b008a)) (q (w 0x105420c8441086e 0x22e01b8005123a 0x1bc40e181e102c9 0x41479e40b79442) (w 0x8d4008838f0386 0x172061c62509fe 0x11600a80450cf2 0x11e02280470339))))) (q (q (q (q (w 0x1f4c34c819f00e1 0x11414680471256 0xb02023c8a9000a 0x19cc00e405d871e) (w 0x246c03d893e803b 0x74019863510e6 0x264c507828d033e 0x22a442b892b0fa2)) (q (w 0x760228005008e 0x8ca019c19f07b9 0x72023c7d1141e 0x125c07540718cf2) (w 0x2c944974025804a 0x25fc015407b80e2 0x24c4307807b049e 0x24bc489886f000a))) (q (q (w 0x1ee00e867500e2 0xb4c19e892300c5 0x5fc6068959164a 0x1f44507819f0066) (w 0x18e00285a3011a 0xde4045808f11d9 0x93c1268a4b0af2 0x124021807100c6)) (q (w 0xa34028804f00aa 0x67c2d1801d008a 0x1f444c987d30eea 0x29a031c00500f6) (w 0x216c01f89cf00c2 0x67c022806300e2 0x1f3c34a897f0e3e 0x7433a800500f6)))) (q (q (q (w 0xbd448e889c80c3 0x9c44f80371896 0x22842d1828d16ce 0x35cc45680051086) (w 0x22940228071115e 0x9e00e867500c2 0x9c00e86790045 0xbe2011c01d0cea)) (q (w 0x11c11a81e903c2 0x9ca030c7d1141e 0x10dc20983af1006 0x1e5401b8c4b1672) (w 0x18e45388430fa2 0x22b41588d730151 0x1e9c45780630cf2 0x229445088610f9e))) (q (q (w 0x18e4538d191086 0xde42d880850c49 0x10dc2098415075e 0x18401b8c4b1672) (w 0x1f443ca8671051a 0x346442188a51142 0x442bc4061914e 0x4bc00680af05f2)) (q (w 0x264c3e9869912fa 0x2ec2bc40718fa2 0x32bc038822d0456 0x18c3298061049a) (w 0x22944218d19114e 0x264c01188611142 0x1400e80270fa2 0x7600a8045051a)))))) (q (q (q (q (q (w 0x289c26d81ef1c39 0x8e4a7876f0d8e 0x190401581c306bd 0x19e4497860f05ae) (w 0x1b244a789670e3e 0x24c4489886f025e 0x82013c01d01a6 0x20cc7a483990426)) (q (w 0x10dc2cb88f7018a 0x9c01b80430fe2 0x244c43785a3051a 0x1439e88e51262) (w 0xaa010c01d01a6 0x19e449740278c1e 0x21bc097894f004e 0x6e406989311226))) (q (q (w 0xebc59d8206808b 0x165c209876111ee 0x1fc44978437004e 0x11401b80430cf2) (w 0x23940108da30372 0x94c43789131262 0x34c002873d0aaa 0x15c3fc4021803a)) (q (w 0x10e02187dd0fda 0x219c02b867911d9 0xf8a022c8ef11c2 0x329447f8c0d0cfa) (w 0x60c2ad83b700ae 0x104c1bc83af1576 0x10c21b8597082a 0x67c33c808d00de)))) (q (q (q (w 0x14402480370012 0x264c3e987670b46 0x29f43e786950fa2 0x1440048045000a) (w 0x34c002873d0042 0x1302010c5a3003a 0x10e1d7884b0106 0x7406985c11982)) (q (w 0x10c20940458aaa 0xdc3ed84370b2e 0x77401986f104a2 0x740698005008a) (w 0x19e401f403390a6 0x14dc2e083c70122 0x155400e86f103ba 0x1d9c019897f0e3e))) (q (q (w 0x8400288530fa6 0xf40578cae807f 0xfc02680530cf2 0x1a5403780331092) (w 0x67c3e987cf0ece 0x8441f884f10a6 0x2cec65b4021800a 0x165c209889d075e)) (q (w 0x1d9c21b812f006e 0x1f4c44d87e10d32 0x210c457873d0c46 0x1401088611142) (w 0x1e22010c01d01a6 0x175c25283c1122a 0xd6425780930912 0x1f4c34c812f006e))))) (q (q (q (q (w 0x4bc77f800501a6 0x1a6400e80d30aaa 0x215c00280210fa6 0x19cc1ac40218042) (w 0x3bfc00280210cea 0x19d43e98699025e 0x8400e80d3000a 0x15d2010c0211596)) (q (w 0x21cc0638abb00ba 0xce0cf87d11326 0x19f403e82a9120d 0x25a01fc0d31256) (w 0x14010803f0cf2 0x12401f8033003a 0x34c39e8a7d025e 0x843e98699003a))) (q (q (w 0x1b3c04c4033800a 0x1e9c63486f1016e 0x67c312838f0f9e 0xfe3e889931cfa) (w 0x2041e58bf70e69 0x10e20c84330d46 0xfc59980110579 0x213c41f8695016e)) (q (w 0xe3c3e787a718d2 0x264c73e819f0c4a 0x10c20a403f8fa2 0xf2021c4171dee) (w 0xff42d8822b0cf2 0xfc01b80431092 0x1f4442e8a650f2a 0x67c42a862506f2)))) (q (q (q (w 0x74019885710a6 0x20ca019c0050042 0x272426084dd018a 0x104c20a807d075e) (w 0x1fc411f892b086e 0x189201fc0d311ca 0x19cc02c40438176 0xdc01f819f0ca6)) (q (w 0x34c6ef873d025e 0x1f4c3b386711352 0x71404c403f800a 0x39f4005822b181a) (w 0x1bc02187cf0f0a 0x2e338870b033e 0xb5c15e8011015d 0x2c11a8caf016e))) (q (q (w 0x19c438586f500de 0x39f41c7804303d2 0x67c31287cf0f0a 0x214c41f884f10aa) (w 0x740198653007e 0x3264005c021000a 0x218402b8c8e8043 0x4bc01088af1142)) (q (w 0x26a400588430012 0x1400e80d30ce2 0xdc32588e88013 0xc1c752400b80aa) (w 0xdc2ab80091dfa 0x8b4592401d800a 0x8602a88ed011e 0x82019c22d0579)))))))) (q (q (q (q (q (q (q (w 0x1400e86790c96 0x1200ec0370012 0x246c657403f93b2 0x8d40f480af00de) (w 0x25f4058870b046e 0x1433886f503ca 0xde413885ca8087 0x2a2c49e4045800a)) (q (w 0x12342c384910966 0x23a440c80450b06 0x1d2c0218195056a 0x4bc06980ad0fa6) (w 0x25f401f86711352 0x10e33a89330aae 0x10a024c9990469 0x765658009003a))) (q (q (w 0xde413882971d65 0x10e1d88005091a 0x34c0218c611135 0x1f4c34c874b025e) (w 0x229c42183b10012 0x31846254043803a 0x1400e83b10086 0x2cbc14f401d8012)) (q (w 0xf4c5b986a911f6 0x246c49e881912da 0x2b439e81e501a6 0x25f4474876f0dea) (w 0x19d4002897f0ce2 0x84004801d1596 0x7633980051596 0x2b2c002867506b1)))) (q (q (q (w 0xca00ec673003a 0x7464c40438e16 0x32bc2a58c68803b 0x23ec026c2d10efa) (w 0x124097893f1236 0x26a43d380b110e6 0x19c43e7897d0dea 0x142d1856b074a)) (q (w 0x246c013893c80a3 0x160449f824f10e6 0x22029c8e912fe 0x14642b801d00a2) (w 0x8d411b82030049 0x8dc15b85fc804b 0x2c342a381dd088e 0x19c437a8c051b5e))) (q (q (w 0x207202cc7cf0f4e 0x124440f8aa9148e 0x1402c8279053e 0x7041378df480b3) (w 0x25140a182d10a7a 0x23fa02ec9271202 0x9a026c923009a 0x18616b860f1422)) (q (w 0x13612787b3009a 0x164026805d11dd 0x794069824d049e 0x1bd43d3812f0092) (w 0x2b405886990e52 0x1f4c338897f0f9e 0x168c2b5800512fa 0x93c013404d8cf2))))) (q (q (q (q (w 0x13443b88076804f 0xa7c1b883c30f32 0x134004405991de 0x142026c051003a) (w 0x9c01e40518cf2 0x216c4bf884f107e 0x13442e8051004f 0x74004856b000a)) (q (w 0x1433c8efe807b 0x14010804d807a 0x134013403d807a 0x15ac002803d10ba) (w 0x2d4201ec01d0012 0xedc0e68ca5059e 0xde475983b9076a 0x24cc40c84b3091a))) (q (q (w 0x2b40f280491236 0x4bc394874b0162 0x25f43e98699127e 0x7401e86710dea) (w 0x1477f88e9000a 0x142b58052809b 0x13600e8009009a 0x207c14f845b1619)) (q (w 0x1acc1bf4051815a 0x3acc201834f0716 0x144029c6271202 0x140f2874b0ad6) (w 0x25f405886710dea 0x1f4c34c812f01a6 0x5c431c8f0480a3 0x2f045a883231076)))) (q (q (q (w 0x8da02ec6710e52 0xb3c15a80638132 0x23fc02e829e80df 0x2f0419c8caf05a2) (w 0x248c40e87f900de 0x2c405681e5126e 0x1f4c34c812f01a6 0x25f4024824f04a2)) (q (w 0x18400286710dea 0x1ecc2b58049049e 0x140f2897d12fe 0x27c2024c6710dea) (w 0x142448783b5089a 0x124028405d91fe 0x1262ab8bfb0cf2 0x23bc28980bd11d9))) (q (q (w 0x2c402488e111ce 0x15ac4be812f03ca 0x1c2c37a87d30d32 0x19e44bf87b30ce2) (w 0x13433c8021000a 0xf4002801d0012 0x9a01ec8570043 0x242b5803d0cf2)) (q (w 0x8400e885d000a 0x9e2ab803e8043 0x111c2fe82b70049 0x21cc01f8b5d0a8e) (w 0x1bd43d380b1025e 0x19c43e7897d0d32 0x9c2d180050fa6 0x243258020804b)))))) (q (q (q (q (q (w 0x2c0024027806e 0x2e0048021004a 0x960c280b105a1 0x2c5c2ac860f1039) (w 0x2764389854718f6 0x2d7421c844708ea 0x2b41c38c610cf2 0x84005800512fa)) (q (w 0x2e0138009003a 0x2c013c55713b1 0x2e0048021000a 0x12445a382ed1095) (w 0xcbc1c38c61109a 0x2400e885d0042 0x1401080270016 0x2f9423f400b8012))) (q (q (w 0x8633887290b02 0x2284430802780d6 0x1f4c3ba8843115a 0x32dc457889b0cf2) (w 0x7400580051152 0x2400583b118c2 0x20ac06281d88013 0x3c4145400b8646)) (q (w 0x50c033883701a6 0x2400288e911f6 0x24c093401d874a 0x1234244806d0afa) (w 0x7fc6c6864d0326 0xf6078815501f6 0x19fa01fc2f11c91 0x76004801d007a)))) (q (q (q (w 0x64a024c0551045 0x37c0b081ad00da 0x72026c2c50596 0x2f94050401d80f2) (w 0xf6339803c80a3 0xfb200ec01d10ad 0x11fc03540619662 0x75c004406797ca)) (q (w 0x3ea00ec01d000a 0x11401a406f859a 0x1cf4069874b0aae 0x2cc47480050fa6) (w 0x2477f890b0ce6 0x206201ac01d000a 0x180429c849100d2 0x242c1f2890b1236))) (q (q (w 0x185c38d88fa808b 0x1145988693074a 0x21cc48d87790f8e 0x93c126890b127e) (w 0x69c11b4069800a 0x83407481dd0002 0xb42038c2af0976 0x1c447d85cb0022)) (q (w 0x1aec36e876f0e8e 0x2cc46578ca5008a 0x3964098812f0672 0x1bd44d48b5106b6) (w 0x21cc48d80690e52 0xfc2b5893f11d2 0x123201fc005049e 0x1a6259818b0af6))))) (q (q (q (q (w 0x206201fc06f007d 0xb3417182c900d2 0x1c7c1ae835f1662 0x66c3bc80450a82) (w 0x21cc48d8005007e 0xfb201fc93f11d2 0x20643ba800d06c6 0x1f4c1e9897d0e7a)) (q (w 0x1401f80c70742 0x24fc47488731236 0x19a01fc9331216 0x1f4c02087290eea) (w 0x242c01f893d0ce2 0x21cc77f88e9127e 0x1400480351236 0x27c5c9401d803a))) (q (q (w 0x24f42448491095a 0x1be40768aa5088e 0x19dc49f8be5194a 0x1f3c02087290f4e) (w 0xabc33d893d0ce2 0x3bfc439891b000a 0x215c0028009003a 0x110c0308bc0803b)) (q (w 0xd63e9877507ca 0x93c2218b3106b5 0x1dbc016c02d049a 0x69c031403f8e3e) (w 0x1161278ca50dba 0x378c1c78f0706f9 0x13c11686251a92 0x185c5ec404f8a92)))) (q (q (q (w 0x30c0ca82f90596 0x13c4be812f001a 0x1a642a4824d049e 0x1e1433886f50fa6) (w 0x30e2006c7cf0f4e 0x3ca436882c90f1a 0x303419e8339059a 0x1f3c3c2863512b2)) (q (w 0x19e400e400d801a 0x2a94223865a809f 0x17ea030c04d04d6 0x5d430884930576) (w 0x25141e98b731bea 0xafc3e987751222 0x17c2031c7cf0f4e 0x28ec4f88615083a))) (q (q (w 0x7542a38e9b0bf2 0x20741328d5d04a6 0x243c3fc83d3007e 0x1e9c15f825112fe) (w 0x1bd40f280630f9e 0x168c126824f0ce2 0x17e2033c56b0cea 0x2f943078ca51bde)) (q (w 0xe415f806300ce 0x93c0f2804d04d6 0x1bd43d380d3049a 0x1f3c39e80490e52) (w 0x168c02a856b0ce2 0x14a031c0050cea 0x154313890106a2 0x1a6433a856b0442))))))) (q (q (q (q (q (q (w 0x79434187d30e96 0x1402a86710dea 0x88402e406780c6 0x292034c005126e) (w 0x19041aa87c3005e 0x1f4c3ba8b73175a 0x2f944bf87c10f66 0xbe30786710e52)) (q (w 0x3acc11b85a90bf1 0x1be4008800f01da 0x240c4848ca5008a 0x1a45f2860f005e) (w 0x19d42b582af00ce 0x1e9c39487d30e96 0x1bd40f286830f9e 0x18c02480550ce2))) (q (q (w 0x2400e804f000a 0xbe07582368023 0x634164857d04a5 0x29fc24882cd091a) (w 0x12630b833913da 0x18e26d84ed01d1 0x4600e867d0021 0x100424c8493043d)) (q (w 0x289c4b383550c86 0x19e36386c905be 0x93c03380950261 0x1f2c0304069849a) (w 0x1bc476835f0e3e 0x762038c67511de 0x1c446e89f90646 0x23bc2d1806901a6)))) (q (q (q (w 0x219c476867515d6 0x1de002856b11c2 0x2374038c07d00e1 0x1a403b812d0046) (w 0x219c470856b000a 0x23bc02788ed15d6 0x742d186750022 0x16474740238012)) (q (w 0x3a7202cc8ed0c86 0xd540c68c6f03aa 0x1ecc3e08059059a 0x23b457580610f96) (w 0x9443f3867511de 0xbbc4054059800a 0x754055818d0326 0x364657801905a2))) (q (q (w 0xe46da88dd0092 0x2384069804d00b2 0x1f9c33a88ef10ce 0x4ba01cc00504a2) (w 0x93c0338039012a 0x23842b58005049a 0x23bc4768aeb10ce 0x27e201cc5a30cea)) (q (w 0x1c446e89fb0016 0x23b457580230072 0x19d400888ef009e 0x25f2005c009003a) (w 0x16943e64023812a 0x3c2fc8063046e 0x4ac02280ed0002 0x32bc35d87cf0f4e))))) (q (q (q (q (w 0x4ba000cca50df2 0x8c65780010732 0x404a80408003 0x1ca437a89a917ca) (w 0x1400588e70ce2 0x219c470856b055e 0x23bc02788ed15d6 0x2400e86750022)) (q (w 0x600e8011087a 0xba005c1d70009 0x93465282f90dc6 0x3e37a81e509ce) (w 0x600480010015 0x34c2008c6750039 0x93c017c69300d6 0xe6427883f049a))) (q (q (w 0x303419e82e5005d 0x21745f2803912b2 0x19c43ba87290022 0x213c41f801d0fa6) (w 0x13c42d80051092 0x19e401e40018002 0x2400281d70012 0xfc41d288fa8023)) (q (w 0x19e449f867b1216 0x3200ec6730002 0x24fc499892b018e 0xfdc00288731236) (w 0x19cc00e86790c6a 0x3600880090002 0x2d742a3826b198d 0x4bc0698ea5009a)))) (q (q (q (w 0x1f4c3e786990f4e 0x16e40008009001a 0x3c40fc40118002 0x400882a0803b) (w 0x46004800b001a 0x243c47f8e1d1289 0x3c45d5804c805f 0x12440378a8a807b)) (q (w 0x19f4017404198c2 0x315424885870082 0x155c33a8c611972 0x243e98775007a) (w 0x2c0008011001a 0x4642b800d8012 0x3b242ac8f131105 0x31840bc8d2d0922))) (q (q (w 0x2a74426885b070e 0x4433c86750cfa 0x240058001001a 0x315432780fa8017) (w 0x2c2ab8c611d4a 0x102008c0010012 0x19e462a885b0b0e 0x3400585570002)) (q (w 0x240eb80090022 0x11a000c015000a 0x35409e81dd006e 0x2e01d80008013) (w 0x400280650279 0x463488e58801b 0xee0f38065026d 0x33ea01ec6790015)))))) (q (q (q (q (q (w 0x29dc4f889b516a2 0x1dd464f8b9b0dee 0x10633887290fa6 0x102022c6f70dd9) (w 0x20ba024c10f0cea 0x1ca4024891116a2 0x12664f86750ce2 0x894602869d0a31)) (q (w 0x2c22020c6750082 0x1242aa804101fe 0x10601d80650dee 0x19d448886ed1781) (w 0x4f403286f70082 0x1401e803b193e 0x7da01dc00b0002 0x7641138d510cea))) (q (q (w 0x2a01ec00501e2 0xf400040418cea 0x2ed201dc03b0016 0x111c01785f7157e) (w 0x2d7424883b10a8e 0x1463083870362 0x19c439487d30eea 0x2c33c87cf0f4e)) (q (w 0x9ac61482b8805f 0x2406d825106aa 0x1c2c3948e370646 0xbd444e403d8ce2) (w 0x228444f88ad115e 0x16c33c802f007a 0x8442d18005027a 0x104000800b0076)))) (q (q (q (w 0x2675b8008805f 0xf6000805b0279 0x10600280ff0b91 0xec45a38a211261) (w 0x2a1406b8ce10922 0x11c11a832303ba 0x11e33886f512b2 0x2d1c73e838d016d)) (q (w 0x1fc471c87371946 0x1fcc3fd87e10fd2 0x1ca402382510fda 0x1f3c3c2897f0f82) (w 0x12633886f503ca 0x1243f581b703e5 0x276433886f50c6a 0x12609e80370aae))) (q (q (w 0x1f84614826302a5 0x19c4385825106aa 0x30340238a28809b 0xdc0248e37009a) (w 0x19d401e8041027a 0x144ec86710e52 0x155c005803b0002 0x1b4044400b805e)) (q (w 0x1400e80f101be 0x5400080c10016 0x761e2827c8017 0x4006816f02bd) (w 0x5bc3ef400d8016 0x2f0476587fa805f 0x2bc4004403b854e 0xea004c02f0cea))))) (q (q (q (q (w 0x4d4004867b193e 0x2c006802f000a 0x1edc13b40098002 0x2c0178005027a) (w 0x27bc00680090002 0x30400a800b0002 0x154401440018002 0x400d40098002)) (q (w 0x4bc06982468017 0x8c400280550002 0x19d4005400d8002 0xbe00080c88053) (w 0x227c402802d115d 0x7c338402d9142 0xf61268012803f 0x68c2f94041981a))) (q (q (w 0x4144855114b2 0x1262c08004808f 0x237c40585d51135 0x1d440e40498092) (w 0x3844078811103e 0xb462880ad0162 0x1bd406981e50e32 0x1cf434187750e52)) (q (w 0x19e402a87d30ce2 0xb600080050036 0x2b4009822d12f9 0x219c405889b11de) (w 0x19e464f802d11c2 0x4024824d0036 0xb60148ec5000a 0x12604d833d0025)))) (q (q (q (w 0x21744bf803f0ba9 0x14014884f107e 0x210c42688491d8a 0xb6018802d0ffe) (w 0x1f4c34c800d1595 0xd2026c02d1d8a 0x13442e803f013a 0x213c3ff884d159e)) (q (w 0x25fc34c800d107e 0x411880050fa6 0x59a01acec5005a 0xb601a802d0002) (w 0x3d2201ac0a31881 0xa8c149403f8a06 0xfc0cf82b90302 0x37a4567809b049a))) (q (q (w 0x400282d50baa 0x1e14338870b002a 0xb54024404d8f9e 0x203c44f81b71222) (w 0x4002886b1206 0x13e33c800a8093 0x205419e819f0025 0x2f044088801103e)) (q (w 0x54002802f009a 0x4e00080b90cea 0x19d4009802f0091 0xcfc74c4013802a) (w 0x1bdc678801913e2 0x25fc3b780151736 0x6cc02289108033 0x19d45e080350032))))))))) (q (q (q (q (q (q (w 0x327c00980150002 0x14016800b009e 0xffc00240138062 0x4c33980090033) (w 0x1406081f88013 0x4c144802d006b 0xd2004c0090002 0x6201ac0010512)) (q (w 0xb40048035008e 0x21c20a40098026 0x427b40138826 0xa3c0ad40198aa6) (w 0x200440f8815005b 0x2201ac0ad125a 0x11443fe40459972 0x318400d8b5d0e1e))) (q (q (w 0xfdc1188005097e 0x2402780450002 0x3034021897c8037 0x22ba021c0050ce2) (w 0x218445088ad0046 0x327c01480050086 0x241fb8231009e 0x11dc33340238002)) (q (w 0x8c403f8459137e 0x384007404587ee 0x2f044d48339025e 0x22bc05580570ce2) (w 0x228440288a5115a 0x114628803510c2 0xa400285a30046 0x8c4027801b193e)))) (q (q (q (w 0x8e000800907ee 0x22bc01ac49d168d 0x124402889d115a 0x25f4116867d057a) (w 0x1c2c0028359181a 0x41fb82310ce2 0x20444008292808b 0x400280ad002e)) (q (w 0x2d9c01a8048802f 0x5c40288ad115e 0x934127804518a2 0x154c27b8c0d1782) (w 0x327c01480050046 0xfdc118804f0036 0x45a00bc0010012 0x14427883f007a))) (q (q (w 0x67c011c8430002 0xd6429885b10ba 0x327c00d80171086 0xfdc1188005009e) (w 0x5401480010012 0x314c348849a802f 0x25fc38f8011017e 0x41fb82310172)) (q (w 0x19e40048017000a 0x17c71d40118ce6 0x251201ec3e90936 0x248c43b8da50082) (w 0x207a022c001000a 0x67c40888010082 0x19f4024803f009a 0xa401e8bc1054e))))) (q (q (q (q (w 0x5c00d8011193e 0x1400083f70462 0x17c412401b8012 0xa9c5e087e1067e) (w 0x327c014801b115e 0xfdc11880050022 0x5400b80010012 0x400f80048013)) (q (w 0xbc0008a368023 0xb40084017803a 0x21dc48788ff128a 0x1eea00dc005125e) (w 0x9c472401d8002 0x244c43789071262 0x15740c08292803f 0x9e0cf8ae9139e))) (q (q (w 0x1a54126824f003e 0x1f3c5928bc10eea 0x168c00d82d70fa6 0x1aa00fc001000a) (w 0x22bc3e980210eea 0x228444f88ad1136 0x5c002801f10c2 0x7e027802f0052)) (q (w 0xdc0398003046d 0x10a46e8801303ba 0xb5c02180b5186a 0x143e8801b141e) (w 0xe00085a30012 0x186c0708095001d 0x22bc10e815b0ce2 0x227c44e88a5115a)))) (q (q (q (w 0x1400188611142 0xa400580170b46 0xe00f804f005e 0x210c67f862d0069) (w 0x14014804f0006 0x174472e40038002 0x68c6b6821900da 0x3ec16682ef05d6)) (q (w 0x24006894f0e3e 0xc00580010cea 0x18ec01c835e801b 0x27c438f876f0c36) (w 0x216c425897f043a 0x34427884d1a56 0x8c433a86790292 0x1400b800b0006))) (q (q (w 0x2162001c5a30002 0xc4001400d8002 0x45dd4003802a 0x39b40198b24801f) (w 0x1a54341897d11da 0x1cf400340138f9e 0x2cb406980910922 0xa400280010e32)) (q (w 0x318417f8558800f 0x1e0048001000e 0x24dc476805500b9 0x15843548e70802f) (w 0x2eb454586410926 0xf4c5b9805317ca 0x25fc3d9876f0e3e 0x93416b80b10e92)))))) (q (q (q (q (w 0x283c0f28b25049e 0xb44362401b8fa2 0x23746da88ef11c2 0x1c7c0f2812f0036) (w 0x2c43e88a0f12fe 0x83c46e401b964a 0x6e00d80550256 0x23c446f80510095)) (q (w 0x240c43589111212 0x2c400b8b250036 0x289c38f86990026 0x14531897f0fa6) (w 0x1c000856b009e 0x45dd80030052 0x1f840698bae8027 0x312c44d80e50212))) (q (q (w 0x3c26d8009000a 0x209444e80010a4a 0x136c5c38323067e 0x229c45688af113a) (w 0xa40038013113e 0x1e02780030016 0x92007c0030032 0x5a40ad8ca305a6)) (q (w 0x23fc28480450022 0x21dc4878937128a 0x25fc38f8923125e 0x4600287d1141e) (w 0x24c2009c03312f9 0x21bc47b82a900a2 0x5e4bf871f1226 0x1a5400080270009)))) (q (q (q (w 0x6400b89068033 0x93412780130162 0x4416b8b250a7a 0x25fc38f8a63144e) (w 0x3c01487cf0d2a 0x13c0038003000a 0x2d1c248800c800f 0x1c44f88af113a)) (q (w 0x341a003c00f0052 0x9343c9802b0cae 0x25fc0cb819f0452 0x8c08b852114c6) (w 0x14427883f10ba 0x215442d8cff1086 0x13c0038acb0006 0x25da003c01d0007))) (q (q (w 0xb141238c3513aa 0x1c00082890012 0xc400a80030052 0x1e00481e70007) (w 0xea004cc930011 0x2afc4a2400d9c6a 0xec707833f115e 0x1ca471b8009001a)) (w 0x1401486790ce2 0x54003800b0006 0x140608246800b 0x10006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h67 h69 h73 h75 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3920,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1076,Z1980,Z2947⟩,⟨⟨Z401,Z4022,Z401,Z401⟩,(R u73 Z1267 73),(R u98 Z2160 98),Z3317⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1453,Z2364,Z3572⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1777 107),(R (R Z2642 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),Z2026,Z2991⟩,⟨⟨(R u73 Z489 73),Z4042,(R u73 Z489 73),(R u73 Z489 73)⟩,(R u82 Z1319 82),(R Z2247 u43 43),Z3372⟩,⟨⟨Z723,Z4148,Z723,Z723⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3615⟩,⟨Z936,(R u98 Z1828 98),Z2699,Z3830⟩⟩,⟨⟨⟨Z307,Z3963,Z307,Z307⟩,(R (R Z1177 u95 95) u119 119),Z2057,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z606,(R Z4061 u56 56),Z606,Z606⟩,Z1369,(R Z2300 u61 61),Z3456⟩,⟨⟨Z778,Z4165,Z778,Z778⟩,Z1525,(R u128 Z2480 128),Z3665⟩,⟨(R u18 Z981 18),Z1881,(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3983,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1218,Z2117,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z633,Z4106,Z633,Z633⟩,(R u32 Z1407 32),Z2337,Z3505⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨Z1027,(R u34 Z1924 34),Z2802,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3926,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1083 18),Z1985,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z405,Z4027,Z405,Z405⟩,(R u73 Z1277 73),(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3321⟩,⟨⟨Z701,Z4136,Z701,Z701⟩,(R (R Z1470 u31 31) u61 61),Z2371,Z3578⟩,⟨(R u82 Z907 82),(R (R Z1795 u67 67) u97 97),Z2655,Z3792⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3947,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,Z2040,Z2997⟩,⟨⟨(R Z511 u66 66),(R Z4046 u56 56),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1329 82),(R u107 Z2254 107),Z3412⟩,⟨⟨Z729,Z4152,Z729,Z729⟩,(R u32 Z1503 32),Z2446,Z3619⟩,⟨Z948,(R u98 Z1838 98),Z2719,Z3841⟩⟩,⟨⟨⟨Z314,Z3969,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),Z2070,(R u128 Z3110 128)⟩,⟨⟨(R Z612 u75 75),Z4079,(R Z612 u75 75),(R Z612 u75 75)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2320,Z3463⟩,⟨(R u32 Z783 32),Z1535,Z2499,Z3684⟩,⟨(R u82 Z998 82),(R (R Z1901 u69 69) u97 97),(R Z2776 u56 56),Z3880⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3997,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R Z1234 u96 96),(R u34 Z2128 34),(R u128 Z3216 128)⟩,⟨⟨(R Z643 u9 9),(R Z4110 u56 56),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1418,Z2343,Z3525⟩,⟨Z807,(R u34 Z1714 34),(R u98 (R u82 Z2587 82) 98),Z3741⟩,⟨Z1039,(R u98 Z1938 98),(R u128 Z2900 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3932,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),Z2968⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4031,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u18 Z1293 18),Z2223,Z3327⟩,⟨⟨Z713,Z4140,Z713,Z713⟩,Z1479,Z2377,Z3591⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2678,Z3800⟩⟩,⟨⟨⟨Z289,Z3954,Z289,Z289⟩,(R (R Z1151 u31 31) u55 55),Z2044,Z3016⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,Z1343,(R u107 Z2258 107),Z3432⟩,⟨⟨(R Z749 u31 31),Z4157,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1508,(R Z2458 u64 64),Z3635⟩,⟨(R (R Z964 u67 67) u81 81),Z1854,(R (R Z2726 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨Z318,Z3974,Z318,Z318⟩,(R u32 Z1190 32),(R u107 Z2093 107),(R Z3121 u123 123)⟩,⟨⟨Z617,Z4091,Z617,Z617⟩,Z1397,(R (R Z2326 u111 111) u125 125),Z3488⟩,⟨(R u32 Z787 32),(R Z1548 u96 96),Z2525,Z3691⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z2783,Z3884⟩⟩,⟨⟨⟨Z377,Z4007,Z377,Z377⟩,Z1242,(R u34 Z2135 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u73 Z650 73),Z4124,(R u73 Z650 73),(R u73 Z650 73)⟩,Z1429,Z2354,Z3540⟩,⟨Z814,(R u98 Z1735 98),Z2610,Z3759⟩,⟨Z1048,(R u98 Z1948 98),Z2912,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z3936 u56 56),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u82 Z1108 82),Z2011,Z2977⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,(R u18 Z1303 18),Z2240,Z3337⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,(R (R Z1495 u95 95) u125 125),Z2381,Z3596⟩,⟨Z924,(R u34 Z1814 34),Z2682,Z3813⟩⟩,⟨⟨⟨Z302,Z3958,Z302,Z302⟩,Z1156,Z2052,Z3086⟩,⟨⟨Z581,Z4057,Z581,Z581⟩,(R (R Z1363 u31 31) u59 59),Z2275,Z3445⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4161,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,(R u32 Z1513 32),(R u128 Z2473 128),Z3642⟩,⟨Z970,Z1868,Z2745,Z3863⟩⟩,⟨⟨⟨Z334,Z3978,Z334,Z334⟩,Z1211,(R u107 Z2102 107),Z3196⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,Z1402,Z2331,Z3495⟩,⟨Z792,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2541,Z3704⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2793,Z3896⟩⟩,⟨⟨⟨Z385,Z4015,Z385,Z385⟩,(R Z1260 u9 9),(R u98 Z2151 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u73 Z657 73),Z4128,(R u73 Z657 73),(R u73 Z657 73)⟩,(R Z1445 u96 96),Z2359,Z3553⟩,⟨(R Z828 u96 96),Z1746,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z1064,Z1959,(R (R Z2934 u59 59) u61 61),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3922,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u18 Z1077 18),(R Z1982 u55 55),Z2958⟩,⟨⟨Z402,Z4024,Z402,Z402⟩,(R u73 Z1271 73),(R u107 Z2198 107),Z3318⟩,⟨⟨Z694,Z4133,Z694,Z694⟩,Z1455,Z2365,Z3574⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2645 u119 119) u123 123),Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3943,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),Z2029,Z2992⟩,⟨⟨(R u73 Z491 73),Z4043,(R u73 Z491 73),(R u73 Z491 73)⟩,(R u82 Z1323 82),(R u107 Z2250 107),Z3385⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,Z1500,(R u63 Z2398 63),Z3616⟩,⟨Z937,(R u98 Z1829 98),Z2700,Z3833⟩⟩,⟨⟨⟨Z308,Z3964,Z308,Z308⟩,(R Z1178 u119 119),Z2058,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z607,Z4062,Z607,Z607⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3458⟩,⟨⟨(R u32 Z780 32),Z4166,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1532,(R u128 Z2481 128),Z3668⟩,⟨(R u18 Z983 18),Z1886,Z2753,Z3874⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3985,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1224,(R u34 Z2119 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z634,Z4107,Z634,Z634⟩,(R u32 Z1411 32),Z2339,Z3517⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),Z3735⟩,⟨Z1032,(R u98 Z1932 98),Z2804,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3928,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1087 18),Z1988,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z4028,(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u73 Z1280 73),(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3323⟩,⟨⟨Z703,(R Z4137 u56 56),Z703,Z703⟩,(R (R Z1471 u31 31) u61 61),Z2374,Z3579⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),Z2656,Z3793⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3949,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1132,Z2041,Z2998⟩,⟨⟨Z517,Z4047,Z517,Z517⟩,(R u82 Z1331 82),(R u107 Z2255 107),Z3417⟩,⟨⟨Z735,(R Z4154 u56 56),Z735,Z735⟩,(R u32 Z1504 32),Z2448,Z3620⟩,⟨Z950,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z315,Z3971,Z315,Z315⟩,Z1182,(R (R Z2086 u9 9) u43 43),(R u128 Z3114 128)⟩,⟨⟨(R Z613 u75 75),Z4083,(R Z613 u75 75),(R Z613 u75 75)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3464⟩,⟨Z784,Z1536,Z2511,Z3686⟩,⟨(R u82 Z999 82),(R (R Z1903 u69 69) u97 97),(R Z2779 u56 56),Z3881⟩⟩,⟨⟨⟨Z353,Z3999,Z353,Z353⟩,Z1235,(R u34 Z2131 34),(R u128 Z3219 128)⟩,⟨⟨(R u73 Z645 73),Z4111,(R u73 Z645 73),(R u73 Z645 73)⟩,Z1423,Z2344,Z3536⟩,⟨Z808,(R u34 Z1723 34),Z2594,Z3745⟩,⟨Z1043,(R u98 Z1942 98),(R u128 Z2902 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z3933,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1095 18),(R (R Z2008 u111 111) u119 119),Z2969⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4032,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,(R u18 Z1297 18),Z2235,Z3328⟩,⟨⟨Z715,Z4141,Z715,Z715⟩,Z1481,Z2378,Z3593⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1811 34),Z2679,Z3803⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3955,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1153 u31 31) u55 55),Z2045,Z3017⟩,⟨⟨(R (R Z536 u9 9) u43 43),Z4053,(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,Z1344,(R u107 Z2259 107),Z3437⟩,⟨⟨Z752,(R Z4158 u56 56),Z752,Z752⟩,Z1509,(R Z2459 u64 64),Z3637⟩,⟨(R (R Z966 u67 67) u81 81),Z1860,Z2732,Z3858⟩⟩,⟨⟨⟨Z319,Z3975,Z319,Z319⟩,(R u32 Z1196 32),(R u107 (R u73 Z2094 73) 107),Z3177⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3489⟩,⟨(R u32 Z789 32),(R Z1552 u96 96),(R (R Z2537 u81 81) u97 97),Z3692⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2787,Z3885⟩⟩,⟨⟨⟨Z378,(R Z4009 u56 56),Z378,Z378⟩,Z1248,(R u34 Z2137 34),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u73 Z651 73),Z4125,(R u73 Z651 73),(R u73 Z651 73)⟩,Z1430,Z2356,Z3542⟩,⟨Z816,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z1051,(R u98 Z1950 98),Z2920,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3937,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1109 82),Z2013,Z2978⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4038,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u18 Z1306 18),Z2241,Z3339⟩,⟨⟨Z720,(R Z4145 u56 56),Z720,Z720⟩,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3602⟩,⟨Z926,(R u34 Z1815 34),Z2692,Z3816⟩⟩,⟨⟨⟨Z303,Z3959,Z303,Z303⟩,Z1158,Z2053,Z3087⟩,⟨⟨Z588,Z4058,Z588,Z588⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3447⟩,⟨⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R Z4162 u56 56),(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z775 u75 75) u95 95) u111 111)⟩,(R u32 Z1514 32),(R u128 Z2475 128),Z3644⟩,⟨(R u18 Z971 18),Z1875,(R (R Z2747 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨Z335,Z3979,Z335,Z335⟩,Z1212,(R u107 (R u73 Z2103 73) 107),Z3197⟩,⟨⟨Z626,Z4101,Z626,Z626⟩,Z1403,Z2332,Z3496⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨Z1021,(R u34 Z1917 34),Z2795,Z3897⟩⟩,⟨⟨⟨Z386,Z4017,Z386,Z386⟩,Z1262,(R u98 Z2154 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z660,(R Z4129 u56 56),Z660,Z660⟩,(R Z1446 u96 96),Z2361,Z3559⟩,⟨(R Z829 u96 96),Z1765,Z2630,Z3765⟩,⟨(R (R Z1070 u69 69) u81 81),Z1962,(R (R Z2935 u59 59) u61 61),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z3923,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),(R Z1983 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,(R u73 Z1273 73),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3319⟩,⟨⟨Z695,Z4134,Z695,Z695⟩,Z1464,Z2368,Z3575⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1780 107),(R (R Z2646 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R Z2034 u56 56),Z2994⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,(R u82 Z1325 82),(R u107 Z2252 107),Z3395⟩,⟨⟨Z725,Z4150,Z725,Z725⟩,(R u32 Z1501 32),(R u63 Z2402 63),Z3617⟩,⟨Z940,(R u98 Z1836 98),Z2707,Z3835⟩⟩,⟨⟨⟨Z309,Z3965,Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),Z2059,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2307,Z3460⟩,⟨⟨Z781,Z4167,Z781,Z781⟩,Z1533,(R Z2483 u111 111),Z3670⟩,⟨(R u18 Z985 18),Z1892,Z2761,Z3875⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3989,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1227,(R u34 Z2122 34),(R u128 Z3214 128)⟩,⟨⟨(R Z639 u9 9),Z4108,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u32 Z1412 32),Z2341,Z3521⟩,⟨Z804,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),Z3738⟩,⟨Z1037,(R u98 Z1936 98),Z2805,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1088 18),Z1991,Z2965⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z4029,(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,Z1288,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3324⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,(R (R Z1473 u31 31) u61 61),Z2375,Z3582⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R Z2670 u56 56),Z3794⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,Z1135,Z2042,Z3001⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,(R u82 Z1332 82),(R u107 Z2256 107),Z3424⟩,⟨⟨(R Z747 u31 31),Z4155,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1506,Z2450,Z3632⟩,⟨Z952,(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨Z316,Z3972,Z316,Z316⟩,(R u32 Z1184 32),(R (R Z2088 u9 9) u43 43),(R u128 Z3116 128)⟩,⟨⟨(R Z614 u75 75),Z4085,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1394,(R Z2324 u111 111),Z3465⟩,⟨(R u32 Z785 32),Z1545,Z2512,Z3688⟩,⟨(R u82 Z1000 82),(R (R Z1904 u69 69) u97 97),Z2781,Z3882⟩⟩,⟨⟨⟨Z362,Z4002,Z362,Z362⟩,Z1236,(R u34 Z2132 34),Z3222⟩,⟨⟨Z647,Z4112,Z647,Z647⟩,Z1424,Z2345,Z3538⟩,⟨Z810,(R u34 Z1726 34),Z2597,Z3756⟩,⟨Z1044,(R u98 Z1943 98),(R u128 Z2903 128),Z3910⟩⟩⟩,⟨⟨⟨⟨Z184,Z3934,Z184,Z184⟩,(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),Z2971⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z4033,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u18 Z1299 18),Z2236,Z3333⟩,⟨⟨Z717,Z4142,Z717,Z717⟩,Z1490,Z2379,Z3594⟩,⟨Z917,(R u34 Z1812 34),Z2680,Z3806⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3956,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1154 u31 31) u55 55),Z2046,Z3071⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,Z1349,Z2262,Z3439⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4159,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1510,(R Z2460 u64 64),Z3639⟩,⟨(R (R Z967 u67 67) u81 81),Z1866,Z2733,Z3860⟩⟩,⟨⟨⟨Z320,Z3976,Z320,Z320⟩,(R u32 Z1199 32),Z2096,Z3194⟩,⟨⟨Z620,(R Z4095 u56 56),Z620,Z620⟩,(R u32 Z1400 32),Z2329,Z3491⟩,⟨Z790,(R u32 Z1617 32),(R (R Z2538 u81 81) u97 97),Z3697⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2788,Z3886⟩⟩,⟨⟨⟨Z380,Z4011,Z380,Z380⟩,(R Z1256 u9 9),(R u98 Z2145 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,(R Z1442 u96 96),Z2357,Z3543⟩,⟨Z818,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z1053,Z1955,Z2922,(R Z3914 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3938,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1113 82),Z2016,Z2989⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4040,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u18 Z1308 18),Z2242,Z3341⟩,⟨⟨Z721,(R Z4146 u56 56),Z721,Z721⟩,(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3613⟩,⟨Z934,(R u98 Z1826 98),Z2696,Z3817⟩⟩,⟨⟨⟨Z305,Z3960,Z305,Z305⟩,Z1167,Z2055,Z3091⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3451⟩,⟨⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R Z4163 u56 56),(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,(R u32 Z1515 32),(R u128 Z2478 128),Z3651⟩,⟨(R u18 Z972 18),Z1877,(R (R Z2748 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨Z336,Z3980,Z336,Z336⟩,Z1214,(R u107 (R u73 Z2106 73) 107),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,Z1404,Z2333,Z3498⟩,⟨(R u32 Z794 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3725⟩,⟨Z1023,(R u34 Z1918 34),Z2800,Z3898⟩⟩,⟨⟨⟨Z392,Z4018,Z392,Z392⟩,(R u73 Z1264 73),(R u98 Z2157 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u73 Z663 73),Z4130,(R u73 Z663 73),(R u73 Z663 73)⟩,Z1447,Z2362,Z3560⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1768 u43 43),Z2636,Z3773⟩,⟨(R (R Z1072 u69 69) u81 81),Z1971,(R (R Z2938 u59 59) u61 61),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3924,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1082 18),(R Z1984 u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z404,Z4026,Z404,Z404⟩,Z1274,(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3320⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,(R (R Z1469 u31 31) u61 61),Z2370,Z3577⟩,⟨(R u82 Z906 82),(R u107 Z1789 107),Z2647,Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2039,Z2995⟩,⟨⟨Z498,Z4045,Z498,Z498⟩,(R u82 Z1328 82),(R u107 Z2253 107),Z3397⟩,⟨⟨Z726,Z4151,Z726,Z726⟩,(R u32 Z1502 32),Z2435,Z3618⟩,⟨Z941,(R u98 Z1837 98),Z2710,Z3837⟩⟩,⟨⟨⟨Z310,Z3967,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),Z2064,(R u128 Z3109 128)⟩,⟨⟨Z611,Z4064,Z611,Z611⟩,(R (R Z1391 u75 75) u123 123),Z2311,Z3462⟩,⟨Z782,Z1534,Z2488,Z3680⟩,⟨(R u82 Z997 82),(R (R Z1900 u69 69) u97 97),Z2762,Z3879⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3993,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1230 u96 96),(R u34 Z2125 34),(R u128 Z3215 128)⟩,⟨⟨(R Z640 u9 9),Z4109,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u32 Z1413 32),Z2342,Z3524⟩,⟨Z805,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2586 82) 98),Z3739⟩,⟨Z1038,(R u98 Z1937 98),(R u128 Z2899 128),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3931,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z1997,Z2966⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z4030 u56 56),(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u18 Z1290 18),(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3325⟩,⟨⟨Z709,Z4139,Z709,Z709⟩,Z1478,Z2376,Z3589⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R Z2673 u56 56),Z3799⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,Z1141,Z2043,Z3015⟩,⟨⟨Z520,Z4049,Z520,Z520⟩,Z1341,(R u107 Z2257 107),Z3427⟩,⟨⟨(R Z748 u31 31),Z4156,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1507,(R Z2456 u64 64),Z3633⟩,⟨Z961,Z1852,(R (R Z2724 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨Z317,Z3973,Z317,Z317⟩,(R u32 Z1187 32),(R u107 Z2091 107),Z3117⟩,⟨⟨(R Z615 u75 75),Z4088,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3467⟩,⟨Z786,Z1546,Z2513,Z3689⟩,⟨(R u82 Z1007 82),Z1905,Z2782,Z3883⟩⟩,⟨⟨⟨Z363,Z4005,Z363,Z363⟩,Z1239,(R u34 Z2134 34),(R Z3228 u125 125)⟩,⟨⟨Z648,Z4113,Z648,Z648⟩,Z1428,Z2351,Z3539⟩,⟨Z812,(R u34 (R Z1729 u2 2) 34),Z2598,Z3758⟩,⟨Z1046,(R u98 Z1944 98),(R Z2908 u119 119),Z3911⟩⟩⟩,⟨⟨⟨⟨Z185,Z3935,Z185,Z185⟩,(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),Z2972⟩,⟨⟨(R (R u73 Z455 73) u75 75),Z4034,(R (R u73 Z455 73) u75 75),(R (R u73 Z455 73) u75 75)⟩,(R u18 Z1302 18),Z2239,Z3335⟩,⟨⟨Z718,Z4143,Z718,Z718⟩,(R Z1494 u95 95),Z2380,Z3595⟩,⟨Z922,(R u34 Z1813 34),Z2681,Z3810⟩⟩,⟨⟨⟨Z300,(R Z3957 u56 56),Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),Z2047,Z3085⟩,⟨⟨Z568,Z4056,Z568,Z568⟩,Z1355,Z2267,Z3441⟩,⟨⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z4160,(R (R (R Z773 u75 75) u95 95) u111 111),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,(R u32 Z1512 32),(R Z2461 u64 64),Z3641⟩,⟨(R (R Z969 u67 67) u81 81),Z1867,Z2736,Z3861⟩⟩,⟨⟨⟨Z323,(R Z3977 u56 56),Z323,Z323⟩,(R Z1205 u56 56),(R u73 Z2100 73),Z3195⟩,⟨⟨Z621,Z4097,Z621,Z621⟩,(R u32 Z1401 32),Z2330,Z3493⟩,⟨(R u32 Z791 32),(R u32 Z1618 32),(R (R Z2539 u81 81) u97 97),Z3703⟩,⟨(R u82 Z1011 82),(R u34 Z1912 34),Z2789,Z3895⟩⟩,⟨⟨⟨Z384,Z4013,Z384,Z384⟩,(R Z1259 u9 9),(R u98 Z2148 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u73 Z656 73),Z4127,(R u73 Z656 73),(R u73 Z656 73)⟩,(R Z1443 u96 96),Z2358,Z3546⟩,⟨(R Z827 u96 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z1058,Z1958,(R (R Z2933 u59 59) u61 61),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3939,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),Z2020,Z2990⟩,⟨⟨(R u73 Z486 73),Z4041,(R u73 Z486 73),(R u73 Z486 73)⟩,(R u82 Z1316 82),Z2243,Z3357⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,(R Z1498 u125 125),(R u63 Z2392 63),Z3614⟩,⟨Z935,(R u98 Z1827 98),Z2697,Z3823⟩⟩,⟨⟨⟨Z306,Z3961,Z306,Z306⟩,(R Z1176 u95 95),Z2056,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z604,Z4060,Z604,Z604⟩,(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3452⟩,⟨⟨Z777,(R Z4164 u56 56),Z777,Z777⟩,(R u32 Z1516 32),Z2479,Z3661⟩,⟨(R u18 Z974 18),Z1880,(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z346,Z3981,Z346,Z346⟩,Z1215,(R u73 Z2109 73),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z632,Z4105,Z632,Z632⟩,(R u32 Z1406 32),Z2335,Z3500⟩,⟨Z795,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3726⟩,⟨Z1025,(R u34 Z1922 34),Z2801,Z3900⟩⟩,⟨⟨⟨Z398,Z4020,Z398,Z398⟩,Z1265,(R u98 Z2158 98),(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R Z668 u69 69),Z4131,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1452,Z2363,Z3561⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1770 u43 43),(R (R Z2641 u119 119) u123 123),Z3774⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z1979 u55 55),Z2946,Z3919⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
