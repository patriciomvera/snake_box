import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 90119) (lf 26391433527334) (lf 5839151175) (lf 3309923)) (node (lf 113811198713999) (lf 66524816023605) (lf 123709890928797) (lf 286750)) (node (lf 7969822186296669536392) (lf 1663171) (lf 130307900334283) (lf 138550948364346)) (node (lf 123705863905425) (lf 15906611405) (lf 8120901689) (lf 123705863905425))) (node (node (lf 10134560903) (lf 106114751783057) (lf 48934106505241) (lf 9663963152)) (node (lf 7674638256168252833928) (lf 32989308600346) (lf 53332555800657) (lf 12214255651)) (node (lf 102265051635858) (lf 127008023060679) (lf 138554371817676) (lf 15033983072)) (node (lf 10847144912193109418018) (lf 53331750412365) (lf 139104664527069) (lf 10847144912193109418018))) (node (node (lf 13490135177) (lf 133603213598867) (lf 136903762043033) (lf 85772107743256)) (node (lf 86321931657363) (lf 35738221977629) (lf 106994141352965631956762658) (lf 117659421818926)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 134156727894226) (lf 128656685744206)) (node (lf 1515697) (lf 14027399313) (lf 3178789) (lf 1515697))) (node (node (lf 112710479126669) (lf 3825655859) (lf 1810525) (lf 10469269532)) (node (lf 118209782145159) (lf 35738154893360) (lf 127008761233574) (lf 126456051843126)) (node (lf 35736342732825) (lf 1053955576127045770) (lf 138554908754132) (lf 138553498501216)) (node (lf 129205167022219) (lf 6241853525) (lf 3326269) (lf 129205167022219)))) (node (node (node (lf 1138823) (lf 96768768688294) (lf 119311441748119) (lf 3285391)) (node (lf 927837190414786698) (lf 106115288719513) (lf 139103053717661) (lf 12885426206)) (node (lf 32437673631771) (lf 1646787) (lf 129758144512170) (lf 117660629778496)) (node (lf 1008911880453062808) (lf 43985767317574) (lf 136905641107641) (lf 1008911880453062808))) (node (node (lf 11208417415) (lf 1581233) (lf 66526963769417) (lf 105562780467216)) (node (lf 5570453523) (lf 103366643826858) (lf 53332220182560) (lf 14362001443)) (node (lf 3394471143134332141588) (lf 127007486173319) (lf 15839592624) (lf 15704342595)) (node (lf 15503581351) (lf 53331750395921) (lf 139104597410012) (lf 15503581351))) (node (node (lf 13624254603) (lf 133053390676114) (lf 136904298930377) (lf 102264782405656)) (node (lf 1237015) (lf 68723839311901) (lf 133056612294850) (lf 128654538260526)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 133605831098546) (lf 123159664394326)) (node (lf 1908921) (lf 5839167571) (lf 3309861) (lf 1908921))) (node (node (lf 1171471) (lf 101717107859607) (lf 6510321693) (lf 105563585773596)) (node (lf 1253401) (lf 292766964886405152) (lf 136904835915977) (lf 138550679928886)) (node (lf 53330676293661) (lf 6241787981) (lf 991319) (lf 16912449637)) (node (lf 128655344099466) (lf 14564368595) (lf 3260741) (lf 128655344099466)))) (node (node (node (lf 1597579) (lf 1450033) (lf 14430134423) (lf 3252619)) (node (lf 2951695242168969052172) (lf 136901614297241) (lf 1135030266232471708) (lf 14362001438)) (node (lf 32437673615379) (lf 1745097) (lf 1941613) (lf 128655746220096)) (node (lf 352291) (lf 14027448523) (lf 136905573990584) (lf 352291))) (node (node (lf 13745036271623) (lf 32439284441139) (lf 123709622509781) (lf 117657408552976)) (node (lf 12013707411) (lf 1548349) (lf 15101272273) (lf 16643981347)) (node (lf 103914386186381) (lf 8486466154191170060422) (lf 1990771) (lf 16643981379)) (node (lf 100617059360903) (lf 14027448521) (lf 3162371) (lf 100617059360903))) (node (node (lf 11476885643) (lf 7852171315) (lf 9150593986187843240136) (lf 117657945423896)) (node (lf 47830836387863) (lf 139100906021021) (lf 1892455) (lf 102266795671606)) (node (lf 35736342749213) (lf 7181295691) (lf 68727597867061) (lf 133055269191766)) (node (lf 32438747504683) (lf 102158438002440724053245970) (lf 3326247) (lf 32438747504683))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 6241755165) (lf 117658213859356)) (node (lf 3246879176145877778452) (lf 106115490054304) (lf 1908937) (lf 113262180548666)) (node (lf 53330676293649) (lf 7315496973) (lf 942135) (lf 138553901154406)) (node (lf 4094042157) (lf 16443449557) (lf 3293515) (lf 4094042157)))) (node (node (node (lf 4764803079) (lf 1369121227842879504) (lf 53332287348821) (lf 3219847)) (node (lf 7674566190327676371080) (lf 16711622809) (lf 1843407) (lf 15704342558)) (node (lf 3959676955) (lf 47834058006599) (lf 16980484331) (lf 13825065027)) (node (lf 1315106070263595042) (lf 13893197967) (lf 68727262249052) (lf 1315106070263595042))) (node (node (lf 13490004103) (lf 92487031301390908245950482) (lf 136904298930391) (lf 128652524994576)) (node (lf 12013756563) (lf 68723839311931) (lf 1013430876934635680) (lf 105564793733166)) (node (lf 121508719763613) (lf 5973352521) (lf 134706483716307) (lf 117661569302606)) (node (lf 1450151) (lf 123709085556881) (lf 3350935) (lf 1450151))) (node (node (lf 1155085) (lf 4094074901) (lf 6174687306) (lf 133051108442136)) (node (lf 118207768879251) (lf 138551150198940) (lf 127558852821190) (lf 113261912113206)) (node (lf 53328528793625) (lf 129206375243915) (lf 136905641320661) (lf 126458870415456)) (node (lf 90068884532266470469812234) (lf 1089987672217763986) (lf 3162419) (lf 90068884532266470469812234))) (node (node (lf 43433863667727) (lf 35737953558553) (lf 68725987057741) (lf 128653330300956)) (node (lf 119307817394327) (lf 614467) (lf 59380809351242) (lf 126456320278586)) (node (lf 106113677893777) (lf 13758980237) (lf 13798705061769037660214) (lf 136355683172466)) (node (lf 7315234829) (lf 16443416725) (lf 3211609) (lf 7315234829))))) (node (node (node (node (lf 155655) (lf 26391433527310) (lf 396364601467912214) (lf 3244397)) (node (lf 113811198697611) (lf 66524816023577) (lf 139103322218701) (lf 11677319198)) (node (lf 7969822190145161576584) (lf 1728707) (lf 130307900334251) (lf 12885450816)) (node (lf 123708011454617) (lf 15906480269) (lf 66528305946681) (lf 123708011454617))) (node (node (lf 10134610055) (lf 12953460911) (lf 66526426882073) (lf 95667175669776)) (node (lf 1204243) (lf 32438948806682) (lf 53332488683600) (lf 12482723875)) (node (lf 102265051635850) (lf 118210990497927) (lf 15906709713) (lf 1597541)) (node (lf 10847144912192639614982) (lf 53331750412361) (lf 139104664527037) (lf 10847144912192639614982))) (node (node (lf 9597722763) (lf 102266796662930) (lf 136904298930389) (lf 10200793112)) (node (lf 117108525703317) (lf 68723839311925) (lf 133606435250403) (lf 123156980039726)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 134156727894194) (lf 133054732320846)) (node (lf 1450121) (lf 15101206673) (lf 3195173) (lf 1450121))) (node (node (lf 112159850864778) (lf 3825655847) (lf 6510321749) (lf 95667980976156)) (node (lf 819738705199775878) (lf 35738154893344) (lf 16712016103) (lf 128655075131446)) (node (lf 53328528777241) (lf 5436448843) (lf 138555110105300) (lf 15435874405)) (node (lf 102266259726474) (lf 7852466261) (lf 3350935) (lf 102266259726474)))) (node (node (node (lf 1204359) (lf 96768768688270) (lf 14564384967) (lf 3277173)) (node (lf 927837190414786694) (lf 136902151184567) (lf 139103053652125) (lf 548894)) (node (lf 2080612379) (lf 1679555) (lf 129758144315562) (lf 123158187999296)) (node (lf 1008911880453062800) (lf 43985767317518) (lf 136904835801273) (lf 1008911880453062800))) (node (node (lf 13355901063) (lf 1450129) (lf 53332287234073) (lf 9664225296)) (node (lf 3025491222364862709779) (lf 103366643826842) (lf 15101305049) (lf 15033172003)) (node (lf 3394471143134332141580) (lf 127008023044231) (lf 15839396016) (lf 15705071722)) (node (lf 12282290311) (lf 53331750363153) (lf 139104597409980) (lf 12282290311))) (node (node (lf 10403045515) (lf 3825639475) (lf 123709622395033) (lf 105563317338136)) (node (lf 17044108140563) (lf 95509714816837451367415836) (lf 827491) (lf 133052584837166)) (node (lf 1318945) (lf 8560262142083443769480) (lf 2007157) (lf 14362124374)) (node (lf 1908873) (lf 7718232147) (lf 3326245) (lf 1908873))) (node (node (lf 25840603766799) (lf 100617327796375) (lf 8389369941) (lf 10469531676)) (node (lf 48932092846101) (lf 106115557105825) (lf 16712016103) (lf 105565599039546)) (node (lf 35736342700049) (lf 7315529805) (lf 991287) (lf 128658296356966)) (node (lf 3288703019) (lf 14832804051) (lf 3293509) (lf 3288703019)))) (node (node (node (lf 1597587) (lf 35737416622125) (lf 14430036119) (lf 3277175)) (node (lf 2951695242168969052168) (lf 12953526425) (lf 1135030266232406172) (lf 15033171998)) (node (lf 2080595987) (lf 1745101) (lf 68726792478797) (lf 133053792796736)) (node (lf 417827) (lf 114912858267791) (lf 136904768684216) (lf 417827))) (node (node (lf 1188989885655097350) (lf 32439284424723) (lf 136903762043093) (lf 123154966773776)) (node (lf 10403111059) (lf 35738222026805) (lf 15101272225) (lf 16912449571)) (node (lf 121508719730843) (lf 8486466157489704943750) (lf 7852679251) (lf 16644595832)) (node (lf 127005875364007) (lf 114912858284177) (lf 3187075) (lf 127005875364007))) (node (node (lf 13624369291) (lf 4094107701) (lf 8265118743802991411352) (lf 123155503644696)) (node (lf 47832447000599) (lf 139101174472861) (lf 128108608643239) (lf 105565330604086)) (node (lf 53328528793629) (lf 5302214667) (lf 112434528969722038816768052) (lf 136353804124246)) (node (lf 58827831877675) (lf 133605092925651) (lf 3162411) (lf 58827831877675))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 8389369885) (lf 123155772080156)) (node (lf 3246879176145877778440) (lf 106115489988768) (lf 16712016073) (lf 117660227125306)) (node (lf 88521223381137) (lf 14027432139) (lf 843863) (lf 133056611369066)) (node (lf 7315267629) (lf 14564368533) (lf 3342667) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 12953460911) (lf 53332287348809) (lf 83572547584016)) (node (lf 7674638247921714299016) (lf 1531963) (lf 1761487) (lf 16241279006)) (node (lf 102814874558611) (lf 56630687948871) (lf 15906726093) (lf 13826023502)) (node (lf 1368103) (lf 13893165199) (lf 68727262249020) (lf 1368103))) (node (node (lf 10268844169) (lf 102816619585683) (lf 123709622509721) (lf 133050571571216)) (node (lf 14161240211) (lf 68723570860085) (lf 1859683) (lf 11677491246)) (node (lf 121506572181645) (lf 5436416009) (lf 134706483716275) (lf 123159127523406)) (node (lf 1515687) (lf 14027432081) (lf 3227913) (lf 1515687))) (node (node (lf 9887797121271134789642) (lf 7852236853) (lf 6174687258) (lf 136349643374616)) (node (lf 100615582834823) (lf 138551351550108) (lf 127558852821158) (lf 117659958689846)) (node (lf 35736342749201) (lf 129206509461643) (lf 139104664576213) (lf 128657893703776)) (node (lf 102816082649227) (lf 1744981) (lf 3326259) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 66524816023607) (lf 53332555702301) (lf 133051376877596)) (node (lf 119309428072601) (lf 680003) (lf 59380809351210) (lf 128655343566906)) (node (lf 123705863938193) (lf 14832771277) (lf 2039929) (lf 138554706460786)) (node (lf 1433647) (lf 9003002018649834406036) (lf 3277145) (lf 1433647))))) (node (node (node (node (lf 155659) (lf 26391433494542) (lf 14564384979) (lf 3309933)) (node (lf 113811198697607) (lf 11511308765289750364184) (lf 123709890863261) (lf 12214255646)) (node (lf 7969822190145161560200) (lf 1859779) (lf 130307900137643) (lf 13087801408)) (node (lf 123708011454609) (lf 8707854109071898132620) (lf 136905641238745) (lf 123708011454609))) (node (node (lf 11208351879) (lf 11879702673) (lf 66526963769429) (lf 100065222246416)) (node (lf 3422773267) (lf 103916399648939) (lf 53332488683552) (lf 12885426211)) (node (lf 102264984453258) (lf 127007083520135) (lf 15906513073) (lf 15435874371)) (node (lf 12282355879) (lf 44535523123217) (lf 139104664395965) (lf 12282355879))) (node (node (lf 10403029131) (lf 133053390700723) (lf 123709622493337) (lf 95667712540696)) (node (lf 116558434312338) (lf 35738221912093) (lf 128658297348290) (lf 11677769774)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 134156727763122) (lf 136353267253326)) (node (lf 1908913) (lf 8265082710607389065360) (lf 3227941) (lf 1908913))) (node (node (lf 112160656171146) (lf 3691405351) (lf 6510321741) (lf 100066027552796)) (node (lf 963853893275631750) (lf 35738154827808) (lf 15638257865) (lf 133053121708086)) (node (lf 35736342732817) (lf 6241755211) (lf 991347) (lf 16241279077)) (node (lf 128655344124075) (lf 5973385237) (lf 3178821) (lf 128655344124075)))) (node (node (node (lf 1597575) (lf 96768768655502) (lf 14564384919) (lf 3309941)) (node (lf 927837190347636870) (lf 12416639129) (lf 1135030266232471756) (lf 1597470)) (node (lf 1946378259) (lf 1745091) (lf 1062978719843958954) (lf 12885729344)) (node (lf 1008911880453030032) (lf 43985767284750) (lf 136905574121688) (lf 1008911880453030032))) (node (node (lf 13356032135) (lf 12953460881) (lf 66526963769369) (lf 13087408144)) (node (lf 10134659219) (lf 103366643761306) (lf 15101305041) (lf 15435874339)) (node (lf 103914654638235) (lf 7896134315035445444742) (lf 15570960560) (lf 16241279043)) (node (lf 15503646887) (lf 14027448525) (lf 139104597278908) (lf 15503646887))) (node (node (lf 11476787339) (lf 4094074931) (lf 136904298930329) (lf 13087473688)) (node (lf 17044108140551) (lf 106115557187741) (lf 893029) (lf 136351119769646)) (node (lf 18144022470681) (lf 1663051) (lf 68727597867123) (lf 126458199326806)) (node (lf 1044936280432230536) (lf 5839151123) (lf 3162407) (lf 1044936280432230536))) (node (node (lf 43432789811215) (lf 101167352135846) (lf 6241820701) (lf 13087506460)) (node (lf 48932092846089) (lf 106115288670369) (lf 16712016073) (lf 12482797626)) (node (lf 53328528744465) (lf 5436448781) (lf 942183) (lf 133056342933606)) (node (lf 4094009387) (lf 16443416787) (lf 3342661) (lf 4094009387)))) (node (node (node (lf 106662426919046) (lf 35737416622097) (lf 972895731106496662) (lf 3309943)) (node (lf 114909770817679) (lf 16711688377) (lf 1135028616360984732) (lf 827422)) (node (lf 32437673615371) (lf 116561924391106) (lf 13429720636300764741676) (lf 136352327729216)) (node (lf 811043) (lf 14027448463) (lf 2072701) (lf 811043))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 119311441764505) (lf 9664503824)) (node (lf 12013723795) (lf 35738222026797) (lf 15101206689) (lf 100067235512366)) (node (lf 121506840682645) (lf 1646665) (lf 7718199347) (lf 16912449603)) (node (lf 127005338427527) (lf 14027448465) (lf 3293443) (lf 127005338427527))) (node (node (lf 13624500363) (lf 3825639445) (lf 9150593986187708924056) (lf 126454038577176)) (node (lf 47832447049751) (lf 105565801365660) (lf 128108608413863) (lf 12214362166)) (node (lf 18144022437905) (lf 99740291179273090748661770) (lf 112434676557187076642734132) (lf 138552827412566)) (node (lf 32438747488267) (lf 133605092909203) (lf 3326251) (lf 32438747488267))) (node (node (lf 25840603750407) (lf 1515577) (lf 68725987057749) (lf 10469810204)) (node (lf 119307280507029) (lf 106115221553312) (lf 1925227) (lf 123157785346106)) (node (lf 106113677893785) (lf 14832738507) (lf 843831) (lf 136355146301546)) (node (lf 4094009357) (lf 16443482325) (lf 3162451) (lf 4094009357)))) (node (node (node (lf 4765048839) (lf 11879702673) (lf 66526963769431) (lf 85771570872336)) (node (lf 7674638256168252850316) (lf 32989308665898) (lf 15034138830) (lf 16643981342)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 139104127639757) (lf 14362001475)) (node (lf 30239724199943) (lf 936862535504150670) (lf 68727262117948) (lf 30239724199943))) (node (node (lf 110511187435657) (lf 133603213631667) (lf 136903762043081) (lf 136349106503696)) (node (lf 14161436819) (lf 68723570860077) (lf 63229100089443) (lf 13087653934)) (node (lf 121508719730829) (lf 5973286921) (lf 134706483585203) (lf 13825253454)) (node (lf 1368201) (lf 15101206729) (lf 3244301) (lf 1368201))) (node (node (lf 86321394720907) (lf 7852171285) (lf 6174621722) (lf 138548666662936)) (node (lf 118209782161559) (lf 1581121) (lf 1044962122311188646) (lf 123157516910646)) (node (lf 53328528793617) (lf 1053955576194228418) (lf 139104933028053) (lf 133055940280416)) (node (lf 129205167055019) (lf 5973385299) (lf 3211577) (lf 129205167055019))) (node (node (lf 113809185431691) (lf 66524279136281) (lf 68725987057693) (lf 136349911810076)) (node (lf 6789122479188201341064) (lf 811075) (lf 59380809154602) (lf 133053390143546)) (node (lf 123708011454621) (lf 15906513101) (lf 8121131097) (lf 138555109113976)) (node (lf 26941189349391) (lf 1761367) (lf 3318163) (lf 26941189349391))))) (node (node (node (node (lf 9518817198302440800262) (lf 25841342136334) (lf 119311441748167) (lf 3342701)) (node (lf 927820697673220230) (lf 12953526455) (lf 139103322218653) (lf 12482723870)) (node (lf 1269787) (lf 11953940565911115726914) (lf 129758144512202) (lf 113262583201856)) (node (lf 1008894837687255184) (lf 1695823) (lf 136905641238713) (lf 1008894837687255184))) (node (node (lf 13355835527) (lf 12953460881) (lf 53332287332377) (lf 102264245534736)) (node (lf 5570256915) (lf 103916399648923) (lf 53332488618016) (lf 13825064995)) (node (lf 1286173) (lf 127008023109831) (lf 15839592656) (lf 15436636262)) (node (lf 11745419399) (lf 53331750412305) (lf 139104127525053) (lf 11745419399))) (node (node (lf 11476770955) (lf 133053122240658) (lf 136903762026649) (lf 100065759117336)) (node (lf 116558702747794) (lf 68723839311917) (lf 133056343859394) (lf 126455514972206)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 1099011914909499570) (lf 138552290541646)) (node (lf 1515657) (lf 1728595) (lf 3260709) (lf 1515657))) (node (node (lf 112160656195725) (lf 101717107957911) (lf 8389402717) (lf 102265050841116)) (node (lf 963870385950048390) (lf 35737886392352) (lf 1908967) (lf 136351656640566)) (node (lf 53328528777233) (lf 7315497035) (lf 991335) (lf 16643981413)) (node (lf 128654538793098) (lf 7852433429) (lf 3195205) (lf 128654538793098)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 14430134471) (lf 3342709)) (node (lf 2951623176328392572936) (lf 16711622839) (lf 1008927826794610844) (lf 13825064990)) (node (lf 3959660571) (lf 1679561) (lf 129207784521898) (lf 126456722931776)) (node (lf 319523) (lf 43435675926542) (lf 136905574121656) (lf 319523))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 103972048106303450790821912) (lf 113259361976336)) (node (lf 10403094675) (lf 102816283967642) (lf 15101304993) (lf 16241279011)) (node (lf 121506840682651) (lf 8486430125394151096454) (lf 129757943038128) (lf 16241942642)) (node (lf 15503515783) (lf 114912858316945) (lf 139104060407996) (lf 15503515783))) (node (node (lf 13624270987) (lf 3557187605) (lf 136903761928345) (lf 113259898847256)) (node (lf 30238650343447) (lf 139101174472891) (lf 958565) (lf 138550143057966)) (node (lf 18144022470673) (lf 5302231115) (lf 68727597867093) (lf 128657222615126)) (node (lf 1400875) (lf 7718199315) (lf 3211559) (lf 1400875))) (node (node (lf 43433863553039) (lf 101167352135830) (lf 8389369933) (lf 113260167282716)) (node (lf 2066179465188917542920) (lf 106115490054320) (lf 2040041) (lf 13087752250)) (node (lf 53330676293657) (lf 6241755149) (lf 942167) (lf 136354877866086)) (node (lf 7315234859) (lf 14832836821) (lf 3162439) (lf 7315234859)))) (node (node (node (lf 2617319431) (lf 35737416605713) (lf 1777753) (lf 3187075)) (node (lf 6493974569610265067656) (lf 136902151184537) (lf 1843415) (lf 15435874334)) (node (lf 2080595979) (lf 1630279) (lf 13429788191944442740780) (lf 138551351017536)) (node (lf 434221) (lf 13893198023) (lf 68726792364093) (lf 434221))) (node (node (lf 9731907719) (lf 63225878437907) (lf 123709622509769) (lf 126453501706256)) (node (lf 14161207443) (lf 35738222026781) (lf 123709622460577) (lf 102266258800686)) (node (lf 103914654638221) (lf 5973286983) (lf 522480785270915122) (lf 16913031292)) (node (lf 127005875298439) (lf 15101206733) (lf 3326211) (lf 127005875298439))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 6241804363) (lf 128653061865496)) (node (lf 100615582834835) (lf 138551351550138) (lf 127008828350631) (lf 13087719478)) (node (lf 35736342749209) (lf 129206509478091) (lf 139104933028083) (lf 15033213024)) (node (lf 58827831894059) (lf 963886882651390098) (lf 3326257) (lf 58827831894059))) (node (node (lf 43432789794823) (lf 35737953558581) (lf 53332555767837) (lf 126454307012636)) (node (lf 88520954929289) (lf 581699) (lf 59930564976683) (lf 12483076154)) (node (lf 123705863938201) (lf 15906480331) (lf 712759) (lf 138554169589866)) (node (lf 7315365933) (lf 14832803989) (lf 3277139) (lf 7315365933)))) (node (node (node (lf 2582715319200744800263) (lf 1450159) (lf 53332287348761) (lf 9663922192)) (node (lf 7674638256168252850312) (lf 32989308665882) (lf 1843297) (lf 16912449566)) (node (lf 85772310036618) (lf 127007486189767) (lf 16980484301) (lf 14362894422)) (node (lf 56628540203047) (lf 1712209) (lf 68726725247036) (lf 56628540203047))) (node (node (lf 13490069641) (lf 133602945163411) (lf 119311441666201) (lf 138548129792016)) (node (lf 15944596496403) (lf 68723570860061) (lf 106993846205060452603936802) (lf 113261375242286)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 133605898215603) (lf 126457662455886)) (node (lf 1908903) (lf 123709085524113) (lf 3326221) (lf 1908903))) (node (node (lf 112710479093899) (lf 1499191) (lf 5503533082) (lf 10469228572)) (node (lf 118209782145171) (lf 35738222010417) (lf 127558852591782) (lf 12214640694)) (node (lf 53330676293663) (lf 927853687049044106) (lf 136355885498580) (lf 136354475212896)) (node (lf 129204361715851) (lf 7852433491) (lf 3277117) (lf 129204361715851))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 139103322218709) (lf 138548935098396)) (node (lf 7969714099905612644488) (lf 1630403) (lf 58830449360938) (lf 136351925076026)) (node (lf 106113677861009) (lf 14027432077) (lf 8121131065) (lf 106113677861009)) (node (lf 216198623455920142) (lf 5973401683) (lf 3162467) (lf 216198623455920142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80a3bfc3450629 0x854173478180d6 0x1e1626184d88f07 0x12a23c3c43f0629) (w 0x6ec137478982be 0x523c6c2730f17 0xc14283478f847e 0x9ba3c9c3010f23)) (q (w 0xdcc3bf479584ea 0xebc1d983148f2f 0xece0ee820e875f 0x1e6606d81b104e1) (w 0x141a3cdc39f0951 0x8f4154479d8a72 0x1e8606b826e8f3f 0x1e8e2b385690e99))) (q (q (w 0x1e8c3b785730ea5 0x1b342b486c08f4b 0x15a42bb86e68f4f 0x1d4c2b586da8f53) (w 0x15ac37047ab8f52 0x15d43b747ad8ace 0x80a3d7c7ad0dce 0x56c31947b183ae)) (q (w 0x90400a47b382be 0x170430b85d88f6b 0xb822ecc1990472 0xeb418a47b78572) (w 0xb8a3dcc33f065e 0x146429347bb8572 0x1efe27185288f7b 0x1c3c27181b309b5)))) (q (q (q (w 0x164a3e0c6b90da6 0x155c2a247c38882 0x1f1e28c85068f8b 0x16323e4c22305e9) (w 0x1c7c00a47cb89da 0x1f3e11482f48f9b 0x1f4608d811d0029 0x523e9c7370029)) (q (w 0x1c8400a47d58e0a 0x1f6637780148faf 0x17b23edc2d905e1 0x1f762e583070b72) (w 0x1f7e241847f0629 0x4823c3c4350f0d 0xa7a090c123001e 0x15a43be4123845e))) (q (q (w 0x15ac36c47e18eaa 0x1b4a3f2c7450fc7 0x1a423f3c7090aee 0x523f4c6850aee) (w 0x9ec3a947eb8dae 0x1ba23f6c7090db6 0x107437347ef8aee 0x1d7a3f8c6dd0db6)) (q (w 0x1fce36e870b04f6 0x6642ee86190b85 0x1d242b4875e8feb 0x1fe62f283068fef) (w 0x1bcc3fdc5690dfd 0x1a442b4869c8ffb 0x10ec22687aa8fff 0x1a142b5869c8877))))) (q (q (q (q (w 0x6642dc85ca9003 0x172e2ab85908b73 0xaa2401c1bf0b25 0x1f5a402c2ab00a2) (w 0x822403c6c303b6 0x774285480983ba 0x20362b287129017 0x15ac38a480f8e2a)) (q (w 0x15ac3af48118da6 0x15bc38948138dba 0x88c17748158e12 0x20662ab8542902f) (w 0x1f7a40dc4c30a11 0x1dc240ec69f077a 0x155c2c6481f89c6 0x208e27186969043))) (q (q (w 0x14aa412c4e30e99 0x139c26f48278a3e 0x1b1a415c1a91053 0x7142c9482d89c6) (w 0x60c17a844d105f 0x6cc26f48318512 0x20d60d9820e9067 0x20de15c82b70cfd)) (q (w 0x20e633d82b70df9 0x20ee17f830509c1 0x1d9c3fac7f50509 0x20fe35e8014907b) (w 0x19ca420c71b0029 0x1ee429648438216 0x21160df852c8f73 0x211e0d2821b0419)))) (q (q (q (w 0x21262b9856d0ea1 0x212e06b823b04dd 0x21361a283490a59 0x213e360841d0d99) (w 0x214633984730ec1 0x214e1d884e50695 0xa8242ac2c905c5 0x216615f885783ae)) (q (w 0x216e023804d012d 0x14b4294837d0a41 0x217e108820290bb 0x81a430c2bf0b3d) (w 0x79c1574863839e 0x219e10a820290cb 0x16c62d985b1000d 0xb922d9c1cf0541))) (q (q (w 0xac417148698422 0x21b610882e690d7 0x21be13c827b0cb5 0x21c611482d905dd) (w 0x21ce37f81d70d99 0x81a1d8c3b10629 0x14442cf4875833e 0x144029850e90ef)) (q (w 0x21ee288859a90f3 0x21f6026804f0a1d 0x142243fc27b05cd 0xadc17148818a32) (w 0x221628c85a89107 0x157a443c27b0d11 0x67c102488987e2 0x22360dc820a9117)))))) (q (q (q (q (q (w 0xbba42bc8570d81 0x1394293488f850e 0x224e15882e49123 0x17962f286170be9) (w 0x1c522fac2cf0b59 0x714295427d84fa 0x10dc18a48958a4e 0x112418a44318862)) (q (w 0x22661a08314912f 0x163244dc5110b31 0x1bc101489d8ac2 0x20be0e0882e913f) (w 0x158a450c4bb09f1 0x70417845a58b4a 0xef418a48a385e6 0x229e11e8272914b))) (q (q (w 0x662454c23d055d 0x152c2ce47dd8fba 0x22b61f885a89157 0xc52457c5570b51) (w 0xd04196403f807e 0x124418984929163 0x124e1fa85408923 0x22ce279843d0b19)) (q (w 0x22d62c681c90b21 0x22de35a806b0c49 0xf9c1b881f90fb9 0x4ac2ce859f0502) (w 0x15221b8c2e30252 0xae414f48b9847a 0xb2408583709177 0xcfc26f437182a2)))) (q (q (q (w 0x130c2a048bd868e 0x230608482a0917f 0x1482461c53d0abd 0x8a429448c58702) (w 0x2326271852c918f 0x1172465c17505e1 0x111418a48cd8232 0x110c44b44458896)) (q (w 0x225e1db88a48897 0x22961a8810b08b9 0x13fa467c8c50a4d 0xe9c25448d186a2) (w 0x2356233845c91a7 0x150a446c88d041d 0x6e429648d7847a 0xd0c19f84db11b3))) (q (q (w 0x138246dc4c3065a 0x237e26c88dd837e 0x119c2cc48e18986 0x152c2ad86cf11c7) (w 0xc842a086c3062a 0x238446d840f092e 0x14241ad83590a22 0xd6e26186bd0a1e)) (q (w 0xd6c2a481e10485 0xbd21adc00f0986 0xe9c1c548db845a 0x14b2473c06d11cb) (w 0x146436748e9873e 0x1b1c2ba86b491d7 0x119c475435b86b6 0x12a2475c159094a))))) (q (q (q (q (w 0x10cc45a48ed82b2 0x11a425248ef8ab2 0x23ce24f849c91e3 0x1b1a47ac1e11151) (w 0x23bc47bc6cd0ace 0x23ee27384da91f3 0x23fe26188fd835a 0x1292480c3a30951)) (q (w 0x23fc47c4903885a 0x15cc36348f986b6 0x241e23384a4920b 0x1b02484c9050d81) (w 0x1b1c47c890b8ae6 0x1b321adc35b11fe 0x24362ac88f98ace 0x243e47785770d81))) (q (q (w 0x1ae4488c29311b5 0x5740af86450c46 0x1292489c14b02b2 0x15ac366491588fa) (w 0x1ed40f1490f921e 0x151248bc5490a1e 0x243c35a823f121a 0x5448b84c30d8e)) (q (w 0x1b0a486c6bd06b6 0x1b3c1af849911c6 0x14042a0854b0ab6 0x144435e835b121a) (w 0xb44331435b8626 0x191447586828a03 0x105c22584470d86 0xc4c35e8559116a)))) (q (q (q (w 0x243613a82e291d7 0x6ac487c28d04e1 0x246616688ca922f 0xc1a48dc1ab114d) (w 0xb4c46545ed8bda 0x1b1c47588f8923b 0x247e0d788fa91d7 0x247a490c02d09b5)) (q (w 0xd6c475891f8986 0x23ae29d826c86b7 0x129a491c16f05c5 0x7843da4925873e) (w 0x24a614982f4924f 0x22ea495c16f0949 0x8a4177492d8232 0x24c620b8592925f))) (q (q (w 0x24ce016802b04e1 0xcc624d83310739 0xc5249ac4170949 0x1af41ad89378a36) (w 0x24e608c845a86b7 0x9c249dc34d08b1 0x107c495493d8382 0x129249fc6450d72)) (q (w 0xf4c48549419226 0xd6c35e851b062a 0x213c25249438d8e 0x251e05b826e928b) (w 0x13ac26d81bb0b25 0x252e0d684da9293 0xb4196494d89d6 0x13824a7c4d909b6))))))) (q (q (q (q (q (q (w 0x46415049518652 0x2556271858c92a7 0x255e26184e7129d 0x1b0c233884f1281) (w 0x25544ab84990d06 0xc541e983e907da 0x1af428c851b0d9e 0x129a1adc94306b6)) (q (w 0x464151494188ce 0x255e14882709287 0xc1a4acc1710c45 0x158c2a045eb8bd6) (w 0x25761dd852a92b7 0x22524afc1590949 0x13bc2934961876e 0x2596457837b12c7))) (q (q (w 0xeec311815d094d 0x1b3c2338963073e 0xd6c35e831512ca 0x258a4b2c6c30d06) (w 0xc541ad8965076e 0x140435b49658d7a 0x23e2280c1190216 0xe3247cc6c712ca)) (q (w 0x1794183496580da 0x1ae411686228bcb 0x23e24b3c15f02ba 0x23e6363890b11de) (w 0xfea4b4c10f08b9 0x1541af496b8186 0x16a24b6c5090a0e 0x25c62ad896f88fe)))) (q (q (q (w 0x118423385a90d9d 0x23de47c88f692e7 0x78a47cc7df0b51 0x1af41af4975854a) (w 0x13ac4a7497780aa 0x25de189897692f3 0x206c4bb839711bd 0x23dc1ad84c30a0e)) (q (w 0x253c2058948872f 0x16bc4ad84eb09b2 0x206c2a4805512ea 0xe5c18a835706ea) (w 0xd6c26185070d7a 0x138c293439791ee 0x25de14182e291ef 0xb9a4bdc10b08b5))) (q (q (w 0xa4136497d84f2 0xa2c2c8497f84de 0x131e18284c69303 0xf5a4c1c0b1018d) (w 0xbfc19943d78606 0xcb617f832c8667 0xd7a1ecc30307b1 0xbfc197435f8602)) (q (w 0xd76180835c865f 0x1e5a1b0c30106c1 0xbfc45847978602 0x16961fa85a49163) (w 0xd5218ec2f70639 0x6440ec435585f2 0x1556267855483b3 0x8e22a9c4cf0aa5))))) (q (q (q (q (w 0x133428b42398326 0x145626685148a2f 0x68a1e8c2fb07a1 0x63c0d041a3831e) (w 0x13060ca84c08343 0x214a0cac195097d 0x36c48b44bf863e 0x2076346881c90a7)) (q (w 0x20f22ecc1930bb1 0xbfc3dc483d8d62 0x16d62da80068f73 0x662003c5b7000d) (w 0x170c0cc45b78b82 0x170e2e281988b83 0x6622e2c5c70331 0x179c18341998b92))) (q (q (w 0xc1e2f483068b8f 0x15e22e4c6130af1 0x185c2ff45798c2a 0x17a630b85ee8bcf) (w 0x174a2e6c6170b99 0x18642e045d38c2e 0x171e30c85c68b83 0x170a2ddc6110b75)) (q (w 0x18242e245c38c22 0xc1e30483068b8b 0x16d22f7c5fd0be1 0x17f42f545b58bfa) (w 0x16fe2f185be8bd7 0x17522e8c5e30ba1 0x178c2eb45d58bc6 0x176e2f185da8baf)))) (q (q (q (w 0x1a2f0c5e30bc1 0xbf426040078bc6 0x65617e81948983 0x652260c4cb0981) (w 0xc1426241958996 0x17c61f688c28bc7 0x522fec3050029 0x1c9c00a45ff8d1a)) (q (w 0x184639780148c13 0x52309c7330029 0x57446946158c5a 0xc541e989088c2f) (w 0x258230cc6bd072e 0x225230cc61906b6 0xf5a316c50706e6 0x230e05e80150656))) (q (q (w 0xf5c005832d11b9 0x12644a7835f0626 0x206c2838055092e 0xd6c1cb86190986) (w 0x148444a46198d7a 0x2376133824291a7 0x15041eb80bd0a85 0x245e1a884589213)) (q (w 0x79a4b0c3810a55 0x14408f498580a2 0x2ec43249878556 0xae41724989801e) (w 0x263608c829e9317 0x4644c7c35108bd 0x264e28f88949323 0x1522249c3eb0925)))))) (q (q (q (q (q (w 0x242a4cac54307da 0x149a4cbc6c7092e 0x11c0a049998a42 0x267616385b89337) (w 0x22924cfc55912a9 0x267c3d349a188e6 0x125c35e8315132e 0x1b3c2cb845c9347)) (q (w 0x1adc4b78119053e 0x1ad427c823d0a22 0x151425d822f0aee 0x268c1f483f10a82) (w 0x1b0435f868306a2 0x1af418a84970932 0xf5a2cbc6190d92 0x7042c949a3816e))) (q (q (w 0x269e0db8270934b 0x23224d4c04d03cd 0xf1c2a249ab8452 0x26be28888a0935b) (w 0x1e9c2718527129e 0x125c24c86bf06a2 0x165c4cb86bd076e 0xaa22cbc6190d92)) (q (w 0x1e9a30cc2ab130a 0x134c1364985892e 0x26c627188ce932f 0x14b23cac22f0f29) (w 0x20fa4d9c4e310d2 0x9b24dac0df01c2 0x110c4cf49b78372 0x25ee1e5897a9373)))) (q (q (q (w 0x26ee2cf85110a55 0x16724dec10f08b5 0xb442d649bf8592 0x270e43585ac9383) (w 0x1b324e2c2890f9d 0x11cc4bd49c78aca 0x14542f5860492f7 0xd441c449c983ee)) (q (w 0x2736083845e9397 0x273e2c981c505e9 0x125c4e8c56f0d81 0x22d24e9c5970d96) (w 0x11cc22d49d58aba 0x2bc06249d78216 0xb924ecc149028a 0x149c10883bb12b2))) (q (q (w 0xb4c35c84e70a52 0x118428f85af0562 0x15024acc4690cc6 0x156c1e98973135e) (w 0x26be35e8959062a 0x141a2f2c5e507a1 0x259c341493b9276 0x128c252839f0a56)) (q (w 0x1224245831492cf 0xb4c4eec5af13b7 0x54c0af86630d72 0x277433149df8d7a) (w 0x1a0c35e810b0a02 0xf1c22c450188ba 0x130c1e3893a93c3 0xd44280493b872e))))) (q (q (q (q (w 0x25aa280c93b0d92 0x181a4b5c55b07a6 0x6b448746078b72 0x22b61f788ac93c7) (w 0x136228ac6030a29 0x116a301c32109ca 0x8b417949e5878e 0x1b2c28086ce93cf)) (q (w 0xc3c4b64501938e 0x27ae261860293d3 0x149a1e8c0a707a1 0x14a24f6c343067e) (w 0xd6a4f7c52b068e 0x135c48749f193d6 0x156c1e98541082a 0x37435e851f062a))) (q (q (w 0xc840d684de93e7 0x1b3c4f989f589ca 0x1b1c36585110b32 0xcac0db84e093e7) (w 0xe5c1ac83d5107e 0x130c4f5850712da 0x1404363483f8d7a 0x15f42b586b513e6)) (q (w 0x1b3421686450ace 0x14064e38417109e 0x17dc46a83d108b1 0x1b142cc8513060e) (w 0x9ba1e8c3510d76 0x180c20a853f0382 0xf4428089ed13de 0x3744f9883f0d92)))) (q (q (q (w 0x15ac2be86c70d6a 0x10a420b83870ace 0x1b2c4278425083a 0x1b342168645138e) (w 0x15f6116852c8a03 0xc542cc851f0d9d 0x144435e83db07be 0xf7e261895a87b7)) (q (w 0x17922fbc9f1107d 0x117422c80a707b6 0x180a053c6bb0d8a 0xe8c1d080a71142) (w 0x15a428085110946 0x1ad42fb86c906a2 0x1b342b386c70ad6 0xe1c4e386cb0f4e))) (q (q (w 0x141a053c50112ce 0xf4c2a043db8986 0x12ec30189ae8a03 0x27c4364835109f2) (w 0x17de23386cf0a22 0x29a280c55b0a01 0x1e9c2b386c70bee 0x17de4e386cb0d9a)) (q (w 0x25cc2ad89f50629 0x1b3c35e89590bee 0x271c36580a708ce 0x1ad42b386c70f4e) (w 0xb8a053c6cd0ad6 0xec0e645f782be 0x1b364c181008d8b 0x20fe270834309b5)))))))) (q (q (q (q (q (q (q (w 0x1e7628c879d1109 0x130c1ed837512d9 0x228629d85aa909f 0x1ef24acc3870939) (w 0xab24b3c3450692 0x26be0f0896d823a 0x271e1af800f07ad 0xdc22c1c5830b39)) (q (w 0x2f44c4437188e6 0x29c4c286c29313 0xc3c2728998814f 0x27ae11e826c930b) (w 0x40c08280ad018d 0x27ce1a8838a93e3 0x26ca4fac5b90c1d 0x15b436349b3924a))) (q (q (w 0x27e620b859093ef 0x141a4fdc1c10a51 0x13b418a49fd8a36 0x10f4219831493ff) (w 0x13641a0894e9403 0x113c22383149407 0x25541fa889c940b 0xdec3bf4a0789c6)) (q (w 0x13b444e477f87de 0x146c293489d8622 0x282e4d285289413 0x1e6a506c51d0629) (w 0x138c4b3852713be 0x164a4efc4170a32 0x8ec1394a0f852e 0x284e1cf88c89423)))) (q (q (q (w 0x13ac50ac28f0b25 0x14642778a0a942f 0x286601d81029417 0x1b2a4e9c31113a5) (w 0x225c3de4a1b8ade 0x287e50b86b4943b 0x27dc05386cb0ae2 0x134c1384a218d96)) (q (w 0x289627180a69447 0x15f435c816f1269 0xe9c31184410c8a 0x2894513c4a3073e) (w 0x1b2c233856f0d82 0x28a60538a21082e 0x29a2c5c58b1445 0x28a43678a2113be))) (q (q (w 0x288e01588b093bf 0x13624efc9df0d05 0x13245018a298816 0xe1c35e8a2513be) (w 0x1b2c4fb86c31442 0x27de44b8a0893bf 0x28844ef843913a1 0x24ea4e8c0a70d96)) (q (w 0x1014360493b86b6 0x277e49d86c70ae6 0x28261a4839708ce 0xd045018407072d) (w 0x288635e87850986 0x1b0421e8405072d 0x282451086c70ae6 0x28261c389d1014e))))) (q (q (q (q (w 0x1b3c23384e91275 0x104427983969277 0xe5c1a18414944b 0x28ac29c88b49457) (w 0x23d44da4539944a 0x41c08c8a2b0d6e 0x1a0c22c845d078e 0xd3429c8506936b)) (q (w 0x13b41ad4539936a 0x1ad436784670a72 0x282449d86c70aea 0x242c05389d10d9e) (w 0x2744053893b0d8e 0x242e26189488a73 0xa3c35a85750d8e 0x274405385390b26))) (q (q (w 0x14e636186cf1412 0xe5c1ad897313bd 0xa3c35a435b8692 0x28842c786c70aea) (w 0x22d42ab838706b6 0x274429c85570d86 0x27842a0435b814e 0x1af441684d1098a)) (q (w 0x119c2c2835113a2 0x1ae21cbc0a70d92 0xe9c311857d1256 0x29a29cc4a3073e) (w 0xe5c2338417144e 0x24ee15c89b2872f 0x12724dac3451309 0x1b0c1ad86cf072e)))) (q (q (q (w 0x147c4b94387870e 0x1344262854113c2 0xe5e36483510d7a 0xac416989230d71) (w 0x118423485ad0cc6 0x20b42c7853904ea 0x28042208645072e 0x29c2ab84170d7a)) (q (w 0x15cc416439793a2 0x20b6147858e8cc7 0x1b042bb86b50cc6 0x27441c38557072e) (w 0xe1e1ad86c3014e 0x1adc341811911a9 0x1ad423389e11172 0x138c26286c70aea))) (q (q (w 0xd4405389d10d7a 0xa6432243978d92 0x119c0538539098b 0x109c1e845398d9e) (w 0x119c4e885310856 0x164c1fe8539098a 0x1b3c1cb858d0a96 0x24fa1cbc0a70d92)) (q (w 0x29c2c982910516 0x15dc35a866308ce 0x29c36783970d82 0xf462ab88b4872f) (w 0x29c4e88387072e 0x269a1adc35b0d86 0x8f4155438781b6 0x13160e0852c872f)))))) (q (q (q (q (q (w 0x225c27685398b26 0x165c22489d30d7a 0x29e053835b13a2 0x22d21adc51f1409) (w 0xd5c4fe45978a96 0x198e2a6859c8c8b 0xaa235bc311091d 0x92c2ec46bd859e)) (q (w 0x24fe14582f08d93 0x18362f5860d0aa5 0x18324b9c9f50aa5 0x150212dc25b07c6) (w 0x16624d3c3d30ab2 0x1b0a12dc59f04b6 0xeb41d849d1894a 0x15dc50f86c68763))) (q (q (w 0x22b418a46c78ae6 0x231a456c51912ce 0x90415749d389ce 0x126c50d86c093bf) (w 0x1b1a4f0c0a70d7e 0x126c36089d1082e 0x1b0c4a280a70d7e 0x244c05386bf0936)) (q (w 0x1632363c6830d86 0x8bc2a1491389d2 0x6dc19484de928b 0x1b0c23386ce93a3) (w 0xfa41ec46c38d8e 0x13ac14c85928d8f 0x20b6275882c8d9f 0x1e9c2bb85570d6a)))) (q (q (q (w 0x264c18a46b58d82 0x1b0c35a89e08f4f 0x241405386bf0936 0x29c35f849b0d82) (w 0x1b0e3da82aa8d6b 0x1afa482c22f04d9 0x29e35a80a70932 0x1ad627782290a59)) (q (w 0xbba35fc3f10b1d 0x8a414a858f0b46 0x16a43bf858c93c3 0x27f6234845c93eb) (w 0x149a504c51d0b51 0x164a50dc3150702 0x16142934a1f852a 0x231a510c51f0b52))) (q (q (w 0x13124f0c4ef13c2 0x84417744c5912e 0x289e1f88560944b 0x11f42ce4a2b8b1e) (w 0x28be05980e4945b 0x521bcc37900c5 0x1992518c029016e 0x241c3744a3391e2)) (q (w 0x28de0e78202946b 0x129a51cc2830dcd 0x7741574a3b88d2 0x28fe2168906947b) (w 0x80a520c4c30a1d 0x10943ee4a4380f2 0xa0416182e2948b 0xb8c12b859c948f))))) (q (q (q (q (w 0x120418a4a498586 0xdac28b4a4b890a 0xacc13f82e2949b 0x209e1dd8826949f) (w 0xb9a528c2130331 0x138c3704a538506 0xfc41f4854094ab 0x296603f820c94af)) (q (w 0xf5a52dc2151315 0x2a42ec4a5d87d2 0x83e0f4820e94bf 0x844530c4e70a59) (w 0x138c10f852c94c7 0x110c4fb844a94cb 0x299e112820c93ef 0x14aa534c1a909b5))) (q (q (w 0xfa44d14a6b8a36 0x14241bb835e94db 0x9041554a6f8a1e 0x514057814894e3) (w 0x29d60e580a094e7 0x225253bc1a90411 0x18c0a04a798702 0x29f627184de94f7)) (q (w 0x117242cc10f10b1 0x59c32f4a7f86a2 0x2a0e0eb84fa9503 0x13fa542c19b0409) (w 0x75c27f4a878976 0x2a2e1b983c49513 0x52546c27905c5 0x90c2a44a8f816a)))) (q (q (q (w 0x2a4e0d982709523 0x2a5610a83b50c65 0x137a54bc1e30a1d 0xe042474a998692) (w 0x2a762d685ab1537 0xa7254fc32709bd 0x7242964aa183ae 0x2a960cd82009547)) (q (w 0x136a553c19b1209 0x6ec35f4aa989c6 0x2a6235fc4db1292 0x854172431f863e) (w 0x2aae42689369533 0x25be2ab896f1211 0x2fe08680bf0251 0xdd428682a50485))) (q (q (w 0x43628e85a90b56 0x4341818a011211 0x155c2a18541017a 0x4362ab88b514ae) (w 0x143628483770a1d 0x187a556c4051211 0x18ba557c06f00f2 0x2abe557868f00d6)) (q (w 0x18a2558ca571211 0x2ace385868902ba 0x2ad634781090cdd 0x2ab255bc1c10b1d) (w 0x2ab645a854114ae 0x2ae638380790d11 0x2aee2a189950ac5 0xcb255ec3a7094d))))))) (q (q (q (q (q (q (w 0x130c2704abf907e 0x1c3c18d87089583 0x2b1626184da9587 0x2b1e0e081bb0411) (w 0x2b2623384690cfd 0x2b2e33e842d0c81 0x199a566c8970a59 0x14a2567c6f508d2)) (q (w 0x6c41394ad18a32 0x2b56478866895a7 0x2b5e31f854d0c75 0x29ba56cc5570b55) (w 0x152c4d64adb83ba 0xc3c1888494935b 0x21465648850892b 0xbd256ec1dd158d))) (q (q (w 0x77442e4adf852a 0xf5a570c1c9158e 0x69c52c4ae3892e 0xee41df831495cb) (w 0x8c014820c877f 0x9b4574ca8f15cf 0x1f7c2474aeb84e2 0x2bb61fa89db06f6)) (q (w 0xce19e80170065 0xf62577c9410d25 0x127434f84150aae 0x2c011831115de) (w 0x6ec106804d010e 0x8543418211158e 0xf1419f85890c3e 0xe7c2c3852906fa)))) (q (q (q (w 0x159c34b4af18422 0x854341882b15e7 0x6ec26f4af58c3e 0x2be618983c495ef) (w 0x2bbe1cf8aef0d3d 0x147c57dc1c90a51 0x2bd41734afd878a 0xba41088afc95eb)) (q (w 0x147c1bd85af0562 0x2bbc57a833f078a 0x1a7457882e685d3 0xa4434242e985d2) (w 0x2bbe34887ff0aee 0x2bc6106804d03d1 0x2bd60e081bb158e 0x261257ec2cf05dd))) (q (q (w 0xc261888309112e 0x26162d58aed0b5d 0x2bb6321892b0d11 0x168457fc1c10a5d) (w 0x207422487cb0b26 0x13bc2ca868d0fbe 0x164c2d089fa903b 0x2bb24fdc4ef116a)) (q (w 0x1a4c23082950532 0x149a40ec417103a 0x1dfc40e858f0b42 0x2076277868d13f6) (w 0xac434489230c85 0x16b413a82950532 0x9c2491c4ef0b1e 0x1a140d689fb881a))))) (q (q (q (q (w 0x15bc2b886970d22 0x8a457e4aed8ada 0x1624576869a9603 0x248e40e89230aae) (w 0x288622583b71441 0x207434689230d26 0xc541e082e8903b 0x14a4296851f0762)) (q (w 0x190c566869302de 0xa5414c81c10d12 0x22d42c9855d04ea 0xba634684ef103a) (w 0x208a40ec3c10629 0x248e34887ff0ae6 0x2bb61a483410f09 0x6a4121800f152d))) (q (q (w 0x15244938b03835a 0x1a12582c4c30d1a 0x1a440d68b078aee 0x130c558858509b6) (w 0x51a558c90b064e 0x136a584c65f0562 0x143c49384e71606 0x1ffa581c4c30d1a)) (q (w 0x23ea193c3271562 0x130c0f18ab18352 0x7241384b0b80aa 0x230c2d7895a961b) (w 0xa94427835f0626 0xc9c261868d1616 0xf5a461c0550a0a 0x17fa585c32d0016)))) (q (q (q (w 0x2c2a587c32b07aa 0x15244ca8b0f13d2 0x1a3428280551186 0x256a282c3270986) (w 0xc4419089c70a32 0x14142868509064e 0x11cc58448c38986 0x152c1fc85990b36)) (q (w 0xf4c28085410d3e 0x240248053065a 0x230c18a849306be 0x1414284850d0a22) (w 0x141619384c30d1a 0x230e2618b031329 0xf6c3468009126e 0x28344ad49378a0a))) (q (q (w 0x1a341958b0f1186 0x230e28283db0986 0x24dc461891f0659 0x84404d48c3864e) (w 0x158c28c83da923f 0x230c18883211212 0x2522282c4c30a0a 0x141426188c38682)) (q (w 0x15641938b0f1616 0xb458249378a0a 0x141426184eb09b6 0xdcc1bb88f693d3) (w 0x1a3418a850d13d2 0x230c26185050ab2 0xdce28284c3126e 0x2f42ff832512f1)))))) (q (q (q (q (q (w 0xdcc2a08543161e 0x141419384c30d1a 0x130c4a68504864b 0x1434461831486e7) (w 0x1a342ac8243124e 0xc9400780090986 0x130c55683730a0a 0xc844e343738a0a)) (q (w 0x1a34287850d062a 0xdcc4ca8549064e 0x21344a443278986 0x136c0dc851b062a) (w 0xc9c02a83db09d6 0x14141928373132a 0xc9647084c30d1a 0x1a72029c0530249))) (q (q (w 0xc9e20b841d0b26 0x25f21b9c28b04d9 0x108c324450582de 0xa2c2c948c38dfe) (w 0x10742118652924f 0x196c20f875e926f 0x10b43284937926e 0x2f412449798e92)) (q (w 0x25e43a949c78a7a 0x11a44de4937926e 0x26f61a8877692f3 0x27a632c841f0eb9) (w 0x922026c04d0411 0x2c0e138826d016a 0x6941384b05834a 0x136026820c9613)))) (q (q (q (w 0x114587c38300c5 0x2c460a181490b5e 0x1a1440085751045 0x1a5c192869a9047) (w 0x2c562b385651627 0x21742c783f11555 0x6fc1064aab8b26 0x13bc42e4b17838a)) (q (w 0x2c6e0d485e29633 0xaac15681db151d 0x187c0b88692951f 0x54c47847b38f66) (w 0x2c7e0e7850a963b 0x2c8615f8109053d 0x114a591c16905c9 0x1322592c30f0626))) (q (q (w 0xc0c51844c9860a 0x10262048a6c9463 0x2aca1bcc04906f1 0x5fc4884a6d8f66) (w 0x2ace0708ad29223 0x179221ac43512d5 0x133c30645e585f6 0x18360df8b0c899f)) (q (w 0x22604480090115 0x141c284805506bd 0x10d624484348117 0xcb24b5c16f12ed) (w 0x24863c284c31242 0x25de3a383a70c7d 0x694569caf10411 0x2c36011827095e3))))) (q (q (q (q (w 0x1522593c4ef0a59 0x124c4844b298176 0xf6c02a81e29657 0x138c2c740559036) (w 0x2cb624385ac9037 0x1d5255fcabf09c1 0x26622a6c7510a9a 0x14b24ccc5270706)) (q (w 0x47a597c1c9096a 0x6940264b318166 0x1961c180649667 0x114a59aca2b124d) (w 0x14b442684b5081a 0x249c2c783f101f2 0xaaa59bc28b05ea 0x8a44474b398166))) (q (q (w 0x2cee06e826e911f 0x2aea59ec5030a51 0x6b42f14b3f847a 0x8f44f58abb1683) (w 0x2d160dc89ea9687 0x177a5a3c00b023d 0x33400345c58b8a 0x59c46d861e819b)) (q (w 0x59e0b486890296 0x8f44f5802904dd 0x2d2615882a88bbf 0x2d2e2f1832b09bd) (w 0x2c325a6c4e30b25 0xd142c94b0d804a 0x11340724345868e 0x8f42b043478872)))) (q (q (q (w 0x2d4610f8208969f 0x2d425a9c9e50a89 0x37c1374b51834a 0x2d5e0d9826c96ab) (w 0x2afa5acc1ad04e1 0x26b42ce4b5b835a 0x6b457949ad88b6 0x2d7459b869c96bb)) (q (w 0x6fc0dc828704de 0x142259bc28704da 0x10e450b450990f6 0x15b434e86910d2e) (w 0x8f434d85650ade 0x152c4c0487b966e 0x1a7425284170b3a 0x59c34d869f0cc6))) (q (q (w 0x11f411e82870562 0xb3432f82cf0d3e 0x21ee59b887b0d26 0x190a4c0c21b14ed) (w 0x197c0b181670526 0x11f44924167859a 0xb3432f82cf0d3e 0x12920b3c69302ce)) (q (w 0x208c2964b37883a 0x59e114887b02ce 0x164a43dc3250d31 0x289c2c94b5d926a) (w 0x60c17a4b5f8b1e 0x2bdc2c941838526 0x2d86271840d0826 0x138c4a486bf1131))))))))) (q (q (q (q (q (q (q (q (w 0x22664c485448d7f 0x7d419e84190fb9 0xb943c484a706de 0x2c220fac0910126) (w 0x147c1e2433d851a 0x231a4c4c5290a5a 0x24bc277858f0b46 0x2c262ab858e918f)) (q (w 0x1cea5b1c1d709f9 0xd444664b6586a2 0x2da602687d896cf 0x19425b5c5750ed9) (w 0x1922067c0d5019e 0x18a06ac6f51206 0x2db60a48143008a 0x2401281e90415))) (q (q (w 0x43c08c865e96df 0x191c06886da821f 0x27cc36c40cf819e 0x5643194b718dc6) (w 0x75c3c04b7382aa 0x1dcc31d869b16eb 0x2de61da852c96ef 0x2dee00880130249)) (q (w 0x8025bec079071d 0x55c1714b7f839e 0x13ac50f4b8184f2 0x2e1603c82049707) (w 0x8e42a985db0c1d 0x15dc3a8423984a2 0x152c4fc42518ae2 0x1daa2edc59d094a)))) (q (q (q (w 0xe341c5831b06a2 0x19540ab86968637 0x88611082f293f3 0xc14181830d12b5) (w 0x2e2611e8544970f 0xadc3aa8b2d0ce1 0x15c436d4b2d8572 0xacc14082e09717)) (q (w 0x69e0d3820c971b 0x2e3e0b988550ce1 0xb8a4cec2c31339 0x17b25c8c2810566) (w 0x133a23ac47908ea 0x152c4a2447987c6 0x24062148900928b 0xb8a5c9c5311605))) (q (q (w 0x6c0d14b958fda 0x17aa00dc2010406 0x46c3e64b97884a 0x2e6e41f83149733) (w 0x6e2db85cd0035 0x1d322e6c1cf0545 0x2e762ba82510986 0x1a425cfc1df0415)) (q (w 0x2141074ba18232 0x2e962c184a49747 0xb8c48085b908ea 0x2e941714a47948e) (w 0x16742bf82e2974b 0x45608a85b0974f 0x1eda5d4c2111315 0x11342c84bab8422))))) (q (q (q (q (w 0x2ebe0d48aa8975b 0x170c28a4bb18986 0x1b6c5c086508a2b 0x2ece1e1852a8b87) (w 0x142a5dac5110c62 0x2ede28d835786ae 0x1c243a882351259 0x1d325dcc6910db6)) (q (w 0x13bc2c94bbb8aea 0x2efe5dd86da977b 0x2b325e0c5f70e91 0x1c7c27189b91756) (w 0x1a4415c8bc10f56 0x105c3cd8a649757 0x1d240af84e30b26 0x20942c94bc184ea))) (q (q (w 0x9e43288bc1089a 0x13445d582750fda 0x1a4438486db177e 0xa7a5d5c6f31772) (w 0x26343484bb984c2 0x15244ca83d69783 0x2f1619c85e49787 0x279608c89e50a91)) (q (w 0x5f45e3c22305e5 0xf7419c84ce9793 0x12941188363099f 0x235422d859d094e) (w 0x2602118c467053e 0x4645dd82a1039e 0x8cc15149818db6 0x96c3a785e509ee)))) (q (q (q (w 0xd8c19c8b9d07ba 0x129c4f2845b094a 0x1d2c38e846711aa 0x1b6c2b581190a62) (w 0x8cc5e487488467 0x260415882bf0ce2 0x5d449442338d22 0x2eac11986f28673)) (q (w 0x235610d83388467 0x8cc4c0cb8b0ea1 0x19c446a86508467 0x82246ac15302b2) (w 0x6ec08c85b38b66 0xbcc15882f50de6 0x52c5d586910436 0x8bc4c642338466))) (q (q (w 0x28144cf831493cb 0x2e2e46483bb0782 0x25041cf82231191 0x1b6c3d585750e9a) (w 0x23563488bab11aa 0x5f45e382b11319 0x2eac119822f0de6 0x235646a87490d22)) (q (w 0x1bcc46a8b210ce1 0x8ce3488233045e 0x9d43f684ef1611 0x2b6246ac70905c6) (w 0x1fb42ab859106b6 0x844449435b84ea 0x26341ad82e6931b 0x8cc3aa871f0422)))))) (q (q (q (q (q (w 0xac446a435b8e12 0x1eaa46ac2330eaa 0x26363aa85ad0aae 0x268c0804bab8466) (w 0x2c6c0208af50a8e 0x27bc2d0851915a6 0x12244ed8135109a 0x8cc3aa871f1756)) (q (w 0x21a09ac35b11aa 0x11441dd810315ce 0x1341d88897062a 0x6fc58b81cb0ab6) (w 0x27bc2d488af0392 0xd6e38f852b0a52 0x14645698b1b0a85 0x8cc3aa835b0b46))) (q (q (w 0x276c2d389ee86b7 0x8cc3aa871f06b6 0x39a1adc135043e 0x2dbc08181050182) (w 0x2b4c57a884d0082 0x156c28f8519062a 0x8cc3aa85ad0b5e 0xec429640418e3e)) (q (w 0x2eec38f84e5093a 0x10424489db090e 0x8cc3aa86db0e3e 0x114608c8b5281cf) (w 0x4d410f835b01cd 0x22141bd852a81cf 0x16442f18a050a32 0x2c242ab881909c6)))) (q (q (q (w 0x4d638f82750fda 0xb8a1adc46108a1 0x8cc3aa8709026a 0x39c33882b7043e) (w 0x1c22073c7090de6 0x15ac3a9413590d6 0x16b2228c6db0aae 0x1bcc09a845106b6)) (q (w 0x194413c82330eaa 0x2b4a09ac6db0e12 0x4d4348435b9636 0x14742f140e781ce) (w 0x13bc5028592826b 0x151e14c851f08a3 0x151a46ac0e71301 0x2e5438449a38e3e))) (q (q (w 0x1504275813496a7 0x22d405e8b09140a 0x155c45782430532 0x1d5438f898116a6) (w 0x2c3a09ac23311aa 0x2c40a1814702e6 0x271c548800f0172 0x9142d685af0a76)) (q (w 0x4d415882b70ce2 0x8cc3aa86f311aa 0x39c3a841358e12 0x1b6c379822f046a) (w 0x9162e1869081cf 0x1c2412282b11319 0x1b6c1288233026a 0xf741b187dc826b))))) (q (q (q (q (w 0x233422d84a5094e 0x121c19a87490232 0xadc159867113b6 0x1d2c38e8bc1056a) (w 0x1a44384871f0d52 0x1bcc073813508c2 0x1632073c2330eaa 0x20643a685b309a6)) (q (w 0x1eac2ba843b0aae 0x1b6c11a8751045e 0x56c3188119043a 0x57c3a481570ca2) (w 0x39c11987550de6 0x46414f87090d22 0x10209ac6f30d22 0x121c09a82b1043a))) (q (q (w 0x56c31881510ce2 0x57c3a481570ca2 0x39c0a587090d22 0x1b6c12882330eaa) (w 0x39e2ab85ac8083 0x2bd209acbb905c5 0xbba11ac1c915a2 0x13ac58442458526)) (q (w 0xd8e4f087aa866b 0x10602082330eaa 0x804119c2650539 0x134e5d487548877) (w 0x1c7c4128aab0f7d 0x12ec54145b38e9a 0x20661a88b628b87 0x130c3c286450d7d)))) (q (q (q (w 0x1edc13182008d7f 0x21341c083148f6f 0x8cc10348d58a56 0x26064128b788467) (w 0x10ec39c898d8422 0x8cc03c806b0c62 0x15d437980410d82 0x44408a42338db6)) (q (w 0x44613285b70546 0x1d2c38e8207033a 0xaf436d86c10d52 0x263410041158576) (w 0x1d2c38e8110833b 0x18c40ce80750d52 0x45403c806b0e72 0x15d411982bd0576))) (q (q (w 0x1d5402086c10db6 0x2bb44a441118de6 0x2ab42ac850d062a 0x1d3c2ba8b9d0e9a) (w 0x1c7c08881cf03ae 0x10436086db0de6 0x1a4436d87ab04a2 0x45621484a28223)) (q (w 0x1520cec5750db5 0x57c34840558a32 0x8ce28f83148403 0x25543df884d07d2) (w 0x9842a282e10422 0x9962ab871f045e 0xaee36d8b9d0219 0x99415d8aa10e9d))))))) (q (q (q (q (q (q (w 0x1b04088874d0db6 0x1b6c12886f30082 0x436261810c84cb 0x1c240ce82650f55) (w 0x130c541874e833b 0x144424489090976 0x1d342ab8ad901ce 0xac42ba825104cb)) (q (w 0x6743d582b70ce2 0x1b0436d86f30e12 0x16d2020c1110082 0x90a03ac07500e2) (w 0x2784088419d817a 0x14aa020c7ab0082 0x18c41e181118a32 0x2e6a15ec211042a))) (q (q (w 0x1a4221dc4c30ab6 0xfbc46a44a3819e 0x119c08c89ac8b6b 0x23562338ba48b6f) (w 0x23524c6c213148d 0xae43a4869102be 0x291e3a986f30eaa 0x2a8608c81230b6d)) (q (w 0x167c5248367099d 0x116c25284a70b3a 0x1c742338119119a 0x15ec37987550572) (w 0x1d240af8531148e 0x172618385c8899f 0x17e62e385f9085d 0x2072267c4cf0d21)))) (q (q (q (w 0x8ac318481d8776 0x1be108820300de 0xa8414e80a50d91 0xe8c1d08478814b) (w 0x129c2528a490b3a 0x134e26986f288f3 0xb8c13a88490b65 0x1bcc3aa82b909a6)) (q (w 0x2ba2267c4cf148e 0x6cc549826d009a 0x1b26424874c89a7 0x1c2410084cf0e11) (w 0x87c11a44cf8e92 0x291e0268aea846b 0x1c7c10f8ae9834a 0x133c020823515d7))) (q (q (w 0x2c3e2778ad0846b 0x150452b823f07ad 0x2d4e2ab85430b96 0x276a5b1c5650ea1) (w 0x172c58480e70692 0x8d611a86c08693 0x252a5b7c27510d9 0xf04448494b8392)) (q (w 0x1e9402a8b62972b 0x133c11a875303f6 0x10ee28e843a80ab 0x145a5bfc19b16fd) (w 0xad400d45178c0e 0x1d2c5c682e50037 0x75c3a9825f0d52 0x181e02084d10de6))))) (q (q (q (q (w 0x14a426d85110b85 0x14b22e1c4e7035a 0x1bca5c6c4e50782 0x8445cdc0410b86) (w 0x1543d2874f0c0e 0x2b6202ac2350e12 0x1d3442485191126 0x181c1088b0e8c0f)) (q (w 0x1c7c14783488c0f 0x13fc1b38516973b 0x2e743a884bd1506 0xd9e15b82b30ce2) (w 0x1d2c17282b1056a 0x75c2ca80410d52 0x24345a944bd8de6 0xd9a28bc8490082))) (q (q (w 0x12f410985170562 0x181c3a785e303ae 0x1bcc354874b0e9a 0x142a1b3c5950082) (w 0xa3c0e785930f2e 0x1c7c1d8873900de 0x1ef456889f50aba 0xd9c271871f0a32)) (q (w 0x8442e1406f8082 0x1d3c02086f305ca 0x145e264894c897b 0xac415b867104ca) (w 0xd9c268806f097a 0x8d402a80410de6 0x277202ac4cf0e12 0x113c2c9406f972a)))) (q (q (q (w 0x15211ac29109d2 0x15638487490402 0x9d426942658932 0xae44c582e30422) (w 0x113e4c586f286cf 0x1d5438f83670f49 0x1b0402087090de6 0x73c2bf8508897b)) (q (w 0x1a4408c82a105c6 0x130c38486f30572 0x1bca267c7a50ea6 0xae415044e99742) (w 0x133c3a784e903ae 0x1d5425e87090de6 0x8545da859a899f 0x133c2a6898b0422))) (q (q (w 0x1bcc3aa82b900aa 0x12f625e87530e12 0x2ef422584b114d5 0x1c7c2278211051e) (w 0x10425e87090eaa 0x92c52f444f80aa 0x117c150829f03a6 0x97c3a5853105c6)) (q (w 0x1d3c37982b90082 0x74c1b386c883a7 0x215c37980410e3e 0x12645d0873906a2) (w 0x1bcc3aa82b900aa 0x74e227874f0e12 0x22421b3c4f10629 0x25bc47c85e3077a)))))) (q (q (q (q (q (w 0x1e921dec71f0aae 0x113e020871f09a6 0xaf43d28b9b0e9d 0x84413a844f0d82) (w 0x1c240e982e505c6 0x2bd4575444f80aa 0x121c2d785190082 0x1c2437982b70ce2)) (q (w 0x113c15881d300aa 0xaf4542843a897b 0x15943a888190e9e 0x12f436080790f4a) (w 0x19c424385af0a22 0x113c15882b7165a 0x74c384871f0ea6 0x15424c87390d22))) (q (q (w 0x13b450e42bd8de6 0x155c47c8971077a 0x15744ff43bd8e3e 0xa3c227c5910b26) (w 0x12f638f851f0896 0x16a43ef84ab0f95 0x225c10f852a899f 0x1c7c25e84cf0aba)) (q (w 0xaf40e980550082 0x8140cd8b0289d3 0x14ac29382110b0e 0xef4267855d112e) (w 0x74c15e80410e3e 0x1ce427486c100f2 0x12f402a86910932 0x74c02a8041057a)))) (q (q (q (w 0xaf653a852c83a7 0x146c44a43bd844a 0x12f43d8874e897b 0x1841de86c100f2) (w 0x1ce40a5871f088a 0x54433886f304ca 0x18c41e181570ca2 0x74c384869102b6)) (q (w 0x21dc4f7426580aa 0x121418a822b097b 0x99425c84610902 0x56c33886310786) (w 0x15438f869102a2 0x1d5415c81d30296 0x1b02132c7090de6 0x146c1de874f1032))) (q (q (w 0x1bcc38f844500c2 0x14ac28881d30296 0xc521dec0550786 0x11842408485097a) (w 0x19441e183bd0972 0x56c0ab86710c62 0x1264348873902a2 0x1d5415c82650422)) (q (w 0x74c0a586f30e3e 0x1112132c70900aa 0xf0c1dec4b91326 0x19c43188651090e) (w 0x1a440a8815b02ae 0x154384871f04ca 0x1a4202ac1d30296 0x99633881d382a2))))) (q (q (q (q (w 0x15225ecaab0a51 0x15446d8041050e 0x13a613d82e2899f 0x1c5a284c7170dd2) (w 0x15bc3bc454d920e 0x119c3be45c38ad2 0x1b0610a887e8c0f 0x7fa42bc87f0dd1)) (q (w 0x6c452341ff8336 0x241c3f04891801a 0x76c4b648db87fa 0x14442b7825a91f3) (w 0x129c1cf83a90a56 0x1d9c398841b08ce 0x2924142496d883a 0xea42e385dd05ce))) (q (q (w 0x97c0748467094e 0x1c5410887670e62 0x10643be828592da 0x1ea446d841d0836) (w 0x214425245c78296 0x10740a589068bbb 0x171e2e3863f0c7a 0xaaa4b6c5690c79)) (q (w 0x20424e496f85b6 0x19a420e89149327 0x177248ac7170e2a 0x66c43145dd883a) (w 0x27d613682af10c7 0x170c4b7c23d12dd 0x8f44d649ff82e6 0x25ec3bc4a5f820e)))) (q (q (q (w 0x11f416489ff14be 0x17743be867d0d3a 0x1ea448a81730296 0x11f62e381730296) (w 0x66c10a806b0409 0x214c425826d100e 0x2afa2e3c2af051a 0x1fcc42a45dd8366)) (q (w 0x1fce3b0870b0ce6 0x214433189ad0eb9 0x1fda48ac1070ec2 0x2c9a23ec3fd08fa) (w 0x105c5de497b873e 0x52c23389ff894a 0xdac2cc4a5f88fa 0x106423a85ed094e))) (q (q (w 0xa6452f4a6b8836 0xffc22d4a5f88fa 0x17141654aab894a 0x297e52f87ee8b8b) (w 0x15bc3b683870c21 0x20c4464aeb8ae6 0x2bd60df8270911b 0xa442c8858f01f2)) (q (w 0x2d4e233859c965b 0x8f45968a271779 0x3e44014b2d8522 0x2cb45cac26f04da) (w 0x297c23ec47d0522 0x2cb6261850c94bf 0x2e6e2bb856f0dc9 0x12f25cec2c90bb5)))))))) (q (q (q (q (q (q (q (w 0x16e45354ba189de 0x176c2cc82c7099a 0x129420b85910a96 0x29ae15885da858f) (w 0x28b62c7854b1459 0x18925d5c9b30d2d 0x8745724bb5957a 0x2ee642884a695cb)) (q (w 0x69a5ddc56f0cf5 0x2e525e0c085043e 0x76c4464bc78522 0x2f262a5881a911b) (w 0x297c5e5c5770db9 0x22ae455881a94bf 0x2f3611e856f0eb9 0x27fa23ec47d14bd))) (q (q (w 0xffc4eb4a5f852e 0x297a5e8c4a5179f 0x297e0a5817510a2 0x2f4e40d853b09b5) (w 0x1df2497c167125d 0x2f443744b37966e 0x5d442885770cca 0x8a45d04bd18296)) (q (w 0x241c0e283269743 0x2f4434f816705de 0x59e3d4814b052e 0x283a5e8c39f0d69) (w 0x297c23e4a0f837e 0x1ac42380a694bf 0x2f3c33e4bd580d2 0x23d45a14bcf883a)))) (q (q (q (w 0x12925ebcb87002a 0x214459b8851179e 0x11f40ba814b14be 0x11f40b38289125e) (w 0x24be2718bd282cf 0x201a52fc1671795 0x24545ea82af13ea 0x36c3eb88050562)) (q (w 0x1d7c144884b04de 0x9bc13680f9141e 0x1a4c52f8289179a 0x5d40bf81670c66) (w 0x4bc155416788fa 0x107446d447d8272 0x1064142863c900f 0x1df2142c41d0836))) (q (q (w 0x15cc370441b900e 0x8ac29648078aee 0x283e1da891589de 0x191a52fc3fd0939) (w 0x192a51cc86f1472 0x190a13ec86f04fa 0x34e1fe80cf01a6 0x206c2c983f1169d)) (q (w 0x138c35f486f89c6 0x4bc07382468d7f 0x27fa097c2d10236 0xa645de49ff8532) (w 0x51c28e8062966f 0x91c00780c103ce 0x27fa5e7c0e70b5e 0x5cc1568bcf08c2))))) (q (q (q (q (w 0x4025eac14b05a2 0x15741238983016a 0xec14c88b50b96 0x2f560978bd4848f) (w 0x59c5ea82470315 0x155c4aa4bd5882e 0x2f6e28c81e697b3 0x2a6e0738a9b15b1)) (q (w 0x178c502851d06ad 0x2c2448484eb060a 0xd5e223849b0aae 0x39a56cca0f0315) (w 0x15bc252871308c2 0x52c56a814b05a2 0x22dc0e7886695ab 0x5cc09782ad0c4a))) (q (q (w 0x1a1451980a705a2 0x52c5ea8ad50aee 0x16ba433cbcb02ce 0x11f4154880517b6) (w 0x31c08048b785a2 0x219c45b8ad8818f 0xa445de486782ce 0x2f56433841715ab)) (q (w 0xe7c2d6858511b1 0x9c425284a908c2 0xa440a58ad501f2 0x26bc28b48d985a2) (w 0x15cc2b78aeb0eda 0x2f32575c2911096 0x219c0b38bd511b2 0x2b644338291172a)))) (q (q (q (w 0x289c0dc892e90cf 0x16cc412881b0b26 0x9d43c145b38e9a 0x52c36d888b0b66) (w 0x16ce053806b042a 0xa4411e886f0d91 0x28dc15645b38b66 0xb440358215025e)) (q (w 0x276c4d185ae8d93 0x21243a6823510df 0x16cc16886c9047a 0x1c7c05381730c62) (w 0x1d2423485da8b67 0xb2448686710592 0x1c243aa85db8ce2 0x1d32364c49b0296))) (q (q (w 0x1b6c2ba8251066a 0x3ec12348d98936 0x8ac4c040fb91b2 0x1b2407d823d1092) (w 0x1c2434885b30316 0x137a07dc49b10ce 0x73c00a832903fe 0xaac15488050236)) (q (w 0x20943a689b30562 0x18c410a806b1116 0x1a4438f814b02e6 0x52c2ed849b08ce) (w 0x7fe24d87090e92 0x25fc3e68a6b1009 0x7fc36d82911096 0x29c0a5875508ce)))))) (q (q (q (q (q (w 0x3ec24d88670e92 0x151444c8a5c83ff 0x94415d85570b96 0x2f1c14c849b0db6) (w 0x3ee43380fb03fe 0x187a0ffc1ed0405 0x91e342869d0d82 0x66215dc0fb0f51)) (q (w 0xca61728281058a 0x23c22d9c7f11465 0x14643ba45db883a 0x1fc628c86388d93) (w 0x3ec15d823d0b85 0xaa44028bda8577 0x24be115811090cf 0x2aaa4c0c39f0eea))) (q (q (w 0x19f423489a38216 0x9ba4d9c14b0d3a 0x35c00a4a33851a 0x15a44d94a5d81b6) (w 0x59c07d82bb116e 0x22de52e8a328577 0x3ec24d82bb0fed 0x1b045c786308577)) (q (w 0x1c240a586db0fda 0x2d8a3f6c7550ea6 0x28dc15449b3847a 0x1ac4d98ba50562) (w 0x26ce3aa8467042a 0x19c452ec2c91749 0x1fb44d9863102e6 0x1c240a5875508ce)))) (q (q (q (w 0x3ec3d547ed8ea6 0x214c3e64a6b8936 0x8f415588050236 0x62c16885650ea2) (w 0x1d2434887ed0ea6 0x126c05380fb0576 0x16448f47ed94d6 0x1f4158812b05ca)) (q (w 0x129c3e6839f100a 0x52c07b80db01ae 0x5cc338810b08d2 0x8f4519849b0d22) (w 0x29ac3f685650ea2 0xaec3a487090ea6 0xaaa02cc49b01f6 0x8ac29440fb979e))) (q (q (w 0x16424e42bb89de 0x24d248fc3fd0fdb 0x85444f4a6b88c2 0x2b662a382ba913f) (w 0x2e3e3a286c10c5d 0x13c42964b958db2 0xc4442680c6979b 0x119c55e40c79312)) (q (w 0x2f56233863e979f 0x1a7a5edc3f91305 0x12c08f4bdd88ce 0xe7c44d852a97bf) (w 0x15d45d5489b894e 0x1a7c342865f0592 0x2f8619784149757 0x2f8e14c84ef0f85))))) (q (q (q (q (w 0x2f9e02c8be5893a 0x2e3e36c8b8f0e0d 0x109416185eb14a1 0x9ec48385f710fe) (w 0x18ac31086350c7a 0x129c1d383a30742 0x1b0431f4621976a 0x91c310877d0dd2)) (q (w 0x119c42b877c848f 0x20441238bd5042a 0x91e0a58813171e 0x1d14337827b10a9) (w 0x18863a386d90e0e 0x19f4164857108f1 0x1b9a42bc56b0e62 0x215e42b866514ba))) (q (q (w 0x84c16083a11489 0x142448084a7094a 0x1ba433f827b05ce 0x1cd43b486b30efa) (w 0x297432f450990ae 0x204242bc69f0d3a 0x142642886210a12 0x2f9c12381730fe6)) (q (w 0x91e05380590296 0x15c439f8bd90e85 0x1c1c31782151116 0x18860538aaf0db2) (w 0x15c431b8bd90c75 0x1fce5da8abd0aea 0x17ec18385710ec9 0xd941f08337085e)))) (q (q (q (w 0xe2c1c684a905f2 0x3ec15643e1874e 0x4bc43340fb85a2 0x1fcc23085af01f6) (w 0x11040c582d10c42 0x91c02c814b0fda 0x4be2b5863c81f7 0x29c5c78bb5157a)) (q (w 0xd4443f86c88c43 0x4bc1d382150716 0x2dc23f9c4610b5e 0x1fcc31283a70a32) (w 0x188440884610b5e 0x62c55782d1171e 0x1d4a310c0a70296 0x3ec31047f38d82))) (q (q (w 0x151a07dc24700b2 0x26944f745478e42 0x151c2d789db09da 0x62c16887210882) (w 0x91c48f80fb0e92 0x13b4360875e89db 0x3ec38586dd0c66 0x229207dc0a70296)) (q (w 0x11dc2f644ed88d2 0xeec088447788f6 0x16ac1fa848f0456 0x19f223dc5190b5e) (w 0x11ec3ba45ab8ad6 0x81a310c469114a 0x18820c8c191031e 0x1b8a310c5ab0ad6))))))) (q (q (q (q (q (q (w 0x199423488a508f6 0x1f7223dc8010c42 0x84c1d186218742 0x129c252825507ca) (w 0x42c09482e305ca 0x1d9c358867d08d2 0x84c31046c18e62 0x129c252825507ca)) (q (w 0x4a417182e51202 0x1b5433284690216 0x1b0427486df0d42 0x1a14274869c84ab) (w 0xac4408825507cb 0x204c12ac0a708f6 0x3ec0b98be50fca 0x3ee02c814b048e))) (q (q (w 0xa443e180dd15e9 0xb9a23dc49d048f 0x85448386218b02 0x1b063a2862f0e8e) (w 0x219e3be8bcf0c79 0x291617385810949 0x218e3cf8863114d 0xac44318ad71135)) (q (w 0x84410a863f174a 0x29c55780dd148a 0x85431084a89137 0x29c44d8bd5074e) (w 0x1b0605386c110ce 0x1f42433c11b0029 0x229c3ac85c7036e 0x15943ae8567047a)))) (q (q (q (w 0x1c8431986930ebe 0x2cea2e3c0dd0d82 0x159413a8743047a 0x1d14317821505ce) (w 0x118c2fc46c1814e 0x129c254833706ca 0x18f41d3838d0716 0x17e639887670ebe)) (q (w 0x18ea431c0dd10c5 0x218c52282150aca 0xcba44dc0a7155e 0x1054188802d035a) (w 0x9c42f888890abe 0x16b414680dd1676 0x2abc431889b08c2 0x1d722f8c0a705a2))) (q (q (w 0x17c4431889b8aca 0x171c16886c10bf2 0x2f9c07d814b01d2 0x1643f68aaf0316) (w 0x25022e3c91f014e 0x8f440645f18296 0x171c2fcc7151466 0x3ec3f680dd17ce)) (q (w 0x19bc52e87468b8f 0x1b06428873b0e8a 0x275c2ce853308f1 0x1d7c3be867d0592) (w 0x243223cc8510e62 0x8f44318b3b0562 0x247e2b2867a901b 0x1dea522cba50592))))) (q (q (q (q (w 0x198a522ca450aca 0x1d843398a5d8592 0x11e44068a450eba 0x1a4a23cc85100f2) (w 0x2144360847910ae 0x1b0611e8a3288f3 0x1d14406c5650e86 0x2604253485781ba)) (q (w 0x1d7c33e8469114a 0x291606e86c09303 0x15944528ad10ee5 0x9c40df81b9123e) (w 0x11a448f4ad7851a 0x247e52280dd15ae 0x226e4c08a451136 0xa34115884504e1))) (q (q (w 0x29142b2869a9303 0x11e442b889b0d3a 0x2f9c05380590296 0x171c0b980fb0fda) (w 0x2f9c3f680dd0bf2 0x296c37a405981f6 0x2aaa07dc7610c66 0x15dc36844798232)) (q (w 0x11e423387ee8b8f 0x52c07d85f98b8e 0x1b8a07dc059014e 0x1894086821516ea) (w 0x171c2bb8b9b100e 0x3ec3f6c055014e 0x154583805900aa 0x15dc33240fb80b2)))) (q (q (q (w 0x2f2c2e3847908d2 0x3ec0b98b0700aa 0x3ee02c80550296 0x1be423b84e316b9) (w 0xb9c0cf82750b72 0x1bdc37686a3040a 0x1dcc5c5876a8b8f 0x107448348578e56)) (q (w 0x291637f87011137 0x226e34e889b0d3d 0x16402a80fb0f51 0x2b5e3d4805481f7) (w 0xec207dc0fb0fcd 0x1ef42ae83910f22 0x2a6416182c68723 0x162c48442c788ce))) (q (q (w 0x172c58480f9088e 0x1bf416387010aae 0x52c2b9856f0df2 0x1bb4351829100aa) (w 0x16405380fb0c4e 0x162e4d18666858f 0x1540a58acf1345 0xb143fa47918cce)) (q (w 0x2bd617282e70582 0xb1c0b987910d0d 0xbfc50242c780b2 0x1dc43bb87850c8a) (w 0x206c27183908c8b 0xe4631b86390fe2 0x1ac3c8cbd508f1 0x242c2618644960f)))))) (q (q (q (q (q (w 0x15bc3b8877b103e 0xae45ba87770ae6 0x29c3c8821505ca 0x111c18289088c8b) (w 0x207e2e585570692 0x11845aec5190b5d 0x15bc40f847916ee 0x2dc614882e50562)) (q (w 0xa8c2b981d70721 0x3e408c826f045e 0x19145b8821515aa 0x154053814b0316) (w 0xb1c07d829100b2 0x191642884788723 0x1caa1c8ca0f0721 0x138c5c581d71242))) (q (q (w 0x19dc33d80a5046a 0x215a052c25f0cea 0x42415081d7161e 0x1272052c2e3014a) (w 0x24ec34b43918722 0xba434f8bdd0ae6 0x15416383910296 0x21442cf42c780b2)) (q (w 0x18cc29581730a22 0xb941088a95042a 0xe460a587610572 0x15bc158881f0eb9) (w 0x18cc0c5821505ca 0x14aa40fc2910296 0xb941088a950a8e 0x207c0b98673056e)))) (q (q (q (w 0x154053814b0722 0x16416386f501f6 0x151e12587f48723 0x19cc084829f05c6) (w 0x84c10a863302e6 0x52c07482b905ca 0x426355875704be 0x15bc15883490eb9)) (q (w 0x18cc0c5821505ca 0x292355c7210296 0x84410985730ade 0x5cc33982b705ca) (w 0xe4408487610d56 0x15ec02a80a70296 0xb1c37a80fb0522 0x296163869300b2))) (q (q (w 0x42608881c50f79 0xb1e05280590ff9 0xea425284630fb9 0x18fc20e81f50756) (w 0x1cd43b486b30efa 0xb9415c82b3056a 0xe463c88b07042a 0xe440b98ac908f1)) (q (w 0x6b458143918296 0x18f45ba86c88d57 0xb9415885af0ad2 0x25b23abc47908c2) (w 0x19f23abc757042a 0x11e423487918ad2 0xb1c1c8875702e6 0x16402a80a70296))))) (q (q (q (q (w 0xb1e05287f7014a 0xe4631383a70f11 0xa042dc84770949 0x1d023dec90105c6) (w 0x2943ff47dd8222 0x172c58140a5858e 0x2edc1028a050336 0x1e045ba81cf0eb6)) (q (w 0xb1e390829100d6 0xb1a40fc72115b1 0x6e429442c7842a 0x2814485870e90af) (w 0x1c445db8573102a 0x8bc15181cf03ae 0xa8e08c8705178e 0x1272485c46908f1))) (q (q (w 0x3ec02a80a70546 0x3ee02c80a50dd6 0x3ec151c5690e29 0x1a24052805900aa) (w 0xf4438040a5814a 0x3a455e846707c2 0x2a1413840fb8af6 0x3ec36880dd0522)) (q (w 0x1bc410a83fd0882 0x1e7437d40fb8936 0xd341a88461082a 0xe2c25386fd062e) (w 0xe4420b8565071a 0x1b4406e85f10e02 0xe9c07d86ff0ad6 0x2abc0a586f10c4e)))) (q (q (q (w 0xae411840fb8936 0xe4624d8b948463 0x16c01985bb0b79 0x24410284a706de) (w 0x185c0ea81d10126 0xce10a83a70406 0xcc048c12f0c49 0xce24d8aaf0722)) (q (w 0x4be0cd827504e1 0x74610a82050f06 0x75624d8aaf0c5e 0x4be102812f05cd) (w 0x1fc21b7c2b91541 0x18e21c8c5111032 0x2a2c1c583db06a2 0xe444f7852b073e))) (q (w 0x4bc108836f0c7e 0x15942b3863b0c6e 0x3740ea81d10c7a 0x3a407d8be30066) (w 0x29c24d8aaf0296 0x2940c5812700b2 0x1f7 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(13,138851822372197875297267853259836976611362),(25,2765585077696207087898784359933445701965676568),(31,954875284208885897),(32,117660227911766),(38,96768768655499),(41,111612913737874),(42,117660630597718),(44,8265006138966349717657),(50,130302598029450),(55,76473265994266265376759953),(58,122406174417886809864421391),(68,113261375783055),(69,1062978719843991756),(72,136351656837136),(82,8265105220906930938009),(83,1425454),(95,3394471143134332133395),(99,2821360086873188972269492007695914293125054600),(102,1012654900665982928595003260938),(103,963870386016215063),(105,819738700904062999),(106,67706708771828323725033504),(115,1139547611231649980),(125,4543735172787273454947763462086687),(132,16980467920),(134,9335174031210683621558),(135,10469466139),(136,139103993200816),(138,544988887400448073),(144,12483526811),(145,98410317701146),(151,55313890563351764820819982),(154,2398346977999168208922),(179,9298167922281287983191),(193,123708011577497),(200,3154403342),(202,194620672491619),(204,1819509228529090594),(206,116010960470195),(208,1324114369164197927),(209,1324114369164140550),(211,96768768458887),(232,55313890563351214058250254),(233,963817603619627037),(234,532369530783632670835889004576),(236,10994736881380184383498),(250,9135466937891829281239810894720436752733215793166),(255,274745968703152142),(256,963823652343128097),(263,8633913992245169733770),(272,869298093920878737),(280,20771621605571396558028200566245818394),(281,1139541012081344706),(282,1121523314298642585),(284,36272091640008663909163026),(290,106115489988761),(291,136903627563161),(296,16242098231),(298,344406965935594232622599843774105018556448),(301,20771621605574722358532351492748804162),(306,963856087936147489),(318,1116998270905163831),(322,41209962545108594285014153434009100320),(337,136352327458880),(349,16712040593),(350,936845490254913676),(355,23112771387999517765210004154190020158800510836753),(372,16980582430),(387,14794739153262386675778),(388,1135035764461805769),(397,8634112102244490534926),(398,12027736550504451858438),(399,1040450824827379878),(402,133606435250206),(403,8560117965864955469854),(404,8194393091590325737128096038125597),(406,963883583378350214),(407,1035941177416278150),(408,569515289851756770775348134022),(409,1035945575865442438),(410,1139547611231740088),(412,106114684526745),(414,100617059246230),(418,136903225057464),(419,9187491977930661314694),(420,76473745663655377353769117),(426,12175328513094859710474),(427,626472924476768444518866698393),(429,1053967119858139311),(430,128656686547147),(431,113263389532298),(432,128656686538890),(433,139102583791798),(435,128107333386434),(439,8965680623106939904031),(440,2535600812171767983805587358212125),(441,1121502422369714342),(444,13624279181),(451,1040432681274515591),(459,1094478076094898330),(471,954878033860771985),(472,116562259992770),(473,1058448728514674830),(478,76472860116364744849621145),(479,1013426478418247825),(488,139104933011672),(491,117661972979858),(492,133055135768722),(495,76171477315286115515269330),(498,9150404751430273728542),(516,14564352151),(525,9298275974033433092128),(536,1013429227600052418),(538,9335146994218279608473),(541,626471715551038917278556504230),(546,1013429226861772953),(549,1121520016837673154),(551,9335174016365195968696),(552,1121508470421913753),(570,123315045737123898500644930),(571,123314123386407213708361757),(572,3579082729298086592543),(573,1121519466343489689),(574,995398333932773533),(584,138553499295900),(585,133605831188693),(586,138553297805468),(593,963870386016665623),(606,9298280537013198717104),(607,1040450275071565960),(608,194621209362531),(610,1044958822836748473),(611,16242229475),(612,16242262243),(615,963872585577275478),(617,8523269561548874842287),(628,544971293066715168),(630,481938491744444445),(640,1139544311555875029),(642,436884901674221593),(644,41875712459465959974665043079520968736),(646,129207784546474),(650,32947139744644019104612386),(651,1121529363827581111),(668,136904768684240),(675,297135834677153678528423936024),(678,9298023757610289201184),(681,13724918087124272185396),(682,13724936103172250435636),(700,14905509706191610757174),(702,127557309046929),(705,4612231004565807792185),(709,460560846300209162098307235871),(715,16711876725),(722,136355885326525),(725,136349911277596),(728,14351864145614343323654),(729,614085967227473240032035651616),(730,995414828620726448),(731,73448811145482246726049823),(732,1842027226665943074),(735,3350797),(736,1769969632628015138),(737,16644980823),(738,307039355139028688265558638620),(739,186340911778260277233937924130048996884351084073820174),(740,19940732384038548716911702532657004598),(741,1139547611231617208),(742,94012204007450),(744,3350823),(745,3186987),(746,3350827),(747,3350833),(748,34458075451054643992690706),(749,544988887064510493),(750,69823804974949733793915014),(751,1094477526137757831),(752,3350845),(753,15705358563),(754,282280555275775397087943393298),(755,3187043),(756,3187015),(757,14942313105852063088706),(758,15052993570294320398402),(759,3318091),(762,1139544860908855483),(763,436884902009831455),(764,76169189644225522293800991),(766,124804368777350),(767,80273610948638),(769,127008761372873),(771,1135043453593067613),(772,1035908187906162790),(774,15637864598),(776,1089951383434608754),(777,1116972981198831736),(778,657604719695413264),(779,436897547668414481),(780,1053945679448522926),(784,544984487541735456),(790,129758144512205),(802,623989485401551125776892690463),(817,563016481593065532),(853,1089998115900424375),(858,16711811265),(859,1008927826257715356),(862,1139516821147631786),(863,9187573052624927842498),(864,1094477526070403222),(865,73449401725068866288173190),(866,8560118009300832690321),(867,133055471313042),(868,1139547061072363626),(870,534854176828931903333271257224),(871,136904701575321),(939,42041865760835721070189446368107692063),(959,121510599205058),(960,216198623455862801),(961,292764765259038737),(962,1094503917638443206),(963,977399330331181209),(964,436897547735801887),(965,100617260687510),(966,12282380438),(967,8965991418767879520390),(968,136349911539740),(969,15839617219),(970,100615380738099),(971,119311240405195),(972,828762948495417479),(973,114905475383328),(975,1094478076094898346),(976,828762948696744083),(977,15436791929),(978,16644882646),(979,1139527267917562050),(980,16644489303),(981,16644751542),(982,15436529785),(983,16644882614),(984,481917598943272974),(985,123154966519841),(986,8965991420966902775942),(987,37781330205429361757511722),(988,8560325194677115814022),(989,562985691509096480),(990,1349331213576545571999998492754861109274738717),(991,136905037242544),(992,75263971064079190686351406),(993,1121523864993988761),(994,1139547611231568050),(995,139103993348298),(996,106115221545120),(997,136905573990601),(998,963850593868234838),(999,12953518240),(1000,873801142584434822),(1001,1134987379708313724),(1002,864771402066083904),(1003,1008886590141939808),(1004,837749804301860922),(1005,9298028310144627245212),(1006,9334989363281035870286),(1007,1139534415615557826),(1008,138555109851260),(1009,113261912465486),(1010,136353267761230),(1011,117660630564928),(1012,14362787870),(1013,819735405792378934),(1014,42041886216585645863011267223457636383),(1015,138550679928919),(1016,1139541007517171728),(1017,614082940190030743904358498321),(1018,297135834677153679078179749912),(1019,136354475982944),(1020,14315123807345938333762),(1021,136351924805690),(1022,136353804664890),(1023,16644751390),(1024,16644489246),(1025,136903694680231),(1026,103366643826827),(1027,15436529751),(1028,1058448728581857446),(1029,1062978718233223343),(1030,62266579616679824385318990),(1031,136355683762240),(1032,136352328237120),(1033,136354475720800),(1034,133055269830720),(1035,106115490054319),(1036,486447588930183215),(1037,136905574113464),(1038,116562259886225),(1039,9335174020759819526240),(1040,1139547611231748312),(1041,15637856286),(1042,1121524414682021974),(1043,139101979672721),(1044,15503769766),(1045,15503769775),(1046,136905574113463),(1047,16711876785),(1048,1121520015226888345),(1049,1044962120432017583),(1050,1040432130981970062),(1051,1134992872366907451),(1052,8929061886975671803965),(1053,15503745190),(1054,74957828291419568188260376),(1055,127008761258150),(1056,927821796849270862),(1057,1008892084880662555),(1058,13960085671),(1059,106115154436238),(1060,16242098279),(1061,842274297670213779),(1062,14564270256),(1063,73450951463264434129584322),(1064,138553498763357),(1065,12282175623),(1066,562985691307573277),(1067,15839592615),(1068,563008781253206045),(1069,6494024117452704669832),(1070,138554170474672),(1071,97309933518862),(1072,563009333223710749),(1073,601703845792317145379806502926),(1074,8633918497494601515146),(1075,7158178960051690094726),(1076,97311141625888),(1077,103908211359776),(1078,97311141593120),(1079,5132066188548347657449391346884694),(1080,1135013221453201564),(1081,9150422825756194070571),(1082,463901001343385614),(1083,130300517253180),(1084,129207784136843),(1085,133606165790750),(1086,129207784038539),(1087,544971292731113504),(1088,139103993348266),(1089,292766415130460189),(1090,139104597401820),(1091,864757652734271518),(1092,136355885498585),(1093,463901001410535438),(1094,113812004266123),(1095,12953551031),(1096,828762948562706567),(1097,103908211294240),(1098,1933520),(1099,123709286916290),(1100,73753441168057331587858579),(1101,9298275959189354577950),(1102,1135044011537137865),(1103,355820107844632593),(1104,9335147005764091478195),(1105,12953551008),(1106,481935742965375005),(1107,1094477526070509718),(1108,1094477526070542490),(1109,9187518981384738406460),(1110,1139539912905294018),(1111,1139547611231781084),(1112,977398780709625990),(1113,136905573982409),(1114,16712106200),(1115,873798944970449034),(1116,1094498968359362743),(1117,562985691509047322),(1118,127007620407462),(1119,1099011915513651410),(1120,270248416054075421),(1121,9150422813659485626426),(1122,138554371817693),(1123,139104932602040),(1124,136904701509808),(1125,869298094524833945),(1126,50582501416991),(1127,1135035764528881872),(1128,58830449401898),(1129,138554170278092),(1130,4612231007312976248864),(1131,1099011914909311159),(1132,9335174011416051368022),(1133,9298275959189422137376),(1134,837771247530205330),(1135,15503999174),(1136,133606435250374),(1137,68727262249057),(1138,436892599530430478),(1139,436892599530545169),(1140,15570698321),(1141,9039999095634050605222),(1142,436897547735523353),(1143,136905506873557),(1144,53332219789341),(1145,14362984545),(1146,8966176068551893532811),(1147,136905037242576),(1148,846779546028187787),(1149,15503999142),(1150,15503999159),(1151,133606435250359),(1152,544988886527975456),(1153,544988887400054809),(1154,101167352037427),(1155,68725987016736),(1156,1099011914909532372),(1157,3579060195904975003677),(1158,101709188136992),(1159,100616455266454),(1160,12953264273),(1161,1121530463137759433),(1162,16711811217),(1163,58830046773327),(1164,869297544769020057),(1165,1094477526070378631),(1166,1139516820946133145),(1167,42041196547807638394776907304739135519),(1168,73450914556265487358607560),(1169,15638118430),(1170,114905475416096),(1171,1121523865061171383),(1172,106114684551321),(1173,436899747295928345),(1174,562985691509047327),(1175,139103993200785),(1176,136904768421977),(1177,109413756493959),(1178,119303521927200),(1179,1117015867252736089),(1180,50583038287903),(1181,616563959642325039907743424544),(1182,100617193570454),(1183,1121502422705299616),(1184,68725986951200),(1185,32438948806687),(1186,133605830336563),(1187,950360688727310483),(1188,136904701657304),(1189,127008761127095),(1190,136904701657271),(1191,70126220951341723301773506),(1192,1040455772629418119),(1193,32989308600351),(1194,136905574113496),(1195,1121496923670519958),(1196,15034138703),(1197,9298276039463033012434),(1198,129756130836625),(1199,436899747295649817),(1200,121509995192496),(1201,16712040656),(1202,360331405596811281),(1203,139103993274569),(1204,50582501416989),(1205,544988885588344857),(1206,136349106233360),(1207,76171292618135405923106970),(1208,1139544312227045589),(1209,297140974715023048830643175458),(1210,851278747542053002),(1211,9298086833846011830353),(1212,53331817357341),(1213,16711549009),(1214,292764215570333721),(1215,101167352135815),(1216,936849338075889809),(1217,116560246309013),(1218,9335115465721481019580),(1219,6936818042713121456274),(1220,76473118388795076183982224),(1221,562985691509030944),(1222,1393961288191071217219777170139928023334666272),(1223,58829375660058),(1224,481930245407465503),(1225,1008923976020402319),(1226,133605831123122),(1227,8597223194669492920498),(1228,1135035764528775309),(1229,66497229585940075653529739),(1230,15089999657227778498594),(1231,1121529913381945557),(1232,563008782595252253),(1233,3579082729296274645021),(1234,136904768684209),(1235,1121529913046393045),(1236,128654538793103),(1237,136904701509825),(1238,8965919329282165276698),(1239,1058449279075721355),(1240,9298280538115193675984),(1241,2810185207795359221198911067152149301948571665),(1242,1135035764461740233),(1243,101167352135857),(1244,1121529913382019285),(1245,936845487905669180),(1246,1135035757279961163),(1247,563013731270271005),(1248,1139544860908806301),(1249,9335151500556753109024),(1250,106115154313369),(1251,134704335896755),(1252,269902968788159846498022473789),(1253,58829241442374),(1254,10402545738),(1255,1121515067424571552),(1256,1044962121035997319),(1257,15839584449),(1258,139104932790485),(1259,68724979916829),(1260,66498742345056558871937164),(1261,1139532215182966941),(1262,9335115460773275992221),(1263,1094477525197996179),(1264,16980582593),(1265,127005875183766),(1266,98410317701151),(1267,106115489857681),(1268,8929233021562488823895),(1269,1094477526137757862),(1270,15839338695),(1271,15839338672),(1272,65289816507427531120648328),(1273,58829241442318),(1274,56524071293059637711331342),(1275,9187537022178238865602),(1276,1035911484024561697),(1277,977399328988913830),(1278,53331280240666),(1279,1121480426365091872),(1280,1121515618656944322),(1281,70126220951343373106135234),(1282,1121515617918664857),(1283,9298280542513240187096),(1284,1139544861915709645),(1285,139104932946136),(1286,9335119983615564906690),(1287,16711803025),(1288,842273746773524627),(1289,136904701247569),(1290,136904768684215),(1291,136904701575351),(1292,7969822190145161576593),(1293,8560284662281073656002),(1294,9335110974767915237570),(1295,136904768684225),(1296,9335174021314072223938),(1297,977398780709626007),(1298,106115490054193),(1299,138554908754137),(1300,1044962122311344343),(1301,9298280542513307263160),(1302,75264192388991924780367901),(1303,963855542610223238),(1304,116009685147786),(1305,100617260572822),(1306,9297978721614015414304),(1307,94011465785358),(1308,1116992773347090489),(1309,53331682918429),(1310,1058448728716075162),(1311,563016480384614425),(1312,1094503917571096746),(1313,355810761995796511),(1314,76171477058505060787896352),(1315,7158165463547868733606),(1316,563000535318700064),(1317,1013431425616593053),(1318,1639378441399312428),(1319,292766414929133593),(1320,122105197422654854925770786),(1321,544971292261220377),(1322,1121524412534538294),(1323,133605831155925),(1324,792729752825897095),(1325,4611978784841914384401),(1326,4612231017210392879133),(1327,15034073175),(1328,15503851696),(1329,15503851569),(1330,136904701509807),(1331,96218408689806),(1332,127558852821167),(1333,121510598287392),(1334,123158188392481),(1335,1058470171071824010),(1336,1094478076094660755),(1337,8117414157133615882380),(1338,8597119583838905966732),(1339,127005405601962),(1340,14832763085),(1341,544755278406032920444406988938),(1342,136904701427878),(1343,58830046748698),(1344,702614870398582801),(1345,486447590205251631),(1347,124801751007274),(1348,481939041164943407),(1349,8265082710607321956496),(1350,292766964819165209),(1351,58639839069350577686372486),(1352,8966135548799832473746),(1353,1040432681274695830),(1354,67707557569739948162424879),(1355,8670987639222433071242),(1356,292766964282294289),(1357,76473745663671871638831260),(1358,9335151502765642449052),(1359,1044962121573064870),(1361,13960159408),(1362,91812442529834),(1363,101167351095335),(1364,136904701657254),(1365,436899747228549146),(1366,136905574211810),(1367,113259361722383),(1368,15503999151),(1369,968374537145409671),(1370,927827290380263451),(1371,136905574121649),(1372,927847080649941007),(1373,1135043461848514738),(1374,436899746691678225),(1375,8523413693231168536710),(1376,1094503917571063974),(1377,8486466149785069477952),(1378,1094503917638443174),(1379,12416573610),(1380,138548934877277),(1381,9150287705671201398812),(1382,1044958822836748464),(1383,1008908581582118970),(1384,139103993397424),(1385,1053944579198673062),(1387,1117010368218480822),(1389,8670987641421523443850),(1390,129205167136943),(1391,136902151110816),(1392,1135009922851143855),(1393,123709286932626),(1394,11745239175),(1395,96768768532615),(1396,873799495061995695),(1397,616567286513024107425794564183),(1398,1094503917571219657),(1399,117660160565278),(1400,1053944579668443311),(1401,15436029982),(1402,2434136760093094560217810658893848),(1403,127558852591801),(1404,8265100726655300206736),(1405,15839207600),(1406,1139516821147680944),(1407,129757943038137),(1408,139101174456504),(1409,1089973376754573478),(1410,1089973376754573487),(1412,1139547611231748280),(1413,7896161342680993431751),(1414,101167351849095),(1416,76472675504782428916056208),(1417,129200267509790),(1418,15771574302),(1419,15637799054),(1420,138555177124016),(1421,128658095595687),(1422,53332219781149),(1423,129758144315435),(1424,562982392370028573),(1425,436884902009765917),(1426,1008925627905581208),(1427,16711811248),(1428,1094498966211616915),(1429,1099011914909589718),(1430,1094503917571121322),(1431,123707474706593),(1432,85772310077578),(1433,100617126535307),(1434,76171514204269011489194167),(1435,16711876761),(1436,846779546229465235),(1437,968375087236792473),(1438,1058473471016042667),(1439,9298276039463032807607),(1440,128658095661223),(1441,76171477315285562806436023),(1442,1094477526137757873),(1443,85772309971079),(1444,102816283967549),(1445,8634121186418619629703),(1446,136904701575352),(1447,9298262511619103187123),(1448,12282355882),(1449,68727262158908),(1450,968375087236792467),(1451,1040432681274720431),(1452,127005942538390),(1453,8523413693231168675974),(1454,139103993299132),(1455,1135044011537268920),(1456,136904701567127),(1457,133055269249110),(1458,1008919573410086987),(1459,481935742965604383),(1460,56221544654215406439940154),(1461,133056342933559),(1462,66498447197151379519078544),(1463,101716704370720),(1465,1008885483583037465),(1466,3947868970543292342289),(1468,127557241798801),(1469,13087752347),(1470,355825057190502431),(1471,94019451748399),(1472,292766964819157017),(1473,136904701575361),(1474,355810761995763743),(1475,138555110088899),(1476,1099011913835569335),(1477,75264598429068667330437265),(1478,127007083331729),(1480,544971292999589920),(1481,837770698042949747),(1483,1002768005516987078039959044162),(1484,64684431138816591129526358),(1485,16241836119),(1486,616549754763944568014940405789),(1487,1058442681200525451),(1488,1135044008315723960),(1489,70729798237268071574225031),(1491,4612231004564197179424),(1492,797205857883873312),(1493,5111783769271665679727977669328926),(1494,1121530462734844057),(1495,136904701657263),(1496,1121529913650503855),(1497,129757473013905),(1500,9298167905234562187296),(1501,133051376656412),(1502,16711876792),(1503,126458199982166),(1504,13892968583),(1505,1094498968627724434),(1506,2312442309725920209139147519655954),(1508,136904701313141),(1509,123157516910679),(1510,13960290480),(1512,16711688273),(1513,75264598433592608460005542),(1514,1134986277444886544),(1515,5111781311828849948086294111469702),(1516,1139547611231740120),(1517,134702188167317),(1518,138544975421470),(1519,85772310036623),(1520,569517707998579937309006938246),(1521,16711868569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4340c5c5710eb9 0x1d6c36e819f0eb2 0x3744ab410d8ec2 0x4ba086c19b021a) (w 0x1d7c43f86dd01ba 0x2dd41028a5b021a 0x3ec37a8633042a 0x164053814b155e)) (q (w 0x171a07dc0a50936 0xb9c17281ed04a6 0x15d437c410d8406 0x43410888c9033f) (w 0x1c02086c4a7073e 0xa441088b9d0222 0x15ec08686d115ea 0xe7c37b86a301d2))) (q (q (w 0x94c2dc410d894e 0x80c17382e503da 0x17b438081110422 0x43437f842506e2) (w 0x1bec1cf83a10746 0x2b3c45284a7094a 0x1bdc378866700f2 0xa82086c6a30dda)) (q (w 0xadc0fec2e503fa 0x126c03c8ab50cde 0xdb429a8bc486e3 0x129c25283dd0152) (w 0x11a44bc812b053e 0x1cf455a866f056e 0x19fa1b6c49b07fa 0x19dc33d823117b2)))) (q (q (q (w 0x19ac33285750ae2 0x1b7c2ec42318af6 0x84c127853504c2 0xb8c14f81290152) (w 0xadc234897905ca 0x135419742318462 0x40420a803d006a 0x1f0c2c88bdb138e)) (q (w 0x3741488b3b04e2 0x126c22081190462 0x16ac3324231814e 0xe7c08886e2849f) (w 0x129c452821104c2 0x11a417282e3053e 0x464284824f056e 0x12941a78b968723))) (q (q (w 0x17aa1edc901119a 0xf6c23283e188c6 0x2e4452843db9202 0x19d4330867d07b6) (w 0x8bc59d44d58cd6 0xb8c284c29f04ea 0x4bc26a82b70a6b 0x4641b6839101ba)) (q (w 0x52c08683710462 0x29424d8059014e 0x1b72118c0fb02e6 0xb8c13a82611676) (w 0x210c15b829f045e 0x5cc11886f50ce6 0x29402c814b01f6 0x15c45ec869a81f7))))) (q (q (q (q (w 0x8c610a888b0d2e 0x110411882470d09 0x29c10a898b0d3e 0x3740e842318d0e) (w 0x8c434e887f0d0a 0x52c30f8aaf042a 0x16407d80a70936 0xba45d54231814a)) (q (w 0x986123865f08d2 0xadc130853507c9 0x8c40b9865f021e 0x52c07d86930d0e) (w 0x1c3a07dc0a500b2 0x15ec2b3880f11c2 0x118c18385fb085e 0x1c3430b84a7066e))) (q (q (w 0xe9c4b283170e06 0xe2c1a783510e22 0x52c0748629074e 0x1c1c344870b07fa) (w 0x173452042318936 0x203c2f2870f0152 0x10bc2bd85650ace 0xe8c1ee83070bf6)) (q (w 0x1c0c38684a7094a 0xd341a784690232 0x25e445288cd0e22 0x8c40b9866908d2) (w 0x1bac34487071572 0xff424d80fb0e16 0x52c02c80a7014a 0x20142fe405981d2)))) (q (q (q (w 0x29611e85df1786 0x98c054c6df0fe9 0xb940c781ed04a6 0x57c10282030f06) (w 0x3a403582150af6 0x63e2bb862481f7 0x3ee05380fb0c62 0x854118c15f05c9)) (q (w 0x1294412893084c3 0x21bc3aa433788ce 0x1c7c3a68235066e 0xac4052884915d6) (w 0xa44425815f04c2 0x18ec0d689ea846b 0x18c42b9856f0c6e 0x29c07d8291046a))) (q (q (w 0x236c142841a81f7 0x2942e1423582be 0xb4417382751096 0x8543d5815f046a) (w 0x212c0524235814e 0xb443a882e704ea 0x8d43a989b30aca 0x29c3d5815f042a)) (q (w 0xa164b68630846b 0x1e0a07dc0fb046a 0x1064252423582be 0xea41d584770bd6) (w 0xb140fa85b90332 0xb0654c82c103eb 0x1b7c3508af50cc9 0x3a410a857702be)))))) (q (q (q (q (q (w 0x63c2bd80fb014e 0xb2446c8754831f 0x8543c182e504ea 0x29c0c786310ce2) (w 0xb020c7c0fb02be 0x2abc317866f042a 0x1ce438c86a70e7a 0x7d433e42c182be)) (q (w 0x2a6439887670d62 0x57c11a827b04ee 0x57c3f9806b042a 0x18f42ed861c83eb) (w 0x63c2d981f50c62 0x3ec0af80a70582 0x19ec3b28af4831f 0xac4052856f0d5e))) (q (q (w 0x85412f80e904c2 0x212c2bd815f014e 0x11a44ff41f58522 0x7d60af81f50ce2) (w 0x10743b386b115e9 0x3a43c88469094a 0x57c053821504be 0x17ac1948782846b)) (q (w 0x129c21484250752 0x1d4c3388469094a 0x8d438e874b0d52 0x57c053821503ea) (w 0x11a44d1863083eb 0x63c0af81f50c3a 0xdac4e440fb81f6 0x13620c7c5990b3a)))) (q (q (q (w 0x2a6a0fac30505fe 0x3ea11ac5cb088e 0x12743d582c1941e 0x177c2fe8bc2858b) (w 0x46c1468329847a 0x212c5eb4337823a 0x2621a7c28d10a6 0x2e621b5c3b50076)) (q (w 0x2d8c3a94371823a 0xcdc20dc5c30833 0x10641a785c2866f 0x2621a7c337069e) (w 0x109602e807d076a 0x8ec21285c30f99 0xaac01d8853047a 0xcde19b834f05a2))) (q (q (w 0x47c03e804506d5 0x245a3434f9096 0x164146834e86d7 0x3ec16282c1066e) (w 0xfcc4c1434f80b2 0x36c4bf810301fa 0x23d45a043f3806a 0x109611e89eb1786)) (q (w 0xca430985650c21 0xca4212841a8653 0xa3419b884b07e6 0x3ec02c82c1069e) (w 0x11d207dc49d058a 0x256407d42c1933a 0x24005812481f7 0x1540af85f8858b))))) (q (q (q (q (w 0xcde507849c8653 0xca21a7c3f51169 0x283c3f6432981f6 0xca619480fb093a) (w 0x16421f9c0610281 0xb5c0a244258aba 0x10be02583308853 0x2c0a228c29108a1)) (q (w 0x6e44a6826d0a76 0x10ba2d5c81b1192 0xb145bd812500a6 0x16ce05c87a0885f) (w 0xc3c1d685ab0661 0x14c1628b7b08a2 0xa442d981250096 0x11e22d5c32901f6))) (q (q (w 0x1f4c3ec85bb88ce 0x57c00680110026 0xe041c184288b7b 0x16f422883ad112a) (w 0x3ec02a80590b56 0x2dd21d6c49d0652 0x18543ec872b042a 0x440098301152e)) (q (w 0x113a214c305001a 0x2c0a227c291140a 0x11462c985cb037e 0x2c0c0d6879b0661) (w 0xb14228841706ae 0x494025805100a6 0x2c22198c2910b66 0x9bc1388249037e)))) (q (q (q (w 0x5402f814101ea 0x122c148845110a6 0x9c40de80fc81eb 0x3d607a80c101ae) (w 0x10a4227830f0662 0x29c507829102be 0x3ec02c83ad093a 0x6f413841418652)) (q (w 0x3d614880f48663 0x1914564815f0b15 0x85457a43ad82be 0x1a8c37b86270cce) (w 0x8d45dd442982be 0x8d614882b1056e 0x8d4130890b0c39 0x57c05380e90852))) (q (q (w 0x1274507825f0af6 0x1540a08329075a 0x16ec3be414181f6 0x57c11aca450ad2) (w 0xca6439877484c3 0x6b401d831f097d 0x16bc2ad851f062a 0x170c11882b10b5a)) (q (w 0x29c13087570f4a 0x57c23c84610e66 0x2de427387a48463 0x9843ab82310422) (w 0x1ff42b4815f014e 0x3ec0a08ad700aa 0xa643e140fb893a 0x1b3c39f414189c6))))))) (q (q (q (q (q (q (w 0x98c5c242318aea 0x98e0af826185ce 0xc7e4a483051715 0x96c1ee89170a29) (w 0x129c1d083a30bda 0x129a12dc467094a 0x2f8c07d43ad92f6 0x96e2b8825a8853)) (q (w 0x1cc40af82c3133a 0x84c3a286b10ece 0x9dc2dc825a8587 0x1cc40af82c305c6) (w 0x84c3a286b10ece 0x147c21a831484b7 0x15c45c6806f0ef2 0x9de37387330f5e))) (q (q (w 0x1df431e825505a2 0x98c108825b042a 0x3ec24d874502be 0xb0e21486e7014e) (w 0x1662228c15f025d 0x14ac2f6851107c6 0x12941cf83a10746 0xf8e233899d094e)) (q (w 0x1dba25fc27516b1 0xa343bc8b590ada 0xb0c06e8a33047a 0x229a161c42901f6) (w 0x1d0a28ac79f16fe 0xa3450c45ab8aca 0x37424d880c8b67 0x16f624d856b0db2)))) (q (q (q (w 0x1be5c6823300dd 0x7b426084fb0dc5 0x17142f3892f03ee 0x119c31287f90dd2) (w 0xe9c1d0846908c6 0x16043c484a5073e 0xa0414d85670aca 0x9ec36a86a10dbe)) (q (w 0x9ee0af890105ce 0xf8a27dc56b0585 0x237a1f1c21102be 0x1bc18285c785fe) (w 0x1eb42b286e5086a 0x57c1f186e904aa 0x1b7c10882b10af6 0x13ec31286d50d42))) (q (q (w 0x3ec2de827b042a 0x13a212ac0a70586 0xe841f0427b82be 0x24042c08789094a) (w 0xa061408a5102be 0x1b5417286df0bee 0x95413d815f0d42 0x29c07d82c30b7a)) (q (w 0x15944f1876c84ab 0x37415888630ace 0xb8a274c0a700f2 0x1abc39687650502) (w 0x1e443184510aca 0x57c27480a701ba 0x374360877a8503 0x13ec168891e89f7))))) (q (q (q (q (w 0x57c46a82810aca 0xb0c2de825509d2 0x8c436c425581f6 0x8c624d87450882) (w 0xa0637c831f0df9 0xcc3be821104ed 0xe4415b82b904c6 0xac421486ff0dce)) (q (w 0x8c424d815f01d2 0xce05380fb04aa 0x4d213bc2810c4d 0x84410a82770232) (w 0x29c13185750ae2 0x92c054413582be 0x464109829f05c6 0x2a635086d105ca))) (q (q (w 0x1dd209ac4410269 0x73c4398315165a 0xa845c6877d086a 0x1de431e83910232) (w 0x1bfc39987af04b6 0x15c41088215026a 0x3a401980a904c6 0x954118849b02be)) (q (w 0x2252019c0a701f6 0x16cc3c3851f0776 0x1ccc06e82b90efa 0xa7c125883c8153) (w 0x85431e80a905c6 0x46403c812f0426 0x37412386ff0e8a 0x164074803304be)))) (q (q (q (w 0x3ec24d815f014e 0x126c3f1403384aa 0x4d62b586d08153 0x1a8436a83db0331) (w 0xad4159856b0dbe 0x2a60af80a9026a 0x2942118c27b0db1 0xa7c17183db0496)) (q (w 0x1b5436882e50232 0x8c42b586df0d42 0x2a624d815f0152 0x29a118c43500dd) (w 0x37422840a98152 0x92e24d86f100f2 0x1c0421a86ef00dd 0x159437c86fd07c6))) (q (q (w 0x84410a86270ace 0x1bdc378810d0496 0x126c0af86a30dda 0x1be15880a70152) (w 0xb9c2b384bf0e7d 0x92e0af80dd0936 0x159439f82310e85 0x75412582110ace)) (q (w 0x57c38d836d0e8e 0x29c15880dd0936 0xf6c52841d58572 0x1acc3b487350497) (w 0x57c125425b82be 0x1d9411887628497 0xe3a118c7230c6a 0x92a131c2f705f2)))))) (q (q (q (q (q (w 0x96c11882630322 0x159410884d50ace 0x75403c81d1025e 0x1bc15b82b30572) (w 0x3742bd815f0562 0x3ec12a80330152 0x1bbc18a406f814e 0x1bf45c68435104e)) (q (w 0x189c2b385650df2 0xb943808211042a 0x126c0af810d11aa 0x14242fb410d814e) (w 0x2a4037810d0232 0xce07d82550066 0xe1c11e88050fad 0x15cc2b787590eba))) (q (q (w 0x2f2c3a4406f9096 0x1ba07dc0330153 0x1d7c15880fb0522 0x18ca037c0330e92) (w 0x12740538a99141e 0x1be019806f0ebe 0x1bc3d983370ebd 0xcc3a485690066)) (q (w 0x20144bf801480df 0x84454a88c8821b 0x1fdc2b9875905ca 0x10ba097c7490572) (w 0x2c0c07a8a73035a 0x122c2d7837d0706 0xa441a4844f061e 0x4bc3b087f70e42)))) (q (q (q (w 0x1bc37a80a700b2 0x166a07ac0fb0066 0x35c5e1419184ae 0x130c4a641d184de) (w 0x1ecc50787f683ab 0x1d2207ac03301ea 0x1bd2118c0330aee 0x207c319424b858e)) (q (w 0x1d843fb80a70496 0x54411886dd025e 0x1bd405380f50ce6 0xd5a07ac03300de) (w 0x75416b85cb03ca 0x15bc14887590eba 0x1bc3a487f70ae6 0x1be07d80f50066))) (q (q (w 0x84410a8b8b0c65 0x2a9c10340f58e42 0x1bc24e40fb853a 0x4be2618b5a80df) (w 0x1d642b581410ebd 0x126c39d80791116 0xcc36e80a700de 0x1d6407a875c8463)) (q (w 0x15ac2ba85710ebe 0x92e1dd878681eb 0x1b7405380f50461 0x66c48740f58066) (w 0x126c39d8079040a 0x1bc07a80dd014e 0x92c4c042318066 0x18cc125c0dd0b66))))) (q (q (q (q (w 0x16407a8231042a 0xcc0378721014e 0x1be2b387588067 0x1a6a07ac0330fd1) (w 0x1a342b7810d047a 0x1ffc148884b0d22 0x8c611e8618821b 0x3d434380330219)) (q (w 0x50434b410d8066 0x50640086850aea 0x9562ba85711625 0x1a6a08ac3a30229) (w 0x91c34e85650a2a 0x40a12bc0dd0d0e 0x159434e425b8662 0x43412b814084c7))) (q (q (w 0x257212bc0330d06 0x208c42e42778a36 0x9ee34282550422 0x92c13d82e91001) (w 0x854086868d0c3e 0x164019868304ae 0x95e3f78754821b 0x197a13dc807177d)) (q (w 0x10c03242819646 0x10e29580a1013e 0x196019814101e9 0x111c0dc8b4f04d9) (w 0x13bc59b84bd0b1e 0xcc032868d0522 0x1a3a07ac0330ffe 0xec02183b50f7a)))) (q (q (q (w 0x84410982150c3e 0xba434e841d0502 0x1a2c34a865f02d2 0xb4415886910d02) (w 0x164019868301ea 0x10e0198687021a 0x1a7433186c10d35 0xac4123869f17ba)) (q (w 0x24d408140f581ba 0x11a41468271037a 0x3d4168865f02d2 0xcc02180dd0d0e) (w 0x10e032810d00b2 0x21243a6856f0ed9 0x1a5c19a869a80cb 0x1ffc57785730ade))) (q (q (w 0x2bcc34e40f58d22 0x50628d88f6821b 0x150a140c4670eed 0x4ba0cec541033a) (w 0xc0454b412f90a6 0x12a214ec3050022 0x23dc1cf83bb14da 0x152c502859b0a22)) (q (w 0x248c40d83270b26 0x1a5c57787ff0d1a 0x3d434f82b90ae6 0x10c14d803300aa) (w 0x155c543819c81eb 0x8545c5861e8567 0xacc34f87b70422 0x1a5c34d81d706a2)))))))) (q (q (q (q (q (q (q (w 0x9542ba85710d32 0x1a3414d86851002 0x187a159c49b0d1e 0xb0e34682150496) (w 0xa3406e8aa504e1 0x2c5434c82c303ae 0xacc12382b30d3a 0x164341804301ea)) (q (w 0x228415440438066 0x13fc27c81cf0a22 0x22a07ac4bb0992 0xb0e28c82b38c5a) (w 0x1a4a12dc28d04b5 0x1c3a019c0330086 0xcc021c6d30aea 0x25245ec84c8858f))) (q (q (w 0x2044163849d0882 0x11044a4431f8066 0x2044193c2c7093a 0x2d242ce43318066) (w 0x2554375854b0a76 0x110427f81cf03ae 0x204423383510976 0x1324383870b093a)) (q (w 0xb1c18f87170662 0xc7e01986b90e22 0xc7c198c49b0fcd 0x15c4389431f8066) (w 0xc7c16383270986 0xcc40880330da6 0x1c22163c0330662 0x2ae435c431f848e)))) (q (q (q (w 0xe9c1258628864f 0x297c38483510716 0x1c2c19387070e0a 0x16401982c70e22) (w 0xcc2b9831e80b3 0x159c38a424b858e 0x92e019870f0496 0xc7e38a85670e1d)) (q (w 0x250a193c1530cd1 0x11ec163433183ae 0xcd41238814866f 0xcc437543358522) (w 0xa440e8822f047a 0x41c4fa41d18d12 0x11e4555806b0dd6 0x206c53686290a76))) (q (q (w 0x1a24148870b141e 0x1c5c233851703a2 0x91c384870b066a 0x1c4435c82c70496) (w 0x23da0e8c033066e 0xec40a042478a3e 0x138c2c98447140a 0x1c1419b81d10522)) (q (w 0x50612582c70066 0x126c0e8c5690e11 0x50438a8059066b 0x50440740598066) (w 0xe1c5ad43378066 0x92c19b84c3058e 0x166163828d00b2 0xb1c02c80dd13c5))))) (q (q (q (q (w 0xcd438a40598496 0xce019814100b2 0x16634d85710d09 0x5062b8856d0dc1) (w 0x92e0a08b6b0dc9 0x1f0a163c2931195 0xb1a19ac29714aa 0xcd436d42c7859a)) (q (w 0x2e6c2b285710dce 0xcd6019824b09a2 0xa84158885f05dd 0x1a6c14b80790232) (w 0x1bf40eb856b0ef2 0x1d0c37280a70066 0x1a6a14bc3350ee6 0xa5c163867b09da))) (q (q (w 0xcc19a87430ee6 0xa5c0c586dc852f 0xa5e1498afc8317 0x1eba19ac2931601) (w 0x1f3a19bc03313c2 0xd5e01983498526 0x26221b6c1d71181 0x912175c2eb09ce)) (q (w 0x180c17582458452 0xcdc1ab817f0f56 0x10521abc03313c2 0x6bc2fe80d907aa) (w 0x19c1ae84df00ae 0x139c187843f0642 0x5d40bf82eb03ca 0xcc4f087ab0692)))) (q (q (q (w 0x5fc0448121048a 0xcc1ab834902ea 0x187202bc3370316 0x15a033c15302ba) (w 0xca02bc033066a 0x138c2f1418b8f9e 0x9160ba887083cb 0x1eba175c2cd1145)) (q (w 0xcde42e833589ce 0xd26374856b0ef9 0xcc1148b19066d 0x1b3459d405780ae) (w 0x213420d833781ba 0x6fc0de89890622 0x27140bf89e11606 0x15c0198289123a))) (q (q (w 0x139c07b81cc86af 0x31a07bc1ad13c6 0x9c411f81bf037a 0xd5c3d280dd1676) (w 0x3dc48e817f13c2 0x15c0198289138a 0x5d416c80330452 0x15c14482f505de)) (q (w 0x2a0430f40c78066 0x37424e406780ce 0xcc11480c682ff 0x3ee0eb80fa818f) (w 0x6fc13880dd0835 0xa2442e8b191686 0x15c1448b010452 0x1ec202bc0c70066)))))) (q (q (q (q (q (w 0x31e07d82b1144a 0x8a44f0833515a1 0x95612a868481f7 0x15c0c580fb0489) (w 0x3ee01982930066 0x62e166817505e5 0x2e8459b84410e3d 0x139c4748a3a848b)) (q (w 0x9140a587af049e 0xa5c17a81670316 0xbd40b382451026 0xcc1148293052e) (w 0x41c15640fb81f6 0x15a43a2418b839e 0x5d456882d8852f 0x9c40dc81bf05ea))) (q (q (w 0xa2402b849d01ba 0x9c219ac03301f6 0xcd417781b902fe 0x5fe01980fb0512) (w 0x1e1c5458311066d 0x143c286852d0602 0x6f426382ef054a 0x278c11e81b9037e)) (q (w 0x244406e8b3b04e2 0x5fc24e82891232 0x15e019805701f6 0xca07dc49b0f55) (w 0x3ec02b417f93c2 0x9143d540fb82fe 0xbbc0ba82d902ce 0x126c149822905ea)))) (q (q (q (w 0x3ee07d803300ae 0xbbc0ba816705b1 0x5fe114816785ea 0xaae1558805023d) (w 0x1e9219ac4790b15 0xbd407b89e10936 0x3ec14480570452 0x226c34840f78066)) (q (w 0x8bc2db43378936 0x1bcc20c8b21057e 0x19c19a86710eaa 0x29415889ac866b) (w 0x19c40858419047a 0x5d43e740a58eaa 0x3e417843578512 0x28b449382710562))) (q (q (w 0x197c0b381c50372 0x126c348869f066e 0x19e48880670512 0x289c07c89eb0fb5) (w 0x6e4493858f04e2 0x91207cc289038a 0x3e614480f902ce 0x2920b3c28902fd)) (q (w 0x3e40b383351096 0x24441ab885100ce 0xcc07d82890936 0x1d22033c05701ee) (w 0x19c07d849b02ce 0xce019805701ee 0x15e0af81590c95 0x19e0af816f0c85))))) (q (q (q (q (w 0x20b2052ca291291 0x1c3c2b487150aae 0x126c3848573102a 0x3e614588c681ef) (w 0x1e3207dc2d3111d 0x2c245814167847a 0x19f20bfc1ad09d6 0x23c4338424591e2)) (q (w 0x3e449b82450ad2 0x91624f81fb0066 0xbbc1788227030d 0x126c07d8244866b) (w 0x5640a98640848b 0x190c0b1865e86bb 0x3ec122816386ba 0x3dc24f81fb0066))) (q (q (w 0x193c216874481ef 0x7ec0198334848b 0x15021aec287093e 0x9c458185e30822) (w 0x4442d181bf09ce 0xe7c114852b0a5a 0xa1c1ae82cf0952 0x10b432b435d91e6)) (q (w 0x8a429581110d92 0x9142768a3b073e 0x7ec019835d1596 0x23c207cc0f9093e) (w 0xa2c088c69d085a 0x444321435d8c86 0x7ec01980f90cbe 0x197c1ae88c7093e)))) (q (q (q (w 0x127c0fd803301f2 0x127c0fd803302c6 0x44621686fe81f3 0xd7632b842d0ee9) (w 0xe9c31e842d0c35 0xe1e25284a7048a 0x12a207cc0fb01f1 0x1c54216839191d2)) (q (w 0x192c14781c10392 0x127c0fd803300ae 0xf6e07b80f90d12 0x23a427384ef063d) (w 0x12a41d386290456 0xcc34480570e0e 0x15b438943e3893e 0x1c5450b85cb0e1e))) (q (q (w 0xf6c1f18417085a 0xcc07b80f90c96 0x1df207bc49f03f6 0x192207cc65d085a) (w 0x126c4bb41118222 0x12a425284670eaa 0x127411a833687b7 0x8d624f83db07fa)) (q (w 0x3e424d8467070d 0x7ec0198235126e 0x119c4bb4235893e 0x3e219bc4a9094a) (w 0x1d521edc38708ce 0xcda1f1c65d083e 0x2144331433787b6 0x89c0bc8ade87b7))))))) (q (q (q (q (q (q (w 0x10765e884a88833 0x105c214c4ef124d 0x5e417a441d883a 0x107411a442f844e) (w 0xa1c217888f059a 0x7144f58b34846b 0x26ea21ac2870372 0x129425380f9073e)) (q (w 0xac40fd80330452 0x127c428841d111e 0x5b43214235846a 0x56430d415d82ba) (w 0x10bc0aec15d0c3e 0xcc143823502c6 0x1f3a11ac49f03f6 0xa5c39c441d850e))) (q (q (w 0x10be2b98770852f 0x10fe33e85690ce1 0x4fc0a283f70189 0xfde475882c827f) (w 0x1c3c14781ad129a 0x20542b485730e2a 0x11462778a14889f 0x153420b842d0e2a)) (q (w 0x8d4325868900ae 0x127c0fd803301ee 0x295c279845281ef 0x229a11acb090b96) (w 0x5e4267447b8046 0x133e16e80f6897f 0x1bfa26ac37b0919 0x17f2274c6f90ace)))) (q (q (q (w 0x1db227dc0df01c2 0x1de2284c5650ace 0x159431e450d8ada 0x1d0c1d3863a8a2b) (w 0x1df4590867c8a2f 0x75c3bb454d8dfe 0x14343b7457b8e02 0x16ac3a245098a12)) (q (w 0x1cfc2b687428a1b 0x2bf40dc82708b03 0x16ae273885c8b17 0x71426d45b78452) (w 0x15a43a745bd835a 0x19dc2b986708b9b 0x19e440c866e8bb7 0x17e62b387748be3))) (q (q (w 0x152069c25f01a5 0x13ac05244bf897e 0x17ee05a8b38814b 0x2262227c3fd089d) (w 0x56c54c46138482 0x18d60ad87828c5b 0x2cd20bfc28f02fd 0x27845d046458516)) (q (w 0x3d627a80f48cc3 0x2be20a9c1531475 0x17343ba44f58622 0x162e143858a8b9b) (w 0x1bca331c3030a81 0xf6c3b0466b9186 0x20221edc75f0eba 0x153434e4675834a))))) (q (q (q (q (w 0x6cc41d84d28a9b 0x1a8614386aa8d07 0x1a8e143821b09a5 0x68a354c28905e9) (w 0x17042ec85cf0006 0x133454140038326 0x7c412680030996 0x1ec419882a1040e)) (q (w 0x2da2001c11903ae 0x64e07080df04d2 0x2d520d1c0790005 0x1bc3af424d8476) (w 0x132e03d8b9e84d3 0x133602b80670d11 0x26a0b6c16d0c51 0x192204dc09f026e))) (q (q (w 0x229a09bc6eb02de 0xae44b545c18f16 0x1aae51b82ae8b9f 0x3f20b6c16d0c95) (w 0x1a2207ec0c102e6 0xf4c2a24327864e 0x5a40af865e8d83 0x17fa193c3270d9b)) (q (w 0x57c34746e182be 0x1b843ea46f38e0e 0x1c444c787068dc3 0x1c0e19482a08def) (w 0x1a720c8c19105c5 0x87c599472382be 0x1cd605e89468e63 0x1d36278803f0695)))) (q (q (q (w 0x2ca23abc18d16d9 0x5bc30d47698172 0x804384417182e2 0x1db6249848c8403) (w 0x1e2e1718795053d 0x2e8a3c8c1b712a1 0x55c32747958362 0x1e860e0820c8f3b)) (q (w 0x1b023d6c4f31429 0x3140a346c18ab6 0x1ede1ea85488f67 0xd0c19747bd847e) (w 0x34e06984a28f9f 0x128e1ba83810a0d 0x1f4e29681c30695 0x2a323ecca3905cd))) (q (q (w 0x9e43c147e38592 0x1fbe2718a028fdb 0x138c26d81b91631 0xc0c0098a908fe7) (w 0x146404547f5860a 0x201e2b586e2900b 0x1d1a13ec27d0da5 0x199a406c77714fe)) (q (w 0x205637886fb114a 0x2d9c3a3481f8d0e 0x29fa3bbc69f0eee 0x20f634c882d821e) (w 0x18760ad81510c39 0x210e3a285670e7d 0x1352424c3c71271 0x2334349485f89ea)))))) (q (q (q (q (q (w 0x21be3ad8b6510c7 0x173c3214871870e 0x21ce34986890d3a 0x18ba43fc98b0d11) (w 0x222e347874116ea 0x5743298b730d25 0x22661a888e682bb 0xf9634482b907c9)) (q (w 0x1c42379c6f30e75 0x194a44dc75b02be 0x233434448a182ae 0x231e0838a7e9187) (w 0x19a4325814d0d11 0x23560ab86409197 0x1c12403c8070ee9 0x46430f48d982ae))) (q (q (w 0x75c1a8845d113e 0x18e244fc3511186 0x18e644f871114b6 0x227e18783110919) (w 0x5c4329816b0c65 0xe045d4852a82e3 0x236e246837b1187 0x222a470c22915bd)) (q (w 0x18e4383862f042a 0x2e9c3a2463994da 0x20441b788129117 0x10a474ca6d07ca) (w 0x14ac1088a6d1316 0x178c249848d0702 0x23a642f88e91362 0xa6c0d98ba915a5)))) (q (q (q (w 0x230c24648eb94da 0x29b447585e30926 0x118431c80a710be 0x2d9c388463991d2) (w 0x23a638388c38d12 0x1d6a31cc4610c72 0x125c31c48eb86de 0x262c10889ba8c73)) (q (w 0x23ce15c88f188c2 0x267c2a289e507c9 0xdec24683eb07ea 0x236a479c2b911e6) (w 0x23cc46dc5e30926 0x1a744c6898a91e7 0x1a5434586810d1e 0x23aa480c2b90d26))) (q (q (w 0x14c4480888b0346 0x6cc569488b8572 0x26c444580a7044a 0x134412f829b08c2) (w 0x1054013801491d7 0x6cc133820d009a 0x8fc053822509a6 0xfd44cf85451116)) (q (w 0x23ac1bd848d07d6 0x97c24b846109a2 0x18e424b88f311b6 0x236e48b86989117) (w 0x160e25285830bed 0x17de230888b11d1 0x2002411c823119d 0x208c1bd848d133e))))) (q (q (q (q (w 0x9cc03f878e9047 0x6cc106804d0f1f 0x125c112882301ba 0x17ac52882e09047) (w 0x4542bf854f0aa2 0x152c28989550d3a 0x208c053859d0b3e 0x1a2c3408699099a)) (q (w 0x18e423086930d2a 0xae424b85f70de6 0x11845b3889a822b 0x14ac11280328a27) (w 0x124c246837b0702 0x1a4c08a84cd0bc6 0x17dc37986390a26 0x1bcc23088c3092e))) (q (q (w 0x1db208ac4970bee 0x144e42784c30702 0x21da2a7c1230a89 0x217c478455188c2) (w 0x3742d9457f8572 0x5ce43983e502e6 0x89413b834f0919 0x5cc11583ac84ef)) (q (w 0x15fc24884610d26 0xfac1fa854e82e7 0x2ea4295837b091a 0x154408c82b9092e) (w 0x5ce15c849702e6 0x434349859716a5 0x125c15c81150a26 0xf9613b8032875b)))) (q (q (q (w 0x1d6432985670ebe 0x29b41d6815f02ae 0x125c08a851302e6 0x9dc07b80a682e7) (w 0x159c2ba87150da6 0x1c1c2308abd0c52 0x454289870f0e16 0xf9213bc173092e)) (q (w 0x13342b38715092e 0x1c2c387827714da 0x125c08a851302e6 0x5ce1bd8960822b) (w 0x135213bc5b70219 0x5ca1d6c9b1133e 0x124c1f2c48d0452 0x9dc26ac3ad0bc6))) (q (q (w 0x256a13bc115092e 0x16dc2f184931092 0x125c13b84d508c2 0xdec53c4277822a) (w 0x153e143881689ab 0x133c053841d0272 0x45413487af0922 0x154624b82770a26)) (q (w 0x10a42bfc5750db9 0x9dc28981150eb2 0x1b622cbc551092e 0x1cfc21485b38aea) (w 0xa2c40b80a68853 0x18dc2ba8625099e 0x2af4470813902f2 0x52c470413988c2))))))))) (q (q (q (q (q (q (q (q (w 0x165c21481390bef 0x144c08a84910aa2 0x2f8208ac49704ee 0x123209cc00b016a) (w 0x11843bb427789aa 0x1df422886e88853 0x144c3b885670aea 0x45608a84970852)) (q (w 0x1672121c1390485 0x1792214c29f128a 0xf761ee83a10746 0x1b8a2a8c5b30e7d) (w 0x23722cbc76b0aea 0xa544e745b3816a 0x18e62ba86248bcb 0x1292340c15111a9))) (q (q (w 0x86c56f4695899a 0xd4423088628de7 0x1dde39d876d8eb6 0x9da3e4c2930f91) (w 0x45608a83ef0956 0x25a22fcc5f90ed5 0x208e3ad867316ca 0x1c2c33981510d25)) (q (w 0x2d9c2fc4327864e 0x24e446d4673821a 0x25ac29a864e90c7 0x1d1433787e5056e) (w 0x13b440345358e0e 0x37419e4873849e 0x195c445c03310ef 0x19e43ba82b712d6)))) (q (q (q (w 0x19a244dcb67092e 0x226c461c71109da 0x21bc29a883d10e6 0x14d6087849708c2) (w 0x20ca41ec2251719 0x1294122803309ca 0x210c3f289db0642 0x226e24b84610e76)) (q (w 0x20cc25d8a89014d 0xd4419084e50c06 0x235634c880113b6 0x4642308a7f100d) (w 0xcc0d1835c91b7 0x13942528833014e 0x134424b85310642 0x118446a88db04be))) (q (q (w 0x226c4ed84970eda 0x118429a889b0ce6 0x20f4019435d822a 0x19ce11289ee8a6b) (w 0x55c3ac85350ca5 0x1c2c34989db0ace 0x125c1938a6d0ebe 0x14d624b85348edb)) (q (w 0x14d4086815f063d 0xc9c3b684cd13b6 0x125c08a835d14da 0xd7624b888a863f) (w 0x123a29ac51913dd 0x213c26183810a02 0x168442488be8edb 0x1bc08a8461109e))))) (q (q (q (q (w 0xc7c24b875f0d26 0x1ade18786b680df 0x118428c89251129 0x20f618f806f022a) (w 0x133401985190ce5 0x122c244831500de 0x20f424b8a6d064e 0x1c2a037c115063e)) (q (w 0x1f120b6c17102da 0x1ba0b8c4110b66 0x1a3a037c11507a2 0x13b4400431f9272) (w 0x204c403824f0fca 0x90c360424f892e 0x1db426a848f07d6 0x1adc08a829b049e))) (q (q (w 0x5d44384243892e 0x88c179814b02f2 0x90c169849708c2 0x1512244c11500de) (w 0x38c05a89d30b42 0xc8420a84df0052 0x13b624b803309ca 0x168405a89ed0829)) (q (w 0x178c2a08a910a92 0xc7a05ac9db09da 0x122405a83c710c6 0x90c037811508c2) (w 0x8840ae40b58536 0x8a429a431f8296 0x90c05a848993b6 0x178a05ac06f022a)))) (q (q (q (w 0x5cc24784930d46 0x21ba121c4970446 0x118412180a7099e 0x43c14f4243892e) (w 0x1b04158822f0b67 0x146444a848f130a 0x1adc08a824309aa 0x90e05a806f092e)) (q (w 0x1bc12180fb0169 0x1be08a83d1022a 0x123a05ac4370fbd 0x1bc1f780b509aa) (w 0x24ac32740fb822a 0x259c43742438e0e 0x12ac20b84610d2a 0x3ec245878713b6))) (q (q (w 0x208a21bc06f022a 0x4540378461016a 0x2d42438776816b 0x135445640b5822a) (w 0x45403780b50ce7 0xcc11185b4816b 0xdec35b8455086e 0x127c03783ef091e)) (q (w 0x279c0ae45b5816a 0x105c23084a50296 0x2d4037849f05a6 0x1e1c21b81150b6a) (w 0x1bc2da81150916 0x10f44ed80fa816b 0x1be08a806f016a 0xc2c18684970919)))))) (q (q (q (q (q (w 0x141c53f872a816b 0x1a3408c80b50b42 0xc0c180871b0a82 0x1be230806f060a) (w 0x197a07dc8a50d0d 0x232c340864302c2 0x5864eb8686822b 0x1bec378846101f5)) (q (w 0x199a180c06f0cce 0x12420b0c70102c2 0x21d43694437892e 0xc5221ecab90e1e) (w 0xc2624084850612 0x1bc43138abd0de9 0xfbc4d884548923 0x139c4674507913e))) (q (q (w 0x8942d545b590be 0x1b0a340c3090b6a 0x1a0421b469591f2 0xc24019818c8d03) (w 0x44425246c3886e 0x8443ec476d8dea 0x1cec12282428eef 0x1b0c11585aa8487)) (q (w 0x64c3c746818d02 0x6cc269820d009a 0x5cc5004193844a 0x1b442b586ff075a) (w 0x239c31382250326 0xd4424b86f50d0e 0x64e03786f10df6 0x201a361cabd0c3d)))) (q (q (q (w 0x1b0c04888e706a2 0x16d2048c8130fca 0x6d452c45b5892e 0x541ea85448f0f) (w 0x6a453b804d054a 0x1efc3e886950b4a 0x16d41128787118a 0x12420c9c4370326)) (q (w 0x1aaa248c4610612 0x24410a823d118e 0x1cec3ad870b0c66 0xcc19b4091955e) (w 0x217c4d880a70122 0x1bc2308491092e 0x1bfa048c193086e 0xcc3b64491826a))) (q (q (w 0x10dc184819308c2 0x1dfc1d645a580de 0x10dc18485a51362 0x16d602e81e68b4b) (w 0xab42da8033027d 0x41c2c182b114e2 0x160e230880714fe 0x11641c583dd0949)) (q (w 0x29fc08985830ece 0x200403c880706a2 0x204c29883fd0fca 0x125c3408091014e) (w 0x118421b81930b4a 0x229a1a4c3491022 0x219a1eec1b701c2 0x11663cf839700a2))))) (q (q (q (q (w 0x2d0c11581c7012d 0x4cc09e82af1352 0xd2411e83dd08b2 0x2440c98681086e) (w 0xdec28340918b4a 0xeb41f78441091a 0x24624b80910693 0x1bac37a815f0d0d)) (q (w 0x141e24b8812875b 0x141c408815f1001 0x71c42d45078122 0xabc5a181c114da) (w 0xf7422c813310ca 0x1a041d68507047a 0x10dc0c984970122 0x24624b834900de))) (q (q (w 0x178c249849704ed 0x15fc3ac40918122 0x64e3c186328267 0x123424985b70bc5) (w 0x88e111849702e6 0x125c37a84cf0269 0x1bc0488223014e 0x80a09ac06f0dfe)) (q (w 0x29c557845b0316 0xe042958211045a 0xf1c24b848d06f6 0x16dc2f1849312b6) (w 0x88c2308135059a 0xd2209ac4370122 0x125c1f2418b892e 0x4d40c585e30926)))) (q (q (q (w 0x46c2fe40918122 0x62e0d48a7c826b 0x88e19581b509c1 0xabe47c88670d29) (w 0x9b209ac11d0269 0xd2611e828f035a 0x24424b851309d1 0x4dc06a43ad80de)) (q (w 0xdd440540d58dea 0x144c3d741378702 0x2e221f2c091092e 0x9dc1f5c3eb07ea) (w 0x9de1d6849707ca 0x1b4212aca4304a9 0xd3a1d6c6f90aea 0x4de09b848d1402))) (q (q (w 0x142c10881cf04a9 0x12341c0837502e6 0x29e20b9c551069e 0x5cc12aca010efe) (w 0x144c1d68137014e 0x1bc0488277092e 0x9dc12a84508123 0x5a453540918122)) (q (w 0x1bac4aa86f50cce 0x280448941378aae 0x67c09b848b13b6 0x1b4404884910aae) (w 0x124209bc06f092e 0x24409b89e100de 0x5a64368534826f 0x122c4ed8a010f95))))))) (q (q (q (q (q (q (w 0x67e1cf815282e7 0x187432f81650c3d 0xd7c11284ca82cb 0x146444a880b09ea) (w 0x124027809684ab 0x142c0c481cb06be 0x8ac152803315a2 0x123c27a86c104aa)) (q (w 0x146426a8895130a 0x93c09b80910d6e 0x1c8c3af4189892e 0x1b740af8684849f) (w 0x88c2728b4a84ab 0x6d616882af036a 0x180c403835101e9 0xb440da80330486))) (q (q (w 0xe7c253813281eb 0x1184278821f0a5a 0x276c07a87ae8447 0x4dc0c48091090e) (w 0x228434940f588c2 0x1464405424380ce 0x90c3bb853484ef 0x26bc1af82770066)) (q (w 0x276c243848b01ea 0x2440c4813705a2 0x261c35e40f59022 0xf5429e8189859e) (w 0x9de1c381328487 0xe2403c83510d31 0x83405387e5071a 0x137c1cf8095062e)))) (q (q (q (w 0xbb427381bb0afa 0x228c1678335030e 0x4dc07a8497059e 0xdec3d340958122) (w 0x2542f18501091e 0x25624b86b70122 0xcc1678293102d 0x24409b80f5012a)) (q (w 0x125c1114095892e 0x276c24b81b5063e 0x4dc07a82cf012a 0x8a442641878122) (w 0x180c23e853f09da 0x228c0a5817904ee 0x276c24b8461030e 0x4dc07a82cf012a))) (q (q (w 0x4dc04a82c70122 0x261444a409581ea 0x128c24741798a32 0x1adc0bc41878a02) (w 0x24409b80f5059e 0x2542448095092e 0xd3a04ac09101ea 0x2bfc58440f587de)) (q (w 0x123c2d3837b09de 0x125c2ab80f5153a 0x155c0b98091012a 0x260204ac091012a) (w 0x189c1e080d501ba 0x1bd437f868711ce 0x121c4ed86fb06a2 0x1bc23086f10602))))) (q (q (q (q (w 0x1e7a06ac0950122 0x1e9a028c39700a2 0x1adc247837b07d6 0x3541f58091092e) (w 0x2acc0f340f5812a 0xb4422c879f00a2 0x24406a823d01ea 0x67c44a40d5812a)) (q (w 0x24433386870a32 0x1bc24b86f501aa 0x2cec29f841481eb 0x9d4141864901ba) (w 0x5a433989ed0116 0x1bfc04a80910a32 0x125c37a868702be 0x3d424589db00de))) (q (q (w 0x354048806f0dd6 0x78427d816681eb 0x123c1c083750a16 0x24404a83eb030e) (w 0x38448d4137892e 0x4dc168845902d3 0x25404880d501ea 0x1924088895e81ab)) (q (w 0xb7407b80a710ee 0x35424b86f50d0e 0x3d6230806f012a 0x178c26b84550829) (w 0x37c3de8a110512 0x1adc0c48243049a 0xb3c1f5823d153a 0x44423e841c8223)))) (q (q (q (w 0x8f404880d5092e 0x162a088c09501ea 0x44409b845901c2 0x24406a80f5059e) (w 0x3ec37840d5812a 0x10541e3891681eb 0x172c2c681710686 0x199c24589db1402)) (q (w 0x155c23086fb01ea 0x1bc378809101aa 0x3ee2ab817281eb 0x24406a85190575) (w 0x1bd43668abd0c4e 0x1bac07a80fb092e 0x35403784610de2 0x102413740f58122))) (q (q (w 0x8f45c4828f0b96 0x278407a40fb8aae 0x24404a80d501f6 0x155c2b587328123) (w 0x2d445c85410fd6 0xc0c00880130dde 0x1bc0488305001a 0x15ac2b8877880df)) (q (w 0x1b942b286e68123 0x37c00a40958122 0x287a05ac2731566 0xa5451580d589de) (w 0x198a07ac9e109de 0x147c18a80fb860a 0x1a12088c8af0aae 0x225a067c0cf01a6)))))) (q (q (q (q (q (w 0xafc37c40d3860a 0x20b434341378cee 0x1d3a0b8c68f0d32 0x9420b9c3510636) (w 0x1b3c12541878936 0x244128844104be 0x67e24b82508313 0x157421582c10ef5)) (q (w 0xc54253878912aa 0x2e041be839f1402 0x8445c687bf0a5a 0x18d4173863b09c6) (w 0x1abc39687650e5e 0x97c12582510122 0x62432c815704f2 0x2b1a0c4c19f0eba))) (q (q (w 0x252426481b58a06 0x14b41be8a01169a 0x1cbc27182250f7e 0x62405382510122) (w 0x88e12f824b00b2 0x90e213842b0bd9 0x1b41c683170315 0x29c111863b0a2e)) (q (w 0x2440cf875d0312 0x1640c387430496 0x3d4048405984be 0x1b9202cc0590e26) (w 0x1fba048c05908a2 0x10e44fb84c90932 0x246271872f0122 0x246048849700c9)))) (q (q (q (w 0x1124549802b0659 0x61e50b828f0316 0x8e20c4c3ed07b1 0x19d4264419f8792) (w 0x88e54981c11296 0x24604884970835 0x27a403282911699 0x16437283fd0b86)) (q (w 0x1de211cc4170122 0x133c389815f0c42 0x1d7434d80590dca 0x1e41c6424b8122) (w 0xe8423284a684ef 0x1b94228824a8577 0x2d9a125c41700b2 0x1a8c28442c188ce))) (q (q (w 0x1b9426780a70e5e 0x1c4c048875d00b2 0x4e207ac71301ea 0x69437241398936) (w 0x37c30842ed80b2 0x1341388b0d01bf 0x134c03282ed041a 0xbb639780590dca)) (q (w 0x37a180c49b00c9 0x87c17640df81c2 0xc6e065800685db 0x164372828f05d9) (w 0xc7e0e08b0485db 0x3742668a530cb1 0xb74048875d1526 0x8443bc841b01ea))))) (q (q (q (q (w 0xbb428481b30412 0xb9a19ac0590dca 0x16437280dd099a 0x3d416e80910eba) (w 0x8240e08334869f 0x1b9417685090366 0x27743bd433580b2 0x20e428183210f76)) (q (w 0x88c26488330dfa 0x106c397894b0392 0x9d417182b1066a 0xbb428481b304e2) (w 0x88e07a80590dca 0x88c0afc15f0d35 0x88e07a80910eba 0x1964266821114a5))) (q (q (w 0x88c06f80dd009a 0x142420d87790366 0x1d7402c86e505da 0x37e07a82dd0122) (w 0x2802111c28f04d9 0x114429484bd0a3e 0x392176c4ef051e 0x1d7219ac009001e)) (q (w 0xd7e07a809102be 0xd7c04883910eb9 0x106c03284e30456 0x1b2a11cc7510472) (w 0x1d0a1bac0df0496 0x1b2c03c837b8936 0xe0611c869b01be 0x17221c3c49b0471)))) (q (q (q (w 0x10b42158389884e 0xe2c25484a706ca 0xe26216838886cb 0x3c6078825914a1) (w 0x15e4141896b069e 0x37c36580f50d5e 0xd941d183a10712 0x1d0c1af83810192)) (q (w 0x37432c84d1070e 0x1d7411c83fd0dca 0x1d9439680590122 0xe841c484a507c2) (w 0xe1c3a183650746 0x1d74396876509a2 0x37432c83fd0122 0xe0402c86e50472))) (q (q (w 0x118c252436586be 0xe1e1af80910eba 0x29440cc81ff05c9 0x3c4171438984fe) (w 0x1abc3b28389069e 0x196406f86cb01ea 0x164372823901ba 0x3261af80c90702)) (q (w 0x3242f583a306f5 0x12a42528369070e 0x2443ae872d0eca 0x1142064c35f0472) (w 0x142406480f1882e 0x32602c86e506ca 0x12941d584630bd9 0x1d7439683750952)))))))) (q (q (q (q (q (q (w 0x18d412985b90122 0x8543c081ed0d5e 0x18ec3b280f50c5a 0xd7c06f86cb0192) (w 0x92c25442398d36 0x18ec10a82390752 0x2443ae835f0192 0x32606f86cb01ea)) (q (w 0x126c20d84e316f1 0x85431d82110602 0x8e607a80df0d96 0x92e04884a90eb9) (w 0x11421a7ca630a11 0x26740c8435f9402 0xd7a0c8c4750b72 0x14440c8877b0a3e))) (q (q (w 0x232403284ef0a5e 0x84410984a5069e 0x1abc39687650e5e 0xe7c07a80590dca) (w 0x1d0c1d180df0d96 0x646048875d0496 0x16e423b87b10b89 0x94c2ca80910eba)) (q (w 0x1b2c07a82e705ca 0x1d9439686af01be 0x1e407a82e503fe 0x14643b980df0d96) (w 0x7fc233877a83ff 0x1d7412587430746 0x19620ffc1910122 0x1d944ce42538066)))) (q (q (q (w 0x11d407a82e50d5e 0xb9415885af0ef6 0x2443ae872d0eca 0xe8c0ff846101ea) (w 0x2443ae824b0e86 0x2443ae84a50322 0x1645ac86e48323 0x3d417382750192)) (q (w 0x8e434d81910602 0x1422064c69b0322 0x64602c86e508a2 0x94a0ffc0c9082e) (w 0x8444648779085a 0x37c048875d06ea 0x1b120ffc0c903fe 0x8e60d684e7051a))) (q (q (w 0xe7c04889410eb9 0x15744aa424b83fe 0x10b411c865884a7 0x92c3bd82530ef2) (w 0x2443ae80590dca 0x18ec40e8211082e 0x1b2c0648375042a 0x1cbc0ff80f501be)) (q (w 0x57c06484170322 0x166048875d01ea 0x604048c4450971 0x37e20b879a8193) (w 0x3d625587ad0fbd 0x57e0e784bb11a1 0x1c2a0c0c28f04dd 0xd14229419181ee))))) (q (q (q (q (w 0x87c0e080330b26 0x14b20ffc4ef0a52 0x2cda10ac4ef156e 0x113459b4239940a) (w 0xc4c1db87a68497 0xd9c50e4253861e 0xd1625888b48603 0x12c44d2434f842a)) (q (w 0xd7e27785270a52 0x7d21b2c3510ee9 0x7bc150436989c6 0x28e413e41f783ee) (w 0xdd616880e684fb 0x253a1bdc06d0715 0xe1e271838183ea 0x20844a48a0b0991))) (q (q (w 0x46422f438989de 0xe8e27785388723 0x1c9c24d85730e3d 0xea44ea83b08753) (w 0x194a1d4c3890746 0xeae38586dd1702 0x2ba21d6c15712f9 0xcfc26c43c9851e)) (q (w 0x61417a43d9929e 0x112a1f2c22707c3 0xfb62c884ab1412 0x21a0b9c1730715) (w 0x102642381a5009a 0x10b61388a230b25 0x10de0ee821f14ed 0x115603f8035013d)))) (q (q (q (w 0x1f3401d81c901f9 0x14b438f88f9151e 0x52c112845506e2 0x52c110870904ca) (w 0xe0c0ee85208443 0xec0df80a10412 0x1c240e9867105a2 0x14ac0a582211252)) (q (w 0x102110c2250a5a 0x24a2132c0550d52 0xf0c3a48201044a 0x8940a582650442) (w 0x8860ab86908403 0x279c1678ae105e9 0x8940a582210e12 0x102100c2010ca2))) (q (q (w 0x52c1008055083a 0x19440a686908403 0x19c417a828904cb 0x15402084bf045a) (w 0xa4c13242898296 0x279c17a82cd0ce2 0x8b6144814b045a 0x88611682210e11)) (q (w 0x80401983c31545 0x1c22132c2210ca2 0x2820e9c22d03a6 0x322116c05d0076) (w 0x27c1c1803d1496 0x8b4046403d813a 0x1c7c019803d0932 0x40c1c18444845b)))))) (q (q (q (q (q (w 0x8b401a80230142 0xcc1e1852b007a 0x194413281d30ce2 0x8040a5871f0442) (w 0x12141f940238456 0xf60e08918806b 0xce401e83570081 0x53c0aa86710ca2)) (q (w 0xf601186310d22 0xf4384815b0d21 0x282011c0230c62 0x205201ec0610776) (w 0x6e45e941d3959e 0x25f432842018382 0x98439c84990066 0x1a440fd86db0046))) (q (q (w 0x1d541ba86708443 0x8b6230846708d2 0x8c253839f14c9 0x88405387ab04f6) (w 0x37c10a42218e92 0x37e01185571042 0x1eac3a4822d0441 0x10636d82510082)) (q (w 0x1942110c5751049 0x9d413c8593089a 0x8c020822105ce 0xcb2020c6db0f56) (w 0x1c7c3304221804e 0x10438487ab052a 0x8b601984528083 0xd042ac8a030932)))) (q (q (q (w 0x130c3c28aad1292 0x13ac36d82510e3e 0x2c62130c27b0f56 0x13ac10882659042) (w 0x13ac38f8acc8513 0xcb4426822c865b 0x10413082890422 0x9ec3d586db04a2)) (q (w 0x1d2406f85aa845b 0x944144822d0886 0x13ac02082110db6 0x37e130827b0f56) (w 0xe6c01388b104c9 0x2ebc58d818b041a 0x9ec27580df1762 0x84436d82510f56))) (q (q (w 0xe4c26e40418082 0x139c0d4820d0a5a 0x5f445140df843e 0x14a44268232845b) (w 0x20842a281c107d2 0x8ce2ab84ef1612 0x20ac10688bd0441 0x144458f42519636)) (q (w 0x98615f88610542 0x220a132c35106f5 0x178c45c428982a2 0x7744f581b31462) (w 0x54433e41db83b6 0x15c385432d8e2a 0xa2c21a82f480af 0xd062b680588673))))) (q (q (q (q (w 0x77410581b90765 0x2e605c8bde8417 0x8f441d83410c11 0x8ee11d801504d6) (w 0x15a1a0c4ef16bd 0x15e329869302ae 0x3840324357899a 0x9ac53e823d0476)) (q (w 0x162015c23b0056 0x1034032423b8ade 0x1324554823d08a2 0x2d32135c26b047a) (w 0x142c2638359115a 0x9ac0f088810a32 0x99c0158011047a 0xae133823d0682))) (q (q (w 0x62636381890b21 0x1a4a135c4430849 0x25c536435997ba 0x126c07243718296) (w 0xa3c1a043758066 0x125c0c84341847a 0xb3c44743938e12 0x8f426783da8777)) (q (w 0x29c16682b10776 0xd0444782a516a2 0x213422942a58776 0x10341a0c559059b) (w 0x6e45af8a150b1e 0x694019826f037e 0x278414582a506e6 0x29c26782688777)))) (q (w 0x9b41dd81a5035a 0x1ba152c287054a 0xa1c523406f8936 0x7a21ddc21b034a) (w 0x1341048a470f26 0xf6e10d81a5050e 0x3f3854a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671486142927112155422734),(3,15089733908562725388294),(13,138851822372197875297267853259836976611362),(17,14362001441),(21,1121499123834839191),(25,15033811097),(26,68009641239055374371422353),(30,7563957791726800871560),(31,954875284208885897),(32,14362787926),(33,126456723587136),(38,96768768655499),(40,1094478076094898315),(41,111612913737874),(42,117660630597718),(43,1008911879848591393),(44,1982578),(50,16242229462),(51,83569393803297),(55,16309264599),(58,122406174417886809864421391),(68,113261375783055),(69,1062978719843991756),(72,68010194857576208979460249),(74,16644980918),(77,62871116281940435107168392),(82,136904701657303),(83,1425454),(84,123159665098848),(90,64986920965243517535568010),(92,98416760938639),(95,3394471143134332133395),(99,58337460022442542435262478),(100,68010194857576208979402897),(102,1012654900665982928595003260938),(103,117659959230487),(105,124809670983889),(106,16711876801),(111,127008761307311),(115,1139547611231649980),(120,16711606361),(122,9335174021314139144375),(123,100611824025647),(124,9298275989428407902297),(125,16376553667),(126,55616380669045303061651592),(132,16980467920),(134,16644882462),(135,10469466139),(136,9335174031209676832968),(138,105563586494497),(144,12483526811),(145,98410317701146),(151,73450914551752541345341593),(153,126458871070816),(154,1022419930287661190),(155,8486340029207381065789),(156,69521204589670402100715667),(159,56825417187140972361957516),(160,15436529779),(169,53331682910237),(174,123155504037921),(175,124806046244943),(176,1135009371148402746),(177,85772108308513),(178,85771571175457),(179,133603213631638),(180,1094492919501873287),(182,1008911879848984609),(184,8634004070284359598110),(185,8634112172063478898702),(188,1139539911764361404),(191,1139547610426065079),(192,136901480038550),(193,123708011577497),(195,75264155680200297666764975),(196,1121529362283692178),(197,136904701427887),(199,2535588434585796994196948690468930),(200,1008911881928704047),(201,67705158993093764248363040),(202,194620672491619),(204,1819509228529090594),(206,1099011914909302966),(207,297140974714964501485865820178),(208,1324114369164197927),(209,282282671486233001853951795231),(211,96768768458887),(218,1067482319538299055),(232,117660630065216),(233,70730425516644616888598559),(234,1121529913650503863),(236,10994736881380184383498),(237,73449143452635238231269527),(242,136904903041251),(250,15571148995),(251,59927343505434),(254,19647258443764787920977935),(255,9187541521379081486545),(256,9187573050975660171441),(261,129205167054990),(263,8633913992245169733770),(266,16712106192),(272,963883583378350223),(273,136901480038566),(278,123708011675805),(280,8966171565502290649262),(281,1139547611231436978),(282,626472924476808986263375249560),(284,136902889455769),(285,1982551),(289,123314123386405014953541657),(290,9150512885652569923662),(291,1139547610426245325),(293,16711950489),(294,968376736571383955),(295,1117015860943790113),(296,579425762227426408184814108847),(297,139103322087618),(298,1008906376451637281),(299,138552827887740),(301,972878135564640406),(304,71031844949965777588690970),(305,16643940382),(306,481929145895608337),(308,136354878718048),(309,1139547610023633080),(315,360331405596942367),(317,15436791990),(318,1116998272919207993),(320,1135035756072149085),(322,136353804320784),(324,292766415130451997),(331,136353804828750),(334,129205704016046),(337,136352327458880),(338,123158255853751),(341,846779546229506194),(343,73449401725068867697614982),(345,129758144512206),(349,53331616178208),(350,936845490254913676),(352,4612167956919132577823),(353,139103993348302),(354,12483518599),(355,106115422724249),(358,8265118743802991214744),(372,16980582430),(373,106115422748829),(374,1121514517735858352),(384,9335110970918752059586),(387,14794739153262386675778),(388,76170960752403357890003101),(397,1012654900665982928595003195398),(398,12027736550504451858438),(399,1089973376687415471),(402,133606435250206),(403,123158188490785),(404,9150639005139001606187),(406,9150449837458353037343),(407,1035941177416278150),(408,481917599077490719),(409,1035945575865442438),(410,117657945956491),(411,76171477148607293730594848),(412,9298280515572252205216),(414,100617059246230),(416,616568195236697318387462045848),(418,136905574064337),(419,9187491977930661314694),(420,1121529913381707959),(423,16712106209),(426,12175328513094859710474),(427,123158188458017),(428,138553498247198),(429,1053967119858139311),(430,14429905049),(431,16712040673),(432,128656686538890),(433,139102583791798),(434,1117021358502043723),(435,128107333386434),(436,16711999683),(437,10470252679),(438,3947873480190233665565),(439,8965680623106939904031),(440,67706930240855147390500897),(441,1121502422369714342),(442,8265073685812391067782),(444,13624279181),(445,360331405865246737),(448,8560329705974331457736),(451,9187519004480456212680),(452,139104932913368),(456,45084943278111),(457,864791739540963375),(459,1094478076094898330),(465,16711876816),(468,139104932790479),(469,67706930267882239759450143),(470,292764215570325529),(471,954878033860771985),(472,116562259992770),(473,1058448728514674830),(477,106665581404335),(478,76472860116364744849621145),(479,1013426478418247825),(484,1121502972125511855),(488,139104933011672),(491,117661972979858),(492,70126220951341723503149250),(493,1062955627415265455),(494,8966158069546815512711),(495,76171477315286115515269330),(496,1013416031379914897),(497,9298122867041077305433),(498,123708011643025),(501,1094496219781619895),(502,76473745668181519452618936),(505,1062972670315258031),(507,75264598429086809809412262),(516,62266800977621354961567878),(524,136902150955153),(525,16644980950),(526,12953510048),(532,73450582032910574063935514),(534,616564265157791339876579729574),(535,138553901154391),(536,1013429227600052418),(539,129208119943343),(541,626471715551038917278556504230),(542,69520835551190734189486122),(543,136353804419100),(549,1121520016837673154),(551,105565397901376),(552,16711876791),(556,73449401725068868234485894),(572,3579082729298086592543),(573,8965959893569615552647),(585,133605831188693),(586,138553297805468),(606,9298280537013198717104),(608,194621209362531),(610,1044958822836748473),(611,16242229475),(612,16242262243),(614,105563317608481),(615,106115153797167),(617,8523269561548874842287),(628,136354878406714),(634,1008923428546789520),(637,1022435325195247754),(640,1139544311555875029),(642,436884901674221593),(644,16644980966),(646,136355683876942),(650,136349106462736),(675,297135834677153678528423936024),(678,9298276008122253246514),(679,106115490046127),(680,126457663111246),(681,13724918087124272185396),(682,13724936103172250435636),(701,9298212957725321977899),(704,133056343687246),(715,128658296979562),(725,138554170466480),(728,14351864145614343323654),(729,85765933981746),(731,138554170466497),(732,1842027226665943074),(733,4612122915423958335519),(734,127008761110705),(735,3350797),(736,1094477526070608022),(739,15503999171),(741,1139547611231617208),(742,136355147071594),(743,4612231007312976240665),(744,3350823),(745,3186987),(746,3350827),(747,3350833),(748,34458075451054643992690706),(749,126458199769116),(750,69823804974949733793915014),(751,1094477526137757831),(752,3350845),(753,15705358563),(754,136903694753952),(755,3187043),(756,3187015),(757,14942313105852063088706),(758,15052993570294320398402),(759,3318091),(760,70729761208635094513082396),(762,1139544860908855483),(763,16711688225),(764,136355147202666),(765,103366643605651),(766,124804368777350),(767,80273610948638),(771,1135043453593067613),(772,1035908187906162790),(774,15637864598),(777,9003105611335123452051),(778,657604719695413264),(779,436897547668414481),(780,1053945679448522926),(790,292766964282286097),(794,292764765259030545),(796,100065222647824),(802,9298280542513307066551),(816,136902218358968),(821,9150548933144977547322),(833,1040432681274704047),(848,1089998116370202807),(858,16711811265),(863,9187573052624927842498),(864,1139544310817661106),(865,5313099192975042543646),(868,1139547061072363626),(871,136904701575321),(880,7084207325725359611937),(889,136902151102624),(891,8634004073577928196122),(897,614088988508968559886526275610),(920,12282355851),(922,116010826260627),(934,534854177714488233604045881489),(939,4543804506497560939118584090755216),(948,133605830647955),(959,121510599205058),(961,292764765259038737),(962,1094503917638443206),(963,1040428282691068039),(964,436897547735801887),(965,55313890563358362695893018),(966,12282380438),(968,1040455772629557383),(970,70729798237272470224715911),(971,119311240405195),(972,828762948495417479),(974,7600743148397011410975),(975,1094478076094898346),(976,101716570980494),(977,15436791929),(978,16644882646),(980,16644489303),(981,16644751542),(983,16644882614),(985,544757697290689817830759743628),(986,8965991420966902775942),(987,1094498968694833299),(988,8560325194677115814022),(989,562985691509096480),(990,1094498968694874259),(991,136905037242544),(992,75263971064079190686351406),(993,1121523864993988761),(994,1139547611231568050),(995,139103993348298),(996,106114617442457),(998,963850593868234838),(999,1049465170840576134),(1001,1044953874766045382),(1002,864771402066083904),(1003,1008886590141939808),(1004,9150404799259365212192),(1005,9298028310144627245212),(1006,9334989363281035870286),(1007,1139534415615557826),(1008,138555109851260),(1009,4611978782641884471321),(1010,136353267761230),(1011,117660630564928),(1012,14362787870),(1013,819735405792378934),(1014,2398324453402418028561),(1015,75264155684705547098636482),(1016,1139541007517171728),(1017,1135044011000389858),(1018,133603750527158),(1019,136354475982944),(1020,14315123807345938333762),(1021,136351924805690),(1022,136353804664890),(1023,16644751390),(1025,136903694680231),(1026,1139539913509290188),(1027,136355146809450),(1028,1058448728581857446),(1029,1062978718233223343),(1030,9298212968720438624282),(1031,136355683762240),(1036,486447588930183215),(1037,136905574113464),(1038,116562259886225),(1039,8634004070284359598138),(1043,139101979672721),(1044,15503769766),(1045,15503769775),(1047,16711876785),(1048,1121520015226888345),(1049,1044962120432017583),(1050,1040432130981970062),(1051,1134992872366907451),(1052,8929061886975671803965),(1055,127008761258150),(1056,927821796849270862),(1057,136354878570574),(1058,13960085671),(1059,106115154436238),(1061,842274297670213779),(1062,14564270256),(1064,138553498763357),(1065,12282175623),(1066,562985691307573277),(1067,15839592615),(1068,563008781253206045),(1070,138554170474672),(1076,97311141625888),(1077,103908211359776),(1081,74962034712074405500543007),(1082,463901001343385614),(1084,129207784136843),(1085,133606165790750),(1086,129207784038539),(1087,7084112706696703639582),(1090,139104597401820),(1091,864757652734271518),(1092,136355885498585),(1094,113812004266123),(1095,12953551031),(1096,828762948562706567),(1097,103908211294240),(1098,1933520),(1099,123709286916290),(1100,481938491744444433),(1102,1135044011537137865),(1107,1094477526070509718),(1108,1094477526070542490),(1109,9187518981384738406460),(1110,1139539912905294018),(1111,1139547611231781084),(1112,977398780709625990),(1113,136905573982409),(1114,16712106200),(1115,873798944970449034),(1116,1094498968359362743),(1117,562985691509047322),(1118,127007620407462),(1120,270248416054075421),(1121,70729244699794984674000927),(1124,136904701509808),(1126,50582501416991),(1128,58830449401898),(1129,138554170278092),(1131,1099011914909311159),(1132,878307482668359705),(1135,15503999174),(1136,16711688352),(1137,68727262249057),(1138,436892599530430478),(1142,436897547735523353),(1143,136905506873557),(1146,8966176068551893532811),(1147,136905037242576),(1149,15503999142),(1150,15503999159),(1151,133606435250359),(1153,544988887400054809),(1154,101167352037427),(1155,68725987016736),(1156,1099011914909532372),(1158,101709188136992),(1160,12953264273),(1162,16711811217),(1168,73450914556265487358607560),(1171,1121523865061171383),(1174,562985691509047327),(1175,139103993200785),(1177,109413756493959),(1179,1117015867252736089),(1180,50583038287903),(1181,616563959642325039907743424544),(1182,100617193570454),(1183,1121502422705299616),(1188,136904701657304),(1189,127008761127095),(1190,136904701657271),(1193,32989308600351),(1194,136905574113496),(1197,9298276039463033012434),(1201,16712040656),(1205,544988885588344857),(1207,76171292618135405923106970),(1208,1139544312227045589),(1209,297140974715023048830643175458),(1210,851278747542053002),(1211,9298086833846011830353),(1215,101167352135815),(1221,562985691509030944),(1224,481930245407465503),(1225,1008923976020402319),(1226,133605831123122),(1227,8597223194669492920498),(1228,1135035764528775309),(1229,66497229585940075653529739),(1230,15089999657227778498594),(1231,1121529913381945557),(1232,563008782595252253),(1235,1121529913046393045),(1237,136904701509825),(1240,9298280538115193675984),(1242,1135035764461740233),(1243,101167352135857),(1244,1121529913382019285),(1246,1135035757279961163),(1247,563013731270271005),(1248,1139544860908806301),(1249,9335151500556753109024),(1253,58829241442374),(1254,10402545738),(1256,1044962121035997319),(1259,68724979916829),(1260,66498742345056558871937164),(1263,1094477525197996179),(1264,16980582593),(1266,98410317701151),(1269,1094477526137757862),(1272,65289816507427531120648328),(1273,58829241442318),(1275,9187537022178238865602),(1276,1035911484024561697),(1277,977399328988913830),(1278,53331280240666),(1280,1121515618656944322),(1283,9298280542513240187096),(1286,9335119983615564906690),(1287,16711803025),(1289,136904701247569),(1290,136904768684215),(1293,8560284662281073656002),(1296,9335174021314072223938),(1303,963855542610223238),(1304,116009685147786),(1306,9297978721614015414304),(1307,94011465785358),(1310,1058448728716075162),(1311,563016480384614425),(1315,7158165463547868733606),(1316,563000535318700064),(1317,1013431425616593053),(1318,1639378441399312428),(1319,292766414929133593),(1320,122105197422654854925770786),(1323,133605831155925),(1326,4612231017210392879133),(1328,15503851696),(1331,96218408689806),(1332,127558852821167),(1334,123158188392481),(1335,1058470171071824010),(1336,1094478076094660755),(1337,8117414157133615882380),(1338,8597119583838905966732),(1339,127005405601962),(1341,544755278406032920444406988938),(1343,58830046748698),(1345,486447590205251631),(1352,8966135548799832473746),(1353,1040432681274695830),(1356,292766964282294289),(1359,1044962121573064870),(1361,13960159408),(1367,113259361722383),(1368,15503999151),(1372,927847080649941007),(1373,1135043461848514738),(1375,8523413693231168536710),(1376,1094503917571063974),(1377,8486466149785069477952),(1378,1094503917638443174),(1379,12416573610),(1382,1044958822836748464),(1384,139103993397424),(1385,1053944579198673062),(1389,8670987641421523443850),(1390,129205167136943),(1391,136902151110816),(1393,123709286932626),(1394,11745239175),(1395,96768768532615),(1398,1094503917571219657),(1400,1053944579668443311),(1403,127558852591801),(1405,15839207600),(1409,1089973376754573478),(1410,1089973376754573487),(1412,1139547611231748280),(1413,7896161342680993431751),(1414,101167351849095),(1416,76472675504782428916056208),(1419,15637799054),(1420,138555177124016),(1422,53332219781149),(1424,562982392370028573),(1426,1008925627905581208),(1427,16711811248),(1429,1099011914909589718),(1431,123707474706593),(1432,85772310077578),(1435,16711876761),(1437,968375087236792473),(1438,1058473471016042667),(1439,9298276039463032807607),(1441,76171477315285562806436023),(1442,1094477526137757873),(1446,136904701575352),(1448,12282355882),(1451,1040432681274720431),(1454,139103993299132),(1455,1135044011537268920),(1456,136904701567127),(1462,66498447197151379519078544),(1463,101716704370720),(1468,127557241798801),(1470,355825057190502431),(1473,136904701575361),(1475,138555110088899),(1476,1099011913835569335),(1478,127007083331729),(1481,837770698042949747),(1485,16241836119),(1491,4612231004564197179424),(1494,1121530462734844057),(1495,136904701657263),(1496,1121529913650503855),(1497,129757473013905),(1500,9298167905234562187296),(1502,16711876792),(1504,13892968583),(1505,1094498968627724434),(1508,136904701313141),(1510,13960290480),(1514,1134986277444886544),(1518,138544975421470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c58280fb148d 0x10962d1821b034a 0xfce15283f30a9e 0xa1c5828b87148d) (w 0xfce1f9821b034a 0xb6444884190811 0x153c10d83db084a 0xa941f9849b0516)) (q (w 0xfce15283f28813 0x9c4009817501c9 0xeec21282d91122 0x153c10d81a507b6) (w 0x107420483f30516 0x4c3304175854a 0xa2c0ba803301ca 0x163c1a0864487b7))) (q (q (w 0xf6c13881bf142a 0xd0614581750066 0xa2c1a0800d0cc1 0x103422843418452) (w 0xa7417643db8682 0xf6c13881b91632 0xa2c15281750682 0xd062d986f4853b)) (q (w 0x1a4a14ec9e10539 0x23fc35043db899e 0x1d6439d81a30eb6 0x1fdc2b385650936) (w 0xf6c12f86f50ebe 0xa940ba80a7053a 0x5d60ba80a7099e 0xe5c0288b310301)))) (q (q (q (w 0xae4333829d847a 0x84425e43db8562 0xf6c17182e504ea 0xf6e2ca84e306d2) (w 0x9d42398bc9137d 0xf9c4b943f390aa 0x26fc52482130813 0x42c26980a70252)) (q (w 0x1b9c3b386b10e66 0x15bc2bb83f30d3a 0x84413a84730ad2 0xfce42a82c905ca) (w 0x29242cf81f90811 0x42c0958129137e 0xfcc35686970ec6 0x15a42b9856f0592))) (q (q (w 0x9744b943f388e6 0x167c2ce81f907ce 0x1a94239812b0252 0x1baa094c10b0e1a) (w 0x4a415882bf053a 0xfcc38a86d30d12 0x15bc11d8577024e 0x226438541278ad2)) (q (w 0xec444b86290e0e 0x1baa094c705103a 0xfa42338b8908f2 0x26e42ac899f0e16) (w 0x4a628888f70252 0x8ec09481d50e21 0x15dc36985690e2a 0x4a62b9870f0d12))))) (q (q (q (q (w 0x15a438a81d50475 0x15cc38785770da6 0x75624c87068257 0x15dc2b785730346) (w 0x13f41a881d483f3 0x1b4c3888835039e 0x7562b9870f0aee 0x20c3ea823f0445)) (q (w 0x15a438a823b010a 0x1c3c2bb86d30366 0x10041c742238ae6 0x1c1c37b835104bb) (w 0x1ae40ea80690446 0x4642dd870b03f2 0xd2437541d58e22 0x1c3c094812b03aa))) (q (q (w 0x15dc38a86d30d12 0x4a62b485730476 0x115c22680cf0805 0x23dc28884f90b32) (w 0x241c18a86dd076e 0x156420b89b5062e 0x206c5a684df0a96 0x138c42e81c10372)) (q (w 0x1b5c2b486e70b2a 0x8ec26186e30976 0x33e2bb83fd04f6 0x252457686bf1241) (w 0x165406784eb0fe6 0x9ec2b486e70476 0x33e2bb86d707fa 0x6cc4f58b6f0419)))) (q (q (q (w 0x6042b1412b8bc6 0x22e45e18995016e 0x4d20c0c23d11ae 0xecc51e85db0362) (w 0x8f41fe812b0986 0x15645c4412b8476 0x26c47a83af1462 0x1cfc0de8459026a)) (q (w 0x177c1378b450c6e 0xa3c035807913d6 0x130c3d285db0d2e 0x8ec11e857307fa) (w 0x27aa035c069060a 0x7560d6809b921a 0x1ac30c85e30562 0x8f4034812b014e))) (q (q (w 0xf6c33e406b8476 0xff42ef81350bb6 0x4d2095c23b0ad2 0xa3c3b7867d036e) (w 0x6042b485730256 0x4ae1fe823b0b2a 0x4d41088ae703cd 0xb9c028879f0986)) (q (w 0xa3c158876f0cfa 0x27ac453809b04ea 0x6042b485730256 0x4ae1fe823b0b2a) (w 0x9bc0ed8207014d 0x73c04d819b0376 0x4ac1cb88a90562 0x33c11e818100d6)))))) (q (q (q (q (q (w 0x49c2ca823b07fa 0xa3c1fb406b8252 0x1be42b486ff035a 0x1ac2bb86d10ae6) (w 0x11342c9409b8476 0x26c47e40cf8522 0x15dc03586d10df2 0x67c2ce406b8ae6)) (q (w 0x11cc05f8b2113ae 0xff414d85db026e 0x15a42b9856f0aee 0xac409189b68137) (w 0x26c0be82f105ea 0x9ec14588310caa 0x15cc2dd87590232 0xd5204dc3fd0f4a))) (q (q (w 0x108427b84030632 0x11bc2a985ed0b36 0xf3449c845f08d6 0x17642f9860f000a) (w 0x262c52781eb0b72 0x15a42b7857701a2 0x151a002c2b90232 0x15dc2cd87bb03ee)) (q (w 0x15cc3b186ad0ad2 0xa445d6854b0572 0x1e9415080050caa 0x1c9435683fd04f6) (w 0x16ec3ac81190ec6 0x15cc04d870f0572 0x1c3c15c8119053e 0x15cc34b85730136)))) (q (q (q (w 0x213444b8452800b 0x206c5a688c907e2 0x24fc16783388137 0x15cc0028770817f) (w 0xb6406387dc800b 0x29c25a817d155e 0xa1c447841d07ca 0x1264378871b0776)) (q (w 0x9c2063c22902ea 0xa2c1b9802b8056 0x200c25982a48247 0x31c09180bf0516) (w 0x125c24c8296817f 0x2fc06382a50247 0x96012847a817f 0x22e2063c79d0d1d))) (q (q (w 0x4ae00a85fd0606 0xd9c56641378bf6 0xae015826c8303 0x4da0cfc1ab051e) (w 0x53c314405180a2 0x4de0b286690d12 0x2caa0fbc5570a81 0x5ec01a41f980de)) (q (w 0x5ee24c8374806b 0xf62111c2950cc1 0x2f409c428b83ea 0x4e6188874c817b) (w 0x8020ffc35f03fd 0xc2c129420189ce 0x4e61e0813884a7 0x69a14ac3690fdd))))) (q (q (q (q (w 0x221c34241a7810a 0x13ac57b8b08853b 0xafe24b87fe854b 0x22e43fe42d982ea) (w 0x106c3d284c304c2 0x11741e3834d0b9a 0x11cc08589a113ae 0x5f405f87e1087e)) (q (w 0x9860ba849705b2 0xbc6238846d0bd5 0x7be27c81ef1499 0x9840ba84b50211) (w 0xb3c4228b028617 0xa1e143888f0452 0x29fc1bd83a505e1 0x2342178c10b06a2))) (q (q (w 0x18142b384c103de 0xd44178837b0c02 0x18c43a586710e9e 0x5f405f85690e3a) (w 0x9842ca82d9030a 0x14c41858175092e 0xe3c200845e83df 0x1dd4085835105e3)) (q (w 0xc2c0f7867d0ea6 0x5d40be82d9092e 0x5d425a8287017e 0x211c311417d84c2) (w 0x5f4034807900da 0x5d405f818505b2 0x2c8434b40bf883a 0x1a420bec6770ee2)))) (q (q (q (w 0x14b20c2c6970ae6 0x5d420e8927096e 0x2fc27780bf0452 0x15cc00286f8817f) (w 0x10a4140875a82eb 0x7be150857b03ae 0x12a4253846707c5 0x14ec139426187fa)) (q (w 0xca2140c94b0376 0xa844068b61174e 0x4640f785e30f16 0x214440f883702e2) (w 0xff41c98497064e 0x5c624d80bf014e 0x172c3ba82830cad 0xb8c20681d704ea))) (q (q (w 0xff41c9878b0542 0x14442f841ef817e 0x7bc15882b70b5e 0x1bc24d81d30232) (w 0xff41c98497064e 0xd444fe41d3817e 0x1a6432f8687021e 0x5c20f7c68f0d26)) (q (w 0x125c05381ef03a6 0x240c34e41718936 0x197c23482e90d26 0x28fc34e41d38d26) (w 0x125c483869283df 0x74c34f81ef01e2 0x190c24b869302c6 0xa1e3f1868481e3))))))) (q (q (q (q (q (q (w 0x3c414380d50d11 0x58c0e9869f03de 0x190c24b86930cbe 0x74c34f8907082e) (w 0x125c321869302c6 0x2b6c43e820a81e3 0x7be20288b483a7 0xc520dac1b50a51)) (q (w 0x13428f87b50d82 0x16ac190832b15a6 0x87c41581a90a52 0x146c159428789ce) (w 0x1cec47187468567 0xe7c13b84970936 0x1e140dc831714c2 0x2ac405384e7158a))) (q (q (w 0xf4c2a0854b0a02 0xc4c24d808b0a22 0x5f4274408b864a 0x5f60a3854d0ace) (w 0x143c537804900a6 0x11c0be40538936 0x7ec02981e310f2 0x1a742e7868680a7)) (q (w 0x5f632186930d3e 0x5413380270829 0x694398820d148e 0xb5c02980a7043e) (w 0xc3403780bf047a 0xfe411789a70a02 0x22c05e83d30a82 0x14e52b8311132a)))) (q (q (q (w 0x1eba05ec0e30829 0x14e4d3808b00a6 0x22e253839f11a5 0x1c2a133c9a70f5d) (w 0x1a4c3b086f5125a 0x159c160877085b3 0x1df4233808a8583 0x210c2fc84e90582)) (q (w 0x83a045c4cd021a 0xcbc013802d0012 0x22c01980dd082a 0x99c05f823d05b2) (w 0xc4c18884970936 0x265411789a714ae 0xb6280805307a6 0x49409080450291))) (q (q (w 0x192414186fe808b 0x133417581628117 0x6e42d541218296 0x1404029802d11f6) (w 0x256c20788de805b 0x215c26d4053805a 0xc8418a851f09ce 0x14c01688df05fe)) (q (w 0x99e16882ae80a7 0x29da029c0a500a5 0xe12052ca69038a 0x21fc34f42c186c2) (w 0x46437842eb8d0e 0x23340b0430b8d1e 0x52c56f84cc8633 0xc8456f80568643))))) (q (q (q (q (w 0x1e443a40578296 0x1cec3ac86dd0643 0x126c2a8432b8d26 0xce631c8636865f) (w 0x235c095819f0ac5 0x2db45dc412b8f7a 0xbc208854912ea 0x1334044818d073e)) (q (w 0xcac09c834b0376 0x280401c83230b26 0x340628223062a 0xcc029806f0016) (w 0x4ac0e780a7092e 0x13bc0168a6f03c6 0x17fa017c49b0566 0x1fac30488410642))) (q (q (w 0xf5412085488073 0x4e409083368113 0x256c19184050656 0xe4006802f062a) (w 0x78c0e7812b0112 0xacc029802d14de 0x29c24b80330936 0xe641b8952805f)) (q (w 0x1d5c21e816101e2 0x103c111813905ae 0x2a442b183c7080a 0x29c029806f033a) (w 0x126c1598011062a 0xcc016800f018a 0xbc0f081cf092e 0xf1c01c81608113)))) (q (q (q (w 0x4865008a148073 0x51c078803912b6 0x22405f819105ae 0x1bc0e781e1008e) (w 0x3c0628879014e 0xc5427884970066 0xacc016802f0022 0xf1c18c40398936)) (q (w 0x2144078812112b6 0x2fc47a82d7028e 0x3c062887900de 0xc5427884970066) (w 0x126c159802d0022 0xe42878049069a 0xe2c1974047805e 0xe7c24d8aaf00a6))) (q (q (w 0x101420781390fa6 0x4418a84f1014e 0xd3424d82b3005a 0xbc02380390a1e) (w 0x10540e087b88073 0xe44ad8a010b26 0xc54278804701c6 0xbc0048011001e)) (q (w 0x14c01684970066 0x2ee2017c49b0566 0x63400582c5027e 0x77c106808700c6) (w 0x6ec1cf881d0266 0x2c9c02b82d7158e 0x213411c82230b26 0x67418a856309e2)))))) (q (q (q (q (q (w 0x14c01684970fea 0xacc01781d3043e 0xcdc16c40398936 0xa3403f822f02ba) (w 0xbb45238015016a 0x2fc39887bd092e 0xe40d2820d03a6 0x11e24d802f043e)) (q (w 0x1c8439b836f0e09 0x2fc02386ef0d1a 0x126c01781d30072 0x6e44fd402f892e) (w 0x2c6401cc28f08a2 0x1260dc893c808f 0x1044024860d10b9 0xbc016804712b6))) (q (q (w 0x15e0258124808f 0x1fe06280b10f6d 0x22634b85750d09 0x11c3d7822b1631) (w 0x222058c053005e 0x165c2a883391132 0xbc029849b0162 0x14c24b8133008e)) (q (w 0x155c3d7402f808e 0x11e029802f033a 0x17e408681d712a5 0x29c2d782b109d2) (w 0x17e44c8810c8163 0x15041e384e91086 0x14c57880b10b46 0x38e017849b00de)))) (q (q (q (w 0x43618a881d1799 0x2fc037875702e1 0x1cca092c4970066 0x49408687270ace) (w 0x1fc058851f01c6 0xb40378af10066 0x11c24b802f00a6 0x5c44498b108163)) (q (w 0x5740c6807f0322 0x87c11580dd014e 0xbc016806f0092 0x2c41088497017e) (w 0x22cc0884047808e 0xb403780470aae 0x93c38a402d805e 0x1fe14e869c808f))) (q (q (w 0x126c01782c30059 0x155c0f781f6805b 0x235c3d7402f805e 0x2c6017802d00a6) (w 0x170401780530f5d 0xb420880b10a7a 0x207419f83c48163 0xbfc294852d0a3e)) (q (w 0xb445c87ae81c7 0xb60588053005e 0xbe062818d0291 0x194a029c3f10ac5) (w 0x2c636e870b075a 0x201c2b5832911a1 0x1b4400186e2821b 0x4960538079021a))))) (q (q (q (q (w 0xae44b5893b0d39 0xd6434386890c86 0x4ae1ab86930d3e 0x283206cc0d901f9) (w 0x155c45788ef1166 0x3f6016830500de 0x2d44523850315f5 0x4ce10f8305034a)) (q (w 0x4e601684c30f5e 0x13bc07e81b50979 0x4e410f802d060a 0x4fe26187ae8273) (w 0x14ec4424147805a 0x7244f5826d05ae 0x5a409a4161837e 0xb6c16b85031152))) (q (q (w 0x1bc0b08ad10a52 0xdbc07c4161805a 0x5c627484a902d3 0x1e7c0c6c26902fa) (w 0x130c56885290a06 0x6320dac19106ae 0x72427889eb02f2 0x6440b081b5037e)) (q (w 0xb42618305028e 0x4e40198357014e 0x5c41754147892e 0x26dc134853b110a) (w 0x29c2618191168a 0x704108803306ae 0xd5c173804282e3 0x51c108817104fa)))) (q (q (q (w 0xcc01684c300de 0x142a0a3c139092e 0x146c2938797146e 0x8ac2c98aaf1402) (w 0xc1424d82110382 0x5c647784ef005a 0x9d440e86350671 0x10c0b884bd0a5a)) (q (w 0xb426183050112 0x23bc2778139014e 0xbb2021c14701fa 0xc140a380430072) (w 0x146c0904039805a 0x22a021c4ef12c6 0xb9c17289770572 0x7041158b4504d2))) (q (q (w 0x1dc2044c0330422 0x1294303856706de 0x9a40be84e902d2 0x140c04481610f3e) (w 0xcc1ab84c30936 0x29c24b81910212 0xe41cf80430272 0x1eba021c02d060a)) (q (w 0x10c01684c309de 0x22601c839f112a 0x7043d78a010b25 0x146c02180890a5a) (w 0xc1401c839f112a 0x16aa01cc02d0986 0x29c13a81911386 0x229c138853b15e2)))))))) (q (q (q (q (q (q (q (w 0x6b4037804904e6 0xd5c01680390bc6 0x20a2021c49706ba 0x178c0d680430826) (w 0x1b42021c02d0072 0x1b6434286e30346 0x1a24461870a8113 0x486254873a81fb)) (q (w 0x21ea09cc8730fc9 0x18620a3c68f11a2 0xb444e081618a76 0xd6411586c282d3) (w 0x1a4c07881690b56 0xa1c019835700de 0xe401685e3060a 0xcdc05840f1892e))) (q (q (w 0x8ac26f840b169a 0x16ac10881c10372 0x125c1ab84e70936 0x70458487d88163) (w 0x2c41ab84e70422 0xa1c02184970066 0xe401685e3060a 0x14fc12080bc82e3)) (q (w 0x4e415883aa817b 0x21340d780bd0c32 0x38c18a82a509be 0x14b429484f50a3e) (w 0x5a4273849b02e2 0x10c24b80330162 0xe42f18305050e 0xeaa05ec06f005a)))) (q (q (q (w 0x156c2d682b110e6 0x2e34413831511de 0x5a407e80bd0456 0x10c03780f10162) (w 0x178c18282870066 0x2f624b8039005a 0xe2408882011099 0x1bc08688ef0466)) (q (w 0x29c05e80890976 0x13440218305050e 0x126c01c802d0bc6 0x2c409540898a62) (w 0xcc02180bd0112 0x178c1828287092e 0x482044c039005a 0xe7c40e88ef048a))) (q (q (w 0x18d4317822b0a5a 0x1b64383864f04f2 0xd5c044868f0e76 0x139c1438033014e) (w 0x126c01c85e30086 0xe60168305092e 0x1cec327824511d9 0xb3c0b040438d1e)) (q (w 0x49402140898bea 0x75c0a34043817e 0x224021887b0d0e 0x298401980a7073e) (w 0x178c2d584d1050e 0x1bc24b849b0a62 0xc1411182290976 0x88c09f8039005a))))) (q (q (q (q (w 0xe405f802d060a 0xe610d835a805b 0x20dc33382c90e01 0x11602281428087) (w 0x1be1f7877f1435 0x15602a80bf0081 0x2260a587c914d9 0x1a72058c21f164d)) (q (w 0x9d459d86430506 0xb442ef8458817b 0x226044815c81c7 0xee403084990581) (w 0x3f6240818081e3 0xec1e1803d0192 0x138c0378a14807b 0x1bc503410d8d1a))) (q (q (w 0x2974344406f89c6 0x1a7434f865f017e 0x49610f86828243 0xfac11e80bd07ad) (w 0x152c34386131712 0x494053859d10b2 0x197c34482c904ea 0x1a6c43d83250d3e)) (q (w 0x1f7c525810d0242 0x2f605f84610d1a 0x14441088bb302c9 0x4362cf82e105c6) (w 0x1a7c32f86890592 0x118434687df1496 0x1fa05ec0bd017e 0xb2408682751156)))) (q (q (q (w 0x1f7c34f846105ba 0x2f43468a4b0cbe 0x1a343ef85b6817b 0x2f605e8689064a) (w 0x98a086c4970081 0x1f7c05e869b00de 0xa445d6406f8d1a 0x1bc24b8184817b)) (q (w 0x48653f874e80df 0xaa2095c5fb0555 0x199a05cc2ad0172 0x102087c10b021e) (w 0x8ec20d871f01ea 0x15a419440f5892e 0x29c09ccaaf0406 0x604108821f0456))) (q (q (w 0x126444a85a101f6 0x3d4256848308fe 0x229a09fc49700aa 0x2e240d683d7016e) (w 0x11fc48485e30f56 0x3d41e8813f092e 0x168444a40f58956 0x12b408484ad01ea)) (q (w 0x25fc051801481eb 0x7ac19a822f0bb2 0x23043c582e50b66 0x1d9c399867d056e) (w 0x454087827d0116 0xa0c13f827904ea 0x1f143b285d88117 0x9b40728a310146)))))) (q (q (q (q (q (w 0x7ac19a822f12fe 0x23043c582e50b66 0x28842e540a3856e 0x3d437786fd027f) (w 0x19b409f867a828f 0x43c07a81470146 0x22c13f8279022a 0x4fa051c275092e)) (q (w 0x28c07a86e50dae 0x125c13a82790116 0x19f414486fe8117 0xac441c80e70ad2) (w 0x15407a808b05c6 0x1542b78115092e 0x113c3f3408b892e 0x125c02a808b0147))) (q (q (w 0x5fc2b986548117 0x15a42bb865b0c8e 0x22e24b808b00aa 0x43e24b823b00a9) (w 0x60209fc3bf0191 0x51e10f8af10fea 0x1c6c37788190e55 0x4fc108813882c3)) (q (w 0x51c05381610302 0x144428c851f0ab6 0xb542d785ad01ce 0x125c02a80f50932) (w 0x322045c10f0116 0x5fc3ff40c98786 0x22c09cc1850fd2 0x125c09c408b892e)))) (q (q (q (w 0x25c444b810882cb 0x225c44a41098a32 0x2cbc17741698b46 0x22c114808b05e6) (w 0x2fc3fa855b02d2 0xc5c57b41698116 0xe7c25a827705ea 0x29c1148a6109ce)) (q (w 0x2fc0ce84c30072 0x5c408485e282e3 0x2fc0ce87f502ca 0x29a0b8c08b02d2) (w 0x146401c874106da 0xac40b8866f0de2 0x5a42d485ad033a 0x22c05f80f50932))) (q (q (w 0x2fc5cd403982ca 0x22c24b803900aa 0x22e169822c8073 0x9c20b4c2270c49) (w 0x2920b8c1ad0502 0x13f427c83290976 0xcd43ba81e906a2 0x1ccc0d681710876)) (q (w 0x14443d582970f4a 0x15a42d785ad01ce 0x241414f40a580aa 0x1eac3d28119035a) (w 0x13ac1f685e281cf 0x5c658480fb1212 0x9d4073855704d6 0x55c05282b105c6))))) (q (q (q (q (w 0x22c05181650932 0x3d402a810f0072 0x5fc32d408b892e 0x15a404586470caa) (w 0x22e24b80550ae6 0x29628c89710601 0x125c02a85770115 0x15cc0bf86f88117)) (q (w 0x125c02a85770da2 0x22c02a87fb0116 0xec07f408b892e 0x52400780b300c6) (w 0xc4c06180450286 0x242022c55f1112 0x12640b0851f112e 0x16b42ad85af0a22))) (q (q (w 0xe407a808b02ee 0x6a410f8ad28123 0x2a42048c091014e 0x126404884c3025e) (w 0x2c440608ae3092e 0x156c01c808b02ee 0x1143d280f50b5a 0xe404581770b5a)) (q (w 0x1cca048c49701ea 0x147409f80c18ad2 0x22c24b805501ea 0x51c0b080a681cf) (w 0x15a07fc511027e 0xe0c04c814514e6 0xec07380ff06fa 0x16b4022855b0122)))) (q (q (q (w 0x5dc07a84990b5e 0x137a022c0390116 0x7140dc80578442 0x242404c80a10bc6) (w 0xc3c189837d0706 0x12642d180fb0192 0xe40bb80f5092e 0x1522048c08b0076)) (q (w 0xc0c34686ef13ca 0x13c1c240e7860a 0xefc03080f10132 0x2444b880e7027e) (w 0xac401c817701ea 0x39c084808b0076 0x3d41de404f8562 0x24601c808b02ee))) (q (q (w 0x1ff42b48a830d91 0x944053851100aa 0x1b40b9828b0976 0x3c62918525073e) (w 0x3c431389910fe1 0xfec1e38139052e 0x156c4b880c3014a 0x2442588897076e)) (q (w 0x3d424c80e7009e 0x114158808b092e 0x56c31240398072 0xe411d40458da6) (w 0x22a01cc49700aa 0x10201cc0390496 0x13bc027ca150476 0xd3a045c3d1092e))))))) (q (q (q (q (q (q (w 0x155c0b840918b12 0x13ac03240e7892e 0x110c073806481e3 0x132207fc091092e) (w 0x7d41c0844b0a3a 0x3c4224849901fe 0x125c048844301ce 0x39e0d6802a8123)) (q (w 0x22e045809106bd 0x4da048c4970836 0x2012064c1150192 0x29624c80a5060a) (w 0x1e92060c0c10e3d 0x125c04587ab11fa 0x28e051870881e3 0x178c05181d50f55))) (q (q (w 0x29406080c901e2 0xac4048808b092e 0xe416780f505a2 0x3d45ae80a384a6) (w 0x32604587aa814b 0x3c611e812b0f19 0x1eaa064c4970191 0x70457340f5892e)) (q (w 0x8c407880e308b2 0x304064823d0f1a 0x22c04880a3014a 0x190a01cc039092e) (w 0x1c1a045c69d0846 0xb43d24091818e 0x14c444e40a38a12 0x1efc1be88c8814b)))) (q (q (q (w 0x326561838e818f 0x322071c7b51479 0x1a12064c71106a2 0x3c0624045808a) (w 0x3fe27189d081e3 0x426015824904d9 0x642087c0bf06ad 0x832095c0bf0932)) (q (w 0x6c4042812f843e 0x4e605f87d5026f 0x4ae09c812b014d 0x1e9209cc4e713a1) (w 0x1a7209cc139033e 0xd0209fc65b02ae 0x10e4288043094a 0x4220a1c1370065))) (q (q (w 0xbc02141098016 0x15641bb82d7091a 0x22541bc84171612 0x283c22884ef042a) (w 0x8bc1ce81ab0212 0x2fc4bf8933161a 0x24005812b0272 0xbe24c8143021e)) (q (w 0xba021c17500a9 0x186a017c49b051e 0x64c254841f0f06 0x4ac01783b5073e) (w 0x4e402a80090016 0x50c0878137014e 0x192084c4990936 0x4ae20b85910ab2))))) (q (q (q (q (w 0x4ac25485730eb1 0x43c1d8810904ea 0x126c09c80550286 0x3fc006802f073e) (w 0x243ca402f8932 0x42609981e281ff 0x22e45e180b702cd 0xb402c40b7847a)) (q (w 0x4ae168879e821f 0x1a0a099c31b0485 0x2b140e281378392 0x50e21b831f0366) (w 0x82402681091295 0x6cc21b81430d06 0x1f02084c0bf0d72 0x42426484d104be))) (q (q (w 0x42605f880f017e 0x50e384828f0545 0x1f5411f802d16ae 0x2fc35c80850106) (w 0x1cc404340838212 0x1ae40e48833004e 0x1ae409280bf0106 0x1ae40d9812f017e)) (q (w 0x89435c4083817e 0x50a0a2c083017e 0x1e1c3ea823f016a 0x20c0a28683009a) (w 0x1c1435c81b30212 0xb40e84083817e 0x1c4205ac0bf0e2a 0x134412f8ac50006)))) (q (q (q (w 0x6b44f586eb0a62 0x2ae405f80830d12 0x2fc00780e5153e 0x13ac0e680210106) (w 0x860d680b5051e 0x253401084fb0135 0x2fc38280b5051e 0x26e56080588043)) (q (w 0x2d623184650ff1 0xd8a033c0670ca5 0x12cc5c14109817e 0x2aec02c414395be) (w 0x51e2a48058828b 0x1620a4c2290305 0x265402c41618a86 0x5c64ef805882cb))) (q (q (w 0x456193824b0229 0x1ffc01185690659 0x4561938115092e 0x5ce0c880830e1d) (w 0x5d638487e70ae6 0x1d1c33781270e71 0x49c239812082ef 0x61c05341218216)) (q (w 0x5e624c802d00f2 0x1d542b9877105e2 0x48412b87e1137a 0x5dc01c802d0216) (w 0x45401684990072 0x5e412e83908243 0x15dc03583510cca 0x10fc338867f0cf2)))))) (q (q (q (q (q (w 0x4540bb81210bb6 0x48601c8499005a 0x197c34881270d3d 0xe401681150242) (w 0x49e10f83c88243 0x200a0bbc02d04f5 0x27ac13780b3068e 0x28bc0b340b3847a)) (q (w 0x25bc1b580b30522 0x4540bb87a50086 0x2982059c039005a 0x139c562828b0372) (w 0x2cc2618499005a 0x10640ae402d8242 0xca059c49f02c6 0x12c459b415d9326))) (q (q (w 0x5de29d899682c7 0xdfc5b680f100c5 0x4c566406393b2 0x34c5e141798382) (w 0x12b424b8a7b054e 0x4456640d3896a 0x5e406280d282fb 0x58c03182d702fa)) (q (w 0x17940168039095a 0x161c1e181c1096a 0xedc25883450ab2 0x125c0e4804e80c7) (w 0x12c45de80630962 0x187c0ab861a809f 0x5ac0ad864280c7 0x13c3ff406380c6)))) (q (q (q (w 0x9d45ab40c5892e 0x8bc05387bb0f4a 0x46415c88bb1532 0x34e05f80550252) (w 0x154069815b0545 0x3143f08285017e 0x1ff424b8039009e 0x125c3d58497009e)) (q (w 0x13c3d540d3809e 0x13c0914129892e 0x125c027841a8247 0x4d44cd88a882c7) (w 0x96c06d80d70bfa 0x12c425688970186 0xe40278b87096a 0x34c05b80bf005a))) (q (q (w 0x30e0b18129092e 0x36e05f82a30e11 0x1d3a0b1c4970509 0x2dc03584c304ca) (w 0xa6c3d2841b0fc2 0x18c0698163017e 0x13c094812301b6 0x30c01c8497073e)) (q (w 0x2dc020404f818a 0x130c20d40c380aa 0xf0c02740c58f4a 0x34e2a08058809f) (w 0x16206dc54500b1 0x14c42b041238986 0x58e3da80588253 0x1620b5c5310991))))) (q (q (q (q (w 0x8f402c41798aae 0x6062ac805882fb 0x1620c1c24100b1 0x14c42634185847e) (w 0x6364ad8058830f 0x1620c9c8a700b1 0x26e402c419d87be 0x6c63c28058835f)) (q (w 0x1620dac49300b1 0x29c402c41c99212 0x74659f8058839b 0x1620e9c92100b1) (w 0x1e7c02c41d58bbe 0x78e4f5805883bf 0x1620f4cb4300b1 0x2c2402c41eb970e))) (q (q (w 0x7d65d8805883df 0x1920fbc5310835 0x14c428440658a62 0x82629885808403) (w 0x162110c5310a19 0x1da402c422d846a 0x25629880948463 0x162119c3dd00b1)) (q (w 0x116402c4235855e 0x8f63fa80588473 0x16211fc8a900b1 0x44402c40fb81f6) (w 0x76e0ed80588223 0x16211dc5310475 0x14c45af41f983f2 0x62629881888483)))) (q (q (q (w 0x1620b3c16700b1 0x9402c405180a2 0x9161338058804b 0x162124c3d100b1) (w 0x38c02c412b8256 0x2de05b805881c7 0x162010c02100b1 0xb402c41218242)) (q (w 0x5de0bb8058805b 0x1a5a02cc0c300b1 0x5bc03340c38ada 0x10e42b7804080cf) (w 0x564342416f812a 0x191c4888624849f 0x1994342814d029e 0x1b4c0a88684829b))) (q (q (w 0x1b4a0a6c665029a 0x52c3e4414f84aa 0x53e019814f02a3 0x5340a7822b0079) (w 0x11201ec6d70296 0xf60a7803d0292 0xf82022c0bb15c5 0x1a140ab86d3038e)) (q (w 0x1a120a7c03d0c8e 0x1eaa128c6d302ae 0x28403084310896 0x52c36b814f009e) (w 0x89c128414f829a 0x53e01e8647029e 0x53c31281550d09 0x1b4a0a7c03d0c8e))))))))) (q (q (q (q (q (q (q (q (w 0x191c0ab815502d2 0x3f20b4c685007a 0x18941e184b9090a 0x5340a586d702aa) (w 0x5a4342803d0c8e 0x93c36e40fd829e 0xf601e864701fa 0x2b3207ec56f0219)) (q (w 0x21a4063414d8372 0x444374827b0572 0x112422584431496 0x31e07e803d0dae) (w 0x6bc27184c51699 0x1b5c36980c704f6 0x2b32063c0fd0da2 0x10c0d784e30452))) (q (q (w 0xf436b80c713c2 0x4343d4849701fa 0x9ec4d5806a818f 0xf401c804f0dd2) (w 0x125c07ec0410536 0xe8a063c0f5018e 0x1b8439040f5809e 0x102086c00d0022)) (q (w 0x1b5c2b780951402 0x241c12386e88223 0x105c0a084a9073e 0x4440b786dd007a) (w 0x28d436e4111812a 0x5a61cf8260829f 0x18ca0b7c1910105 0x1c2c32986dd0fda)))) (q (q (q (w 0xa54052416d82da 0x4c07240a5870e 0x1b843eb4191801a 0x1ff203eca6d00fa) (w 0xc0c00a41af8e06 0x91e28888e2844f 0x1c72127c5770081 0x9462b88577021e)) (q (w 0x29a2129c49b0e39 0x9562738a77167a 0x1c6417c82f716f9 0x1b5409188fc84af) (w 0xbe427f425b84a2 0x97612d872905fa 0x2b1c0924261839e 0x8fa092c2510daa))) (q (q (w 0x9740eb86ed139a 0xbe413081250d76 0x1ca412886d505f6 0x15cc392412584b6) (w 0x496087871d024a 0x75e092856d0e49 0x95c129823b0249 0x299c315423b8d16)) (q (w 0x1c641c7806d00d2 0xbdc2b7871d0936 0x6cc345812505f2 0x8ec35d82510daa) (w 0x6fc0d8412583ae 0x101c585409b8136 0x125c2c281d28363 0x48c0d880d3033a))))) (q (q (q (q (w 0x2522069c0390136 0x74a069c0d30246 0x1264188810f09ce 0x6740878b0a8363) (w 0x6c401c809b01a6 0x20fc1a1814c81a7 0x6c404d82ff0246 0x26c24c80d28137)) (q (w 0x237c45889488137 0x2400783d7031a 0x26c0f3400f8932 0x47a007c00f0352) (w 0x161c1c040d38462 0xb424a87db0ac6 0x7e42578499021e 0x2afc00781710612))) (q (q (w 0xc0c1eb80450016 0x26c0878499036a 0x3c4d8818c801f 0x3e0da804f0136) (w 0x1162b8810f02e9 0x43c369856d02e5 0x332022c175008a 0x4ba065c1250196)) (q (w 0xa3c12040cd8352 0x43c24e411f89d6 0x64c27d87a4825f 0x67c0e881ab0246) (w 0x4d411381468247 0x46e0be811d0236 0x843ff862d0509 0x178c0c980970466)))) (q (q (q (w 0xa340e081c7014e 0x48c56381d10356 0x46c01281d5033e 0x4ac158812d0262) (w 0x52010c11d03be 0xe8a04bc1e10356 0x46e277804f13ee 0x164c25c84f31495)) (q (w 0x47614c802d089a 0xcc027844d0bca 0x18a40aa86888247 0x1c3a031c0630c96) (w 0x1842b9809900ae 0x8c0a587050896 0x15e2248499009e 0x276416b802b0fd1))) (q (q (w 0x55c346844b00c2 0x7040dc806300ae 0x110c25581c50386 0x15e01c814b105e) (w 0xb5c01585770079 0x1934225806113b2 0x20bc255844300ae 0x8c0a581b90382)) (q (w 0xaf202bc0630072 0x1934027844b00c2 0x9c02e808c8133 0x13cc1a5809f0142) (w 0x6042428a4b007e 0x264013c8b50972 0xb424c804f0c9a 0x126402780268133)))))) (q (q (q (q (q (w 0xdc45884de804f 0x1c3c0508a75037a 0x9c225857300c2 0x8c0a581570e0a) (w 0x1264087802d009e 0x3c401a412b80c6 0x27401b808d0096 0x110c22580610142)) (q (w 0x264095868d004e 0x1264016806300ae 0x17dc0a5810f009e 0x1932013c5f706ae) (w 0x27e201ac68d11b2 0xb5c40480c90ae6 0x2744ec81bd00d2 0xd422580610142))) (q (q (w 0x87457288b10316 0x12ac22180630122 0xe40278499005a 0x43c011814b06ae) (w 0xd6a01bc0270bee 0x4f40fa8baf046a 0x13cc1a580a10666 0x12145258ae5007e)) (q (w 0x12e44178063006a 0x43c0278499005a 0xd5c45a81810296 0x9e2fb8027006e) (w 0x2b9c0ae807d010d 0xd6019804d041a 0x1c14050815b0c29 0x1bc09d800d0022)))) (q (q (q (w 0xd402784b9023a 0x4144f88103015a 0x60427981cb038a 0x22d42f288030b26) (w 0x9c14c814b021e 0xebc009810c801b 0x87401d8081013e 0xcc0a5812f0112)) (q (w 0x111c22680330de6 0x360a58027001a 0x7bc22381e50391 0xa64087824902f2) (w 0x10c05b827a8023 0x4410f8b18804f 0x8f425e40118066 0x83410581ef034a))) (q (q (w 0xcc0088299162e 0x441ca80b08023 0xcc10f8033025e 0x178c01340118496) (w 0x9e0878039001a 0xa3c0d6842d09bd 0x93c063403589d6 0xb40878499006a)) (q (w 0x50c13d4027804e 0x9e0878027017e 0x78c020857701f9 0x266401689d905ae) (w 0x12cc255844311c2 0x6e40e081c50b26 0x13c01c8011004e 0x1ac2174027821e))))) (q (q (q (q (w 0xe4013809b000a 0x1c7c08d4005801a 0x1ad40878027000a 0xc342294005809e) (w 0x8a406a884d0446 0x9e0028011021e 0xd611681e503dd 0x8541cf84a90151)) (q (w 0x5e41248417001a 0x440028035051e 0x2c9407d88ad021e 0x44087824902f2) (w 0x105c0a74035800a 0x3408780410aee 0xb3201bc035000a 0x9c40df858f0302))) (q (q (w 0xa3c0c280e50092 0x4bc017810f0022 0x12f2017c037000a 0x1e340df81b90322) (w 0xa3c01a802f04da 0xbe0878011006e 0xdf40ff403788a2 0x22f413d403f8746)) (q (w 0xfc2c983150376 0x43c11e84ef0746 0xe8a025c8b50302 0xdc087804102d2) (w 0x340088035005e 0x2b740b680a6801b 0x164c0ff881d0a42 0x1c8427783a3007e)))) (q (q (q (w 0x60401b804b001a 0x9c01a802f116a 0x360878011000a 0x19c2528011926e) (w 0x127c05f810f02de 0x43c008402788ce 0x28540df802a805f 0x17c3d94035851e)) (q (w 0x2804219848b05a2 0x18240df85930482 0xa3c0cf802b049a 0x1be433b872706ba) (w 0x50434b81190216 0xfe08380650402 0xc1a003c125000d 0x4942f5404b824a))) (q (q (w 0x15e09287f8809b 0x16c202fc1250bd9 0x49403a4061824a 0x19e092818e80c7) (w 0x2d2037c1250485 0x4940994075824a 0x86010823e80fb 0x206070886b00a1)) (q (w 0x1e24253846500dd 0xf62b8803c810f 0x76c04b812303d1 0x1cdc0f1826f1096) (w 0x1974146802102fa 0x1c5c0a58157022a 0x2040c94089817e 0x2fc38b87e10376))))))) (q (q (q (q (q (q (w 0x206147870104ea 0x81c03c8b790e8d 0xb6c31f8021039e 0x66c0dc81bf0c5a) (w 0x1c5c158808103c6 0x23614d80a7017e 0x5f40ea805104dd 0x14614d808d0102)) (q (w 0x78a040c29b0101 0x1a7c0288081034a 0x144044869e80a3 0x2c340e08aa280a3) (w 0x83c1944081809e 0x7dc2b4809b0542 0x20424b80550012 0xae415f8119036e))) (q (q (w 0x15405f82a28103 0x2043f04089892e 0x1ff424b80390112 0x32040c0a3092e) (w 0x20424b80550ade 0x125c0cf81f68103 0x943d040898102 0x22404081b703c6)) (q (w 0xb404d802103ce 0x20400480bf0112 0x178c03280b68013 0x140c0e0852a804b) (w 0x78c05b802d0042 0x2fc014802500ca 0x240408497009e 0x940b38080804b)))) (q (q (q (w 0x26004849700ca 0x171a012c21f04a9 0x1f32014c0150bfa 0x18242b9856d021e) (w 0x141434240298052 0x104c26f80c28103 0x4bc02481b9038a 0x190a044c4970936)) (q (w 0xb9c040807f0f86 0x8440e282290d12 0x125c04481c10d26 0x4bc174826280ff) (w 0x129a040c4970936 0x125c349808117ba 0x1a742b686971426 0x125c097807f0aca))) (q (q (w 0x49c36c407f8936 0x125c09785710442 0x662040c49b0e36 0x1a9c39e8a4f056a) (w 0x1bc42b886d901ee 0x29c09780330c9e 0x125c24d873b0102 0x23610888c88113)) (q (w 0x117c198846506a9 0x18c1e782371272 0x1c40fe80890bde 0x15c436c80f70d4e) (w 0x4bc03f86f10616 0x126c39d8081014e 0xe7c0434063892e 0x1cf4109808d0b72))))) (q (q (q (q (w 0x9d45c940718d4e 0x1c410282e70336 0x1b6407b8063149e 0x1bc410485710442) (w 0x29c39d807f025e 0x125c04080330c9e 0xa3c07340638936 0x4bc104806300e3)) (q (w 0x4bc11084970936 0x1b62031c49b092e 0x126c09780630ae2 0x44c0304063892e) (w 0x8041158a608103 0x125c24d812f122a 0x1c6038817e8113 0x22428a8bd50c6e))) (q (q (w 0x126c097856d094a 0x2d840244089892e 0xe7c04440499192 0x236038811e8113) (w 0x1fc30b80890951 0x85c02d408980c6 0xc740188093011e 0xd4c02b85bf0bd2)) (q (w 0x23941c682bb010e 0xff41d3806d02a6 0x4bc2b6806300fe 0x125c05f80450936) (w 0xc6044842b084e 0x61c3b887c70ed5 0x2d5c11780aa80af 0x844173827501d6)))) (q (q (q (w 0xd3402b81b3041a 0x1841e7845f1396 0x1e403980a700fa 0x1d4232846700d2) (w 0x20202dc38d0856 0x17a418e805b022e 0x14da02dc42b00ea 0x9fc5ab8555045e)) (q (w 0x81417380a704ea 0x1a609b883280c3 0x81c5288a4f03b1 0x84403480a70426) (w 0x115c0ca805700c2 0x27cc18b801d069a 0x403b838d0716 0x1142b2856d00b6))) (q (q (w 0x4bc03f8063017e 0x119c1fe84970936 0x1d42e985e7009a 0x10ac232804b0c16) (w 0x1ac2000c089084e 0x435986ad00e2 0x4bc2b2856d08ce 0x625384970936)) (q (w 0x14cc1a6806700ad 0xfc22d8a7f08ba 0x24bc07c401d8ada 0x3a4024863d0eea) (w 0x125c24d812f0aca 0x116c53f853300ce 0x128400e839f0062 0x224213842b0002)))))) (q (q (q (q (q (w 0x125c24d812f00c6 0xb9c1038218807f 0x12e0cb827f03b2 0x1a0c27182250c79) (w 0x7cc2cf40579066 0x29244ce819905ca 0xe3c1a8804a80b7 0x9640778019002e)) (q (w 0xb9c17181f10596 0x294434180a6802f 0xc5c00f40198422 0x80c05381a100ae) (w 0x66400c82e503da 0x5c13a827f01da 0x32c003807700b6 0x46408b81130216))) (q (q (w 0x15c42b6801d007e 0x2fc02280310aca 0x125c24d812f00fe 0x10ac213804d0942) (w 0x17842eb85d50ba2 0x18c00083a100de 0x12435840078112 0x41cf80070d5a)) (q (w 0x126c09785650ada 0x91c3744001892e 0x152c0e083890f7e 0x2540a08955169a) (w 0x4bc2b880010222 0x2e4a000c4970936 0x126c09781b30056 0x2343b34007892e)))) (q (q (q (w 0x1b7c2b687630aca 0x126c09780010ae2 0xa440034001892e 0x902003c4970066) (w 0x125c24d812f09c6 0x1c432e40178b2a 0xa3c0008007002e 0x662b68654802f)) (q (w 0x1f3c20a87350311 0xa443cc87c30882 0x5c00c803301ba 0x424b849b025e) (w 0xd742b2865a802f 0x125c24d812f002e 0x15c432340178002 0x44436781408033))) (q (q (w 0x126c09780950ae2 0x400b8019092e 0x624b849b025e 0x1d642b2808d0ebd) (w 0x125c24d812f0ada 0x15c436e40178002 0x125c24d812f002e 0x2fc01e40018002)) (q (w 0x1c3af401786ae 0x15c42b287590dba 0x4bc00080170ada 0x1b82003c49b092e) (w 0x5e0198a6d15ca 0x17403d803b06e1 0x29b410e832714da 0x1f2424b80330002))))) (q (q (q (q (w 0x125c01980010296 0x760a880328033 0x6400b803b01b1 0x1c00e8a6d064e) (w 0x4ba00bc001092e 0x126c24b80198aca 0x11c148803c803f 0x4bc00e8017003e)) (q (w 0x5e00084970936 0x6432d81590d39 0x126c24b83570166 0x600b80070002) (w 0x17a003c13f0e29 0x4e407f40178b72 0x105c1d4849c8033 0x41f18001126e))) (q (q (w 0x105c45a401d8ca6 0x167200fc001126e 0x24dc50787570562 0xc4c2a5849d0002) (w 0x7c09483f507f2 0x165422d810b0c82 0x19441e5801d08ce 0x88c00086530c86)) (q (w 0x76000864d126e 0xba00fc0bf00d5 0xd402a401d803a 0x24dc00e841f0082) (w 0x1d2200ec4170002 0x44000801d0ade 0x40fb40118002 0x4420b80f4803b)))) (q (q (q (w 0x21aa017c01d0057 0xb438482390506 0x1d4c02a80bf0012 0xbc0f580010082) (w 0xe42018c0110072 0x1e941ff809b06ca 0x22c01780010cd6 0xd600884990e8a)) (q (w 0x108c01c801f0ef9 0x108c01a87a90536 0x7e01580110062 0x1944018c5690cb5) (w 0xac00f80358002 0xee05f87a8803f 0x7c0118423000e 0xbc002403d8002))) (q (q (w 0x8c0188011007a 0x160158001003e 0x19c2008c2d10471 0x9c3aa8011163a) (w 0x4bc34881390f46 0x15438f8753000a 0x5ea00fc01d0002 0x1a0c138826d030a)) (q (w 0x3143c885bd035a 0x6a013c0010f4a 0x29c0d7832905be 0x6e35887670ffa) (w 0x2a4c5ab818501c9 0x9d4013801b0032 0x6600087a504be 0x3cc15a833b002d)))))))) (q (q (q (q (q (w 0x118c527801905c6 0x46423c84a908ca 0x15cc02287670d62 0x1400085690ffa) (w 0x34400e812f017e 0x43ff4017803e 0x144008867c8033 0x2fc2b4806b163a)) (q (w 0x4e405b83050536 0x40978019002e 0x1600f801d000a 0xd5c00280010fed) (w 0x1600087ab017e 0x1594008c09b0f49 0x142b780010ea6 0x6e2b9876e802f))) (q (q (w 0x1400080170021 0x4840af80208023 0x1d3c05f856500b2 0x1043a980550e72) (w 0x15bc00bc4990002 0x134a00ec0050022 0x68c17280a70422 0x7a437f401f8572)) (q (w 0x1df43ba81eb003e 0x1eec035401f8dce 0xe43be801f04ea 0x1c5434e84990e8a) (w 0x6c00e80070aee 0x1400880170ae6 0x1400880170076 0x1400880170ad2)))) (q (q (q (w 0x424e4005806a 0x138c4fb8a14800f 0x46000871f0082 0x104032808d0009) (w 0x1200bc0010ade 0x31c0164005801a 0x1600b80048037 0x37a00bc00100c9)) (q (w 0x94019401d82d6 0x14019801d000a 0x7da003c017000e 0x15bc00380010022) (w 0x7da008c00100ca 0x126401c8001014a 0x194008816b000e 0x242ee40078002))) (q (q (w 0x12004c4990002 0x35c01440118292 0x1419e88530e62 0x760028033002f) (w 0xcc066839b1055 0x7e003812f000a 0x9600087a900a9 0x1c006401d803a)) (q (w 0x1c006801c804f 0x2ec2d180da803b 0x38c0b1880b05b6 0x2141cc80b9002a) (w 0xc142f181dd0416 0x52014c88d000e 0x512015c0010182 0x5841d888950b46))))) (q (q (q (q (w 0x4c0c181cd02ca 0x223410f81a70056 0x223401480d3000e 0x140198007025e) (w 0x1c006801f003a 0x21409a80e28053 0xbe18285e30416 0x22340068bc10055)) (q (w 0xcc003801d025e 0x9140a2402b800a 0xac00580130306 0x4bc006888d005e) (w 0x7400f8029000e 0x12005c0050066 0x14c0804013858e 0x2ec05781bd01b6))) (q (q (w 0x178c51e88091662 0x69c00a8163028a 0x34149821b03d6 0x1c097801f111a) (w 0x2c00980010212 0x2e0028033003a 0x92009c22515e1 0x68c3ba4015802e)) (q (w 0x12642b482970ffa 0x26c268800100aa 0x29c12f80070016 0x1ea400087ff002a) (w 0x6a00ac00100aa 0x3400a40178aee 0xe40008043000e 0x5c020400d8016)))) (q (q (q (w 0xdc14681e8802b 0x2c04d8039000a 0x400a801b800e 0x56003800b001a) (w 0xc142f181e1116d 0x405b817d0042 0x9ec00ec007000a 0x54006802d0002)) (q (w 0x2a006c0070016 0x3600680118022 0x4a00ac01b0039 0xa1400580070136) (w 0x7ec041815b0002 0xa440bb4013801a 0x2400980bd019e 0x260058007000a))) (q (q (w 0x340118007002d 0x1dd2009c00b0002 0x1c2b487fd0006 0x1e4000800d0046) (w 0x26c12f84d1014e 0x4c00480070016 0x2c24c8001052e 0x12e40bb800e8007)) (q (w 0x113405e80cf0522 0x1c00280130006 0x52c0058039009e 0xe01380a3001a) (w 0xb40018015002d 0x34011800b000e 0x4401380190002 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h59 h64 h79 h84 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u59 Z2184 59),Z3773⟩,⟨Z336,Z1407,Z2368,(R Z3961 u79 79)⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),Z2732,Z4064⟩,⟨Z821,(R u98 Z1948 98),(R u59 Z3081 59),Z821⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2232,Z3898⟩,⟨Z405,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2446,Z3983⟩,⟨(R (R Z667 u79 79) u109 109),Z1780,(R (R Z2804 u86 86) u114 114),Z4086⟩,⟨(R Z939 u20 20),Z2013,Z3220,(R Z939 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),Z1280,Z2259,Z3918⟩,⟨Z486,Z1512,Z2512,Z4023⟩,⟨Z719,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4109⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u120 Z2056 120),Z3488,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z288,(R u59 Z1345 59),Z2329,Z3941⟩,⟨Z558,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2646 u119 119) u123 123),Z4044⟩,⟨Z789,(R Z1904 u109 109),(R (R Z3016 u90 90) u114 114),Z4140⟩,⟨Z1069,(R u34 Z2128 34),Z3604,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),Z2200,Z3823⟩,⟨(R Z350 u79 79),Z1426,Z2374,(R Z3966 u79 79)⟩,⟨Z621,(R u98 Z1730 98),(R (R Z2748 u119 119) u125 125),Z4068⟩,⟨(R Z826 u79 79),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3113,(R Z826 u79 79)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 (R u84 Z1226 84) 120),Z2240,Z3903⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3995⟩,⟨(R Z694 u142 142),Z1791,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4093⟩,⟨(R u84 Z950 84),Z2026,(R (R Z3224 u125 125) u128 128),(R u84 Z950 84)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1286 u81 81) u90 90),Z2266,Z3924⟩,⟨Z512,Z1516,(R (R Z2539 u81 81) u114 114),Z4029⟩,⟨Z723,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z4115⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u45 Z2065 45),Z3495,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨Z300,Z1375,(R u45 Z2333 45),Z3946⟩,⟨Z565,(R (R Z1632 u64 64) u160 160),Z2681,Z4049⟩,⟨Z793,(R u34 Z1916 34),(R u63 (R u59 Z3024 59) 63),Z4151⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2145 98),Z3637,(R (R Z1074 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1182,(R u111 Z2209 111),Z3854⟩,⟨(R Z377 u136 136),Z1430,(R Z2378 u109 109),(R Z3970 u79 79)⟩,⟨Z630,(R u98 Z1736 98),Z2753,Z4074⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 Z1986 111),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z146,Z1236,Z2250,Z3907⟩,⟨(R u65 Z440 65),Z1500,(R u111 Z2466 111),Z4013⟩,⟨Z705,Z1796,Z2912,Z4099⟩,⟨Z960,(R u120 Z2043 120),Z3317,Z960⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2270,Z3929⟩,⟨Z519,Z1536,Z2594,Z4034⟩,⟨Z780,(R u45 Z1866 45),Z2978,Z4121⟩,⟨Z1025,Z2088,Z3506,Z1025⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),(R u45 Z2338 45),Z3950⟩,⟨(R Z588 u140 140),(R (R Z1655 u95 95) u128 128),(R u120 (R u84 Z2692 84) 120),Z4053⟩,⟨Z797,(R u34 Z1924 34),(R u63 (R u59 Z3031 59) 63),Z4157⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3668,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1205 u20 20) u56 56),Z2224,Z3868⟩,⟨Z401,(R u84 Z1440 84),(R u127 (R u111 Z2416 111) 127),(R Z3976 u79 79)⟩,⟨(R u45 Z634 45),Z1751,(R u120 Z2781 120),Z4079⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u111 Z1999 111),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨(R u84 Z177 84),Z1259,Z2255,Z3913⟩,⟨(R u65 Z449 65),Z1504,(R Z2487 u128 128),Z4019⟩,⟨Z713,(R u34 Z1810 34),Z2946,Z4103⟩,⟨(R u84 (R u82 Z997 82) 84),Z2052,Z3328,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨Z247,(R u18 Z1305 18),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3937⟩,⟨Z542,(R (R Z1551 u86 86) u90 90),(R (R Z2641 u119 119) u123 123),Z4038⟩,⟨Z784,Z1888,Z2994,Z4135⟩,⟨Z1048,(R Z2115 u109 109),Z3553,Z1048⟩⟩,⟨⟨Z320,Z1400,Z2343,Z3956⟩,⟨Z598,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4059⟩,⟨Z817,(R u98 Z1938 98),(R u59 Z3042 59),Z4165⟩,⟨(R u18 Z1095 18),(R u98 Z2163 98),Z3726,(R u18 Z1095 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2192 u47 47) u171 171),Z3813⟩,⟨Z342,Z1413,Z2369,(R Z3963 u79 79)⟩,⟨Z616,(R u98 (R u65 Z1694 65) 98),Z2733,Z4065⟩,⟨Z822,(R u98 Z1950 98),Z3087,Z822⟩⟩,⟨⟨(R u65 Z125 65),(R u120 Z1217 120),Z2233,Z3900⟩,⟨Z406,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3985⟩,⟨(R (R Z668 u79 79) u109 109),Z1781,(R u120 Z2897 120),Z4089⟩,⟨(R Z941 u20 20),Z2016,Z3221,(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1282 u81 81) u90 90),Z2261,(R Z3919 u79 79)⟩,⟨Z498,Z1513,Z2525,Z4025⟩,⟨Z720,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4111⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u120 Z2057 120),Z3489,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u59 Z1350 59),(R u45 Z2330 45),Z3943⟩,⟨(R Z559 u79 79),(R (R (R Z1629 u31 31) u64 64) u160 160),(R u120 Z2678 120),Z4045⟩,⟨Z790,(R u34 Z1906 34),(R (R Z3017 u90 90) u114 114),Z4141⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2131 34),Z3613,(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R u111 Z2201 111),Z3847⟩,⟨(R Z351 u79 79),Z1427,Z2375,(R Z3967 u79 79)⟩,⟨(R u45 Z622 45),(R u98 Z1731 98),(R (R Z2750 u119 119) u125 125),Z4070⟩,⟨(R Z827 u79 79),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3117,(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 (R u84 Z1227 84) 120),Z2241,Z3904⟩,⟨(R Z429 u137 137),(R (R Z1496 u95 95) u125 125),(R u111 Z2462 111),Z3999⟩,⟨(R Z695 u142 142),Z1792,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4094⟩,⟨(R u84 Z951 84),Z2029,(R (R Z3225 u125 125) u128 128),(R u84 Z951 84)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1290 18),Z2267,Z3925⟩,⟨Z513,Z1525,(R u34 (R u18 Z2551 18) 34),Z4031⟩,⟨Z777,Z1850,Z2965,Z4116⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u45 Z2076 45),Z3496,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨Z308,Z1381,(R u45 Z2335 45),Z3947⟩,⟨Z581,Z1646,(R u84 Z2682 84),Z4050⟩,⟨Z794,(R u34 Z1917 34),(R u63 (R u59 Z3025 59) 63),Z4153⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3639,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1184,(R u111 Z2214 111),Z3855⟩,⟨(R Z378 u136 136),(R u84 Z1437 84),(R Z2379 u109 109),(R Z3972 u79 79)⟩,⟨(R u45 Z631 45),(R u98 Z1739 98),Z2761,Z4076⟩,⟨(R u18 (R u1 Z838 1) 18),Z1991,(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1247,Z2252,Z3909⟩,⟨(R u65 Z443 65),Z1501,(R u111 Z2468 111),Z4015⟩,⟨Z707,Z1798,(R u59 Z2915 59),Z4100⟩,⟨Z961,Z2044,Z3318,Z961⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2271,Z3931⟩,⟨Z522,Z1542,Z2624,Z4035⟩,⟨Z781,(R u45 Z1867 45),Z2989,Z4122⟩,⟨Z1032,Z2093,Z3517,Z1032⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),(R u45 Z2339 45),Z3952⟩,⟨(R Z590 u140 140),(R (R Z1656 u95 95) u128 128),(R u84 Z2693 84),Z4054⟩,⟨Z814,(R u98 Z1932 98),(R u63 (R u59 Z3035 59) 63),Z4159⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3670,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u84 Z1213 84),Z2228,Z3895⟩,⟨Z402,Z1447,(R u127 (R u111 Z2425 111) 127),(R Z3978 u79 79)⟩,⟨Z650,Z1763,(R u120 Z2782 120),Z4080⟩,⟨Z917,(R u111 Z2002 111),(R (R (R Z3199 u61 61) u64 64) u190 190),Z917⟩⟩,⟨⟨(R u84 Z184 84),Z1273,Z2256,Z3915⟩,⟨(R u65 Z450 65),Z1507,Z2488,Z4020⟩,⟨Z715,(R u34 Z1812 34),Z2947,Z4105⟩,⟨(R u84 (R u82 Z998 82) 84),(R u120 Z2053 120),Z3353,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1306 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3938⟩,⟨Z546,(R (R Z1552 u86 86) u90 90),(R (R Z2642 u119 119) u123 123),Z4039⟩,⟨Z785,Z1894,Z2997,Z4136⟩,⟨Z1063,Z2117,Z3561,Z1063⟩⟩,⟨⟨Z329,Z1401,Z2344,Z3958⟩,⟨Z610,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4060⟩,⟨Z818,(R u98 Z1942 98),Z3071,Z4166⟩,⟨Z1129,Z2166,Z3729,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u111 Z2197 111),Z3816⟩,⟨Z345,(R Z1418 u20 20),Z2370,(R Z3964 u79 79)⟩,⟨Z617,(R u98 (R u65 Z1695 65) 98),Z2736,Z4066⟩,⟨Z823,Z1955,Z3111,Z823⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1218 120),Z2235,Z3901⟩,⟨(R u1 Z423 1),Z1478,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3987⟩,⟨(R (R Z670 u79 79) u109 109),Z1782,(R u120 Z2901 120),Z4091⟩,⟨(R u84 Z948 84),Z2018,Z3222,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1283 u81 81) u90 90),Z2262,Z3922⟩,⟨(R (R Z509 u66 66) u90 90),Z1514,(R (R Z2537 u81 81) u114 114),Z4026⟩,⟨Z721,(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z4112⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2059,Z3491,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u59 Z1356 59),(R u45 Z2331 45),Z3944⟩,⟨(R Z560 u79 79),(R (R (R Z1630 u31 31) u64 64) u160 160),(R u120 Z2679 120),Z4047⟩,⟨Z791,(R u34 Z1910 34),(R u63 (R u59 Z3019 59) 63),Z4147⟩,⟨(R (R Z1071 u81 81) u86 86),(R u34 Z2132 34),Z3632,(R (R Z1071 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1180 u95 95) u119 119),(R u111 Z2203 111),Z3848⟩,⟨(R Z352 u79 79),(R u84 Z1428 84),(R Z2376 u109 109),(R Z3968 u79 79)⟩,⟨(R u45 Z625 45),(R u98 Z1732 98),(R Z2751 u125 125),Z4071⟩,⟨(R Z828 u79 79),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z3118 u123 123) u128 128),(R Z828 u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1228 120),Z2242,Z3905⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),(R u111 Z2463 111),Z4005⟩,⟨Z700,Z1794,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4097⟩,⟨(R u84 Z952 84),(R u120 Z2040 120),(R (R Z3226 u125 125) u128 128),(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),Z2268,Z3927⟩,⟨Z517,Z1529,(R u34 (R u18 Z2560 18) 34),Z4032⟩,⟨Z778,Z1852,Z2966,Z4118⟩,⟨(R u84 Z1021 84),(R u45 Z2077 45),Z3498,(R u84 Z1021 84)⟩⟩,⟨⟨Z309,(R (R Z1389 u95 95) u123 123),(R u45 Z2336 45),Z3948⟩,⟨Z585,Z1649,(R u120 Z2690 120),Z4051⟩,⟨Z795,(R u34 Z1918 34),(R u63 (R u59 Z3029 59) 63),Z4155⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3641,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1190,(R Z2220 u123 123),Z3856⟩,⟨Z388,(R u84 Z1438 84),(R Z2380 u109 109),(R Z3973 u79 79)⟩,⟨Z632,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2776 u56 56),Z4077⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 Z1993 111),Z3177,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z172,Z1248,Z2253,Z3910⟩,⟨(R u65 Z446 65),Z1502,(R u111 Z2470 111),Z4017⟩,⟨Z710,Z1799,(R u59 Z2928 59),Z4101⟩,⟨Z962,(R u120 Z2047 120),Z3325,Z962⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1302 18),Z2275,Z3934⟩,⟨Z531,(R (R Z1547 u86 86) u90 90),Z2630,Z4036⟩,⟨Z782,Z1875,Z2991,Z4123⟩,⟨Z1037,Z2106,Z3525,Z1037⟩⟩,⟨⟨Z317,Z1394,Z2341,Z3953⟩,⟨Z595,(R (R Z1657 u95 95) u128 128),Z2700,Z4056⟩,⟨Z815,(R u98 Z1936 98),(R u63 (R u59 Z3036 59) 63),Z4160⟩,⟨(R u18 Z1093 18),(R u98 Z2160 98),Z3697,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u84 Z1214 84),Z2229,Z3896⟩,⟨Z403,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z3979 u79 79)⟩,⟨Z652,Z1770,Z2787,Z4081⟩,⟨Z934,(R Z2007 u119 119),(R (R (R Z3200 u61 61) u64 64) u190 190),Z934⟩⟩,⟨⟨Z185,Z1274,Z2257,Z3916⟩,⟨(R u65 Z452 65),Z1509,Z2499,Z4021⟩,⟨Z717,(R u34 Z1814 34),Z2948,Z4106⟩,⟨(R u84 (R u82 Z999 82) 84),(R u120 Z2054 120),Z3375,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨Z275,(R u18 Z1308 18),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3939⟩,⟨Z548,Z1606,(R Z2643 u119 119),Z4041⟩,⟨Z786,(R Z1899 u109 109),Z3003,Z4138⟩,⟨Z1064,(R u34 Z2119 34),Z3582,Z1064⟩⟩,⟨⟨Z330,Z1404,Z2345,Z3959⟩,⟨Z612,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4062⟩,⟨Z819,(R u98 Z1943 98),(R u59 Z3074 59),Z4167⟩,⟨Z1132,Z2170,Z3756,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2198,Z3817⟩,⟨(R Z348 u79 79),(R u84 Z1425 84),Z2371,(R Z3965 u79 79)⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z4067⟩,⟨(R Z825 u79 79),Z1958,Z3112,(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1225 84),Z2236,Z3902⟩,⟨(R u1 Z424 1),Z1479,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3993⟩,⟨Z671,Z1789,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4092⟩,⟨(R u84 Z949 84),Z2020,Z3223,(R u84 Z949 84)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1285 u81 81) u90 90),Z2265,Z3923⟩,⟨(R (R Z510 u66 66) u90 90),Z1515,(R (R Z2538 u81 81) u114 114),Z4028⟩,⟨Z722,(R u98 Z1837 98),(R Z2963 u125 125),Z4113⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2064,Z3493,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1370,(R u45 Z2332 45),Z3945⟩,⟨(R Z564 u79 79),(R (R (R Z1631 u31 31) u64 64) u160 160),(R u120 (R u84 Z2680 84) 120),Z4048⟩,⟨Z792,(R u34 Z1911 34),(R u63 (R u59 Z3023 59) 63),Z4149⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2137 34),Z3633,(R (R Z1072 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),(R u111 Z2207 111),Z3849⟩,⟨(R Z375 u136 136),(R u84 Z1429 84),(R Z2377 u109 109),(R Z3969 u79 79)⟩,⟨(R u45 Z628 45),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4073⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z139,Z1235,Z2247,Z3906⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R u111 Z2465 111),Z4011⟩,⟨Z701,Z1795,(R (R u120 Z2911 120) u128 128),Z4098⟩,⟨(R u84 Z953 84),Z2041,(R (R Z3227 u125 125) u128 128),(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1296 18),Z2269,Z3928⟩,⟨Z518,Z1530,(R u34 (R u18 Z2561 18) 34),Z4033⟩,⟨Z779,(R u45 Z1854 45),Z2977,Z4119⟩,⟨Z1023,(R u45 Z2083 45),Z3500,Z1023⟩⟩,⟨⟨Z310,(R (R Z1390 u95 95) u123 123),(R u45 Z2337 45),Z3949⟩,⟨(R Z586 u140 140),(R (R Z1654 u95 95) u128 128),(R u120 (R u84 Z2691 84) 120),Z4052⟩,⟨Z796,(R u34 Z1923 34),(R u63 (R u59 Z3030 59) 63),Z4156⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3642,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1196,Z2223,Z3866⟩,⟨Z400,Z1439,(R u127 (R u111 Z2414 111) 127),(R Z3975 u79 79)⟩,⟨(R u45 Z633 45),Z1746,(R Z2779 u56 56),Z4078⟩,⟨(R u18 Z894 18),(R u111 Z1995 111),Z3197,(R u18 Z894 18)⟩⟩,⟨⟨(R u84 Z173 84),Z1254,Z2254,Z3912⟩,⟨(R u65 Z447 65),Z1503,Z2479,Z4018⟩,⟨Z711,(R u34 Z1801 34),(R (R Z2937 u61 61) u185 185),Z4102⟩,⟨Z963,(R u120 Z2051 120),Z3327,Z963⟩⟩,⟨⟨Z244,(R u18 Z1303 18),(R u45 Z2281 45),Z3935⟩,⟨Z541,(R (R Z1548 u86 86) u90 90),Z2636,Z4037⟩,⟨Z783,Z1881,Z2992,Z4133⟩,⟨Z1038,(R Z2112 u109 109),Z3551,Z1038⟩⟩,⟨⟨Z318,Z1395,Z2342,Z3955⟩,⟨Z596,(R u34 (R u1 Z1663 1) 34),Z2710,Z4057⟩,⟨Z816,(R u98 Z1937 98),(R u63 (R u59 Z3037 59) 63),Z4161⟩,⟨(R u18 Z1094 18),(R u98 Z2161 98),Z3703,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R u120 (R u84 Z1215 84) 120),Z2230,(R Z3897 u79 79)⟩,⟨Z404,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2435,(R Z3980 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z1778,(R u120 Z2793 120),Z4082⟩,⟨Z935,Z2011,(R (R (R Z3201 u61 61) u64 64) u190 190),Z935⟩⟩,⟨⟨(R u84 Z186 84),Z1277,Z2258,Z3917⟩,⟨Z460,Z1510,Z2511,Z4022⟩,⟨Z718,(R u98 Z1826 98),Z2958,Z4108⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2055,Z3380,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z282,Z1341,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z3940 u79 79)⟩,⟨Z554,Z1617,(R (R Z2645 u119 119) u123 123),Z4042⟩,⟨Z787,(R Z1900 u109 109),(R (R Z3015 u90 90) u114 114),Z4139⟩,⟨Z1065,(R u34 Z2125 34),Z3602,Z1065⟩⟩,⟨⟨Z332,Z1406,Z2367,Z3960⟩,⟨Z613,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4063⟩,⟨Z820,(R u98 Z1944 98),(R u59 Z3075 59),Z820⟩,⟨(R (R Z1150 u31 31) u151 151),(R u59 Z2173 59),Z3765,(R (R Z1150 u31 31) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
