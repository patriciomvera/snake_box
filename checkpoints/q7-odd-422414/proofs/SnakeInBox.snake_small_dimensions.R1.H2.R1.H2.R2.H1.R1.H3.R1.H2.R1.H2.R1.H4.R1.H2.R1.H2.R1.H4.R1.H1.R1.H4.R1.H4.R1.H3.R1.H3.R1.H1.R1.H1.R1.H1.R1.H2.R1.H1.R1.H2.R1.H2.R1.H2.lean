import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 131956831289446) (lf 548871) (lf 548871)) (lf 495422350444281870) (lf 123709085573265) (lf 7986896999)) (node (lf 3154239499) (lf 531455546046693398) (lf 66526426882133) (lf 3211559)) (node (lf 118207768879251) (lf 576496490458316848) (lf 70925010313305) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 129207784521898) (lf 13087752250))) (node (node (lf 4764917767) (lf 62126769446959) (lf 7718199315) (lf 136905574121656)) (node (lf 927837190414786694) (lf 35737953443865) (lf 136903762043081) (lf 3293515)) (node (lf 88520954929301) (lf 1630403) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 1008894837687255184) (lf 1053954476615417994) (lf 7449960495) (lf 126456722931776))) (node (node (lf 109960827576454) (lf 63225878470707) (lf 14832804051) (lf 16376365244)) (node (lf 1812127763) (lf 33539064487963) (lf 8255152203) (lf 3309941)) (node (lf 237595) (lf 56630687899719) (lf 128108608643239) (lf 16107044899)) (node (lf 100617059360903) (lf 44535523139655) (lf 132506722107568) (lf 15705071722))) (node (node (lf 11476885643) (lf 2007219) (lf 396364601467912214) (lf 8657838145)) (node (lf 10537345173) (lf 35738222026781) (lf 53332555702301) (lf 123154966773776)) (node (lf 51131384569883) (lf 8486430125394151096454) (lf 136355549880550) (lf 136351119769646)) (node (lf 129204361715851) (lf 936862535504150670) (lf 1675403390463279188) (lf 14362124374)))) (node (node (node (node (lf 1204359) (lf 133056611369066) (lf 1204359) (lf 1204359)) (lf 97318524510351) (lf 132505178579089) (lf 7986798647)) (node (lf 43433863536647) (lf 101717107859607) (lf 66526426882121) (lf 3277117)) (node (lf 118209782145171) (lf 106115557171361) (lf 70375254458448) (lf 128653061865496)) (node (lf 213006) (lf 5302231115) (lf 13429734148748914294828) (lf 12483076154))) (node (node (lf 13355786375) (lf 62126769446953) (lf 963886882651390098) (lf 8255332459)) (node (lf 88520417992841) (lf 12953526455) (lf 123709622493337) (lf 3162451)) (node (lf 119307817394327) (lf 598083) (lf 128658297348290) (lf 133051376877596)) (node (lf 319523) (lf 7315497035) (lf 110620845065368920025317422) (lf 136352327729216))) (node (node (lf 1812062219) (lf 12282388627) (lf 16443449557) (lf 1056891)) (node (lf 10134659219) (lf 549472143847866394) (lf 8255004699) (lf 3219847)) (node (lf 221203) (lf 56630687883271) (lf 127558852821158) (lf 102266258800686)) (node (lf 100067236438150) (lf 43435743043599) (lf 4501537042520553046066) (lf 16241942642))) (node (node (lf 42333143965709) (lf 1548437) (lf 14564384979) (lf 3227907)) (node (lf 1237015) (lf 12953559227) (lf 15101305037) (lf 131951059927056)) (node (lf 103914654638235) (lf 5436416071) (lf 1925227) (lf 13087719478)) (node (lf 128654538793098) (lf 62128917192783) (lf 16712114419) (lf 133055269191766)))) (node (node (node (node (lf 1597587) (lf 136355683172466) (lf 1597587) (lf 1597587)) (lf 96768768688270) (lf 132506252353681) (lf 4722911483303528562776)) (node (lf 113809185431691) (lf 101167352037526) (lf 66526963769417) (lf 3195205)) (node (lf 963870386017198226) (lf 106115490054304) (lf 15101272273) (lf 95667980976156)) (node (lf 106113677893785) (lf 5302214667) (lf 16175177933) (lf 133053390143546))) (node (node (lf 11208417415) (lf 132503030849681) (lf 5973385299) (lf 8255266875)) (node (lf 114910844690577) (lf 136902151184567) (lf 136904298930329) (lf 3195235)) (node (lf 7969714099905612644488) (lf 1679555) (lf 893029) (lf 12482723875)) (node (lf 1315106069726691362) (lf 14832738507) (lf 70926084186161) (lf 14362894422))) (node (node (lf 5033517067) (lf 16308920467) (lf 9003002018649834406036) (lf 1007727)) (node (lf 14161207443) (lf 102816351084699) (lf 67076383916058) (lf 95667175669776)) (node (lf 3959644171) (lf 113812943986823) (lf 1908841) (lf 113261375242286)) (node (lf 3825541159) (lf 495439944778039310) (lf 134706483716275) (lf 123159127523406))) (node (node (lf 112159850864778) (lf 1499191) (lf 14564384919) (lf 3244303)) (node (lf 5838675991) (lf 1548475) (lf 14832738461) (lf 10200834072)) (node (lf 103914386186381) (lf 14027399367) (lf 4501501009324950503466) (lf 12214640694)) (node (lf 4094042157) (lf 53331750395921) (lf 16712114389) (lf 128657893703776)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 5839167571) (lf 136905641238745)) (node (lf 113811198697611) (lf 35737953558553) (lf 136903762043093) (lf 3342661)) (node (lf 48932092846103) (lf 581699) (lf 123709890896033) (lf 10469531676)) (node (lf 106113677861009) (lf 129206375243915) (lf 7584211023) (lf 113262583201856))) (node (node (lf 1122313) (lf 131953275027600) (lf 5973385237) (lf 16443482301)) (node (lf 7674638256168252850312) (lf 16711622809) (lf 9150562459341049888920) (lf 3211631)) (node (lf 7969822190145161560200) (lf 1745101) (lf 4353927054535982596134) (lf 13825064995)) (node (lf 30239724199943) (lf 15906611405) (lf 132506789224625) (lf 1597541))) (node (node (lf 13624254603) (lf 133603213598867) (lf 65426915254295) (lf 8658034785)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 6510321741) (lf 9664225296)) (node (lf 102265051635858) (lf 127008023109831) (lf 132506789404873) (lf 126455514972206)) (node (lf 32438747488267) (lf 14027448463) (lf 134156727894194) (lf 131955220676686))) (node (node (lf 1140973579) (lf 65424767508519) (lf 14430036119) (lf 3260709)) (node (lf 3691175943) (lf 12953559197) (lf 1761487) (lf 105563317338136)) (node (lf 121508719763613) (lf 14564335817) (lf 129207851638955) (lf 133053121708086)) (node (lf 61026184060943) (lf 101553901283135817486237712) (lf 8121147507) (lf 16107044965))))) (node (node (node (node (node (lf 548875) (lf 133056342933606) (lf 548875) (lf 548875)) (lf 495422350444249102) (lf 132505178595473) (lf 7986896983)) (node (lf 5301723147) (lf 531455546046595094) (lf 53332287348809) (lf 3162419)) (node (lf 100615582834823) (lf 70373106745400) (lf 576514084792107088) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 1941613) (lf 113262180548666))) (node (node (lf 4765048839) (lf 62125695688721) (lf 102158438002440724053245970) (lf 136905573990584)) (node (lf 927837190347636870) (lf 66524816023593) (lf 119311441666201) (lf 3342667)) (node (lf 101715094462613) (lf 1663171) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 1008911880453062808) (lf 1679437) (lf 7449927759) (lf 128655746220096))) (node (node (lf 109961364447366) (lf 11289920813158002606098) (lf 16443416787) (lf 15839494332)) (node (lf 5570224147) (lf 33539064422427) (lf 6241738779) (lf 3342709)) (node (lf 32437539397651) (lf 56630687948871) (lf 128108608413863) (lf 16241279011)) (node (lf 127005875364007) (lf 61028331806795) (lf 1990771) (lf 16107044931))) (node (node (lf 13624369291) (lf 1548473) (lf 531473140380483606) (lf 3162371)) (node (lf 117108525703317) (lf 33539064438813) (lf 12839366271999003951132) (lf 9664503824)) (node (lf 414347110381682700) (lf 8486466154191170060422) (lf 131957033582792) (lf 102266795671606)) (node (lf 129205167022219) (lf 1712209) (lf 1675405039932047444) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 136355146301546) (lf 1597575) (lf 1597575)) (lf 97318524477583) (lf 132506252353737) (lf 7986667575)) (node (lf 5301985295) (lf 100617327796375) (lf 66526426882073) (lf 3326269)) (node (lf 118209782145159) (lf 106115557105825) (lf 15101305049) (lf 131951596797976)) (node (lf 180238) (lf 58829174317131) (lf 16175177963) (lf 126456320278586))) (node (node (lf 10134610055) (lf 62126769446929) (lf 1089987672217763986) (lf 1007731)) (node (lf 114909770817679) (lf 12416639129) (lf 136903762026649) (lf 3178845)) (node (lf 101715094462601) (lf 630851) (lf 133056343859394) (lf 136349911810076)) (node (lf 417827) (lf 6241787981) (lf 1974385) (lf 13825065027))) (node (node (lf 2885804043) (lf 16308953267) (lf 16443482325) (lf 1056887)) (node (lf 10403094675) (lf 549472143847800858) (lf 67076383981642) (lf 83572547584016)) (node (lf 3959644171) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 105564793733166)) (node (lf 126456052433063) (lf 61028197556239) (lf 4501537042520552914994) (lf 16643981379))) (node (node (lf 86321394720907) (lf 2007229) (lf 119311441748167) (lf 3293443)) (node (lf 1677910035) (lf 106115557187741) (lf 123709890863261) (lf 133050571571216)) (node (lf 121506840682651) (lf 5973352521) (lf 61030076604459) (lf 113261912113206)) (node (lf 128655344099466) (lf 53331750412305) (lf 16443662549) (lf 136353804124246)))) (node (node (node (lf 106662426919046) (lf 96768768655502) (lf 8265082710607389065360) (lf 4722911483303528562744)) (node (lf 96216999387271) (lf 100617260679318) (lf 53332287234073) (lf 3227973)) (node (lf 963870386017198214) (lf 106115489988768) (lf 15101272225) (lf 100066027552796)) (node (lf 123705863938201) (lf 7181262859) (lf 131957302051020) (lf 136351925076026))) (node (node (lf 13355901063) (lf 132504104607889) (lf 6241820755) (lf 1007675)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 136903761928345) (lf 3309923)) (node (lf 7969822190145161576596) (lf 1745091) (lf 958565) (lf 12885426211)) (node (lf 1368103) (lf 15906480331) (lf 132507057856721) (lf 15033172035))) (node (node (lf 9597722763) (lf 102816619585683) (lf 1761367) (lf 974959)) (node (lf 12013756563) (lf 846779546229620890) (lf 67075712827418) (lf 100065222246416)) (node (lf 102814874558611) (lf 127008023060679) (lf 66528037642343) (lf 117659421818926)) (node (lf 7046832169) (lf 495439394686681102) (lf 134706483585203) (lf 13825253454))) (node (node (lf 112160656171146) (lf 31339772796967) (lf 14430134471) (lf 3178773)) (node (lf 47832447000599) (lf 12685107357) (lf 1008927826794610844) (lf 95667712540696)) (node (lf 121506572230797) (lf 14564270279) (lf 4501501008774590709802) (lf 126456051843126)) (node (lf 1433647) (lf 62128917192777) (lf 2040053) (lf 131956428636256)))) (node (node (node (lf 2617368583) (lf 35737416622121) (lf 7718215763) (lf 136905641107641)) (node (lf 113811198697607) (lf 66524816023607) (lf 119311441764505) (lf 3162439)) (node (lf 48932092846089) (lf 614467) (lf 1013430876934635680) (lf 13087506460)) (node (lf 123705863905425) (lf 129206509461643) (lf 7584210991) (lf 117660629778496))) (node (node (lf 84122371432583) (lf 131954281685136) (lf 7852499029) (lf 15906611389)) (node (lf 7674638256168252833928) (lf 136902151184537) (lf 9150593986187708924056) (lf 3285391)) (node (lf 1269787) (lf 116561924391106) (lf 4353927054535982366758) (lf 14362001443)) (node (lf 56628540203047) (lf 14832738445) (lf 132506990739664) (lf 15435874371))) (node (node (lf 10403045515) (lf 1515699) (lf 65426781003799) (lf 8658034753)) (node (lf 1243039678253408274) (lf 102816283967642) (lf 6510321693) (lf 13087408144)) (node (lf 102265051635850) (lf 127007486173319) (lf 136904835915977) (lf 128654538260526)) (node (lf 58827831894059) (lf 13893198023) (lf 134156727763122) (lf 133054732320846))) (node (node (lf 3154255887) (lf 65424767508503) (lf 972895731106496662) (lf 3309861)) (node (lf 5838659591) (lf 1548445) (lf 15034138830) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 129758144512202) (lf 136351656640566)) (node (lf 61026049810447) (lf 132505178595533) (lf 8121147495) (lf 16241279077))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354877866086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 495421800352890894) (lf 132506252353741) (lf 7986896951)) (node (lf 3154239495) (lf 531454995955236886) (lf 66526963769431) (lf 3309875)) (node (lf 118207768879239) (lf 70373106745392) (lf 70375254491224) (lf 10201374744)) (node (lf 1812127759) (lf 8560262142083443769480) (lf 62129722712141) (lf 117660227125306))) (node (node (lf 9597689991) (lf 62126769446957) (lf 133605092925651) (lf 136904768684216)) (node (lf 1187857) (lf 66524816023577) (lf 136903762043033) (lf 3211601)) (node (lf 88520954929289) (lf 1728707) (lf 106994141370980030466244642) (lf 128653330300956)) (node (lf 1008911880453062800) (lf 5436448843) (lf 7449927727) (lf 131954281152576))) (node (node (lf 1138699) (lf 11289920815357025861650) (lf 14295916693) (lf 134156258083004)) (node (lf 3422773267) (lf 32439015923739) (lf 8255152155) (lf 3252619)) (node (lf 3959660571) (lf 47834057990151) (lf 127008828350631) (lf 16643981347)) (node (lf 127005338427527) (lf 44535523139599) (lf 64329148555347) (lf 16107724912))) (node (node (lf 13624500363) (lf 1515669) (lf 531473140380385302) (lf 3187075)) (node (lf 14295441557) (lf 35738221912093) (lf 15101305045) (lf 126453501706256)) (node (lf 414364153013288980) (lf 8486466157489704943750) (lf 136355080093896) (lf 105565330604086)) (node (lf 102266259726474) (lf 53331750412365) (lf 16712114419) (lf 128657222615126)))) (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 123709085524113) (lf 2039929)) (node (lf 81605370723237347941498886) (lf 101167352135846) (lf 66526963769429) (lf 3350935)) (node (lf 819738705199775878) (lf 106115288670369) (lf 15101305041) (lf 133051108442136)) (node (lf 1745010702) (lf 7181279307) (lf 132507057873101) (lf 128655343566906))) (node (node (lf 11208351879) (lf 106114751783057) (lf 1089988771729391762) (lf 8255332411)) (node (lf 97317584773257) (lf 16711622839) (lf 136904298930377) (lf 3318163)) (node (lf 119309428072601) (lf 11953940565911115726914) (lf 133056612294850) (lf 11677319203)) (node (lf 811043) (lf 5436448781) (lf 62129856913457) (lf 13826023502))) (node (node (lf 5033287691) (lf 12550824083) (lf 14832803989) (lf 1056879)) (node (lf 10403111059) (lf 549471593488007194) (lf 50583038410778) (lf 85771570872336)) (node (lf 221195) (lf 98531217821732469624815622) (lf 127558852591782) (lf 11677491246)) (node (lf 126455515504774) (lf 495439944778072134) (lf 4501537041969656250418) (lf 16644595832))) (node (node (lf 112710479093899) (lf 2007189) (lf 119311441748119) (lf 3326211)) (node (lf 1677910023) (lf 12953559227) (lf 15101304989) (lf 136349106503696)) (node (lf 86322065875085) (lf 7047094345) (lf 4501501009324950700106) (lf 117659958689846)) (node (lf 1053944579064422538) (lf 62127843434513) (lf 2007283) (lf 15033213024)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 8855446076609772716176) (lf 4722911483303528431672)) (node (lf 113809185431687) (lf 1515577) (lf 66526963769369) (lf 3260741)) (node (lf 963870385950048390) (lf 106115221553312) (lf 15101206689) (lf 102265050841116)) (node (lf 106113677893777) (lf 99740291179273090748661770) (lf 7584211051) (lf 12885450816))) (node (node (lf 13356032135) (lf 105564995960976) (lf 7852433491) (lf 16443613405)) (node (lf 7674638247921714299016) (lf 12953526425) (lf 9150593986187843240136) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1679561) (lf 1892455) (lf 548899)) (node (lf 30239724216359) (lf 14832771277) (lf 132507057856689) (lf 15033983072))) (node (node (lf 10403029131) (lf 133603213631667) (lf 48934106587159) (lf 70376932425838)) (node (lf 14161240211) (lf 103366643826858) (lf 1810525) (lf 102264245534736)) (node (lf 102814874558603) (lf 118210990497927) (lf 66527500754985) (lf 123156980039726)) (node (lf 1400875) (lf 14027448523) (lf 133605898215603) (lf 126457662455886))) (node (node (lf 112160656195725) (lf 31339772796951) (lf 14430134423) (lf 3178789)) (node (lf 3691175955) (lf 12953559197) (lf 1843415) (lf 100065759117336)) (node (lf 121506840682645) (lf 15638012103) (lf 130307900334283) (lf 128655075131446)) (node (lf 26941189349415) (lf 53331750363153) (lf 16712114389) (lf 133055940280416)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 7718232147) (lf 136904835801273)) (node (lf 927820697673220230) (lf 66524279136297) (lf 123709622509769) (lf 3211591)) (node (lf 396347555212083220) (lf 680003) (lf 1859683) (lf 113260167282716)) (node (lf 123708011454617) (lf 1053955576194228418) (lf 7449960551) (lf 123158187999296))) (node (node (lf 110511187370119) (lf 1466419) (lf 6241820693) (lf 16376496348)) (node (lf 1543675923) (lf 1531963) (lf 6241804363) (lf 3178869)) (node (lf 1946378251) (lf 1630279) (lf 4353927053985891008550) (lf 15033172003)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 132506990739632) (lf 15436636262))) (node (node (lf 11476787339) (lf 1548467) (lf 65426780905495) (lf 8657969249)) (node (lf 86321931657363) (lf 1548349) (lf 6241820701) (lf 113259361976336)) (node (lf 102264984453258) (lf 127008023044231) (lf 136905372803273) (lf 131953073193006)) (node (lf 102816082649227) (lf 13893197967) (lf 133605831098546) (lf 136353267253326))) (node (node (lf 5301739535) (lf 65424633258007) (lf 1777753) (lf 3326245)) (node (lf 5838921751) (lf 1581121) (lf 1843297) (lf 13087473688)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 129758144512170) (lf 105565599039546)) (node (lf 216198623455920142) (lf 132505178595529) (lf 8121147479) (lf 16643981413))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 123709085556881) (lf 7986798679)) (node (lf 5301723143) (lf 101717107957911) (lf 53332287348761) (lf 3211577)) (node (lf 118209782161559) (lf 70373106712624) (lf 70375254491216) (lf 126454038577176)) (node (lf 213014) (lf 1663051) (lf 62129722712109) (lf 123157785346106))) (node (node (lf 11208302727) (lf 35737416572945) (lf 133605092909203) (lf 1121530463204868280)) (node (lf 360314359609671688) (lf 11511308765289750265880) (lf 136904298930389) (lf 3244369)) (node (lf 101715631349911) (lf 1859779) (lf 133606435250403) (lf 131951865233436)) (node (lf 1008911880453030032) (lf 6241755211) (lf 7449731119) (lf 133053792796736))) (node (node (lf 1006739467) (lf 12550856883) (lf 14832836821) (lf 134156258083004)) (node (lf 5570256915) (lf 549472143847866410) (lf 8255070235) (lf 3187075)) (node (lf 3959644179) (lf 56630151012359) (lf 127558852821190) (lf 100067235512366)) (node (lf 127005875298439) (lf 61028331806735) (lf 4501537042520553046098) (lf 16241279043))) (node (node (lf 7453250302387237781643) (lf 2007225) (lf 531472590289027094) (lf 3195139)) (node (lf 954848893111279762) (lf 1423171021246398492) (lf 123709890928797) (lf 128652524994576)) (node (lf 414364153013288972) (lf 1646665) (lf 136355549880520) (lf 12214362166)) (node (lf 128655344124075) (lf 53331750412361) (lf 136905641320661) (lf 131955757547606)))) (node (node (node (node (lf 1597579) (lf 136355548954736) (lf 1597579) (lf 1597579)) (lf 96768768688294) (lf 132505178546321) (lf 66528440164409)) (node (lf 96216999387275) (lf 101167352135830) (lf 53332287332377) (lf 3178821)) (node (lf 963853893275631750) (lf 106115490054320) (lf 15101304993) (lf 136349643374616)) (node (lf 88521223381137) (lf 7181295691) (lf 15906726093) (lf 131953878499386))) (node (node (lf 13355835527) (lf 132504104607919) (lf 1744981) (lf 1007723)) (node (lf 114910844559497) (lf 106115288719513) (lf 123709622395033) (lf 3162467)) (node (lf 6789122479188201341064) (lf 1646787) (lf 827491) (lf 12214255651)) (node (lf 368675) (lf 14027432139) (lf 62129856716849) (lf 14362001475))) (node (node (lf 2885902347) (lf 16308986035) (lf 16443416725) (lf 1007735)) (node (lf 12013723795) (lf 103916399648939) (lf 67076383981594) (lf 9663963152)) (node (lf 483355) (lf 127007486189767) (lf 127008761233574) (lf 13087653934)) (node (lf 126456052375686) (lf 495439944778072078) (lf 134706483716307) (lf 117661569302606))) (node (node (lf 112710479126669) (lf 1098981675520901268) (lf 14564384967) (lf 3350935)) (node (lf 3691192343) (lf 12685107357) (lf 14832803997) (lf 85772107743256)) (node (lf 121506572230805) (lf 5436416009) (lf 4501501009324950700074) (lf 123157516910646)) (node (lf 4094009387) (lf 62128917192781) (lf 16443662549) (lf 126458870415456)))) (node (node (node (lf 1006706695) (lf 1450033) (lf 1728595) (lf 4722911483302723125304)) (node (lf 113811198713999) (lf 35737953558569) (lf 123709622509781) (lf 3293509)) (node (lf 1253401) (lf 1597507) (lf 123709890961569) (lf 105563585773596)) (node (lf 123708011454621) (lf 129206509478091) (lf 7584211047) (lf 13087801408))) (node (node (lf 7305658333200028598407) (lf 131954281685166) (lf 6241853525) (lf 16443613373)) (node (lf 7674638256168252850316) (lf 16711688377) (lf 8265118743802991411352) (lf 3342701)) (node (lf 7969822190145161576584) (lf 1745097) (lf 4353927054535982596166) (lf 1597475)) (node (lf 56628540153895) (lf 15906513101) (lf 132507057660081) (lf 827459))) (node (node (lf 11476770955) (lf 133602945163411) (lf 48934106488855) (lf 8658034801)) (node (lf 14161436819) (lf 103366643826842) (lf 6510321749) (lf 105562780467216)) (node (lf 85772310036618) (lf 127007083520135) (lf 136905372803303) (lf 11677769774)) (node (lf 32438747504683) (lf 14027448519) (lf 134156727894226) (lf 128656685744206))) (node (node (lf 1171471) (lf 31339772698647) (lf 118211661586583) (lf 3195173)) (node (lf 5838659603) (lf 1581245) (lf 1843407) (lf 102264782405656)) (node (lf 103914654638221) (lf 13490512009) (lf 130307900334251) (lf 131953610063926)) (node (lf 26941189316623) (lf 62128917192721) (lf 2007253) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 35737416622097) (lf 5839151123) (lf 136905574121688)) (node (lf 927837190414786698) (lf 66524279136281) (lf 136904298930391) (lf 3342663)) (node (lf 396347555212083208) (lf 811075) (lf 63229100089443) (lf 117658213859356)) (node (lf 123708011454609) (lf 927853687049044106) (lf 7449960527) (lf 12885729344))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 14564368595) (lf 16376496316)) (node (lf 1812111379) (lf 33539064487979) (lf 6241804315) (lf 3277173)) (node (lf 3959660571) (lf 47834058006599) (lf 128108608643271) (lf 15435874339)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 132506990543024) (lf 15704342595))) (node (node (lf 13624270987) (lf 1466517) (lf 531473140380483654) (lf 8657969217)) (node (lf 10268876947) (lf 35738222026797) (lf 53332555767837) (lf 117657408552976)) (node (lf 1286173) (lf 7896134315035445444742) (lf 1117024664621465800) (lf 133052584837166)) (node (lf 129205167055019) (lf 13893165199) (lf 2007157) (lf 123159664394326))) (node (node (lf 43433863553039) (lf 531455546046693414) (lf 53332287348821) (lf 3162407)) (node (lf 100615582834835) (lf 35738222010417) (lf 53332555800657) (lf 113259898847256)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 129758144315562) (lf 12482797626)) (node (lf 495422350444281894) (lf 132506252353743) (lf 8121147447) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204e111822b0e95 0x204c36882210dad 0x20562cc83cc9027 0x16643ea481787d2) (w 0xde419d48198b2e 0x20762fd85369037 0x207e400859b0eb1 0x207c2cb85a50eb9)) (q (w 0x208603d8200903f 0x14f2411c21f060d 0x53c0c348258376 0x1c2a414c793104f) (w 0x20ae40787f3092a 0x151a416c13b05ad 0x128c19d482f8a4e 0x20c631986548947))) (q (q (w 0x17ec419c5970ca9 0x20de14d827e906b 0xa3441cc1b30a71 0x20f641c82929077) (w 0xc8c41fc3270af5 0x210e14a828e9083 0xb62422c1df0429 0x704148484783aa)) (q (w 0xf8c28448498206 0x213611083069097 0x209a427c4db0e4d 0x3a4147485181fa) (w 0x21561fb850890a7 0x215e2fd85fd0fc5 0x21662ca859d1001 0x215c40286070fd5)))) (q (q (q (w 0x216e0a7818890af 0x21763b085fd0ea5 0x217e2fe860b0ef5 0x217c3f585ff0ed9) (w 0x17ec2ff877290c3 0x1dec304880490c7 0x76c100486590c6 0x21a612c801290cf)) (q (w 0x90c33a86c70d05 0x150c2b242438362 0x154c30b454386ea 0x84402f857e8d07) (w 0x21b616e882c90d7 0x16ea437c0ef0315 0x70c2a448718b16 0x21d6252862490e7))) (q (q (w 0x15ea43bc5e50bb5 0xbcc3be48798b16 0x157430f487b85f2 0x21fe17982d690fb) (w 0x1e1a440c7b10025 0x19843c3488385e6 0x1e5c00948858efa 0x22263da8012910f)) (q (w 0xcea445c7810025 0x223e274888d89ca 0x83a251c49b0945 0x340ac48918386) (w 0x8f4164415982b6 0x1f742ff876a82b7 0x1e6c30587649127 0x225e3b48012912b))))) (q (q (q (q (w 0x1e6c3b6829b0fd5 0x226e0e182929133 0x1dbc3b684850ef5 0x1e7414d87f6913b) (w 0x17f43fb489f8ede 0xacc14748a18fbe 0x229617487849147 0x1e4a453c68f0659)) (q (w 0x19f2454c7850bfa 0x188a337c1b10cde 0xbb416b467d8bca 0xb5c03082d49157) (w 0x22be0ef857e915b 0x22c63d485f90f4d 0x22ce3b285ff0f51 0x22d63b785ff0fed))) (q (q (w 0x22de3cd86030f4d 0x176245cc22f061d 0x149c2be48bb8bca 0x22fe20e84ce917b) (w 0x1ea2460c5e50c3d 0x1f8a461c6570cbe 0x1fda462c7e70aae 0x16fa463c6570cba)) (q (w 0x19643d448c98b22 0x196c3fb48cb8f3a 0x1dea465c8cb0cc2 0x1d72466c76f0cb2) (w 0x188a467c7590aae 0x67418884b104d6 0xc841b148d1855e 0x18bc319878c91a7)))) (q (q (q (w 0x1ef42cb87c491ab 0x23660e1854c91af 0x1c8a46dc1c30429 0x1e4246ec78b05c2) (w 0x85246fc72905c2 0x10743d348e183ba 0x1d2c2d3879891c7 0xc84193854e91cb)) (q (w 0x23a63a7801291cf 0x23ae3e785a30fc5 0x1fc2476c7ad0025 0x50439048ef8a3e) (w 0x1fbc32c880491e3 0x2640ee821091e7 0x16f41bd856491eb 0x165c40348f78b7e))) (q (q (w 0x18043f448f98b3a 0x196440748fb8c0e 0xb5247ec8c70fe6 0x240617488ff848e) (w 0x240e07f8253051d 0x24161bc837f0b81 0x241e40385a10eb9 0x241c2cd85950eb5)) (q (w 0x18c2bf852c920f 0x12143b04909801e 0x16843f8490b8ea6 0x15641c2490d8eaa) (w 0xce420a490f87fa 0xb5c3c34911866e 0x245624586149227 0x80248bc2410591)))))) (q (q (q (q (q (w 0x98c16b4919842e 0x904142491b84b6 0x247e3638662923b 0x24860d880050cea) (w 0x80a491c5510c25 0x198c0024925842e 0x147c2b746638cca 0x249e0ea82ca8ccb)) (q (w 0xc12494c8990605 0x8f4140492b842e 0x24be16e8302925b 0xc1a498c1b30505) (w 0xa6c3874933842e 0x76c3b049358532 0xa6c3a549378f26 0xb7442349398e8e))) (q (q (w 0x24f61fe833a9277 0x160249fc1bb0409 0x104a4a0c06100c6 0x250e2de85bf06f6) (w 0x17e02e805f0b01 0x15f24a2c29b060d 0x177c2e449478b16 0x6cc0ea82149293)) (q (w 0x253617083029297 0x8424a7c44b09e5 0x90413f495183be 0x177c16e864092a7) (w 0x255e2c5863c92ab 0x25663cb829b0f99 0xa024adc2410b99 0x257e14f895d81de)))) (q (q (q (w 0x18f24b0c2410501 0x19024b1c64304d6 0x15642dd496585ee 0x25a616e830492cf) (w 0x1aa634786c70d51 0x19024b5c5510c2d 0x17c4320496d85da 0x1d7410f86e892df)) (q (w 0x25ce245861692e3 0x25d60f9822112e1 0x7fa4b8c81312e1 0xa7c3d4497783b6) (w 0x25ee1a7854692f3 0x16ea4bec4470675 0x127419d497f8aca 0x12b419d4497892e))) (q (q (w 0x260e2bf87a29303 0x1df24c2c4410675 0x9042e5498785ae 0x262e2b1861e9313) (w 0x15b24c6c1e10429 0x734149498f8a3a 0x264e37e80129323 0xc4a4cac5df0c29)) (q (w 0x1a3a4cbc31504c6 0x247e1968005123e 0xcea4ccc23f1241 0x14742ec499b8816) (w 0x267e12a8292933b 0xb6a4d0c2230405 0x112431e49a384aa 0x269e0a2871e934b))))) (q (q (q (q (w 0xa3a4d4c37306bd 0x26ae12a82d704c6 0xc124d6c44b0bad 0x1ec36949af85c2) (w 0x4ec0c349b18e8e 0x26d607881869367 0xa3a4dbc2550bb9 0x17e432a49b98492)) (q (w 0xe241c8891e9377 0xdec1b8854c937b 0x270629385d6937f 0x188a4e1c13f1369) (w 0x196c18149c584c6 0x272632f8654938f 0xf3a4e5c5df0c21 0x17024e6c59907d2))) (q (q (w 0x64418849cf8aae 0x274e0a784d093a3 0x275620f8419123d 0x275e25784a90675) (w 0x185c10b85510b81 0x26024ecc2a5060e 0x10144cd4981894e 0xe3c0a084d09337)) (q (w 0xe3c2b949db8c5e 0x98413582d493bb 0x278603e818893bf 0x10a4f1c13f030d) (w 0x9605d80b7004a 0x1a8a4f2c5a70ca9 0x141ca866d0d1a 0x279e2fd86548d47)))) (q (q (q (w 0x27a61cb858f0af5 0x17724f5c2550bb1 0x17624f6c5d704c2 0x53c26949ef8496) (w 0x27ce2f5833a93e3 0x149c4fac5ef0bad 0x11ec24d86f293ef 0x47a4fcc0e901de)) (q (w 0x27e43798495053e 0x8f42ed49fb8e8e 0x27fe17b831093fb 0x24b42f7c5ef0bb5) (w 0x1d1c2ff89ff1272 0x27ec24d847b024a 0x27dc1b089f90072 0x1d5427d87470e9e))) (q (q (w 0x49607984648073 0x11924fdc0e908c9 0x3940994a018916 0x176a501c4a90336) (w 0x176a502c26704b6 0x11ec2248a07925a 0x177c4fe4a0981de 0x1d4c1a18a0093fb)) (q (w 0x3408680ef1412 0xa7c2ff89f70eb2 0x61a086c7470de6 0x28263888a018282) (w 0x63c5044a0b81c6 0x281a506ca0b0272 0x2824035817d0896 0x283414a8123024e))))))) (q (q (q (q (q (q (w 0xf3a091c7470bfe 0x62a0bec07d07d6 0x4ac01c4a0780fa 0x43424d847b09ea) (w 0x1d3c4fb83610ea2 0x4ae50386d08073 0x11ec4fc80390246 0xd8408687470936)) (q (w 0xe63a8874f13ee 0x1d72091ca051405 0x280e1f183ed0b82 0x4c2091c1230081) (w 0x66c0954a059416 0x3f42548123140a 0x1d1c00684fb022a 0x1d4c3a78361021a))) (q (q (w 0xe64fb87510072 0x1192086c25b0c45 0x1bca091c7470c12 0xd0c09184ab01e6) (w 0x43423e84990ea6 0x1d643a385e70bb6 0x4ae2c5875c8247 0xe43b04a058cae)) (q (w 0xe64fb87510246 0x48e27c84650ea5 0x1d54048884b07c1 0x21540954a0989ee) (w 0x43423e8a090da2 0x13dc3aa85e70bb6 0xfc44ea84629417 0xd2450486d10a12)))) (q (q (q (w 0x1cb43a681230682 0x1d6430480450eae 0x1d4c07e84f70eaa 0x13e4505890b09f2) (w 0x4aa091c4f70eaa 0x1d54091812b8cba 0xe427c84f706c6 0xe64fb87470e9e)) (q (w 0x12ac091c9b50de5 0xd262f385db021a 0x61a504c2f90621 0x28363a98a0b81fa) (w 0xe409d874709f2 0x126408685da941f 0xad44ff4a118bce 0x28564fc81869427))) (q (q (w 0x13ea50bc4db0a09 0x28545064a1989fa 0xd8401c813b0e8e 0xe64fb8a0f0e9e) (w 0x1dc388806b00cd 0x27840c484db0da2 0x175c0a785770a0a 0x11ec4d584490e92)) (q (w 0x13e43a884f50eaa 0x283e0f189a2941b 0x3a423d847d1419 0x283c3a4814f030e) (w 0x13e401c874f06c2 0x28561f38508941b 0x95450dc8310e91 0x3a423d84490bb6))))) (q (q (q (q (w 0x287e24a8504943b 0x61a510c2550bdd 0x1d442d185fb143a 0xd84506813b09f2) (w 0x1d3c27c8a110ec2 0x283601c89f70eb2 0x181c32a858b103d 0x1d243a986330eb2)) (q (w 0x154429b4a0f941e 0x288e26a8504943b 0xe44fb8a0d141d 0xd2609d8348941f) (w 0xf8c27b85090ea9 0xf843aa83491216 0xd2602d875309ee 0x181c510ca211435))) (q (q (w 0x1d643a987510b46 0xd8c507834913ee 0xe44fb874f141a 0x260409587548073) (w 0x1d842f385db021a 0x1d3c01c812b940a 0x15d44fa40398672 0xb6a01cc0390693)) (q (w 0x27d643485dd0aee 0x209c0c387490276 0xe427c836113f2 0x21443a949f98e9e) (w 0x1d3c4fa8749140b 0x27d406985ee93eb 0x1d3c01c801313f2 0x160443481e493eb)))) (q (q (q (w 0x1d3c09549f98bba 0x95c2f7412b8672 0x27e429389f50e8e 0xe63a780390026) (w 0x1d642f7c5a30ca9 0xe61a4803893eb 0x1c421a4c8270e91 0x283626d89f985e6)) (q (w 0xd242828a0f8c82 0x4ec4da434981e2 0x1d541a486f2944b 0x11f44c084ab088e) (w 0x28442ed8753021a 0xd2619c874f0bce 0x17ac508c24b0bb5 0x283e26a8a0e944f))) (q (q (w 0xad4514c2eb13a1 0x17ac50785049457 0x1d1c5028a2d8e92 0x13dc3aa890b144e) (w 0x17ec5104a0589f2 0x17ec4188a2c9443 0x39409a4a278b46 0xa42f585db04b6)) (q (w 0x1254379810508f6 0x13d43aa8a2708fa 0xcb2513c7510072 0x4cc37946998d32) (w 0x28be17c89d0945b 0x2cc28d84e700e5 0x1f4368819b0076 0xf341e983e300ee)))))) (q (q (q (q (q (w 0x122c20f86f3137a 0x1194233847d0912 0x1d54510874701fa 0x289c3a983431432) (w 0x17ec50287510b46 0x1cb43a683490ec2 0x1c21783390eae 0x563ac8039002a)) (q (w 0x5201cc0350a91 0x207200ac9f70256 0x4ae3ae881f0aa6 0x20721a4c1070de5) (w 0x4ac3ac49f78a3a 0x28162d9861e8257 0x168c510c5530a6d 0x28c628e812a944f))) (q (q (w 0x1d2a519c6070ca9 0xd0c3a84a3593b2 0xacc3114a378256 0x28ee0ce83109473) (w 0xf8251ec47d0a05 0x7321b1c4f906c6 0x28fe146828f0062 0x1bcc520c0f108c9)) (q (w 0x29161f485029487 0x1d3c00a858f0675 0x291e0a784ce802b 0x117a524c4431315) (w 0x26045244a4b8686 0x1b1c3474a498676 0x132a347c32d0d5e 0x17a44c54a4d870e)))) (q (q (q (w 0x17ec3a9876108d2 0x293e3ac80150c0e 0x195431982f10e91 0xcec22184410c82) (w 0x543a7865d0b1e 0x2946527881f0eba 0x280c28d819b0da1 0x280e27b875107c6)) (q (w 0x280c28d830b046d 0x1bcc4de83cd07c6 0x122424580fb01ee 0x157c320845f08ce) (w 0x10fc22184410ec2 0x163c19d8a49085e 0x1d3c3ab872d0e9a 0x293c40f8015082e))) (q (q (w 0x1d4c27b87510686 0x1d64528875509ea 0x280e48585048abf 0xa3a2afc58b0abd) (w 0x17a44f74a4981a2 0x27164e2864093df 0x179419d843f0882 0x1a4c1964a4f8b1e)) (q (w 0x1d3c52780148d27 0x152401a835e949f 0xd6c2a74a518a8e 0x29562b3854694a7) (w 0x117a52bc14f0595 0x11cc3a9885d1216 0x295419e8015082e 0x29662af8527149e))))) (q (q (q (q (w 0x294200ac4730029 0x1d3c00a84f70ace 0x157c2938a4f14aa 0x187a00aca590eaa) (w 0x162c00a455f8aae 0x293e26a8502802b 0x288c52cc5e50c79 0x29760a782cc94b7)) (q (w 0x61a52fc03508f5 0x223c52c4a6181de 0x298e3a7865d0eaa 0x2842532c81f0ca9) (w 0x1741b14a678bd2 0x29140f28751000e 0x11f42bf8755059e 0x13541d883b509d2))) (q (q (w 0x296431f85db1316 0xcec00a8a630bca 0xcb2534c75d0e9e 0x14742eb4a6b8d2e) (w 0x29be1a1881c94db 0x195c28e89cb0bad 0x1d743ac85530bf6 0x29c63a883430256)) (q (w 0x154c2fd86570c21 0x293e527864294e7 0x1d245278a0d0a05 0x17ec1f486550c66) (w 0x1d7432b881f0eb2 0xe640f1857e949f 0x11ec08281010026 0x1acc292881d067a)))) (q (q (q (w 0x1bcc19686970d5a 0x11f424a8491091a 0x19543198749149e 0x1d3c3ab872d0e9a) (w 0x154c2fd86570b86 0x1d641d1875d103e 0x13e43aa87510ad2 0x18fa527c76109ea)) (q (w 0x286c4e585db059e 0x17ec32b83970afe 0x1d644858a710aa6 0x1d4c3b0881f0eba) (w 0x149440e49cb949e 0xcb434b86ad0d66 0x177c53984890902 0x1d441a1888f0c7a))) (q (q (w 0x1d344e5875509ee 0x15a42e187570e5a 0x1d842a9881f0746 0x293c3a987590eba) (w 0x543a7833b14d2 0x2076202897e8d2f 0x176c4e5c25d0c7d 0x1f41e74a1b8bca)) (q (w 0x29a62898310949f 0x1d2250dc0151435 0x27e60a7814113f2 0x29c603e86430312) (w 0x1b4253ac6590a05 0xed4204875114e2 0x5450d897f07f6 0x1a5e34b874f0676)))))))) (q (q (q (q (q (q (q (w 0xcb250dc47d0a09 0x3f414046a98d52 0x274e31989d294e3 0x134253bc3430a6d) (w 0x272a53cc633028a 0x1a5c2f385db002a 0x289e2fd8a2694f7 0xe7a071c0e308a1)) (q (w 0x29f62be857b00ca 0x1d2c49c82a50691 0x29fe272863c8693 0x19643aa8a818bd6) (w 0xd0c51885d69507 0x135431e4a318eb2 0x25fc1f18a75150b 0x1d544858a3114eb))) (q (q (w 0x1d4c3b0875114fe 0x2a0c511863c9463 0x28c427b87551216 0x5434b8a7b0ec2) (w 0x141a518c6970bd6 0x2a2631e8a8789aa 0x2a2e541875d07d2 0x2a2c4bf83e31511)) (q (w 0x1d442f587611506 0x28c427a84f90eaa 0x1a5e00a869714f6 0x27b2518c88f0c79) (w 0x16ea34bc6970a4e 0x17943b04a7b8aae 0x2a260a084ce9507 0xc1a545c14113c1)))) (q (q (q (w 0xc41464a8d8532 0xb2c3a44a8f851e 0x298c32b87609523 0x2a4e158862294c7) (w 0x10a2295c3270a55 0xc841b24429864a 0xd7e190835e86cb 0xe7a215c3250855)) (q (w 0xc94216439f8646 0xd861908360885b 0xe721d0c3230741 0xbf44b8439d8646) (w 0x26a619089a892e3 0x14222f0c5330bc1 0xc641a64a958cc2 0xe5618d8394869b))) (q (q (w 0x912299c5330bc5 0x6a40de42458356 0x14c62988588837b 0x6fa211c31d0845) (w 0xc641a541a98352 0xd2e0d68522837f 0x1492290c1ad0a41 0xd3c48741ad835a)) (q (w 0x149632e88548a47 0x1a8a121c1ab0485 0xc6c4de45898636 0x1a8e33085048bc7) (w 0x492487c31d13a9 0x182c32a4125890e 0x19ae3358004937b 0x12336c66d0009))))) (q (q (q (q (w 0x19a400246678cce 0x19a633a81b0800b 0x6c233ac6770361 0x19ec0d846778cf2) (w 0x19e6348832c8363 0x16a2196c6950659 0x1b1c35745a98d72 0x1a46363869a8cf7)) (q (w 0x1ac233fc6c70cfd 0x1b2433346958d92 0x19d636486748ccf 0x1233cc6c90cf1) (w 0x1b1434940058d8a 0x19de35d86768d27 0x1a82196c6bb0659 0x1ab4335469b8d5a))) (q (q (w 0x1a863568a6a8cd7 0x19b2345c68d0d15 0xc7c1a5466d8d1a 0x148618f85208697) (w 0xd2a0d6c31f0359 0x14bc290434b8a5e 0x6b629781ac8a43 0x4a297c3270a51)) (q (w 0x1cdc009468d864e 0x1abe18b80128d5b 0x4a358c7b90025 0x1f2400946b98f7a) (w 0x1b163e280128d77 0x4a363c71b0025 0x1f0400946c98f9a 0x1b6e36d80128e6f)))) (q (q (q (w 0x242241bc5ff106d 0x110c518490980c2 0x1d3c00a86970676 0x1d8440e812a93ab) (w 0x14dc23e85510c3e 0x542ec851d08be 0x181c34b89d5082e 0x1204350481d8eb2)) (q (w 0x13dc51b44818912 0x28de3ac84f50ea6 0x120451b86b30359 0x1d343ab875d14e6) (w 0x1d843ac84f50ea6 0x15ec1d785e512fe 0x170c40e85df0b9e 0x35c1d180150ad2))) (q (q (w 0x1a5c4ea83390852 0x13dc3a883430b46 0x12063ac84f50ea6 0x20763a380fd08cd) (w 0x153c0e48267051d 0x34406b835f0bb2 0xe7c19c84290012 0x15ec03284f509ee)) (q (w 0x1a5c2408527117a 0x167432a4481802a 0x28de317865493ab 0x28c2535c3b90b7d) (w 0x1d3c32b875d0b22 0x2a662c8897e952f 0x264254dc06103d1 0x55a4c8c00901a2)))))) (q (q (q (q (q (w 0xb6a54ec2d700c2 0x2a7e00680d503d2 0x134a550c14f0591 0x19ac3424aa3871e) (w 0x1014531875c8d0b 0x5045054a63876e 0x2a6654c875c954b 0x17724d6c4411359)) (q (w 0x2752553c5d90886 0x1d6427a87530c0e 0x2aa6240875b0c5e 0x105c32089f909a5) (w 0xcec4d685eb0bae 0x1d441c7874f0a52 0x12043ad862f09ee 0x183432b8a989557))) (q (q (w 0x1d3c29485d71506 0x2aa45558a630902 0x35c4c8881c9507 0xce454184170852) (w 0x1d4430383431556 0x1d6427a84f70ea6 0x26462cf8a36903b 0x1952541c9070ca9)) (q (w 0x217432a4a998b3e 0x2aae2fe86549553 0x29fa556c2a50605 0x179c2af4aaf8b26) (w 0x2ace24589d89563 0x134c2b6841714d9 0x190453f89f90b06 0x1d3c19d888f0bd6)))) (q (q (q (w 0x13dc3a8838f0b3e 0x29b6240875b0c5e 0x10a255ac0d10851 0xfb45274ab781ae) (w 0x2aee0e382909573 0xc4255ec9330b7d 0x105c2ed4abf856a 0x160c4c74ac1847a)) (q (w 0x155c2dd8a511587 0x2b1e0d9854c958b 0x2b2616b8a9b05a9 0x26d2565c0770311) (w 0x1bcc3888acd8282 0x2aa2567c19d032e 0x167c3178aa989ea 0x13dc3a884810eb6))) (q (q (w 0x267611e899c95a3 0x1d4c28d84b10245 0x19044fc83b709ea 0x13a45688a590bca) (w 0x24bc3a54ad394da 0x144c31182950612 0x2b442f2864115a6 0xa32568ca6d09d2)) (q (w 0x210a569c6210a82 0xbb43214843847a 0x2b5e07e818a95ab 0x23a256cc6310ca9) (w 0x1d3c4474adb86ba 0x29b42f68a9695bb 0x67428d4a9795a2 0x27e44da86f30962))))) (q (q (q (q (w 0x197c3a585e50c82 0x2b745688a6d14c6 0x2a5c3b084f50ea6 0x2b74562875c95bb) (w 0x1d441c78a970ec2 0x1d6c3a784f509ee 0x1934324881d0902 0x12065688a6d14c6)) (q (w 0x133c26884210bc5 0x14742e34a638c56 0xcf4074846694db 0x2b163028654952f) (w 0x2232568c4f50ea5 0x514267488d8e9e 0x29de2ce8a7695bb 0x118a56fc62b0ca9))) (q (q (w 0x2b8e2458ae181e2 0x1904388844f02fd 0x2b9609d89f90282 0xc44573c2670c81) (w 0x178c244845e95d3 0x62407b80fb0792 0x26ea244c4d3030e 0x2bb62cc8aeb8c56)) (q (w 0x61a577cae30de5 0xa945164af181d2 0xd263a582950692 0x1d62516c5990ca9) (w 0xb40094af394aa 0x214e11e885295eb 0x1a0e3ac82a50d05 0x171a57bc2e9157d)))) (q (q (q (w 0x2bee28e8af98bbe 0x1cb43ab8ae50911 0x17e43a7833b085e 0x1d443a9841d0c56) (w 0x1d8444684f709ea 0x1d6257ec4810ebe 0x162c53e4aff9496 0x1b4454587109603)) (q (w 0x1bcc581c19b0326 0x1bca583c48b160b 0x2c1c5818b0995c2 0x13dc3a885f9083a) (w 0x2c1e240875f15a2 0x2bf2525c41d1495 0x15b257ec761160e 0x105c2314b078a3e))) (q (q (w 0x2c3631486549617 0x2bce19e834315e5 0x28b2587c295060d 0x1952588c7610bf2) (w 0x14745794b138c5a 0x2c5e4dd8760962b 0x1d6a58cca2d0eb9 0x10742e34b1b9322)) (q (w 0x2c7e1318640963b 0x62a590c5f11389 0x22345904b2381e2 0x1d3c19d8afd094e) (w 0x2bf63018654911b 0x2c962f885930c79 0x1d6a593c13b1415 0x2a243884b299532))))))) (q (q (q (q (q (q (w 0x18ac44684d509d6 0x2a26240875f083a 0xf42595c5df0c79 0x166459585c7162a) (w 0x1014368875d00fa 0x146c1f18407076e 0x13d43a9841d1512 0x17e43158751111a)) (q (w 0x1016240875f0ec2 0x133a544c19315dd 0x1c440a0848909ba 0x13d43a9841d1512) (w 0x18ac3a8872d0eae 0x12043af87610bf2 0x8f416b4405880a 0x137631584ca8913))) (q (q (w 0x117a544c2af13a1 0x163c2c8852d15e6 0x1d7c3b085f90e9e 0x1d4c20e888d0902) (w 0x258c240875f09ea 0x11f43a8888d09d2 0x542c94405880a 0x1d3c19d85eb150a)) (q (w 0x2bce1f4850895df 0x2cae3a88b158eba 0x1d42596c3b10af5 0x7942be4b2f9652) (w 0x2a1432185cf141a 0x173c53a4b3189aa 0x1a5c00a87610a4e 0xe645988a4c94eb)))) (q (q (q (w 0x105c53a8a7d0af6 0x1d3c59780150d2e 0x175a53ac85d0ebe 0x17ac2128a851586) (w 0x17b45424b2f8676 0x1d3c5978b338b22 0xbdc351874a965f 0x2cd62f685910c7e)) (q (w 0x2842211c6a90845 0x1aa619d85eb084a 0x17fc3a38b2f166a 0x1d3c2cf838f1532) (w 0xe642bd4a118ebe 0x2cc65428b310b9e 0x173c4bf83b512ad 0x29342bd4b358a4e))) (q (q (w 0xcec5988b35149b 0x5434b8417084a 0x1d843a78a110eb6 0x1d445958a750ebe) (w 0x135450686429423 0x78c56d8a5494eb 0x109c00a88bd0a4e 0x29143ae4adb8d2e)) (q (w 0x2cae2f68956948b 0x1d3c53e857b0762 0x26144ab4b37802a 0x291459b85cf166a) (w 0x1d6c00a869714ea 0x2844319862f0e92 0x28463af87510e9e 0x134c02780c10cd9))))) (q (q (q (q (w 0x140a59cc38f0ae2 0xf0622f84cb0782 0x205c59dc01d0699 0x2cf61f48599079e) (w 0x247a59fcaed0ec1 0xf4c1f3804b010e 0x15442a3833d079a 0x134c21085c50c22)) (q (w 0xcec28f875915ca 0x160c2c8856d0ae2 0x17e4396874d0eae 0x15a4296838f0c56) (w 0x2c5a2e2c74f0b86 0x162c4b14ae58c56 0x2d062cf875b162f 0x135459f875d15ca))) (q (q (w 0x18ac54c4ae58ea2 0x1d545728504967f 0x1d6c1c78b0695cb 0x28425a1c5830b16) (w 0x258a508c75515ca 0x147c59d4ae589aa 0xe3c2b683cf079a 0x2bb43ae858b0eb6)) (q (w 0x18ac3b08ae50b06 0x2d162c58ae495db 0x16642cf875d0eb6 0x13fc33c869d15da) (w 0x12443a6875709b2 0x2bb63b0848d090a 0x2d1e27784f10675 0x9b431f4b498c86)))) (q (q (q (w 0xc1418382dd0692 0x1b4410b82330e96 0x141c1f183eb0b7e 0x2d0e3158b428693) (w 0x5044fc8b490e21 0x2d2e26889f98e9e 0x1d6c5a6c58b0691 0x2bac2cc859f0eba)) (q (w 0x1d84485875115da 0x2bb620b84ca95d7 0x1a5c29384171499 0x1d6c1c78b4a949b) (w 0xfa42834b4b949a 0x263e4c785d6969f 0xcec1c785eb084a 0x160c00a85910eb6))) (q (q (w 0x1d743a883490e9e 0x13325a8c751169e 0x62409583c98792 0x1d443b08adb13f2) (w 0x1d6c34b8417002a 0x4ac59a8b368257 0xe8c35086b3035a 0x5434b84250676)) (q (w 0x18cc31787490eb6 0x1d343ab874f16a2 0x1d8424684911216 0x2cda095caeb0ebe) (w 0x1d643ae875b0a4e 0x1d442d185990b3e 0x19542fd8b3c899b 0x1d6c3178b3d871e)))))) (q (q (q (q (q (w 0x2d462428491002a 0x1d7c5778b310d2d 0x2bbc59e875a95df 0x2d4453a87490c66) (w 0x1a743af84850eba 0x1d343ab84d90cf2 0x38a577c491091a 0xcea071c5eb084a)) (q (w 0x2bbc0718b319666 0x4ac26a84db0e22 0x1bcc575875f099a 0x1d3c508890b092a) (w 0x4ae3a887610eaa 0x11f43a88b150ea9 0x2bae2c58b289423 0x1d524d2c4471349))) (q (q (w 0x263a577c47d0a0a 0x18bc1c785eb087e 0x542c8875b0676 0x25fa4c7c74f0b06) (w 0x2bbc0954b3d949a 0x1d6c2cf85c495df 0x11f43b089630b16 0x13344c787508b8b)) (q (w 0x2694598498f8ebe 0x135c2e2875f131e 0x284457784d509b2 0x1d443aa874f0256) (w 0xf3434e8b3a8257 0x124427f8679079e 0xbe415a89d08b8b 0x11f45a6875c931f)))) (q (q (q (w 0x27463ad87611216 0x61c0c4801914c5 0x1b440c787110282 0x1cb43ab850707d6) (w 0xd4c2ac85469423 0x284454c89d094c7 0x124424684950de6 0x14143b08b110bf2)) (q (w 0x284613082d693a3 0x1712577c2330625 0x2d0c598c75b071e 0x13643a687570b16) (w 0x1d84572848509ae 0x2d04588875d13a2 0x2c443ae89d109aa 0x65451a86f295cb))) (q (q (w 0xf8c1f586d1031e 0x1d64531812b0a12 0x1d3c2c58b430a5a 0x17e42e184fd077e) (w 0x1d6a095c9630ec2 0x1d342c1858b1672 0xcfc34c89630e5a 0x1074231845f068a)) (q (w 0x1d343ab812b0ea6 0x136426a87610bf2 0x274426d871109ae 0x2d045728b110eba) (w 0x2c443ae89d109aa 0x4ac5a5875e8257 0x28d65a7875c93a3 0x298a572c33514f9))))) (q (q (q (q (w 0xdc42dd4b118a4e 0x17b431e4b3986ea 0xcdc0c784f31683 0xfac59e86d1066a) (w 0x13f4283834907c6 0x1bcc54c875b0ebe 0x28d4575847d092a 0xd263b0812b1216)) (q (w 0x2bae2df837b0b79 0x1aa259ecb110029 0xa3a354c74f0b22 0x11ec2ea8b438556) (w 0x1d7c3548a6306a6 0x153a354c1070eb2 0x109c474835d038e 0x15ec53e86970732))) (q (q (w 0xe663a785271622 0x1d1c35489d10eb1 0x28d41a485fb0bfe 0x242c3b084950de6) (w 0xf324e8c12b08fa 0x8d259dc3cf1676 0x1754207828f055e 0x1564531847b0b76)) (q (w 0x1aa44e88b3915d6 0x17fc3ac8747020e 0x242c23e83490bf6 0x1254379812b0ebe) (w 0x29321a4ca350ec2 0x1aa63a7852715ca 0x14124e8c5910675 0x1241e943498692)))) (q (q (q (w 0x7c2f1866309a2 0x1acc0d684650a7a 0x140c1f286a1114e 0xd0c1e08419083e) (w 0xf4a51ac7590b46 0x2b961a284650032 0x1d6a1cccb3d0731 0x30c0c34b4b905e)) (q (w 0x5242694b4d897e 0xd1c025866d169a 0x15c42e283cd079e 0x162c3ad859f071e) (w 0x1cb42c18a2d0eba 0x124434c84ff090a 0x135c26c874d0eae 0x13fe293857a868f))) (q (q (w 0x17141c3838f0eb6 0x13643a687570eb2 0x190a5a6c48509ae 0x13541a38b5385f6) (w 0xd243b084db0e22 0x63c0708130868f 0x278441786d10706 0x17141c784c30eb6)) (q (w 0x136c3888b5106a6 0x1254379848508fa 0x1d5c24886790d3a 0x1d6426b84d90e9a) (w 0x17163af875d169a 0x41c2e283991661 0x17ec2ff87590e8e 0x125437983470ca6))))))))) (q (q (q (q (q (q (q (q (w 0x1d343ab890b090a 0x4ac3af8761077e 0xd1e1a484d709b2 0x2cba1ccc4250bad) (w 0xe3c2b6851d14c6 0x17162c18b3d0eb6 0x167c2668b110eb5 0x4ac3af83bf0caa)) (q (w 0x17ac1cc44cd9632 0x17862f086108733 0x205a266c4cd13e9 0x2d2a4fac45f097a) (w 0xd0c3af87591322 0xcb435f85e10aa2 0x1d5c4fa833d067e 0xcfe26b84d90e9a))) (q (q (w 0x167c3ad85271601 0x1d3c3ac8b330caa 0xcfc3ae875f077e 0x4ac1a384cd0ea6) (w 0x1d6a580c3490ec2 0x2cbe2c1858b0ae2 0x190c53a82dd1521 0xf9c487804b165e)) (q (w 0x12fc57283cd07a6 0x168c1a1845f097a 0x1d4c19f875d1602 0x1d843968757099a) (w 0x4ac1a484d909aa 0x194c2e2433f868e 0x21742fd87590692 0x4ac3af8761067e)))) (q (q (q (w 0x136c38884d516a6 0x17b42ec412b8692 0x149c1a4c24b067f 0xfa41a38508897b) (w 0x1782095c12b0eba 0x19ec2a386bd0aa2 0xd1e28e87590696 0x1522266c5df14e5)) (q (w 0xb622e2c54f06ea 0x18e416b46bd85da 0x13042814a918bb6 0x2c06327845e95cb) (w 0x149c27f83b114f9 0x2cc62e8863e965f 0x13f4599c3bf09f5 0xb6c12e82d8967b))) (q (q (w 0xde41bf88709697 0x1a8436085e0969b 0x154c28184d909ae 0x6b41c4868e8bc3) (w 0x1a3e1f48a27102a 0x93c2ec4815867a 0x2d462938a278bda 0x2d4e28384c515e1)) (q (w 0xda5a0c0151681 0x1acc03b81ad1072 0x136426086a1079e 0x18bc315864f0ca2) (w 0x1d343ab803d0a0e 0x174c16a44c186ce 0x78c2838a0d141e 0x18cc3a484c111d2))))) (q (q (q (q (w 0x18bc3ad862b0ebe 0x1d6423d842707d2 0x1d7c317875b16a2 0x205431987490c56) (w 0x123424a86f316a6 0x1d642a985e108fa 0xfa45a0836716a2 0x1d343ab8b2b0eba)) (q (w 0x18cc3a4864f0ec2 0x18ac3af862f0eb6 0xcea2e9cb3d0256 0x1a5c59b8425166a) (w 0x18fa2f0c58b0e9e 0x55416c45cf8b9e 0x1a3a506c1e3102b 0x1d645228491091a))) (q (q (w 0x1d843a6875715b6 0x18bc3ad86330e92 0x1a3e3ae862b0ebe 0x27e420b83c90311) (w 0x1a5c00a85e10d1e 0x1d6c315875f077e 0x174c26a812b0c5e 0x26cc16b43c9967a)) (q (w 0x18fc23d85d101d2 0x162c59c8b4d14fa 0x174617983350e9e 0x1786082810111d1) (w 0x21a40a980dd01b1 0x178423d835511d2 0x140c23e84950de6 0x1d3c2e8875d07d2)))) (q (q (q (w 0x18ac3af84d50ec2 0xbcc50683bf167a 0xcdc27e833509e6 0x18bc3ad85d30792) (w 0xd5609586330e92 0x1bca2e7c5cf14f9 0x140c24684950982 0x162c3ae83e90aa6)) (q (w 0x11cc23a88e90b9e 0xbcc5068355084e 0xcdc5a884f30eb2 0x174c26a83c9066a) (w 0x18bc3a4875f0eb6 0x4ac59e86330c56 0x1d841df874f09fa 0x11f42578b088257))) (q (q (w 0x11f42578a4286ab 0x11ce20b8afe8793 0xb5a260c0d7153d 0x20bc3ac45039536) (w 0xf441c783430eb6 0xdc4368807d079e 0x173e1f1840d06f6 0x1b442e8c0f1140d)) (q (w 0x14842e345d38de6 0x29f42ac852a8bc3 0x2ca4347c58b10e2 0x1d842fc874f0816) (w 0x18ac1df8405066a 0x2c643af812b0eaa 0x1d7c31587610bf2 0x1b4612a828c880b)))))) (q (q (q (q (q (w 0x14ec14a89390366 0x154c3a58813060e 0xbb411c83129273 0x1a0e341875c93f3) (w 0x1d643ad855910e1 0x27da507c5a30b3e 0x15ec2a88759068a 0x162c43886a90bc6)) (q (w 0x1d6c20c841f070e 0x5044ed84cf09a2 0x1d5c26a84ed0e22 0x1d4c1b383bf0e5a) (w 0x12042058a0f09ea 0xe3c1a3856c868b 0x1d6c20c83430b06 0x2d341aa83c90b76))) (q (q (w 0x146c23e837306fe 0x1d4c2e18761068a 0x102c50784f510ba 0x4ac3aa84050902) (w 0x14745378758868b 0x146c53e8b2f0aa2 0x1d6c5a6858b10e2 0x102c50783450c5e)) (q (w 0xcd43b083bf0e9e 0x13d43a984050902 0x12021a2c12b0eaa 0x2aa43aa43478b9e) (w 0xd143ae85990256 0xd1e2cc834686ab 0x20bc3ac83430791 0xf26240837306fe)))) (q (q (q (w 0x10a21a3c3470a35 0x18d42eb85d904b2 0x1a0a2e7cb2f0a4e 0x24e2341c6f30916) (w 0x97c54846a98b32 0xcc0ab84290262 0xe141b280070012 0x1a0c1b2c337007e)) (q (w 0x1584286874b0d52 0xcdc2e787590686 0xd1c276874f077e 0x18cc3a4875b0792) (w 0x1d741aa862f0ec2 0x13d43a9885d068a 0x4ac3aa84050902 0x27e41b28122870b))) (q (q (w 0x5042e78561070a 0xd1c276850d0e22 0x18bc3a4875b0792 0xd143ae83550c66) (w 0x1d3c27a875310ba 0x10142408337077e 0x2c12091c12b0eaa 0x1d84567874b1566)) (q (w 0x1014240840b0246 0x1d5427a885d0ea6 0xf3a1a2cb190256 0x13d442e4347871e) (w 0xd160958755068a 0x48c0958b030ea9 0x118c26389b48247 0x3c43b0848b0c9e))))) (q (q (q (q (w 0x2b441a281230de6 0xc0a091c12b0eaa 0x8cc18a412b852a 0xd5630085ee868b) (w 0xac418743858eb2 0x151c01a81c88793 0x96c14844058a92 0x11f428445cf8526)) (q (w 0x1a0e09d81888bdf 0xcea354c58d0af5 0x126419d485d8aba 0x156c2a349398942) (w 0x151c1b98a5093ef 0x12cc255833a93f3 0x111c1da881a941f 0x290e2c685ba9037))) (q (q (w 0x16ea537c5f312ad 0x162c425c5571096 0xab43104a9188fa 0xbc43204a9f8be6) (w 0x2bf2559c5f31553 0x2b7c3af4adb8c56 0x2c0e129829295ff 0x17d4582c2ad0c45)) (q (w 0x2c6620b847a9613 0xbbc595c24705ad 0xd563158354966b 0x157a59bc52115f1) (w 0x2d060918b3d8be6 0x17cc5a9c2fb0c81 0x135426d871116ab 0x1d741f4850716af)))) (q (q (q (w 0x2d0609187551682 0x15ec53e83b114dd 0xe12537c74f0b16 0xe163af862b1682) (w 0x2d0619b83391119 0x233e2d18599119d 0x18f25acc14f13c1 0x223c2c78b5b8be6)) (q (w 0x187a446c74f111a 0x2d7e2ad8b5d8be6 0x22360918385111a 0x1bcc5b0c0f30e8d) (w 0x17cc31182b9055a 0x22343ac834308ce 0x48c3af8603083a 0x2d8e4cd8870911b))) (q (q (w 0x2b4257fc59915fd 0x1d7a446c385111a 0x2236446875b167e 0x1d7c446860315a1) (w 0x15041484385870a 0x29162ab8a44911b 0xa3a568c47d0d45 0x155c58a4b3f848e)) (q (w 0x1d1c3aa8a9f08fa 0xe14091875f0c0a 0x223630e888c962b 0x1d7c31588cf0ca9) (w 0x2a443ae4b658246 0x2a461c2812315fe 0x14b44fc846f0a8d 0x1d3c58a8b651522))))))) (q (q (q (q (q (q (w 0x2a463aa8385077e 0x1d62525c6011495 0xd563af8a9106aa 0x2b82521c99b1485) (w 0x180c25886f308fa 0xd5424f8753083a 0xd563af83850246 0x1d4a1c2c0151499)) (q (w 0xe143ac860708d2 0x27e42358696870b 0x1d3c417852706e6 0x29362f48b0488d7) (w 0x1a5c00a8a850709 0x1d1a1c2c64f06fe 0x11ac3ac8609153e 0xe162f283bf070a))) (q (q (w 0x2cbc52c4a85949a 0x563a7855b002a 0x1d643048a850e8d 0xefc1c2861f002a) (w 0xe1609183550bca 0x175a522ca450eb1 0x2bb42eb4a8588d2 0x190417d87109523)) (q (w 0x2914570c4d509b6 0x14d42948a84948b 0xc0c3a54a858e9e 0x190438882dd05f2) (w 0x141414a84d509b6 0x11f45428a450c42 0x2a161aa81230bca 0x1d1c54f86071489)))) (q (q (q (w 0x179454287530c16 0x1d54091835508fa 0x14a45484a45870a 0x1d3c5a7875d0aae) (w 0x187c3ad838f0c9e 0x2b8409183550bca 0x48c1aa8a450bca 0x2aea1c2c3850eaa)) (q (w 0x95416b45298206 0x11ac1b38a34948b 0x1d343ab85690d2e 0xd542e183bf0e5a) (w 0x11f43aa83c1082e 0x93c2ed43c1870a 0x163c52d472d8bd2 0x11f43aa874f1272))) (q (q (w 0x1a5a51ac3550246 0xefc1bf801508e6 0xf0200ac75308fa 0xd0c23e875513ea) (w 0xe1400a846b0eb2 0x1d4c1df83550246 0x9545b04473946a 0x1a5c2ed84b30de6)) (q (w 0x2c043a48465082e 0x1d7234bc47d0c66 0xf0423984d512ae 0x11ac3ac83430d2e) (w 0x17941c283bf002a 0x28d43a983550246 0x13ca00ac3851636 0x179452c863f05e6))))) (q (q (q (q (w 0xfa428387548783 0xe14594446b8eaa 0x11ce131863e870b 0x18bc1c246978b16) (w 0x11ac3ae86970eb6 0xd5400a85e50c46 0x135458f43858246 0x542f28623070a)) (q (w 0x176200ac12306aa 0x14741c2c5d7156e 0x19ec334446b8a6e 0x181c2354697835a) (w 0x2d0427a87530686 0x156c3ac88cf0aa2 0x120425685e50c3e 0x560918355002a))) (q (q (w 0xcea091c41d08bd 0x147c29b4355872e 0x233e2778b2088d7 0x7324fac52b0af5) (w 0x14cc2e341cd8aae 0x296e2f8833a946b 0x16a42af8695166d 0x28d22d4c5350eba)) (q (w 0x1a8435f86b30a42 0xacc202432d865a 0x2c9419d46958c4a 0x2a1631489d48d7f) (w 0x118c22f8021037d 0x2ade0a7818c9523 0xcec55dc58f12c5 0x2d344d284b495db)))) (q (q (q (w 0xe5c3544aff8b16 0x27564ea87588d53 0x19ba580c33709e5 0x14e2582c2250452) (w 0x27d20dbc555036e 0x6541884555870e 0x2c56158831093eb 0xe1258dc3b112f9)) (q (w 0xfec49e4b258c32 0x2d344d2833a927b 0xce425a4b298b16 0x15644bd4b37866a) (w 0x2d0612c82da92f7 0x187a34ac5570d29 0x2d7c19d4b618ab6 0xcb438883a3119e))) (q (q (w 0x133c40f85970282 0x1d343ab874f0caa 0x15a4306875d0c56 0x141423e848308fe) (w 0x2a0a196c41d0c06 0x280a1d1c62b0c06 0xcb63a983a3065a 0x195426585a90aa9)) (q (w 0x15a43af862b002a 0x11f4485858b0b56 0x1d7c20e86030a0a 0x8f42e643a38ea6) (w 0xe3435086c08aab 0x1d6428f84cb146a 0x11fc24386f30d2a 0x11f4242890b0906)))))) (q (q (q (q (q (w 0xe8c3ad852d0a0a 0x180c315841d065a 0x1d343ab874f0ebe 0x543a884f90ea6) (w 0xe3615c8622865b 0x242c24385e50de6 0x13e43a9850508fa 0x1d5419680150ea2)) (q (w 0xe8e0e38a52865b 0x11fe0e3835b0a99 0x1d42241c43f0855 0x16a63a9801509f2) (w 0x15ec2be839b03c9 0x2994360c58b14ea 0x1a4454848cf8a56 0x543a68757114e))) (q (q (w 0x14223abc41d0c06 0x135c26c875707e6 0x1d7c2d4875d0a6a 0x172a3abc755065a) (w 0x2bec4ab4a038bbe 0x18ac26a87570d82 0x10743018755065a 0x543a8875f0b52)) (q (w 0x18ac00a8751119e 0x16a43018755065a 0x16444b146c18ebe 0x233e2fb833a8eaf) (w 0x1d3c2ac8a3595c2 0x151c1a78a3494eb 0x1d44541875714ea 0xcb431584d5002a)))) (q (q (q (w 0x1d7c2d486030eaa 0x27543a786c10a5a 0x180c31586c10eb6 0xcb2360c75f0b52) (w 0x1b04485875516ae 0x16a63aa85a908a6 0x25fa1a7c34f13ed 0x1b0619d859114b2)) (q (w 0xcb42d485ed15c1 0x1074231432d8eaa 0x242e42b86548b53 0x16a24eac86905ad) (w 0x28d630189f781e2 0xa3253ac88f15d9 0x13dc3a84a83847a 0xe1200ac32d002a))) (q (q (w 0x17cc311432d8c6a 0x2bb62f9864095c3 0xee431f4afb85ee 0xdfc30c833b05ee) (w 0x18825abc4470e9e 0x2d5c2dd8635056e 0x1d84330874b15f6 0x2bee32e875d0cb2)) (q (w 0x190c320859114b5 0x2d5e3a7855d05ee 0x2d7e15b85f30c4d 0xbdc5b2c5f30c7d) (w 0x16d415b830e96cf 0x2d7e5af82f716ce 0x1d84330874b15f6 0x2bee32e875d0cb2))))) (q (q (q (q (w 0x18825b4c2f70c85 0x164419d82b70892 0xde440d8b5716d2 0x1d84330874b0e9e) (w 0x2bec32e875d0cb2 0x18fc225833a96d3 0x16cc5ab82f7076a 0xc3a3a7c74f06f6)) (q (w 0x16dc15b86270c6e 0x2bec5b4874f16ce 0x19643b086610e96 0x189e3aa865d0eba) (w 0x187a3a7c5f30c41 0x257257dc63d1036 0x17b43204b578482 0x2dae2f6863e96d3))) (q (q (w 0x1d6a5b6c41d09b9 0x18642dd4b6f93b6 0x1d7a5b8c5910c7a 0x12c424086f313ee) (w 0x1d4c23e864b095a 0x120600a862709ea 0x2ba2379c2670621 0x1d8432d874b05ee)) (q (w 0x142c289848115d3 0x174a240c0150c4e 0x174e3a5819d033e 0x1d4c27b87510cbe) (w 0x5432e875509ea 0x2dce15b89fe8c4f 0x5432f874b0c4e 0x29bc235875a8c4f)))) (q (q (q (w 0x207429583430ebe 0x15442ab855d0eb2 0x13dc3a8864d0c96 0x19843aa84f50ea6) (w 0x189c3ae8b5f0e96 0x12045ae80150902 0x1d4432d85d288d7 0x1d5427a875309ee)) (q (w 0x5423587610cb2 0x16d4133863e8903 0x120417b83130622 0x195c3ae865b0e96) (w 0x120600a846b0ec2 0x2b3c00a846b15d1 0x13d43a9865b0e96 0x11ac3b086590eaa))) (q (q (w 0x2dbc38845d3802a 0x135428684ed10e2 0x13dc3a884810ba6 0x196432b87550eba) (w 0x5600a846b0ec2 0x1882235c217061d 0xfdc283448184d6 0xc406880128ba7)) (q (w 0x1c4650b87128c4f 0x1d6626d82f30e25 0x15fa3adc62f0ee9 0x77416c475d83c2) (w 0x20760ea82008ec3 0x141a537c2a50ef5 0x77c16d4acf89b6 0x2d7e116821295d3)))))))) (q (q (q (q (q (q (q (w 0x14225b7c1d50421 0x287c37a4b75890e 0x2de611886d296ef 0x6225bdc92b0421) (w 0x8841824b7d8116 0x51c0a5866c96ff 0x86410d86689703 0x2e1604b89509707)) (q (w 0x2e1e0a4814d0cd5 0x139e27584e70675 0x2322275c4db0d45 0x86c0d848c98812) (w 0x18045894b898432 0x2e3627286429717 0xde42cc88710eed 0x2e3e1bf859f0eea))) (q (q (w 0x3412e84290bb5 0x17b427c83a10c82 0x1534296820b07c2 0x1dcc43887690a8e) (w 0x24142d0859d0e8e 0xcdc19a88710eea 0x1dac1bc837306fe 0x14943694b91971e)) (q (w 0x166c3a3876b012e 0xf842ba89629727 0x1dd426a876b1726 0x165c3b985470b2a) (w 0x11f426a8b910eee 0x2e3c1bc837306fe 0xb410581c886f3 0xde43268a1a9723)))) (q (q (q (w 0x2e4e17782d886f3 0xde45cac4f70edd 0x15321bccb8f0ed6 0x16543bb85c11722) (w 0x2e3e3ba859d0ee6 0x2e3c2dd83b307c1 0x16543bb8b370aae 0x13e427b859d0ee6)) (q (w 0x2e3e3ba859f0ed6 0x176c5c8c25d0c81 0x53c26d84ce972f 0xbc417d87630e26) (w 0x1de420e86510c82 0x111c224843f172e 0x1dbc3b68b8f0676 0x167c3b584f709f2))) (q (q (w 0x2e3e1bc87690eea 0x5043a389e116f1 0x1c4c27c876b0b4e 0x1d5c53a84f115fe) (w 0x26943b48b2906f2 0x2cb44ab49a58b16 0x26942ab86190a56 0x21c42c58b290b7e)) (q (w 0x175a4d2cb8f0ed2 0x2ca257fc449087e 0x168c3b58769072e 0x216c3b14b798ee6) (w 0x112421f85db10d2 0x8242bf4b998ed2 0x2e6419d858d0b7e 0xf8403b80990136))))) (q (q (q (q (w 0x16943b5874716f2 0xde43b487730b46 0x1d1a104c9a5171e 0x22f43b582070b4e) (w 0xcec2c686a90b7e 0x824293854f15fe 0x2e3c1bc8769134a 0x1dbc42a86d28413)) (q (w 0xe5c1f084f7012e 0x1dac2cd87470c9a 0x2d4c38948558b32 0x112422389a589b6) (w 0x193427b876f0a0a 0xde423e88550676 0x16643b58b8f0ed2 0x84a104c2090eee))) (q (q (w 0x78403348558126 0x22bc5ac876296f3 0x10241db83af0da6 0x1d1c2cc87770412) (w 0x206c4ab4b8f8b4e 0x11242cc87770412 0x1da41bc8b8f0676 0x2e661188210971f)) (q (w 0x1daa5cdc1df05b1 0x16025c7cb8f09ee 0x16dc1084b9d8a56 0x2bfa5cfc1df115e) (w 0x19342f74ba18a4e 0x2e3c5d1c76f07c6 0x16e41094b8f8412 0xffc5d14ba58a82)))) (q (q (q (w 0x1dac10485950eee 0x8265c787750b3e 0x48a5c7c43f0851 0x194c104833d08fa) (w 0x13c43604ba38eda 0x1d943b784eb0e26 0x14ac2df822f09ee 0x1d1c35483fb0b1a)) (q (w 0x1dcc2cb85a50eee 0x1db2360c3390ed2 0xcf429387790246 0x17a41c24ba786b2) (w 0x2cdc09187791753 0xcf4329847d09ee 0x8241ac876d0672 0xde43608653174e))) (q (q (w 0x1622360c20908fa 0x2e8c3bc4ba7809a 0x290437a4ba389f2 0x1da424b89d70eda) (w 0x82419e865308fa 0x165c5948776892f 0xcec5d18ba10ee6 0x1b06360876906f2)) (q (w 0x12d2520c1eb0429 0xcec1dc8a7b09ee 0xde43b484471036 0x1dcc1ac85950eee) (w 0x82436087750b3a 0xd6427b8b36896b 0x1b043ba859d0ee6 0x26942824ba38412)))))) (q (q (q (q (q (w 0x112425a864d08fa 0xde419d84970ede 0x12d432044978ed2 0x1da41bc833b0892) (w 0x125e5d18496896b 0x12d24d2c3d70411 0x16442f9862104c6 0x16743b9855714f6)) (q (w 0x16543bb89a5092e 0x260224bc6c10eea 0x212a25ac4a71486 0x1dbc326847d0b1a) (w 0x168c3b98557096a 0x167c3ba85990eee 0x1b063b484970ed6 0x104c425c2310425))) (q (q (w 0x29ec2bb8214934b 0x29440178035134a 0x12d4360893906be 0x8241bc87690aae) (w 0x168c3b9859f0eea 0x169c3a385990eee 0x142225ac4970ed6 0x8c436986c187d6)) (q (w 0x111c2248956934b 0x167c3ba87690676 0x1dac2cc877706f2 0x16342df4a43892e) (w 0x167c3ba85990eee 0x169c3a3864d134a 0x15ea5d1c5990eee 0xebc4d285bd0a7e)))) (q (q (q (w 0x290c2c682091746 0x16643bb85a70e8e 0x167c3ba85a30ee6 0x11f432684970ed6) (w 0x4bc1368a30934b 0xce425c8abd052a 0x14fc1178a7d0eca 0x16ec2df80330052)) (q (w 0x11bc288851306be 0x8241bc864d0ed2 0x168c3b9859f0eea 0x1dbc25a85a70e8e) (w 0x1dac2cc8777134a 0x1dd43bb858b092e 0x125c3b5859f0b32 0x82621f8ab48053))) (q (q (w 0xe7a1bcc24f05a9 0xece2c0857d0766 0x9224bc25905ad 0x22ea012c0bb0706) (w 0xe2c2b840bb849e 0xb6406982d48717 0x12e61dc897e896b 0x13422d4c6030b51)) (q (w 0x5040c449a5871e 0x29f60ed856e9487 0x18fa5d1c1b30405 0x187a5d5c30505ba) (w 0x154429c4af995f2 0x2ebe498854e975b 0x15fa5d8c1db0ae5 0x15541494bb3903a))))) (q (q (q (q (w 0x104e1d78412976b 0x24825dbc0cf0025 0x7745a54bb983de 0x2ef60e182909777) (w 0x153a5dfc1b30509 0x76c3f84bc18392 0x1fcc20186e09787 0x1e1a5e2c221043e)) (q (w 0xd742a74bc39786 0x2f260f28580978f 0x8f412082db0f05 0xd661ac854e9797) (w 0x18fc5e6c3b909e5 0x8845464bcf8c82 0x2f4e10b81fe97a3 0x153a5eac1db058d))) (q (q (w 0x8025ebc02d005e 0x241419d4bd98442 0x2f764d7871e97b7 0x7fc16381b31505) (w 0x2f7e2ed87f49507 0x29fe2f28a7f0709 0x272a5f0c55d0b75 0x24e41c24be38b1e)) (q (w 0x17642eb8be3064a 0x17640868aff0bca 0x1ec36e410d8bca 0x19745794be38116) (w 0x2f96045818a95e7 0x197c1824be781de 0x3f4305846297d3 0x2fb609f871c97d7)))) (q (q (q (w 0x4fc3934bef8f06 0x22c3cc4bf18f1e 0x1bac11687a697e7 0x83c02d8af497eb) (w 0xb6425a805b8422 0x2fde1f5850695eb 0xd7a5fcc35b006d 0x149c2a74bfb8b8a)) (q (w 0x1e841a1879a97fb 0x300613182d497ff 0x176c601c4410851 0x300612d8c00980b) (w 0x301e1f583f70fb1 0x302639584950ddd 0x302e3c384db0e29 0x16f2606c4db0e25))) (q (q (w 0x178c1e74c0f8b16 0x30460e082928bc7 0xc42609c5e50c7d 0xee42c94c1585d2) (w 0x190431f81df182f 0x306e1338c011833 0x1c260ec2f105a9 0xeee0bd817f0776)) (q (w 0xc4260fc1df0765 0x1602610c2e91802 0x3542ed4c2383be 0x305c3204c25892e) (w 0xbb41894c278c7e 0xba460d83109853 0x30ae0e282129837 0x101e203840d0675))))))) (q (q (q (q (q (q (w 0x103601580310425 0xa441468c2d976e 0x2e365c6899a985f 0x2d1c1da888f09e5) (w 0xdfc2b14c318896 0x188461ac6231867 0x277c03082d6986f 0xc3a61cc26104d6)) (q (w 0x19841834c3b85da 0x18fc6188642987b 0x30fe2ab85bc9863 0x2b72620c0770421) (w 0xbc431f4add8c66 0x198432a4c438be6 0x311e54d891a988b 0x1732624c58b0c7d))) (q (q (w 0xbdc45c4c4b883a 0x313e1318620989b 0x802628c6611519 0x313c3204c5397c6) (w 0x103c19d4c4f8be6 0x315e300853698ab 0x20ba62cc939171d 0x43262dc37f06e6)) (q (w 0x166c32a4c5d8a4e 0x3186597864298bf 0x318e2c685590675 0x31963c9848b0ded) (w 0x27fa633c37b0acd 0x122c3814c698552 0x121c3fb4c6b890a 0x1c02636cc6b0e1e)))) (q (q (q (w 0x1fac637c7df092a 0x136c56e4c6d98da 0x31ce130828c98e3 0x31d63f884870e11) (w 0x31de38684870fe9 0x23da63cc05d041d 0x7844354c7b8386 0x31e663c821290d7)) (q (w 0x15463ec3bd00e1 0x31fe0bf81830c86 0x2eda640c2bb1475 0x320e16b82d903ba) (w 0x321615d82eb0621 0x15fa643c13f0311 0x4fc1644c89876e 0x323607081389917))) (q (q (w 0x19b2647c08b0ed5 0x219a648c6990102 0xae464648678b42 0xe0c09c4c8d941e) (w 0x32562b2837f1927 0x325e19a8339096d 0x189a296c3270a59 0x11b41044627864a)) (q (w 0x11b66358c6e8413 0x321258dc3231635 0xff45f04c6b8322 0x30460858c1098df) (w 0x6da071c49b01c5 0x180c09141b78bfe 0x126e1928c588247 0x29f262cc65d169d))))) (q (q (q (q (w 0xc742114a7d8c62 0x28b632e8a2c8847 0x2ab2347c32f0d1d 0x19642844aad8cb2) (w 0x326632d8abc990b 0x27625d7c5ff175d 0x181457c49d98cb6 0x27c00380a095f3)) (q (w 0x4440048112813f 0x15f4032839e8143 0x13bc07141118af6 0x44e12c8c2481c7) (w 0x2f4253ec5a114f9 0x166c5ec4bd18cbe 0x30962cf89dc97b3 0x2b8a55cc5991571))) (q (q (w 0xcd43474ae38bfa 0x2a163008a848d1f 0x23264dc65f1099 0x173a002c0050ce2) (w 0xe41af408d8382 0x6f201cc82f0a4e 0xbdc18740238046 0x7aa338c2a9037b)) (q (w 0xc3a64ec20f18f2 0xab41474c9f8552 0x328e0d982129943 0xa3a652c6b50359) (w 0xac1484ca784ba 0x32ae0e18c369953 0xa42656c0d50bb9 0x17142b34caf9956)))) (q (q (q (w 0x26b41c24cb18a92 0x32d603281e49967 0x32e62be8cb78af6 0x32d645e8cb509fd) (w 0x1f4265dc5570c41 0x134a65ec6e107da 0x13b43204cbf883a 0x330e124828c9983)) (q (w 0x1884662c261051d 0x2fee5fd854e998f 0x260e1c3838f1305 0x33263fa85a90fbd) (w 0x10a665c0cd02ad 0xaa46264ccd8706 0x1c0ab891a989b 0xffc0d04ccf8012))) (q (q (w 0xef40394cd18806 0x334e04b80b4877b 0x2b5266ac0cd05ad 0x41c1474cd78b16) (w 0x336e004815699b3 0x1f6a66ec1c31961 0x173266fc6eb07da 0x81c1874ce18a3e)) (q (w 0x2406174890119c7 0x55a33bc6770d11 0x1a2625a82d900c6 0x2bd2672c0f30b51) (w 0x3b43364ce783be 0x33ae12382da99d3 0xb52049c0930429 0x6541894ced84aa)))))) (q (q (q (q (q (w 0x1b44018828e99df 0xc459f4cf184aa 0x33d6636850499e7 0x33de12382ad0519) (w 0x18fa67cc48b0b51 0x99c6134cfb8b6a 0x14bc1ae854c99fb 0x17c4223862299ff)) (q (w 0x340e2c085929a03 0xf82654c02d1951 0x11c44d4435186a2 0x341e0e082149a0b) (w 0xb6c684c0cd051d 0x94c68482d29a17 0x343e02f88449a1b 0xa3a688c2470519))) (q (q (w 0x70c1464d138212 0x1894133855e9a2b 0xb5a68bc55708e2 0x155c2024d1985e2) (w 0x117622e818a9a37 0x1daa260c4c10bb5 0x188268ec7d50376 0x1ffa68fc63f0b6a)) (q (w 0x29da690c5a50b42 0xc3a53bc6010a3e 0x147c53e4d1f9a3e 0xbdc2f98d1e9a47) (w 0x34962f286209a3f 0x18c40ed85a10ae1 0x34a61c787d09a4f 0x245a695c6310595)))) (q (q (q (w 0xe3c4e949178c5a 0x34be17682d49a5b 0x347a698c2ed0c7d 0x18144ae4d33856e) (w 0x25763f487010eda 0x34d631686290f19 0x1c0269bc6091005 0x1dd269cc0fd01de)) (q (w 0x141a69dc76303b6 0x196450f4d3d8cb2 0x254a69fc7f50e1a 0x7ac1084d418c0a) (w 0x1c526a1c007005a 0x350c0e74d458282 0x1e120e5c1cb1a8f 0x1db26a4c6f701e2))) (q (q (w 0x34e669c86f501e2 0x290a6a5c6590ca9 0x353e38a8d4d80f6 0x20126a8c48b1469) (w 0x20826a9c77b0376 0x17026aac5a103b6 0x440ae4d578806 0x27943a44d59801e)) (q (w 0x356e04583d28e93 0x2ee26aec0fd0505 0x357e10181ff0096 0x26726b0c13f14c1) (w 0x184c41b85390bbe 0x358e11e8836933b 0xa426b2c2990605 0x8fc1424d6799e6))))) (q (q (q (q (w 0x4140094d698182 0x17cc46541018202 0x30e466a80129ad7 0xa34147803104d6) (w 0x1f426b6c26104ce 0x35c627c8d6f8116 0x35ce2d3808b0405 0xa3c6bac0e9104d)) (q (w 0x1e1c13082671aef 0x244a6bcc7b51ada 0x1f7a489c13b029e 0x61c07e81891ae2) (w 0x1dbc3aa82611226 0x62a489c26b1af2 0x216c3c34d7180f6 0x262620e89889af3))) (q (q (w 0xcea6bdc93d10e1 0x182c3f4434f869e 0x204c3d24d7d8c0a 0x16843eb481392ea) (w 0x196c40749758b4e 0x8dc05b4d7f8cbe 0x91c480828c816f 0x24061168312846f)) (q (w 0x176a11bc2a9046d 0x18cc2684d8184aa 0x141426a8ae69b07 0x1f7c181865b05ba) (w 0x196c14a811708da 0x1c7a573c14f136a 0x61a660c2e11982 0x1ec0c44d859a72)))) (q (q (q (w 0x1f3a6c4c14f1b0f 0x1f941c78d8b89ee 0x18b416f86969b1b 0x363e2488a148d2f) (w 0xa426c8c1d703fd 0x7145294d938206 0x36562d0865494a7 0x7fc100801b0351)) (q (w 0x365e12682d68353 0x22026ccc29d0cdd 0x54c16b4d9b82a6 0x367e2e2833a9b3b) (w 0x6a6334867f0351 0x18246be85270fc5 0x17e429387e89b43 0x14e26d1c7eb10ae))) (q (q (w 0x8e2a98a210046 0x84233fc6690cfe 0x17e02f8a2183c2 0x8a411082250cfd) (w 0x36965eb8bfa8cff 0x19526d3c09b1481 0x52c33148eb91d6 0x36a625886228297)) (w 0x36ae3b68d650e01 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(10,1425454),(17,48851583308845705665837686090501570600),(18,70427603630808318149271692),(20,119309226336310),(28,73450914556265487358607560),(45,7158129430352400441490),(47,1058470169058599051),(70,100617059221639),(73,788223404419457159),(79,113261375783055),(80,117659959230615),(91,594274090083935931278956806284),(93,136905506963643),(113,1094492921246490777),(128,968380582781444234),(134,136905507037410),(136,1062978719843991756),(137,1099011912359174291),(145,63227824889926),(146,4353868498392762998809),(149,101713416036412),(165,117570471193471488425607174),(172,12483526811),(173,806211407535628314),(190,495449290626908177),(212,18278953995426495849550566622847369250),(214,194621209395299),(216,1819509227992186914),(219,4464607518428148195369),(222,12953518256),(223,12027736546106405347334),(229,8634112156677162008743),(230,9187564044322335940742),(260,14564352151),(283,106115422937263),(289,34458075451054093767082002),(290,1378164162030886930),(406,8966185097194175643860),(415,16309305522),(418,1085473625417711761),(419,495454788252196878),(420,16309305527),(421,194621209362531),(422,12027736550504451858438),(423,75264155684702797849788610),(424,7674777890850203615367),(426,8670924591577570017474),(428,1040455773166624934),(431,963883583378350214),(432,1035941177416278150),(433,569515289851756770775348134022),(434,181855382048789458900420213348846143520070603411497105),(444,133603280773290),(450,1099011914909532372),(453,36876296268389994860224554),(454,136905573990553),(458,12175328513094859710474),(460,133605831139541),(462,128656686547147),(463,113263389532298),(464,128656552321162),(465,1040455772629557383),(473,1058470171071824010),(477,56825417187140972093505674),(478,130302598029450),(480,75264598451603160558043323),(484,1121502422705299632),(514,1044962122311057582),(515,1013426478418247825),(518,96768768532615),(521,8265082710607321956496),(529,282280555275775397087943393298),(532,117661972979858),(533,133055135768722),(534,133055269986450),(558,65426780905486),(565,106115490054193),(566,1008923974476701785),(569,16376496313),(575,1044962121035997319),(576,136904768463032),(577,133055471313042),(580,103366643630131),(587,1094478076094660755),(589,1121515618388508818),(593,977399330331181209),(602,103366643761299),(604,74962293182699961126068424),(606,133606435250359),(608,73753441168057331587858579),(614,1103448436743397464),(622,63228093284426),(627,1013431425616593053),(629,53332220059677),(639,1094504467595583690),(641,8633923006042299809963),(656,194620672491619),(657,8892371093803075444872),(658,62128917250065),(660,1040432681274515591),(661,16242229475),(662,16242262243),(663,15705358563),(664,1639371844329504812),(665,204517216788564),(673,136355079839911),(682,6604483882421463040082),(687,1121530463808970968),(708,262466865186225991416331452422),(724,63227824889878),(738,127008761258150),(743,12282282134),(744,47834057613329),(745,576522881220706321),(752,876498424405501562999670620242),(753,18278913391001066450715762082715910150),(759,119305602342992),(787,116009685147786),(817,14351864145614343323654),(818,36876480744838482845556778),(819,14499438098204019736582),(820,1747451633954258978),(821,14942159955973048975366),(822,15089733908562725388294),(823,1842027226129039394),(824,12953510064),(826,1769969632091111458),(827,1427696060410953762),(828,14499591248083033849922),(829,3187043),(830,136905506881720),(831,164716273994856706980209827997576545574946),(833,1269774),(834,11326598117525976858630),(836,914334090999971996),(837,3350845),(838,124804368777350),(839,8929309628392195866825),(840,3187015),(841,14647165200672710262850),(842,75264524642109967362801817),(843,2494998854764282201223629224869922),(844,15052993570294320398402),(845,3318091),(848,14942313105852063088706),(849,53332488683585),(852,1085496717980852429),(854,80273610948643),(855,80273610948675),(856,80273610948709),(860,1035908187906162790),(861,1089951383434608754),(862,106115422830746),(863,75264487762129319485833410),(864,576514084523597841),(866,1080944184179867760),(867,702641815480746012),(868,1116972981198831736),(872,1094477526137757862),(877,657604719695413264),(889,134703127953568),(904,6715317474747401044022),(918,136905506832571),(923,1053922586415644778),(932,56221470655545737980010554),(935,16712007864),(939,16175038669),(940,6973711533054597242934),(941,128655075270710),(942,1062978718233125003),(944,846779546028163211),(1033,8855301942176215605295),(1034,846779545692643467),(1035,508960089509019718),(1036,126457662546031),(1037,121510599205058),(1038,770176012641493006),(1039,131956831797359),(1040,495422350444281873),(1041,576496490189807633),(1042,35667370426252419142180911),(1043,483350),(1044,136351925075990),(1045,9150666047626010296409),(1046,103366643826715),(1047,1094503917638443206),(1048,70376663924795),(1049,576527830432489575),(1050,576527830633816167),(1051,544971292731129894),(1052,6161744005855139651682),(1053,455617249380839685924370309218),(1054,453139857111976738960368787554),(1055,129758144315587),(1056,15839617219),(1057,100615380738099),(1058,1058448728514674830),(1059,103366643630123),(1060,828762948495417479),(1061,1085463728604979342),(1062,576522879072927791),(1063,1080949679992873053),(1064,5838954551),(1065,101167351095319),(1066,792729752825897095),(1067,136354878636151),(1068,131956831281259),(1069,483342),(1070,9187564044324886380738),(1071,136351656632407),(1072,136353804632183),(1073,126456051998839),(1074,136354878374007),(1075,481917598943272974),(1076,8965991420966902775942),(1077,1062978716488294539),(1078,102816283074587),(1079,3691192334),(1080,132506923630800),(1081,1044962122311065775),(1082,1121523864993988761),(1083,136905506832562),(1084,132506923581642),(1085,103914385440826),(1086,1121530463808848073),(1087,102816283861146),(1088,963850593868234838),(1089,1008910230916694074),(1090,1008911882130563130),(1091,864771402066083904),(1092,1008886590141939808),(1093,837749804301860922),(1094,75264229494205337832972438),(1095,123709890822338),(1096,1040432131049119914),(1097,1117005969500332110),(1098,963875885588340800),(1099,819735405792378934),(1100,9150548936445525671993),(1101,1040432131183337622),(1102,9150593984536427307062),(1103,9150593972441799458873),(1104,1117015867252465760),(1105,1121496924475826326),(1106,963876435813646394),(1107,14315123807345938333762),(1108,1117010367815278650),(1109,106115422896282),(1110,103366643826827),(1111,1062978718233223343),(1112,1117025761380720704),(1113,1116998272918937664),(1114,1117015865104982112),(1115,1089988770453708864),(1116,1085473625686343855),(1117,136905506963634),(1118,1094504467595583658),(1119,549502382632525850),(1120,136905507012824),(1121,136352327802993),(1122,9187528005075795230806),(1123,136354475286641),(1124,132504909906065),(1125,136354475802753),(1126,1117015865105063990),(1127,134703866249410),(1128,1121520015226888345),(1129,1035945575462789254),(1130,15704998011),(1131,131956831969391),(1132,1044962120432017583),(1133,1040432130981970062),(1134,8486340029205837258813),(1135,8929061886975671803965),(1136,842269348726947979),(1137,1089976668779077696),(1138,927847088032440384),(1139,15503745190),(1140,783706608773414958),(1141,69521130762116625404444758),(1142,927821796849270862),(1143,8634085096041432768608),(1144,123155772080155),(1145,1117019166458519654),(1146,932347939015483531),(1147,1117025214578606256),(1148,131957099716711),(1149,133055269232743),(1150,136355549806721),(1151,103366643867818),(1152,869298093920878737),(1153,842274297670213779),(1154,132505715417264),(1155,131957100232815),(1156,1090000867430719627),(1157,9150621006130567921774),(1158,1053965469784858720),(1159,247614305056154502556540813318),(1160,1080987070167130256),(1161,134705208213600),(1162,38690090871222504845148185),(1163,517946946456313882),(1164,797197610338566158),(1165,12550873242),(1166,4353949547791886106646),(1167,2028448957264014187361744988487686),(1168,247607956756593337525648572422),(1169,8596759265629327753272),(1170,797197610338533390),(1171,770182610516664346),(1172,614082944101267448821977718844),(1173,97315369525308),(1174,806209208243904534),(1175,103912439291960),(1176,752166012715458582),(1177,97315369525304),(1178,1116976274834137143),(1179,9150422825756194070571),(1180,1121515618656944322),(1181,102814672461867),(1182,1085484072456282306),(1183,4058747597217444741134),(1184,129207784136843),(1185,72846488503903778604712080),(1186,576527277119430704),(1187,132506923581610),(1188,9039454100151123853362),(1189,96216797241383),(1190,576496490391207965),(1191,1103505068840812700),(1192,1058448728581857422),(1193,4353949547791953354790),(1194,14764908605),(1195,134156593750236),(1196,1116999922856960055),(1197,36876591447815424003498039),(1198,73147908112887313594777650),(1199,545000429789265945),(1200,4353949547791953354774),(1201,1933532),(1202,16376365249),(1203,1085497268072218825),(1204,103912439291952),(1205,8596759265629327523896),(1206,134155184119995),(1207,136903963353276),(1208,1080959577744744497),(1209,38690090871215907775381529),(1210,128656685785135),(1211,4058765613815044628518),(1212,9150449786876590481433),(1213,1085494518957596873),(1214,995414828352340162),(1215,9150670557827942711496),(1216,1121520016837673154),(1217,8707727987383154073664),(1218,995411529817456834),(1219,7084396498901283635258),(1220,36876591452328369815248951),(1221,9187577558973267247304),(1222,1058442130840731787),(1223,12953297049),(1224,70376663900239),(1225,684627416971264024),(1226,9039481123398356762680),(1227,12953452704),(1228,16616688732438838669006218255830958086),(1229,1085491219483205826),(1230,330775730749548494280787476455270182740006),(1231,1094477526070509718),(1232,4169459582458442948622),(1233,1094477526070542490),(1234,549497984585949210),(1235,963856087936098331),(1236,977398780709625990),(1237,1094477526070411414),(1238,133605831188693),(1239,576496490391142429),(1240,819750799357165583),(1241,1269782),(1242,5838684185),(1243,1094498968359362743),(1244,101167351906451),(1245,576527830633832558),(1246,576527829895405623),(1247,127007620407462),(1248,1099011915513651410),(1249,47832715468825),(1250,136905574023384),(1251,66524816048184),(1252,549504033309442113),(1253,16376496307),(1254,508960089509019662),(1255,1121528813870252208),(1256,1085497816552898754),(1257,6174621755),(1258,73449401725068866288173190),(1259,1013429226861772953),(1260,72845455022316502953500697),(1261,58830046748701),(1262,4501501008774590750762),(1263,16443203754),(1264,5301813265),(1265,3959660566),(1266,576527830432210991),(1267,576527830633791591),(1268,129207784562893),(1269,1099011914909311159),(1270,16309305554),(1271,136905506963639),(1272,67075712827451),(1273,1103515513060393154),(1274,869298094524833937),(1275,531487983854608409),(1276,70126220951343373106135234),(1277,680108420825276486),(1278,133604756594739),(1279,12953518240),(1280,237590),(1281,9039454100151123722290),(1282,9187577559523492823249),(1283,5301780497),(1284,106115221422237),(1285,5838921754),(1286,1058449279075721355),(1287,1121515617918664857),(1288,134702792401050),(1289,12953321625),(1290,576514084523597897),(1291,70375254458397),(1292,14362984545),(1293,119305602343004),(1294,8596714223584733315142),(1295,576527279267217433),(1296,1058442681200525451),(1297,121504625598552),(1298,10402586649),(1299,16309305531),(1300,869297544769020057),(1301,106115422724249),(1302,549504033309335631),(1303,106115221397657),(1304,1099008066551611586),(1305,576527829895536727),(1306,63227824889881),(1307,70376663924843),(1308,1121530462130856089),(1309,1013416031648415897),(1310,977351494393888848),(1311,1035929081647349934),(1312,8633913992245169733770),(1313,237582),(1314,1094478076094898330),(1315,67076383981627),(1316,950360688727310483),(1317,517970587902730319),(1318,136905506881719),(1319,495439944778072081),(1320,70126220951341723301773506),(1321,1040455772629491847),(1322,9150666051479267770566),(1323,67074236309546),(1324,136905507045596),(1325,1121531011081502914),(1326,67074169126954),(1327,7969961829222340280455),(1328,3691200537),(1329,1085494518957662409),(1330,8855473078960982540406),(1331,136905506832567),(1332,1013429226123526328),(1333,1085489020191482032),(1334,8375371313497647243346),(1335,9150404751430072582169),(1336,531472588544073778),(1337,544999334170386520),(1338,1058469621718909122),(1339,4243233079294843084879),(1340,50582501416989),(1341,1121528814205984976),(1342,486447590205251631),(1343,9187573053174348259542),(1344,133606502310101),(1345,3732416490002581859377729702846506),(1346,70376462573671),(1347,121504625598544),(1348,869298094457725081),(1349,5301837841),(1350,576496490122706969),(1351,101167352135815),(1352,807172572689278726433099333704),(1353,1121530462130938039),(1354,53332220182593),(1355,896299346894184530),(1356,576527830432440399),(1357,128654538793115),(1358,6936818042713121456274),(1359,16712007863),(1360,67074236309554),(1361,549497983914860570),(1362,5838921757),(1363,133605831123122),(1364,16376365243),(1365,576527830633791575),(1366,544988885588344857),(1367,9003092100538791796940),(1368,9187573055923462799573),(1369,16711909563),(1370,117661972979863),(1371,3959603214),(1372,62127709175825),(1373,15772385485),(1374,8892393607397863071800),(1375,106115489857689),(1376,134156726722611),(1377,8744779075131332714570),(1378,576527830231138359),(1379,127558852591655),(1380,1053945679448522926),(1381,1171482),(1382,5838708761),(1383,70375254392861),(1384,119303521927233),(1385,75264635322574957228515506),(1386,129757137608891),(1387,5838921742),(1388,576525630872313915),(1389,70376462598231),(1390,50583038287901),(1391,70376663965806),(1392,16711876792),(1393,66526292623385),(1394,4722920478956031967307),(1395,67707741938115237351219225),(1396,1058448728716075162),(1397,132506990485680),(1398,16711909564),(1399,1085473625686147217),(1400,1237018),(1401,62128917250127),(1402,7158183480145401471146),(1403,106115422748825),(1404,616564265231199967617458257975),(1405,9187577556774378152130),(1406,576527830231138391),(1407,133605831155925),(1408,1008927826257715356),(1409,842273746773524627),(1410,15089945614032249954338),(1411,36876480744838482845556810),(1412,136903694917815),(1413,950324398467506198),(1414,576525631207882859),(1415,101713416036400),(1416,8966203116541158547657),(1417,576525631207882811),(1418,1121502422705299616),(1419,16175161564),(1420,972895730300797011),(1421,121510599155912),(1422,4501537042520553046103),(1423,16376365241),(1424,136903963377877),(1425,5838675982),(1426,75264598438093461523185876),(1427,10402586679),(1428,1085496717376848066),(1429,103366643867802),(1430,1062978719844114637),(1431,73450951463264434129584322),(1432,1094504467058360499),(1433,15034138703),(1434,102816619405466),(1435,1117015867454570701),(1436,132506990485703),(1437,807170154837630486127003123784),(1438,136905372786904),(1439,102816686727318),(1440,1094477525197996179),(1441,100617260572822),(1442,16175161437),(1443,121509458231453),(1444,1062959476242874525),(1445,12550750362),(1446,132506923507913),(1447,576522881220706383),(1448,133606435250363),(1449,16376365213),(1450,16711909533),(1451,4353949547791953354777),(1452,5302083601),(1453,16712040668),(1454,16712007896),(1455,869290946491195534),(1456,1121530463137759433),(1457,8892389116998885998786),(1458,16712040636),(1459,16712040641),(1460,16309256380),(1461,16309387452),(1462,63228093325386),(1463,96768768458795),(1464,9187564037178396377293),(1465,16711688352),(1466,576514084456497177),(1467,55011733179191314420039734),(1468,71031845175179849388621963),(1469,6457126115808912089148),(1470,5301985306),(1471,576522879072960559),(1472,15089733922307694616582),(1473,14315123796898765725730),(1474,8670902062582504743057),(1475,1823994135250690054),(1476,14905419607257471377442),(1477,576523981604839483),(1478,8892393616749148782780),(1479,119311374639250),(1480,16376365235),(1481,102815746990234),(1482,113811668074550),(1483,134156727845074),(1484,1085463728873414798),(1485,1058449279075868826),(1486,1090000317876617386),(1487,72846451542859436610936974),(1488,1094503917571219669),(1489,752161614132011022),(1490,72846377854976078946623630),(1491,262466865186225991416331493382),(1492,1121529913046384852),(1493,1099008060040945712),(1494,8596714223584733315110),(1495,69823804902845401987997718),(1496,36876296263881447094837295),(1497,71335294236765365886902286),(1498,453136230334535913870138818642),(1499,873796744135131270),(1500,2028404386888058061867123749240838),(1501,102816082509963),(1502,1040432681274695830),(1503,752166012648308758),(1504,8523413684433464967302),(1505,8634085135073625366571),(1506,67707557569739948162424879),(1507,1040455773166289031),(1508,8670987639222433071242),(1509,62265952296756033513513011),(1510,1067476271821914268),(1511,1099001468609331356),(1512,508942495712141337),(1513,797197610338566182),(1514,4501487472134567903279),(1515,127008760782983),(1516,508942495175229454),(1517,8892308041209067618480),(1518,64683287310041693892862000),(1519,9003020029747459407968),(1520,1121528814205796553),(1521,113259361722383),(1522,5301985302),(1523,43434400669721),(1524,62126769537072),(1525,48384350765111),(1526,927827290380263451),(1527,927843788289327131),(1528,1080966175620202523),(1529,927847080649941007),(1530,8929021365024385925136),(1531,576514084792033297),(1532,69823103782471361639809159),(1533,8523413693231168536710),(1534,1094503917571063974),(1535,8486466149785069477952),(1536,12550873258),(1537,121510397894802),(1538,9003105604190109843602),(1539,1080977166776803345),(1540,9150287705671201398812),(1541,1008908581582118970),(1542,819740900598718518),(1543,132506923630768),(1544,968374537145409671),(1545,136905507045564),(1546,106115422945440),(1547,131957302051037),(1548,9003092075247473909931),(1549,1080970025991790752),(1550,12550815914),(1551,8670987641421523443850),(1552,106115422830752),(1553,1058470170803527855),(1554,549497984988602410),(1555,134156526633148),(1556,106115422879904),(1557,1040428282691043463),(1558,7158142941701373878410),(1559,58639691477384140665700490),(1560,1062964424447901884),(1561,131957033582809),(1562,9187577558973468688568),(1563,1121530463741853880),(1564,16443203723),(1565,106115422945456),(1566,53330676482096),(1567,1121528814205984944),(1568,96768768688143),(1569,16712040635),(1570,549504033108009025),(1571,1053945129558458539),(1572,134156593750204),(1573,4501537041969656291378),(1574,132504104657071),(1575,16712007900),(1576,436884901674221593),(1577,7600707137191037755434),(1578,8892285521561663324305),(1579,4243246590093725286470),(1580,62128917282895),(1581,1094503917571219657),(1582,136905507037415),(1583,576527830432489519),(1584,73450951463264433122853052),(1585,72846525446946367144100034),(1586,9150422813659485626426),(1587,136355549880529),(1588,12953510048),(1589,1121502422637977753),(1590,1117015867252736089),(1591,1121528814205788361),(1592,53331817357341),(1593,134702523932838),(1594,8634085116382599127127),(1595,8929233021562488823895),(1596,96768768655499),(1597,74962293209700666021634215),(1598,130301792723082),(1599,8117414157133615890576),(1600,1121520015226929305),(1601,58639839069350577686372486),(1602,66526963761232),(1603,3959660558),(1604,1058460825156141226),(1605,549472143847866397),(1606,75263159416379038799962248),(1607,927841582420713487),(1608,16617053857906804222925970537476907014),(1609,70427898891316682862829716),(1610,74961998034774437586477204),(1611,1008925627905581208),(1612,8892393607397393309752),(1613,62126769504303),(1614,1053944579198673062),(1615,106115490046128),(1616,136901480038550),(1617,96768768458791),(1618,224308023345251),(1619,103916198355094),(1620,101167351849095),(1621,75264635363083714307678375),(1622,1094498966211616915),(1623,75264635363083714307678358),(1624,1117024664487215270),(1625,1099011914909589718),(1626,8966180598543021457582),(1627,8707921672960638042283),(1628,1062978719843827886),(1629,1121530463808970936),(1630,8265069165717538734161),(1631,549502382296875034),(1632,604182749144672084602846158907),(1633,101167352037523),(1634,134702523932822),(1635,1121523862913605782),(1636,8929233055646141317142),(1637,85772310077578),(1638,128103306305670),(1639,102816753614983),(1640,8892272009660383592600),(1641,62871780364736984255660168),(1642,846779546229465235),(1643,1085496717578084539),(1644,968375087236792473),(1645,85772309971079),(1646,9150666051479267631279),(1647,8929151952371149840465),(1648,36876591447820373215297586),(1649,7121289990348647784615),(1650,517962341498150937),(1651,8670843516337842946223),(1652,123615100178949695544115210),(1653,102816619511962),(1654,1094478076094898346),(1655,869298093987963025),(1656,1094477526137757831),(1657,842274297670328455),(1658,74961665921305922442633308),(1659,136901748514982),(1660,544998782669103126),(1661,1099010815867453617),(1662,131957100347577),(1663,8634121186418619629703),(1664,136904030462136),(1665,8855504632750777385130),(1666,977394382192959622),(1667,824254950485901447),(1668,828762948696760467),(1669,6899911046516069187731),(1670,6936818046012461760659),(1671,8670987630975357599883),(1672,102816686727334),(1673,968375087236792467),(1674,1040432681274720431),(1675,1121528813870309527),(1676,12550815898),(1677,9187564043226314096814),(1678,8486430115490425069607),(1679,136905372475576),(1680,128658296397871),(1681,4243237584543737667631),(1682,136905507012792),(1683,486447588594638895),(1684,1008919573410086987),(1685,481918149437243418),(1686,58830046748731),(1687,106115422896298),(1688,134156257861819),(1689,16712081601),(1690,128655343706227),(1691,1089997561647743031),(1692,117659959230487),(1693,8633913996085943459883),(1694,66526963794000),(1695,8929233021562958790748),(1696,517946396499173414),(1697,8633913992795529732231),(1698,102265050841115),(1699,70730646787499311175688359),(1700,963872585039691799),(1701,549505682912428129),(1702,3154354193),(1703,837755296490577937),(1704,66528171712537),(1705,9150620988537844391975),(1706,481917598943272977),(1707,1085495067438088337),(1708,13087752347),(1709,495439394686681135),(1710,531472588544073766),(1711,149740858133950312406943198715644687302662),(1712,32439284244505),(1713,806210858115325990),(1714,576496490458308633),(1715,842274297670189191),(1716,4353697344012589162515),(1717,134705208361089),(1718,134703195054263),(1719,1008919572671488015),(1720,3154296849),(1721,43433930907686),(1722,1237051),(1723,101167352135739),(1724,123157785346062),(1725,8892389116998013542594),(1726,133055269232695),(1727,136355549028417),(1728,1099011913835569335),(1729,50582501416986),(1730,117659959230490),(1731,3154329617),(1732,3959808017),(1733,123709420126286),(1734,1053966022224822347),(1735,576527279267110985),(1736,4058549434985549766694),(1737,828762947891437703),(1738,576527830432440367),(1739,103366643630227),(1740,123617129618052973334986786),(1741,64684431138816591129526358),(1742,846779546229514387),(1743,8523413692131522920614),(1744,8670992149414633193527),(1745,9150643531281301692502),(1746,8523413693231168536719),(1747,70729798237268071574225031),(1748,1121530462734844057),(1749,64684246648843008999956540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16346d6c3970afd 0x1fa41208aa09b5f 0x177455384289b63 0x9f613e82c89b67) (w 0x624165807716dd 0x36d603b821296df 0x25726dbcc8b0e3d 0x904187898f052a)) (q (w 0x25763c2876d0fd2 0x36e62f482b70c45 0x198a6ddc1b3106d 0x2ac419d4dbd81f2) (w 0x273c204840f141e 0x36fe1b5891e9563 0x209a6e0c8610ca9 0x96c1884dc39a72))) (q (q (w 0x97412d88b89b8b 0x372621184ce9b8f 0x1f3a6e5c65116dd 0x32740e5859f0a46) (w 0x153a0e5c58b0fca 0x25a2291c21307be 0x373e10b8dcd8cc2 0x304c32083b9141d)) (q (w 0xa5444c85e50c46 0x1ec410b8dcf060e 0x248a6e7c79b0cc2 0x27843e749238bbe) (w 0x384587826e9ba3 0xbec10b864d0bda 0x1f8c293833e9ba7 0xe0c1be85c09bab)))) (q (q (q (w 0x37520e5c9050396 0x72c3f385930b2e 0x190431f8b4709e2 0x1ec46e982fb0bda) (w 0x13b46e787de8397 0xdf617d85ed0c82 0xb74319814f16dd 0x1702482c37d0f0a)) (q (w 0x1ec42ac84fb127a 0x162c64e8d43039e 0x13bc5a384ed15d6 0x37026a1c7b116d2) (w 0x373e3cd865f1826 0x2c141f7848d0d31 0x1fac4a28d3d0a0a 0x1ebc070826f0572))) (q (q (w 0x197c3b6873b0fc2 0x1f7c3198dcf0c6a 0x13545a384ed06ce 0x24146a187e716d2) (w 0x1e143d881cb06fa 0x193418241cb8f36 0x2512482c2e106fb 0x34943f58d438cb6)) (q (w 0x17b410b863d0b6a 0x8c40d2850f1b9f 0x2fa43f34dd38f36 0xb841318dd317d3) (w 0x85c3c2871f0f36 0x162c6c68d829ba7 0x17b4320863f09aa 0x1c7c09f8231034a))))) (q (q (q (q (w 0xb843b68dd317d2 0x1e140e5871f0f36 0x85c4824d8d842e 0x374e3308304920b) (w 0x1e141708dd78fbe 0x324c2dd4dd9842e 0x18ec447840b095e 0x98c3d88dd91b9e)) (q (w 0x85c1708be904d2 0x1e6c0e5871f1b1a 0x2182649c7850eda 0x1a8c56c847d0c3e) (w 0x374256cc7df0cc2 0x162c3f28ad909ee 0x190431f84d50b6a 0x4fc11886df0bda))) (q (q (w 0x85c4828c9317d2 0x72c38f879b05c2 0x18cc5b749058f0a 0x1c7c09f82e115b3) (w 0x72c48287850f36 0x241601681ce8397 0x72c69c88270f09 0x2dbe01f80b88397)) (q (w 0x195213ec27d0ca9 0xbec5b44be98cb6 0x85c6eb879a9927 0x373e182879a9b1b) (w 0x146c17d85b71719 0x197c3f587e70962 0x36340c98dcf0cb6 0x2e3610b879b0f62)))) (q (q (q (w 0x226221ac4350a65 0xb7410b830715da 0x36363cd87df0cc2 0x167c3f38b170fc9) (w 0x35f432a4dcf8b32 0x376e3f4862d1bb3 0x146c66085f71335 0x197c3f587e70962)) (q (w 0x1f3c6e78ddb0cb6 0xb746c6819309ee 0x2e343cd876d0f62 0x36360a78dca971b) (w 0x1e126e5c59d0fc5 0xff42e04d8d9b1a 0xcec3e787e30ab2 0x1f942fb859f0b3a))) (q (q (w 0x373e3d885910b16 0x226418385ad0c25 0x17cc326879b0fd6 0x1db46be8dcf0fce) (w 0xb7432086430bbe 0x18b455045ad9b1a 0x376c3b64d8d8482 0x1db46c687e89b9f)) (q (w 0x283c3124ddb8f0a 0x196c2f987ea9bbb 0x1e143cd86411b9e 0x2e342d68ddb05ba) (w 0x322a2d6c1cb0f0a 0x1db43f482410c5a 0x322a5c6c79b05c2 0x1e6c2d6871f05c2)))))) (q (q (q (q (q (w 0x72c3f482410c5a 0x1e6a2d6c7850eda 0x17945a949299252 0x322e6ed892916a7) (w 0x2e3449485e51721 0x1e142d68c8b0e3e 0x2964502851a9253 0x1f9c6ed81930bca)) (q (w 0x19843ef84b10cbe 0x1e6c494865b0fd6 0x1e1449486491b6e 0x1902494c5ad047a) (w 0x24a416e8b8d84c2 0x72c3f445ad8b5a 0x1db43c2823d0482 0x36ac32582809253))) (q (q (w 0x1c043b68d390532 0x1fa46be89609917 0xb745c681ca9b57 0x24a42d6879b1916) (w 0x1c0469c82991b56 0x1e6c3b687850b5a 0x16b63198aa08397 0x3d407c80470cc5)) (q (w 0x11e09f89e30312 0x3e4331804b0599 0x18cc0c3818901ea 0xa5c3348b8d829e) (w 0x1db439d87e10f5e 0x103c5b74c8b8f36 0x8a436f87e7031e 0x2e3403b8669044e)))) (q (q (q (w 0x1cec3f087af0312 0x322c1838217029e 0x2d1c27687df0cc2 0x16b416f82e10e3e) (w 0x370c3cd876d0f62 0x72e3c289290396 0x255a113c2dd16d1 0x9046db42298bbe)) (q (w 0x179432045ad8c5a 0x263c63685249253 0x8b436f822f0fce 0x6743804b6f8fbe) (w 0x2e3614a829f0622 0x370a645c2b51475 0x36ae0e58785131e 0xbdc18782b51b09))) (q (q (w 0x1e1409f8ad89b6f 0x1c7c09f8db695b3 0x36ae0e587851b56 0x1f7c32c84d519e9) (w 0x2b3c38f4db78fd6 0x1f7c1fb8b6f1b9f 0x1f9c32b822d0dbe 0x36125b7c7eb045e)) (q (w 0x2dbc6458197134e 0xbdc32082670622 0x2b6616e8ad896df 0x1c7a6b0cd610e01) (w 0x2dbc6d54ad995b2 0x2a1a5b7c7850396 0x1f7c1fb87eb0cae 0x8b436f822f0fce))))) (q (q (q (q (w 0x13dc4d38dd0950f 0x8b436f8a8709da 0x36ae2e986de950f 0xc3a56cc98f15b1) (w 0x36dc56c8dd1856a 0x1e140e58b6f150e 0x2b64287899695b3 0x72c3c28b6f150e)) (q (w 0x2b6629287de950f 0x11f456c8c811b85 0xbdc2f982b70c46 0x34cc3f3822d0dbe) (w 0x2dbe17b81ca95b3 0x361409f895d0e3d 0x2dbc18789290576 0x72c543878515b2))) (q (q (w 0x2b666408d8492bb 0x197426a822d1b55 0x2dbe3ef8d330fce 0x11c1d6836b114d) (w 0x59c28285070872 0xbe438f813f02ca 0x1cec3f087af05ba 0x1f9c32e84d50eda)) (q (w 0x2a1c4ae87df1a66 0x370a023c7850396 0x2dbc023830f0576 0x25740e58a870f0a) (w 0xbdc6408d60808f 0x1e1402384ed0e3e 0x257454381cb0eda 0x72e2d28654808f)))) (q (q (q (w 0x169c6c5495d8c12 0x35a41644a878ea6 0x160c53e4b6f847e 0x35a61a58a7c9ac3) (w 0x9fa6c5cd390505 0x16d42024dab836a 0x9de13b818a9b6f 0x52a6d5c29d1b55)) (q (w 0x3d46de4147828e 0x6e40da89988297 0x6326dec1d703b2 0xadc1884dc38296) (w 0x19b465281b69bb7 0x2f520dbc23f1332 0x22ec652c7e5047a 0x14e428e8ddf821a))) (q (q (w 0x6ec2f286210aa2 0x37863b686090b4a 0x25726f1cc0f0fcd 0x37963b687df0cc2) (w 0x37926f3c08b0409 0x11c3a987850c66 0x162c65a4de58f36 0x166c2d087e70fca)) (q (w 0xc0a65ac0470ea6 0x26626f4c7df0cc2 0x7d416382cb02a2 0x1f843d783010432) (w 0x1f7c33087850e76 0x1d4c3b681b50372 0x7d41804deb808e 0x1e6c44c8de883eb))))))) (q (q (q (q (q (q (w 0x88461f87e69bd3 0x15bc0ff8583042e 0x147429387e503b6 0x22f22b7c7e31bbe) (w 0x75450787e50b1e 0xb1c33e870117aa 0x37ac14a829904e6 0x32d42b7876d0f62)) (q (w 0x1e1402387530fc6 0x22f62f8893c8adf 0x1f3c2c58a7b15f6 0x166c2d387e7118a) (w 0x17326efc7e30f62 0x1b0c29085c9086a 0xa5c334866f0cf6 0x10d40fa827e886b))) (q (q (w 0x9045ea82c703ae 0x1f842b787e91afa 0x1d4c3b687850e76 0x18343ef8661008e) (w 0x1f9462e87e883eb 0x37a40fa86310c5a 0x1e6c3c28de50fc6 0x86c040899883eb)) (q (w 0xafc10281ff0032 0x16940dd88370506 0x248c2a4427f85be 0x35ea21ac5270bb2) (w 0x190c2778b470ab2 0x1f9c3f287cf0b16 0x1ec42cd85a10b4e 0x9fc3f186550adf)))) (q (q (q (w 0x1db439d87e10f5e 0x1f7c33080470ea6 0x7d4170871f05ba 0x21843f5879b0f0a) (w 0x9fe3c286331132 0x283c491cc510e01 0x15443f3861f0442 0x147429785390b16)) (q (w 0x24a427784f1070a 0x1f7c3d885e51826 0x6ec2d286090a6a 0x14cc21d84ce9bcb) (w 0x6433580c30b96 0x80c36181d90586 0xbfc0d8866f03fe 0x9044a98285052e))) (q (q (w 0x16940dd8de50fd2 0x1cec3f087af0c12 0xb8438f82df05ba 0x29f43f242ff8c1a) (w 0x13bc1c2851d0a4e 0x179460989290b06 0x377c3f245338fc6 0x35f432a85cb8b42)) (q (w 0x1f7c33082ff0a66 0x18cc170871f05ba 0x1e143cd81f504fe 0x7d602387530eda) (w 0xa5418782f9134d 0x81410b81850506 0x1694165827f83fe 0x154c6f142ff8376))))) (q (q (q (q (w 0x80c29d82170aa2 0x14ce2d280190042 0x1f9c1018217181d 0x14f42a88553003a) (w 0x366435a81ad0a72 0x75c0db85330506 0x1ebc3f282ff03b2 0x6ec2d2873b0fc2)) (q (w 0x76c13f8d2a803b 0x75c2998920836f 0xb1c6d5828503b2 0x6ec39d87e10f5e) (w 0x9fc120801c84ff 0x6ec5b781b70fca 0xbe42b7401d8b4a 0x1e1465a87e90b5a))) (q (q (w 0x7d402387530eda 0x2d1c4df8966836f 0x160c2c386430fce 0x2664359834b14fa) (w 0x269c17c81510cd6 0x36f421a82cb0fca 0x1ebc11e823f04e6 0x170c3d8873b0fc2)) (q (w 0x6d40dc81b30fc6 0x1f8c0db865482a3 0x1d4c3b68785003a 0x196443081f5008e) (w 0x26620dbc7df0fd6 0x18cc0db427f8032 0xadc6f041b78f0a 0x304a17fc76d1b62)))) (q (q (q (w 0x22ec28e82f71ac2 0x26b435f45338fca 0x329229dc3370672 0x11c3a9878518ba) (w 0xbfc3f18c5d0a66 0x1e14023875303ea 0x166c3b68dd9036e 0x1f9c32e80470ea6)) (q (w 0x1f7c0fa81b71a66 0x214040866a85ff 0xadc5d68d248a67 0x317428e87e30376) (w 0x18b43f287e9021a 0x166c17f864f0c62 0x1e140db8d330fce 0x7d402387530eda))) (q (q (w 0x7c60f88d90836f 0x195217fcd4b0fd5 0x34cc3f385878cba 0x1db430485a505fe) (w 0x7d43ef80470ea6 0x17429f83e08b5b 0x1aa41cb81e583ca 0x35ec49e84f31b5e)) (q (w 0x162c321863f0896 0x15bc3f387e50f9e 0x1ec42cd85a10b4e 0x6dc16e80470ea6) (w 0x266402684d28d7f 0x177c20b861303a6 0x1ebc29385d90bba 0x7fc11e873b0fc2)))))) (q (q (q (q (q (w 0x8143b682830032 0x74e3c280470ea6 0x16b43f186bf05fd 0x190217fc7df10c2) (w 0x305c49446138bd6 0xb7462e86bf9826 0xbfc0fa8d33036e 0x161a0dbc5ad0fc6)) (q (w 0x11c3a985ad0b96 0x7d417f8d330fce 0x6dc6be41f58fbe 0x1e14319876d03ea) (w 0x7d62c585be836f 0x34ac102804904fd 0x10440fa87e503b6 0x86c10c87e70dbe))) (q (q (w 0xa0c10b8221043e 0x1f843d78301106e 0x6ec2d2865b0e76 0x1b7c20881f485ff) (w 0x85c110821f0fce 0x1f942d6c3010b0f 0x161c0ff46c38cb6 0x86c13f45878b4a)) (q (w 0x7fc1028283009a 0x161c3f2827f8ae2 0x1ebc15f86430b06 0x6ec2d2873b0fc2) (w 0x1c7c27682df05ba 0x6ec41b82ff05c2 0x161e32d85ac85ff 0x10442df858304fd)))) (q (q (q (w 0x87c10c87e70dbe 0x76c18082170442 0x1f843d785870fca 0x1fa465a865b0e76) (w 0x226417f87e30482 0x6dc3f588610f36 0x1e143b680470ea6 0x16b632d84348b0f)) (q (w 0x10441a58d610b7d 0x2e0c3f386df0cf6 0xc0410b8221043e 0x161c0d985ad0fca) (w 0x1f8411e82410fd2 0xbfc3f1865b0e76 0x1fac430879b1132 0x1db40238753036e))) (q (q (w 0x2f54361434b8f0a 0x1fac3cd88990696 0x1e140238753036e 0x17140d981d28697) (w 0x1ec4293858f0676 0xafc16082df0cb6 0x226417f87e3196a 0x11c3a987eb10c2)) (q (w 0x13b432085eb0c86 0x6dc3cd82e10e3e 0x9043f4834b05ba 0x9fa0e9c7850eda) (w 0x9fe39d87e10f5e 0x6d4334867b1ad1 0x160c0e987e504fe 0xafc3f48cb50c86))))) (q (q (q (q (w 0x1f8c39d87e10482 0x1fac430889905fe 0xb743b680470ea6 0xb8438f84ed05be) (w 0x6dc3cd87850696 0x149c2f58d9e83a7 0x9fc2e487e884ff 0x6d4334867b0a42)) (q (w 0x1cec3f088370366 0x177c3f287e30f62 0x1f9432186410b1e 0x74c6ca84ed05fe) (w 0xb7416f82e10e3e 0x1e6c44c865b0696 0x11c3a9876d0f0a 0x74e43087eb036e))) (q (q (w 0x1d4c2d28cb50fc5 0x614141427f808e 0x1f8a0c2c2050596 0x1fa40d981bb086a) (w 0x1fa400e8dd48583 0xbdc5b5401d8eda 0x743f242ff8b16 0x763b68241047a)) (q (w 0x1fa20c2c1db0309 0x6140dd824102a2 0x295a00ec76d003a 0x1f9c17f87e503b6) (w 0x9043f4801d0cae 0x14cc0d8401d8eda 0x7c410281ff043a 0xb0439d87e10f5e)))) (q (q (q (w 0x1db417f87e70cae 0x362c3b641518fd2 0x61616e8c8b10c2 0xb8c4cc839313a5) (w 0x1ebc26a84ed0e3e 0x6d45b4873b0fc2 0x5443f281850372 0x1fac00e82dd057e)) (q (w 0x1fa411f823d10c2 0xc5200ec76d0482 0x1c040ce829517a6 0x2240c64151853e) (w 0x7640eb82c51332 0x1cec3f087af02a2 0x1f3c13a8273053a 0x1fa413f801d09ee))) (q (q (w 0x1d4c3b687850482 0x74c3f581b7008e 0x1db469c8280803b 0x2e3455082dd1916) (w 0x1db43c28aa105ba 0x74c43087eb036e 0x14744a4401d803a 0x1f942c589470c7e)) (q (w 0xb7416681d503b6 0x5461ff85c08113 0x36142f282b91b51 0x2246c64185829e) (w 0x195432f87e7029e 0x1fa46be876d0482 0x1db43c28a87030a 0x740db80470ea6)))))))) (q (q (q (q (q (q (q (w 0xbdc49440478f36 0xadc33e898109d2 0x11c00e81b70f62 0x53c48b876c8113) (w 0x61416e8ad8830b 0x11c04487e9029e 0x18cc0db8785003a 0x31143ef401d8f0a)) (q (w 0x2261c78d82808f 0x2ef20c2c40918a9 0x1e142cb87e31aea 0x75446d41b5803a) (w 0x31e461641b980ee 0x74e0e18bbd051a 0x1e1457382ab0e01 0x2daa0ebc7eb003a))) (q (q (w 0x30ba0ecc58b05ba 0xc120f8cc7b10d6 0x81c4a341d983b2 0x98468a828d0a56) (w 0x7646eb82dd0c7e 0x1ec42c581f1042e 0x76600e87df0cc2 0x9742968cfb10e5)) (q (w 0x74c146824b04c2 0x1f942ce87e30386 0x743d881d703b2 0x7c6133847283b3) (w 0x2ad210ec9bb0fd1 0x17b42ed828f0882 0x17e4589423f8496 0x2c5c11f82738fd2)))) (q (q (q (w 0x743ef86610f0a 0x345429742758fd6 0x30ba13fc24b067e 0x17e4023429d98f2) (w 0x18c413f82bf8fd2 0x1e140eb82750fca 0x1f9c0ec87eb003a 0x9d65758c3083b3)) (q (w 0x720ecc1d90f35 0x135456842c1855a 0xb042f98b170c46 0xb8e47d8654858b) (w 0x155c2ce852f13de 0x1f9c3308a9f118a 0x1e143f28631003a 0x2bfc12b842885ff))) (q (q (w 0x176433e834b8bae 0xb1417f44358bca 0x1e6c3ef81d90fce 0x215c418878483b3) (w 0x1fa2162c7df0cc2 0x3fc44042ff8bf2 0x161e0e18c9c88e7 0x18c42d6c6611215)) (q (w 0x1e6a33dc5950f0a 0x1a0401141d783ae 0xa8c16f86750d2e 0x1f846228307060a) (w 0x7413887850e76 0x1ad2011c5690cc2 0x18b433f81ad160a 0x1f8c42b80230b5a))))) (q (q (q (q (w 0x9c43c2873b0fc2 0x8e2b487eb003a 0x368c3f4862d008d 0x6d40118cdd0a4e) (w 0x743a987df0f0a 0x19ec3ef40238b56 0x337413f852c808f 0x1f94023801d0b56)) (q (w 0x7643cd81d70046 0x6d462240238ea6 0x19f46198d24808f 0x23ec3168046835b) (w 0x16ac3c281ad0fd2 0xdfc5a340478fc6 0x6d633e8d251252 0x13ca023c2c1008d))) (q (q (w 0x19042c78d01168e 0x17cc12e855b0c7e 0xb040238d15153e 0x11e00e87df0f62) (w 0x30d20ebcb8b0fd1 0x7413fca9f0be6 0x974613467b8b56 0x19ec0e1828d0be6)) (q (w 0x16ac01180470582 0x1e6c00e875303b2 0x11e4978c308047 0x2eaa0ecc84d0fcd) (w 0x251a160c6610bda 0x85c160852b196e 0x1e6c0f987df11ee 0x1f7a160c0230b16)))) (q (q (q (w 0x2d1c5ee467b9b9a 0x103c4b3467f8f62 0x85c11a867f0d03 0x34f233fc58b0f36) (w 0x135433f81f507c6 0x1f7c3308785162e 0x19fe01181f30f36 0x1a5e32a85a70f9d)) (q (w 0xb063f5867f0581 0xb1233dc2210cf5 0x1e6c16087e70b36 0x12f400e42c58046) (w 0x1f9c2cd82c504e6 0x1f7c33087850582 0x9ce3f580230f36 0x1e1431885ad0fbd))) (q (q (w 0x18fa160c7e50b42 0xd2428e8dcd1ac2 0xb1600e87850bda 0x29f42b983a90a61) (w 0x87416287de8b5b 0x18c43f587df0cc2 0x90a10ec7850b42 0x1c7c16382cb0286)) (q (w 0x7413887e105f6 0x170c3c281db0c62 0x156420785c08287 0x19042c889848487) (w 0x17b40a185db0c7e 0x90c00e87b10496 0x19042c889f28287 0xb8438f8b470c86)))))) (q (q (q (q (q (w 0x1e140a187b105ba 0x86436f82bf0486 0x87410b821f0436 0x1f942d086310fd6) (w 0x6a20a1c2c10f0a 0xf820d4c1db0b42 0xa8c183421d870e 0x2dfc16f82210352)) (q (w 0x1fac3f386610a6a 0x1cec3c2801d04e2 0x1f9416081430fc2 0x8c3ef879b04e6) (w 0x19844b48c128287 0x19843c281d70b16 0xbec6e741a98fc6 0x7d457583e31862))) (q (q (w 0x1ec42c581a9042e 0x6a63f185a50cc2 0x9ce3d882ad0369 0xb74170871f05c6) (w 0x18c42d2801d060a 0x4ac21a42bf8f0a 0x1adc29842c1803a 0x29f42b9866f0752)) (q (w 0x1f8416087e90a3e 0x18c42d285ab0e76 0x86410d878503b6 0x147c2d642c1857e) (w 0x19bc13986b70fd2 0xb0416e82e10e3e 0x76c15f821b0432 0x6a43f2852f0c62)))) (q (q (q (w 0x1cec3f087e30b4a 0x16ac330801d0f0a 0x9ce2ab8a9e8353 0x6a63ef801d0352) (w 0x50c0d4867b0fcd 0x75a15fc0230f36 0x374c170871f036a 0x19843c287b1055a)) (q (w 0x166c3f1801d0fbe 0x75e0d487e70442 0x156c19d8b4712dd 0x1c7c5b2858f153e) (w 0x1e143d8830505c2 0x75c3ef8661003a 0x6a43f38221057e 0x75e011879b0286))) (q (q (w 0xe1215fc2211b99 0x17cc61342c18a76 0x6a43f382bf058b 0x8c0a181d70fbe) (w 0x1a045a440238f36 0x156c25986248287 0x98c14641a98566 0x22c42d41d784ba)) (q (w 0x34ac0dc87e2857f 0x743c28a850312 0x2e22163c7e90373 0x16942e542e38a66) (w 0x14bc20589668753 0x1ec42f28a7f1462 0x14c642b88ea886b 0x2ef42d6c25b0525))))) (q (q (q (q (w 0x14c433dc1c30b97 0x209c04580e90ea6 0x18cc3e7801d10b6 0x1e6c3f5865b0f0a) (w 0x1d4a298c02309ee 0x15745b1467f96fa 0x17945188a81086a 0x143434744358f62)) (q (w 0x13dc3d88b17111e 0x6e43f24681886a 0x53c21a87e90d02 0x6e629887850046) (w 0x29fc29382ad0359 0x1a060ea8a56886b 0x2a7a35ac52b0afa 0x1ad45ad888f0ab6))) (q (q (w 0x18cc00e87b1086a 0x142c5b044358f0a 0x29fc52c8a310a5e 0x1f9416387b10bca) (w 0x8c0a781b9086a 0x21720dcc5310f0a 0xab431186250be2 0xb1e3d885911302)) (q (w 0x163c156898115c1 0x14c4011801d0f62 0x1ec416044358372 0x24ac64e42c18bca) (w 0x1fa235ac01d0386 0x1f8c29782c1160e 0x10d43f2838f0d6a 0x160c16387e70b32)))) (q (q (q (w 0x1f3c3cd801d0372 0x1e14011863309ee 0x17cc66041b98a62 0x1e6c3c281b905ba) (w 0x21f20dcc5310046 0x17cc31e888f0a16 0x6e432f87e7058e 0x8c3cd801d0f62)) (q (w 0x53c3e7867f0a62 0x8e011878509ee 0x6e642c88f90ffd 0x1f6a160c29b0605) (w 0x2042163c8090b3e 0x91221ac5fd0c06 0x12fc5f542458d0a 0x19fe03e8ad68a63))) (q (q (w 0x2512342cc7d0301 0x24ec10046b5843e 0x1ec56b46b7860a 0x7540d981fc8d87) (w 0x4ec07482d90522 0xc140c4818b05ba 0x20560ee881483fb 0x1de242cc0e90b51)) (q (w 0x2a943bd485d9416 0x119a47cc72b11d7 0x52490c319063a 0x1dc0d981f70426) (w 0x31412241f7842e 0x87c18241ab8356 0x24ae04d8c2a848b 0x11662828459030d))))))) (q (q (q (q (q (q (w 0x1aea33bc67705cd 0x181c30188030a52 0x252662c87769277 0x254e30586030ef1) (w 0x201a4b7ca0b0e25 0x3545c7498598b2 0x17a450d86229333 0x24e0ef8092934f)) (q (w 0x1b4a4d6c60b14e1 0x13c10249bb97ee 0x26c10a49bf8366 0x27ce552872093df) (w 0x1daa538ccbb0fe5 0x9843114a7d95ae 0x2a06552872694ff 0x2a9456b807b0d99))) (q (q (w 0x2a8644e8504950f 0x2ad628284850dd9 0x2b662cf85950fb1 0x2b9e3b985570eed) (w 0x301c36e83e90dd1 0x62c22b83d0960f 0x16943ea44578a12 0x28043954b498b4e)) (q (w 0x2d8e24285a896b7 0xa025b7c7a90f4e 0xb5a5c6c0fd0536 0x1dca0bcc17902d6) (w 0x12da5d5c60b0c0e 0x18842238bd386fe 0x2bcc3bb4bd58c46 0x114c27d4bdd8ed6)))) (q (q (q (w 0x24d453786f4980f 0x24d44bc86f894df 0x25e60b58ab2926b 0x1b5a1c6c5f30719) (w 0xe3260bc7650d86 0x282c3884c2b88fa 0x158a616c13b12f2 0x3c5e081e90b16)) (q (w 0x1884193800b0642 0x2acc62185f3168e 0xb641c684b3025a 0x288c3214c2f85e6) (w 0x24a45e68c129867 0x2acc5e68c42986b 0x36b262ac38d0956 0x30bc62a4c7b8b1e))) (q (q (w 0x1b82616cc2b185a 0x1dbc0c78c2f8d86 0x30b462ac76f13e6 0x5e45594c2d802a) (w 0x329622a84ce98fb 0x32d6315862f1011 0xd562bd832306a9 0x1aea65bc9f30edd)) (q (w 0x33063158cb5141a 0x80a67dc2471859 0x4a41c64d2b80f6 0x30b41598cfb051e) (w 0x33ee3308c16985b 0x63c67d8c2f0edd 0xcec2c88642985f 0x17c42ae8cfb968e))))) (q (q (q (q (w 0x2dc26a5c6230c4a 0x12ac5078b47127a 0x1e5c6a5cd4b0966 0xacc330865d0f4a) (w 0x197c6a587f29ac3 0xacc6b087b50f3a 0x1d92617c2f3185e 0x198438b8aa5048e)) (q (w 0x352c1238cb69a97 0x21dc3d34c2f985e 0x5042678417083a 0x1924330871709b6) (w 0x334451876e9a97 0xb5c456815713e6 0x30bc63e8d4b05e2 0x208a616c015185a))) (q (q (w 0x207416c4c2f852a 0xea403d821f12f2 0x540c786df05e6 0x2040a588a692f3) (w 0x13445218431074a 0x141c282836b099e 0x352e0a084db030e 0x163c1cb82cf0afd)) (q (w 0x19f42558a0f186a 0x18ac31787e90fca 0x1ebc6a584f90f62 0x1c7c3ef873b0fc2) (w 0xe326b0c4f90eda 0x1f7c3308d61025a 0x214648412d89f2 0x290c2108431074a)))) (q (q (q (w 0x14141b584cf09a2 0x18ac0a084db0a0e 0x4b412a87e90843 0x1ebc00a89790e3e) (w 0x1e6c330873b0fc2 0x4b627c8c2d0fbe 0x1ebc21089a70fd1 0x136c00a873b0fc2)) (q (w 0x31f438f82b909f2 0x198409684f90fbe 0x13e461687df0f36 0x25e65c68804825b) (w 0x162c27f83d51931 0x1bb437486e70536 0x16942d089791ae2 0x1baa4bcc0fd0b36))) (q (q (w 0x269e6b886ed16c6 0x25e607e865512f2 0x162c616c2610c7d 0x16843bb877518fb) (w 0x25e432a82f30b36 0x217c11e88cb002a 0x2e3436186ec92f3 0x324412787789923)) (q (w 0x8f400a89790c56 0x63c00a8c1710be 0x2a943954979825a 0x217c11e8b8d182f) (w 0xa8c17281b0971b 0xb96110884d060a 0x13e45c6889d0e21 0x2a943b24b8d9196)))))) (q (q (q (q (q (w 0x2e346b0c7171923 0x7f24bcc12d12f2 0x202a0fec21f185e 0x7f25c6c80f0b16) (w 0x35a63768c2f80f6 0x3616374858b0dcd 0x36462cd85a1185e 0x16843d2858b0f45)) (q (w 0x1a941fc4d998b36 0xdb4350867905ca 0x138432085df0c22 0x141428484d509be) (w 0x137e5788b3e85cb 0x2042270ca170e49 0x1ff43a2872b0842 0xcf409146798f96))) (q (q (w 0x25e612389788d4b 0x2eba6cfc4850a49 0x1b1407e829b06b6 0x366440f8777101e) (w 0x18ac4e4481f8b36 0x20325d7c811171a 0x1dda6d1c6eb0a4a 0x251428486d307ee)) (q (w 0x2ebe42f8baf090a 0x1ea436b8d9f0f49 0x36cc40f8baf1b3f 0x15a42c585771026) (w 0xb54456815303d2 0x5e4179864305ae 0x207e00a84f9031e 0x13825d7c4031931)))) (q (q (q (w 0x2a043bb44e1890a 0x13846d6c58b1b57 0x2f026d8c5a10b36 0x13fc6d983db0012) (w 0x1c421edc4f90a4e 0x12146d88c990536 0x166c6d5840311f2 0xf6c5b744ff802a)) (q (w 0x36643d087a301fa 0x16942d084ff0eca 0x7dc0c54b6f802a 0xa6c42641f7928a) (w 0x36ac6d687249b57 0x217c55286550c5e 0x1c9a6d6c4850e22 0xa6c5528baf1b56))) (q (q (w 0x23e42428dad0e22 0x2dbc6b08711802a 0x4b4465881f034a 0xbc4456481f92f2) (w 0x364456f8da296df 0x367c21a8d69090a 0x7a42c585771b66 0xb54456864302a6)) (q (w 0x63c0bc82f305ae 0x32940c34d61802a 0x3542bb85dc994b 0xb5c16a88ad02ae) (w 0x329428245dd85e2 0x1774405862f194b 0x1cac0a084db0cf2 0x35b431f45dd802a))))) (q (q (q (q (w 0x1f342ee8d6985e2 0x61c25f84628bbb 0x12142fe84bf8a0a 0x18fa6c8cb4301d2) (w 0x36442ee4995932a 0x13e44bc881f1ac2 0x1fca2eec12d1196 0x207e486859b0b16)) (q (w 0x540c78c2f0dc1 0x91c5788b4292f3 0x1e7462a897911e2 0x4b446580150bba) (w 0x1e6c35a86de8bbb 0x13e42c581d892f3 0xcdc2798b1683b3 0x1f9c201897f066a))) (q (q (w 0x93c0ec83db109a 0x352c3f4862f0fca 0x25e40c7871f0842 0x1f843d7876d1132) (w 0x1f7c3f5879b0e76 0x5409688cb0bba 0x30bc36f41d989f2 0x4b446585dd0f36)) (q (w 0xf6e0ec84f9002a 0x1c7c4bcc14115e1 0x9545a184f9031e 0x63c38f84210fd2) (w 0x1cec3ef81d907b6 0x232c2ee87af0fc2 0x4b627c8015025a 0x7663eb86290fb5)))) (q (q (q (w 0x114c1edc12d09f5 0x31562c78a0e8bbb 0x25d42cd858b0fb1 0x2c1c2834d618b4e) (w 0x367e31787d69b23 0x286a6d6cbf70dad 0x2b7c3754a1b89aa 0x1f7435a86dc9b63)) (q (w 0x169c2cd87d89b7b 0x7de0fb82829b9b 0x359e15981031acd 0x373e4068b0d100d) (w 0x1c726eac84d0fe5 0x1eac39c87d31a96 0x22c5214dd78ed6 0x377e52187169bb3))) (q (q (w 0x5043934de197e6 0x28461778a109bc7 0x80a122c2dd0489 0x9de10f882304ee) (w 0xd8423d4de58b4e 0x1dac6de87989bd3 0x37ae0f786769b7b 0xf6c6f6c4a50719)) (q (w 0x86410d86769bdf 0xa6c6f8c3070606 0x379436786e30dda 0x36b40af82bd1376) (w 0x546de8be3002a 0x213451b8d849377 0x3794376829b0bfe 0x36b626a86430b4e))))))))) (q (q (q (q (q (q (q (q (w 0xc1410082a31bd5 0x1dec6f5c21f1046 0x1dc439786d31be7 0xf3a6d6c5a71b5a) (w 0x1b5c1f581890986 0x36f44dd85a71b5a 0x6945f1815f05e6 0x1faa261c015057a)) (q (w 0x37bc2614dad8d6a 0x37b43cd44c3825a 0x177426188cb0cc2 0x130c6f687de8987) (w 0x1ad43fb45dd8bba 0x1dbc37085dd1196 0x130e00a84c30f3a 0xc145a781610311))) (q (q (w 0x375a2eec2210116 0x19f235ac7db0c56 0x378c5be4b4f8572 0x375e6f684fa9b7b) (w 0x2daa6f1c40903e9 0x352c6cf8def8b16 0x1ce43d587d10d6a 0x1dac0c7871d0fa6)) (q (w 0xa6c42687d9125e 0x232c3b587990fba 0xa6c2ee872a8d6b 0x290c38945dd909a) (w 0x177604585dd1beb 0x37de2ff89910e49 0x190c31f8409129d 0x85c6fb858b03ea)))) (q (q (q (w 0x253e395829b060e 0x253a6fbc9910f7d 0x36f46fa80151bb2 0x378400a808b0bba) (w 0x1caa2eec0151196 0x37ee0458df99486 0x22c6fd82c11be9 0x232c2ee82dd1bc2)) (q (w 0x376439045dd802a 0x63c6eb86b50bba 0x4b609680150986 0x35a2261cba30521) (w 0x2d0a35ac7ad1ac2 0x37ee3ed8ba384aa 0x2d0a6fec1071745 0x7c1024dff848e))) (q (q (w 0x41c6ff4e0183aa 0x4b609683db1c07 0x32921edcad70051 0x1d8a702c14f0c66) (w 0x1b52703c85b15ae 0x26c403d80fd104e 0x4b40118e07002a 0x38262c58a7a9c0f)) (q (w 0x2a9438a4e0b8806 0x136c4b74e0d8ec6 0x19847068e05029e 0x1dbc428878692df) (w 0x25be011896f1c1b 0x381e0968e07031e 0x1d92707c1f90311 0xe32708c77d10a2))))) (q (q (q (q (w 0x18fc1dc8e13941e 0x8a70ac7970c82 0x381e0968e071c22 0x17c41ea883f1279) (w 0x32ec2c5883f90e2 0x1e3c3c5878d0aae 0x38462cd85a50b42 0x385e0c580e90985)) (q (w 0x87c03d82b31c22 0x115c0114e198daa 0x1e0c03f83eb0b4e 0x5436a8e071c32) (w 0x92c1474457825a 0x1e4433e81291c33 0x1dfc39882b30842 0x115c0c787150f12))) (q (q (w 0x115e703812d002a 0x361465d8557107d 0x20fe37486e50dce 0x16942d08e1b9b12) (w 0x387615980150b36 0x387e18282dd15d9 0x1bac710c5e51975 0x195430386030dca)) (q (w 0x381426a8e1f12e2 0xacc00a807b0c66 0x12ac19383849c47 0x389633e85e5036a) (w 0x8c70e8e2310b5 0x387622b8e07025a 0x1c9c705ce0b0e49 0xc1246ec2e111ba)))) (q (q (q (w 0x16840a788dd1c1e 0x237600a859b0b4a 0x100c4e78a330e45 0x387c10b82210e4e) (w 0x18cc70284d509b6 0x38740c788dd1467 0x115c0968023002a 0x38765f18e1688af)) (q (w 0x13ea70fcbef0311 0x180c394445788ae 0x17be2f7867c9c47 0x1fbc65d88bd14f5) (w 0x166c2d2881f0fe6 0x1ec70b48bd8f6a 0xacc370821f1c4f 0x16fc2c88e129c53))) (q (q (w 0x85c5e282210fe6 0x63c39082e1060a 0xacc00a88bd1c52 0x115c3c387b51c0e) (w 0x321c3904e29825a 0x87c70b4e2b831e 0x169c0458e2b0dc2 0xacc00a8e290fa2)) (q (w 0x4b422b87871c0e 0x38a65a2850488af 0x166c2d0878f0f1a 0x37aa715c485002a) (w 0x1b540d2807b02be 0x38b63c48731002a 0x38b40c78c0b0a09 0x8c3c984851c56)))))) (q (q (q (q (q (w 0x216a715c457025a 0x15046074e2d83f2 0x98465c8235051a 0x1ba2717c2fb0c7e) (w 0x38bc3724e319b12 0x38c46c48d850dce 0x542d085a50b36 0x381c0d28e2d161e)) (q (w 0x38be09680151c56 0x203c393848509d5 0x30ce2c58c329c63 0xb843958725090a) (w 0x166c718830505ba 0x63c71680150b42 0x8c22b8e2b1c5e 0x1952717c12d002a))) (q (q (w 0x36243764e3191aa 0x216a719c6331556 0xb8e0c380f705c6 0x381426d8aab0e55) (w 0x38bc719818f0c66 0x4b401180151c56 0x36243704e2b88ae 0x38ce3c380151c5f)) (q (w 0x38cc0c789af0e41 0x7d2719c12d0f0e 0x1fcc7198217178a 0x195400a859b121a) (w 0x38ac45087870c66 0x80222bc457025a 0x1f5a715c1890586 0x13ea719c7d903ea)))) (q (q (q (w 0x16444e5445788ae 0xe3465d8a0f147e 0x272e3da82b30be6 0x198432f87f31196) (w 0x4a40e686249c6b 0xacc147828d151e 0x381c71a84569c6f 0x36266c486d688af)) (q (w 0x1c5c71ac4db1c09 0x8c00a8d89031e 0x4b422b877d0f3a 0x38ee125852a9c73) (w 0x38f62c58a7b1972 0x38f43d181db0599 0x540a78d890806 0x8f4324812d0efa))) (q (q (w 0x1e7432e87a51c6e 0x381c71c88cb08ae 0x2bac209445789f6 0x104e2c5857f03ea) (w 0x130a6c4c6611bc9 0x36243b181070566 0x13e43c1821f0b4e 0x130c6f587928987)) (q (w 0x1e243c186d50b4e 0x57c27c8be30e62 0x216a261c661034a 0x379627c8d8997c6) (w 0x381e1598a7f19b1 0xa4271bcde50029 0x80c18381b3052a 0x546f284c29c73))))) (q (q (q (q (w 0x1f42261c457025a 0x38fe3c38e3d857e 0x13e409680150986 0x376438a44c388ae) (w 0x2cf43ea4e418f06 0x13e42d385a51b9a 0x2f41d68dbe9c87 0x209c28385050872)) (q (w 0xb8426d816502ce 0x1ce43e98bed0e3a 0x21404580810f56 0x2f642d866109f2) (w 0x59638985ff0e55 0x4b400a80bd1c81 0x130c0c7845709f2 0x13e409680151c7e))) (q (q (w 0x56c66c416788ae 0x2fcc42d415b852a 0x115c27c81670efa 0xeea096c12d002a) (w 0x4ec1798a0d01c2 0x1ec36f86e71416 0x59e00a85a11362 0xea21d6c5570c49)) (q (w 0x18921d4c01515ae 0xa43bb85570572 0x542d2859b0ee6 0x1a320b3c1670752) (w 0x9546788db3115a 0x1ffc50686b88753 0xacc617883e8777 0x166c2d285a102ce)))) (q (q (q (w 0x59e3308015025a 0x4ec10081d51725 0x10e603d8189043e 0x115e3158e250dd5) (w 0x1b7c369860b1889 0x115a261c0150872 0x5421c84c30572 0x87c6e9443985e6)) (q (w 0x91c456893a8987 0x30ba41fc2b31206 0x8f4501493b8cc2 0x3a426a828f0c82) (w 0x2e4e20e8187194a 0xea422b883f0ca9 0xbcc36f82b31206 0x540b384391276))) (q (q (w 0x30cc3ba41678cc2 0x198456b889d0eee 0x10e603d85a10b36 0x198421c8dad0ed9) (w 0x190a122c661048a 0x141426a82f31b0a 0x10e636f86ed090a 0x16842cd8661048a)) (q (w 0x115e49d8014848b 0x540b3893b0489 0x542cd85a10872 0x9da122c1670cc2) (w 0x37ca13bc07b0cc2 0x198413b87710e5e 0x9de03d815f057a 0x26543178dab1b09))))))) (q (q (q (q (q (q (w 0x121414d82f30caa 0x9dc36f86d30dda 0x24ec13bc66110c2 0xea46d84439802a) (w 0x17f417982ab1206 0x9dc21c86df0dda 0x198400a8167048a 0x7f45f18a7c82cf)) (q (w 0x59c3e78be30dba 0x37d20b3c661002a 0x59c00a807b0d86 0x7f454386d283fb) (w 0x1c7a0fec167002a 0x540fe86df1a9a 0x198456d41fd82ce 0x19f45c78d80848b))) (q (q (w 0x108437582778bca 0x1b3c36c82b31206 0x1b3426d8ab50dc6 0x198400a84570dbe) (w 0x14120b3c16703fa 0x151a0fec6611856 0x2aca1d4c3270642 0x21320fec1fd09aa)) (q (w 0x3146af44398cc2 0x19841828a0b050a 0x31621c82970442 0x10e628284c5030d) (w 0x30d222bc24f1591 0x1c8a361c67d0956 0x50a367c7271c16 0x2014405858b05e6)))) (q (q (q (w 0x30f414d8959101e 0x166c2d285a103f2 0x3f406241f9802a 0x354c2938cb0818b) (w 0x1ff43a280c50366 0x36ac40588110f96 0x16ac622862f0c56 0x2daa062c0850cc2)) (q (w 0x18ac40882f3171a 0x3142428c450c5e 0x61c2988504818b 0x540fc80c501fa) (w 0x118a062cad70cc2 0x1a64487866d01ee 0x19042ef861106da 0x142426a84d909ae))) (q (q (w 0x20417981f98a0a 0x1dc43308015010a 0x7e21b6c7670e5e 0x62c07d8189029a) (w 0x1dec1b682f30a63 0x1dc43978767113a 0x21840b38661018a 0x19840fb40c583fa)) (q (w 0x141c1d284d086db 0x2e1c0c4461189b2 0x1cec44c8df08dc7 0x540af80c50fc2) (w 0x3160fe82bd0cc2 0x1c4227fc66109fd 0x2eba27fc4ff0cc2 0x352c31787e50b16))))) (q (q (q (q (w 0x226438f884d0fce 0x1f8439d876d0fd6 0x7f406284ff0f5e 0x13ec0b38661002a) (w 0x33c43468db2818b 0x2e4c35d41fd84aa 0x55409d82f31982 0x554440883f09ff)) (q (w 0x2cac17982b31206 0x19841798e251ace 0xacc26f47118566 0xacc4bc8b3e89bf) (w 0x16942cd85a10d9e 0x59c0628711002a 0x1ca40a08ca48d9f 0x136c394483f95fa))) (q (q (w 0x137a49dcc450c06 0x198441f44df8276 0x78c675483f9276 0x32d46b3862b0d76) (w 0xacc48184df107e 0x1cec210871e89bf 0x20fe3f487af0fc2 0x1c44367827709be)) (q (w 0x198400a82b31206 0xaac0fe44df818a 0x2fe2367c15502a6 0xec0818095038e) (w 0x24ee0aa8d9a8e23 0x5b428483e30165 0x25409b812f08fa 0x54c27f803b0206)))) (q (q (q (w 0x5b633082ab086a 0x5b449d81031bfd 0x336a0b6cb350d9e 0x91c5b744ff800e) (w 0x3fc5a146cf82ae 0x137c0b686cf04a6 0x59e0968167018a 0x10820b6c4e11015)) (q (w 0x1aec35786ad0d62 0x346226fc1fd0d8e 0x13ec0628167048e 0xb5c5068868818b) (w 0x31659980c482cf 0x283c01f8a5b0c45 0x53c3b144e1991a 0x138427886408d5b))) (q (q (w 0x138615c85f305f6 0x222c3e0821f1aa9 0x441918bc90db6 0x1ac6193800b001e) (w 0x13c407082fb18fd 0x5fa358c6b11c26 0x1354367c0e105f6 0x446ac888b1c0a)) (q (w 0x1ac4270800b001e 0x8c0968661002a 0x3144b786b1818a 0x168470d8e1090d3) (w 0xacc00a859b0b4a 0x25be6a786d492b3 0xb8436182450e51 0x1b32122c2b305ba)))))) (q (q (q (q (q (w 0x25bc12284c31c6a 0x916330801512b2 0x198400a88dd1c21 0x1e44568867c8987) (w 0x302c0a08ca50c56 0x130c51986610e2a 0xacc3308015048a 0x8c358886909f6)) (q (w 0xa6c1b64245818a 0x1d8c3c980fd06db 0x1ddc71487748987 0x166c2d08851113a) (w 0x8c43084c30cc2 0x19842618831002a 0x1f72261c8610046 0x38a21b6cbe506da))) (q (q (w 0x1e4c3c7878d090a 0x1a4c35383f88d63 0x19440fd82cc87f3 0x3a4147885b047a) (w 0x53c61e8295104e 0x166c2d086b1002a 0x8c12284c3002a 0x1ac47168661018a)) (q (w 0x198400a859b0b42 0x7ee06282450046 0x198403d8a431bd5 0x21404081f88987) (w 0x1e243bf873103f3 0x19dc0f78bd9090a 0x1cc4330801502be 0x1c520f7c2dd0f12)))) (q (q (q (w 0x30f415181ef05ca 0x12143bf866105ba 0x5439887890986 0x12fa0f7c661060a) (w 0x2d1446a42e58cc2 0x7bc3c786550d46 0x7be24283bf0cc2 0x2e2417d85330a61)) (q (w 0x3dc0f785051816 0x22a43c9848505ca 0x1984398877f0f12 0x24dc40541ef802a) (w 0x1954113843485cb 0x1984702863309aa 0x53c17142279ba6 0x1f2c3fe8745044e))) (q (q (w 0x17f44184227802a 0x19840fd81ef044e 0x31606282450046 0x7be14889bf0cd5) (w 0x21d2062c0c509f5 0x1f546e685570572 0x13e400a85a70b4a 0x35846188e3283f7)) (q (w 0xb7410b86dd0486 0xa6c18183071046 0x16842cd86610ed6 0x16943ea87ad1b9a) (w 0x1ad42d384f90fba 0x13e400a85a703f6 0x2c3c33e41fb818a 0x91612f8132844f))))) (q (q (q (q (w 0xb8e0c4813b0d6d 0x9e46b944c38cc2 0x130a13cc661060e 0x1a4e00a84c38116) (w 0x1a9e34a83271561 0x4ec5c38e0105b1 0x1ac65c4818b0312 0x1b8a35acded0189)) (q (w 0xcea1b6c36d01f2 0x50c408859101c6 0x1f3443286050486 0xdb45c446b78ef6) (w 0x1bb42ee82f30d6e 0x85c110880f043e 0x1ff43e581fb0986 0x13e43ee808b0e8a))) (q (q (w 0x1ad43bd8015018a 0x4ec59a872a8987 0x1f7404581891486 0x5406284c309f2) (w 0x17fc62244c38d6a 0x1ade14d8c3c8d6b 0x1b74207858b008d 0x88410f8e330fb2)) (q (w 0x367c31786b7042e 0x1eb4330829b0d6a 0x1b8e2fc87da808f 0x41c27c862b1bf5) (w 0x13e42fc8dfa90d3 0x1dac4348c45020e 0x50a023c4f9008e 0x2f1a434c24313a2)))) (q (q (q (w 0x6cc0dd88010a4e 0x125c0ea86c5040a 0x28340c4813b05b2 0x22c6de8807101a) (w 0x2c13a48dd85ba 0x1ffc1dd858b03ea 0xeec47388688777 0x13e44dd849701c6)) (q (w 0x19844a786cc8777 0x162c4738142892f 0x26ec1dd8cb51006 0x8140d981bb092e) (w 0x4ec26282d903aa 0x18343308a430312 0x237410f82dd0116 0x13e435a862f0c56))) (q (q (w 0x11c34982170442 0x7ec2618015018a 0x2c1908bc08777 0x1de40718869064e) (w 0x177462288630bf2 0x85c16e860d09f2 0xeec36982210eee 0x3140238693043e)) (q (w 0x125e00a81fb0986 0x102461883270221 0x1dd42c581f515d6 0x1ddc36984970c5e) (w 0x85c110821f0776 0x11c27c82dd0d26 0x5406281fb0986 0x102633082c08777)))))))) (q (q (q (q (q (q (w 0x1774179808b0d61 0x1b4c3b8860d09f2 0x1cbc3b38305043e 0x11c1dd84090cc2) (w 0x5406281fb0986 0x390a023c0c51c06 0x542d387dd094a 0xa5c18341fb89f2)) (q (w 0x61c0a58b830cd2 0x1eac04082978cc2 0xb7c42d87d30e72 0xeee0a7876b002a) (w 0x18cc330827d104d 0x1e0c3b583bb029e 0x38dc36a427d89f2 0x1e44353878e8777))) (q (q (w 0x87c1dd82bf0f16 0x182430282170442 0x9e6252801504f2 0x311413c82bf0ec5) (w 0x31402381fb04fa 0xafc3c94279802a 0x11c0fd827d04f2 0x1e4a0fdc015018a)) (q (w 0x381a13cc6331bda 0x92c66c427d894a 0xafc3ee43bb8556 0x9e40fd827d0f26) (w 0x11c06284f9002a 0x37346b0814283f7 0x2e24040836c84f3 0xb7c2ff8945052e)))) (q (q (q (w 0x1ce43e9876b029e 0x13e433087830f56 0x1ad43b142978c1a 0xa5c1b6c2bf0b4e) (w 0x1984160876a852f 0xa5e27c829706da 0x1e3a160c0e310d1 0x24bc330884d1bde)) (q (w 0x18ac3b187910536 0x5414b88d50c66 0x2c3c70b42978cc2 0x1e0c330808b0b4e) (w 0x19843a4436d89f2 0x38c3c088688813 0x17ec2fc878b0f22 0x87c3c786d50812))) (q (q (w 0x39041b682170442 0x5414b84f90f06 0x9e43ea436d85ba 0x13e43d685a51bca) (w 0x76c1ca84d284f3 0x1a6c29982cd0186 0xa8c66c81b1047a 0x18440408307052a)) (q (w 0x53c3308e2b030e 0x1f4c39c87ab05be 0xb043ed42a389f2 0x19542fd85f90faa) (w 0xa8c10b82210fb2 0x1eb405e82791bca 0x5416e84f90cc2 0x7ec14b836d057e))))) (q (q (q (q (w 0x2f600a80c5008e 0x38c46487810675 0x17e43c587910486 0x87c36a84090bf6) (w 0x2dfc182878f042e 0x13e433087831c82 0x56c18140e3802a 0x2f4071814f0cc2)) (q (w 0x31402381fb052e 0x18ac1dd8790817b 0x7ec14b80bd0c66 0x1382023c0c5008e) (w 0x1ec3708cb70f6a 0x54096876f15ae 0x2f602387df0fee 0x197c062c9cb0fe5))) (q (q (w 0x9dc57e87f481c7 0x240c3ef8015117a 0x2f402387f70566 0x11c3fb80e309f6) (w 0x11f42d440bd817a 0x56e32d8daa81c7 0x7da0fdcb2705ad 0x1dbc44f80fd0cb6)) (q (w 0x7de2fe860d008e 0x283444482531b39 0x1ed440f8d6884ef 0x196c00a81f70caa) (w 0x11c3ef80bd0bfa 0x91c1558a3e817b 0x9e62fe8be883ef 0xa5e3da82b90369)))) (q (q (q (w 0x162c151c9130c7d 0x192400a889f1baa 0x2d0a160c62f0fe2 0xb0412a82770206) (w 0x1fd415e8883052e 0x11c31787f10c56 0xb0415c86c284ef 0x2f413b862b0fea)) (q (w 0x7d43f94297808e 0xb0610b8bc50442 0xb5c45680ff02ad 0xa5c12a836d9686) (w 0x2f413b862b0fea 0x1fc41608969008e 0x192402380150c5e 0x190205ec4fb017a))) (q (q (w 0x1ed470984f11226 0x195440f82a284ef 0x9dc14bc8cb1142 0x1f7a13bc047002a) (w 0x11c13b8721154a 0x1fcc32f8b7e8583 0x1e1c17080151396 0xb043b782970e42)) (q (w 0x11c05e801504ee 0x1dbc4f982fb04ef 0x160214bc0470fbe 0x2441f08545124e) (w 0xa3c07f88890736 0x1c44155825d03ae 0x24343f987ef0806 0xb7400a859b0b4a)))))) (q (q (q (q (w 0xe5646586548583 0x53c00a82c11c5d 0xe544e480c48583 0x1e1c13b82970582) (w 0x29c2062c047017a 0x1fd418285e50442 0x181c30182b30fde 0xa5c062864b1142)) (q (w 0x1f7c00a827705ba 0x2ac437040c5808e 0x85c110821f0fe6 0x31427d42778f6a) (w 0x11c05e87870c66 0x3161ae847a817b 0x1fdc3f782770fe9 0x9de2ff86090c0a))) (q (q (w 0x169c1718ded1195 0x1e1c27c87d10116 0x128c1c68394852f 0x9dc3f986e11192) (w 0xa5c10b8221043e 0x1f442d387b50ede 0x11c00a80bd09f2 0xa4401381cc84ef)) (q (w 0x380c13b4027826e 0x7360238787017a 0xc1a113c4a5044d 0x1fd43248227113e) (w 0x11c05e81cd0c56 0x9de1788c30844f 0xa5e2c581f515d6 0x1ed410b82210fe6)))) (q (q (q (w 0xb046fe82268583 0x18ac31787f50fe2 0x2f400a8787039a 0x279c3f741cd808e) (w 0x73427c8e3c844f 0x11e00a8047017a 0x304c086857706f1 0x310c62a838c817b)) (q (w 0xb062d08a36839b 0x35843d68c610fa9 0x1dd2171c5a70b4a 0xbfc3f543959322) (w 0x71c34642ff886a 0x25d432a44098a5e 0x130e2428616892f 0x1ae2270c62f100d))) (q (q (w 0x2b222eec00f0022 0xbbc38e4669848e 0x1dac14d87dc8d27 0x1f8c304876c8d37) (w 0x180c40146a79756 0x1c7a358c8fb0fc6 0x90462546b59c46 0xc0610b83008d87)) (q (w 0x1762388c5df1639 0xc8c5e4474984b6 0x25da40fc327001e 0xb52426c7d10b4e) (w 0x15b40ea85831662 0x218e28e852d0ae6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(10,1425454),(14,117660227911766),(17,117660630597718),(18,70427603630808318149271692),(19,41377110006465333687175637642385760406),(20,119309226336310),(28,73450914556265487358607560),(35,1008911881325453377),(45,7158129430352400441490),(47,1058470169058599051),(68,481935742965604378),(70,100617059221639),(73,8670811983992216232071),(79,113261375783055),(80,117659959230615),(91,594274090083935931278956806284),(93,136905506963643),(94,1121529913650151611),(98,8523368657784918950023),(113,119304729845782),(128,968380582781444234),(134,136905507037410),(136,1062978719843991756),(137,1099011912359174291),(145,63227824889926),(146,4353868498392762998809),(149,101713416036412),(150,1008911881325519001),(161,72846488535422377852641425),(163,14351864159359312551942),(165,14351864157160289263626),(168,1085495068646301872),(172,12483526811),(173,544997681681326127),(178,1116992773615968284),(179,601709890642780653209114591366),(182,74962034594965422630248535),(188,995398333932773533),(190,495449290626908177),(194,1085484072456175761),(212,1121523314298642585),(213,34456821090471478885957638),(214,1121529913986039992),(216,1819509227992186914),(218,9187573030082053603485),(219,1008923976758902870),(220,131957100691567),(222,12953518256),(223,12027736546106405347334),(229,576527830432407599),(230,1121525512852168857),(233,8523269561548874842287),(235,12685074598),(236,1089999766509543502),(242,4726373434563204095487767806853291),(247,4516151380933638034257347990114923597803929606),(248,1933497),(250,132506923434160),(251,1035930730914758809),(252,2096444293340709103995061795428574774090285071),(253,846779546228940855),(254,73450139590326567721648266),(260,14564352151),(270,936862535235256395),(275,69521499345714030058520672),(276,132506923532405),(283,106115422937263),(287,1094496219848704183),(289,1085494517279621265),(290,7969822200590991827094),(313,136905372786871),(314,8892393607952049078448),(315,1062964424447901883),(316,549505682375368769),(318,136903627563161),(319,1121528264047132855),(331,1085496715833204912),(334,7158165463547868733606),(337,1062972669979639904),(351,5302083631),(352,70376663900207),(354,136905305702588),(355,1089999766509469807),(369,8966176078997589188655),(370,9150639005139001606187),(383,136355683942519),(384,797207507151323192),(406,8966185097194175643860),(415,16309305522),(418,1085473625417711761),(419,495454788252196878),(420,16309305527),(421,73753441132045029659304115),(422,12027736550504451858438),(423,75264155684702797849788610),(424,7674777890850203615367),(426,8707921672962383143112),(428,1040455773166624934),(431,963883583378350214),(432,1035941177416278150),(433,569515289851756770775348134022),(434,181855382048789458900420213348846143520070603411497105),(438,6936818045462370287769),(444,133603280773290),(446,61027257909296),(450,1099011914909532372),(453,36876296268389994860224554),(454,16711876761),(458,8633895952004915257398),(460,133605831139541),(462,128656686547147),(463,113263389532298),(464,128656552321162),(465,1040455772629557383),(468,15571148995),(470,1121528813870317752),(473,1058470171071824010),(477,133605092679833),(478,130302598029450),(480,75264598451603160558043323),(484,1121502422705299632),(493,977381182147321870),(508,2271877489007275099306782794203152),(514,1044962122311057582),(515,1013426478418247825),(516,8634098644228005576842),(518,96768768532615),(521,72846451610415629306511504),(528,316947410364156971155751976989),(529,282280555275775397087943393298),(532,117661972979858),(533,133055135768722),(534,133055269986450),(538,136355683164247),(540,576528378778812438),(555,1094503364929478830),(556,4722902464557790978074),(558,65426780905486),(565,106115490054193),(566,1008923974476701785),(569,64684283546847403920375894),(575,1044962121035997319),(576,136904768463032),(577,133055471313042),(580,103366643630131),(587,8634004038396240904239),(589,1121515618388508818),(593,977399330331181209),(602,103366643761299),(604,74962293182699961126068424),(606,133606435250359),(607,4722897960957895172118),(608,73753441168057331587858579),(609,38690090871215908446724152),(614,1103448436743397464),(622,63228093284426),(623,291312780521141297412957633449020407685167),(624,131957099815024),(627,1013431425616593053),(629,53332220059677),(639,10470252679),(641,8633923006042299809963),(656,194620672491619),(657,8523413689380864647334),(658,62128917250065),(660,1040432681274515591),(661,16242229475),(662,16242262243),(663,15705358563),(664,255913610026942029296272191824777193996302),(665,14942159963120948363279),(669,75264598469623057565262018),(673,136355079839911),(682,6604483882421463040082),(687,1121530463808970968),(695,69823362135971431585595439),(707,8634116660276856488111),(708,262466865186225991416331452422),(724,63227824889878),(726,101717107851414),(738,127008761258150),(741,1040432130981937302),(743,12282282134),(744,47834057613329),(745,576522881220706321),(750,126456924520550),(752,876498424405501562999670620242),(753,18278913391001066450715762082715910150),(759,9187573024580468219984),(776,576527829022908442),(777,133605428469948),(787,116009685147786),(817,14351864145614343323654),(818,36876480744838482845556778),(819,14499438098204019736582),(820,1053945679448563886),(821,14942159955973048975366),(822,15089733908562725388294),(823,1842027226129039394),(824,12953510064),(826,1769969632091111458),(827,30225396254375692260884508),(828,74962329742870602922598447),(829,127005875363990),(830,136905506881720),(831,47834057859089),(832,94016431947835),(833,1269774),(834,586850076478031976435410927754),(836,914334090999971996),(837,3350845),(838,124804368777350),(839,8929309628392195866825),(840,3187015),(841,927845439637143580),(842,75264524642109967362801817),(843,64685131984468859614314543),(844,15052993570294320398402),(845,9150512902143969075257),(848,14942313105852063088706),(849,53332488683585),(850,109409125204055),(851,126458199982199),(852,1085496717980852429),(854,102266795638811),(855,80273610948675),(856,133056343752823),(858,1089988768037789724),(859,544988885588303920),(860,1035908187906162790),(861,1089951383434608754),(862,106115422830746),(863,1121529913986072764),(864,576514084523597841),(865,36876591447815424339042359),(866,1080944184179867760),(867,702641815480746012),(868,1116972981198831736),(871,990879889489084569),(872,1094477526137757862),(877,657604719695413264),(881,1089984367642468430),(889,134703127953568),(904,9039454100151123853399),(918,136905506832571),(923,1053922586415644778),(932,134156727894201),(935,16712007864),(939,16175038669),(940,6973711533054597242934),(941,128655075270710),(942,1062978718233125003),(944,846779546028163211),(1033,8855301942176215605295),(1034,846779546028187787),(1035,508960089509019718),(1036,126457662546031),(1037,121510599205058),(1038,770176012641493006),(1039,129205704016046),(1040,495422350444281873),(1041,576496490189807633),(1042,35667370426252419142180911),(1043,483350),(1044,136351925075990),(1045,9150666047626010296409),(1046,103366643826715),(1047,1094503917638443206),(1048,70376663924795),(1049,576527830432489575),(1050,576527830633816167),(1051,544971292731129894),(1052,6161744005855139651682),(1053,455617249380839685924370309218),(1054,453139857111976738960368787554),(1055,73147907995780529882054703),(1056,15839617219),(1057,100615380738099),(1058,1058448728514674830),(1059,103366643630123),(1060,828762948495417479),(1061,1085463728604979342),(1062,554659401227596126334191263782),(1063,1080949679992873053),(1064,5838954551),(1065,101167351095319),(1066,792729752825897095),(1067,136354878636151),(1068,83020846137431),(1069,483342),(1070,1089971173032910874),(1071,136351656632407),(1072,136353804632183),(1073,579424551862639110781156548682),(1074,136354878374007),(1075,481917598943272974),(1077,1062978716488294539),(1078,102816283074587),(1079,3691192334),(1080,132506923630800),(1081,1044962122311065775),(1082,1121523864993988761),(1083,136905506832562),(1084,132506923581642),(1085,103914385440826),(1086,1121530463808848073),(1087,102816283861146),(1088,963850593868234838),(1090,1008911882130563130),(1091,864771402066083904),(1092,1008886590141939808),(1093,837749804301860922),(1094,75264229494205337832972438),(1095,123709890822338),(1096,1040432131049119914),(1097,1117005969500332110),(1098,963875885588340800),(1099,819735405792378934),(1100,9150548936445525671993),(1101,1040432131183337622),(1102,9150593984536427307062),(1105,1121496924475826326),(1106,963876435813646394),(1107,14315123807345938333762),(1108,1117010367815278650),(1109,106115422896282),(1110,103366643826827),(1111,1062978718233223343),(1112,1117025761380720704),(1113,1116998272918937664),(1114,1117015865104982112),(1115,1089988770453708864),(1116,1085473625686343855),(1117,136905506963634),(1119,549502382632525850),(1120,136905507012824),(1121,136352327802993),(1122,9187528005075795230806),(1123,136354475286641),(1125,136354475802753),(1126,1117015865105063990),(1127,134703866249410),(1128,1121520015226888345),(1129,1035945575462789254),(1130,15704998011),(1131,131956831969391),(1132,1044962120432017583),(1133,1040432130981970062),(1135,8929061886975671803965),(1136,842269348726947979),(1137,1089976668779077696),(1138,927847088032440384),(1139,15503745190),(1140,783706608773414958),(1141,1116992771199787037),(1142,927821796849270862),(1143,8634085096041432768608),(1144,123155772080155),(1145,1117019166458519654),(1146,932347939015483531),(1147,1117025214578606256),(1148,1116992773615976535),(1149,133055269232743),(1150,136355549806721),(1151,103366643867818),(1152,869298093920878737),(1153,842274297670213779),(1154,126456052375695),(1155,131957100232815),(1156,1090000867430719627),(1157,9150621006130567921774),(1158,1053965469784858720),(1159,247614305056154502556540813318),(1160,1080987070167130256),(1161,134705208213600),(1162,38690090871222504845148185),(1163,517946946456313882),(1164,797197610338566158),(1165,12550873242),(1166,4353949547791886106646),(1167,2028448957264014187361744988487686),(1168,64877025058838),(1169,64683139596477515767930928),(1170,797197610338533390),(1171,770182610516664346),(1172,136905506914492),(1173,1040445325188653191),(1174,806209208243904534),(1175,103912439291960),(1176,752166012715458582),(1177,97315369525304),(1178,1116998270905163831),(1179,9150422825756194070571),(1180,1121515618656944322),(1181,7896048723000072126550),(1182,1085484072456282306),(1183,4058747597217444741134),(1184,129207784136843),(1185,72846488503903778604712080),(1187,132506923581610),(1188,8855256863845254815798),(1189,96216797241383),(1190,576496490391207965),(1192,1058448728581857422),(1193,133053121749079),(1194,14764908605),(1195,134156593750236),(1197,36876591447815424003498039),(1198,576527829425381423),(1199,545000429789265945),(1200,4353949547791953354774),(1201,1933532),(1202,16376365249),(1203,1085497268072218825),(1205,8596759265629327523896),(1206,134155184119995),(1207,837755302262030383),(1208,1080959577744744497),(1209,38690090871215907775381529),(1210,128656685785135),(1213,1085494518957596873),(1214,995414828352340162),(1215,9150670557827942711496),(1216,1121520016837673154),(1217,8707727987383154073664),(1218,8855491055974016057423),(1219,7084396498901283635258),(1220,36876591452328369815248951),(1221,9187577558973267247304),(1222,1058442130840731787),(1223,12953297049),(1224,70376663900239),(1225,684627416971264024),(1227,12953452704),(1228,119311374639259),(1229,1085491219483205826),(1230,330775730749548494280787476455270182740006),(1231,1094477526070509718),(1232,4169459582458442948622),(1233,1094477526070542490),(1234,549497984585949210),(1235,74962329688810362748919830),(1236,977398780709625990),(1237,1094477526070411414),(1238,47832514355250),(1239,576496490391142429),(1240,819750799357165583),(1241,1269782),(1242,5838684185),(1243,1094498968359362743),(1244,101167351906451),(1246,576527829895405623),(1248,1099011915513651410),(1249,47832715468825),(1250,136905574023384),(1251,66524816048184),(1254,508960089509019662),(1255,1121528813870252208),(1256,1085497816552898754),(1257,6174621755),(1258,73449401725068866288173190),(1259,1013429226861772953),(1260,72845455022316502953500697),(1261,58830046748701),(1262,4501501008774590750762),(1263,16443203754),(1264,5301813265),(1265,3959660566),(1266,576527830432210991),(1267,576527830633791591),(1268,129207784562893),(1269,1099011914909311159),(1270,16309305554),(1271,932341341542989959),(1272,67075712827451),(1274,869298094524833937),(1275,531487983854608409),(1276,70126220951343373106135234),(1277,680108420825276486),(1278,133604756594739),(1279,12953518240),(1280,237590),(1281,9039454100151123722290),(1282,9187577559523492823249),(1283,5301780497),(1284,106115221422237),(1285,5838921754),(1287,1121515617918664857),(1288,134702725046426),(1289,12953321625),(1290,576514084523597897),(1291,70375254458397),(1292,14362984545),(1293,121510598541409),(1294,8596714223584733315142),(1295,576527279267217433),(1296,1058442681200525451),(1297,121504625598552),(1298,10402586649),(1299,16309305531),(1300,869297544769020057),(1301,106115422724249),(1302,549504033309335631),(1303,106115221397657),(1304,1099008066551611586),(1306,63227824889881),(1307,70376663924843),(1308,1121530462130856089),(1309,1013416031648415897),(1310,977351494393888848),(1311,1035929081647349934),(1312,8633913992245169733770),(1313,237582),(1314,1094478076094898330),(1315,67076383981627),(1316,950360688727310483),(1317,517970587902730319),(1318,136905506881719),(1319,495439944778072081),(1320,70126220951341723301773506),(1321,1040455772629491847),(1322,9150666051479267770566),(1323,67074236309546),(1324,136905507045596),(1326,67074169126954),(1327,7969961829222340280455),(1328,3691200537),(1329,1085494518957662409),(1330,8855473078960982540406),(1331,136905506832567),(1332,1013429226123526328),(1333,1085489020191482032),(1334,8375371313497647243346),(1335,1116992773347090489),(1337,544999334170386520),(1338,1058469621718909122),(1339,4243233079294843084879),(1340,50582501416989),(1341,1121528814205984976),(1343,136903694680243),(1344,1080949679992791095),(1345,3732416490002581859377729702846506),(1346,70376462573671),(1348,869298094457725081),(1349,5301837841),(1350,576496490122706969),(1351,101167352135815),(1352,807172572689278726433099333704),(1353,1121530462130938039),(1354,53332220182593),(1355,896299346894184530),(1356,576527830432440399),(1357,128654538793115),(1358,6936818042713121456274),(1359,16712007863),(1360,614085967227473224638873174070),(1361,549497983914860570),(1362,5838921757),(1363,133605831123122),(1364,16376365243),(1365,576527830633791575),(1366,544988885588344857),(1367,9003092100538791796940),(1369,16711909563),(1371,3959603214),(1372,62127709175825),(1373,15772385485),(1374,8892393607397863071800),(1375,106115489857689),(1376,134156726722611),(1377,8744779075131332714570),(1378,576527830231138359),(1379,127558852591655),(1380,1053945679448522926),(1381,1171482),(1382,5838708761),(1383,70375254392861),(1385,75264635322574957228515506),(1386,129757137608891),(1387,5838921742),(1388,131955220668523),(1389,70376462598231),(1390,50583038287901),(1391,70376663965806),(1392,16711876792),(1393,66526292623385),(1394,4722920478956031967307),(1395,9187527987483609186358),(1396,1058448728716075162),(1397,132506990485680),(1398,16711909564),(1399,1085473625686147217),(1400,1237018),(1401,62128917250127),(1402,7158183480145401471146),(1403,106115422748825),(1404,616564265231199967617458257975),(1405,9187577556774378152130),(1407,133605831155925),(1408,1008927826257715356),(1409,842273746773524627),(1410,15089945614032249954338),(1411,1080977169931051089),(1412,136903694917815),(1413,950324398467506198),(1414,576525631207882859),(1415,101713416036400),(1416,8966203116541158547657),(1417,576525631207882811),(1418,1121502422705299616),(1419,16175161564),(1420,972895730300797011),(1421,121510599155912),(1423,16376365241),(1424,136903963377877),(1425,5838675982),(1426,75264598438093461523185876),(1427,10402586679),(1428,1085496717376848066),(1430,1062978719844114637),(1431,73450951463264434129584322),(1434,102816619405466),(1435,1117015867454570701),(1436,132506990485703),(1437,807170154837630486127003123784),(1438,136905372786904),(1439,102816686727318),(1440,1094477525197996179),(1441,100617260572822),(1442,16175161437),(1443,121509458231453),(1444,126457662529583),(1445,12550750362),(1446,132506923507913),(1447,136905506881689),(1448,133606435250363),(1449,136905506914461),(1450,16711909533),(1451,4353949547791953354777),(1452,5302083601),(1453,136349911810070),(1454,16712007896),(1455,869290946491195534),(1456,1121530463137759433),(1457,544998783340699670),(1458,16712040636),(1459,16712040641),(1460,16309256380),(1461,16309387452),(1462,63228093325386),(1464,9187564037178396377293),(1465,16711688352),(1466,576514084456497177),(1467,55011733179191314420039734),(1468,71031845175179849388621963),(1469,6457126115808912089148),(1470,5301985306),(1471,576522879072960559),(1472,15089733922307694616582),(1473,14315123796898765725730),(1474,8670902062582504743057),(1475,1823994135250690054),(1476,14905419607257471377442),(1477,576523981604839483),(1478,1117023007769755754),(1479,119311374639250),(1480,16376365235),(1482,113811668074550),(1483,134156727845074),(1484,1085463728873414798),(1485,1058449279075868826),(1486,1090000317876617386),(1487,72846451542859436610936974),(1488,1094503917571219669),(1489,1094477526070403222),(1490,72846377854976078946623630),(1491,262466865186225991416331493382),(1492,1121529913046384852),(1494,8596714223584733315110),(1496,36876296263881447094837295),(1497,71335294236765365886902286),(1498,453136230334535913870138818642),(1499,873796744135131270),(1500,2028404386888058061867123749240838),(1501,102816082509963),(1502,1040432681274695830),(1503,752166012648308758),(1504,8523413684433464967302),(1505,8634085135073625366571),(1508,8670987639222433071242),(1509,62265952296756033513513011),(1510,1067476271821914268),(1511,1099001468609331356),(1512,508942495712141337),(1513,8597191663976556691608),(1514,75264635291046463315312792),(1515,127008760782983),(1517,8892308041209067618480),(1518,8855364996965891506230),(1519,9003020029747459407968),(1520,1121528814205796553),(1521,113259361722383),(1522,5301985302),(1523,43434400669721),(1524,549505682912428097),(1525,48384350765111),(1527,927843788289327131),(1528,1080966175620202523),(1529,927847080649941007),(1530,8929021365024385925136),(1531,576514084792033297),(1533,8523413693231168536710),(1534,1094503917571063974),(1535,8486466149785069477952),(1536,12550873258),(1537,121510397894802),(1538,9003105604190109843602),(1539,15034073175),(1540,9150287705671201398812),(1541,1008908581582118970),(1542,819740900598718518),(1543,132506923630768),(1544,968374537145409671),(1545,136905507045564),(1546,106115422945440),(1547,1116978477548625975),(1548,9003092075247473909931),(1549,1080970025991790752),(1550,12550815914),(1551,8670987641421523443850),(1552,106115422830752),(1553,1058470170803527855),(1554,549497984988602410),(1555,134156526633148),(1556,106115422879904),(1558,15839232179),(1560,1062964424447901884),(1563,1121530463741853880),(1564,16443203723),(1565,106115422945456),(1567,1121528814205984944),(1568,96768768688143),(1569,16712040635),(1571,1053945129558458539),(1572,134156593750204),(1573,4501537041969656291378),(1574,132504104657071),(1575,16712007900),(1576,436884901674221593),(1577,7600707137191037755434),(1579,4243246590093725286470),(1580,62128917282895),(1581,1094503917571219657),(1582,136905507037415),(1583,576527830432489519),(1585,72846525446946367144100034),(1586,9150422813659485626426),(1587,136355549880529),(1588,12953510048),(1589,1121502422637977753),(1590,1117015867252736089),(1591,1121528814205788361),(1592,53331817357341),(1593,134702523932838),(1594,8634085116382599127127),(1595,8929233021562488823895),(1596,96768768655499),(1597,129206509478058),(1598,132506923270323),(1599,8117414157133615890576),(1600,1121520015226929305),(1601,58639839069350577686372486),(1602,66526963761232),(1603,3959660558),(1604,1058460825156141226),(1605,123708011675801),(1607,927841582420713487),(1608,864791189852258333),(1609,16309256349),(1610,74961998034774437586477204),(1611,1008925627905581208),(1612,8892393607397393309752),(1613,62126769504303),(1614,1053944579198673062),(1615,106115490046128),(1616,136901480038550),(1617,96768768458791),(1618,4722915975356673089562),(1619,103916198355094),(1620,101167351849095),(1621,75264635363083714307678375),(1622,1094498966211616915),(1623,75264635363083714307678358),(1624,1117024664487215270),(1625,1099011914909589718),(1626,16242262139),(1627,1008906382558888023),(1628,1062978719843827886),(1629,1121530463808970936),(1630,8265069165717538734161),(1631,549502382296875034),(1633,101167352037523),(1634,134702523932822),(1635,1121523862913605782),(1636,8929233055646141317142),(1637,85772310077578),(1638,128103306305670),(1639,102816753614983),(1640,8892272009660383592600),(1641,62871780364736984255660168),(1642,846779546229465235),(1643,1085496717578084539),(1644,968375087236792473),(1646,9150666051479267631279),(1647,8929151952371149840465),(1648,36876591447820373215297586),(1649,7121289990348647784615),(1650,517962341498150937),(1651,8670843516337842946223),(1652,123615100178949695544115210),(1654,1094478076094898346),(1655,869298093987963025),(1656,1094477526137757831),(1657,842274297670328455),(1658,74961665921305922442633308),(1659,136901748514982),(1660,544998782669103126),(1661,8892285516613189861533),(1662,131957100347577),(1663,8634121186418619629703),(1664,136904030462136),(1665,8855504632750777385130),(1666,977394382192959622),(1667,824254950485901447),(1668,828762948696760467),(1669,6899911046516069187731),(1670,6936818046012461760659),(1671,8670987630975357599883),(1672,102816686727334),(1673,968375087236792467),(1674,1040432681274720431),(1675,1121528813870309527),(1676,12550815898),(1677,9187564043226314096814),(1678,8486430115490425069607),(1679,136905372475576),(1680,128658296397871),(1681,4243237584543737667631),(1682,136905507012792),(1683,486447588594638895),(1684,1008919573410086987),(1685,495422350444249105),(1686,58830046748731),(1687,106115422896298),(1688,134156257861819),(1689,16712081601),(1690,128655343706227),(1691,1089997561647743031),(1692,117659959230487),(1693,8633913996085943459883),(1694,66526963794000),(1695,8929233021562958790748),(1696,517946396499173414),(1697,66524816007216),(1698,102265050841115),(1699,70730646787499311175688359),(1700,963872585039691799),(1701,2596450516863723903036167702200349),(1702,3154354193),(1704,66528171712537),(1705,9150620988537844391975),(1706,481917598943272977),(1707,1085495067438088337),(1708,13087752347),(1709,495439394686681135),(1710,531472588544073766),(1712,130305953226799),(1713,806210858115325990),(1714,576496490458308633),(1716,129755392729271),(1717,134705208361089),(1718,134703195054263),(1719,1008919572671488015),(1720,3154296849),(1722,1237051),(1723,101167352135739),(1724,123157785346062),(1725,8892389116998013542594),(1726,133055269232695),(1727,136355549028417),(1728,1099011913835569335),(1729,50582501416986),(1730,1067432284041068560),(1731,3154329617),(1732,113259361820719),(1733,64684246648837509428469798),(1734,63225945612343),(1735,576527279267110985),(1736,8855364976077251027036),(1737,828762947891437703),(1738,576527830432440367),(1739,103366643630227),(1740,1067458672252682287),(1743,128656685883470),(1744,8670992149414633193527),(1745,8929305074758480306264),(1746,8523413693231168536719),(1747,70729798237268071574225031),(1748,1121530462734844057),(1751,1085496716705767594),(1753,1094498968627724434),(1754,96768768655375),(1755,72846525428928117055299758),(1756,136905506881729),(1757,752167662586880050),(1758,1080949679992725551),(1760,9150548930944343949422),(1761,117570471175457089848983562),(1762,106115490013344),(1763,132504104624303),(1764,20273039378030599676356903939780853778),(1765,1035945569489346646),(1766,131955220668463),(1767,73148867577753135123136622),(1768,106115489988761),(1771,136904231731353),(1772,5301985309),(1773,136902151209120),(1774,9187523495984113320089),(1775,105563585773582),(1776,927847086824095791),(1777,1085496716571312273),(1779,495439392874512422),(1780,569517707998579937309006938246),(1782,16711868569),(1783,133606837936316),(1787,1053912689468366915),(1788,136349911810062),(1791,102816619372694),(1794,576514084792098875),(1796,1121528814138876112),(1798,1008908583326974039),(1799,61026184060954),(1801,136902889455769),(1802,9187577532582169092160),(1803,6789226038333284933646),(1804,133603012305046),(1806,62266468936210431640731695),(1807,927843788289327118),(1808,1121529914053157048),(1811,6789226038333284933649),(1812,1085496711403282520),(1816,1053944575976980590),(1818,576514084456325149),(1820,453131393819546643773136429070),(1821,126459072405683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec19a83af12fd 0x3852434c58b0222 0x220e2f288bb04ba 0x195244fc2b91a49) (w 0x2bec43848a191ca 0x1c5a45ec5570b16 0x31743d348c990f6 0x1d2a4a2c62b11bb)) (q (w 0x1e843d1862f12ba 0x25664e687a4929f 0x25763b2895d0f41 0x25a63198a270ef9) (w 0x21ec4bbcaa50e2d 0x2f63be8765017a 0x1ea421cc4850871 0x18cc31587a7017a))) (q (q (w 0x25743b2879d01fa 0xfa457289cc817b 0x13246e188a692f3 0x13264e683890722) (w 0x1e944bc848d0922 0x1e7c08687a910d2 0x1e643b287950e66 0x732434c62b0f4e)) (q (w 0x2b941e741cd8f2e 0x16945d68870932b 0x26ec1f189949377 0x18242d289790f4a) (w 0x3e42f149798376 0x26ec0c583e301ea 0x1ccc3cf84c90f4a 0x6ec30485a50f2a)))) (q (q (q (w 0x25e424684910a3a 0x21a428e81cd0f52 0x1e645f986330efa 0x1e7405e879b09f2) (w 0x253c4ae87650f42 0x2f602387650e96 0x132a0e6cdd71195 0x119c280833d043a)) (q (w 0x1e9c324841d0b52 0x1ec36b84031106 0x19743d2860900ee 0x1d9427c879b01fa) (w 0x87456b8764843b 0x14bc0e684f90f36 0x8763ce88cb0f42 0x384a0e6c1cd0179))) (q (q (w 0x25da264c7970d52 0x13242958a59168e 0x73427c8c6f0f36 0x19743d2821d0b16) (w 0x1d2c3ce80bd1196 0x2f602387650f2e 0x7363cc869512b1 0x14b42f2855f12b1)) (q (w 0xe3c27d84a5039a 0x1e643d180bd0f3a 0x736023874b17e6 0x22cc3a582c10f45) (w 0x14ea0e6c047039a 0xe1406b8b8f0d2a 0x8762f288bb0bae 0x73427c8895146d))))) (q (q (q (q (w 0x11c3a587a30b42 0x228430288dc839b 0x73405e89450eca 0x22cc45042c1808e) (w 0x1e9c29389688997 0x132e26585018c56 0x132a29dc5590809 0x73405e80470582)) (q (w 0x16345078af88583 0x346c20185bb0a3a 0x26f42cd87a50aae 0x1d943cb874b083a) (w 0x132e46e84f90f36 0x13e42f1c5a90f35 0x4cc01d81148f3f 0x394128825b0272))) (q (q (w 0x14ec19d8ba1154e 0x19542cd87a50d52 0x12143cf87a70a4e 0x22543cb84cb0f52) (w 0x1d9427c879b01fa 0x3963a5807b0dae 0x1d9427c8ad70f35 0x734160850101ca)) (q (w 0x4b4023879d017a 0x73607e85a881cb 0x227a160c40318cd 0x35ac45e44cb8aae) (w 0x1e942658d1b0a5a 0x2f407288cb0cba 0x2f602387970f3a 0x279a072c4a50cf9)))) (q (q (q (w 0xacc51f44cb8b4a 0x16943008ade8a03 0x1e9c3d080470e96 0x72c3a5453b808e) (w 0x301c072879a8d53 0x39605e80470566 0x1e7e3198ba30ef9 0x1e7c3a584cb0f41)) (q (w 0x1ea4603879b020e 0x11c05e853b01ca 0x132e4f48e1281cb 0x1e843cd86070d51) (w 0x39602380e509f2 0x39431981f70ef9 0xe12072c047017a 0x7de33e85e50956))) (q (q (w 0x1294083802710e9 0x1e9427d80278566 0x232c023879d0cba 0x12ae09680bd01ca) (w 0x312a29dc1db14b9 0x192c32487a10a3e 0x8f409680270f36 0x1e7432e87a50a02)) (q (w 0x11c05e80e51196 0x19f42f2834a8d53 0x1e8c29786a90f4e 0x140409680270566) (w 0x232c3ce865d0f4a 0x9e02380bd01ca 0x14040138e3b0991 0x232c32e87a50956)))))) (q (q (q (q (q (w 0x2f4023879d01ca 0x2f413e84fa804f 0x4b626d871681cb 0x17342ef823d15a5) (w 0x151c23e86a48697 0x13262ab86950957 0x14062a78a970521 0x309c23e8859194d)) (q (w 0x132415985f3071a 0x9f43cd87a70a5a 0x22341048a668993 0x132433e8d25043a) (w 0x9c3cb827d0566 0x132a10ec047017a 0xd2c2e344c98f2e 0x18ac20e84c90a3a))) (q (q (w 0x1e6c15987a7116e 0x149c0fb434b84fa 0x87413e82b30696 0x9c05e804701ca) (w 0x14ec59f877c81cb 0x336411e862f0e96 0x7de02380bd020e 0x7da10ec4db13b5)) (q (w 0x1e8c05e84fb0556 0xe4c26941f7808e 0x28da13ec62f029a 0x7dc27c879b0bfa) (w 0x232c3a587a30b42 0x7de02380e50f52 0x1e9c47288cb15bd 0xd2e02380e51162)))) (q (q (q (w 0x9c1a584bd0179 0x144102434b83ee 0x2e1c335853309a6 0x8f42e685210d66) (w 0x8407480f7051e 0x140409185a90366 0x86315841d0a6a 0xe6c44389031971)) (q (w 0x1ccc0108d990af6 0x1e6c2b4874b0f2a 0x1732010c52909f2 0x18ac20e85a910a6) (w 0x12142fe80210a3a 0x1e9c3d484f90f36 0x9c0fb834b0556 0x11c3ce80e5017a))) (q (q (w 0x2f401381f7097a 0x181430087728043 0x9c69b8778804f 0x14624b8014808f) (w 0x18c440440bd808e 0x2f2072cd350f22 0x18a43f240bd996a 0x19244ee41f78fd2)) (q (w 0x76c28f87d90697 0xe4e32e878f0cba 0x201c1c98c6b1b79 0x34cc3ec880d1002) (w 0x1f721c9c65d12ea 0x24dc28f86590696 0x2f8c101434b8cb2 0x30ec10b82330993))))) (q (q (q (q (w 0x202c408834b0a03 0xe4c47e88f31aa6 0x544ba80210cb2 0x16c4691434b817a) (w 0x1fcc3b781bb109a 0x66426443939a66 0xbb461d8311042e 0x1dbc0dd83930f0e)) (q (w 0x147c4ee87d08727 0x14043c3452183b6 0x6ec1c988fd0a42 0x1fc43b787f50fde) (w 0x8405e86490696 0x8415a801512ea 0xd2e26d8a78817b 0x1dea028c0e500a1))) (q (q (w 0x17e4302801d1bda 0x11aa1c9c05112a6 0x1af40ea8201056a 0x6645f1868305da) (w 0x544ba802115ee 0xc3a1c9c39308d7 0x53c16582dd1232 0x17fc40882bb0116)) (q (w 0x3943c881db00a2 0x1de400a89750042 0x1461c988090fb6 0x144515821d0e51) (w 0x841c987db1012 0x25d458687f080a3 0x1fd43b78605002a 0x34cc405405180a2)))) (q (q (q (w 0x29e43c74393900e 0x1caa280c727109e 0x140469987930696 0x1f6469987dc8697) (w 0xe3c4c7834a8a03 0x8432e86590726 0x8432e86590a02 0x192429d434b80a2)) (q (w 0x1dbc3c387f50482 0x14400a834b0fe2 0x34cc6de87d88697 0x6645f18df90a03) (w 0x5432e865915ee 0x841a58a2b00a2 0x14ee1c78ab88a43 0x16c63e88d330fe6))) (q (q (w 0xa8c15a8db71875 0x66437085b111fa 0x1fc429682ed15ee 0x2f4028834b0a42) (w 0x12cc2b140518042 0xaec699867d1a4a 0x544ba8e30817b 0x8402880bd10ca)) (q (w 0x1f7449b8de68547 0x196446681bb1016 0x8405e82a311e6 0x2f6028801512ea) (w 0x374420285b516d5 0x8405e805105ee 0xd2e17b80208547 0x94434681050189))))))) (q (q (q (q (q (q (w 0x128c03384250bb6 0xee403a84f3073a 0x79c2f686410c7e 0x284c0cc8191064e) (w 0x125c43081590696 0x284c0c88199013e 0x540108d330546 0x2afa05ec0bd00a2)) (q (w 0x592062c0210696 0x4165f184971486 0x2c1c08282bb0bdd 0x632082c1910332) (w 0x41406241658276 0x14400a8021017a 0x321c39540bd91aa 0xbdc61340c58f26))) (q (q (w 0x545f180c4820b 0x284c0c881990a02 0x8405e865d0cb2 0x18bc40540bd802a) (w 0x6361768456818b 0x2f60108051017a 0x1762128ca430e39 0x38c2151c25d04d6)) (q (w 0x11a4099449790c2 0x4fc4f0450188ea 0x1e3c0ed88068a43 0x1b8403f88668b63) (w 0x1c845f18c868bdf 0x1e1c50981910332 0x2f605e80150042 0x8405e818d00a1)))) (q (q (q (w 0x1b9c290872480a3 0x6f205ec78d0fae 0x6360108051055e 0x6f62f6823f0c81) (w 0x297c009423f85fe 0x19c19984470882 0xee403a839d09e6 0x92413086410c7e)) (q (w 0x41c66c81590522 0x1964433879280cf 0x19540de80e480eb 0x79c03a8067047e) (w 0x2f40c682170616 0xabc51789751a66 0x284c0cc809f17c6 0x19e010801500a2))) (q (q (w 0xd2c03ac239061d 0xabc509819900ce 0xd12033c0510042 0x22c3c1409f8332) (w 0x6361768668817b 0x1b72033c46b00cd 0x1c820f3c7d90446 0x219a111c1910a42)) (q (w 0x1fc1118315042e 0x8fe157809f0dc2 0x5411f818d0f0d 0x1b8211fc7f10042) (w 0xc540cc82238446 0x2a0a1a2c7d1055e 0xabc0cc831105ba 0xd1410b81db0c62))))) (q (q (q (q (w 0x17bc4ba87f10f0e 0x843c38345042e 0x5402887d10fe2 0x66457b434580ce) (w 0xe7429d86e0873b 0x1fc411f87f3068a 0x8402880670fa2 0x19e4ff802080a3)) (q (w 0x1c5211fc63314ad 0x2f8c11f83459486 0x104c18781d505ba 0x13cc1d88bb28827) (w 0xc2c321863f0bee 0x2f8c2c58413042e 0x6640c88051002a 0x302a209c02100ce))) (q (q (w 0xd12235c50710b6 0x644235434590b6 0x664583801517c6 0x2fc44f0446b8042) (w 0x11ac32e87d90dd2 0x19c0cc84130322 0x169c70f44138042 0x6645f181910826)) (q (w 0x104e010801500ce 0x104c3e882230f0d 0xad401080670332 0x64418940678042) (w 0x98434182d68447 0x2f8c176858b0c7e 0x14400a8067073a 0x66411c40518042)))) (q (q (q (w 0x11ae188830f0827 0x144033802105da 0x1f72028c021056a 0x3fc00940678bfa) (w 0x1c92290c28f151e 0x14ee2d08775154a 0x1bb224bc4f9092d 0x19643c9880b1aaa)) (q (w 0x17bc29d84968bdf 0x374410b8233131e 0x34cc1a581b7002a 0x383402884f90042) (w 0x125e02884f9036e 0xc3c29dc2bb1b81 0x17bc20983108bdf 0x14ec010805109f2))) (q (q (w 0x241c010805109f2 0x85c41086e88827 0xaec188830f0332 0x104c32e88fd0b62) (w 0xd2c46a8021002a 0x6dc7068497120e 0x36ba0dbc05109f2 0x13cc295839703ca)) (q (w 0x21c465c898f0bda 0x190c31f844b127a 0x79640f858b05ee 0x6de0288021036e) (w 0xd2c15dc2b508d5 0x288a0dbc021036e 0x98447c8641090a 0x28ac69982ed1592)))))) (q (q (q (q (q (w 0x3f421c8ca48697 0x2a842f6813b0cf2 0x31f426a863f05ae 0x541a58cd70b16) (w 0x14427c8d3305da 0xd2e01081b71456 0xd2c32c8c171199 0x840db8a2b1a66)) (q (w 0x18bc6f787e48697 0x1fac32c8d4b107e 0x1db439d87af0fc2 0xbb400a834b0e3e) (w 0x28ac02884f91a66 0x1f7a1a5c021036e 0x13e4515834b196e 0xd2e0288021036e))) (q (q (w 0x309a0b6c16d0fc9 0xbb415d44138bda 0x6de0db80210696 0x1ec3668e350da9) (w 0x27c00a82171c2e 0xabc51782f7061e 0x137a15dc021036e 0x37fc1238103115a)) (q (w 0x5427c82bb1206 0xabc0288a2f05ee 0x1bb215dc021036e 0xaec32c872b1a9a) (w 0x28bc04f80151a66 0x27e0db8021055e 0x27c3f58659107d 0xbdc0de80151a66)))) (q (q (q (w 0x6dc01082af145e 0x55a04fc05109f2 0x240c15dc2d7115a 0x28bc17b81e518fa) (w 0x19342d0816d055e 0x13e46998015013e 0x6dc1578051145e 0x351465240518042)) (q (w 0x14403a409f9c0a 0xabc17b83110332 0x1b82028c021036e 0xbdc18881991a9a) (w 0x6dc1578a2f0e42 0x8602887550042 0x17cc028cbd50c81 0x1e420dbc2fb02db))) (q (q (w 0x1bda0f2c62b0c66 0x18cc37b434b904e 0x17945ea89288873 0x125e315870c88d7) (w 0x12fa26fc6330ec5 0x291225fc48701e2 0x381409d877d10f6 0x2d4c3d4445988b2)) (q (w 0x22dc22c85fd09aa 0x3c45008717097e 0x7cc01086f90f36 0x368a22cc4f909fa) (w 0x1b7a29dc4870c06 0x14ee29d85ef9ae2 0xa4436f81b31a55 0x14ec334c0e901e2))))) (q (q (q (q (w 0x13f40f9802108d6 0x12fc2f7446b842e 0x13e4235866909f2 0x389c365446b842e) (w 0xc4410b819508d6 0x841588d1f0792 0x11ae17c84fd03e6 0x14ee28284d516d1)) (q (w 0x8463682f905fe 0x14ea2f7c4fd03e6 0x2b7c3f4453b85f2 0x17bc25f853b0cd3) (w 0x13f40f9802118da 0x17f40fc85308a77 0x1bc438086fb0e1e 0x11ac636853b0e0a))) (q (q (w 0x13e427e81f30042 0xbdc0b641f985f2 0x11ae27e816d8562 0x2d6c2fe8a010e3d) (w 0x17f4078870e8a63 0x17be50b871e8a77 0x11ac63685310a76 0x11ae27e81f30042)) (q (w 0x27a298c4bf0695 0x3c4377843909b6 0x13f463685ef0a62 0x22b4665828e813f) (w 0xaa4298c24705ae 0x11ac0b6809f05da 0x27e27c81f30042 0x6820b6c4fd03f2)))) (q (q (q (w 0x7e6188830f0466 0x8e204fc4fd013d 0x3c44d3446b83e6 0x38a438441bd837a) (w 0x7cc0108c6d037a 0x15bc3f141bd89fa 0xc3c0ca846b037a 0xbe42d085a50622)) (q (w 0x27c0b684f90552 0x13f415881b682db 0x7cc010816d09f2 0x27e22c809f09fa) (w 0x1c720b6c08b1645 0x12543ee41b7942e 0x30246ec81bd8dfe 0x11ae045834488b3))) (q (q (w 0x3a470c41b7836e 0x1c742108a010fb6 0x11ac3e987390f56 0x6da210c2a90a62) (w 0x8422c842105da 0x2f320dbc4fd03e6 0x2a4c320863f0932 0x28640db82f70be6)) (q (w 0x18bc4d241b789fa 0x116624a87928843 0xfac37684950d95 0x11ae2828507037a) (w 0xc3c0ca82171c39 0x6dc17c82a90622 0x50c26a846a8a63 0x1f543d68b171a66)))))))) (q (q (q (q (q (q (q (w 0x169c4ba8dcd1ac2 0x7cc01085310b4a 0x6de0db82f909fa 0x19043d484d5143d) (w 0x1be41318267055a 0x7cc010809f036e 0x21ec423453189fa 0x6cc42d82050efa)) (q (w 0x624074813b0522 0x2fcc47285310316 0x14c60f9809f036e 0x377a29dc2ad15c1) (w 0x27c0db8bf30a62 0x1e1427c8782813f 0x62c03d86d4836f 0x116622c86f68a63))) (q (q (w 0x15be37f8bef1369 0x209a2f7c3a106a1 0xfa4415467981e2 0x13f42828507037a) (w 0x19e03387ce8d2b 0x1a9639585fd0e3d 0x1aa63f385fd101d 0x27d2399cc590f49)) (q (w 0xbf404f475585f2 0x20ae2c58cb88f3f 0x1b5241fc02b133d 0x62c0c3807b029e) (w 0x213619c84ba908f 0x214e084810b0d19 0x21662fc85fb1005 0x1baa433c6011021)))) (q (q (q (w 0x2012434c7db07d6 0x2032433c85910ce 0x17e4407487198b2 0x1b8c3ee487b901a) (w 0x203430088008dc7 0x1f5430087da9107 0x208641086ec911b 0x1e3a44fc6330f05)) (q (w 0xcc68248a18c66 0x22f607f89b89163 0x160246ec26b0791 0x121c3f348e58d12) (w 0x31d43f248f98e16 0x1c8c303871e9207 0x1bdc2438784920f 0x204e0f988129233))) (q (q (w 0x309249bc60b1b41 0xab466349458c5e 0x254e0678cd4929f 0x24524acc60b1ab9) (w 0x98c65349158bfa 0x25a6315898892bb 0x25d212cc2590981 0x18ac36142e385c6)) (q (w 0x185632c86148983 0x363a361c56910c5 0x17ac55748638cb2 0x25a6305896892ef) (w 0x1eba260c60b0981 0x25e618c87c70246 0x262617b8239193d 0x265636f85fd0dd9))))) (q (q (q (q (w 0x1c824d2c8270f0d 0xc942eb49a79386 0x26ee49087ae9373 0x26fe3c284850f0d) (w 0x206440085a30fb1 0x33e067810e9393 0x272e0e188e703a5 0x2736404859d1005)) (q (w 0x1f424f4cdcb0fc9 0x265a4f9c7ef0b46 0x16743c549f5845e 0x20d43f74a0d8f1a) (w 0xb245608adc9433 0x28261548a08943f 0x1e2a515c59f0fa9 0x27843724a2f8c66))) (q (q (w 0x296e03c866c9467 0x203c3f384850fe5 0x26fe4df879294bb 0x296a52fc41715c5) (w 0x1fc252dc0ed01d6 0x1082538c7870c62 0x94c6894a7d828a 0x2a1e28e88389507)) (q (w 0x43c00880cd1905 0x28860478a20952f 0x326a550ca190fe5 0x1ac0d14aaf854a) (w 0x33b205cc0b9016a 0x1e8a558c1dd05e2 0x94c0094ab58c5e 0x9546d94ab985ae)))) (q (q (q (w 0x2b0631587da957f 0x1e0a239c10708e5 0x18cc4454ad1904e 0x1df4638871695a7) (w 0x109621285da95c7 0x18c5588b9d1969 0x4245814ae580c2 0x14242d7830695ef)) (q (w 0x2bee319877c8b5f 0x2ae22d7c5af0ca9 0x2a8c3cc4afd85e6 0x97c0c04b038f46) (w 0x2c763198792961b 0x1e8a595c3430fb5 0x2e62598c7a10b3a 0x167439b4b33811e))) (q (q (w 0x2cac4014b538d72 0x2ae2595c5a908ca 0x168c3c147618ec2 0x35c5244ab98f16) (w 0x29261308b9081af 0x1ffa5b7cbff0f31 0x168c3eb4a2b9456 0x32b2515ca2b0b3a)) (q (w 0x107457140d381a6 0x85c4d74ae38f4e 0x2e1e1528822935f 0x369a266c4cd0c81) (w 0x7a46004b918382 0xcd42c78a309727 0x25c64b88b0e9463 0xd82212c5eb0849)))))) (q (q (q (q (q (w 0x29bc1834b9986ea 0x2e8614c8822973b 0x35025d5c7490c45 0x17d42af4bad8366) (w 0x2ebe3e2833a8beb 0x2ece193832513d9 0x4c60988265026d 0x1dd25e2c58b0221)) (q (w 0x24d43b24bc78bfe 0x2b642cc8806926b 0x22c5af8014979b 0x17fc4c84b5f80ee) (w 0x2fb620b8a4697b3 0x274a5f7c6091321 0x11ac5f8c7f11a52 0x2fce077882688d7))) (q (q (w 0x157a5e3cbc71015 0x167c3d14bf98bd2 0xed45354c078f32 0x1e642d187a094d7) (w 0x12e61da84b89813 0x2f3656c8bcd0fad 0x28ce50481951465 0x29f64038a7d0e4d)) (q (w 0x305e3ea86090ed5 0x274a612c5fb1001 0x30ae3f8838f09aa 0xaf47184c2f8fa2) (w 0x230c6bf87a49867 0x1c846948a789187 0x276c3904a798fe2 0x291a61ec7f1186b)))) (q (q (q (w 0x278a622c2bd11aa 0x1f4c38e84230186 0x108c1e2885a8847 0x18441b583c58862) (w 0x311426885070a0a 0x53c15e88d517e2 0x1f442cf87f08847 0x170c26a842298ab)) (q (w 0x318627a84531196 0x11ea635c12b1779 0x105c5a383531aea 0x31d626a8c61188a) (w 0x27b263ec2310485 0x31d42978c45082e 0xeec0de4c7589aa 0x13543e888930a0a))) (q (q (w 0x30944074c8389ea 0x32361188aea984b 0x89a575c58b15d5 0xe642794c9f93e6) (w 0xe6659785270772 0x2cbc31a8bed1381 0x327c652c63309aa 0x18cc27a88cb0fee)) (q (w 0xcd45804c9f98ea 0x133c1e284d09603 0x1414283861106d6 0x13542298633029e) (w 0x13f446583c58b86 0x17ec62c8800995b 0x17ec62c880e8bf7 0x291e3198a468bf7))))) (q (q (q (q (w 0x11d412f81350d29 0x27042ec825b0706 0x2c441a98635105e 0x232c26a8b2f0a4e) (w 0x13c4277833b09fa 0x20be63a8c9f195a 0x3a4588cb19148d 0x162c59c8b19904e)) (q (w 0x32dc4e48654996f 0x32e631984fd1196 0x32e46418cb70bf5 0xcec27e88cb09aa) (w 0x327c65684f109de 0x1c822fdc82f18ea 0x19843d2482f95ba 0x96c43b4c758cba))) (q (q (w 0x98c5e74c9f88ea 0x1d2429f847b0882 0x327c2f2861f09ea 0x14bc3a44cb78cfa) (w 0x179433e8cb70e93 0x2d1c2ad8748996f 0x179430f867d196e 0x162c0f847498bf6)) (q (w 0x19f458083991316 0x2c4265bc4f50bca 0x1d2465b8b4706ea 0x179433e861f193e) (w 0x224a1bac4d50bf6 0x34b41c945fb9a5a 0x1d265f886590fba 0x224e3ee86570fb1)))) (q (q (q (w 0x2c463e886590fb9 0x76c17286590fe1 0x108a64fc2bd002a 0x170c26a84530e92) (w 0x27b265cc5ab09ea 0x32e41ba4cc18a5e 0x25fc17b8c309973 0x32e4663c3990b16)) (q (w 0x32e627a8b0106ea 0x20c2211c8fd0845 0x13d41cc89c911fa 0x170c211839910ca) (w 0x108e27a845309aa 0x64423548319972 0x13541178313032a 0xdd441882f909ea))) (q (q (w 0x153401881c888d7 0x33042ac835308f6 0x13542358bed168e 0x1d2415e88d51062) (w 0x16ac27a837509aa 0x11ae47e869486a7 0x2fb65e688fd1865 0xd4c5f685fb178d)) (q (w 0x1c0a1a9c4f509aa 0x11ac3b785fb97e6 0x37bc27a898f09aa 0x20c41a98c3385f2) (w 0x1d243cf435386ea 0x1354626801517e2 0x1e7a418c5ab09ea 0x331c4184cb98cb2))))))) (q (q (q (q (q (q (w 0x2fc2418c4f51602 0x135427a88fd0d2a 0xd45af4cc18776 0x27841b086e11486) (w 0x53c3e887211632 0x23f458084d5078a 0xd4c4188cc10732 0x2fc21b0c4f506ea)) (q (w 0x13d417e84d5013e 0xdd41a98c4d002a 0x16ac27a84d50e92 0xbe46f743c586ea) (w 0xd841ba83c51063 0x320c2358c2a878b 0xd4c54484d517da 0xd8417c84f511fa))) (q (q (w 0x2402235c3c506ea 0x2d643704a89832a 0x364417c8a890fa2 0x23f417c84d51512) (w 0x329441a8a329513 0x1fdc3e887f3029e 0x11ac5448015013e 0xd4c1b082fd0c66)) (q (w 0x13d41e288fd06ea 0x223a1a9c3751b72 0xa6c64c4361893a 0x2c041cc84b886eb) (w 0x11ae3518798878b 0x105c53989fd0591 0x20bc3f7814505c2 0x1fdc3ce87210fe6)))) (q (q (q (w 0x316c50c449d8c66 0xf14656849c8973 0x11f426a8c610732 0xd4c285844709e6) (w 0x2d3462d8aa0893b 0x18cc46587f717e2 0x232c23e84d50a0a 0xd4c24e8b470a16)) (q (w 0x13541b08a78893b 0x13b4617436186a6 0x13c41e2436186c2 0xe64113482f9652) (w 0x166447e87f70c66 0x13d43e8882f0fe6 0x2d1a113c35306c2 0x23f43f982270972))) (q (q (w 0xd8427a87f7105e 0x286a113c63306a6 0x13f41a984d50e92 0xd8624e85ab044e) (w 0xd8427e88fd0a09 0x89c1a9847d09aa 0xf141dd842286c3 0x111c58084f30976)) (q (w 0xd8411384fd06a6 0x27c54480148847 0x13c459488fd1866 0x89c27e83610846) (w 0x89e24e82fd06a6 0x31121b0c49f14f1 0x29ec29785d7082e 0xee41da85e509aa))))) (q (q (q (q (w 0x89c24f844709e6 0x31d4282442386a6 0x89c1b0847d0846 0x287a211c4d506a6) (w 0x29f43ec449d828a 0x108c69985050cba 0x89c23e84d506c2 0x89c2508b4706a6)) (q (w 0x18cc24e436186a6 0x18cc340857e8847 0x2f3c1dc83b105ba 0x179424f844709e6) (w 0x2d1c1b08353044e 0x89e1a982270942 0x18d42bd84210f81 0xc8c3d685d7029e))) (q (q (w 0x13541138327064a 0xd4e4ed8716844f 0x276a1b0c7990f46 0x1c543c6878309aa) (w 0x20cc3ea4421844e 0x20544ea449d90ca 0x1a0610b8b9c8973 0x11ae3e881bd08d5)) (q (w 0x21523a4c24f05ad 0x54c0094833838a 0x1d8a42ac155106b 0x1e0c4eac78d17b2) (w 0x42c4cf49fd8f26 0x18441a4a19838e 0x153a50fcced148a 0x12e21aec35d038a)))) (q (q (q (w 0x23b225cc815106a 0x4a0aac15502a6 0xb7457a483583ba 0x22ba519c303042e) (w 0x267253cc3b90762 0x112c6c0499d8536 0x11043964a7d8882 0x2a8662c878e9513)) (q (w 0x2c660dd85531339 0x27f25a6c9e10da9 0x2fbc3c549fd910a 0x286c3c34b598f1a) (w 0x286c2af8aa09437 0x1794442878709aa 0x1e0c44289fd16b2 0x27f611384f50ec6))) (q (q (w 0x1e0c3c6821d0e29 0x1e4c32c89d496bf 0x89c3c184f50f0e 0x2d7e1138b5e93ab) (w 0x2d1c49c8b6116b1 0x1e3c32e8b5f09e2 0x27f44ea85e51a66 0x13d43c387630f06)) (q (w 0xf1455049d5844e 0x89c3c3878309aa 0x18fc2c58aa0878b 0x13cc225842504ba) (w 0x1e0c1e2c4d5078a 0x89c4ea84f50f0e 0x19644998aea93fb 0x2a84499c7870f26)))))) (q (q (q (q (q (w 0x1df414d89fd168e 0x1d8c4ea878309aa 0x89c27a87870f26 0x2f605e8a4296b3) (w 0x2d644fe88311541 0x13d43c3878309aa 0x304a418c9d5044e 0x262c14a858b125e)) (q (w 0x17945808a1b0cfa 0x2a82497c8850efa 0x2d1c49c861f0aba 0x1e1c26a892f09e2) (w 0x262a497cc5d0bca 0x179426a8b01147a 0x34cc3c783e90cba 0xadc0da49fd8f0e))) (q (q (w 0x317449789fd05f2 0x1e0c27a89d51062 0x28dc3d14831844e 0x1cac4ed880a925f) (w 0x123407a8dc893ab 0x14140c3861106d6 0xee464c49fd9a7a 0x3bc50043b5876a)) (q (w 0x27f251ec6ff1437 0x1f4c3ee871d0282 0x114c4fec7d11b3e 0x13d426a88cb0b86) (w 0xed614d83b496b3 0x2d7e279824f0849 0xd8426a89d5076a 0x2d6427a883109aa)))) (q (q (q (w 0xfa44ed872686c3 0x232c61e89850a0e 0x1354229836113fa 0xd8627a88cb0b86) (w 0x1dd43b7821d0e25 0x87627a83610ed6 0x1f621b0c4f50731 0x1fda1dac69b1936)) (q (w 0x27560ad898598b2 0x9424a4c9490edd 0x8f46dd884500ee 0x8453c84f3084a) (w 0x1f7438e876b147a 0x162c13b897e84a3 0x28cc183497f9602 0x28ce53c8b5e93fb))) (q (q (w 0x27543938a1b0e15 0x135451980150042 0x1354128897f1292 0x13d410e83611062) (w 0x13544bf873284a3 0x20c4128879d0f32 0x87627a821d06c2 0x56e3fb815b0fe5)) (q (w 0x203a128c3950ed5 0x2c643f94395930a 0x104a399c5ff0fde 0x7141ae8cff0ab2) (w 0x1b9a4bfc2f30972 0x85c10f8243146e 0x1b9e537830712ea 0x193c5e3838f0d85))))) (q (q (q (q (w 0x1b0e4ba8a630dce 0x56e361869502b5 0x56c3bd8b770edd 0x25fc00a802108d6) (w 0x1d220adc8cb05e6 0x14bc513446b8276 0x13b45a3815b0d87 0x56e26a8831043a)) (q (w 0xde2361c97f0d85 0x1b9e179837983be 0x1bfc57582171519 0x2baa1dac76b076a) (w 0x1a5439946818d02 0xed43408949072a 0x540108b5105c6 0x232c26a815b0dce))) (q (q (w 0x20c41798b4709da 0x301c497415b843a 0x1be2171c8b31196 0xde400a802117ce) (w 0x56c3cc876505c6 0x20c410e82f309da 0x876317870882b7 0xb8e1768a9d1a5d)) (q (w 0x2d7a1bcc9e10da5 0xbb40fc830d14d6 0xc4c117845683f3 0x104c27a82ed03f2) (w 0x7e6418815b05da 0xbb41cac2b51171 0x7e40108413076b 0x13d4418815b05da)))) (q (q (q (w 0x7e43618b4683f3 0x56c17684571062 0x93c69741f99062 0x37a2340c1df08af) (w 0x12ec27f842712a6 0xbb421282d705c6 0x8427a8b01049e 0x20c40ad83610d02)) (q (w 0x7c2171c1f909ea 0xc441b0ca270aee 0x93c1768d2f02f2 0x20c40ad81f905c6) (w 0x2a241788bce82b7 0x56c41884f50bca 0xb8e234887683f3 0x24e430f855d0b25))) (q (q (w 0x15dc60044bb8bca 0x13c40da84bb021a 0x13b41e082f3168e 0x56c0fc84f109de) (w 0x2b0c4b3415b9062 0x6d6207859f14c6 0x1b540da852f0691 0x1e1c3c6859f02fa)) (q (w 0x1e1c3c6838f1542 0x235421084ed168e 0x56c11384d50f06 0x29140308cec82fb) (w 0x13cc1dc8d68836b 0x5f453e84f503f3 0x30440f443c182b6 0xbcc50f8ced036a))))))))) (q (q (q (q (q (q (q (q (w 0x56c0be82550782 0x2f605e80148783 0x1e1c3c183c50781 0x11ea1e2c22709ea) (w 0x1bdc0838cd90baa 0x2ce40888295054a 0x56c2c58933105e 0x2a8411384f50f26)) (q (w 0x1e1c1e284f1168e 0x13543c1877d09ea 0x7e21e2c3c1044e 0x7e627a815b14fa) (w 0x287c676836119e1 0xf041e281f905e6 0x1164282436182b6 0x13d43c386590776))) (q (q (w 0x89c0ad879309aa 0x7e40bc8c688783 0x56c1b083c104aa 0x13c449c8a4c82f3) (w 0x7d440d8cb683f3 0x1c5405e81790462 0x89c0ad817903f2 0x262c2348a66817b)) (q (w 0x5044f086d5017a 0x1c5427a8b010732 0x89c3c1817d03f2 0x2f60bc85e502b6) (w 0xab433e8209051d 0x2f42f282551b02 0x2f6205ec15b02f2 0x15ec3e0415b8cb2)))) (q (q (q (w 0x1f3427a87b502b6 0x175c44b86350bca 0xc8c3d68781136e 0x2c192800f0022) (w 0x2f611380bd064e 0x56e2ff86051021 0x56c3bc85f90ef5 0x1f742cf880a82f3)) (q (w 0x13441e1850682fb 0x3044084801283f3 0x300414742098526 0xac6834227848e) (w 0xe66699880c86c3 0x15745ae43c18cba 0x2c8419d43c3895a 0x223c4b187c90b22))) (q (q (w 0xa3c3bc43c58f92 0x97459580e901e6 0x29ec30c861d0c8e 0x12c42c8870d0b76) (w 0x1fa41e2847d1302 0x192c1e1888f09ea 0x191a1e1c4f70f92 0x139c2f88a0505f6)) (q (w 0x1f244cd84a70816 0x102e1088014878b 0xf0c1e28a430e51 0xf0c20886eb00fa) (w 0x26e21e1c4f70fb6 0x164419d83c5864e 0x266a207ca590bca 0x34e40c54421864e))))) (q (q (q (q (w 0x139e256840e8977 0x103e2f2887d081d 0x103a2eac55d1181 0x98c494440f89ce) (w 0x103c25385e70c46 0x3a40c5440f8786 0x223c4c085d489cf 0x17562f283c509d2)) (q (w 0x175e30f855d111d 0xf0e1e185d5081d 0x103e10789050421 0x1a560c388271a89) (w 0x30ea361c07b0dbd 0x145c55946e7856e 0x17cc373830d0c46 0x1cce0ef88e4861b))) (q (q (w 0x6643948a1b0e19 0x13e46be482f832a 0x21de13686229063 0x21f60ad8ded1af9) (w 0x35f2482ca070dd5 0x2f943ed492f89ea 0x21f438680ef1062 0x24e42fa833a9267)) (q (w 0x8c461f85c1076e 0x56c3e4855718fa 0x11c49980151afa 0x124c34c404784e2) (w 0x192c2844933891e 0x25fe32583069293 0x25fc3a18b051265 0x1c3414c892f0fea)))) (q (q (q (w 0x26163fd87c710fa 0x1a7c62c83a71675 0x182c58283e90ca6 0x1fd4406897f0e86) (w 0x21f43868299125e 0x1fec30488310fb6 0x24bc3fa8493130a 0x1424406887d0e1a)) (q (w 0x192c023880d07d2 0x24bc3fa88310fb6 0x3bc41887db120a 0xc52023c87d0e1a) (w 0x22c00a8bf5056e 0x20bc3d343158f4e 0xc54437469f808e 0x20c43ed815b0d3e))) (q (q (w 0x1bac023887d0e1a 0x3bc41887db140e 0x1de2023c87d0e1a 0x1ac20adc04704e6) (w 0x1a7e0ad831589ea 0xf42417c0770315 0x20343298cdf08ba 0x13dc3ed808b0d3e)) (q (w 0x66c0b6870c88bb 0x1fa427b87db08ba 0xcec274851a8d3f 0x3a4099844f080e) (w 0xacc2588da917ca 0x1f240b6870d0352 0x13dc3ed80470ef2 0x1fa422e869f0fd2)))))) (q (q (q (q (q (w 0x31cc311444f89ea 0x15dc31f445d855a 0xcc0f5854f0d3f 0x984087800706c2) (w 0x2ef414684b1048e 0xab466181d708ba 0x1de422780150386 0x2fd2227c4f5008e)) (q (w 0x2ef40e980e9140e 0xc5622783149063 0x1d7a215c4430855 0x13d417f444f9936) (w 0x9246894315862a 0x1e7c11087a690fb 0x1fd402387790c96 0xe3463b4905862a))) (q (q (w 0x10d623e8315086a 0x24be18a81f30041 0x22c4bfc4f90fb5 0xc1a4c5c7e9130b) (w 0x1c344c5818b0232 0x1e7c3d38435125e 0x1fd402387790c96 0x183c183492f862a)) (q (w 0x192c3cf87a71022 0x141a307c0470ef2 0x6824c5c3e509b2 0xac466249b999b2) (w 0x2a4c27380470ef2 0x275602387790f4e 0x28ce35881c308b9 0x74c51ec52517e9)))) (q (q (q (w 0x192c3cf80150f92 0x1e9c15883150fea 0xf2253ec0470ef2 0x1e7c00a826b147a) (w 0x11c3bc864b0f4e 0x188423e83150fea 0x29f435884a10ac6 0x1e9c15885ab08fa)) (q (w 0x25fa250c0470ef2 0xf245fa89d500fa 0x192c3cf801504d6 0x1e9c54983150fea) (w 0x5451980470ef2 0xc543fa864b0f3e 0x128402387790f4e 0x5441888668793))) (q (q (w 0x1f2418a87f50f3e 0x192c3d384f90fb6 0xf2417f80470ef2 0x11c3bc87a70552) (w 0x219c15481d28793 0xf24406822f0f92 0x1de4325879f002a 0x1e9c18a87f5008e)) (q (w 0x12841e483988943 0x5ec39443998f4e 0x12944f081a7027e 0x98412f87910c46) (w 0x139c147825d048e 0x26402986eb0fb6 0xc54009805b1666 0x74c358839905fa))))) (q (q (q (q (w 0x84403b81c10f92 0x1ac443e80470ef2 0x1f24023877903a6 0x60450b872880a7) (w 0x188c23e893914d6 0x1f2412e826104be 0x16e18a87f50c96 0x3a40bdc8270f21)) (q (w 0x15c030805b051e 0x1ac443e801303ba 0x1de40e087c903a6 0x1aea029c053008e) (w 0xa4465480578212 0x1ac4029821318f2 0x1f24023877903a6 0x1a642c2838a80a7))) (q (q (w 0x62c0c380871702 0x123c249864f0ca6 0x1d0c3e387fb12fe 0x203435883150fea) (w 0x13e4358405b83aa 0x11c3bc81d30717 0xfa454a43c98f92 0x16c1e487db091f)) (q (w 0x7740f087911012 0x42435d882f0422 0xc543fa83990216 0x74c35881070e1a) (w 0x3a43e480470ef2 0x30da02dc053101a 0xa3c02983c984c2 0x1de402d87c903a6)))) (q (q (q (w 0x32ec6134053808e 0xa340f081d704c2 0x11c3bc81c311b6 0x15a02dc38b0132) (w 0x91c0bd40578216 0x15c35881c3051a 0x3a4023877900b6 0x316426a864480b7)) (q (w 0x20342bb81d704c2 0x23642a785570a5a 0xa345db803306c2 0x1f2402b86b10386) (w 0xc543fa80470ef2 0x6020bdc05b0fb6 0x4ec394806b10ee 0xc140c382dd02c2))) (q (q (w 0x1f462c86eb09aa 0x192c247847d0316 0x1fd41cc8053042e 0x16c0bd87db062a) (w 0x1f4273406b81d2 0x1ac40682310dd6 0x16e029805b0fb6 0x237c0368b470305)) (q (w 0xe6432587c9060a 0x188c2528939034e 0x97412f86bb0aba 0x91c43e894f04c2) (w 0x85c17e87c90462 0x70414783150732 0x2ef435880530522 0x14e023877900b6))))))) (q (q (q (q (q (q (w 0x16c1478bbd0791 0xab402980470ef2 0x19b2029c0470ef2 0x139c5de405b81d6) (w 0x14c43388db00ee 0x16b2035c0470ef2 0x236c03b806b09ce 0x1de402988670386)) (q (w 0x19ec433406b808e 0x1b6023877900a6 0x1f6c03e82310dd5 0x14b427c818b19ba) (w 0x3a402b81e118f2 0xbfc0e1806b00da 0x11c3bc805310ce 0x153c2bc852c80a7))) (q (q (w 0x34087405787c2 0x56c358406b800e 0x31c48f406d85fe 0x52433340c78866) (w 0x1d0c3e381bf0d3a 0x21404080c708c2 0x1f1c3fd81870316 0x1d7c0748be50e86)) (q (w 0xfbc1f9850500a6 0x1fd421a864b0a12 0x23ec036880d062a 0x24bc3af406d8fd2) (w 0xb643c8408580a6 0x10f405f891e818f 0x14c4c2875e817f 0x1b6074818b00da)))) (q (q (q (w 0x13c00f81d11771 0x62410182010182 0x155c6ab404f8316 0x85c1c584f905fe) (w 0x14c3af821f0dd6 0x25243fa41618732 0x4f433b417b862a 0x2f9406081470cd6)) (q (w 0x75416180c6827b 0x2e0c09e801f040a 0x1fec18182dd1712 0x194c32587430f8e) (w 0xe6410c821b0116 0x14c3af8be50276 0x90c4e8401f8fb6 0x31e3e488590b7e))) (q (q (w 0x31c15380ed03dd 0x19d43508687085e 0x1d0c3e387fb1712 0x1b402387790ca6) (w 0x1d7c10c821b042e 0xe6414a80c100a6 0x31e010870c8183 0xf8c5f280c1003d)) (q (w 0x14c3af808b10d2 0x5ec3ed83e507ce 0x22c0c483150fea 0x7e3ed80530ebe) (w 0x13e183804f0609 0x192c3a187c70ff6 0x1d7c04583990ca6 0x7e00f87db00a6))))) (q (q (q (q (w 0x162c2c8852d069d 0x29ec65d83ad0892 0x192c18382950f92 0x13e417f40c18732) (w 0x7c0bd83e30182 0x7c0b0801f0716 0x30627c87e8803f 0xa4a09ec01f086a)) (q (w 0x29fc1474147848e 0x1de4433806d055a 0x58600f847d008e 0xc543fa815b0c1d) (w 0x1e420adc0530ebe 0x1f6c1558b3f057e 0x1254386806d027a 0xc543fa89cf1022))) (q (q (w 0x56c10b80530ebe 0x11c3bc8161003e 0x204424a80c680db 0x11f418a87f50bea) (w 0x21410f86eb030a 0xe64029875f003e 0x1de2063c7c900da 0x31c43380471612)) (q (w 0x21410f86eb030a 0x1f2400f847d00da 0x7e029875f0732 0x204416e84d515d9) (w 0xc543fa864b0a0a 0x20341cc864b16fe 0x11e029875f003e 0x142417f83e912fd)))) (q (q (q (w 0x1fd432580470c1a 0x11e00f880d062a 0x7c40689050109 0x7e02380530ebe) (w 0x2032023c08b009d 0x7c32a405398be 0x21600f8c5e80db 0x2ca063c6570ca9)) (q (w 0x11c3ed40b382e6 0x66c4eb851a808f 0x56e5e88778827b 0x85c11082971019) (w 0x5860f28cb50f92 0x1dc02e852107b5 0x1fa425b865d0caa 0x79427c87f500ae))) (q (q (w 0x97440685410a7e 0x32ec310881b111e 0x17cc0f8863d0c7e 0x15e00f87c91886) (w 0x162c53d83fb1651 0x1fa400f84be80bb 0x174406865d1272 0x26043fa8a0f0e1a)) (q (w 0x197425f405d8f92 0x31ec02b857a82e7 0xe5c19a83390b1e 0x12fc386405780ba) (w 0x7c27c80210fd2 0x20420bdc7f500bb 0x30720d3c6590782 0x32d40ef81bf848e)))))) (q (q (q (q (q (w 0x5ec02341d183ca 0x19243a187c70ff6 0x58427e875f0ca2 0x7443af8649013e) (w 0x1fec0b0804e808f 0x194432487430f8e 0x13dc3ed808b03a7 0x7443af80470fea)) (q (w 0x8061578a3a83df 0x1f6c0e8816d0ebd 0x1e9c17682010e1a 0x1fa427b81e503de) (w 0x11e02387f509ea 0x21120b6c3e30799 0x26400941ef8382 0x33416d420193de))) (q (q (w 0x23645ff420584a6 0x10742334243867a 0x94e1298d0a852f 0x221a153c3ed068d) (w 0x177c48a42af8216 0xb0e19e8466857f 0x1e7218ac1c30a9d 0x13a43214347813e)) (q (w 0x1cca1a7c4f70222 0xe2e27b8c1f102a 0x232a0b3c85502cd 0x232a1cbcc751976) (w 0x245c3d3439996ca 0x51416e852f0546 0x15fa1e0c2fb0e2e 0x2c6c0a283c1124e)))) (q (q (q (w 0xbec4b186230e2e 0x29ec5f0826b04c6 0x1e7463a88cb0c92 0x188a0a2c39905ba) (w 0x9ac13189631036 0xe643cb88cb0783 0x11c41b184fa8793 0x2a3c51f828f0416)) (q (w 0x51458d876503ae 0x9744b1877d0c46 0x2f84178826b04c6 0xe641e485bf14f6) (w 0x232c3cb879d18ea 0x105c20e8bde828b 0x97426a87df15ba 0x2fc21b1c6610e42))) (q (q (w 0x13e405e852b0af6 0x98c3118b1b06c6 0xbc426a8b47110a 0x29ec3da863f0c7a) (w 0x198432f87f317c2 0x232c2f988cb028a 0x35ac1e0863e86c7 0x51433087b51196)) (q (w 0x1ed4709414586c6 0x2d1c26a8c3486c7 0x187c131855d0c82 0x13ea1ccc7b50c46) (w 0x1ed46b583991272 0x16442c583bf0fe2 0x232c0a2865f0fe6 0xbec34a43998f3a))))) (q (q (q (q (w 0x2f543208ab30783 0xf2638187df01e2 0x209c3c38a251a31 0x3c46b583c904b6) (w 0xe643e884f90fbe 0x1fcc2c883630e06 0x514465879d0cbe 0x4ec0a7898686c7)) (q (w 0xe661b18661136a 0x110427f8ccb1bd1 0xcec5a38d19115a 0x187c696855d0efa) (w 0x13e449c87990abe 0x1e5c2c883990f36 0x51463a858b0f46 0x232c15c86f904b6))) (q (q (w 0x190426a83630cc2 0x31c21cccd6b04c6 0xbec57143c9883a 0xcec3208ab315fe) (w 0x1574297879b17aa 0x18841cb8939141e 0x232c6b583990c46 0x31d42c587970b22)) (q (w 0x5161b18661028a 0xd8e19e854717fd 0xe5e38b8a8b0dad 0xe660a781411191) (w 0xe642ed8cbf0f4d 0x112421f864104ba 0x1e8c2c8838f0676 0x1e5c32481f50b7e)))) (q (q (q (w 0x13dc3cc84f50f36 0xf6e0a285110a16 0x142c1ed85b512c5 0x1c5a1edc37f028a) (w 0x190437c82fb159a 0xf6c46186190962 0x51427a879b0a16 0xfb62f989c487b7)) (q (w 0x1be21f7c8c307b6 0x1c5c1c6842f959a 0x13d43cd83ef09da 0xfbe46183db028a) (w 0x10ce2f981f10c45 0x1e6221ac9e10dad 0x1c5c0a084f713c2 0x13dc6f0443d828a))) (q (q (w 0x1b5c6468015028a 0x258c276888f087a 0xfbc21ec797028a 0x135427683528893) (w 0x1e8c0a284f70f32 0xd4e1f784490b16 0x1b5c09e89b50df1 0x1e5c32683d300fa)) (q (w 0x128620b8b02891f 0x17dc320826908a2 0x123c5b785590676 0x13d43cd87970c92) (w 0x162c3d1838f0b22 0x16cc0a284f70f32 0xf6c1f7844906a6 0xfbe508864087b7)))))))) (q (q (q (q (q (q (w 0x5041cc877d0e2e 0xd4c1ed813b029e 0xa5e14b87a686a7 0x3f437c82b30ec9) (w 0x13d43cd818701e2 0x13542684399828a 0x98c133864107b7 0x10f42c587a3071e)) (q (w 0x1e6432483991186 0xf6a1ccc14509ee 0x162c3d1838f0c92 0x51427b8799087a) (w 0x14bc151829687b7 0x349c3a582431a2a 0x1e6c32582f10efa 0xe3c2c1835309ea))) (q (q (w 0x13dc3cc858b0f46 0xe6414780e9028a 0x90e21e83db1492 0x14b420e836308cd) (w 0x19042f682978f4e 0x192c14780e90486 0x13dc3cc84f50f36 0x162c1cc8353028a)) (q (w 0x90e21e83db1492 0x13d43cd864b052d 0xd4c0a284f70f32 0x17b425085da852f) (w 0x90c3b280fd052e 0x10f42c583db1492 0x13dc27a879b0c92 0x12c42174243828a)))) (q (q (q (w 0xe6412188c30c4a 0x51427a879b0e2e 0x186c58f424386a6 0xd4c3a783ed09da) (w 0xd4e121814509da 0x3a407e828f0ec9 0x19042f68267052e 0x10f42c582fb1492)) (q (w 0x1e6c27683531186 0x90e121814509ea 0x1c5c27682fb07dd 0x4ec0a781410efa) (w 0x171a121c1450486 0x119a14bc64b0c92 0x146c0c9870f01e2 0x15642a389f9067a))) (q (q (w 0x14b414b851f100a 0x266c2b4833b083a 0x2e3440787571022 0x17b42fb87cd0fd6) (w 0xbec32085df0be6 0x13d432584ed12c6 0x197c32d814509ee 0x2b3438742978486)) (q (w 0x2a2c3768411027a 0x1fac3e689630b22 0x270c38743538fba 0x16ec4b38793192a) (w 0x98c31d826905e2 0x315c28f880a86c7 0x2014408868f0686 0x16ec4b385ed0aa2))))) (q (q (q (q (w 0xe663ee864d0c7e 0xd8c1cc89db1719 0x1354447850f0a1a 0x13d43f587cd06a6) (w 0x196c39584f70fba 0x192465f43538cbe 0x2acc0114363871e 0xf6e4c083ec8733)) (q (w 0xf6a1f7c4f70f5a 0xe641f783630f82 0x13d42c8858b0c76 0x90c14b83530786) (w 0x142c21943db828a 0xa5c1a9842f92c6 0xf6a21ec1450486 0x1c8a1edc43d0282))) (q (q (w 0x98c23e8cbb1496 0x10bc31d863707da 0x13d41ed871d0e3e 0xa5c1a983c309ee) (w 0x1cda1edc1450486 0x1eb41a785dd14ee 0x2c00780110f62 0x16ec447852b0aa2)) (q (w 0x190c2868be114f6 0xd3e2e184f709ea 0x15744478a770f81 0x142c31a861f0aa2) (w 0x5041b1442f8b16 0x10f6576835286c7 0x157c3ff83630e45 0x10f42858635085e)))) (q (q (q (w 0xd4c1e1834f0b16 0xe642f985d686c7 0x10be27a87b11302 0x26041f786350bad) (w 0xd8c2c884f70f5a 0xf6c1a78591085e 0x90c0a283530786 0x2b34385434f852e)) (q (w 0x142c3f3838d06a7 0x12c41a9436389ea 0xd8c27a87e707da 0xa5c1a787271186) (w 0x516121865f028a 0x1fc2121c3b1073d 0x1e3a14bc6e11aaa 0x155c1d4434f8482))) (q (q (w 0xd8e1338c7286a7 0x1f021cfca6f1269 0x10b422843b19082 0xf6e34182d88787) (w 0x20ba1e7c3e3079d 0x13e456482131a72 0x162c2da8ccf039e 0x15745598c43168e)) (q (w 0x98c12d838d16ba 0xfbe2f98623055a 0x53c00980b90da9 0x61c06c807700f6) (w 0x110400a81590316 0x327469c80a1168e 0x333427c84f707da 0x99412d838d039e)))))) (q (q (q (q (q (w 0x16d42f98623055a 0x2d742ae85910676 0x14c205cc3ef0b16 0x1cc0c38025029e) (w 0x34e45a380150346 0x157427b83ed081e 0x188c156838d16ba 0x961f781eb0be6)) (q (w 0x9206cc1450ca9 0x162c2da80b9000e 0x2d7427c84330b22 0x2e64238014804b) (w 0x225a012cb3d0049 0x3f437e85df1472 0x147c0c584bf0b8e 0x44007800b0f82))) (q (q (w 0x107431587bd0c0e 0x68c2c588408347 0x1ed43d88ba90f92 0xf8427b84f900ee) (w 0xc9c19083330646 0x9659e8145004a 0x13e450287110f61 0x1f24300851f0c52)) (q (w 0x162c2d987c11182 0x7c20d1c7bd0866 0x24f42f88623140a 0x960128b3d0346) (w 0x30c20d1c59d0fe1 0x2eaa132c58b1082 0x305c32a43338bca 0x51459e80250a76)))) (q (q (q (w 0x14ac0f8867c87df 0xfbc515858b085f 0x255a219c025167a 0x17cc2c5857b0486) (w 0x1d44219894703c2 0x941f78a2b1692 0x43456043ef967a 0x942c5842f021b)) (q (w 0x762217c3ef167a 0xfbc217852f0666 0x367a0eccb3d004a 0x300444f410d821a) (w 0x14ac33e81f10aee 0x188a086cd9f021a 0x2b02199c5f31802 0x4360868d9f18ba))) (q (q (w 0x27f21f7c2a50dfd 0x1a6c4ac443383be 0x6cc4e481c30ed6 0x1f6c2f58aa8887b) (w 0x19ec3b544498c56 0x11463e780e901fa 0x123e52883710a8d 0xdc41af802f1089)) (q (w 0x10f43cc402f8a8a 0xbc2a68c2106bf 0x1d4428a87cf03be 0x1eb4633848f1b9a) (w 0x13dc4e48bcd09ea 0x2364260876a805f 0x1e0c22882c30fb6 0x149c3ed841d005e))))) (q (q (q (w 0x1eb4633848f0a3a 0x2f3427a80670f9e 0x13dc6e687511392 0xdc644f8654805f) (w 0x195221ecadf0fb5 0x10f429384519b3e 0x13d4033802f1126 0x1a6c18344a189ee)) (q (w 0x1284633848e8983 0x123e27b87ad09ea 0x227c3158a270fb5 0x224c27a80670caa) (w 0x265a250c4f7005e 0x20e414e45118a2a 0x8ac18382950d36 0x19c3d685110f32))) (q (q (w 0x154c017889309ea 0x1f743ec848f0faa 0x13dc36e84a10a3a 0x1b442608798853b) (w 0x6cc0ef8c010d02 0x85c32a8539113e 0x224c27a8067053a 0x1f643ea8553005e)) (w 0x14bc28e84f70fba 0xa7624784a10a56 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(10,1425454),(14,117660227911766),(15,16241320050),(16,15033811097),(17,117660630597718),(18,1121528812863611072),(19,126456051982451),(20,119309226336310),(23,9150666048179591307342),(28,73450914556265487358607560),(35,133053188890738),(39,2596420806301637351269552212951054),(40,75264635291042613279785112),(41,73148867100368276086997039),(43,75264561553615262137835634),(45,123615100178949695544049670),(46,73148277160370875917025377),(47,1058470169058599051),(51,1117010369157455950),(53,117657945956491),(54,1089941486756053102),(58,8855306453475109748880),(66,8928800659505587036207),(68,481935742965604378),(70,100617059221639),(73,8670811983992216232071),(79,824229107063062575),(80,117659959230615),(89,547232367410423296172934414472),(91,594274090083935931278956806284),(92,102266259505174),(93,136905506963643),(94,133605495595214),(95,16617236399593237087901235419493253126),(96,133054799429718),(98,136355146326136),(99,549505682912452718),(103,963868736749756550),(105,133605830647955),(107,116010826260627),(108,105561304514670),(113,119304729845782),(114,133056611958907),(128,968380582781444234),(130,134156526633153),(134,1121515068296486990),(136,1062978719843991756),(137,1099011912359174291),(145,63227824889926),(146,4353868498392762998809),(149,101713416036412),(150,864776896872423488),(152,972865490711134344),(158,68010194857576208979402897),(161,72846488535422377852641425),(162,1572993),(163,102816619479190),(165,14351864157160289263626),(168,1085495068646301872),(170,7600900817820719300686),(172,12483526811),(173,73146727215000379636178969),(176,8928778137106114813999),(178,10402054158),(179,73450914385105060206190726),(182,941312800562167878),(185,531486884946960409),(188,136355683680375),(189,8929233051803085439090),(190,1117021364273741935),(194,1085484072456175761),(198,1053948428227633326),(209,1053965465556934752),(211,1089977221353717857),(212,1121523314298642585),(213,34456821090471478885957638),(214,1121529913986039992),(216,1819509227992186914),(218,1094478076094898315),(219,102260353384506),(220,131957100691567),(222,9150512885652569923662),(223,12550856874),(229,576527830432407599),(230,63227824889911),(232,133053189316731),(233,8928778137106114797582),(235,12685074598),(236,1121528812863488078),(242,16241868923),(243,8855364976073895190575),(247,8670811988390866698375),(248,1933497),(250,132506923434160),(251,1089999767046414422),(252,38690127733175009847926810),(253,846779546228940855),(254,73450139590326567721648266),(256,62569069289981063516536975),(258,842273747041968275),(260,64986920965243517535568010),(270,128653062004760),(273,869298093987963033),(275,102816619511958),(276,132506923532405),(283,106115422937263),(287,4027015210),(289,121509860958346),(290,7969822200590991827094),(296,8634004068083457507382),(297,842274297670353043),(300,9003105611335123452051),(306,1085496716839944380),(313,136905372786871),(314,8892393607952049078448),(315,1062964424447901883),(316,549505682375368769),(318,7181320203),(319,1121528264047132855),(331,70730425237371955458736175),(334,74962256266687216285253710),(337,16309305533),(339,4169459615446543245326),(343,64986847178252377344000064),(349,846779546229506194),(351,9039481123396276125721),(352,1117020814719967377),(353,896281202871910422),(354,136905305702588),(355,1089999766509469807),(369,1121529912442413234),(370,9150639005139001606187),(383,136355683942519),(384,797207507151323192),(390,1121520015226921121),(394,1040455772025577647),(406,8966185097194175643860),(409,136903694704810),(415,16309305522),(418,12483526670),(419,8265006136764238659631),(420,16309305527),(421,102264782127126),(422,12027736550504451858438),(423,8855274888140710928435),(424,7674777890850203615367),(425,136905372786883),(426,8707921672962383143112),(428,1040455773166624934),(430,1040455773166362759),(431,5030631855191235295770328324300878),(432,824254950485975175),(433,16443170982),(434,181855382048789458900420213348846143520070603411497105),(438,6936818045462370287769),(440,7600896298275690102862),(442,8892393607397393309751),(444,819734302320672794),(446,61027257909296),(450,1099011914909532372),(453,8670987651866951114927),(454,16711876761),(457,1053948423730757738),(458,1085473625686270105),(459,864776900026425408),(460,1121517267857178710),(462,106115422691473),(463,1116998272919207993),(464,128656552321162),(465,1040455772629557383),(468,15571148995),(470,1121528813870317752),(472,15839289450),(473,1058470171071824010),(474,1085473625619161241),(477,133605092679833),(478,130302598029450),(480,12685099030),(481,604187887300892546829596655762),(482,16376553667),(484,517967289300508701),(487,941312800562167822),(493,103366643761166),(502,16711909592),(503,7600743172037384085561),(508,2271877489007275099306782794203152),(514,1044962122311057582),(515,1013426478418247825),(516,8634098644228005576842),(517,96768432914478),(518,96768768532615),(519,1035927981665935530),(521,133606770819260),(528,1085492319867273425),(529,9003105533261274112029),(530,133605092925618),(532,117661972979858),(533,134706416476306),(534,133055269986450),(535,9187564045424666345550),(537,71031550081329409496195128),(538,864770298594459674),(540,102264782938136),(542,8929151943575325229134),(548,8117526772415080652878),(551,8929007820690332065848),(552,8634004038395972403278),(555,133603616317610),(556,9150422813660022513722),(558,136903694672038),(565,133603280773147),(566,1008923974476701785),(569,6752197464743073595478),(575,1044962121035997319),(576,136904768463032),(577,133055471313042),(580,103366643630131),(583,9150666051479200735310),(587,133051108515864),(589,1121515618388508818),(590,614087780321054741404960301134),(592,9150666048730421665870),(593,977399330331181209),(597,8560329705974532038743),(602,103366643761299),(604,73449401725068867697614982),(605,117659959230478),(606,133606435250359),(607,576525629999734809),(609,38690090871215908446724152),(612,7600707137191037755430),(613,9187537018878495834265),(614,8117414135690185990232),(622,63228093284426),(623,102266796204086),(624,131957099815024),(627,1237006),(629,53332220059677),(639,10470252679),(640,7933050312382290796692),(641,8633923006042299809963),(657,8523413689380864647334),(658,62128917250065),(660,1040432681274515591),(661,16242229475),(662,16242262243),(663,15705358563),(664,837748699420811286),(665,14942159963120948363279),(669,16711876791),(673,136355079839911),(682,6604483882421463040082),(687,1121530463808970968),(695,7600896313671134404686),(707,8634116660276856488111),(708,262466865186225991416331452422),(724,63227824889878),(727,316949526648496158049571446840),(728,8855491099955487432747),(738,127008761258150),(741,1040432130981937302),(743,12282282134),(744,47834057613329),(745,576522881220706321),(746,1121529914053107933),(750,126456924520550),(752,876498424405501562999670620242),(753,7896071217903967928342),(759,579418810166048820720061988999),(765,1008889885857636407),(776,576527829022908442),(777,133605428469948),(778,4464643554371925901368),(787,116009685147786),(817,14351864145614343323654),(818,36876480744838482845556778),(820,8929187972372344193110),(821,14942159955973048975366),(822,15089733908562725388294),(823,1842027226129039394),(824,12953510064),(828,5838954521),(829,127005875363990),(830,136905506881720),(831,47834057859089),(833,1269774),(834,586850076478031976435410927754),(836,914334090999971996),(837,3350845),(838,124804368777350),(839,8929309628392195866825),(840,3187015),(841,927845439637143580),(842,12483526678),(843,64685131984468859614314543),(844,15052993570294320398402),(845,9150512902143969075257),(847,1099007516929917099),(848,14942313105852063088706),(849,53332488683585),(850,1117010365802012700),(851,126458199982199),(852,1117024663345487984),(854,102266795638811),(855,80273610948675),(856,133056343752823),(858,1089988768037789724),(859,544988885588303920),(860,1035908187906162790),(861,1089951383434608754),(862,106115422830746),(863,1121529913986072764),(864,576514084523597841),(865,963849490866233359),(866,1080944184179867760),(867,702641815480746012),(868,1116972981198831736),(871,990879889489084569),(872,1094477526137757862),(877,657604719695413264),(881,1117025762320244814),(883,136902151200944),(889,134703127953568),(918,136905506832571),(921,8670987631525918793884),(923,1053922586415644778),(932,133603280773274),(938,106115221397649),(939,16175038669),(940,6973711533054597242934),(941,128655075270710),(942,1062978718233125003),(944,58639839069354977142194310),(975,869295341987176495),(1033,1080969473349263407),(1034,846779546028187787),(1035,508960089509019718),(1036,126457662546031),(1038,770176012641493006),(1039,129205704016046),(1040,74958714018892668828246058),(1041,576496490189807633),(1042,35667370426252419142180911),(1043,483350),(1044,136351925075990),(1045,1085496717980680366),(1046,103366643826715),(1047,1171478),(1049,1040428282691068039),(1050,7158178969948368552070),(1051,544971292731129894),(1053,455617249380839685924370309218),(1054,453139857111976738960368787554),(1055,8965959893569615552647),(1056,15839617219),(1057,100615380738099),(1058,1058448728514674830),(1060,828762948495417479),(1061,1085463728604979342),(1062,9150593986187239162008),(1063,1080949679992873053),(1064,5838954551),(1065,1022435325195247754),(1066,873801142584434822),(1067,136354878636151),(1068,133056342990967),(1069,483342),(1070,1089971173032910874),(1071,136351656632407),(1072,136353804632183),(1073,66526963687497),(1074,136354878374007),(1075,136355684073591),(1077,1062978716488294539),(1078,102816283074587),(1079,3691192334),(1080,8929305058264664997967),(1081,1044962122311065775),(1082,1121523864993988761),(1084,132506923581642),(1085,1117025764601946224),(1087,102816283861146),(1088,963850593868234838),(1089,1090003066655006832),(1091,864771402066083904),(1092,1008886590141939808),(1093,837749804301860922),(1094,1089997567486255182),(1095,123709890822338),(1096,1040432131049119914),(1097,1117024662808698958),(1098,963875885588340800),(1099,819735405792378934),(1100,9150548936445525671993),(1101,1040432131183337622),(1102,9150593984536427307062),(1103,113262180917326),(1104,131953878589552),(1105,1121496924475826326),(1106,963876435813646394),(1107,14315123807345938333762),(1108,1117010367815278650),(1109,106115422896282),(1110,103366643826827),(1111,1062978718233223343),(1112,119310837670039),(1113,1116998272918937664),(1114,1117015865104982112),(1115,1089988770453708864),(1116,1085473625686343855),(1117,136905506963634),(1118,101167351931027),(1119,549502382632525850),(1120,136905507012824),(1122,9187528005075795230806),(1123,136354475286641),(1126,1117015865105063990),(1127,134703866249410),(1128,1121520015226888345),(1129,1035945575462789254),(1130,15704998011),(1131,131956831969391),(1132,1044962120432017583),(1133,1040432130981970062),(1134,1121531010343166128),(1135,8929061886975671803965),(1136,842269348726947979),(1137,1089976668779077696),(1138,8670987631525918752924),(1139,15503745190),(1140,783706608773414958),(1141,1116992771199787037),(1142,927821796849270862),(1143,8634085096041432768608),(1144,123155772080155),(1145,1117019166458519654),(1146,932347939015483531),(1147,1117025214578606256),(1148,8855401009271242760281),(1150,136355549806721),(1151,103366643867818),(1152,869298093920878737),(1153,8634085150470546735193),(1155,1035945572509343772),(1156,1090000867430719627),(1157,9150621006130567921774),(1158,1053965469784858720),(1159,247614305056154502556540813318),(1160,1080987070167130256),(1161,134705208213600),(1163,517946946456313882),(1164,7896044216647773003834),(1165,12550873242),(1166,4353949547791886106646),(1167,2028448957264014187361744988487686),(1168,64877025058838),(1169,64683139596477515767930928),(1170,797197610338533390),(1172,136905506914492),(1173,1040445325188653191),(1174,806209208243904534),(1176,752166012715458582),(1177,123314123386405014953541657),(1179,1058470721364090935),(1180,1121515618656944322),(1181,7896048723000072126550),(1182,1085484072456282306),(1183,4058747597217444741134),(1184,129207784136843),(1185,72846488503903778604712080),(1186,58830449401898),(1187,132506923581610),(1189,96216797241383),(1190,576496490391207965),(1191,136904768413846),(1192,1058448728581857422),(1193,103366643605651),(1194,14764908605),(1195,134156593750236),(1196,47832514355238),(1197,36876591447815424003498039),(1198,12685074582),(1199,545000429789265945),(1200,4353949547791953354774),(1201,1933532),(1202,16376365249),(1203,1085497268072218825),(1204,522480784532529207),(1205,8596759265629327523896),(1206,134155184119995),(1207,837755302262030383),(1208,8855270416978824659009),(1209,38690090871215907775381529),(1210,128656685785135),(1211,8966198612391372693708),(1212,133055268978755),(1213,1085494518957596873),(1214,995414828352340162),(1216,1121520016837673154),(1217,8707727987383154073664),(1220,1080970025723347088),(1221,70375254384717),(1222,1058442130840731787),(1223,12953297049),(1224,70376663900239),(1225,684627416971264024),(1226,1117010364996706320),(1227,12953452704),(1228,119311374639259),(1229,1085491219483205826),(1230,40377896820013243930760189996981215270),(1231,1094477526070509718),(1232,4169459582458442948622),(1233,1094477526070542490),(1234,123157785346070),(1235,8264843959346146009113),(1236,977398780709625990),(1237,1094477526070411414),(1238,47832514355250),(1239,797207507151314973),(1240,819750799357165583),(1241,1269782),(1242,5838684185),(1243,1094498968359362743),(1244,554662124151880725197212582032),(1245,117655663566870),(1246,576527829895405623),(1247,9150593984536695742522),(1248,1099011915513651410),(1251,66524816048184),(1252,131956832059503),(1253,1040432681274704047),(1254,1089999768120082543),(1255,1121528813870252208),(1257,6174621755),(1259,1013429226861772953),(1260,72845455022316502953500697),(1261,58830046748701),(1262,4501501008774590750762),(1263,16443203754),(1264,5301813265),(1265,3959660566),(1266,576527830432210991),(1267,576527830633791591),(1268,1053968771004096598),(1269,1099011914909311159),(1270,16309305554),(1271,932341341542989959),(1272,67075712827451),(1273,1035951073422860384),(1274,132504104591520),(1275,531487983854608409),(1277,680108420825276486),(1278,58639802121816484214218808),(1279,12953518240),(1280,237590),(1281,9039454100151123722290),(1283,5301780497),(1284,106115154313373),(1285,5838921754),(1286,1053968769125048378),(1287,1121515617918664857),(1289,12953321625),(1290,576514084523597897),(1292,8966158069546815512711),(1293,3691225113),(1294,8596714223584733315142),(1295,73449401725068868234485894),(1296,1058442681200550027),(1297,121504625598552),(1298,10402586649),(1299,16309305531),(1300,869297544769020057),(1301,128658297176175),(1302,549504033309335631),(1303,126456320450662),(1304,1099007516795838658),(1306,63227824889881),(1307,70376663924843),(1308,1121530462130856089),(1311,1035929081647349934),(1312,8633913992245169733770),(1313,237582),(1314,1094478076094898330),(1315,6174687291),(1316,1802419),(1317,517970587902730319),(1318,136905506881719),(1319,495439944778072081),(1321,1040455772629491847),(1322,9150666051479267770566),(1323,67074236309546),(1324,136905507045596),(1325,123615100178949695544107023),(1326,9150666047630171045977),(1327,116006597615641),(1328,3691200537),(1329,1085494518957662409),(1330,8855473078960982540406),(1331,136905506832567),(1332,1013429226123526328),(1334,8375371313497647243346),(1336,1053965470590263392),(1337,544999334170386520),(1338,1058469621718909122),(1340,1058467422225785007),(1341,1121528814205984976),(1344,1080949679992791095),(1345,968376736571383955),(1346,70376462573671),(1347,8375573975480476172391),(1351,101167352135815),(1352,807172572689278726433099333704),(1354,53332220182593),(1355,64684468167423723425685638),(1356,576527830432440399),(1357,128654538793115),(1359,16712007863),(1361,549497983914860570),(1362,5838921757),(1363,133605831123122),(1364,16376365243),(1365,576527830633791575),(1366,544988885588344857),(1367,544997681681260569),(1368,1094477526070583435),(1369,16711909563),(1370,128655746359360),(1371,3959603214),(1372,1035941176476033082),(1373,15772385485),(1374,8892393607397863071800),(1375,8966135550998922846354),(1376,133054732394574),(1378,576527830231138359),(1379,127558852591655),(1380,1053945679448522926),(1381,1171482),(1382,5838708761),(1383,70375254392861),(1384,113262180548630),(1385,837749804301860987),(1386,129757137608891),(1387,5838921742),(1388,131955220668523),(1389,70376462598231),(1390,50583038287901),(1391,70376663965806),(1392,16711876792),(1394,69520134534379694397153403),(1395,9187527987483609186358),(1396,1058448728716075162),(1397,132506923376816),(1398,16711909564),(1399,1085473625686147217),(1400,1237018),(1401,62128917250127),(1402,7158183480145401471146),(1403,968376736504135827),(1404,616564265231199967617458257975),(1405,105565599522880),(1406,58639802157838136153030790),(1408,123160135016604),(1409,70729761370772379223457818),(1411,1080977169931051089),(1413,950324398467506198),(1414,8117414167578976403596),(1415,101713416036400),(1416,1117015866715676750),(1417,576525631207882811),(1418,1121502422705299616),(1419,16175161564),(1422,136351925100664),(1423,16376365241),(1425,5838675982),(1426,75264598438093461523185876),(1427,10402586679),(1428,1085496717376848066),(1430,1062978719844114637),(1431,73450951463264434129584322),(1432,1053968769527701568),(1433,1085463728873414795),(1434,102816619405466),(1435,1117015867454570701),(1438,136905372786904),(1439,102816686727318),(1440,1094477525197996179),(1441,100617260572822),(1442,16175161437),(1443,121509458231453),(1444,126457662529583),(1445,12550750362),(1446,837748700830187546),(1447,136905506881689),(1448,133606435250363),(1449,8634112134683976319087),(1450,16711909533),(1451,4353949547791953354777),(1453,136349911810070),(1454,16712007896),(1457,544998783340699670),(1459,16712040641),(1460,16309256380),(1461,16309387452),(1462,63228093325386),(1464,9187564037178396377293),(1465,16711688352),(1466,576514084456497177),(1468,71031845175179849388621963),(1469,6457126115808912089148),(1470,5301985306),(1474,8670902062582504743057),(1475,4722911454161839267857),(1476,14905419607257471377442),(1477,576523981604839483),(1479,119311374639250),(1480,70729798237272470224715911),(1481,1053945129558458506),(1482,113811668074550),(1483,134156727845074),(1484,1049465170840576134),(1485,1058449279075868826),(1487,72846451542859436610936974),(1488,4722659247085148381201),(1489,1094477526070403222),(1490,72846377854976078946623630),(1491,262466865186225991416331493382),(1494,752164363649351735),(1495,1080980472493310064),(1496,36876296263881447094837295),(1497,1990851),(1498,453136230334535913870138818642),(1499,873796744135131270),(1501,102816082509963),(1502,1040432681274695830),(1503,752166012648308758),(1504,8523413684433464967302),(1505,8634085135073625366571),(1506,1085496717980844236),(1508,8670987639222433071242),(1509,62265952296756033513513011),(1510,131957100494959),(1511,1099001468609331356),(1513,8597191663976556691608),(1514,75264635291046463315312792),(1515,127008760782983),(1517,8892308041209067618480),(1518,8855364996965891506230),(1521,113259361722383),(1522,5301985302),(1523,43434400669721),(1524,549505682912428097),(1525,48384350765111),(1529,3959873561),(1530,8929021365024385925136),(1531,576514084792033297),(1532,1121529914053157080),(1533,8523413693231168536710),(1534,1094503917571063974),(1536,12550873258),(1537,121510397894802),(1538,9003105604190109843602),(1539,1053955575388168256),(1540,1035941176878686272),(1541,1008908581582118970),(1542,819740900598718518),(1543,132506923630768),(1544,968374537145409671),(1545,136905507045564),(1546,106115422945440),(1548,9003092075247473909931),(1549,1080970025991790752),(1550,12550815914),(1551,8670987641421523443850),(1552,106115422830752),(1553,1058470170803527855),(1554,1117024664419229808),(1555,134156526633148),(1556,106115422879904),(1558,15839232179),(1560,1062964424447901884),(1563,1121530463741853880),(1564,16443203723),(1565,106115422945456),(1567,1121528814205984944),(1568,96768768688143),(1571,1053945129558458539),(1572,134156593750204),(1573,4501537041969656291378),(1575,16712007900),(1576,436884901674221593),(1577,7600707137191037755434),(1578,1053965471932342368),(1580,62128917282895),(1582,136905507037415),(1583,576527830432489519),(1585,72846525446946367144100034),(1586,9150422813659485626426),(1588,12953510048),(1589,69822218379288219287560252),(1590,1117015867252736089),(1591,1121528814205788361),(1592,53331817357341),(1596,96768768655499),(1597,129206509478058),(1599,8117414157133615890576),(1600,1121520015226929305),(1602,66526963761232),(1603,3959660558),(1604,1058460825156141226),(1605,123708011675801),(1607,927841582420713487),(1608,864791189852258333),(1609,16309256349),(1611,1008925627905581208),(1612,8892393607397393309752),(1613,62126769504303),(1614,1053944579198673062),(1615,74962034901235487602073643),(1616,136901480038550),(1617,96768768458791),(1619,103916198355094),(1621,75264635363083714307678375),(1623,75264635363083714307678358),(1624,1117024664487215270),(1625,1099011914909589718),(1626,16242262139),(1628,869295341517414447),(1629,1121530463808970936),(1630,8265069165717538734161),(1631,549502382296875034),(1633,101167352037523),(1636,8929233055646141317142),(1640,8892272009660383592600),(1641,62871780364736984255660168),(1643,1085496717578084539),(1646,9150666051479267631279),(1648,36876591447820373215297586),(1649,7121289990348647784615),(1650,517962341498150937),(1651,8670843516337842946223),(1652,123615100178949695544115210),(1654,1094478076094898346),(1655,869298093987963025),(1656,1094477526137757831),(1657,842274297670328455),(1658,74961665921305922442633308),(1659,136901748514982),(1660,544998782669103126),(1661,8892285516613189861533),(1662,131957100347577),(1664,136904030462136),(1665,8855504632750777385130),(1668,828762948696760467),(1670,6936818046012461760659),(1671,8670987630975357599883),(1672,102816686727334),(1674,1040432681274720431),(1675,1121528813870309527),(1676,12550815898),(1678,8486430115490425069607),(1680,128658296397871),(1682,136905507012792),(1684,1008919573410086987),(1687,106115422896298),(1688,134156257861819),(1689,16712081601),(1692,117659959230487),(1693,8633913996085943459883),(1695,8929233021562958790748),(1697,66524816007216),(1699,70730646787499311175688359),(1700,963872585039691799),(1704,66528171712537),(1708,13087752347),(1709,495439394686681135),(1712,130305953226799),(1713,806210858115325990),(1714,576496490458308633),(1718,134703195054263),(1719,1008919572671488015),(1720,3154296849),(1722,1237051),(1723,101167352135739),(1724,123157785346062),(1725,8892389116998013542594),(1726,133055269232695),(1728,1099011913835569335),(1729,50582501416986),(1730,1067432284041068560),(1731,3154329617),(1732,113259361820719),(1733,64684246648837509428469798),(1734,63225945612343),(1736,8855364976077251027036),(1737,828762947891437703),(1738,576527830432440367),(1739,103366643630227),(1743,128656685883470),(1746,8523413693231168536719),(1747,70729798237268071574225031),(1748,1121530462734844057),(1751,1085496716705767594),(1753,1094498968627724434),(1754,96768768655375),(1756,136905506881729),(1760,9150548930944343949422),(1762,106115490013344),(1763,132504104624303),(1766,131955220668463),(1767,73148867577753135123136622),(1773,136902151209120),(1774,9187523495984113320089),(1777,1085496716571312273),(1787,1053912689468366915),(1791,102816619372694),(1794,576514084792098875),(1796,1121528814138876112),(1798,1008908583326974039),(1799,61026184060954),(1808,1121529914053157048),(1820,453131393819546643773136429070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34744cf80e91ae1 0x279c101889f0366 0xa7400a81e717c6 0x1f5401788930dba) (w 0x128429584f70fba 0x112444f41e7891e 0xbc0f384070caa 0x13d403387ad0a1a)) (q (w 0x1952017c4f71126 0x79e27b84f500ce 0xeca101c19f1851 0x77c510820f150e) (w 0x80c3cc82210ea2 0x154c0f3889f1b3e 0x13dc27a80670fba 0x2d443ed4203842e))) (q (q (w 0x13dc44f8d9f0c56 0x13dc27a80670caa 0x80e27b82030faa 0x13dc59784e50659) (w 0xc1a14ec52709ea 0x67c0cd879907de 0x227c5a88d9e865b 0x13d4033865509ee)) (q (w 0x19c21e84f71126 0x1f5427b889309ea 0x2b3437f43b389ee 0x13b4447871d06ca) (w 0x13d43e787ad0a16 0xc143cc43ef89ee 0x133221ec2dd05da 0xfba224c51b08fa)))) (q (q (q (w 0x1f6c21e84490ac2 0x14d432a889f0c56 0x1f64101832d0766 0x224c27a80670fba) (w 0x1daa101c02f09ee 0x3c407e86ff1746 0x1a6c3cc432d81d2 0x36044de876a8767)) (q (w 0xa7c563895887df 0x1f7437f876b093a 0x11261798a44887b 0x177c2938a730fa9) (w 0xafa247cd81136e 0x1f7437f876b053e 0x18ac19687da857f 0x118c0f3849d913e))) (q (q (w 0x13dc27a80670f9e 0x195424e818683cf 0x13d403387cf093b 0x64c38e814109ee) (w 0x2a943b544a189ee 0x11f4250851a8983 0x50424e41e783ce 0x19c3e784ed0e3a)) (q (w 0x79e0f384f709ea 0x360412a863906d9 0x105c276871d0982 0xbc0f3841d0fb6) (w 0x13dc27a87cf1126 0x1a406d816286db 0x1e4331890f0ce6 0xd9c5218ad10032))))) (q (q (q (q (w 0x1eb4276888f0e3a 0x106439c87ab0fa6 0x135427a87cf083e 0xdb427b8783029e) (w 0x80c37f81e70dba 0x1a627b8893005e 0x13d4449806706e1 0x163c22840db89ee)) (q (w 0x13d403382f30c86 0x146c27b87ad13ae 0xcb40c341638326 0x36c0b1871d0282) (w 0x79c20e87db00d2 0x224c27a87cf0dfe 0xafa017c4f7005e 0x17ac0048429091e))) (q (q (w 0x13b4179864102ce 0x1eb46cf862b0fb6 0x13dc27a87dd0f9e 0x10f414f896a80d3) (w 0x1f6c19e84490ed6 0x61c09d8cf908ca 0x2b44566871d00d2 0xbc08b848b01e2)) (q (w 0x19c3ee87cf0fb2 0xbe27b889309ea 0x1a629382a30715 0x147441780e91769) (w 0x77c46d81c31b4a 0x2f2a06dc7cf083a 0x369428e8c4b02ca 0x1f6c033884500ee)))) (q (q (q (w 0x1f3c3b580fd03be 0x1d44174835e822f 0x322c1af41639b9a 0x1bfc06d811702c6) (w 0x1f3c03487db1aa2 0x194427a80670fba 0x37343a889c9179a 0x1f3a033c4f7005e)) (q (w 0x1dac27b84f510a2 0x13dc033878300d3 0x209c07485ca81b7 0x19c3c180db0386) (w 0xbc6e689c90ea2 0xab468a402f89ee 0x19c120876a80cf 0x180c28e85cd047a))) (q (q (w 0x19e3e787db083a 0x2fec01985cf00d1 0x227c01780670a9e 0x19e27b84f50f06) (w 0x1dac034c0fd1239 0x1e0c03381b30386 0x13d43e787db0c06 0x180c034406789ee)) (q (w 0x32ac46e814480d3 0x160410382ad0caa 0x36c67087d681b7 0x53c01784d3070e) (w 0x1a43b5841d0c06 0x1f3c44f87830366 0x1bfa06dc4f709ea 0x8f46bb82b3136a)))))) (q (q (q (q (q (w 0x6cc034876b01b6 0x1f3c3c1814f005e 0x1f543ec881909ea 0x12b42b1406989ee) (w 0xa34130845d0c42 0x1f3c4b4878281b7 0x188a08bc4f709ea 0xbc08b85df01c6)) (q (w 0x3f427b84f50f9e 0x13d43e780db0ed6 0x19c2958069005e 0x512034c4f70fb6) (w 0x45e32a80db856e 0x1f64033881900d2 0x1f6c301889f005e 0x19e27b84f50f9e))) (q (q (w 0x36a2034c4f715a1 0xa3c37f823d1406 0xbc03480e901e2 0x1f6c20e8603113e) (w 0x58e27b84f50f9e 0x59629d851318d1 0x58c3b580fd00d1 0x45c27b84f50f9e)) (q (w 0x180c03380151b9a 0xbc27a87cf0fb6 0xba033c4f7113e 0xacc37f406981b6) (w 0x1f3c50589b50ed6 0x1e0c0a7802f09ea 0x17a46d4416389ee 0x13d44da87ce82cf)))) (q (q (q (w 0x79e27b8783029e 0xbc0f381670dfd 0x19e27b816300ce 0x1f5430388190ca9) (w 0x58e27b84f50f9e 0x26020b3c4f70fb2 0x179446081e79462 0x80e27b87ad1b3e)) (q (w 0x80c0b380691a49 0x29a43124167805e 0xafe0a282ed056e 0x12c42d480f10dfd) (w 0xafc0b1432d88fa 0x1f640b387db0c56 0x58e033802f09ee 0xb0c2a3851d15f1))) (q (q (w 0x12c4159876b01fa 0x1f6c20e86030c56 0x59e27b84f50f9e 0x1f6c30182c30a8d) (w 0x180c2ef8a6d0f9e 0x187a15fc7cf0fb6 0x1bfc07882bf065a 0x1f6c315841d02ce)) (q (w 0xbc27b84f50f9e 0x9645c7416782c6 0x1dac19e8d8111b2 0x11f43e78beb08c2) (w 0x96420b83ee84b3 0x1bfc01c80f1179a 0x1f3c25884ad0c36 0x58c03384f709ea))))) (q (q (q (q (w 0x59c034802f0406 0xc0c43689b48073 0x59c01c88c080d3 0x34943ed4039805e) (w 0x1f3c01c8625065a 0xe601784f709ea 0x2c2c017872d00cd 0x12c437f80f108fa)) (q (w 0x13dc27a87cf005e 0x1dac2a086d082c7 0x59e303860b0faa 0x59c01781630cf9) (w 0x13d43e780670072 0x129c592416389ee 0xbc0b1867d09ea 0x17cc01741638072))) (q (q (w 0x59c196862282cf 0x1f3c0b187db005e 0x188a0b1c4f709ea 0x373432a416783ce) (w 0x514086860b002a 0x300415b876b03be 0xbc3e7861d055a 0x13dc01c816309ea)) (q (w 0x182c08b403980ce 0x58c27a87cf0ed6 0xe45e68d9f005e 0xac406c410d89ee) (w 0x7c12a8068822f 0x1e6437f81170c06 0x43415882b3028a 0xa5401c8d9f179a)))) (q (q (q (w 0x1f3c017806702c6 0x133a017c4f509ee 0x34240fe403989aa 0x34c6d9406784aa) (w 0x43640981fe81a7 0x45e135825d0bb5 0x284a0b1c1971411 0x67c63441e7833a)) (q (w 0x80e0ef89de83fb 0x67436685d10ddd 0xbcc38f4259833e 0x195c15b87ea857f) (w 0xcb609d8aca8587 0x12021afc09709f5 0x354009436d84c6 0x11ac0c343718e5a))) (q (q (w 0xc1413d82dd0717 0x1db46be864b060e 0x26646dc427b803a 0xfbe17487490e5a) (w 0x743b68d7d10c2 0x4a13dc27b0f36 0x93c1b68113115a 0x8ac36f88330bd2)) (q (w 0x1e6c13d82170f62 0x21843b68d7d07de 0x2f6a20cc01d0d4e 0xedc3968bf9087e) (w 0x107e3d88c3f139e 0x150463c83711a31 0x10643d8824f0176 0x1f9c11586df1066))))))) (q (q (q (q (q (q (w 0x35f41f7879b083e 0x85c00e88610eda 0x2b22115c6a704f6 0xdc612788c506da) (w 0xdc411086e70f35 0x8ac00a80bb126e 0x35f4304827b042e 0x8ae3b6801d10c2)) (q (w 0x149c2f485ab184d 0x74178801d0176 0x9ee32e85d28177 0x821b8c22b0ca9) (w 0x165406343ef833a 0x1f943f5862f0fca 0x10a205dc0bb0456 0x34c16b40c781aa))) (q (q (w 0x2ea069c24f0546 0x7205dc01d16a2 0x93c60e4419944e 0x1064297801d03be) (w 0x22c01740bb8176 0xfdc32e8ace8833 0x1c7c69c8a00883f 0xba418881950332)) (q (w 0x67c60a443d803a 0x11462cd89a08893 0x34e45148a430e3d 0x1d4c361801d0316) (w 0x84491443d887a 0x13a230c76d0fbe 0x1cec3f084610832 0x166c2d587530f5e)))) (q (q (q (w 0x10f43cd8221028a 0x326c3a944198ea6 0x246a21ec419052a 0x118669c81870276) (w 0x106421e879b056a 0x2ec3f44419803a 0x166456f443d8832 0xcca232c1450456)) (q (w 0x7420c846b83be 0x7dc2ca86548903 0x283c240448f8fca 0x1ec423287cf18f6) (w 0x1db414c87011132 0x170c24781df0f36 0x106400e822b028a 0x7144f74465887a))) (q (q (w 0x123c3d884328903 0x1e6c21e85c308ca 0x7420c822b028a 0x18a42ca8370887b) (w 0xb0c18844658fca 0x1f7c3f582ed061a 0xb0e00e865d0cae 0x362a186c43d08ca)) (q (w 0x24041878199052a 0x1064115876d045a 0x34e41c54465887a 0x1b7c20f871f131e) (w 0xc3400e87e908ca 0x10f400e82ed087a 0x10f4176801c861b 0x4ec24482848717))))) (q (q (q (q (w 0x1f7c0ce8d39030e 0x8ac21e838b061a 0x16ac60d801d0eda 0xc3621e801d0832) (w 0xf821c5c0bb0831 0x143c27d8bcf1222 0x2bd411688450a8a 0xb546e2816b0f62)) (q (w 0x34c42ba81df1736 0x16ac19686890b02 0xb546e28b9b02d6 0x14ac472432d83be) (w 0x984524816b065a 0xbb45cd82d51b8a 0x10f418681df0716 0x2e6a186c01d0832))) (q (q (w 0x211403b88a50d06 0x6cc00e8419057a 0x16ac209432d861a 0xb0c247438b865a) (w 0xbb4196822b0716 0x165451b42c3803a 0xcb616181450456 0x8ea1c5c2c30731)) (q (w 0xd5c4d44097812e 0xcec2ad854d0c4a 0x14ac04b8c011a02 0x211416185ab0f62) (w 0xc340d981df041e 0xcb43f2838b14f2 0x90a04bc01d0832 0x25c2c08d0f07ba)))) (q (q (q (w 0xcb43f2884503be 0xc340d98419003a 0x25e20c80bb0716 0x1f9404b88990865) (w 0xb0c0a2879b065a 0x25e3d8801d0832 0x2ee17889df0c7d 0x1db2161c1df128d)) (q (w 0x27a4332430d9a86 0x7dc3f287e90fc6 0xb0c0fb8654865b 0x223c2ac815086af) (w 0x1f7c236850482a3 0x99c4b684d502a2 0xcb41ab859f0f9e 0x2bd40ea81f10b06))) (q (q (w 0x8bc1da82ed061e 0x8ac3d8830d0f36 0x25c3f382c30fca 0x99c4b6430d803a) (w 0x8bc18787b102a2 0x281c3e7415185da 0xc4c0cf86df02a2 0x1f8a0a8c2ed045e)) (q (w 0x34e42c181510cca 0xc3c57a81f103aa 0x8bc1da82ed0fbe 0x1ec432681450cb2) (w 0xb0c0fb87e50fd2 0x54600e80970fce 0xcb62a183d70b81 0x2bd213bc5b304ed)))))) (q (q (q (q (q (w 0xe841f082f1041a 0x156413b85bf0b22 0x1ec4291832d0a8e 0x25c3f388f50586) (w 0xc3410b860d003a 0x2a643e7427782a2 0x7dc3f2822b04ee 0x7404b87e70586)) (q (w 0x27a432a427782a2 0x8ac0a88277061b 0x25c3f382c303ee 0x8ac1864151803a) (w 0x25c3f38d33028a 0xdcc22384b684ef 0x18842af82b90a16 0x155c2a383990be6))) (q (q (w 0x5443f58d3304ee 0x1f9c00e82c303ee 0x162c05d4151812e 0x544296827783be) (w 0x54604b87e7003a 0x30c40c2823515d5 0x1ec42f98899157a 0x190c225879b028a)) (q (w 0x25c3f3858b0c7e 0x14b40a8801d05e2 0x30c428c8b00830b 0x682186c58b0f62) (w 0x259c447832d8042 0x8cc68c816b061a 0x7c41888c3b04c2 0x6141768ad51a62)))) (q (q (q (w 0x5443d8801d0b16 0x14ac04b87e70a5a 0xc3614f8614830b 0x1a5a1abc29b138d) (w 0xdce0a887530456 0x1f941b983fd04c9 0x5443a983710b42 0xafa1c5c0970fce)) (q (w 0x1f7c1f1801d159e 0x25c3f3837307fe 0xafe3f4862b0716 0x169c1b9c22b0cd1) (w 0xe2e0a887530f9e 0xe6661d8c471801 0x1f8c0c281510809 0x5443a983730b4a))) (q (q (w 0x1f940fb8d9486e7 0x2af43a9858b076b 0x544115879b1132 0x1f9c1b98557057e) (w 0x162c1cc43d7812e 0x25c3f3801d0b7e 0x34c21ccc2bf02a2 0xf5c1cc85b50bee)) (q (w 0x25c3f38373003a 0x16d41aa83b487af 0x5443a9822b0732 0xdcc2ac838b030a) (w 0x6161eb80970fce 0x1f940fb85a106e1 0x1e6c44c8abd18c6 0x1ec42ab83d7030a))))) (q (q (q (q (w 0x5443a980970fce 0x19a20c2c373057e 0x8ac0c287e30b4a 0x2a6a0c2c1510ea6) (w 0x7c4600891b0b16 0x112436184ba83ef 0x5443a98c8b03ee 0x1fac32c87df05da)) (q (w 0x25c3f3801d1a66 0x300a04bc185028a 0x5464b685db0226 0x616089824f1809) (w 0x25c2f6822b8c82 0x7600e82f1003a 0x2c0a04bc441018d 0x62a063ccb511c6))) (q (q (w 0x13448f42bf9362 0x2b744e980c30862 0x61c0c480190c22 0x141c282836b027e) (w 0xd5631587a68187 0x229a1b5c90f08bd 0xb2a1b8c3f107ea 0x177c613437385ba)) (q (w 0x1604403851f0b92 0x220c295806315ca 0x33b4362823d101a 0x70c40084b505aa) (w 0x18e0e087c50ec2 0x51461284e10ca9 0x81c0dc8671058a 0xbc40e1806303be)))) (q (q (q (w 0xe2e6718d0c80c7 0x236a031c063028d 0x23c11d439997ae 0x7741dacc79042a) (w 0x1f9c512891a87af 0x1f1415483d70412 0x1c2c03182870512 0x26cc16d42878556)) (q (w 0xa26123806301d2 0x345416dc1b90ca9 0x51416781df050e 0x14bc4db42cf8512) (w 0x77c36881c30c4e 0xba416743d783ba 0xf5c406862910f6 0x77c4038063050e))) (q (q (w 0xa1c68842cf8512 0x1b141c580d887e3 0xfc40e181c10372 0x18a443d81dd059e) (w 0x18c14383d7101a 0xb3e14481df100e 0x33c41eb82050d89 0x373c1f8c28700c6)) (q (w 0x42408586c487eb 0xa341ad8bb687ff 0x2f340dc81c30a9e 0xa1c3e2852d07ea) (w 0x1b121fac06307e2 0x18c0ef820506c2 0x8140a283f4840b 0x18c1ff87e70c06)))))))) (q (q (q (q (q (q (q (w 0xe2a102c3f1101a 0x1b141468cab04d6 0xb3c03187c5176e 0xc4688426b850e) (w 0x814143806304d6 0x18c0ee828880c7 0x1e4c14d877c80c7 0x9ae594842e840b)) (q (w 0xc6c18f856d0f7d 0xa26300801e850f 0x1c344088a0f0759 0x1f2414a82990536) (w 0xd8607e80c0859f 0xe2e1cd81e10b01 0x2032167c2cf060d 0x14ac4e68597128e))) (q (q (w 0x18ac0e943f19006 0x20720e9cac10116 0x7c461d80bb042e 0x19442c581d306aa) (w 0x2b040458cb503ca 0x74e560862b10e2 0x1fa40238aa50ef1 0xfd6276872909ea)) (q (w 0x1de21ffc9df0c81 0x13d43f4804715ae 0x11e27b8ac10116 0x1d7c0ef82f107fd) (w 0x32d40f283f5008e 0x77c17883da808f 0xfd60f28cb507b7 0xb544088d630ef1)))) (q (q (q (w 0x77c1788ab3037e 0xfd403b88450366 0xc120dfc1e5196a 0x40c23943f58c92) (w 0x22c0bd8ac0880b 0x6fc00a8161009e 0x1f1c3a186510c92 0x24ca0dfc0470ff6)) (q (w 0x1bac0c4818714b6 0x1ca40c88195092e 0x142426284d909b6 0x1f1c3a186490a0e) (w 0x1bcc02387f50ff6 0x6fc1aa82ed12da 0x12fc060419183ca 0x1bac5608199092e))) (q (q (w 0x19240c883f707d2 0x203402387f50c9e 0xbb44b686f319ae 0x79465a81bf06aa) (w 0x50453087788323 0x5424b87290f3e 0xc4c67382b5032a 0x79432482ed061e)) (q (w 0x20341fb86eb0f92 0x11c3fa83e303ea 0x2e143af41bf996a 0x2b040df835502c2) (w 0x20341fb83e90dd6 0x32d40f283e303ea 0x58610b80470fea 0x6fe3e482f119cd))))) (q (q (q (q (w 0x1fd432481610a0d 0x5860c884d5008e 0x11c3fa86490a0d 0x5ea1aac19109aa) (w 0x5ec0e944198c92 0x135402387f50c92 0x2b020bdc191002a 0x20341f481d38832)) (q (w 0x11c3fa83e303ea 0x141c0f28cb5037e 0x135402387f50c92 0x2fd40e941bf8322) (w 0xd5440683f707d2 0x1fd465a80bb0b16 0x2ee0f281bf008e 0x79405d81df02f5))) (q (q (w 0x7443bc40bb996a 0x58432483070536 0x6fe0bd88110176 0x2ee05d816107e9) (w 0x5860f282771969 0x14ac12184810d75 0x77c2be88af1212 0x30dc02b833283a3)) (q (w 0xd541f48ac11802 0x58440681d10c6a 0x2ec16e8b9b096a 0x7940bd81df037e) (w 0x64402387f5196a 0x4cc1c0897c808f 0x2a40994057825e 0x12bc53a40a9826a)))) (q (q (q (w 0x5ac05940bb8952 0x4be27b80208167 0x11a0b0c2471941 0x162c1d840478c56) (w 0x1ae446b8b530b3a 0x646023865482f7 0x7a0dfc8ef0fdd 0x178c3d341d18c06)) (q (w 0x7960a2819083a7 0x1fca121c3af1911 0x7440c8427791f2 0xd5632e879e8667) (w 0xe065fd84790a9d 0xebe241842b0c45 0x841fac4f9021d 0x10660ef857c87ef))) (q (q (w 0x1b14444835511d1 0xbb469988ad12a6 0xac41478a8f046e 0x32e43644355848e) (w 0x22b44a9888911d2 0x91c547828f06aa 0xd56154823705da 0x14ac2be80e505b5)) (q (w 0x345445c820710b2 0x7c43388261051a 0x107e31f86590bda 0x107a215c4f90179) (w 0x33d220fc2f706aa 0xa4432c81030216 0xaa41468a4909aa 0x263404c8d90885f)))))) (q (q (q (q (q (w 0x8b432c842f0026 0x9840828cc30ce2 0x292426a82f71172 0x1f22082c2a9051a) (w 0x239c2ee817b1716 0x414005800f0f02 0x19641468cc30496 0x340a082c3550552)) (q (w 0xcc619383230662 0x32413786350d09 0x22f414781a1019a 0x1952064c0130492) (w 0x6e4209885901ca 0x4140e186590b1e 0xd5417b82a91172 0x6044dc40e5883e))) (q (q (w 0x25041c584fb00b2 0x17b4136852b0b02 0x4840d040598c82 0x16431a826f02ea) (w 0xe2c6c84059851e 0x92c524852b09aa 0x1964072859300b2 0x81c19880c90386)) (q (w 0x8b408281c11172 0xbdc63482a90ce2 0x174c3764059883e 0x22e411688fd101e) (w 0x32602c82a90ce2 0x2924072caf1051d 0xbdc15480c909aa 0x1641aa8793029e)))) (q (q (q (w 0x3261258b4280b3 0x2692082c38f079d 0x2c4a090c0e906aa 0x1fd41448597118e) (w 0x92c3f787f3195e 0xa3c5de8dc704c2 0xd543c382a90242 0x98465780588243)) (q (w 0xaa4090828f1b8e 0x16602c812082eb 0x17cc238812900a1 0xaa418580590a76) (w 0x166634867102ea 0x196432682e51041 0x1e1a090c0150f3e 0x85c1198121052e))) (q (q (w 0xd5400a86711a66 0x35ec264412180b2 0xa3432681b30a82 0x9842fb879f0a56) (w 0x85c11989130bda 0xbdc338882b1892 0x16440f82a9002a 0x1e1a090c12106aa)) (q (w 0x4a61728c9f0cb2 0x13ca0bacd331621 0x19043aa858f1a02 0x17cc16289890c7e) (w 0xaa402c88fd05ee 0xab436841818242 0xab4710426d8386 0xa5e1a987c48513))))) (q (q (q (q (w 0x1a22172c58b0f1d 0x34bc35e8a4902d6 0xbe458a430b85da 0x19643764331832e) (w 0x6742b743cf8dc2 0x13d43e78163132e 0x2c5a209c12109ee 0x107e0908c690a1e)) (q (w 0x2f8c0b18c870e39 0x104c1178233002a 0x58e09084f70f06 0xbd4504819500e9) (w 0x1f7c4d380758552 0x1e1c3e8870309f2 0x60400a80210f3e 0x58e0b1802f00b2))) (q (q (w 0x632154c02f06aa 0x58c1548237083e 0xd4019899e82c7 0xb6016883e806b) (w 0x4c3468325136d 0x204211bc953031b 0x286411542a98d6e 0x27ac089852f0d1a)) (q (w 0x44e65a81b504ce 0x2b2408983d7051d 0x44e1788cb519da 0x1e8a0dac1b5046d) (w 0x2352115c77d0c62 0x69c0a241138226 0x6060c08144834f 0x5120eccd3303b1)))) (q (q (q (w 0x10ac65942379a66 0x5d60ba814485eb 0x22f21ebc33912ed 0x169c6ad44138556) (w 0x5ee005817a883f 0xfda1a3c181068d 0x169449f43f789ee 0x9ae699826a885f)) (q (w 0x16ba218c6570c2d 0x19340fc443d8cc2 0x110632d899c83f3 0xc121b2c0bd06c9) (w 0x5ea182c2fd028a 0xab413f417b801e 0x1106304844084ff 0x1dfa224c3031569))) (q (q (w 0x542225c7bf0c62 0x11962f6815185da 0x304a236c62f0f81 0xbc419d86410772) (w 0x6aa1dcc5e50ab6 0x25644d680490036 0x7ea00dcad71416 0x2354552872505e6)) (q (w 0x12631781130eb6 0x12400e80bd16d1 0xb7427c8cb50226 0x12400e86490606) (w 0x85c6da40bd8226 0x44c14d875a8357 0x18bc39240bd817a 0x11ce2f685da83f7))))))) (q (q (q (q (q (q (w 0x263c27f4479884e 0x120c23c87368907 0x32d40898049003a 0x34bc17682d700c2) (w 0x29843ad406191aa 0x18bc030821d0226 0x1122030c0bd156a 0x235432482dd05da)) (q (w 0x13c45e740bd852a 0x24e424f80bd1252 0x14bc1dc88c11a4a 0x31445d85e5064e) (w 0x74212806111aa 0x20b465a81130092 0x12646a82f111aa 0x1c840b1808b190d))) (q (q (w 0x543cf878700ea 0x23f41aa805980b2 0x96438f40618242 0x1b3203ac4f5032e) (w 0x2f636586df159a 0x2f403e8a4300e9 0x67c0cb819d02c6 0x2352030c06109ea)) (q (w 0x2da203ac11304aa 0x18463440bd85ee 0x3164da870c80c3 0x8e2089c1b31a21) (w 0xbb459f8cf3152e 0x1841588d111876 0x96646881808243 0x33221dcc19f0301)))) (q (q (q (w 0x92c2a7852d02ce 0x345407488b111ce 0xee44c48caf1956 0x17cc570827f08fa) (w 0x1841588163077e 0xee663484530cba 0xd540cf84f50241 0x48412c80608243)) (q (w 0x197464387868243 0x321c3c242598242 0x9641dc812109ea 0x145c524412198d2) (w 0x54570827f1a2a 0x58c1df819f17c6 0x60412cc0610562 0x1fca090c12118d2))) (q (q (w 0x13f40c0425984b2 0x1e3c643825984b2 0x249400a43b98242 0x34440318c3b0366) (w 0x18415882590772 0x48663481210c9a 0xac42f98cab1311 0x31a40cf825980c2)) (q (w 0x1c843aa82588773 0x184158865d0772 0x65412c43b98242 0x48463483b90e4e) (w 0x7f450386cc84b3 0x3a409081630662 0x18415882590522 0x59403041218302))))) (q (q (q (q (w 0x58c090805882c7 0x184699816306aa 0x1862848cc880b3 0x486328814103f1) (w 0x10ac2938a490bb1 0x58c4ab89c882c7 0x58e2f684f90856 0xbec39284db0241)) (q (w 0x31542cf85ed0c82 0x13e421584f502c6 0x1e0c26d842282c7 0xb7417d82f10e3a) (w 0x1f4421585ed0c82 0x58e27c816309ea 0x5740ac80550305 0x56617984b880ab))) (q (q (w 0x2a8a0b2c14f0f05 0x36244b74181829e 0x1c0c5f9878683fb 0x209c3be42598ede) (w 0x81610287628523 0x1ddc3d2829b101d 0x30e26d80c28563 0x293a198cc9b0fe5)) (q (w 0x11021aac6e1197a 0xb8c1f643b98376 0x2592171c42b1492 0x1402211c5ed0856) (w 0x19042ed826304d2 0x17b4212c42b1492 0x11a423a81348883 0x11262158b96826b)))) (q (q (q (w 0x112409a82690c81 0x17b42158b1f0856 0x1092056c441015a 0x108c27a80ad034a) (w 0x69422040ad8bda 0x1e32212c42309ea 0x11065238783128a 0x1242208a571815)) (q (w 0x84400981d503c2 0x109c09a80a90076 0x147420b846908ea 0xb74178826304d2) (w 0x2924320833f0bb6 0x13d4010842b09f2 0x17b41e28425015a 0x51418188b2815b))) (q (q (w 0xb741cf81450caa 0x10e46b28afa826b 0xb740a2813509be 0x10ac2f6864105e2) (w 0xb8c056842302c6 0x15602a817e815b 0x2b62158c930159 0xa3c09ac267163d)) (q (w 0x2b4125842b08ea 0x2b6056824b08e6 0xe5a0b1c2010429 0x4a0bfc1930336) (w 0x80615584131092 0x1dca171c9110851 0x18b43e4439781fa 0x193c09244238f02)))))) (q (q (q (q (q (w 0x8c02c801c824b 0xdb462e85628047 0x109e259838c884b 0x179417a852711a9) (w 0x3a4653442b808e 0x2a945008bcf09be 0x1c541c682b9088e 0x12fc21c8427168e)) (q (w 0xd0c3c184f70f0e 0x193c324842b0f16 0x17943c080ad0046 0x1a8c3be4427808e) (w 0x34943c385631a66 0xae423e84b30962 0x235429384d5071a 0x10ae02385e505ea))) (q (q (w 0x2f54156812509bd 0x179405680230f0e 0x4962158439008e 0x9fc14a801b09bd) (w 0x170c09285d502ce 0x1dfc3c080ad0046 0x179417a88d50a4e 0x19f200dc427008e)) (q (w 0x18cc00d412584c6 0xdfc2c584248037 0xfb4524836d0092 0x11c00d892914b2) (w 0xed20b3cb1d0037 0xee426f427f83c2 0x14d432881f3147e 0xc0217ac1670aa6)))) (q (q (q (w 0x192426f840f0536 0x5441d81670a6a 0xb7428e857705ea 0x17b45248641067e) (w 0x59c2a9864f0ca2 0x17b432082f715f6 0x149c524833e85eb 0x162c45082f5145e)) (q (w 0xc06125870c85eb 0xdf21b6c4f71391 0x30242f6863f05ba 0x10840fa8217045e) (w 0x542c58bc50a56 0x13a42728b491456 0x1e321b6c36d09ee 0x1f6a1bec78f0b2a))) (q (q (w 0x13b434a437f89ee 0x142c287813101d2 0xe1431a8110876b 0x1c9a088c5370a3a) (w 0x1c7444785990d1e 0x13dc28684ed0e36 0x10741e587da870b 0x50426784d11486)) (q (w 0x10862cf87248773 0x19541dc871d070a 0x135427b804703a2 0x6a4389438589da) (w 0x195430589070d4a 0x1c940fd888f0b3e 0x13d427b871b0e3a 0x4c20fdc14509da))))) (q (q (q (q (w 0x5040c3813181d2 0x15441a18110884b 0xdb41b289070e46 0x1c740fd888f053a) (w 0x13dc1c284250e36 0x13a427284ed09ea 0x514285850f0a1a 0x109438f4111876a)) (q (w 0x143c27684f50222 0x254c15d41118a16 0x53c48d871483f7 0x1b6a14ec13b0282) (w 0x3c00887ad13c2 0x6a436943438016 0x181c30589950dca 0x143c21241a98dbe))) (q (q (w 0x4c450343658a16 0x444366850b0a1e 0xd9427684f70e3a 0x195446c836c8223) (w 0x133c5f1845b002a 0x135427b83450d2a 0x53c31984f50046 0x53c38a413189da)) (q (w 0x214438943658282 0x19fc3b143b58e2a 0xed456e87830daa 0x96c13385db082e) (w 0x13b427a802309aa 0x5141c243b589ee 0x13d401183b5084b 0x223c5d98424876b)))) (q (q (q (w 0x13d401183b5007e 0x1e5c44743b58222 0x13b438d888e884f 0x223a220c94d0857) (w 0x109c22084478f02 0x5140984441828a 0x4c45a687828263 0xe0c01f837706ca)) (q (w 0x13dc14a83b50882 0x2d32098c11109da 0x1e0c2238141007e 0x44427684f70e2a) (w 0x360c1e5865486ef 0x13d44f081a910b6 0x53c319814509aa 0x17020d4c111007e))) (q (q (w 0x6a438e802f135e 0x51428684ed09ee 0x6a61bb81110706 0x53c5e280890f81) (w 0x1aea044c7ad064e 0x159c2cc867d15b6 0x443d68089175e 0x13dc447800b001e)) (q (w 0x142c27484e509aa 0xed65d987c88113 0x13d40118adb111e 0xdb41d4888e8797) (w 0x5140d480890796 0xddc09884f50046 0x109c01f84348113 0xddc0a780890f32))))))))) (q (q (q (q (q (q (q (q (w 0x5201fc11109ee 0x26442d387c11736 0x34c0e886bb15b6 0x1ec43d6815705e2) (w 0x223c193800f0022 0x13b427a84f70076 0x3e088803f028a 0x10ac0a084f70685)) (q (w 0xe12007c00f111e 0xb5c13380970bb6 0x9344a9801d0266 0x4c178841301be) (w 0x514285850f09ea 0x3c01e832f007e 0x45402b40898222 0xaec12f824704b6))) (q (q (w 0x13d4044800d05e2 0xfc28784e909da 0x444007803d065e 0x107442e400f83ce) (w 0x13d402c801d0072 0xbdc188829d008e 0x10e201ec4ed0a1e 0x54420b8039136a)) (q (w 0x7414e803d0bb6 0x99c12d84ed001e 0x13d428782f70622 0x2534377403980b2) (w 0x61c0788d490df2 0x2e6a01ec023028a 0xbc5f280151366 0x13d40078d3905e2)))) (q (q (q (w 0x17b4347888e807f 0x13dc2c58c490762 0xfc02bc5690a1a 0x3734086403f85e2) (w 0x28c0d98015016e 0xa4c0ea81df00e6 0x7ec16a88ad09fe 0x15c01f82471a32)) (q (w 0x143427484ed09ee 0xfe17880390a1e 0x5141cf828104a1 0x246c5704057847a) (w 0x4ec68c80570113 0x1c7202bc1d1030e 0x34e402b40a38842 0x2b6c0624057803a))) (q (q (w 0x1f3c4ed87e4818b 0x226c1b680c50e3e 0x34640fd8ac90276 0x13d427b8057048e) (w 0xe40a2850b09aa 0xfc17884ed001e 0xfc2f68184807f 0x1a5201fc4f505e2)) (q (w 0xd9401e40579a72 0x176c21480d7052a 0x13d402b85ed0496 0xe400784e509da) (w 0xe4212400f807e 0x3c27a803f0046 0x13d44da8022801f 0x210c69c403986ca))))) (q (q (q (q (w 0x61c01e82c901d2 0x1be437786f705c2 0xd9427a80390872 0x28ac68a876a8073) (w 0xbc3ed8b1712d2 0xf60078a4909ee 0x28ac4b48d150ee9 0x34543bb403f9012)) (q (w 0x162c40689c912d2 0xf42cf8599007e 0x13d40118a4904ce 0x358400a86410bbe) (w 0xf6007864309ee 0x167c2cc82e50f19 0x190c27b803d0f06 0x7440f2403d801e))) (q (q (w 0xf627a8023007a 0x51427a83330045 0x12c2b58588807f 0x134c1d380fb01ee) (w 0xee434a83450596 0x107438e8739008e 0x2c5c515404b8fb6 0x8c27b804a818b)) (q (w 0x2fea025c36509ea 0x1dd40e18c6b0206 0x2c5c29682c7122e 0x37e16e8145018a) (w 0x1dda086c1c303ad 0x2724406810d122e 0x167c2cc801501be 0x3c27b804b0b4e)))) (q (q (q (w 0xb7401c836509ea 0x1e3a025c03f007a 0x167c2cc878d162e 0x13dc01f804b0f06) (w 0x104c1e1403f801e 0x101c4c1863704d2 0x75428d876509a6 0x8fc0bf89170dae)) (q (w 0x107406380bb13c2 0x1e5c3cc877d0f4e 0x11c01e82dd007e 0x13d4011800f09ee) (w 0xbd201ec03906ca 0x242a01fc96304c6 0x98c1518da90a4e 0x3c01f84f50bda))) (q (q (w 0xfe01e8039028a 0xfc4e485270545 0x370201fc03d09ee 0x98c2148da90826) (w 0x51427a85ed022e 0xf41eb88d50072 0xfe27b803f179a 0x12e03b808b0815)) (q (w 0x2da205dc4070279 0xfe01e800f007e 0x1daa063c4110279 0x34540c380fd06f2) (w 0x98c06381fd002a 0xcfc32083c50a5e 0x162c2c88a490bda 0x13d4011800f09ee)))))) (q (q (q (q (q (w 0xfc01e803906ca 0x2f201cc00f12c6 0x1c5201ec039001e 0x13d401186f7159a) (w 0x31e0f38038807f 0x37e48b895512d1 0x1ca201fc0c7007d 0xd9400780df13c6)) (q (w 0x16469c8023007a 0xfc06384f50072 0xf44f18712807b 0x1640638d39007e) (w 0x178201cc4f50072 0x138c21d84371496 0x198c33586ab0d66 0x134c52383890722))) (q (q (w 0x1c340a7841d0302 0x3dc37f86f10df6 0x13f441380fb01e2 0x11c01c815f09ee) (w 0xf627a802303a2 0x36201fc47d0a75 0x324c01e40c780b2 0x324a01ec00f0072)) (q (w 0x2d5206cc039001e 0x1e4206fc039001e 0x37c63285a901b2 0x13d401e8d490046) (w 0x31fc03780ba807b 0xf40c9800f0306 0x19046ac85f70072 0x3c17d86cf01c2)))) (q (q (q (w 0xe601c803d0326 0xf601c800f1565 0x17142ac82070b81 0x1be2fb899b0676) (w 0x2924178864105aa 0x35842c580150a5a 0x3143ab87ad0072 0x258c27b800f005e)) (q (w 0x1f0403740bb801e 0x2c5c32082d50a5a 0x1d5c0628a4905e2 0x167c01c800f09ee) (w 0x1be05d85a7002a 0x1ddc1ff82f31501 0x2f343f3806303be 0x16642d3801500de))) (q (q (w 0x3c27a84f70176 0xf417f81e50072 0x34e44d9403d89ea 0x16452481e71a32) (w 0x13d401c800f007a 0x1be1788038807b 0x2da205dc0fd0ef5 0x3e007803d00de)) (q (w 0xa9438980590e2d 0x3444011403d853e 0xacc294406f83a2 0x219c056885681b3) (w 0xf601e86ee81bf 0x43661f83b7139d 0x226a088c1251251 0x184a08bc257019a))))) (q (q (q (q (w 0x135413d412589de 0x2fe1b780be8263 0x1be209ec48508c5 0x169429e415f897e) (w 0x2cb45e2417f8376 0x2b402341818b16 0x64e1598d928307 0x13dc3ce84870a49)) (q (w 0x1be423f85570f4a 0x1e842fe87a901b2 0x16436b80590c0e 0x541368a4081b3) (w 0x36404a84f7068e 0x1e840e3835b17fa 0x17f445b86070f52 0x36602c88870f36))) (q (q (w 0x1e7400a820102bd 0x1e5c0a284f7068e 0x1643cd80d900b2 0x57e5ea8a4881b3) (w 0x13dc1a341a9851a 0x26c0f741e580b2 0xcd41bd85ee83cf 0x121422f41ef800e)) (q (w 0x1640a28a6483f7 0x1b2c25f86e083fb 0x1ec71c423f8dbe 0x87c6908059028a) (w 0x1d40234251802a 0x514128823e80eb 0x1ac2128c02100b2 0x71c2048251157e)))) (q (q (q (w 0x2406c81470382 0x33da128c4f7000e 0x31a128c2510062 0x84a12fc1b900ea) (w 0x2e4c678426d8476 0xa4e00383a30a5a 0x1ec6b880e91c71 0x215c690823f043e)) (q (w 0x51400a80210526 0x1c00480d900b2 0x2a3a128c25109ee 0x514587829d848e) (w 0x704109821700b2 0x2406c82510136 0x3a40304251800e 0x15e41f083e3028e))) (q (q (w 0x31b41d18059028a 0x2ff427b81e70042 0x18612881c706b6 0x90c2bf85b30829) (w 0xa8e27b83d506f6 0xaee02c82350b7d 0x1c2c3f38a351019 0x51415d86550b36)) (q (w 0x31b4023801500b2 0xf842ba82ff0042 0x51c01580610546 0x2ff423f84f703ce) (w 0xe8c12881c706b6 0x34442ab897080c3 0x5140e3847f00c2 0x1c00480d900b2))))))) (q (q (q (q (q (q (w 0x8fa030c25103ce 0x51e00a86b11046 0x51a151c2ad19e1 0xa8c02c8145052a) (w 0x51e0108cf719e6 0x36042de82e307c1 0x30046b685770af2 0x95401a8db3046a)) (q (w 0x2c02c802d19e2 0x2427b825103ce 0x200c51a87068547 0x51402381cb0fc6) (w 0xaee42b8c6d00b2 0x23dc1fe857506a1 0x8d46d985650ac2 0xaec01682550546))) (q (q (w 0x540108061028e 0x16427b825103ce 0xb6003800901b2 0x30041fe857906a1) (w 0x18629785650ac2 0x55c0b48171016d 0x15d44d18ced0b76 0x1c02c83e10af2)) (q (w 0xd601a80950012 0xf8c20185090661 0x31b42978061006a 0x13dc01082951b66) (w 0x1640a28cf104aa 0x254003800901b2 0x7f2004c015005a 0xd6004804710ae)))) (q (q (q (w 0xd041d584d707f1 0x1c0c09185090a0a 0x1bec38684f718da 0xefc38087050e0e) (w 0xb40528059028a 0x72c40140618b56 0x1f8a0a3cd51016f 0x1640a281470396)) (q (w 0x51e030804710ae 0x51c3f584bf0fed 0x51401a806109ee 0x2442b801500b2) (w 0x11fa004c4f70042 0xd601680090582 0x15e41238c010519 0xe8c01a83e10526))) (q (q (w 0x25400481c706b6 0x7bc2b34009805a 0x11fc42b825e806b 0x704049884b006a) (w 0x2601680950012 0xb600482ad0539 0xab414682610351 0x840e081930382)) (q (w 0x1861258a8e806b 0x13dc01a826102bd 0xd627c82ad151e 0xa9421c88490041) (w 0x18204ac167052a 0x1d4023858b03e2 0x51e0038b9080c3 0x28ba0afc6330f0d))))) (q (q (q (q (w 0x22842a8855308fe 0x8a030c16700c2 0x2b404a815f0986 0x59c57d806109ee) (w 0x193c02c8145008e 0x18427c800880c3 0x3444d54009806a 0x26dc6d9806181aa)) (q (w 0x99c033409584aa 0x1c3a033c00d015a 0x193c3f587f7097e 0x271c500803c81ab) (w 0x2bf40a285e501aa 0x3fc16e801503ca 0x26ac5228ae901d2 0x2402c8d8100ce))) (q (q (w 0xc9c12a804909ee 0x18400680ad012a 0x89c55883f6807b 0x25401e868d03c6) (w 0x2412a80ad0092 0x98c34f403d808e 0x12414783490bda 0x24569804704ae)) (q (w 0x194441e4061807a 0x154c01e8a2f0c9e 0x59c2bf858b1142 0x1242938a2f0a3a) (w 0x240308ad304ae 0x7c41474061807a 0x18412b80490aea 0xd2401e800915a6)))) (q (q (q (w 0x2abc21c4061808e 0x2bec0b384f70042 0x228400a8059007a 0xf41c5857b0b16) (w 0x19e03080750736 0x8406ac4bf0871 0x8c27b815f0c9e 0x10c20b8c047015a)) (q (w 0x92c2a9828f052a 0x7842bf858b1142 0x57c011848502e2 0x149c51784f7015a) (w 0x1d40b3839b00ce 0x1640a28061008e 0x852030c03d0c9e 0x2640f0838b150e))) (q (q (w 0x19e2a9864f0ca2 0x19c56980ff01a9 0x59c03080090c9e 0x5c402380ad0046) (w 0xf403a84f702be 0x1d72033c059028a 0x34423940d58736 0x210406a8ad3176e)) (q (w 0x5c403388a10b16 0x1840048145145e 0x16401e8075008e 0x2603a8047097a) (w 0xf60a286590725 0x1532030cbf70d99 0x40c04640678706 0x182c056801c80eb)))))) (q (q (q (q (q (w 0x236302801f04e2 0x35630280ad003d 0x2c320afc3bf03b1 0x31c4392416784ba) (w 0x64e0ee88da82e3 0x33b20d4c24b1b65 0x3bc6b841c185e6 0x78e1ad86ba8397)) (q (w 0x1d7c6c3839d0dd5 0x263c0a0872883cb 0x11c62f41e583ca 0x7c0c841e7803e) (w 0x1d7c0f3880c8323 0x67c0e586ea83cf 0x20443fa82ed1bb6 0x1de40f38657034e))) (q (q (w 0x20340f2870d00b2 0xbac67741e78ebe 0x1643bc8a1b0e52 0x1de20f7c70d0466) (w 0x1bac38680590396 0x1d7c0f281e703de 0x69c01c87f483cb 0x79401c41e783ca)) (q (w 0x79600f89e48073 0xe43fa81e700b9 0x11c0f381e50fb6 0x365440440398ebe) (w 0x1e9c152844e80bb 0x51403641e58072 0x514042875e83cf 0x24cc50a40858072)))) (q (q (q (w 0x86c5c4866f0d42 0x1720f7cc510432 0x317c406840303ea 0xe40a2801f0ebe) (w 0x17410b8c5080bb 0x135c26c81ef0fb6 0x1d7c3fd87c70e86 0x17601c81450f4e)) (q (w 0x1d7c0f7c5a703cd 0x11f40ec41fd8072 0x13f469f85051022 0x7c3af8c5f101a) (w 0x1740fe8039028a 0x204202ec0470e1a 0x1e9c00f89d904e6 0x7c20180b70072))) (q (q (w 0x11c01c81450ebe 0x5143af801f00a6 0x2042029c0470072 0x14c23e84950a76) (w 0x14e02e87790e1a 0x1a6202ec03903cd 0x141428484d707ce 0x1f6a05bc98b1266)) (q (w 0x11c3af805303de 0x44c22840538072 0x1d7c14a82990ef2 0x6c41180390f4e) (w 0x1fc04281e51022 0xe43d3870d028a 0x6e02986eb0ebe 0xe43d3800902b5))))) (q (q (q (q (w 0x6c3ed80850ebe 0xfec135401b8e1a 0x200c5c388111c12 0x1f242d085a51012) (w 0x1e9c38681450ebe 0x203402986eb0072 0x1de200dc7db0036 0x6c02e80091742)) (q (w 0x1bac38681450fb6 0x1d7c01c87a700a6 0x208c08d80a68037 0x1fc1f5821f0d82) (w 0xe43d381450ebe 0x1c34029801b0dd6 0x11c0fe837e8037 0x6e00d87f50073))) (q (q (w 0x6e00d80390041 0xe602381a700d9 0x306a029c4950d81 0x1760ef8c230616) (w 0x1fe018802b1089 0x1aec5db80cd15d1 0x21600d807f0f92 0x43453d82070485)) (q (w 0x277c31040a78b1a 0x61a089c1df1802 0x2984386411b86c2 0x70c08d877882b7) (w 0x7d464e82c7139a 0x1214060411b8036 0xefc0ec88110183 0x2bac13241a788fa)))) (q (q (q (w 0x14240d382c703cb 0x3c3fa811b07c6 0x17dc323411b85ba 0x69e1fe893d168e) (w 0x34540f3c2cf0ef1 0x200c0f88261066a 0xb1c2d18c4904ca 0x1f242db81a70fb6)) (q (w 0x6c11787a7042e 0x259c2fb8cfa834f 0x168c2c58c491006 0x7be3e487db058e) (w 0x20440fec3750ef1 0x99c2f982611a2a 0x6c58b8647139a 0x98414681fc8433))) (q (q (w 0x20441038c4903e2 0x259c63783f1139a 0x1e9c3e48219168e 0x7be00d81ef045e) (w 0x14b44e6887303cd 0x7bc2da858b0b22 0x8bc3d388df034e 0xb2c16e811b042e)) (q (w 0x1b408dc2bd0036 0x22e415a815a80db 0x51402c87790036 0x1b6023806d06e6) (w 0x1c343bc80450401 0x3c407e80f7000a 0x1fa40c3818901f6 0x1f1c3a187db09f2)))))))) (q (q (q (q (q (q (w 0x28b400d81f30f92 0x11c007801f0fea 0x8ec052806d101a 0x304292401f80da) (w 0x204401c85990fb6 0x203417b86410be6 0x7c17e8bf500da 0x20343fa81310036)) (q (w 0x7c17e8bf500da 0x64200fc00f0036 0x1b440688030b2e 0x84c02c81c3028a) (w 0x62450580770ef2 0x1fd200fc01f0036 0x1e4201cc00f0072 0x5040a7872905de))) (q (q (w 0x24ac12686ba814b 0x1f2467382d7139a 0xe4052801b11ea 0x3060a787910276) (w 0x30416380a51735 0xe400d814f0f22 0xaac5de40a58276 0x3c407e870d0ef2)) (q (w 0x1522060c01b01d2 0x2e6c16c852d040e 0xb1c0f1854e8263 0x2e6c103824d0a5a) (w 0xbbc16c82d71776 0x5040a787290f22 0x29409d80390036 0x1e441778b9a814b)))) (q (q (q (w 0x27340a0814f0e52 0xe400d813b014a 0x44c1548778814b 0x106404285b5044e) (w 0x13dc3fa838b03be 0x1e9c10b85a30fb6 0x200c2cb880d045e 0x14ac01c89cd0036)) (q (w 0x1b40ea83f0810b 0x203405280850f22 0x1b601c88030b2e 0x21610883dd0b01) (w 0x7540ef811b0f21 0x20343ed806d010a 0x14ac4e685970b46 0x1944326801b1006))) (q (q (w 0x1e42036c0a50072 0x6c0ea81df003e 0x7e27c87e9014a 0x6c00f8acb0421) (w 0x70c42e401f814a 0x1fa400f852d0a46 0x1b4052801b09f2 0x3060608186803f)) (q (w 0x2d140fc4113814a 0xb1c05286510237 0x7c3ed8599101a 0x44c3f4401f8072) (w 0x1b400f87f509ea 0x1bac05289e0803f 0x6e00f801b0462 0x1f6c27c80c10fd1))))) (q (q (q (q (w 0x1b4052801b003f 0x20342cc801e8037 0xe4052806d0036 0x7e02d89328037) (w 0x45201cc1e503e9 0x3463c81c309f2 0x714049405b9256 0x24e2da840e80db)) (q (w 0x77c1238c011a29 0x29455b877c814b 0x226c46d807701d2 0x122c0e940c180b2) (w 0x1ea44e0879b0df2 0x34407f82ad04ce 0x3040f08209110e 0x3a402c81c30f2e))) (q (q (w 0x1ea2060cd151136 0x22dc2a882ad12e6 0x2ff42a686f90f36 0x30401981031822) (w 0x51444d8d15052a 0x6a060c1c300b2 0x1643cd80f10b52 0x122c22e87a88227)) (q (w 0x1e6c0e1811308fa 0x924060411380b2 0x9fa0adc0590e96 0x984009825d1892) (w 0x3040e1879702b6 0x1d2c08986f900ea 0x92c060407580b2 0x70c27385ce8227)))) (q (q (q (w 0x173a0adc8db00ee 0x56c0f08249055e 0x1d406081c300b2 0x1d602c874b0226) (w 0x70c3be8d750b9d 0x30612380590e96 0x1ea437c848b0245 0x82415682ab0f36)) (q (w 0x44e02c879703ba 0x34540898d750ef9 0xc5419e80c11136 0x70c00d80750a5a) (w 0xe02060c0590e96 0x14b41cc88db0132 0x1d2c0e180c100ea 0x2c8c37c411380b2))) (q (q (w 0x56e08480ff0f36 0xe643cb81130026 0x236c03b80750a5a 0x19ec02c874b0182) (w 0x226a060c0590e96 0x264443825702b6 0x30402c874b0136 0xaac056806a8227)) (q (w 0x1e6a04ec02b013a 0x8ac056815b9556 0x301c0a2809d133e 0x70c060811300ea) (w 0x27602c87a90e96 0x2720c8c24b1a29 0x3043a581910512 0xa9c3d2409d80b2)))))) (q (q (w 0x1d460387a30dae 0x1640898799013a 0x1d2c0e1826d013b 0x1c1fa411380b2) (w 0x51402941a7801a 0x14744ee405380b2 0x14c3ce84f517f6 0x1c0d38c070f32)) (q (w 0x1240ea86d70f46 0x1be414487a900ea 0x92c44d81910556 0x70c04e88db0226) (w 0x14e02c874b0182 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1582191371073917348503010435743750),(4,13893034107),(7,225),(10,1425454),(13,1982578),(14,14362787926),(15,16617317561419301641822431885672923142),(16,15033811097),(17,14362820694),(18,1121528812863611072),(19,126456051982451),(20,119309226336310),(22,963884132261617799),(23,16107970638),(26,136903090692231),(28,132506923270320),(30,1053913238821748833),(31,16711606361),(35,1982587),(36,15704932475),(37,96768432398351),(39,2596420806301637351269552212951054),(40,75264635291042613279785112),(41,69822218239670579229999118),(42,66497856892333821558685842),(43,963872587053760664),(44,1581239),(45,8523328103945447071883),(46,8855495625550784323759),(47,1058470169058599051),(48,47153420203777850956439580),(49,1080966727188471920),(51,1040442028130091145),(52,56523849684382739939655705),(53,117657945956491),(54,8671010148973494280327),(55,8929188003163032305783),(58,1058472918306521134),(63,1058448728514551943),(66,8670987641970541060266),(68,136903694704794),(70,974903),(73,72846525437937515333279914),(74,1094498968627798199),(75,121510397894811),(78,69822218239672778253254670),(79,824229107063062575),(80,117659959230615),(81,1053955572972249116),(82,1058472918575931567),(83,75264524660127113913163943),(84,65288783350142316842197135),(86,1990871),(89,66800826086393288456257672),(91,123315156417588339818381337),(92,102266259505174),(93,1116992771199787031),(94,16309256385),(95,136128400686889749762659555718424179056646),(96,1089998115698114606),(97,316949525984341296757613019165),(98,1085493968799121519),(99,100613502189678),(100,133602944950422),(103,963868736749756550),(105,133605831131323),(106,14429380663),(107,116010826260627),(108,7896138809285666750528),(109,16711622785),(111,16644882551),(113,119304729845782),(114,101167352135706),(128,968380582781444234),(130,941312802441256974),(134,1121528813870227632),(136,136905506914520),(137,72544072396877705236561934),(139,8966158051953823932563),(141,72846451150996235210055706),(144,499952891126734877),(145,63227824889926),(146,133604958503069),(148,74962034901242087692312619),(149,101713416036412),(150,864776896872423488),(151,13892960409),(152,599233105234904243143284482202),(154,1802425),(158,4464643543925894299670),(161,72846488535422377852641425),(162,1572993),(163,8634008573885799587975),(165,14351864157160289263626),(168,9003105600340409934002),(170,7600900817820719300686),(172,8965991420966634496134),(173,64684615475634795948392512),(175,136905372664015),(176,136901748514966),(177,7637825841062141542546),(178,113262180548635),(179,990890334849548428),(182,941312800562167878),(184,8633778846318566457403),(185,531486884946960409),(186,1085490669324083278),(188,136355683680375),(189,126456924618863),(190,1117021364273741935),(191,4353895526037841174575),(192,1085496717980967118),(193,1761403),(194,9003105604190109925563),(198,8965959893568273334406),(200,1094501715393568943),(201,8523238035801190285451),(209,1053965465556934752),(211,113809655259275),(212,1094498968627765394),(213,96218407903247),(214,1121529913986039992),(216,1819509227992186914),(218,8965964399369407094918),(219,102260353384506),(220,131957100691567),(222,9150512885652569923662),(223,8634112177563386011744),(224,1094477526070542493),(229,30239724085265),(230,63227824889911),(232,16241320023),(235,12685074598),(236,136905372663886),(248,1933497),(250,132506923434160),(251,132503702020270),(252,4501505506876257329178),(253,4464643543925894299718),(256,873798944769122442),(257,134705946517679),(258,9150449853955188408377),(260,64986920965243517535568010),(270,128653062004760),(273,869298093987963033),(275,102816619511958),(276,132506923532405),(283,16712081537),(287,67707741789509098260054032),(290,7969822200590991827094),(297,842274297670353043),(300,1008908583327432800),(314,8892393607952049078448),(315,8855446079355061403737),(316,549505682375368769),(317,62128917282833),(318,7181320203),(319,8855495606857878519947),(323,1053909390396850243),(324,1121529914053157047),(328,105565599039510),(331,136904701403248),(344,9150666030035837517881),(351,819750799357165590),(353,1085496717980688559),(354,136905305702588),(365,8855491124145817600118),(383,136355683942519),(384,824257148300967960),(386,4362567728),(390,36574359997414816983998489),(394,1040455772025577647),(406,1008901984848412816),(415,16309305522),(419,1008911881928704047),(421,102264782127126),(422,12027736550504451858438),(423,8855274888140710928435),(425,136905372786883),(426,554659402592731777023131377738),(427,66524816048183),(428,1040455773166624934),(430,1040455773166362759),(431,1008923976020402319),(433,16443170982),(434,12483526683),(437,19608141396691618147406492293270683654),(440,117269494288329120636485649),(446,1080992565912526906),(448,8523413688830437548166),(453,1058470171138973835),(454,16711876761),(458,1085473625686270105),(459,1035927976699158551),(463,1116998272919207993),(464,128656552321162),(468,15571148995),(470,1121528813870317752),(471,1121529362283692178),(473,9150512907648506642489),(474,1597554),(477,133605092679833),(478,130302598029450),(480,12685099030),(484,517967289300508701),(487,1117015862554927120),(493,129205167054862),(502,16711909592),(503,106114550341785),(507,932340790511943814),(511,120958897053866),(514,824242854582894678),(518,96768768532615),(519,1035927981665935530),(524,1062978719843836079),(527,43435675926575),(529,133053994713211),(532,117661972979858),(534,133055269986450),(535,463901001343385614),(537,71031550081329409496195128),(542,36876591438807675395645496),(549,128655343706179),(555,133603616317610),(556,9150422813660022513722),(558,136903694672038),(560,963873137011114136),(562,1094492370148745394),(565,1121525514328563887),(566,15705071739),(576,1040445325121503367),(589,1121515618388508818),(593,977399330331181209),(597,8560329705974532038743),(602,103366643761299),(605,117659959230478),(606,133606435250359),(607,576525629999734809),(613,9187537018878495834265),(622,63228093284426),(629,53332220059677),(639,10470252679),(641,8633923006042299809963),(657,8523413689380864647334),(661,16242229475),(662,16242262243),(663,15705358563),(664,837748699420811286),(665,14942159963120948363279),(669,16711876791),(682,6604483882421463040082),(687,1121530463808970968),(707,8634116660276856488111),(724,63227824889878),(728,8855491099955487432747),(765,1008889885857636407),(776,576527829022908442),(778,4464643554371925901368),(787,116009685147786),(817,14351864145614343323654),(818,36876480744838482845556778),(822,15089733908562725388294),(828,5838954521),(829,127005875363990),(830,136905506881720),(837,3350845),(838,124804368777350),(840,3187015),(841,927845439637143580),(842,12483526678),(852,1117024663345487984),(854,102266795638811),(855,80273610948675),(856,133056343752823),(858,1089988768037789724),(860,1035908187906162790),(862,106115422830746),(863,1121529913986072764),(866,1080944184179867760),(867,702641815480746012),(868,1116972981198831736),(872,1094477526137757862),(881,1117025762320244814),(918,136905506832571),(921,8670987631525918793884),(923,1053922586415644778),(932,133603280773274),(939,16175038669),(940,6973711533054597242934),(1034,846779546028187787),(1035,508960089509019718),(1042,35667370426252419142180911),(1043,483350),(1044,136351925075990),(1047,1171478),(1049,1040428282691068039),(1050,7158178969948368552070),(1051,544971292731129894),(1058,1058448728514674830),(1060,828762948495417479),(1061,1085463728604979342),(1062,9150593986187239162008),(1063,1080949679992873053),(1064,5838954551),(1065,1022435325195247754),(1066,873801142584434822),(1067,136354878636151),(1069,483342),(1071,136351656632407),(1072,136353804632183),(1073,66526963687497),(1074,136354878374007),(1075,136355684073591),(1077,1062978716488294539),(1079,3691192334),(1081,1044962122311065775),(1082,1121523864993988761),(1084,132506923581642),(1087,102816283861146),(1088,963850593868234838),(1091,864771402066083904),(1092,1008886590141939808),(1093,837749804301860922),(1094,1089997567486255182),(1096,1040432131049119914),(1098,963875885588340800),(1099,819735405792378934),(1101,1040432131183337622),(1102,9150593984536427307062),(1105,1121496924475826326),(1107,14315123807345938333762),(1108,1117010367815278650),(1109,106115422896282),(1110,103366643826827),(1114,1117015865104982112),(1116,1085473625686343855),(1119,549502382632525850),(1120,136905507012824),(1126,1117015865105063990),(1127,134703866249410),(1129,1035945575462789254),(1133,1040432130981970062),(1136,842269348726947979),(1139,15503745190),(1141,1116992771199787037),(1142,927821796849270862),(1144,123155772080155),(1145,1117019166458519654),(1150,136355549806721),(1151,103366643867818),(1153,8634085150470546735193),(1158,1053965469784858720),(1160,1080987070167130256),(1163,517946946456313882),(1164,7896044216647773003834),(1165,12550873242),(1168,64877025058838),(1174,806209208243904534),(1176,752166012715458582),(1177,123314123386405014953541657),(1180,1121515618656944322),(1181,7896048723000072126550),(1182,1085484072456282306),(1185,72846488503903778604712080),(1186,58830449401898),(1189,96216797241383),(1191,136904768413846),(1192,1058448728581857422),(1195,134156593750236),(1197,36876591447815424003498039),(1198,12685074582),(1199,545000429789265945),(1200,4353949547791953354774),(1201,1933532),(1206,134155184119995),(1210,128656685785135),(1212,133055268978755),(1213,1085494518957596873),(1221,70375254384717),(1223,12953297049),(1224,70376663900239),(1225,684627416971264024),(1228,119311374639259),(1231,1094477526070509718),(1233,1094477526070542490),(1234,123157785346070),(1237,1094477526070411414),(1238,47832514355250),(1241,1269782),(1242,5838684185),(1245,117655663566870),(1246,576527829895405623),(1247,9150593984536695742522),(1252,131956832059503),(1253,1040432681274704047),(1255,1121528813870252208),(1257,6174621755),(1263,16443203754),(1264,5301813265),(1268,1053968771004096598),(1270,16309305554),(1271,932341341542989959),(1272,67075712827451),(1273,1035951073422860384),(1274,132504104591520),(1275,531487983854608409),(1277,680108420825276486),(1278,58639802121816484214218808),(1279,12953518240),(1280,237590),(1285,5838921754),(1286,1053968769125048378),(1287,1121515617918664857),(1294,8596714223584733315142),(1295,73449401725068868234485894),(1296,1058442681200550027),(1297,121504625598552),(1299,16309305531),(1301,128658297176175),(1306,63227824889881),(1308,1121530462130856089),(1312,8633913992245169733770),(1313,237582),(1315,6174687291),(1316,1802419),(1318,136905506881719),(1321,1040455772629491847),(1322,9150666051479267770566),(1326,9150666047630171045977),(1327,116006597615641),(1328,3691200537),(1329,1085494518957662409),(1331,136905506832567),(1336,1053965470590263392),(1341,1121528814205984976),(1345,968376736571383955),(1346,70376462573671),(1352,807172572689278726433099333704),(1354,53332220182593),(1359,16712007863),(1362,5838921757),(1363,133605831123122),(1364,16376365243),(1366,544988885588344857),(1368,1094477526070583435),(1369,16711909563),(1372,1035941176476033082),(1373,15772385485),(1378,576527830231138359),(1380,1053945679448522926),(1381,1171482),(1383,70375254392861),(1385,837749804301860987),(1388,131955220668523),(1389,70376462598231),(1392,16711876792),(1395,9187527987483609186358),(1398,16711909564),(1399,1085473625686147217),(1400,1237018),(1401,62128917250127),(1402,7158183480145401471146),(1403,968376736504135827),(1408,123160135016604),(1411,1080977169931051089),(1413,950324398467506198),(1419,16175161564),(1427,10402586679),(1428,1085496717376848066),(1432,1053968769527701568),(1433,1085463728873414795),(1434,102816619405466),(1435,1117015867454570701),(1438,136905372786904),(1439,102816686727318),(1440,1094477525197996179),(1441,100617260572822),(1442,16175161437),(1443,121509458231453),(1444,126457662529583),(1445,12550750362),(1447,136905506881689),(1450,16711909533),(1451,4353949547791953354777),(1453,136349911810070),(1454,16712007896),(1457,544998783340699670),(1459,16712040641),(1461,16309387452),(1462,63228093325386),(1464,9187564037178396377293),(1465,16711688352),(1466,576514084456497177),(1468,71031845175179849388621963),(1469,6457126115808912089148),(1470,5301985306),(1476,14905419607257471377442),(1479,119311374639250),(1482,113811668074550),(1484,1049465170840576134),(1485,1058449279075868826),(1487,72846451542859436610936974),(1490,72846377854976078946623630),(1491,262466865186225991416331493382),(1494,752164363649351735),(1496,36876296263881447094837295),(1502,1040432681274695830),(1503,752166012648308758),(1504,8523413684433464967302),(1505,8634085135073625366571),(1508,8670987639222433071242),(1510,131957100494959),(1511,1099001468609331356),(1513,8597191663976556691608),(1514,75264635291046463315312792),(1518,8855364996965891506230),(1521,113259361722383),(1522,5301985302),(1523,43434400669721),(1524,549505682912428097),(1529,3959873561),(1531,576514084792033297),(1536,12550873258),(1537,121510397894802),(1539,1053955575388168256),(1542,819740900598718518),(1543,132506923630768),(1544,968374537145409671),(1548,9003092075247473909931),(1549,1080970025991790752),(1551,8670987641421523443850),(1552,106115422830752),(1553,1058470170803527855),(1555,134156526633148),(1558,15839232179),(1564,16443203723),(1565,106115422945456),(1568,96768768688143),(1572,134156593750204),(1575,16712007900),(1577,7600707137191037755434),(1578,1053965471932342368),(1580,62128917282895),(1582,136905507037415),(1590,1117015867252736089),(1592,53331817357341),(1596,96768768655499),(1600,1121520015226929305),(1602,66526963761232),(1607,927841582420713487),(1608,864791189852258333),(1609,16309256349),(1611,1008925627905581208),(1612,8892393607397393309752),(1614,1053944579198673062),(1616,136901480038550),(1617,96768768458791),(1624,1117024664487215270),(1626,16242262139),(1629,1121530463808970936),(1631,549502382296875034),(1640,8892272009660383592600),(1641,62871780364736984255660168),(1643,1085496717578084539),(1646,9150666051479267631279),(1650,517962341498150937),(1651,8670843516337842946223),(1652,123615100178949695544115210),(1661,8892285516613189861533),(1662,131957100347577),(1672,102816686727334),(1674,1040432681274720431),(1675,1121528813870309527),(1676,12550815898),(1684,1008919573410086987),(1687,106115422896298),(1688,134156257861819),(1689,16712081601),(1692,117659959230487),(1693,8633913996085943459883),(1697,66524816007216),(1699,70730646787499311175688359),(1712,130305953226799),(1718,134703195054263),(1719,1008919572671488015),(1720,3154296849),(1724,123157785346062),(1728,1099011913835569335),(1730,1067432284041068560),(1734,63225945612343),(1739,103366643630227),(1747,70729798237268071574225031),(1751,1085496716705767594),(1753,1094498968627724434),(1763,132504104624303),(1766,131955220668463),(1773,136902151209120),(1774,9187523495984113320089),(1777,1085496716571312273),(1787,1053912689468366915),(1791,102816619372694),(1794,576514084792098875),(1798,1008908583326974039),(1799,61026184060954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8246c08a5f0f35 0x1ea437c80531482 0x92c14482670556 0x1e5c04e81130322) (w 0x30403a874b0386 0x1f43cc405380b2 0x246c06680d9013b 0x16452086d1133e)) (q (w 0xaac0c840d980ee 0x3640068007021e 0x14c0e180c10dae 0x36602c80750e96) (w 0x1d2c060824b1135 0x27206cc0d900b2 0xeec44d8209034e 0x1b5c02980d90496))) (q (q (w 0x1643a581c30f2e 0x25143cc40538182 0x23c46d81d509f2 0x226c03a87a310a6) (w 0xab40e18cb10a3a 0x8c4060824b1a2a 0x56c02980590e96 0x345402482ad0f52)) (q (w 0x8c43d285950496 0x1d43d1874b028a 0x23e02980c100b2 0x45c4e5891b03d5) (w 0x31e4060888700ea 0x23c41981c3041e 0x14e02c874b00a6 0x229a03ac0ad0035)))) (q (q (q (w 0x1c2a047c4d709b2 0x196432e870f1a66 0x3060218cd2813b 0x2b448d82d108c9) (w 0x366176830f15ea 0x44e369807d0ed5 0x45e376807d0fb9 0x1643b48b270e91)) (q (w 0xbb402c801d01b2 0x115c2f68c1881b3 0x36617680d9045e 0x56e19383231845) (w 0xf8427b8b010829 0x77c0b1820b0a8a 0x13ea0b1c52b02b6 0x15d40b181a7801e))) (q (q (w 0x77c0b584b500ba 0x25b4613858f1736 0x8b406c82ed1a62 0xb6a02ec22f1836) (w 0x81c0078cb111fa 0x277c2f980490a5a 0x8bc02e82610406 0x16400e80d903a2)) (q (w 0x13fc66880c080bb 0x5ac58083bd0342 0xad4189891b026a 0x7740f882ed061e) (w 0xc3c60081df19fa 0x69c27b82ed00ba 0x1ddc32e876e80bb 0x36604e87028183))))) (q (q (q (q (w 0xc4411c819f17a9 0x17cc02e825b1876 0x39a0b1cd3305da 0x9ba065c44d0196) (w 0x376c0b580cb056e 0xbb42f9816305ae 0x93c0a840cb9566 0x7dc18740e78bda)) (q (w 0x58e17681518466 0x74602c805d057d 0x1bd400e886102e5 0x7440b187770196) (w 0x1dac5ca805900ba 0x5ce02c8d3900b2 0x1d1c0b98d3917c9 0x29220b9c05d00b2))) (q (q (w 0x23c445581d19446 0x23f463681870276 0x65402c8d390196 0x1741768151033e) (w 0x74e2d4801c82a3 0x6c0658c6d00b2 0x74456441e381ce 0x4ec02388be83a3)) (q (w 0x312426a826105ae 0x39c00d81d119ae 0x78c0798703013a 0x174176801d18da) (w 0x3c0b980590196 0x21846b8823e813b 0x27400a8d3911fa 0x3c02e80590196)))) (q (q (q (w 0x164230409d82a2 0x276176809d0622 0xbb415a83ef0621 0x2f0a04ec09d00ba) (w 0x4a469985b10cba 0x34cc37440cb802a 0x1b8432c865d0dda 0x197401e40e79ae2)) (q (w 0xf400787f0807b 0x7cc06581448253 0x54627a809c8197 0xb120b9cc210289) (w 0x32a0e8c8fd05da 0x5ce0ea800f02e6 0x74600781d10289 0x67c37b81cb0da9))) (q (q (w 0x74469d80cb033a 0x4a40ed814500b2 0x67c29841d182e6 0x4a40ed81450196) (w 0x26cc35e419f82e6 0x67e0ea819f028a 0x23320a8c1510289 0x1643b181511a66)) (q (w 0x5ac1964151828a 0x34bc61d82331492 0x13d460081450d7a 0x5440cf80fd003a) (w 0x4a40ed817303a2 0x51402c81f303aa 0x32c0ce86f683c7 0x5140cf80ef03c6)))))) (q (q (q (q (q (w 0x76c0b981d102a2 0x3640a240cb8252 0xf601e87f081b3 0x4a610b864d03fd) (w 0x2b4296835918a5 0x4a40d981bb11e6 0x233411982170c9a 0x51402c80cb1a66)) (q (w 0x16407e88cc8253 0x164094801d028a 0x512094c1451a66 0x4a40a2823301ce) (w 0x3bc34a40e7801e 0x3c16288fc8253 0x96c187415181ce 0x1e4a0a8c151028a))) (q (q (w 0x5420b9c7870cb2 0x13e425d415184ba 0x7cc1e7807b0042 0x514699817500b2) (w 0x4a406c407b801e 0xbdc5778199032a 0x7cc0b18059119a 0x514699800f00f6)) (q (w 0x1ed432c87cc80f7 0x58e17b81448253 0x6560a280ad0139 0x15c20ccc2750b7d) (w 0x32c1c7864d0c92 0x16fa0cec03d00f6 0x39c045864d020a 0x1ec01e819d0b06)))) (q (q (q (w 0x140c697407b801e 0x1e3c32e878681cf 0x544073814f020b 0xb3403d814503e6) (w 0x32c32481050482 0x39c03d86bf0036 0x3c0a281f302a2 0x39e1d487bc8197)) (q (w 0x16403d800f0181 0x1ed2065c0cb028a 0x32a0a8c7c50cba 0x23f2065c14505ee) (w 0x1ee065807b001e 0x36c065c93915c1 0x8dc0a8807b0b1e 0x36c570419d801e))) (q (q (w 0x5140ce8b66833f 0x6b662e81ac833b 0x8423e8ce501b1 0x7cc0d6801b033e) (w 0x16400e807b0182 0x8dc06d8145033a 0x8406c419d801e 0x16446681f30396)) (q (w 0x58c01c8233079e 0x3c0ce88fd028a 0x4a40cc407b80f6 0x1ec00a88fd045e) (w 0x2b2c05a4163828a 0x51403d8015045e 0x2d40558ca2816b 0x22b409d80730506))))) (q (q (q (q (w 0x20cc0b980431156 0x2d1c0d08bf301de 0x4a402c88cd0c96 0x16441178313052a) (w 0xe5406c88b91b8e 0x23f403d8015028a 0x274c0b9404382c6 0x2c041c7816b1a32)) (q (w 0x8bc01c803d0626 0x1ec00a81451b8e 0xff40ba84d511fa 0x8bc02185590b82) (w 0x23f403d8015028a 0x51445c82670c82 0x10e47e807b002a 0x5402c8d471939))) (q (q (w 0x6a039c14500f6 0x75403981950cca 0x192402188f3081e 0xe401e80590c9a) (w 0x1ec00a8145045e 0x3c47e81630b06 0xf469982c4807b 0x36c01e4043828a)) (q (w 0x65c04e805680e7 0xf41888c8109ea 0x7202bc14500b2 0x34cc02c80c110a2) (w 0x2740828145007a 0x163c02b81510196 0xf469985f30c7e 0xbdc0398043028a)))) (q (q (q (w 0x10e32a803d828a 0x164129812b0f51 0x23ac01e84b505ba 0x54c39584f90fd6) (w 0x1ea416e8b7a80af 0x1ce417803d05d2 0x2efc10a407b91fe 0x8f403d877b105e)) (q (w 0x1ce4d9807305a6 0x13e411380bb0fd5 0x219a039c07301d2 0x218203dc9a311b6) (w 0x1cc04c807b09f2 0x12045a086c88157 0x2ac039886502f2 0x70c57b86c8816b))) (q (q (w 0x1ec17f88670136 0x1cc05580b51346 0x120427c885680f7 0x215c0e188608157) (w 0x1b2404c821509f2 0x1cc03d80570156 0x1ce01e899080af 0x1ee1a380530f41)) (q (w 0x2ae3cd88950c0e 0x1e7401e812d0a09 0x1be4159867c816b 0x11f424284870f52) (w 0x2b43ce879b016a 0x1e6c38b8c91001e 0xd7c01040ad815a 0x2ee01e8ac4816b))))))) (q (q (q (q (q (q (w 0x3122060c08b0f59 0x92c00d40d98bbe 0x416127801a81b7 0x6a094c5e90035) (w 0x176c00d412b8bda 0x516293801a825b 0xc1a0a8c5c30a59 0xf42844163807a)) (q (w 0x5ce01e850482d7 0x141a0bac5c30859 0x95400d4195807a 0x6662f3801a832f) (w 0x14aa0cec03d0605 0xf44de419f8b86 0x6b6533801a8343 0x6a0ddcaa70035))) (q (q (w 0xf454241cb949a 0x76e19f801a83a3 0x6a0f1cd810035 0x27b400d41e58e5a) (w 0x7ae513801a83cf 0x6a0f7c67d0035 0x36cc00d41f7897a 0x7fe01e8ace83fb)) (q (w 0x3812105c03d1bed 0xf4308420f807a 0x86e2e182fe8433 0x1ac210fc03d097d) (w 0x170c35a42278b86 0x27e01e809e8457 0x2232119c5c310cd 0x170c37142378b86)))) (q (q (q (w 0x8fe2e189788473 0x5e2121cab10035 0xf45fb41798b86 0x92e50f801a8493) (w 0x262a127c03d13f9 0xf40274251807a 0x95601e8ada809f 0x6a12bc8c10035)) (q (w 0xf45ba40d381a6 0x1a601e806884bb 0x10ca0c2c1850035 0xf4061425f807a) (w 0x996144801a8187 0xeba023c5c3008d 0x63400d426b8b86 0x9b64d5801a831b))) (q (q (w 0x32d20dac1b50035 0x170c03742738b86 0x5660ac801a80df 0x6a05ec0bd0035) (w 0x170c21142759926 0x496092801a8507 0x6a0e0c1c10035 0xf405b41a98352)) (q (w 0xf601e8060816f 0x6a030c1110035 0x170c0984095812a 0x4c60c8801a8223) (w 0x6a0c8cb6b0035 0x32400d4289969e 0x6e056801a8193 0x28aa056c6010085))))) (q (q (q (q (w 0x652146cbcd0aae 0x167c3c6429387c6 0x5e4021429d8f06 0xa9e02380428547) (w 0x190c3208591119d 0xabe2d080148553 0xad63ba85950eed 0x5ca15bc0290545)) (q (w 0x136c0b942bb88fa 0xb06389847d057f 0xb0616084f50edd 0x2ca2163c3351099) (w 0xa412a42c996e2 0xb0616082cb803a 0xa8a167c0290085 0x13465f42a3894a))) (q (q (w 0x23c331814d0312 0x3ec642817306d2 0xb3a168c5a901ee 0xa4151801d0c06) (w 0xb1e55982c68547 0x87a15bc047056d 0xb1c49c42d38c06 0x743b484d5056e)) (q (w 0x3c3b786f505a6 0x3c3b7847d02e6 0x10a151c0470546 0x136c05142b78b46) (w 0xb1e16e83048147 0x2d601080b51095 0x72169c3e302d5 0x1da430181791272)))) (q (q (q (w 0xb8620e8a9085b7 0xb3e02382db059d 0x1d8c27c8c8f10b5 0x1daa16dc7470596) (w 0x1ddc57982e389f2 0xcd43b4833919f6 0xb2c23e800f0ede 0xb3c16082db05e6)) (q (w 0x216c04182e28583 0x2dc1b8800485b7 0x3ac16d866d0cc6 0x216c41384d701da) (w 0x1cbc3b8817302d6 0xb2c25286f50ece 0x1dbc0f982a30ec6 0x2de160847d001e))) (q (q (w 0x135427c875717b9 0x11f405b8b3702e6 0x2de167800f0ede 0x39a0f9c5990f1d) (w 0x14a073c32f0ace 0x1a3460f4053868e 0x2fa43ee406d80da 0xb062ca80428547)) (q (w 0x10a165c15b19cd 0x68c3f742cf8b3a 0x118c27b8c6c8347 0xb442b82db8046) (w 0x105c074810f006a 0x4a171c4f901a2 0x34419282e30206 0xd420b82da85c7)))))) (q (q (q (q (q (w 0xb6e2a7868d005a 0xb6c172c8271151 0x1a3401a802d0206 0x34407482e30a9e) (w 0x4e2081c62709f2 0x2be05781398556 0x288402d852f0351 0x13dc0358021015e)) (q (w 0x16c020813880b7 0x111419b8b8f000e 0x1ac06881750852 0x2de2020c10309f2) (w 0x9bc297817702d2 0x69409880db0352 0x14bc0fe405b80b2 0x28844e580af8516))) (q (q (w 0x49c02d80b118f2 0x110c22283e10082 0x26406881750852 0x13dc27c806b0042) (w 0x2bc10a40418206 0x1041cd806511b6 0x1ac27b80210132 0x34427c81750206)) (q (w 0x16e30184668083 0x3c032c1930041 0x13dc032406b8046 0x110c51c82e480cb) (w 0x10040cd851a815f 0x119c03280ae8163 0x1ac20b833d171e 0x10a419b88d30122)))) (q (q (q (w 0x2e4155813080d7 0x2441ef80648123 0x5d419b88d300d6 0xcc08780e90852) (w 0x196020847701a2 0xcc03283250025 0x10a020c0d10082 0x13dc48840498092)) (q (w 0x59c34a406587c2 0x15e40ae80710376 0x3c01089ef00fe 0x28407480650742) (w 0xac0198031000e 0x5d46018041022a 0x19606884290672 0x34a035c13d1051))) (q (q (w 0x16e42a680718a5e 0xf84010840d1b4e 0xcc01880070742 0x19427b89570056) (w 0x300c02081150142 0x10a4221833902ea 0xc405a402b81a2 0x1c0388da680cb)) (q (w 0x2694144806a800f 0x159c2a6800700fe 0x194010828910c2 0x5d419b802b0162) (w 0xcc5c78c030852 0x45400e80a10062 0x104068841701d2 0xb043f9400789f2))))) (q (q (q (q (w 0x165412d80488057 0x16445a87f10fe6 0xc64fa89ff16e6 0x282c48b80750039) (w 0xbe43c38721027e 0xb7402c876f1876 0x17ea019c8b9045e 0xcc1848787072a)) (q (w 0xc602c876f0062 0x17427c80730fa1 0x34cc45a87f10062 0xd543e8403180b2) (w 0x8b467e8c3a8067 0x17427c8d290066 0xc43f9859505da 0x68400e40338fe2))) (q (q (w 0x1fcc2ca80590ede 0xcc53887f10062 0x29c401587f08083 0xcc02c876f01aa) (w 0xd5a015c0410062 0x26b411e82d705ba 0x47405f811e8063 0x3f44dd40338756)) (q (w 0x1eaa024c7af0083 0x17fc04e84f90416 0x34cc3e5405d8ad2 0xabc5d8405d80ba) (w 0x112c18f831b002a 0x2482032c77f0ad2 0x1c6046806b81fa 0x1c603884f90f5d)))) (q (q (q (w 0x15cc0ea8c4107a5 0x1c43d5859f00ff 0x1742258065045e 0x15a418f831b0632) (w 0xc6c18c807e80bb 0x1f2a032c59f063e 0xf8c2c18d4314f6 0xc6c18c83cd050e)) (q (w 0x167c02e87950ad2 0x182c03a87ae80bb 0x85c02e407f8c0a 0x107a02ec62f00ca) (w 0x54032c31b0632 0x12202ec7ab00ba 0x1c402e408d89f2 0x24617782ca80bb))) (q (q (w 0x190c0c884d509b9 0x1efc18e831b0b16 0x36343bf405d80ba 0x1c427d807505de) (w 0x10a02ec05d05ba 0x1ebc0c184db0242 0x1fc02e871900d6 0x1763d980710f56)) (q (w 0x122035c41f0e99 0x17603f805d09ea 0xc7418f804712b5 0xc7418d89f080e3) (w 0x19603287aa815f 0x2c618e831903f5 0x102057c633015d 0x1ebc02e87bb0c12)))))))) (q (q (q (q (q (q (q (w 0x1824038404180ea 0x8bc1278794816b 0x77c20c80930b82 0x1dfa05cc19f062e) (w 0x182413880b900e2 0x1c6020805d0f76 0x77c20c85b7081d 0x1eec13880b50efe)) (q (w 0x1c402e8041033e 0x1c40bf874c80e3 0x1eec304831f0632 0xc640bf407180ba) (w 0x1743dd8609063e 0x174138840e816b 0xc5c6ee40b983be 0x188a05fc1df1b5e))) (q (q (w 0x106419d819f0332 0x2fc0ef80930aba 0xa643e586fb141e 0x2e411787950536) (w 0x2d43a681df1b5e 0xa5402e8271062e 0x377437d409380e2 0x1e5414d82990f96)) (q (w 0x17042dd822f0b1a 0x1c60388295062e 0x182418f83191439 0x2d602e87bb0b46) (w 0xc6405a816d00e1 0x1743dd85a30636 0x1c4412874c80e3 0xc6404987ab0b46)))) (q (q (q (w 0x1743dd8609063e 0x13e442887ae80e3 0x24e038877f0f56 0x24c15b862d0081) (w 0x1dfc02e87bb0c12 0x18bc167404180e2 0x1efc02e87bb0c12 0x205c3d940418082)) (q (w 0x1f0c18d831909ea 0x12404687ab0082 0xc7418f85cc8083 0x176057877e8093) (w 0x117a020c07f0081 0x228a038c31d0632 0x119c37d87cb01d2 0xc640388487090a))) (q (q (w 0x1043b38197063a 0x2362ab825680ff 0x3c3d7807f0f65 0x1f2c03a87af0bfa) (w 0x1c203fc05d011a 0x11f403a87af0bfa 0x1d9c13287cb00fe 0x181c05840718082)) (q (w 0x121c51c86fa80ff 0x236020876708fa 0x1fc3e5812906d6 0x1cd43db832b0632) (w 0x181c19480030002 0x1ecc3d780710f76 0x69a000c075001e 0x1c603a8003877e))))) (q (q (q (q (w 0x2340b984d51551 0x1ecc03a87af0252 0x60008071005e 0x1abc1218be50e99) (w 0x1043b3810b0212 0x17f4233402f81d2 0xc7418c802f0f5e 0x607480010f96)) (q (w 0x6d450082f30e31 0x1d9c3d584f9005a 0x600080e90082 0x1c43d5800909a5) (w 0xc6c000826d0276 0x1740208767063a 0x228a017c0490003 0x1f2c37d808d04c2))) (q (q (w 0x26ec11f80b101e2 0x18043d984f90f5e 0x1eec2d187ab0002 0x1dfa024c0410ece) (w 0x12407488270586 0x16943e187bf0e9a 0x67c3dd85970b3a 0x31c3b340498002)) (q (w 0x430080490082 0x12600080470f76 0xc6427c805b0f5d 0x16a02ec001063a) (w 0x16e000831d0632 0x1f2a02ec0e900b9 0x8f437d80b11146 0x180c02d802f01e2)))) (q (q (q (w 0x402e84f90f5e 0xbe02087670f66 0xc7c2aa405b80ca 0x63298001063a) (w 0x1760b181ab0315 0x226c68a80e9052a 0x70c02c87950002 0x16c3a680410ece)) (q (w 0x212c36c40018092 0x205c1f580770f86 0xc6c18c83cd07a6 0x1d9c032c1c30f66) (w 0x12402d874d0082 0xbc3d540018002 0x194403240018002 0x402480090f56))) (q (q (w 0x1eac03580410ece 0xc6c18c80010012 0x600780410ece 0x2aa017c09d0f39) (w 0x1ea020c60500ea 0x10403a87650c02 0x5340c440418156 0x3ac67440498106)) (q (w 0xbbc6cb405b8002 0x1ae03a84fa80cb 0xe2031c0630f1d 0x73c422407185e2) (w 0x1fe0ef8b4a80f7 0x20d2046c1731349 0x4d2049c2d900ca 0x36c147812d012e)))))) (q (q (q (q (q (w 0x60458b40ab8256 0x2c65158042815f 0x313a05ac2ef0495 0x2cd439140b98aae) (w 0x9c0a781410f16 0x2bc4e440278276 0x67c1df8a2b017f 0x282c09d807e818f)) (q (w 0x34e11687a481a3 0x5ca06ac1b90085 0x25843c74103909e 0x135410741098c0a) (w 0x43e000866c8217 0x198a08ac001114d 0x4299411d8002 0x4e6000814a824f))) (q (q (w 0x24ca027c001009d 0x4061413d8002 0x1600080048187 0x7a047c001011d) (w 0x4168401f8002 0x60008032827f 0x8a019c6330185 0x24ec01140c3857a)) (q (w 0x57602c83468297 0x4f2029c05900a5 0x59e54a819509b2 0x10a0b4c29502c5) (w 0x3f415a416d8c06 0x5de08e811482eb 0x67a056c0470159 0x7841c5809911b6)))) (q (q (q (w 0x5fe11380428133 0x4dc06e803b0d89 0x37609a818f0266 0x37400680e100a9) (w 0x3bc38580e9031e 0x3bc084400d8eee 0x53400040558532 0x21bc0b9816b002e)) (q (w 0x1254077811f030e 0x13e42d487e68003 0x5424a8be50fb2 0x87a00bc14f00c6) (w 0x5c03a87e70d52 0x1bfa00bc1870c1a 0x34a031c7dd053e 0x166436240d38462))) (q (q (w 0x77c5e040dd91da 0xc9434681e681df 0xa0c05d41098026 0x3f45b1411f8026) (w 0x13dc3e688811112 0x16543d6829709f2 0x1cdc009811f0b3e 0x6cc07e8284826f)) (q (w 0x153a0c0c2410c0a 0x4c34681810642 0x9c444588970212 0x13e443c80dc8303) (w 0x604011811f026e 0x37600983230d1a 0xc5408fcbc903d9 0xc8434680dd0ed2))))) (q (q (q (q (w 0x37608480130646 0x55c0a0891b01c9 0x39636380dd048e 0x4de346832310f1) (w 0x17cc156816f04dd 0xb5c09b8a551566 0x7a412380e505de 0xc84197868d062a)) (q (w 0xb12072c0dd0026 0xbc4190835301de 0x7242b3854a81df 0x220209bc1df10f2) (w 0x1a3452a415784aa 0x1cc1f087ac82df 0x1ce19183210b66 0x258c2df84d50525))) (q (q (w 0x834103888900e6 0x5bc1d4854f001e 0x7a439b88970c0a 0xc8c07280ef026e) (w 0x1a34009832f0642 0x5be34681db01ba 0x295410680731859 0xc8419783a90a9e)) (q (w 0x1cdc0f485ff02de 0xbc407787cd026e 0xc8c190832f0d1a 0x37407288970026) (w 0x542d280ac80e7 0x30206ec0730d72 0x10bc0098015077e 0xc8c08f818d112e)))) (q (q (q (w 0x1ae400a80dd0d1a 0x3060ea801300e6 0x4bc440821f1325 0x1eb427b888900ea) (w 0x63444b86090182 0xc8c34680dd023e 0x30603986b90026 0x376009807302f5)) (q (w 0x42406e84f902ad 0x220206ec0130f5a 0x56c236407580ea 0x180403a40e595a6) (w 0x168c02186b90c0e 0x39403986b901ba 0x1dda009c0130182 0x440094073869e))) (q (q (w 0x32a03ac2091822 0x30617d8aed09e2 0x1d2065c5f90085 0x70c4e581e104b6) (w 0x24e42af40e59122 0x7cc0db40ef821a 0x43449c83ac8213 0xaec570410d86a6)) (q (w 0x2fe0cf80be823f 0xa4c4e7412f9456 0x13e427a806b025e 0x1dac5ab86fe825f) (w 0x4240a781f9026f 0xab413182b90596 0x545e682950ca6 0x114c08f812f1b9a))))))) (q (q (q (q (q (q (w 0x60c27a84f900d6 0x4be09a80c0823f 0x135427c87ad0e3a 0x1f14097884e826b) (w 0x136c26a81350b32 0x3ba0adc11f02af 0x314086835304ce 0x47c26a84f902b6)) (q (w 0x436583819481df 0x77c60082bb0c45 0x540ab8bcd0406 0x4da08fc4f91b9a) (w 0x2b8429d838d052a 0x53c0fc817308fa 0x47c08441378ca6 0x1ac2298157026e))) (q (q (w 0x47e0c184f509f2 0x2cf431182031455 0x4de27c811f0576 0x13e4117879902d2) (w 0x55e08f80ef042e 0x155c4a78a610ed5 0x1bfc68b80151692 0x55c00a80211692)) (q (w 0x60c27a84f903f2 0x2d2400a4157823e 0xb5c13081371976 0x13e408f891b0d26) (w 0x28ac1778110826f 0x8c40ef803d051a 0x4dc5a585a7002a 0x1ac0ab813b0282)))) (q (q (q (w 0x3bc08f84f509f2 0x24e4053854c81df 0x169c00a8b3d08de 0x13e40a78165053a) (w 0x762088c55706a6 0x60c08881f90576 0x2ba077c0ef023e 0x3bc5158111833e)) (q (w 0x47c27a84f900d6 0x151c053815081df 0x2cf423789390a9a 0xd4c27a84f900d6) (w 0x169c09a40a78aae 0x5405380c4826b 0x3bc26a84db026a 0x52062c4f9023e))) (q (q (w 0x16642d387f3014e 0x13e406287d113e6 0x278437040c589ea 0x40405440ef9bc6) (w 0x21ac4a18ba504d2 0x303c01c81f503e2 0x1c0c251858b015e 0x53c12080ef12be)) (q (w 0x13e43e887b500d6 0x2a627a80e50ede 0x194c05480710f0d 0x544f980c50fee) (w 0x16643f98c550b4e 0x2a627a84f90fa2 0x1b8403e83db1af1 0x1fcc00a80a90462))))) (q (q (q (q (w 0x31543e885990b4e 0x312203ec4f509f2 0x2a60e181d706c6 0x90441b894b0599) (w 0x62403b81170226 0x2bc08d8798815f 0x2a408840ef829e 0x13d427c806b01de)) (q (w 0x2a603e80c50306 0x3be0e183810cf5 0x301c1ae814f015e 0x8c405481511456) (w 0x13d427c806b045e 0x3612054c0c50306 0x58a057c59913c2 0x32080c7990766))) (q (q (w 0x258c385858f0946 0x135417d80550502 0x1ddc03980d30562 0x4042cc81f9109e) (w 0xaf4329806b045a 0x39c0a78bcd042e 0x1f405489c90a6a 0x13e427a8183018a)) (q (w 0x13540578962801b 0x1c7202acad903f2 0x257c37f898f03fe 0x1543ee876b0482) (w 0x1ac006823b160e 0x314329818309ea 0x13e4054814f00fa 0x15613f8852801b)))) (q (q (q (w 0x1640e18cdd0cf6 0x2a44e48bcd001a 0x50a006c0c509f2 0x62438e8be3058e) (w 0x2d246e684eb1ac2 0xaf42d381650f5a 0x2a6120895e80e7 0x1f7403980530ed6)) (q (w 0x169c5a486ff037a 0x85c00680150042 0x194c27a84f900d6 0x1ca006c07d018a) (w 0x2a43b5809f1c1e 0x1bfc0de87dd02ca 0x1ac00a80210b4e 0x28aa039c2bd0ca6))) (q (q (w 0x2b2c10940af8b0e 0x1ac05780bf0386 0x1f40068073057a 0x53c27c84f5018a) (w 0x213c17c8222815f 0x1c2205fc7a50e16 0x2c5c6038725131e 0xaa205fc4d5017e)) (q (w 0x2f343e080d394c6 0x13d427c806b02a2 0x4e404740e78b3e 0x218c01c87f90e82) (w 0xa0416e80e70092 0x2a405f829b122e 0x167c2cc86530482 0x7e426d84d5018e)))))) (q (q (q (q (q (w 0x1ac0068183029e 0xe603e84f909ea 0x2fe3bb8b170ee9 0xe40be8b45101d) (w 0x167c0fc84d5017e 0x1f4057814f0b32 0xe627c8183018a 0x62403b8bad0425)) (q (w 0x5da05fc76b0766 0xe94026841b0922 0x31c4073c173032a 0x44626d818913a6) (w 0x3d4088898f0e39 0x1bfc05f818701f2 0x1ce43ee876b0152 0x2bc0a780390fa6))) (q (q (w 0x13e4035800d00e6 0x1f4062865309ea 0x1c740aa82d6801b 0x39c26740398d26) (w 0x93401c84db09a2 0x28ac0ee835d01ba 0x3d44a8821102a2 0x6240c3807701f2)) (q (w 0x1f40c184f500d6 0x3143ee87390fa6 0x114c00681b709f2 0xd74126883480e7) (w 0x5445158af505ae 0x50438e809105de 0x13d403587ad0276 0x91c03a409189f2)))) (q (q (q (w 0x2a644881c303ba 0x28ac0cf805f183d 0x1cc3b580a900bf 0x13d427c806b0122) (w 0x1ce229800d036e 0x544ba80711b99 0x13e422981b700e6 0xbc41654073801a)) (q (w 0x7e2048c5a7002a 0xb5c09d88550146 0xbc457a8835049a 0x2440a887c106ba) (w 0x542cf807d0306 0x13d403580730b4e 0x13e4035805f09f2 0x1cc2d3801509ea))) (q (q (w 0x116418686f680bf 0x4e40c540918f26 0x9440ca8115078e 0x81430a8491091a) (w 0x1cc43298091131e 0x5343b187930f12 0xbec624409183f2 0x7e41b280910bbe)) (q (w 0x2ae414e80e5168a 0x169c00a805f0212 0x60c27c845300e6 0x17e006807d018a) (w 0x8c436a8b450491 0x1e0c14e85a7002a 0xd7404940738212 0x5443e0803d05e2))))) (q (q (q (q (w 0x1ac1188b4b03be 0x54090859f09ea 0x60c0fc813b0b4e 0x13e403e800d00e6) (w 0x2f3201ec05f08a6 0x1ac063803d00fe 0x3402f807309ea 0x169c00a845309f2)) (q (w 0x60c03e81f90276 0x22b41038074807b 0x1cc12382f105aa 0x114c03e800d00be) (w 0xb7406c407589f2 0x6f455682a50c2a 0x5401089750dfe 0x1f432984f500ea))) (q (q (w 0x1643cc80c50fba 0x5203ac4f9007a 0x27245e68dcd014a 0x3402f807300ea) (w 0x1d622984f900fa 0xb743b583570fb9 0x1fc174879880ff 0x54116810c80ff)) (q (w 0x13e403e805f1b9a 0x6402280048123 0x624140806d01ea 0x2441d9823b04f6) (w 0xb5425a813b047a 0x540ef807f1736 0x27245e68dcd0fb2 0x3402f80730ca6)))) (q (q (q (w 0x1ce422980c500fa 0x13e401e80750ed6 0x85c1178100800b 0x13e4062803d00be) (w 0x2002c00500ea 0x1401086ff00c6 0x1ce43ee80750ed6 0x13d427c803d0fa6)) (q (w 0x34a000c07d018a 0x54451587c105e2 0x135427a806b168a 0x1f400680730002) (w 0x167c27c805f08a6 0x77c17983fe800b 0x540028bcd109e 0x17c03985990b4e))) (q (q (w 0x114c27c807d001a 0xffa002c00109aa 0x358400a8bcd03be 0xd7401c40198c86) (w 0x162c52481511456 0x190c6b080150032 0x136c002871d05e6 0x17c039800109aa)) (q (w 0x1ac229807d001a 0x8e2000c4f509f2 0x13d40358237014e 0x40c1804309f2) (w 0xbec5a382a8800b 0x40c18042801b 0xe61ae80ee8033 0x8dc302876b02a2))))))))) (q (q (q (q (q (q (q (q (w 0xf627a84f900d6 0x2ef201cc4f90071 0xf401c82ad00aa 0x8e43b580590386) (w 0x13d403582370c0a 0x16002801909f2 0x2e240d882a102c5 0x27c39c87d305be)) (q (w 0x1e0c02186050ed6 0x60c00080210dfe 0x1f44002801500d6 0x1f6201cc4f509f2) (w 0xc1410b8221139e 0x49c01c816707c6 0x1ce43e980eb00b6 0x1dac04f8239046e))) (q (q (w 0x8437f80430c0a 0x1f4403581830002 0x5404084f509f2 0x13e40b28187000a) (w 0xe627c878310b6 0x2cfc61c84710c45 0x344454181c711da 0xe615684f90072)) (q (w 0x1ac01c80ad0fa9 0xe627a84f90002 0x27c01c82390545 0x1f44000818300d6) (w 0x13e427a8005002a 0x1405d876a800b 0x60c27a84f900d6 0x11c422e40058002)))) (q (q (q (w 0xf60a4811c8073 0x2e43de812f0e45 0x340a88a62808b 0x13d427c806b162e) (w 0x1143e6872b0466 0x13e403585f90c02 0x4bc081404589ea 0x1ac2fc87c5101e)) (q (w 0x136c02284f509f2 0x11600c817309aa 0x1562ab8d17129d 0x1160028af30089) (w 0x136409e868b05cd 0x58c0ce8225032a 0x290c42d818b0232 0x209c173405f87d2))) (q (q (w 0x18e18281630232 0x16c0878149030d 0x4f43458063035e 0x21c04184db09b2) (w 0x18e1f4819500be 0x136400fc01f030d 0x70c39f8027032a 0x5403182170426)) (q (w 0x1dc0458083010e 0x9e30083e900be 0xf4426c8083003d 0x7c0a6803c803f) (w 0x124c0478691069a 0x21c076818a803f 0x1400c8601003e 0x13d427c806b0002))))) (q (q (q (q (w 0x1d1200fc04508a6 0x17e426a801f07da 0x1ac00c804508fa 0x7e0ca84f509f2) (w 0x4f4024805b030d 0x14022801f07ca 0x43c043818a807b 0xf40a6814900b6)) (q (w 0x1400f83e5027a 0x1543a2401f808a 0x9c00f87410e7e 0x1402c8041008a) (w 0x1ac00c85f90c02 0x2d7200fc4f509f2 0x13541f6402795ce 0x181400f8179016e))) (q (q (w 0x13d427c806b0032 0x2dc013800518b2 0x1804302801f02f2 0x13d427c806b0032) (w 0x9e110804e803f 0xe60e180391779 0x11c424c895d179d 0xab429d80c10be6)) (q (w 0x1dc42fc87fd0f72 0x1ac00c8605003e 0xe200fc4f509f2 0xf627a80210566) (w 0x1bc43828001004d 0x9e002808b003e 0x5401380550e15 0xf427a80530072)))) (q (q (q (w 0x1c1a013c2ad003e 0x35c135403d815a 0x21d42528b9908f6 0x8408382b31092) (w 0x13e40358027007a 0x9e00f800109ea 0x10a01ec14f0ef9 0x9c000818301be)) (q (w 0x84083867a8083 0x1c3a020c04109ea 0x60c00080270196 0x7c27a84f900d6) (w 0x2ec37a40278082 0x181405b838c8083 0x13d427c806b02f2 0x7c01380410032))) (q (q (w 0x13e403581830002 0xab401c401f89ea 0x17e43f787f7004f 0x2ec3b780190c02) (w 0x13e403581830002 0x5200cc01f09ea 0x1e1c0a7801916fa 0x6627a801f000a)) (q (w 0x7c27a8b3511e1 0xe600c81890276 0x15ca020c0cb0fed 0x1fc40e1838f037e) (w 0x540ea81df0426 0xe403b808b0096 0x40c184f900d6 0x6427a801f000a)))))) (q (q (q (q (q (w 0xe605d876e8033 0x13d427c806b0032 0x6600f80010306 0x2f9c3b7804f02b9) (w 0x540108d6f0e06 0x1cf4002800109f2 0x85c27a801f0fda 0x9c3f740058032)) (q (w 0x13e403580430c02 0x7c00280010306 0x13e4035804109ea 0x13d400f80010306) (w 0x13e4035801f0072 0x6000818309ea 0x16133825b0259 0x27200cc02d028d))) (q (q (w 0x954380401f8002 0x17cc63640278002 0x77c60040398002 0x166c2ca80151206) (w 0x291c0ec891904ee 0x1c0c01384fb077e 0x11f463680390c46 0x13540008701083a)) (q (w 0x11f40008c6d07da 0x246c04b81e4804f 0x11540c340418002 0x13543808a47029e) (w 0xfb401380410dee 0x463680390c46 0x35b4311402788fa 0x1ec4011801d055a)))) (q (q (q (w 0x31b401384870002 0x1f7a01cc00108fa 0x11601c800104aa 0x7ba024c00109f5) (w 0x72c00e40418082 0x423e8c6d0002 0x12e0228027090e 0x9c3ef86790f0d)) (q (w 0x182025c04b0002 0x11f402580418082 0x116000804518da 0xfe000803f18d9) (w 0xe43ef8679004d 0x34448140278002 0x1fcc2cd8595002a 0x31b423e81d90fbe))) (q (q (w 0x1dbc00084fb077e 0x1140138787007e 0x19e43ef40278072 0xa9a01cc7870002) (w 0x9a01fc0010436 0x52c59a4027801e 0x12e0008023008b 0xb402582bf0e3d)) (q (w 0x43ef802309f6 0x162c1f18c988097 0x9c2d4404f84ba 0x2e7c11a405581e2) (w 0x32641ec83d50806 0x27da02dc0710b16 0x9c02580010436 0x17e00081d28097))))) (q (q (q (q (w 0x4030cd39004e 0xf601e89b480c7 0x12e000804b00c1 0x280407480ab04d9) (w 0x1ac01680b50e3e 0x12c00080230f62 0x3c42fe882880c3 0x1ac004804300c2)) (q (w 0x2d4395406d8096 0x25419385fd1402 0x3c4036802d0086 0x12c000806b0012) (w 0xb4c64c406180c2 0x3c4414406d8b16 0x1ce01680b480e3 0x3c4500872b00e2))) (q (q (w 0x1f3400087eb00d6 0x8c02c803c80e3 0x1c002403d8002 0x1e3203ac1310cf6) (w 0x8c03a82af0cf2 0x3c400b40778002 0x1de0fb8076802f 0x2832027c2a5009d)) (q (w 0x8c00b804f0cf2 0xa94329843d0002 0xf401380770ca2 0x12c035806100e2) (w 0x177c20b81e2802f 0x136c0a08615099e 0x92c16e8aac807b 0x1e6c152803d0e3e)))) (q (q (q (w 0xf604a832700b2 0x13e152819700d1 0x194c035802d007a 0x2cc2016c0010ca2) (w 0x14c00a81c103be 0x5c016815d0036 0x12c030807100b2 0x13c01c8017804e)) (q (w 0x1fdc00087df0096 0x5e02c80170f3a 0x400e885f043d 0x19c67d401b802e) (w 0x26c0e2835b006e 0xb61798159024a 0x3cc23184c71415 0x1dbc07989a4806f))) (q (q (w 0x7aa01cc001003a 0x97c00a403d828a 0x1ed401e87ef0b4a 0x7442f8043005e) (w 0x2c9c018402f8002 0xbc486802b0f3a 0xa7c01b80430072 0x9c00d87f70ede)) (q (w 0x5c00e885f0096 0x1c0200bc00f0002 0x5c01380010b52 0x4ec496887e8037) (w 0x1cc37a839f030e 0x1bf400d88270dee 0x4380870f0bfa 0x6e00b8a010dde))))))) (q (q (q (q (q (q (w 0x53c26784d51491 0x5c380841d0dee 0xa541478b3f0002 0x469c800901d2) (w 0x185427782288057 0x3264638893d0dde 0x1c2c02d858b0dee 0x9c20e802b087a)) (q (w 0x1c0438785fd0dfa 0x34e400480170df2 0xc04147402b8002 0x5c69c80e9052a) (w 0x1b4385402f8002 0x9c015802f087a 0x1be4380870f0bfa 0x469c8009002e))) (q (q (w 0x438184fb0036 0x1c02004c00f002e 0x1bdc02c86f510a2 0x5c0008009013a) (w 0x1c0c09f81228013 0x1bc43828027001e 0x9cc38780010e02 0x1c3a00dc0170012)) (q (w 0x1be4000870104f2 0x167c10e80428057 0x4380870f0bfa 0xbe00b80090e12) (w 0x5c004821d0055 0x209c01686f68057 0x280437780750142 0x1bfc00d80010dfa)))) (q (q (q (w 0x165438582af005e 0x1c24015859d0e0e 0x226a016c0170012 0xb40748d3901b6) (w 0xac2ce82af0e0e 0x5c00487090002 0x2741a540098036 0x2402c80011a72)) (q (w 0x40014009802e 0x2804022822a8007 0x2400187cf006a 0x43018023003a) (w 0x8c0b0801c8007 0x24301800301d2 0x1c7a001c2a70002 0x13ec5008035016a))) (q (q (w 0x8c00e8009001e 0x328200bc0010f62 0x8c0cb801701d2 0xc000801d0012) (w 0x325c06b849a802f 0x40e581ad055a 0xae007801b8012 0x61c26a827506c9)) (q (w 0x2f4c310402d811a 0x4ec044891b087e 0x401681e5136a 0x2409480f1004e) (w 0xe00b8003001e 0x42f983c100a1 0x33c68a40178012 0x3c400b402f8cf6))))) (q (q (q (q (w 0x2400082ad0046 0x24c402e4017801e 0xa414c82808063 0x140968623047a) (w 0x194c0138463082e 0x3c414880090252 0x40118017146a 0x3462002c0270006)) (q (w 0xbc59f83f7019a 0xd400082ad048e 0x5e00084fb0012 0x77c1c582531101) (w 0xab43f185a5002a 0x28d401a800113d2 0x427d8009004e 0x140018017033e))) (q (q (w 0x34405b4015801e 0x15400e401788d6 0x79200ac001002a 0x7400480271616) (w 0x194c01580011a72 0xe00a80050006 0xda41708691011d 0x160b9816b0246)) (q (w 0x2f200ac05900c5 0x27412c817309aa 0x5402c8001004e 0xe0078003002b) (w 0x9c27d83bf0009 0x1c0430187030e0a 0x1629a80030002 0x1c24047827d0239)))) (q (q (q (w 0x9409182c90682 0x3dc07d84d507c6 0x242d4817302d6 0x1c0c37e86f10e0a) (w 0x4380841d09f6 0xc0028707004e 0x134c0268188800b 0xfcc047811d029a)) (q (w 0x5cc0b580f701f6 0x1074002870b0b52 0x1bc43828027008e 0xc00087010e06) (w 0x4144cc887e800b 0x24016804103ca 0x6c37a8aa50dde 0x43808027000a))) (q (q (w 0x1400d8d390006 0xe00780150002 0xacc0e1806f0085 0xfc00180210002) (w 0x40b6801c800b 0x2e9c0c44005800a 0x12004c219197e 0x2641004005808e)) (q (w 0x8c2028dfe802b 0x5200dc0030002 0xc01081c311ce 0x8c4df85a8804b) (w 0x19ec10080e911c2 0x940a8831507be 0x8400081c311ce 0x7343b140278006)))))) (q (q (q (q (q (w 0x400e89bf0053 0x12145a281728057 0x13543ac83fe805b 0x15c24280d102e6) (w 0xc010802b03be 0x40248027003a 0x26cc0328b5a805f 0x3f43e68057106a)) (q (w 0xc010889d090a 0x133a01ac001003a 0x346409d8153181a 0x6941224037849a) (w 0x2ccc45688151802 0x3a401b8897106a 0xac01a82f100be 0x84017815114a6))) (q (q (w 0x1da405b86510006 0x124013801d083a 0xd40e68001000a 0x5445298001003a) (w 0xac0018021005e 0x202a01ac049004e 0xde52e84850b2a 0xd401cc1750b52)) (q (w 0x4013801d005e 0xa013c049000a 0xbe0e188e7002a 0x16d41b181d70c7d) (w 0x5444398523006b 0xc01081c3005e 0xf400a8036807b 0x70c47380010186)))) (q (q (q (w 0x19ea00ac0030042 0x54418a833d13f6 0x5400080c3005e 0x5632980030042) (w 0x30c017c8511139 0xb6016877a806f 0xdc01681cd0185 0x9c00a80010186)) (q (w 0xda016c0050092 0x3438940378002 0x7343b4841d18e2 0xdc4bd80010186) (w 0x9c00a802d02a2 0x472016c0050092 0xd9c047818900f2 0x17dc0c7833b0da6))) (q (q (w 0x38455d86410266 0x1cbc3b8800305f6 0x1c4c14a84d50ed2 0x10f407480f701f6) (w 0x10742d48c7102e6 0x1d9405b86ad0eee 0x73400080c3057a 0x30c3298651006e)) (q (w 0x12401380150002 0xb401c802d000a 0x401380c3002a 0x1fca00ac049000a) (w 0x21cc2918595006a 0x70c01281510fe2 0x16a2012c0030042 0x840688787006e))))) (q (q (q (q (w 0x1f7c3b780fd0006 0x23c40c340278002 0x1dbc07e87b5001a 0x1fcc4bd80010fbe) (w 0x9c0a887f10b2a 0x1240028015004a 0x8c071845c802b 0x70c5de8d1101d2)) (q (w 0x9600180010566 0x11f4013c38d0005 0xb400b8028805b 0x540008025003a) (w 0x9a00bc0030042 0x2d52013c025016e 0x21440134029968e 0x9e0008025003a))) (q (q (w 0x5a016c8510edd 0xc0108015004e 0x2dc0ec82b4802f 0xd64d98088804f) (w 0x9c07e815f06fa 0x9400e83bf002e 0x840028049002a 0x3f407180010006)) (q (w 0x741df8017004e 0x140248015004a 0x9e00080030042 0x400e88510569) (w 0x155c255815e806f 0x5c0a88027006e 0x400a8025003a 0x12400280030042)))) (q (q (q (w 0x400d801c800b 0x5e1008002802b 0xe1c58b84d516d9 0x1241c5801510f2) (w 0xc0108005033e 0xc8c00985808037 0x5c005c00b0022 0x1cbc00440118716)) (q (w 0x16a407e80f701f6 0x4015802f029e 0x5402383bf0ad2 0x67c02480110716) (w 0x260018021000a 0x1241c5800b0995 0xc0108005033e 0xe2c00a8e0d0012))) (q (q (w 0x140cf80490022 0x2ca004c0030042 0x1ec55487330076 0x2d2c4ef82f10476) (w 0x308c04283dd07aa 0x6c008800903be 0x67c00180210092 0x29245a14009800a)) (q (w 0x411380b08017 0x7443f7401184e6 0x135400540178fe2 0x2e2d484cf01d2) (w 0x201200dc14f0006 0x6c23e84850a76 0x4011841d0f16 0x4002817e8037)))))))) (q (q (q (q (w 0x2a012c00904e6 0x10741398003090a 0x340b8400b829e 0x2c4058a9f0aba) (w 0x167450687c1083a 0x9cc002801b004a 0x2e00080230012 0x8c00581a304a9)) (q (w 0x2e0048001000a 0x77407489b31695 0x3600180151bfe 0x5636481dd00ad) (w 0x28e461c801313bd 0x3fc23e8485002a 0x3a42d480031bfe 0x4400680191bfe))) (q (q (w 0x5c00180210002 0x2e00480050016 0x36402859d1015 0xe5c07e859d0ee9) (w 0x7450688270023 0x1400480250002 0xd400640138016 0x68c009847d090a)) (q (w 0x1401280090022 0x16a4000800b003a 0x2c00e80250022 0x3540048001000a) (w 0x9cc0008005044e 0x72002c00f0012 0x1643b780010792 0x263c3894009800a)))) (q (q (q (w 0x16400187630012 0x263c34a4009800a 0x74001800901fa 0x26000800500b2) (w 0x3c004801f0009 0x1d8c0198712800b 0x3f43b8872f0ede 0x261b28023030e)) (q (w 0x140018af10191 0x2e000800906ca 0x36c003812b0259 0x1ac00180050192) (w 0x3f40184007800a 0x843b1877d040a 0x4011885f0006 0x140858274801b))) (q (q (w 0x3400080230016 0x8c006802d000e 0xa2003c0070002 0xed400182890966) (w 0x1e0058007000a 0x4001898f0011 0x2aa2001c00700b2 0x4178812b030a)) (w 0x78003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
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
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4154,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1153 u31 31) u151 151),Z2046,(R u63 Z3029 63)⟩,⟨(R u15 Z314 15),(R (R Z1364 u31 31) u155 155),Z2226,Z3500⟩,⟨Z542,(R (R Z1628 u31 31) u160 160),Z2447,Z3929⟩,⟨Z722,(R u98 Z1840 98),(R (R Z2752 u119 119) u125 125),Z4052⟩⟩,⟨⟨(R u1 Z103 1),Z1191,(R u45 Z2083 45),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z351 u79 79),Z1411,Z2257,Z3668⟩,⟨Z592,(R u98 (R u65 Z1689 65) 98),Z2511,Z3952⟩,⟨(R Z825 u79 79),(R Z1903 u109 109),(R u63 Z2821 63),Z4073⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1248,(R u98 Z2148 98),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨(R u1 Z417 1),Z1453,(R u45 Z2284 45),Z3848⟩,⟨(R u45 (R u15 Z622 15) 45),Z1754,Z2624,Z4009⟩,⟨Z960,Z1959,(R (R Z2910 u119 119) u128 128),Z4094⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1323 82) 90),(R (R Z2192 u47 47) u171 171),(R u63 Z3274 63)⟩,⟨(R u90 Z497 90),Z1503,Z2344,Z3909⟩,⟨Z681,Z1795,(R (R Z2695 u84 84) u114 114),Z4032⟩,⟨Z1065,(R Z2007 u119 119),(R (R Z2990 u26 26) u62 62),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2053,(R u63 Z3036 63)⟩,⟨Z319,Z1375,Z2231,Z3602⟩,⟨Z554,Z1644,(R (R (R Z2460 u16 16) u47 47) u176 176),Z3935⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u45 Z1854 45),(R Z2779 u62 62),Z4057⟩⟩,⟨⟨(R u65 Z118 65),Z1200,(R Z2112 u109 109),(R u63 Z3135 63)⟩,⟨Z384,(R u90 Z1421 90),Z2262,Z3697⟩,⟨Z598,(R u34 Z1714 34),(R (R Z2537 u81 81) u114 114),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),Z2829,Z4077⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1264 90),(R u98 Z2157 98),(R u63 Z3232 63)⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u157 157),(R u45 Z2296 45),Z3868⟩,⟨(R u45 (R u15 Z631 15) 45),Z1766,(R (R Z2642 u119 119) u123 123),Z4018⟩,⟨(R (R Z964 u81 81) u84 84),Z1971,(R Z2934 u185 185),Z4098⟩⟩,⟨⟨Z262,(R u90 (R u82 Z1331 82) 90),(R u111 Z2197 111),Z3321⟩,⟨Z512,(R u90 Z1527 90),(R u126 Z2369 126),Z3914⟩,⟨Z700,(R u34 Z1800 34),Z2700,Z4037⟩,⟨(R (R Z1072 u81 81) u86 86),Z2019,(R u90 Z2995 90),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1179 u95 95) u119 119),Z2057,(R Z3092 u188 188)⟩,⟨Z330,(R (R Z1392 u95 95) u123 123),Z2240,Z3633⟩,⟨(R Z561 u79 79),(R (R Z1655 u95 95) u128 128),(R u111 Z2466 111),Z3943⟩,⟨Z815,(R u45 Z1867 45),(R u126 Z2793 126),Z4062⟩⟩,⟨⟨(R u65 Z128 65),Z1218,(R u34 Z2119 34),(R u63 Z3139 63)⟩,⟨Z399,Z1427,Z2268,Z3767⟩,⟨Z613,(R u98 Z1731 98),(R u34 (R u18 Z2560 18) 34),Z3985⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1936 98),Z2874,Z4082⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1271 90),Z2166,(R u63 Z3238 63)⟩,⟨(R u65 Z447 65),Z1490,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3900⟩,⟨(R u45 Z638 45),Z1779,Z2647,Z4022⟩,⟨(R u18 Z972 18),(R (R Z1983 u47 47) u167 167),Z2947,Z4105⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1341,(R u111 Z2203 111),Z3385⟩,⟨(R u15 Z519 15),(R u126 (R u90 Z1533 90) 126),(R u126 Z2375 126),Z3920⟩,⟨Z705,(R u98 Z1826 98),(R Z2724 u181 181),Z4042⟩,⟨(R u18 Z1087 18),Z2026,(R u126 Z3003 126),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,(R u45 Z2065 45),Z3111⟩,⟨Z342,Z1400,Z2252,Z3641⟩,⟨Z575,(R u34 (R u1 Z1663 1) 34),Z2476,Z3947⟩,⟨Z820,Z1888,(R u63 Z2814 63),Z4067⟩⟩,⟨⟨Z141,(R (R Z1231 u84 84) u86 86),(R u34 Z2132 34),(R u126 Z3222 126)⟩,⟨Z404,(R u90 Z1436 90),Z2273,Z3820⟩,⟨Z617,(R u98 Z1739 98),(R Z2616 u179 179),Z3993⟩,⟨Z934,(R u98 Z1948 98),Z2904,Z4089⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2180,(R u63 Z3270 63)⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R u45 Z2331 45),Z3904⟩,⟨(R (R Z667 u79 79) u109 109),Z1789,Z2679,Z4028⟩,⟨Z1037,(R u111 Z1993 111),(R (R Z2960 u123 123) u125 125),Z4110⟩⟩,⟨⟨(R u15 Z302 15),Z1350,(R u111 Z2214 111),Z3493⟩,⟨(R u15 Z529 15),(R u126 Z1542 126),(R u127 (R u111 Z2425 111) 127),Z3925⟩,⟨Z713,(R u98 Z1836 98),Z2745,Z4047⟩,⟨Z1139,Z2034,(R u63 Z3019 63),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4155,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1154 u31 31) u151 151),Z2047,(R u63 Z3030 63)⟩,⟨(R u15 Z315 15),(R (R Z1366 u31 31) u155 155),Z2228,Z3553⟩,⟨Z546,(R (R (R Z1629 u16 16) u31 31) u160 160),(R (R Z2456 u47 47) u176 176),Z3931⟩,⟨Z723,(R u98 Z1841 98),Z2753,Z4053⟩⟩,⟨⟨(R u1 Z104 1),Z1192,Z2088,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z352 u79 79),Z1412,Z2258,Z3670⟩,⟨Z594,(R u98 (R u65 Z1692 65) 98),Z2512,Z3955⟩,⟨(R Z826 u79 79),Z1905,(R u63 Z2823 63),Z4074⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1259 u26 26),(R u98 Z2151 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u1 Z421 1),Z1455,(R u45 Z2285 45),Z3849⟩,⟨Z624,Z1763,Z2630,Z4011⟩,⟨Z961,Z1961,Z2912,Z4095⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1325 82) 90),(R (R Z2193 u47 47) u171 171),Z3317⟩,⟨Z498,Z1508,(R Z2355 u62 62),Z3910⟩,⟨(R (R Z693 u16 16) u142 142),Z1796,(R (R Z2696 u84 84) u114 114),Z4034⟩,⟨Z1069,Z2011,(R (R Z2991 u26 26) u62 62),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1161,Z2054,(R u63 Z3037 63)⟩,⟨(R u15 Z320 15),Z1381,Z2233,Z3604⟩,⟨Z558,Z1646,(R u111 Z2462 111),Z3936⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1855,(R u126 Z2781 126),Z4059⟩⟩,⟨⟨(R u65 Z125 65),Z1202,(R Z2115 u109 109),(R u63 (R u45 Z3136 45) 63)⟩,⟨Z388,(R u90 Z1423 90),Z2265,Z3742⟩,⟨Z599,(R u34 Z1715 34),(R (R Z2538 u81 81) u114 114),Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z2859,Z4079⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1265 90),(R u98 Z2160 98),(R u63 Z3233 63)⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u157 157),(R (R (R u45 Z2297 45) u47 47) u173 173),Z3895⟩,⟨(R u15 Z632 15),Z1769,(R Z2643 u119 119),Z4019⟩,⟨(R (R Z965 u81 81) u84 84),Z1974,(R Z2935 u185 185),Z4099⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1332 82) 90),Z2198,Z3325⟩,⟨(R u15 Z513 15),Z1529,Z2370,Z3915⟩,⟨Z701,(R u34 Z1810 34),Z2716,Z4038⟩,⟨(R (R Z1074 u81 81) u86 86),Z2020,(R u126 Z2997 126),Z4122⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1180 u95 95) u119 119),Z2059,(R Z3093 u188 188)⟩,⟨Z332,(R (R Z1393 u95 95) u123 123),Z2241,Z3635⟩,⟨(R Z563 u79 79),(R (R Z1656 u95 95) u128 128),(R u111 Z2468 111),Z3944⟩,⟨Z816,(R u45 Z1872 45),(R (R Z2802 u86 86) u114 114),Z4063⟩⟩,⟨⟨(R u65 Z129 65),Z1228,(R u34 Z2122 34),(R u63 (R u45 Z3140 45) 63)⟩,⟨Z401,Z1430,Z2269,Z3773⟩,⟨Z614,(R u98 Z1732 98),(R u34 (R u18 Z2561 18) 34),Z3987⟩,⟨Z917,(R u98 Z1937 98),Z2897,Z4085⟩⟩,⟨⟨(R u65 Z221 65),Z1273,Z2170,(R u63 Z3241 63)⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),(R (R (R u45 Z2302 45) u47 47) u173 173),Z3901⟩,⟨Z650,Z1780,Z2652,Z4023⟩,⟨(R u18 Z983 18),(R (R Z1984 u47 47) u167 167),Z2948,Z4106⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1343,(R u111 Z2207 111),Z3412⟩,⟨Z522,(R u126 Z1536 126),(R Z2377 u109 109),Z3922⟩,⟨Z706,(R u98 Z1827 98),(R Z2726 u181 181),Z4044⟩,⟨Z1129,Z2028,(R u126 (R u90 Z3004 90) 126),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1187,(R u45 Z2070 45),Z3113⟩,⟨Z345,Z1401,Z2253,Z3642⟩,⟨Z585,(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3948⟩,⟨Z821,Z1894,(R u63 Z2815 63),Z4068⟩⟩,⟨⟨Z172,(R (R Z1234 u84 84) u86 86),(R u34 Z2134 34),(R u126 Z3223 126)⟩,⟨Z405,Z1439,Z2275,Z3823⟩,⟨Z618,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2619 u179 179),Z3995⟩,⟨Z935,(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128),Z4091⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1316 82) 90),Z2186,(R u63 Z3271 63)⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1499 u95 95) u125 125),(R u45 Z2333 45),Z3905⟩,⟨(R (R Z668 u79 79) u109 109),Z1791,Z2681,Z4029⟩,⟨Z1038,(R u111 Z1995 111),(R (R Z2961 u123 123) u125 125),Z4111⟩⟩,⟨⟨(R u15 Z308 15),Z1351,(R Z2220 u123 123),Z3495⟩,⟨(R u15 Z530 15),(R u126 (R u90 Z1545 90) 126),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3926⟩,⟨Z718,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z4048⟩,⟨Z1145,Z2040,(R u63 Z3023 63),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4156,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1155 u31 31) u151 151),Z2051,(R u63 Z3031 63)⟩,⟨(R u15 Z317 15),(R (R Z1367 u31 31) u155 155),Z2229,Z3560⟩,⟨Z547,(R (R (R Z1630 u16 16) u31 31) u160 160),(R (R (R Z2458 u16 16) u47 47) u176 176),Z3932⟩,⟨(R u15 Z735 15),Z1850,Z2756,Z4054⟩⟩,⟨⟨(R u65 Z115 65),Z1197,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨Z353,Z1413,Z2259,Z3690⟩,⟨Z596,(R u98 (R u65 Z1694 65) 98),Z2513,Z3956⟩,⟨(R Z827 u79 79),(R u34 Z1906 34),(R u63 Z2824 63),Z4075⟩⟩,⟨⟨Z194,(R Z1260 u26 26),(R u98 Z2152 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u1 Z423 1),Z1464,(R u45 Z2286 45),Z3854⟩,⟨(R u45 Z628 45),Z1764,Z2636,Z4013⟩,⟨Z962,Z1962,Z2920,Z4096⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1328 82) 90),(R (R Z2195 u47 47) u171 171),Z3318⟩,⟨(R u90 Z501 90),Z1514,(R u126 Z2367 126),Z3912⟩,⟨(R (R Z694 u16 16) u142 142),Z1798,(R (R Z2697 u84 84) u114 114),Z4035⟩,⟨(R (R Z1070 u81 81) u86 86),Z2013,(R u126 Z2992 126),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,Z2055,Z3071⟩,⟨Z323,(R (R Z1389 u95 95) u123 123),Z2235,Z3613⟩,⟨(R Z559 u79 79),Z1649,(R u111 Z2463 111),Z3937⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u45 Z1860 45),Z2782,Z4060⟩⟩,⟨⟨(R u65 Z126 65),Z1216,(R Z2116 u109 109),(R u63 Z3137 63)⟩,⟨Z396,(R u90 Z1424 90),Z2266,Z3756⟩,⟨Z610,(R u34 (R Z1729 u2 2) 34),(R (R Z2539 u81 81) u114 114),Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z2866,Z4080⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1267 90),(R u98 Z2161 98),(R u63 Z3234 63)⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u157 157),(R (R (R u45 Z2298 45) u47 47) u173 173),Z3896⟩,⟨(R u45 (R u15 Z633 15) 45),Z1770,(R (R Z2645 u119 119) u123 123),Z4020⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z1979 u47 47) u167 167),(R Z2938 u185 185),Z4100⟩⟩,⟨⟨Z282,(R u90 (R u82 Z1334 82) 90),Z2200,Z3327⟩,⟨(R u15 Z517 15),(R u126 Z1530 126),(R u126 Z2371 126),Z3916⟩,⟨Z702,(R u34 Z1811 34),(R Z2721 u181 181),Z4039⟩,⟨(R Z1075 u81 81),Z2021,(R u126 (R u90 Z2998 90) 126),Z4133⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),Z2063,(R Z3094 u188 188)⟩,⟨Z333,Z1394,Z2242,Z3637⟩,⟨(R Z564 u79 79),(R (R Z1657 u95 95) u128 128),(R u111 Z2470 111),Z3945⟩,⟨Z817,Z1875,(R u63 Z2808 63),Z4065⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1229 u84 84) u86 86),(R u34 Z2125 34),(R u126 Z3220 126)⟩,⟨Z402,(R u90 Z1432 90),Z2270,Z3774⟩,⟨Z615,(R u98 Z1735 98),Z2594,Z3989⟩,⟨Z922,(R u98 Z1942 98),Z2898,Z4086⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2174,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191)⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),Z2329,Z3902⟩,⟨Z652,Z1781,Z2656,Z4025⟩,⟨Z1023,(R u111 Z1986 111),Z2958,Z4108⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1344,(R u111 Z2209 111),Z3488⟩,⟨(R u15 Z524 15),(R u90 Z1538 90),(R u127 (R u111 Z2414 111) 127),Z3923⟩,⟨Z710,(R u98 Z1828 98),Z2732,Z4045⟩,⟨Z1130,Z2029,(R u90 Z3007 90),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,(R u45 Z2076 45),Z3117⟩,⟨(R Z348 u79 79),Z1403,Z2254,Z3644⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 (R u1 Z1668 1) 34),Z2488,Z3949⟩,⟨Z822,(R Z1899 u109 109),(R u63 Z2817 63),Z4070⟩⟩,⟨⟨Z176,Z1235,(R u34 Z2135 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u1 Z408 1),Z1447,(R u45 Z2281 45),Z3842⟩,⟨(R u15 Z620 15),Z1746,(R Z2620 u179 179),Z3999⟩,⟨Z938,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128),Z4092⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1319 82) 90),Z2190,(R u63 Z3272 63)⟩,⟨Z486,Z1500,(R u45 Z2336 45),Z3906⟩,⟨(R (R Z670 u79 79) u109 109),Z1792,Z2690,Z4030⟩,⟨Z1063,(R u111 Z1999 111),(R (R Z2964 u123 123) u125 125),Z4112⟩⟩,⟨⟨(R u15 Z309 15),Z1357,Z2223,Z3496⟩,⟨(R u15 Z531 15),Z1606,Z2435,Z3927⟩,⟨Z719,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z4050⟩,⟨(R (R Z1150 u31 31) u151 151),Z2043,(R u63 Z3024 63),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,Z2052,(R u63 Z3035 63)⟩,⟨(R u15 Z318 15),Z1370,Z2230,Z3582⟩,⟨Z548,(R (R (R Z1631 u16 16) u31 31) u160 160),(R (R (R Z2459 u16 16) u47 47) u176 176),Z3934⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1852,Z2757,Z4056⟩⟩,⟨⟨(R u65 Z117 65),Z1199,Z2106,(R Z3123 u128 128)⟩,⟨(R (R Z378 u16 16) u136 136),(R Z1418 u26 26),Z2261,Z3691⟩,⟨Z597,(R u98 (R u65 Z1695 65) 98),Z2525,Z3957⟩,⟨(R Z828 u79 79),(R u34 Z1910 34),(R u63 Z2826 63),Z4076⟩⟩,⟨⟨(R u1 Z195 1),(R u90 Z1262 90),(R u98 Z2154 98),(R (R u126 Z3229 126) u128 128)⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u157 157),(R u45 Z2295 45),Z3866⟩,⟨(R u15 Z630 15),Z1765,(R (R Z2641 u119 119) u123 123),Z4017⟩,⟨Z963,Z1968,(R Z2933 u185 185),Z4097⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1329 82) 90),(R (R Z2196 u47 47) u171 171),Z3319⟩,⟨(R Z507 u66 66),(R (R Z1525 u26 26) u62 62),Z2368,Z3913⟩,⟨(R (R Z695 u16 16) u142 142),Z1799,(R (R Z2699 u84 84) u114 114),Z4036⟩,⟨(R (R Z1071 u81 81) u86 86),Z2016,Z2994,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1177 u95 95) u119 119),Z2056,Z3081⟩,⟨Z329,(R (R Z1390 u95 95) u123 123),Z2236,Z3632⟩,⟨(R Z560 u79 79),(R (R Z1654 u95 95) u128 128),(R u111 Z2465 111),Z3938⟩,⟨Z814,(R u45 Z1866 45),(R u126 Z2787 126),Z4061⟩⟩,⟨⟨(R u65 Z127 65),Z1217,Z2117,(R u63 (R u45 Z3138 45) 63)⟩,⟨Z398,Z1426,Z2267,Z3765⟩,⟨Z612,(R u98 Z1730 98),(R u34 (R u18 Z2551 18) 34),Z3983⟩,⟨(R u18 Z886 18),(R u98 Z1932 98),Z2869,Z4081⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1268 90),(R u98 Z2163 98),(R u63 Z3237 63)⟩,⟨(R u65 Z446 65),Z1478,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3898⟩,⟨(R u45 (R u15 Z634 15) 45),Z1778,(R (R Z2646 u119 119) u123 123),Z4021⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z1982 u47 47) u167 167),Z2946,Z4103⟩⟩,⟨⟨Z288,(R u90 Z1337 90),(R u111 Z2201 111),Z3328⟩,⟨(R u15 Z518 15),(R u90 Z1532 90),(R u126 Z2374 126),Z3918⟩,⟨Z704,(R u34 Z1812 34),(R Z2722 u181 181),Z4041⟩,⟨(R u18 Z1081 18),Z2025,(R u90 Z3001 90),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1182,Z2064,(R Z3096 u188 188)⟩,⟨Z336,Z1399,Z2250,Z3639⟩,⟨Z565,Z1659,Z2474,Z3946⟩,⟨Z819,Z1881,(R u63 Z2811 63),Z4066⟩⟩,⟨⟨Z139,(R (R Z1230 u84 84) u86 86),(R u34 Z2128 34),(R u126 Z3221 126)⟩,⟨Z403,(R u90 Z1433 90),Z2271,Z3817⟩,⟨Z616,(R u98 Z1736 98),(R Z2615 u179 179),Z3990⟩,⟨Z926,(R u98 Z1943 98),Z2901,Z4087⟩⟩,⟨⟨(R u65 Z226 65),Z1277,Z2179,(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),(R u45 Z2330 45),Z3903⟩,⟨(R (R Z666 u79 79) u109 109),Z1782,Z2678,Z4026⟩,⟨Z1025,(R u111 Z1989 111),(R (R Z2959 u123 123) u125 125),Z4109⟩⟩,⟨⟨Z300,Z1349,Z2211,Z3489⟩,⟨(R u15 Z525 15),(R u126 (R u90 Z1539 90) 126),(R u127 (R u111 Z2416 111) 127),Z3924⟩,⟨Z711,(R u98 Z1829 98),Z2733,Z4046⟩,⟨Z1135,Z2031,(R u126 (R u90 Z3010 90) 126),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1190,(R u45 Z2077 45),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z350 u79 79),Z1404,Z2255,Z3651⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 (R u1 Z1669 1) 34),Z2499,Z3950⟩,⟨Z823,(R Z1900 u109 109),(R u63 Z2820 63),Z4071⟩⟩,⟨⟨Z185,Z1247,(R u98 Z2145 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u1 Z411 1),Z1452,(R u45 Z2283 45),Z3847⟩,⟨(R u15 Z621 15),Z1751,Z2623,Z4005⟩,⟨Z941,Z1958,(R (R Z2909 u119 119) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1322 82) 90),(R (R Z2191 u47 47) u171 171),(R u63 Z3273 63)⟩,⟨(R u90 Z488 90),Z1502,Z2342,Z3907⟩,⟨Z671,Z1794,(R Z2694 u114 114),Z4031⟩,⟨Z1064,(R u111 Z2002 111),Z2965,Z4115⟩⟩,⟨⟨Z310,(R (R Z1363 u31 31) u155 155),Z2224,Z3498⟩,⟨Z541,Z1617,Z2446,Z3928⟩,⟨Z720,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z4051⟩,⟨(R (R Z1151 u31 31) u151 151),Z2045,(R u63 Z3025 63),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
