import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2460996 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 126456320278586) (lf 548875) (lf 548875)) (lf 15906218125) (lf 1744981) (lf 3293443)) (node (lf 5570224147) (lf 12685058197) (lf 68725718605853) (lf 3227973)) (node (lf 121506840682651) (lf 581699) (lf 827491) (lf 3473779)) (node (lf 1876137) (lf 6241787981) (lf 202317388120144) (lf 113260167282716))) (node (node (node (lf 13490069641) (lf 15369617486) (lf 13490069641) (lf 13490069641)) (lf 1450033) (lf 14564253847) (lf 3408159)) (node (lf 100615985504407) (lf 101717040857256) (lf 139103053766813) (lf 3539279)) (node (lf 10551960966121102950414) (lf 1468229558448218178) (lf 127558852821190) (lf 3441021)) (node (lf 12282355879) (lf 44535523139599) (lf 134156727894194) (lf 123155906297886))) (node (node (node (lf 17043571204107) (lf 133055940280416) (lf 17043571204107) (lf 17043571204107)) (lf 97318457376912) (lf 14564368537) (lf 3195179)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 6510338079) (lf 3408225)) (node (lf 53328528793625) (lf 7047159881) (lf 59930565173323) (lf 9664225296)) (node (lf 15637749897) (lf 113813011087502) (lf 1135041811574325428) (lf 15704342563))) (node (node (lf 113811198828687) (lf 133603213631667) (lf 12765570287405265141786) (lf 3359035)) (node (lf 50031738740763) (lf 8389107757) (lf 15101304993) (lf 3391851)) (node (lf 123705863954589) (lf 58829979607051) (lf 7315742797) (lf 10201096216)) (node (lf 128655344107691) (lf 123709085573321) (lf 16980549869) (lf 12214362166)))) (node (node (node (node (lf 1368201) (lf 13825065027) (lf 1368201) (lf 1368201)) (lf 26941189316623) (lf 6241853525) (lf 3449251)) (node (lf 46732801122323) (lf 170427993702438) (lf 53332555702301) (lf 3211591)) (node (lf 121508719730843) (lf 630857) (lf 1876195) (lf 3375481)) (node (lf 125356406571176) (lf 14832738507) (lf 1990771) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 3288719401) (lf 14497235094) (lf 3522847)) (node (lf 12282175639) (lf 1531963) (lf 123709890863261) (lf 3293523)) (node (lf 87421577519247) (lf 15503794375) (lf 127008761233574) (lf 3408255)) (node (lf 1384489) (lf 52232104534031) (lf 2007157) (lf 128653464518686))) (node (node (node (lf 43432789794827) (lf 15704342629) (lf 43432789794827) (lf 43432789794827)) (lf 63225610018867) (lf 123709622493337) (lf 3408175)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 12913153249393756454942) (lf 3514795)) (node (lf 18143888220177) (lf 14564335817) (lf 1630362445917274154) (lf 9664503824)) (node (lf 32438747488267) (lf 53331750412361) (lf 25233883224) (lf 102266258800686))) (node (node (lf 114910844559503) (lf 1482805) (lf 120410684874907) (lf 3522875)) (node (lf 102815008792731) (lf 139100906021045) (lf 15101206689) (lf 3539307)) (node (lf 88521223381137) (lf 120410416455883) (lf 8389500973) (lf 10201374744)) (node (lf 7315234859) (lf 123709085524113) (lf 16980353213) (lf 12214640694)))) (node (node (node (node (lf 1630351) (lf 1876035) (lf 1630351) (lf 1630351)) (lf 1360112928808026126) (lf 14832804051) (lf 3383707)) (node (lf 117108525703317) (lf 100617327796375) (lf 123709890978005) (lf 3195211)) (node (lf 8117414157133615939724) (lf 1876169) (lf 1892455) (lf 3473785)) (node (lf 56628540153895) (lf 15906513101) (lf 1666395641519816786) (lf 138548935098396))) (node (node (node (lf 15944059559947) (lf 126458467762266) (lf 15944059559947) (lf 15944059559947)) (lf 401453) (lf 1777753) (lf 3260709)) (node (lf 1499287) (lf 32439015923739) (lf 9298167940976811344076) (lf 3391835)) (node (lf 87971601760398) (lf 1695943) (lf 7047274537) (lf 3539327)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 68727329415253) (lf 12214255651))) (node (node (node (lf 11745239183) (lf 16912449637) (lf 11745239183) (lf 11745239183)) (lf 63225878470707) (lf 52233044189259) (lf 3522863)) (node (lf 32437673631771) (lf 4094124077) (lf 53332287299617) (lf 3342691)) (node (lf 53328528777233) (lf 15638012041) (lf 129207851638955) (lf 133050571571216)) (node (lf 90068884478223274941366282) (lf 5436465169) (lf 68727329366109) (lf 123156980039726))) (node (node (lf 7674566190327676371080) (lf 11363716799950764785684) (lf 990912328639266970) (lf 3408193)) (node (lf 102265185861787) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3441009)) (node (lf 1008894837687255184) (lf 119860593524939) (lf 130307900154029) (lf 133051108442136)) (node (lf 12684992683) (lf 63228026183699) (lf 2072801) (lf 133053121708086)))) (node (node (node (node (lf 891803995751956616) (lf 16912449603) (lf 891803995751956616) (lf 891803995751956616)) (lf 792729753094504590) (lf 16443449557) (lf 3244315)) (node (lf 30238247673875) (lf 101167352037526) (lf 139103053766869) (lf 3408207)) (node (lf 18144022421519) (lf 125358554317000) (lf 1612345848116297766) (lf 3219847)) (node (lf 11745435815) (lf 15906480269) (lf 134706483716307) (lf 102265185058846))) (node (node (node (lf 94568470151309) (lf 15033213024) (lf 94568470151309) (lf 94568470151309)) (lf 97318524526737) (lf 6510288921) (lf 3211559)) (node (lf 119307280490633) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3244381)) (node (lf 18144022470673) (lf 5436416071) (lf 860201) (lf 9663963152)) (node (lf 11879653513) (lf 114363102478534) (lf 112434676543674628493180980) (lf 14630469667))) (node (node (node (lf 113811198713999) (lf 138553901154406) (lf 113811198713999) (lf 113811198713999)) (lf 92487031319405306755432466) (lf 50033349713947) (lf 3408183)) (node (lf 32437673615379) (lf 68723570860061) (lf 12986944728738332016672) (lf 3457383)) (node (lf 6509830169) (lf 58829174317131) (lf 1062978719843958954) (lf 10200834072)) (node (lf 129205167038635) (lf 5436416017) (lf 1711436585663037532) (lf 128654538260526))) (node (node (lf 7674638256168252833928) (lf 16443154611) (lf 53332555817037) (lf 3522881)) (node (lf 1286173) (lf 21475328032) (lf 128658297356515) (lf 3539313)) (node (lf 811043) (lf 1679437) (lf 1135037413527748780) (lf 95667980976156)) (node (lf 11879686285) (lf 16309199059) (lf 3195139) (lf 119859250413626))))) (node (node (node (node (node (lf 1161964990027153418) (lf 128655343566906) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1433647) (lf 5973385299) (lf 3326211)) (node (lf 3422773267) (lf 16443220149) (lf 68725987057749) (lf 3293509)) (node (lf 86322065875085) (lf 614467) (lf 860261) (lf 3539315)) (node (lf 1482925) (lf 7315529805) (lf 202317388120112) (lf 119857237147676))) (node (node (node (lf 13490135177) (lf 126457662455886) (lf 13490135177) (lf 13490135177)) (lf 3288719405) (lf 14161600663) (lf 3440927)) (node (lf 10671562903) (lf 101717040857240) (lf 139103322218709) (lf 3162451)) (node (lf 88521357615255) (lf 13893181639) (lf 127558852821158) (lf 3539325)) (node (lf 127005875364007) (lf 44535523106831) (lf 134156727763122) (lf 10604027934))) (node (node (node (lf 25840603766799) (lf 138553498501216) (lf 25840603766799) (lf 25840603766799)) (lf 97318323159184) (lf 15101272265) (lf 3244331)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 6376087631) (lf 3440993)) (node (lf 2214846481) (lf 14027399367) (lf 59930565173291) (lf 113259361976336)) (node (lf 8560118009301034123400) (lf 1712209) (lf 7852597337) (lf 16241279011))) (node (node (lf 1187857) (lf 102266796671155) (lf 121510733439179) (lf 3391803)) (node (lf 50031738707987) (lf 8389107741) (lf 15101272273) (lf 3441003)) (node (lf 88521357598865) (lf 99739700883462732043010058) (lf 7315742765) (lf 113259898847256)) (node (lf 3288703019) (lf 114912858284177) (lf 16980549853) (lf 113261912113206)))) (node (node (node (node (lf 1630345) (lf 14630469699) (lf 1630345) (lf 1630345)) (lf 1360113478899417126) (lf 7852466261) (lf 3482023)) (node (lf 29139004497941) (lf 170427993702422) (lf 68725987057693) (lf 3293511)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 1908965) (lf 3408249)) (node (lf 1368103) (lf 15906480331) (lf 64329148555315) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 123159932829786) (lf 5033287691) (lf 5033287691)) (lf 3288719377) (lf 118761350283414) (lf 3178789)) (node (lf 12282224791) (lf 33539064487979) (lf 139103322218653) (lf 3342675)) (node (lf 720663361889681550) (lf 1646791) (lf 1908841) (lf 3441023)) (node (lf 3288670247) (lf 52232104501263) (lf 8389566579) (lf 133051511095326))) (node (node (node (lf 43433863667727) (lf 15705350250) (lf 43433863667727) (lf 43433863667727)) (lf 32439150206995) (lf 123709622395033) (lf 3440943)) (node (lf 1269787) (lf 102816283967642) (lf 1843297) (lf 3539297)) (node (lf 2214830105) (lf 15638077641) (lf 1630361895557480490) (lf 15369109520)) (node (lf 58827831894059) (lf 5436465225) (lf 25233784920) (lf 11677491246))) (node (node (lf 114908697043081) (lf 4094074931) (lf 120960977617098) (lf 3277117)) (node (lf 120407194837147) (lf 103916399599773) (lf 1013430876934635680) (lf 3244397)) (node (lf 123705863938201) (lf 129206509478091) (lf 110016824868412175078228012) (lf 15369175064)) (node (lf 4094042157) (lf 1008921229187940496) (lf 139104664395965) (lf 15369420854)))) (node (node (node (node (lf 1368215) (lf 15435874371) (lf 1368215) (lf 1368215)) (lf 97318524510375) (lf 16443416787) (lf 3211535)) (node (lf 116560313385109) (lf 101167352135846) (lf 123709890977997) (lf 3244363)) (node (lf 8117414155484147122316) (lf 1745101) (lf 57731273482311) (lf 3506553)) (node (lf 56628540203047) (lf 14027432077) (lf 1666395641519816754) (lf 10603487262))) (node (node (node (lf 42333143965709) (lf 128657491050586) (lf 42333143965709) (lf 42333143965709)) (lf 3288670225) (lf 6510288981) (lf 3309861)) (node (lf 48930482233367) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3473755)) (node (lf 87421510402190) (lf 15503843527) (lf 7047274569) (lf 83572547584016)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 8389566549) (lf 12482723875))) (node (node (node (lf 13892722831) (lf 16913309820) (lf 13892722831) (lf 13892722831)) (lf 63225610002451) (lf 51133398278219) (lf 3277107)) (node (lf 50029859676187) (lf 4094124061) (lf 12986944728738600517712) (lf 3359079)) (node (lf 6509830173) (lf 8560262142083443769480) (lf 129758144512202) (lf 138548129792016)) (node (lf 90068884532266470469812234) (lf 6510223437) (lf 68727329366077) (lf 11677769774))) (node (node (lf 7674638247921714299016) (lf 12416622771) (lf 120410617757850) (lf 3440961)) (node (lf 119857371906203) (lf 1135011022429913260) (lf 106994141352965631956762658) (lf 3457393)) (node (lf 319523) (lf 128656686547147) (lf 1135037413930598604) (lf 138548666662936)) (node (lf 11611234445) (lf 12470404363979179180050) (lf 2064608) (lf 138550679928886)))) (node (node (node (node (lf 22541666230281) (lf 119860592590926) (lf 22541666230281) (lf 22541666230281)) (lf 96768768688270) (lf 16443482325) (lf 3375389)) (node (lf 30238650343447) (lf 100617260679318) (lf 121510733455517) (lf 3440975)) (node (lf 17044242358287) (lf 1630279) (lf 1612345848116068390) (lf 3375485)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 112161729937549) (lf 15369764960) (lf 112161729937549) (lf 112161729937549)) (lf 97318524493969) (lf 5973286937) (lf 3309863)) (node (lf 119309428007061) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3211615)) (node (lf 2214846493) (lf 5973286983) (lf 128108608430249) (lf 95667175669776)) (node (lf 15637815465) (lf 936862535504150670) (lf 139104664576213) (lf 15033172003))) (node (node (node (lf 11745353871) (lf 133056611369066) (lf 11745353871) (lf 11745353871)) (lf 102816619602099) (lf 12765570287955625001034) (lf 3424567)) (node (lf 50029859659795) (lf 4094074909) (lf 12986944727638820388896) (lf 3506535)) (node (lf 6509830161) (lf 58829979639883) (lf 129207784521898) (lf 95667712540696)) (node (lf 129205167055019) (lf 6510223377) (lf 1711436585663037500) (lf 133052584837166))) (node (node (lf 3422724115) (lf 12685090997) (lf 68725987057755) (lf 3547567)) (node (lf 85835946946058649289785356) (lf 175925887369248) (lf 133056343867619) (lf 3359091)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 7315726385) (lf 100066027552796)) (node (lf 15906250925) (lf 133605361361107) (lf 3227907) (lf 123157785346106))))) (node (node (node (node (node (lf 1171593) (lf 133053390143546) (lf 1171593) (lf 1171593)) (lf 26941189349415) (lf 6241820755) (lf 3350935)) (node (lf 5570256915) (lf 16443154581) (lf 53332555767837) (lf 3342661)) (node (lf 121506572230805) (lf 680003) (lf 893029) (lf 3342709)) (node (lf 1876141) (lf 7315628109) (lf 202317387923504) (lf 123155772080156))) (node (node (node (lf 110511187435657) (lf 128656685744206) (lf 110511187435657) (lf 110511187435657)) (lf 3288719405) (lf 14497235142) (lf 3473695)) (node (lf 12282175639) (lf 101717040758936) (lf 123709890928797) (lf 3195219)) (node (lf 88521357615247) (lf 127007486189767) (lf 1044962122311188646) (lf 3359103)) (node (lf 15503581351) (lf 52232104534087) (lf 1099011914909499570) (lf 15369224222))) (node (node (node (lf 43432789811215) (lf 15435874405) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 15101272217) (lf 3309867)) (node (lf 7969822186296669536392) (lf 103366643826858) (lf 6376087583) (lf 3473761)) (node (lf 53328528793617) (lf 14564270279) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 1400875) (lf 53331750412365) (lf 206715971502168) (lf 16912449571))) (node (node (lf 44532435656719) (lf 133053122248883) (lf 121510733439131) (lf 3473723)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 123709622460577) (lf 3457387)) (node (lf 123705863954585) (lf 99740291179273090748661770) (lf 68726792478797) (lf 119856968712216)) (node (lf 4094009387) (lf 123709085573265) (lf 16980549821) (lf 119858981978166)))) (node (node (node (node (lf 1237135) (lf 15033172035) (lf 1237135) (lf 1237135)) (lf 1360113478899417102) (lf 6241820693) (lf 3514795)) (node (lf 10182981059645284720658) (lf 170427993604118) (lf 68725718556701) (lf 3342663)) (node (lf 8117288054694580748428) (lf 1679561) (lf 1941733) (lf 3424633)) (node (lf 30239724216359) (lf 13758980237) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 14630559834) (lf 2885902347) (lf 2885902347)) (lf 401455) (lf 14497136790) (lf 3195173)) (node (lf 1302679) (lf 33539064487963) (lf 139103053717661) (lf 3178841)) (node (lf 87971601793174) (lf 15503794375) (lf 860263) (lf 3473791)) (node (lf 7046832169) (lf 12322848423588720623686) (lf 7852679253) (lf 138549069316126))) (node (node (node (lf 9961593105863934074890) (lf 16241279077) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 63225878454323) (lf 1008925627771322520) (lf 3457327)) (node (lf 17044376608787) (lf 1548349) (lf 53332555800657) (lf 3162467)) (node (lf 53328528777241) (lf 15638143177) (lf 130307900334283) (lf 126453501706256)) (node (lf 58827831861259) (lf 6510223439) (lf 206715971502168) (lf 113261375242286))) (node (node (lf 114910844690577) (lf 7852171315) (lf 120960977617050) (lf 3350935)) (node (lf 120409073885339) (lf 139100906021037) (lf 1859683) (lf 3285391)) (node (lf 123705863938193) (lf 129207314784459) (lf 139104127639757) (lf 126454038577176)) (node (lf 7315267629) (lf 1728595) (lf 1139544861982818492) (lf 126456051843126)))) (node (node (node (node (lf 1630359) (lf 15704342595) (lf 1630359) (lf 1630359)) (lf 792729753094504590) (lf 14295916693) (lf 3244303)) (node (lf 116560313417877) (lf 101167352135830) (lf 139103322218715) (lf 3293515)) (node (lf 8117414157133615890572) (lf 1876173) (lf 57731273482279) (lf 3539321)) (node (lf 10846928735012546469922) (lf 15906611405) (lf 1666395641519685682) (lf 95668115193886))) (node (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 401449) (lf 5973385241) (lf 3326245)) (node (lf 101715094462613) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3490139)) (node (lf 1318945) (lf 1892551) (lf 7047274537) (lf 85771570872336)) (node (lf 15637749927) (lf 114912858300615) (lf 8389566517) (lf 548899))) (node (node (node (lf 96217938927759) (lf 128658296356966) (lf 96217938927759) (lf 96217938927759)) (lf 63225878437907) (lf 51133398278171) (lf 3391797)) (node (lf 50029725442067) (lf 8389107771) (lf 12986944728738600517664) (lf 3408231)) (node (lf 2214797329) (lf 1663051) (lf 129758144512170) (lf 85772107743256)) (node (lf 102816082665643) (lf 5436448785) (lf 68727329235005) (lf 15369355310))) (node (node (lf 7674638256168252850316) (lf 12685058227) (lf 1810525) (lf 3473729)) (node (lf 119859250954395) (lf 4094042145) (lf 106994141370980030466244642) (lf 3482023)) (node (lf 352291) (lf 128657491853515) (lf 1135037413930598572) (lf 86871887822876)) (node (lf 15906218155) (lf 12470512450370236071954) (lf 3162371) (lf 12482797626)))) (node (node (node (node (lf 10268844169) (lf 123159127523406) (lf 10268844169) (lf 10268844169)) (lf 96768768655502) (lf 14564352199) (lf 3522845)) (node (lf 30238650327059) (lf 101717107974297) (lf 139103053766861) (lf 3457359)) (node (lf 10551960966121102983190) (lf 56630151028807) (lf 1612345298024710182) (lf 3391869)) (node (lf 12282306727) (lf 1695823) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 112161730035853) (lf 126458870415456) (lf 112161730035853) (lf 112161730035853)) (lf 97318457409704) (lf 12691792317210304249880) (lf 3424553)) (node (lf 119307817394313) (lf 103916399648939) (lf 6510338139) (lf 3318163)) (node (lf 18144022437905) (lf 7047028807) (lf 128108407095464) (lf 100065222246416)) (node (lf 12416524425) (lf 114363102478478) (lf 139104664576181) (lf 1876003))) (node (node (node (lf 13892837519) (lf 138554169589866) (lf 13892837519) (lf 13892837519)) (lf 133602945179827) (lf 12765570287955625000986) (lf 3473719)) (node (lf 32437673615371) (lf 8389107765) (lf 15101305049) (lf 3539303)) (node (lf 88521357631641) (lf 50033081278475) (lf 1941613) (lf 100065759117336)) (node (lf 102266259734699) (lf 123709085573325) (lf 1711436585662906428) (lf 138550143057966))) (node (node (lf 1812127763) (lf 12416622741) (lf 53332555816989) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 21475229728) (lf 133056612303075) (lf 3391859)) (node (lf 1417385) (lf 6241755211) (lf 7315529777) (lf 102265050841116)) (node (lf 12684992653) (lf 16309248211) (lf 3260675) (lf 12483076154))))) (node (node (node (node (node (lf 1237129) (lf 138550948364346) (lf 1237129) (lf 1237129)) (lf 26941189349391) (lf 7852433491) (lf 3416479)) (node (lf 5570453523) (lf 1499191) (lf 68725987057741) (lf 3162439)) (node (lf 121506572230797) (lf 811075) (lf 958565) (lf 3252619)) (node (lf 1876149) (lf 14027432139) (lf 202317119488048) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 118761350283414) (lf 3490079)) (node (lf 1253527) (lf 101716906541208) (lf 139103322218701) (lf 3277139)) (node (lf 88521357582479) (lf 13893181639) (lf 127558852591782) (lf 3383707)) (node (lf 15503646887) (lf 43435743043599) (lf 133605831098546) (lf 126454441230366))) (node (node (node (lf 43433863553039) (lf 15436914790) (lf 43433863553039) (lf 43433863553039)) (lf 32439284441139) (lf 14564270233) (lf 3359023)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 6375989279) (lf 3490145)) (node (lf 6509830175) (lf 15638012103) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 32438747504683) (lf 5436465229) (lf 25233883240) (lf 100067235512366))) (node (node (lf 114908697059469) (lf 133053390684339) (lf 121510733373595) (lf 3506491)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 15101272225) (lf 3506539)) (node (lf 123705863954577) (lf 99740291233316286277107722) (lf 8389501005) (lf 123155503644696)) (node (lf 3020251149) (lf 123709085556881) (lf 16980484317) (lf 123157516910646)))) (node (node (node (node (lf 1368207) (lf 827459) (lf 1368207) (lf 1368207)) (lf 1360113478899384334) (lf 14564368595) (lf 3547567)) (node (lf 99516339658901) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 8117414157133615939732) (lf 1745097) (lf 2007269) (lf 3449251)) (node (lf 56628003282983) (lf 14832771277) (lf 63228563054643) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 15369715802) (lf 5033517067) (lf 5033517067)) (lf 3288719377) (lf 14094483606) (lf 3227941)) (node (lf 12282224791) (lf 33539064422427) (lf 139103053652125) (lf 3359067)) (node (lf 87971601793166) (lf 15503843527) (lf 7047274569) (lf 3506559)) (node (lf 10920940892388331929608) (lf 12322848423588720623630) (lf 7852679221) (lf 11677319203))) (node (node (node (lf 10671497359) (lf 16242221170) (lf 10671497359) (lf 10671497359)) (lf 32439284424723) (lf 1794139) (lf 3506479)) (node (lf 17044376608779) (lf 4094124085) (lf 53332555800609) (lf 3309923)) (node (lf 2214830097) (lf 14564270217) (lf 130307900137643) (lf 128652524994576)) (node (lf 90067113590792198824411146) (lf 53331750412305) (lf 2072701) (lf 119858445107246))) (node (node (lf 6493974569610265067656) (lf 7852236853) (lf 120960977551514) (lf 3375425)) (node (lf 120409073901723) (lf 139100906021021) (lf 63229100089443) (lf 3375473)) (node (lf 123705863905425) (lf 129207314800843) (lf 139104127639725) (lf 128653061865496)) (node (lf 11879686315) (lf 63228026200147) (lf 3129438) (lf 128655075131446)))) (node (node (node (node (lf 1630375) (lf 16241279043) (lf 1630375) (lf 1630375)) (lf 96768768688294) (lf 14832836821) (lf 3178773)) (node (lf 1237015) (lf 828762948696850582) (lf 123709890977949) (lf 3359055)) (node (lf 1302559) (lf 1876181) (lf 1612345848116297798) (lf 3187075)) (node (lf 10847144907794660253730) (lf 14832738445) (lf 1666395090623021106) (lf 100066161770526))) (node (node (node (lf 112710479126669) (lf 138553095848026) (lf 112710479126669) (lf 112710479126669)) (lf 401425) (lf 6510288969) (lf 3162407)) (node (lf 119309428007063) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3539291)) (node (lf 18144022470681) (lf 1646665) (lf 860233) (lf 86871082516496)) (node (lf 12416589993) (lf 114912858300559) (lf 7852433461) (lf 13825064995))) (node (node (node (lf 113810124972175) (lf 133056342933606) (lf 113810124972175) (lf 113810124972175)) (lf 92484965266054652776169490) (lf 51133398212635) (lf 3359031)) (node (lf 50031738724379) (lf 68723570860085) (lf 12986944728738600452128) (lf 3424615)) (node (lf 53328528744465) (lf 50033081294923) (lf 129758144315562) (lf 86871619387416)) (node (lf 129204361732267) (lf 6510223433) (lf 68726792364093) (lf 126455514972206))) (node (node (lf 7674638256168252850312) (lf 12148170901) (lf 53332555817045) (lf 3506497)) (node (lf 119859250970779) (lf 21475328048) (lf 133606435250403) (lf 3506545)) (node (lf 417827) (lf 128657491869899) (lf 1067481769849749676) (lf 10469269532)) (node (lf 12685025453) (lf 14698586323) (lf 3187075) (lf 113262180548666)))) (node (node (node (node (lf 11342585993) (lf 13825253454) (lf 11342585993) (lf 11342585993)) (lf 96218677297294) (lf 14564352151) (lf 3359007)) (node (lf 10671562903) (lf 101717107875993) (lf 121510733389981) (lf 3490127)) (node (lf 10551960966121102983182) (lf 1468216364308684866) (lf 127008828350631) (lf 3416479)) (node (lf 127005875314855) (lf 44535523139655) (lf 134156727894226) (lf 119857371365406))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 97318457409680) (lf 15101272277) (lf 3162411)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 6510338127) (lf 3375457)) (node (lf 2214846489) (lf 5973352521) (lf 1925227) (lf 102264245534736)) (node (lf 15637881001) (lf 114363102445710) (lf 1103514964915290292) (lf 15435874339))) (node (node (node (lf 13892968591) (lf 138554706460786) (lf 13892968591) (lf 13892968591)) (lf 133603213615283) (lf 12765570287955624935450) (lf 3522871)) (node (lf 50029859659787) (lf 4094009373) (lf 15101305041) (lf 3359083)) (node (lf 88521357631633) (lf 58829174300683) (lf 8389501035) (lf 102264782405656)) (node (lf 128654538801323) (lf 114912858316945) (lf 1711436585126035516) (lf 102266795671606))) (node (node (lf 3422740499) (lf 16443187381) (lf 68725718605909) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 175925887369248) (lf 1876069) (lf 3424627)) (node (lf 1482921) (lf 7315497035) (lf 7047094321) (lf 10469531676)) (node (lf 15906349229) (lf 133055538430163) (lf 3285391) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f42430c3fd0849 0x15aa431c747045e 0x8b439d48658a0a 0x12fc1d64867846e) (w 0xc1c28b4869879a 0x5e428c486b8602 0xd2418c486d82e6 0xf041df836b10df)) (q (w 0xf041a183bc90e3 0x21d6053842c90e7 0x21de1b583190646 0x1b4a43cc8670b0d) (w 0x21ee33786d38e4e 0x19bc43ec7270c3d 0x2206387864a90ff 0x14b441e48838dae))) (q (q (w 0x221e21c876c910b 0x472444c7270cdd 0x183c33c488b81c2 0x20f2446c2fd0cf3) (w 0x183433b4887910e 0xb1a447c62705fa 0x1c3c38648918196 0x171c44ac6731127)) (q (w 0x1ccc0a3823705fa 0x225e29684390eae 0x2266386870f0de1 0x8dc2e3889b8b0e) (w 0xf8c44b8747110a 0x14a41df88870786 0xc64009800d015a 0x16642a9836b10ee)))) (q (q (q (w 0x10c41988425085a 0x17842f885a90a1e 0x8dc17e48978b76 0xf8c09f8747113b) (w 0x3405683bf0f42 0x228607087fa913f 0x227e1b5889f0631 0x166421283490899)) (q (w 0x17842f885530772 0x143c44f48a38b76 0x229e27b8520914b 0x22a62f8852b110a) (w 0xefc455c00d0859 0x22be1a5834d115b 0x14c3e888670419 0x10b4438803f00be))) (q (q (w 0x17842aa81c5114a 0x19cc38486110c8e 0x22a42e6870d0c12 0x17c444b87670b52) (w 0x2296451850f0b76 0x22942cc889f085d 0x173438686090ce6 0x16a428787671146)) (q (w 0x22a42f888970b76 0x2296053842e913f 0x21dc454c4470631 0x22942cc855306d6) (w 0x21de2dd85e10a1e 0x1c24452c7270c8d 0x14b42e2820d1163 0x1f5a459c76d0eb6))))) (q (q (q (q (w 0x1c3410685cd0a5a 0x19cc30886090c8e 0x22cc0ac82fd0cde 0x21f438448b390ce) (w 0x17c02988b2916b 0x16a42878871007e 0x1c3438786c29167 0x136245cc4d9116f)) (q (w 0x161a45dc1470982 0x1e9c39b852d046e 0x22f636186f11176 0x1e9c2e6c52d0b99) (w 0x20c40708800917f 0x47406582c70b9a 0x22ec35f86110c3e 0x1c3445f81470982))) (q (q (w 0xf0c1f188bd0c12 0x25c00380ad06a6 0x16a42cd88b3085a 0xdbc44f88970bca) (w 0xdac18c88af0a42 0x21dc451850f0b76 0x17862f08555038a 0x1094217800d10e1)) (q (w 0x16ec28785e10c3f 0x1c3643e86be8bc3 0x17ba438c8bb0242 0x21de306872f8e5e) (w 0x227e09088978c4e 0x228e30887250bdd 0x1c9c38448af8e12 0x17842cc861e9167)))) (q (q (q (w 0x17322f0c5bb0a1e 0x1afa30fc8bd1126 0x1c3445d48bd8e4e 0x1afc39387248e1b) (w 0x230626c88bf8bde 0x173428b86d30e11 0x1c9c33048c38a5a 0x1a0c35e8632918b)) (q (w 0x1722463c30b02f6 0x182c36c48c9915e 0x1c36386811c9197 0x191a2f0c3310bc1) (w 0x22cc32b48cd9112 0x233e1b7846a9167 0xd2c468c1b50a79 0xcbc29485210772))) (q (q (w 0x235645785c691a7 0x215446bc52d0b52 0x20fc25e850f11a6 0x171a469c5f10bc2) (w 0xff423548d98a5a 0x178c469883311b7 0x341df48d38bc2 0x237e1c3886e91bb)) (q (w 0x10bc00688e1877e 0x143c19888e3884a 0x2152472c8d30b76 0x14a421883db0c3e) (w 0x174007842d0e9e 0xe1c1df800d00a6 0x239e39386ee8c3f 0x17bc2c388e98e4a)))))) (q (q (q (q (q (w 0x187c1ba48eb8a5a 0x234c47283fd0662 0x17842f8883f0b52 0x1ea40ad88708c3f) (w 0x11341ef80a30e9e 0xf0c1a484bd0632 0xf041dc8833007e 0x10c404b88e308d6)) (q (w 0x16641978425085e 0x178441f861f09f2 0x16ec2f185f10a1e 0xf7c1f183188bc3) (w 0x18a630786288c3f 0x15ac34087070dd5 0x76c10f456b8616 0x234e0c9820a90e3))) (q (q (w 0x1bba471c1a10531 0x98416248e5914a 0x23be11682fc91db 0x23c632686f50c49) (w 0x23ce17c82d30f05 0x23d63ca81db0f31 0xf0247bc0e1023d 0x14b443c48e191c2)) (q (w 0x12f4260879e90f3 0x20ac26287a091f3 0x72c10648f991f2 0x23f63ca879911f7) (w 0x23fe0a381430e8d 0x149a480c66f05f9 0xf941df4903834a 0x241e0b38130920b)))) (q (q (q (w 0x167a484c0af0265 0x242e1fc84290832 0x1702486c2d505ed 0xb5c2ed490f84fe) (w 0x14e42c149118b6a 0xd2421649138452 0x22642c149158686 0x157c29689178b96)) (q (w 0x23c6478811e9233 0x47c448c2cd1121 0x182c337862505f2 0x191e323864d0c22) (w 0x83a48dc8c50cdd 0x1934107491d8c96 0x189609086250c16 0x1dca48fc1a30a45))) (q (q (w 0x28c09649218be2 0x249605181309247 0x249e05184470181 0x19dc494c6c90d8d) (w 0x1a7637a869c9257 0x193c34fc6c90d3d 0x24be304865a925b 0x24c638e871f0ce1)) (q (w 0x1c9c357493385f6 0x199a49bc6bf126b 0x1c7c33146678c1a 0x199e33386b49273) (w 0xc6249dc15d1245 0xcbc1dc493d87c2 0x25062f887ac927f 0x17ba49ec4931279))))) (q (q (q (q (w 0x128c18c49438e56 0xda423744a3894e 0x110445444a7893a 0x25161ee83189153) (w 0x251e41d84bd105d 0x17224a4c7270cad 0x2524337494b912a 0xad24a7c28d129b)) (q (w 0x24bc3114951848a 0x255637a872c92a7 0x83c326c5ef0c9a 0x1946307865092af) (w 0xc624acc1a30535 0x1c7c38e495b893a 0x1836306862692bb 0x19bc30886610569))) (q (q (w 0x4ca330c2fb0c4f 0x17fc329495f80c2 0xc2a12cc63104b2 0x214c0c445ff8cfa) (w 0x5ec302863492c3 0x18d628785a08c0b 0x22fc26b49638a12 0x259e0ed855692cb)) (q (w 0x15524b4c9390cb1 0x1c9c34b496b89ee 0x1ac24b6c6bf0d2f 0xcbc1df496f8e3e) (w 0x196e440865a92e3 0x1e5234dc70f0d35 0x87a440c7cd098e 0xb4c3c849738346)))) (q (q (q (w 0x2224392497585aa 0x1f72444c5ef05f6 0x146a4bbc77905c6 0x223c09049798a5a) (w 0x20f426087a692f7 0x25fe27787a892fb 0x13bc41f49818f56 0x260426088411307)) (q (w 0x261e13b8094930b 0x26263d284c11075 0x167a4c5c49f0219 0x1bca4c6c5090a1e) (w 0x26462c3898f8c16 0x1e1442184811055 0xc3c18983ea9327 0x265e39386de932b))) (q (q (w 0x22642e549998e12 0x5fc151499b8b02 0x8ac17e42a3854a 0x1bfe38786fe854b) (w 0x1bea36fc8e70dbd 0x267633788e78e4e 0x4b24cfc331077d 0x60c15049a182ba)) (q (w 0xcc400c49a382fa 0x24c649882f8934b 0x64c41849a78bba 0x265c38d49a98fca) (w 0x26b647386ee9357 0x26be37e871f0cb1 0x7144d8c2450589 0x136e45b84da9367))))))) (q (q (q (q (q (q (w 0xefa4dac1bf06a5 0x9ec16349b78786 0x257438549b984e6 0x26f62e385d91377) (w 0x20aa313c62705f1 0x17d24dfc81d0986 0xc31589c18e2e 0x16b42e449c382f6)) (q (w 0x3bc0278744938b 0x272621c85c8938f 0x1bf24e5c2cd058d 0x239c38446fd8e3e) (w 0x273e4d7828a939b 0x16ac3d649d18b26 0x83446682fa93a7 0x17dc2fa8002919b))) (q (q (w 0x184432b828a8beb 0xefa2fbc709048a 0x16ac2ca4657802a 0xa3445985ca93ab) (w 0x275e0f781e09167 0x2766331871f0c91 0x209a4edc91b056d 0x1f8a4eec841097e)) (q (w 0x210a4efc7e7097e 0x11b24f0c829097e 0x12fc40d49e381de 0x109a4dfc9bf097a) (w 0x94415d44278636 0x183e307866893cb 0x136c4e449e793ca 0x64c28e44db8872)))) (q (q (q (w 0x13ee28484fa93d3 0x19724f5c05d0261 0x15742aa49ed8c16 0x27c61b783c093df) (w 0x27ce1ed822f0b0d 0x19d24fac52d0b95 0x13043ce460b8c16 0x131c3d049f7897e)) (q (w 0xdbc4fbc9f7103a 0x71410f49f991f2 0x27f6169862693f7 0x1bca4ffc1db0435) (w 0x161417e860b8c16 0x28064b482888de7 0x1d9a501c25113f9 0x1e5a502c7570982))) (q (q (w 0x165a503c7e70982 0x12644ad4a0984a2 0xa2a505c46b12b7 0x1e524a6c2f9129a) (w 0x1ea2506c7d10982 0x1b92507c83f0982 0x19963328a118dea 0x284e0f881f70435)) (q (w 0x1b6250ac1b10435 0x27b628e828913da 0xada50bc2510569 0x1b82332c5490cca) (w 0x183c1594a198e3e 0x27cc472820c9437 0x1744ef48e5845e 0x287e02e89be943b))))) (q (q (q (q (w 0x288641e84bf1045 0x19f4351c7170d45 0x19f438b868e9447 0x20a21b1c30b06c6) (w 0x124449e468f8b56 0x289629585ca927b 0xc62513c55f0bbd 0x10bc2148323087e)) (q (w 0x110c191842c9453 0x28b600783be9457 0x1b5c2a583a50a39 0x192c30386090dc2) (w 0x13bc0e582110c92 0x181e2738130874b 0x1612304c3fd08e5 0x1c3c36b46498abe))) (q (q (w 0x28be273812c8dc3 0x11ba518c32f0781 0x124c18c4a338926 0x28de249846a946b) (w 0x28e60098017085d 0x10a451dc4170631 0xef251ec38f122a 0x5c1dd4a3f80c2)) (q (w 0x5c2164a41801e 0x29161a284289487 0x90a523c38908d9 0x10fc2164a498306) (w 0x10fc22183189497 0x293e198842e949b 0xa9a528c2450535 0x27342ca4a5382fa)))) (q (q (q (w 0x164252ac5ab0b92 0xc6237dc6110df6 0x124451a4a578822 0x2966270812c946b) (w 0x8fe120817d047d 0x1092120c9690515 0x28442a44969876a 0x25161f0894494b7)) (q (w 0x20ba52ec0610781 0x90252fc8210986 0x177a120c9e504a2 0x19f2308c6110e36) (w 0x19f618580031382 0x2706123824f1385 0x29863f284c30fc5 0x298e3b184c30ec9))) (q (q (w 0xa6a532c4ed0b41 0x27644f24a6784c2 0x29a613082ca93b3 0x13e2535c167025d) (w 0x12fc41f44f98a12 0x12fc3e84a6d904a 0xc4c25b4a6f8f9a 0xf6c26c44b5896a)) (q (w 0x1bde36486f6896f 0x11ba538c3fd0851 0x21d2539c49d06da 0x106c2cf4a759152) (w 0x1986169866094ef 0x10ba53cc36f0771 0x10c39e4a45948a 0x9640bd4a7b8f8e)))))) (q (q (q (q (q (w 0x291e523847284b3 0x13ea53ec2610b4d 0x1c7c310451f8a3e 0x29fe2d588c88c43) (w 0x1ca2540c8bf09a9 0x17bc22d8a8392de 0x2a1e25e847b150b 0xd5e1ab835d0cf9)) (q (w 0xd761a583430a4d 0xbe233ec37308d5 0x166c2df4a8985c6 0x252c17c4a8b84f2) (w 0x152c15885969297 0x184630886ae8563 0x157c2a246af88b6 0x188631086b0951b))) (q (q (w 0x112622584490631 0x112e1ad80d308bd 0x1ac637286f50d65 0x172a372c0d10239) (w 0x1bd629684391172 0x4e639981390ea9 0x22e603c800500e9 0x87a547c32f085d)) (q (w 0x24dc26a4a15942a 0x154a549c45d1523 0x2a5e1b58a958ada 0x15c54cc1630261) (w 0x1bde37b86c69537 0x14c454ec2350b05 0x1a0c35e863302f6 0x102c13782e10616)))) (q (q (q (w 0x1bbc38d85d90bbe 0x2a7e13085a08a63 0x1602550c2dd05f1 0x2a72297c52f07ae) (w 0x28c54d4a9d8a72 0x2a8e1fe87ce9537 0xeb2552c2450b45 0x2a924b6c4d912da)) (q (w 0xb1c3e44aa78b52 0x2aae1e685809553 0x1352556c3c909b1 0xf3426c4aaf8872) (w 0x17bc39287270d7e 0x225e44b888a9563 0x17ba559c6c109a9 0x122c5404ab58e52))) (q (q (w 0x2ae61778778956f 0x2aee0ce829f0531 0x1ca255ec47b1501 0x17bc38ec71d0e3e) (w 0xc2a55fc5d90e53 0x1c6c2ed46858d0a 0x148400b85229583 0x15e40be853d1587)) (q (w 0xc4c27b859f0b76 0x21de43b86b4958b 0x145c2f789550db1 0x1cb42f746d98a5a) (w 0x1b6636c87d68e5b 0x266a4aac5f10fb9 0x134a4cdc52d079a 0x1de245ec725117a))))) (q (q (q (q (w 0x183c3984ac78902 0x1602564c5ef0576 0x2a22565c5cd1132 0x19ec32f4acd8cf2) (w 0x17bc14587310cbf 0x109400a8428959f 0x2b4e0ac8a8095a3 0x2b561de80110771)) (q (w 0xcc456bc00d0781 0x266c3e84ad9949e 0x2b642188a4d0f9a 0x157418987d515a2) (w 0x1c742ed499b8fae 0x1064568471d8bde 0x153456ec59f15b7 0x105c568499b9336))) (q (q (w 0x1f22570c46b15bf 0x2b144cd4ae3858a 0x10c4568499b8faa 0x134c2978530958b) (w 0x1c9439386bf0dde 0x1f4c3d787cb0bde 0x10c42124ae58fae 0x1f341e68ae495cf)) (q (w 0x2ba6058829495cb 0x10a2575c71f1569 0x1c9c38485cb0862 0x17bc5678725012e) (w 0x442576c52d0f8e 0x3843bc879502be 0xad443384810196 0x1c6c33485830bbe)))) (q (q (q (w 0x1cc4393867b0dde 0xbcc16a85ef0e4a 0x2bb412e82610f92 0x1f5c1cc82450a5a) (w 0x2b543e684c30fba 0x15b41ca83910ae2 0x266c3ea83190716 0x22bc2e646698aba)) (q (w 0x19a446b85a295db 0xe2c56a87cd0986 0x266c18c87d70722 0x11ac3e746698faa) (w 0xc641ca838b0cd2 0x1702334c7d51336 0x235e2cf85a704f2 0x15b43348aef89ee))) (q (q (w 0x19a63ea899b0632 0x266e2ae8ad515c9 0x1174572c93709ad 0x2b8a578c0e1028e) (w 0x266a571c2cd05aa 0x15b41c887dd08f6 0xc624cdc4bd06f2 0x1f544cd8af387f2)) (q (w 0x2bca4cdc7d10cd2 0x19a43ea899b0716 0x17ba4cdc6691546 0x13c09848e991d2) (w 0x22be45785ca9547 0x5bc3ad4af58862 0x2be638485ca95ef 0x2b1a57dca430535)))))))) (q (q (q (q (q (q (q (w 0xcfc433853102da 0x1bbc57c85810b06 0x13ac2f787250e4e 0x2b543e684c315ea) (w 0x1ebc3e583fd0f9e 0xde43eb852d0fa6 0x15b41ca83910fba 0x266c334855d0716)) (q (w 0x15b633487d515e6 0xa62334c52d0a2d 0x67c291499b836e 0x1a06340830a958f) (w 0x14a257ac3330a51 0x198a468c52111a2 0x2bae15b866395d6 0x13dc57cc33511a1))) (q (q (w 0x1cea2b6c7d50ada 0xdac56c4afd82b6 0x2c0600e807095ff 0x1f3c51bc36d146d) (w 0x2c1627685169607 0xc62583c0e108bd 0xc2a584c7d515fe 0x1c4c2e546838d06)) (q (w 0x14b426986c70d92 0xdb423546c7879a 0x1b1c23a847b0f9e 0x1f345378ad10862) (w 0xc643eb87d11612 0x13b42cf46c78faa 0x1b5c2e685170b52 0x1cac393870f0e12)))) (q (q (q (w 0x22ba389c52d0e4a 0x2c0c3eb852d0986 0x2bfc3e68ad10862 0x1b1e3ea83190d8e) (w 0x12f43eb87130bdd 0x228c35f88ba8e27 0xc6c21780a30f2a 0xf34218844d0e26)) (q (w 0x12f458487cd15a2 0x52c17c47138fa2 0x1f742f887128e4b 0xdb450547138d8e) (w 0x1c9c38987ce8e4f 0x1f5418c86c70fba 0x1c4e0f6856a8d8f 0x2a8a393c8bd0bdd))) (q (q (w 0x1e5439d872b815a 0x22ee09a814702b6 0x3840698ab90f91 0x288e511830a917b) (w 0x2b4235ac6c90d69 0x2ae653786c9887e 0xad257fc3710aa5 0x1b2436346638cc6)) (q (w 0x2c2633487d69607 0x22a43ad81591579 0xc4c3ea8ad10862 0x2c0e58187d10d8e) (w 0x5642e5889505f1 0x22a42f6875b059a 0x14b45688431082e 0x1f742dd85f10fa2))))) (q (q (q (q (w 0xc4c2b687d51606 0x1b5a581c7d70d8e 0x1a6e58488690d36 0x2b43ca81410e19) (w 0x1a6c18d842f012e 0x11b43ad83550196 0x10c420b88a908d6 0x1f543e68ad1079a)) (q (w 0x1f3c36487d10626 0x167c27686c71606 0x1b5e1b78ad88d37 0x2b6c58187cf0d36) (w 0x1b5c3e7469b8d8e 0x2ae436487d1097a 0x117234dc6c70d36 0x2a0c22e46c78196))) (q (q (w 0x7c40ee46d78bde 0xcbc2124a83857a 0x13dc3ea8af89573 0x146234dc69b15b7) (w 0x11408f4b038316 0x2c2e18d83b09613 0x243a2dfc50f0b7d 0x143c2e0490f8a1e)) (q (w 0x15de28685768b83 0x15e229ec50b0a79 0x14342b945798a1a 0x15d628685748ae7) (w 0x2a2a50fca1f11f1 0x5d40e84a8b8a1e 0x16e628385b883a3 0xd9a190c3010641)))) (q (q (q (w 0xc0c1b243678606 0x74e0ba81d286cb 0x65212bc17704ad 0xc141f9419582e6) (w 0xfd618283f487e7 0x65a0e7c175039d 0xc0418f419782e6 0x13ce0bc84f2863f)) (q (w 0x13d2278c17909e1 0x287450344f582f2 0x222e262888a943b 0xd5a55dc0a51575) (w 0x12fc4b643578606 0x2af625e8abc92db 0x2a4a386c4c10e19 0x18040014a93897a))) (q (q (w 0x180e30180028c03 0xa2fcc5f90005 0x17f400145fb8bf6 0x17f6315817a8007) (w 0x5ea315c62d02f5 0x18c40bd462d8c5e 0x5ee319817a8c5f 0x9c20d7c63d035d)) (q (w 0x19fc18542718caa 0x132635d84c88617 0x9c22f7c7310bdd 0x1c3c0d742718e3e) (w 0x187633d861c835f 0x1a1a318c7170d99 0x1c5c31b46338e2e 0x18f638b863e8c6f)))))) (q (q (q (q (q (w 0x1a4231fc7190c81 0x1c6435246418e32 0x17e638c85f88cab 0xc2a315c7190c55) (w 0x1c1c2fd430b8e32 0x18b6383862c8bf7 0xa33dc7070d01 0x1bb431740038dda)) (q (w 0x19fe35e868a8c5f 0x1aa2340c6bd0d29 0x1af430046878d7a 0x1a0e35e86828c03) (w 0x13ca301c66d0c05 0xc1c27844f3860e 0x13d618384f489e3 0x13c2279c50109e5))) (q (q (w 0x140427a44f18a02 0x13f628484fc89eb 0x2bca336c4131515 0xef2345c69b0faa) (w 0x1e541ee836b00ba 0x1a4626184c50f9a 0x1a561e183e710f1 0x5ac08982770125)) (q (w 0x13ac24080cb0ef2 0xe2422d84611506 0x154c2aa8355071a 0x1a4418983ed0b3a) (w 0x1de406a83568227 0x11d4254845b08ba 0x14c206ac7af0fa6 0x4d417c85d30baa)))) (q (q (q (w 0x171c20580d509d6 0x13b436c831d0b96 0x1f2c3e981130b42 0x14b41bc83ed0f5e) (w 0x19e455a896f1146 0x1a544a188930bde 0x1f5c348872d131e 0x175621885ca81ab)) (q (w 0x1b64352c31b0771 0x16843e684ed06d6 0x224c2ea811301aa 0x263c34a852d1286) (w 0x1f5c55a896f0e5a 0x16a42e340d58d22 0x14b44a1889301aa 0x15b43eb85f10fba))) (q (q (w 0x1f3c345869b0d22 0x98a06ac69b07fa 0x2b6c06a4113834e 0x175632f828a81ab) (w 0x2bc2e387c70e2a 0x13144858795012e 0x9142d4852d11aa 0x1f5c27c85a70b3e)) (q (w 0x3543e787d50632 0x1a2e3ea831907f2 0xc6434583fb15b9 0xfee06a84f90faa) (w 0x19ba345c2d305f1 0x23a42c246919146 0x1a1419f85ca8d53 0x160c11882350c0a))))) (q (q (q (q (w 0x1c242da85b30b02 0x1f4c45188d50dde 0x1aee29687af0f96 0x1e541ee805d133d) (w 0x1aec26184c50f9a 0x1f3c2f887dd0abe 0xde406a87d90fae 0x8d40bd46bb87f6)) (q (w 0x17c41fe88d68d7b 0x1f541fd83130d76 0x43a1fdc0d509f2 0x104453b46bb81d2) (w 0x168420985a68d9b 0x1bb608f87948827 0x1cb2383c3750771 0x1c3e3ec8a8d1422))) (q (q (w 0x130c1fc867d0f9d 0x10fc55c47178f9a 0x2a3238fc3f90e33 0x13b41ad85df1356) (w 0x129436687cf12ee 0x1f742af84750922 0x17c438787dc8e63 0x14ac14885229217)) (q (w 0x25c56788d50f8e 0x104c2cf85a9048a 0xd6c214890b09da 0x1f34398867d0f9e) (w 0xfec3ea83190be2 0xfe421f80d50fb2 0x1612148c7d50632 0x242e1e183e510ce)))) (q (q (q (w 0x14e44d5c2e10c09 0x1b442d488d50bb6 0x13b4279859f1542 0x19bc2c487af0fa6) (w 0xbea53bc8a30e36 0xa42541c86712ee 0x1f5418c83fb0e3e 0x1f3439887168523)) (q (w 0xa441fc87190fb2 0xc641fd80d50be2 0xc6c46842918faa 0x1c3c34f84ed075a) (w 0x231a38bc7d50e5e 0x112a38cc5390a6e 0x263c2c2471f8902 0xc6c27688d08e63))) (q (q (w 0x1a5c4cb83ad0a8a 0xf9c43385850dde 0x1744b84a8b8786 0x151256dc3dd12e3) (w 0x1c6c46b899709da 0x25dc35785df07da 0xc4c3ea84750952 0x18442254add8b9e)) (q (w 0x173c3bc89770902 0x219c1e886f28c23 0x1bce09a816d0e76 0x59c33c886705f5) (w 0x12042ef87950e46 0x1bcc3bc89770c22 0x2a2c56e84eb026a 0xfec3ea835b0abe))))))) (q (q (q (q (q (q (w 0x173c06a87d90522 0xf741c4893e8c23 0x2b7656687229517 0x1de44bb84810bbe) (w 0x28b42934af38b9e 0x263c2c1832f0a56 0x5b443382fd0cea 0x13ac579c13515e6)) (q (w 0x1f341ee855f1516 0x1f6414883fb0c22 0x1a4417e461181aa 0xd6c49f87cc9517) (w 0x10744684b0d86aa 0x1f5438784ed14ee 0x4fc3ec855f0a22 0x28ba53bc7d9161a))) (q (q (w 0x1ac42304b0f815a 0x10bc27683ed151a 0x32c19a80ad11a2 0x138c58687d5161e) (w 0x1ac606a87d907f6 0x1d6c3588a770f29 0x18441fd84e3088a 0x22542e5461181aa)) (q (w 0xfb42d146b185fa 0x18463088954912b 0x1aa24aac24514c9 0x3b43e446a98abe) (w 0x2a2417c877905aa 0x1de4075879494cb 0x2996532814b027e 0x235c1aa84ed0e1d)))) (q (q (q (w 0x17c43ee83fd08d6 0x124c18980d50faa 0x35614886110f9e 0x184606583ed08d9) (w 0x13143e68adb0f29 0x10ba53bc7cf0986 0x22040568adb866a 0x124c1fe846b06d2)) (q (w 0xfec14880d514ee 0x1cbc306811c81ab 0xfc61f883568523 0xfee261845d08be) (w 0x2b7a53bc31b0759 0x1f5418c8adf8822 0x2c3e33c82f8961b 0x1abe2af835b0d5d))) (q (q (w 0xbe2588c6b50db5 0x2ac0964b138d22 0xb8c49985dc962b 0x1e5258bc5ab0902) (w 0x1ca42ee4b19823a 0x114c53b84249637 0x2b8c2ed4a7787da 0x2bfc2ae857903ea)) (q (w 0x16542c8824509da 0x171a571c7dd089e 0xb7417085670e32 0x2b8c53b85dd0bb2) (w 0x1c2438d86fd0d3e 0x1f344518ab50e5e 0x10043d787cb0fa6 0x1f742d587d50632))))) (q (q (q (q (w 0xf0c06a87db0be2 0x2c5a38ccb0d09d6 0x7d42bc4ae3829e 0x154c58ec55b162f) (w 0x2ae41da84fb163f 0x1aec3ca4b21884a 0x24340a182cd0f92 0x105434882fd05ee)) (q (w 0x219c57187791642 0x13ac38c83e50e76 0x1f7458687d50632 0x1aee06a87db0be2) (w 0x12041718add0bb9 0x2a2a38cc1350b56 0x1c643bc816d10ce 0x17c43ee86bb026a))) (q (q (w 0x10b235dc0d50fb6 0xd6c38b4add812e 0x242c3eb87cd0e2f 0x228c46a86ef0a5a) (w 0x16ac58684eb0786 0x1f742af80d50fb6 0x242e35d87d90be2 0x1f5c3798af30f99)) (q (w 0x235438c852d0ef2 0x16ac2af890b09d2 0x1aec3ec85f10fba 0xc6421f80d50fb6) (w 0x266454646bb8faa 0x1bce2d584ef0b9a 0x1e52485c69114c9 0xfdc56849998522)))) (q (q (q (w 0x2bce3ea831914cb 0x1c72586c46915a9 0x1f3a38ec7d90abe 0x2c4a35dc6bb15e6) (w 0x10fc35d4af385a6 0x249235dc7d50632 0x2b40984b2182ca 0x1de2592c05d1647)) (q (w 0x1f7459281610e32 0x13143e687950be2 0x1f6c53287cf0986 0x2c9605581308e33) (w 0x35435d843f0e31 0x231a35dc7d50632 0x252a38cc5690ace 0x23a42c04b2785aa))) (q (q (w 0x2cae2af85809653 0x10a258fc36f163d 0x182c2c34b2d87da 0xbea598c2fd165f) (w 0x219c17e4b2f965e 0x452599c16d026a 0x442174b358126 0x288e51183f4966f)) (q (w 0x2a1259cc35b08b5 0xc844344a8586b6 0x1c9e1e687269677 0xc6259ec0a30851) (w 0x116a59fc4ad095e 0x144c2c04b4187da 0x1bbc2a28b3b10d2 0x1cbc4518a190d3e)))))) (q (q (q (q (q (w 0x15b43ec835b156a 0x1a82289c4370aba 0x1a2419046a18cf2 0x10dc266830b075a) (w 0x2d0e29c85c69677 0x135a5a2c55f0bb1 0x2d261e68b479176 0xbe25a5c8bb09b1)) (q (w 0x5ec2d7859504d6 0x1a0c4808231046a 0x10c421b84cf14ee 0x2d2423c84771696) (w 0x24a434f88a3079a 0x1bfc2f786790e5e 0x1f4c3e587af1286 0x5a4433890094ef))) (q (q (w 0x11f421c87790eb6 0x2d2609a84d709b2 0x10925a6c1ab02f5 0x13b42c94b4f87fe) (w 0x2d1e45f8b4696a3 0x1a9c1fa4b53879a 0x1a9e051842c87eb 0x21d25aac3210759)) (q (w 0x22ec5404b57866a 0xd6c45387d896b3 0x14b43eb8b3b0652 0x1a7c4c785810a56) (w 0x1334289872f0e5a 0x1f4c21b830b0d12 0x157423b84790f96 0x20459e89988a27)))) (q (q (q (w 0x4aa22ac3ed08aa 0x13dc2a949998146 0xd541ad87d916b7 0x1f2c3e987d71676) (w 0x288a5aec47708f2 0x11563e587d308aa 0x180c06d89990f29 0x115423080cb004e)) (q (w 0x21941ad83af007e 0x14b42c0858703da 0x24a44c78b4916ba 0x1cb4451896f0d3e) (w 0x11ec3d78ab50e5e 0x1a1426684cf0862 0x19ec37584390eb6 0x11e43e587d3086e))) (q (q (w 0x29dc3ed851308ee 0x24a45a541ed96a6 0x7b422ac3cd0e5e 0x144e1fc859e83db) (w 0x16ec28946eb8832 0x16ee054842c8a27 0x974432c5bd0b41 0x2d2616682f894ef)) (q (w 0x2d2e1c0837d0759 0x2d425a9c38b06e5 0x1ae42474b51848a 0x21c1f9448f8cf6) (w 0x239c043c5930b22 0xeb401583668d73 0xe3403843678762 0x2d7e0588ada96bb))))) (q (q (q (q (w 0x10e43ad8b570fad 0xc6c43a4b618862 0x13345b084ef06ce 0x1f2c3e9867b0d26) (w 0x10e43ad84370866 0x1a7c04384870862 0x1a8c4a1872f0dfe 0x1f4c24385ab0bfe)) (q (w 0x21d621984370f96 0x1a24349832106cd 0x10cc21b830b0cf6 0xc6c53a467b899a) (w 0x19ec1bc8b4b16c3 0x1f2c3e987d50a7e 0x2c6233dc4390eb6 0x10b258cc0970146))) (q (q (w 0x32c58c8b63866a 0x1f4c59d835508de 0x10cc21884750f96 0x18a421c875b099e) (w 0x1f5c397869f0bde 0x5ec12681ce899f 0xa40f185950c7e 0x170c29c86890cfe)) (q (w 0xebc5aa854907da 0xdf433e85810b0a 0x1f642678379070a 0xe743d787d30cf6) (w 0x250c37f84cd086e 0x1cbc34f8ab51432 0x11d422a872d131e 0x1c4a126c1ed0f9e)))) (q (q (q (w 0x14b42c08587070a 0x1f2c3e9853f099f 0x19ee18d842c8c7f 0x2cee1c2837d0a89) (w 0x16042c385631699 0x21c2d785c30a32 0x2cec34185ff0d46 0x93431f87d909de)) (q (w 0x1b8437f8a19131e 0x21d44a18ab50e5a 0x7b43d787cb0fa6 0x11542668433086e) (w 0x21d61fe8ad0849b 0x10c443a824d0fb5 0x7b60f687cf08aa 0x1a6a126c3290849))) (q (q (w 0x11563ea8aef061e 0x7b61e681ed168d 0x15e234dc5ab1689 0x156c2b681f5061a) (w 0x148a2b6c4f716b6 0xb1a5a2c529068e 0x2ba22f5c5a30bd6 0x3b41634b47921e)) (q (w 0xa0e14185c0969b 0x13dc5ad838915fd 0x2d9e13a826496cb 0x10b25b4c2cb0592) (w 0xcac18c4b6b8656 0x2dbe122828a96db 0x2dc62de825f0b41 0x11b42d180cb12a1))))))))) (q (q (q (q (q (q (q (q (w 0x2dd611a890c96e7 0x235a5bbc2d51111 0xd545a04b7987da 0x11562b684551683) (w 0x1c922b6c4ed16f1 0x2a0a392c77912ee 0x2a0e39d8779029e 0x1c96541872515ed)) (q (w 0x1614453855f0fb1 0xd0c43c88670fae 0x3541e183e90696 0x2bde11a82f69507) (w 0x17742da85b30e32 0x15b45464b798bbe 0x2ad450c835b150a 0x2dee0ec85788adb))) (q (q (w 0x13aa392cb330e49 0x154a5bec34d0696 0x16025bdc55b16f6 0x13aa5bfc3c70ace) (w 0x13b422285530722 0xfb448585910eb6 0x16ac1b68a3708de 0x1642485c9430dfe)) (q (w 0x1f5c1f6852109da 0xfa41a18879084a 0x29345be84eb0786 0x263c392890b0d76) (w 0x250c39686790dfe 0x7b43e887d50bde 0x242e3ee87db0b56 0x2d525bec43114fd)))) (q (q (q (w 0x3b433f846f06aa 0x14dc1e187c902f6 0xb8416e852d0a72 0x235427582d512ee) (w 0x2df42af87250bb6 0x1cbc33c895d0d3e 0x242c3ec85ef156a 0x7b43e887af0fa6)) (q (w 0x19fe3ee87db0b56 0x11d424b89771635 0x16ac0f687d10cfe 0xfea33fc7dd0fb6) (w 0x16441f7845908a6 0x161c27683ad0a6e 0x2d3c43385530636 0xc4c1f38391070e))) (q (q (w 0x1f3c3ed87af0fa6 0xd0c5a743fb8786 0x1c5c3ec4453861e 0x1aec34a83fb0fae) (w 0x1c9427583c308a6 0x1bfc4b7869f131e 0x1cbc3968b7d0cf2 0x1f442f78943156a)) (q (w 0x1f743ed85ab03da 0x2d3a1fdc67f0f9e 0x2bfa229c30f0652 0x12a435d845309f6) (w 0x17643ec89770aba 0x2df44ae869b0bba 0x19fc1fd8475156a 0x1f741ce87db0b56))))) (q (q (q (q (w 0x2a0a1fdc1ed0fa2 0x1a44392467f91d2 0x1f7433f869589d6 0x1f441fd80d50886) (w 0x13b436c467f83da 0x218446b831b0652 0x110c18787d507fa 0x174c298471781aa)) (q (w 0x14b45bf85cb0b8e 0x1f645bc84550fae 0x224c4b7895d131e 0x1cb4451856d0cf2) (w 0x1f542f78943156a 0xcdc3d787cb0fa6 0x1c5c3e7830f08ea 0x1f441fd867f01aa))) (q (q (w 0x2cb21fdc7dd03da 0x110c06a4455812e 0x1f442f883fa8a63 0x126c18c41ed83da) (w 0x3409643fb893e 0xe5458b449b825e 0x7422b6c5530ab6 0x2d8a0e8c62d0c86)) (q (w 0x2b42164643815a 0x259238bc32b0cff 0x1f2623a8725879a 0x135a12ac2550b29) (w 0x9cc13348e9879a 0x1362485c29b0532 0x103c46f4a838862 0x156c2b881dc91bf)))) (q (q (q (w 0x2c45b14b178aa6 0x105c1c7886e9703 0x2e0e0a3896490df 0xbea5c2c2d505f1) (w 0xdb454a4b8785aa 0x99613282c4952b 0x2e262fe863d039d 0x2e2e4a186ff0b21)) (q (w 0x2cf25c6c04512f5 0xfb42154b8f87da 0xc3c18986ba9723 0xfc61f783f09727) (w 0xb125cac0cb0259 0x4725cbc26103b2 0xe3c18c4b998136 0x2e7613082c69737))) (q (q (w 0x2ba25cfc3cd1655 0xd543524ae984c2 0x2e8619785208d4b 0x1bb21b1c02f06c5) (w 0x2d62376c03f00ba 0x7725acc7d10862 0xcc44564ba383ea 0x135c5d2c3c3115b)) (q (w 0x1f3445d88a30d7e 0x22ee5ac87d103da 0x11ba376c0cb0dd9 0xc8c5a74b5987f6) (w 0x19b42f64ba7861e 0x10b4053875a9753 0x11ba5d5c4310872 0x2b525d6c36f0dda)))))) (q (q (q (q (q (w 0x2c342374baf86de 0x28b2586c36f119e 0x16ac2ee4a2d865e 0x2ece1da846a9763) (w 0xc7a45bc8b709a9 0x27d25dac30b0d12 0x2ee64518bb78e12 0xc3c2594bbb8fae)) (q (w 0x8c411a8604977b 0x14d40c88518977f 0x2f0618d85168a6b 0xee25e1c3891475) (w 0xdac1dc4bc5883a 0x2f2644686ca978f 0xf025e5c375127d 0xe2452b4bcd86aa))) (q (q (w 0x95e329825694af 0x2aa2329c2450b41 0x22f606588bd01c2 0xf0c2c086f709b1) (w 0x2e84294852b145a 0x14bc1b14aa9865e 0x1c3c50c898f0a8e 0x1f4c2778ab50e5a)) (q (w 0x1f642af81ed0f96 0xf043148bac86c7 0xf0c26c83310d96 0x1f3c23a8b0d06de) (w 0x1f343e888bb08f6 0x2aa43eb470f83da 0x1f6427e83630abe 0x120c0f687cd0e1e)))) (q (q (q (w 0x1f4445d847b090e 0x2c5c58f470f8fb6 0xf040068b6309f6 0xdbc23780ed0662) (w 0x10b400985289553 0x13f41b187d7065e 0x11d438784311552 0x122c3bc84870906)) (q (w 0x22ec3ee847b0f9e 0x1f6c0f687cd0fa2 0x1c3e128894c86c7 0x1c324a6c1cd0a95) (w 0x3404b870d936e 0x3ac3ca8331149e 0xff4218846d0196 0x122c3bc847510ea))) (q (q (w 0x1f3c1b181ed0f9a 0x1f4445d87dd08f6 0x69c199852686c7 0x2f3e20783fe9553) (w 0x1cec5e8c053133d 0x1afc26c84b70786 0x7b43e687d11146 0x1f441978baa97a7)) (q (w 0x133421b84ce97ab 0x2f543eb88a30dde 0x173c3e587d30a7e 0x22ec3e887cf08ee) (w 0x23425eac1ed0f9a 0x10c43ea832f08a6 0x1f5c27786d897af 0x2f6419d8bb497b3))))) (q (q (q (q (w 0x11dc23c87cb0fa6 0x2f5c0f687d11176 0x2f4c5ea87d909fa 0x1f6c1b181ed0f9a) (w 0xd344684bd58f9e 0x2a0c5b14bd78a42 0x2eb443e800d0d7e 0x2c341b783c30782)) (q (w 0xcbc45d84750fa2 0xf02541c1ed0f9a 0xc641b484a70dda 0xcbc3ea8a3907ee) (w 0x2eb6009842c8ddb 0x21f435f84d90862 0x28b41e1834b0dda 0x2a0c27e8ba10a52))) (q (q (w 0xd8c5ea87d1065e 0x2eec376c1ed0f9a 0x2a0e1c88318945b 0x32c48a86291631) (w 0x18fc23783190df2 0x1f54586836f152a 0x7b43e685cf08ea 0x1b6418d8baa8c7f)) (q (w 0x1d6c31f87d909de 0x1f6c21b843914ca 0x13ec3eb836317aa 0x1f4426684310dda) (w 0x18fe45d8a2d0812 0x13642e5857f05f9 0x228c49488930cde 0x22f236cc72f1286)))) (q (q (q (w 0x1f1c1488acf048a 0x25c05180a90f2a 0x10c421c842d0eb6 0x7b43e6832f17a6) (w 0x1bb61b187cf0fa2 0x9bc2e348bd9776 0x8d430282f9145b 0x224c33789010462)) (q (w 0x10dc34289431146 0x22f4296847708f2 0x1f4c3e786ed0fae 0x22ec3e887af0f96) (w 0x3438687948ddb 0xcbc5478097015a 0x22d44e4470d8196 0x2b404b8795023a))) (q (q (w 0x11342d48323085e 0x1c3427c85130b3e 0xda406588a90eb6 0x10c4235846d119e) (w 0x1f443ea887507fa 0xd8c31f88bb08ea 0xd8e0f687cd0dda 0x12dc31fc6f70b0d)) (q (w 0x22a435344b787b6 0x1bb629685868d4f 0x51c3ad8a9b0f29 0x1f343e8836302b2) (w 0x1f441b18afd03da 0x1bde197890486c7 0x252a386c5310fb5 0x2e9c35d47af8b56))))))) (q (q (q (q (q (q (w 0x16245be84eb0952 0x7b43e68b93128a 0xd8a45ac3630faa 0x22d43ed88ad0a62) (w 0x7b43e68b93128a 0x14c63ee83630faa 0xd8c29886911665 0x2ccc5be84ea8a63)) (q (w 0x2e4c4a288a30cde 0xd8c3ea81ed0f9a 0x21d42218362916b 0x125c45a87db01aa) (w 0x14c63ee83630a62 0x1de43e784811635 0x1f742d5853112ee 0x1aec19284fa916b))) (q (q (w 0xdbc24983b90ada 0x16ac45a871d161a 0x2e4c4a2858912ee 0x1f540f687cd06c6) (w 0x1c34192c5310fba 0x12e434a470d86c6 0x7b43e68b93128a 0x1f6c06a830d0faa)) (q (w 0x1c342988363064a 0x1a5619188608a63 0x7b43e6870d0a62 0xd8c19287db01aa) (w 0x128a0f6c3630be2 0x197c14643258886 0x14c602b813086c7 0x1c361a681bb0a79)))) (q (q (q (w 0x1c762da85b30e31 0x172a1c6c38d0075 0x14dc2c348b58a72 0x35c22e48bb87ae) (w 0x241620a8094917b 0x4ca54dc4f711a1 0x1bb43f64afd815a 0x2c66198842c961b)) (q (w 0x884116821d0f8d 0x2df629387ec9667 0x24925c9cbc909b1 0x1cf43cb875d009e) (w 0x4d40ad814702b2 0x157c2ab87ee924b 0x7141064bab8aba 0x2f4e222842c9777))) (q (q (w 0x2f5604f81310022 0x2df25ecc1db0fdd 0x263c2c388790a56 0xf440aa82fd0cea) (w 0x443ae87e30e7a 0x2f5402e804f001e 0x2df61168203024a 0x340088a2f0859)) (q (w 0x23025becb7d145f 0x10c4492c3cf124a 0x4421687e30e7a 0x2874006805d009e) (w 0x1f1a50ecb7d0fce 0x264250eca1d00b6 0x13643f686c50a5a 0x2b442178431066a))))) (q (q (q (q (w 0x6944c78b0c9323 0x2f426c80190d8a 0x2f609a8431083a 0x5fc0db89050189) (w 0x87c10e81ef0486 0x2f421680170016 0x287409881351322 0x1a5c585842c817b)) (q (w 0x11c49289010862 0x5c411b80bd0f8e 0x4c409a85f10fce 0x17cc031c063143a) (w 0x14b419a87ec817b 0xbfc33a898f0b0e 0x2f4273842d05c6 0x1dec50e8131026a))) (q (q (w 0x17fa05ec0630fe6 0xc42fa851d063a 0x3f403d858b0066 0xae42ee85b101fe) (w 0xff43ef87f105b2 0x183c369895d01de 0x1afc36087e50c3a 0x122c26c8a930d96)) (q (w 0x1fb421884e70fce 0x5c0d283ed085a 0x8740e2818b1472 0x88411587c70436) (w 0x1dec03187f3017a 0x32c3f487b10fc2 0xc650e8131026a 0x1d7411b84391725)))) (q (q (q (w 0xc40b0815d0fce 0xc650e8131026a 0xd541ad83c10fc5 0x18e2f887f28067) (w 0x1ee23e84810fce 0x1f1c15b81c50435 0x884065860f045a 0x57c3bd87df05a6)) (q (w 0x1cf450e80ad0262 0x3f621c84d8817b 0xf0c1e6899f0fc5 0x58c3ae817181fa) (w 0x4c409a89070fce 0x1b2c39e8a1d015a 0xf0205ec0ef017a 0xae6527833108d2))) (q (q (w 0x2b448380bd13be 0x238205ec73d143a 0x293c198842d081e 0x16c650e87eb0b17) (w 0x117a30eca1d1665 0x76c49a87ef0066 0x1f1c07e821b0d7e 0x1f8c00b822d079a)) (q (w 0x4d406580f50b62 0x1ec11081630eba 0x12f430e815f0ef6 0x241c3f380bd0fca) (w 0x1cf450e80ad0262 0x117449b80fc8067 0x10a43f183ed079a 0x32c3f584310b16)))))) (q (q (q (q (q (w 0x241c3f381630eba 0x57c3bd807b026a 0x1cf450e80ad0262 0xdec1bf8584817b) (w 0x22ec45a817b0d06 0xb6c16f85c9080e 0x1fa43d887e105fe 0x157c5ec8baa81fb)) (q (w 0x3f422f42ff8f8e 0x24d44c788931526 0x1afc36286c30cf2 0x1ec05e84d50d96) (w 0xcc0af877b0196 0x4d439e89070fce 0x2f650e80ad0262 0x5c207ec3cd0fc5))) (q (q (w 0xb4c17d86771252 0x2f43f280ef0fbe 0x57c3bd81630eba 0x1cf448387e70066) (w 0x28740568131026a 0x2f62c589de8067 0x1cf405689070066 0x2f2019ca1d0fd6)) (q (w 0x2f62658a1d0fd6 0x1fac1e7858b0fc5 0x162c01887e282e3 0x5c40198a1d0fd6) (w 0x48c05e8033143a 0x1c62018ca1d1646 0x162a05ec5370a72 0x2eac2c24171815a)))) (q (q (q (w 0x1f8c56883d108d2 0x2b4098858b09ce 0x17c43f98a1d0fd6 0xadc0e28033046e) (w 0x19bc33a88c5131e 0x1f7c3bd82d3170e 0x1fcc06580ef01d6 0x1f9c01982370be2)) (q (w 0xb0c2d1437f8062 0xd541f685a91756 0x117c22e85dd0bbe 0x19c43f8893512ba) (w 0x32c17d8ae30cde 0x3d4171807b046e 0xcc2f887f301f2 0xdfc3f280310fce))) (q (q (w 0x1dec0b08b2280f7 0xc43f38a1d00f6 0xc40b88a608063 0xc650e87eb06fe) (w 0x4c40aa809f0eb9 0x28740198031026a 0x1922018ca1d15fa 0x37430140338c16)) (q (w 0x276c5c3407b81b2 0x37c300417185aa 0x129418c437f81b6 0x89c0bd44078952) (w 0x9d416542238446 0x3b416442278592 0x16c6028821c84eb 0x1baa305c1db0591))))) (q (q (q (q (w 0xfc5e6461d89ee 0x8744eb821e8cef 0x1b160cd85228d83 0x4ba45ac0310f2d) (w 0x1841df48bb82c2 0x24961c38374920b 0x156c2aa838b06e1 0x21ee43d85189323)) (q (w 0x1c24cfc7eb0311 0x14b435849d78016 0x13dc58e46b1845a 0x170c2ec4a1d96b6) (w 0x4c4008842c9527 0x66e0cd821695c7 0x43408781fd0075 0x2c3610f8a0c9617))) (q (q (w 0x3412081c50396 0x32c51c8a4f012e 0x283c47c89f708d2 0xb04586424193f2) (w 0x238420c85ed0d62 0x2c3621889f71312 0x274c24589b709b5 0x27d226dc14d0f5a)) (q (w 0x15742a286e31126 0x293c00684db161a 0x1dd40a68a390662 0x13bc120879901da) (w 0x11a423383550862 0x22a450289f9141e 0x262447c89f706d2 0x25c2ea414d8982)))) (q (q (q (w 0x16a44e48a4f0e2a 0x1eac2d3859f048a 0x27e428884f9029a 0xda44548a0508d2) (w 0x13044c488f913ee 0x172c2fb85a2829b 0x238427e852b0832 0x28e400685290a4e)) (q (w 0x1e9c547832f012e 0x26244fc8469029a 0x10c426088f913ee 0x155c0e288e4829b) (w 0xc6427e852b0722 0x14a42938737141a 0x17c1fe83f7122a 0x2b64006800f00a6))) (q (q (w 0x24fc19783c1007e 0x130447c89f71312 0x154c48a8a828483 0x54435844db94f2) (w 0x8bc47e80ed0eea 0x14c02f8737141a 0x10c44be83c1007e 0x13ec26d8a0f085a)) (q (w 0x293c1fb824107fa 0x27dc47c84c10662 0x294450341519312 0x17de16682fa8bab) (w 0x83c2cb81930ba9 0x1be4377865111ce 0x8bc37786ec8bab 0x9040a8897d114a)))))))) (q (q (q (q (q (q (q (w 0x17c2378737141a 0xf041e1886f00a6 0x2624198842d15aa 0x5463d088f913ee) (w 0x1bb62178a3d1765 0x23e418c83f715c1 0x2c450348e59312 0x21bc236814d829a)) (q (w 0x1bb447283b5084a 0xc641fb87a113ee 0xf7c1f188f91312 0x14c1dd43b593ee) (w 0x256c23643df8662 0xc6420b846c8ddb 0x27dc1da8bd091cb 0x10940a6842e876b))) (q (q (w 0x23f62368331029b 0x16024dbcad913ed 0x340a849ad935a 0x10920a8c9f70782) (w 0x27264678a7910de 0x542316c62d0d25 0x161a0a8c9f70662 0x11aa349c54b0dbe)) (q (w 0x1b7e47c89f711fa 0x161c37c86791139 0x14b40ad88fd846e 0xed439b87a107b6) (w 0x28f600688e0876b 0x2a3c55c86df0932 0x1e9c19787a11312 0x1b7e47c89f7076a)))) (q (q (q (w 0x26244fc84fd17ad 0x27dc1da87a7065e 0x904528c8f907fa 0x1b7c1da87a70f42) (w 0xc640098b448483 0x5444fc836909fa 0xff41fb8241085a 0xcbc47c89890dbe)) (q (w 0x9064fb83b50f4e 0x171450383630e29 0x2a3c4e980970162 0x62c5d6843114a2) (w 0x13f429085290a56 0xed43d3832f0f56 0x9064fb89f90482 0x53423684171479))) (q (q (w 0x9041fe8861151e 0xcbc3d088f91312 0x5444fb83b50f4e 0x14ac0c588b2829b) (w 0x28920a8c5210a52 0x28e44a485270e12 0x13f42d182450516 0x25c4e4841902a2)) (q (w 0x2ae40588a070862 0x2a3c4c488f9065e 0xcbc55c8a3d13ee 0x5464fb8a8f1312) (w 0x15dc2f686f31085 0x3410f81d50582 0x94450687fb08da 0x25f4146828b0326))))) (q (q (q (q (w 0x10c44e48a0f02a2 0x2c45038355012e 0x27dc4db8369085e 0x534260898911f2) (w 0x9062128419082e 0xd8e2188949176d 0xd8c146818b0481 0x10bc0588a07012e)) (q (w 0x5342608841084a 0x10bc51e815112fa 0x9064c4842513ee 0x13e412086eb1479) (w 0x26244e48425085e 0xcc40a888f913ee 0x8842fb415193ee 0x151a120c21d058e))) (q (q (w 0x28442c18519040a 0x21e2102c98f1196 0xff442083ed0baa 0x218c506815111f2) (w 0x136c4c2814d0982 0x107c1fe851109f6 0xee400783c3007e 0x238402f805308d2)) (q (w 0x10744c488f907ee 0x8321b1c9f702a2 0x1be40e283b58ca2 0x14ac27e85870aae) (w 0xd8c41e85270a52 0x14c1c88a0d10c6 0xd2418c805f001e 0x23841dc803f0786)))) (q (q (q (w 0x13044fb898908d2 0x23e41fb83fd029a 0x11ba1a4c151083a 0x14a21b1c8f913f2) (w 0x27dc4c488e1001e 0x54420e88f907ee 0x262402f88e089b7 0x107447c83f713ee)) (q (w 0x17542c345f782a2 0x107c42083ed110a 0x136c4be8985141a 0x23e40a883fd09fa) (w 0x17dc431834906c6 0x1ac22eac14d0982 0xda44548a05027a 0x1d1c2ea83c30772))) (q (q (w 0x27dc4c4800f00a6 0x17dc506841d0862 0x130427e84db12fa 0x23e40a883fd029a) (w 0x238401f834906c6 0x23e41fb89f71312 0x10b21a4c151083a 0xcc44fb834915ae)) (q (w 0x273c2cb436393ee 0x281c04b884107da 0x25f44c2842d0162 0xc641918bad06ba) (w 0x27dc4c483f706d2 0xff40a684c10692 0xd8c4fc88f902a2 0x1ba433c824089b7)))))) (q (q (q (q (q (w 0x7140f8854b03be 0x9443fd82cb058e 0x4f44c284db048a 0xf8c1ae874712fa) (w 0x11a41aa83fd1082 0x28145d689f9141e 0x2c4503800d14ea 0xda418c8323085a)) (q (w 0x13044c4815107ee 0x23e41b18349029a 0x2a34421414d93ee 0xd240a688ac83bf) (w 0x2b544fb414d93ee 0x23e40a8814d08c6 0x118c00688728483 0xe3c18c891513ee))) (q (q (w 0x9044c483f7029a 0x23920a6c8f902a2 0x16c0a64151948e 0x1b042348a388483) (w 0xdb4056813301de 0x5c21a4c14d137e 0x87410f8221038a 0x20ec5058a3913c2)) (q (w 0x4d407787fb0196 0x5344df80ad0262 0x276c17d41718482 0x8840e282d306c7) (w 0xf8e09a821d043e 0x136e09a82210cc1 0x86c0e28a0113c9 0x277c26dc25109b6)))) (q (q (q (w 0xf8c2eac18b0342 0x4c40b883fd13ba 0x3ac3fd8785015a 0x9044df80cb01de) (w 0x9041a48afd029a 0x90457e4171829a 0xf8c0984349829a 0x1fec3c280ad1472)) (q (w 0xd2406580ef01d6 0x20ec0b8831907ee 0x5c60a68241137e 0xd3c4ee85d50031) (w 0x4c4217842d07fa 0x1fec3c280ad0656 0x26fc06580ef01d6 0x2bf40b8814d0482))) (q (q (w 0x5320b8c241029a 0x20ec2c5834f815a 0xbf20b8c1710482 0x2f3c2164241929e) (w 0x17de591814c8bab 0x11cc23784111735 0x167c13c82628cc3 0x24941df46df8b4e)) (q (w 0xefc46f842c90f3 0xcc45278a5d1167 0xb4c4a782f891bf 0x53402d85f691cb) (w 0x24561fe85a691f3 0x249612282511082 0xff42cf82790b4d 0x9e413185a684f3))))) (q (q (q (q (w 0x136c4ee494f87fa 0xf8c0c58a3907fa 0x3bc3fb80cb11f2 0x2b409980eb0f02) (w 0x12fc0a689bf00b6 0xcc5c344db82e2 0x6841f1497d846e 0x3ac09287f70f02)) (q (w 0x12fc0a680cb01de 0x277c47c89bf02e2 0x16c48443e389b6 0x53426d89df07c6) (w 0x136e0d1829887c7 0xcc4527846914b9 0x5341f18349069e 0x18405688de8693))) (q (q (w 0xf8c1a4882f11bf 0x5c60a68171097a 0x5340568a1f0261 0xf8e0ac87648693) (w 0xbea472c14b11c9 0x10b247cc2d3029e 0x26161988a4f081e 0x1a4a4c4c1551139)) (q (w 0x53402b83c106aa 0x19dc2a546938786 0x19bc4528997041a 0x1a4c3a3815505fa) (w 0x14a429384ed0a56 0x19de0b887d1045a 0x5341b7805d1461 0x20fc1998676936f)))) (q (q (q (w 0x266233bc349136e 0xd240a68661076e 0x276c47c49c99076 0x3ac3fd878505a6) (w 0x273e0a680cb01de 0x273c4e486770ecd 0x13b429586930e8e 0x20fc19985290a4e)) (q (w 0x64c41e835d136e 0x1f44116818b0692 0x174097467782e2 0x1745924693829a) (w 0xedc2fb49c9829a 0x72c3fd80ef0cc2 0x19dc1ae89b7107e 0x62c41d8349029a))) (q (q (w 0x27243f38193107a 0x20f44b881710fa2 0x5c43e8814d0326 0x1d9a1dbc9c90fce) (w 0x53404b809f11ca 0x1fec3c2805d0262 0xd240a680ef01d6 0x1a4c1db89c90fce)) (q (w 0x88c0e48600876f 0x19e430782f7056e 0x27b436e824f048e 0xad2111c1930a3a) (w 0x88c27689251402 0xc6c19a8a210326 0x1eec41c880d085e 0x91e4ef81710fa2))))))) (q (q (q (q (q (w 0x277a127c3350a51 0x19de12282510536 0x277433788c5056a 0x10bc11583fd11f2) (w 0x3c00882d30e8e 0x4a43fd8785009e 0x53406580ef01d6 0x17dc24d81710fa2)) (q (w 0xede1a4814d076e 0x154a349c9d90419 0x27ca472c55b1746 0x149c380852b131e) (w 0x156c27684fb0b2e 0x1f340e281cb14da 0x1c064ee84bf02e2 0xc4380822b0d25))) (q (q (w 0xff44ee86771216 0x1d0c21783ed08d2 0x1fdc027800f0022 0x53406580ef0252) (w 0x5c43e6803f0692 0x532094c3b7097e 0x1740068129025a 0x88c5104129829a)) (q (w 0x10bc276831b066a 0x280c4ee83fd129e 0xc62111c2d313be 0x4a42fb43498652) (w 0xa6c12289fc8253 0x5c411687d0876f 0x48c4a3858a8bef 0x164233bc129029a)))) (q (q (q (w 0x8bc39f469389de 0x48c15c86768e03 0x2ed215cc129029a 0x1bf42ca46778602) (w 0x2496328820a8fa3 0x4ca4a3c2510511 0xae615c814d069e 0x14242858ba1108d)) (q (w 0x28c44598a8e869f 0x107447048b3865e 0x14044e1440f881e 0x12fc41d49b7860e) (w 0xd1c21649c39042 0xff412349c9869a 0x231415a825113ba 0x4d416982fb0cde))) (q (q (w 0x3bc3fd80cb0252 0x5344df80eb0f0a 0xae409985f7050e 0x286436a4247829a) (w 0xeac1d4851d0a96 0xff44ee83a509de 0x29bc4df818b1472 0x4d41db43a582e2)) (q (w 0x5c447243a98252 0x69c51c83fd09f6 0xeae4df87fb0752 0xeac53681cb0749) (w 0x69c51c8a2108d2 0x1e1412389df0752 0x5c453787fb103a 0x4cc07580ef0196))))) (q (q (q (q (w 0x91e15c89bf029a 0x72c169822d06c5 0x29bc094813514da 0x13ec0b888e502e2) (w 0xea40d38a3907fa 0x11a44df84bf0fee 0x1fdc06583a91472 0x91c25f878101de)) (q (w 0xae44df813301d6 0x4d41114363829a 0x207c0b88a6f0252 0x3ac3c087b71012) (w 0x91c25f87f70196 0x4cc1b189bf01de 0x53405682b9029a 0x91e0ff85788447))) (q (q (w 0x19ea15cc00f1215 0x10c435843638862 0x29bc09a8011085a 0x5340938a2102e2) (w 0x14a20b8c2230252 0x171a1d2c00f0022 0x9144ea43a98b56 0x10bc1fe84fc8757)) (q (w 0x5421dbc011074a 0x17de21784290652 0x29cc29389c90631 0x3c00885f3076e) (w 0x270c0b885f707ee 0x88c0938125137e 0x88c02e8129029a 0x542944125829a)))) (w 0x4a60558298824f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(24,12215115830),(25,1445724207043969072),(49,123707272953910),(61,15089733922307694649371),(67,111838108835827811588194388),(94,309517956924196228995452665890),(106,1094498417932353582),(126,927841585306673206),(137,1040433780585029799),(146,1835103),(147,127008760971415),(148,101167352037535),(156,5756068777307792465944),(168,8412701705241055789210),(189,14905419600110310195234),(202,1324087980348211239),(203,1324114368627277863),(205,1040428282691272873),(215,15532626910815719833608),(231,10994520702001000833034),(232,2150183021712667094620374800023562),(233,10994736881380184383498),(239,109417084843002236905455690),(246,11677712430),(258,128452353312716612721983535),(275,102816485294234),(287,11879694480),(288,247724370334842902),(291,138554371571901),(294,127008090243273),(295,15503999142),(298,13651113095329265180691),(299,14757656497436332810258),(300,2312442300355490579888528234397714),(306,8929070911221921120426),(312,15385107008019447037972),(314,986391685037899933),(316,133605831172277),(321,138554908508349),(328,423355959239458838),(337,12416630936),(338,175925014822929),(344,7505387856700126030729720984199195),(348,1089973376687194255),(383,61057653792546199668441134),(389,14499591248083033849922),(399,179225630408775),(400,179227241021511),(402,1139536065151607001),(420,1040456872476901575),(423,15369625702),(427,247615514018881117783834509330),(430,127007620407462),(433,10067058759),(434,12175328513094859710474),(435,6775141880085588885621298107613254),(447,14942272563556993196059),(454,111611974123661),(466,15503999119),(468,206716575572072),(469,1666430276807319634),(474,1950085030084952078),(495,114363102478481),(497,981868288160776225),(504,284756435538809092576119423010),(505,1522266157712302098),(506,1801502528748806162),(509,1026942225773822109),(515,1026944424931295389),(519,1026940026213752974),(521,133605831123122),(531,118761349890119),(548,1026944424662892697),(549,856686849419560108616812060701),(553,1089998118048170185),(554,14496194583),(583,2515266406971510306941989988876316),(589,10738720922),(593,1139536065151606984),(595,1139531116141191322),(602,1135030266232520860),(603,31435650401717404901310481),(612,14462679751585358790686),(615,61147003087371404818831084904031780930),(621,1040432681274695830),(632,194620672491619),(633,194621209362531),(634,194621209395299),(636,15705358563),(637,16242229475),(638,16242262243),(649,139104530219221),(655,133056142303399),(663,1657384043413250121),(664,932333094467453073),(666,1612345298024587305),(670,15638003880),(693,2515288693821595292415957181939756),(694,1135036313882042570),(697,138554371817676),(698,138554371817644),(699,130307833036972),(700,138554371571884),(709,125358218330254),(728,96768768655505),(732,13724936101522781667380),(733,118760544854169),(735,134706416484532),(736,138554908508340),(742,206715971493976),(746,1089990970752680086),(752,1139545412208287850),(757,76473524203656097062863002),(759,3539038),(762,1751936541212688394),(764,1769950939722170378),(765,1787965338231652362),(766,14315123789751604543522),(767,14315123807345938333762),(768,1823994135250616330),(769,1842008533760098314),(770,15089887040847405711394),(771,1013429223841513614),(772,133605361270938),(773,1058449279075868826),(774,3514655),(775,3547451),(776,120960976576539),(782,1094503917571219669),(783,1026937277300465809),(784,2842911),(786,232747236229651964539936358414),(787,270248416590954522),(788,3547423),(789,14499591230488700059682),(790,12212194965348715659298),(791,14794739135668052885538),(792,3187043),(793,3187015),(794,133606032556210),(795,3186983),(798,3186987),(799,194070782279728),(800,3219787),(801,15503917215),(803,91583030719784140222488590),(804,1657393389530382384),(806,2482270),(808,3547439),(809,134156727894067),(810,3219795),(811,114363102060686),(813,2548015),(815,3547447),(816,8412701700842472407194),(817,423371354281492506),(818,32644945066126123295129626),(819,2842939),(820,196819494387782),(822,16443400371),(827,3689727159996663791687),(828,3547457),(829,14496743495),(830,8634067138824709456076),(831,14497136799),(832,3318091),(833,14942313105852063088706),(834,15052993570294320398402),(835,3318099),(837,175925820129309),(839,1135020363647705166),(840,2629726),(841,13651113095330943262802),(842,1094495120471482569),(843,3383631),(845,1711436585595920476),(846,3481935),(847,3514703),(848,2744641),(849,3187027),(850,114363101438023),(851,1026932878515363993),(852,563008783602286640),(855,309517352055422027111600873532),(856,56630754795552),(858,3514715),(860,124834061396685075216285780),(861,1013422079767593006),(862,14905419600110645772322),(864,1053944579131490446),(866,1044962122311000233),(867,12765845008632473411666),(868,15101239506),(870,133605831188693),(873,3383655),(875,423388948615282714),(876,53332622901280),(879,1094498968359354550),(880,3449191),(882,86441664356061815668711446),(885,133605831155925),(886,9335079442422691332250),(889,4612203991215320531018),(890,3800466180030438047769),(891,1040455222873432206),(893,1860050425496748114),(894,3416435),(895,3449203),(896,837748699420827695),(899,8634058125577939419334),(902,15638143153),(903,4243021385370123370518),(905,2515288693821595292415957181939761),(907,14497161375),(908,2535571101611267883558907536539682),(910,309520374923409404246408626210),(911,856692290065372727563801321501),(914,436900847076106272),(915,436900847076180047),(916,3121246),(917,10738720913),(918,3473502),(919,3506270),(920,233653469315120),(983,563013181245980704),(996,995348850271707168),(1000,1878064824006098994),(1072,133605361385670),(1073,1008901983707070513),(1074,1139544311555596466),(1075,11678122033),(1076,1504255607157899334),(1077,196819561537603),(1078,196819561537571),(1079,125359158403281),(1080,1058448728514674830),(1081,113813011112078),(1082,16309248216),(1083,2842718),(1084,8634058125027915120782),(1085,1445712661903589414),(1086,3383583),(1087,2629919),(1088,927837191353917486),(1089,2941231),(1090,126458870440032),(1091,1035951069798907993),(1092,51681073430560),(1093,10551947470165694996502),(1094,29058531360),(1095,19260637216),(1096,102816283074587),(1097,3449209),(1098,134156727500883),(1099,3468397745861227175958),(1100,3088753),(1101,207264921813040),(1102,21475098641),(1103,423355959239426062),(1104,8264979067335235330075),(1105,3383390),(1106,3383599),(1107,1094503917638443206),(1108,125358889861273),(1109,14497136783),(1110,14497218767),(1111,6980091992),(1112,3088687),(1113,1040456872140914830),(1114,12214255646),(1115,13909281932424078098464),(1116,936845490254913676),(1117,1013397337870123150),(1118,104575551798932480008347677),(1119,2891870),(1120,436900846807679008),(1121,522474188201197638),(1123,2028448957264014187371642338213922),(1124,7785398360),(1125,3481959),(1126,2213825487468602064910),(1127,1058466873409683663),(1128,1040456873416392902),(1129,11142297321521979711530),(1130,7785480286),(1131,9298253513218558951634),(1132,25233883239),(1133,133605428519114),(1134,114363102445719),(1135,125358218535071),(1136,8412692695292820635790),(1137,101167352111254),(1138,1058470170803519662),(1139,3383667),(1140,12986944728738600443936),(1141,56631157719088),(1142,1094478076094898346),(1143,21475221536),(1144,11179150264627227738126),(1145,11806898077660827050016),(1146,8670739917045080899614),(1147,86441664500191847218667534),(1148,1441184319573041169),(1149,11142315338119512449038),(1150,57179973615633),(1151,123154966257695),(1152,27649245216),(1153,127558852591791),(1154,936862535235526815),(1155,1013397337400287374),(1156,100615985512590),(1157,1089973376687325334),(1158,175930249535536),(1159,138554908508345),(1160,1711436585125765173),(1161,202317387653161),(1162,133605831172274),(1163,59380607942704),(1164,563008784206331952),(1165,2629947),(1166,1891538234929102862),(1167,1044962122311065775),(1168,123705259687960),(1169,87971601793177),(1170,1950085030084952102),(1171,7416311780993062305928),(1172,3514721),(1173,2892097),(1174,2744623),(1175,3449143),(1176,25568968736),(1177,209460992016416),(1178,3383643),(1179,2892123),(1180,3416379),(1181,87421711761561),(1182,8412728729038447321295),(1183,127007553347786),(1184,123705662341150),(1185,3440734),(1186,1026944424327389391),(1187,1396179110363324454),(1188,3383607),(1189,63777580482592),(1190,13355924648406880313355),(1191,1094498968963334326),(1192,1414228693312036890),(1193,2547999),(1194,134156726853683),(1195,423364756406321166),(1196,1040432131183337622),(1197,1139536064883155144),(1198,3416445),(1199,932341340804694166),(1200,1135006073687965820),(1201,16309330098),(1202,436900847076114464),(1203,1062978718233223343),(1204,972892982260392139),(1205,1094504467595583658),(1206,29319698112943136233275424),(1207,3416411),(1208,127007553347743),(1209,1040432130981970062),(1210,138548934582331),(1211,1135002774078464046),(1212,196819494158374),(1213,3468204076233776087054),(1214,4612167947571941343249),(1215,8633787858466026315806),(1216,8929278060856559296542),(1217,8634085096041432768608),(1218,14295883926),(1219,116560246309013),(1220,21475041297),(1221,66196252509633430609363084),(1222,16309330130),(1223,3481969),(1224,1058470171877425322),(1225,9298167939323382202461),(1226,123159598211216),(1227,3383659),(1228,720663361889706126),(1229,824256049930616982),(1230,3039553),(1231,819754099772031030),(1232,716158662750707862),(1233,12416630957),(1234,932336392398291080),(1235,563013731270230048),(1236,8486484158686758821927),(1237,123617277192007761833295906),(1238,203966655561808),(1239,3039543),(1240,103366643761203),(1241,103366642786347),(1242,65289669010057027776749704),(1243,29922832695026113986052106),(1244,102816753819802),(1245,3121529),(1246,563013732344332380),(1248,2028404386284037923462673126932490),(1250,206715904262229),(1251,6899798441129872670736),(1253,102816283836477),(1254,3088755),(1256,4280162592937524740118),(1257,1134993975368638494),(1258,1666400589322010674),(1259,7674741838959682371724),(1265,990912328639144095),(1267,15975398314228903657498),(1268,13208332681418425950255),(1269,113810192195734),(1271,129207784259693),(1272,1058466322848465038),(1274,25233776728),(1277,96218408665131),(1279,1058448728581857422),(1281,4243016879569929216026),(1284,13651108582383788974135),(1285,9335079442422691348680),(1288,3481963),(1289,103915594293390),(1290,96218677321870),(1291,11585073225236054728730),(1292,3416427),(1293,1950091627960090666),(1294,9298253517067185127626),(1297,282280555201983913344918634514),(1299,1711436585058926652),(1300,8412728722990328021142),(1301,123708951306390),(1302,206715165843509),(1303,123705729695887),(1305,1013430326440575130),(1306,1026944424931451080),(1307,1058469622188753101),(1308,1720487),(1309,1026942225639637192),(1311,936862535503962271),(1312,114363102478503),(1313,14496882838),(1314,14094508182),(1315,120410617782426),(1316,99517681959056),(1317,123709353934998),(1318,125359426838732),(1319,14094557334),(1321,101716906582168),(1322,563013181246160946),(1323,1026942225236975816),(1324,1013431422864801942),(1325,1914089222441615402),(1326,932356186829086879),(1327,125908712800351),(1328,981897980679020598),(1329,981897978665754648),(1330,14698610901),(1331,1094477526070509718),(1332,1094477526070542490),(1333,1013397337668722830),(1336,133605361385622),(1337,1139539913039519898),(1338,125358017396889),(1339,1139544311555612853),(1340,1058466322915647686),(1341,6715398548333900587023),(1342,1094498968359362743),(1343,68727195025496),(1344,436900847076180000),(1346,3948026620722459328591),(1347,563003285842837578),(1348,175930249314333),(1349,6308626464),(1350,1630371791766306890),(1352,12802477288001505001504),(1353,14020088505353355624537),(1354,1139539913509396685),(1355,1139539913509298381),(1356,716156463458951310),(1357,8966176092744169619654),(1358,24696946729),(1359,1099011914909311159),(1360,175930249486368),(1361,87971601760401),(1362,134156727762995),(1363,133604756594739),(1364,127558852665527),(1365,1657384043480358991),(1366,106389051217824415813804064),(1367,12986944728738600058905),(1368,436900846807670816),(1369,15348127970173423124512),(1370,3407966),(1371,4612122919274195189789),(1372,127008090243279),(1373,12282306713),(1374,563003285842886688),(1375,563013732344250460),(1376,1855551773738893372),(1377,15571149026),(1378,1720409),(1379,1044962122311065769),(1380,423370803921633306),(1381,4280131071041889566800),(1382,238052656283677),(1383,51680737902614),(1384,1769682),(1385,436900847076179993),(1386,13960339658),(1387,113813011087511),(1389,15503868054),(1390,14497136663),(1391,1810645),(1393,118757994520726),(1394,12802477288001504935968),(1395,14094483545),(1396,133603213639863),(1397,423371354281426970),(1398,63778587394136),(1399,76171292811814382176207058),(1400,240188780772735499330029838367),(1401,51681006190621),(1402,127008761307302),(1403,21475328041),(1404,127008895680712),(1405,118759538180246),(1406,10671571086),(1407,8707921672962785788108),(1408,7674566194725924225164),(1409,1612380482799722594),(1410,1612413468148555846),(1411,104575551798932479471476767),(1412,86441664446133808216096785),(1413,66498447071048940483936400),(1415,29058629664),(1416,2941275),(1417,6308724768),(1418,100616052662426),(1419,8670987640872774353070),(1420,14497210518),(1421,563013731404709948),(1423,9298217483321558556876),(1424,123705729687694),(1425,10738720910),(1427,563013731001786400),(1428,59380607991888),(1429,1657393389530579024),(1430,14496743507),(1431,468418345738567712),(1432,57179973746720),(1434,544757697290793403921059741836),(1435,14094090383),(1436,104576031423286146071412815),(1437,1630361895557636173),(1438,118761349963929),(1439,1139536064882999453),(1440,12766097270135124099163),(1441,25233883177),(1442,127008761258150),(1443,1135041810500346034),(1444,21476384800),(1445,12322848430735546228806),(1446,986391685037965469),(1447,1089990971088339142),(1448,1666456668710273139),(1449,130307833053387),(1450,827042477460491789297842208840),(1451,15503917209),(1452,8412701696994047139994),(1454,62871706699349633019265160),(1455,15503868087),(1456,125358017028167),(1457,15503917206),(1458,73450951463264434129682638),(1459,133053592027315),(1460,1089973926376063130),(1461,14497161366),(1462,125358554316999),(1463,170436315242518),(1464,1139544311555645621),(1465,777500098112323837167787278395),(1466,175930249535529),(1467,563001634427633696),(1468,7708107968795399030618547114442786),(1469,9298217483320551882939),(1471,1657393389329047629),(1472,15503917239),(1473,436900847076114463),(1474,175930249535520),(1476,2028384577127457100133599765872650),(1477,522480785271013458),(1478,28412671562697808095133713),(1479,118757927362643),(1480,118760544583763),(1482,87971601760283),(1483,8966176069101918019757),(1484,86441664338047417159204889),(1486,1094478076094898330),(1487,13577366647034503503951),(1488,127558852821199),(1490,14497210449),(1491,1089990971088298185),(1492,9335115471769533120691),(1494,14497136807),(1495,129207314809039),(1496,1711436585595797564),(1500,6912983128),(1501,1360181098931675150),(1502,8265136760399987286172),(1503,1842027226665984034),(1504,1612398074985767010),(1505,1026942225639629000),(1506,977397131576467658),(1507,1058460275534569670),(1508,23689822240),(1509,8634116677870720508108),(1511,133055538471123),(1512,13960339601),(1513,123708346933398),(1515,1040456873416532166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460996,get4 s2460996 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460996 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f20a6c9bb0bb5 0x16ac41b41718326 0x157c2ed4223906a 0x17de2778592876f) (w 0xe2e2aa838b0ab5 0x156e023804b0e6d 0x156c3ce80430e85 0x1b5644081ec8ab7)) (q (w 0x227a462c3d10b0d 0x5c43f349bb8096 0x26fe1b68a3282e3 0x25ea4e1c3fd0b3d) (w 0xf341d7497b8136 0x155412382c89393 0x286c2f742478716 0x73c3008644939f))) (q (q (w 0x19164278188839f 0x276604f805b0261 0x276e10d800f042d 0x27763d2818903aa) (w 0x277e232841107fd 0x289a4f0c7a50311 0xb8c0a784811266 0x5360a685c69267)) (q (w 0x243e2d08413121d 0x14a24f2c8b70b91 0x13dc29149ed89ee 0x27de13d82c493e7) (w 0x27e60db81b3042d 0x9920b1c1631545 0x8c06049fd85da 0x87c0eb86c08047)))) (q (q (q (w 0x28162b785549403 0x281e0ea8a130591 0x27da506c05b0265 0x6cc10a49f784e6) (w 0x11f43c84a0f836e 0x5940984a1388f6 0x287e1fe80f49437 0x1d92510c4390ea9)) (q (w 0xf6c37a4a258872 0x1b442794a3182ae 0xd6c1d64a338c0a 0x29461ad83ae947b) (w 0x29b651c80170ba9 0x87a537c1b30439 0xdca541c29b0586 0x28321b9c473148e))) (q (q (w 0x68414d4a0d815a 0x2b660748a0c951f 0x2cda570c05b1645 0xb222eac0110baa) (w 0x239c2ca4b0d81de 0x1e0c2458836963b 0x1a3c4134a139426 0x2cce2d5885a964b)) (q (w 0x2d6e3a985ab0ea1 0xf25bec4ef0fd9 0x2e1e03780770726 0x22524c8c1db1321) (w 0xc3c25c48958b52 0x284c4c94b93861a 0x284e2af87a89327 0x16c25cdc1a50439))))) (q (q (q (q (w 0x7544f08ba38332 0x2eac028821a9757 0xf9c1f483189757 0x34009821c9767) (w 0x5f40c189dc976b 0x7844fc49dd83f6 0x14b42c141e182fa 0x9d25e6c22d176f)) (q (w 0x18cc2fe427585de 0x132c0928ad297ab 0x2f6e1ad879e97b3 0x11b25eec35b08bd) (w 0x157c5944bdf81da 0x6fc1a6853c9653 0x2f8e0e5854697c3 0x229a5f2c47b0f3d))) (q (q (w 0xa525f3c34d068a 0x6940ee4be9921e 0x9625f5c5a104be 0xa2411282290132) (w 0x194432f820b051a 0x77415485c70e2a 0x69c0d287970f2a 0x7140c587a30f26)) (q (w 0x26406287568133 0x14ac2c4800917ae 0xa142d48269114e 0x2fac13f87a50026) (w 0x13dc19a85290306 0x168420985c08133 0x173c0ec81130453 0x14a40da809913c2)))) (q (q (q (w 0xa1619a88a709ee 0x1e82089c1130a51 0x1bbc2c383db0be2 0x1cdc117820b114a) (w 0xd2c1a883a500e6 0x1e5414287ad0a7a 0x27840f781f303ae 0x62c29581c50132)) (q (w 0x229c27b8529036a 0x1c142dc4099866a 0x8943028435050b 0x160c48985cb0b8e) (w 0x19744a4898f0e12 0x4c06287570512 0x14a40c587a30f26 0x6943ca40c58f2e))) (q (q (w 0x9741398277018a 0x9a42de85a1048a 0x14f45eb89e106a2 0x16243d285cf0ade) (w 0x229c29481b50a56 0x2642aa855d066a 0x277413140c589ee 0x44a112c1830346)) (q (w 0xa22089c4f7066a 0x8bc2c186f90cbe 0x1e5c1d280730e6e 0x8943ca811304c2) (w 0xd442e085a1048a 0x14ac29e830f0696 0x229c29481b50316 0x7ec0c1855d066a)))))) (q (q (q (q (q (w 0x3141c585790402 0x1ce27b80990aaa 0x2a2a04cc36f0779 0xd2c29e40c582b2) (w 0x89621c87568227 0xa4a13bc62d06c9 0xfc10a456f84ce 0x6d410e4215838a)) (q (w 0x4dc5cc45bd8376 0x1cdc0ad87a08c5b 0x22a406448a791fe 0x244e2498a4c91ff) (w 0x2c1a4eec04b0fc5 0x27c0b14b07898a 0x2a3e0588a8e82c7 0x2c22225c4c30895))) (q (q (w 0x130c38f4b09898e 0x23de26288f68e3f 0x14c25ccc4c10e5d 0x5e44db453182be) (w 0x235e4c688d6936f 0x73a511c3051445 0x3459b41cf82ea 0x1c66282871897d7)) (q (w 0x1c7205ec5030179 0x12fc4e4471d8a0a 0x23a625f88e89393 0x2a12393c4bf0e4d) (w 0x8dc4994a858986 0x2fb616988889267 0x1320fac1f50aed 0xdd25f7c5fb0c2a)))) (q (q (q (w 0x684485446788ce 0x2fce5d984ea97e3 0x14625fac0130261 0x15844634bf789de) (w 0x62c10e4bf98ac6 0x143457f4bfb807e 0x2ffe006829897fb 0x30062918b450a79)) (q (w 0xefa601c52d10b1 0x2840964c0580b2 0x301e0ee85548143 0x2072604c1a10251) (w 0x241a605c74707a2 0x2a43ab490780aa 0x15541c58578981b 0x30462968856981f))) (q (q (w 0x152a609c52d10a9 0x16a42d24c1586b6 0x22de45b85ca8b4b 0x243a60bc0a90529) (w 0xfdc33e490f84c2 0x306e2548a4c9833 0x213c60ec5ab10a5 0x622610c189183f)) (q (w 0x96c0c44c238a12 0x1d441e88826984b 0x30a60f28b88984f 0x2932317c62f0cd5) (w 0x76c4ed466b86d2 0x33c06686029857 0x33e076846e819b 0x290a616c2e3144d))))) (q (q (q (q (w 0xbac6124c2f8862 0x87a618c2cb0592 0x309414a4c3380a2 0x1a1261ac013033a) (w 0x17c10f4c37977e 0x10bc1a28a3a9873 0xb341624a3b8852 0x2ffe0078bfe9877)) (q (w 0x160a193c3270775 0x7ec2aa4c3d8aba 0x8bc39b4c3f981e 0x11ce1aa84729883) (w 0x3092149c1a30525 0x310e14a8299033e 0x1772622c7291761 0x1c6c44ac45d112a))) (q (q (w 0x311e39788a30d6a 0x1ce3d580730f51 0x308a624c2510515 0x22b2625c9f713f2) (w 0x2cba626c12509ba 0x2cbe0a782e3046e 0x313e09284df1899 0x131c3ab842314b1)) (q (w 0x1d8c5318465024a 0x124c526867f189e 0x1d5c092876b14c6 0x2b446278763098e) (w 0x313c5318493149a 0x62252cc76b024a 0x20840c44c4f9096 0x208c0c987e298a3)))) (q (q (q (w 0x220e441851898a7 0x199262ac0d10f05 0x13bc41846658396 0x20741ad882a98af) (w 0x31560708c5498b3 0x2a0262dc047104d 0x4943fd875f0872 0x35c070877498bb)) (q (w 0x130c262879c98bf 0x1fbc52887e298c3 0x318e50c854894a3 0x1d1a632c96f0895) (w 0x622633c13d0282 0x211c0c44c699076 0x10c0c9862498d7 0x1cfc40087990136))) (q (q (w 0xd542a44c6d8ebe 0x31c649285ee98df 0xff45238a3b08d9 0xd1c1a6886098e7) (w 0xd1c5e18874868f 0x31d61fe846d0c12 0x255243dc87b05ed 0x171c14485190b52)) (q (w 0x2556449892f0dc2 0x276c2aa82211879 0x10c443a4c3d83b6 0x28160ec8a0498ef) (w 0x21521ccc3990af1 0x83c47d87ef0326 0x31ee0db823c98f3 0x1d403881b90479))))))) (q (q (q (q (q (q (w 0x1db409f87a68373 0x31fe13085a298fb 0x1d2529c18314a5 0x872640c20103f6) (w 0x120c3414c838332 0x26ae16e89aa990b 0x321e23a843109d5 0x86c1de81c518dd)) (q (w 0x2efc3824c6f80b2 0x121c24186849913 0x322e2d486528907 0x3212556c4371559) (w 0x16d45194c85890e 0x69457a4a338b56 0x148c2de8c00991b 0x2a4e54984d2991f))) (q (q (w 0x16f2648c9fb0a8d 0x68c2948c010022 0x58424d45bd923e 0x174c2c14c9381d2) (w 0x64c28c4c958b8e 0x16404c4c978a5a 0x326602a812e8133 0x326e2fe8637032d)) (q (w 0x151a2b5c3850ad5 0x17c3604c9d9422 0x17c0d0821c993f 0x37606e85f49943) (w 0x130626081471625 0x2252462c2371189 0x87244ac95d12de 0x62c1444ca3807e)))) (q (q (q (w 0x8660e28218994b 0x117206cc0d901b9 0xf4c61b40dd9446 0x32a623e88bc994f) (w 0x232655c6370bf9 0x13d429a408d881a 0x32b604e85f4881b 0x71c0e4818d1381)) (q (w 0x72621b84d2838f 0xfca269c1cb139d 0x19bc17b43f38d0e 0x13c42d78592939f) (w 0xa12657c6cf02f6 0x2252142c6050816 0x3844a8847b01c2 0x7bc0fd8556912b))) (q (q (w 0x32c65da84da92a3 0x16e2563c1bf158d 0x16e62e385cb0816 0x1e42659c04b11ed) (w 0x267a65ac78f0b56 0x39a175c2e705d6 0x872073c5fb0c32 0x8740f6461980be)) (q (w 0x88401f818b0412 0x2e6e02f8b9a996f 0xb92119c23305f9 0x18be13582e58c5e) (w 0x1e022b8c5710aad 0x1240734cb985c6 0x30ce0ed8c329977 0x1d0a0ecc1d90ae1))))) (q (q (q (q (w 0x2c6a65ec3db079a 0x8e410d4b1b88f6 0x1e5a660c1d5197f 0x8b444449dd93ba) (w 0x255e0c989569987 0x2d4a662c98d109d 0x18fc474454f8a9e 0x2f943d6463f879a)) (q (w 0x23a449588ee96a7 0x2f96416848e9257 0x121624484850d09 0x2052244c2db05f1) (w 0x331e182880b150a 0x196e108865b0511 0xbe434282db0c09 0x332e12286629993))) (q (q (w 0x23da2b7c19f0add 0x2ddc575860d040e 0x81e07082d50e5e 0x2dde28385030b89) (w 0x30ea061c0950185 0xdec22f4c3b838a 0x11e455a896512de 0x24961168924999b)) (q (w 0x1f7a667c9ab0905 0xdc0864cd181c2 0x335604780be99a7 0x305a66bc2ed172d) (w 0x2a2a66cc29d04ba 0x9443314cdb845a 0x91404b8ace99bb 0x54c0ad873499bf)))) (q (q (q (w 0x7261e481c899c3 0xfc622f83f108b9 0x20924d9c9b30511 0x2440644ce38abe) (w 0x339e0a9878099cb 0x231a674c15317d9 0x231e41687b91016 0x2bfa675c0e50c01)) (q (w 0x38c6754ced89ee 0x11c623a847099d7 0x2e42677c47d0895 0xd842304b918862) (w 0x7bc0c4436181be 0x200c677877c99e3 0x33ce46c880099df 0x33d640388f70f59))) (q (q (w 0x33de3fb804b0f31 0x1d5a5f1c4ef17c5 0x1d8a67cc14702b2 0x20bc0c44cfb8872) (w 0x33fe3a5818899fb 0x1d7a680c4390ee5 0xf3467d4d038872 0x1d5a682c4d509ae)) (q (w 0x1cca0abc14502ae 0x5060ab87370282 0x177a0abcce31051 0x299a683c82919c6) (w 0x1bac46b4d09801a 0x33d667a88369a17 0x343640380e1106d 0xcbc1a78bd70859)))))) (q (q (q (q (q (w 0x344608983be9a1f 0x343a689c0131801 0x5c4854d0f8a22 0x15be0bf856e9a2b) (w 0x1d4c39f855f17c5 0x14825f1c74f0ea2 0xcbc2164d178a16 0x346e19788e09a33)) (q (w 0x2e5e5cb84f9121d 0x2eda472c36f11c9 0x34763a9874f0abe 0xeda599c55f1665) (w 0x216442b88550b56 0x1b944458782876f 0x347e2af8abe8dcb 0x67e0cf81bb0a45))) (q (q (w 0x622478c8f10419 0xf6c39a4d218f12 0x4a60d381289a47 0x15d42b983911901) (w 0x2a8e0558aa28aeb 0x2faa640c59d0a49 0x316c3a84d2587fa 0x119e1c4846698b7)) (q (w 0x31d21ccc2010731 0x130c51e4c758a16 0x32a625e8ca8947b 0x2ab21b0c4c506c1) (w 0x5d45c44aad897e 0x30a60ba8c289713 0x15aa519c1791465 0x5dc0e3456b8a0a)))) (q (q (q (w 0x2f964058be4838f 0x26ea4e0c1771381 0x12f444a49bb898e 0x349e27b859e912b) (w 0x2f720e4c4bf0391 0x141c51944bf8986 0x12f625e8b1a9467 0xfc255bc153156d)) (q (w 0x2c942e643f18986 0x3bc5364b1b9046 0x14b425b4a6d815e 0x2f762af883e896f) (w 0x300a694c0d70f21 0x1d92695c8af14fe 0x34b63cf8745027a 0x1d5a09ec13d0e69))) (q (q (w 0x4dc09e41398272 0x22642e641378272 0x16ac608413d976e 0x68c60048999806) (w 0x95e00182569a5f 0x34ae4578d2b1821 0xeda698c5ab0ee5 0x1a0a1dbc85905b2)) (q (w 0x22dc3fd43d987b2 0x1bc444985c6916f 0x16ac69ac5831a67 0x1f6c3ec852d0abe) (w 0x31aa69bc7dd0fae 0x308469cc5c70a5a 0x2b7618d8adc9a77 0xede40083b70f15))))) (q (q (q (q (w 0xf6269ec4ef10b9 0x28843c243d987aa 0x28dc5268ad09a7f 0x344a6a1c3fd1a83) (w 0x2e8457a8d0f036a 0x287e50f8bea836b 0xa6a47dc65111f5 0xc62640cbe11902)) (q (w 0x10c4596424d849a 0x343e240881a965b 0x1cda689c6cd11ad 0x4dc09c87750292) (w 0x1e8425b8736826f 0x52606b84be8273 0x30a225bc08b04e1 0x151c017826b0356))) (q (q (w 0x1bcc2ed85930a32 0x34dc3ec855f09de 0x265c369852d0fa6 0x1c2c4ae870911ce) (w 0x1f6c2d587d70b9a 0x1f4e0ea81888e17 0x1d7a3ebc22d0415 0x15454c47d982b2)) (q (w 0x28f269bccbd1533 0x1b4c5e04d45879a 0xc8c25383189783 0x3526074849a9a8f) (w 0x16e26a5c3cd11d5 0xfe42d14c899912 0x54c0a387749a9b 0x35460a3879c9a9f)))) (q (q (q (w 0x1e9a6a9c4a108d9 0x2045114d55828e 0x2a04596845c9aaf 0xa4404b872f0d6a) (w 0x2860ae80a0965b 0x165a348c6910549 0x1cca6acc17702f2 0x30526adc15b02b2)) (q (w 0x1b342584d5d89de 0x35860a387a49abf 0x225649c82d51129 0x358e09281671545) (w 0x3d407b81610261 0x131c40d4d65824a 0x2ba2630cc610f3e 0x17c42e04d67921e))) (q (q (w 0x21d413c89c3087e 0xae41dd4279824a 0x17c40924d6986d2 0x157c10287109ad7) (w 0x307c29685cd09de 0x211c425884f10a6 0x10c40928a4d0d76 0x8141ee8d68840b)) (q (w 0x49451584f904f2 0x1aee0588331085a 0x1aec64fc1a1193d 0x1e9426388208d77) (w 0x10b41fb8b6c9ad3 0x35b60928a4d15a2 0x35be3d384c71045 0x157c11689d30279)))))))) (q (q (q (q (q (q (q (w 0x4f63d587a90f5a 0x131c6b8c13f0ec5 0x10c409ec6b1027a 0x242c00b8bd3085a) (w 0x35bc05881251102 0x2c46b586bb17e2 0x246235dc4f904f2 0x1ea43ca87ad1882)) (q (w 0x217c2a185969883 0x14b448c8917041a 0x1c2447387150ca2 0x2d6c2fb454393ea) (w 0x239c2a1822f0ea2 0x21722a1c9f50e12 0x239c2a1885b13aa 0x1f722a1c9f50e12))) (q (q (w 0x295442c470b8e16 0x914385854310ae 0xeec520803f0536 0x8141ee836907be) (w 0x1aec15484f904f2 0xfb40928a2b1ad6 0xcc42168431149e 0x138c1df42058162)) (q (w 0x10b4102805f07bf 0x81605881250662 0x4f66b7813d1101 0x1eac3d489d30bed) (w 0x209c59285f68a87 0x239c2a184c7104a 0x2a3c12289f50e12 0x4942188445027a)))) (q (q (q (w 0x131c592413d9ade 0x239c44985430b8e 0x14b4477866f0ce6 0x4dc4c380c08a87) (w 0xe1c5d9866101da 0xc4c186813509d6 0x220209bc1250926 0x1f4a2a1cd6f0a86)) (q (w 0x198610e821f036e 0x91412d81370a86 0x44005829b0532 0x35b409e842d002e) (w 0x1aec6b582051ad2 0x4de27c82790162 0x242427284690775 0x293c02e89eb085a))) (q (q (w 0x4f605881250662 0x16c48580ef1211 0x181a102c0b10342 0xeee05881250572) (w 0x4940778a2f0265 0x242c1dd8a4289cb 0x9e4058813709ca 0x131c3b1413789f2)) (q (w 0xb8c3d742798eae 0x1f744bb87ae8777 0x13f429445438fb6 0x69c5af833507fa) (w 0x26346b64137826e 0x181e09283fd146e 0x35a40ee836f0ab1 0x2c5a2acc1850a1a))))) (q (q (q (q (w 0x13ec2ac8d6d06da 0x156605881370c0e 0x35b46b485f1163d 0x251456a46bb824a) (w 0xb0c2b8470b824a 0xc540588295186a 0xa6c1618c0e922f 0x22c4105497783b2)) (q (w 0x27dc21881c50b96 0x5c48b8189085a 0x8b44bb818b033a 0x35bc440852d03b2) (w 0x26fc1b685f10e16 0x156435d83150626 0x4dc30384fb024a 0x76c1c545598162))) (q (q (w 0x15640d086bb1216 0x2c409b860709f6 0x2c3416682f68ab3 0x8340c581c51216) (w 0x1be433c8651041e 0x20842968047118a 0x4f43ea88470e96 0x4dc303820510ce)) (q (w 0x1aee2ac8d630162 0x1724107804716b5 0x19bc45285431636 0x219c17e86731126) (w 0x62c0988431026a 0x345448582b9085a 0x26fc2f880ef01d6 0x4f410286bb1ada)))) (q (q (q (w 0x181c09285591ac6 0x99a09ec0b1026e 0x5fc0be82971886 0x816285853d17c2) (w 0x2e0419a85270886 0x4dc303813d034e 0x2db209bc1250162 0x2934568842d07f2)) (q (w 0x13143d3413d824a 0x13143d642679062 0x34b435842b9906e 0x14c6b58c41098a) (w 0x97415381bd134a 0x2f4c09b829b0532 0x354198842d0862 0x2c409e830d024a))) (q (q (w 0x6f4007840e837b 0x10b4527813704ce 0x103a0dec0b10662 0x293c21681bd00be) (w 0x293c1ff80b10662 0x2c409b8c61130a 0x1e94262882e837b 0x6f609b81bd0a87)) (q (w 0x294c432819d0311 0x2ba41308d6714ce 0x1745e989091aca 0x2c409b81250662) (w 0x181e6b289088ab3 0x20da35dc0b1026e 0x20a23eac8331232 0x1f5426188251232)))))) (q (q (q (q (q (w 0x20c426188228fab 0x10b421887d490cb 0x359c30348b18022 0x3541168d6b1162) (w 0x6f427c80b1024a 0x181a458c13710ca 0x22c40d0805b14ce 0x4dc09e830d0ab2)) (q (w 0x15660de84f90162 0x181e4c283ff149d 0x14b44628b250b8d 0x224c4c785f11a3a) (w 0x4d417e86730cea 0x181c43281250262 0x358c43381370162 0x283c0c448b1837a))) (q (q (w 0x2a3c529825b0586 0x286c35d88b11812 0x4942ac85d51212 0x15660de80b1026e) (w 0x1743038a9f0d75 0x6f42ac850f14be 0x6f6058813709f2 0x1566189836b0e15)) (q (w 0x4d45338c2f0d61 0x318405881310d76 0x77460746b1826e 0x2f4c2ce8a530be2) (w 0x445f58a670536 0x3543588bff001e 0x4f42ac830d024a 0x299c35d46b18162)))) (q (q (q (w 0x219435881a100b6 0x4dc09e855918c2 0x1aea2acc1bd0162 0x131460387a500b6) (w 0x614286882f153e 0x4dc2ac85090a1e 0x27bc5db4559837a 0xb0c17e8675131e)) (q (w 0x4d44c8829b10ce 0x4c46b186bb14da 0x175463088651212 0x6f42ac84fb0c0e) (w 0x1d120dec0b1026e 0x130c11145598986 0x26744ea4223964a 0x149c5f082968d63))) (q (q (w 0x4a214bcaf50b3a 0x2c414b8c611902 0x10fc1ff8335034e 0x2d7c09b81251702) (w 0x131c4144129837a 0x13143ca41378f5a 0x107c46b41bd8f9e 0x325417b4297887e)) (q (w 0x1b4c33c86ef0e12 0x14b459846bb8dba 0x25141fc8a288f2b 0x1bcc3d548b187ba) (w 0xfb457349178f4e 0x19a434985c50636 0x1c8436988e71126 0x25de29684ef0e36))))) (q (q (q (q (w 0x20d24b4c96908d5 0x99c3798917098a 0x20cc26287a8922f 0x261e4bb869a930b) (w 0x213c4258853183e 0x25dc2ec49a5908e 0x214c2af884f183e 0x283e263882693df)) (q (w 0x265c546898109de 0x286e2af85810dde 0x28a63d484c71049 0x1a4a507ca0f0f55) (w 0x1bbc23588e707da 0x16ac50d858106aa 0x283c514855f0a5a 0x1a4c4e685cc9437))) (q (q (w 0x261a4e6c4310b56 0x5545ad49878b56 0x28ae29687950b8e 0x2d6a517c4150181) (w 0x14b451585c7046e 0x20d426287aa9457 0x1a9635288c29483 0x212c60f84ef0de6)) (q (w 0x157c56548c3909e 0x14b44258853183e 0x157c4d6869294a7 0x146c1b189f4935b) (w 0x224c33786d30a5a 0xb8c4a543638ce6 0x20dc261882894ab 0x2b2e68b8bd694db)))) (q (q (q (w 0x2b5620e84fd11a1 0x2b9e3fb84c70f31 0x2c6e26183d10e89 0x2db63e684c30f9d) (w 0x1e0a2acc5590e85 0x1cda5ebc7810986 0x2512617c743098e 0x2b1c2b74c3587ee)) (q (w 0x1e5c26387e28adf 0x110c57c44c78252 0x1492563c1251ad2 0x19da620c52b0316) (w 0xce41cf8405103e 0x286c4c389cd0de6 0x19a46b48a4d06f2 0x10c44fa87090da6))) (q (q (w 0x283c51484ef024a 0xe7e49885da8673 0x1bce6b4830d15f1 0x24c61948bad1689) (w 0x2b441fb86f30632 0x2b424e6cd69158e 0x239c3498a1b87da 0x14b419c85c70e12)) (q (w 0x28a427e89cd1ade 0x283c2f881370b56 0xfb458e4339824a 0x29342e48a370e12) (w 0x2752349c1250862 0x19bc21488e707da 0x4d438782f9012e 0x94416a869309d6))))))) (q (q (q (q (q (q (w 0x1bea349c5ab024a 0x28dc38484ed07da 0x10c452685c90de6 0x1642379cd69024a) (w 0x220427688ef133a 0x4c00688710a52 0x2b441f68b63066a 0x49437984eb026a)) (q (w 0x15745e688808de7 0xdb41c5855303b6 0x23bc0ed86d48717 0x2b442348135048e) (w 0xe2c5268b7b09d6 0x1c543888679131e 0x35bc27d852d0b8e 0xce43498ae70de6))) (q (q (w 0x4942f881370b56 0xe2e2638a0f1ad2 0x1ac612886b11219 0x16442ad83b50e05) (w 0x259c27681c51102 0xe1c1c885530aae 0x5543ca43b5941e 0x29c29382791ade)) (q (w 0x35b41a583430026 0x1ac457383b50632 0xfdc5d98c2f046e 0x138c56885ab07da) (w 0x131c5078d69024a 0x9e619c838b0786 0x49413c85f1026d 0xce6529884684f3)))) (q (q (q (w 0x214a120c1930481 0x10c433588471186 0xd0e27e81b5024a 0xd0c1c5cbc508d5) (w 0xd0e09285f104f2 0xd0c53c841d119d 0xd0e13c88ad04f2 0x142458f81b50671)) (q (w 0xed60928431149a 0x212c423852d1359 0x2514429884f183e 0x2512358c3ed07ee) (w 0x233c58f83f70a12 0x1ac44b446f387ba 0xed437984fd036a 0x9e41a183dd0786))) (q (q (w 0x9e609285f1024a 0x4a43cb84c50fc9 0x318435289168687 0x290413384ef0b56) (w 0xcec22888c6876b 0x145c29a8a8d1676 0x171c38486d3132e 0x10242ed82dd05c2)) (q (w 0x13bc1da898712ee 0x6d42af82670a5a 0x29042d5834318c2 0xed627e8279130a) (w 0x99c2968d330b01 0xed41e181b50abe 0x16ac630898509fa 0x29321dac2791482))))) (q (q (q (q (w 0x24fc456845186d6 0x88410b46a5824a 0x10fc228870a8d63 0x31842a181250de7) (w 0x1fe426287988df7 0x8840de82d51856 0x19e417e88ef05f2 0x13ac09a85c70e2a)) (q (w 0x1a94133852d0df6 0x16ac2a18c61024a 0x9e415c83b51482 0x150c5268124837b) (w 0x149c29585c6876b 0xed4630832f175a 0xfb42c888e70e12 0x29040da8ab909da))) (q (q (w 0x1a9613c83b518c2 0x8dc3a284c50e6d 0x171c388898f0b0e 0xf7435282670a5a) (w 0x16ac0de83c307ca 0xae45208c61024a 0x6f609285f104f2 0xa2c13cc09715b5)) (q (w 0x17242d485a3048a 0x1ba4371865f1126 0xd5454684c70862 0x21d40de83fd08d6) (w 0xc4c46b84ed09f2 0xff451481370cfa 0x19ac43a44c5837a 0x11ac4c68125098a)))) (q (q (q (w 0x4942f881bd07fa 0xff44c68d4088d7 0x11ae23581bd024a 0x14ac262c00f0a4d) (w 0xcbc37188930b96 0x2b2c1aa84ed151a 0x10c449f832f1a36 0x352352c125087e)) (q (w 0x235c116840f00be 0x1a9413384f91232 0x10fc22185f10572 0x6f42a18c610862) (w 0x22b42358125130a 0x1692352c46b18c2 0x224c14585c7048a 0x160437c86f10cbe))) (q (q (w 0x99c27c855f0a5a 0x17c404b8ab90572 0x25144588a4d07f2 0x261435283c307ba) (w 0xd0c2a18c61024a 0x235a15cc1bd08d6 0x1b4c33484ed0be2 0xc6c20e89f50e12)) (q (w 0x114449f83b904ce 0xae40de8431087e 0x11ac0928c610a86 0x99e2358c61115a) (w 0x25141da83f915a1 0x31842a1826707ba 0x6f609281bd08d6 0x224c1468c410b8d)))))) (q (q (q (q (q (w 0x25c39187210cbe 0x11d4194842d0d36 0x16ac51484c7037a 0x261c6b74267826e) (w 0x11d427e8a2904ce 0x293424a8137141e 0x6f424884930632 0x2ec2133cd69024a)) (q (w 0x94438d8ae71396 0x16444e888e7048a 0x119404b856d09da 0x109421683ed08c6) (w 0x35a452684c708ea 0x125409b85ab0926 0x99c19581bd024a 0x124c6b48a0f0632))) (q (q (w 0x313409281bd0922 0x2a9c2e34137837a 0x1b4c32f87090516 0x14b427685170dba) (w 0xc6c1948d6f11ae 0x131c526831910c2 0x28ec04b8491092a 0x26340de81250926)) (q (w 0xc62133c13707fa 0xff44c68a4d0d2a 0x1244249813704ce 0x6f209bc125037a) (w 0x4de09b812509be 0x22b409284dd0379 0x49426f813718c2 0x295c2b64137837a)))) (q (q (q (w 0x4920dec6cd11ae 0x1aec28c426789ba 0xae62968193045a 0x21621a1c4431159) (w 0xed642b878b0776 0xee6536822314a9 0x16142ef8b1b1a1d 0x1146077849a8777)) (q (w 0x4dc4ba82e3100e 0xf4411b873088c7 0xbe45928b5b0cea 0x53c399446b9296) (w 0x11ac2a1c14b098f 0x25f43be45a588c6 0xf4405684e502aa 0x1e0439a87550f1a))) (q (q (w 0x2b0a34dc1370f22 0x13941db86a58a56 0x224c5988a2b015a 0xf4411b877312ba) (w 0x2d6c59986710ce6 0x4dc4a582f9164a 0x10c4092844509fa 0x1a6c23185a50a86)) (q (w 0xede09284450862 0x3ac096841f148d 0xce21dbc137076e 0x1d2c20e83d11596) (w 0xedc526867d1042 0xce627e8431024a 0x27d42e586a50769 0xed617c86731126))))) (q (q (q (q (w 0xce41dbc72b026d 0x3ac50f8b228673 0xff44c6815101de 0x156219cc1370672) (w 0x1c5433c8989076e 0xcd426281308a87 0x14ac262c137015a 0x219433ec8930b96)) (q (w 0x8dc4c487d50ce6 0x298c27384310ab2 0xedc09285f1088a 0x4942f884e70672) (w 0xe6c0f980388673 0x2c9c3be40398aae 0x13ea34dc791196a 0xbe41da86730cfa))) (q (q (w 0xed6218869b08c6 0x169439a81550ea9 0x3ac1b680390aba 0xedc09b8125137e) (w 0xff407780eb076a 0x11142188a37137e 0x1ffa1dac137024a 0x139438a80cb13ce)) (q (w 0x7142e4849b015a 0x270c6078c210c8a 0x14240c0850f030a 0x10c41da8a4d030e) (w 0x139c09480310be2 0xce619c8137024a 0x27d429584c510c9 0x139c2a184310b96)))) (q (q (q (w 0x494222833914c6 0xed626188328673 0xce21dbcce30abe 0xed4412426784ce) (w 0x252c599846a8673 0x4dc0b3813505c6 0x16bc5fc43b5824a 0x14dc2e489c50b0a)) (q (w 0x2cc4449898f0a72 0x26241e886730cea 0x21443a98829046e 0x217c42e87c51032) (w 0x4dc0b38135076a 0x21c42d43b5824a 0x18c4351855f09e2 0x170c29685ff073e))) (q (q (w 0x309c2c044638a06 0x13162e38b330b56 0x157c2b3881508c5 0x263c26285c3073e) (w 0x19cc33a88e71126 0x113c54482e30cde 0x5ec124828888c7 0x15842b1818b0d06)) (q (w 0x300c29c85850a46 0x2cc44a4898f0a56 0x26241e8866f0cea 0x21443a98829046e) (w 0x217c42e87c51032 0xed421a843b08c6 0x49409b8167026a 0x16ac1cf43b589fa))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc3b8855f05c6 0x59409a83b50ede 0xca1dac125026e 0x1e3411b898907a2) (w 0x1e443c087350eaa 0x48e091846c8067 0xcc1da83fd14e2 0xc40b0816502ce)) (q (w 0x4dc094812509d6 0x1194096403384ce 0x52c3b580a3167a 0xb8c60f89a7026a) (w 0x143c42987891386 0x124424b83190a12 0x49401984750926 0x4942f88267026e))) (q (q (w 0x2c944628b5a8067 0x4d4235839f0b86 0xe7e092813702ce 0x10a201cc36d0071) (w 0x34ea091c1370246 0x6040c2850b1586 0xe418c81870a12 0x224c4c7839f0aba)) (q (w 0xb8c54486730cea 0xfdc0b38161026a 0x49409b84eb0246 0x1df201cc2670066) (w 0xc6434989bf01de 0xc401c87890f1e 0xfdc09b81610252 0xcc09284eb0246)))) (q (q (q (w 0x280c403403984ce 0xc644df80cb01de 0xe4429885f0f22 0x58409a81290062) (w 0x13ac09183f7026e 0xff41338033024a 0x99c09284eb0246 0x1dac0b1874a8067)) (q (w 0xb8c4d3814b029e 0x4dc4298789183e 0x124424b88750632 0x49401984750926) (w 0x12da019cd6b04ce 0x1ee441a87190492 0x10ec24085391016 0xee42ee85c7086a))) (q (q (w 0x19c44ae82e30446 0x298454486731126 0x194a01cca6d0252 0x21942e0827109ee) (w 0x2f429682690116 0x174440587b90b8e 0x22e5368481091a 0x14d40c589f310c9)) (q (w 0x6c27a853d035e 0xf6438c86cf0352 0x2f42e58b2f0876 0x4a453088090f6e) (w 0x157c2828893046e 0x16d42d98589076e 0x202c3dc80bc8247 0x16d409184c3118a))))) (q (q (q (q (w 0x33b443241238b66 0x171c045852d0626 0xedc01c81230bba 0x224c4c783bb0aba) (w 0x19cc33a86d312ba 0x2a2411b866f0ce2 0x2f5c531855905c6 0x4d40b0816502ce)) (q (w 0x29b409b812509d6 0xe601982671ad6 0x354045c0a31531 0x53c1168a630ab2) (w 0x19e454482f70296 0x4941718a270e46 0x2a645b64123826e 0x298c2ac822d0146))) (q (q (w 0x19e40a5814f05ee 0x289c1118723134e 0x11d409b83390246 0xe42038bd705c6) (w 0x297c6b58a6d024a 0x3d424d41238066 0xc6406a839512ce 0x21941fc8a570572)) (q (w 0x6f427684f715a2 0x4a4530813709c2 0x101c1338d6b14da 0x4940198a5f0072) (w 0x277c09640f58246 0x298c091c0a3167a 0x88c4d381350296 0x101c5eb82e301ea)))) (q (q (q (w 0x35ac536803908ea 0x494133803314be 0x24cc3a64033826e 0x52c0aa87348073) (w 0x90404b836281eb 0x216c49988348353 0x90665a85ab16b6 0x1e2c2af852d1379)) (q (w 0x9044d382e30f1a 0x4dc198890484cf 0x216401c878a8573 0x6a447740399062) (w 0x4dc0188193045a 0x120413341a98252 0x19e444e873484cf 0x171c0a6871505c6))) (q (q (w 0x19ba0a6c55f0482 0x13bc4c489051782 0x217c3b987530fba 0xe429681a9029a) (w 0xe609285f1026e 0x1e3442e82671065 0xe609285f10072 0x49401984e71159)) (q (w 0x6a64b88136829b 0x6a427c829713d5 0x4942f88033115a 0x4da0d4c14d026e) (w 0x3d401c41238246 0x4bc23383bc8483 0x15c120412f826e 0x101c0918a59025e)))))) (q (q (q (q (q (w 0x6d40a6813709d6 0x6a427e81250066 0x4be26387548247 0x172a01cc2410072) (w 0x4942f885c91132 0x1dcc48c876c8483 0x2f8c39d42678ede 0x324c13389890e9a)) (q (w 0x17c409b88670072 0x10844704039824a 0x49421f81370262 0x19e44cb803884cf) (w 0x6d412087150e12 0xae4133805709fa 0x6a40918431088a 0x53409281370066))) (q (q (w 0x22b420e898c8073 0x269464388c28247 0xd3c5e587070246 0x53401c831510a6) (w 0xe601981250be2 0x10844eb85310079 0x4dc0b38057077e 0x1bcc456403d824a)) (q (w 0xe609280330072 0x1d2c38a86791311 0x1dac1a7803d13ea 0x111401c8185062a) (w 0xcc09288ad0862 0xf645680328073 0x1c2420484ef0d71 0x27bc461884f183e)))) (q (q (q (w 0x270c6278ba11a76 0x142c1a78853163e 0x6042878185062a 0x132432a81870a12) (w 0x494265839d089e 0xe2a02bc137022e 0x15c51a803d0cd6 0xcc09280390be2)) (q (w 0x6c0c881ae8067 0xe604f89ea8037 0x110c09b83290cfd 0x4f201ec033024a) (w 0xc441868137015a 0xeec00d871c80af 0x263c40487b70b8e 0x19d458d895d1126))) (q (q (w 0x2cbc11b86710ce6 0x298c2ac8a8905c6 0x5840b2816717ae 0x298409b8125026a) (w 0xeda00dc52d0252 0x88c27d89bd0ada 0x13ac23a837100ae 0xf4432852d0036)) (q (w 0xcdc18685f114da 0x6e09280330886 0x6c01983430249 0x35b405681368037) (w 0xcc00d8311061a 0xce1a488608037 0x28c5e980111641 0x15e0568ae2807b))))) (q (q (q (q (w 0x4dc09284e309d2 0x9f404a401b8036 0x4ba04ac0c1018e 0x52c3be40f581ea) (w 0x12fc41b41238ebe 0x20da092c85d1052 0x289c41941299a52 0x4de00d8b12825f)) (q (w 0x1cd209ec0111155 0x1daa0a6c1430276 0x1ea20b2c7eb0136 0x6a63cf879d150a) (w 0x6be00d80e108b9 0x2e32111c0450ea5 0x1d7c39f82370136 0x6c09a816b02da))) (q (q (w 0x99e09e89088483 0x1e8214bc0e11659 0x5060a0876718ce 0x20fa15ccd511039) (w 0x56c3a14339828e 0x56c3a24343903a 0xd8e0a3879e8693 0x1e0a19cc3390f51)) (q (w 0x1d521c5c79f0276 0xabc513439f827e 0x1ad438d8549097e 0x1cb439788a31422) (w 0x1dba157c01b0abe 0xb5409743b582b2 0xee600d8a80876f 0x56c1ddc1630e7d)))) (q (q (q (w 0x332c62343d98fb2 0x1b3425c44218036 0x10d65b284f7072a 0x6c2f786791709) (w 0x118e2848bfc8877 0x1196186830f0961 0x2762233c3ed1509 0x1d1a235c4b502ba)) (q (w 0x12366ad876702aa 0x126a25bc0551645 0x159451144c3826a 0xe546af44c58392) (w 0x1082263cb6509ee 0x13142ef44c981c2 0x257449480e30b66 0x1cbc0d48421097a))) (q (q (w 0x1ea43d18589156a 0x131616a87a10036 0x3840d78667056d 0x16cc0e4835689cb) (w 0x12f4543892901c6 0x1e4c3ce872f0842 0xb5427287a10f46 0x13b468944e58036)) (q (w 0x14e643b81248a63 0x10822a1c2d51a0d 0xd6c157455985aa 0x32c261843a855f) (w 0x1ea2261c4750ab2 0x25742a184c3055e 0xabe00d8475156a 0x1aba126c98d0499))))))) (q (q (q (q (q (q (w 0xfb412644c38036 0x159607085588a87 0x2de2157c475055e 0x17722d2c407066e) (w 0xeda2e0c2b51916 0x6c23a82af0e52 0xede0808ae2855f 0xb6616c80d70841)) (q (w 0x2ca22e4c1af0351 0xf343938d1f0b86 0x16943c045d18036 0x2ad416c867912ba) (w 0x202440f84750bde 0x6c16a88210f6e 0xc744db85168b4b 0x39407185690b6a))) (q (q (w 0x177c2ee8b790a5a 0xb545ba878b0842 0x10d43c387770efe 0x11d416c82af0b4a) (w 0x2ad44ae85ef0cf2 0x194e00d89430dc2 0x1efc20383370e31 0x19a232ac8471026)) (q (w 0x181418e86d109ea 0x14b4436886b16f2 0x141423a8b750caa 0x16d42d98b650ad2) (w 0x11d42ef85dd0aba 0x17bc33c853f0b12 0x250c3708ab512ba 0x2d0450e46558036)))) (q (q (q (w 0x1952333c01b15de 0x194c15785a505aa 0xc6c27686688b4b 0x195609e812a8ca7) (w 0x1c7213bc7b704ed 0x19c641e87bf0392 0x14b44368ceb02f5 0x116c18182770ce2)) (q (w 0x14140728ad107da 0x6c2b385690b6a 0x10842ef85dd16ea 0x25744b785ef0cf2) (w 0x1b843978929156a 0x39616a801b1286 0x39213bc0a30ca9 0x14fc23a85a5098e))) (q (q (w 0x142411440e5855e 0x6441464567830e 0x1a0418e83668b4b 0x16d45b2817b1062) (w 0xc241e5855d0ad2 0x2dd45bc85df0bba 0x1cbc33c895d0d3e 0x14fc23a85ef156a)) (q (w 0x206c3dc882d1016 0x394157801b05aa 0xabe2b2879c81cb 0x99e05783b704cd) (w 0x2c021b3c01b12c9 0x4a429c43b7827a 0x6c0728475086a 0x25bc333885c8253))))) (q (q (q (q (w 0x6c4298ab5150a 0x12a412683ed086b 0x20a423a8129094a 0x2c1a094c0e5106e) (w 0x159600d814715ca 0xd6c2b286430f59 0x210c26383cd10ba 0x20dc41484750252)) (q (w 0x21dc45e412981ca 0x1e4456883ed0acb 0x6c072883708ea 0x15b432984248ad3) (w 0x2c1c09283ed06aa 0x1c5c3d680e1035e 0x2ad44a1896f0dc2 0x6c42c883708ea))) (q (q (w 0x4a44298569080e 0x32c13b412981ca 0x4d40ac845d0ee6 0x11d455a896512de) (w 0x2bc43d642778036 0x2b441e683ed04ee 0x20dc23a81291086 0x39600d80e51052)) (q (w 0x392094c13b073d 0x32c2ac427789ba 0xe7e0ae80a3025a 0x20741cf84c10f39) (w 0x384262456985aa 0x15a41cf84c58ab2 0x113426384b508ea 0x39413b8465082e)))) (q (q (q (w 0x13c1a4843a873f 0x20ac0ae80a30262 0x15a4260879e8ad3 0x11341cf882b05aa) (w 0x39420b8465096a 0x5745ca439f84ee 0x206c15785598ab2 0x13162ac84c4855f)) (q (w 0x1704065804f0255 0x257409a83630692 0xb5455a8a811272 0x107c15784c51056) (w 0x113421884f911ae 0x2e54210412b8036 0x57405182d508ea 0xae444a8ab2855f))) (q (q (w 0x11d440e82af0f3a 0xa6c4d142af8036 0x1400781dd017e 0x41459b859d00b6) (w 0x154c2ab812d0262 0xaa4082c0a302ba 0x1e820eec417089a 0x288c27243498992)) (q (w 0x38c28385b30392 0x1cbc21084bd1252 0xb5400d85890692 0xabc0ee8557038a) (w 0xe541bc843108ea 0x38e20b844d0712 0x20ac08283631501 0x11d4226812b01c6)))))) (q (q (q (q (q (w 0x119425a84310552 0x105c2588389072a 0x6c1cf827701ca 0x4ae59c87a881c7) (w 0x2bc48481010261 0xabe1e6881a83bb 0x1e821a4c35b1519 0x235a1cfc82b1966)) (q (w 0x108642e84f908ce 0x28c09680cb0a71 0x2c1a25ec01b02ba 0x131600d81471522) (w 0xd6c26284bd0f59 0x20dc421882910ba 0x51c08287ac897b 0x11d422684bd1502))) (q (q (w 0x210c25a84310552 0xe5442984651786 0x38c07284170962 0x1e32071c01b04ee) (w 0x39600d8a85117a 0x41621480af0dbd 0x6c55a896f01c9 0x6c579878081cb)) (q (w 0x10a404b86e484ef 0x39425f83ed0f52 0x183455a896f18be 0x1d0a20bc01b0e5e) (w 0x29d225ec79d0286 0x17c407144c58656 0x20fc557876e8993 0x6c3978a851252)))) (q (q (q (w 0x20ac5128a8089cb 0x142c56145398036 0x2b4c3b145598a12 0x139623a84e48ad3) (w 0x20ac3b28a2515a5 0xed441f45c18036 0x17042728a85076b 0xcac59f44e588ea)) (q (w 0x177623a8a851096 0x20743c0815315e5 0x5243c246538036 0x24a4682883f0293) (w 0x6c55a872f12de 0x2cf41f680e48cab 0x20aa32ac6530caa 0x194c32a86718e4a))) (q (q (w 0x21a43c246558036 0x12fc21280d70636 0x3944b7869f07da 0x6c1ad8ab50e5e) (w 0xfb459e83b48ceb 0x20aa072c0e50cea 0x39433ac78302a6 0x1e02072c6530caa)) (q (w 0x194e40e881b1952 0x396264847501c9 0xca43538cfb0ad1 0x11d440e8821167e) (w 0xed232ac01b095e 0x2cfc47483290d4e 0x2a14494884b107e 0x6c25784750e5e))))) (q (q (q (q (w 0x12bc256824d07da 0xf8c29c43b58caa 0x2cfc19486a707c7 0x11d41da882f1056) (w 0x38c07284af0992 0x6c49d8d04876b 0x195619586a68a73 0x32c29c81590ec6)) (q (w 0x1cbc4b7892908ba 0x20744108b3f156a 0x14e600d84af08ea 0x139405185dd0859) (w 0x39426480e30a72 0xed427c810507da 0x195459f41058552 0x12bc082882f0b82))) (q (q (w 0x1324071847501ca 0x1e1422587a081cb 0x2ad46a7896f107e 0x2bca082c01b082e) (w 0xed600d87810572 0x353c3c2813b0f41 0x41608283b4882f 0x105c08286711035)) (q (w 0x6c07284c908ea 0x316458387a0820b 0x2a436f43b5907e 0x1b7a272c3ed0852) (w 0x10a412680a909f2 0xed468285c907da 0x2ad4397896f1252 0x4aa29cc01b0552)))) (q (q (q (w 0x14e2095c01b035e 0x38c25684af08ea 0xfb443b812a8a73 0x12b42578475049a) (w 0x139467c412b8036 0x2ad44b783b50b92 0x4ac27c801b0552 0x38c23a85390572)) (q (w 0x41608280e50992 0x206c41583630e49 0x11d426480e5020a 0x21dc1da40e58036) (w 0x179c5b241058036 0x132457987848257 0x221464443b58036 0x173c17c82fd059e))) (q (q (w 0x19e438487bb1072 0x162409585ef1146 0x6c07184ab01ca 0x144c25943b5876a) (w 0x13265b284f7072a 0x9da272c5f11055 0x11d4397892911d2 0xc345de42778036)) (q (w 0x9de13b83b48a73 0x142428782630b41 0x99e1338b3f030e 0x42c4d18c7b00f1) (w 0x2a8c49384b7018e 0x32f40ae80a3004a 0x1cbc1e189291a0a 0x99c00d847512ca)))))))) (q (q (q (q (q (q (q (w 0x38c13b83b50552 0x170609580e284ef 0x1e7214bc01b052d 0x259414b85c9879a) (w 0x6c3e442978036 0x9dc23a82971036 0x2c45b54277876a 0x6c2b28784852f)) (q (w 0x2b441f685f1076b 0x25e22b2c0e308ea 0x255c0c988eb0746 0x2a8c0f687e7045a) (w 0x6c4a186e1096e 0xc6c58286de896f 0x1d9c21484250152 0x1e840d7813f07da))) (q (q (w 0x22144628747096e 0x250c37786b50dc2 0x170441e88a30e5e 0x11d42b284ab103a) (w 0x4d407280e30552 0x38c272801b04ee 0x2aac3898586835f 0xf34393852d0866)) (q (w 0x1e1c3bf878b0392 0x1bbc35a88bd0ca6 0x132c451872f0d7e 0x54c3c144b78036) (w 0x10442598379096e 0x11d40958ad107da 0x39413b853f0b9e 0x12de0d784cb01c6)))) (q (q (q (w 0x99e59f82671ac1 0x99a272c22d05ed 0x6bc25b82a90e2e 0x19a22b2c0e304ee) (w 0x2bfc37084ed16c2 0x33e46aa85e71286 0x4ac18884af0aca 0x6bc25b82a904ce)) (q (w 0x6c07180e504ee 0x6be27b893081cb 0x212a133cbd90ec5 0x9de410898d08ce) (w 0x25bc41f81491039 0x11d413b8ab5064a 0x52607180e50036 0x6c540872719cd))) (q (q (w 0x10c423a8149064b 0x2a9c331414981ca 0x35c16983ed15da 0x6c3c283b5107a) (w 0x11d40a484c9064a 0x39407184dd0862 0x135458786ca8293 0x20ac3c1815305a6)) (q (w 0x10c423a84dd0292 0x1f9a0a4c01b01ca 0x25c0578245159e 0xfb42d48a3b0b46) (w 0x11d40828a851192 0x6c41f881d1076 0x2f9c5dc883c820b 0x10c441d8b3f020a))))) (q (q (q (q (w 0x52425784ab01ca 0x15a2082c01b01c6 0xc9600d84310e4e 0xc9445487271041) (w 0x39423a81050862 0x4160718149095e 0x20bc41588a907c5 0x52425584af020a)) (q (w 0x38e07280e308ea 0x39654f8261168d 0x2ad2082c01b1515 0x13b41a4414998ca) (w 0xed64cb88d7064b 0x1dd21f1c01b19b5 0x3d2233c7570296 0x3d60568131009e))) (q (q (w 0x1e32094c12908cd 0x11740698781150a 0x6c0d48ab512de 0x12de65c882888cf) (w 0xb8c42e81490f59 0x318c55a45658036 0x1e443c6835b0abe 0x276c0e284b70aca)) (q (w 0x4141f1822103da 0x12de00d8475026e 0x25bc22e80cb0935 0xfb425b801b156a) (w 0x1374270847515a2 0x3d409444b7896a 0x12de25a84e1096e 0x341a2b2c4e10969)))) (q (q (q (w 0x119a2b4c01b0e52 0xf42228ad107da 0xf623a84b5096e 0x1b22233c0a915f5) (w 0x2b342f744b78822 0x17063be85a38036 0x4ec0a783bb0f31 0x1df440385c10246)) (q (w 0x290c533412381c6 0x259c1f180d48777 0x12d425c83950712 0x193410645c19726) (w 0x4f40dc855b045a 0xe3c2ab81d9038a 0x259c2b280d5072e 0x12e41ca83890246))) (q (q (w 0xf45c984b5096e 0x1704091438f8036 0xf625a803d096e 0x15e02b844501e9) (w 0xe3a091c13b0f21 0xf402b8129088a 0x4b201ec4b50aca 0x1d9459080a3138e)) (q (w 0x4ec0a5814f0f3e 0x11d4394812e80af 0xf441b878305c6 0x4d4661438f8036) (w 0x15c66143978036 0xe244b380d5072e 0xe3c25b84b9072a 0x20dc3fc878305c6)))))) (q (q (q (q (q (w 0x12d45c980e3007a 0x97c3e9403d8036 0x3565da8b6280af 0x99e40e8cfb04cd) (w 0x15e1648057058d 0x2e3a1c7c1a50b61 0x31745408a850862 0x6c3fd87f71006)) (q (w 0x109e1f68426872f 0x299a25ac4331445 0x12e60d384b78162 0x1fec0a383d90f31) (w 0x16c6542883e8acb 0x28ca2e0c0e91275 0x1c6c1a485d9153a 0x1acc49a898f1422))) (q (q (w 0xd6c261845b05c2 0x9322eec01b0abe 0x193625284a91836 0x1bbc38d8a93173d) (w 0x157c37389971252 0xd22329c01b079a 0x19343fd86530a62 0x200c40385dd07da)) (q (w 0x144423a87ff0fee 0xb1c4b786c68a63 0x6c2b482cd156a 0x11744488b788ad3) (w 0x228c4b7895d0cde 0x20543e08849156a 0xcdc2b48435150a 0x11d4284859d080e)))) (q (q (q (w 0x6c1f684a9094a 0x2d144978ca48ca7 0x15a42038943048a 0x6c23a88210fc6) (w 0x137449884068cab 0x19c42ee884a8ce3 0x193221ac655086a 0x10d22eec5090ca6)) (q (w 0xfb4254851108ea 0x12e425285dd11ae 0x38c01e85310be6 0x14c619a8902886b) (w 0x20a44128ce30a8d 0xcd40d285288bbb 0x194e5ee88428a53 0x25ea32ac22d0c7d))) (q (q (w 0x1e843b3822d0096 0x1d9c09f801b0fce 0x30ec097467d8f42 0x2ad450c895d0a8e) (w 0x11d433884ed0b3a 0x193441b88330abe 0x20aa326c01b105e 0x11d432685d18ba2)) (q (w 0x206c41987f9106e 0x10d601e80e3086a 0x11d43fb8a851005 0x15a466f842c8c9b) (w 0x1f8c60d84070656 0x15a600d84751042 0xdfc17082dd0d79 0xcdc22e8b79192a))))) (q (q (q (q (w 0x19bc37787090a5a 0x2154203896f12ba 0x108466387c11092 0x2a1413b8ab51146) (w 0x359c2b48c930352 0x235c1f6864d08ea 0xf421a84f90d9a 0x2bf2210c01b01c6)) (q (w 0x10842f9445d81d2 0x1a142d289aa8843 0x16cc1e38097025e 0x1f94216895d125e) (w 0x2ad44a18abf1652 0x20b44058d670656 0x20cc41b855f0f72 0x101c00d83370a5a))) (q (q (w 0x20bc27c84751836 0x1fe441985d11062 0x11d4210881b106e 0x4be21a803d01c6) (w 0xeea0eec05b03b9 0x11ac62e44218162 0x38c3fd847507b2 0x18c420689aa87b3)) (q (w 0xf1421985ff0d0a 0x51c26089651502 0x1b840e483d90f32 0x1f7c39789431252) (w 0x1ecc29f858908ea 0x201c3fa87fd0fee 0x4bc26388010ff6 0x1a121ecc01b01c6)))) (q (q (q (w 0x14b45db8bbf16fe 0x200413785b30ba6 0x1c243338b7919e6 0x25bc4ae866f0dde) (w 0x1ecc3ff8ab51146 0x6c40387f50ffa 0x12942548407066e 0x4bc3ff803d08ea)) (q (w 0x1e62206c0e30fee 0xf641e681dd1706 0xf423a840d0ff6 0x77600d80e30fee) (w 0xf663fd87d918b9 0x1fec400822d1a95 0x7b4097840d098e 0x6c07187f703ba))) (q (q (w 0x103611089da83bb 0x264221ac01b1516 0x76c1628ad10b3a 0xb2c2ce8ad088d7) (w 0x29342358109048e 0x76c01e84a908c6 0xe244b34109825e 0x2b7c2584247872a)) (q (w 0x7740978109048e 0x6f460d81ae88d7 0x32520dec4f70ab2 0x131463e45698a5a) (w 0xdc42b684ed192e 0x250c370812f19b6 0x15a45bc456d8036 0x1f843d887e90fda))))))) (q (q (q (w 0x11d4116856d0fe6 0x7b420383370952 0x1bbc3378ab512ba 0x11ac0de88a30e12) (w 0x352400d803d025e 0x118c01e81dd09c2 0x6f601e84a9025e 0xa5e60d8297080d)) (q (w 0xf40de82610ace 0x91432341bd83ba 0x17ca0eec2110cb6 0x13b444141bd837a) (w 0x67466c8c228423 0x2c41dd8a67089a 0x12c4072838903b2 0x396097846515be))) (q (q (w 0x766208841b18fd 0x250a20dc1591255 0x20c40c9852d12aa 0x101c08481af0f9e) (w 0x20bc097803d1836 0x6f43f280e30ff2 0x113409e41098036 0x6be56f85c108ba)) (q (w 0x1e7c1b1804b03b9 0x1f3c0e28193035e 0xe541c482470aae 0x20ac4188adf0962) (w 0xf40848465098e 0x38c3fc881b025e 0x42600d81bd0fca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134346),(13,95),(17,7969898751338826875028),(24,12215115830),(25,73450766964291902237212876),(28,113810192195737),(30,9298253509369731334300),(43,73450656103665879947215002),(49,123707272953910),(57,1040418382992457758),(61,15089733922307694649371),(67,111838108835827811588194388),(69,96217938993297),(70,10183021592041931055122),(74,65289816399338940839149704),(76,8670956117324985655441),(80,824246153520562329),(94,37782953726089375183700002),(97,534854176828936409132123234454),(98,53332622573593),(102,15089733908563597959195),(103,990912328102273181),(106,127008089964719),(108,14351864159359312584731),(110,470969739345992489385703566724623493185554),(113,1094496220117319739),(114,623995230308510007671643398327),(115,222849156487367541195838472202),(122,720663362023915553),(126,927841585306673206),(130,393248),(132,9298253509369731334326),(137,15638077608),(145,1134992876326101023),(146,856730678146176996341057290266),(147,127008760971415),(148,86871888822305),(149,76473524266718039000170702),(155,491552),(156,4543650983795518313923633574314014),(158,1769615),(160,1008893188151312417),(164,32342234076958386618097693),(166,85771570913311),(168,8412701705241055789210),(171,1135035762783133774),(177,10671562897),(178,1031424380426772503),(184,8486511180284925698087),(189,14905419600110310195234),(202,1324087980348211239),(203,1324114368627277863),(205,1040428282691272873),(207,1040455771018895529),(212,70730204155700334916419614),(218,15503999183),(220,62870562861605474578579596),(222,9298253509369731334235),(227,247607957310063223079140941863),(228,1585320401323024457),(231,19949416053143706691321866),(232,2150183021712667094620374800023562),(233,10994736881380184383498),(236,1094496219781619895),(239,109417084843002236905455690),(240,1053944579802652841),(246,11677712430),(250,130307833036971),(258,599233407466489758337000063126),(259,37782400260703023943385119),(264,1364715488643178534),(266,792729752825061391),(268,792729752825872427),(273,9297807599670978142223),(274,711652310518538270),(275,102816485294234),(276,1135040711928217778),(281,175924612169745),(287,11879694480),(288,557129238669591904271804588063),(291,1058467422225785007),(294,8966158070098249269452),(295,15503999142),(298,13651113095329265180691),(299,163425616602537183590800834570),(300,2312442300355490579888528234397714),(306,8929070911221921120426),(307,1008919576429953102),(312,15385107008019447037972),(314,1139531114798727325),(315,8966171588043553341531),(316,15503867927),(321,138554908508349),(322,2515308503280075520234416035397666),(328,423355959239458838),(329,1040432681274720431),(331,1026944424931156125),(337,12416630936),(338,175925014822929),(343,981897974974726225),(344,7505387856700126030729720984199195),(348,1008919576832491553),(364,8965680620359905665053),(370,2515266397298923014271456770277404),(373,6973711533059362496566),(383,61057653792546199668441134),(389,14499591248083033849922),(399,179225630408775),(400,179227241021511),(402,13356465095207786602575),(403,936862535504175246),(412,1053965468711075873),(417,1008919575892967457),(419,133606300934345),(420,13356005718149586182223),(423,15369625702),(427,247615514018881117783834509330),(430,127007620407462),(432,12765628834200420605963),(434,12175328513094859710474),(435,53332488618016),(441,1053962723422486682),(447,14942272563556993196059),(453,981871590655082529),(454,111611974123661),(455,127005405601937),(459,4746638506658633344638558453317664),(460,16913375373),(463,5801323809674264364125649811922976),(466,15503999119),(468,206716575572072),(469,1666430276807319634),(474,8377259161538005623649387558953039),(475,7969930276536218427532),(476,53332488683552),(477,1094493469257687190),(492,1008908581313675322),(495,1013429227063132302),(497,385056),(504,7017998479299053705295269300813850),(505,1824007332746125330),(506,1801502528748806162),(509,1026942225773822109),(515,1026944424931295389),(518,11745443889),(519,1026940026213752974),(521,133605831123122),(523,123155906789409),(525,436899746691801113),(528,133605159821495),(531,118757322809415),(538,11745443872),(541,8389091360),(548,1026944424662892697),(549,104576031414278396255133725),(552,120409073909919),(553,1089998118048170185),(554,14496194583),(561,1058471821144867020),(563,118759538180249),(568,986403780672307293),(569,120410617364555),(577,123315045737123898500644930),(578,123314123386407213708361757),(580,175925417476125),(582,123155504037921),(583,2515266406971510306941989988876316),(589,10738720922),(593,1139536065151606984),(595,1139531116141191322),(602,282280555681626284707690381330),(603,133603213631654),(604,133606166454455),(606,927828394321231905),(607,12765628834750780792858),(608,6510051359),(609,37782879880570134554337340),(610,125358017421465),(612,5132051339615880619121600573849756),(615,61147003087371404818831084904031780930),(617,3948026603128125538351),(621,1040432681274695830),(626,21475328047),(632,194620672491619),(633,194621209362531),(634,194621209395299),(636,15705358563),(637,16242229475),(638,16242262243),(649,139104530219221),(655,133056142303399),(660,15503999151),(663,1657384043413250121),(664,15571148975),(666,1612345298024587305),(668,1008927827197239452),(670,15638003880),(673,8966158070098249220179),(679,130305953980587),(684,1892581),(685,927828394320977935),(690,123157785034785),(693,307042076882487431396084695084),(695,8929264587446643253417),(696,1058458625931321514),(697,138554371817676),(698,9298226494914899878030),(699,130307833036972),(700,138554371571884),(709,125358218330254),(721,8388870173),(728,70730425021196976469459023),(732,13873626950668336824372),(733,118760544854169),(734,127008761110703),(735,134706416484532),(736,102815008792729),(740,927828391167139870),(742,206715971493976),(746,133055537922191),(750,109417084888092659004588074),(752,1139545412208287850),(757,76473524203656097062863002),(759,3539038),(762,1751936541212688394),(763,13651113095330943262770),(764,1769950939722170378),(765,1787965338231652362),(766,14315123789751604543522),(767,14315123807345938333762),(768,1823994135250616330),(769,1842008533760098314),(770,15089887040847405711394),(771,133055538389142),(772,133605361270938),(773,1058449279075868826),(774,3514655),(775,3547451),(776,120960976576539),(780,113811266068646),(782,1094503917571219669),(783,1026937277300465809),(784,2842911),(786,232747236229651964539936358414),(787,270248416590954522),(788,3547423),(789,14499591230488700059682),(790,86441664338046867269173273),(791,2515266397298923009767857142906908),(792,3187043),(793,3187015),(794,133606032556210),(795,3186983),(798,3186987),(799,3837359667078278545440),(800,3219787),(801,15503917215),(802,1089970077414260850),(804,1657393389530382384),(808,3547439),(809,1135035763991093344),(810,3837359667078278537248),(811,114363102060686),(815,3547447),(816,68915671633582329186009230),(817,423371354281492506),(818,32644945066126123295170586),(820,196819494387782),(821,8412728727938801459403),(822,16443400371),(826,1008926173768138785),(827,3689727159996663791687),(828,3547457),(829,14496743495),(830,67706561224914374511681583),(831,14497136799),(833,14942313105852063088706),(834,15052993570294320398402),(835,3318099),(837,175925820129309),(839,1135020363647705166),(840,51680200884241),(842,1094495120471482569),(843,3383631),(846,3481935),(847,3514703),(848,2744641),(850,15503999081),(852,563008783602286640),(856,96218677297201),(858,3514715),(861,197370726645808),(864,1053944579131490446),(866,1044962122311000233),(870,133605831188693),(873,3383655),(874,113261375897646),(875,423388948615282714),(876,53332622901280),(879,1094498968359354550),(880,3449191),(885,133605831155925),(886,9335079442422691332250),(890,3800466180030438047769),(891,1040455222873432206),(894,3416435),(895,3449203),(896,837748699420827695),(902,15638143153),(908,309517956149306867213540851746),(910,37783248892002355976142882),(911,104576695564619044209549341),(914,436900847076106272),(917,10738720913),(918,3473502),(919,3506270),(983,563013181245980704),(1000,1878064824006098994),(1003,166029410254886),(1072,133605361385670),(1073,1008901983707070513),(1076,1504255607157899334),(1078,196819561537571),(1079,125359158403281),(1080,1058448728514674830),(1081,113813011112078),(1082,16309248216),(1084,8634058125027915120782),(1085,3837386691973302583334),(1086,3383583),(1087,2629919),(1090,126458870440032),(1091,1035951069798907993),(1092,51681073430560),(1093,10551947470165694996502),(1094,29058531360),(1095,19260637216),(1096,102816283074587),(1097,3449209),(1099,3468397745861227175958),(1101,207264921813040),(1103,423355959239426062),(1104,8264979067335235330075),(1105,3383390),(1106,3383599),(1107,123155906691105),(1108,125358889861273),(1110,14497218767),(1111,6980091992),(1112,8966144564246968131734),(1113,1040456872140914830),(1114,12214255646),(1115,554653356487808599691431985184),(1116,936845490254913676),(1117,1013397337870123150),(1119,2891870),(1120,436900846807679008),(1123,539769061058762446553242501160),(1124,7785398360),(1125,3481959),(1126,2213825487468602064910),(1128,1040456873416392902),(1129,11142297321521979711530),(1130,7785480286),(1131,1135040711928479954),(1132,25233883239),(1133,133605428519114),(1134,114363102445719),(1135,125358218535071),(1136,8412692695292820635790),(1137,101167352111254),(1138,8670987648569691291822),(1140,1585320401323024416),(1141,56631157719088),(1142,1094478076094898346),(1143,21475221536),(1144,232747236229669978938445873166),(1145,11806898077660827050016),(1146,8670739917045080899614),(1147,10551947470165694996494),(1148,1441184319573041169),(1149,15975362285431414972430),(1150,57179973615633),(1151,68916298818366239090573448),(1152,27649245216),(1153,127558852591791),(1155,1013406134097330321),(1156,100615985512590),(1157,1089973376687325334),(1158,175930249535536),(1159,9298253512116429856951),(1160,1711436585125765173),(1161,1026944424931451097),(1162,133605831172274),(1165,2629947),(1166,1891538234929102862),(1167,1044962122311065775),(1168,123705259687960),(1169,87971601793177),(1170,238047421874214),(1172,3514721),(1173,436899746691801120),(1174,2744623),(1175,3449143),(1178,3383643),(1179,2892123),(1180,3416379),(1181,87421711761561),(1182,8412728729038447321295),(1183,127007553347786),(1184,123705662341150),(1185,3440734),(1186,1026944424327389391),(1187,1396179110363324454),(1188,3383607),(1190,13355924648406880313355),(1191,1094498968963334326),(1192,129206173704365),(1193,2547999),(1194,15533252941954410799142),(1195,3800452647788931833870),(1196,1040432131183337622),(1197,1139536064883155144),(1198,3416445),(1199,932341340804694166),(1200,1135006073687965820),(1201,16309330098),(1202,436900847076114464),(1203,1062978718233223343),(1205,1094504467595583658),(1206,29319698112943136233275424),(1207,3416411),(1209,1040432130981970062),(1210,138548934582331),(1212,196819494158374),(1215,8633787858466026315806),(1216,8929278060856559296542),(1217,8634085096041432768608),(1221,66196252509633430609363084),(1223,3481969),(1224,8670987648019868377263),(1225,1135030266030686301),(1226,123159598211216),(1228,720663361889706126),(1229,824256049930616982),(1231,819754099772031030),(1232,716158662750707862),(1233,12416630957),(1236,8486484158686758821927),(1237,15089999657227509891106),(1239,3039543),(1240,103366643761203),(1241,11437828105237896192038),(1242,65289669010057027776749704),(1243,3652689537967054798858),(1244,102816753819802),(1245,355810211233259542),(1247,1058469622188712090),(1248,247607957310063223078939590666),(1249,134156727894235),(1252,1504255607157899278),(1255,27649343536),(1257,1134993975368638494),(1258,1666400589322010674),(1259,7674741838959682371724),(1260,96218006151321),(1261,11812593834),(1262,7600878300365559554063),(1264,810742502202261534),(1265,990912328639144095),(1266,4280081525947692154912),(1268,13208332681418425950255),(1270,1094503917571063974),(1272,1058466322848465038),(1273,1094503917638443174),(1274,25233776728),(1275,102816753819818),(1276,101716571013289),(1277,96218408665131),(1278,76473487157030168680571050),(1279,1058448728581857422),(1280,837765749569536142),(1282,1139539913509134509),(1283,842269349196808334),(1284,13651108582383788974135),(1285,9335079442422691348680),(1286,11745353882),(1288,3481963),(1289,1053929182612791326),(1290,96218677321870),(1291,11585073225236054728730),(1292,3416427),(1293,1769555),(1296,702645111263797276),(1297,34458075586179676921987090),(1298,981868288160776281),(1299,1711436585058926652),(1302,206715165843509),(1303,65289853522512868277403784),(1304,463924094241546257),(1306,1026944424931451080),(1308,1720487),(1309,1026942225169875094),(1310,12322906976431257542726),(1311,936862535503962271),(1314,14094508182),(1315,120410617782426),(1316,99517681959056),(1317,123709353934998),(1318,125359426838732),(1319,14094557334),(1320,6774904225824438227951665614864398),(1323,1026942225236975816),(1325,1914089222441615402),(1326,932356186829086879),(1330,14698610901),(1331,1094477526070509718),(1332,1094477526070542490),(1333,1013397337668722830),(1335,833262699832221838),(1336,133605361385622),(1337,1139539913039519898),(1338,125358017396889),(1339,1139544311555612853),(1341,6715398548333900587023),(1342,1094498968359362743),(1343,68727195025496),(1344,436900847076180000),(1345,56524034363536096271450254),(1346,481935743771099215),(1348,175930249314333),(1350,1630371791766306890),(1351,12282380463),(1354,1139539913509396685),(1355,1139539913509298381),(1356,788217356233130129),(1357,8966176092744169619654),(1358,24696946729),(1359,1099011914909311159),(1360,175930249486368),(1361,100616052662417),(1362,134156727762995),(1364,127558852665527),(1365,1657384043480358991),(1366,1585320400450560032),(1368,436900846807670816),(1370,3407966),(1371,563003286044213277),(1372,127008090243279),(1373,12282306713),(1374,563003285842886688),(1375,563013732344250460),(1376,1855551773738893372),(1378,1720409),(1380,423370803921633306),(1381,127008761389254),(1383,51680737902614),(1384,1769682),(1386,73148646203368433952383176),(1387,113813011087511),(1388,102816082550941),(1390,14496096279),(1391,1810645),(1392,11745362079),(1396,133603213639863),(1397,423371354281426970),(1398,63778587394136),(1399,76171292811814382176207058),(1402,127008761307302),(1403,21475328041),(1407,8707921672962785788108),(1409,1612380482799722594),(1411,12765561280205473407007),(1412,10551893412126692425745),(1413,66498447071048940483936400),(1414,986391685037899935),(1416,2941275),(1418,100616052662426),(1419,8670987640872774353070),(1420,14497210518),(1428,563008784273490000),(1429,1657393389530579024),(1432,57179973746720),(1434,544757697290793403921059741836),(1437,1630361895557636173),(1438,118761349963929),(1439,1139536064882999453),(1441,25233883177),(1444,21476384800),(1445,12322848430735546228806),(1446,986391685037965469),(1447,1089990971088339142),(1448,1666456668710273139),(1449,9298140884736309698590),(1450,827042477460491789297842208840),(1451,15503917209),(1452,8412701696994047139994),(1454,62871706699349633019265160),(1455,15503868087),(1457,15503917206),(1458,73450951463264434129682638),(1459,133053592027315),(1460,1089973926376063130),(1463,170436315242518),(1464,1139544311555645621),(1465,777500098112323837167787278395),(1466,175930249535529),(1467,25233760344),(1468,7708107968795399030618547114442786),(1470,8486321992267675230262),(1472,15503917239),(1474,175930249535520),(1475,53199082463666751791022216),(1476,247605539200129040543652315146),(1477,522480785271013458),(1480,108861718208595),(1483,623995230529722300724615241901),(1484,28723388447),(1485,127007485984943),(1486,1094478076094898330),(1488,127558852821199),(1489,96768768680081),(1490,14497210449),(1491,1089990971088298185),(1492,9335115471769533120691),(1493,56523923687580201645121566),(1494,14497136807),(1495,129207314809039),(1497,1026944424327389329),(1498,11812593815),(1499,202317388111920),(1500,6912983128),(1501,1360181098931675150),(1503,1842027226665984034),(1505,1026942225639629000),(1507,1058460275534569670),(1508,23689822240),(1510,202317388111919),(1511,133055538471123),(1512,13960339601),(1513,123708346933398),(1514,12064621012759039246370),(1517,8043492043707663343646),(1519,990912328639144093),(1520,15638143161),(1522,539779337260333621221463228444),(1523,1094503917571219657),(1524,9298253512116161364118),(1525,1720463),(1526,423370803787333661),(1527,193138595101796551330933891082),(1528,1089973376687399062),(1529,68917073743777711762178193),(1530,91819959640206),(1531,13208386729564038815782),(1533,96768767614991),(1535,12349530255),(1536,127008760987814),(1537,138553901154409),(1538,936862535235526801),(1539,8707921672960638042284),(1540,101167352111263),(1541,1008919575893114961),(1542,824245603361079320),(1543,1135036313881641130),(1544,133056342933609),(1545,128658296356969),(1546,13355924648408021327914),(1547,101167352135833),(1548,8634067138824910782668),(1549,1026944424931434653),(1550,138553833988211),(1552,9298248983227028275317),(1553,124806650757288),(1554,8412557571359201657000),(1556,247606446115881703097323814922),(1557,129205167063215),(1558,1711436585058926621),(1560,68915671624569631903293594),(1561,1058448728514674833),(1562,8412728727938398822607),(1563,247613398103517356856889974818),(1564,113811198918822),(1566,13577862108420026785896),(1567,1135036313881682090),(1570,563013181648896060),(1572,1396179110363324438),(1573,8375664084311025746090),(1576,927840490828922958),(1577,8486430115490425069607),(1578,981870484633411611),(1579,8486484121854260568154),(1580,8265123242997524987979),(1581,8929151952371149299727),(1583,711654509138894875),(1588,1008905284121591904),(1589,1035926881885814886),(1590,313090685323162480354054090190139173494816),(1591,896331460222980056011221336171),(1592,423364756406353958),(1593,1094500068474699926),(1594,133606300934298),(1595,16309248089),(1596,747786514375139103323181146126),(1597,101716705263788),(1601,96768768680078),(1602,122408351372412926619615298),(1604,930968390449340098374653059106),(1606,127008761307311),(1607,1040455770481934478),(1608,109414243783225349371682914),(1609,123707608785053),(1610,13873608936818911715376),(1612,788217906391629969),(1613,252569993078376515249381892130),(1614,1914089222441812010),(1615,1053956124741918895),(1616,113811735838895),(1617,96768768655375),(1619,2028481146123219314910669719347234),(1621,10884029392041627942946),(1622,117570471175457090184601610),(1623,67133518563449852033142546417290903586),(1624,1040432681274704047),(1626,1135040157474267164),(1627,51680335159311),(1629,14955417426364607916704153666395979791),(1630,113259362132049),(1631,788225053955334286),(1632,842269349196734606),(1634,15369650290),(1636,435578046712659140037342409975701514223645),(1638,3579091738697572548634),(1639,2535548817784198423396314847182882),(1640,6863008500583537827867),(1641,66498483964537087903039633),(1642,55617266144289887205113992),(1643,9335147005211651268781),(1644,133602945179801),(1645,6308618272),(1646,4243174508307478405146),(1647,98416424894519),(1648,85771571437601),(1650,65289853400915678606860424),(1651,927827291655487521),(1652,436900844861259805),(1653,14942272563558670942235),(1655,7018293135022669957784852675117087),(1656,1026919682966642856),(1657,1693479916211699770),(1658,708177872841491411418101317646),(1659,7600896314764337471503),(1660,86871619936289),(1661,927825092632322126),(1662,981883686357368922),(1663,810742502202146832),(1664,1134990677303369817),(1665,837753100084912186),(1666,106393072869246211692658720),(1668,1094477526070509711),(1669,1135040711928520914),(1670,9298140900131283918875),(1672,1049452525919731854),(1676,127008090218646),(1677,8523422702080093708430),(1680,810742502202245148),(1681,702640713217220636),(1682,16309248143),(1683,1099011915513651410),(1685,1135040162440134744),(1687,1040455771018879144),(1688,1134990676833755160),(1690,63778923020336),(1691,62266136786735664298991697),(1692,13872987470311468630132),(1694,9298212923639857995875),(1695,1008892088639234076),(1697,1094503917369958619),(1698,12322906979730530623558),(1699,76472970792327787375550618),(1700,102815075917981),(1702,134156727787698),(1705,1139531116342124698),(1706,1035914782559707169),(1707,34458075586179676921987095),(1708,203417369329699),(1710,109412029908202684592807978),(1712,125904685375521),(1715,1135040711928275127),(1720,927825091356794911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460996 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4072882f052d 0x6f407187f90212 0x1e62072c5f1007b 0x1fec0a9844b072e) (w 0x1fdc401872f0d6a 0xf1425a41098036 0x1e640a384d709aa 0x1df425788a9167a)) (q (w 0x72425f80850212 0xf641f686bf0d6a 0x11d454288a30e5e 0x200c3fd87fd0ffe) (w 0xf42c4801b0fee 0x21607180e50ff2 0x10cc21b86791991 0x22dc3658231046a))) (q (q (w 0xde429688e90c7e 0x1ff43fb87b308ea 0x1fec3be81530fea 0x38c01e84c91002) (w 0x2b7c25941098036 0x42604280e50212 0xb92095c12b0079 0x224c17c8cf304de)) (q (w 0x1b0c11882350cf2 0x14b4474863f0d96 0x11d409588010aca 0x1fdc3d9803d0b9e) (w 0x3943fd80850ffa 0x38e08480f901c6 0x2dba084c277105d 0x28ec2d3865f012e)))) (q (q (q (w 0x11d454283ed0bde 0x27406e412b8036 0x333419f843312de 0x25945408ab50522) (w 0x34dc3e640dd8036 0x339c66d89650146 0x4be00d881d04ce 0x13b421a81c51829)) (q (w 0xfb4396859f1422 0x1d3a0d7c01b150a 0xbf41108237071e 0x20fc47486cb0cf2) (w 0xf8c0f685e3035e 0x4b20d7c01b08ea 0x12fc06585eb19be 0x2a141f68ab512de))) (q (q (w 0x20fa0dec01b08ea 0x4d40de878d02a6 0x54c4b241af835e 0xe3c3a241c9879a) (w 0x19e417e8221046e 0x24ac0eec6cb0f9e 0x20ac1e6815309ae 0xf423a81af0f06)) (q (w 0x38c23a812f0036 0x34c06e41af81ca 0x207c40d87810f3a 0x5243d040dd903a) (w 0x52600d8785107e 0x52413bc01b0e49 0x7744744149882e 0x52420b882b1256))))) (q (q (q (q (w 0x11d40d7841701ba 0x22d20d7c0e50b12 0x23a435f89350896 0x1dec3f387ef02a6) (w 0x11d40d787e50fc6 0xfb456241af81ca 0x6c5428a8103bb 0xd8e0a9878c852f)) (q (w 0x1f8c673812f01b9 0x2b145dc40dd903a 0x6c41e85b107da 0x1dbc045874e825f) (w 0x18fc0f686f5046e 0x215429683e3079a 0x6c0a4812f052e 0x10dc21988c68293))) (q (q (w 0x224c17c85cb05b6 0x1b0c11882350cf2 0x14b4474863f0d96 0x5243c188311056) (w 0x6f41b1812e8293 0x19d420b813508ea 0x144c25983790292 0x6bc06e803d09f2)) (q (w 0x11d42c480e301ca 0x1dec0e487e6825f 0x162423a80dd025e 0x132206ec01b01ca) (w 0x19ca097c03d0be2 0x1f8c62988ef12aa 0x25520a4c8230a5a 0x53c39b41af8a5a)))) (q (q (q (w 0x64c4aa41c98eea 0x23bc41e88850ce6 0xa5e0a484751256 0x1f9c3f6852d0ca9) (w 0xbf20a4c149052e 0x339c40e4297881a 0x1d9c0b1874686c7 0xe263c2814b029e)) (q (w 0x1d521cac4750291 0x106c0a98ce102c6 0xe5420b83630712 0x12cc12381ed08ea) (w 0x37409780e515be 0x20fa06ec01b01c6 0x99a095c82b0256 0x22fc682412f898a))) (q (q (w 0x6c27c84750256 0x934223867c848f 0x20fc54281bd07da 0x150a0dec4751056) (w 0x51c67c81a9088e 0x38c01e8475037a 0x1e5a0dec2b9026a 0x7b2126c7e7028e)) (q (w 0x6bc48e41bd837a 0x1e840c9822d0096 0x1c412141af907a 0x87c0f78101020e) (w 0xd4409e80d500ae 0x14c41ae834d0a76 0xf8c0f641ef834a 0x11d40848b3f03de)))))) (q (q (q (q (q (w 0xf42f38b6505de 0x90e06e80e30036 0x2cfc09784c5048d 0x12bc25582430212) (w 0x91e23a80dd007a 0x91c3f28a850fdd 0x167c59f83ed025e 0x12bc23a84f90212)) (q (w 0xf42f180dd0956 0x5240f6412f8486 0x90c097837112ce 0x12ac07184af08ea) (w 0x6c01e85e701ba 0x2cfc0f781bc825f 0x12bc23a8b650212 0x352412685e7095a))) (q (q (w 0x4bc07182ef026a 0x6c01e80dd0956 0xfb40a381a88293 0x13e4084859f0256) (w 0x33e2084c2b908ea 0x259c0f681af098a 0x4242318371167e 0x352415c824d0292)) (q (w 0x179c2f1812f026a 0x37425580e3095e 0x259a06ec01b007a 0x42625785e706e2) (w 0x1ea2095c01b0dad 0x12e427c412f97b6 0xf404285e3153e 0x1134210408581ba)))) (q (q (q (w 0x305c14f81888293 0x12cc18a814919b2 0x76413080e50a72 0x38c042803d19ae) (w 0x4e43d340e581ba 0x229c2ad822d11e2 0x24007843100de 0x1b5453383bb18f6)) (q (w 0x41c0588ae9038a 0x23b406580e90202 0xbbc08484b9173a 0x38c66b80e50956) (w 0x6c01e80dd010a 0x2160a681c8807b 0x3762038c1b08a5 0x189a071c01b13c9))) (q (q (w 0x3960d1829b048a 0x482080c01b0239 0x6c26c41078036 0x47600d84d48213) (w 0x117a08fc01b023d 0x6c22d41218036 0x52600d84d68273 0xeba0a6c01b08c1)) (q (w 0x6c1d841a98036 0x6f600d83ac835f 0x227a0e4c01b0765 0x6c31241d98036) (w 0x90e00d8a7e83df 0x228a123c01b159d 0x6c46442678036 0xd8e00d88d486bb))))) (q (q (q (q (w 0x250a1c4c01b0bdd 0x6c55a43958036 0xeb600d872e872f 0x2d521d7c01b0e59) (w 0x6c56443b18036 0xa4600d82908767 0x7b21ddc01b1695 0x6c46041ed8036)) (q (w 0x103600d8b2887b3 0x28c220dc01b1715 0x6c06244218036 0x10d600d8bec818b) (w 0x18b2225c01b15d9 0x6c528444d8036 0x117600d8abe88b7 0x311222fc01b18d9))) (q (q (w 0x6c33144618036 0x119600d84d288c7 0x2222235c01b0d51 0x6c63844af8036) (w 0x12ce00d89568963 0x32da25ac01b156d 0x6c66644b98036 0x132600d8aea898f)) (q (w 0x33a2269c01b1a09 0x6c10344d58036 0x135e00d8cdc840f 0x34aa26cc01b1771) (w 0x6c45744e18036 0x14ee00d86908a73 0x1b622a1c01b1561 0x6c47545658036)))) (q (q (q (w 0x6e00d88968acf 0xeb22b4c0cb0299 0x64c0f7456d8d6a 0x16c610d81ec8b4b) (w 0x7b222fc45f0fbd 0xd5409c45d1843a 0x179e02281068bc7 0x6ba2eac00d0ba9)) (q (w 0x125c06e45eb95ba 0x17be65881ec81bb 0x522312c0b11631 0x30c2313c3c508f2) (w 0x58c3a8462d81da 0x1eac0ac877102b6 0x18a41c4463f828e 0x19440e3820e8c8f))) (q (q (w 0x316c1c484630992 0x21020e3c817109a 0x195631f864d8be2 0x99c33c871b16f1) (w 0x248a32dc2d50712 0x213432d880501d2 0x217c23a87c3102e 0x195419b81430f56)) (q (w 0x213c0a7878f080e 0x1d4431f8841026a 0xd4a331c1630cb7 0x32542958c11065a) (w 0x1c2438d8b7905ea 0xe2413386790dde 0x137c26e8337004a 0x1eac09d878f080e))))))) (q (q (q (q (q (q (w 0x205c426884f0cc6 0x11d431f88410f86 0xcb632d865510be 0x13aa26fc95d072d) (w 0xcb409a8655888a 0x132232dc63f1082 0x714402866385aa 0x217c57f8c0f01da)) (q (w 0x6fc08946678196 0x268c33384fb0a4e 0x3040528013002a 0x296048801d0192) (w 0x1f6c165804b1775 0x6cc43888a516ce 0x1914179866f053e 0x1ac064827b05ee))) (q (q (w 0x43416681fd00ce 0x452089c091021e 0x7f62bc839903fe 0x216c0488113014a) (w 0x1eac09d846b0f1e 0x2ecc1f2882702c6 0x196c1e184e307ce 0xcb42f8885f026a)) (q (w 0x44e31f8841109e 0x216c206838f1821 0x1e3c04881fd014a 0xf940b187ab0276) (w 0xf0c27183e71766 0x7b42f8885f026a 0x21040898221045a 0x1954427832d0c7e)))) (q (q (q (w 0x18fc420832d026a 0x43405c8078814b 0x2e62758449006e 0x9ec322806714dd) (w 0x43c03580350192 0x138c5d98091021a 0x1eac09d878f0172 0x8b40f680a51932)) (q (w 0x4d442781130442 0x19e196863f1082 0x1eaa035c267139d 0x53c3c781431276) (w 0xe22052c0670ea2 0x71c3f840b98cf2 0x217c00782d51216 0x8ac2f881310072))) (q (q (w 0x27c40289d90fb6 0x1e3c05280cb01d2 0x1d440a1814f0f56 0x18fc420813500ce) (w 0x2434649880480cf 0x29605c85f110be 0x44e0f68bb5120d 0x1e3c0528221045a)) (q (w 0x1eac0aa87510296 0x21040338771027e 0x76c50a40678c7e 0x71e0e583b2814b) (w 0x5320ffc8790781 0x11542ca422b8c42 0x38411588f68597 0x200425987de865b))))) (q (q (q (q (w 0x1a2c3c2439998f2 0xe1c57f46218ff6 0x1bfc1ca463f8aa6 0x196e0ed82968c8b) (w 0x2f2333c98f075d 0x120416c40bd85ba 0x19c60eb8cbe85b3 0x1da33ac7d1072d)) (q (w 0xeba33ec051003a 0x12a4669468194b6 0x1a4643f81008953 0x422349c88f023d) (w 0x1afc2e582fd0afe 0x188c43e88930cde 0x5fc0c1823c8c47 0x1a8e50883ae8d37))) (q (q (w 0x1a9e2af82671581 0x962354c3db0291 0xa3416e86af80fe 0x19e432f82f90512) (w 0x4141c482350462 0xa3413586ae8d73 0x19e432f82f90512 0x4141c482350462)) (q (w 0x96613582588d5f 0x30e235ec3cd0211 0x1a7c1d646c7834a 0x1a061ad86808d93) (w 0xd9a066c0cd023d 0xd6c0a646d588f6 0x1b6626f85de8daf 0x1a12371c9f50fd9)))) (q (q (q (w 0xd9a1e3c3cb078e 0x53c21a43cb8916 0x122e16a86d8886b 0x2f0a22ec5ab08b9) (w 0xd161de83bf068a 0x1a2a078c0f108d9 0x1a4417c46d98276 0x1b96351854a8d23)) (q (w 0x1b9e3fc838b11e5 0x2efa374c2510765 0xb3c0bd46f3859e 0xad416785fc8deb) (w 0x2704123811b195a 0xbe237cc3890c1e 0xaae0d582890556 0x6a37dc38716b9))) (q (q (w 0x128406747038136 0x1c2e1b788728e0f 0x4c2262c30d0989 0x12c0e4470f826a) (w 0x7be02181ee8e27 0x1c5e110822d0ba1 0x1c86287850d0bd9 0x33e43b3813f0f41)) (q (w 0x1c964c1883c8e47 0x160a393c22d0c91 0x1e82394c7ad1426 0x358441d472d96a6) (w 0x1cc665e8c0a8e5f 0x289a396c72d06cd 0x76c2aa473b89be 0x1f2632388f68f2b)))))) (q (q (q (q (q (w 0x1d1c431814103dd 0xf440d747cd822e 0x6cc4dc81888f9f 0x192435881ec8fa3) (w 0xe1c1df46b18e4e 0x5453343878782 0x17945ce47d3802e 0x29f42d0890f08d2)) (q (w 0x2ba4130837509f2 0x308c66b85f286eb 0x674574855113ee 0x243a3eac2610536) (w 0x14fc3ea85a10bc2 0x69c1c383c106ea 0x984058829b001e 0x18921bac7d315d2))) (q (q (w 0xdd43e983bf09c6 0x1f4e0078d0886eb 0x71454f82110fad 0x21ea108c9f704fe) (w 0x2e5c48782cd09da 0x14b41088c5119ae 0x62c574822d1046 0x69c0d081ed033a)) (q (w 0x6763e98375096e 0x171c0e289250e29 0x16a42f288ed0a5a 0x67427c85a1121e) (w 0x6840d381ed1046 0x1f4c1ba84b70316 0xeba0cec26115d2 0x35c43ce42119196)))) (q (q (q (w 0xdd6611863484ff 0x98453481f10fa2 0xa6c5ce827b0366 0x27f20f8c261052a) (w 0x7d60fa85770306 0xa5618783f70dd9 0x3062187c6230201 0x62225bcbb307ca)) (q (w 0xf0c0d7437586ea 0x188e1778b4c8aef 0xa52254c16d0951 0x4d407a4295862e) (w 0x7460ba81d081eb 0x13120fac1f50ae5 0xd3410244c58622 0xd3607589a0840b))) (q (q (w 0xba617682e91845 0x2e6c0dd805f1a21 0xb1a199c3331206 0x17c441d45738bd2) (w 0x18d61108ca28bd3 0x2eb238ac61f17a1 0x2bd41d2832f1a36 0x5342c78c148fa3)) (q (w 0x88e11187ac8fab 0x1b1636281bb0335 0x1e7440d80e10fed 0x1f7607086d68fb3) (w 0x1f9c3b387030ff5 0x266a381c7a11056 0x8dc08248358362 0x213e44285c69083))))) (q (q (q (q (w 0x1cda431c8d90f4d 0x1e843d387570842 0x134c49483ac90cb 0x219e11b873689a7) (w 0x201a435c72d0f41 0x21ce4ba877d05c6 0x7fa087c0f7021d 0x1b8428e48778662)) (q (w 0x94442f451d872a 0xaee15b82bb05aa 0x33843c2814f0e8d 0x21ee01f81c890f3) (w 0x47408483c90905 0xb40f181d08213 0x3032016c2b50566 0x8ec4f042b3815e))) (q (q (w 0x22065d582b58472 0x2202441c05113fd 0x2202173c12905ce 0x2cc26c488182fe) (w 0x62c0d08797051a 0x1441ca892f043a 0x22261c787a70eae 0x2cc29484d90f4d)) (q (w 0x97c3cb84fd048e 0xad43ab824504b6 0x284c4a0488f9112 0x260429487a6912b) (w 0x13f41cb8a190a8e 0xf0c5e848978f52 0x1eb4340846b0f3a 0x15c076879f0be2)))) (q (q (q (w 0xb140e28895112e 0x22241108723111e 0xb9c44087a50f52 0xa2432f83889103) (w 0x96c61987970316 0x30ac15a82c5048a 0xaa4101888111ea 0x12da173c12905ce)) (q (w 0xf9c3d283e9146a 0x1cee240873a9103 0x1eb417188810f3e 0x19f461587a90be2) (w 0x4d417384170eea 0x177c23a86548cfb 0x1e7c44087ad09be 0xb8c3d48a130e76))) (q (q (w 0x274c2c944df8f5a 0x97c3d583970dfa 0x303c16284ed048a 0xaa410184df11ea) (w 0xad615a82390be2 0xb3426fc22100d5 0x105c33e82b50bbf 0xad609a82e70eea)) (q (w 0x6a2173c56d097d 0x9f4060456d86b6 0x317c3be427d818e 0x1e24251465581a6) (w 0x19543fc44a38956 0xb4c3c044ab98aa 0x19f60e584c88cab 0x1f9239dc1430e79)))))))) (q (q (q (q (q (q (q (w 0x19dc28b477599a2 0x222619d86849103 0xdee1bd83830a89 0xe0e1fc84410851) (w 0x223e3aa81530ecd 0x225640184ef1001 0x7fa44bcb7d0fdd 0x2266030821f002e)) (q (w 0x1e5a44ec667176d 0x2f9c18c473b8e76 0x13c4cc461d8c3a 0xa061408110913f) (w 0x161a451c0e10299 0x157c42c46678cce 0x20fc39281de9157 0x22be4e9886283bf))) (q (q (w 0xa6414d81bf1849 0x355444248b78a16 0x159e11686670ace 0x21fe5c2887f1115) (w 0x335232bc00d0cad 0x8042f6429d853a 0x293a100c2f1022a 0x4ec3c448bd8162)) (q (w 0x6840f648bf8f4a 0x230e1df87809183 0xf346918bd10f01 0x2ed40f648c58786) (w 0x5640b1888e918f 0x16c2447c879082e 0x7622d8c221045a 0x223c3c248c9807e)))) (q (q (q (w 0x23561f181ec919f 0x2b420bfc17f1491 0x4c09348e79a16 0x1bc0f98b86824f) (w 0x88411b85b10e6a 0x2e417c82f7026a 0x1de20f9c00f0012 0x8dc116873500a2)) (q (w 0x7cc05c82f70e2e 0x1f4c53b866083e7 0x16c60d08d6715d2 0x2aec39a84210ea9) (w 0x87410f8cf10476 0x23f2210c1a10f12 0x108402887351a46 0x17c453b8785111e))) (q (q (w 0x1e2c29685b110e6 0x10860f987890b7a 0x1cd4691852d11f9 0x223c1d280510f16) (w 0x231459843a58f0a 0x16c62968785111e 0x62c2dec9550729 0x1dec29685b10e2e)) (q (w 0x323a2d8c421074a 0xe942d8878b034a 0x1e342af889c874b 0x10c409e871710e2) (w 0x224c4aa85cb0316 0x14a43c5852d072a 0xe942f8879110e6 0xe960f984210ef6))))) (q (q (q (q (w 0x359c3bd81930b79 0xe940f681f310e6 0x223c1f141f38a5a 0x7b40f985f10f0a) (w 0x6fc60041f3874a 0x2b2c5b141bf8a46 0x7cc3c58127002e 0x7ce0f9878b049e)) (q (w 0x93e1e183cd1185 0x7061a881c10a79 0x1de21a8c0590f01 0x7143588727034a) (w 0xd7420485d8874b 0xbdc4d586850b66 0x14dc133871b0cde 0x108613386ef0b06))) (q (q (w 0x16cc2da833f186d 0x10842bf83630a72 0x1ddc3c383a506f6 0x151c13386ef0efe) (w 0x2a742af83af1422 0x157c27c82670dde 0xe960f984ed0a7e 0x1de439a83c706a1)) (q (w 0x160411b8717177e 0x1ddc3c38583179a 0x2bda1a8c52d0efe 0x16d41a887190ba6) (w 0x136446c840b0676 0x1bbc337877f0eee 0x14640c582670e12 0x14b41ca86e10cd2)))) (q (q (q (w 0xe943c684f70f16 0x4f21a8c1f309da 0x14439a43a58862 0xf8c4808779046e) (w 0x17c41338785111e 0x1c5a2d8c3510f22 0x2cc421685bd802e 0x2884462888f014e)) (q (w 0x161a2e9c7850862 0xc6c0c5824f0e2e 0x1b4c4c786690a32 0x174c2e587090e22) (w 0x1e140f984ed0a5a 0x16c41a887910be2 0x93e2f888ce83e7 0x93c2f885650f09))) (q (q (w 0x2882127c3510f22 0x1e14127843116ae 0x93e1a887910be2 0x7ce12781f30f15) (w 0x5c127c7170209 0x93a1a8c13d085a 0x10c409e83510026 0x93c07a8128849f)) (q (w 0x23645b1878a86a3 0x1c2465a8431014e 0xd440f985f104ce 0xbdc2bd85da86a3) (w 0x93c1a888ce8b63 0x6845418132849f 0x1e42055c0ab00b6 0x15921a8c5f10486)))))) (q (q (q (q (q (w 0xd441278785119e 0x7ce12781f30f1e 0x4e2127c0590ded 0x9cc6784139926e) (w 0x84c604829b106a 0x5e460a87c086a3 0xb9c40e45d382ea 0x36408042e7907e)) (q (w 0x5d40bc85468bb3 0x62c5c286b882f3 0x1f6c48f85230fe2 0x1034116852b1822) (w 0x13f442687c308d6 0x19861c486790a7e 0x31bc2d983c7104d 0x2efc3ed875106c6))) (q (q (w 0x88411682370afe 0x157c42688170f86 0xebc50881050786 0xe2433c80671542) (w 0x59c395436390be 0x76c61f8c2a8b67 0x19c1f187da8d63 0x32608580c88d73)) (q (w 0x36c14880810299 0xe3a37bc3ad0d6a 0x1d44082838f8442 0x1c4635c80671082) (w 0x1c6642687c31911 0x2012393c2cf05fa 0x1ae42968727187a 0x99c33786ef0e12)))) (q (q (q (w 0x13ec42b85cf00ce 0x57c39547278e22 0x1dde2eb84ae8e6b 0x1de6009800d10e1) (w 0x2ed43c6c2210209 0x217a3edc0670d72 0x1eaa3f8c8050876 0x223e04b809f020e)) (q (w 0x161a1e5c3cd0795 0x1c64082489d9822 0xe5416788931822 0x2562461c6630992) (w 0x1bdc30148c584e6 0x1a741ad856d0092 0x1a7451e8889075e 0x25e442b4889875e))) (q (q (w 0x209c1ca86e1065e 0xd9c20484791112 0x205c426806707b2 0x62c0ff831b0f86) (w 0x2224413844f043a 0x1e3c39a87ab10b6 0xd9c204847908fa 0x205c426806707b2)) (q (w 0x209c02c86b90f86 0x205c3e1885b1112 0x11e420486b9109a 0x11f43c787350f56) (w 0x222603383d906ce 0x201407087111185 0x16410d89ff038a 0x1322461c6b900ce))))) (q (q (q (q (w 0x76c40280e10e4e 0x2722393c6b9038a 0x86c01f811f08ae 0x222446188270e4e) (w 0x1a7435c87350f56 0x217c1d6860d075e 0xd9c23e878f08f6 0x19c420472780ce)) (q (w 0x10b2393c7270ea2 0x145c18d83a7111e 0x10b22a0c0670a82 0x1504434831b0fb6) (w 0x1b8442b8c111556 0x1a7413386ef072a 0x10c41d6860d075e 0x19c1ec84390ee2))) (q (q (w 0x216c21886b901aa 0x5ea2a0c06707b2 0x1584341848f0912 0x30442c08231046a) (w 0x150441381b5113a 0x213440b87c3086e 0x102413386ef0cde 0x1c9c03383d906ce)) (q (w 0x6d62e7885b09fa 0xd0424189ab026d 0x6b440b836707b2 0x99c3778649081a) (w 0x19c42d81b510be 0x20120dac7c3109a 0x7ac615817b05ae 0x1f0c0d6857b0bb6)))) (q (q (q (w 0x161216bc6b9109a 0x99c37780670eee 0x170c16b448990be 0xf64133871b0912) (w 0xd9c40b8c85036a 0xb5e42f884d00ce 0x16042eb8067026d 0x99c37782d70913)) (q (w 0xb5e42f806706ce 0x217c16b83410911 0xd9c1ec82670dde 0x1c4442b42d780ce) (w 0x1bbc4268817099e 0x10dc2e7853f04ce 0xd9c20481b505ae 0x19c3c6806707b2))) (q (q (w 0xb5e0338104836b 0x1c621a0c4390ac9 0xbe42bf8a2d0afe 0x19bc1ca889300ce) (w 0x173c16b81b504ce 0x209c60287508913 0xf0c35c83cd07b6 0x216c35887f08a83)) (q (w 0xd5428f81c50a92 0x1641de821d0436 0x15f42a088270ea2 0x88424483cd07b6) (w 0x284403386b905ae 0x6d60da83c3075e 0xdbc198805f0781 0x6ec0d885268437))))))) (q (q (q (q (q (q (w 0xf761ee8bc687b7 0x193216bc22105ad 0x26fc56a41b5836a 0x122622180ed17be) (w 0x19c42d83630cc1 0x1ae461581b510be 0x19c0da87f105ae 0x6d60fb8c4a80cf)) (q (w 0xa4409b82ad048d 0x179c02285ea85af 0xa4c0da82c486c7 0xac20dac1a3042e) (w 0x12841f6846f06aa 0x34c422542939aa6 0x232c28b451f8be2 0x173c46b83af09da))) (q (q (w 0x14b428f80671242 0x24fc18d841d0eda 0x2934218836b178e 0x147e3b1843f0ed6) (w 0x15063b6843109b1 0x24822ebc21703d9 0x284456584ed151a 0xd54197876f075e)) (q (w 0x10fc4a28541127e 0x251428f876b0ec6 0x147e21f876b0ec6 0x17ae218824300cd) (w 0x17ac54d841d15dd 0x10fc221876b0b9e 0x2dca2f5c9210a82 0x1a7451e464987fa)))) (q (q (q (w 0xf4446883af0636 0x193450883248c9b 0x21ec4eb4325875e 0xd242768acb0636) (w 0xebc1ad869d1422 0x19a326c773006e 0x117438d83ed076a 0x12041718c2d0986)) (q (w 0xc9439943b58abe 0x110c1da87550c9a 0x147c21f876b149a 0x17c43b984e709c6) (w 0x1222192c5eb0ede 0x7b21dacbdf07fa 0x349433284898d82 0xd540a880cb1472))) (q (q (w 0x1dbc3b588db07fa 0x16ac35341518ebe 0xb540a880670987 0x293422183b50ebe) (w 0x1dcc2af84dd0ed6 0x1d942f5876f0be2 0x1a8c2a24151864a 0xff41aa88d709da)) (q (w 0xb8c261806711b6 0xc943b2815103e6 0x17c426e87730abe 0x15042f5876f087e) (w 0xc963648a3c82a3 0x1082055c0ab0eb9 0x1dbc2af846b07aa 0x19a40c884ed0d62))))) (q (q (q (q (w 0x241c18d87330a36 0x1da43b08759085a 0x14b405586bb02a2 0x1db2055c5f10ee6) (w 0x1ccc11b80ab0c86 0x2ae0a880ad120e 0x3d405583e30eb5 0x4f409940ab81d2)) (q (w 0x2ae05681510156 0x4c40b084350ea9 0x8dc05580ad0ebe 0x54409e85b30e66) (w 0x1c6c2d885c68157 0x16ac133866f0e12 0x19c2f8877305aa 0x19a43b640f58ebe))) (q (q (w 0xcec36880d509ea 0x172c2da871d177e 0x1d843ac857b0b8e 0x35611085890ed2) (w 0x13ac1228d4d1765 0x244423a85a9005a 0x7b406a848b0bb6 0x3d43b4890d045a)) (q (w 0x24e41d788cb05aa 0x99c384839712ba 0x1d7c1c4867916ea 0x17c43b9876b026a) (w 0x5443ab81430e66 0x2a94231402d8156 0x1d945d980e107f2 0x16a423a864909d6)))) (q (q (q (w 0x257401686a7144e 0x4d407a83971272 0x17c43b982d50ed6 0x5443ab81430e66) (w 0x1dca016c75f0156 0xb43af85f10876 0x3560a88874805b 0x3543b28a1b0255)) (q (w 0x118206ac47502a2 0x3d6033877308ea 0x178c19340d581aa 0xfb41d6813d0d6a) (w 0xf419183e1084a 0x1dac24b84070eca 0x1d92099c47502a2 0x1d5c3aa80d310ea))) (q (q (w 0x3d409981510156 0x4cc3aa40d381aa 0x3563b980d305c6 0xd2207ac3ff15a1) (w 0xdfc1f8413389de 0x12c107818f02f6 0x1dbc358875b045a 0x1ad43288a190266)) (q (w 0x1d8c1d68389072e 0x3745d3876d09f6 0x1d9419b80d500ce 0xb743aa8497080e) (w 0x1dcc06982e305c2 0x1dac3b487610eb2 0xb4055875702a2 0x149a069c5f108ea)))))) (q (q (q (q (q (w 0x14b418d876d175a 0x1d9420683250a56 0xf941f38763096e 0x14fc0a880d30ed6) (w 0x1d5206ac5f10ee6 0x13ac09a816d0b46 0x17c43b980d50267 0x7b206ac15101a6)) (q (w 0xc9e110822d1106 0x5b43aa82e3095e 0x17c43b9802d026a 0x161a1a4c0d50ede) (w 0x1bbc17b8585017a 0x1d641c482670cf2 0xc9c20087730ec2 0x1dbc1a484eb1766))) (q (q (w 0xb40a8876b01aa 0x7b2016c5f101a6 0xf0c09940bd951e 0x34c2f88773005a) (w 0x50c420402d82a2 0x1d5c016873301a7 0x27b4033402d8156 0x11dc23c85fe8157)) (q (w 0x1d9c3958cf881ab 0x19a099c135091a 0x184433a4151922a 0x1f8a193c2510dd2) (w 0xb21a4c73d008a 0x8bc2d243b58136 0x11b21eac04310b2 0x305467e43f1892a)))) (q (q (q (w 0x169c033442198a2 0x10d6380845e884b 0xd1e01e83471469 0x19a114c22900cd) (w 0x191c08f445f8b42 0x13764338104896f 0x105a27ac13b03e5 0x146e43a8129088a)) (q (w 0x19bc15a84e503d9 0xe2c16c82670f32 0x13d43d682e30a36 0x105c04281f30be2) (w 0xb6602584b6856b 0x20a440d82070fed 0x7dc59a438b85b2 0x4fc39941f983f2))) (q (q (w 0x50c3ab44b78e6e 0x200225bc4b702aa 0xb5415b44f58cd2 0x146e4b58066856f) (w 0x19a1fec3fd00cd 0x97c033425d84ba 0x147e2cf806684bf 0x16fa27bc4f700cd)) (q (w 0x162427e45418b12 0x16162ce806689fb 0xffa2ccc59900cd 0x178403343ff8b12) (w 0xfe61fc80668b3b 0x19a2cdc59b00cd 0x1824033426184c2 0x13ee2c484fa8b3f))))) (q (q (q (q (w 0x19a2d0c8d700cd 0x16245a745a394ce 0x144e28980668b4b 0x19a2d3c6cd00cd) (w 0x162422944138826 0x16c6430806688a7 0x19a2d9ca9b00cd 0x1a5403345b58dd6)) (q (w 0x176e4a780668b7f 0x19a2f0c5891215 0x270c03345e390ea 0x18262c48c208bd7) (w 0x19a308ca9f00cd 0x29c403346498dbe 0x198663a80668c9b 0x19a332cc7300cd))) (q (q (w 0x2fa4033469596e2 0x13862c484e08d47 0x19a353cd2700cd 0x16242ea46b99a86) (w 0x181e2c486068bab 0x81235dc8b100cd 0x16242b742058b12 0xf601e80668adf)) (q (w 0x19a366c8db00cd 0xcc033405780ae 0x9962c482648067 0x19a36fc9f300cd) (w 0x16240fa46eb973a 0x6760ce806683eb 0x19a1bac37500cd 0x16245b441f183e2)))) (q (q (q (w 0x1c462c48bce8e03 0x19a38cc7d300cd 0x162415d471b92c6 0x1c7663b80668577) (w 0x2fc230ec61d00cd 0xe0c03347278b12 0x1cde47380668707 0x3723a8cd2500cd)) (q (w 0x162407a40dd8b12 0xd1e1a3806681eb 0x262a033c2b500cd 0x4ac41542b582d2) (w 0x1a541ba45898772 0x276c27c81d50586 0x179422f437593fe 0x16222f2c2c505d2))) (q (q (w 0x10c409a80cb07da 0x16c056813109ce 0x2eb450680ef1472 0x7ec2f64589802e) (w 0x97c33687210312 0xdd410985e5057e 0x1c442c484751326 0x6645d68a3909ce)) (q (w 0x3bc56c81a5002e 0x16c0568131141a 0x7ec3c6821c83f7 0x16c0568131026a) (w 0x84e1ad87d483f7 0x210a15fc7111471 0x31640ef43759a02 0x16261fe837289cf))))))))) (q (q (q (q (q (q (q (q (w 0x91a2f2c13515c1 0x13bc64e475584a2 0x208c4128757875e 0x1a0462b85468eb3) (w 0x1f8a2a3c3af1422 0x2fda3adc7ef0d02 0xf5c65347658a5a 0x4ce0ac81328ecf)) (q (w 0xf344b6476998d2 0x1fec2a187f68ee3 0x18c21882428eef 0x1e3e26187f280c7) (w 0x22d23d5c5f10fcd 0x13aa09dc77b0276 0x23fa064c4490192 0x932224c1350fd6))) (q (q (w 0x32422481031332 0x4d43f58071006e 0x138c67240c98276 0x58c12644499766) (w 0x4d43f580c90892 0x58e00680c98276 0x58c06384450499 0x32609a80c9009e)) (q (w 0x2a640278c7b00dd 0x22a401b89a3049a 0x4ec09a87eb088a 0x227a05bc0c9016e) (w 0x4d404f80c10206 0x2fca081c13b016e 0x3020b1c0910216 0x1fac09d8163014e)))) (q (q (q (w 0x2dc081824d026a 0x6dc006806e8207 0x268c08a827b133e 0x58e09d8135094a) (w 0x932224c1f705e5 0x40c0b1809f813e 0x27a05ac0c9016a 0x2d400680711766)) (q (w 0x27e08181350fd6 0x1c45d981310499 0x30404881030fd6 0x4ec05b8135013e) (w 0xa840db8078816b 0x2d4027824d1766 0x9f408180c90fd6 0x4d404f80c10122))) (q (q (w 0x27e00e813b016e 0x27e04f80310e75 0x1d74018813f0f2d 0xbac305409f813e) (w 0x10ec3f940b5814a 0xbf205bc7df013e 0xf4411b845b0d42 0x1f8c04f87eb0b66)) (q (w 0x40e1b686cc8193 0x236209dc53b0f8d 0x58e13387090b56 0x9362f887f30fda) (w 0x16442cb826d04ad 0x11641bf86cf09e2 0x15b40d4807d01be 0xd242f38b090f92))))) (q (q (q (q (w 0x27c3f087b10e7a 0xeb434f860d0fc6 0x2752175c3950dfe 0x1f406f845904ae) (w 0x7643e4811f0352 0x1f9404f87e10f62 0x1bfc1d6869f0c1a 0x198c3ef407d872a)) (q (w 0x15e42ab8967038a 0xd541ad87ef0ce2 0x19ec0de43498fe6 0xfc04b811b0692) (w 0x1fbc118846a8237 0x32c1bf80b502f6 0x46c00d82910fbe 0x1f401f89dd0f8e))) (q (q (w 0x1fcc2d58b431542 0xf0c17585f107ce 0x27c3f087b10fd2 0x93428880630f2e) (w 0x1c2433787e50fc6 0xc41d6869f04ce 0x5b406e84ea80fb 0x2d612680630fd6)) (q (w 0x1f8c39e83d105d5 0x37403e80b481bb 0x144401887970fca 0x210439e407d849a) (w 0x18c04f84eb02da 0x1cf205ac07d092e 0xc43cb809f06c6 0x37634f860d0fc6)))) (q (q (q (w 0xeb406e8a651765 0xf0c03e80630fd6 0x27c420407d816a 0x22b403e83e50e7a) (w 0xd8a031c06300fa 0xf203ec87d0d2e 0x17c405b40b5892e 0x46e1fe8bde81bb)) (q (w 0x110c3f2831b0191 0x1f408d87ed0f9e 0x19bc05a852d0d2e 0x18c04f82fd1662) (w 0x1141ce823701ba 0x1161e880310f2e 0x1ac203ec36d019d 0xccc3f140b589ee))) (q (q (w 0x1bbc2c140c9808a 0x1fcc3f7855f04ce 0x1b845818c38819f 0x76c35884ed072a) (w 0x14b429d80cf0f8e 0x4ea08dc237013e 0x1f8c08d87ed0192 0x3742f8809f008a)) (q (w 0x6942768c90808b 0x1fbc2af80510a52 0x11439e87f3016a 0x17c41cb8a190fda) (w 0x2232064c06301ba 0x3243e3811b845a 0x46a064c09f0712 0x308a08dc389013e)))))) (q (q (q (q (q (w 0x1ac405282c504be 0xbec06782cd03b6 0x2403b40a5813e 0x27fc3f7840d0786) (w 0x330405282210e2e 0x46c3e380510fe6 0x32429682670cde 0x5b403180dd0be2)) (q (w 0x17b2022c0450e7a 0x10c25940a58946 0x33e0cb82888193 0x1f7c3f287c90f2d) (w 0x46e223872281bb 0x1e2209dc1350e55 0x34820a5c76b0296 0x17aa0a7ccff029e))) (q (q (w 0x19a42e684ed0b52 0x16c4019831b0fda 0x187437141978fd6 0x1fac24c849d032e) (w 0x1b0c44986bf0da6 0x65e04f8475023a 0x10c452680e30fcd 0x1fac2f585a9013e)) (q (w 0x11b423a8a4709f2 0x1682071c5e307fa 0x9362da83fd0be2 0x25c3cb809f061d) (w 0x16c412687e70862 0x176c23689e30196 0x1682175c3fd085e 0x40217dc5a707fa)))) (q (q (q (w 0x1b2c51d8629012e 0x1f9c17d811d093a 0x1e5c2f18431049a 0x176c1fe809f01de) (w 0x38a077c4750fd6 0x542188525032e 0x199433085e31472 0x168424a87e70fd6)) (q (w 0x3ba071c3fd0b4e 0x1f9a071c0e30196 0x9343f180ef8ee2 0xc6c2f183310862) (w 0x38c36682eb06aa 0x1ae407740e3813e 0xc6c19a87e309f2 0x1fac04f842f149e))) (q (q (w 0x1b341aa80e307fa 0x1e5a071c5e30862 0x25c04f80ad0522 0xff423680cb01c6) (w 0x3be2a187e681c7 0x27c21887e31226 0xd1208ec7eb01c6 0x38c3f5886f0ea2)) (q (w 0x1f8a071c5e3023a 0x17a2077c09f01de 0x7ec0f6411d8996 0x1d5a126c7ff032f) (w 0x324c0f942eb8abe 0x99c33784e505c6 0x6140c3818112c2 0xbee2f881fb03da))))) (q (q (q (q (w 0xb5416980a510a5 0x14342878311059a 0x2e605c84e4814b 0x241c3a5823700d5) (w 0x2bc05280b903da 0x117a05cc2fb0ffe 0x143c2848463048a 0x130c42542fb81c2)) (q (w 0x17c42aa8961061f 0x38417d84c9038a 0x143428487ff014a 0x61405c89e1105e) (w 0xa6205cc1870302 0x10bc2228017054e 0x2c40c081870852 0x2e4308831707fe))) (q (q (w 0x10a205cc5090a1e 0x914222845f07fe 0xa34144809702ca 0x143c28483890cbe) (w 0x59605c87eb062e 0x10f217dc5f110a5 0x2cac656833f0d5a 0x1e5404d884b06c2)) (q (w 0x9141f68263048e 0x3074205871b198a 0x64c29688d903da 0x148c4b08c6b09b2) (w 0x60428481870be2 0x1ef4286850b030a 0x224c0c584cb1022 0x263c1cb896f072a)))) (q (q (q (w 0x2e441787eb075e 0x584395416582ca 0x31a188c1650f4a 0x11140518bd30016) (w 0x1dac0aa8840867f 0x584188874b067e 0x2e40c381810542 0x932188c1650f4a)) (q (w 0x1d2c0a782a50d16 0x1e240c281870302 0x19e454482fa849b 0xa9618887890712) (w 0x52c22280a30185 0xc441268167054a 0xa8418b83890cf2 0x1e9405c81870302))) (q (q (w 0x29409b40a382ca 0x1e5418740b98ffe 0x1434257822d03da 0x17ac05c811d12c2) (w 0x61c28480a30a1e 0x19d2061c1850302 0x2f7c16383ed048a 0xb8c3c4849701da)) (q (w 0x258430480c3059a 0x61c0c080b9023a 0x28c28785eb030a 0x4642bb40b98a12) (w 0xc6c24b828d09d6 0x14844f088bf0316 0xd3c2f288210a46 0x2e409a850b108e))))))) (q (q (q (q (q (q (w 0x17ac12184310fd6 0x4744b085090a1e 0x61c0c281810146 0xe54497889311b2) (w 0x17ac30483af0d3a 0x6140c385090a1e 0x30e0c080a3023a 0x1824061891f1a71)) (q (w 0x14241ca88930bd6 0x61c0c0850b0a1e 0x30e051811d030a 0x64c25981190519) (w 0x11444f0855918d6 0x1ac49780a50ffe 0x2e409a87eb072a 0x30c0f6822d0146))) (q (q (w 0x2960c281870302 0x2754122844508cd 0xfb428785090c22 0x59648687fe8233) (w 0x2e409f876b0232 0x7b4116811d12c2 0x2940c381810186 0x99c33783950dfe)) (q (w 0x9360c280a308da 0x4d41268aa30f49 0x11bc1c680a50172 0x432126c1850146) (w 0xc5c0c3814b0126 0xbcc0884093826a 0x24c49188bf0232 0x4744b080b9026a)))) (q (q (q (w 0x9340c381850302 0x1bfc05280a308da 0x3b40b24093872a 0x6140c0811d12c2) (w 0x53a08cc22d030e 0x46408ec8bf1546 0x28c0c281870302 0x30c0f680b9026a)) (q (w 0x24c133866f014a 0x6040c3811c8127 0x2e605c8135030a 0x29405c84970125) (w 0x98c38d40938146 0x2843b540a3830e 0x32c0ac872f0fd6 0x19f4257878904a2))) (q (q (w 0x24c41d84d508ca 0x351441740a183da 0x1a7c5d085eb1042 0x62c18d87d70c9e) (w 0x143c28485230a42 0x296049883b0a16 0x12840bd8ceb105d 0xb443c4818f0bda)) (q (w 0x71c25882cd059e 0x294635846509aa 0x1424603884b0396 0x1ef428684ff0a1e) (w 0x1ffc049883b1022 0x7b4116871b048a 0x2960c281870302 0x189409e8aff0d81))))) (q (q (q (q (w 0xc540d084d90862 0x142c48f8c6b0a1a 0x6040c280a30a12 0x142405285eb030e) (w 0x2c439340a38a1e 0x2e63b38366814b 0xb3c2f68475020a 0x159409b8433059a)) (q (w 0x1ef428684ff0a1e 0x30e049883b1022 0x1cbc3b4808b19fd 0x6140c3818102b6) (w 0x1ffc06180931076 0x46605886068187 0x28640c984210fd6 0x8b427783970962))) (q (q (w 0x72c0c281870302 0x24b451e411d83da 0x62c18d83cd0fae 0xd3c29185211042) (w 0x1424417811d108e 0x72c049883b0a16 0x12842f6411d83da 0x13540508789059a)) (q (w 0x301c116884b023a 0x143c28480c303da 0x24c41d81850a1a 0x17ca050c0a30ffe) (w 0x1e22050c0a10126 0x54c397876b0b82 0x284049883b02b2 0x10c45d288208147)))) (q (q (q (w 0x24a41dc88e90292 0x6040fd89e11732 0x20ec0508185030e 0x4da050c0a30126) (w 0x11d439080c3859a 0x24c2f980a30142 0x7b405183e28127 0x8bc06440938126)) (q (w 0x28e5e983b48143 0x212064c1390291 0x8aa086c135021a 0x10c0ec411d81c2) (w 0x47608e888a8087 0x1fea09cc41f0c49 0x1d4a08ec82b023a 0x1044585414b87aa))) (q (q (w 0x8bc0f7414f8626 0x52e0a587f282b3 0xf041e183550191 0x32600680150cae) (w 0x59604983f90e29 0x1d144d4814502b1 0x167422f41598f3e 0x1c0c00d81588303)) (q (w 0x6164328141086a 0xa8c0e18a050311 0x24c0c28695047e 0x5c60b887cc830f) (w 0x5640a5847b0191 0x50404b886b02e2 0xba416240c983da 0x161411f82a30386)))))) (q (q (q (q (q (w 0x3240c381850aa2 0x5941f6809703da 0xf0400980ab000e 0xe1c18c834b0786) (w 0x22b41fc8423001a 0x24c20f8139014e 0x52e2a88c388193 0x14fc0bf82630301)) (q (w 0x17fa0a5c14b0c32 0x1ee441687f90bb2 0x343423d84871016 0xa441ec84090c1a) (w 0x52c4358367075a 0x5940a080970e06 0xcdc1e183c10026 0x108c00683870632))) (q (q (w 0x1de420f88ad07f2 0x24c09c80a70192 0x16944ca88ac8193 0x52e20f84230192) (w 0x5664158a2507b1 0x340c00d8c490f2d 0x197c46a80970ef2 0x5660ac83d90712)) (q (w 0x1e8408e877911a9 0xf0c1e0835502b2 0x25c0538bd1001a 0x108c064813907da) (w 0x29c39140c98296 0x344f840c98192 0x2b5a064c4230192 0x1d943a7411d8846)))) (q (q (q (w 0x64c1ca86e10142 0x20f40a280428143 0x29ec0ec40438e9a 0x10c05380a10282) (w 0x95a021c09703da 0xac4013826d0106 0x764148841b0b2e 0x1f8404f87ef112e)) (q (w 0x28641ca86ff0f62 0x27ec2a540a1872e 0x180c24286a8828b 0x20543a7883f01ce) (w 0x5dc1298251028a 0x1afc20d85970a0e 0x28641ca86ff04ce 0x88406240e7872e))) (q (q (w 0x52e3b781458c32 0x52c27781450ed9 0xa4401380e70e4a 0x25c053814103b2) (w 0x10c05084fd15ea 0x113c1f68097001a 0xda418c833706aa 0x4740098af507ee)) (q (w 0xff409c80c909fa 0x187c46e40278126 0x24c1fb8423004e 0x7143808798804f) (w 0x28642cb854b04a2 0xe541cb897f0dfe 0x9c3cb87a90f4e 0xd54234801315ea))))) (q (q (q (q (w 0xfb41fe84fd023a 0x7fa013c0c90272 0x3240138423001a 0x10e01f81fe804f) (w 0x7fc050cc35077d 0x24c0138423001a 0x28604980a08193 0x53c1108873095d)) (q (w 0x17c42748619021a 0xf9410f81d70076 0x251420a83e114ae 0x21c407b809310e2) (w 0xefc1c383c113e2 0x8b425b82fc8077 0x7b4133866f07ca 0x341df80a70076))) (q (q (w 0x9c21180130192 0xffc01e4013815a 0xc62013c313093e 0x24c454403b8126) (w 0x326049895a807b 0x29d2073c0931289 0x24c526410d8126 0x4e604988e0823b)) (q (w 0x21ba0a0c0930311 0x24c1fd41458126 0x53e049858a8297 0x2cfa0acc09311bd) (w 0x24c45941658126 0x6060498a0a82e3 0x103a0c2c0930dd9 0x24c5d941878126)))) (q (q (q (w 0x63e049893c8313 0x19920e3c0931849 0x24c35c41d78126 0x7ee0498b5883df) (w 0x351a115c0930d75 0x24c335422f8126 0x15e0498056847f 0x28d2019c0930065)) (q (w 0x24c60d424d8126 0x98e049840684a7 0x33c2136c0930c59 0x24c30f428d8126) (w 0xa9604987d08547 0xd42158c0930c39 0x24c1a342e38126 0x24e049891285d3))) (q (q (w 0xc0c0f681cb0dc9 0x3462179c7f5060e 0x10c417dcab90026 0xc141838a08861f) (w 0xc5636487128623 0xc5e18283031145 0xc5618183010629 0xc1418385ab0835)) (q (w 0xcde1fe87368633 0x51c19fc5f11019 0xc044f443458f36 0x26c41444347860e) (w 0x126c2b4880a8693 0xd141828303161a 0xf8c09a806b059a 0x1ad40e28a8d1032)))))))) (q (q (q (q (q (q (w 0xebc1d686e51422 0xd1611683070606 0x1d843cd80391011 0x2034062814710d2) (w 0x4d418183010be2 0x8b41d783e30d3a 0xe63e583191032 0x139446982cd1365)) (q (w 0x1b7433c86510cbe 0xc1c18081930cd2 0x9bc69a40c5845a 0x63436f85fd0a56) (w 0xd2e3da880f0316 0x19744c786a50b05 0x157427b822d0692 0x1f2c06288130a36))) (q (q (w 0x74c2ae863d0696 0x40e281e50a36 0x314409822d0552 0x616687cb102a) (w 0x117c2d486a50b8d 0x224c27b8289048a 0x134419f41d3925e 0x32542c385cb1032)) (q (w 0x74c0c586df0a56 0x192c45288930dde 0xa2c05987608693 0x117c2118245018e) (w 0x172c2d484310d4e 0x13dc449892f0b8e 0x1dc3a040b3826a 0x1bc42c383c300ca)))) (q (q (q (w 0x14ac0e081bb0166 0x2ac36f8c01037e 0x82c106818b007e 0x13dc11680010692) (w 0x20543e580c51026 0x7040594001826a 0x2ac36f81bf0a56 0xbdc33981d30316)) (q (w 0x204c27b822d0002 0xf8c40a87cb018a 0x8441a340018f96 0xe400040659026) (w 0x1d02000c7cb068a 0x11c40680cb14d6 0x724434814d007e 0xc5434e86b50f36))) (q (q (w 0xc0440583af075a 0x192023c3050606 0xa1c02385db09ee 0x417988150f96) (w 0x2ce3228310808f 0x11e00087f5008e 0x602062c0b30fe9 0x16d415241bb8e16)) (q (w 0x205403284f705f6 0x11c40482f30072 0x4e2000c7cb0002 0x53a01cc05f0662) (w 0x1b84334404780be 0x204c1838301072a 0x4e62f8881880cb 0x1a5450286c50281))))) (q (q (q (q (w 0x2d627b80b503b6 0x20220e9c5db1015 0x17c440688690d8e 0x8460ed86c68417) (w 0x205437281c50d8d 0x19418383030422 0x19142cb42118002 0x31610880c4854b)) (q (w 0x4e2108c3dd0239 0x20341838815151a 0x1a7c1d78a1110d2 0xc040628809075a) (w 0x177c16241398606 0x91409c81db13fe 0xfc37f87f50b2e 0x20240e483950166))) (q (q (w 0xc1c1818301018a 0xeb434f8001060a 0x35c45d877e8167 0xc5c0a6879b0196) (w 0x1ad40e983050606 0x2d43fa84f7075a 0xa1c00080650166 0x13dc6468000816b)) (q (w 0x2032059c0650166 0x724434803f016a 0xc0c18080b31012 0x2062059c3ad0d3e) (w 0x7145088a8d0416 0x2cc40a86e5075e 0xc0403283ad0d3e 0x600083070606)))) (q (q (q (w 0x1f84059c3fd16bd 0x205205ac0650002 0x19a4546881309ee 0x53435988cb1422) (w 0xc040f886a30196 0x98418283070606 0x202c40c80010fc2 0x43f080b1016a)) (q (w 0x405887e0818b 0x4e40d385a28273 0xcfa0e9c0010fc2 0x19a436d869f10d2) (w 0xc0c18081d31026 0x1f840ce80c5060e 0x346440940c58002 0x1d8433480a9088a))) (q (q (w 0x51c09f88cb101a 0xc0418b832d0d66 0x1f8418283070606 0x1fd405a880b0002) (w 0x1e6a0cec809018a 0x202401f819d00ba 0x5345888668833b 0x24240b880cb1026)) (q (w 0xc1c1818301015e 0x202c00087e1060a 0x74e0ce8809016a 0x19a440980b102e1) (w 0x1e6c18b86b31196 0xc04404819d03a6 0x202c00087e1060e 0x67606287f5016a)))))) (q (q (q (q (q (w 0x25cc40c81c5056d 0x1adc30780e10be2 0x1c4c3e58869101a 0x202c18b86b30d3a) (w 0x67406287f5016a 0x43f083030602 0x74c334881283a7 0xc0418b86b31196)) (q (w 0x1fd405a880b060e 0x19e447c41d3818a 0x1dfc3a086b7046e 0x32c0b08167029a) (w 0xc0c05789090262 0x202c06287f5060a 0x1e6c00087e1016a 0x32c484416783a6))) (q (q (w 0x21a434c896f029a 0xc0c1808167101a 0x202c00087e1060a 0x74c3cd819d016a) (w 0x32c0b08b1482cf 0xc140a680d70efe 0x1a644b783170f36 0x6740b3803f0392)) (q (w 0x2d440583030602 0x43f080c50fea 0x4cc21c877083a7 0x74c406893b0ec2) (w 0x32c06b879b0efe 0x1a644b7814d062e 0x6740b3803f0392 0x2d440580c50fea)))) (q (q (q (w 0x2d618283030602 0x1d041e783a512d9 0x2424096813502be 0x1f8405783030602) (w 0x1c4421640c58002 0x3a42f08a39002e 0x1f8405780b501d6 0x31606280d78002)) (q (w 0x2024030853b0f95 0x1d0409a8909018a 0x2bc06b812d02be 0x31640680010fc2) (w 0x2d418283070549 0x1472074c24501af 0x1f2a096c3070602 0x4b4409895907c6))) (q (q (w 0x2bc074829b0316 0x1f84062877f02a6 0x5c2062c80d0002 0x1e6a074c097007e) (w 0x2aa2096c0c5062a 0x20245c081a7040a 0x2d400087e1025a 0x2322096c13900ca)) (q (w 0x7144ac8973012e 0xc0c06b86e5048a 0x3143cd8147060e 0x19440680010fc2) (w 0x41a06bc12d0f96 0x19e431482fd0c6a 0x2d432d85e0820f 0x2034062879b028e))))) (q (q (q (q (w 0x19409687cb0346 0x35c40a80010fc2 0x1f8405883890cf2 0xf7c17d40018002) (w 0xc6440c4065865e 0x600080b50be2 0x2ac27b8acb1759 0x37c08f40ab866a)) (q (w 0x7dc11e40b58092 0x137c03c40c59172 0x3140be81b9000a 0x5b401b8203059a) (w 0x2cd434d88b8818b 0xc4c101816d018a 0x12b42f640c5806e 0x109c2cb40d78832))) (q (q (w 0x884349412d8a2e 0x76c4388217007e 0xf140a441338346 0xfdc56f846c8273) (w 0x57e0c484ea82a7 0x53a0b3c5f10ff5 0xdbc2cf416d807e 0x56c5e486a882fb)) (q (w 0x417a80b882b7 0x8d4172847d0173 0x4fc3d6419d8462 0x2b2c2c2842e834f) (w 0x17120dccb63066a 0x72629985170676 0x3520e9c3790075 0x18341e480b5195a)))) (q (w 0x41d683d90772 0x35419d832483e3 0x402102c001099a 0x85a080c28b12a6) (w 0x1114214420b8aa2 0xade00085fa854b 0x1c0010005 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,220454363217930),(9,14161666199),(13,409860003831472150),(17,7969898751338826875028),(19,995411529951715485),(22,15100739608),(24,12215115830),(25,8523382169133691535474),(28,119311240388783),(29,14228750536),(30,14564294809),(33,1053962173465280527),(34,123707273224246),(35,13892968598),(43,6936818041063652671602),(49,1013409982253522998),(50,127008694198414),(51,86871888511009),(53,491568),(57,1040418382992457758),(61,15089733922307694649371),(62,8670960626971792859293),(66,86871888756769),(67,111838108835827811588194388),(69,96217938993297),(70,10183021592041931055122),(73,123709890978009),(74,65289816399338940839149704),(76,8670956117324985655441),(79,12214255649),(80,8302021237500062253198),(81,8301926628362580910103),(82,102266863738995),(85,15772475506),(89,127008291348594),(90,10551947481160811274251),(91,138550948839478),(92,247617327702780955207162798114),(94,12282380334),(97,1548320),(98,557139516273268787217863680047),(100,139103053766856),(102,1012721392766666868564733173774),(103,93702598165046504173453352),(105,253969),(106,117269494288334069109948482),(107,9335115470120399896733),(108,14351864159359312584731),(110,65893320177534707198853134),(113,120408737988662),(114,571983612963129055019895357466),(115,123709286916303),(116,127007484731407),(119,1008919578443186230),(120,8117553796211801309340),(122,119861264679027),(126,927841585306673206),(128,2029367045683685834774),(129,1058466873409642610),(130,393248),(131,15975668589028874379286),(132,8276094665860160089353458796740640),(134,13691830425),(135,544759510679549847462653173908),(137,1013406683853103150),(140,119860660461683),(141,1008925627032780833),(142,15101272268),(143,1288047087694594062),(144,1558296054712582170),(145,1134992876326101023),(146,856730678146176996341057290266),(147,15503999127),(148,86871888822305),(149,50583642456090),(150,7505377983706775189520537713655858),(151,8634058098081557733406),(153,581901640830118012546023940122),(155,491552),(156,12986944727638216384544),(157,10671497249),(158,1769615),(160,12081004712),(162,14832836817),(164,1585320401323032608),(165,121510733349021),(166,1558295504352788506),(167,13892763790),(168,124259512238194),(169,14698586266),(171,1135035762783133774),(172,13892968607),(173,53332488355857),(175,8302025743848803926161),(177,8389550183),(178,139103053611165),(179,139100703948858),(182,13892763663),(184,127007485771918),(188,199018853261347),(189,14905419600110310195234),(190,1058466322848104562),(191,12148154512),(192,1139531116342493384),(194,1139531116342476954),(195,119311173279886),(196,123709286916241),(199,1013431426891784399),(202,1324087980348211239),(203,12550660142),(205,1040428282691272873),(206,20605062415814434980139166153430147106),(207,1040455771018895529),(211,1134993975837728793),(212,1504246261309063182),(215,1504246261309030414),(218,69823841746828046554751146),(220,127005606723698),(221,76473229046743719797670030),(222,1504246261309063238),(223,127008761127078),(224,1908873),(227,842273747646120104),(228,13873563895874768879689),(231,19949416053143706691321866),(232,262473513392659557448776220682),(233,14228717645),(235,120406859235442),(236,17594266599438),(238,729171),(239,896344759403363218228358414410),(240,1053944579802652841),(246,1425454),(247,129207717552242),(248,16617317566374689056132723329823137815),(249,1277980),(250,8744810645413869043827),(252,544757696995631995089851752600),(253,986399382491603098),(254,76171071383316655280201876),(255,1053962173465280654),(256,76473561092620302077370516),(258,960673812940915499691307376719),(259,4612095878432226017311),(261,8670992143371145175206),(264,1058469622054510790),(265,7343088965789655503642497999257626),(266,792729752825061391),(268,792729752825872427),(269,129207314800815),(273,9297870661063897899023),(274,711652310518538270),(275,102816485294234),(276,1135031362992357490),(277,1013424829016227954),(279,9335038906177552965786),(281,175924612169745),(287,1013430327245922507),(288,557129238669591904271804588063),(289,8389550168),(291,3691397142),(294,123709890977992),(295,1040455222873677969),(297,123709890961565),(298,13651113095329265180691),(299,163425616602537183590800834570),(300,2312442301262406305528384630046738),(302,100617462112370),(303,102816485367922),(304,102816619585650),(305,123709890822301),(306,6936818044912748806259),(307,413),(310,8080516178031825715357),(312,15385107008019447037972),(314,1139531114798727325),(315,53332488609824),(316,15503867927),(318,7969808679346279465096),(319,927828394858102817),(320,66497598520821549844570252),(321,138554908508349),(322,2515308503280075520234416035397666),(326,98967926169768),(328,17594266632214),(329,503678055741790088286143465109240276279323),(330,139102919499930),(331,175933605888032),(334,55315034689386229911437448),(337,116562259992721),(338,123709152239766),(341,792375319070627035314632597536),(343,981897974974726225),(344,1058472920589369458),(345,100615447625752),(346,542279700448223087761007190156),(347,218255339962378),(348,1008919576832491553),(349,94909974516707936260407322),(351,119861331419251),(357,13651563455843972562967),(363,265742616732360726),(364,355810211233259546),(369,6752305564330484818070),(370,2515266397298923014271456770277404),(371,70730425516595134570651674),(372,1049462423068196978),(373,563013182521401386),(381,15503917263),(383,61057653792546199668441134),(389,14499591248083033849922),(391,15503843417),(399,179225630408775),(400,179227241021511),(402,481935193277063238),(403,66499000275189672045895722),(409,15503843503),(411,138553633497202),(412,1053965468711075873),(416,6509821977),(417,1008919575892967457),(422,986375740105891990),(427,247615514018881117783834509330),(430,950360),(432,12765628834200420605963),(434,12175328513094859710474),(435,53332488618016),(441,1053962723422486682),(442,1135030261601239129),(445,1630361895557537869),(447,14942272563556993196059),(449,117108257243250),(452,432),(453,623987673857896909578877263898),(455,127005338247217),(458,420),(459,416),(460,747786514375157185341655736334),(463,5801323809674264364125649811922976),(468,206716575572072),(469,1666430276807319634),(470,428),(471,424),(472,100957333674368742474727496),(473,32438948806682),(474,1013393482733314071),(475,7969930276536218427532),(476,53332488683552),(477,1504253408134668358),(483,15052993570294656000066),(485,563003285037121565),(492,53332220182560),(493,127006882013353),(497,385056),(504,1139534415481421978),(505,1824007332746125330),(506,1801502528748806162),(508,14295916658),(510,14698569842),(511,119860996235379),(521,124259109585010),(523,123155906789409),(525,63779392733266),(530,124258908258418),(541,8389091360),(548,1135011022429913265),(549,7785472088),(550,10551785325185745502233),(553,1040451375187173491),(554,14496194583),(558,68727195140188),(559,134155586650226),(560,68727195009084),(565,68726658039856),(568,986403780672307293),(569,120410617364555),(577,123315045737123898500644930),(578,123314123386407213708361757),(580,1053944578527313966),(581,68726725247035),(582,123155504037921),(583,2515266406971510306941989988876316),(595,1139531116141191322),(596,8301958157414907936913),(597,8043618172539943247899),(601,463901001410535438),(602,68725987016733),(603,86871620321313),(604,3288653839),(606,927828394321231905),(607,12765628834750780792858),(608,6510051359),(609,68727195131964),(610,1646745),(611,436899196801646618),(615,61147003087371404818831084904031780930),(617,927825092632346656),(619,517946946456313882),(620,843864),(621,1040432681274695830),(622,86871082532894),(624,138553901080664),(627,60152678555913023355153157013407359072),(632,194620672491619),(633,194621209362531),(634,13208904686951492796474),(635,129208120270962),(636,15705358563),(637,15436898419),(638,15705333875),(649,139103389261938),(655,134155586912370),(660,15503999151),(663,1657384043413250121),(664,15571148975),(666,1612345298024587305),(668,852056),(670,15638003880),(672,134704402956403),(673,53332220174368),(675,69521277926230652866912298),(679,130305953980587),(685,927828394320977935),(690,6510280736),(691,8486511167089712422945),(693,307042076882487431396084695084),(695,8523413677836462268531),(696,1058458625931321514),(697,1139532214310420634),(698,9298226494914899878030),(706,124808731189362),(708,1053962723153625202),(716,134705409843314),(717,134704335839346),(728,120411020378226),(732,13873626950668336824372),(733,118760544854169),(734,13355827249),(735,986407079543119986),(740,927828391167139870),(742,206715971493976),(744,96768164479022),(745,1630431714076123171),(746,14630903923),(747,96768433111086),(749,1017933924792713330),(750,109417084888092659004588074),(752,837770147146154099),(753,14698610802),(757,134155586986098),(759,1040432681274703918),(762,1751936541212688394),(763,13651113095330943262770),(764,1769950939722170378),(766,14315123789751604543522),(767,14315123807345938333762),(768,1823994135250616330),(769,1842008533760098314),(770,15089887040847405711394),(774,3514655),(775,3547451),(780,113811266068646),(784,11806925115755695177760),(785,1139531114798792861),(786,14497210551),(787,12986944727088460570656),(788,3547423),(789,14499591230488700059682),(791,2515266397298923009767857142906908),(792,3187043),(793,3187015),(795,3186983),(799,8707921672962785812686),(800,3219787),(801,15503917215),(803,287),(804,1017928976990388338),(806,120411019985010),(808,3547439),(809,1135035763991093344),(810,927827290380279867),(813,1441281085925613600),(815,3547447),(819,6979977264),(820,196819494387782),(822,16443400371),(826,63779392602162),(827,3689727159996663791687),(828,3547457),(831,14497136799),(832,486447589735653418),(833,14942313105852063088706),(834,15052993570294320398402),(835,3318099),(837,175925820129309),(839,1135020363647705166),(840,270233571908861974),(841,216190376380416014),(845,12148154542),(847,3514703),(852,1585320401322639377),(855,34458075469070690897117216),(856,1135036313881764015),(858,3514715),(862,1585320401054588960),(864,1053944579131490446),(868,335),(870,120960977551474),(873,3383655),(874,563003285842821152),(875,12765628834200420999194),(876,175925820121117),(880,3449191),(882,58830449360938),(883,11806898094158065664090),(884,517946396431958042),(885,846779546565034098),(889,15089887045796214743074),(890,122105197404644304371384354),(891,409868250168680467),(892,16616688732438838410733783526651584522),(893,7564079388915934544008),(894,3416435),(895,3449203),(896,842273197286178931),(899,1139531115805499549),(901,1058466322848489614),(902,15638143153),(903,87421241901089),(907,11141234737),(908,102816619290738),(910,14697775193),(911,104576695564619044209549341),(913,123155906756641),(914,8634112177563386011744),(916,111230473617488214889988126),(918,623989487689222115993114116126),(920,123159127916625),(922,10671595665),(923,138553633423474),(936,14698012786),(938,63225878470678),(939,517973337956999210),(940,70730646877534465519370282),(941,70729761325728686972256298),(946,1612351895698726950),(947,247617327407619541977706930210),(954,8043618185727237677083),(955,8265069188805604884512),(966,1450016),(967,9297978731510895181878),(981,139100435513398),(983,563013181245980704),(996,409860003831472142),(1004,8043708259925788049435),(1006,104576031409769848825667615),(1050,100617193595030),(1056,262161),(1063,1693479918761836640),(1073,1693479914332651550),(1076,1504255607157899334),(1078,196819561537571),(1080,1058448728514674830),(1081,138550948626493),(1083,128657491878030),(1084,123155772473377),(1087,4612095878431219376150),(1088,7261360160768999016160686343028808),(1090,126458870440032),(1091,1035951069798907993),(1096,102816283074587),(1098,8634112156672665083962),(1099,8634112154473641828406),(1100,8634058125026035843231),(1101,207264921813040),(1104,8264979067335235330075),(1107,123155906691105),(1109,1135033557250302054),(1110,14497218767),(1111,13873086576990121517086),(1115,8597025012095827361942),(1116,936845490254913676),(1118,14094557367),(1120,12282290222),(1122,8523229028602338467990),(1123,11812397102),(1125,3481959),(1126,2213825487468602064910),(1130,1425440),(1132,25233883239),(1137,101167352111254),(1138,8670987648569691291822),(1140,1585320401323024416),(1143,21475221536),(1149,15975362285431414972430),(1152,27649245216),(1165,2629947),(1172,3514721),(1175,3449143),(1187,1396179110363324454),(1188,3383607),(1190,13355924648406880313355),(1192,129206173704365),(1196,1040432131183337622),(1199,932341340804694166),(1212,196819494158374),(1215,8633787858466026315806),(1224,8670987648019868377263),(1237,15089999657227509891106),(1239,3039543),(1242,65289669010057027776749704),(1243,3652689537967054798858),(1245,355810211233259542),(1252,1504255607157899278),(1257,1134993975368638494),(1258,1666400589322010674),(1260,96218006151321),(1261,11812593834),(1276,101716571013289),(1280,837765749569536142),(1283,842269349196808334),(1288,3481963),(1289,1053929182612791326),(1290,96218677321870),(1291,11585073225236054728730),(1292,3416427),(1297,34458075586179676921987090),(1298,981868288160776281),(1303,65289853522512868277403784),(1308,1720487),(1310,12322906976431257542726),(1311,936862535503962271),(1314,14094508182),(1315,120410617782426),(1317,123709353934998),(1326,932356186829086879),(1337,1139539913039519898),(1350,1630371791766306890),(1351,12282380463),(1354,1139539913509396685),(1355,1139539913509298381),(1360,175930249486368),(1365,1657384043480358991),(1366,1585320400450560032),(1373,12282306713),(1374,563003285842886688),(1381,127008761389254),(1384,1769682),(1392,11745362079),(1407,8707921672962785788108),(1411,12765561280205473407007),(1412,10551893412126692425745),(1419,8670987640872774353070),(1432,57179973746720),(1437,1630361895557636173),(1444,21476384800),(1448,1666456668710273139),(1451,15503917209),(1457,15503917206),(1467,25233760344),(1472,15503917239),(1474,175930249535520),(1476,247605539200129040543652315146),(1480,108861718208595),(1489,96768768680081),(1492,9335115471769533120691),(1494,14497136807),(1495,129207314809039),(1499,202317388111920),(1503,1842027226665984034),(1510,202317388111919),(1512,13960339601),(1513,123708346933398),(1514,12064621012759039246370),(1519,990912328639144093),(1520,15638143161),(1522,539779337260333621221463228444),(1525,1720463),(1527,193138595101796551330933891082),(1530,91819959640206),(1533,96768767614991),(1535,12349530255),(1537,138553901154409),(1538,936862535235526801),(1545,128658296356969),(1546,13355924648408021327914),(1556,247606446115881703097323814922),(1564,113811198918822),(1567,1135036313881682090),(1572,1396179110363324438),(1580,8265123242997524987979),(1591,896331460222980056011221336171),(1597,101716705263788),(1601,96768768680078),(1602,122408351372412926619615298),(1613,252569993078376515249381892130),(1615,1053956124741918895),(1616,113811735838895),(1621,10884029392041627942946),(1622,117570471175457090184601610),(1623,67133518563449852033142546417290903586),(1629,14955417426364607916704153666395979791),(1639,2535548817784198423396314847182882),(1655,7018293135022669957784852675117087),(1657,1693479916211699770),(1658,708177872841491411418101317646),(1659,7600896314764337471503),(1661,927825092632322126),(1665,837753100084912186),(1670,9298140900131283918875),(1687,1040455771018879144),(1694,9298212923639857995875),(1695,1008892088639234076),(1705,1139531116342124698),(1706,1035914782559707169),(1707,34458075586179676921987095),(1708,203417369329699),(1710,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460996 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180a162c0010c01 0x426742f38002 0xbde000848e85eb 0x17fa180c0010d05) (w 0x434243038002 0xc1e000830a860b 0x17e2185c0010be9 0x41bf43118002)) (q (w 0x1ee000807a862b 0x32120e7c001039d 0x424143178002 0xcb60008cac8633) (w 0x15aa06cc00101b1 0x4242433f8002 0xd1e0008cba868b 0x3321a4c0010df1))) (q (q (w 0x41e340cd8002 0xd3e0008bee8697 0x4221a8c0010ecd 0x412b41098002) (w 0xd8e0008cce84af 0x178a000c00101a9 0x87206ac46d0126 0x7b21b4c1ed0442)) (q (w 0x224409b40398072 0xdfe08b84aa86f3 0x200a0c1c18303f1 0x11b20fcc85d170a) (w 0x7437d438787fa 0x98c0af8752871b 0x1dcc22281230286 0xc343d68135034e)))) (q (q (q (w 0x51c42141438626 0xea0a1c7ad0286 0x3020afc0910656 0x210c5e9815f0016) (w 0x1eb409a8123028e 0x50c0d38773007a 0x15140f481ce8247 0x7b20a1c35b182a)) (q (w 0x34c39f414780b6 0xbe467a84dd05aa 0xeb430682670cde 0x14f4186837082bf) (w 0x149c41a88b712a2 0x76c38c821709f6 0x3400881a11322 0x2f4c25b41a780be))) (q (q (w 0xfc0d385f102be 0x16c028800d0022 0x6842f0875102bf 0x4cc26e400d801a) (w 0x1ac416484fb0196 0x9b42f881f7010a 0x1c6402d89f90282 0x85c028815f02fe)) (q (w 0x2ffc0d0800d03b6 0x16e0db8140801b 0x2a3a099c21d0532 0x684500813304e6) (w 0x68400688710532 0x2c40a7400d8162 0x57e1af894c8267 0x16dc044824b04e1))))) (q (q (q (q (w 0xc44183862b059e 0x17f2044c1950c72 0x22c0f6417f8616 0xd41788114832b) (w 0x7a628a8592834f 0x136a10bc09b0201 0x94410b424b918a 0x285c48d82f8842f)) (q (w 0x9c6196800084db 0x183449480b5155a 0x9ce23d87c510a2 0x41425c8379023d) (w 0xd9a183c3ad0c1a 0x1a7c1e281a906fa 0x6c12b41a9875a 0x95e1d6860d016a))) (q (q (w 0x6f419d830b0001 0x605a80db08ae 0xcb40f884330605 0xc361d6860d016a) (w 0xc46053801d04f9 0x7ca121c243100d 0x10a2189c4610902 0x8a04ac095145e)) (q (w 0x40a011c447014e 0x23ec1c441038296 0x8021afc83f0ff6 0x80605d81410b36) (w 0x9bc0f28bd50641 0x14e41ae806b067a 0x83c1068173031a 0x1c2432881af16ee)))) (q (q (q (w 0xeb413383890d3e 0xa62035c03f0966 0x2aec14e829b0402 0x8b4398806b013e) (w 0xd0c0078005026a 0x17ca035c43110f2 0x1754035801117a6 0x2fac43c8027069a)) (q (w 0x2b45e9867f021a 0x13c09a89d903da 0x1ba027c05d0022 0x4c202ec0770726) (w 0x13e0568135009e 0x149c035c52b0a71 0x190c218870f001e 0x1d32037c0ad066a))) (q (q (w 0x4f4218815509b2 0x2b4016806f0262 0x4d4027813b091a 0x12dc0628488809f) (w 0x178c222811d03de 0x19c5ef8a390ea2 0xf2037c3fd009e 0x1bc39188a7071a)) (q (w 0x178c02781350d9a 0x46c0a5406f8ea2 0x19c2f1806f04a6 0x13140a54067809e) (w 0x1be0278723082e 0x4a419580a717a5 0x13c0378497049a 0x14406281ec80df)))))) (q (q (q (q (q (w 0x47401b80c580e2 0x13ac2228129096e 0x436027813500de 0x46e01b82810951) (w 0x178404f86e90485 0x46c06580ed000e 0x8f40a0821f038a 0x2400288b90306)) (q (w 0x12dc01b810d003e 0x111421f811d0252 0x4d42f884eb0862 0x4360378067009e) (w 0x11a41cc84fb162d 0xfc5f585e10a4e 0x29c0f68011001e 0x3b403383890ca2))) (q (q (w 0x1e4038822100a2 0x4d420b803d006e 0x4344538723003a 0xdc03c870d009e) (w 0x7409a8417007a 0x13c08688a70e46 0xce426181228277 0x29c20b807d05de)) (q (w 0x1f6166804f0e46 0x7ec1af83551391 0x11241d68a730d3e 0xad4088808f00fa) (w 0x8840f682b90276 0x1e401f805100a6 0x111c01e803700e2 0x105c0378067026a)))) (q (q (q (w 0x43439188a7003a 0x7dc0a04067809e 0x1be03c8111036e 0xec0a0832b1369) (w 0x1c201ac037006a 0x24401a807d827a 0x19c18880c1018e 0x105c45380a7003a)) (q (w 0x13c09a810d0e46 0x43609a83b680cf 0x229c27584c504c5 0x4360278135021a) (w 0x13ac131802100f9 0x4d40868723096e 0x3d4174407d809e 0xcac0108353115a))) (q (q (w 0x12dc27584a504c6 0x19c02781350e46 0x98c08580228043 0x24401a402389d6) (w 0x7418880c70182 0x840538023114e 0x86027813500fa 0x214053801d0129)) (q (w 0x13c09a80210252 0x8e6aa883c8043 0x7b4110803f0966 0xd602788a700a2) (w 0x1c6414c80f700dd 0x1c342938035013e 0x1754008800f014e 0x2fac013869b00ce))))) (q (q (q (q (w 0x1c4028807900a6 0xf401b8135003a 0x8422288a7082e 0x94c0624035809e) (w 0x8408e84b7006e 0xd409481350e46 0x15d41cd4053809e 0x46c07b887106ee)) (q (w 0x22e40c1823d0282 0x14c00f8009000a 0x474129803717a2 0x4a425b85f1087e) (w 0x19c01080350e46 0x229a002c04f026a 0x2c02784b717a6 0x292c0c44009800e))) (q (q (w 0x1c004801d0e46 0x1e002804f0016 0x1a7c0de813f025d 0x13ec18d8aff075a) (w 0xf0c0278b63085a 0x4fc4574009800a 0x13f409382670e12 0x106c09f89d2803f)) (q (w 0x2400f863f09da 0xfdc1fc841503fa 0x17c413f8ad107da 0xf9c1f28263087e) (w 0x12dc01683e90312 0x1402781350252 0x87c0db828c8013 0x1b240d7401f843a)))) (q (q (q (w 0x5c00f81ed0ab6 0xf0c5e9813d0636 0x39c25e827d018e 0x29c06080910312) (w 0x140038135088a 0x111404a804f0012 0x1c09a8009014e 0x166c14d82a08013)) (q (w 0x48a010c5ed0a82 0x15c419c802108d6 0x6dc63d828d03ee 0xe4402e801f0442) (w 0xec01386fb002e 0x1314568813d085a 0x31c06080910546 0x141e181350622))) (q (q (w 0x29c4538417000e 0x8602780090e46 0x149c013c56703d9 0x5040db81b31746) (w 0x2f840d3811504f6 0x105c1e181350176 0x17cc01e8393028a 0x1c8c0108005114e)) (q (w 0x70a016c009009e 0x4d402e800f00d6 0x6c400c400f914e 0xbc40a0800f00d2) (w 0x2fc04788a70be6 0x3e3918417026a 0x1664565844b0045 0x3c2f685a90a82))))))) (q (q (q (q (q (q (w 0x107401680bf011e 0x29c20b8007026a 0xf41c881450862 0x8400284410be6) (w 0x3e004804f0e46 0x16a42e6852d1135 0xe4421883c30bda 0x17411081450be6)) (q (w 0x4d401e800717d6 0x3c21783350046 0x229c3918021014e 0x8e002804f0012) (w 0x23c0a0823b004d 0x105c3918135017e 0x9ec02d4027914e 0xcd401182f1004e))) (q (q (w 0x3c5f5842f00ba 0x1c1e181350be6 0xf445380a7082e 0x13c00487230042) (w 0x21cc26b4005800a 0x26522803a800f 0x7b2007c2350bf9 0x1814182402180b2)) (q (w 0x10b40c3842e8047 0x1840098130804f 0xa4422a812a8027 0xd6313830c805b) (w 0x13e13386bf0036 0x11e4000830d0521 0x10dc1b3860d0d3e 0x20942a183cd075a)))) (q (q (q (w 0x14e00288490f82 0x170c2d5833f0b01 0x10cc21b82670dde 0x1454278405b899a) (w 0x11e41728087128e 0x1a1c18086d1068a 0xa2a02ec17b0c0a 0xd8c02e82490596)) (q (w 0x1f0402d85c7035a 0x1bf413387091092 0x10c41c4865f072e 0x16e0f58433086e) (w 0x2e2033c57f0b8d 0x16c1b380670b5e 0x1f0421982fd026e 0x99c384866f1092))) (q (q (w 0x19e0ea81ec80b7 0x1eba034ca0703d9 0xa5c0f6406b85aa 0x1c632d81ec80df) (w 0x20aa03cc2c50c75 0x15bc697407d9142 0x23e2a18822810b 0x136a048c3d707b1)) (q (w 0x32ac067409f803e 0x68c125809e8177 0xd9c1d08120813f 0x25c01f809e817f) (w 0xeb43068291023e 0x30605485e0813f 0x1ff43ef8aad0619 0x3161d689290c4e))))) (q (q (q (q (w 0x2fc23d82730fe5 0xeb4306811f0522 0x31606287fa817f 0xc0c1ad86f70615) (w 0x183405a87e90fde 0x25c07240c7875a 0xe00183f481cb 0x1f7425f86f7080a)) (q (w 0xb5413640e786b6 0xb54072887e81eb 0x3a43e440e581c2 0x7341a440e98036) (w 0x1ba44a382d10356 0x1f8c3e4826d020a 0x1edc3fb87d9104a 0xe2432f8117103e))) (q (q (w 0x1fdc5c2882881ef 0x3060608cfa8217 0xbe411982d10de9 0x3940f6410d858a) (w 0x404f40e5840e 0xd9c306869f03da 0xf342a183ad07c6 0x1ecc3fb80018ff6)) (q (w 0x27a088c7f90ffa 0xb640f6411581c2 0x45607081150237 0x4860d180b10bc1) (w 0x159208dc0e10236 0x2354060c1a30182 0x27c0f6411b8236 0x46c40e812385b2)))) (q (q (q (w 0x68c2f0411b81c2 0xf8c51281ed0152 0x46c40d882b0a86 0x9240ce41118222) (w 0x31409b82470daa 0x1fec21983cd020a 0x1ecc3bb87f70fbe 0xcb42fe411b8ffa)) (q (w 0x13c21b81f0824f 0xffc20a810e809f 0xd5a087c1690852 0x2aac28185c304aa) (w 0xc944348d59067e 0x10b4214831b07da 0x1bbc37e80970462 0x10dc21981050d3e))) (q (q (w 0xe5c00d83670862 0xf342a183ad04ce 0x1ad405f41298b9e 0x2fe0708129075a) (w 0x1a4c0ad804104e1 0x5940878743046e 0x10c421b809708a6 0x1d8c16686551052)) (q (w 0x9b407a85650202 0x1edc3f18251042e 0x38408b80bf103e 0xd2205fc1110236) (w 0x4a60248101846a 0x9b416887c9020a 0x20743f387bb1072 0x44408d80e1017e)))))) (q (q (q (q (q (w 0x25c166810e817f 0x4dc373874508ea 0xd9c2188a25048e 0x150c1288679046e) (w 0x1f941c48105079a 0x2fc40d87f91056 0x21205fc1170222 0x95c0f6859309da)) (q (w 0x48c06d82871376 0x2145a88958821f 0x43c04b83e303da 0x17c440385ab1542) (w 0xe241cb86790dfa 0x43e05f87b30fee 0x394088c5f11051 0x2fc087811501cb))) (q (q (w 0x117422b8290821f 0x15fc2bd832d0762 0x171c2fe868d0a6e 0x201c2d582dd1356) (w 0x8d438480b50be2 0x4dc306869f0462 0x1f7c1d6810504ce 0x46e3fe87b30fee)) (q (w 0x1f1442881010209 0x40616882d50fe6 0x135c03183130fe5 0x1f2402485f10202) (w 0x2fc087811b01c2 0x3d408841018a22 0x46c07081010fc6 0x3d605f8511021e)))) (q (q (q (w 0x40616a85f1106d 0xe2433c87f905f2 0x2fe05f80f5021f 0x159207ac2371201) (w 0x15943fd4111861e 0xbec21880e90237 0xc3c08d412b817e 0x4ac088882a8263)) (q (w 0xcbc1084111817e 0x93c39f412b85f6 0xf8c09ac1ed01a6 0x19209dc0bf0222) (w 0x2fc09d87c9007e 0x93c3a240658222 0x1941f181ed01a6 0x19600280bf0222))) (q (q (w 0xc12027c04f0035 0x1ecc00040bf8de6 0x2352000c1150ffa 0x45c00087d9013e) (w 0x150c2188b808003 0x6000882b1036 0x91c219826b0339 0x150c0628105026e)) (q (w 0x1b543ef87b30ffa 0x14a04fc7fb079a 0x174c1f680c70fba 0x102455680ab0852) (w 0x150c26388e90862 0x1afc00d809701c2 0x31e1d686b504ce 0xcb416882cf001d))))) (q (q (q (q (w 0x20e43f38137020a 0x12450c80c70f76 0x27c3e4801b072e 0xd3a04fc0650002) (w 0x288c35a882506c2 0xeb406980ab013a 0x207c3e4801b098e 0x10dc21987f70f6e)) (q (w 0x20743f183e30aca 0x408b809f0fb2 0xc6c1dd409f80ca 0xb54169842d17ca) (w 0x10c421b8433012e 0xd9c16b81370d3e 0x31e3fc83ad0a86 0x206c41587e5055e))) (q (q (w 0xa9a000c001013e 0x6fc0f08585054a 0x68c26d824b12b2 0x1b445df8104813f) (w 0x201c5468aa109e6 0x1ff4401835b0be2 0x144409185d301c2 0x44605583890cf2)) (q (w 0x286408880e50fed 0x3960328001072e 0x27e05580b1013d 0x12c0e581011199) (w 0x20cc04f81ed045a 0x2ac072881b0ff2 0x33a025c0650002 0x8d437b825900f2)))) (q (q (q (w 0xbe41f1835b0462 0x1ff43ef8803020a 0x18a405a865f0cf2 0xe5c50c85d30712) (w 0x39c2f881f880f3 0x2d42e9807901c2 0x1ad41c486290cf2 0x1e61cb8a19075a)) (q (w 0x42a04fc10f0001 0x19e404f80790be2 0x4055804b0712 0x2352000c0650a22) (w 0x4055804b993e 0x4d4098406580ca 0x203cc00107c6 0x5c203cc07901d2))) (q (q (w 0x7b404b874500b2 0x1f941f182d701a6 0x403280790ff2 0x121c0a44001800a) (w 0x25c5b14059878a 0x32bc4d780ce80cb 0x4840f640798c76 0x2041f9409f87c6)) (q (w 0x9ac2ca828b00f2 0xcfc55585c300ba 0x197c37e8231046a 0x4dc21b84330dde) (w 0xe241cb8367020a 0x1ff41f1811b04ce 0x1f7c3fd83cd0f66 0x113c28885cf013e)))))))) (q (q (q (q (q (q (q (w 0x1763fb853f0002 0x19bc18c8aa1177d 0x99c1b38437020a 0xf3402e88070a86) (w 0x1ff43d987f70ff6 0x68c105846e80bb 0x11d40658221010a 0xd9c091810503da)) (q (w 0x1e600083cd07c6 0x1a2419387b10c55 0xeec024832103a2 0x1b6416782f70352) (w 0x2aac28185c3026e 0x1a7c1188235067e 0x41423a866f0dde 0x99c1d684370866))) (q (q (w 0xf342a183e306ce 0x14fc227851100f2 0x1e62e7805d0002 0x1964a480651891) (w 0x196437e81dd0b2d 0x18c431b84f1019e 0x8c411a82cf0bfa 0x19433782fd05f2)) (q (w 0x1f8c12885650862 0x1edc1f181ed0182 0x14fc2888079103e 0x7b2032c5f300ba) (w 0x165c27683e3010a 0x210c3c28d5307da 0xb5416980cb055a 0x99c33782f90246)))) (q (q (q (w 0xb3c11a80ba80f3 0xbe4082808585a2 0x1f9c04fc25107c6 0x19bc32f86fd00f2) (w 0x20741338389072e 0x17403287bb1072 0xca02ec0010a22 0x13dc54a82b10a26)) (q (w 0x17602e85f30002 0x2352032c2310251 0x201a02ec05d0666 0x125c24a887308c2) (w 0x32c091407988ea 0x2ee3fb807908de 0x10b406880970d21 0x24c19481f310e6))) (q (q (w 0x41268497092a 0x1ac09188288183 0x32c5c084310be2 0x17405d80c108de) (w 0x4745c0406b8002 0x402e806b06da 0x21c200818880d7 0x1b4435584eb09e2)) (q (w 0x21cc5df873f0482 0x16ac21886ff05ba 0xe5409b810501a6 0x1e42f888070486) (w 0x1ff43d987f70fbe 0x1ac000805d089e 0x2da03cc5110a7e 0x7cc43980d104da))))) (q (q (q (q (w 0xed419a8bd2810f 0x21c0318755012e 0x17403c85f100ba 0x17409580ab00d6) (w 0x9dc3fd405d800a 0x21cc09b40638fee 0xd1416d8bbe80d7 0x21e29481ec80f3)) (q (w 0x2aaa05bc4fd07c6 0xbe205dc5030a0a 0x2160828251010a 0x1405bc05d016d) (w 0xc1421981088183 0x2067c059155a 0x1b62059c0c10166 0x75a069c2670cde))) (q (q (w 0x26ec16c80970196 0x1c7408d40e58fee 0xb5a073c0c10002 0x39c07183fd04f2) (w 0x1405980c10002 0x1ee03d82908183 0xca071c5f10181 0xce24884930126)) (q (w 0x25c1da84450c99 0xb8411a8c9a81cf 0x41417c86af1542 0x1ecc3ef80e5100e) (w 0x2dc00085110ffa 0x38c05982670cde 0x11407382d681cb 0x2dc07180e500d6)))) (q (q (q (w 0x2ce05980c10002 0xbec019823f0d99 0x2cc0608001016e 0x33bc3fd4001800a) (w 0x20aa019c7f90fee 0x151c3ac40b385ce 0x1e0c3c3804e816f 0x1ba4069865502ea)) (q (w 0xdfc0198621142e 0xeb435a82670cde 0x18ba019c3890c1e 0x357429a824703c6) (w 0x2254062810505f2 0x1ecc3fb88031002 0x19bc14387f90ffa 0x28641ca86e104ce))) (q (q (w 0xcc07c8001072e 0x30607b881a8067 0x181418083450271 0x7b2062c2db02f6) (w 0xa4c3c240e38432 0x672072c0cb01a2 0xbe467984330b5e 0x1c24073c11b020a)) (q (w 0x1fec3fc82670cde 0x4074c7fd0f66 0xf3417a40f78b9e 0x3bc4748aad0866) (w 0x2943f687e30fd2 0x1afc2e783e303da 0x40600082670dde 0x1f6406c80bb0bf9)))))) (q (q (q (q (q (w 0x8543744109822e 0x5cc0d58109023e 0x88416782d10316 0x7b408282f90512) (w 0x19bc080825107c6 0xeb430682670dde 0x742080c395125e 0x4142d781e30556)) (q (w 0x2943f3884f0dd2 0x20741cf80b503da 0x404415807d1072 0x99c384866f022e) (w 0xe5449783ad0c1a 0x72444041018002 0xecc23b858f0b1a 0xac0148b07029a))) (q (q (w 0xeb435a82670e12 0xd92084c3950dc2 0x13437b86130c82 0x3d408483e3069e) (w 0x1dd429687c9098e 0x1fb43f487b10fca 0x17f2084c00104ce 0x43e07080d9105a)) (q (w 0x1ba401f820901c5 0x5cc0d5810f023e 0x88416782d10316 0x94408282f90512) (w 0x99c33781190212 0xe5449783ad0c1a 0x12e408240e3873a 0x1b84013831b12f2)))) (q (q (q (w 0x25c084c03f072a 0x20ac41e87c90036 0x14fc000810101c6 0x10dc17a40e381ee) (w 0x150c07bc6ef0866 0xf343fe826700c6 0x200429f85cf0fee 0xf0c04c41118002)) (q (w 0x1bbc07a85810e7e 0xdbc2a9855d04ce 0x2004296811111ca 0x26600080e309f6) (w 0x21143df80850fd9 0xe5449782670cde 0x2ab421982f4810b 0x2ec1e6854311d2))) (q (q (w 0x2e41a882f48223 0x15941678433086e 0x44440f810505f2 0x294042852d10da) (w 0x14fc2e783e303da 0x99c37786bf0cde 0x404c83950dc2 0x16041e18bae8133)) (q (w 0x47610d88e4822b 0x407184fb0132 0x15741a585808133 0x16b416685ed177e) (w 0xbe425085a90b5e 0x2074310884f020a 0x20f429688390f76 0x1c24377866f01c6))))) (q (q (q (q (w 0x486000809904ce 0xdbc2a9855d0229 0x99c29686ef0242 0x427d8099107a) (w 0x29446a409981c6 0x173c01987de81c7 0xcb403d40338132 0x2cec18183050112)) (q (w 0x5cc118823502be 0x1d94082843309de 0x2ec2a188e9010a 0x30455680330202) (w 0x1bbc35f80e307c6 0x28641ca86e104ce 0xce0008099072e 0x39c3fc407b8232))) (q (q (w 0x1c2433787fd0f66 0xc6c02140c184ce 0x1fb444b80dd0cd2 0x1ec1ca86e1022e) (w 0x10e00080990066 0x1ba408f81cd069d 0x5cc04e805b021e 0x8c411a8565059e)) (q (w 0xf8c17c82890516 0x3d40218251020a 0x173c019839d0182 0xeb430682670cde) (w 0x404c8395125e 0xc2c1f783028067 0x1f7418e8b3b0dee 0x20740598c5902be)))) (q (q (q (w 0x20fc41583ad0d6a 0xfc0ff88390f76 0x20f433487c90636 0x1c94415807d0ff6) (w 0x28641ca86e10066 0xce0008099072e 0xbda021c0a503d9 0x14d42198231018a)) (q (w 0x2ab459d810505f2 0x1fdc03187df0eee 0x1ecc4018801112a 0x99c35f866f0ffa) (w 0x222031c3950dc2 0x57c59d8231046a 0x2ab41e688e90cce 0x1f8c3f488970eca))) (q (q (w 0x286413386bf0fde 0xe54370852d10da 0x16c277812c80f7 0x16e2b280970862) (w 0x14b403d82510516 0x38c1f18063010a 0x1bfc370892f0b9e 0x2641cb8a19072a)) (q (w 0x18e019844f0002 0x8c41378bd5063d 0x41417c8cf3086e 0x1f7c08d84f50a6a) (w 0x1ff43d98801112a 0x1b8413387090cde 0x25c0b6407b872a 0x1fb2042c291023e))))))) (q (q (q (q (q (q (w 0x19bc42287bf013e 0x2261ca892f04ce 0x100421b8b3b0ced 0xf0c15183d906ce) (w 0x301446a409f873a 0x225c334831b013e 0x28643f787e90e7a 0x22413380f5072e)) (q (w 0x27e00083950dc2 0x27c128805b05ad 0x12c03d80890a5a 0x1bfc3708063073a) (w 0x12e0008099072a 0x152c02dc2210431 0xe8c1d381ed0b0e 0x99c377881d07c6))) (q (q (w 0x25c01f8027007e 0xa4408f831b0316 0x3943348765110a 0x1c9441f87fb107a) (w 0x1bfc50c80330096 0xe541cb860d0dc2 0xce0008099075a 0xb4401482ab024d)) (q (w 0x1fcc17c82bb059e 0x6c01f8133020a 0x343442887c519ea 0x99c3378117106e) (w 0xe5449783ad0c1a 0x200200dc3890c1e 0x18e403804b82c6 0x444414811d0035)))) (q (q (q (w 0x216413386bf0dde 0x6e031853f09f6 0x18c00d82d50981 0x210a00dc0330002) (w 0x6c03dc7fb0876 0x16ec1ba401b8066 0x26660185cb0862 0x165c2b280971721)) (q (w 0x2643f98251048e 0x217427786690636 0x1b84133870910b2 0x2e1404cc3950dfe) (w 0x403182670cde 0xcc03d801b0066 0x47a019c5f10037 0x1fcc4a384b901b2))) (q (q (w 0x8d40f685fd001a 0xb3c168810511de 0xeb430682670cde 0x21444038395125e) (w 0x340f640638f8a 0x6c03182f8801b 0x6e01982670cde 0x18e1bd85610b01)) (q (w 0x2efc205833b0609 0xb3c08284e111b2 0x214440382670e12 0x217427786690f8a) (w 0x4dc1ca86e110b2 0x6c42e84ef00c6 0x286401988591806 0x413383970dde))))) (q (q (q (q (w 0x421d804a8037 0x9bc0ce401b8036 0x10cc08282f919e6 0x20043d987fd09b2) (w 0x99c384866f0ff2 0xce68681670002 0xab408781910511 0x41417c81eb059e)) (q (w 0x99c33780e10f72 0x74a025c395125e 0x2a41818383098a 0x13642198437144a) (w 0x1dd441687b901b2 0x12e07088310096 0xcc02585f100f9 0xce00d80011a1a))) (q (q (w 0x11d411788e90fed 0x10c41c385b1052a 0x1afc0b3880709b2 0x4403880104ce) (w 0x354c3c2404b8036 0x1e0203dc3fd07e2 0xee447484310b7e 0xe1c6a9818508ea)) (q (w 0x34413386bf07fa 0x6c01980cb0096 0x32c02580d100f6 0x1362025c01b0066) (w 0xcc02588590e3a 0x75a019c01b0002 0x9bc142404b8162 0x136467982350462)))) (q (q (q (w 0x99c3848105026e 0x20043d987fd0036 0x1c142dc407b8002 0x97400f409f8c0a) (w 0x2960d08a8f0532 0x2ce0f680a98162 0x20f2032c0650209 0x1b5c3f140c18be2)) (q (w 0x432062c7e50fde 0xfc05440418082 0x191c08f83e303da 0x41402d83b28153) (w 0x16e0d08a8f048a 0x2a2068c5f11039 0x20c2054c01b0066 0x2ec3df87ed009e))) (q (q (w 0x99c37786bf0222 0x10cc21b80be809f 0x13642638137020a 0x208c40d881f0f6e) (w 0x20e4032404f809e 0x30429685f110da 0x183408f83950dc2 0x2fe3d580d1075a)) (q (w 0x1ad43ee83cd018d 0xd841a440c1875a 0x206c40f87b7046a 0x41417c81eb0182) (w 0x19bc32483ed018a 0x183408f86b504ce 0x13c29f84f9075a 0x6c00080a9017e)))))) (q (q (q (q (q (w 0x212027c03300f6 0x13c042c3ad0c1a 0x11c0f6404f8066 0x7b4099838a808f) (w 0x20dc3e4803f00b6 0x16e027803300f6 0x1f1442880651051 0xea032c8370f92)) (q (w 0x1d403b8037004a 0xe0c0b480650546 0x1e4402087730ea6 0x34c04e809b0442) (w 0x25c02d87f3020a 0x99c148803f0cde 0x21443e288370f92 0x1ec019801b009e))) (q (q (w 0xde1fe88bc804b 0xdb42a680d70011 0x3240c082cd01e2 0x193452282f909f2) (w 0x9408b83fd0bb6 0x25c133866f0036 0xcc00080a90522 0x13e4081803c8013)) (q (w 0xff42ed864d148a 0x34c04d87910ee6 0x25c00488070fe6 0x6c00080a90522) (w 0x1af2004c0250066 0xfc09940258e3a 0xbcc0674033823e 0x1f41f1800c8083)))) (q (q (q (w 0x36c35f8041009f 0x1ecc3fc826701be 0x2af2020c43b0ffa 0x1fe402786250862) (w 0x10ec08b80410fb2 0x47c01f80a48083 0xb64306809703da 0x7b2027c3ad0522)) (q (w 0x104027405180a2 0xca027c01b0012 0x1043fb83ad0c1a 0xce004804f0876) (w 0xb8411a831502f5 0xbe43fe87b30ff2 0x19bc5508105170a 0xb84007404184ce))) (q (q (w 0x1f7c08282f9065a 0x19bc55087fd0f66 0x1245c2800904ce 0x47c14882670cde) (w 0xcc1d6860d0082 0x1b543fd400f8012 0xdac1de83c30456 0x26c3af83830076)) (q (w 0x9c19187f90fbe 0x3c0858b85012e 0x104148811f007e 0x99c1d6866f0c1a) (w 0x6c00485cf0066 0x9e65081ec801f 0x1a0411882351711 0x1ff41f1855f176e))))) (q (q (q (q (w 0x2a8437788031002 0x1fe406f82670cde 0xf0c637873e8067 0x1604110823703da) (w 0x157c2968bb7179a 0x200408b80330fb2 0xce13386ef1006 0x1bdc0a6847f0005)) (q (w 0x1ad4024835b097e 0xe1d6860d023e 0x25c00181090fed 0x28640198291023e) (w 0x200c1d683970c1a 0x43d988010ff2 0x10ec00d800f0012 0x10c401640038012))) (q (q (w 0x12a007c47b157a 0xb600d80030196 0xfc01b8cf70165 0xeb4306802d023e) (w 0x10ec08b80030036 0x20c1a3402d8012 0x12ec07c824703b2 0x25c3ef87b30b9e)) (q (w 0x1b4c27a40338fee 0x16c417c831b0cde 0xcc24b809310e6 0x13b427c817d02a6) (w 0x176c0eb8387148e 0x242e7800107fa 0xb400d8003089e 0x1df2019c2910196)))) (q (q (q (w 0xdb425a86cd093e 0x10c4222803d0ff6 0x25c04d864d0ebe 0x42ed84f90066) (w 0x1f7c00180090036 0x6004843b005a 0xd9a001c05f0265 0x26133854301ee)) (q (w 0x6e184838105e9 0xbf2000c0050001 0xf343fb402d846a 0xde21d885c8067) (w 0x11c201dc38f03d9 0x3c42c403d87da 0x1aa402640419062 0xbcc30a831911d2))) (q (q (w 0xa42a44049856e 0x14bc41680490056 0x1bbc35f855f001e 0x47c1cb8a1904ce) (w 0xd9a007c3ad0c1a 0x24200dc3d30036 0x2fec1474049886e 0x12e1ca892f03b2)) (q (w 0x6e13386ef0035 0xdbc00980610375 0x1845fa86c08027 0xd9c0458730809b) (w 0x340c3bb404f89a6 0x1962e4872c80b7 0xc5c18084030771 0x27542c984f10d9e))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc3d18aad13a6 0x24a43d68059072a 0x1244404059875a 0x13bc296847908ee) (w 0x1b84411881f1036 0x1a3c2fb4075872a 0x18cc1d840779046 0x1a7c3cf812f040a)) (q (w 0x1e7a03dc7a3075a 0x24494847b004a 0x1e9c3d183ad06ce 0x150a039c53f00e6) (w 0x1c2c1f5407d8e3a 0x20e1b78061147e 0x1e9a045ca3f03d9 0x10c43d1800916ae))) (q (q (w 0x14fc2e4879d0a86 0x11cc37240918b9e 0xe5437f859707da 0x251c0f485c68127) (w 0x8a04dc2510b56 0x25c09640238676 0x197c4bf82511892 0xe5437f86e10712)) (q (w 0x2a60ed81ec814b 0x7b202fc05f03d9 0x6640f640b3834a 0x30610f81ec817f) (w 0x7b2063c1a303d9 0x1840f6405580aa 0x32611d81ec80c3 0x7b2067c23903d9)))) (q (q (q (w 0x28540f640d194ba 0x35e0ac81ec81a7 0x7b206cc19b03d9 0x276c0f640db93b2) (w 0x37e4c881ec81bb 0x7b2070c87103d9 0x320c0f640e392be 0x39e61c81ec81cb)) (q (w 0x2392078cd2f03d9 0x15c0f640f78406 0x3e629881ec80af 0x7b2080c8e303d9) (w 0x22640f641039746 0x42e17181ec8213 0x7b2086c6b103d9 0x6d40f6410f8c32))) (q (q (w 0x41e08381ec822b 0x7b200fc01f03d9 0x4c0f6411795c2 0x13e02781ec8027) (w 0x7b2025c04b03d9 0xc0f6404d809a 0x20e04181ec8007 0xc04118826f02f5)) (q (w 0xb42e382f90036 0x14219843705fa 0x99c26c866f0e12 0x173c29687a30f26) (w 0x14fc00087a10f4e 0x2600280088037 0x1eb416a8005026d 0x6e00087990036))))) (q (q (q (q (w 0x4c0368017021d 0x3dc041808b01a2 0x4e27d8a9706de 0x62c0c980610ba1) (w 0x22432f82210512 0x9441438389020a 0x173c002801b01d2 0xda2009c01b0026)) (q (w 0x197c4a381050316 0x243fb406d8712 0x1ff43fd88010066 0xf8c0a3806c8013) (w 0x6c29f8009000a 0x1cfa004c0130b9e 0x340c1f18013832a 0x99c26c800501ea))) (q (q (w 0x27a019c8010ff6 0x1c2411a8231059e 0x20e1338105026e 0x22e3dd8839110a) (w 0x2b421681470b79 0x27e08285650862 0x6a056c2d303e5 0x22c3fd401b813e)) (q (w 0x142e780090036 0x262f9800507c6 0x17c400dc43b0f59 0x43cc80090117) (w 0x17c4004409f800a 0x3a6089873e81a3 0x1d4c041805500d9 0x2e143e288511806)))) (q (q (q (w 0x414110823701d2 0x99c33780d10012 0x2600283e3013e 0x15628385010b25) (w 0x1aa036c15d01b5 0x15943d0409f82c2 0xbec21880d701a3 0x4a06bc00900ba)) (q (w 0x1e643fd805b1082 0x244112405b80ba 0x1e843ce80d100b2 0x2402e85110a7e) (w 0x1c342e8405984a2 0x190c059814701f2 0x2406b805b00b2 0x16e045879880b3))) (q (q (w 0x3a202ec00900ba 0x22e0828221046e 0x1ae0358161022d 0x16402e80918be2) (w 0x141f14059800a 0x141f1805880bb 0x164055800880b3 0x10c429680a48013)) (q (w 0x43d3879901a2 0xcc02cc0050012 0x3ac05684d68067 0x25c07180a58196) (w 0x197c244818b051e 0x18412880090712 0x38c04b8c488157 0x4240e286e90196)))))) (q (q (q (q (q (w 0x241c4865f0156 0x209408888548157 0x99c37786bf107e 0xfb4052846c815b) (w 0x9441ca86ff0b2e 0x12840278620814b 0x22427780a508ea 0x99c3378287015a)) (q (w 0x16401980ab0b9e 0xb3c0bf40a58012 0x4dc0b980810462 0x197c4a38c49020a) (w 0x1bfc12880550712 0x99c337802d072a 0x165c03a80d782be 0x286412883950dfe))) (q (q (w 0xa1c04484ef072e 0x35c40e404f809e 0x2242778597009e 0xe5437f8287015a) (w 0x29412883971432 0x16400485cf0156 0x3ac003404f8066 0xd5401e40078196)) (q (w 0x26c044403d8b2e 0x99c38482870132 0xe5437f83890cbe 0x1d6019804f0012) (w 0x1c940ef803d0915 0x1c03a86531086 0xe5c50c83950dfe 0xcc12880590012)))) (q (q (q (w 0x540714007809e 0x7140ff86e90196 0x16400480610212 0x139a00ac0070066) (w 0x1c00a803700ea 0xe5c50c8033009e 0x17c4003c0050012 0x4dc16e8c28802b)) (q (w 0x201c1758a8d005e 0x2254401802d002a 0x99c33787fd1002 0xbe00483971432) (w 0x274a019c2870111 0x1bfc27785930002 0xdc0198251072a 0xce0178009002a))) (q (q (w 0xe5c50c80d700ed 0xe5437f84ef0b2e 0x27c026403d84a2 0x1c00480150066) (w 0xa1c01e8088800f 0x2400a8007006e 0x141f18005005e 0x1c27e8086800f)) (q (w 0x1e00283e30012 0x1e6407a80131a05 0x99c3fd80010236 0x404587988027) (w 0x4e00283e30026 0x1e8c00ac52d0105 0x52017c7a70f26 0x8dc3a687490e72))))) (q (q (q (q (w 0x34fc26c4015820a 0x540ca87350f16 0xbc133866f0d16 0x1c00985cf0002) (w 0x1ea00ac00507c6 0x1e742e480b900fa 0xc3c21982cf020a 0x4dc3c987a30092)) (q (w 0x243d087a901a2 0x5428880010026 0xd043994007800e 0x2603687350e8e) (w 0x414345823703e6 0x5600982670cde 0x1e00283e3000e 0x8dc43980090f59))) (q (q (w 0x19bc0828137170a 0x4003801304ce 0x17c4003c00507c6 0x6c03580068013) (w 0xf8c00980090002 0x10c3cb4007800a 0x1e5a004c001000e 0x4e00080070006)) (q (w 0x2304013810b01cd 0x1c0098031015e 0x1ca009c00507c6 0x43ce87a1079a) (w 0x1e5a00dc0090026 0x6a003c0070002 0xf8c004401b87c6 0xc6c51e879e8013)))) (q (q (q (w 0x89415985bb0c9a 0x150c34f84310872 0x1e843d483cd075a 0x6c00480070f3a) (w 0xf8c00a80010026 0x1c000805a800f 0x141f180070122 0x1c2003c2a90003)) (q (w 0x2600082670cde 0x2a413a841700e1 0x17cc00082670cde 0x19b40fa85ec8027) (w 0x188c2508d53094e 0x5600080ed05de 0x17c0a7878d118d 0xe9c06683448037))) (q (q (w 0x1e4474402791d2 0x208c08282f9155a 0x354c2a78ba8805f 0xbbc38386230942) (w 0x11ba018c00101da 0x24c1aa82450ae6 0xba019c0010dca 0x3564019850109de)) (q (w 0x1afc337837307da 0xce1ca86ff04ce 0xde00083070f39 0x10c4333813d0e2d) (w 0x62c01b8543079a 0xebc465852d0eca 0x1efc422802e806f 0x19bc01982c3006e))))))) (q (q (q (q (q (q (w 0x7cc0e282670d7e 0x8a017c0010062 0x145c2d785ad05be 0xb417c84d900c6) (w 0x1eec4428725109e 0x7cc017883d1072 0x19bc00d80ad0062 0x232c13387090dde)) (q (w 0x4c2e783af1422 0x105c00a80308037 0x1ba00ac0130036 0x1ba00dc2670cde) (w 0x19bc00a8275082e 0xea200ac00104ce 0x99c384885d1826 0x1eb43e280268047))) (q (q (w 0x177437286690a0a 0x1afc277875705d6 0x232c1c4862904ce 0x9e02483af1422) (w 0x9c42c83cb1045 0x5600a85f2804f 0x1eb2017c7010001 0x13bc42c403185d6)) (q (w 0xde12d80008067 0x201ec25f0001 0x3b400040438152 0x13e1618000809b) (w 0x202cc2c90001 0xbbc000405b858e 0x18e130800080c3 0x2033c0670001)))) (q (q (q (w 0xbb4000406b857a 0x1be160800080db 0x2038c007039d 0x384000407381be) (w 0x1a6034800080eb 0x203cc1c70001 0x1c172407b85fe 0x15e02b800080fb)) (q (w 0x2041c2650001 0x43400040898dd6 0x24608a80008117 0x204cc2270001) (w 0x1c0a1409b832e 0x61838000800f 0x165a04fc0d30281 0x27403f8081112e))) (q (q (w 0x1a6034809e80ff 0x1622040c02900e1 0x40a04fc151009e 0xe42f140a58192) (w 0x5400984f90a26 0x4c27c83368073 0x208a01cc039002a 0x9442740a991b2)) (q (w 0x99c35f87090152 0x4c27c85eb0b52 0x560028039002a 0xa7c2778887011d) (w 0xa6412280790b2e 0xdcc05e80b107da 0xe5437f88c100ce 0xe602780bc804b))))) (q (q (q (q (w 0x2f41f683ab0159 0xe5437f8373004a 0x9627c809f0072 0x2f4122804f0125) (w 0x27c41f81c50e4a 0x4c27c8003004a 0x30c02c4013802a 0xe608f84dc804b)) (q (w 0xe24314803f00a2 0x9406580518182 0x1400a80131182 0x16ac69e88588027) (w 0x5c15f8bac802b 0x4c2ea85d100cf 0x27e11082fc811f 0x141c48679011e))) (q (q (w 0x1d9414487ec811f 0x1fb417587f28153 0xbdc6ae88588157 0x151c21983850abe) (w 0x1dc2a188e90092 0x284413386bf00aa 0x1561ca86ff075e 0x157c2b1802d00f9)) (q (w 0xbe402a826b02ee 0x14141c48679004e 0x21da013c023016e 0x1de021805580be) (w 0x229c03080a500ad 0x4c03b407d882e 0x1b405f814080ef 0x1dc04c805901ce)))) (q (q (q (w 0x1d0c01a810680db 0x1ce439e87450e92 0x1afc1c480a509ba 0x15c07a80bf04ce) (w 0x4c13380490186 0xd6002806d011e 0x1bdc016826f136d 0x18a433c8137016a)) (q (w 0x213c03e802d8712 0x1b9413385630e12 0x20fc4158c590d02 0x10c01a87a1103a) (w 0x1b40478013038a 0x18420b8136806b 0x17cc01a8059059a 0x18605d881e806b))) (q (q (w 0x3f43f286d50fe5 0xa4404b804680db 0x894053804680ef 0xd4065807701a2) (w 0x11d42f64047800a 0x15f42e383670b52 0x157413387090af6 0x2b405b8077820a)) (q (w 0x10c03780270b9e 0x11c0098035038a 0xfc03380c0804f 0x19e1c48629023e) (w 0xc0a00dc0270035 0x10cc196834f06b2 0x5e42a485650056 0xebc5088077013a)))))) (q (q (q (q (q (w 0x9e13380f50092 0x27401382310101 0x131c6ab4027820a 0x3bc3f280c50866) (w 0x18a4148811f004e 0x1841d686b50712 0x9e02482670dde 0x172403b852d0b01)) (q (w 0x2b406180270f4e 0x11c13386ef0b9e 0xd406580090036 0x9cc092401b8026) (w 0x21b400788371052 0x232c1d686b50a5a 0x3e148809d075e 0x10400780531065))) (q (q (w 0x2400d806500da 0x11c01a80cb0026 0x32c042400f800a 0x1400780350f42) (w 0x8c401680068037 0x284417e80b5109e 0x1bdc33c86290e12 0x31641c48267075e)) (q (w 0x1e40e882b107e 0x146401f818b00e9 0xebc31488cb023e 0x1c03984ed0712) (w 0x14442883d0196 0xd400787a10036 0xfc43b40078026 0x4e0ab8758801f)))) (q (q (q (w 0x23c00dc0630179 0x11b2003c09b000e 0xcc41df80a1031e 0xca013c00700be) (w 0x16c122809313aa 0x19bc01182f9059a 0x17c41ca86ff04ce 0x714021837307da)) (q (w 0x9e0038027005e 0x352015c5f1066d 0x1a2016c00707fa 0x9c01640338132) (w 0x13ec2f8808a804f 0x1062f88006806b 0xc63d380310f51 0x20c441b82eb1065))) (q (q (w 0x9c01a8054808f 0x35744554049800e 0x4c0238023016e 0xd41d78a11038a) (w 0x1e746ae879e806b 0xd2029c7a70f52 0x1c01380410092 0x1ec3ad4035804a)) (q (w 0x10c01380548093 0x1f9402487f280ab 0x1ac141845e8093 0x12c00880a280c3) (w 0x12400388c701ca 0x18402b805b048a 0xddc0e2873707f2 0x10c27c804100aa))))) (q (q (q (q (w 0x1a0201ac027006a 0x1eb43ce879f1426 0x27c01a40498f52 0x99c33780550092) (w 0x10c0e280270082 0x1fcc38f87e2804f 0x1f9402287ef0ef6 0x9e0138024806b)) (q (w 0x10aa024c0ab0fdd 0xed422283310142 0xc4025c291012e 0x1c02f85f10092) (w 0x10c0e280270196 0x32c007811e80ab 0xc402183ad0c1a 0x71401380550082))) (q (q (w 0xbac3a6400f8086 0x25202ac2230e9e 0x111402a801d02de 0xa445848097076a) (w 0xc41d6860d023e 0x762f880490026 0x7140658007009a 0xc6021800f004e)) (q (w 0x8c10980010151 0x197c2f880470026 0xeb435a88cb0712 0xebc50880530196) (w 0x10c027800f0062 0x60138007038a 0x13ec06e8041187d 0x1fb43b287ee801f)))) (q (q (q (w 0xfc060804b0316 0x232c1d6860d023e 0x14b43944013875e 0x99c37780130f4e) (w 0x32c00380dd0442 0x1040138001001e 0x8e3c787ee8027 0x3fc07d844d0119)) (q (w 0x185c0f281e70046 0x5d4014830b00e2 0x2d240418269003a 0x1c08f829100fe) (w 0x99c30d866f0196 0xe5437f83ad0c1a 0x7cc000800f0026 0x22bc013804d0082))) (q (q (w 0x3e13387090082 0x21dc01f80210071 0x19a009c3ad0c1a 0x3c00080270196) (w 0x99c3848041115e 0x401580068003 0x4c007c00909f2 0x4e00480270196)) (q (w 0x2c2f8827d0451 0xed42228bd302d6 0x532005c291012e 0x2c3ce879f025e) (w 0x109407983ed008a 0x13c06583ad0d6a 0x3c27c8001000e 0x2e0098009004e)))))))) (q (q (q (q (w 0xed45e980170181 0x25c01f85f1006a 0x18340038291023e 0x9c06583ad0d6a) (w 0x24009800f0016 0x147c2d488628017 0x1e7c097814d07da 0x13e4000800b0f3a)) (q (w 0x99c38483ad0d6a 0x2401380cb001e 0x604d80050026 0x26000800d000d) (w 0x19d2001c0030001 0xfb41228597002a 0x1c2f88373017a 0x401683950dfe))) (q (q (w 0x402001c0090006 0x2f40588037003e 0xc00088c10baa 0x22420980608007) (w 0x13e4000800300c6 0x92001c0410012 0x33c03c4007800a 0xc00340098192)) (q (w 0x13c05e80008007 0x230402840078006 0x400180070196 0x21c000c09b000a) (w 0x30c02d400389fa 0x10c0014007800a 0xcd41ed88c68007 0x1ac00180570372)))) (q (q (q (w 0xbc001c0070002 0x1640fb80dc8017 0x441ed400f8006 0x3c0a0803301b2) (w 0x40058007007a 0xec08240038006 0xfc00c400789ba 0xa443068097023e)) (q (w 0xcd40e08007075a 0xc06580b301f2 0x17ba001c0050002 0x31c07881bf033e) (w 0x149c2958b30800b 0x3400888a70e62 0x244110800901ce 0x13f402180750bae))) (q (w 0x40018005018e 0x17404d80030036 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h95 h96 h107 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2460996 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4059,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1121 82),Z2117,Z3325⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),Z2339,Z3635⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3949⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4107,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1182,(R u107 Z2205 107),Z3462⟩,⟨Z544,(R (R Z1442 u96 96) u124 124),Z2365,Z3688⟩,⟨(R Z749 u31 31),(R (R Z1770 u3 3) u43 43),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u67 Z960 67),Z1962,(R (R Z2960 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨Z302,Z4138,Z302,Z302⟩,(R (R Z1233 u96 96) u120 120),(R u107 Z2253 107),Z3519⟩,⟨Z613,Z1481,(R u63 Z2392 63),Z3759⟩,⟨Z784,(R u34 Z1813 34),Z2706,Z3904⟩,⟨(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),(R Z3017 u124 124),Z4007⟩⟩,⟨⟨Z346,Z1274,(R Z2302 u61 61),Z3589⟩,⟨Z634,(R u32 Z1515 32),(R u128 Z2477 128),Z3803⟩,⟨Z807,Z1872,(R u56 Z2756 56),Z3926⟩,⟨(R (R Z1074 u69 69) u81 81),Z2042,(R u128 Z3214 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4079,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1135,(R u34 Z2128 34),Z3333⟩,⟨Z469,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2344,Z3644⟩,⟨Z707,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1936 98),Z2912,Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u56 Z1189 56),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3467⟩,⟨(R u107 Z548 107),Z1447,Z2370,Z3704⟩,⟨Z761,(R u107 Z1780 107),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z970,Z1973,Z2965,Z3976⟩⟩,⟨⟨⟨Z315,Z4143,Z315,Z315⟩,Z1239,Z2262,Z3538⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R Z2404 u43 43),Z3763⟩,⟨Z788,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨Z1037,Z2016,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4018⟩⟩,⟨⟨Z389,Z1288,Z2320,Z3596⟩,⟨Z647,Z1533,(R u128 Z2481 128),Z3809⟩,⟨Z814,Z1880,(R u56 Z2768 56),Z3932⟩,⟨(R u18 Z1083 18),Z2055,(R u128 Z3219 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4088,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3341⟩,⟨Z498,Z1381,Z2356,Z3663⟩,⟨Z721,(R u98 Z1737 98),Z2594,Z3862⟩,⟨Z926,(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨Z249,Z4127,Z249,Z249⟩,(R u56 (R u32 Z1197 32) 56),Z2223,Z3493⟩,⟨(R u107 (R u67 Z558 67) 107),Z1464,Z2376,Z3735⟩,⟨(R (R Z775 u95 95) u111 111),(R u107 (R u67 Z1790 67) 107),(R u56 Z2654 56),Z3886⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),Z2971,Z3983⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4151,(R u67 Z332 67),(R u67 Z332 67)⟩,Z1248,Z2278,Z3543⟩,⟨Z621,(R u32 Z1502 32),Z2453,Z3774⟩,⟨Z792,(R u98 Z1841 98),Z2745,Z3915⟩,⟨Z1046,(R u56 Z2021 56),Z3194,Z4025⟩⟩,⟨⟨Z401,(R Z1311 u28 28),(R Z2327 u125 125),Z3615⟩,⟨(R (R Z665 u69 69) u73 73),Z1546,Z2511,Z3828⟩,⟨(R Z829 u96 96),(R (R Z1900 u69 69) u97 97),Z2789,Z3937⟩,⟨(R u82 Z1107 82),Z2083,(R u128 (R u127 Z3293 127) 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4101,(R u67 Z139 67),(R u67 Z139 67)⟩,(R Z1178 u119 119),(R u98 Z2157 98),Z3445⟩,⟨Z515,(R (R Z1392 u95 95) u123 123),Z2361,Z3682⟩,⟨Z729,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R u67 Z949 67),(R u98 Z1950 98),Z2946,Z3965⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4133,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1211,(R u60 Z2242 60),Z3500⟩,⟨Z606,(R Z1472 u61 61),Z2380,Z3745⟩,⟨Z779,(R u34 Z1800 34),(R u60 (R u56 Z2665 56) 60),Z3898⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z2990,Z3997⟩⟩,⟨⟨⟨Z336,Z4157,Z336,Z336⟩,Z1260,Z2294,Z3574⟩,⟨Z630,Z1510,(R Z2460 u64 64),Z3789⟩,⟨(R u32 Z796 32),Z1855,(R Z2751 u125 125),Z3920⟩,⟨Z1058,(R u56 Z2030 56),(R (R Z3198 u61 61) u64 64),Z4029⟩⟩,⟨⟨Z405,(R u82 Z1323 82),Z2331,Z3619⟩,⟨Z671,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2537 u81 81) u97 97),Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R Z2805 u120 120),Z3943⟩,⟨(R u82 Z1114 82),(R u107 Z2093 107),Z3319,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4060,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1129,(R u34 Z2119 34),Z3327⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2341,Z3639⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3951⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4108,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u32 Z1184 32),(R u107 Z2211 107),Z3463⟩,⟨(R u107 Z545 107),(R (R Z1443 u96 96) u124 124),Z2367,Z3697⟩,⟨Z751,(R u107 Z1777 107),(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨Z961,Z1965,(R (R Z2961 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z308,Z4140,Z308,Z308⟩,(R (R Z1234 u96 96) u120 120),(R u107 Z2254 107),Z3521⟩,⟨Z614,Z1490,(R u63 Z2396 63),Z3760⟩,⟨(R u32 Z785 32),(R u98 Z1826 98),Z2707,Z3906⟩,⟨Z1021,Z2011,(R u60 Z3085 60),Z4011⟩⟩,⟨⟨Z353,(R (R Z1282 u73 73) u81 81),Z2307,Z3591⟩,⟨Z637,(R u32 Z1516 32),(R u128 Z2478 128),Z3805⟩,⟨Z808,Z1874,(R u56 Z2757 56),Z3928⟩,⟨(R u18 Z1077 18),Z2044,(R u128 Z3215 128),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4083,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3335⟩,⟨Z471,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2345,Z3649⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨Z917,(R u98 Z1937 98),Z2921,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4124,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1190 32),(R (R u107 Z2220 107) u123 123),Z3488⟩,⟨(R u67 Z555 67),Z1452,Z2371,Z3706⟩,⟨(R Z772 u111 111),(R u107 (R u67 Z1781 67) 107),Z2647,Z3883⟩,⟨(R u18 Z971 18),Z1976,(R u60 Z2966 60),Z3978⟩⟩,⟨⟨⟨Z320,Z4144,Z320,Z320⟩,Z1241,Z2267,Z3539⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2435,Z3764⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨Z1038,(R u56 Z2017 56),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4020⟩⟩,⟨⟨Z392,(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3602⟩,⟨Z648,Z1534,(R Z2483 u111 111),Z3813⟩,⟨Z816,Z1881,Z2778,Z3933⟩,⟨(R u18 Z1087 18),(R Z2063 u120 120),Z3222,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4091,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1156,(R u98 Z2151 98),Z3384⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1389 u95 95) u123 123),Z2357,Z3665⟩,⟨Z722,(R u98 Z1739 98),Z2597,Z3863⟩,⟨Z935,(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,(R u32 Z1199 32),(R u60 Z2235 60),Z3495⟩,⟨Z572,(R (R Z1469 u31 31) u61 61),Z2377,Z3738⟩,⟨(R (R Z776 u95 95) u111 111),(R u67 Z1791 67),(R u60 Z2655 60),Z3895⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),(R u60 Z2977 60),Z3985⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4152,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1251,Z2281,Z3559⟩,⟨Z622,(R u32 Z1503 32),(R Z2456 u64 64),Z3784⟩,⟨(R u32 Z793 32),Z1850,(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨Z1048,(R u56 Z2025 56),Z3195,Z4026⟩⟩,⟨⟨Z402,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1548 u96 96),Z2512,Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1901 u69 69) u97 97),(R Z2800 u120 120),Z3939⟩,⟨(R u82 Z1108 82),(R Z2086 u43 43),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4049⟩⟩⟩,⟨⟨⟨⟨Z158,Z4104,Z158,Z158⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3451⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),Z2362,Z3683⟩,⟨Z735,Z1746,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z950,Z1955,Z2948,Z3967⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4134,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1214,(R u60 Z2243 60),Z3505⟩,⟨Z607,(R (R Z1473 u31 31) u61 61),Z2381,Z3752⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),Z2683,Z3900⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z2997,Z3999⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4159,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1262,(R Z2297 u61 61),Z3575⟩,⟨Z631,(R u32 Z1512 32),(R Z2461 u64 64),Z3791⟩,⟨(R u32 Z797 32),Z1866,(R (R Z2752 u119 119) u125 125),Z3922⟩,⟨Z1064,(R u56 Z2031 56),(R (R Z3199 u61 61) u64 64),Z4031⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1325 82),Z2332,Z3620⟩,⟨Z692,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2538 u81 81) u97 97),Z3833⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R u56 Z2872 56),Z3944⟩,⟨(R u82 Z1115 82),Z2096,Z3321,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4062,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1130,(R u34 Z2122 34),Z3328⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),Z2342,Z3641⟩,⟨Z704,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3952⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,(R u56 Z1186 56),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3464⟩,⟨(R u67 Z546 67),(R (R Z1445 u96 96) u124 124),Z2368,Z3699⟩,⟨Z752,Z1778,(R Z2644 u123 123),Z3880⟩,⟨(R u67 Z962 67),Z1969,(R Z2962 u123 123),Z3974⟩⟩,⟨⟨⟨Z309,Z4141,Z309,Z309⟩,Z1235,(R u107 Z2256 107),Z3524⟩,⟨Z615,(R (R Z1495 u95 95) u125 125),(R u63 Z2398 63),Z3761⟩,⟨Z786,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨Z1023,Z2013,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4015⟩⟩,⟨⟨Z362,(R (R Z1285 u73 73) u81 81),Z2309,Z3594⟩,⟨Z638,Z1525,Z2479,Z3806⟩,⟨Z810,Z1875,Z2761,Z3930⟩,⟨(R u18 Z1081 18),Z2046,(R u128 Z3216 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4085,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3337⟩,⟨(R Z483 u2 2),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2348,Z3651⟩,⟨Z719,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨Z922,(R u98 Z1938 98),Z2922,Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4125,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3489⟩,⟨(R u107 (R u67 Z556 67) 107),Z1453,Z2374,Z3725⟩,⟨(R (R Z773 u95 95) u111 111),(R u67 Z1782 67),(R u60 (R u56 Z2652 56) 60),Z3884⟩,⟨(R u18 Z983 18),(R Z1979 u55 55),(R u60 Z2968 60),Z3980⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4147,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1242,(R Z2275 u124 124),Z3540⟩,⟨Z619,Z1500,Z2446,Z3765⟩,⟨Z790,(R u98 Z1839 98),Z2732,Z3912⟩,⟨Z1043,(R u56 Z2019 56),(R (R u60 (R Z3097 u28 28) 60) u64 64),Z4022⟩⟩,⟨⟨Z399,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨Z654,Z1535,Z2488,Z3823⟩,⟨Z818,Z1886,Z2787,Z3934⟩,⟨(R u18 Z1089 18),Z2064,(R Z3228 u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4093,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1176 u95 95),(R u98 Z2152 98),Z3385⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1390 u95 95) u123 123),Z2358,Z3668⟩,⟨Z723,(R u98 Z1740 98),Z2598,Z3864⟩,⟨(R Z938 u3 3),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R u56 (R u32 Z1200 32) 56),(R u60 Z2239 60),Z3496⟩,⟨Z594,(R (R Z1470 u31 31) u61 61),Z2378,Z3739⟩,⟨Z777,(R u107 (R u67 Z1792 67) 107),(R u60 Z2656 60),Z3896⟩,⟨(R u82 Z1000 82),Z1985,(R u60 Z2978 60),Z3989⟩⟩,⟨⟨⟨Z334,Z4153,Z334,Z334⟩,Z1254,Z2283,Z3564⟩,⟨Z625,(R u32 Z1504 32),(R Z2458 u64 64),Z3786⟩,⟨(R u32 Z794 32),Z1852,(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨Z1051,(R u56 Z2027 56),Z3196,Z4027⟩⟩,⟨⟨Z403,(R u82 Z1319 82),Z2329,Z3617⟩,⟨(R (R Z669 u69 69) u73 73),(R u32 Z1620 32),Z2513,Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1903 u69 69) u97 97),(R Z2801 u120 120),Z3940⟩,⟨(R u82 Z1109 82),(R Z2088 u43 43),Z3317,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4105,(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2198 107),Z3458⟩,⟨Z524,Z1423,Z2363,Z3684⟩,⟨(R Z747 u31 31),Z1752,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u67 Z951 67),Z1958,Z2958,Z3969⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4135,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1230 u96 96) u120 120),(R Z2245 u43 43),Z3510⟩,⟨Z609,Z1478,(R u63 Z2385 63),Z3756⟩,⟨Z782,(R u34 Z1802 34),(R (R Z2699 u120 120) u124 124),Z3901⟩,⟨(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),Z2998,Z4002⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4161,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1265,(R Z2299 u61 61),Z3577⟩,⟨Z632,(R u32 Z1513 32),(R u128 Z2473 128),Z3792⟩,⟨Z804,Z1867,Z2753,Z3923⟩,⟨(R (R Z1070 u69 69) u81 81),Z2039,(R (R Z3200 u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1328 82),Z2333,Z3632⟩,⟨Z694,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2539 u81 81) u97 97),Z3835⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R u56 Z2875 56),Z3945⟩,⟨(R u82 Z1119 82),(R u107 Z2102 107),Z3323,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4064,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1132,(R u34 Z2125 34),Z3331⟩,⟨(R u1 Z426 1),Z1341,Z2343,Z3642⟩,⟨Z706,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1187 32),(R (R u107 Z2218 107) u111 111),Z3465⟩,⟨(R u107 (R u67 Z547 67) 107),(R (R Z1446 u96 96) u124 124),Z2369,Z3703⟩,⟨Z755,(R u67 Z1779 67),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨(R u67 Z963 67),Z1971,(R (R Z2964 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z310,Z4142,Z310,Z310⟩,Z1236,(R u107 Z2258 107),Z3536⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3762⟩,⟨(R u32 Z787 32),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨Z1025,(R u56 Z2014 56),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4017⟩⟩,⟨⟨Z383,(R (R Z1286 u73 73) u81 81),Z2311,Z3595⟩,⟨Z643,Z1532,(R u128 Z2480 128),Z3808⟩,⟨Z812,Z1877,(R u56 Z2767 56),Z3931⟩,⟨(R u18 Z1082 18),Z2052,(R u128 Z3217 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4087,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3339⟩,⟨Z497,(R (R Z1367 u31 31) u59 59),Z2354,Z3661⟩,⟨Z720,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨Z924,(R u98 Z1942 98),Z2932,Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4126,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u56 Z1192 56),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3491⟩,⟨(R u107 Z557 107),Z1455,Z2375,Z3733⟩,⟨(R (R Z774 u95 95) u111 111),(R u107 Z1789 107),(R u56 Z2653 56),Z3885⟩,⟨(R Z995 u28 28),(R Z1982 u55 55),(R u60 Z2969 60),Z3981⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4148,(R u67 Z331 67),(R u67 Z331 67)⟩,Z1247,Z2276,Z3542⟩,⟨Z620,(R u32 Z1501 32),Z2448,Z3773⟩,⟨(R u32 Z791 32),(R u98 Z1840 98),Z2736,Z3913⟩,⟨Z1044,Z2020,Z3177,Z4024⟩⟩,⟨⟨Z400,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z660,Z1536,Z2499,Z3826⟩,⟨Z821,Z1892,Z2788,Z3935⟩,⟨(R u82 Z1103 82),Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4097,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3412⟩,⟨Z512,(R Z1391 u123 123),Z2359,Z3680⟩,⟨Z724,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R Z940 u3 3),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨Z288,Z4132,Z288,Z288⟩,(R u56 (R u32 Z1202 32) 56),(R u60 Z2240 60),Z3498⟩,⟨Z601,(R (R Z1471 u31 31) u61 61),Z2379,Z3741⟩,⟨Z778,Z1799,(R u60 (R u56 Z2664 56) 60),Z3897⟩,⟨(R u82 Z1007 82),Z1988,(R u60 Z2981 60),Z3993⟩⟩,⟨⟨⟨Z335,Z4155,Z335,Z335⟩,Z1256,Z2285,Z3572⟩,⟨Z628,Z1507,(R Z2459 u64 64),Z3787⟩,⟨Z795,Z1854,(R (R Z2750 u119 119) u125 125),Z3919⟩,⟨Z1053,(R u56 Z2028 56),Z3197,Z4028⟩⟩,⟨⟨Z404,(R u82 Z1322 82),Z2330,Z3618⟩,⟨(R (R Z670 u69 69) u73 73),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2525,Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1904 u69 69) u97 97),(R Z2802 u120 120),Z3941⟩,⟨(R u82 Z1113 82),(R u107 Z2091 107),Z3318,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4106,(R u67 Z173 67),(R u67 Z173 67)⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2200 107),Z3460⟩,⟨(R u67 Z543 67),Z1428,Z2364,Z3686⟩,⟨(R Z748 u31 31),(R (R Z1768 u3 3) u43 43),Z2636,Z3875⟩,⟨Z952,Z1959,(R (R Z2959 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,(R (R Z1232 u96 96) u120 120),(R u107 Z2250 107),Z3517⟩,⟨Z612,Z1479,(R u63 Z2390 63),Z3758⟩,⟨(R u32 Z783 32),(R u34 Z1810 34),Z2700,Z3902⟩,⟨(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),(R Z3015 u124 124),Z4005⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4166,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1268,(R Z2300 u61 61),Z3579⟩,⟨Z633,(R u32 Z1514 32),(R u128 Z2475 128),Z3801⟩,⟨Z805,Z1868,(R u56 Z2755 56),Z3924⟩,⟨(R (R Z1072 u69 69) u81 81),Z2041,(R (R Z3201 u61 61) u64 64),Z4034⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1329 82),Z2335,Z3633⟩,⟨Z695,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2541,Z3837⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R u56 Z2878 56),Z3947⟩,⟨(R u82 Z1120 82),(R (R Z2115 u73 73) u97 97),Z3324,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
