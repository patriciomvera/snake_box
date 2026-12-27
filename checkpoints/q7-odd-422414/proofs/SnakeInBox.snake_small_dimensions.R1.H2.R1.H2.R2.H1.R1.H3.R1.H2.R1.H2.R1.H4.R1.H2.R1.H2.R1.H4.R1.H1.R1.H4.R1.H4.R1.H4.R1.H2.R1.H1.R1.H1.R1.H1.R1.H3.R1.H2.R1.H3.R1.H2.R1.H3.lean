import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 737338) (lf 90119) (lf 90119)) (lf 3288703019) (lf 63228026216531) (lf 3522841)) (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3293523)) (node (lf 12282175639) (lf 33539064422427) (lf 1908965) (lf 3416479)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 16175169712) (lf 136349911810076))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (lf 8707709976289488486540) (lf 7852499029) (lf 3309867)) (node (node (lf 1140973581) (lf 933994) (lf 1140973581) (lf 1140973581)) (lf 12685058227) (lf 9150593986187708924056) (lf 3277149)) (node (lf 10330573011789929414664) (lf 103915929829532) (lf 66528037642343) (lf 13087408144)) (node (lf 56628540203047) (lf 58829979623499) (lf 16712114357) (lf 1335386))) (node (node (node (lf 40133852274697) (lf 13825163342) (lf 40133852274697) (lf 40133852274697)) (lf 3288719405) (lf 48934106488855) (lf 3506487)) (node (lf 14161191059) (lf 101717107859607) (lf 53332555702301) (lf 3309929)) (node (lf 10537361547) (lf 630857) (lf 136905372803273) (lf 100065759117336)) (node (lf 8486322024707295297670) (lf 15906480331) (lf 136904768684216) (lf 11677417518))) (node (node (node (lf 11476885643) (lf 14362230870) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 53332287348821) (lf 3547567)) (node (lf 954862087250813074) (lf 8120639529) (lf 6510321753) (lf 3539313)) (node (lf 1843353) (lf 56630687948871) (lf 13429734148748914294828) (lf 10940022812)) (node (lf 15637881001) (lf 5302198289) (lf 3162371) (lf 13087719478)))) (node (node (node (node (lf 9518817198302440800262) (lf 15435874362) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 118211795902611) (lf 3490077)) (node (node (lf 9731956871) (lf 1876074) (lf 9731956871) (lf 9731956871)) (lf 100067571941522) (lf 136903762043081) (lf 3424599)) (node (lf 12282159251) (lf 1414163272302936090) (lf 57731273252903) (lf 3441023)) (node (lf 1417385) (lf 5973286983) (lf 64329148555315) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 1876163) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 16443416787) (lf 3440943)) (node (node (lf 97316511015053) (lf 16643981426) (lf 97316511015053) (lf 97316511015053)) (lf 16443187381) (lf 50033349713947) (lf 3514795)) (node (lf 10268893333) (lf 175930450870328) (lf 66527500754985) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 99740291179273090748661770) (lf 66528306077753) (lf 1876131))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 62125695688721) (lf 12617996333166656897094) (lf 3391803)) (node (lf 12013756563) (lf 101167352037526) (lf 15101305037) (lf 3441003)) (node (lf 10478164998020038606868) (lf 1745091) (lf 9150634525732254580904) (lf 113259898847256)) (node (lf 7046766631) (lf 5302214727) (lf 1941725) (lf 117659421818926))) (node (node (node (lf 24740957921293) (lf 1876058) (lf 24740957921293) (lf 24740957921293)) (lf 1080961229026295952) (lf 53332287348761) (lf 3260741)) (node (lf 30238247673875) (lf 101717107974297) (lf 15101296856) (lf 3506547)) (node (lf 15100780689) (lf 98530627489893313900199942) (lf 15906480301) (lf 10469531676)) (node (lf 58827831877675) (lf 7584096333) (lf 3326211) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 16643981370) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651596) (lf 117661905731730) (lf 3227941)) (node (node (lf 11745222795) (lf 1876082) (lf 11745222795) (lf 11745222795)) (lf 3557187605) (lf 123709622493337) (lf 3211609)) (node (lf 14429642887) (lf 4094124077) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 1876141) (lf 7047028745) (lf 1666395090623021106) (lf 1597475))) (node (node (node (lf 10134610055) (lf 1597546) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 14564368533) (lf 3162419)) (node (lf 3422724115) (lf 31339772796967) (lf 12765570287405265141786) (lf 3359079)) (node (lf 1269787) (lf 581699) (lf 108807456308923179341512744) (lf 9664544784)) (node (lf 127005875314855) (lf 630859) (lf 13872528070709319761976) (lf 1335402))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (lf 7583703081) (lf 119311441748167) (lf 3277117)) (node (lf 1220629) (lf 3825655849) (lf 1008927826794610844) (lf 3178861)) (node (lf 1269911) (lf 1745101) (lf 1630362445917470794) (lf 10201374744)) (node (lf 7046766601) (lf 13893189830) (lf 134156258083004) (lf 15369355310))) (node (node (node (lf 112711552966797) (lf 933978) (lf 112711552966797) (lf 112711552966797)) (lf 63225610018867) (lf 53332287332377) (lf 3211591)) (node (lf 47832447000599) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3309941)) (node (lf 352291) (lf 113812943986823) (lf 62129722695729) (lf 10469720092)) (node (lf 58827831861259) (lf 6510157841) (lf 3514795) (lf 12214681654)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 7852433491) (lf 3162407)) (node (node (lf 13892706439) (lf 131956831289446) (lf 13892706439) (lf 13892706439)) (lf 7852204085) (lf 136904298930329) (lf 3473755)) (node (lf 1253401) (lf 4094009373) (lf 127558852821158) (lf 95667175669776)) (node (lf 30239724216359) (lf 15638143177) (lf 66528305913909) (lf 13825761358))) (node (node (node (lf 13355901063) (lf 1597554) (lf 13355901063) (lf 13355901063)) (lf 96768768688270) (lf 48934106587207) (lf 3359031)) (node (lf 3422773267) (lf 1396146674501828630) (lf 53332555816989) (lf 3506535)) (node (lf 50031738707987) (lf 1630403) (lf 132506789404873) (lf 85772107743256)) (node (lf 127005875298439) (lf 893005) (lf 136904835801273) (lf 1335410))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 132503030849709) (lf 118761685926038) (lf 3440961)) (node (lf 46731190542357) (lf 66524279136281) (lf 6376087639) (lf 3285391)) (node (lf 1286297) (lf 1630279) (lf 1941613) (lf 131951596797976)) (node (lf 15637749927) (lf 113813011087502) (lf 8658034785) (lf 11677876270))) (node (node (node (lf 25839664226315) (lf 126458870415456) (lf 25839664226315) (lf 25839664226315)) (lf 32439284424723) (lf 66526963769369) (lf 3457359)) (node (lf 10256777027746147745798) (lf 1116994424628740248) (lf 860261) (lf 3424633)) (node (lf 1400995) (lf 127007486173319) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 96218878664843) (lf 50033618231379) (lf 3293455) (lf 548922))))) (node (node (node (node (node (lf 155655) (lf 15033172026) (lf 155655) (lf 155655)) (lf 4094009387) (lf 50033618214931) (lf 3162395)) (node (node (lf 9961593089371192508422) (lf 15435874405) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92487031301390908245950482) (lf 123709622509769) (lf 3391829)) (node (lf 14429659287) (lf 32439015923739) (lf 1941733) (lf 3359103)) (node (lf 1384611) (lf 8486466157489704943750) (lf 16175136944) (lf 11677319203))) (node (node (node (lf 2617368583) (lf 827459) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 102762974726248130400632852) (lf 3391789)) (node (node (lf 3288473615) (lf 16643981418) (lf 3288473615) (lf 3288473615)) (lf 16443154611) (lf 51133398278219) (lf 3318163)) (node (lf 10330573028832560988180) (lf 4094107697) (lf 62129454243913) (lf 113259361976336)) (node (lf 56628003266567) (lf 58829979639883) (lf 1117027413064843444) (lf 15033172003))) (node (node (node (lf 756688309946753158) (lf 123159127523406) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719401) (lf 52232641470487) (lf 3522871)) (node (lf 10403111059) (lf 828762948696850582) (lf 12839352759550854397980) (lf 3342697)) (node (lf 85772310036618) (lf 11953940565911115726914) (lf 136905372803241) (lf 10201022488)) (node (lf 1384489) (lf 13758980237) (lf 1121530463204868280) (lf 11677491246))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 48934106603545) (lf 3178821)) (node (lf 954862087519248530) (lf 8120639513) (lf 8657838173) (lf 3391859)) (node (lf 1843345) (lf 47834057990151) (lf 16175177933) (lf 95667980976156)) (node (lf 1400875) (lf 7584096335) (lf 3187075) (lf 113261912113206)))) (node (node (node (node (lf 1138823) (lf 868410) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 117661972979906) (lf 3522845)) (node (node (lf 11745239183) (lf 16107044965) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 119311441666201) (lf 3473751)) (node (lf 14429642899) (lf 1414162721943142426) (lf 56631493189671) (lf 3473791)) (node (lf 1482921) (lf 7047028807) (lf 1666395641519816786) (lf 475171))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 1360113478899417102) (lf 14295916693) (lf 3457327)) (node (lf 11879456911) (lf 16443154581) (lf 12765570287955625001034) (lf 3539297)) (node (lf 12416393367) (lf 175930450870320) (lf 66528037642313) (lf 9664503824)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 13872528070710125199448) (lf 15435874339))) (node (node (node (lf 1812062219) (lf 13825294414) (lf 1812062219) (lf 1812062219)) (lf 3288702993) (lf 12617996333166656897046) (lf 3473723)) (node (lf 14161240211) (lf 100617260679318) (lf 15101304989) (lf 3457387)) (node (lf 10478164998020038606860) (lf 1679561) (lf 9150666052578913616040) (lf 117657945423896)) (node (lf 3825606697) (lf 5302181903) (lf 1941693) (lf 11677679662))) (node (node (node (lf 95118293082253) (lf 15435874394) (lf 95118293082253) (lf 95118293082253)) (lf 1080961228892078224) (lf 48934106505241) (lf 3293509)) (node (lf 47830433718291) (lf 136901614297269) (lf 63229100089443) (lf 3178869)) (node (lf 15100747921) (lf 98531217785703672605851654) (lf 1080994217999302828) (lf 13087506460)) (node (lf 32438747488267) (lf 6510190609) (lf 3350935) (lf 12214640694)))) (node (node (node (node (lf 1204363) (lf 13825065027) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 1744981) (lf 3260709)) (node (node (lf 13892706443) (lf 16643981413) (lf 13892706443) (lf 13892706443)) (lf 7852171315) (lf 136903762026649) (lf 3359067)) (node (lf 14429905047) (lf 4094124061) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 1876149) (lf 14564270279) (lf 2007157) (lf 1335363))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 97318524477583) (lf 16443482325) (lf 3195187)) (node (lf 1812127763) (lf 31339772698647) (lf 1810525) (lf 3408231)) (node (lf 32437539397651) (lf 614467) (lf 108807751456828358694338600) (lf 131951059927056)) (node (lf 100617059360903) (lf 6241755211) (lf 136905641238745) (lf 16107044899))) (node (node (node (lf 5033385995) (lf 14362034262) (lf 5033385995) (lf 5033385995)) (lf 7583703057) (lf 119311441649815) (lf 3350935)) (node (lf 15944596496403) (lf 3825655833) (lf 6510338139) (lf 3244397)) (node (lf 1269903) (lf 1876173) (lf 1630362445917470762) (lf 15369175064)) (node (lf 11879653543) (lf 113813011087502) (lf 1056863) (lf 126455514972206))) (node (node (node (lf 918820095555379338) (lf 16643981402) (lf 918820095555379338) (lf 918820095555379338)) (lf 32439150206995) (lf 66526426865689) (lf 3342663)) (node (lf 47832446984211) (lf 136901614182553) (lf 125359560868002) (lf 3342709)) (node (lf 417827) (lf 127008023060679) (lf 8657969261) (lf 123155772080156)) (node (lf 90067113590792198824411146) (lf 7583899665) (lf 3547567) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 737347) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 6241853525) (lf 3211559)) (node (node (lf 113811198697607) (lf 15435972710) (lf 113811198697607) (lf 113811198697607)) (lf 7852236853) (lf 136903761928345) (lf 3490139)) (node (lf 31337759301653) (lf 11658617006051033448476) (lf 127558852591782) (lf 100065222246416)) (node (lf 56628003282983) (lf 15638012041) (lf 13724904574675183108148) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 96768768655502) (lf 48934106587159) (lf 3408183)) (node (lf 5570256915) (lf 1396146674501730326) (lf 51133398294557) (lf 3539303)) (node (lf 50031738707979) (lf 1663171) (lf 132506789404841) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 630797) (lf 136905574121688) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 97318524493969) (lf 118761685827734) (lf 3473729)) (node (lf 117108525670547) (lf 3825639449) (lf 6376087631) (lf 3375473)) (node (lf 1286289) (lf 47834058006599) (lf 62129722712141) (lf 10201481240)) (node (lf 12416589993) (lf 6510207053) (lf 1056889) (lf 136351119769646))) (node (node (node (lf 43431850270731) (lf 15033253984) (lf 43431850270731) (lf 43431850270731)) (lf 63225878470707) (lf 103972048106303450790821912) (lf 3490127)) (node (lf 10268893331) (lf 1116994424628641944) (lf 893029) (lf 3449251)) (node (lf 1466531) (lf 127008023044231) (lf 132507057856689) (lf 10469851164)) (node (lf 95669055742114) (lf 63227757764691) (lf 3162391) (lf 1597498))))) (node (node (node (node (node (lf 548871) (lf 827450) (lf 548871) (lf 548871)) (lf 3020251149) (lf 63228026183699) (lf 3375389)) (node (node (lf 9731956875) (lf 15436914790) (lf 9731956875) (lf 9731956875)) (lf 100617462112403) (lf 136904298930391) (lf 3359063)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 2007269) (lf 3383707)) (node (lf 1417379) (lf 1646665) (lf 132506990739632) (lf 11678277678))) (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 26941189349415) (lf 14564368595) (lf 3359023)) (node (node (lf 1140957193) (lf 16107061360) (lf 1140957193) (lf 1140957193)) (lf 12685090997) (lf 51133398278171) (lf 3375457)) (node (lf 10330573028832560988168) (lf 175925887434800) (lf 62129454243881) (lf 117657408552976)) (node (lf 56628540137479) (lf 58829174300683) (lf 2039929) (lf 15033720928))) (node (node (node (lf 900812294115631238) (lf 13825253454) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719377) (lf 47834326425623) (lf 3326265)) (node (lf 12013723795) (lf 101167352135846) (lf 12839366271999003951132) (lf 3359083)) (node (lf 1286173) (lf 1646787) (lf 136904835670185) (lf 10201096216)) (node (lf 3288670247) (lf 1062970472097464460) (lf 2007277) (lf 13087653934))) (node (node (node (lf 13624500363) (lf 15033172058) (lf 13624500363) (lf 13624500363)) (lf 797232803100295312) (lf 53332287348809) (lf 3195205)) (node (lf 954862087519273109) (lf 66524279021593) (lf 12987084341976450695256) (lf 3424627)) (node (lf 10537345169) (lf 56630151012359) (lf 16175177901) (lf 100066027552796)) (node (lf 32438747504683) (lf 6510206993) (lf 3195139) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 16107044922) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 963886882651390098) (lf 3178789)) (node (node (lf 13892722831) (lf 16108003440) (lf 13892722831) (lf 13892722831)) (lf 3825639475) (lf 136903762043033) (lf 3490135)) (node (lf 118209782145171) (lf 1548349) (lf 1612345848116297798) (lf 3506559)) (node (lf 1876137) (lf 729161) (lf 1666395641519816754) (lf 1335354))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 1360113478899384334) (lf 14832836821) (lf 3522863)) (node (lf 792713258540826760) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3162467)) (node (lf 14564139161) (lf 175930450837552) (lf 66528037642281) (lf 15369109520)) (node (lf 100617059377319) (lf 112163810721930) (lf 13872528070710125199416) (lf 15436374118))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 7583703085) (lf 12617996333166656798742) (lf 3506491)) (node (lf 14161436819) (lf 1515577) (lf 14832803997) (lf 3506539)) (node (lf 10478164998020038557708) (lf 1745097) (lf 59930565173291) (lf 10201284632)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 16443613405) (lf 123156980039726))) (node (node (node (lf 112710479126669) (lf 868442) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 66526426882073) (lf 3342661)) (node (lf 30238247673863) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3228021)) (node (lf 123155772539024) (lf 118211393167559) (lf 1974385) (lf 113260167282716)) (node (lf 58827831894059) (lf 7583932433) (lf 3449251) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 13826023502) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 5973385299) (lf 3309861)) (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 4094107701) (lf 136904298930377) (lf 3391835)) (node (lf 118209782145159) (lf 33539064504349) (lf 128108608413863) (lf 9663963152)) (node (lf 1026919682631073954) (lf 15638012103) (lf 66528306159701) (lf 1597603))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 9003002018649834406036) (lf 3326259)) (node (lf 3422740499) (lf 30239992635415) (lf 53332555817045) (lf 3424615)) (node (lf 50029725442059) (lf 680003) (lf 108807751488355205353373736) (lf 9664610320)) (node (lf 127005875364007) (lf 7315497035) (lf 136905641238713) (lf 16107462768))) (node (node (node (lf 5033517067) (lf 123159664394326) (lf 5033517067) (lf 5033517067)) (lf 91882494582086001678942224) (lf 118211661586583) (lf 3375425)) (node (lf 46732801122323) (lf 8120639543) (lf 6510338135) (lf 3309933)) (node (lf 1237135) (lf 1876181) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 12416524455) (lf 13893189774) (lf 25636634718) (lf 11677810734))) (node (node (node (lf 918828891648401546) (lf 15033213024) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 66526963769417) (lf 3342667)) (node (lf 47832446984199) (lf 833265998702641304) (lf 1876069) (lf 3252619)) (node (lf 811043) (lf 127008023109831) (lf 7584194609) (lf 10469810204)) (node (lf 90068884478223274941366282) (lf 7584096273) (lf 3383707) (lf 12214747190)))) (node (node (node (node (lf 873787397950750854) (lf 1597530) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906250925) (lf 7852466261) (lf 3162411)) (node (node (lf 13892968591) (lf 136354877866086) (lf 13892968591) (lf 13892968591)) (lf 93091568025198314593337364) (lf 8265118743802991411352) (lf 3539291)) (node (lf 48932092846103) (lf 12685058205) (lf 127008761233574) (lf 9664151568)) (node (lf 56628540153895) (lf 1044953874296258696) (lf 13724918087123332661300) (lf 14362632278))) (node (node (node (lf 13745036271623) (lf 16644595832) (lf 13745036271623) (lf 13745036271623)) (lf 96218677297294) (lf 52232775721031) (lf 3424567)) (node (lf 5570453523) (lf 1396146124410372118) (lf 51133398229021) (lf 3211625)) (node (lf 10404368996933625331722) (lf 1728707) (lf 136904835915977) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 136905574121656) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 14362165334) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 118211594469526) (lf 3506497)) (node (lf 99516339658901) (lf 8120639541) (lf 6376054863) (lf 3457393)) (node (lf 1843357) (lf 56630151028807) (lf 62129722712109) (lf 136349643374616)) (node (lf 15637815465) (lf 5302231057) (lf 1056881) (lf 12214288438))) (node (node (node (lf 25839664226311) (lf 131956428636256) (lf 25839664226311) (lf 25839664226311)) (lf 63225610002451) (lf 123709622509781) (lf 3162451)) (node (lf 100615582834835) (lf 1116994424494424216) (lf 958565) (lf 3187075)) (node (lf 1859747) (lf 7896134315035445444742) (lf 16175169768) (lf 131951865233436)) (node (lf 94569476931722) (lf 63228026200147) (lf 3293463) (lf 13825065018))))) (node (node (node (node (node (lf 548883) (lf 1876026) (lf 548883) (lf 548883)) (lf 7315234859) (lf 102157552558725185994768402) (lf 3391773)) (node (node (lf 96216999387275) (lf 868453) (lf 96216999387275) (lf 96216999387275)) (lf 98968060313746) (lf 123709622509721) (lf 3408215)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 1892455) (lf 3408255)) (node (lf 1482915) (lf 598087) (lf 64329148555347) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 1597541) (lf 2617434119) (lf 2617434119)) (lf 26941189316623) (lf 14832804051) (lf 3408175)) (node (node (lf 3288473613) (lf 136355548954736) (lf 3288473613) (lf 3288473613)) (lf 12416622741) (lf 51133398212635) (lf 3490145)) (node (lf 10330573028832560971784) (lf 1441222253529727024) (lf 66527500755017) (lf 9664413712)) (node (lf 88858040197222780681601030) (lf 58829979607051) (lf 66528306077785) (lf 1876003))) (node (node (node (lf 900812294652502150) (lf 15369617486) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703087) (lf 52232641372183) (lf 3359035)) (node (lf 14161207443) (lf 101167352135830) (lf 15101305045) (lf 3391851)) (node (lf 10478020865789331144716) (lf 1679555) (lf 8855486620552901755048) (lf 13087473688)) (node (lf 3825541159) (lf 1695823) (lf 2007261) (lf 113261375242286))) (node (node (node (lf 15944059559947) (lf 827482) (lf 15944059559947) (lf 15944059559947)) (lf 1080961229026328720) (lf 66526963769431) (lf 3227973)) (node (lf 1237015) (lf 94300641405253634983526424) (lf 15101305049) (lf 3473779)) (node (lf 15100780697) (lf 56630687883271) (lf 132507057627309) (lf 10469457948)) (node (lf 58827026571307) (lf 7583948817) (lf 3293443) (lf 12214550582)))) (node (node (node (node (lf 1335431) (lf 933946) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 116562394103954) (lf 3195173)) (node (node (lf 113811198713999) (lf 933989) (lf 113811198713999) (lf 113811198713999)) (lf 4094074931) (lf 136904298930389) (lf 3539287)) (node (lf 12282159239) (lf 4094124085) (lf 1612345848116297766) (lf 3539327)) (node (lf 1482925) (lf 860233) (lf 1666395641519685682) (lf 548899))) (node (node (node (lf 13355786375) (lf 868419) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 16443449557) (lf 3211569)) (node (lf 1204243) (lf 1499191) (lf 12765570287955624935450) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1597507) (lf 62129453998121) (lf 126453501706256)) (node (lf 127005338443943) (lf 1679437) (lf 13872528070710125068344) (lf 868387))) (node (node (node (lf 5033287691) (lf 13825359950) (lf 5033287691) (lf 5033287691)) (lf 3288670225) (lf 12617996332616565440534) (lf 3522875)) (node (lf 7748434236364146507923) (lf 3825655861) (lf 14832738461) (lf 3539307)) (node (lf 8117414155484147122316) (lf 1876169) (lf 58830516477995) (lf 123155503644696)) (node (lf 7046897705) (lf 113813078204559) (lf 16443482301) (lf 11677769774))) (node (node (node (lf 112711552868493) (lf 16107044954) (lf 112711552868493) (lf 112711552868493)) (lf 32439284441139) (lf 66526963769429) (lf 3162439)) (node (lf 47830433718279) (lf 136901614297241) (lf 106994141352965631956762658) (lf 3277173)) (node (lf 319523) (lf 127007486189767) (lf 7584194665) (lf 117658213859356)) (node (lf 58827026554891) (lf 7584096329) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 1597579) (lf 14362001475) (lf 1597579) (lf 1597579)) (lf 15906218155) (lf 6241820755) (lf 3326245)) (node (node (lf 11745222791) (lf 15435907174) (lf 11745222791) (lf 11745222791)) (lf 3825639445) (lf 123709622395033) (lf 3440987)) (node (lf 7896026202252887867526) (lf 4094074909) (lf 127558852821190) (lf 10939924496)) (node (lf 1368103) (lf 13490512009) (lf 66528306159669) (lf 13825064995))) (node (node (node (lf 11208417415) (lf 933955) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 1761367) (lf 3391797)) (node (lf 5570224147) (lf 1396146674501828646) (lf 53332555817037) (lf 3457383)) (node (lf 50031738724379) (lf 811075) (lf 136905372803303) (lf 136349106503696)) (node (lf 127005338427527) (lf 761933) (lf 136905641107641) (lf 933923))) (node (node (node (lf 9597722763) (lf 14362124374) (lf 9597722763) (lf 9597722763)) (lf 97318524526737) (lf 118761685926086) (lf 3408193)) (node (lf 29139004497941) (lf 66524279136297) (lf 6510338127) (lf 3342701)) (node (lf 10335993998) (lf 1026937276964864194) (lf 1630361895557480490) (lf 10201415704)) (node (lf 11342766217) (lf 13893157006) (lf 8658034801) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 15369764960) (lf 1171471) (lf 1171471)) (lf 63225475784723) (lf 53332287234073) (lf 3440975)) (node (lf 10256632912558071889926) (lf 1116994424628740264) (lf 827491) (lf 3375481)) (node (lf 1368227) (lf 118211393151111) (lf 7584161841) (lf 15369207836)) (node (lf 90068884532266470469812234) (lf 1728595) (lf 3211535) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 5973385237) (lf 3244331)) (node (node (lf 7600842263877932630150) (lf 16107044970) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12416622771) (lf 9150562459341049888920) (lf 3244381)) (node (lf 10330428896601853558792) (lf 12684992669) (lf 1908841) (lf 9664225296)) (node (lf 30239724199943) (lf 1663051) (lf 16712114389) (lf 737315))) (node (node (node (lf 22541666230281) (lf 117661569302606) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 52232775720983) (lf 3473719)) (node (lf 12013707411) (lf 101717107957927) (lf 53332555767837) (lf 3228009)) (node (lf 10537361555) (lf 1859779) (lf 136904835915945) (lf 95667712540696)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 136905573990584) (lf 100067235512366))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 1777753) (lf 3522881)) (node (lf 117108525703317) (lf 3825541145) (lf 1843297) (lf 3482023)) (node (lf 1253521) (lf 56630687899719) (lf 13429720636300764741676) (lf 10469269532)) (node (lf 12416524425) (lf 6510207049) (lf 1056865) (lf 12214362166))) (node (node (node (lf 43431850270727) (lf 15033319520) (lf 43431850270727) (lf 43431850270727)) (lf 63225878437907) (lf 136903762043093) (lf 3277139)) (node (lf 118207768879251) (lf 33539064487979) (lf 1876195) (lf 3219847)) (node (lf 368681) (lf 8486430125394151096454) (lf 132506990739632) (lf 10469916700)) (node (lf 1417261) (lf 63227623530515) (lf 3424537) (lf 14362001466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ae39482490f99 0x1c62456c4fb0abd 0x2142457c253048e 0x229c44088b187c6) (w 0xcc419b850c9167 0x5bc0ba850e916b 0x22e61298736916f 0x18a2358c7050d61)) (q (w 0x22f635a88bb8df6 0x220245fc05d07a9 0x1d52460c8790a42 0x1c1432a48c388f2) (w 0x21f423c8758918b 0x23c1ea48c7914e 0x197e2f9865e9193 0x230e44e88c310f1))) (q (q (w 0x196437cc6fb0df1 0x233619685ad1197 0xcb2467c03107ad 0x122c1ab48d184a6) (w 0x234e38286248917 0x175246ac5210b55 0x1c0a46bc5f50e06 0x175435288d98e0a)) (q (w 0x237635886f691b7 0x1cba46fc7050c8d 0x1852470c89907ea 0x238e0c0866b0d46) (w 0x17bc35b48e58686 0xb1a474c51311cf 0x236437b48eb83aa 0x2354476c5d511b3)))) (q (q (q (w 0x1896462862491df 0xb1a478c35907a1 0xdd41e848f3859a 0x23de0ec854a91eb) (w 0x1b4a47cc05b07a9 0x157e2af86110dea 0x1b6a47dc1a10451 0x91c19648fd91a6)) (q (w 0x21bc25c877c91ff 0x240e38685d49203 0x1df2482c35907b1 0xd641eb49078626) (w 0xb1a485c0771213 0x27411d490d81ce 0x134c26a8852921f 0x215426c88649223))) (q (q (w 0x7b411549119222 0x214c1ba886a9227 0x183437e8630922b 0x55a141c1810506) (w 0xb5415b46318226 0x246646f8654922f 0x7248dc1b50a31 0x1f8a48ec8190f3a)) (q (w 0x1a9a48fc7bf013a 0x197632e86a78d52 0x170a33cc6df0cf1 0x1aa433d49218932) (w 0x248e2f6863c8cf7 0x1a94349c7050d25 0x19362f8864c924b 0x1a6a493c7010c91))))) (q (q (q (q (w 0x177c401464d8c9a 0x24ae2ef88649253 0x1e8640e87a10039 0x1e963d288210039) (w 0x1e363fd878d0039 0xd5a384c7090ba9 0x24be264892d898e 0x2102245c4810915)) (q (w 0x214a498c7cb013a 0x2102499c4db09ba 0x18aa49ac7a10126 0x196c11689378bde) (w 0x1e9404988429273 0x210c04e87cc9277 0x1f9426c87e6927b 0x216426c8868927f))) (q (q (w 0xd5c3d4801c9283 0x21dc26988688f53 0x251638286389287 0x19524a3c8cb0b5d) (w 0x252e15d8949928a 0x1a222f8c5f10c81 0x1c1434246898df6 0x1f843c4801c8d0b)) (q (w 0x18ac36f870a8f13 0x2536116862b8baa 0x19da316c5f30c59 0xb5443146778d12) (w 0x6d4165494f8fca 0x1f9423387f692a3 0x12342df49538fd2 0x255e16a888092ab)))) (q (q (q (w 0x2740ab49598fd2 0x257604e823892b7 0x1e7642c879d0329 0x185a4afc6630685) (w 0x238a2f5c1810bd6 0x1e8214bc343052e 0xcaa30bc7a509a6 0x5ec16548e38cba)) (q (w 0x2440ab496182ee 0xce419e845c92c7 0x157e2af818092cb 0x1a524b3c9390655) (w 0x25ae34389698e02 0x15044b6c92f09d1 0xdd41eb496f8b82 0x25ce2ed886292e3))) (q (q (w 0x22024bac5630b01 0x1a2a4bbc5df0bb6 0x25ee288897991ce 0xe0245dc8bb0c79) (w 0xeac1ea497d8672 0x26060da823c92ff 0xf5c1ea838100ca 0x10044354983812a)) (q (w 0x1c0a4c3c89b130b 0x1c0e2ea832b118a 0x231640483130ef1 0x26263bf8313101d) (w 0x262e19c833f0a39 0x724c6c5210a21 0x723c2c7850f8a 0x263e4b2896192c2)))))) (q (q (q (q (q (w 0x1e6640a87990039 0x53a4c8c4eb10f5 0x11624c9c4cf063e 0x120624089958812) (w 0x1c320dec1770379 0x14142de470d8d52 0xe642c149978a02 0x266e2f786dc9333)) (q (w 0x26763e484670fb5 0x160a362c7050d89 0x191c18447058a3e 0x62c17c499f8bea) (w 0x91419642f985f6 0x91449c832c85f7 0x23f42bc49398ba6 0x268637d86e491fb))) (q (q (w 0xf5a4d1c1e10b05 0x76c13249a586ee 0x26a61fa8726934f 0x26ae19c833b07a1) (w 0x26b63f381a110d5 0x16c24d7c7010c75 0xe41eb49b18dee 0x24161cf89049367)) (q (w 0x26d61948919060d 0x26de42184db10c9 0x18344dcc6fd0bc1 0x7bc4ddc1810012) (w 0x16542d749bd83ce 0x1ff4046871c937f 0x270e23c85ae9383 0x16024e2c7010dc5)))) (q (q (q (w 0x7b411749c7847e 0x272e2ac857c9393 0x224e6c2d51145 0x1aca2f0c5e30bc2) (w 0x84c0fe45e3924e 0x27463808626939f 0xb543ae46498c92 0x246418449d385a6)) (q (w 0x20440f687da93ab 0x134c26b884093af 0x9ec18544d7936e 0x27660d0822e936f) (w 0x270a2f9c5f30c9d 0x39c0ab464f85b2 0x276e04e83d49387 0x18fa4eec09907a9))) (q (q (w 0x78c18449df8bde 0x17d411e864713c3 0x278e16a832c8c8f 0x26c24f2c3f51099) (w 0x14842d849b18a42 0x27a62f7865a93cf 0x27ae0cb81e30479 0x26d62e983131369)) (q (w 0x1b7619689e90db9 0x20fa4f4c27b1369 0x9ec2c849ed87aa 0x27c61fa872493df) (w 0x168a47ec8fd0455 0x252415c49f3885e 0x274437149f58652 0x274636f86ca8dc7))))) (q (q (q (q (w 0x74c11c49f78c96 0x277e4ef86b693f3 0x7b428985e3136d 0xc1a2f1c4eb0342) (w 0x7b42aa49b784f6 0x1b1e38086c693f7 0x27dc2a949fd8c76 0x1bec36449f78612)) (q (w 0x162c2a886e58dca 0x28062f9830493ff 0x24d2501c5390af9 0xf1c04c893b09a6) (w 0x134c401493589ae 0x8fc2c1493b9002 0x21e4269886a940b 0x2826269886c940f))) (q (q (w 0x1bf433e4a0b90f6 0x283628f850c8cfb 0x283e04c809d0f09 0x1cca468c5d311a1) (w 0x16c2508c7d7048a 0x91c5084a1388da 0x22bc5084a158446 0x279e2e989e69423)) (q (w 0x285e04c803702ad 0x2866241836d08b5 0x144a35ac6fb0d69 0x23ac0de48bd917a) (w 0xdc01d845c91d7 0x10b621683569437 0x164250ec4eb0a25 0xe4c22c46e38dc6)))) (q (q (q (w 0x143c2a68578943f 0x7742a44a218452 0xd5a511c57d0b02 0xc82512c47d0906) (w 0xddc22e43218432 0x28a624a8356944f 0x271a34ac9af0d29 0x9b416549af8ab2)) (q (w 0x28b60c482fc9457 0x99a517c42706ad 0x16ea133c2690312 0x1adc51042698b26) (w 0x17b42f786db0c52 0x18e431e863f0bea 0x174c16c85210576 0xeac1e945ed8342))) (q (q (w 0x16fc0f085468bdf 0x5541eb45f58b76 0x18e64e885548c53 0xf6231ec33907a1) (w 0x136448e46b7813a 0x23ac1654a218f42 0x1d1c39e801c91d7 0x211c26d88688e7b)) (q (w 0x244dc86629463 0x10401e86638686 0x48c09280d901a6 0x214426d88728083) (w 0x60e0c1801c9373 0x28ce3d084db0f31 0x28d63f384db0fc5 0x28de3a484db0e99))))))) (q (q (q (q (q (q (w 0x24cc42084d9107d 0x28ee1f680409473 0x28f63ff84d91001 0x21bc43685ed10e5) (w 0x28fe3e5874d10d6 0x290642981370edd 0x290e42d84d910d5 0x29163e484d90f95)) (q (w 0x291e3a584d90e99 0x292642f84d910dd 0x1392525c39306f9 0x7842df48e391c6) (w 0x287c22e4a4d8b76 0xae44a4832c943f 0x293e14282c69293 0x23662ea88d90b5d))) (q (q (w 0x1c1a528c8db09c9 0x17542558a5392d2 0xfc172812494ab 0x12b434a82b8807f) (w 0x1162172c40104f6 0x251c1944695890a 0xc0c2c849478bb6 0x114c21a4a578aae)) (q (w 0xe5c0234a5988aa 0xe5e0ef802f805e 0x198a52dc5370b05 0xd5a1fcc40307f2) (w 0x1c1252ec4970922 0xb8c19685b1047e 0x28a62478a2894bf 0x12ac36586df0d31)))) (q (q (q (w 0x1b7e1d186cb8aae 0x6bc00e81f90329 0x159c1ab4a61836e 0x1172531c9990afe) (w 0x27e411e4a6586ea 0x23e603188f893f3 0x2496256892509c9 0xea42f486530ce9)) (q (w 0xb8c2d843a98012 0x17c434646758e7e 0x160c3eb45f18572 0x29a61f187d694cf) (w 0x29ae0d8853b0a31 0x29b633683df0685 0x1a32537c1d30379 0x1752386c5d50e1a))) (q (q (w 0x19b41a147078e0e 0x29c6354868c8cdb 0x1c3a539c43309d1 0x17541858a758be6) (w 0x190e330864294ef 0x29e62ea82b90e1e 0x29ee22b803908b1 0x115a53ec16304c9)) (q (w 0x1c6253dca7b06fe 0x27741c04a7f811a 0x1214274438187a2 0x2a0e0ae87629503) (w 0xb1416380370379 0x2a1e0b0849e950b 0x22bc171816b0e7d 0x1b6c37b85790b62))))) (q (q (q (q (w 0x2a26290850c915f 0xb1a545c1db0591 0x7542e04a8d818e 0x1462547c53f0a32) (w 0x2a4e29f8a918362 0xf52333c6670685 0xec1be4a95811a 0x147254bc5170a32)) (q (w 0x23dc28e4a9986f2 0x14dc2dd48f78a2e 0x2a760ec85469537 0x115c22e81070941) (w 0x19ae3358342953f 0x14d2385c70b0ba9 0x2a8628685130392 0x175234dc6a90d35))) (q (q (w 0x1ae45064a7594ea 0x1a3634686a90afa 0x53a506c8ef0fad 0x28343e94aa380ea) (w 0xfd453f83d6941b 0x29d653a830694ff 0x294e2ea8a530959 0x15f2552c37508ad)) (q (w 0xb4c1964aa78a6e 0xa1e0bd82869553 0x7020ddc1770375 0xcf420641c182ee) (w 0x168e28285a2881b 0xe0a279c17d09e5 0xce41be43838672 0x103e19e840e86fb)))) (q (q (q (w 0x7f20fdc17903f5 0xcf420541fd82f2 0x104619e84108817 0xa220dfc177037d) (w 0xce41bf428982f6 0xeb619d83ac86ff 0x151a2b5c5030ad5 0x14042a545478a02)) (q (w 0x152628085488a97 0x27ca507c093141d 0x5e44e749f38a0a 0x292e19c8a4a939f) (w 0x23520fac17103e9 0x13e429848d58bae 0x166e27e859a8a63 0x14ca0fbc17103ed))) (q (q (w 0x13e429a453389f2 0x167627e859c8a6b 0x69a140c1730501 0x13ec2b041a782de) (w 0x101e19a84068ac3 0x6aa0f9c17103e5 0x5bc0d441ab82de 0xdae198836a8353)) (q (w 0x13ba1b4c33106d1 0x5d427644ef82ea 0x13c60ba84f089db 0x264a07fc0ff0901) (w 0x1764327407180e2 0xa0e0b982828903 0xea2327c17914c1 0x5c4c143a98666)))))) (q (q (q (q (q (w 0x264e0b889bc9307 0xfe2471c5df11c5 0x134c49243f9866a 0x25be4cb896e924b) (w 0x222f3c5e70011 0x179400445e98bd2 0x179630681808013 0x602306c60f0301)) (q (w 0x184c0c0460f8c22 0x60630a81808c23 0xa72108c6230421 0x19941a1429d8c6e) (w 0xd0e33483428c27 0x1752211c6830845 0x1c0430345d58e1e 0x84638082108c0f))) (q (q (w 0x108a14ec7010539 0x1bec2ff44238e02 0x182635486088bff 0x182a300c6610c01) (w 0x1bf4356460b8cc2 0x188e37e866e8c2b 0x180a2fdc6fd0bf5 0x1bf430c46038dfa)) (q (w 0x187637e861c8c33 0x22319c6ff0c65 0x1bfc30640098dfe 0x184e37f86128c1b) (w 0x1bb231bc6f50d7d 0x1bd430746618dea 0x199637a86668c1f 0xd0a308c6d90c21)))) (q (q (q (w 0x1a8c2fc43438db2 0x17f635185fc8bf3 0x179a333c6a30d01 0x1a8c33545e78d46) (w 0x18d632986348cd3 0x17a2322c6530c89 0x5dc00e45e98ca6 0x61e0c3801c82ef)) (q (w 0x720bec17d0039 0x5ec00e417982f2 0x6160c2801c82f7 0x72329c7930039) (w 0x1ee400e466b8f5a 0x1a063da801c8cdf 0x72341c7610039 0x1ec400e46a38f7a))) (q (q (w 0x7638b801c8d53 0x652007c00f0329 0x640ca4015802a 0x6563ca81948033) (w 0x13b2277c33709dd 0xcdc27844ed866e 0x13be27b84ee89e3 0x13c2276c4f709d9)) (q (w 0x13fc27944f189ee 0x5f619f817c89e7 0x652329c32f0ca5 0x20b433541959052) (w 0x19be41c866e8cd7 0x1a0a340c8350d01 0x20f435146838ed6 0x1aa641886a88d47))))) (q (q (q (q (w 0x260a00ec7210039 0x136417246ad8016 0x117c243867485cb 0xb8c09b89b48ceb) (w 0x1b6618983288d7f 0x13a2376c3a314a9 0x14a447246f58992 0x43c53746fb8a4e)) (q (w 0x23aa37ec2c7058a 0x195237fc00d018e 0x176c3ed470191ae 0x19de33b83cc8e1f) (w 0x12c238bc5631445 0x17c1d6476192d6 0x1e561eb83d10f27 0xcaa3d6c39f07a9))) (q (q (w 0x8744d347b1847e 0x1ee61a88a868f6b 0xcb23dec1cd0bd5 0x72c14148298e02) (w 0xcb446585b09307 0x15f411f851f1197 0x7a414149bd8b02 0x64007878494ab)) (q (w 0x340a14a61802a 0x2aae09884b0950f 0x1542556c26d11e5 0x28443814aaf8d8e) (w 0x2ace2be87d69563 0x1ae255ac65f0651 0x14342558ab78d36 0xca255cc3a306c2)))) (q (q (q (w 0x25f41eb47018e02 0x2af602f800b1577 0x2b061c08abf875a 0x24b63e287d11259) (w 0x3c42254ac389d2 0x2b1e0198176958b 0x1b0a564c6690d81 0x14c2565c5310bd2)) (q (w 0x1a2a566c60d0d7a 0x13ac224855113a2 0x2b3e20083a306c2 0x2b4600580931575) (w 0x4ba569c05f0f09 0xc4c3804ad5808a 0x1cfc1718a830f82 0xd5c56184910e03))) (q (q (w 0x2a0e3ed87c50fa2 0xd5c522847d09d1 0x2a0c49687c50fa2 0xd5c2478ac2925b) (w 0x24b649687c50fa2 0x11623dac7b50af9 0x33437f4a8387ee 0x24b2561c40f0dff)) (q (w 0x268434b46f58dea 0x2b6601a845c95af 0x14c2530c7d114c1 0x40c22c4adb839e) (w 0x1334267835695bb 0x2b7e1fb8adc899b 0x12c2570c5eb0dad 0xfdc22b4ae394ae)))))))) (q (q (q (q (q (q (q (w 0x115c063840e95cb 0x2ba61b98ae788b6 0x2bae1f2815f0e31 0xdcc576c5390a2d) (w 0x11e4575873e95df 0x1384575ca510fb6 0x59452f873e95e3 0x1be43ed83e50e32)) (q (w 0x1d8c2ea87090cbe 0xf8c3eb8aeb0972 0xdcc28b4aeb95e2 0x2bce1ca857c95e3) (w 0xd8c22680210799 0x16c414c859a86c7 0xf7c3344af58b56 0x16ac56d85ae95ef))) (q (q (w 0x130a56dc6130d7a 0x116a261c6650d3e 0xecc2a8469f86b2 0x18dc36943b3877a) (w 0x2be62f586c28c6f 0x1976194865d09c9 0x1462575caeb0f95 0xcb257dc51d072a)) (q (w 0x3241634afd8caa 0x2c061b0844895ff 0x2ba2581c24d0301 0xfdc2c74ae9869a) (w 0x19a42cb8b02960b 0x14ac4df88d9065a 0x1f3c45782e30a5a 0x1be446b87830f86)))) (q (q (q (w 0x22be2ea865f0e12 0x2bac3e687b91259 0x1c2437c86748f73 0x1f6c2b1857d0a3e) (w 0xcb2581caeb0f9a 0x22bc17186750ae2 0x1be4243873f08be 0x1f5c2ea865f0e12)) (q (w 0xebc37a87b91606 0x1f6457587cd125a 0x125c38046758fb6 0x2bac3e687db09d2) (w 0x4dc3e044978cea 0xe8c481869b095e 0x1f2c26587630966 0x1f5457587cd092e))) (q (q (w 0x183c30f81f4892f 0x183e0ad876283eb 0x146428b803b0375 0xb2414f82868c3f) (w 0x43c0dc86758596 0xb3422f85be8deb 0x1ee6166832c8e03 0xd5a457c54106ad)) (q (w 0x145a575c48908fe 0x14f45784b038a7a 0x145c1c98a9695e3 0x2c2632f87b8960f) (w 0x124e24d849306ad 0x126e2d082eb0b79 0x7ca585c4170cd9 0x162a0f9c5e50c3a))))) (q (q (q (q (w 0x160a586c7091342 0x2a3c5304b0f83b6 0x2c4e17685c09623 0x150c2bf81db0b81) (w 0x2c5e25984e8962b 0x2c661a683511259 0x2a0258dc3bf1501 0x14dc5344b1d925e)) (q (w 0x2c862be8a68963f 0x2c8e18e831f14c1 0x1f3458fcb1f092d 0x7c420285e8964b) (w 0x12d433687c115c6 0x1e0c3e187cf096e 0x2b943764b278aae 0xd941ae87c9164e))) (q (q (w 0x13ac286835906c2 0x26843638b250fa6 0x1c24383869b0d6a 0x1f541d187d91206) (w 0x2b9628f87cd0f96 0x2c8453485651621 0xca2534c5bb0b42 0x164c166858d05fe)) (q (w 0x155c3e085bb0b82 0x1b1c53487d309d6 0x1c2438386551342 0x1f1427987d911ae) (w 0x1f343e587d50746 0x1f22534cae5092e 0x2b961ac836115ce 0x1f642008b170dd9)))) (q (q (q (w 0x2c463ea87cb14d2 0x2c443e48ae91639 0x125c53487c50fa2 0x2a8431b85609623) (w 0xe3c1dc856f040e 0x1b1c28685510aae 0x2b9438487070d6a 0x2c6458887d309d6)) (q (w 0x1f3c3ea83a314d2 0x1f643e584970b4a 0xf8c2b48ab28c6f 0x2bac24d8a9314c2) (w 0x18dc24b87d10f8a 0xf1c5834a69963e 0x1f142798b1f0c6e 0x74c1f18a669543))) (q (q (w 0x2a8453485190c3e 0x1f3458f87c509e6 0x29a62008b0094cf 0x235c35284e50f99) (w 0x2ace31b8aa188be 0xe8c1b2835d164d 0x8c5934ae589d6 0x2b941e6851307be)) (q (w 0x1f541d184eb1566 0x1a6c35a89a10d8e 0x240c38487070cf6 0x1f2c3e68a670fa6) (w 0x1c345344a678fb2 0x4d425d86629567 0xd6c0ae876315cb 0x112c22484b101d6)))))) (q (q (q (q (q (w 0x19ec538869b06c6 0x1f541d186ed1206 0xebc3e4873f0802 0x299c51484850932) (w 0x1f643e5863708be 0x1f0c3e787d10f8a 0x187a1adc4970f06 0xe7c4784363951e)) (q (w 0x183e09b860e892f 0x145a31bc5930b79 0xe4c1c0467b86ea 0xd041b548f187a2) (w 0x2cc2f483a90ce6 0x12ac256802900a6 0x14321d4c44b0892 0xd643e9867389d6))) (q (q (w 0x2c061e888f514cf 0xfdc5528a6708ad 0x954306862e94cf 0xddc467845a84ab) (w 0x17d62cf85f48c5f 0x2c041cf8a670955 0x29840ff85ea919f 0x1efc29182ed0cda)) (q (w 0x15f413a827b0fae 0x1f0c3e785c50f82 0xebc2d0851f0f06 0x16341ab81c907fa) (w 0xd641b685130b16 0x167c3e98ae709d6 0x16ec2e0867b0b26 0x1f5427988cf0a3e)))) (q (q (q (w 0xd6c3e387d10f8a 0x268435a89030d36 0x17d2533c7d90e12 0x10a41ab45f5869a) (w 0x299e5508a669603 0xb242a185370379 0xfd417787d70b82 0x23407a87190f7e)) (q (w 0x113c07380b30bc2 0xf441ea89dd06b2 0xd6c3e387830f86 0x1644149859c9623) (w 0x2c444af4b1d8b16 0x1f0c3e787d50742 0x1cfc538846108ca 0x14c1cf8a5108d2))) (q (q (w 0x240c34d84ab095a 0x299c3e487d90802 0x2b12533caa10f9a 0x9442f54ac588d2) (w 0x299e53387ca9623 0xf5a58fc04b1375 0xdd447a862f15a6 0x2c862c985c295a7)) (q (w 0x112c224802906d5 0x2b4c063845a86d7 0x2942569caa506ea 0x2a84569899d933a) (w 0xd6c3e38a670f9a 0xea620083a89543 0x2c961a6836d15cd 0x233c2d38adf0b15))))) (q (q (q (q (w 0x294422f84790e7e 0x13ac1ad87c70f96 0x268435a89030d36 0x1f643ed87d30e12) (w 0x15e41008552919f 0x19a40e381810aba 0x16542cb85b10a1e 0x283429083ef07d2)) (q (w 0x1e0c3e187cf0fae 0x235c37b86db09d6 0x1c1c36387090d6a 0x233c4ce4a0d8fa6) (w 0x184c33848cf8faa 0x1f3455088ce8ce3 0xd3426848cf94ce 0x26761268b1089a3))) (q (q (w 0x299e294819d0a1d 0x1432141c28d0505 0x6ea550c56f06b2 0x1dc1eb4adf8066) (w 0x10b61df842c9623 0x15f2594c10d08b1 0x2cae29b88f50782 0xdd447a879307ad)) (q (w 0xd2c1b687948f27 0x28be1df8a2e965b 0xea2476c8ed0b61 0x139435286850d26) (w 0x2cbe33486f08753 0x2b6a598c5370cf5 0x2b6e37b85ab071e 0xf5a599c1f10aad)))) (q (q (q (w 0x29fc3e34b35811a 0x103a53fc7d706b6 0x2ce65328b37884a 0xf5c02f87850062) (w 0x1e161ba88f515a6 0xdd422d80c71549 0x1f241ba8a7e95a7 0x29fe3e6835b0f8e)) (q (w 0x53c0dd80c1153d 0x1e141e1803306a2 0x76447a83d70f26 0x1f1427985170a3a) (w 0x2bbc0ec8b2306ea 0x13cc28e85171662 0x1d8c25987c514fe 0x1f3446787cb0972))) (q (q (w 0x1f241ad87c706ea 0x32c0618a6494ff 0x1f2453f878515df 0x14323c2c35b0f8e) (w 0x2c9c2b7850f0056 0x283458e84a30aa2 0x240c34d87d309d6 0x1ad438389c50d8e)) (q (w 0xfbc33486f10e12 0x12d43e187cf0fae 0x1f5446787cd096e 0x101401585e88adf) (w 0x7c4287850d0dae 0x1f0428f856115c6 0x15442ab857d040e 0xf443ca839f0ac6))))))) (q (q (q (q (q (q (w 0x1f2c25b87830f86 0x28363ea84eb0ada 0x9b452c813f019d 0x164420480db0b26) (w 0x128c1ea8a0f0b16 0x158c2a88357073e 0x143428f857d0ab2 0x1ad4506835906da)) (q (w 0x1c2434d86c7138a 0x1f5427589030e0e 0x1f143c287d30ade 0x1d8c3e487d90fa2) (w 0x12cc3e687cb0972 0x15be1ad87c7119e 0x15bc46784e10f99 0x145c1cc88f68adf))) (q (q (w 0x257c311836a8f0b 0x1f3c3eb83ef0e1a 0x6ea506c35b0f86 0x74c10e8a610936) (w 0x14641bc85830afa 0x53a10ec5370a2e 0x2b6c15586931556 0x2c8c2e885930b46)) (q (w 0xd442b1839f0786 0x145c3ca83d10a76 0x13cc3e587c30f9e 0x1f6c2b685070f8a) (w 0x12c41cf8a948557 0x14ec59143798c1e 0x53a307c57d0ba2 0x24c09f807501b6)))) (q (q (q (w 0xf409040db941e 0x34406f873f01de 0x1240a781390bd2 0xeb403180590962) (w 0xd5c06d83d5073e 0x183c2b285630b96 0xde438c83f10cda 0x18044b48adb0b26)) (q (w 0x112434786870d0a 0x1f04155835906de 0x1e0c3e187cf0fa2 0x15b425c87630966) (w 0x141c506821d0fb6 0x13cc46784b7096a 0x1f643e584010f8a 0xd6c3e387cd0ade))) (q (q (w 0x2c9c1d385e881a3 0xa41af80b50cda 0x271422584490b22 0x1c1c538869b0d8e) (w 0x3443e984eb1206 0x1e0c3e187cf0faa 0x1f3446784b5096e 0x1f2c3ec856f0802)) (q (w 0x14fc17985c081a3 0x1f3427080d081b7 0xdbc58140d1919e 0x4860e981ba81bf) (w 0xcb210ecb2f1639 0x1be432a85b10aee 0xf5a155c70911ae 0x100422542f386e2))))) (q (q (q (q (w 0xde6200844886e3 0x113a2b7c8d71361 0xc22300c4ab12d6 0xc4c3e0460f8c9a) (w 0x58c0ae87631562 0x9b4162464d81a2 0x1c6618687028d27 0x15f411f85b30ba2)) (q (w 0x28a449785630b02 0x3443e287d1092a 0x1cfc17189bc8f07 0x1742467c45f090e) (w 0x9940c782190b46 0x774467849f02d6 0x24bc2b185810afa 0x1f143e88b19125a))) (q (q (w 0x1e0e3c187db01a2 0x233e1a583930f29 0xd6c3e3864d0f06 0xa0431a866c8c9b) (w 0x144c20e82b50526 0x4dc1d0858b0b22 0x12b425580b309d6 0x26841bc844f0fa6)) (q (w 0xdbc538869b0d6a 0x1e54481870906b2 0x2c943e484010faa 0x12cc3e587c30f9e) (w 0x1f6449783850992 0x193427484cb0ec6 0xd6c3e387c50fa2 0x17342dd40d181a2)))) (q (q (q (w 0xad649785410afa 0x16842df435b89d2 0x3c409b82e4870b 0x170c0b189a685cb) (w 0x15f42c185650b9a 0x17cc18443a18a82 0x18d64ef850c8b87 0x29f2326c5df01a1)) (q (w 0x7742d985d10432 0x1f5c2b185810afa 0x1254514892f0bba 0x1f3406887d10f8a) (w 0x1e0e068870f0c9a 0x24bc2ee83a10fad 0x1e0c27487c50fa2 0x1c3c32687cd01a2))) (q (q (w 0x14dc28b40d181a2 0x193613f85e08743 0x15f2387c5e70de1 0x42414347838b66) (w 0x152a3e2c2c50592 0x1d23e7c39903ba 0xfa433640758786 0x24b609b84ac8fa3)) (q (w 0x26c601b80c702ed 0x7da4efc3e50fc5 0x1c6a30ec5e50c3a 0x28361fa876502b6) (w 0xa5a507c3e30fc5 0x72c10583bb083e 0x1e22105c14b0292 0xf9c38d4297827e)))))) (q (q (q (q (q (w 0xf943f443bb8fc6 0x29f61fa87f2883f 0x22c53fc3e50e35 0x1fda555c7bf123e) (w 0x78c11c4ab185c6 0x283e50787f295b7 0x29fa14bc141052d 0xb8c32e4a7f82b6)) (q (w 0x90c2f2465d88f2 0xee42b04ae38482 0xc3c16d83289607 0x90412181809633) (w 0x6400a87889647 0xb842f547898fda 0xcc1198120964f 0x2cc625c89248243))) (q (q (w 0x8e23c4c00f0f11 0x2541ec4b3b84b2 0x27e40df823c967b 0x8ec4e7823c967f) (w 0x2d0e0fe82369683 0xf5a5a2c1af0a31 0x107c38d4b47813a 0xd8433b8a68883f)) (q (w 0x10043b08a688cef 0x12c44b584488ec3 0x2bd65978af492d7 0x8ea3c4c7ed0f11) (w 0x14844654b2f811e 0x237428848cb848e 0x237617185210b62 0x8da5a4c1d9037d)))) (q (q (q (w 0x12343a74b4b835e 0x16325a6c2d312b2 0x26c422d4b4f84f6 0x9642c049b188ae) (w 0x2d4e04e84d696a3 0x27d25aac9d50655 0x27d618985d305a6 0xcb24a4c2d31291)) (q (w 0x2cdc22d4b579296 0x289e1bb8a2716b3 0x2d025adc0c502f5 0x7f25aec00b006e) (w 0x2d0459f81bf0312 0x2d8659f806116bf 0x2b25b1c8f902ad 0xbac0b6801904ae))) (q (q (w 0xeb41a883c30942 0x1164096802f07aa 0x32406581ad058e 0xdb40bb8b61027e) (w 0x21dc1eb837706ea 0x55c48884d71042 0x55c26b88f916a6 0x1845a0402f96a6)) (q (w 0x55c0178b65847a 0x1944ed402f96a6 0x244408587a5047a 0x2d4c26b802f16ba) (w 0x281c50e887e96cf 0x21ec35b835906ea 0xcb411f823900ca 0x18fc4a288e70caa))))) (q (q (q (q (w 0x39c2e982d30576 0x44c3f481030e9e 0x2d74488810b0f4a 0x65c5a984d7005e) (w 0x252c194402f96ce 0x252e2e9831305a6 0x116450ec39306fd 0xf9c3944b5388ba)) (q (w 0x2d9e10189ba96bb 0xb224a4c5d31291 0x5dc11e4b69836a 0xcec35b4b6b82f2) (w 0x2744d246b78672 0xe5c056816c96db 0x273c16383c3025a 0x21ca1cbcb5f075a))) (q (q (w 0x21bc00c88dd05d6 0x5b43a6825f04ae 0x8e40cb82c7025a 0xe5c11e89f9167e) (w 0x117422c835908be 0x4fc06480cb140e 0x174c03187a115de 0x214c5b6809d02ae)) (q (w 0xbc269886909aa 0xe5e26b89db09ae 0xf541ba8065167d 0x42c3d083c387ae) (w 0x214c5b683970226 0x134c26b809d09aa 0xb4c5ab402f805e 0x14740ec81ba872f)))) (q (q (q (w 0x7b411441bb8a2e 0x1926324830893f3 0x1fa25abc3130655 0x25fc1ab4b4d969a) (w 0x252e078894a96bf 0x6ea5b7c3750a39 0xa1c1634b7186ea 0x19d40de818b03aa)) (q (w 0x2dd647c861696e7 0x2dde01782470f99 0x2de60d1819b1375 0x1f3450385e310fd) (w 0x4c43f4887b005e 0x11741ac802f11d6 0x178c4384b7b82a2 0x134c3e587e71412))) (q (q (w 0x23ac22e835916f6 0x24ec06480cb140e 0x4c40178b7515de 0x1c722f1c9a502a2) (w 0x9ec2c74a098492 0x114c2f78aea95df 0x2dd622983d68bdf 0xda25bdc5e302ad)) (q (w 0x1f9a338c3310ce2 0x18c45bec7e909a6 0x27142c74b7f8bc6 0x2ddc2f688809703) (w 0x134c1238a3e8bdb 0x141c2b6802f0bda 0x17be00b85ee8bdb 0x1c9a51fc62d0451))))))))) (q (q (q (q (q (q (q (q (w 0x2d7a5bbc72909a6 0x17b42f785f5164a 0x5c08185070ada 0x282c5bf80e71286) (w 0x1d3c269874c8bdb 0x1f3426987ca8bdf 0xbc2f785ed0f9b 0x42c08886170206)) (q (w 0x2d7e13d82b68bdb 0x17b62f185ed02ad 0x13fc280867b1109 0x2aa61238aa896ff) (w 0x281a3e6c02f0f99 0xf5a2f6c5ed12e2 0x134c437445188a2 0x18941144b8390fa))) (q (q (w 0x21fc26988708c4b 0x255c2698872970b 0x8a44d7855492af 0xf541cf8a0b03da) (w 0x13dc4dd4b878f9a 0x1b1c5c34b89866e 0x144435d86b30c5a 0xd641ba8a070342)) (q (w 0x1f342f1863116fa 0xf5c28f85ed1706 0x17044ab45ed9276 0x220216cc2cd05b2) (w 0x2e124abc87309a6 0xe7c2ab4b8789d6 0x24ec1ac81ed07b2 0x19ec50384eb0a26)))) (q (q (q (w 0x5c3e684f3170a 0x2dec088810b0c2e 0xdd428d46179416 0x1f340cb81a1140e) (w 0x274447386169717 0x39c5c582bb0c7e 0x40c2f785ed05b2 0x178c3188b7b16fa)) (q (w 0x223216ccb7b16ea 0x178e28085030afa 0x15f4579839908b5 0xe641ca845a8bdb) (w 0x2dd60ac876c8c2f 0x135a5bdc0810459 0xa9417a42d985b2 0x28725c5c5bf149a))) (q (q (w 0x287622e8459006a 0x2e365b980330ce9 0x232a34fc45f0d3d 0x14725c7c5d305c6) (w 0x2e3a5c8c033006a 0x3fc22c85ef08be 0x24d43e681550812 0x24d416c45ef85b2)) (q (w 0x68445e89d8926b 0x2e0c0ed89a2917b 0xd5c4ab85ef05fa 0x2cb44a1896515d6) (w 0x33422c812d050a 0xbc26b809911d6 0x22f45be82c9126a 0x1dc3e68a0706b2))))) (q (q (q (q (w 0x622f7c2d902aa 0x12840b682ed00e2 0x116409685ef06a2 0xb2414280bf019a) (w 0xd6445e8b7d11d6 0x2340a98077005e 0x1f344a189350132 0x55426b8b2d140e)) (q (w 0x9ec37145ef85b2 0x3344758b7d13b2 0x2e142f7845d07ee 0x2640aa8077005e) (w 0x281c49a82d909ae 0x2e1c50587cd03da 0x17be49d8a0b140e 0x17bc1ba84f30a39))) (q (q (w 0xb6426b815512ca 0xabc27981ba8bdf 0x135c04c8375005e 0x1b8e16c815512ca) (w 0x2df416382cd1271 0x1dc53280cd0dc6 0x24c2f78177032e 0x1f340aa89650132)) (q (w 0xb6426b808d16ee 0x144c2758a0a8dc7 0xd645c28a07032e 0x70447580cd08ba) (w 0x17bc0bb802f0dc6 0x5544b280990126 0x2e0a0e0c2d909ae 0x18b411682490b06)))) (q (q (q (w 0x7640e981c10d76 0x1f345bb86e3037a 0x65c0468077005e 0xb6426b80990bde) (w 0x43c084891c805f 0x2c00981168383 0x135e0e0815685b3 0x1a4a2f7c7ad0aa9)) (q (w 0x1a4e1148305032e 0x2d6a371c62d0be6 0x1eb616482c5021e 0x14623e6c0d7024d) (w 0x65c11448bd8a6e 0xbe0178910926b 0x1364438827b1479 0x58452380f11292))) (q (q (w 0x58c3938245005e 0x259a488c4d9005e 0x1c9c3b88313048a 0x55c03b808d02ba) (w 0x42416380c9147a 0x24e651c802f0ba6 0x285c49dc15d0285 0x1eb40cb89390f42)) (q (w 0x28e401789110fce 0x154a488c4d9103a 0x288249cc1ed09d6 0x24ba4a1c10f0212) (w 0x7b451e494986de 0x21c413d89f492af 0x268e0cb8a2a92cf 0xf544ecc3bf0759)))))) (q (q (q (q (q (w 0x21b44ab822b00ee 0x195451c84e911a6 0x58c3938245065a 0xbc48882cd0ba6) (w 0x255c43649f589b2 0x281e0cb822912af 0x282e28c881d09e5 0x195446989570455)) (q (w 0x58c3938245065a 0xbc48882cd0ba6 0x281c165495789b2 0x3c43f381570192) (w 0x1dc03c804101ce 0x206c3cf886712ae 0x584523815d0ee2 0x19642ff865511a6))) (q (q (w 0x58c3938245065a 0x117c48882cd0ba6 0xbc4fa8a29075e 0x255e26c881d1282) (w 0x104073814302ad 0x1dc440d879f10ce 0x7bc1154a0789b2 0x2644368a0700f2)) (q (w 0x28a41d789570f42 0x28e44a089f508be 0x584523815d103a 0x19642ff865511a6) (w 0x58c3938245065a 0x244416685d309b2 0x1ed42c14957805e 0x17940f28a3c8f6b)))) (q (q (q (w 0x1e403e828b0bc2 0x8b411482fd015e 0x6e40cb81d51442 0x232c5218a0b0a5a) (w 0x16c428f87b51492 0x255c43982f908da 0x195432c88d30df2 0x1c9c5238245065a)) (q (w 0x2444166816302c2 0x1e7c433802f0ba6 0xbe611184d91036 0x11b451d80e716c5) (w 0x206c3cf886710e6 0x1dc417c80930092 0x17fc0b08a4702ba 0x174c166832d0cb2))) (q (q (w 0x13640b18727048a 0x602488ca39005e 0x14cc0ff83910f9a 0xbac17686c3002a) (w 0x3bc3f385e90bce 0x219c51d80f101d6 0x12426c881b0f3e 0x19b21c8c5a5059a)) (q (w 0x3bc3e6c5e907da 0x49c09280d901a6 0x219c1c881d10a5e 0x12426c881b0f3e) (w 0x1f43e64127859a 0x72408f822d01a6 0xfb430941d183a2 0x10fc0e885330d7a))))) (q (q (q (q (w 0x1694093846308d6 0x219c4a085071222 0xbe4024881b0f3e 0x584523815d0ee2) (w 0x19642ff865511a6 0x9142e982cd065a 0xbc26c81630e4e 0x1a42ae8210824f)) (q (w 0x9140e8c31903ce 0xeac4be83d28423 0x25040178a29092a 0xe4651c80930016) (w 0x17a41168027023d 0x52405c80a1014a 0x35c18b829d029a 0x181c32a88d30bd6))) (q (q (w 0xcb432c85ff0cae 0x28ea050c2450ba6 0x36423184230886 0x164c25980a10cda) (w 0xfb41c885bb09d2 0x207440d879f10ce 0x17fc0b08a470092 0xbe443682110cb2)) (q (w 0x9142e9832d0cae 0x5743b881630e4e 0x148c43984d9005e 0x49c52185210a4a) (w 0x1ed452484d9059a 0x286017822302c6 0x296223843d0081 0x36628684eb10d9)))) (q (q (q (w 0x117c51485b110e5 0xdbc1d5892f09d2 0xbc2e983d707aa 0x28e4049881d1282) (w 0x36606c8870823f 0xfb4052811f1486 0x219c3da8a490142 0x124111881b0f3e)) (q (w 0x291c0ae877105f2 0x1be432a86b102c2 0xb3419686590bfe 0x58c39382450ba6) (w 0x362050c02f09b2 0x2962bc855b014a 0xf541eb83951579 0x28e417c80930a0e))) (q (q (w 0x174c50940d98142 0x36408f8a42824f 0x196437c80a10a3e 0xbe42e982cd065a) (w 0x13640b18727048a 0x147c08f40a1805e 0x219c2e980a481b3 0x12426c881b0f3e)) (q (w 0x47e2a08aba814b 0x290c43680a51492 0x266c093887301b2 0x196c35886f90bfe) (w 0x174c19686550cb2 0x28e417c80930016 0x584523815d0ee2 0x13640b18727048a))))))) (q (q (q (q (q (q (w 0x25f2052c51f005e 0x88400a40d9872a 0x17342e785a1029b 0x19402c83570a8a) (w 0x16fc21983d30756 0x24c4a0839109d2 0x2c06c802f1472 0x2c40e811f04ce)) (q (w 0xbc0b18a390126 0x28a453985be823f 0x14f41ea83ab06ae 0x2941718873023e) (w 0x24c111881d1282 0x5845238a3905f2 0x296050802f09b2 0xbc2e0897f1451))) (q (q (w 0x24c26c881d1282 0x2940508a3905f2 0x34c01e8aca8143 0x48c0928a3b0682) (w 0x23e44e1803f0082 0x206c3cf88670a0e 0x11b4049804909b2 0x15440f38b88807f)) (q (w 0x34c01e89cb0aaa 0x270c091812501ae 0x29241ea88f9073e 0x290c290852910da) (w 0x24c024879f007e 0x5743b88a3905f2 0x1954362846d014a 0x196437c81270bfe)))) (q (q (q (w 0x1c9c12285d3065a 0x28443982e302c6 0xbc0b08a4709b2 0xfe1c9897c807b) (w 0x5743b889671479 0xbc0b08a4709b2 0x2860738943127e 0xca40cb86470ca9)) (q (w 0xb4c2e983131296 0x291c0ae8771147a 0x55c098802f02c2 0x24cc26c89310142) (w 0xca2052c03d148a 0x28f418985d311e6 0x1f9c0a180c90ee2 0x55c017815d014a))) (q (q (w 0x24cc26c89310142 0xd2c1d640d3807a 0x78c11e81b512fa 0x34c32a88df0612) (w 0x28f40a18313001a 0x55c09880a50fce 0xbc0ae87710142 0x28e452283d707aa)) (q (w 0x24cc26c803d1262 0x11b446e8a488143 0x17042e4887315e6 0x290c06c839309d2) (w 0x65c16081b50d5a 0x1940ab823d05b2 0xd64050800b00c6 0x24c42e983d507ae))))) (q (q (q (q (w 0x28e401e8a451266 0xbc0b08a4709b2 0x19c03489ba807b 0x1a6275858c80cf) (w 0x1c72050c5410af9 0x23f2052c7fd07ce 0x1cca069c5dd048e 0x210a06bc87d07ca)) (q (w 0x18ac117411f96ba 0x4960d0894c8247 0x211a093c41f0fc5 0xf8c44c421187c6) (w 0xd0650085d485f3 0x224400a800f0cdd 0x54007878c86df 0x5dc11b4391900e))) (q (q (w 0x65400a800f02f2 0x8dc02d8ac687a7 0xf9438e405b8472 0x641c8441f8ffa) (w 0xf4e00c83d28723 0xdf2211c427081d 0x75411b443395f6 0x15945a8443d83b6)) (q (w 0x110e1f289e4887f 0x2034223c3f50e39 0x111e0af844688c7 0x2874235c1b5013d) (w 0x1e0423c87388a5f 0x21cc23c874c8a8b 0x18ae30b85488c0f 0x191e40184b90ecd)))) (q (q (q (w 0x72020c0ed0081 0x1b1604b808b0122 0x263a3dac3e30e65 0x53c0b647cd8226) (w 0x23ce01a815691bb 0x23ca47ec09f02ad 0xf9439841118222 0x24461f2872691e7)) (q (w 0xf8c3a449339082 0x25061f28736927f 0x13ac3f7494390a2 0x25361fa87109297) (w 0x21f24abc3e70e91 0x21024b3c84316ba 0x1ed4391497f87ce 0x1ed64b384438886))) (q (q (w 0x259e5c881b70475 0xde01880370475 0x16f42df83991539 0x8ec02e81fc9377) (w 0x76c0ea8189087a 0x270e2908578887b 0x14dc2bf49cb848e 0x27d62a1858293cb)) (q (w 0x16f2500c25d0b05 0x281e2d085d1054a 0xdfa505c3a3095d 0x284e2078ae7001a) (w 0x78450bc3990a95 0x7b42a94a1d8b72 0x28ee29f85189443 0xe044be83bf0f29)))))) (q (q (q (q (q (w 0x133418f85d0947b 0x177c16988289487 0x13ac474870a948b 0x1806200860091d3) (w 0x1d3a523c1770f59 0x2202524c46708da 0x2926524875d08d2 0x29ce42a84790e95)) (q (w 0xa8c54ec0cd050d 0x2b1e2e384e89577 0x218a565c39f13b5 0x20fa539ca4914e6) (w 0xb125aec74908d2 0x263c48e4b778546 0x115c1ca8a7a96fb 0x1d6c234887e9707))) (q (q (w 0x2e1e02e8236970b 0xd44263856b0ba1 0xf0e04a83c29713 0x8ea5c3cb870475) (w 0xf5a5c7c1dd03b2 0xeb41ea4b9381b2 0x29ca5cbc34b172b 0x16ea5ccc45f0b82)) (q (w 0x14141aa8501093a 0x1adc3cc4b9b869e 0xd4424e4b9d82ee 0xcfc2794b9f8696) (w 0xf621b803c89e7 0x1d2211c0cb0845 0x44c0e0405980b2 0x70619d842c80eb)))) (q (q (q (w 0xdc2216c33d145d 0x136c534437189b2 0x135e31884d6945f 0xca24e5c5d71395) (w 0xd542fa4a698bbe 0x1bd600686f48beb 0xf0a559c4db1565 0x265c4dd43c38016)) (q (w 0x290e0c88a429377 0x1b7a477c5d711dd 0x64453146df89b6 0x1d8626d876094c7) (w 0x25aa32ec5d90cb9 0x5bc5bc496b89b2 0x1bee27c86fa96f3 0x14ba5d0c5df14a1))) (q (q (w 0x137455c452f8066 0x26f62ed89bc9573 0xea252fc5db14bd 0x135456243a989a6) (w 0xde626c837889ab 0x2aa2562c4891649 0x136c3764aa98bba 0x19de26e86768ddb)) (q (w 0x2b3a26cc4d90c01 0x177446544dd89ba 0x232e18987028c03 0x2b621c8c8070721) (w 0x6cc33a4acf8062 0x2e8e10788e495b3 0x2a1a5d2c4eb0a1d 0x14545a44a878016))))) (q (q (q (q (w 0xac0d34ba78076 0x1c4c1f2876c9753 0x2e1c10b81fc9757 0xd842884bad846e) (w 0x2ec60848a4e975f 0x1cba5d9c0cb02ad 0x340de4bb587ca 0x140c2bf41bd850e)) (q (w 0xdfc22d457f8a02 0x2ee65d68580976f 0x2d1c5ddcb9712f9 0x16e030805a977b) (w 0x2efe28c8afb0a95 0x2f0642883e70e6d 0x625e1c3e510a1 0x186c0d34bc59762))) (q (q (w 0x2f2657c8532978f 0x18c25e5c5370b79 0xbca5e6c113171a 0xd7c1fc4bcf8132) (w 0x6cc0bb4bd186ce 0x43c5b54bd38f5a 0x2d6c1624bd58212 0x16f415182c697af)) (q (w 0x2f6e00c8b6a97b3 0x3c00a80190d45 0x10cc28e4bdd912a 0x2bfe0848afe8867) (w 0x2745e98bd512b6 0x4240ab4bdf8d6e 0x247403a896497c3 0xdc442a4be38022)))) (q (q (q (w 0x2f9e43f8be590ca 0x155a5f4c9db0865 0xd645a34beb8746 0x2fbe2b2858097db) (w 0x2b25f8c42908b1 0x41c16340ad811e 0x2fd6200858a97e7 0x213a239c4730ce1)) (q (w 0x5f25fbc73507ce 0x13fc00780150032 0x2fee00c817697f3 0xab2328c6110ca1) (w 0x2a22215c42b0852 0x18f44784bfd89d6 0x23c629085ac8c7b 0x19b25ffc25f0471))) (q (q (w 0x18345e34c01933a 0x300e0ee8bbe978f 0xb1a602c4011571 0x6d41624c07821a) (w 0x1c3638683709813 0x2942605c53b0b05 0x44c5b44c0d88ce 0x2d040328be8981f)) (q (w 0x6d4219809d1302 0xae25f4c4f30dea 0x55422d4c1184f6 0x304e1b6848307ae) (w 0x3c3544c15925e 0x305e4448019002a 0x306600c800f02f1 0x1e62053c0a70295)))))))) (q (q (q (q (q (q (q (w 0x211c00c8015001e 0x21240d087e29837 0x30162758c04983b 0x13ac51086e50b19) (w 0x14dc30f46e584f6 0x1404281857c983f 0x308e275886a9843 0x16ec2e6c5cd09d1)) (q (w 0x28844fe82b6984b 0x27f613d84eb0342 0x14d41da84191591 0x16442c6838b039a) (w 0x8a428785130aae 0x24dc27581ed13fa 0x271431f89d111ce 0x68413d82b70c76))) (q (q (w 0x18fe040884e8c77 0x27f63ee81ed0fe1 0x1d6c2ec847914a1 0x1e82564c02f10fe) (w 0x309e34187a50972 0x5400c800f0f49 0x30ae0fe82389853 0x30a2616c00b0066)) (q (w 0x3c3354c2990ee 0x30be44280150032 0x68411488bb16bd 0x200c43d887903da) (w 0xdba45dc87f0fd2 0x28fc2ea436f8032 0x1fdc0d0889c947f 0x30ce05d85909863)))) (q (q (q (w 0x2d9a61ac4cb09d1 0x2d9e1168229009a 0x1b7612386dd1395 0xaf261bc2470655) (w 0xa640c04c3984f2 0x25da14cc4fd038e 0x10045774c3b8b42 0x141428085ba95df)) (q (w 0x17402b814c987b 0x1fc40d0889680af 0x229a0a6c22d1226 0x20a261fc5dd0bb6) (w 0x2e1c3d6482985aa 0x310e0458bfe9883 0x12ba516c18f1459 0xb8c534460f8c1e))) (q (q (w 0x15e41f48ba294d3 0x311e4ce86f2988b 0x16b4237829b0b36 0x1e72624c3290b62) (w 0x2a62625c25704b6 0x73c5e44a99836e 0x300a626c57907de 0x6aa601c91b036a)) (q (w 0x6ae114822b0046 0x16aa627c0270351 0x3116622846f0b2a 0x23fc188830f164d) (w 0x2efa593c2470656 0x27c25c7c519171e 0x18640d54c51811e 0x108446a4c538bca))))) (q (q (q (q (w 0x11bc30c8a510356 0x175433685e50c5a 0xcac0f68b270622 0x235647f82e105ba) (w 0x14845448ba90a1d 0xbfc2b88552964f 0x1f464ce87d09753 0x8e262ac9d10aa5)) (q (w 0x2e442194c57812a 0x316e24c85be98b3 0x17520d7c1af1475 0x9643ce45c38b86) (w 0x2bcc1eb4a3b84ba 0x5745204c5d9446 0x3186098895a98bf 0x8f459f803b168d))) (q (q (w 0x3196098815698c7 0x319e04e83e5107d 0x2d2229cc5390b05 0x158c5144b498066) (w 0x24b625c892c98d3 0x1792635c4190b39 0x15943ce4c6d8c32 0x2c162c98b0498df)) (q (w 0x235a638c5410b05 0x5740174c73805e 0x57442a4c758baa 0x197c63a4c778bbe) (w 0xb4c63b823f065a 0x319c11d4c758e96 0x17543218b5f032e 0x56c01788550e4a)))) (q (q (q (w 0x29da633c2d302ba 0x319c4304c798276 0x1f940ac874b18ea 0x1952633c7ff18ee) (w 0x177c11f8b5718e6 0x1dbc3ff816110aa 0x29044db4c7398ce 0x31d632a88df10c2)) (q (w 0x1d2c3f282d3064a 0x319c3b7831318e6 0x13a2639c23f0ffe 0x290453a4c6998d2) (w 0x584017886104f6 0x319c3b783130fca 0x31d41944c7b8ffe 0x1f9463d874b05a6))) (q (q (w 0x1ffc633876f0626 0x217c634858098cf 0x176c2ee885510c6 0x31cc40c88590bbe) (w 0x9ec53a4c6998ce 0x31d6045823898e7 0x237c4db4c7b83c6 0x17242be4c7d8caa)) (q (w 0x3206497854118ff 0x177442a886310be 0x216463385df0bb6 0x31ba633cc691032) (w 0x175c4784c69887a 0x298e2178a6291e3 0x8bc28981ed09e1 0x17ec07c80210052)))))) (q (q (q (q (q (w 0x9bc13c8ae30c2a 0x68415b82bb16be 0x144c1c5853484df 0x58c39242798a1e) (w 0x5843a544f1848a 0x66415b4c6f85a6 0x7b442e42d785ae 0xd060f683409907)) (q (w 0xbc430827b10ba 0x1ffc3f288550bbe 0xd5a642cc670f92 0x31ac2c84c878ac6) (w 0x1bcc2768c6b8b1a 0x32262f285eb0c2a 0x166a645c2d1059e 0x11e42408ba10842))) (q (q (w 0x90c2f586f304de 0x245c5af82ff0452 0x18b432186f90d6a 0x177c0d085d50e12) (w 0x31e2137c30f0622 0x2dc20385e703d6 0x27142c685910b2a 0x1552240c6670e0e)) (q (w 0x179c0298aa91606 0x7b453b80b301f2 0x185436b848109da 0x6042f285eb0bfa) (w 0x190c5af82d7033e 0x175453c86c70cbe 0x9bc430827b0e0e 0x1f943cd8857102e)))) (q (q (q (w 0x177c0178c670f92 0x3214187831110aa 0x14e4a788630ffe 0x214c20e84211249) (w 0x179c05b858f0b3a 0x1bcc0f583010042 0x6042f58229045a 0x2d7c15e82d10646)) (q (w 0x18b4321886104f6 0x68438385d5138a 0xbc3cd8857102e 0xc3c18888550bbe) (w 0x27e4645426f8b4a 0x9ec18882b70646 0x120609d885285af 0x12042f3813910a5))) (q (q (w 0x31ac27681ed14ee 0x17942f586150de6 0xb5c0cf81990302 0x17544e2862d0c86) (w 0x9bc430827b0e0e 0xbc3cd8857102e 0xc3c18888550bbe 0x1ffc64280530b4a)) (q (w 0x14e63387c90fca 0x14ca137c1e50451 0x8241078579071e 0xc4c0ae876e85af) (w 0x237c64183048903 0x1f2427883250caa 0x31bc24087e504f6 0x319c3f287ff10c2))))) (q (q (q (q (w 0xbb43ce405380a6 0x1a4423d453385d6 0x159c457447b8c26 0xc122b3c5810b06) (w 0x2e414145fd83da 0x2d6a05cc309060a 0x2da41628b87006e 0x29cc52f4283836a)) (q (w 0x1bdc32a88630e96 0xbc42a85df11ae 0x1a4663485808ccf 0xcb411f866705d2) (w 0xbc16688d70caa 0x1f9602988550bbe 0x154a457c4eb0b21 0x2d0a492c2ff1606))) (q (q (w 0x2814196494f970e 0x163428f85a913f3 0x65c42d84eb0a1e 0xb1c1648b6904da) (w 0x19544e286b50202 0x235c38387090cce 0x177c017885d10c2 0x1f94431805310aa)) (q (w 0x28ec34847e590be 0x17425a1c05305d6 0x31a62598c67861a 0x16fc22f8a510e06) (w 0x28ec24d85a10af6 0x14c42f85df047e 0x16f4531879c98df 0x143c28f849b0b82)))) (q (q (q (w 0x218427587090d6a 0x310442d8197035a 0x2d0c42e8c6f0506 0x14c40c885f0fca) (w 0x1f9642a85df005e 0x195437b8c490659 0x3f448e4a638bbe 0x6d42798bbe9687)) (q (w 0x2c9a624c053087a 0x944126830f18da 0x1ad4196832909d6 0x235c384865514c6) (w 0x1e6c42b885b0a42 0x218c2ef8053055e 0x21746248a638ffe 0x15b442a802f059a))) (q (q (w 0x2182624c7c90fca 0x311638183ef188a 0x1e6c42b8817047e 0x177c46b86f70db6) (w 0x23c56d80b898df 0xf8c593883f09d6 0xc8c30687250c36 0x1e6c42b824d04a6)) (q (w 0xb8402987c9055e 0x1ad42ea85f305ba 0x177c3ff802f0e12 0x1bdc6378c4510aa) (w 0x235c17082dd0db6 0x205c42d8a630a42 0x177c017879b10ae 0x27c205cc86310aa))))))) (q (q (q (q (q (q (w 0x13cc60149f19896 0x14c2b688190506 0x1f94624885d0172 0xac2f340b98f92) (w 0x15c41d3850f0a1a 0x9fc17f85530aae 0x26740c086f318d6 0xcb41948b1904a2)) (q (w 0x195436389c50d6a 0x13ac46b87070e12 0x205c42d886110a6 0x16942ef879b10ae) (w 0x1d2c166885d0ffe 0x14c29981ff05de 0x2e44628843294c7 0x6d44f8823b09e6))) (q (q (w 0x27c602982eb14c6 0x16842a383990b7d 0xfa45854a638936 0x9d422f85eb14a2) (w 0x7fc2c68b0d0b82 0x164c28f85230a4a 0x6b44dd850f0f3a 0x215c40b87c5032e)) (q (w 0x2184029856d0f36 0x1c2435a8707138a 0x298a56dc7ff10b6 0x21842758adb0316) (w 0x2154017805310b6 0x1ab45ad4adb8ada 0x2bec28e803906fa 0x6d45b482c509e6)))) (q (q (q (w 0x2e442e89f115b6 0x14c40c87c90fca 0x2e642a85df005e 0x166a1bec1e11521) (w 0x10762d685b1083a 0xb842cdcae10ac1 0x1c0c1968311061e 0xed44e388d70caa)) (q (w 0x13ac51085570ab2 0x1e6c42b856d10c2 0x1b1c42d81ed10c6 0x177c3ff802f0e0e) (w 0xfbc46a47e590aa 0x217c12388d587d2 0x235c32a86f70fca 0xabc3cd8857102e))) (q (q (w 0x21542ef802f00a6 0x1f9642e87ff10c6 0x28842ab83b50ac1 0xb8462949c78d8e) (w 0x18b4188830f065a 0x235c2ea87030caa 0x14c157879b10ae 0x218c42a85df005e)) (q (w 0x27c628387ff03da 0x914392815f0ccd 0x199e3f2885d13e2 0x235c32a86f711a9) (w 0x199c42f82470bbe 0x215c40b886310ba 0x14c15787ff0f36 0x199e05c8855005e))))) (q (q (q (q (w 0x8a41da819b0b35 0x1b1c49b8a210aae 0x218427587070e16 0x215c3818311061e) (w 0x1ffc0f6856d0f36 0xed436b85608fcb 0x9d451085570bd6 0x13ac38383410d8e)) (q (w 0x15b43cd885710c2 0x90412187ff03da 0x271c38348d58fca 0x17ac36b886109d6) (w 0x90c12088d5061e 0x216c42e81ed0fca 0x177c3ff879b10ae 0x302c3ce47e58ada))) (q (q (w 0x1c0c11f89e50aca 0x271e02985370936 0x1e744f8c565154d 0x14dc24d84f31526) (w 0x14c42a802f0fca 0x2a462ef87028fcb 0x1c6612385df0e31 0x9fc56dc6f318d5)) (q (w 0x71c0278b790bd6 0xcb42ab89130452 0x195436389c5126e 0x13ac46b87070e16) (w 0x1e6c42b881710c2 0x1c0c188830f03da 0x217c12385a510b6 0x237c3494ae190ba)))) (q (q (q (w 0x177c195865511a6 0x1ffc42e81ed048e 0x27b2349c0530a66 0x34c1f183c100ee) (w 0x13342e885590ad6 0x126c2d0851f0a7a 0x1dbc2798a930f3a 0x206442c86930626)) (q (w 0x1c64570885d03da 0x177c02987e510be 0x34e3ff802f10aa 0x1c922b5c2471521) (w 0xe4c24e83f502ca 0xb342de85c10b3e 0x8a44698655065a 0x177c28c8517032e))) (q (q (w 0x1f9442f824710aa 0x20fc59a87248d27 0x1f1428a83e307ea 0x1a4c29e8a430b6a) (w 0x217c02988551032 0xcb228ac18f0fca 0x234c32a86db189a 0x2c243e246938bbe)) (q (w 0x146428f85790dc2 0x15643498229032e 0xc3c3b784f30a2a 0x63c0ff856b0626) (w 0x7b4570850701a6 0x1f9442f824710ba 0x215c05c86670b4a 0xbc02987ff0f36)))))) (q (q (q (q (q (w 0x155a05cc8550bbe 0x34e27587070d8e 0x14562f586c304f1 0x1d2a2b5c1670e95) (w 0xa94162466782b2 0x317c3ff46938542 0xb8c2b5876e8dc3 0x15ae195832d0626)) (q (w 0x232c17186670edd 0x23a2333c5db065a 0x2740cb883f06ca 0x179411c82370bc2) (w 0x78c0f881e904fe 0xc2418382e105ba 0x199c11f84810652 0x215c40b8707124e))) (q (q (w 0x216a333c5db0f36 0x235c32a866717d2 0x218c2ed80b90dc2 0x14c42e87ff10c2) (w 0x1c662ed88d68ccf 0x176c05c856b0ffd 0x2e438c865509e2 0x15ae33387c910c6)) (q (w 0x199e2408c5f0611 0x28ec3ce85650b09 0x13ac287851f0936 0x65c0da81ad10b6) (w 0xb2c04880748e33 0xc1c0f1826d047a 0x1c6424086e10612 0x1ac446f805310c2)))) (q (q (q (w 0x1d605c885d0ffe 0x1d43e481ed0ccd 0x217446b85dd10be 0x237c2b580b90ffe) (w 0x8e412986c480eb 0xb1c0f1885f0212 0x1ad413683090e32 0x17543848a750be6)) (q (w 0xca411f82cd1882 0x206424086e10656 0x217443087ff0172 0x14c2b580750caa) (w 0x15440f4859a8ccf 0x1acc1d186c70aae 0x1a4c3568719107e 0x16cc5d885d117a6))) (q (q (w 0x158c2c0857d1476 0x25bc5148495075e 0x215c16682db05be 0x1d2c43087ff0f36) (w 0x2e442f805302c2 0x1a42362c8591032 0x28a2348c05305d6 0x8fc348896f12ea)) (q (w 0x206442c86c5064a 0x216c27587ff0902 0x217442f80b917d2 0x21842b580750caa) (w 0x177442f8c8100a6 0x2e440c88590cce 0x216a333c8530ad6 0x91c42f88d5138e))))) (w 0x2e4240885d0656 0x19543ff86670f92 0x348c56b00ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019736582),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(23,1835103),(27,96768768532615),(30,778327),(31,1035947225669755014),(32,25577393810342749760629556947743772732714110763015),(41,14362787926),(43,584376614251204040031361687691),(44,111611974123661),(45,7158129430351393734795),(51,16616688715103144019930474951534026758),(52,13651113095330943262770),(56,923333041904107668),(58,227063513202774),(80,136905372827849),(82,113259362263098),(83,85837127663791151585116177),(86,7637744776267170939016),(92,15034138710),(104,11677712430),(105,38689869460746878073782314),(107,1080987065535823951),(108,1049465171377447046),(109,1121523315305160857),(111,1121523315976560841),(127,118211795427475),(136,118210855911559),(143,1008919575893254240),(144,100067437764751),(145,4722789847075960176654),(146,38689426680315922522431502),(147,1008919578443644982),(166,91282385702865980080119822),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(211,10846928735012546469894),(212,10847144907794660253702),(213,747804643539490373091471999016),(215,1121523315976298665),(221,8523413684433464967302),(222,8486313020257289437351),(223,1035927981128999046),(224,1026942225639629000),(232,1032476148866230692937556271121),(249,2028384577127457100133599765872650),(250,2150183021712667094620374800023562),(251,10994736881380184383498),(253,11678351531),(254,11544125578),(261,3166841946426044125748030028604974470801891354),(264,125907906732129),(270,61479228978961233119319965065135325250),(298,2271877479334687806636249575604240),(307,131953275027600),(308,136904768684149),(311,11142099159290017587238),(316,891425031574052344718489354278),(320,11289668611578937106450),(321,8523269561548874842287),(323,12081062034),(324,12215279762),(331,819741454247182390),(332,14905496164052754554914),(334,126034796609696959604080660),(341,4722911480553272967224),(346,75264524628598619060764866),(363,7464818089662154145019176805572648),(364,963870386017198219),(370,2332704912893443004169322554957849),(377,113812943519879),(380,1080990361252012111),(381,1441222253261217809),(400,103915929870492),(416,38689574254271261716135983),(417,14794739153262386675778),(429,9187564041576979824834),(433,75264192600716640590938286),(436,12027664488512367419398),(437,6937391252185562137352696987500616),(439,1026919682631073906),(440,12618090910408166268950),(444,12618090910408166268998),(446,1040455771153162409),(447,1035941177416278150),(448,8486466158039662133442),(449,1035945575865442438),(450,136903694680245),(456,98967590600762),(459,4722614207239979999254),(464,1121528813870399686),(468,1427404240209083502869363181046295735891935266),(470,13691871370),(473,1630361895557636173),(477,927841588461051958),(481,968387731553378443),(489,8412526042313250930856),(508,2028466291749516060052333485178886),(515,12470404365078758055954),(517,14363033811),(518,117661972979858),(519,14228807826),(520,14363025554),(526,931043344366741608341088698420),(527,113259362132026),(529,14832787611),(533,7859263338288086687922),(534,1026942225236975816),(537,8523413693231168536710),(542,12416573609),(543,16174669997),(545,131955220938849),(547,84120223621178),(552,977399330801049742),(561,131951059804218),(565,571990564581816351695794421894),(569,20106601897586539520666268628722851846),(573,2434136767347830231678982132613144),(576,1013427569674395707),(581,8412692696941886718105),(585,9187505488733100589209),(587,13892149319),(589,136904768413877),(609,247616118703174372530829410332),(614,1026942224498704541),(616,1008927826257715356),(618,12618009843415447429145),(619,824243403734728790),(620,34760011924705551143452694),(622,284758853980834210783664201807),(630,194620672491619),(631,194621209362531),(632,1013427569674297391),(633,227),(650,487304290122605574901487157182466651111458),(663,4361238061868040971532107659731082),(664,13282160193960348811304),(665,9187442420744721891414),(666,13282196226605859799080),(668,132506654941360),(674,9150287705671201398812),(675,1080992019110232232),(676,1117020816129196200),(677,1117024664621220008),(687,269902968788123804504984715298),(688,1639371844329504812),(691,75264524628591470422917293),(693,136353803911254),(695,38690090848697360352739384),(703,16175112368),(717,277331515718200797126260490274),(718,1675405039931916340),(721,136355885252788),(737,4722789854223926640666),(742,134706081046744),(746,28992077918),(752,14351864145614343323654),(753,1876080),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,1085497266998419606),(759,13356375032561155268650),(760,1544765462205054998),(761,3547451),(762,1121528264047395029),(764,3318031),(765,3186967),(766,11585037196439035723823),(767,3449113),(768,4464621029226359226415),(769,3186971),(771,1116976276981891161),(772,3514653),(773,3547421),(774,14499591230488700059682),(775,232760536037143348928926007322),(776,14794739135668052885538),(777,14499591248083033849922),(778,3187043),(779,128107534688406),(780,3186983),(782,2150183023526277184971203076702218),(783,8560329705972183711912),(785,3187015),(786,1445681871819456550),(788,13893157015),(789,9150634525731381903510),(790,3547439),(791,118761685901447),(792,118209782169742),(793,3219763),(794,1400676665629884486),(795,136904768422005),(796,1914089222441615402),(797,163354646046384696539016463816118745096239),(798,1035947225669820618),(799,927804198555361295),(801,3547447),(802,3350841),(803,1008892084679827514),(804,1364623676401860634),(806,963152109616575732607795412998),(807,571997214079711165617330774162),(808,11695686131284848214050),(809,80273610948675),(814,4464548966684787441689),(815,3547457),(816,3252597),(817,2028448957264014187361744988487686),(818,14647165200672710262850),(819,117659488993366),(820,14942313105852063088706),(821,1035908187906162790),(822,15052993570294320398402),(823,80273610948722),(824,247614002861602096447494873094),(825,13208386729564038815814),(826,100616455241874),(827,284757342233196325944452268046),(828,3481935),(829,1044962122311327951),(830,3187027),(832,1080944184179867760),(833,702641815480746012),(834,3383639),(836,3449175),(838,12655551931824233791558),(840,117656334876758),(841,103916131229862),(842,1121520016703504534),(845,3514715),(847,118207567044679),(849,1116972981198831736),(851,3514721),(852,80273610948714),(854,7896138818633998917771),(856,3383655),(858,3449191),(859,13893132463),(863,36573511334576542389084185),(867,3416427),(869,264948790558054204299589271594),(876,1441222253462618141),(878,38690090848700109735526447),(879,32342381650910976496230442),(880,123709420126235),(881,1072111691360620170398830813226),(882,287236849716500806075570118703),(886,4722848418613416312911),(890,15503646855),(892,3449209),(893,2454431560583041301546289728946210),(894,8486331036855090684078),(895,1035943925054292115),(896,136905572950073),(897,70375052902448),(898,16174678121),(899,27918336094),(900,28186771550),(901,28455207006),(902,38689869402193485445652502),(903,13761568335255637671942),(907,9150670554529273585864),(926,684627416971264024),(944,284757342233196325944452268058),(961,1121531013564825817),(962,74962256293719262833090758),(964,819754099772031030),(966,80273610948666),(969,127008023109836),(970,13893206214),(972,927821796849270862),(974,963869287847886934),(976,80273610948698),(978,1008886590141939808),(980,64080595611984007657504902),(982,873799495061913738),(984,175933739761724),(986,131956429406352),(988,175934276632624),(990,123616539322239865447612450),(994,101167352152230),(998,968374534997622918),(999,1117024664621359281),(1000,2292159902540046336915620455915554),(1044,576527279065587760),(1109,8264925050529462878257),(1110,1639370194860736556),(1111,13651108587333000773682),(1112,1117005965339533409),(1113,1117024664017289336),(1114,196819561537603),(1115,196819561537571),(1116,1116971880479072305),(1117,69521499588894111922782255),(1118,1121528813870399654),(1119,113813010866315),(1120,9150621011627119288416),(1121,9150621011629736509529),(1122,126454307012669),(1123,9150666047626010296409),(1124,113813010899089),(1125,576512433309745181),(1126,4722911482203211235376),(1127,14564319433),(1128,1441214009541328913),(1129,3383599),(1131,27717009502),(1132,4722911482202540408888),(1133,23690477662),(1134,554663635456598577389639958668),(1135,3383611),(1136,1080990364070625377),(1137,3579091739248066789424),(1138,2028448957264014187371642338213922),(1139,3481959),(1140,38689869460746878073749542),(1141,8486326530506415587462),(1142,4722911475605470642232),(1143,4464634545523806421080),(1144,13872496542763753201720),(1145,79171951534159),(1146,127008023109834),(1147,74962256293719262832951494),(1148,13892804747),(1149,11142297321521979711530),(1150,62266099870727869073277062),(1151,1441222257086496815),(1152,1080949679992873053),(1153,28723642462),(1154,113808983547975),(1155,1080949679992578107),(1156,13892698183),(1157,13892116495),(1158,101167352135703),(1159,113811266068646),(1160,79171347497039),(1161,11142315338119512449038),(1162,932354531118497878),(1163,1396182408629731366),(1164,2629947),(1165,1044962122311065775),(1166,963850593868234838),(1167,819733752497750062),(1168,9187577554574884929689),(1169,3449143),(1170,7383693398171521643463519716663340),(1171,3416379),(1172,15033442362),(1173,15033442394),(1174,104575662488404121520398365),(1175,1026944424931295426),(1176,78621121822766),(1177,113259362132058),(1178,1360178899908419626),(1179,3481903),(1180,109412029912708484048576559),(1181,123705461194890),(1182,1008884938055467054),(1183,927825093706129432),(1184,1116971880478941263),(1185,1117005966950203489),(1186,3383607),(1187,544999332492312632),(1188,69823878811473872481214658),(1189,8486321992267675230262),(1190,684626315781611544),(1191,96768768704678),(1192,1040432131183337622),(1193,9150593984536427307062),(1194,1121530462063755417),(1195,927825093705531409),(1196,1117015865104793657),(1197,113811198787734),(1198,113811266068650),(1199,14315123807345938333762),(1200,7158160941804285935750),(1201,96217603424395),(1202,14430003350),(1203,1040455770549117063),(1204,3416411),(1205,27506309415048039130251290),(1206,1026944424595751106),(1207,9187564039927108223160),(1208,127008023109774),(1209,136353804197974),(1210,16174915760),(1211,16644833409),(1212,2941271),(1213,1544791853705510950),(1214,1035945575462789254),(1215,113257281699857),(1216,1040432130981970062),(1217,2312442300053332916468614301057042),(1218,1035891143059628115),(1219,126450683011155),(1220,10469916733),(1221,15503745190),(1222,13208413754460270542886),(1223,7932924192900087103622),(1224,1008869545362612320),(1225,2170465435547780508135207559380998),(1226,972895731307430035),(1227,16711983288),(1228,132505715417264),(1229,3481969),(1230,15089945614031377539106),(1231,1860019635412615194),(1232,3449203),(1233,100615380688935),(1234,118211392684167),(1235,833263249520951440),(1236,79172421296218),(1237,1695939),(1238,1035927975893524519),(1239,16174129201),(1240,7969961822627082592394),(1241,113809588076679),(1242,3505147117172510924826),(1243,11585073225236054728730),(1244,136353267253343),(1245,9187577558973266985127),(1246,1085497260689260600),(1247,113643749955256794804297784),(1248,78620316352528),(1249,111225898316026438285582384),(1250,3416435),(1252,11142315338119445266446),(1253,13577348635934797389871),(1254,136346555850807),(1255,11879669898),(1256,3481963),(1257,136349642858551),(1258,1445688469694529562),(1259,1116988373153439787),(1260,14832722058),(1261,13893189807),(1262,13893189767),(1263,927841585306451985),(1264,1414224295265525786),(1265,1441222257623359536),(1266,1121528814205984944),(1267,113643491664804369251631160),(1268,34760122461037761619271706),(1269,96216797241383),(1271,13651108582383788974135),(1272,136905372786861),(1273,136355885293748),(1274,136905372336297),(1275,32644945174212514352021530),(1276,1441284387480010808),(1277,13355929156954310008879),(1278,100059182391339),(1279,35063092006408789468790858),(1280,132506721837225),(1281,132506990731465),(1282,16175136817),(1283,1121526065158389941),(1284,648580472641036335),(1285,104576031423286146071388186),(1286,819717261098401820),(1287,1080977172481187894),(1288,131953073455153),(1289,69521204589671502350762184),(1290,131951059410991),(1291,1117024664621359272),(1292,1013428127551529110),(1293,118211594215559),(1294,131957033476281),(1295,118211594494102),(1296,13355929156955920621615),(1297,9150670557827942875336),(1298,8412728726839155589314),(1299,968387729405657223),(1300,9187505493132019597506),(1301,100616455241779),(1302,136351858401432),(1303,103367400792108542938767439),(1304,15369617503),(1305,927821796849270879),(1306,113261912252470),(1307,113259898986520),(1308,14362984543),(1310,69521389052605890301542534),(1311,4722789847626051567654),(1312,963856087936098331),(1313,9003074067446503940253),(1314,436900844592824345),(1315,7158165463545855164550),(1316,1117015863091470423),(1317,977398780709625990),(1318,136905573990569),(1319,828762948898046099),(1320,576514084926357592),(1321,4722789871818260496410),(1322,18943669405368483423012558906721632274),(1323,7505387856700126030729720984199195),(1324,73752592532275843088703636),(1325,136905372786864),(1326,8412728726838417309849),(1327,13873392827809613414425),(1328,810743601982406702),(1329,75264487744095128357609640),(1330,1040449725517127830),(1331,13208413748962376736809),(1332,1441218407722090521),(1333,1085494518957400233),(1334,123314123386402266375880770),(1335,1035925232752582790),(1336,3514711),(1337,1117015867252736089),(1338,4722789854223926706202),(1339,4722789853673566847002),(1340,4722789852024635015190),(1341,69521204589670402503540930),(1342,1080963972637048849),(1343,819741450354417718),(1344,136904298954967),(1345,118761685434451),(1346,8486331036855090659496),(1347,10470252679),(1348,13208413754460270772294),(1349,824256049930616982),(1350,950360688727310483),(1351,1121523315976634537),(1353,1121523315976364201),(1354,13893189777),(1355,70126220951341723301773506),(1356,1040455772629491847),(1357,1121530463808970968),(1358,14161445043),(1359,614085967264501865862003212471),(1360,13208765035231608365154),(1361,4462635249165255837419295248351370),(1362,1040450275608510671),(1363,136905372827879),(1364,1441214006856900633),(1365,819733753772818478),(1366,100615380738099),(1367,1878060425422848074),(1368,1116992766971658265),(1369,38689869442725882091987023),(1370,238052857839672),(1371,2941275),(1372,2170475350252355925755882562535503),(1373,16443400371),(1374,8486466158039729242251),(1375,8486466158039796375752),(1376,8486466158039796351170),(1377,1035944476689227950),(1378,136903627759817),(1379,16443515096),(1380,1008889887535808604),(1381,13892968523),(1382,2271889873848535090615370251567138),(1383,118211594018951),(1384,1035945575932559499),(1385,1040450275608486035),(1386,4381495706021261461097490666356870),(1387,3039579),(1388,824254949143756935),(1389,123324084731801904668377138),(1390,118761685926041),(1391,819750800968704143),(1393,14315123789751940145186),(1394,136128400889713847613745612530154444308486),(1395,118761685942470),(1396,127008090284233),(1397,9187505488733838868674),(1398,1085494518957547718),(1399,111829918476942290041921591),(1400,1121523315976626377),(1401,132506990485703),(1402,511805949951477851509452113648690531991618),(1403,122407429021691294494851138),(1404,13318999609771288756258),(1405,127008761258150),(1406,226507985715248),(1407,101167351947411),(1408,9039931532844889342146),(1409,200118633340972),(1410,1666466566462398514),(1411,70126220951343373106135234),(1414,4722888963654916227154),(1415,132506721919145),(1416,13893156879),(1417,1121523865061089449),(1418,1121528814205862057),(1419,15101263965),(1420,1441222253462593561),(1421,1121520016703463627),(1422,112443752355270242096283730),(1423,16616688715104353167133541411229655046),(1424,1121523865061097589),(1425,14905419600110645796898),(1426,118761685901513),(1428,972895731106373779),(1429,9187564043225576104141),(1430,14430101705),(1431,932341891634348177),(1432,38689205305894383349112858),(1433,13355924648406880313355),(1435,14564352146),(1436,8523373161384344993938),(1437,1085463729074946190),(1438,932356186829086859),(1439,8486322025257252274310),(1440,96218408665226),(1441,64684283546847403920375894),(1442,1044962122311000233),(1443,13893157039),(1444,1049465169229701263),(1445,1040428282691272873),(1446,8265118744350733107257),(1447,13651113095330338922551),(1448,132506990272685),(1449,8486470663288824971398),(1450,4722636731286102032410),(1451,1441222253462552605),(1452,968389931650171026),(1454,7896134288640320413774),(1455,11437499272096421175334),(1456,8486322025256245641350),(1457,113809520967819),(1458,96218408771726),(1459,3367548648892260790728930442054176270729756678),(1460,1040432681274695830),(1461,7158124910807975280774),(1462,118211392954503),(1463,1040455773166624934),(1464,69823804979453883109982342),(1465,8486326528305781686406),(1466,113259965956124),(1467,1103483076057931942),(1468,2089335797133173826439968242941962),(1469,11142189231282564939793),(1470,6752183951195412414550),(1471,125908511481958),(1472,1878064824006098994),(1473,70428415467721786926940354),(1474,1008889887065841751),(1475,96768768655499),(1476,9003092095590183960748),(1477,9187577545776375971992),(1478,8486326528305781686415),(1479,74962256293718159898493070),(1480,127008760782983),(1481,8597218683924583137414),(1482,113813144846474),(1483,113812943519882),(1484,8560298174177856389209),(1485,1121522216330772632),(1486,6457112607209724887118),(1487,1008925627905581208),(1488,53332622934104),(1489,18112759891526742782501747786997104674),(1490,13208386729564038815782),(1491,128106460790951),(1492,7342512083313423121744144143638577),(1493,927827294809759772),(1494,130303940485286),(1495,13208337187767973437478),(1496,101167352160403),(1497,116008544264334),(1498,1035907085978312783),(1499,69521204589668203077222534),(1500,132502963740838),(1501,69521130766659259036942470),(1502,69521130766646064897409158),(1503,9150666051479267508390),(1504,1117005966950203505),(1505,1117005965339402257),(1506,8412544060559849750675),(1507,2028374673607142817089751238328326),(1508,2434149150677748454006948261855266),(1509,1121530463808970936),(1510,8486470648443270545554),(1511,13893181575),(1512,2089335804690251633263741172465674),(1514,7158160955548516860042),(1515,58639691477378641496719494),(1516,9187523484988258820246),(1517,4624869764775942602002249773301894),(1518,1116991675178483832),(1519,932346290217803914),(1520,100615649910926),(1521,878302542450212950),(1522,103371422682229364935557142),(1523,12618581870388051640342),(1524,127007955804335),(1525,13355924648408021327914),(1526,13892968519),(1527,16174678189),(1528,1103500670391722134),(1529,968375087236792473),(1530,13651113095330339184727),(1531,113259362271345),(1532,124806650757288),(1533,564559297457987292910505246854),(1534,108203325485551235583762502),(1535,1085463728873414798),(1536,2292159898610742275262896285294626),(1538,284758551638698843234070356047),(1539,968375087236792467),(1540,1040432681274720431),(1541,132506654736553),(1542,4722911471757179977815),(1543,1040449723772100783),(1544,11437499272096421175318),(1545,123709488226505),(1546,8412728729038178869442),(1547,98967590600810),(1548,68915929865476964667949194),(1549,927840490828922958),(1550,8486430115490425069607),(1551,75264524642109965081100456),(1552,1974501),(1553,1035891143395270746),(1554,1121526614914244824),(1555,8264843986837359870045),(1556,1008905284121591904),(1557,792729753228525706),(1558,792729753228730503),(1559,1035926881885814886),(1560,9150620988537844391975),(1561,13651108582381641228307),(1562,15101264029),(1563,1441222257086529583),(1564,11437247068317056942099),(1565,134705208270977),(1566,16711983320),(1567,16644964481),(1568,7158165463547868733606),(1569,132502896590993),(1571,13761780040724289822754),(1575,10847144907794660253719),(1577,411078048925814595148352666896638757109794),(1578,1914089222441812010),(1579,932341891634380939),(1580,8523413693231168536719),(1581,1121530462734844057),(1582,74962293209726508034809998),(1583,1013427569674379291),(1584,113811198754843),(1585,8486434619096563007630),(1586,10067492891),(1587,134156258082877),(1588,134156257042493),(1589,112443752355270242096021554),(1590,10884029392041627942946),(1592,136905372541104),(1593,38689869402176441069002778),(1594,96768768688273),(1595,117658281320534),(1597,96768768483371),(1598,11843327642267988451354),(1599,16175136989),(1600,9187564041576979865794),(1603,8892398121998244970690),(1604,503637843795665278203456558679590902759458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150c132818f0f89 0x16042be8163032e 0xc2432589370452 0x31dc1928a41059a) (w 0x1f240f680b909e2 0x177442f885d0ffe 0x14cc4b744f180a6 0x21642b185651452)) (q (w 0x217c27885339032 0x120402980b90bba 0x2e43ff86670d22 0x1d62b580750caa) (w 0x1f12278c3a313f5 0x27462e456b835a 0x14c42c8a3917d2 0xc244f5850e8c97))) (q (q (w 0xca432a88df0d62 0x260442d852109d6 0x195446f830903c6 0x1d2c17184810652) (w 0x28e40b086e1013a 0x174c05c87ff10ba 0x217c029886110c6 0x267a325c0750c96)) (q (w 0x174c195865518be 0x1a4642e866783da 0x192c3e48581047e 0x1ffc05c80750902) (w 0x217c12386908d8b 0x2e43ff84810d8a 0x192e32587c900ea 0x13a44ed88cf157d)))) (q (q (q (w 0x1a462e48be90ac6 0x260411f89c310b5 0x266c18481e30472 0xca432a865b11be) (w 0x217c24080530ffe 0x15642e987ff0d22 0x1d2c17180530c96 0x2e4370886302c2)) (q (w 0x1a4603a8a39013a 0x26d44a3858913ed 0x1dbc520845f0626 0x199a2c4c15d09d2) (w 0xe541898583047e 0x1624265892f0ede 0x158c42e879503da 0x28e42ac881910b2))) (q (q (w 0x16260b0874b05c6 0x147c0f689350a31 0x266c2bc885d09e6 0x216c32a865b11a6) (w 0x217c12386dd11fe 0xb8c34887c90b12 0x1ffc0b0874b10c2 0x218c03a85d30172)) (q (w 0x1f222c4c64b0ab2 0x8fc1d5866717be 0x15f451485b90c7a 0x2844b68aa70b02) (w 0x120440c88590a66 0x14c2c4885d0ffe 0x14ce05c80751472 0x65c2758bed0a25))))) (q (q (q (q (w 0x78c4c0823d10b6 0x27446f86b10612 0x199c19587c90caa 0x1c94299885f04a6) (w 0x58c520886110ba 0x1ffc51c848102ba 0x14c03a85d30172 0x7b4324891280eb)) (q (w 0x1206040822a8173 0x2f0a299c2d50ec9 0xdc4337458988ce 0x16262c484e48c93) (w 0x192e3c485430fe5 0x196e1988335089d 0x65c113823b01a1 0xcb2113c23f00ee))) (q (q (w 0x194418d4667849e 0x19462008a528637 0x227a348c3e31149 0x27d2362c84b07c6) (w 0x119c39b46dd84c6 0xbea2c4c58909ca 0x1d02370c8d70caa 0x1c0a38cc9d31562)) (q (w 0x5460c474b848e 0xbc42df479b832a 0x74c30f47c98b42 0x23561ac83788fcb) (w 0x2eaa1b7c89106dd 0x1c6a2c4c5890972 0x91449ac73705aa 0x1b424a3c32b0652)))) (q (q (q (w 0x12fc336499f8bc2 0x1bb441744bf8982 0x2152260c3351036 0x2bdc59148558bbe) (w 0x210409b876c936b 0x27ae0d887c4938f 0x27b627e84f90b55 0xcb40cb82cd0591)) (q (w 0x14dc2e049f7845a 0xcfc19c851693f7 0x290627985189477 0x1c1c4b483b1095d) (w 0x16845e54a91896e 0x2b86122871a9563 0x1c4a4ebc9d71145 0x91c4144b098626))) (q (q (w 0x98c6054b0b8bb6 0x1d2e2ee874a964f 0x1e0445484b90ca1 0xf8c406465190c6) (w 0x2d6e0d08bae966b 0x19aa5e1c3610a25 0x1e025e9c0170036 0xb5442845338a66)) (q (w 0xb545ee4c038fc6 0x2cd43fe4c0b8f12 0x30660f68bea966b 0x5400780190d01) (w 0x9ec2008590988b 0x232e2ef88ca9893 0x219c3cf881b11c9 0x222c41988e49897)))))) (q (q (q (q (q (w 0x8645f74c4d8f66 0x317609d85e698a3 0x317262fc563154d 0x117c46a4c5d8272) (w 0x84e109879a98df 0x212a3cdc1a11749 0x7b445148f391e6 0x271c3fe4c779022)) (q (w 0x20340f6889e98f3 0x2826504880c9907 0x1e82642c9390ef1 0x322e00c8015001e) (w 0x2262622c88d1889 0x11e44284c8d86c2 0x231c1f18c8f8e92 0x322e4348c8a918f))) (q (q (w 0xe12648c4791021 0x32443a14c9385d6 0x137c46384e49923 0x11a43aa48c791b6) (w 0x2104040872691b7 0x3254124822c992b 0x212264bc86f0e4e 0x108457a42f985f2)) (q (w 0x23bc1f783b70df2 0x2bd652887090a42 0xb2422e803b16a5 0xb0422a851c9933) (w 0x32761a884a09937 0x23da64fc62b0b05 0xdd45bf878515d2 0x22c445347858a0e)))) (q (q (q (w 0x19d401d8b729163 0x62c4f54ca18dfe 0x328e1ba845a93d7 0x540ca800f17f5) (w 0x210425c876c97f7 0x11741c984a0994b 0xa8c143439388b2 0x191e3238800994f)) (q (w 0x2fc64f98bf10b45 0x23d42c083c10f29 0x164c2e84ca986ea 0xe42298a4a9957) (w 0x293e07e8a4e9497 0x6f654281bd0f89 0x32b63ac846910bd 0x32be3a184690ffd))) (q (q (w 0x6e652381b90f59 0x25c25b1c09316c5 0x2044284cb18126 0x18fc39a4cb38e6e) (w 0xa660b782988c7f 0x24b25f1c01717c5 0xbac5ec44d389a6 0x23fe2ee88fe925b)) (q (w 0x2f224e1c5d71385 0x5c40f94bc989f2 0x166e27d859a83e7 0x159a0bfc17f05ad) (w 0x6c5f142d78322 0x282e26d8a0a8acf 0xb5a414c5db1051 0xde440b4bd984c2))))) (q (q (q (q (w 0x2d625f1c331106e 0x21ba01acacf006a 0x4dc5984acf9386 0x1dfc642877a9663) (w 0x32d60cb82c2990b 0x2a761638a9d1931 0x1d6264cc1370ef5 0x28124abc71112ae)) (q (w 0x9243984a058a6e 0x21aa124c1ed1906 0x32de226837106c2 0x1d5a32dc65b102d) (w 0x21aa65cc85d08da 0x2efa65dc779026e 0x119c4014cbd836a 0x262c14147ff8ffe))) (q (q (w 0x7644a74283836a 0x143c0158670997f 0xce41a48a9e8ce3 0x2a7e1f387308693) (w 0x7ca660c113058d 0x15143b941f380aa 0x27864f082388a8b 0x2a0a2b5c18b0ad5)) (q (w 0x2b3c4394a8388be 0x131c2744acf90d6 0x217c233887c9987 0x65c4c64cc5914e) (w 0x268c2894cc786b2 0x116c1fb83590b22 0xcf41a449a388b2 0x6b45c34349868a)))) (q (q (q (w 0x180617186009993 0x110a665c2e30e79 0x33360ab895b0116 0x23c5ddcbbb07ad) (w 0x1d34171856e999f 0x41c5be4cd190d6 0x111e223880c99a7 0x335616580cd0ce9)) (q (w 0x5b25b5c6b716d5 0x41c5a14cd78116 0x1896312832a9687 0x2e8a66cc8c50e95) (w 0x22dc17082dd09f6 0x23fc4e583e9116a 0x1d2c32a86db0d6a 0x2e8e29088d70e12))) (q (q (w 0x11bc57a859511dd 0x272c45a8ba309f6 0x1c2436d86b507de 0x272e068852111ae) (w 0x272c66c815b11c1 0x116403a49cb81a2 0x1cf25d1c45f08ce 0xbea5a1c0c31686)) (q (w 0x564399875905c6 0x57c3ac4cd982b6 0xc4c4658a69142a 0x235c32a8cd90efa) (w 0x4fc4804cd9901a 0x34266dcba314a2 0x21224e5c9cb19b2 0xdc41ac8af5168e))))))) (q (q (q (q (q (q (w 0x29c44f6865b089a 0x235c48183e30dee 0x404539807519a2 0x2440ab863101ce) (w 0x2942668c9cb09be 0x1de2652c3e3194a 0x65c11f898d1196 0x1941ac823d0472)) (q (w 0x191c04a83d507ae 0x1c2435a84df194a 0x83c4e1409594a2 0x19b44ce85eb0e06) (w 0x23bc17082dd0842 0x148445a88b70ade 0x27b438486b50db6 0x1072652c8d70dee))) (q (q (w 0x65c33a4c47988e 0x336638486b5131a 0x3364461815f11c1 0x1d4089845b06b2) (w 0x50404a845f08ce 0x329204ac01309be 0x329652883e907de 0x25666880951395)) (q (w 0x2e8c22d8cc719a9 0x334c39e4cc7821a 0x11e403a8cc719a3 0x1ad4652845f08ce) (w 0x39c4ad4cc78e12 0x23c1eb8359089a 0xf8c53888e11092 0x2122669c0751206)))) (q (q (q (w 0x334c08683e312b6 0x94c0b2872e99a7 0xb34269832d0ef2 0x301c43586550d36) (w 0xfdc06688d71206 0x230c03a81071746 0x19ac4048cd308ce 0x2544e584df198e)) (q (w 0x61c08c82fc99a7 0xd246688a470306 0x2d0c5be4119886e 0x19ac652846708f2) (w 0x238466788489687 0x272c04a8cc707c6 0x301c16682aa91c3 0x30c0658ba311c2))) (q (q (w 0x334c04a8b430192 0xd845a3884c812b 0x217c662844d06b2 0x55c3188a7101ce) (w 0x226426f80911206 0x1a040848ccc91c3 0x238604a89cb11c2 0x235c4658605014d)) (q (w 0x1d640af87330626 0x1df448083130cba 0x29e0988141101a 0x336a32ec5f313c1) (w 0x29c34080c30196 0x1bea04ac09511c2 0x29a458c88ed0622 0x29e46b865505c6))))) (q (q (q (q (w 0xfd4470c15b0e6d 0x22c4a049cb8f02 0xa34600494190a2 0x2a4453a83ef082a) (w 0x4dc269832914a2 0x195418984b91196 0xa36481869b11ae 0x224c40888731396)) (q (w 0x25445387bb1076 0x10560488630812b 0x12b24e5c10912b5 0x240c34d8a511506) (w 0x24c48444ad8226 0x2acc538876d06f2 0x1dbc3bf84671206 0x213a3b7c4b90ef2))) (q (q (w 0x10945db49e186c2 0x1642534c40f069a 0x22fa0b9c17302ea 0x21c5ff48bf80ca) (w 0x309c606891c810f 0x10044574a8389be 0x11344f0889a915f 0x5643ad49e186e2)) (q (w 0x2d0e0898b729523 0x1edc5e84b7d8026 0x2ede1b8844d0896 0x226a5e8c01316e5) (w 0x2f425dbc371176e 0x12dc4f68bb701ce 0x1c245288a710df2 0x1d423380491206)))) (q (q (q (w 0x29a65348b5297a3 0x258a5becb7d17a1 0x27b45db8bd181ce 0x294453886f9096e) (w 0x119c02489030e12 0x30060ac8756976f 0x199a5dbcbb700e9 0x10545db466785c2)) (q (w 0x9144894b7d96fa 0x3006600877a976f 0x3322606c71706ad 0x4243244c2784ba) (w 0x297c07b464981ce 0xa41c3895f0bf6 0x27b4652c37106f2 0x297c5484cc597c6))) (q (q (w 0x2bc6628cc78efe 0x1954157864916e6 0x12d44818a710dee 0x1a9427284b70972) (w 0x2545be807511ae 0x1d5c5db87108c93 0x5643bb8c0c9993 0x172c55140ff81fe)) (q (w 0xd541a88a230aca 0x23407f839302da 0x4341a4843709ae 0x11645a980bf119e) (w 0x46408686ff11d6 0x2545be84df0c92 0x1a9427284b90966 0x32845d140ff91ae)))))) (q (q (q (q (q (w 0x119c03a811308b6 0x1cf207fc0ff08be 0x19545418a5f02b2 0xd2623388d70dee) (w 0xd2c1a983c11445 0x32921c9c79507a2 0x331c05789ed055e 0x12e425b8be30692)) (q (w 0x195437b8a71096a 0x25446b890314a2 0xd265be807508ce 0x6b4166862b13f1) (w 0x2d4c0668cd5180e 0x235c32a810d1396 0xd2404a84df0232 0x303207fcb7d01fe))) (q (q (w 0xa842e8434986a2 0x2102315c2870546 0x36428683d106c2 0x1564435857d0a3e) (w 0x13ac0698553073e 0x21b435a86c703da 0x200443587090e0e 0x19a414c464990e2)) (q (w 0x1c9c476850f07e2 0x78c0f480870df6 0x16342ac83fb0aa6 0x206c136862b0b22) (w 0x1ad4233879f10ce 0x1c1c36387091342 0xa6643884eb1002 0xd641b083931081)))) (q (q (q (w 0x404161819711d2 0x1d3414582e90532 0x10fc52f8c8b10da 0x195437b84b3076e) (w 0x21c443588d714a2 0x3443d08c2708ce 0xa6604a80750c92 0x27e612e81ad046d)) (q (w 0x6414282e9058d 0x7f43a680fd13f2 0x195437b843f14be 0x1d4233886911ae) (w 0x192406882990026 0x2a0e07f809500ea 0x268c5a988cf1445 0x268435a810d0dfe))) (q (q (w 0x15645a180950e12 0x21b40f684eb0aa6 0x21a406887070d8e 0x2a8e438880110d6) (w 0x268c59683490915 0x297a596c10714d2 0x13ac596874d0c0e 0x1bdc35a89a110da)) (q (w 0x25446b87090caa 0x21c44358869103a 0x26fc053874c965b 0x294416682e90766) (w 0x268c142845f058e 0x21b44fc84eb1916 0x2684363843f03fa 0x1c2438386f70d6a))))) (q (q (q (q (w 0x21ac3cf881b11ae 0x2cb408680131002 0x2544388a831546 0x5545ea40a781fe) (w 0x268e0668a8c81ff 0x11624fcc6ff16e5 0x46448e4a838226 0x50c3b782988233)) (q (w 0x23e45344299814e 0x294414c81130edf 0xe4a14cc0a70286 0x1e64538844906b2) (w 0x46455989030802 0x5043d0866f0cd6 0x25405384df0532 0x44c3b781188533))) (q (q (w 0xa64233807509be 0x32140684119814e 0x8fc2ac809d1196 0x25f42c1857d172e) (w 0x1dfa14cc39301b2 0x192425c84b5198a 0x24ca324c3b700ea 0x10fc0fe8c430b12)) (q (w 0x191c14c864901a2 0x1a9437b8a710d8e 0x240c3838a510caa 0xa6626f807511ae) (w 0x4b40fe8bff02d9 0x23ac22c843f013a 0x3240098c0716a6 0xa6409f80cb0186)))) (q (q (q (w 0x25426f82af027e 0x32c5d180af0026 0x29e05381190186 0xf5a061c4eb17d5) (w 0x29cc1b84119811e 0x24c0ab80e70202 0x2f3426f88631286 0x21cc45487090d12)) (q (w 0x2e8214cc0a70d46 0x18c43c08a730972 0xa64042815b02be 0x29c351887309be) (w 0x29cc38688a8810b 0x258c43180e70202 0x137c3518085082a 0x32d2042c0a710e6))) (q (q (w 0x275c1154299859a 0x19422c4c7db048a 0x1e0425c8137095a 0x20442c4873702b6) (w 0x1dc43985d50c5a 0x29c042810902ae 0x12b44e58940895b 0x29c042810902ae)) (q (w 0x12b65568306810b 0x34005893b005d 0x237c13685fc8c93 0xcac0cb86550596) (w 0x18960f685d30c4a 0x13cc28e46518626 0x143423985b08d4b 0x195432c86b10df2)))))))) (q (q (q (q (q (q (q (w 0x148446883ed07e6 0x135a1f6c2e30ba6 0x28e404c803d0c92 0x192431844738016) (w 0x136c424464988e6 0x34513470d90d6 0xd600680348edf 0x237e43784db1099)) (q (w 0x192248ec4db0e4d 0x11ce2398115006a 0xba324c09d16d5 0x19443c0493b92da) (w 0x18c24a0c8111146 0x2c2438e494391f2 0xe72513c32911a2 0xce422b4a8d8086))) (q (q (w 0x40417e433d867a 0x5dc0bd8a470596 0x1d20bdc1870306 0x19443a14183807a) (w 0x1f02551c6010eae 0x2a8c498873f0d7e 0x1ce430087628d7f 0x25043ed46bf8d7e)) (q (w 0x231431287d28e7f 0x1f5a312c8971012 0x227c406877d0ca2 0xf1c39f86250d7e) (w 0x23ac136808d1422 0x117c0c1811308e6 0x1bfc0b0815d08b2 0x44c01786311396)))) (q (q (q (w 0x9ac61546258306 0x2740b181ad145a 0x116447582cb090e 0x189406580c915fe) (w 0x44c239898f005e 0x30f449d46258306 0xf42b38625090a 0x189601781831826)) (q (w 0x18c403189db16e5 0x44c31280130126 0x289a312c4730306 0x1a7c4f346518ba6) (w 0x195435885210a22 0x16ea35fc6590df2 0xe54274873f8b8e 0x26e4242845b06fe))) (q (q (w 0x28e401786510d7e 0xb340cb815d0e1a 0x3344d182cb02c6 0x237c0898b5314d2) (w 0x11cc01786251472 0x11f42418c0c86ff 0x308449d84850c4b 0x44c50c8651805e)) (q (w 0x60c21b8567005e 0x1d8e51c86bf86fe 0xdfc540862509d1 0x1d8c21b8567005e) (w 0x17b2312c6bf1462 0x17b6017892f0b92 0x44c2b38a310c4a 0x1d8c21b86bf06fe))))) (q (q (q (q (w 0x26c40be8b6e86ff 0x268a0bec37515a6 0x42422e8265145a 0x6d465480ab02ee) (w 0x13cc47b8b6f14d6 0x5f424284870906 0xdd41eb833b00be 0x11cc0178b7f11ea)) (q (w 0x18960c1837f0a0e 0x212c33481e70301 0xf9c39346bf9026 0x1afa3e0c4db0ec7) (w 0x5c426d89bf0b2e 0x8b41148c970c7e 0x14ac29689ed0b5e 0x18fe46f85d30b62))) (q (q (w 0x18fc3e384db0f95 0x246c28c8a11032e 0x234c37c85b10a3e 0xdfc2e986550cb2) (w 0x2474391463f89e6 0x1afc31f88d08d7f 0x58c51b83af05c6 0x13a422f8487144a)) (q (w 0x10dc2b38a3111be 0x60c0178a811372 0x11ac165463f8c4a 0x103c3188013019a) (w 0x139c22c8423084e 0xdfc239802f02c6 0x18fc0c186250226 0x11ae2b189bc86ff)))) (q (q (q (w 0x18944dc8a3705c6 0x289422f81611502 0x60c21b856709d2 0x17b4017837f1842) (w 0x60c21b81130ace 0x16fa1bfc37f1842 0x11ce55287851936 0x16021bec37d13d5)) (q (w 0x25c43c983c10242 0x13cc3c288f516de 0x225441e83568bdb 0x1e4a312c4850906) (w 0x24ba31fc8f5077e 0xeec3f9436d86da 0x2e618980b88777 0x22943be89e91019))) (q (q (w 0x28ca3e3c02f02ba 0x1f2e00880170036 0x2fdc3e08b5f0ff9 0x25142798519032e) (w 0x147c4f3870d0caa 0x234432c86f90b62 0x1f2c512846b11be 0x117c0b186bf1462)) (q (w 0x28d44e989b90ba6 0x11ae017848706fe 0x21b2020c0010081 0x1c6226dc84b09b6) (w 0xdfc01787c182c2 0x28c43e5893a8faf 0x1f1a235ca3908d6 0x1df4437880d026e)))))) (q (q (q (q (q (w 0xbc0ae837f0fe6 0x19a40e881808f8f 0x14ac29689bf0b2e 0x1eac397889b0fa6) (w 0x27b42d887791056 0x196437c85af13ce 0x174c508832d0cae 0x114c5b0895a83a3)) (q (w 0xdde04e8b4706ee 0x18043ea452b86fe 0x7460e88757112e 0x3a413885251325) (w 0xe5c11482b70a1e 0x2274618804109d6 0x22a43ae87810e6e 0x1eec41d88931146))) (q (q (w 0x251435885ff0fee 0x19640e887db11a6 0x14ac508832d0caa 0xebc32887190f8e) (w 0x28940ae81630bda 0x174c49d845f090e 0x11ac4d5837f005e 0x69407683968083)) (q (w 0x1d4c396825307da 0xbc2e9816102c6 0x13ac1bf87ed09ea 0x1e4c3288885111a) (w 0xd4c44a88891122 0x26ac21b83c70082 0xeb2020c18308d6 0x19cc5fb41d18016)))) (q (q (q (w 0x234429086550d62 0x1c341ac8af311be 0x17245748ae709b6 0xbc51c8483069a) (w 0x1f5c27481630d7e 0x10451c84831372 0x1040178c13005e 0x1041bf80528083)) (q (w 0xbd44cb4041807a 0x1cfa1a6c193031a 0x24bc1a9cae7072a 0x28c43e58a39098e) (w 0xe5e020802f09ce 0x28e21f6c537160d 0xbc02083971502 0x26ac562893a872f))) (q (q (w 0x5841a684e7072e 0x14c1bf8041005e 0x60a01ec37f007a 0xbc020803d1502) (w 0x14640e989f4805f 0xd5a01ecc1f0a6e 0x235a020c88d106a 0x56c3da4183805e)) (q (w 0xdfe0ad871c869b 0x48a1cbc3e31005 0x2c4a091c02f0342 0x5743c0446b8a86) (w 0x14ae1778bf289b7 0x2142296c02f1741 0x176c43945af8bb6 0x15fe11f857e8ba7))))) (q (q (q (q (w 0x1d3a2f6c25f0475 0x13422ffc2e302b2 0xb742f244d18696 0x195e12383268ca3) (w 0xcb232cc02f14a1 0xbc27246738e32 0x1ac6017870289cb 0x203235fc02f0e95)) (q (w 0x14721cbc7fd072e 0x1c220dbc37b036e 0x58c38d437b805e 0x1c2601788288e07) (w 0x294a386c02f118d 0x335c0ab474b805e 0x112601784488f27 0x12aa257c02f095d))) (q (q (w 0xbc22644ab805e 0x113e017844e889b 0x12c2225c02f0895 0xbc1e644b1805e) (w 0x1f1e01788e2879b 0x23623e5c02f14f1 0xbc2ea47d3805e 0x1c1e01787068bab)) (q (w 0x1c2a3eac02f1205 0xbc53b470b805e 0x34601780d08faf 0xdaa365c02f0d95) (w 0xbc474436b805e 0x20a60178b0c8fb7 0x23ba442c02f1489 0xbc53a48c7805e)))) (q (q (q (w 0x183e017860e91a3 0x34a1a0c02f0681 0xbc51f40d3805e 0x496017812491af) (w 0x170a113c02f044d 0xbc46545c3805e 0x23660178b0a9197 0x2bd246fc02f18e5)) (q (w 0xbc2b748e3805e 0x23a60178cb68adf 0x196a476c02f11d9 0xbc053465b805e) (w 0x1b8601786e0814f 0x252477c02f13c1 0xbc1554095805e 0xa36017828c8557))) (q (q (w 0x2792017c02f0109 0x1fc1fc40858aca 0xe8c1e683dd00f6 0x224464048f786c2) (w 0x20e449749039072 0x2e9c11e491d9122 0x2d1c04e893b97be 0x8644e7816304ca)) (q (w 0x16e431e8abd0ba2 0x160455385430b66 0x2a0451485630afa 0x20e4448891d09d2) (w 0x2842a08c24923b 0x13a248ec91d092a 0x25b2481c4951206 0x29524a0c8911072))))))) (q (q (q (q (q (q (w 0xc2428882d3038e 0x17cc4738325060e 0x2516347868b0cbe 0x39c07882c70fe9) (w 0x25ac201894511de 0xc74150877f026e 0xc3410c836f0516 0x226c1d185d106c2)) (q (w 0x150c2d985b9047e 0x21c4450880f0a3e 0x1d6c2be8581154e 0x117c51484990ac6) (w 0x24bc54088611282 0x223c41c88911206 0x342201c91d109e 0x240e03b80810472))) (q (q (w 0x112a48eca710899 0x25ec22445f18be2 0xe8419c83ec9283 0xfb60f688fa8743) (w 0x28f41c0800b13b1 0x43c1c18a8c928b 0xcc0df43838226 0x8dc5a482388067)) (q (w 0x214c5ad87e692f7 0xc401a49b990d6 0x11c423b866c806b 0x272e15482f4937f) (w 0x10b421389db1585 0x16fa216c11308b2 0x301a4ecc2eb16ee 0x4344ca49e1850a)))) (q (q (q (w 0x16fc2a08b00932b 0x185c2a349e78b82 0x27a60ed856a8c2f 0x21fa4f5c1c70451) (w 0x167c54d49f587ea 0x3437f8b529433 0x28c60f688ac944f 0x314a519c1cf1791)) (q (w 0x18b44fb4a3593d6 0xc3c19349f78cbe 0x7ac2f38181059e 0x8ac0cc819f03ca) (w 0x7ae32f862d045a 0x2cea193c3d1109d 0x276c4274a378122 0x16e009805a9473))) (q (q (w 0x1f5a51ec23f0d61 0x13a443f4a3f83da 0x56c3bf4a4587c6 0x164456b84b094a3) (w 0x29560da851c94a7 0x12c253ac4010e95 0x13ac55c4a778802 0x267e4cf856094f3)) (q (w 0x2a3600a800f17b5 0x38a551c3c301a1 0x2b74081812f0182 0x30422c40e382da) (w 0x4fc00c810b00e2 0x1c454682649587 0x103c22c815502a2 0x38c0ac8ac301c2))))) (q (q (q (q (w 0x177c61440e1867a 0x11461d80e081c7 0x15042a1862f06ae 0x25bc61e85c10b7e) (w 0x308460a40e1867a 0x54619e897709d2 0x2b0e61e8c1509d1 0x15942dd8c3b01c5)) (q (w 0x2b5e050854115a7 0xf0e1e1809d1681 0x269c07182eb037e 0x2b5c1ab8b2b0c5e) (w 0xcf461e8ac303b6 0x22ea57ac15101c2 0x1744068842d0bbe 0x8fc57a8c5104b2))) (q (q (w 0x15f42da8b2b059a 0x76c56b83570ac6 0x38419e8c3d1586 0x150464340e182a2) (w 0x30f407085830b02 0x1a02070c33d02a2 0xf5c1e8805f0bba 0x115c22d80c70c5e)) (q (w 0x177c2ee887c885b 0x13a41b6842c8d03 0x38461f8c3d0d02 0x63c5c440e1867a) (w 0x13cc23982f51716 0x167c2df812b149a 0x30fc2fa8ca30d02 0xa9462880e286db)))) (q (q (q (w 0x293419e8ac3085b 0xdb40a8859f0b7e 0x18ec3f4447381c2 0x207c43c887b10fe) (w 0x34445dc5df10ea 0xbac0c381bf170e 0x15ec071862f1252 0x102421385d10aca)) (q (w 0xcf456185a50ada 0x16fc1668a4d0b76 0xdb40a88a190b3e 0x13ac31a8c10949b) (w 0x21e443d887f0fd2 0x16ec28f89290bbe 0x44c07385bf059a 0x293422c845706b2))) (q (q (w 0x2b0c2cf8a1908e6 0xcf4070836d02a2 0x31444f080e281c3 0x9920a8c6810ba2) (w 0x544315436d98a2 0x150c163816d099e 0x2bac2be85b30b72 0x12143408113091a)) (q (w 0x6340c880e282a3 0x290c0b644738326 0x150c0a8837704ca 0x2cac2c0857d0b66) (w 0x12242468aeb0ac6 0x38424284730d02 0xdde2ef882082a3 0x546070848502a2)))))) (q (q (q (q (q (w 0x1742315c2330d49 0x9940c78c5113e6 0x15f429d862b0c6b 0xdd44b885630b02) (w 0x26ac606892f06ae 0x30fc23e84831842 0x386070815112ee 0xe4a0a8c5db1021)) (q (w 0x26ac4978af31406 0x25dc61f84e91842 0x2c062ed88a895eb 0x25dc27485c915e9) (w 0x2c2645f81fc95eb 0x2292585c5df10f1 0x10044374b0d8bba 0x1e52595c5dd10be))) (q (q (w 0x183a4a4c9ab1292 0x21bc3be880d0626 0x4dc406460f8bba 0x1774307886f0efa) (w 0x2cb62ef887a8c1f 0x2b02587c543161d 0x296c2c185630a82 0x1742560c9ab0b02)) (q (w 0x14dc2bd85b5128a 0x2cee56089ab0a82 0x10b459d8ad30af9 0xd6c57a8b0f01c2) (w 0x2b4e57a89ab1842 0x13ac5a1c5df10fd 0x2cb40f68b0b0aa6 0x15ec2e04b499252)))) (q (q (q (w 0xb3c2cd86e496b7 0x1e8c43f87e905a2 0x3440de88bb0bbe 0x168407181ff04b2) (w 0x2c2c2df89290b26 0xebc1df84e9165a 0xe042a18abd075a 0x2d6c0508aa70afa)) (q (w 0x15b44d58ac115a6 0x1b9657a85a501c2 0x1e52569c5dd1889 0x10457a85bb072a) (w 0x13a426384c90bba 0x13a42e386e50d02 0x1a02372c6e50d02 0x228a24acc3f092a))) (q (q (w 0x176c5ee4af58bb6 0x25dc587842c96b7 0x2d8646786e4961f 0x16225b5c5db0d45) (w 0xde4347809d0c5a 0x117c2ed87371152 0xf441ac85d30dca 0x38403a83d500ee)) (q (w 0xe0462f83568b13 0x29025bec48f1356 0x10bc5e589a70466 0x2a9c4f8856306ae) (w 0xe041ea8ac10a6e 0x30842c48b7d06ee 0xe0607086e516c2 0x2e2020c5dd0081))))) (q (q (q (q (w 0x284444f880d026e 0x5744ed877d01a2 0x177443783d500ee 0x178205cc3810d02) (w 0x1bac03c807d01d6 0x1a2458e822b06e2 0x1b3c36484210c5a 0x10042c585570d96)) (q (w 0x3ac014899e80f3 0x12ac1de81e703de 0x15442ab837106f2 0x1ba44e88a710d36) (w 0x17421c0c4010dce 0x15f42d9854306da 0x1b9407085631582 0xd261a48abe86db))) (q (q (w 0xfc4b5803918c1 0xef622f8b4706b2 0x1b2e5a185898802 0x38461f88950691) (w 0x176c05c833b16c2 0x1d41cf85888693 0x162607086e50172 0x1624498893b168d)) (q (w 0x15f411185b9139e 0xf1c2018ac106da 0x2d840e080e1157a 0xd243728a290782) (w 0x1e22c4c0b90676 0x34450883811906 0x227c39988330f66 0x2c3420084eb077a)))) (q (q (q (w 0x21bc44c8759113e 0x117c070858910be 0x17742ed80b9073e 0x178c1a486e50932) (w 0x1b2c1b640798bba 0x24ac0e08abd075a 0x1e4340847310aa 0x2d8437280e10692)) (q (w 0x237203cc0b9073e 0x10bc2188bcb161e 0xeb41ab849300c6 0x27c40e0856300b2) (w 0x25dc3408473154e 0x2e419d8b610dca 0x176c3c0405980f2 0x25ac031c13702ba))) (q (q (w 0x2c0403a81510802 0x174c02f83d706b2 0x3841a8848f075a 0x2e41cf86e508be) (w 0x18d42c0434980b2 0xdb661f857d0a76 0xd641eb82330a39 0x2c04200806312d6)) (q (w 0xdb403a815109e6 0x29740e083c10b02 0x30fc2e9849f1842 0x2d84372845f01c2) (w 0x1e405c833b073e 0x6ea1c0c34900b2 0x7f4135895d1762 0x32621dec4f3031e))))))))) (q (q (q (q (q (q (q (q (w 0x1774406442f8bfa 0xc1c217886c8863 0x189c493842f8bfa 0x33c50a826d045a) (w 0x25740a9815501a2 0x85418f821901ca 0x174418683bd0032 0x287429f819702ee)) (q (w 0x2e4428b851d0b66 0x13cc24c8077079e 0xf0407083490816 0x28a462f84310756) (w 0x16405c833b0dca 0x1df2067c38100f2 0x4dc4b540e58bba 0x177443741538802))) (q (q (w 0x54c0ae80e482ef 0x33c1eb835902ee 0x28a462f8b0d0862 0xcec1cf86e508be) (w 0x1d41c080790172 0x2b4a03cc05901c2 0x64c0c681911842 0x3084020407980f2)) (q (w 0xd2403c81c10992 0x1b945b080b900b2 0x1e62ee875880b3 0x16205cc5dd10bd) (w 0x2ac1eb40cf82c6 0x1a02055c58115e6 0x2ac49740cf819e 0xbac16688ba8157)))) (q (q (q (w 0x38c2d28aa70b7e 0x34405589771252 0x15f40ee826104be 0x1642e485c70b02) (w 0x33c610856d1356 0x16fc58785d08157 0x160413080e31876 0x2ac27489770dba)) (q (w 0x10d2070c0cf00b2 0x16fc59d82a7149a 0x171407183570b76 0x3842b285630b96) (w 0x13a44bb86dd15ae 0x30844d580590156 0x27445a440ab819e 0x1a2c068849b0c3e))) (q (q (w 0x2b041bc825f0af6 0x1e54575835910aa 0x15642b2856301c6 0x117c61084f31356) (w 0x1b745a1892b0156 0x386067805912ee 0x2bac01f81d10c79 0x14320a9c9ab0f2a)) (q (w 0x18b435a814d1216 0xf520e8c6cf0d92 0x155c1cf83c50152 0xa84542815303a2) (w 0x3442e884eb03da 0x16cc2dc8b0b01c6 0x8fc130825f0a3e 0x3842c0857d154e))))) (q (q (q (q (w 0x24a45968b430dba 0x33c610805912ee 0x2a602c81630156 0x233c05481c11529) (w 0x1640678c210156 0x1642ef884280b3 0x28bc2ac868c8153 0x2ae275836109ba)) (q (w 0xcd433283e10e51 0x282c258841709c6 0x38c1458c6b0606 0x1b4c12f82590cc2) (w 0x7a40f6856101a2 0x1a6c36389c517d6 0x169428686b90d66 0xe8c340856d12ee))) (q (q (w 0x33e27d84eb0152 0x178462e84050961 0x7a42b086d10daa 0x1b1c5f5817103e2) (w 0xe8c35c86b30d36 0x101413f8a5281c3 0x7c40f4899e8383 0xc246348a0a83a3)) (q (w 0x1b342f9869b042b 0x7040e88beb0d9e 0x10842c542618746 0xff436486df1342) (w 0x17840e8895f17d6 0x22dc130813b0272 0xcc41ae836501c2 0x1a042b684fb019e)))) (q (q (q (w 0x27fa070c4eb0152 0x26842528b1d0842 0x21d20e8c5510d92 0x7c410a42618bbe) (w 0x4e40e0413b8276 0x12c40e884aa8383 0x17a4379866d07fa 0xac1ae813b0382)) (q (w 0x22d445b850f0a1a 0x1b342f986b50d36 0x3842a886cf0d92 0x15f428f85b30a86) (w 0x2bac1d785630b02 0x117c27580ab10aa 0x16941bb84730d02 0x2a41d1826112ee))) (q (q (w 0x2c2c596892b1686 0x13cc58340e19252 0x14dc553856315d6 0x1a044bb805901c2) (w 0x160a070c37708e6 0x38a09dc5d10b66 0x27940d78a0704b2 0x70634089770a6e)) (q (w 0x3844188a2915e9 0x205451485ae83a3 0x2c0210ac0e100b2 0x20b451442618806) (w 0xd2607085db113a 0x4400b801b16d5 0xe0629b8a3a86bb 0x176c3ae80f10fed)))))) (q (q (q (q (q (w 0x13760318150877b 0xe8c34389690962 0x98420081d1042a 0xd542e9847d12e6) (w 0x138e070848f06a2 0x274411489af09e1 0x12c434e86990c5a 0x3440a8806303da)) (q (w 0xd6428e8197036a 0xdc41bc8349077a 0x13cc20084e3145e 0x7442e983a304c2) (w 0x123c248821512e6 0x117c1aa835108fa 0x58c1b643bd81c2 0x2dda1b6c0e10446))) (q (q (w 0x6d434985d10552 0x26dc48c83248923 0x176c3c087f70626 0x8fc0a8871902ba) (w 0x12440b080e10b02 0xdb4068825916b6 0x3842c0857d03ba 0x28941cc8b0686db)) (q (w 0x18c1b6449186ae 0x16424884c90ac6 0x30841ae83bd01c2 0x25ca031c5d302a2) (w 0xd2c24183490156 0x13cc2e98063181a 0xef422f8c2115ea 0x1642d780e104c2)))) (q (q (q (w 0x6445ad406386ba 0x1fda1a4c193031a 0x2ac5e9436d8bb6 0x4440c8381103a) (w 0x117c10a8a2903a2 0x384031848504c2 0x1fbc169832483a3 0x243447742158eaa)) (q (w 0x1a5c32f8689042a 0xa8465d84b10d3a 0x20244c383a3063a 0x2124617886b112e) (w 0x1fc210ac30d00b2 0x65c2f98693136e 0x1dec4a0868f026e 0x2ac2008a2f1016))) (q (q (w 0x1f9a1dec361061a 0x113416980e7058e 0x1ae432f8a71064a 0x1d34275850d0d76) (w 0xc341b083bd10da 0x23ba192c2a1063a 0x65c073850f12f2 0xa861508693058e)) (q (w 0x3c4169827b0be1 0x100427582a10fc6 0x210442587490ffa 0x322a150c059064a) (w 0xa8460d8c170156 0x16e42e88c51042a 0x8fc28f81dd0b66 0x13242b185810afa))))) (q (q (q (q (w 0x1d427981d10742 0x18c24284991842 0x38422f805904c2 0x2ae2ed889c80c7) (w 0x57421881ed0c1d 0x74603183a301c2 0x1fcc5b485b91235 0x3c410ac5dd1132)) (q (w 0x1a241b88a2f01ce 0x13cc20084ab0d2e 0x121405c845f161a 0x38461f849900f2) (w 0xe8c0e880d100c6 0x39409b843083a3 0xa8603180e102ba 0x12c2192c5dd1131))) (q (q (w 0x112c34389690542 0xe8c586840108be 0x38461f84850172 0x1dc63242a180c6) (w 0x3c410a86770ec2 0x2c3427982a101ce 0x1e424280b908be 0x18c0708c3f0932)) (q (w 0x2b9425842158746 0x189c0ae896901ca 0x28541d7822b07c2 0x123c24a804102c6) (w 0x20403180e1187e 0x20cc44587331906 0x3bc0b185dd0f66 0xe8c24c807901d6)))) (q (q (q (w 0x100410a80d103a2 0x38461f84850172 0x7b4218404180c6 0x396031821501a2) (w 0x58c50a84810e65 0x274407285550ae6 0x112c347868b0c5a 0x2e422f84010082)) (q (w 0x3840318c3f090a 0x2c3410a80d10746 0x106031817700c6 0x38602c85dd1099) (w 0x38402085dd113d 0x1a04274804180c6 0x147c53c889e80c7 0x18c0bb84b30bba))) (q (q (w 0x2cac39f8325161a 0x10461f80b9161a 0x20406840e580c6 0x1fcc33c891b079a) (w 0x136425580f10d32 0x14f444f84f30746 0x30fc5868b2b01ca 0x1ccc05c81770966)) (q (w 0x24bc0b0807902c6 0x1774446883500c6 0xb402140798d02 0x17041ce851b03be) (w 0xd641b083250a7a 0x1040b1816100f2 0x1a04031892f187e 0x2e42ee888d106a))))))) (q (q (q (q (q (q (w 0x18c49784c706a6 0x1a042ee8835111a 0x282a016c041187e 0xcf440c4043962e) (w 0x10e34d804280c7 0x1e654d8b830b75 0x29ec29b81c106c5 0x17142e38af309d2)) (q (w 0x10422b805900f2 0x304402186408173 0xdb40a88af50e32 0x39c08980b912ee) (w 0x1d42798add08b2 0xfdc016804100c6 0x13744bb40438802 0xcf427980b881cb))) (q (q (w 0x1d422c81130082 0x104200804301ca 0x2d0a021c3f7005a 0x10c58080b98806) (w 0x30f41ad4043805a 0xb402185d30082 0x10c4958043103a 0x3962be802c8087)) (q (w 0x1742077ca130815 0xd442cf89e7085a 0x11cc020805901de 0x14dc2a1854106ee) (w 0x5464bb802d01ca 0x14dc0a8842701dd 0x10402c80e50a82 0x3172072c977005a)))) (q (q (q (w 0x22dc45a84b106ca 0x1ad434d86f10a1a 0x27fc36486cd0b3a 0x24a45a184eb0aa2) (w 0x38c58584130516 0x15042a1853706ae 0xddc239802d0a3e 0x2cb41d189770b4a)) (q (w 0x13ac13489fe81c7 0x25dc0208b430746 0xd5c1b9840a82a3 0x5445858a190a2e) (w 0x158c59680e309e6 0x10407285590aca 0x11cc4bb8043005a 0x2a6a071c92b06ee))) (q (q (w 0x25dc0208aa70b8a 0x2abc35940e5805a 0x2ae41db850d019e 0x147c5c1885506c2) (w 0x1642be85811252 0xe8c1bb80430082 0x2c2c59684eb1256 0x25dc07180b901ca)) (q (w 0x25dc0208b15005a 0x1e442a40cf805a 0x1b2435a850d06c2 0x27fc2a8851f0b26) (w 0x2cb41d184eb02a2 0x39458580cf0ab2 0xddc49580e30172 0xb4020805912ee))))) (q (q (q (q (w 0x10456380b98086 0x12c2067c0410b76 0x13ac1d1850d156e 0x1fec418881d026e) (w 0x20b4031868306c2 0x25b400880170036 0x1504280851f186a 0x2e420180cf0a6e)) (q (w 0x33e020802d0086 0x2b9c28f8a7912e5 0x280c579857d0156 0x12cc26385c9125e) (w 0x1041a4835d0086 0x98406785d315ea 0x2e427480b9005a 0x28ec54b402d8082))) (q (q (w 0x5c00d801c8087 0x2ae2798a8e803b 0x1594521859f17b1 0xb427480a88173) (w 0x10440a82b50082 0x1642d780a9108e 0x306a016c02d01c2 0x2a6c2d080ab13e2)) (q (w 0x158c06f87a88083 0x2fe400c8015001e 0x168402089f1154e 0x14dc51d80ab0a0a) (w 0x2bf2020ca9b1432 0x17142dd40598306 0x125c2a840a98afa 0x1c1c35a86c70a1a)))) (q (q (q (w 0x30bc1b784eb06f6 0xb42ac8565182e 0x33e05485430a3e 0x68432587b9148d) (w 0xdec32a86b50a1e 0x147c0168a610306 0x13ac00780150032 0x2fb428640df86de)) (q (w 0x147c016837b0d6a 0x1aa406f836f09d6 0x150c00a8019001e 0x162007c56d1842) (w 0x3c6174015859a 0x160411f80a90a86 0x109c56e400f819e 0x167c2df85d105ea))) (q (q (w 0x2af41d5863106ae 0x61404988f907aa 0x2a42a185411842 0x37e067800f18a2) (w 0x1f1437f8b291675 0x52070c58114de 0x560168581047e 0x2b9c22c83cf1765)) (q (w 0x202409287dc81c7 0x42c07140e5829a 0xd5c1e283d701b2 0x542df859f0b8e) (w 0x1dc2a0821b1842 0x344385893701ca 0x2a412c80df01c2 0x160411f800f18a2)))))) (q (q (q (q (q (w 0x1fd200ac02d019e 0x144428681a109d6 0x1fbc442875481bf 0x37c3f840e190f2) (w 0x384071c5110342 0xe40ab814302b2 0x25141eb84e906b2 0x1ad449b80e500ee)) (q (w 0xb4068837b0e16 0x8fc05485410a3e 0x34005858104b2 0x33c00780150c5e) (w 0x314459d86fc8287 0xa1c2c0862f04b2 0x3c00a800d0286 0x61a007c0a9019e))) (q (q (w 0x10d452c840916c6 0xa9c2e48ac10f2a 0x15042b183570af6 0x3c2d085bf1842) (w 0x1ad407140158152 0xf5c1bd80e106b2 0xf0c13280d1011a 0x6fc00a8581047e)) (q (w 0xb459d8ac30c5e 0x1f240c785430a3e 0x16842df82a505d6 0x113a007c0a9001e) (w 0x10400740158802 0x1b643b9400f9356 0x19d2054c02d1006 0x38600680cf821e)))) (q (q (q (w 0xfdc2008a83107d 0x164c3dc85be81c7 0x13ac07186551052 0x212c420823f0306) (w 0x159442788490b02 0x1042358c931836 0x20fa071c00f005a 0x31242c983f700f2)) (q (w 0xdec4d0858d0b22 0x2104427827b09d6 0x212440a87fd1096 0x3c02080e30fc6) (w 0xb8c3a44041805a 0x50e1af850c80f3 0x17520a6ca71089d 0x91c02c41518c86))) (q (q (w 0x61e5c0870682ef 0x17520e0c02d0d61 0x18e438541d1956a 0x85632a88fe83bf) (w 0x9862dd89cb0b81 0x8da134c9d10e15 0x5da019c2390066 0x54415b42a18bba)) (q (w 0xb40c141518342 0xa9e29c892e854b 0x9e215ac1cd1599 0x147c46642798562) (w 0xac62c0857d047e 0x12c20efc3a303bd 0xc9620082f58746 0x28221a4c3bf07a1))))) (q (q (q (q (w 0x926116822f0492 0xd4e23084650cd9 0xd6e32a86f714bd 0xd7638d858114f9) (w 0xd7e09b83130b85 0x1f521b1c3130381 0x19421b6c361123a 0xcac194824b049e)) (q (w 0xe761fc844886ef 0xef61f583f112bd 0x155a1dfc23f00b1 0xb54408426984d2) (w 0x2a418989d48787 0xfe613d87d6879f 0x2192114c2470451 0x22bc41f44039352))) (q (q (w 0x2104427884b1092 0x104e4c888788817 0x52216c4690e21 0x13241d6401586c2) (w 0x1a6034886c8863 0xdb4392443590e2 0xb43ea44738e5e 0x1246656887c891f)) (q (w 0x10d224ac91d091d 0x210221ac58f0802 0x10a4207449791d2 0x2e6a258cb370b7e) (w 0x205226cc99705de 0xe3c51944dd9356 0x146e0ff839089c7 0x170229cc3811069)))) (q (q (q (w 0xfc1eb453f9452 0x1626229803e8ae7 0xf4e1e981ad129d 0xcee19c833b07b1) (w 0x28021ecc1611459 0x119c43f458f8a86 0x174e23384e48b5f 0x3a2f1c09902ad)) (q (w 0x320a007c3c715d6 0x11f431245e9848e 0x17c61748a4e88fb 0x16a2eec5dd186d) (w 0x7e451b405b802e 0x187e19e89b08c1f 0x199a053c5d9014d 0x308451145d98bb6))) (q (q (w 0x189e19e8a7a8c4b 0x2a3231ac33d1705 0x5c40fa4639832a 0xad627c82b483eb) (w 0x4ea31ec09d1779 0x177c155413b8ac6 0x81e1038a308557 0xac21c1c1010705)) (q (w 0xb419542b18bb6 0x162601c85888bb7 0x15ba053c5a5014d 0xbac531456f8bae) (w 0x192e0868a268c83 0x342146c5df0519 0x2e444b845df92ba 0x4dc3b9465196e2)))))))) (q (q (q (q (q (q (w 0x12f425d86688cc3 0x12f604087328977 0x199e39488ab16f5 0x261a33bc2450e51) (w 0x10d60c389c5086a 0x1a063a182e31021 0x1a1e5a281dd1695 0x2a2a345caeb1625)) (q (w 0xf0c3ee41d383a6 0x1fcc16a88a68787 0x1d540a887408d1b 0x2144647860082a3) (w 0x1806424884d0e92 0x1122347c6fb0569 0xb7c196469786c2 0x19a43368181133a))) (q (q (w 0x3234426447b88f6 0x1fbc07887548d33 0x4ba34ec6970896 0x2844358439b8736) (w 0x14410081f48d53 0x33020fac307060a 0xe3410546b3859a 0x79418886e28417)) (q (w 0x47422746b98482 0xb9235dc40106f2 0x1fec3a38063059a 0x324c3e483850fc2) (w 0x20740ca876b0cde 0x24bc00880170036 0x140427484b30996 0x228a0cac53d03ba)))) (q (q (q (w 0x1fea172c7f113c6 0x132c3b5823f06c6 0x131c264819106ae 0x1021c2c53d09d2) (w 0x18c4168547180a 0xd1440e88391062 0x1e5463c46c98a3e 0x132c259802d14ea)) (q (w 0x1cba365c4e90992 0x301444c83e702c6 0xe542a0851f0d96 0x12cc1c286c9125e) (w 0x1b2e0c884e90312 0x29d2366c1371015 0x1dec36686cf805a 0x13a425984cb0d96))) (q (q (w 0x99c5a3897e8d97 0x21bc1ca81630e4e 0x12cc364892f0a82 0x1b2c1c281910312) (w 0x58c5fb426789d2 0x1b3645283c70d97 0x13243668795109d 0xe542a0826709d2)) (q (w 0x12cc1c286c9125e 0x99e0c884e90312 0xe541338ae700e9 0x6241c286c9125e) (w 0x13a426384b30322 0xe16016805884cf 0x99e27482670e7d 0xe0c54e43d987b2))))) (q (q (q (q (w 0x197c0b181610ce6 0x2ba459283950baa 0xf640c4823f15ce 0xb40c8833d125e) (w 0x63c27484c704ce 0xac616a82b0867b 0x2ff21c1c3130ef5 0x1dac49743d986c2)) (q (w 0x24ba263c4cb0eee 0x1db2364c8070ff6 0x7b442546cd8626 0x1b9612283628dbf) (w 0xd0a373c46d06b5 0xb4c3a646e9875e 0xca42ee868c8df7 0x22bc44c468d805a))) (q (q (w 0x217c452886f113e 0x214c1ec886a8dfb 0x5f237fc87310da 0x18bc47a83d700be) (w 0x18be338850c80bf 0x81405882911305 0x52c0a483290656 0x1f6a058c60b0cbe)) (q (w 0x218c0cb88a906c2 0xb416686b30586 0x12e449941498212 0x1e020a5c6591756) (w 0xb8c39c420591c2 0x2b8c13785e48523 0x30e2137c2cf05a2 0xee42a842c381e6)))) (q (q (q (w 0x71c28743b18762 0x31c41ab460b839e 0x202c27588088ce3 0x1c964a587f08d67) (w 0x318a3b0c46711c5 0xe1c544476b813a 0x1441b286628f53 0xe1c20283fd17d6)) (q (w 0x13ac50583cd0762 0x274433c83a30dda 0xd963ea869b0e16 0x215a1fec2e30add) (w 0x13dc433888f17ea 0x285402c466389fa 0x10d438347b9805a 0xc601889b2886b))) (q (q (w 0x26c0d9800b1681 0x20660068ad88137 0x382419c25306c5 0x20d604c83d70076) (w 0x2da241fc02d0ba9 0x7845df4853820e 0x41440c41e18a32 0x215e4fb85d490ab)) (q (w 0x217e1d1813714ed 0x218e0a0813f0d45 0x22f2455c2530e61 0x269245dcbfb17f2) (w 0x23365b78b7115be 0x25c246ec48d15b9 0xe433a48e1813a 0x1a963528433001a)))))) (q (q (q (q (q (w 0x236c43c490b89e6 0x1a960da86a491b7 0x14bc3ed836100e9 0x7440a480cd1152) (w 0x24444e86a30212 0x8e40cb81b50366 0x228c0168c75046e 0x257442888110602)) (q (w 0x3364eb81e3047e 0x1c641f281611101 0x214411b8197056e 0x190c3fb823f12ba) (w 0x28f463d41498baa 0x275c40883010e6e 0x3340a446a3805a 0x78c01686a30d62))) (q (q (w 0x2044180830313ae 0xf1c0b48bf6819b 0x2443374149914a 0x5843ad4301812e) (w 0xe3c1ed868e8607 0x23b414d82090842 0x74456480590fa6 0x137c01688370f6e)) (q (w 0x19be3ad847905c6 0x22140e8830f1369 0x2342f7468f85a6 0x22840f6870b13a2) (w 0x5dc45285810ab2 0x17be01687d905a6 0x213c2f7823f1109 0x12d425b880f0d1e)))) (q (q (q (w 0x1f6444788370f6e 0xa3c15b45ef805a 0x19b444d85eb0342 0x8fc120824314b6) (w 0x11c423b892307b6 0xdec44281d11152 0x20dc3db866f0cb2 0xb4c0bb88a5111e)) (q (w 0xa3e016875b0fb2 0x1964454845f0081 0x5dc45284df1592 0xa3c01687d905a6) (w 0xa3e3ad88710bde 0xb432c84b914a1 0xc4440745ef90e2 0x19541f4847b0d1f))) (q (q (w 0x5dc35f818305b6 0x1f6444788370f6e 0x11e423b8471005a 0x5dc07188a482ef) (w 0x117c5c284791152 0x1d6c26f83c70bde 0x2fba071c28f0fea 0xbb4196836f047e)) (q (w 0x60c32a82cd05d6 0x2140de4177805a 0x19bc454817706de 0x1fd4071884f0ada) (w 0x8945d74085851e 0x1af40ef88610a6a 0x4ec30985590d16 0x12d41ef889b0b0a))))) (q (q (q (q (w 0x228432c8a6b0966 0x150c235845f09e6 0x20e4448888f106e 0xb41ed837b0d6a) (w 0x90c11f88a90ada 0x13c418d413b8fb2 0x117c32c88a10972 0x2141458c930b36)) (q (w 0x223c3db830d0276 0x19bc454870b13a2 0x213c01683db0ada 0x21c414787f501c6) (w 0x1f641218241047e 0x196425a8af6810b 0xb6c59185eb137e 0x90412180850652))) (q (q (w 0x195444788370f6e 0x1d6c3ec83db0306 0xb4071884f10e2 0x196425a8a6c810b) (w 0x1ac209dc3db137e 0xb43ec82410d1e 0xb6c042832c82ef 0x60c32a87b70bd6)) (q (w 0x5dc41b888f0276 0x38c4278871005a 0xb7c02c40858eb6 0x214348428f8486) (w 0x1f64071884f051e 0x21c2042c75b005a 0x26fc3348659096a 0x17ac0c083eb07e2)))) (w 0x1edc37082db02ee 0x1cd4016888f106e 0x38e042875b0fb2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14499438098204019736582),(7,75264524628593120563003586),(10,103367400792108542871592982),(12,1026919682631073939),(14,107212048482320),(22,129),(23,74961887142624318423302241),(24,13892771975),(25,8486322025807343861928),(26,14429577351),(27,96768768532615),(30,9187564043226314096814),(31,1035947225669755014),(32,136905372663886),(33,8560329705974331457736),(41,14362787926),(43,584376614251204040031361687691),(44,8590393392),(45,96768768565387),(47,8523368657784718016706),(49,14497112150),(51,16616688715103144019930474951534026758),(52,13651113095330674720818),(56,923333041904107668),(58,1753174),(60,927825094242844729),(66,783709907777896545),(67,1085463728873414795),(74,74962256289190918019350625),(77,113811735830663),(80,136905372827849),(82,113259362263098),(83,1035928528602734689),(84,1441275036530638904),(85,136904701575337),(86,7637744776267170939016),(88,589390329467440288004186489017489974075418),(92,75264524502480783842451601),(97,109412029908202684592807978),(102,136347495260187),(103,100616455209095),(104,1425454),(105,4722884455657577725994),(107,1080987065535823951),(108,1049465171377447046),(109,1121523315305160857),(111,108205575952294483059064879),(112,12282282119),(113,783709905697382440),(114,91282385702903913231278094),(119,8486475167988299972808),(127,873798944769106058),(136,118210855911559),(140,113812742463633),(143,1008919575893254240),(144,100067437764751),(145,4722830383870988599310),(146,4722830383871055749134),(147,1008919578443644982),(157,1010197761372883686390122430489),(161,13208337187768711700553),(164,1080987616164069455),(165,7600761199083632992344),(166,1932092074401251350),(168,569507429804454082030734794776),(169,9187514501980541804748),(185,203417369329699),(188,873792345753075846),(189,9150458859502760444038),(190,69823436044572409723961478),(191,911232676960712175905661231149),(192,14905419600110310195234),(193,3383424),(194,873793445264703622),(195,576524531696025650),(202,75264229494204238254186668),(211,10846928735012546469894),(212,10847144907794660253702),(213,747804643539490373091471999016),(215,1121523315976298665),(219,1040455773166362759),(220,8523269561548874596490),(221,8523413684433464967302),(222,8486331036855224877224),(223,1035927981128999046),(224,491568),(232,8590426168),(233,100617193595030),(239,4722852930459380867114),(240,9150666051479267647654),(245,589390329183402363656569190938310137233422),(249,247610677356250354299502420008),(250,52174349017582079009859655311515041832),(251,10994736881380184383498),(253,11678351531),(254,11544125578),(258,136347495137296),(259,13429720619805338624043),(261,386577386038335462755241217985166960730138),(264,125907906732129),(265,1026919682966642856),(266,226506979082287),(270,61479228978961233119319965065135325250),(275,3288653839),(276,1360149213027319846),(292,11142914363599129722894),(298,2271877479334687806636249575604240),(304,9187523502580377649304),(307,1121520016770343085),(308,576519582752784426),(311,7870322672225898957079418149060642),(316,59822521210098784730594229708680224808),(320,11289668611578937106450),(321,1040432681274704047),(323,12081062034),(324,12215279762),(326,279804675603064522010156875805),(327,70371898630169),(328,702645112874147868),(331,819741454247182390),(332,824256598410469415),(334,126034796609696959604080660),(336,7583760431),(338,413),(339,72846304054487886520139952),(341,544997683829080120),(344,1085497260689489975),(346,277330306866150144393750085666),(353,11437373171306787553299),(363,9187564032778806100141),(364,963870386017198219),(370,11807033199945849847856),(377,113812943519879),(378,12765628834200420999194),(380,1080990368231374945),(381,1441222253261217809),(384,96217066496114),(385,15100428312),(397,247606446115881701997610811420),(400,103915929870492),(402,104576326629737570555781146),(403,111063962894414),(413,13893132430),(414,1013428677844017325),(416,4722848401019082522671),(417,14794739153262386675778),(420,121509928083654),(422,131956429406365),(425,123314123386405015691821122),(429,1855615545748684825),(430,8707682954689777508406),(431,576510784042254365),(433,3959816221),(434,174243681686432774924282416076835116040206),(436,12027664488512367419398),(437,846849518089030855946956030024),(438,4722830402015615115286),(439,98967590600818),(440,12618090910408166268950),(443,960738189273935737059862134801),(444,12618090910408166268998),(445,3440768),(446,127008761110697),(447,10536566800),(448,136905372786883),(449,85769021005883),(450,458800),(456,98967590600762),(457,1117025214175764678),(459,131956429406266),(461,70427898891316682393043092),(462,465522895143708307142464802077541291606022),(464,75264524642109967430238414),(468,1427404240209083502869363181046295735891935266),(470,13691871370),(472,199018786078797),(473,1630361895557636173),(477,1080977172481572918),(478,14315123814493300736017),(479,11879317560),(481,136351656132665),(486,1504245711217672206),(487,554644289248855939012014350362),(489,8412539555311223431340),(492,886401642377635721902182555727),(502,91277847448039477437923375),(508,4722884429266077171738),(510,544997684231733273),(513,123154966913114),(515,12470404365078758055954),(517,13651626560120932646962),(518,117661972979858),(519,14228807826),(520,14363025554),(521,1035951067315855456),(522,968374536943911051),(526,931043344366741608341088698420),(527,113259362132026),(529,14832787611),(533,7859263338288086687922),(534,5608458770086332391440),(535,11585257872820776878127),(536,123709890846858),(537,8523413693231168536710),(538,8486078798438089809970),(542,12416573609),(543,16174669997),(545,131955220938849),(547,131951663783994),(548,1540279456911474758),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(552,977399330801049742),(561,131951059804218),(565,1121528812863414441),(569,569517100915863111478911614992),(574,1013429227600052344),(576,11142189231282564972561),(581,8412692696941886718105),(583,428),(584,8855446079355061403737),(585,9187505488733100589209),(586,48384350666774),(587,846820507706404471017958989846),(589,136904768413877),(597,1558296054712647754),(598,94907429023652301324623898),(599,1558296054712582170),(600,136903359135890),(605,122407429003680743806222365),(606,8855085735304879267855),(607,123314123386407213708361757),(608,70374918840387),(609,247616118703174372530829410332),(611,123709890822172),(614,1026942224498704541),(616,123160135016604),(617,12765583798204147130397),(618,12618009843415447429145),(619,824243403734728790),(620,1121522216330772663),(621,136354542321692),(622,1597518),(625,36271648864092855810228258),(626,1585337444088905816),(630,194620672491619),(631,194621209362531),(632,109411771653779054783848495),(633,227),(650,487304290122605574901487157182466651111458),(653,98967321264173),(661,1121514516997619865),(662,6510313560),(663,4361238061868040971532107659731082),(664,13282160193960348811304),(665,1116992773615460380),(666,13282196226605859799080),(668,136904701403248),(671,75264192587205291147804856),(674,9150593952648576835612),(675,1080992019110232232),(676,1117020816129196200),(677,1117024664621220008),(687,269902968788123804504984715298),(688,1639371844329504812),(691,13087727702),(693,101167352111273),(695,544997684231733304),(697,8486479672687170011270),(703,16175112241),(708,126458401448087),(711,136905372328105),(717,33853944681719847509622818),(718,1675405039931916340),(721,136355885252788),(727,1008872844635611223),(737,576493741612023834),(742,134706081046744),(745,12987084355170791555159),(746,3539072),(748,175929980952593),(749,21475328048),(750,175929444237359),(751,113811266027566),(752,14351864145614343323654),(753,113809789468807),(754,14315123789751604543522),(755,14942159955973048975366),(756,131944684052523),(757,15089887040847405711394),(758,1085463728604979342),(760,100617461899411),(761,3547451),(762,1121528264047395029),(764,3318031),(765,3186967),(766,11585037196439035723823),(767,1008892636314730553),(768,614090803521155593099473961007),(769,3186971),(771,1116976276981891161),(772,3514653),(773,1612345298024603689),(774,14499591230488700059682),(775,132502896615563),(776,14794739135668052885538),(777,14499591248083033849922),(778,3187043),(779,8855486620552029077654),(780,3186983),(782,2150183023526277184971203076702218),(783,972895730300936330),(785,3187015),(786,1117025214578606280),(787,8486475169637500305608),(788,13893157015),(789,1040440377453437071),(790,3547439),(791,59485062437019639940397353020015870024),(792,118209782169742),(793,3219763),(794,8597218685024632193230),(795,136904768422005),(796,8412526041763293757582),(797,163354646046384696539016463816118745096239),(798,8486466158037849686150),(799,127008425828559),(800,9187559539074045223080),(801,3547447),(802,3350841),(803,123155772055610),(804,932341339932147846),(805,8486470661088258408595),(806,963152109616575732607795412998),(807,571997214079711165617330774162),(808,8523413693780991590574),(809,80273610948675),(811,11806492730052850417711),(812,70375254491224),(813,188030850195478),(814,130872714015405558066536474),(815,3547457),(816,8264843959346414444571),(817,24832032869),(818,14647165200672710262850),(819,6125842350033990642884361899597862),(820,14942313105852063088706),(821,1035908187906162790),(822,15052993570294320398402),(824,75264524628591471094153392),(825,11807033199947460640816),(826,100616455241874),(827,1008885487811043375),(828,3481935),(829,1044962122311327951),(830,3187027),(832,136349642866745),(833,702641815480746012),(834,3383639),(835,1040455770481967273),(836,3449175),(838,11807033231835310555183),(841,103916131229862),(842,1121520016703504534),(843,12618036865563303231567),(844,8855473096552094556231),(845,3514715),(846,846820506821127387566534443087),(847,118207567044679),(850,8523413693231168676015),(851,3514721),(852,1080959577745260604),(854,7896138818633998917771),(856,8590426160),(857,126451555524666),(858,3449191),(859,13893132463),(860,15975709130773181620269),(861,103367400738063147178860569),(863,7583793199),(866,131955220627553),(867,3416427),(868,123709890822202),(869,123708883484785),(870,927827290380279867),(871,517964540790104090),(876,1441222253462618141),(878,136905372278929),(879,927784408151613483),(880,70372502659089),(881,1072111691360620170398830813226),(882,32438747373585),(883,1855615545748676633),(884,14795212040019890470978),(886,4722848418613416312911),(890,15503646855),(892,3449209),(893,83568923975735),(894,13651671604913836523570),(895,886440030015614491292758392911),(896,136905572950073),(897,123707272380432),(898,16174678121),(899,3408000),(900,8120623152),(901,3473536),(902,74962256181087484129321052),(903,13761568335255637671942),(907,9150670554529273585864),(908,136351656902713),(914,1035927977571672118),(926,684627416971264024),(927,136904768725208),(933,576511335945879578),(944,2596448045215476163395107301285954),(945,79172421238863),(949,1035941725963935914),(951,118211392749703),(961,1121531013564825817),(962,9150666051479267893455),(964,819754099772031030),(966,80273610948666),(969,8264929560728911937686),(970,13893206214),(972,927821796849270862),(973,108203104088588605979025455),(974,963869287847886934),(976,80273610948698),(978,1008886590141939808),(980,13208413754460270772297),(982,873799495061913738),(984,175933739761724),(986,131956429406352),(988,131951059468335),(990,123616539322239865447612450),(992,136354542829625),(994,101167352152230),(995,436899747295887408),(996,136903694655641),(997,576491542320398358),(998,968374534997622918),(999,1117024664621359281),(1000,2292159902540046336915620455915554),(1001,576527280542253112),(1002,3506304),(1003,576493191252230170),(1005,4722884455657577693222),(1010,70126220951324129169359015),(1023,1008923972396064826),(1036,100617059221639),(1044,576524531696156754),(1049,62126366629905),(1050,13893034119),(1055,432),(1065,8523364137141049614489),(1066,100617059246215),(1067,6752183941293767254030),(1071,856689267750810177992959418397),(1073,1116979029653635192),(1090,53330005327897),(1109,79172421369905),(1110,1639370194860736556),(1111,111829881547431942942285874),(1112,1117024662808625249),(1113,1117024664017289336),(1114,196819561537603),(1115,196819561537571),(1116,1116971880479072305),(1117,75264524642111064458494120),(1118,1121528813870399654),(1119,13892935819),(1120,9150621011627119288416),(1121,9150621011629736509529),(1122,126454307012669),(1123,544999334170386520),(1124,113813010899089),(1125,53330273763357),(1126,69823804979453883109982376),(1127,14564319433),(1128,576493741612089370),(1129,3383599),(1130,12618469225971206258775),(1131,576487143736950822),(1132,66528037232687),(1133,8486511163792654278743),(1134,136903627784345),(1135,4722884429816101527578),(1136,127008023109807),(1137,2596448045215476163395107301294146),(1138,2028448957264014187371642338213922),(1139,3481959),(1140,103371643597287042329468950),(1141,8486326530506415587462),(1142,576527279736946744),(1143,103371644007116257754800150),(1144,13872496542763753201720),(1145,113259362205793),(1146,127008023109834),(1147,454635022720153215127120197213664087130129),(1148,13892804747),(1149,11142297321521979711530),(1150,62266099870727869073277062),(1151,175929444204591),(1152,1080949679992873053),(1153,792726998207307791),(1154,113808983547975),(1155,1080949679992578107),(1156,13892698183),(1157,1040449175492681894),(1159,113811266068646),(1160,79171347497039),(1161,11142315338119512449038),(1162,932354531118497878),(1163,1396182408629731366),(1165,1044962122311065775),(1167,819733752497750062),(1168,9187577554574884929689),(1169,3449143),(1170,7383693398171521643463519716663340),(1171,3416379),(1174,1121523862846480534),(1175,1026944424931295426),(1176,78621121822766),(1178,1116992772810154000),(1179,3481903),(1180,109412029912708484048576559),(1182,1008884938055467054),(1183,927825093706129432),(1185,968387731620216971),(1187,96723215973965199523151919),(1188,8523422706478744199372),(1190,684626315781611544),(1191,96768768704678),(1192,1040432131183337622),(1193,9150593984536427307062),(1194,1121530462063755417),(1195,1080977170468306968),(1196,1117015865104793657),(1197,113811198787734),(1199,14315123807345938333762),(1200,7158160941804285935750),(1201,96217603424395),(1202,14430003350),(1203,1040455770549117063),(1204,3416411),(1207,9187564039927108223160),(1208,127008023109774),(1210,16174915760),(1213,8597218666330316988586),(1214,1035945575462789254),(1216,1040432130981970062),(1218,1035891143059628115),(1220,10469916733),(1221,15503745190),(1222,13208413754460270542886),(1223,7932924192900087103622),(1225,2170465435547780508135207559380998),(1226,972895731307700371),(1227,16711983288),(1228,132505715417264),(1229,3481969),(1230,15089945614031377539106),(1232,3449203),(1233,116010826260627),(1235,833263249520951440),(1236,79172421296218),(1237,1695939),(1238,1035927975893524519),(1239,16174129201),(1243,11585073225236054728730),(1244,886434589258986293865833160751),(1245,9187577558973266985127),(1246,1085497260689260600),(1248,78620316352528),(1249,13577348635934797389872),(1250,3416435),(1251,927827290380263451),(1252,11142315338119445266446),(1254,136346555850807),(1256,3481963),(1257,136349642858551),(1260,1121515066753458342),(1262,13893189767),(1263,927841585306451985),(1264,968375087236817043),(1266,1121528814205984944),(1268,100617193644201),(1269,11142090152090762821673),(1270,1693423836756484184),(1271,13651108582383788974135),(1272,136905372786861),(1273,136355885293748),(1274,123152953647121),(1275,130872972157224901929197582),(1276,8486452634044761030790),(1277,1121528813870317752),(1278,100059182391339),(1282,136905372786737),(1285,12765628834750780792858),(1286,819717261098401820),(1287,1080977172481187894),(1288,131953073455153),(1290,131951059410991),(1291,1117024664621359272),(1293,118211594215559),(1294,131957033476281),(1295,118211594494102),(1296,13355929156955920621615),(1298,8412728726839155589314),(1300,9187505493132019597506),(1301,100616455241779),(1302,136351858401432),(1303,103367400792108542938767439),(1306,411078048925822023393198867443441444667426),(1308,111062419390542),(1311,4722848400468722704410),(1313,9003074067446503940253),(1314,990910672928645199),(1315,7158165463545855164550),(1316,1117015863091470423),(1317,119310837670039),(1322,1040455772025577647),(1323,7505387856700126030729720984199195),(1325,136905372786864),(1326,8412728726838417309849),(1327,13873392827809613414425),(1330,1040449725517127830),(1331,13208413748962376736809),(1332,8486470661086043586694),(1333,1085494518957400233),(1335,1035925232752582790),(1336,3514711),(1337,1117015867252736089),(1339,12765664862997775466522),(1343,819741450354417718),(1344,136904298954967),(1345,118761685926071),(1346,8486331036855090659496),(1347,10470252679),(1348,13208413754460270772294),(1352,10537025560),(1353,1121523315976364201),(1356,1040455772629491847),(1357,1121530463808970968),(1359,79172421369935),(1360,13208765035231608365154),(1361,968387731553083438),(1362,1040450275608510671),(1363,136905372827879),(1364,1441214006856900633),(1365,819733753772818478),(1366,100615380738099),(1368,1121528813870055605),(1369,38689869442725882091987023),(1373,16443400371),(1376,1121528812729393328),(1377,9187491977385200967874),(1378,136903627759817),(1380,1008889887535808604),(1381,13892968523),(1383,111230326070596805665177648),(1384,1035945575932559499),(1386,4381495706021261461097490666356870),(1389,123324084731801904668377138),(1390,118761685926041),(1392,819734300642910255),(1395,118761685942470),(1396,127008090284233),(1397,9187505488733838868674),(1398,1085494518957547718),(1399,111829918476942290041921591),(1400,1121523315976626377),(1401,132506990485703),(1404,13318999609771288756258),(1405,127008761258150),(1407,101167351947411),(1409,200118633340972),(1410,1666466566462398514),(1412,13892944043),(1416,13893156879),(1420,1441222253462593561),(1421,1121520016703463627),(1422,112443752355270242096283730),(1423,16616688715104353167133541411229655046),(1424,1121523865061097589),(1427,132506654679185),(1431,932341891634348177),(1432,38689205305894383349358621),(1433,13355924648406880313355),(1434,131955220553786),(1435,14564352146),(1436,8523373161384344993938),(1438,932356186829086859),(1439,8486322025257252274310),(1440,96218408665226),(1442,1044962122311000233),(1443,13893157039),(1446,8265118744350733107257),(1447,13651113095330338922551),(1448,132506990272685),(1449,8486470663288824971398),(1450,4722636731286102032410),(1451,1441222253462552605),(1452,968389931650171026),(1454,7896134288640320413774),(1455,11437499272096421175334),(1457,13892763787),(1458,96218408771726),(1459,3367548648892260790728930442054176270729756678),(1460,1040432681274695830),(1462,118211392954503),(1463,1040455773166624934),(1465,8486326528305781686406),(1466,113259965956124),(1468,2089335797133173826439968242941962),(1471,125908511481958),(1474,1008889887065841751),(1475,96768768655499),(1478,8486326528305781686415),(1479,74962256293718159898493070),(1481,8597218683924583137414),(1482,113813144846474),(1483,113812943519882),(1484,8560298174177856389209),(1486,6457112607209724887118),(1487,1008925627905581208),(1489,945838393240854617),(1490,13208386729564038815782),(1491,128106460790951),(1492,7342512083313423121744144143638577),(1494,130303940485286),(1498,1035907085978312783),(1499,11142315338119445094414),(1500,132502963740838),(1501,8486466158035635093638),(1503,9150666051479267508390),(1504,1117005966950203505),(1505,13208332681419566997542),(1506,8412544060559849750675),(1507,2028374673607142817089751238328326),(1509,1121530463808970936),(1511,13893181575),(1512,96217603334167),(1515,58639691477378641496719494),(1519,932346290217803914),(1520,100615649910926),(1521,1540348726412509251),(1522,103371422682229364935557142),(1523,12618581870388051640342),(1524,127007955804335),(1527,16174678189),(1528,1117027412192166038),(1529,968375087236792473),(1531,113259362271345),(1533,1026919682631073959),(1534,108203325485551235583762502),(1535,1085463728873414798),(1536,7113768984),(1537,1117005969499996217),(1540,1040432681274720431),(1541,9150404814659709632569),(1543,1040449723772100783),(1544,11437499272096421175318),(1548,109411734719758510718410799),(1549,927840490828922958),(1550,8486430115490425069607),(1551,75264524642109965081100456),(1552,1974501),(1553,1035891143395270746),(1555,1085468127255666827),(1556,1008905284121591904),(1558,792729753228730503),(1559,1035926881885814886),(1561,13651108582381641228307),(1562,15101264029),(1566,16711983320),(1568,7158165463547868733606),(1569,132502896590993),(1571,511805949951477854229682835761996606349346),(1572,111829881506892948957519927),(1573,27203930336646697224339496),(1574,594245071879327059109264850984),(1575,10847144907794660253719),(1577,411078048925814595148352666896638757109794),(1578,1914089222441812010),(1579,932341891634380939),(1580,8523413693231168536719),(1581,1121530462734844057),(1582,122407096840672632358789126),(1583,136905372786893),(1587,134156258082877),(1589,112443752355270242096021554),(1590,10884029392041627942946),(1591,12618550336945597931607),(1595,136347495292971),(1598,11843327642267988451354),(1599,16175136989),(1601,131948911910955),(1604,503637843795665278203456558679590902759458),(1605,98967590600794),(1608,1116976276981882938),(1609,136903694672053),(1610,927820694115704847),(1614,9150593986187239162008),(1615,74962293182696660443398294),(1617,1040450275608486038),(1619,16443138194),(1620,1085494518219399344),(1621,129757137567861),(1623,963853889651286074),(1624,127008023109771),(1625,9150512881256066572303),(1628,963853891262038105),(1629,1035913683047768091),(1630,74962256293718160435437736),(1631,1049435481946030249),(1633,15101264085),(1636,91279507839653695482691598),(1637,5608467799828595679289),(1642,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38c16f86e10e69 0xb43ec875b010a 0x1ac40ae8988810b 0x58c39a824501c7) (w 0x1f64016808510fe 0x1ac20bbc15f010b 0x1f640bb8735048a 0x5644c44177805a)) (q (w 0x311a042c177010a 0x5de44787b70646 0x27d216dc3b90abd 0x11de39a847182ba) (w 0xb8c3fa81050eb5 0x58c43f410585aa 0x11ee42783e317ee 0x10722a1c09d0109))) (q (q (w 0x82418785e5039a 0xdec38481d10df2 0x1bac016888f0f6e 0x157e17882ac883b) (w 0x161645482e31521 0x157a2f7c7f50936 0x22a43ad85a101ba 0x17ba2afc2d505a6)) (q (w 0x9641b7855f0af6 0x17be136808504ba 0x22a42d581670b5d 0xab443085930b42) (w 0x37628f80dd17e6 0x16842a084cd0ba1 0x3743ad82e31152 0x1fd416688391122)))) (q (q (q (w 0x17bc2be80dd8abe 0x9741b7898900b2 0xc34042823f04b2 0x1506136837b0df2) (w 0x77c427854307a9 0xe7c450855910e2 0x16042ac88a10aaa 0x27443eb85c30a82)) (q (w 0x141c27745418e16 0x2eb42a98c2d037e 0x228404285590aca 0x1506016854089df) (w 0x21822a1c189197d 0x5ac5f9887f0ec2 0x226c45482e30eb6 0x157c3fa8c090c82))) (q (q (w 0x1f5c02c826d059a 0xdbc5aa830d1312 0x214447883704d6 0xb411f8541114a) (w 0x2d54238898884d7 0x8fc2a088a508e3 0x21412b8735005a 0x11c439a426b84d6)) (q (w 0x214016826b04b6 0x96e11f8541114a 0xb1a135c39f1471 0xa7c4a8447185de) (w 0xf540328b96853f 0xbfc48b454192fa 0x21840ac8b848abf 0x65c28883590c3e))))) (q (q (q (q (w 0xb41bd86b509be 0x9ac2aa45af88be 0x1c2c4e8808503be 0xfd433888a484d7) (w 0x1ac2e887350b3e 0x1c40a7821b043e 0x63c14380c9017e 0x258a035c8391122)) (q (w 0x17442bd8a4700b6 0x168424d8641050a 0x2064163806b06de 0x2142b5883916d2) (w 0x8e45e2830080d7 0x9ac45281e30af6 0x147c2ac88710af2 0xdbc2d0849b0ba2))) (q (q (w 0x12cc0c186db1122 0x22920a7c0851142 0x42423b8a470c1e 0x1f140d9883902b6) (w 0x53c10dc085031e 0xc34042856b00d6 0x19642598059059a 0x1ae01686b11312)) (q (w 0x53e3fa88851521 0xb4358898900d6 0x16435889890b0a 0x41c430406b805a) (w 0x138426f8ac908ce 0x15ac10d836e843f 0x21410f88a91926 0x1ac22f8059059a)))) (q (q (q (w 0x86e01686b11312 0x147c65380130b5d 0x17042df87c5058e 0x2da444d845f1926) (w 0x2154053426b810a 0x2da413588a91592 0xb3426f80850436 0x262403584e100b2)) (q (w 0x26240a7802d0d62 0x29a035c02d0d62 0x53e14182c90366 0x16c4155838f0569) (w 0x141c0da8cd51746 0x229210dc819014e 0xaac28f826b8b06 0xc3c10d821f0b62))) (q (q (w 0x2143db83290412 0x60c32a837b0df2 0x203c035823f005a 0x53c08280a68437) (w 0x21410d82cd0506 0x416454806b047e 0x13ba0a7c57702ed 0x2ee42a181970abe)) (q (w 0x53c45285810b06 0x203c20e830f0c2a 0xdec49186f9010a 0xca411f870b13a2) (w 0x60c32a87f505aa 0x22a4035802d020a 0xd641e48326820b 0xa6c472414f873e)))))) (q (q (q (q (q (w 0x16b4104838d08de 0xdec37c832911da 0x1cd20bbc1830caa 0xf8c1fa884f165e) (w 0x86e0428bb9114a 0xfd442781190e69 0x218208cc08507c6 0x324c4278aeb06c2)) (q (w 0x15942b183d30f2a 0xd6408c88a50b02 0x65c0da889b0a22 0x21441c88910436) (w 0x466016837b0d6a 0x53c28881971771 0x226c01981e30aaa 0x160452d85591142))) (q (q (w 0xdec35a80850b1e 0x464016870b13a2 0x15544504033847e 0x8e41ea81e3073e) (w 0x15d44278735011e 0xcc45283e307ea 0xb438589d1010a 0x15dc1354033847e)) (q (w 0x8fc08280330a3e 0x2e9c1eb403380d6 0x214c3ad406b8476 0x21416a82e30fea) (w 0x12144fd4105859a 0x21fc16681051152 0x218401680590066 0x18ac1eb4105847e)))) (q (q (q (w 0x6542a5411986ea 0x1f3a0a7c33d15d2 0x22a20a7c14f090a 0xcc43f84850e12) (w 0x1fd41b9892f09d2 0x1a1c0a7891b0a2e 0x1dfc09b825b03c6 0x21c408c884f0292)) (q (w 0x8fc08284f3101e 0xcc43f88391122 0x1b2a082c861010a 0x229443084f30cf6) (w 0x285a08cc03310fe 0x29144274149890a 0x20e4574892f114a 0x4142a181491122))) (q (q (w 0x21fc4308119010a 0x19459e414f8066 0x53c1ba817d18ae 0x20e408c85430292) (w 0x21fc279896710c2 0x46608280850066 0x21fc08282a709d1 0x46444888390066)) (q (w 0x5244ba8a248293 0x21fc41c88910232 0x41608288610066 0xcc43f82d30605) (w 0xaec07883028233 0x21fc0cb85d50c86 0x46401681050066 0x25c04e84328233))))) (q (q (q (q (w 0x10dc04281190476 0x1a9208cc4f3020a 0x4643fa81b5121e 0x13cc0828437010a) (w 0xcc071887e820b 0x38e0168105047e 0x1d6c40782d30db1 0x21fc0ae81610efe)) (q (w 0xb40c186550066 0x17441428ca6820b 0xc344c484cb01ba 0x9643d8805906de) (w 0x16042be823f04ba 0x21fc0c186f70caa 0x1fd401680850066 0x289401f4059820a))) (q (q (w 0x17243ca809b09d2 0xd6c3ad40dd8ac6 0x20e4448845f14ba 0x16208cc03310fe) (w 0x38c41c889101ba 0x1fd4042803310fe 0xff43ad4059820a 0x22445148a5d1152)) (q (w 0x226c019887f1072 0xc0a06ec45f01c6 0x226c454856f05c6 0x21fc274845f01c6) (w 0x52602c88a50066 0x2a0441a86ad0c79 0x13a406e834b0292 0x1fd4042803310fe)))) (q (q (q (w 0x38c02c88a5020a 0x1e5406c873e810b 0x12ba06cc835158a 0x2a2409b835f0a9e) (w 0x22843ca8359101e 0xdec35a87d50d36 0x1dfc259802d1136 0x37406c88a910e2)) (q (w 0x13242658059114a 0x2144488839125e 0x4143fa803310fe 0x2c4183405981c6) (w 0x203c4c4813706be 0xb42ea85f3111e 0x1892042c77f020a 0x3661a580b18ac6))) (q (q (w 0x12cc265808510e1 0x216019887f09d2 0x319a02cc05908f5 0x16042be87b10b66) (w 0x20e44488a290ac6 0x60c32a803310fe 0x1644528085005a 0x22a406c811881bb)) (q (w 0x214071802d0306 0x37202cc059114a 0x21fc042805909ce 0x16a40e840338066) (w 0x3f45164059805a 0x244a042c1fd030a 0xffc2c840dd942a 0x1b4c2f0866504ee))))))) (q (q (q (q (q (q (w 0x15c42b0859b0da2 0x13c012820d039a 0x2e9411788d70716 0x1c2c47385d50c5a) (w 0x9a41da8707138a 0x1ea431740e389d6 0x231c385859511ce 0x10dc3a885d70a42)) (q (w 0x1d1c51283af08be 0xcc242875d0ea6 0x4163a9871681fb 0x13ac08280fd0eb1) (w 0x121424187550066 0x1d5c3a98747144a 0x416016885681fb 0x8cc086823f01a2))) (q (q (w 0x2dbc39e8ca90242 0x121427980350f0a 0x23d44b880770756 0x1d1c512874901fa) (w 0x58c38840fd8ea6 0x32aa086c75907ce 0x147c19585ab061a 0x158c2c0857d047e)) (q (w 0x60c32f86f7021a 0x1d74512845f0baa 0x1d1c49780fd090a 0x3f601684830ea6) (w 0x31fa02fc37500bd 0x13a44978ae7072a 0x330c3a3875301fa 0xb341c2410d81fa)))) (q (q (q (w 0x1c4441987388233 0x4343ac816302ba 0x1c640e8410d8e86 0x12dc4af4121805a) (w 0x91c1f64149896a 0x1d342368872829f 0x5f6226844f0802 0x60e3a780f117cd)) (q (w 0x11620c2c44500a5 0xe541c941959576 0x1f9428c421b8a92 0xc5413a8306843f) (w 0x9ae45c88a684b7 0x195a13bc4c91291 0xb3c0fa4285805a 0x21320fac1cb04f6))) (q (q (w 0xb419642a7897a 0xc0601684e4856b 0x16b2181c02d0b61 0xb42bc4315805a) (w 0xca60168328864f 0x1f4a195c02d0f95 0xb41bd432d805a 0xdce016870686df)) (q (w 0x1bb21bdc02d0e15 0xb45594393805a 0xf260168b18872b 0x2d5a1d4c02d0751) (w 0xb43ed43fd805a 0x1076016882887ff 0xd02226c02d11a1 0xb40bf4341805a))))) (q (q (q (q (w 0x34e01680d282ff 0x130223bc02d11ad 0xb44f6447b805a 0xbee01682fa8907) (w 0x170a092c02d0249 0xb446f44af805a 0x130601688e2897b 0x23b2264c02d1661)) (q (w 0xb437044e1805a 0x256016809489cb 0x48a017c02d005d 0xb43394123805a) (w 0x13be016874a89cf 0x7aa28bc02d13ed 0xb407241eb805a 0xfe601683f881cb))) (q (q (w 0x251a2a4c02d0db1 0xb41bb454b805a 0xdb6016836c86ef 0x77a134c02d04d1) (w 0xb42e941df805a 0x11ce01684728abf 0x52a0c3c02d030d 0xb4386414b805a)) (q (w 0x15d601686a88ac3 0x7421afc02d06bd 0xb40a841d1805a 0x15e60168a3e82a3) (w 0xefa172c02d05c9 0xb414743bf805a 0xd960168364851f 0x4ea21ac02d0869)))) (q (q (q (w 0xb45aa413b805a 0x5de01681768b0b 0x2032016c02d01c5 0x57c02240e3920e) (w 0x2fc006812f03ae 0x8a2022c2bf018a 0x2004437886d03da 0xf2c1eb884a818b)) (q (w 0x8b4193854d00ee 0x24dc4cd82470452 0x652097c35906f6 0x25542958107091a) (w 0x2fc1cd410785de 0x324c2e08287008a 0xffc43d404585de 0x65c297807506c2))) (q (q (w 0xcc16489a310f2 0x88c49e809d16d2 0x25c04887a50212 0x55c08c8afe832b) (w 0xf3c3b941d78212 0x200c09f81e3059a 0x55c11c813115fe 0x75e08481d7047e)) (q (w 0x21f211cc31303a1 0xe1411f825317de 0xbac00c82cd0e52 0x75c045819505da) (w 0x248c1b7419590ee 0xd542158bfa83af 0xb4c0e842bf881e 0xeee0b183ba8737)))))) (q (q (q (q (q (w 0x258a1e5c1d70579 0x58408643cf8282 0x25645a689fa8857 0x1974355452b859a) (w 0x14be3e38301047e 0xaea2c7c1d716bd 0x16c4b180e703ae 0x75e0cb8385047e)) (q (w 0x75e0eb83bf170d 0xf2a2d5c7190709 0x39c081874304f6 0x1ce4465874e8797) (w 0x57c3da45ad8e86 0x16b611f85ad0b5f 0xc3422f82bf08b1 0x21c29581c10296))) (q (q (w 0x16c11f85ad0c1e 0x55c1e7842b00c2 0xb3416981970796 0x75c5a285190cf6) (w 0x4c15782890122 0x1cf4658893e80b7 0x1d64081810b036e 0x43402d874f0a6e)) (q (w 0x6dc16987190e7a 0x16e08981030216 0x75c3c6827b0655 0x42c07381b700b6) (w 0x21e0ef87e280b7 0x3152048c1b51215 0x212c085c37b09d6 0x308c2a941b79092)))) (q (q (q (w 0x75e1bd89d103be 0xafe432846710e5 0x6dc0f1855903ad 0x189a0ebc55903c6) (w 0x2f4400a43cb81de 0x1840fd807510da 0x123c538821703fa 0x1d5c1698c108a57)) (q (w 0x39c20a81030fe2 0x20fc321852b14d2 0x202c005801300c2 0x75c44b81fd03f6) (w 0x85c0f18559036e 0x105402d87f0836f 0x1840db84f312c6 0xab202dc21703f6))) (q (q (w 0x258c16c81290256 0x24421982890c9e 0x6dc279850300b6 0x184009800b1062) (w 0x85c0fd85c50b96 0x246316883e80b7 0x16e10b805b03f9 0x4a65d6857b0a31)) (q (w 0x190c095c2d516bd 0x75e41f88730fce 0x300c2c7428983be 0x2002144c2890fc6) (w 0xa240efc7fd03be 0x16c0f185590513 0x13cc09481b5032e 0x296c0db821703f6))))) (q (q (q (q (w 0x6dc27981290462 0xaf2118c21703f6 0x1f9a156c27b17a2 0x20fc32182ad010e) (w 0x15640cb81b503be 0x18402d81b703c6 0x16fa043c21703f6 0x8fc4b184530232)) (q (w 0x21c5d6851d0866 0x18400581b709e6 0x1862e2821703f6 0x2e3c0cb81b50511) (w 0x78c2ac823100c2 0x17402d81b709e6 0x85c0fe821703f6 0x17622d807480b7))) (q (q (w 0x1de202dc05b0065 0x2022030c77b07fe 0x2c22043c80b07fe 0x61a0dbc05b042e) (w 0x17cc13a85fd0536 0x134c3c041df907e 0xb5419541fb9102 0xcc43987e704f6)) (q (w 0x115c03a42179002 0xb84181845f0872 0x16442ca83f71896 0xb14145826d00d2) (w 0x21b401984eb0f8a 0xe1c0cb811906b2 0x15742ad8a89174a 0x21ac56784eb0a42)))) (q (q (q (w 0x13cc11f89e9197a 0x239c4cd886f10da 0x1be41b989c506f6 0x466019887306de) (w 0xb045c38085046d 0x2e1c5eb4085806e 0x21ac2908ba5032e 0x46401b80850506)) (q (w 0x239c437886d103a 0x85c019887306f6 0x30cc5bc403781ce 0x15e4435804b09d6) (w 0xc3c0c5826d177e 0x1ae437187c5058a 0x2714433881b09e6 0x8ac062819706e6))) (q (q (w 0x21bc0738217048e 0x21b401b80d103da 0x2004019883f0c5a 0xe1c2ca8c4a8233) (w 0x66c478855b1512 0x2b3c188830f09d6 0xb340f0828510d6 0x31412381970232)) (q (w 0x21b4279803701a2 0x20fc316865f10de 0x1be41bd88e71336 0x2004019887306de) (w 0x16445158216806f 0x116c03a84390882 0x15bc544845f06b2 0x13cc0f0886b09d6)))))))) (q (q (q (q (q (q (q (w 0xdec473886f10da 0xcc4398373138a 0x2e9208cc2cd006e 0x32f443581e18a42) (w 0x2d7c3f380c501a2 0xb3408c819703aa 0x18b4437886d09e6 0xdec473883f0c86)) (q (w 0x466400803310e6 0x65c0da80c501a1 0x75409587e683ab 0x21b40cb81e110d6) (w 0x20fc321862d10de 0xcc439837b11ce 0xb240eb412b9002 0xcc08c80370256))) (q (q (w 0xd6402e41d79002 0x2a242c8845f0876 0x17601984eb0ade 0xc441238b1f03d5) (w 0x165c2bc85fd0166 0x7742a1831501a2 0x2efc28c81c30a3e 0x9c159805d10d6)) (q (w 0x1f9c10b827b03ae 0xdc08c812b0592 0x17cc47389c50df2 0x20fc1bd837306de) (w 0x206c01984f310e6 0x21bc43688670f3e 0xc3c30640379002 0x7fc0f1861b060a)))) (q (q (q (w 0x7144a782370352 0x9ec433879f047e 0x141c019883f0be6 0x17640080d1032e) (w 0x55c498808b0ec5 0x21bc06880e70262 0x2dc387859c8233 0x16342c884190536)) (q (w 0xfe425e854d03e2 0xa8402e83270232 0x65c01385190a3e 0x206c2798b5f0572) (w 0x1694437886d0f3e 0x20fc321827b006e 0xdcc4e2837b1336 0x1c3a02ec8010066))) (q (q (w 0x4662c88c6b016e 0x101a095c4e3064d 0x75e37580f50cfa 0x31ac08c8419016e) (w 0x4ac2a6858d0b22 0x12f40f881e9052a 0xdec4cd827b07f2 0x75a0f5c373138a)) (q (w 0x164463581190832 0x7a4095854d0b1a 0xdec4cd827b03e2 0x7ac0598373138a) (w 0xc4c0ac87708233 0x206c08c83050df6 0x9ec2d2886d0f3e 0x141c400883f0be6))))) (q (q (q (q (w 0x1c9a08cc033059e 0x46437d825302be 0x56c48a8c948233 0x4cc05d8771089e) (w 0xc9c2ae85e50bc2 0x1e7c40d82270096 0x266c2478a7110ce 0x244a05dc35906f6)) (q (w 0x17f414a80bb048e 0x17cc316819f0af2 0x20fc32182bd038e 0x78c19183048177) (w 0x4ae400823f046e 0xc14189813d07f1 0x31ac00180010a9a 0x180c30c86f30352))) (q (q (w 0xc9c2ae85e50bd6 0x2ec06882cf0256 0x71c28c851d0a3e 0x17408c82bd032e) (w 0x219c3cf84f30a0e 0xdc2d2886f10da 0x20fc2f9864304f6 0xdcc4e2837b1336)) (q (w 0x150a000c8010066 0x151c068800383ba 0x16fc28f83990f36 0x239c01b886d0b7a) (w 0x21ac034859306f6 0xdcc4e2827b0002 0x1d202ec0331002 0x147c30b850d088a)))) (q (q (q (w 0x117403a40bb81ce 0x39c1fb8359088a 0x2bac374867e8233 0x100a095c075080e) (w 0x3c43a6815f0932 0x46428685230256 0x34421e80bb0b76 0x2d7c15c89ad016e)) (q (w 0x164c20c805d059a 0x21ac27580690b22 0x190c47389c50002 0x9ec41f837b06e6) (w 0x206c4348033055e 0x21bc436881d10ce 0x2b6a000c0371002 0x17615a83c9133a))) (q (q (w 0x16f416682ef0e9a 0x219c3cf80690b26 0xcc27585a51002 0x2ea40e8406990da) (w 0x2ee1bd89d1056a 0xebc03a83fb0cd1 0x130a08cc53f090a 0x14b41db8417097e)) (q (w 0x6042f5811910ca 0x3442b58c8b03fe 0x164c0cb841d018a 0x17042de87c508be) (w 0x1a413a80bb059a 0x147c29285230936 0x219c3cf881b10d2 0x1f9c01b886f103a)))))) (q (q (q (q (q (w 0x195443684eb0002 0x271441f862d054a 0x1a6400803306e6 0x2f1a05dc18b0c81) (w 0xf2415a82a1038a 0xbbc645874d03fe 0x2ec3e282cd05da 0x2e9428681970056)) (q (w 0xdec32a88e700d2 0xcc28382a509d6 0x21bc43688670f3e 0x43f380371002) (w 0x2eb452187708057 0xa8411f831301a2 0x200440e838503a2 0x21bc28c8afb0b6a))) (q (q (w 0xdf41758c8b059a 0x1f9c279802b10d6 0x342034c0370002 0x7540da88d3042a) (w 0x1f9c43782cd00d2 0x1a6015886b0002 0x43f3809103a9 0x1d2062c02b10d6)) (q (w 0x276422f8453092a 0xb243e2835901ce 0x21ac03480c50a3a 0xdc00087e70056) (w 0x29c4247400189e6 0x14741ac83790057 0x1d4019845f09e6 0xc2a340378002)))) (q (q (q (w 0x1acc20e40038732 0x9ec39240698802 0x1a43e2841d086a 0xcc20085930b42) (w 0x12641f1841280d3 0x123c53884010d3a 0x2c4407240c588be 0x314205824701cb)) (q (w 0x2684392827b0dfa 0xd6441f862d06de 0x42478a7106f2 0x31603a845f0066) (w 0x157408cc3a716f1 0x9d45d28a2101a6 0x1fcc3f789fd04fe 0x31462485910fe2))) (q (q (w 0xdec4e886b50802 0x42478a7117c6 0xdbc4d0866308be 0x1f72062c03300ea) (w 0x4ae40588090f36 0x1f141b786b5018a 0xc2a380d10316 0x1a42de851f0732)) (q (w 0xcc03a8001006e 0x3c40968150806f 0x29c422582cd04f6 0x34422f8033091e) (w 0x157413f811880d3 0x2e9451088af01a6 0x1fbc39289fd03be 0x4ac03487f10fe6))))) (q (q (q (q (w 0xdec4e886b50802 0x42478a7117c6 0xdbc4d0866308be 0x316068803300ea) (w 0x27f451085090059 0x1fc43c387ef0e4a 0xcc1bd89d100d2 0xb4085406981a2)) (q (w 0x149407982711326 0x20243ee88af0342 0x1a4405878b101a 0x198c5f180d1018a) (w 0xde4014836f1342 0x10042478a710896 0x1d422f80330002 0xe545a387fc805b))) (q (q (w 0x1a61bc83591012 0x2d7c285812d0ea9 0x248c1668c4901e2 0x112c1bc836f1342) (w 0xcc200848f14e2 0xf5a062c07508be 0xe543f18223123e 0x29c41bc83590fde)) (q (w 0x1a40628033091e 0x42478a71005a 0xb6019807508be 0x22c39782530569) (w 0x39c33a80131682 0xe544ad884a80d3 0x19d4064806909d6 0x39c165826d0b22)))) (q (q (q (w 0x1a601984010896 0x1bf403482a101a1 0x39c01682cb04da 0x29c44d0865f0896) (w 0x117c247836f107e 0xb3400080750802 0x13cc01b8a1d0a32 0x56c3bc402d8066)) (q (w 0x1eac404828d006f 0x1f42034c82b1106 0xf2425a80c587de 0x20fc32f852d110a) (w 0xfd4034872e81e7 0x1214000889910f2 0x197c0544069805a 0x15a45214119907e))) (q (q (w 0x3440a787e8827b 0x21ec401843d05da 0x1fa413d805c829f 0x4f40a78c290c82) (w 0x104c3a783570232 0x200c43e87a310ea 0x1694019882110ee 0x197c1b789a1059a)) (q (w 0x227a02ec83f0c5a 0x344150880d1272 0x12cc2e88559175a 0x744296823f061a) (w 0x2744034805d070a 0x122422f803306f6 0xb3423f8485091a 0x1fba02ec02d0b6e))))))) (q (q (q (q (q (q (w 0x20ac3aa889901e6 0x14b2034c7ab1106 0x3ca09ec8030c8e 0x1d7c3b287750ed2) (w 0x53e25c89010e72 0x1f120a8c6ef18d5 0x1c7c079418b8176 0x1c6c388872b0e2a)) (q (w 0x13ac5a740f387ea 0x56c079889f0fe6 0x26842968069029e 0x2d3c3f440f386de) (w 0xdbc4d080f30826 0x4f41fa837e81e7 0x164c079880d1006 0x1214246845f0002))) (q (q (w 0xcc02e818b005a 0x143c097851081e7 0xcc3cd81a1113e 0x21e2097c36f0d6a) (w 0x39460e406980d2 0x2e941f1824706b2 0x1fc43f987e901be 0x3440958069025e)) (q (w 0x3cc2de851f0006 0xdbc41f86b50c5a 0x1214246845f0002 0xcc02e818b005a) (w 0x4640ad811e8007 0x53a02ec87d169a 0x4296844302b6 0x292c164839700ba)))) (q (q (q (w 0x146428e8b6f143a 0xb424684850006 0x15e2001c4f308be 0x4dc367402d84f6) (w 0x14b425c87e680bb 0x482034c76508be 0x1a43f48485090e 0x37e3ee87650626)) (q (w 0x1932072c34b1939 0xddc2268a7700aa 0x1954189813706be 0x1f74247869b054a) (w 0x12640b587f70e36 0xa43ef87870fd6 0x123c538837906e2 0x1fa43f3805308be))) (q (q (w 0x1563b280df00d2 0xb7c08d8067028d 0xc4c09b85490792 0x1f7c3c387eb0fba) (w 0xa415286050caa 0x1d04075876506f2 0x123c538837100aa 0x37c029845f0fce)) (q (w 0x15603487e90e06 0x152033c02b06e1 0x1ef41c2406982ba 0x1642d4866d0622) (w 0x174202cc5950b2e 0x16043f940df8f06 0x3ce03487e907c6 0x98208cc71909c9))))) (q (q (q (q (w 0xc1208dc58303b6 0x239c1bd40cd819a 0xe6463f85d0823f 0x27cc2b28a43063e) (w 0x131c2e84121831e 0x132c06f84e8825f 0x37a0a3c31f0aca 0x96460f414f8aca)) (q (w 0x4aa0c5c18913ca 0x14c06889b915de 0x26841e582590a3e 0x2842c0857d0d6a) (w 0x1041e3818b06de 0x164c2cf84f3029e 0x159401982af0ba2 0x18ec068414f863e))) (q (q (w 0x209c418882d0ff6 0x16fc2668259059a 0x15b42e380a10b02 0x27c423d85a50322) (w 0x12cc02085650066 0x14b441040a1829e 0x14b434481828353 0x2bac249805306de)) (q (w 0x133c050845f0352 0xabc0a3814f0966 0x132c0d440a18322 0x4844f985d10966) (w 0xc7c2b2818f08be 0xe4c5ce41218142 0x18c4c581bb0802 0x5c00d881d1062)))) (q (q (q (w 0x51e15780110672 0x13320a7caf315d9 0x4840c884b3028e 0x51e2b284f3029e) (w 0x53e1958add13a5 0x51c2e885930561 0x53a0c1c565063e 0x61a0a7c45901ce)) (q (w 0x9ec0a780530802 0x10a40c188731022 0x51c2e885930b46 0xc7c2b2818f055e) (w 0x2272090c1210142 0xb94384881107da 0x8fc41f865f0c5a 0x48421f8bef01a2))) (q (q (w 0x28601980a1055e 0x20fc32f814b0151 0x134422f86250c7e 0x108c0888ad48243) (w 0x116c213840f0182 0x1744268812115ba 0x40c5f88bef0432 0x2842b2816102be)) (q (w 0x624157818f05ee 0x20443ff813c8183 0x15244de87808223 0x21ca090c83f0cbe) (w 0x119c21d814783f6 0x2a40888c110242 0xdcc32f864312d2 0x5841578053107e)))))) (q (q (q (q (q (w 0x30401980a10aca 0x10fc01680d08183 0x15c04f41118066 0x32ec11588cd047e) (w 0x20fc091830d0c5a 0x10fc06881ed0682 0x4c40ab8077006a 0x63c0af81030222)) (q (w 0x2842b281910312 0xcc1e1827b09e6 0xd606089cd055e 0x1dc202bc2450455) (w 0x6042f08c5d0266 0xaf40b781c70bca 0x1f40ab80e70cb6 0x198c5db80770096))) (q (q (w 0x190c34489a1126a 0xdbc14a815f0c5a 0x15e41a08131107e 0x342025c27b055e) (w 0x273401a804b16a2 0x7fc15780c10786 0xd601980a10aca 0x12e3b682390ff9)) (q (w 0x2fbc157823f0b55 0xc4c63e4035806a 0x1dec40581370a92 0xefc2c0407d90da) (w 0x3060fc8c56813f 0x202c09b83130979 0xcc050886d0ef6 0x32ec0d084768223)))) (q (q (q (w 0x964068802d03da 0x62c0508bef047e 0x159401984f3006a 0x31aa050c111055e) (w 0x17ac37786c304f2 0x44616782d10c22 0xdbc35a89a1013e 0x20143c588090d66)) (q (w 0xd42d2818b0142 0xabc2b6803309e6 0x145201ac56503fe 0x1984432409f8486) (w 0x1e0409b88728143 0xae462782b68243 0x2f941b889a88247 0xfec261413394e2))) (q (q (w 0x1fac3f7869d145e 0x1fcc27983a10fbe 0x117c1e383e307be 0x1a43f48055028a) (w 0x2bac0298493076e 0x2ac20a7c7ed0fc2 0x2d1415a8789059a 0x14dc279823f043e)) (q (w 0xa9432a8a5b13e2 0x446a87948307 0x1fb457580530306 0x1a240a787e30fc2) (w 0x1a43f4852d06de 0x1fb40a9418388be 0xfec210841c8317 0x50e1c78142831f))))) (q (q (q (q (w 0x53c3f181830315 0x1a43f4845f0a5a 0xdaa0a7c36f0d12 0x73c1c241838802) (w 0x141c1f18531039a 0x8cc047835c8317 0x2dbc4b883c10ca2 0x1f8c0c1805311ea)) (q (w 0x27f40d541a98a0e 0x1fdc3df84e105c2 0x1604553823f04be 0x62c3f9871b0ac6) (w 0x1b040d483e307ca 0x52433486230c32 0x13cc3ef87eb096a 0xedc1b786890a0e))) (q (q (w 0x117c03487e90a5a 0xc2a0c5c83f0c5a 0x3dc0f4827f0272 0x52433485fb0302) (w 0xde401483870fe2 0xb74245805300ce 0x1fac38c82e305c2 0x1fb43f087df0f0e)) (q (w 0xdbc34484b7096a 0x1f743fb8373124e 0x1a43f4852d029e 0x16207bc7e708be) (w 0x3dc270832d071e 0x12dc3ef87870fd6 0x14b40a787dd0fee 0x1f9c22f80690fd2)))) (q (q (q (w 0x12740ac805480b3 0x1a402c83510696 0x3940b2805481ef 0x1c5a072c05900d2) (w 0xfd41f887f30316 0x1fa43f680e50e36 0x39602c834b00d2 0x12d44d084a30439)) (q (w 0x14b41b7826907e2 0x1fc43ef87eb0e4a 0x4e432889de8273 0xebc3df84f313fa) (w 0x98c07941398b4a 0x158c06f831d0f12 0x1f841f187f30172 0x133c1a580690fd2))) (q (q (w 0x1e22079c05900aa 0x158c06f86dd063a 0x133c1a587e10172 0x62c39282688173) (w 0x1641cf87f113fa 0x27f408540df8f7e 0xf143f785590fe2 0x1fcc1f780df11ea)) (q (w 0x1b407987e30172 0x39422f81390e36 0x15426780f70fce 0x1a43f480590f7e) (w 0x2e653f87e280db 0x1a403687e916da 0x114c5a340df80aa 0xf9455587e302ae))))))))) (q (q (q (q (q (q (q (q (w 0x88c3f4815b0e36 0x37c14b806900da 0x56424e406d80aa 0xd2c034805500da) (w 0x1c4202ac05906a2 0x12e402e405987ca 0x1ce43a7874d0e86 0x1a64d0836e80bb)) (q (w 0x210a036c3111911 0x10b439440df96ba 0x3ce17184e481cb 0x27ec54d82a91175) (w 0x98207bc25d04b2 0xb5419441398156 0x5360a6848e829f 0x1e520b2c1610b5d))) (q (q (w 0xc4c097418b86b2 0x140c282834f061a 0x6a612981c0825f 0x6ae09781630e5a) (w 0x6ac446857f0381 0x1d4a097c807025e 0x119c15541ab82b2 0x45440c41bb85aa)) (q (w 0x246c0e7c095038f 0x4bc43b850109fe 0x4543b741d79842 0x22541ac8bfc822b) (w 0x211c61e8ae716fe 0xd5429683e308be 0xdbc35a812f10ee 0x211a0eecc21111a)))) (q (q (q (w 0x10041c984ab1596 0x25a425981dd0f3a 0x6440c9818d06e6 0x136404d809483bb) (w 0x21dc28084ff1236 0x6aa0f5cc21025e 0x1a240f587ed09aa 0x1e9c146877706de)) (q (w 0x21dc27a888d104a 0x100421b8807025e 0x84461080010066 0x3084446812f10ee) (w 0x265c0eb8c0a825f 0x4bc42c8329059a 0x19540ee85d1061a 0x6342818505054a))) (q (q (w 0x401981910326 0x13ba097cc211112 0xe9c2f08c5d080a 0x66c13485e50302) (w 0x12cc0118c2f09d6 0x65c2e889130a32 0xc3418783110c5a 0x7b40e0883f08ee)) (q (w 0x222409780d1048e 0x141427f80330002 0x1e9c281850109ea 0x6440c9818d104a) (w 0x4be4038c21111a 0x176a0c6c2a11019 0x115431441919422 0x31c08984108327))))) (q (q (q (q (w 0x31c01881168357 0xd4420640318356 0x51e0a38810822f 0x532018c1930061) (w 0x14c07383f70316 0xc408181170356 0x4bc1ab4031818e 0x40e097892e818f)) (q (w 0x28a208bc12f0915 0x4bc00c414d825e 0x62e0978aea8033 0x18e20c9c12f0925) (w 0x4bc0a941ab825e 0x75e097821282a7 0x2fea0eec12f07a5 0x4bc00741eb825e))) (q (q (w 0x7c609788ba801f 0x3da0fcc12f04ed 0x7b413440f7825e 0x4be19b833301a2) (w 0x23d42c083c1022d 0xc4651405f80be 0xf9438f4031954a 0xcd419b89ee822f)) (q (w 0x2bcc31241fb80d2 0x84e101861c8423 0x164210ac4850061 0x7ec3fc421780d2) (w 0xac22441fb8066 0xdea015c3350662 0x7e427442198cf2 0x1fe4097882e83f3)))) (q (q (q (w 0x45e0ad8116825f 0x194c50d803b16b1 0x44c0a0813f0cea 0x41210ec1fb0fbe) (w 0x204c04e87c3048a 0x1c7c3188077022e 0x1f7c089821d02b6 0x11a4224410583f6)) (q (w 0x564247874514e2 0x41440b83350662 0xcdc10b4105903e 0x9b408bc033066a) (w 0x1d140808471042f 0xac23384691076 0x1fe2015c1fb0fbe 0xb1c16681d10626))) (q (q (w 0xac40b8113042e 0x7ec3ef81050ed2 0x8641e6402b903e 0xa0418881d0820b) (w 0x16a430d86330c1a 0x144c45a81c9034e 0x10741b782930d6a 0x208c19b8331022e)) (q (w 0xcd400380050f1e 0xcc097822303f6 0xc82002c83b1056 0x1a4c04282fd02ce) (w 0x9b42e889511812 0x1a42c585910b26 0xdf40818cbd0252 0x140da84f315f6)))))) (q (q (q (q (q (w 0xcc19a8337065e 0x7ec3ef812f0056 0x40c00184e8800b 0xcbc2798afb117a) (w 0x7ec3ef81b50056 0x196a003c005025e 0xb2c2dd80e7090a 0x144c45a81970a3e)) (q (w 0x29c413685930d6a 0x123c08b841d06de 0xcdc19880071056 0x140158033066a) (w 0x1c02002c1fb0fbe 0x61c19580670b26 0xae0448156800f 0x166a034c0050189))) (q (q (w 0x21610682470486 0x4c006815b11f9 0x1a32044c109027e 0x1c62062c2a50caa) (w 0xa3c2f5410382d6 0x1ecc44580050276 0x203208bc87d0eb2 0xc3c40641298622)) (q (w 0x45e26f8129022e 0xe8c1e680a30569 0x20fc32f837b0cf2 0x5d45e187aa8253) (w 0x236c42d412f82de 0xc4246878482eb 0x7ee07181d08393 0x244a10bc22311d5)))) (q (q (q (w 0x86644f80918122 0x35e0ad815d01ad 0xe1210ec4eb113d 0x82a10fca1505a6) (w 0x592113c8cb0c0a 0x64207dc0fb12b6 0x19540af815901c6 0x21f207dc0fb054a)) (q (w 0x3ec09f890102c2 0xa9411381fa82cb 0x58443e80e30a5a 0x4fc406877d02ca) (w 0x222c3d980fb0262 0xb4c17d40fb800a 0x1524556844c82cb 0x1df40718191826e))) (q (q (w 0x145a113c2a50caa 0x55c50880d100ee 0x89c09f815b12b6 0x1522118c86f107e) (w 0x19543be823785a6 0x1d6411887f3054a 0x56c10f425d81f6 0x97409f895b01a2)) (q (w 0x3ec3ac82310fe6 0x34411f890e843f 0x56c3998165056a 0x8dc15d877d032e) (w 0x39c07d875905a6 0x20fc32182a50caa 0x59610f81090fe6 0x35e0b280d71099))))) (q (q (q (q (w 0x21bc06b8109044d 0xa9432a823682cb 0x35c3be80fb0eb2 0x35e40681650fe6) (w 0x179a07dc0051325 0x142614165800a 0x89e0028342843f 0x19b2118c0050cd1)) (q (w 0x143094237800a 0x98e00285e084bb 0xea2004c0050011 0x145bc4277800a) (w 0xa060028b6684f3 0x3172144c005097d 0x142604293800a 0xa36002828c8537))) (q (q (w 0xef2155c00506a5 0x1425d42ad800a 0x82e002820a8563 0x4ea159c00506c9) (w 0x140bb413b800a 0x16002814882ef 0xc20a4cc2d129d 0x9fc2bc42b99672)) (q (w 0x6260c481be84ff 0x70419482531269 0x2632162c83f0cbe 0x342165c56f0d3e) (w 0x91424042d99682 0x47e08f8ba485bf 0x2cca17bc0f714b5 0x9cc14e431d874a)))) (q (q (q (w 0xc3c16e859901aa 0x186c004825d0c1a 0x5643ac40d5834e 0x179413180e9034f) (w 0x222c40680e3061e 0x14418340e98f66 0x26840884051860a 0xe14275831111ce)) (q (w 0x1c240e0837b06de 0x9763d9888b113e 0x1c8a139c2630bc9 0x5e214ec08b013a) (w 0x6245a0430789ba 0x574341418983fa 0x41218fc78d06be 0xf94390410586c2))) (q (q (w 0x1e341af868302b6 0x5e43d0830703c6 0xc1c18f8820860f 0x6c0f181790f42) (w 0xa7e14f8b6882f3 0x18a141c28301a1 0x18e1a3843708fa 0x24643d80911005)) (q (w 0x1172183c70509c1 0x75a18fc45b166e 0x75e11d823d03b6 0x76e4b28a1f018d) (w 0x342190cc4301a1 0x97c068408f811e 0x116c228845c8653 0x6de0db8580865b))))))) (q (q (q (q (q (q (w 0x147c2bb8583113d 0x202a18ac23f062a 0xcbe41f864316be 0x212c0d08031112d) (w 0x5dc1f583db04aa 0x165c034832f038a 0x74410483150b4e 0x119c23782e510ba)) (q (w 0x195415788870f5e 0x117c2d282a50dee 0x8c01283fe82ef 0x9560e589ea8047) (w 0x28d212cc25901a1 0xf6c11843158622 0xcc6342835a865f 0xe1c0c186230009))) (q (q (w 0x123c2968a7106f2 0x60e0338496800b 0x32f20fac32303e9 0x8fc183433386fa) (w 0xcde1ca8910866b 0x1fda1a1c1d716d1 0xa6e3f787eb0536 0x8b2091cc6d0245)) (q (w 0x224a116c22f0bd2 0xa7c1a1422f8906 0xb8c2a44343836a 0x1c740b58742868f) (w 0xd261a4879482d7 0x13a41e0845f1379 0xd261a483d10f2a 0x117c233803100e9)))) (q (q (q (w 0x60425a8230869f 0x13e427d832686a7 0x57411c876486ab 0x5960b286208473) (w 0x48a199c33301a1 0xd5e188830f04a2 0xc4c162810303a1 0x342081c7650fe6)) (q (w 0x115466a42c594aa 0xd5e1ab814e86bb 0xa0a1b2c1e90609 0x1eca141c23f059a) (w 0x29a21b8c16f0452 0xdde5a9802f0196 0x4c4439832510a1 0x602192c02f014e))) (q (q (w 0x2e52197c317065e 0xbce00582f30162 0x268c0cb82cd0595 0x71c5a98a6919aa) (w 0xb5446c83568597 0x1eac3f7827b0e12 0xa9432a88991106 0x31aa1abc36f1246)) (q (w 0x17ac36b86f3124a 0xdbc4d0830f0622 0x7a41068552870f 0x7340e2811e83d3) (w 0x13ac0e88385070e 0x1de40b38754823f 0x42c0f98550839b 0x16045d285590a52))))) (q (q (q (q (w 0x202c402894f032e 0x7ce0ee828b0446 0xc8c4e1820f05b5 0x1b52106c2dd05c2) (w 0x2c0c237828b8462 0xb6e29683b1071a 0xe3635f820d0541 0x1a8204dc09b01a1)) (q (w 0x27ea113c4c5044e 0xe8452d82f7134e 0x126c60f42f793e2 0x296c59381f104be) (w 0x31a12fc53713e2 0x13cc48d438f8b3e 0x31640eb87c48733 0xe8664981b509e6))) (q (q (w 0x16143e381e506a5 0xb4412882b483cb 0xad617589e084a3 0xbda175c9f103d5) (w 0x14721a9c4f304be 0xbb42b543a586ba 0xea631a85ba85db 0x1e2212fc4f304bd)) (q (w 0x98417889e50aca 0x15405589fb01ee 0x7a408840ab8a6e 0x3de12e84eb023e) (w 0x1282130c1ed0ef5 0x29944b2842500be 0x1ff202fc0311332 0xef64048801002a)))) (q (q (q (w 0x2604180090bed 0x15542c985590ba1 0x12cc25284a7030e 0xc2a1dfc3730d8e) (w 0x17cc13a81df0952 0xa4c13f41df907e 0xe9c0ef818104f2 0x1c9408585570aba)) (q (w 0xdcc36387870fd6 0x9d63f781a30336 0x18ba13fc5af0ac1 0x148425b84b507de) (w 0x2104426885109d6 0xdbc35a8849108a 0xf06648813c8617 0x29cc22f80311185))) (q (q (w 0x16602c8748878b 0x1cda1e5c9f103e1 0x6b406843cd91ee 0x6ce0d980d0835b) (w 0x34204bc09701a1 0x88c132423b8476 0x8f611e80d084cb 0x3420dac1b501a1)) (q (w 0x8d4068408b8116 0x8ce11980d0846b 0x34204ec09d01a1 0x2324068425784ae) (w 0xf4e59f80d087a3 0x3421edc22316e5 0x88c5c64403968e 0x101e35b80d0880b)))))) (q (q (q (q (q (w 0x342206c43f01a1 0x2f7c068440f92b6 0x10565ff80d08823 0x342056c0ad01a1) (w 0x18f406844179302 0x108e5f480d08843 0x342212c91b01a1 0x31040684427981e)) (q (w 0x5260a480d08853 0x342216c2231509 0x88c0de4433887a 0x10e611189f8837b) (w 0x34221dc96301a1 0x309c06840ff81fe 0x10fe1118a6e887b 0x34201ec2230079))) (q (q (w 0x6bc06844418f26 0x110e4bd80d0835f 0x342224c2230c95 0x77406841ab8356) (w 0x1146111866683bb 0x15d2229c2230ca1 0x1dac06844558446 0x11ee35280d088af)) (q (w 0x34223ec5ed01a1 0x14bc068406b80d6 0x121e47080d08903 0x342244ca9901a1) (w 0x65406840c18182 0x122e32480d0832b 0x3421e7c3cf01a1 0x253c068449396ca)))) (q (q (q (w 0x2261118088892f 0x3420ebc1d701a1 0xa7c06841898312 0xa7614e80d08447) (w 0x3420e7c1cf01a1 0xbb4068429f8732 0xe661d080d085db 0x342165c2cb01a1)) (q (w 0xd0c06841f383e6 0x71e0e380d08687 0x5e2055c0ab01a1 0x1a068c011002e) (w 0xe3c2df40078802 0xc402941798a7a 0x274a1c7c45f08d2 0x22c3da43a182b2))) (q (q (w 0x12860ac8780893b 0x94c251c1630e39 0x16fc5828634894b 0x57c3a144a78b82) (w 0x1c740cb82bb01e2 0xe1411f82530476 0xa0211dc83f0c86 0xaf4161817101ea)) (q (w 0xbfc254c1a111f6 0x62c2fa80c68967 0x13410940c7958a 0x1e2c404812511f6) (w 0x12a43d58c888317 0xa540c5827b0622 0x91c35f82510542 0x190c31682a50caa))))) (q (q (q (q (w 0x62e1b789a1107e 0x84e27e84f70b19 0x80c0fb80b502c9 0xaec026802102e2) (w 0x49447d8b5f056e 0x66464440218342 0x9ec1888b5f061e 0xa1401088090f56)) (q (w 0x22c38e4021848e 0x1361c2823b04a6 0x2c82092c1610eb1 0xfdc28881870a3e) (w 0x39c22d845906b2 0x1ad441f8643057a 0x14c0b2c48d06de 0xb4c0b08742830f))) (q (q (w 0x7de029804d0333 0x23ec14a82d10965 0x190c31681c1070a 0x6742f5423b907e) (w 0xe6c1e48b5f0622 0xa9432a813b05a6 0x2684109883f0c86 0xe1209dc27b06de)) (q (w 0xa16394819d84a6 0xc3c0e2816f0245 0x7441c28b5f0622 0x2684109883f0c86) (w 0x7ea091c27b06de 0x5e42e041c582ba 0x56c39941798326 0xc9e123832683f7)))) (q (q (q (w 0x100416686370839 0xe6e40688010542 0x1b220ec1310899 0xa8435f8251059e) (w 0x36c17881f080db 0x64e1c0819313f6 0x6660cc84a50709 0x78c1eb8aa10215)) (q (w 0xabc1cb809d08ae 0x1acc404836f0d6a 0x622178c80d1016 0x103c01c85411546) (w 0x78c1eb83f90262 0xe6157809d08ae 0x2272226c6c510f5 0xc3c139435786ae))) (q (q (w 0x5bc0d280b7049a 0x2d7c608838503a2 0x9ec109883f0c86 0x1954128836f1342) (w 0xf8c18540b7854a 0x9340dd88b0849b 0xf7c0f48c4c8377 0x9744268a670b2e)) (q (w 0x9fc1d981bb114e 0x10641b986c70d6a 0xd5c275858d0b22 0x9ec1b789a1055e) (w 0x210c18e80b68377 0x16440dd895910fa 0xabc226835709d6 0xdcc363836f1342)))))))) (q (q (q (q (q (q (w 0x5643bd41bb84f6 0x4ec1468c00849b 0x227c425889710da 0x9ec109887b0f5e) (w 0x1db209dc36f1342 0x1e5c420828d069a 0xf8c1b789a10426 0x3dc44c427384f6)) (q (w 0xdcc36386b50f66 0xdbc4d0827b0426 0x2dc5a683a881ef 0xc7402983f70b26) (w 0x104c45785910b1a 0x9cc43c884310ca 0x6ec2d2813b01ee 0xdbc4d082af0072))) (q (q (w 0xbc413d83730d8e 0x66640681990277 0x6620ddc21d1131 0x12141d440398072) (w 0x1f40b488aa843b 0x195415789cd05ca 0xb3403e4273854a 0x1f624284a7186a)) (q (w 0x5407881610ead 0x21b4139807d00a6 0x29c4157884b112e 0xdbc4d0827b091e) (w 0xe2418e836880fb 0x2a242b780b7034a 0x1bbc63582d503c2 0x1ad42f286110c46)))) (q (q (q (w 0x94410983730d8e 0x13ac2c882a50caa 0xc3c13d836f1342 0x30c3cb40f18622) (w 0x12f2139c1710f3e 0xa9432a814f019a 0x33613d883f0be6 0x10dc45786ff0815)) (q (w 0xd5c13980cd01e2 0xdbc4d086b5055e 0x3c613d83730d8e 0xb3437d851f1241) (w 0xc741b080b70a1a 0x874029840b115e 0x16442c683f70b26 0x268435a82af09d6))) (q (q (w 0x9ec1b986c706de 0xb4c0b08754816f 0x1f407880b70246 0x1f609d81990072) (w 0xc7460881a501d1 0x299c16a814f122e 0x213407b81bb03d2 0x1f444c889f04ba)) (q (w 0x20fc32182a50caa 0xdcc363836f0d6a 0xe601c819904f6 0x3ec308827d02a1) (w 0x8b411482030046 0x148429285dd059e 0x202c406818d0342 0x201440486b30256))))) (q (q (q (q (w 0xa9432a82af0f16 0x268435a883f0c5a 0x61a011c03906de 0x1d5c0c581a1059a) (w 0xabc44f88970042 0x84c32182a50caa 0xe401189a104f6 0x169441f862d06de)) (q (w 0x227c46c8aa91146 0x8601c82a50caa 0x6841f6832316bd 0x203ec27b0682) (w 0x8a40c0819f0526 0x1f444c80b784a2 0xd041b8830f0622 0x84c01081ed005a))) (q (q (w 0xa9432a802304f6 0x268441f86430c5a 0xe5a010c03906de 0x14c38e878502c6) (w 0xf0c384804d04a6 0x8427982af1022 0x121c1cb4023901a 0xe7c1e840398042)) (q (w 0x56432384630956 0x1d0c20083971006 0x14c02682d30002 0x123c34d82af0072) (w 0x1b245404039901a 0x8c01084f315e2 0x203401c81f70072 0xc4c2504023855e)))) (q (q (q (w 0x48c16a80cd13a6 0x23c4a640398a0e 0x7244b88b4d0eb2 0x153c43d404d8062) (w 0x4c400283f914ee 0x39c2df840f08be 0x312457780070b26 0xabc1e3804d00a6)) (q (w 0x84c247869b09e6 0xb341b789a104f6 0x1e283812305a6 0x210c3a4828d16e9) (w 0x57c394404d8f2e 0x3a61f383e30e9e 0x268413d8213009a 0x13609182d306de))) (q (q (w 0x35c3ac84b111b9 0x48c16982cd009a 0x210a026c0070a0e 0x16bc3ac40f1800a) (w 0x16fc22f80f101d2 0x1340298aef0b26 0x84c1578001000e 0xb341b789a104f6)) (q (w 0xe4283812305a6 0x7e2003c0210046 0x27402983d718de 0x58c4ab404d842a) (w 0x14c577859318b6 0x1c000804d0856 0x48c16682d30072 0xdbc53889a10046)))))) (q (q (q (q (w 0x8428382af091e 0x8e0b88370800f 0x1f2406d851b0bd5 0x2004002845f0556) (w 0x2cd41e3845300a6 0xebc402878b0a0e 0xf0c3fd82cd02f2 0xa9432a880d11fe)) (q (w 0x1340b08802809b 0x23fc55482cf0e86 0x13cc157880d04a2 0x1c15286550042) (w 0x227c12382e4809b 0x139c0ac853281d3 0xa9432a824711fe 0x3c615780c50626))) (q (q (w 0x229c384815b1429 0x31418980f10efa 0x1b444f40f1855e 0x9ec10982a50caa) (w 0x18b4011836f1342 0x195405b406d907e 0xdbc4d08213054a 0x7b441f862d0046)) (q (w 0xd04188830f005a 0xe3c0d340b784f6 0x3de43783bf0a5a 0x3dc42682df03f5) (w 0xc4c05b887d0efa 0x7b40168341061a 0xabc07885a500da 0x9ec41f862d0a0e)))) (q (w 0x5a450a870881e3 0xc4c05b877d114e 0x195415780c501d2 0x5743be40e9854a) (w 0x1b41a080b70626 0x141c07880e90b4a 0x13413d80070042 0x78066))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,284757040333823350210204196942),(3,1966135),(4,23575307942155871548686342),(7,9187564034428946186434),(10,103367400792108542871592982),(12,98967590600851),(14,107212048482320),(17,166042362306595),(21,84672462856327),(22,4243233054552609906714),(23,9150620989089882620001),(24,127008090284239),(25,114),(26,16174653495),(27,126453568815132),(28,9150625455299738656814),(30,9187564043226314096687),(31,1035947225669755014),(32,136905372663886),(33,8560329705974331457736),(34,75263602088707657959678102),(37,113260167282744),(40,1414163272303001611),(41,14362787926),(42,119309226369078),(43,1360112928807854094),(44,927825095786504216),(45,15906488491),(46,8264843990134350864408),(47,614091105789585084339478462614),(48,8486204898674880069660),(49,123709488128120),(51,517963990832963606),(52,34155844189823362929139746),(53,8597115083538887196718),(56,923333041904107668),(58,1753174),(60,927825094242844729),(62,767614102499549753682281553967),(66,4021732510230953451554),(67,1035891140911906854),(68,927842139089559599),(69,9731956782),(71,113809185431598),(72,1008859096310734862),(74,9150666050926625734753),(75,9597673518),(77,113811735502894),(78,13892706350),(79,3991996744684384869592982791661288652735299618),(80,1008892084880891931),(82,113259362263098),(83,1035928528602734689),(84,1441275036530638904),(85,75264524642085771328012334),(86,7637744759774160945198),(88,1117025214175748296),(92,927841589333336118),(93,1121528264047124661),(96,932341891499909166),(97,109412029908202684592807978),(98,1117024661197520943),(99,75264487744112172398641346),(102,1116955933533495351),(103,100616455209095),(104,1597611),(105,517972787932512298),(106,312047499297970129331802322202770304161591971738107910),(107,16107331696),(108,136355616964813),(109,1121523315305160857),(110,91282754466637057448337422),(111,8265105228602035347534),(112,12282282119),(113,131951865233469),(114,8264825971336050040848),(119,8486475167988299972808),(121,66523607801873),(125,264949393471234821048244518918),(126,1013429227599626264),(127,873798943158386734),(129,74962256266672371602513974),(130,463918595677175822),(131,136903627563161),(133,517973337956999210),(134,123709487775768),(136,4126125166018348756271647798104106132606124066),(138,118211393020039),(139,594257162170635459568094126127),(140,1116992773346942993),(141,75264524646608067351724184),(143,60150000983179944356001973506534735906),(144,1116978477548396571),(146,131956495745048),(147,1008919578443644982),(148,3948013102775342137361),(149,108207347177501578609770543),(151,1612415116274950179),(153,8701708381787010991888500267868182),(156,9187523510828996673688),(158,123155772014650),(161,1612345298024849481),(163,12766263914870369878098),(164,96768567074862),(165,927827294809759832),(166,1121520016837673154),(169,1121522765616767180),(178,5050852361142391573011155040747558),(181,123698950635536),(185,203417369329699),(186,8486511197880870289497),(187,36574249271914378520100919),(189,9150458859502760444038),(190,103372307846721725492936726),(191,111234457600773039487164461),(192,14905419600110310195234),(193,103371644007129451894333462),(194,963870381386031127),(196,69519950012877618690441262),(198,131945288106031),(199,517967839459205205),(200,96720817753091287584038941),(201,9187564043224837619865),(202,9187487455639067426862),(206,7583760401),(212,7583793169),(213,810742502202130478),(214,100616656707630),(215,1121523315976249390),(217,100616522227758),(218,127005875298350),(219,16174678187),(220,8523269561548874596490),(221,1080990362124550243),(222,8486331036855224827951),(223,1035927981128999046),(224,491568),(226,131956495745080),(227,118209782013998),(230,1035951616198672408),(231,74962256289208513493475374),(232,491576),(233,100617193595030),(234,11142914411437013393498),(235,833264898251276334),(237,968390482211733654),(238,824257699667869742),(239,284758551158957378383563317290),(240,108203325485551235583762470),(242,74837745199822246566396238572188323958729173316681754),(245,98967590600871),(248,9187564043223227007144),(249,33070466706064826878218941153519927360562351423532),(250,6368961373795883984928796530057262),(252,127008694272207),(254,11544125578),(258,136347495137296),(259,13429720619805338624043),(261,47189622319132746696989962409880035354),(262,7464226349789387355821755966365730),(264,1117025214578606279),(265,203417369485362),(266,1121523315909517519),(267,8486326530504804843567),(268,8854941590977664901134),(269,9150670556178675261608),(271,30226576990133590396829724),(273,1040432131384459310),(275,30226687684108831536250908),(276,1360149213027319846),(278,1360219032015650830),(279,206724829847640),(280,1824012830304206920),(281,97317987409966),(282,94019452526638),(283,1837523629186318408),(284,1013409975676370998),(285,31133529595737050024640559),(286,93469629595694),(292,11142914363599129722894),(294,10268524572),(298,1360118426701742121),(299,97318390079534),(300,132503030833198),(301,11585073224685896048666),(303,136905372786833),(304,702593980617285660),(305,1751918947952836614),(306,797231703320035375),(307,1121520016770343085),(308,58830449360938),(309,1117024658647875633),(311,7870322672225898957079418149060642),(314,313090019836924404433357042998722777399335),(315,19109802627395240610011181250073182242),(316,255045873156951779398740230154),(320,411077715827796721407849408258558233034758),(321,1040432123062132782),(322,1008885488952279096),(323,12081062034),(324,15052993577442286829597),(325,1643868845209387080),(326,34155844189827211689476125),(327,3154452505),(328,702645112874147868),(329,14942272559708702466054),(331,819741454247182390),(332,824256598410469415),(333,614087779435304772844225495094),(334,78620316254224),(335,127558852468782),(336,7583760431),(338,413),(339,8855364976076176875535),(341,15052993577442018517068),(342,1747451637511389201),(344,14942313110800872046621),(345,2332742054721878788405404268511246),(346,1121514516997644435),(348,1040449725315334290),(351,1117015858930720855),(353,11437373171306787553299),(354,1040455772025577518),(357,59487618297960308521250482874301079598),(363,9187564032778806100141),(364,91268995694638),(365,60150021258161001077581892936666939436),(367,1360130521329647633),(373,9187564043223226974375),(374,136901479964718),(377,9150670554527863783559),(378,12765628834200420999194),(379,75264524642109967228846224),(380,1080990368231374945),(381,175925618925585),(384,193520556802136),(385,1693419987324829752),(387,1085464275340427320),(394,3367551376800415157656411500290138221190660130),(397,247606446115881701997610811420),(399,118210788769938),(400,132502560841774),(402,57494141424794001620451750688401924183),(403,1657386792527921199),(404,132503030603822),(405,30790016974870),(406,968387732626915470),(407,16617317549040808164815876629517844509),(408,1544867171460120601),(409,9150666051479267631150),(410,1085434036555808817),(411,43525572721187697325695055),(413,13893132430),(414,1013428677844017325),(416,481918149437308975),(417,1040432129304018990),(419,1441218405171699737),(420,8892344067256904261688),(423,1040445321497026649),(425,1121528813870301390),(426,202317723639856),(429,1855615545748684825),(430,968389931717550246),(431,50031738830877),(433,3959816221),(434,11585037196439035723821),(437,846849518089030855946956030024),(438,463919145969901590),(439,420),(441,416),(443,614087780653204251361238106209),(444,12618090910408166268998),(445,424),(446,127008761110697),(447,10536566800),(448,136905372786883),(449,85769021005883),(450,458800),(451,492748808054210104164257477494990757494818),(454,911160443089524823708710330402),(455,8523328107238746955801),(456,98967590600762),(457,481935743771099215),(458,4243215057748501389391),(459,131956429406266),(460,75264155639667901020430382),(461,616566683673103472690534498351),(462,465522895143708307142464802077541291606022),(464,136349978402871),(466,8523413693781260034214),(470,13691871370),(472,199018786078797),(477,1080987619452960822),(478,103371644007129451826987030),(480,9150593952648576901178),(481,136351656132665),(482,9150593980686123450457),(484,175925820301337),(485,1121528813870022824),(486,30511612167709800151641673470340260763679257591842),(487,86321730248750),(488,113813010653230),(489,8486322022506594091054),(492,886401642377635721902182555727),(493,8486326515111373619247),(508,517946396431958042),(510,175925820260381),(511,517972787932479526),(513,13893156910),(514,8486326515111373692975),(515,13893132334),(518,16174653486),(519,113809789468718),(520,932346290217500718),(521,1035951067315855456),(522,1085460978416599086),(523,1040432130646196270),(526,85216178167858),(527,113259362132026),(528,8486466158035366625326),(529,127007955804206),(530,1044962122311065646),(531,1040449723772100654),(532,7158165463547868659758),(534,8486331036855090610223),(535,11585257872820776878127),(536,123709890846858),(537,12416524334),(538,1035891693687857202),(540,8486452634043150286895),(541,84672462807086),(542,1085468126852767790),(543,1035925232282550319),(544,8264843991236346036270),(545,8597218666330316947502),(547,131951663783994),(548,8486470661088258187311),(549,1540279456911474710),(551,1540278906820018198),(552,747783488887439358040958427174),(554,131951059501103),(555,1035941725963894830),(565,1121528812863414441),(568,1121496924475826326),(569,69521130482871455388450832),(571,26391433527334),(573,8523413693231168675886),(574,1085458779393343534),(576,351604291002770912147912638490),(577,206716307021912),(579,127008023109678),(580,1040455772629164078),(581,932325396476641326),(583,428),(584,8855446079355061403737),(585,91269868142638),(586,48384350666774),(587,96768567328814),(589,136904768413877),(590,1080987069696827438),(593,15099969552),(598,94907429023652301324623898),(599,32989308600346),(600,136903359135890),(612,3579078226249758760989),(619,824243403734728790),(621,136354542321692),(624,66527433523256),(626,3758481425),(630,194620672491619),(632,109411771653779054783848495),(633,227),(651,15975704609030874193934),(662,6510313560),(666,13282196226605859799080),(668,136904701403248),(674,9150593952648576835612),(676,175925820325917),(677,11807033199946923212847),(687,1585333595798208599),(691,13087727702),(697,8486479672687170011270),(700,481917599077490714),(708,126458401448087),(727,131956429406361),(742,134706081046744),(748,175929980952593),(751,113811266027566),(753,113809789468807),(754,14315123789751604543522),(757,15089887040847405711394),(760,100617461899411),(761,3547451),(764,3318031),(765,3186967),(767,1008892636314730553),(768,614090803521155593099473961007),(771,1116976276981891161),(772,3514653),(773,1612345298024603689),(779,8855486620552029077654),(785,3187015),(790,3547439),(792,118209782169742),(801,3547447),(802,3350841),(815,3547457),(817,24832032869),(821,1035908187906162790),(826,100616455241874),(827,1008885487811043375),(828,3481935),(829,1044962122311327951),(832,136349642866745),(834,3383639),(842,1121520016703504534),(843,12618036865563303231567),(844,8855473096552094556231),(845,3514715),(851,3514721),(857,126451555524666),(858,3449191),(861,103367400738063147178860569),(863,7583793199),(867,3416427),(870,927827290380279867),(879,927784408151613483),(881,1072111691360620170398830813226),(882,32438747373585),(883,1855615545748676633),(890,15503646855),(897,123707272380432),(900,8120623152),(908,136351656902713),(914,1035927977571672118),(926,684627416971264024),(962,9150666051479267893455),(966,80273610948666),(970,13893206214),(972,927821796849270862),(976,80273610948698),(978,1008886590141939808),(982,873799495061913738),(986,131956429406352),(988,131951059468335),(992,136354542829625),(994,101167352152230),(998,968374534997622918),(1049,62126366629905),(1050,13893034119),(1055,432),(1071,856689267750810177992959418397),(1073,1116979029653635192),(1090,53330005327897),(1110,1639370194860736556),(1113,1117024664017289336),(1115,196819561537571),(1118,1121528813870399654),(1119,13892935819),(1120,9150621011627119288416),(1122,126454307012669),(1125,53330273763357),(1127,14564319433),(1139,3481959),(1140,103371643597287042329468950),(1143,103371644007116257754800150),(1145,113259362205793),(1147,454635022720153215127120197213664087130129),(1148,13892804747),(1149,11142297321521979711530),(1153,792726998207307791),(1154,113808983547975),(1155,1080949679992578107),(1156,13892698183),(1161,11142315338119512449038),(1163,1396182408629731366),(1174,1121523862846480534),(1185,968387731620216971),(1193,9150593984536427307062),(1200,7158160941804285935750),(1207,9187564039927108223160),(1208,127008023109774),(1210,16174915760),(1214,1035945575462789254),(1218,1035891143059628115),(1223,7932924192900087103622),(1226,972895731307700371),(1229,3481969),(1232,3449203),(1233,116010826260627),(1237,1695939),(1239,16174129201),(1243,11585073225236054728730),(1245,9187577558973266985127),(1246,1085497260689260600),(1248,78620316352528),(1249,13577348635934797389872),(1251,927827290380263451),(1252,11142315338119445266446),(1256,3481963),(1262,13893189767),(1272,136905372786861),(1277,1121528813870317752),(1278,100059182391339),(1282,136905372786737),(1285,12765628834750780792858),(1286,819717261098401820),(1287,1080977172481187894),(1290,131951059410991),(1296,13355929156955920621615),(1306,411078048925822023393198867443441444667426),(1316,1117015863091470423),(1323,7505387856700126030729720984199195),(1325,136905372786864),(1327,13873392827809613414425),(1330,1040449725517127830),(1332,8486470661086043586694),(1333,1085494518957400233),(1336,3514711),(1337,1117015867252736089),(1339,12765664862997775466522),(1343,819741450354417718),(1344,136904298954967),(1345,118761685926071),(1347,10470252679),(1348,13208413754460270772294),(1353,1121523315976364201),(1357,1121530463808970968),(1359,79172421369935),(1366,100615380738099),(1376,1121528812729393328),(1377,9187491977385200967874),(1378,136903627759817),(1384,1035945575932559499),(1392,819734300642910255),(1404,13318999609771288756258),(1407,101167351947411),(1409,200118633340972),(1421,1121520016703463627),(1422,112443752355270242096283730),(1434,131955220553786),(1449,8486470663288824971398),(1455,11437499272096421175334),(1457,13892763787),(1481,8597218683924583137414),(1484,8560298174177856389209),(1487,1008925627905581208),(1490,13208386729564038815782),(1498,1035907085978312783),(1501,8486466158035635093638),(1503,9150666051479267508390),(1504,1117005966950203505),(1509,1121530463808970936),(1511,13893181575),(1520,100615649910926),(1544,11437499272096421175318),(1548,109411734719758510718410799),(1549,927840490828922958),(1577,411078048925814595148352666896638757109794),(1583,136905372786893),(1595,136347495292971),(1601,131948911910955),(1605,98967590600794),(1608,1116976276981882938),(1609,136903694672053),(1615,74962293182696660443398294),(1623,963853889651286074),(1625,9150512881256066572303),(1628,963853891262038105),(1629,1035913683047768091),(1636,91279507839653695482691598),(1637,5608467799828595679289),(1642,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8604e8493081d 0x17642f583eb046d 0x245c0af82710e3a 0x65c648846f08ea) (w 0x8fc1048497060e 0x1c240e886550c86 0x1c01a82a5107e 0xf0c40888050f16)) (q (w 0x282a026c803055e 0x200409a83e10562 0x1240fe85df0ffa 0x5843a180ed04c6) (w 0x93c18d85e50302 0x9f413881630e3a 0x125c0cb82b70576 0x190c34d823f0412))) (q (q (w 0x20fc247870903a2 0x20143c58007006a 0xabc1e188111016 0x119c07c4049809a) (w 0x8fc2f283070bf6 0x9c06687090622 0xcac41f8643122e 0x125a013c00704f6)) (q (w 0x1c24026c197047e 0x44408f406d922e 0x228c3dd889d09d6 0x15b4066831100da) (w 0x1ad441f8643006a 0x268410983730d8e 0x1c024827b06de 0xe601980490072)))) (q (q (q (w 0xfe4149815b0e4d 0x5bc0cf82250302 0xc3c13d8b5f0426 0x20fc32184e506fe) (w 0x90c120836f1342 0xb540e880390e12 0x3ec16d810a8093 0x17ac29380290512)) (q (w 0x4ac04380b504e2 0x201440586b30ece 0x2d7c15d89170f16 0x15b415788c50342) (w 0x190c16a81d1000e 0x1b1c1b786b5107e 0x1c24121824106e6 0x201419787668053))) (q (q (w 0x2cc013406d8f16 0x304401687750ebe 0x12c0368313061e 0x11e42378475069e) (w 0x2a4014830702ee 0x195416a81d10092 0x1c41f8643054a 0x1c241218241047e)) (q (w 0x812013c0330072 0x9c01c83a109ca 0x3340194029828a 0x204401487810626) (w 0x5a43934027804e 0x6041fc82930ee2 0x84c0b7819f044a 0x20fc321827b16be))))) (q (q (q (q (w 0xc3c019836f1342 0x90412184a30a92 0x1c2427281d10caa 0xb540138039054a) (w 0x33418984da8053 0xcc0148811004e 0xa6138831a804f 0x65c0df82b70386)) (q (w 0x8fc10484970292 0xd415781d1070a 0x190c00388050f16 0xb4c019802d907e) (w 0xe60a281590e86 0x5643a18a051109 0x1c40180270072 0xe2c57c85348073))) (q (q (w 0x6fc0438ba50386 0x8fc24b8149032e 0x7441c28319062e 0x1e2c2d280350ada) (w 0x1ad4404880b100a 0x1c013803306de 0x92c38e4049855e 0x1d0c18c815f0382)) (q (w 0x1acc02482d30222 0xdbc35a89a10066 0x9c2d2856d1012 0x1d9c00388050f16) (w 0x168454d406d8072 0x4f40d7845f0722 0xd401c806d09e6 0xa201cc027000e)))) (q (q (q (w 0xe1415b82090486 0xa641f864303a2 0x1b60f3824111f5 0xe140148317013d) (w 0x15b4359811103a2 0x20143c585a5000e 0xdbc4d086b50342 0x9c41f862d00da)) (q (w 0xcc014c80b1012 0xf6279803c80db 0x1c157803900da 0xd940884039804e) (w 0x2d7c026838480db 0x1c41f8643006a 0x1d5c465824c809b 0x20fc2f9887b03ea))) (q (q (w 0xdbc4d0827b0426 0xe1c036408785a6 0x1ad441f85f309d6 0x9ec10983730d8e) (w 0x1b6168836f1342 0x5644628cbb136d 0x16942b6806d0eaa 0x1c013883f0be6)) (q (w 0x612036c04d05a6 0x1cec1ff82bd02ca 0x1b40b781730f56 0x13416682d3010e) (w 0x20fc32182af04f6 0x9c01c836f1342 0xb345e540878066 0x7c40cb85a116be)))))) (q (q (q (q (q (w 0xd427981af0a32 0x190c04380330a6e 0x9c0038039107e 0x68401b872e810f) (w 0x19545af84e50a92 0x21c41f8643054a 0xc8c02840378072 0x3d4161823b04c6)) (q (w 0x1d5c137816500a6 0x68403e82bd0f5e 0x17cc321862d055e 0x268413d8213107e) (w 0x14616982cd06de 0x1d541a081591189 0xdc1698051112e 0x21c013803904f6))) (q (q (w 0xabc043803d0066 0xb201bc027000e 0x1d9a014c0290092 0x92c0b381c10632) (w 0xb4c088816b0e86 0x201435988090052 0x1694003856d0f16 0xdbc4d086b5006e)) (q (w 0xb60268029804e 0x74439781691189 0x2d7c01682fb0342 0x190c1528655006e) (w 0x25ba016c029107e 0x59c1c14039890a 0x17cc0fa87570382 0x268413d8213107e)))) (q (q (q (w 0xaf2024c2d306de 0x5cc3d583ff088a 0x14c024806d02de 0xdc00382af0072) (w 0xdbc4d0883f0c86 0xa413d802d059a 0x1b44184039804e 0xe601480390f22)) (q (w 0x225c0e683130681 0xb4169803900a2 0xdc013802904f6 0x64c09c40298066) (w 0x14e429b8c5f029a 0x15b415780370052 0x1e0138007006a 0x100a013c25905ad))) (q (q (w 0x6cc16c402986b2 0x103c04e813f0916 0x1484014850c805b 0x1fcc3fb87ef0e4a) (w 0xd61b786b5000e 0x104c46089090a19 0x26c04a887d10f2 0xdbc35a809d006a)) (q (w 0xb61e7802c806b 0x1f9a01ac0350065 0x14c4a98037800a 0xccc3c287eb0fd2) (w 0x141c1e3800709e6 0xb6201ac033006a 0x6d420b8039917e 0x1360c483d28093))))) (q (q (q (q (w 0x1e1c000828d1419 0x1f743f487f30fd6 0x295c53b4051800e 0xdbc4d0848f0d36) (w 0x14e20083730d8e 0x5b412b806f0159 0x41c562802d008e 0x101c41a8113018e)) (q (w 0xbb404e80bb0356 0xb045cc8066805b 0x8f45c980e70202 0xf5447c8065081e) (w 0x401680750842 0xd4028809d106a 0x3040ee402d8066 0xe3c0ac8740806b))) (q (q (w 0xf1c14680050eca 0x1f9c3f587870a0e 0x1c3ee87f30fd2 0x124016848700ea) (w 0xb6019802d013a 0x6d404e80390479 0x1c74340819c8073 0x15c42864047901a)) (q (w 0xf5c1cf83590aa2 0x94c38d83d1011e 0xdcc1b186b50d8e 0x1d943f784eb06de) (w 0x1fcc3f8803302ba 0x12601680070fba 0x5341d682670069 0xd2c58d897c806b)))) (q (q (q (w 0x6ac1eb83d5006a 0xcec04d802d0176 0x1214561403585da 0x702031c5a500c6) (w 0x184189834704d6 0xcb4023819706b2 0x44c0b1810d0042 0xd441f865f02ba)) (q (w 0xb40b08049013a 0x39c014817c80cb 0x1d421088f9081e 0x26c016816100ca) (w 0x27401a848f14e2 0x8e2014c0330092 0xd600387dd0f82 0x1ac2e04049805a))) (q (q (w 0x8e40e082cd047e 0x5743b2831300aa 0x1c04e87dd005a 0xcca016c0330092) (w 0xe4016404989e6 0x22fc02640298052 0x27401482f308ae 0xa41e380550082)) (q (w 0x102016c033000e 0xcc4227404d80aa 0x100c207835901ce 0x1d940ac82970e82) (w 0x254c3f384010992 0x15401880750fd2 0x1f7402684890fee 0xb400383c70052))))))) (q (q (q (q (q (q (w 0x1c02a81f909e6 0x842016c033005a 0xf5c1cf85510ab2 0x26c2b9404d87aa) (w 0xeac15a898e80cb 0x9c1ea85890356 0x194007847f07ae 0x250a007c09b0052)) (q (w 0x10540b64065813a 0x122c0fe82e9027e 0x6b40f580650822 0xa408986310042) (w 0x21ea010c09b013a 0x200c209886500a6 0x2eec1cf88f9005e 0x8404d807507aa))) (q (q (w 0x86014840d013a 0x16242be85c909d1 0xeb421e8b630436 0x841ea840301b2) (w 0x8604e802d0052 0x84176800f0081 0xa41e3809d080e 0xb401c8033005a)) (q (w 0xac0ad8a86801f 0x3241ed4021821e 0xa60898631042e 0xa6a015c0af04f1) (w 0x20c237804f01a6 0x1fa41f783f5046e 0x584489855b0bf2 0x18b419385eb0302)))) (q (q (q (w 0xc3c18887190db6 0x20fc29081a30336 0x91c1508477054a 0x1fdc3f787f1018a) (w 0x1e1c3f587f313fa 0x3c1e380070fba 0x7b448280d2805b 0x21e4209887b1512)) (q (w 0x1ad4401887d1102 0x225a01cc00f06de 0x1b6c443889f071a 0x20fc3168023054a) (w 0x1ee41b18290809f 0x5840b18047142a 0x25401c806582ba 0x136a033c00f005a))) (q (q (w 0x2044453824706c6 0x254007803900ce 0xac3c64067805a 0x244c0f788051012) (w 0x115402782950406 0x28541158c770f72 0x1dc04680930492 0x3c41f862d00ce)) (q (w 0x63422386808057 0xa8414c822880cf 0x50c1458b0280d7 0x22640dd810b031e) (w 0x15e4188826d00d6 0xedc03381ed0612 0xe4233855f045e 0x13c032811500ea))))) (q (q (q (q (w 0xa9437b848f0d4e 0x1ad441f85f30c5a 0x4c404c800f06de 0xac016810f0bc6) (w 0x15e4136806a8073 0x20444538c771146 0x43c2f181310072 0x3c41f862d0056)) (q (w 0x23406e402b805a 0x40428b402d80ee 0xae01580328073 0x56c0ac81190e35) (w 0x82c180404f800e 0x232c2a484b9026e 0x123c35386090626 0x1d02032c2a50caa))) (q (q (w 0xc4c1a3854b02be 0x1fdc3ee804f0eca 0x3c1528655000e 0x19e0328780809f) (w 0x224c3dd887310c6 0x145a017c0a7005e 0x1acc019406b848a 0x136015880b009a)) (q (w 0x1394036c1610d01 0x29c401804d1382 0xdcc36383c71022 0xca026c04f001e) (w 0x7b41ea839f01a6 0x2d8a037c87b10f2 0x13a4218817d01ce 0xd640148075007e)))) (q (q (q (w 0xf541eb803302c2 0xbc2478a7100de 0x1be007804f009a 0x1c4a03ec6770121) (w 0x1954171834709ca 0x15c39b4083854a 0x584664405798ee 0x1f402b815d0106)) (q (w 0xbc0378077011a 0x13c41f862d009a 0xeb44ee404d801e 0x2c0158bcf0162) (w 0xee4103402b809a 0x13b42c685a9064e 0x17ac17f86af0dae 0x1b6c31689a118a6))) (q (q (w 0xdbc187831105c2 0x1afc15082a5107e 0xc3c18a404d848e 0x20fc35f82a10c5a) (w 0x1a141b5406f848e 0xdc03a40838c46 0x141c1e380550062 0x1fdc015834f0fd6)) (q (w 0x1c3f48033000e 0x75411780048063 0xa9403a862d0dee 0xf1c3c28bbf107e) (w 0xc4279837d0a0e 0x26f201bc02b069e 0x17c2bd89a3059a 0x44c33d845d0572)))))) (q (q (q (q (q (w 0x20c1ad405f86ea 0x1cc43ab82ad07e2 0x12d43bd815b02b2 0x1d413b84010972) (w 0x13cc28383c700be 0xac0188037069e 0x20e43687af110e 0x26f411f82dd1469)) (q (w 0x322c0ff85650b02 0x4045b187a10be2 0x20043cf874d03da 0x17c52f8075000a) (w 0x1bd428383c7000e 0x197c01b84f306fa 0x1bdc117883f0c5a 0xc40078083054a))) (q (q (w 0x1d201bc02b069e 0x15c00280770c62 0x218c0ac815b078a 0x19441f87810c5a) (w 0x204444987bb10e6 0x141c00783c7006e 0xc6018802b0dea 0x1d3c17183350709)) (q (w 0xd7c3b98159078a 0x7b4037887d10ca 0x220443a87a310f6 0x3c00380311006) (w 0x1ba018c02b0a0e 0x1e8c43d887d03da 0xca01bc00710ea 0x1b415040318062)))) (q (q (q (w 0x1bc092405f901a 0x58465c846d03da 0x1dc1eb835906f2 0x10040b9805f045a) (w 0x18b44d081d50cc6 0xdbc03a819714e2 0x1e145df848f107e 0xc4283800f000e)) (q (w 0x13c01584f306fa 0x3f41718348809f 0xde43a6405f86ea 0x123c1528a710dce) (w 0x127c1a8879506b2 0x117c467805f00ea 0xc4027816103f2 0x21ca015c0330056))) (q (q (w 0x31dc0ae878106be 0xc4007802b1022 0x1d9418986be8057 0x2f4004403182ba) (w 0x942c5858d07ea 0x8b4289859303de 0x1f140cb89bb0452 0x20fc31683c70176)) (q (w 0xac1b789a10d6a 0xb3440586b3001e 0x20344048803031a 0x3c003878b0fba) (w 0x11dc13a87e68013 0x1fcc4fe87f1048e 0x1d2012c00f000e 0xbfc03b84350052))))) (q (q (q (q (w 0x26ec114822d0b26 0x1afc16687c5032e 0x9405d88350542 0xac007883f0c5a) (w 0xe1c04286e2809f 0x182c1da81df059a 0x6ec0858269023e 0x22644378c83113e)) (q (w 0x1b1c011804f1116 0xdbc1b9862d0d6a 0x9400785a5107e 0x26019802b0012) (w 0xb3403b8aff17c1 0x1ba02fc2a10a2e 0x1e1c3f587f313fa 0x2428380070fba))) (q (q (w 0x44c532406d801e 0x9542a688ac8107 0xb9c193858b02fe 0x147c2c986c10daa) (w 0x17042df82310c8a 0x119423084690556 0x1d4200800508be 0xb3414a84b10106)) (q (w 0xa8435f83e906aa 0x3c1e38007048e 0xa9436d85070b4a 0xdbc4d0883f0c5a) (w 0x124400240838056 0x1df44b8815900ea 0x320c44f835f005a 0xf1c041888b101a)))) (q (q (q (w 0x1b400080330a0e 0x3c41f862d0012 0x1401b8802800b 0x160048507001e) (w 0x91c084805f107d 0x35c036800f0013 0x1540194005800a 0x1c01583c70082)) (q (w 0x74c132402d800a 0x3244ba816d00e2 0x10e40ed808d017e 0x11fc01483db042e) (w 0x20d40078113020e 0xa601583c70082 0x10fc5cf82ef0f59 0x26ac560815315a2))) (q (q (w 0x233c41a800f0052 0xac01683c70082 0x126c1754029800a 0xa429b88bd1526) (w 0xac016800509e6 0x1c01287dc800b 0x44c1cd8074804b 0x1f140de83db03b2)) (q (w 0x63435982cd0012 0x9441a800f101a 0xd7c3be40298056 0x13c4378c8302ba) (w 0x2ec0148005001e 0x1fca012c02b004a 0x3c00387dd0062 0x940194029800a)))))))) (q (q (q (q (q (q (q (w 0x7040b18ae0804b 0x1c3ee87650626 0xb6002815d001e 0x1dc0aa823f0a2d) (w 0x18c01f83d71582 0x20d4007883f0082 0x94015802d078e 0x242435d4025800a)) (q (w 0x43c687430126 0x2034150800902c2 0x123c5388029106a 0x9410a8075001e) (w 0x1ba000c02b000a 0x1154483831304c2 0x141c003815d02c6 0x441f862d0046))) (q (q (w 0x3c1b789a10cc6 0xac0028025042a 0x58c13240018066 0x3c279803d1526) (w 0x940028a5b13e2 0x2a0a000c0010056 0x73a002c1b5074a 0x6cc06740098092)) (q (w 0x11ec04a800d801a 0x144004800109e6 0x40038a0e8013 0x32c24e8630801f) (w 0x71c0008b5314d2 0x1162012c00f0226 0x109c21283a50b72 0x3c0898025036a)))) (q (q (q (w 0x602012c4f30012 0x1a411883850c16 0x1d2429683c9031e 0x306c0ff815f01be) (w 0x1ed41f783e90176 0x1e5c422884909d6 0x11ec17687fd1096 0xa9432a84f3001e)) (q (w 0x9403a836f0d6a 0x261f180090002 0x44c33a81b514d1 0xdb2012c001038e) (w 0x19d407381010922 0x1a6444f83ff032e 0x1d4000884d1132 0x3c00480d7004a))) (q (q (w 0xae279847a8053 0x2406b80250052 0x21e2004c001001e 0x1c3f480010596) (w 0xb3404582848053 0x1ad401484270686 0x940ca888106de 0xa600387e90226)) (q (w 0x29243a782e30605 0xf9c460872902be 0x1c3f480491102 0x1d415286f71086) (w 0x24000887d0052 0xc600a8864805b 0xffc0cb867501ce 0x4421887906c2))))) (q (q (q (q (w 0x1c3f4848f14e2 0xb40ca802b10f6 0x1fa443e802900ea 0x2600080070012) (w 0x22cc17c81e10419 0xd541b786b50d7e 0x8c12382a50db6 0xb240cb883f0c5a)) (q (w 0xa608982a1059a 0x5041cb83e30d99 0x18c457f80290372 0x20fc166851700ee) (w 0x44c00082a10d7e 0x91c00784370ace 0x50436640298012 0x2ec0dc8b3507c6))) (q (q (w 0xb1c31880c9050e 0x1afc28b82cd00ee 0x2441f82470542 0x10dc2b381130002) (w 0x1ff2014c029001e 0x1802015c0010dbe 0xf8c00080090b5e 0x1bc0f6804c805b)) (q (w 0x1ff44288797108a 0x141c1f18001000e 0x4ca016c009005a 0x39c080815b1732) (w 0x6f43e282c703b2 0x1b3405d8089050e 0xb34000848f0ffa 0x1d400486bf0542)))) (q (q (q (w 0x141c0158a34807b 0xf8c3fe803d0622 0x18b414a83550046 0x20fc15086bf0db6) (w 0xa4123802d054a 0x3c0008009000e 0x56408b8454801f 0x21bc032877d02b6)) (q (w 0x1ecc445880d109a 0x3e0008009001e 0xc4c3b985ff0541 0x56c22840238d7e) (w 0x21f405d87c5032e 0x1c3f480011086 0xa428380368053 0xc4c3b980231102))) (q (q (w 0xa8435f862d059a 0x3c401887d107e 0xeea004c0330012 0x3e0008009000e) (w 0xe142a482530e25 0x5741668161008e 0x2d4c0b18a691346 0x3c00481c70226)) (q (w 0x8e000883f0cbe 0x352014c0010149 0x83c1f983a706ce 0x7040298a890762) (w 0x176427581e11386 0x1c8c425884104a6 0x266c1b98001000e 0x22dc41f865f13a2)))))) (q (q (q (q (q (w 0xb61bd88e70a42 0x239c01683d9153d 0x58c0008bc106f6 0x23140ac8754805b) (w 0x94c1c281c105c6 0xa4016889d0e5e 0x8c03a866302c6 0x8e004836f1342)) (q (w 0x492016c0d70ce9 0x9403a839508da 0x213444c88a710de 0x24007802301ae) (w 0x23140e040238002 0x58c397815d04a6 0x7041298702806f 0x1f740ae87650626))) (q (q (w 0x58c004403d800e 0x1cc2e78220807f 0xd2c54085cd046a 0x3bc2dd833d0c62) (w 0x1a5430b8cd50196 0x57415a8019132a 0x121401281130026 0x6a2020c2ed0002)) (q (w 0x11e00087230d9a 0x1c9c38983130321 0xa9432a83e7009b 0x1c9a027c029008e) (w 0x39c00a87711066 0xa40ae8047009e 0xf401f804100ea 0x24011848f14e2)))) (q (q (q (w 0x71201bc009006e 0x125422f85c1059a 0x65c28f802d01ce 0x227c0dd83ff0a1a) (w 0xdec03a88e70d32 0x1fcc06b8899004a 0x240038023006e 0x57408140238002)) (q (w 0xb600480070fba 0xca01bc15d0011 0x57407140238046 0x29a401d8674807b) (w 0x40898449063e 0x1c4c1f380468077 0x1afc0148313006e 0xf40118029807e))) (q (q (w 0x8c004803f08aa 0xb601680490047 0xc27980050731 0xb401181b50002) (w 0xa9c10c4003801e 0x58c4068001142a 0x140148002800b 0x702001c0090006)) (q (w 0x1618981d10506 0x26194805b0b01 0x14dc003829f0155 0x11ac1e5400f8006) (w 0x14dc24d8c5f029a 0xca40db80028047 0x49a014c0030642 0xdda016c001000e))))) (q (q (q (q (w 0x51a01bc001038e 0x1eec428889d079a 0x23cc2338465057e 0x52c01b80750cc6) (w 0x123c34d837b0cf2 0xde000836f1342 0x2a405083130959 0x56401b88030ee6)) (q (w 0xa9432a802d0202 0x8f201bc83f0be6 0x2c0d9809703fa 0x4017841e8017) (w 0xe144d78550805f 0x219443d82e30746 0x210c44084130e9e 0x103401b800b005e))) (q (q (w 0x2744014802d0006 0x1f9a014c00106f6 0x27443f889fd0186 0x1c3f187ef06f6) (w 0xd1c3ab402f8002 0x107a01bc80b0ef6 0x1b943bd403d8002 0x1b943b6403f8e62)) (q (w 0x2ab418240418e46 0xb7c38983130a92 0x195401f81ed0082 0x20fc2f9862d054a) (w 0x32cc02b40478002 0xc9445140498002 0x1a6c01d8075014e 0xbc0108001091e)))) (q (q (q (w 0x104c60c887a8043 0x2744401884310ca 0x1c8a027c00106f6 0x2ed2028c74901e6) (w 0x5640284053866e 0x124233814b00a6 0x20fc316804f0042 0xa4017803b00ea)) (q (w 0x4b417e40218002 0x12e409b84808053 0x1d043b284790626 0x1f743f487f70fce) (w 0x57c0ad847d036a 0xbe00180070116 0xd7422c82230051 0x147423d8113084e))) (q (q (w 0xb40da84f314d6 0xc0108001005e 0x272412287308053 0x19d403b81970a2e) (w 0xb631681130c62 0x1f9c0328a7f0ec9 0x1e1c3f587e90fc6 0xbe00080070fba)) (q (w 0x12ba027c15f0781 0x401589c70d9a 0x1cec3a880648057 0x15e23c86070a8a) (w 0x1cec3a680650e71 0x57c02b848306b6 0x13c15286f70006 0x19c439405b82b6))))))) (q (q (q (q (q (q (w 0x16c02fc8930f76 0x21ea027c15b009e 0x21943b9835f03da 0xa40ad804f1006) (w 0xf941ad8710809f 0x124016805114e6 0x5ec0a08159083e 0xa400180010112)) (q (w 0x13c010802f0dea 0x8641f862d054a 0x15c08083e50099 0xf402082a50caa) (w 0xf402f80010296 0x13c01780290042 0x1ca4040807c8043 0xa402780211086))) (q (q (w 0xa60b180218002 0x7ca016c15d0041 0x1acc1c2823f0496 0xc38e86811012) (w 0xbe1bd89d111ce 0x135c2198233193d 0x4c4d18cd50196 0x10dc089802516a6)) (q (w 0x12a009c0030002 0xe5201ec00100f2 0x231439c877108da 0xa9432a81d10a92) (w 0x217c3a64049807a 0x1d402482e30522 0x1034005802f0026 0x58401e8655006e)))) (q (q (q (w 0xa94247869b0052 0x8401a802d0006 0x109c11182fc8017 0xa7c211853b0226) (w 0xd4001800b02c2 0xf84158400b8042 0x240c0c088a30566 0x78c100823f0396)) (q (w 0x96c1af83630a92 0x4843c086550be6 0x227401682a5107e 0x21443dd88931022) (w 0x2c39b88730002 0x143c040138052 0x2c408801302ba 0xbea002c021006a))) (q (q (w 0xe2005c71d0d02 0x1c740058081048a 0x1c4a005c0010ffa 0x18b416f872706be) (w 0x7b401f4013907e 0xb400580410026 0x4152883f0caa 0x8401a80050052)) (q (w 0x1c00080b8800b 0x62005c0070fd2 0xad42048019804e 0x4089802516a6) (w 0x2c00682ed001e 0x86002800302ba 0x212c37884eb1639 0xfc420084b50462))))) (q (q (q (q (w 0xedc424829d1082 0x164234852d00a6 0x25840ca813f02ae 0x56c2d2800101fe) (w 0x1d4005800d02b2 0x3c1b789a10cc6 0x2e010800502ba 0x1d243a680150ea9)) (q (w 0x123c5388182804f 0x5d423480308053 0x39c013802901be 0x123c538800b079e) (w 0x40ac802100ea 0x2e002815d001e 0x155c1da80850381 0x1fc44fe8a21070e))) (q (q (w 0x1d0414783c90e4a 0xdec32a89d102b2 0x1f742d2856d054a 0xc00287eb0f0e) (w 0xf2a010c00b000e 0x27ec54d82a901b6 0x9e001800700aa 0x8429b89fb0236)) (q (w 0x1c02a8003000a 0x6c449683ca8043 0x44c1ed86750a6e 0xb600080890006) (w 0x1cf4335846906d9 0xfec10f402f8f32 0x23bc22583f1076e 0x211406f87230a5a)))) (q (q (q (w 0x1d4000848f14e2 0xf940728472806b 0x1d40a2815b006a 0x210c0188878806f) (w 0x123c0738a71006e 0x1d4000808907b6 0x13cc17b4031805a 0x564016803102b6)) (q (w 0x84002800302ba 0x792016c00b0002 0xfc407584b70502 0x14b414783c9048a) (w 0x1d2439180351082 0x19543fe879701be 0x1d4152883f0c5a 0x41b789a10cc6))) (q (q (w 0x3941ca87268063 0x20403540358e5e 0xc44214035806a 0xec41f8075006a) (w 0x65c0ab81590262 0x43c0ad80e1080a 0x224016801f0dea 0x5140ae800b0042)) (q (w 0xd7c3f3400b8002 0xb342e0844303c6 0xc4c0e081d1047e 0x1f7402a8765001e) (w 0x194420401f800e 0x52c22f80448043 0x11c4164815f0002 0x2c00f82ef0202)))))) (q (q (q (q (q (w 0x107421d402d800a 0x200c3b987a50626 0x11c4136802d032a 0x7c006810102c2) (w 0x1102016c0050016 0x44c0128b530196 0xc82006c00d0002 0x174234814b0012)) (q (w 0x1d426f80030002 0x2c00f84df001a 0x144a004c02d000a 0xb3421481970826) (w 0x7040e888e7047e 0x1d4189836106f6 0x200c421877310f2 0x2c00f8001001a))) (q (q (w 0x26004802d000a 0x121415a89950031 0x7c1768003004a 0x212a006c0050016) (w 0x160c0cb851f174a 0x704166823f0852 0x1ff442486cd0096 0xc005801f0002)) (q (w 0x66002837b11ce 0xe541b0811d0251 0x20241de87431016 0x29c4000871d1002) (w 0x47c3bd4025891e 0xa9432a85490063 0x1a5a01ac37b13a2 0x117c28984350b0e)))) (q (q (q (w 0xb1c4b7819704da 0xd8401a82cd0592 0x123c53885a50ada 0xd61bd88e7025e) (w 0x32ec4c282f5112d 0x58c012803510d6 0xb4005801f0006 0x64247869b00ea)) (q (w 0x141b789a10cc6 0x75a016c009001a 0x324c4b782c102aa 0xb407388e908be) (w 0x7c2478a710032 0x1d400280030016 0x140078009001a 0x1e1c03287e68013))) (q (q (w 0x1f7400587650fd6 0x58c3f4400d800e 0x704122871b001a 0x1c3ee87650626) (w 0x1db2006c0090016 0x1ff442187970042 0xa8c0de400f8002 0xc23585bf085a)) (q (w 0x1dd401887788033 0x274415286550a92 0xd84030401f86f6 0x39c01440218ef2) (w 0x400c82c908be 0x4f465780a8805b 0x15b416682ef003e 0xa9432a85a50006))))) (q (q (q (q (w 0x2684331800f025e 0x1d41bd88e706de 0xb1c136842e8063 0xa401080e70626) (w 0xb422f8197027a 0x441f85f30032 0x198c03a800f0062 0x2c1b789a10076)) (q (w 0x3e00680050012 0x86000802b0ff9 0x39c0b180470049 0x3c22f84990052) (w 0x84006803b00ea 0x1400580090002 0xbbc00f80248053 0xa400c8163059a))) (q (q (w 0xc2b68021025e 0xdec473800f0b4a 0x24006803b00ea 0x4e2004c0050016) (w 0x14dc0038055004e 0x97c0b6400d8006 0x240068003020e 0xd4a005c0050016)) (q (w 0x2a007c0030002 0x34001800f0046 0x1601980050012 0xc19083e50039) (w 0x440a80d10022 0xba004c0051042 0x1d400080e70202 0x4400b801b0f9a)))) (q (q (q (w 0x2e00280070fc2 0x208400583db0011 0x143f0801b0022 0x57c0094009800e) (w 0x332c41881ed02b2 0x20f428f846709c2 0x241c082c50086 0xc41087cd00ea)) (q (w 0xce41a28011067e 0x1c3f0801b002e 0x400288150ff6 0xe4c20d82268013) (w 0x1fc47b839d07fa 0xf741f080a300f6 0x207441883a3020a 0x1e440018321003a))) (q (q (w 0x137c3fd80d1104e 0x1f843e6807506c2 0x19e41528655000e 0x242478a7106f6) (w 0x20b400b80110036 0x260008005102a 0x1d400a80e707b5 0x29c400387e10f9a)) (q (w 0x5c008801b091e 0x240008815105a 0x260198005103a 0x7b427889af08ed) (w 0xdec4e8881d1062 0x24162851d032e 0xce43f087fb102a 0x40018005067e))))))))) (w 0xe 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4055 u93 93) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1077 18),Z2076,Z3439⟩,⟨⟨Z310,Z4139,Z310,Z310⟩,Z1256,Z2253,Z3704⟩,⟨(R u79 Z544 79),Z1455,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4086,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1126,(R u34 Z2134 34),Z3524⟩,⟨⟨(R u40 Z357 40),(R (R Z4159 u117 117) u121 121),(R u40 Z357 40),(R u40 Z357 40)⟩,(R u82 Z1319 82),Z2275,Z3746⟩,⟨(R Z587 u16 16),(R (R Z1547 u93 93) u96 96),Z2652,Z3905⟩,⟨Z935,Z1860,(R u126 Z3004 126),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z159,(R Z4104 u109 109),Z159,Z159⟩,(R u32 Z1184 32),Z2179,Z3578⟩,⟨(R u65 Z441 65),Z1375,Z2344,Z3799⟩,⟨(R u79 Z646 79),(R u34 Z1719 34),Z2690,Z3923⟩,⟨Z969,(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4121 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2224,Z3620⟩,⟨(R Z509 u66 66),(R u32 Z1412 32),(R u40 Z2446 40),Z3832⟩,⟨(R u80 (R u79 Z810 79) 80),Z1763,(R Z2779 u62 62),Z3942⟩,⟨(R u82 Z1011 82),(R u40 Z2018 40),Z3317,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4059 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2094,Z3456⟩,⟨⟨(R u79 Z331 79),(R Z4144 u117 117),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1287 u93 93) u121 121),Z2257,Z3719⟩,⟨(R u79 Z550 79),(R (R Z1471 u31 31) u61 61),Z2604,Z3883⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2921,Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4090,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3539⟩,⟨⟨Z382,(R Z4165 u121 121),Z382,Z382⟩,(R u82 Z1329 82),Z2294,Z3763⟩,⟨(R u80 Z592 80),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2656,Z3909⟩,⟨Z940,Z1875,Z3086,Z4004⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,Z1192,(R Z2191 u59 59),Z3591⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R u126 Z2369 126),Z3805⟩,⟨(R Z694 u16 16),(R u98 Z1732 98),Z2697,Z3928⟩,⟨(R u18 Z974 18),(R u40 Z1959 40),(R u126 (R u125 Z3211 125) 126),Z4023⟩⟩,⟨⟨⟨Z261,(R Z4126 u109 109),Z261,Z261⟩,(R Z1233 u96 96),Z2230,Z3637⟩,⟨Z515,Z1423,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3840⟩,⟨(R u80 Z818 80),Z1768,(R u126 Z2799 126),Z3947⟩,⟨Z1032,(R u40 Z2025 40),Z3327,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4063 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1100,(R (R Z2116 u109 109) u121 121),Z3491⟩,⟨⟨(R u79 Z340 79),(R Z4148 u121 121),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u18 Z1296 18),Z2262,Z3726⟩,⟨(R u79 Z556 79),(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),(R (R Z2938 u59 59) u61 61),Z3990⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4094 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,(R u98 Z2158 98),Z3553⟩,⟨(R u1 Z414 1),Z1343,(R Z2302 u61 61),Z3784⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),Z2670,(R Z3913 u117 117)⟩,⟨Z952,(R u40 (R u34 Z1906 34) 40),(R Z3096 u59 59),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4112,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1200 32),Z2198,Z3602⟩,⟨Z459,(R u32 Z1399 32),(R Z2377 u109 109),Z3810⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨(R u18 Z986 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R u126 Z3229 126) u128 128),Z4027⟩⟩,⟨⟨⟨Z293,(R (R Z4130 u109 109) u121 121),Z293,Z293⟩,Z1239,Z2236,Z3644⟩,⟨Z522,Z1436,Z2513,Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,Z2872,(R Z3951 u109 109)⟩,⟨Z1043,(R u40 Z2029 40),Z3337,(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3498⟩,⟨⟨(R u79 Z344 79),Z4154,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1303 18),Z2268,Z3738⟩,⟨Z565,(R u32 Z1514 32),(R (R Z2642 u119 119) u123 123),Z3900⟩,⟨Z922,(R u98 Z1839 98),Z2981,Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1179 u95 95) u119 119),Z2172,Z3572⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2333,Z3791⟩,⟨Z637,(R u98 (R u65 Z1689 65) 98),Z2679,Z3918⟩,⟨Z963,(R u40 (R u34 Z1917 34) 40),Z3117,(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1212,(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨Z472,Z1404,(R u63 Z2394 63),Z3823⟩,⟨(R u80 (R u79 Z804 79) 80),Z1746,Z2753,Z3936⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3270 63),(R Z4031 u121 121)⟩⟩,⟨⟨⟨Z303,Z4135,Z303,Z303⟩,Z1247,Z2242,Z3684⟩,⟨(R Z534 u15 15),(R Z1443 u96 96),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,(R Z2881 u55 55),Z3955⟩,⟨Z1052,Z2065,Z3388,(R Z4051 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4056 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1081 18),Z2077,Z3441⟩,⟨⟨(R Z322 u15 15),Z4141,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1259,Z2254,Z3708⟩,⟨(R u79 Z545 79),Z1464,(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u82 Z901 82),Z1798,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4087,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,Z2140,Z3528⟩,⟨⟨(R u40 Z363 40),(R Z4160 u117 117),(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1323 82),Z2281,Z3756⟩,⟨(R Z588 u16 16),(R u32 Z1617 32),Z2653,Z3906⟩,⟨Z936,Z1866,(R Z3015 u121 121),Z3999⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4105,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1187 32),Z2183,Z3579⟩,⟨(R u65 Z443 65),(R Z1388 u95 95),(R Z2354 u62 62),Z3800⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 (R Z1729 u2 2) 34),Z2691,(R Z3924 u93 93)⟩,⟨Z970,(R u98 Z1938 98),(R Z3123 u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2227,Z3632⟩,⟨(R Z510 u66 66),(R u32 Z1413 32),(R u40 Z2449 40),Z3835⟩,⟨(R u80 (R u79 Z812 79) 80),Z1764,(R u126 Z2793 126),Z3943⟩,⟨Z1023,(R u40 Z2019 40),Z3318,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4060 u93 93) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),(R (R Z2111 u109 109) u121 121),Z3458⟩,⟨⟨(R u79 Z334 79),Z4145,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1288,Z2258,Z3721⟩,⟨(R u79 Z551 79),(R (R Z1473 u31 31) u61 61),Z2610,Z3884⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3540⟩,⟨(R u80 Z387 80),(R u82 Z1334 82),(R Z2297 u61 61),Z3764⟩,⟨(R u80 Z597 80),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2664,Z3910⟩,⟨Z941,Z1882,(R Z3092 u59 59),Z4005⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4109 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1196 32),(R Z2193 u59 59),Z3594⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R u126 Z2371 126),Z3806⟩,⟨(R Z695 u16 16),(R u98 Z1735 98),Z2699,Z3929⟩,⟨(R u18 Z981 18),(R u40 Z1965 40),(R u126 (R u125 Z3212 125) 126),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z4127 u109 109),Z287,Z287⟩,(R Z1234 u96 96),Z2232,Z3639⟩,⟨Z516,Z1424,Z2499,Z3842⟩,⟨(R u80 Z821 80),Z1769,(R Z2802 u117 117),Z3948⟩,⟨Z1037,(R u40 Z2026 40),Z3328,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2117,Z3493⟩,⟨⟨(R u79 Z341 79),Z4149,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1297 18),Z2265,Z3733⟩,⟨(R u79 Z557 79),(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2965,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1161,(R u98 Z2160 98),Z3555⟩,⟨(R u1 Z417 1),Z1349,Z2329,Z3786⟩,⟨Z624,(R u34 (R u1 Z1666 1) 34),Z2671,Z3914⟩,⟨Z960,(R u34 Z1910 34),Z3111,Z4009⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4114 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1202 32),Z2205,Z3613⟩,⟨Z460,(R u32 Z1400 32),(R u63 Z2385 63),Z3813⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u82 Z997 82),(R (R Z2006 u104 104) u111 111),(R u63 Z3235 63),Z4028⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4131 u109 109),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1241,Z2239,Z3651⟩,⟨Z528,Z1440,(R (R Z2539 u117 117) u121 121),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R u40 Z2873 40),Z3952⟩,⟨Z1044,(R u40 Z2030 40),Z3339,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4083 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3500⟩,⟨⟨Z345,(R Z4155 u121 121),Z345,Z345⟩,(R u18 Z1306 18),Z2269,Z3739⟩,⟨Z568,(R Z1525 u62 62),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z924,(R u98 Z1841 98),(R Z2990 u62 62),Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1180 u95 95) u119 119),Z2174,Z3574⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2336,Z3792⟩,⟨Z638,(R u98 (R u65 Z1692 65) 98),Z2680,Z3920⟩,⟨Z964,(R u40 (R u34 Z1918 34) 40),(R (R Z3118 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1214,(R (R Z2221 u111 111) u123 123),Z3617⟩,⟨Z492,(R u32 Z1406 32),(R u63 Z2396 63),Z3826⟩,⟨(R u80 (R u79 Z805 79) 80),Z1751,Z2756,(R Z3937 u121 121)⟩,⟨(R u82 Z1007 82),(R u40 Z2013 40),(R u63 (R u32 Z3271 32) 63),Z4032⟩⟩,⟨⟨⟨Z304,(R Z4136 u117 117),Z304,Z304⟩,Z1248,Z2247,Z3686⟩,⟨(R u79 Z539 79),(R Z1445 u96 96),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,Z2898,(R Z3956 u117 117)⟩,⟨(R (R Z1071 u93 93) u117 117),Z2067,Z3422,(R Z4052 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4057 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1082 18),Z2083,Z3451⟩,⟨⟨(R u79 Z328 79),Z4142,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1264,Z2255,Z3716⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 Z902 82),Z1799,(R (R Z2911 u104 104) u128 128),Z3982⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1130,(R u98 Z2145 98),Z3536⟩,⟨⟨(R u40 Z366 40),(R Z4162 u121 121),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u82 Z1325 82),Z2283,Z3758⟩,⟨(R Z590 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2654,Z3907⟩,⟨Z937,Z1868,Z3071,Z4000⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4106,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1190 32),Z2185,Z3587⟩,⟨(R u65 Z446 65),(R (R Z1389 u95 95) u123 123),(R Z2355 u62 62),Z3801⟩,⟨Z671,(R u98 Z1730 98),Z2693,Z3926⟩,⟨(R u18 Z971 18),(R Z1955 u104 104),(R u126 (R u125 Z3208 125) 126),Z4021⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4124 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1229 u96 96),Z2228,Z3633⟩,⟨(R Z511 u66 66),Z1414,(R Z2458 u16 16),Z3837⟩,⟨(R u80 Z814 80),Z1765,(R u126 Z2794 126),Z3944⟩,⟨Z1025,(R u40 Z2020 40),Z3319,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R Z2112 u109 109),Z3488⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1290 18),Z2259,Z3722⟩,⟨Z554,Z1500,(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2934 u59 59) u61 61),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3543⟩,⟨(R Z402 u104 104),Z1337,(R Z2299 u61 61),Z3765⟩,⟨(R u80 Z610 80),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2665,Z3911⟩,⟨Z948,(R (R Z1903 u109 109) u117 117),(R Z3093 u59 59),Z4006⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1197 32),(R Z2195 u59 59),Z3595⟩,⟨(R u65 Z452 65),Z1394,(R u126 Z2374 126),Z3808⟩,⟨(R Z697 u16 16),(R u98 Z1736 98),Z2707,(R Z3930 u109 109)⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),(R u126 Z3220 126),Z4025⟩⟩,⟨⟨⟨Z288,(R (R Z4128 u109 109) u117 117),Z288,Z288⟩,Z1235,Z2233,Z3641⟩,⟨Z520,Z1429,Z2511,Z3845⟩,⟨(R (R u80 Z829 80) u96 96),Z1777,Z2859,Z3949⟩,⟨Z1038,(R u40 Z2027 40),Z3333,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),(R u34 Z2119 34),Z3495⟩,⟨⟨Z342,Z4150,Z342,Z342⟩,(R u18 Z1299 18),Z2266,Z3735⟩,⟨Z558,Z1506,Z2630,Z3898⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2968,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4096,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,Z2166,Z3561⟩,⟨(R u1 Z420 1),Z1355,Z2330,Z3787⟩,⟨Z627,(R u34 (R u1 Z1668 1) 34),Z2673,(R Z3915 u121 121)⟩,⟨Z961,(R u34 Z1911 34),Z3112,Z4010⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4115,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1205,Z2211,Z3614⟩,⟨Z469,(R u32 Z1401 32),(R u63 Z2388 63),Z3816⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R u82 Z998 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4133,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,Z2240,Z3670⟩,⟨Z532,(R Z1441 u96 96),Z2541,Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R u40 Z2875 40),Z3953⟩,⟨Z1046,(R u40 Z2031 40),Z3341,(R Z4047 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4084 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3517⟩,⟨⟨(R u79 Z346 79),Z4156,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1311,Z2271,Z3741⟩,⟨Z575,(R u126 Z1545 126),(R (R Z2646 u119 119) u123 123),(R Z3902 u93 93)⟩,⟨Z926,(R Z1850 u104 104),(R Z2991 u62 62),Z3996⟩⟩,⟨⟨⟨Z146,Z4100,Z146,Z146⟩,(R (R Z1181 u95 95) u119 119),Z2175,Z3575⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2338,Z3794⟩,⟨(R Z640 u15 15),(R u98 (R u65 Z1694 65) 98),Z2681,Z3921⟩,⟨Z966,(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4119 u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,(R (R Z2222 u111 111) u123 123),Z3618⟩,⟨Z497,(R u32 Z1407 32),(R u63 Z2399 63),Z3829⟩,⟨(R u80 (R u79 Z807 79) 80),Z1752,Z2757,Z3938⟩,⟨(R u82 Z1009 82),(R u40 Z2015 40),(R u63 (R u32 Z3273 32) 63),(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z306,Z4137,Z306,Z306⟩,Z1251,Z2250,Z3697⟩,⟨Z541,(R Z1446 u96 96),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),Z1794,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3957⟩,⟨(R (R Z1074 u93 93) u117 117),Z2070,Z3428,(R Z4053 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4058 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1083 18),Z2086,Z3452⟩,⟨⟨Z329,(R Z4143 u117 117),Z329,Z329⟩,(R (R Z1286 u93 93) u121 121),Z2256,Z3718⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),Z2594,Z3882⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1800 34) 40),Z2920,Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4089,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1135,(R u98 Z2148 98),Z3538⟩,⟨⟨(R u40 Z369 40),Z4163,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u82 Z1328 82),Z2285,Z3762⟩,⟨(R Z591 u16 16),(R u32 (R Z1628 u31 31) 32),Z2655,(R Z3908 u109 109)⟩,⟨Z938,Z1872,Z3085,Z4002⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4107,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1191 32),Z2188,Z3589⟩,⟨(R u65 Z447 65),(R (R Z1390 u95 95) u123 123),(R u126 Z2367 126),Z3803⟩,⟨(R Z692 u16 16),(R u98 Z1731 98),Z2696,Z3927⟩,⟨(R u18 Z972 18),Z1958,(R u126 (R u125 Z3209 125) 126),Z4022⟩⟩,⟨⟨⟨Z249,(R Z4125 u109 109),Z249,Z249⟩,(R Z1232 u96 96),Z2229,Z3635⟩,⟨Z512,Z1418,(R u80 Z2474 80),Z3839⟩,⟨(R u80 Z816 80),Z1766,Z2795,(R Z3945 u93 93)⟩,⟨Z1027,(R u40 Z2021 40),Z3325,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4062 u93 93) u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R (R Z2115 u109 109) u121 121),Z3489⟩,⟨⟨Z336,(R Z4147 u121 121),Z336,Z336⟩,(R u18 Z1293 18),Z2261,Z3724⟩,⟨(R u79 Z555 79),(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2935 u59 59) u61 61),Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4093 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3546⟩,⟨Z406,Z1341,(R Z2300 u61 61),Z3774⟩,⟨Z615,Z1659,Z2666,Z3912⟩,⟨Z950,Z1905,(R Z3094 u59 59),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4111 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1199 32),(R Z2196 u59 59),Z3596⟩,⟨Z455,(R u32 Z1395 32),(R u126 Z2375 126),Z3809⟩,⟨Z722,(R u98 Z1737 98),Z2719,Z3931⟩,⟨(R u18 Z985 18),Z1997,(R u126 Z3222 126),Z4026⟩⟩,⟨⟨⟨Z289,(R Z4129 u109 109),Z289,Z289⟩,Z1236,Z2235,Z3642⟩,⟨Z521,Z1430,Z2512,Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R u40 Z2871 40),Z3950⟩,⟨Z1039,(R u40 Z2028 40),Z3335,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4081,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3496⟩,⟨⟨(R u79 Z343 79),(R Z4153 u117 117),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u18 Z1302 18),Z2267,Z3737⟩,⟨Z562,(R u32 Z1512 32),(R (R Z2641 u119 119) u123 123),Z3899⟩,⟨Z917,(R u98 Z1829 98),Z2969,Z3993⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4097 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1177 u95 95) u119 119),Z2170,Z3564⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2331,Z3789⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z2678,Z3916⟩,⟨Z962,(R u40 (R u34 Z1916 34) 40),Z3113,(R Z4011 u121 121)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z471,Z1403,(R u63 Z2390 63),Z3817⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),(R Z3935 u117 117)⟩,⟨(R u82 Z999 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3269 63),Z4030⟩⟩,⟨⟨⟨Z300,Z4134,Z300,Z300⟩,Z1245,Z2241,Z3683⟩,⟨(R Z533 u15 15),(R Z1442 u96 96),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,(R u40 Z2878 40),Z3954⟩,⟨Z1048,Z2064,Z3384,Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,Z4085,Z88,Z88⟩,(R u82 Z1121 82),(R u34 Z2132 34),Z3521⟩,⟨⟨Z349,(R Z4158 u117 117),Z349,Z349⟩,(R u82 Z1316 82),Z2273,Z3745⟩,⟨(R Z586 u16 16),(R u126 Z1546 126),Z2647,Z3904⟩,⟨Z934,Z1852,(R u126 Z3003 126),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z158,Z4103,Z158,Z158⟩,Z1182,Z2177,Z3577⟩,⟨(R u65 Z440 65),Z1369,Z2342,Z3795⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1695 65) 98),Z2682,Z3922⟩,⟨Z967,(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,Z2223,Z3619⟩,⟨Z498,(R u32 Z1411 32),Z2435,Z3830⟩,⟨(R u80 (R u79 Z808 79) 80),Z1754,(R Z2778 u62 62),Z3941⟩,⟨(R u82 Z1010 82),(R u40 Z2016 40),(R u63 (R u32 Z3274 32) 63),Z4036⟩⟩,⟨⟨⟨Z307,(R Z4138 u121 121),Z307,Z307⟩,Z1254,Z2252,Z3703⟩,⟨Z542,Z1452,(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R u18 Z890 18),Z1795,(R (R Z2907 u119 119) u128 128),(R Z3958 u121 121)⟩,⟨Z1076,Z2074,Z3434,(R Z4054 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
