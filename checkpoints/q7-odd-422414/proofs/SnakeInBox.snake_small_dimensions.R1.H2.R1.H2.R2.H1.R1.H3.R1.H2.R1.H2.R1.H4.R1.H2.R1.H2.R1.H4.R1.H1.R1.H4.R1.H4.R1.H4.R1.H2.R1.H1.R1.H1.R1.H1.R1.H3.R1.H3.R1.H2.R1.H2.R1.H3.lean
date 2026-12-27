import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 548871) (lf 120960977617098) (lf 1597541) (lf 548871)) (node (lf 1261718) (lf 16443662515) (lf 1261718) (lf 1261718)) (node (lf 97318524526737) (lf 3375457) (lf 97318524526737) (lf 97318524526737)) (node (lf 1745101) (lf 133051376877596) (lf 1745101) (lf 1745101))) (node (node (lf 13745036271623) (lf 1843297) (lf 131955757547606) (lf 13745036271623)) (node (lf 1400995) (lf 2072701) (lf 1400995) (lf 1400995)) (node (lf 101717107957927) (lf 3506547) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033081278475) (lf 15704809578) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 12013723795) (lf 1612345848116297798) (lf 16913309820) (lf 12013723795)) (node (lf 8486285992611741450374) (lf 3522841) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102816351084699) (lf 12214992912) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584096335) (lf 16241770610) (lf 7584096335) (lf 7584096335))) (node (node (lf 84628054252200188107210772) (lf 1941613) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1053944578930204834) (lf 3440975) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 499769) (lf 119856968712216) (lf 499769) (lf 499769)) (node (lf 1540279456911376406) (lf 1597626) (lf 1540279456911376406) (lf 1540279456911376406)))) (node (node (node (lf 1335431) (lf 1810525) (lf 15705071722) (lf 1335431)) (node (lf 18143888220177) (lf 7852679253) (lf 18143888220177) (lf 18143888220177)) (node (lf 1466419) (lf 3359079) (lf 1466419) (lf 1466419)) (node (lf 1630279) (lf 1597475) (lf 1630279) (lf 1630279))) (node (node (lf 2885804043) (lf 1859683) (lf 126458467762266) (lf 2885804043)) (node (lf 1417379) (lf 139104597410012) (lf 1417379) (lf 1417379)) (node (lf 12282388647) (lf 3506553) (lf 12282388647) (lf 12282388647)) (node (lf 1053955576194228418) (lf 1491118) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 46731190542357) (lf 1044962122311188646) (lf 133057014022256) (lf 46731190542357)) (node (lf 7046766601) (lf 3211559) (lf 7046766601) (lf 7046766601)) (node (lf 103366643761306) (lf 119856431841296) (lf 103366643761306) (lf 103366643761306)) (node (lf 1728595) (lf 1597622) (lf 1728595) (lf 1728595))) (node (node (lf 972878684850667656) (lf 139104127639757) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 15906218155) (lf 3408215) (lf 15906218155) (lf 15906218155)) (node (lf 614467) (lf 133051108442136) (lf 614467) (lf 614467)) (node (lf 6510288983) (lf 15033909344) (lf 6510288983) (lf 6510288983)))) (node (node (node (lf 1105927) (lf 68725718605853) (lf 119860592590926) (lf 1105927)) (node (lf 6509830169) (lf 1990887) (lf 6509830169) (lf 6509830169)) (node (lf 7852171315) (lf 3391851) (lf 7852171315) (lf 7852171315)) (node (lf 1646665) (lf 14362632278) (lf 1646665) (lf 1646665))) (node (node (lf 13892722831) (lf 8929278099347788546210) (lf 138553095848026) (lf 13892722831)) (node (lf 1876141) (lf 3162371) (lf 1876141) (lf 1876141)) (node (lf 466969) (lf 3391869) (lf 466969) (lf 466969)) (node (lf 15906480331) (lf 13825851470) (lf 15906480331) (lf 15906480331))) (node (node (lf 10268893331) (lf 7047274537) (lf 10268893331) (lf 10268893331)) (node (lf 12416524425) (lf 3375425) (lf 12416524425) (lf 12416524425)) (node (lf 4094009373) (lf 85772107743256) (lf 4094009373) (lf 4094009373)) (node (lf 14564368595) (lf 15033876576) (lf 14564368595) (lf 14564368595))) (node (node (lf 12550643867) (lf 9298226494919463764140) (lf 12550643867) (lf 12550643867)) (node (lf 97318524510351) (lf 3539287) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663171) (lf 12215091228) (lf 1663171) (lf 1663171)) (node (lf 123709622493337) (lf 16107651184) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 11208351879) (lf 123709890928797) (lf 123159664394326) (lf 11208351879)) (node (lf 352291) (lf 133056343752886) (lf 352291) (lf 352291)) (node (lf 12685090997) (lf 3285391) (lf 12685090997) (lf 12685090997)) (node (lf 14564270217) (lf 1335397) (lf 14564270217) (lf 14564270217))) (node (node (lf 13892968591) (lf 1876195) (lf 15705350250) (lf 13892968591)) (node (lf 1324080283297005574) (lf 3482023) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 101717040758936) (lf 83572547584016) (lf 101717040758936) (lf 101717040758936)) (node (lf 13893189774) (lf 1876142) (lf 13893189774) (lf 13893189774))) (node (node (lf 14429642899) (lf 1630361895557480490) (lf 14429642899) (lf 14429642899)) (node (lf 102816082665643) (lf 3195205) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399599773) (lf 12483493912) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443482325) (lf 16107618416) (lf 16443482325) (lf 16443482325))) (node (node (lf 85837127663781805736280084) (lf 1990771) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96768768655502) (lf 3473755) (lf 96768768655502) (lf 96768768655502)) (node (lf 1646787) (lf 119857237147676) (lf 1646787) (lf 1646787)) (node (lf 1794139) (lf 14362001475) (lf 1794139) (lf 1794139))))) (node (node (node (node (lf 548883) (lf 120960977617050) (lf 1876163) (lf 548883)) (node (lf 1261710) (lf 1099011914909499570) (lf 1261710) (lf 1261710)) (node (lf 132503030849709) (lf 3408225) (lf 132503030849709) (lf 132503030849709)) (node (lf 1876173) (lf 1425571) (lf 1876173) (lf 1876173))) (node (node (lf 40133852274697) (lf 1585320401323098144) (lf 133055269191766) (lf 40133852274697)) (node (lf 1466531) (lf 1711436585662906428) (lf 1466531) (lf 1466531)) (node (lf 12416639155) (lf 3375481) (lf 12416639155) (lf 12416639155)) (node (lf 58829174300683) (lf 16107462768) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 14161207443) (lf 1612345848116297766) (lf 131956831289446) (lf 14161207443)) (node (lf 3825541159) (lf 3522845) (lf 3825541159) (lf 3825541159)) (node (lf 846779546229620890) (lf 12483428368) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510206993) (lf 16912859260) (lf 6510206993) (lf 6510206993))) (node (node (lf 84628054252200188107210760) (lf 68727060930667) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7315234859) (lf 3457359) (lf 7315234859) (lf 7315234859)) (node (lf 1441184869865881632) (lf 123155503644696) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1540278906820018198) (lf 13825949774) (lf 1540278906820018198) (lf 1540278906820018198)))) (node (node (node (lf 1335443) (lf 68725987057755) (lf 16107724912) (lf 1335443)) (node (lf 2214830105) (lf 7852679221) (lf 2214830105) (lf 2214830105)) (node (lf 1378130076700524562) (lf 3457383) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 56630687948871) (lf 1335363) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1171471) (lf 63229100089443) (lf 128657491050586) (lf 1171471)) (node (lf 1482921) (lf 139104597409980) (lf 1482921) (lf 1482921)) (node (lf 12282388631) (lf 3187075) (lf 12282388631) (lf 12282388631)) (node (lf 630859) (lf 1523886) (lf 630859) (lf 630859))) (node (node (lf 954862087519248530) (lf 1908841) (lf 138554572243056) (lf 954862087519248530)) (node (lf 12416524455) (lf 3162419) (lf 12416524455) (lf 12416524455)) (node (lf 102816283967642) (lf 128652524994576) (lf 102816283967642) (lf 102816283967642)) (node (lf 63228026216531) (lf 13825917006) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 1269787) (lf 139104396091565) (lf 1269787) (lf 1269787)) (node (lf 12685025453) (lf 3424599) (lf 12685025453) (lf 12685025453)) (node (lf 680003) (lf 138548666662936) (lf 680003) (lf 680003)) (node (lf 53332287348761) (lf 1876154) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 1543626759) (lf 139103322218715) (lf 131955220676686) (lf 1543626759)) (node (lf 6509830161) (lf 1990839) (lf 6509830161) (lf 6509830161)) (node (lf 12416622771) (lf 3441003) (lf 12416622771) (lf 12416622771)) (node (lf 7047028745) (lf 14630469667) (lf 7047028745) (lf 7047028745))) (node (node (lf 11745222791) (lf 827491) (lf 15369764960) (lf 11745222791)) (node (lf 1876149) (lf 3195139) (lf 1876149) (lf 1876149)) (node (lf 101717107974297) (lf 3416479) (lf 101717107974297) (lf 101717107974297)) (node (lf 15906611405) (lf 14362722390) (lf 15906611405) (lf 15906611405))) (node (node (lf 10268893319) (lf 132506789404873) (lf 10268893319) (lf 10268893319)) (node (lf 15637881001) (lf 3522881) (lf 15637881001) (lf 15637881001)) (node (lf 8389107741) (lf 10939990040) (lf 8389107741) (lf 8389107741)) (node (lf 14832804051) (lf 1876150) (lf 14832804051) (lf 14832804051))) (node (node (lf 12550627475) (lf 16175169768) (lf 12550627475) (lf 12550627475)) (node (lf 96218744414351) (lf 3359067) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 12483526684) (lf 1728707) (lf 1728707)) (node (lf 123709622395033) (lf 16241868914) (lf 123709622395033) (lf 123709622395033)))) (node (node (node (lf 11208417415) (lf 139103322218701) (lf 14362124374) (lf 11208417415)) (node (lf 417827) (lf 7852597337) (lf 417827) (lf 417827)) (node (lf 12416622741) (lf 3482023) (lf 12416622741) (lf 12416622741)) (node (lf 1663051) (lf 1876131) (lf 1663051) (lf 1663051))) (node (node (lf 3422740499) (lf 1941733) (lf 16108003440) (lf 3422740499)) (node (lf 100617059377319) (lf 3514795) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399648939) (lf 85771570872336) (lf 103916399648939) (lf 103916399648939)) (node (lf 13893157006) (lf 15436464230) (lf 13893157006) (lf 13893157006))) (node (node (lf 12282159239) (lf 129758144512202) (lf 12282159239) (lf 12282159239)) (node (lf 129204361732267) (lf 3293509) (lf 129204361732267) (lf 129204361732267)) (node (lf 139100906021037) (lf 10201096216) (lf 139100906021037) (lf 139100906021037)) (node (lf 1761367) (lf 16241836146) (lf 1761367) (lf 1761367))) (node (node (lf 10403111055) (lf 64329148555347) (lf 10403111055) (lf 10403111055)) (node (lf 96218677297294) (lf 3490139) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745091) (lf 126454307012636) (lf 1745091) (lf 1745091)) (node (lf 1558296054712647754) (lf 14362894422) (lf 1558296054712647754) (lf 1558296054712647754))))) (node (node (node (node (lf 9518817198302440800262) (lf 120960977551514) (lf 15435874371) (lf 9518817198302440800262)) (node (lf 1228942) (lf 2007157) (lf 1228942) (lf 1228942)) (node (lf 132503030849705) (lf 3440993) (lf 132503030849705) (lf 132503030849705)) (node (lf 1876181) (lf 1491107) (lf 1876181) (lf 1876181))) (node (node (lf 900812294115631238) (lf 1843420) (lf 14630559834) (lf 900812294115631238)) (node (lf 1859747) (lf 1711436585126035516) (lf 1859747) (lf 1859747)) (node (lf 101717107859607) (lf 3424633) (lf 101717107859607) (lf 101717107859607)) (node (lf 129207314800843) (lf 16241680498) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 14161240211) (lf 1612345848116068390) (lf 133056342933606) (lf 14161240211)) (node (lf 7046766631) (lf 3178789) (lf 7046766631) (lf 7046766631)) (node (lf 103366643826858) (lf 13087408144) (lf 103366643826858) (lf 103366643826858)) (node (lf 7583948817) (lf 1523894) (lf 7583948817) (lf 7583948817))) (node (node (lf 972861642219094152) (lf 139104396091627) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11879686315) (lf 3490127) (lf 11879686315) (lf 11879686315)) (node (lf 1597507) (lf 128653061865496) (lf 1597507) (lf 1597507)) (node (lf 14564384919) (lf 14362820694) (lf 14564384919) (lf 14564384919)))) (node (node (node (lf 1597587) (lf 53332555816989) (lf 16241942642) (lf 1597587)) (node (lf 2214830097) (lf 1103514964915290292) (lf 2214830097) (lf 2214830097)) (node (lf 102816619602099) (lf 3506535) (lf 102816619602099) (lf 102816619602099)) (node (lf 8486466157489772093634) (lf 1597603) (lf 8486466157489772093634) (lf 8486466157489772093634))) (node (node (lf 9731956871) (lf 8634112179769926238370) (lf 131956025983066) (lf 9731956871)) (node (lf 1876137) (lf 139104597278908) (lf 1876137) (lf 1876137)) (node (lf 828762948696850582) (lf 3219847) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 893005) (lf 1425475) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 7584161895) (lf 138554706460786) (lf 1237015)) (node (lf 12416589993) (lf 3195187) (lf 12416589993) (lf 12416589993)) (node (lf 1548349) (lf 133050571571216) (lf 1548349) (lf 1548349)) (node (lf 8043744303020015894674) (lf 14362787926) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 50029725442067) (lf 139104127393965) (lf 50029725442067) (lf 50029725442067)) (node (lf 15906250925) (lf 3473751) (lf 15906250925) (lf 15906250925)) (node (lf 811075) (lf 10940022812) (lf 811075) (lf 811075)) (node (lf 5973401625) (lf 15436562534) (lf 5973401625) (lf 5973401625)))) (node (node (node (lf 9597689991) (lf 123709890977949) (lf 133054732320846) (lf 9597689991)) (node (lf 1335331) (lf 1892535) (lf 1335331) (lf 1335331)) (node (lf 12685058227) (lf 3457387) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 14631067738) (lf 14564270279) (lf 14564270279))) (node (node (lf 13892706439) (lf 860261) (lf 15436914790) (lf 13892706439)) (node (lf 1026919682631073954) (lf 3260675) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 101717107875993) (lf 3441021) (lf 101717107875993) (lf 101717107875993)) (node (lf 1695823) (lf 14631157850) (lf 1695823) (lf 1695823))) (node (node (lf 12282175639) (lf 1630362445917470794) (lf 12282175639) (lf 12282175639)) (node (lf 8560118009301034123400) (lf 3547567) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 103916399665309) (lf 11678187544) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832836821) (lf 15436529766) (lf 14832836821) (lf 14832836821))) (node (node (lf 14698111123) (lf 16175169712) (lf 14698111123) (lf 14698111123)) (node (lf 96768768688294) (lf 3391835) (lf 96768768688294) (lf 96768768688294)) (node (lf 1859779) (lf 13087506460) (lf 1859779) (lf 1859779)) (node (lf 1008925627905638552) (lf 16912957564) (lf 1008925627905638552) (lf 1008925627905638552)))) (node (node (node (lf 13355901063) (lf 123709890863261) (lf 15369683030) (lf 13355901063)) (node (lf 811043) (lf 206715971371064) (lf 811043) (lf 811043)) (node (lf 16443187381) (lf 3391859) (lf 16443187381) (lf 16443187381)) (node (lf 50033081294923) (lf 15436374118) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 10403094675) (lf 2007269) (lf 16241279077) (lf 10403094675)) (node (lf 100617059360903) (lf 3547567) (lf 100617059360903) (lf 100617059360903)) (node (lf 103916399648923) (lf 10939924496) (lf 103916399648923) (lf 103916399648923)) (node (lf 113813011087502) (lf 15704899690) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 14429905047) (lf 129758144512170) (lf 14429905047) (lf 14429905047)) (node (lf 129205167055019) (lf 3359055) (lf 129205167055019) (lf 129205167055019)) (node (lf 139100906021021) (lf 13087473688) (lf 139100906021021) (lf 139100906021021)) (node (lf 1540279456911474758) (lf 16912924796) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 10335993998) (lf 1666395641519816786) (lf 10335993998) (lf 10335993998)) (node (lf 1450033) (lf 3539291) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 128653330300956) (lf 1679561) (lf 1679561)) (node (lf 1558296054712647706) (lf 14631329882) (lf 1558296054712647706) (lf 1558296054712647706))))) (node (node (node (node (lf 1204359) (lf 120410617757850) (lf 15436636262) (lf 1204359)) (node (lf 10335993998) (lf 8389566579) (lf 10335993998) (lf 10335993998)) (node (lf 132503030849681) (lf 3514795) (lf 132503030849681) (lf 132503030849681)) (node (lf 1026937276964864194) (lf 1523875) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 900812294652559497) (lf 1843416) (lf 15369715802) (lf 900812294652559497)) (node (lf 10773348927599370633250) (lf 139104664395965) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12416639143) (lf 3449251) (lf 12416639143) (lf 12416639143)) (node (lf 981897982156300482) (lf 16912769148) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 15944596496403) (lf 1612345298024710182) (lf 131957099724906) (lf 15944596496403)) (node (lf 7046897705) (lf 3309861) (lf 7046897705) (lf 7046897705)) (node (lf 103366643826842) (lf 117657408552976) (lf 103366643826842) (lf 103366643826842)) (node (lf 7584096273) (lf 1491011) (lf 7584096273) (lf 7584096273))) (node (node (lf 972878684850667668) (lf 132507057873101) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992683) (lf 3359063) (lf 12684992683) (lf 12684992683)) (node (lf 581699) (lf 131951596797976) (lf 581699) (lf 581699)) (node (lf 1777753) (lf 14631256154) (lf 1777753) (lf 1777753)))) (node (node (node (lf 106663500726406) (lf 51133398294557) (lf 16913031292) (lf 106663500726406)) (node (lf 6509830173) (lf 1135041811574325428) (lf 6509830173) (lf 6509830173)) (node (lf 102816619585683) (lf 3359083) (lf 102816619585683) (lf 102816619585683)) (node (lf 7896134315035445444742) (lf 13825761358) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 11745239183) (lf 8929260084949279064226) (lf 133055537627226) (lf 11745239183)) (node (lf 1482925) (lf 139104060407996) (lf 1482925) (lf 1482925)) (node (lf 1515577) (lf 3375485) (lf 1515577) (lf 1515577)) (node (lf 14832738507) (lf 1597614) (lf 14832738507) (lf 14832738507))) (node (node (lf 47830433718291) (lf 7047274569) (lf 47830433718291) (lf 47830433718291)) (node (lf 15637815465) (lf 3277107) (lf 15637815465) (lf 15637815465)) (node (lf 4094074909) (lf 138548129792016) (lf 4094074909) (lf 4094074909)) (node (lf 8929188018558074372242) (lf 14631223386) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 10537361555) (lf 8855504637150434525356) (lf 10537361555) (lf 10537361555)) (node (lf 15906349229) (lf 3490135) (lf 15906349229) (lf 15906349229)) (node (lf 1630403) (lf 11678220316) (lf 1630403) (lf 1630403)) (node (lf 6510288921) (lf 15704997994) (lf 6510288921) (lf 6510288921)))) (node (node (node (lf 10134610055) (lf 139103322218709) (lf 138552290541646) (lf 10134610055)) (node (lf 319523) (lf 1761463) (lf 319523) (lf 319523)) (node (lf 16443154611) (lf 3506539) (lf 16443154611) (lf 16443154611)) (node (lf 15638143177) (lf 15033720928) (lf 15638143177) (lf 15638143177))) (node (node (lf 113811198697607) (lf 958565) (lf 15704342629) (lf 113811198697607)) (node (lf 1368103) (lf 3449251) (lf 1368103) (lf 1368103)) (node (lf 101717040857240) (lf 3383707) (lf 101717040857240) (lf 101717040857240)) (node (lf 1504245711217672206) (lf 15033811040) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 12282159251) (lf 1630362445917470762) (lf 12282159251) (lf 12282159251)) (node (lf 1400875) (lf 3178821) (lf 1400875) (lf 1400875)) (node (lf 139100906021045) (lf 12215058456) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443449557) (lf 15704965226) (lf 16443449557) (lf 16443449557))) (node (node (lf 14698373275) (lf 16175136944) (lf 14698373275) (lf 14698373275)) (node (lf 96768768688270) (lf 3440987) (lf 96768768688270) (lf 96768768688270)) (node (lf 11953940565911115726914) (lf 117658213859356) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 977398781112287384) (lf 13826023502) (lf 977398781112287384) (lf 977398781112287384)))) (node (node (node (lf 7305658333200028598407) (lf 9298154428528259072156) (lf 128657222615126) (lf 7305658333200028598407)) (node (lf 1368227) (lf 206715166064696) (lf 1368227) (lf 1368227)) (node (lf 16443220149) (lf 3424627) (lf 16443220149) (lf 16443220149)) (node (lf 58829979639883) (lf 15704342563) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10403111059) (lf 1892455) (lf 16242221170) (lf 10403111059)) (node (lf 127005875364007) (lf 3383707) (lf 127005875364007) (lf 127005875364007)) (node (lf 103916399583387) (lf 11678122000) (lf 103916399583387) (lf 103916399583387)) (node (lf 5302231057) (lf 16107552880) (lf 5302231057) (lf 5302231057))) (node (node (lf 1253401) (lf 129207784521898) (lf 1253401) (lf 1253401)) (node (lf 1053937981860438178) (lf 3408207) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1135011022027194524) (lf 117657945423896) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1540279456911474710) (lf 1523779) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 10335993998) (lf 1666395090623021106) (lf 10335993998) (lf 10335993998)) (node (lf 3288670225) (lf 3318163) (lf 3288670225) (lf 3288670225)) (node (lf 1745097) (lf 131951865233436) (lf 1745097) (lf 1745097)) (node (lf 1558295504352788506) (lf 15033983072) (lf 1558295504352788506) (lf 1558295504352788506))))))
set_option maxRecDepth 65536 in
private def p1871527 : Prog := (q (q (q (q (q (q (q (q (w 0x113e0b3816d0481 0xb4a184c3370611 0xc9c19242bd857a 0xc16193830485a7) (w 0xc241914451864a 0xb6c17f82c688a7 0xc2a163c177014e 0xb6e12382b98572)) (q (w 0x3ea15dc2bb0651 0xcac16542ff81ba 0xc2e02e80868597 0xca619883330605) (w 0x11561fd8391001d 0x115e1d480390795 0x11661e48385001d 0x116e1d3840f001d))) (q (q (w 0xb92171c31b05c5 0xcdc17942e5860e 0x3a22fc30108bb 0xcba1cac3fd072a) (w 0xffc007446188ba 0xe1c0074397872e 0x85c0c3438787c2 0xe6c00742178436)) (q (w 0x5c40b982008437 0xaee15d829c8737 0xffe11d823d0551 0xb9a231c32705d5) (w 0xaec17742e7866e 0xb8623182e08577 0xcc2232c2e70601 0xe404343318666)))) (q (q (q (w 0x10741c880b488cf 0x11041d380b48723 0x1cc0288080874f 0xf241c2800f083b) (w 0xe52220c3c5070b 0xb72234c07700e6 0xccc17a42dd866e 0x7f4235c2e905eb)) (q (w 0x11be05f80fa88db 0x11c61b781530785 0xe0e1c183af001d 0xe3e1fb838f001d) (w 0xeca060c09f0181 0xcdc187447383d2 0x4e40558136861f 0x4e6193831e826f))) (q (q (w 0x20218fc0d304ed 0x1cc04043278082 0x11d6191829e866f 0xc9415182b70669) (w 0x9c611d8270856f 0x44e0898119028d 0xa72158c32b0561 0xccc18e42898512)) (q (w 0xc9602b8080863b 0x3ec07c80e501c1 0x27c05080fa8657 0x1dc101432b8656) (w 0x11de14382a2866b 0x8ba23cc0430101 0x6e223dc0a50472 0xa5411741a5834a))))) (q (q (q (q (w 0xc6c18a41b98526 0xc461998310845f 0x81a199c19901a9 0x20223ec17102e6) (w 0xa1414e447f80d6 0x105e14384168903 0x120e01a80390705 0xe1a242c0fd01f1)) (q (w 0xe40de448780ea 0xd741a9800e837b 0xafc19782a486a7 0x1415882d6854b) (w 0x8c01082b182ee 0x1840318049008e 0x47c14740218112 0x8e41164023854e))) (q (q (w 0x63e0ca818e8113 0x80a0cac2130559 0xac20d7c207035e 0x802116c19d0342) (w 0x1dc0a342018352 0x7ec15282f2851f 0x7cc0f88186854b 0xc5418d82f8854f)) (q (w 0x88a158c25903f6 0xc8215fc1fd08be 0xb5e17d827d060e 0xbae17583050445) (w 0x8341e1815d06dd 0xc1c17742f38416 0xc1611283b685df 0xbea18ac24d0481)))) (q (q (q (w 0x1dc1d542fb860e 0x8940ea8226860f 0xd760ba847a8637 0x732044c0a50111) (w 0x8f414641cd82e6 0x8c60528230851b 0x3820c6c16f0319 0x28406f40e18142)) (q (w 0x69e0b881a681bf 0x9ba0e7c173039d 0x5c40d4426f8476 0x6e605281b88353) (w 0x8a0c7c16f031d 0x26c085402383b2 0x2e604b80b88137 0x12085c1690459))) (q (q (w 0xad400241698566 0x29e16280a6800b 0xb020bbc2d902ed 0xb54161422d85aa) (w 0xad619682cc8567 0x5da0b4c32d02d1 0xc640024177865a 0x27e04f800e800b)) (q (w 0x3a052c0a5001d 0x2840074095812a 0x28e051800e8143 0x3a054c0a9001d) (w 0xe6400742c18716 0xb161ce800e8587 0x3a166c3a5001d 0xdb400742d58746)))))) (q (q (q (q (q (w 0xc661d0800e85b3 0x2d2007c33d001d 0x2c05a40098012 0x2d61c680b48017) (w 0x8c210dc4030435 0x5d40dc42318472 0x8e11e80228373 0x252052c1750149)) (q (w 0x59416040958712 0x5d620082c282cb 0xb1205ac4030169 0x1034166423d880e) (w 0xb0e20582d48583 0xc62162c37505b1 0xd1400742cd8812 0xb5617a82de801f))) (q (q (w 0x89216cc0090145 0x94416343198412 0xc6c0c3424f849e 0x6da128c3af0772) (w 0x11ac0ff42c785c2 0x9dc076827085c3 0x15c052427184e6 0x10c0e6432d80b6)) (q (w 0xb5616a81fe839b 0xcf600580090705 0xa920fec46103f9 0xc32131c263033e) (w 0x62c12081fb05f6 0x15c1c14345833e 0xadc14e436d80b6 0xa1c1088153056f)))) (q (q (q (w 0xe2611782ec86eb 0x62c11581dd04aa 0x2121c5c1cb033e 0x16c042438d805a) (w 0xe7608f828c8733 0x7ea1d0c13905ed 0xe7415742d785ae 0xee419e42a98552)) (q (w 0x1ac015807e867b 0xca6194822280ff 0x77208bc1170519 0x94c138439d8316) (w 0x6a4102425382fa 0x8040e78045040b 0x8060ad833c808b 0x9460bf818104a1))) (q (q (w 0xaaa138c1cb0739 0x46410043a384c2 0x61c13482a88403 0xaa6228822284d3) (w 0xefa167c2cf0135 0x60413743a5838e 0x10060e581de8773 0x9a2203c1cb03b9)) (q (w 0xb9418b4269842e 0xc5e02a808485cb 0xd02205c287056d 0x70c1e84451838a) (w 0x11ee06e814a88c3 0x7041a0810707b1 0x2c22c44898386 0x83415f448b87a6))))) (q (q (q (q (w 0x122e004848a891b 0x11b620381cb08d9 0x6ea247c0710105 0x1dc04044918072) (w 0x81c06e81a88927 0x104021814b035e 0x1dc01c803308b2 0xf1403b84930106)) (q (w 0x7440e644938752 0x78414282ba839b 0x22414c818b0506 0xa0c14c41d187aa) (w 0xb9c23a40898112 0x9240ef824b050b 0xa441ed82310396 0x4c40e881df8792))) (q (q (w 0x50406e84910796 0x6c00e835701f6 0x20c01f845900a6 0xea41e281e70792) (w 0x73402683cd079e 0x8940fa41d18926 0x77c04481d70046 0x52c07980dd0262)) (q (w 0x11040208357028e 0xcc22c807b031e 0x1340e681d10072 0xea41e281e70792) (w 0x8e1e68493079e 0x226111845f03f5 0x63e0c582c704e1 0x736019833708b1)))) (q (q (q (w 0x74601183a9078a 0x75e0e582e104e1 0x8e01181d10109 0x69a0e8c07308b1) (w 0x77e12f825d0362 0x7940e681e50109 0x8e01183c50752 0x9120e6c3d30915)) (q (w 0x4c4126829f08a6 0x75412981f683cb 0xbc22883d883ab 0xf54113822503aa) (w 0x1440db83cd0316 0x115c22c819f00b2 0xf5c1d4802b002e 0x9e068802680b3))) (q (q (w 0x10602080170145 0x346050809f01f5 0x5be0b781710379 0x21a0dec27507e1) (w 0x11520eac0750086 0xada0fac05b00ae 0x1e2118c28703de 0x97a023c06d008e)) (q (w 0x202036c25d0362 0xa4c1e0407980e2 0x10fc00482c08363 0x2405080f4848b) (w 0x926004809f016a 0x92e1f58009070d 0x212124c0b50491 0xa4602982538066))))))) (q (q (q (q (q (q (w 0xf8c1a181c50379 0xa660e582be837b 0xa32124c00b0491 0x76615782ab03b2) (w 0xa72157c0550101 0x6e40ef429d8552 0x33406580f4856f 0xafe09181448577)) (q (w 0xcaa163c2db05f1 0x21a06dc0fb01b6 0x70c1db42db8066 0x14c028845885c3) (w 0x742028c08100aa 0x1441d483c50522 0xd0c0e383e88657 0x71c1a143c987e2))) (q (q (w 0xcaa1e6c3f10687 0x2c415b4317862e 0x72c16a81b687ab 0xf941f983ed0316) (w 0x67c14b8293052a 0xf8c1f383d507de 0xac035807300ea 0x14418b832b0072)) (q (w 0x9ac0e282c280eb 0xdd4207815b0556 0xb14032840d03ce 0x94149804b051a) (w 0x5e40bd846900e2 0x3c0548387071e 0xcc017803900ea 0x4cc028812f062e)))) (q (q (q (w 0x961958055026a 0xf0c100826d0555 0x1940f382a706ea 0x4bc128804b051a) (w 0xf041b783af0162 0xec419f829305c2 0xd601a8015005a 0xcac02a81350266)) (q (w 0x1cc1c18307076a 0x9402883ab00e2 0x961958055010a 0x1d603983eb0015) (w 0x2a619e805504a5 0x67c168845d03fd 0x77c04682cd02c6 0xe407e800f071e))) (q (q (w 0x9240e5814d005e 0xa4c160814501f6 0x29404f8469058a 0xe44054821b0146) (w 0x92c03b8071052e 0x9405a833d00ea 0x4cc028806b025e 0x282012c32b026a)) (q (w 0x1d605a80750152 0x3641da8035062d 0x1d402a807700e2 0xcac0998135004a) (w 0xeaa003c00700a2 0xcac02a800704a6 0xeac09380da800f 0xcac099813500ea))))) (q (q (q (q (w 0x6f201ac051004a 0xeac01a802f0072 0x4d403a80e901ca 0x94028832b0266) (w 0x1cc06c8382806b 0x4cc03a8007006a 0x144012832b026a 0xcfc1d283b6800f)) (q (w 0xfa41068372804b 0xcc017800e806b 0x1460038136801f 0x1d610381af0351) (w 0x142054c29703a1 0xcc22c4051852e 0x3a603b814881b7 0x105207ec1c30691))) (q (q (w 0xa1c1a64127882e 0x1040a34133869e 0xbac20040418106 0x5160d9826e826b) (w 0x5e61d4829106ad 0x5e60bc838506ad 0x20a0d4c0730105 0x77a0d7c3a901b6)) (q (w 0x89c1e841b381ba 0x3e401183cb0912 0x21400d801d0376 0xea406d83a903a2) (w 0xcc07d401b835e 0x8e0d4801a803b 0x65c0cc813701a9 0x86410e8187044e)))) (q (q (q (w 0x1184056805f044a 0x55407880f3039a 0x5e40a3814b02b2 0x115c00d8073001a) (w 0xea4011802f0682 0x36e23c807481ab 0x4dc10b81970665 0x70c1e88225044e)) (q (w 0x3c407981cd015a 0x51c0a5815b02ae 0x1cc006817900be 0xbc1a084570036) (w 0x87a02fc3a90046 0xf6a09bc17d02fe 0xa8c114827b0506 0xc4419881fb04b2))) (q (q (w 0xb7c02c415585ea 0x8440e183d102aa 0xf3c08f8043033e 0xf5c06d815f0102) (w 0x53406b80dd01b2 0x6c03981470296 0xbc1a084570072 0x3541b883a90046)) (q (w 0x1cc193805f07ba 0x4dc112401b8036 0xaac0a282ac8047 0x29a02cc11d0087) (w 0x11cc1db405f8596 0x19e0038066814f 0xeca06ac1ed06b1 0xea41aa829703da)))))) (q (q (q (q (q (w 0x47e0f6835281b7 0xcc02d80bd003d 0x7a40f68362803f 0x10640f7835e826f) (w 0xa5c22a4137826e 0x5561858073028b 0x56604380f30295 0x7fa0bcc057021e)) (q (w 0x5f60cf822b058e 0x62c0be81b30811 0x2fc206823d0396 0x5bc1fb81d10526) (w 0x2a404f80a508aa 0x1ac03b846900e6 0x8e40dc409f816e 0x17602e81f4814b))) (q (q (w 0xe32054c00b05b1 0x8d4127405380a6 0x1161cd8044817f 0x2a20bfc1a704b5) (w 0xa0408b40a9816a 0x61e0e5848c822f 0x3020cbc19f031d 0xc92055c0ab052a)) (q (w 0x15c05040c180de 0x93414281e08333 0xbc04241a78316 0x15c02d80d08353) (w 0x15c04341af810a 0x6ee0cf82588373 0x9f20dec2a9053d 0x71420a41d18396)))) (q (q (q (w 0x43405441df869a 0x81e115831483eb 0x162083c10701ed 0xee41464059815e) (w 0x11da021c04303b2 0x2be0e5821103fa 0x10e02180ed03b1 0x51a076c1cb0689)) (q (w 0x16c1a9415782ae 0x2405041d980ae 0x8ac07641fd8016 0xf9c0cb83e481db) (w 0x65e1f783f307da 0xb141cb820d0729 0x2c0048396842f 0x2411e42198866))) (q (q (w 0x91210dc4350016 0xbc083421d8016 0x1c40208080820f 0x17e02f809a8083) (w 0xaaa10fc20b0545 0x9fa08ec11d0232 0x7a411142258456 0x52c073815e8453)) (q (w 0x3bc0af4235828e 0xde01b80fa81df 0x87205ac0b503f9 0x9c41dd41fd887e) (w 0x8761da83b10782 0x91604780930675 0xb0a016c02d00f9 0x2d2004c0090016))))) (q (q (q (q (w 0x2203ec0cf01ca 0x7bc1ac40098876 0xd601a83e6819f 0x3961ac81eb07c9) (w 0xe520f5c0c1070d 0x134160805d026a 0x1540ec413580ae 0x5560ed815483b3)) (q (w 0x5e202cc11900b1 0x70c093417980e6 0x662093c29d0266 0x604102413380b6) (w 0x60603a81cf03a6 0x5c09980a30295 0x11f40418081064a 0xa64160401780ee))) (q (q (w 0x884234821708aa 0xc6c0fb419980d6 0xf92011c023044e 0x8441b940d581aa) (w 0xa5411e41d387ce 0x454055812c83b7 0x10040c584288157 0x7b41b2411583c2)) (q (w 0x1416741e1883e 0x6f60de83e8800b 0x7be1c881e90431 0x920fbc0d90169) (w 0x1cc19240258442 0xdac23b8368840b 0x66210cc13102c2 0x5e4096422780e2)))) (q (q (q (w 0x3a0bcc10f00ae 0x2441a940938126 0x92e04883588493 0x212127c1790585) (w 0x29a049c0550126 0xf92053c221052e 0xd0a135c1e9052e 0x9b61f880550352)) (q (w 0x87e1058329043d 0x9be02a81a90791 0x21c1838073044d 0xec4018815506da) (w 0xd5404880250382 0x9420e8382804b 0x342012c293014e 0x3c0e0838f02de))) (q (q (w 0x1152007c205038e 0x7a409b800702f2 0x92018c2970442 0x1bc01a400f801e) (w 0x4cc0708467034a 0x3e407d81010142 0x12440c481e5016e 0x6f401781c107c6)) (q (w 0x8841ac8131079a 0x9bc1f6824d07c2 0x9600783ab0442 0xdca01ac26d019d) (w 0x23c157809300de 0xeac01a80250496 0x15c161400f801e 0x9419b82c2804b)))))))) (q (q (q (q (q (q (q (w 0x102007c00f07e2 0x43c050402582ba 0x66201ac149028e 0xb12020c071052e) (w 0xb0a05bc07300e2 0xabc1a940cf80e6 0x52a048c091064a 0x512068c0dd021e)) (q (w 0x57401a40e183d2 0x24e04982488203 0x2aa09bc05708cd 0x72c04440ab8226) (w 0x66c1e083b305e6 0x2260af826504b6 0xf0417982310785 0x40415783550262))) (q (q (w 0x39c06f80ab0112 0x29c01a814b029a 0x340878057052e 0x2261ae800f0706) (w 0x202053c1cb0449 0x86409340ab826a 0x21c2338331005e 0x37e11181350606)) (q (w 0x37c105832508b5 0x85a06fc031055e 0x2ae11080ab064a 0x45c11e83a30715) (w 0x102420683f7028e 0x5ec00683fb02de 0x37c055810102ba 0xa5c04480310112)))) (q (q (q (w 0x97c0b880a2801b 0x3406880dd0296 0x36149835d0112 0x1044043802f01f9) (w 0xe541da813700ae 0xc61d5800d801a 0x82c10f81610539 0x2261f983f5050e)) (q (w 0x21c1f1802b032d 0x7a41c3813700ae 0x28e006803107ca 0x21c1f1802b031d) (w 0x96c0cd813700ae 0xfb41c383f304ca 0x28c0f4835d0112 0x3c006803107ca))) (q (q (w 0x3d2007c293052e 0xf9a018c1050176 0x3600b800d001e 0x360068325070d) (w 0x38400680730082 0x3403b800d00e6 0xdca00bc387001f 0xf941f983e7030e)) (q (w 0x9ac035806f052e 0x5e007800d002e 0x3c00b84870019 0x3e048800d8526) (w 0x341d5808f016d 0xbc1224017801e 0x24c01f806f010a 0x3600b800d001e))))) (q (q (q (q (w 0x3e407d80cd03ed 0x5e0988374801f 0x12a01fc12b0295 0x5403280690236) (w 0x12e132817e8083 0x1961ac808b06e5 0x2261b0808b06f1 0x23e13b80d303f9)) (q (w 0x7fa048c0a50365 0x57a049c27f0742 0x48c0a540a3842a 0xba417a81fa814b) (w 0x9f4088805e8157 0x72c0ff405f84fe 0x63c03f81d6819b 0x3460e581e280ff))) (q (q (w 0x6ea06fc01b0789 0x46412740e18712 0x3e605e80bb0012 0x52a07ec0bd019d) (w 0x3e407380fd0252 0x50c090824e81f3 0x3f607c80bd01b2 0x50c079c0f3010d)) (q (w 0x2ec21d80fd03ea 0x3e605e80cf01f2 0x3d415d80eb0011 0x1fa004c0f90232) (w 0x4fc040407f833e 0x7416140098012 0x24096810f0276 0x8ac049400981f2)))) (q (q (q (w 0x110c0358447033e 0x11bc04382ff0826 0x43c1618033006e 0x3a421681cb0212) (w 0x112414b84210012 0x4b200ec0f90526 0x2407c801d057e 0x50416d82c2803b)) (q (w 0x1642254037821e 0xdfc216800f06ea 0x1c403b81ed0066 0x1c1b38147019e) (w 0x37401b812d025e 0x10ec14b8421003a 0x2407c82930892 0x15c02d82c28013))) (q (q (w 0x72c05540098012 0x7cc134401d880e 0x40c054403783e2 0x43401880f500b3) (w 0x24e0c580d08063 0x2d2054c0dd04b9 0x212055c0cb0226 0xea4039836d0906)) (q (w 0x120c04140b58756 0x2d404083a900ae 0x5bc0d740b58762 0x33e05a80df0072) (w 0x2140198205071d 0x37c05a80cf07c6 0x16c02b838e816b 0x2d606f80cf016a)))))) (q (q (q (q (q (w 0xcc067c05b010d 0x8041d540d180ee 0x3e60e180b481d7 0x2d207ec1c50169) (w 0x5f405a4101834e 0x8e14b80228207 0x99c13a807d04e5 0x6da025c04b00da)) (q (w 0xfd2036c1bb05ca 0x16203ec37302a6 0xac0db4059820a 0x5600a8084822f) (w 0x11da08cc18b040d 0x72c0fd845d065e 0xd1c0cf8293069a 0x54c1088341052e))) (q (q (w 0x6ac0d682548237 0x31c06182428247 0x31e019823c8187 0xeec040808500e6) (w 0x74420d412787da 0x8dc1198425087a 0x44401d80048253 0x15c02d82c48077)) (q (w 0xdbc00b8354826b 0x4de14a80de802f 0xeac038836d0101 0x20c01983868287) (w 0x51601983988107 0xe1a037c06f070e 0x1be03781b9019e 0xf14037803303d5)))) (q (q (q (w 0x123a0a4c07900df 0x78c17682e3022e 0xb34160819f0396 0x1740d982930316) (w 0x13402b805b065a 0x1bc05a81b50292 0x6c037411783f2 0x123c06080c68037)) (q (w 0x4dc037801b022e 0x30c07f81628037 0x4e408d804700be 0x41c15e82b30572) (w 0x38c17e82f905ee 0x7ec152800901ae 0x54c10882630562 0x2d40cf822b0116))) (q (q (w 0x2d40f6807e808f 0xb040e5804680bf 0x5d40d98293059a 0xcb402e81d9012a) (w 0x2d40da81f9047a 0x4d402d8057026e 0xbec0fd40478036 0x29c0e5819f0642)) (q (w 0x8f422a82c1059a 0x4b2037c109021e 0x52c11a811301e6 0xa4c1ae81b300de) (w 0xa5c05a81b503f2 0xa4c05782c080df 0x1bc035807308aa 0xa8414b801b026e))))) (q (q (q (q (w 0x94c0a98211008e 0xabc1a8406f808e 0xe040d9837d00be 0x6d40fc829306ba) (w 0x2d41bd829706ee 0x17c12980b680bf 0x6c09b804700de 0xa4c1e2404781be)) (q (w 0xb9c13883f300bf 0x74c03282230602 0xfb41f281f90036 0xa5c07280b5026e) (w 0x8a032c047078a 0xf1400d81f90542 0x8e023806507d2 0xf92032c3250105))) (q (q (w 0x11fc1f98297015e 0x1f4011805500be 0x6c02383c506e6 0x1ac057401b8542) (w 0xdbc14b82af0766 0xa8414983c108e2 0x5a011c01b0752 0x5e00d802301b6)) (q (w 0x6c00b81b10751 0x6c0a183a8802f 0x6ec1cf4017802e 0x77a00dc099013a) (w 0xd2011c039005e 0xe61ed80cf081a 0x11e09881ed0201 0xf6c0998023010d)))) (q (q (q (w 0xfcc0a5840d0782 0x17e01982c08047 0x13402a804706d1 0xa54222805f010e) (w 0xf6c14b810f0846 0x8e01183f30782 0xf6c160805f0731 0x11e1f980730782)) (q (w 0x3c404740238046 0x5e40ea80e70226 0xa3c03a81810296 0x6d42268017085e) (w 0x11241ed8297016a 0xfcc1e0847b0046 0x2ec18f812c80df 0x56c09981fd020a))) (q (q (w 0x1bc0ab81470296 0x8c22483db081a 0x6ba037c3c107e6 0xf6c037807300be) (w 0x1be1f9840d0782 0x16401c813b01ed 0x10fc087810d00be 0x1124023806f07e6)) (q (w 0x8e1e083db0046 0x80a01cc1ed06c1 0xa4c01140478426 0x16613c828c8047) (w 0xd7202fc279039d 0x9e4022406f84f2 0x10e13c8042808b 0x60203ec2790439))))))) (q (q (q (q (q (q (w 0x9e401b408384f2 0x23e13c8128806f 0x2661e180170769 0x7a41148465080d) (w 0x444002409d841a 0xb340cf838e800b 0x1ac0398469019a 0x2de10983fe815f)) (q (w 0x34402280a30069 0x8c14b833d0152 0xfac0da842700ee 0xe9c05a801707a6) (w 0x2c405682390166 0x100c11d81850306 0x7414d82d6806b 0x3b40e5822b033e))) (q (q (w 0x86c1c884390316 0x8c14a829702fe 0x2cc05a83d3036a 0x60c05880ad0472) (w 0x109c1ff82090476 0x1fa00ec035016e 0x16c068842703de 0x86c1c88439001a)) (q (w 0x8c14a82970152 0x2d41f581cd067a 0x8e4059801d0866 0x7611d80b1015a) (w 0x7415b400b8016 0x3e00e800e806b 0x2aa018c01d0061 0x7401b4045803a)))) (q (q (q (w 0x7600e804a806f 0x592025c023078d 0xf7c1d6841d0522 0xb2415a809a8147) (w 0x9fc06280b90516 0xc74123844f04fa 0x77417682e90572 0xfe4051835b03da)) (q (w 0x5b40b38405052e 0xf1c0b580030002 0x61e382950096 0xe1df800907e1) (w 0xf140328145090d 0x16c1c340098756 0x12e1e2808500ae 0xa5c0f3806701a9))) (q (q (w 0xcc1c3803d00f6 0xeac1e280650096 0x62c18c846c807b 0x341f4803d0046) (w 0x12c019829507da 0xeac05a806500d6 0xf9c1e2829707ca 0x82420540098012)) (q (w 0xf60e28002801b 0x3a412e804701dd 0x2405a81b5006a 0xf0c238800c808f) (w 0x360048195066a 0x3404c801d0079 0x16402f80470276 0xedc086825100f2))))) (q (q (q (q (w 0xcfc00c80f9025a 0x240da802d010e 0xa5403780b5052e 0x4c406d838306da) (w 0xab2006c02306aa 0xb9c10483230902 0xd403e846d027e 0x1ac03b8099076a)) (q (w 0xd5406d8131001a 0xecc0c58009036a 0x2d414a83bb052e 0x104042400d8046) (w 0x2741db8251006e 0x2641d7836f011a 0x2404c8025076a 0x1dc1574019875e))) (q (q (w 0x34029833f0032 0xa5c1d9818b0012 0x8c05a82950776 0x20a006c38306da) (w 0x2405a81b500ee 0x36c00a80688033 0x641da807f03ce 0xdb41c1800d077a)) (q (w 0xa5c1d980b50046 0x2410282950776 0x3d40188042801b 0x116c0868141027a) (w 0x27c0488017025a 0xcc040807708d2 0x340bc80b5036a 0x5604280230012)))) (q (q (q (w 0xff408a822b01c1 0x8f408f8083059a 0xfc06b80a100ba 0xa5405a81b508f6) (w 0x240068179052e 0x8c02a805b009a 0xb3200bc0150256 0x47c04881d7033e)) (q (w 0x1dc234805d047a 0x154011801700d6 0x340bc801500b6 0x2405a81b5052a) (w 0x24c23580ae801b 0x1ec23482ff0046 0x6d4026805b024a 0x56004800d016a))) (q (q (w 0x4c014804f0009 0x6ec0f180a704fa 0x8bc2318139036e 0x8ac17c82f705c6) (w 0xb3405781cb033e 0x6d4234809506a6 0x2d40c5800900e6 0xa401d40058002)) (q (w 0x6ec05381b704fa 0x2d40c5819f0456 0x782009c0010396 0x5e006800700a2) (w 0xb8c11781390025 0x33404b82f905ee 0x2d40c5819f0206 0x9c00f40138396)))))) (q (q (q (q (q (w 0x42c0c881a9031a 0x13c23681d7041e 0xe7c1b2837d002e 0x1ac0288013086e) (w 0x4400a818b00e2 0x8fc03781b3000a 0x2d40da800900ee 0xd2a009c00d000e)) (q (w 0xdf400b80210352 0x6740cf81a106ca 0xc7400d81ff011e 0xba4116822f05ea) (w 0x4c04982f105da 0x1ac028812f0396 0x1bc0d9801500e2 0x6d40048077047e))) (q (q (w 0x40068007016a 0xb2409181768027 0x32402481930172 0x18c03082470482) (w 0xbb411682b9045e 0x62c11f811505e2 0x5e000822b016a 0x1dc00680070071)) (q (w 0xcc24240198012 0xa2405f401b817a 0x95c18982d3053e 0x3ec08e80d704c2) (w 0x54c0a88431001e 0x6c0df8163029e 0x4bc05a81a90692 0x2405e8033001a)))) (q (q (q (w 0x4215822b0726 0x6dc01482588037 0x2e416481690346 0xc3c1238241018a) (w 0x6c16882dd0612 0x8ac00c8017009e 0xde41b080890856 0x440098393084a)) (q (w 0x6d403781b3000a 0x1dc0068007025e 0x62c11f800900e2 0x8c0008015016a) (w 0x61c10483048003 0x22c05a818b08da 0x16006800706aa 0x3400381ed06a9))) (q (q (w 0xed41b78023000a 0x1c403b806b0002 0xa5409340018012 0x1cc0ed400580b6) (w 0x600080050012 0xecc22a805d04a5 0x14400480730002 0xc9422a4001801a)) (q (w 0x1441d981450002 0x67c0364005801a 0x62c03a83950023 0xb3411e81730456) (w 0x405a81b50142 0x2d2009c0d7000a 0x9dc00140118022 0x2d41a581c5002b))))) (q (q (q (w 0x5c1158010802f 0x4605a80050316 0x441a480fd0029 0xc34177839c8023) (w 0xd2c19c811903da 0x72413b800301fa 0x2d40da801100ea 0xbc0158005000e)) (q (w 0x24089800b01a6 0x15c093800d0002 0xac07881370026 0x37406c814501ae) (w 0x22001c0230012 0x3c000800d0226 0xe00680090006 0xc1b680010101))) (q (q (w 0x160a580088007 0x3400480030149 0x4840ac40038002 0x240068003024a) (w 0x3ac0a340078002 0x48406580010012 0x2e003800d0006 0x26414780e70089)) (w 0x48400380050016 0x2400680010006 0x1be 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871527 : (runProg 5 (evenMask 217) (s1871527,get4 s1871527 0) p1871527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h40 h55 h59 h60 h61 h69 h79 h80 h95 h96 h111 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2323 u111 111) u125 125),Z4089,(R u1 Z11 1)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u123 Z2942 123),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1211,Z3758,Z1211,Z1211⟩,⟨(R u98 Z1739 98),Z3958,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z146,Z2435,Z4120,Z146⟩,⟨(R u82 (R u65 Z862 65) 82),Z3177,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1369,Z3840,Z1369,Z1369⟩,⟨Z1867,Z4008,Z1867,Z1867⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2615 u55 55) u59 59),Z4152,(R u65 Z446 65)⟩,⟨Z966,Z3439,Z966,Z966⟩,⟨Z1490,(R Z3901 u27 27),Z1490,Z1490⟩,⟨(R u40 Z2019 40),(R Z4031 u23 23),(R u40 Z2019 40),(R u40 Z2019 40)⟩⟩,⟨⟨Z588,Z2753,Z588,Z588⟩,⟨(R Z1074 u69 69),Z3683,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3930,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨(R (R Z2195 u47 47) u59 59),(R Z4052 u29 29),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2329,Z4094,(R u65 Z26 65)⟩,⟨Z788,(R u60 Z2968 60),Z788,Z788⟩,⟨Z1235,Z3784,Z1235,Z1235⟩,⟨Z1746,Z3990,Z1746,Z1746⟩⟩,⟨⟨(R u1 Z206 1),Z2488,Z4127,(R u1 Z206 1)⟩,⟨(R u82 Z902 82),(R (R Z3224 u125 125) u128 128),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u123 Z1382 123),Z3863,(R u123 Z1382 123),(R u123 Z1382 123)⟩,⟨(R Z1901 u69 69),(R (R Z4017 u23 23) u27 27),(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨Z472,(R Z2643 u119 119),Z4162,Z472⟩,⟨(R u18 Z986 18),Z3500,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3908,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2064,(R Z4037 u27 27),Z2064,Z2064⟩⟩,⟨⟨(R Z616 u80 80),Z2787,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u82 Z1109 82),Z3718,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3937,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u60 Z2229 60),(R Z4056 u29 29),(R u60 Z2229 60),(R u60 Z2229 60)⟩⟩⟩,⟨⟨⟨Z88,Z2339,Z4104,Z88⟩,⟨(R u32 Z796 32),(R u127 (R u123 Z3055 123) 127),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u18 Z1297 18),Z3803,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1799,Z3996,Z1799,Z1799⟩⟩,⟨⟨(R u79 Z335 79),Z2539,Z4132,(R u79 Z335 79)⟩,⟨(R u82 Z912 82),Z3317,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z3874,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u98 Z1937 98),(R Z4022 u23 23),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u79 Z539 79),(R u60 Z2656 60),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u82 Z1010 82),Z3614,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u32 Z1514 32),Z3918,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u98 Z2145 98),(R Z4041 u27 27),(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R u79 Z647 79),Z2804,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1158,Z3724,Z1158,Z1158⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3944 u27 27),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2262,(R Z4061 u29 29),Z2262,Z2262⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2368,Z4115,(R u65 Z126 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u123 Z3068 123) u124 124),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1325 82),Z3823,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1840 98),Z4003,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 (R u82 Z2577 82) 98),Z4144,(R u79 Z346 79)⟩,⟨(R (R Z938 u23 23) u27 27),Z3335,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R (R Z1445 u96 96) u124 124),Z3895,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z4027 u23 23),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z2726 u55 55) u61 61),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1051,Z3633,Z1051,Z1051⟩,⟨Z1534,(R Z3924 u29 29),Z1534,Z1534⟩,⟨(R u98 Z2160 98),(R Z4046 u27 27),(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨Z694,Z2912,Z694,Z694⟩,⟨(R (R Z1180 u95 95) u119 119),Z3738,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1730 98),Z3951,(R u98 Z1730 98),(R u98 Z1730 98)⟩,⟨Z2276,Z4081,Z2276,Z2276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2325 u111 111) u125 125),Z4090,(R u1 Z16 1)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z2963 u125 125),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1212,Z3759,Z1212,Z1212⟩,⟨(R u98 Z1740 98),(R Z3982 u23 23),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z159,(R (R Z2458 u47 47) u64 64),Z4121,Z159⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z3200 u61 61) u64 64),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u123 Z1371 123),Z3858,(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨Z1868,Z4010,Z1868,Z1868⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2616 u55 55) u59 59),Z4154,(R u65 Z447 65)⟩,⟨(R u18 Z972 18),Z3458,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1494 u95 95),(R Z3902 u29 29),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u40 Z2020 40),(R Z4033 u23 23),(R u40 Z2020 40),(R u40 Z2020 40)⟩⟩,⟨⟨Z590,Z2755,Z590,Z590⟩,⟨(R u18 Z1083 18),Z3684,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3931,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2196 u47 47) u59 59),(R Z4053 u29 29),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2332,Z4096,(R u65 Z31 65)⟩,⟨(R u32 Z789 32),(R u60 Z2969 60),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3789,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z1763,Z3991,Z1763,Z1763⟩⟩,⟨⟨Z300,Z2499,Z4128,Z300⟩,⟨(R u82 Z907 82),(R (R Z3225 u125 125) u128 128),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u123 Z1383 123),Z3866,(R u123 Z1383 123),(R u123 Z1383 123)⟩,⟨(R u40 (R u34 Z1906 34) 40),(R (R Z4018 u23 23) u29 29),(R u40 (R u34 Z1906 34) 40),(R u40 (R u34 Z1906 34) 40)⟩⟩,⟨⟨(R Z510 u66 66),Z2647,Z4164,(R Z510 u66 66)⟩,⟨(R u82 Z998 82),Z3553,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3913,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2076,(R Z4038 u27 27),Z2076,Z2076⟩⟩,⟨⟨Z618,Z2794,Z618,Z618⟩,⟨(R u82 Z1113 82),Z3719,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3939,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2230,(R Z4058 u29 29),Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2358,Z4110,(R u1 Z99 1)⟩,⟨(R u32 Z797 32),(R u127 (R u123 Z3057 123) 127),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u82 Z1316 82),Z3805,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1815 34),Z3997,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u18 Z2551 18) 34),Z4134,(R u79 Z343 79)⟩,⟨(R u82 Z914 82),Z3319,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1423,Z3875,Z1423,Z1423⟩,⟨(R u98 Z1948 98),(R Z4023 u23 23),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u79 Z543 79),Z2679,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u82 Z1011 82),Z3619,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u32 Z1516 32),Z3921,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u98 Z2148 98),(R Z4043 u27 27),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z2906 u104 104) u119 119) u128 128),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1167,Z3733,Z1167,Z1167⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3945 u29 29),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2267,(R Z4062 u29 29),Z2267,Z2267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2369,Z4116,(R u65 Z128 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u60 Z3085 60),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1328 82),Z3830,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1852,Z4004,Z1852,Z1852⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u82 Z2586 82) 98),Z4146,(R u1 Z420 1)⟩,⟨Z948,Z3337,Z948,Z948⟩,⟨Z1478,Z3896,Z1478,Z1478⟩,⟨(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z4028 u23 23),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2747 u119 119) u125 125),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1053,Z3639,Z1053,Z1053⟩,⟨Z1535,Z3926,Z1535,Z1535⟩,⟨Z2170,(R Z4047 u27 27),Z2170,Z2170⟩⟩,⟨⟨(R u79 Z761 79),Z2920,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3739,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1732 98),Z3955,(R u98 Z1732 98),(R u98 Z1732 98)⟩,⟨(R (R Z2297 u47 47) u61 61),Z4082,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2326 u111 111) u125 125),Z4091,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2965,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1215,Z3760,Z1215,Z1215⟩,⟨(R u98 Z1742 98),(R Z3984 u27 27),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z4125,(R Z190 u66 66)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z3201 u61 61) u64 64),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1375,Z3860,Z1375,Z1375⟩,⟨Z1892,Z4012,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2619 u55 55) u59 59),Z4155,(R u65 Z450 65)⟩,⟨(R u18 Z974 18),Z3488,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3905,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u40 Z2021 40),(R (R Z4034 u27 27) u29 29),(R u40 Z2021 40),(R u40 Z2021 40)⟩⟩,⟨⟨(R Z613 u80 80),Z2781,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u82 Z1103 82),Z3686,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1659,Z3935,Z1659,Z1659⟩,⟨(R u123 Z2206 123),(R Z4054 u29 29),(R u123 Z2206 123),(R u123 Z2206 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2333,Z4098,(R u65 Z32 65)⟩,⟨(R u32 Z791 32),(R Z3015 u124 124),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1262,Z3791,Z1262,Z1262⟩,⟨Z1793,Z3992,Z1793,Z1793⟩⟩,⟨⟨(R u79 Z331 79),Z2537,Z4129,(R u79 Z331 79)⟩,⟨(R u82 Z909 82),(R (R Z3226 u125 125) u128 128),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1388 u95 95),Z3868,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u40 (R u34 Z1917 34) 40),(R Z4020 u23 23),(R u40 (R u34 Z1917 34) 40),(R u40 (R u34 Z1917 34) 40)⟩⟩,⟨⟨Z512,(R u60 Z2652 60),Z4166,Z512⟩,⟨(R u82 Z1007 82),Z3555,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1500,Z3915,Z1500,Z1500⟩,⟨Z2112,(R Z4039 u27 27),Z2112,Z2112⟩⟩,⟨⟨Z625,Z2799,Z625,Z625⟩,⟨(R u82 Z1115 82),Z3721,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3942,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R u60 Z2233 60),(R Z4059 u29 29),(R u60 Z2233 60),(R u60 Z2233 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2359,Z4111,(R u65 Z115 65)⟩,⟨Z830,(R u127 (R u123 Z3062 123) 127),Z830,Z830⟩,⟨(R u82 Z1319 82),Z3806,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z3998,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R u18 Z2557 18) 34),Z4142,(R u79 Z344 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3323,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1428,Z3876,Z1428,Z1428⟩,⟨Z1958,(R Z4024 u23 23),Z1958,Z1958⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2721 u55 55) u61 61),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1021,Z3620,Z1021,Z1021⟩,⟨Z1532,(R Z3922 u23 23),Z1532,Z1532⟩,⟨(R u98 Z2154 98),(R Z4044 u27 27),(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z2909 u104 104) u119 119) u128 128),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3735,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3948,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2272 u124 124),(R Z4064 u29 29),(R Z2272 u124 124),(R Z2272 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2370,Z4117,(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1329 82),Z3835,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1854,Z4006,Z1854,Z1854⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u82 Z2587 82) 98),Z4147,(R u65 Z437 65)⟩,⟨Z960,Z3339,Z960,Z960⟩,⟨Z1479,Z3899,Z1479,Z1479⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4029 u23 23),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2748 u119 119) u125 125),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1064,Z3680,Z1064,Z1064⟩,⟨Z1536,Z3927,Z1536,Z1536⟩,⟨(R (R Z2191 u47 47) u59 59),(R Z4049 u27 27),(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2933 u59 59) u61 61),(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1182,Z3741,Z1182,Z1182⟩,⟨(R u98 Z1735 98),Z3956,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R Z2299 u47 47) u61 61),Z4084,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2328 u111 111) u125 125),Z4092,(R u65 Z25 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u60 Z2966 60),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1218,Z3763,Z1218,Z1218⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z3986 u29 29),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R Z193 u66 66),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4126,(R Z193 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3222,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u123 Z1376 123),Z3861,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R Z1900 u69 69),Z4016,(R Z1900 u69 69),(R Z1900 u69 69)⟩⟩,⟨⟨Z460,(R (R Z2620 u55 55) u59 59),Z4158,Z460⟩,⟨(R u18 Z985 18),Z3495,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3907,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u40 Z2031 40),(R Z4036 u27 27),(R u40 Z2031 40),(R u40 Z2031 40)⟩⟩,⟨⟨(R Z614 u80 80),Z2782,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u82 Z1107 82),Z3716,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3936,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2223,(R Z4055 u29 29),Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z2336,Z4102,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u32 Z793 32),(R Z3017 u124 124),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1273,Z3801,Z1273,Z1273⟩,⟨Z1794,Z3994,Z1794,Z1794⟩⟩,⟨⟨(R u79 Z334 79),Z2538,Z4130,(R u79 Z334 79)⟩,⟨(R u82 Z910 82),(R (R Z3227 u125 125) u128 128),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1394,Z3873,Z1394,Z1394⟩,⟨(R u98 Z1936 98),(R Z4021 u23 23),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z516,(R u60 Z2655 60),Z516,Z516⟩,⟨(R u82 Z1009 82),Z3559,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u32 Z1512 32),Z3917,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2114,(R Z4040 u27 27),Z2114,Z2114⟩⟩,⟨⟨(R u79 Z645 79),Z2802,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u82 Z1120 82),Z3722,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3943 u23 23),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u60 Z2242 60),(R Z4060 u29 29),(R u60 Z2242 60),(R u60 Z2242 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2367,Z4113,(R u65 Z125 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u127 (R u123 Z3063 123) 127),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1323 82),Z3808,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1839 98),Z4000,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z345,(R u34 (R u18 Z2561 18) 34),Z4143,Z345⟩,⟨Z917,Z3333,Z917,Z917⟩,⟨(R (R Z1443 u96 96) u124 124),Z3881,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4025 u23 23),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z2722 u55 55) u61 61),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1023,Z3632,Z1023,Z1023⟩,⟨Z1533,(R Z3923 u27 27),Z1533,Z1533⟩,⟨(R u98 Z2157 98),(R Z4045 u27 27),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z2910 u104 104) u119 119) u128 128),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3737,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3950,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R Z2273 u124 124),Z4080,(R Z2273 u124 124),(R Z2273 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z2380,Z4119,Z139⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1332 82),Z3837,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1866,Z4007,Z1866,Z1866⟩⟩,⟨⟨(R u65 Z443 65),Z2594,Z4148,(R u65 Z443 65)⟩,⟨Z961,Z3341,Z961,Z961⟩,⟨Z1481,(R Z3900 u23 23),Z1481,Z1481⟩,⟨(R u40 Z2015 40),(R Z4030 u23 23),(R u40 Z2015 40),(R u40 Z2015 40)⟩⟩,⟨⟨Z565,(R (R Z2752 u119 119) u125 125),Z565,Z565⟩,⟨(R Z1072 u69 69),Z3682,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1552 u96 96),Z3929,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R (R Z2193 u47 47) u59 59),(R Z4051 u29 29),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2938 u59 59) u61 61),(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u32 Z1199 32),Z3756,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z1736 98),Z3957,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨(R (R Z2302 u47 47) u61 61),Z4086,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871527 ok1871527)
