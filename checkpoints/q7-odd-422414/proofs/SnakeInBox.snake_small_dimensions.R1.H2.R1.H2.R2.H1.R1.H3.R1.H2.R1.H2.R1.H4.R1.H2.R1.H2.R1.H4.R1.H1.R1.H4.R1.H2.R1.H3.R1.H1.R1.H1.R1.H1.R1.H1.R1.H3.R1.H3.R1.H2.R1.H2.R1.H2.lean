import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63228026216531) (lf 16912449560) (lf 9518817198302440800262)) (node (lf 811043) (lf 63229100089443) (lf 16107044931) (lf 811043)) (node (lf 63225878470707) (lf 1990771) (lf 63225878470707) (lf 63225878470707)) (node (lf 175925887434800) (lf 3506491) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 10403045515) (lf 14832836821) (lf 13825761358) (lf 10403045515)) (node (lf 127005338443943) (lf 127558852821190) (lf 131955757547606) (lf 127005338443943)) (node (lf 12685058197) (lf 139104933028021) (lf 12685058197) (lf 12685058197)) (node (lf 118211393151111) (lf 3391835) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 10403111059) (lf 118211594469526) (lf 15436464230) (lf 10403111059)) (node (lf 10994736873683535806474) (lf 9150666052578913616040) (lf 136354877866086) (lf 10994736873683535806474)) (node (lf 8120639543) (lf 2072819) (lf 8120639543) (lf 8120639543)) (node (lf 120410416455883) (lf 3252619) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 118209782145159) (lf 14832853203) (lf 136351656640566) (lf 118209782145159)) (node (lf 97318524510351) (lf 1135039063399366828) (lf 97318524510351) (lf 97318524510351)) (node (lf 12685107379) (lf 1139544861982818492) (lf 12685107379) (lf 12685107379)) (node (lf 114912858300615) (lf 868368) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 1204363) (lf 133605361361107) (lf 548892) (lf 1204363)) (node (lf 1859747) (lf 827491) (lf 119860592590926) (lf 1859747)) (node (lf 102816485367955) (lf 1666395641519685682) (lf 102816485367955) (lf 102816485367955)) (node (lf 811075) (lf 3408193) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 1761367) (lf 868387) (lf 13624369291)) (node (lf 127005338427527) (lf 127008761233574) (lf 126458467762266) (lf 127005338427527)) (node (lf 1396146674501828646) (lf 9298262528114529304756) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1035945575462789254) (lf 3318163) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 14161436819) (lf 14564384981) (lf 16644423800) (lf 14161436819)) (node (lf 837765199746654370) (lf 59930565173323) (lf 16643981418) (lf 837765199746654370)) (node (lf 136901614297257) (lf 1990843) (lf 136901614297257) (lf 136901614297257)) (node (lf 119860593524939) (lf 3449251) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 50031738724379) (lf 1810525) (lf 117660227125306) (lf 50031738724379)) (node (lf 96768768688270) (lf 925799) (lf 96768768688270) (lf 96768768688270)) (node (lf 846779546229620890) (lf 3547567) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 114363102478478) (lf 12214255640) (lf 114363102478478) (lf 114363102478478)))) (node (node (node (lf 10134610055) (lf 1089988771796639890) (lf 868380) (lf 10134610055)) (node (lf 1482921) (lf 1876195) (lf 131955220676686) (lf 1482921)) (node (lf 8929043885775664726162) (lf 1099011914909499570) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876169) (lf 3178821) (lf 1876169) (lf 1876169))) (node (node (lf 13892706443) (lf 1540278906820018198) (lf 16644333688) (lf 13892706443)) (node (lf 7046832169) (lf 132506789404873) (lf 15436914790) (lf 7046832169)) (node (lf 101717107957911) (lf 1693419988130136120) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564270279) (lf 3359083) (lf 14564270279) (lf 14564270279))) (node (node (lf 47832447000599) (lf 136903762043081) (lf 113261912113206) (lf 47832447000599)) (node (lf 7315267629) (lf 13355929156955920744490) (lf 138554572243056) (lf 7315267629)) (node (lf 136351858458792) (lf 68727329235005) (lf 136351858458792) (lf 136351858458792)) (node (lf 7315628109) (lf 3219847) (lf 7315628109) (lf 7315628109))) (node (node (lf 14698111115) (lf 16980353243) (lf 133053390143546) (lf 14698111115)) (node (lf 7583703057) (lf 843855) (lf 7583703057) (lf 7583703057)) (node (lf 68723570860061) (lf 3195173) (lf 68723570860061) (lf 68723570860061)) (node (lf 132505178595533) (lf 14362001432) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 13355901063) (lf 7852433491) (lf 16912449564) (lf 13355901063)) (node (lf 1876149) (lf 1892455) (lf 119861129461846) (lf 1876149)) (node (lf 12685058227) (lf 139104933028083) (lf 12685058227) (lf 12685058227)) (node (lf 1630279) (lf 3408215) (lf 1630279) (lf 1630279))) (node (node (lf 113811198697607) (lf 118211661586583) (lf 13825851470) (lf 113811198697607)) (node (lf 12416589993) (lf 136905372803273) (lf 16644874360) (lf 12416589993)) (node (lf 101167352037526) (lf 136905574121688) (lf 101167352037526) (lf 101167352037526)) (node (lf 15638143177) (lf 3391859) (lf 15638143177) (lf 15638143177))) (node (node (lf 118209782145171) (lf 51133398212635) (lf 126456051843126) (lf 118209782145171)) (node (lf 12685025453) (lf 110016382146554406048989228) (lf 12685025453) (lf 12685025453)) (node (lf 1414163272303001642) (lf 1711436585126035516) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 14832771277) (lf 3441021) (lf 14832771277) (lf 14832771277))) (node (node (lf 1237135) (lf 1810641) (lf 14362001475) (lf 1237135)) (node (lf 131953275027628) (lf 132506990739664) (lf 131953275027628) (lf 131953275027628)) (node (lf 175925887434800) (lf 3506487) (lf 175925887434800) (lf 175925887434800)) (node (lf 16174948557) (lf 868376) (lf 16174948557) (lf 16174948557))))) (node (node (node (node (lf 1138823) (lf 120410953392339) (lf 1425436) (lf 1138823)) (node (lf 1368227) (lf 106993846205060452603936802) (lf 16643981379) (lf 1368227)) (node (lf 102816619602099) (lf 64329148424243) (lf 102816619602099) (lf 102816619602099)) (node (lf 581699) (lf 3522875) (lf 581699) (lf 581699))) (node (node (lf 11476787339) (lf 16443449557) (lf 14362632278) (lf 11476787339)) (node (lf 127005875314855) (lf 127558852821158) (lf 133055269191766) (lf 127005875314855)) (node (lf 16443220149) (lf 136905641074869) (lf 16443220149) (lf 16443220149)) (node (lf 127007486173319) (lf 3440987) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 12013723795) (lf 1777753) (lf 1425514) (lf 12013723795)) (node (lf 102816082665643) (lf 7315742819) (lf 138553901154406) (lf 102816082665643)) (node (lf 66524279136281) (lf 2072795) (lf 66524279136281) (lf 66524279136281)) (node (lf 113813212455051) (lf 3375481) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 963870385950048390) (lf 14832853195) (lf 138550679928886) (lf 963870385950048390)) (node (lf 97318524477583) (lf 1080994217999302828) (lf 97318524477583) (lf 97318524477583)) (node (lf 12685107371) (lf 3162371) (lf 12685107371) (lf 12685107371)) (node (lf 114912858267791) (lf 16241278992) (lf 114912858267791) (lf 114912858267791)))) (node (node (node (lf 1335435) (lf 133604958691475) (lf 13825064988) (lf 1335435)) (node (lf 10773348927599370633250) (lf 860261) (lf 15369617486) (lf 10773348927599370633250)) (node (lf 102816619585683) (lf 1666395090623021106) (lf 102816619585683) (lf 102816619585683)) (node (lf 11953940565911115726914) (lf 3440961) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 13624500363) (lf 1540279456911474758) (lf 1335402) (lf 13624500363)) (node (lf 127005875298439) (lf 1908841) (lf 14630600794) (lf 127005875298439)) (node (lf 1396146674501828630) (lf 2039929) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 4899528713) (lf 3514795) (lf 4899528713) (lf 4899528713))) (node (node (lf 7748434236364146507923) (lf 136903762043093) (lf 16912859260) (lf 7748434236364146507923)) (node (lf 783720904639398026) (lf 59930564976683) (lf 16912449642) (lf 783720904639398026)) (node (lf 101717040857256) (lf 1794235) (lf 101717040857256) (lf 101717040857256)) (node (lf 113263389532298) (lf 3506553) (lf 113263389532298) (lf 113263389532298))) (node (node (lf 12550627475) (lf 68725718605853) (lf 126456320278586) (lf 12550627475)) (node (lf 96768768655502) (lf 925775) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 3383707) (lf 1548349) (lf 1548349)) (node (lf 114363102445710) (lf 12482723864) (lf 114363102445710) (lf 114363102445710)))) (node (node (node (lf 11208351879) (lf 1089990970819895442) (lf 16107044892) (lf 11208351879)) (node (lf 1876137) (lf 1908965) (lf 133054732320846) (lf 1876137)) (node (lf 8929061900174174208146) (lf 2007157) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745101) (lf 3293509) (lf 1745101) (lf 1745101))) (node (node (lf 113811198697611) (lf 119311441748167) (lf 12215238710) (lf 113811198697611)) (node (lf 11879653543) (lf 132506789404841) (lf 1876074) (lf 11879653543)) (node (lf 100617327796375) (lf 1693419987324829752) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638012103) (lf 3244397) (lf 15638012103) (lf 15638012103))) (node (node (lf 47832446984199) (lf 16711885013) (lf 117659958689846) (lf 47832446984199)) (node (lf 11879686315) (lf 1941613) (lf 138555109113976) (lf 11879686315)) (node (lf 1531963) (lf 1711436585663037532) (lf 1531963) (lf 1531963)) (node (lf 14027432139) (lf 3375485) (lf 14027432139) (lf 14027432139))) (node (node (lf 14698373275) (lf 16980353237) (lf 136351925076026) (lf 14698373275)) (node (lf 132503030849709) (lf 1974385) (lf 132503030849709) (lf 132503030849709)) (node (lf 8389107741) (lf 3326251) (lf 8389107741) (lf 8389107741)) (node (lf 14027448521) (lf 14630469656) (lf 14027448521) (lf 14027448521)))) (node (node (node (lf 13356032135) (lf 14564368595) (lf 1425571) (lf 13356032135)) (node (lf 1026919682631073954) (lf 128108608643271) (lf 15369683030) (lf 1026919682631073954)) (node (lf 16443154611) (lf 136905641320661) (lf 16443154611) (lf 16443154611)) (node (lf 127007486189767) (lf 3490135) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 13892968591) (lf 118761685926086) (lf 14362722390) (lf 13892968591)) (node (lf 15637815465) (lf 136905372803241) (lf 15435907174) (lf 15637815465)) (node (lf 100617260679318) (lf 136905574121656) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663051) (lf 3506547) (lf 1663051) (lf 1663051))) (node (node (lf 12282159239) (lf 1558296054712647754) (lf 12214681654) (lf 12282159239)) (node (lf 15906250925) (lf 139104396091597) (lf 15906250925) (lf 15906250925)) (node (lf 1414163272303001626) (lf 16980549869) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15906513101) (lf 3539325) (lf 15906513101) (lf 15906513101))) (node (node (lf 10335993998) (lf 1777873) (lf 14630469699) (lf 10335993998)) (node (lf 131953275027624) (lf 132506990739632) (lf 131953275027624) (lf 131953275027624)) (node (lf 21475328056) (lf 3522871) (lf 21475328056) (lf 21475328056)) (node (lf 16174948553) (lf 16107044888) (lf 16174948553) (lf 16174948553))))) (node (node (node (node (lf 1204359) (lf 133605092925651) (lf 12214255644) (lf 1204359)) (node (lf 1400995) (lf 126459139874978) (lf 16912449603) (lf 1400995)) (node (lf 100617462112403) (lf 1666395641519816786) (lf 100617462112403) (lf 100617462112403)) (node (lf 614467) (lf 3350935) (lf 614467) (lf 614467))) (node (node (lf 13624270987) (lf 14564368533) (lf 1876131) (lf 13624270987)) (node (lf 100617059360903) (lf 1044962122311188646) (lf 136353804124246) (lf 100617059360903)) (node (lf 9002857885867424759956) (lf 9298276040563618513108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 127008023044231) (lf 3490139) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 14161207443) (lf 66526426882121) (lf 16107552880) (lf 14161207443)) (node (lf 96218878664843) (lf 7315742795) (lf 16107044970) (lf 96218878664843)) (node (lf 8120639513) (lf 2072763) (lf 8120639513) (lf 8120639513)) (node (lf 120410282221707) (lf 3408249) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 10330573028832560988168) (lf 14698504347) (lf 12482797626) (lf 10330573028832560988168)) (node (lf 96218744414351) (lf 1135037413527748780) (lf 96218744414351) (lf 96218744414351)) (node (lf 12550824107) (lf 3449251) (lf 12550824107) (lf 12550824107)) (node (lf 113813078204559) (lf 1335320) (lf 113813078204559) (lf 113813078204559)))) (node (node (node (lf 1335443) (lf 133605092909203) (lf 14362001436) (lf 1335443)) (node (lf 1417379) (lf 893029) (lf 126457662455886) (lf 1417379)) (node (lf 133603213631667) (lf 16309313747) (lf 133603213631667) (lf 133603213631667)) (node (lf 1679561) (lf 3522881) (lf 1679561) (lf 1679561))) (node (node (lf 42333143965709) (lf 1540279456911474710) (lf 16107462768) (lf 42333143965709)) (node (lf 6715398561535624495238) (lf 108807456308923179341512744) (lf 131956025983066) (lf 6715398561535624495238)) (node (lf 1396146674501730326) (lf 1693419988130267224) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 7047159881) (lf 3228003) (lf 7047159881) (lf 7047159881))) (node (node (lf 14228553877) (lf 14564384969) (lf 102266795671606) (lf 14228553877)) (node (lf 837764100167843978) (lf 7181459531) (lf 133057014022256) (lf 837764100167843978)) (node (lf 136351858475188) (lf 138554707230906) (lf 136351858475188) (lf 136351858475188)) (node (lf 119860459298954) (lf 3539321) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 14698111123) (lf 14832853205) (lf 12483117114) (lf 14698111123)) (node (lf 96218677297294) (lf 876647) (lf 96218677297294) (lf 96218677297294)) (node (lf 4094124061) (lf 3424537) (lf 4094124061) (lf 4094124061)) (node (lf 113813011087502) (lf 548888) (lf 113813011087502) (lf 113813011087502)))) (node (node (node (lf 13355835527) (lf 1089990970954113170) (lf 16241279004) (lf 13355835527)) (node (lf 1482925) (lf 1941733) (lf 136353267253326) (lf 1482925)) (node (lf 1482805) (lf 68727597867123) (lf 1482805) (lf 1482805)) (node (lf 1876173) (lf 3342667) (lf 1876173) (lf 1876173))) (node (node (lf 11745222791) (lf 119311441748119) (lf 12483674170) (lf 11745222791)) (node (lf 12416524455) (lf 136904835915977) (lf 16108003440) (lf 12416524455)) (node (lf 101167352135846) (lf 136905641238713) (lf 101167352135846) (lf 101167352135846)) (node (lf 14564335817) (lf 3342701) (lf 14564335817) (lf 14564335817))) (node (node (lf 12282159251) (lf 16711885001) (lf 119858981978166) (lf 12282159251)) (node (lf 12684992683) (lf 68727060930667) (lf 12684992683) (lf 12684992683)) (node (lf 33539064422427) (lf 1711436585663037500) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832738507) (lf 3391869) (lf 14832738507) (lf 14832738507))) (node (node (lf 981886983751221386) (lf 16980353229) (lf 138550948364346) (lf 981886983751221386)) (node (lf 132503030849705) (lf 132507057856689) (lf 132503030849705) (lf 132503030849705)) (node (lf 139100906021045) (lf 3359031) (lf 139100906021045) (lf 139100906021045)) (node (lf 132505178595529) (lf 1875992) (lf 132505178595529) (lf 132505178595529)))) (node (node (node (lf 2885787659) (lf 14832804051) (lf 12215148598) (lf 2885787659)) (node (lf 1368103) (lf 128108608413863) (lf 126458199326806) (lf 1368103)) (node (lf 12685090997) (lf 136905641320629) (lf 12685090997) (lf 12685090997)) (node (lf 127008023060679) (lf 3539287) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 5570256915) (lf 118761685926038) (lf 14631157850) (lf 5570256915)) (node (lf 15637881001) (lf 8855486620552901755048) (lf 131956831289446) (lf 15637881001)) (node (lf 1515577) (lf 136905573990584) (lf 1515577) (lf 1515577)) (node (lf 58829979639883) (lf 3539315) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 14429642887) (lf 1558296054712582170) (lf 131953610063926) (lf 14429642887)) (node (lf 15906349229) (lf 139104396091565) (lf 15906349229) (lf 15906349229)) (node (lf 1414163272302936090) (lf 16980549853) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15906611405) (lf 3383707) (lf 15906611405) (lf 15906611405))) (node (node (lf 319523) (lf 14765719760) (lf 15435874371) (lf 319523)) (node (lf 131953275011240) (lf 132506990543024) (lf 131953275011240) (lf 131953275011240)) (node (lf 21475328048) (lf 3359035) (lf 21475328048) (lf 21475328048)) (node (lf 1080978823360118984) (lf 16241279000) (lf 1080978823360118984) (lf 1080978823360118984))))) (node (node (node (node (lf 1335431) (lf 118211795902611) (lf 12482723868) (lf 1335431)) (node (lf 1466531) (lf 133056209641634) (lf 117661569302606) (lf 1466531)) (node (lf 133602945179827) (lf 1666395641519816754) (lf 133602945179827) (lf 133602945179827)) (node (lf 680003) (lf 3375425) (lf 680003) (lf 680003))) (node (node (lf 11476885643) (lf 16443482325) (lf 15436374118) (lf 11476885643)) (node (lf 127005875364007) (lf 127558852591782) (lf 138552827412566) (lf 127005875364007)) (node (lf 1499191) (lf 9150688575524852891828) (lf 1499191) (lf 1499191)) (node (lf 963883583378350214) (lf 3539291) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 12013756563) (lf 66526426882073) (lf 16241770610) (lf 12013756563)) (node (lf 102816082649227) (lf 7315742763) (lf 16241279082) (lf 102816082649227)) (node (lf 136901614297269) (lf 1990875) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410416439435) (lf 3424633) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 1269787) (lf 990912328639266970) (lf 113262180548666) (lf 1269787)) (node (lf 96768768688294) (lf 925803) (lf 96768768688294) (lf 96768768688294)) (node (lf 12550758555) (lf 3514795) (lf 12550758555) (lf 12550758555)) (node (lf 114363102478534) (lf 1425432) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 89070240874630) (lf 981902380739747986) (lf 15435874332) (lf 89070240874630)) (node (lf 1417385) (lf 958565) (lf 13825294414) (lf 1417385)) (node (lf 133602945163411) (lf 16309313715) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745097) (lf 3547567) (lf 1745097) (lf 1745097))) (node (node (lf 11745222795) (lf 1540279456911376406) (lf 16241680498) (lf 11745222795)) (node (lf 8486322021408760414342) (lf 136905372803303) (lf 136354072559706) (lf 8486322021408760414342)) (node (lf 1396146124410372118) (lf 1693419988130267192) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 14027399367) (lf 3211625) (lf 14027399367) (lf 14027399367))) (node (node (lf 1237015) (lf 16711885015) (lf 12214362166) (lf 1237015)) (node (lf 3020251149) (lf 7181262891) (lf 136355548954736) (lf 3020251149)) (node (lf 136351858475176) (lf 2072701) (lf 136351858475176) (lf 136351858475176)) (node (lf 1679437) (lf 3187075) (lf 1679437) (lf 1679437))) (node (node (lf 12550627467) (lf 14832853197) (lf 131953878499386) (lf 12550627467)) (node (lf 1450033) (lf 876623) (lf 1450033) (lf 1450033)) (node (lf 8389107771) (lf 3391773) (lf 8389107771) (lf 8389107771)) (node (lf 14027448525) (lf 13825064984) (lf 14027448525) (lf 14027448525)))) (node (node (node (lf 11208417415) (lf 6241820755) (lf 16643981340) (lf 11208417415)) (node (lf 1876141) (lf 2007269) (lf 138552290541646) (lf 1876141)) (node (lf 12416622771) (lf 112434528969722038816768052) (lf 12416622771) (lf 12416622771)) (node (lf 125358554317000) (lf 3359063) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 13892706439) (lf 119311441649815) (lf 1425475) (lf 13892706439)) (node (lf 15637749927) (lf 136904835915945) (lf 16242221170) (lf 15637749927)) (node (lf 101167352135830) (lf 136905641107641) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638077641) (lf 3359091) (lf 15638077641) (lf 15638077641))) (node (node (lf 14429642899) (lf 1117012018962530504) (lf 15369420854) (lf 14429642899)) (node (lf 15906218155) (lf 68726792478765) (lf 15906218155) (lf 15906218155)) (node (lf 32439015923739) (lf 1711436585662906428) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906480331) (lf 3416479) (lf 15906480331) (lf 15906480331))) (node (node (lf 10478164998020038606860) (lf 1135028616763703500) (lf 13825065027) (lf 10478164998020038606860)) (node (lf 97318457409704) (lf 132506789224625) (lf 97318457409704) (lf 97318457409704)) (node (lf 175925887434800) (lf 3408183) (lf 175925887434800) (lf 175925887434800)) (node (lf 16174948559) (lf 15435874328) (lf 16174948559) (lf 16174948559)))) (node (node (node (lf 2885902347) (lf 16443416787) (lf 13825064995) (lf 2885902347)) (node (lf 100617059377319) (lf 127008828350631) (lf 14362165334) (lf 100617059377319)) (node (lf 16443187381) (lf 139104933028053) (lf 16443187381) (lf 16443187381)) (node (lf 127008023109831) (lf 3359067) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 10134659219) (lf 118761685827734) (lf 1876142) (lf 10134659219)) (node (lf 1400875) (lf 9150634525732254580904) (lf 133056342933606) (lf 1400875)) (node (lf 3825655833) (lf 136904768684216) (lf 3825655833) (lf 3825655833)) (node (lf 99740291179273090748661770) (lf 3309941) (lf 99740291179273090748661770) (lf 99740291179273090748661770))) (node (node (lf 14429905047) (lf 1558295504352788506) (lf 133053121708086) (lf 14429905047)) (node (lf 97318524510375) (lf 132507057627309) (lf 97318524510375) (lf 97318524510375)) (node (lf 1414162721943142426) (lf 16980484317) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1695823) (lf 1425424) (lf 1695823) (lf 1695823))) (node (node (lf 352291) (lf 1859683) (lf 868419) (lf 352291)) (node (lf 1466419) (lf 132506722107568) (lf 1466419) (lf 1466419)) (node (lf 21475295280) (lf 3391803) (lf 21475295280) (lf 21475295280)) (node (lf 1728595) (lf 16643981336) (lf 1728595) (lf 1728595))))))
set_option maxRecDepth 65536 in
private def p2457762 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123226ac0f107bd 0x65a26bc2e905d6 0x6bc0f444d9836a 0xba422244db83da) (w 0xf741c344dd8882 0xe361b4838c89bf 0xe2c270c3c9078d 0x13960bf832f09c7)) (q (w 0xb021bec3dd06f9 0x440f544e7816e 0x13ae0e984d889d3 0xd9c1e544ed83d6) (w 0x13be0b684128797 0x12f2278c03b01d5 0x7b2279c2e705da 0x17c03d44ed89da))) (q (q (w 0x13de0a0812889eb 0x13e60d9829d057d 0xbea27dc16f02f1 0xe1a27ec2ff03b6) (w 0xabc17d44ff86fa 0x13ae10d84ea8a03 0x3a281c0a70545 0xec22845058846)) (q (w 0xf5c1c445078866 0x142e0be850987aa 0xdfa1cfc3dd073d 0xe7c1e9437f87ae) (w 0x143e0cf81e68a1b 0x144613a8273032d 0x3a289c1ef032d 0xdd2212c197084a)))) (q (q (q (w 0xf2c198451587ba 0x145e27183308797 0x4b428cc515070d 0xd9e1b383788a37) (w 0xf0c28ec3dd072d 0x107620e800e8a3f 0x12921e5c3cb0735 0x4ea290c4530282)) (q (w 0xf5c1ea4523814e 0x5f426f839687ab 0x137e01d807a872f 0x26a292c03b01d1) (w 0x4ea211c49b0846 0x1ea293c083010e 0x14ae0378529805e 0xe82296c37f06ed))) (q (q (w 0xc6419c43a187ae 0x1284157849c8633 0x14c616d82fc8a5f 0x3b2299c0a7054d) (w 0x6a40158535814e 0x14de01981eb03d2 0x14e60b7816d0831 0x14ee20a816d08e1)) (q (w 0x112a29ec0c701d9 0x132a29fc40302e6 0x3a2a0c41102e6 0x149c00745438836) (w 0x1086210800e8a4f 0xbf417d81b7057d 0xbb417484c48a8b 0xa4c14b833a8a8f))))) (q (q (q (q (w 0x6d40dc82fe8a93 0x111417384428a97 0xec61ee83b08a9b 0x5322a7c1a303d5) (w 0x7320a6c14f0122 0x7ac0a7c1ed03a6 0xede1ee83b68aa3 0xd5c1eec50902f5)) (q (w 0xd5c1b283d88aa7 0xa541724365878e 0x15561ea83c4878f 0xd8a2abc38702f5) (w 0xf5c1dc4363879e 0xf3e1db83c28773 0x6a22acc1410991 0x640f5455b835e))) (q (q (w 0x157e18a83088abb 0x156e0f6855b03d1 0x4b41ba836b0aad 0x3ac06980cc86d7) (w 0x214076437581da 0xdd61ba85578106 0x158609f814107fd 0xe0a2b1c1f5032d)) (q (w 0xc541ab436986d2 0x1596027807a8707 0x3b22b3c37d07a5 0x4a22b4c09d017e) (w 0x1464095452d8a5a 0x35406c80e88ad7 0x15b605980e881ab 0x15be1ba802701d9)))) (q (q (q (w 0x106e00785570835 0x125a2abc10102b5 0x7dc13e4571862a 0xdc01d85428ae7) (w 0x15de26a84448aeb 0xd622bcc09d0259 0x5c03d457b85aa 0x67c0f6457d806e)) (q (w 0x160613781968aff 0x3f22c1c03b03d1 0x13ac11f4585812a 0xbf405d82be89d7) (w 0x9940e6458785f2 0x924126819684cb 0x9022c5c23d0b13 0x9540cb458d8342))) (q (q (w 0xcfc08f832884ab 0x9b42c0458f8672 0x164612383308b03 0x3e607d808f01f1) (w 0x3f405c80bb067d 0x3ee07580ed018a 0x7b2289c1f30a25 0x7dc0f345938076)) (q (w 0xf961f2800e8b2b 0x62c00083630721 0x7ee0fd81968003 0xd8e24c80690819) (w 0x5ea142c2910509 0x145c0bd439182e6 0xb960ee82e48a2f 0xbfa2cbc2af05fd)))))) (q (q (q (q (q (w 0x5fc19980ef0556 0x94c12a4599828a 0x7ee0fc81fa84ab 0xbfc17c80db05c9) (w 0x16760cf82408b37 0x7a22b6c56d01d9 0xe6a2cfc0290042 0xc403d436786ce)) (q (w 0x142628483588b43 0xe6a2d1c24707cd 0xe3c1bd439b8756 0x7a400a81e686f7) (w 0x9f21c7c1e70352 0xcfa2d2c1dd03b6 0xade15b82a3016a 0x69a2d3c0a30545))) (q (q (w 0x16a615082a30036 0xaa22d5c1a30551 0xce2273c2a109ce 0xe4c0c545ad855e) (w 0xe4e1d583a48317 0x5ea0fec19303f9 0x8ea1d2c33309c6 0xabc17c43ab833e)) (q (w 0xa1604482848b5f 0x2b2089c0870225 0xa5c19240ad8106 0xc9e14b8326864b) (w 0xa1a194c2970651 0x21c08842878112 0x32604280c88223 0x32a066c0850199)))) (q (q (q (w 0x20c05740cb810a 0x13e614984f8815f 0xaf2171c29505c5 0xa4c16042bd8526) (w 0xb8614a82e08583 0x15d215fc293057d 0x1fc06045758062 0x30614582ac80ff)) (q (w 0xc5a0dfc185037d 0xa3416c42ad851e 0x2060408282851b 0x22a07dc02f01f5) (w 0xf5c1b7408b86e2 0xb661e4836c8507 0xeb2045c3d10115 0xea40c543178782))) (q (q (w 0xdb61c283728317 0x3a041c083001d 0x21400740898112 0x21e043800e810b) (w 0x3a046c08d001d 0x10bc007436f884e 0xdce216800e86e3 0x3a1c2c431001d)) (q (w 0x1c04d400f8856 0x2e005809a800f 0x202006c00d0135 0xa1a040c2890312) (w 0x2dc27c409b8522 0xea60018536850f 0xbfa1d6c19903cd 0xf1c06d808f057e))))) (q (q (q (q (w 0xf2617684408783 0x1c04343d18886 0x5b40bd43d78016 0x10ae0348402884f) (w 0x8b2216c1dd05f9 0xe3a217c3310a3e 0x940e644318382 0xf1a27cc1eb03ce)) (q (w 0x14de17c82ff01b6 0x1a41ac850d04b9 0x110a286c17104d6 0x143420145b185de) (w 0x16d618d85ac8b67 0x16de22182ef0871 0xdf41e982c506b1 0xa6c18880ff02b6))) (q (q (w 0x15340fb85950a6e 0x89c13484430376 0x1a42258171043a 0x3bc0be429b8806) (w 0xe340fb82fd0b2b 0xb4c16a83a7088a 0x1a414d850d04ba 0x110c134840302e2)) (q (w 0x15cc2a6429b8896 0xe9214dc29b0b73 0x14dc155816f028a 0xf9c224854d03ee) (w 0x16dc14d824304aa 0x112c21f819707a2 0x10f41a484350682 0x14240be429b868e)))) (q (q (q (w 0x16ee022820e874b 0x6ec0de850f0871 0x5fc27183328b7b 0xbf417c80ef0556) (w 0x34003854289c7 0x1403a45438016 0xda4163815c80eb 0xda6286825d074e)) (q (w 0xb3c1ac856702b9 0x5c40348269058a 0x1a413483690806 0x112c221840302e2) (w 0xda61a484350682 0x159e14d81ef0b6d 0xf4422185bd04ad 0x159c13e829b0326))) (q (q (w 0x9ac201436986d2 0xe1c1cf842b04ba 0xf9c0b7814502f6 0xd04225844906d2) (w 0x4da1b4c349086a 0x16ca215c10f00aa 0x111421c82d5037a 0x112c22181f903de)) (q (w 0xa6c1a08349086a 0xf7c078817c8537 0xb541ac83db071a 0x3bc1d243df82e2) (w 0xabc17c82ff05a6 0xe941ef8444874b 0x110c201816f04d6 0x10d41b4829b0896))))))) (q (q (q (q (q (q (w 0xa6e1e883410692 0xa6e14d83470879 0x10ba1b4c2530b69 0x168c11543a580a2) (w 0xd4c0cc83d30a3a 0x110c04d82d509ce 0x112418a843f0402 0xf7e222829b088e)) (q (w 0x10ec1d582eb0871 0x9a422284dd07be 0x9b421e821d0442 0x10fc0cb82730896) (w 0xc14164835287bf 0xe7c1db83d504b6 0xb2618a83c3078a 0xaac16485a30659))) (q (q (w 0x80422182790a6e 0x9b421e82690876 0xa6c2238449062a 0x10fc0cb82730896) (w 0xeac2db427987be 0x87411083d104f2 0x60213cc43f032e 0xd6426a83db071a)) (q (w 0xb5409e844b0a7e 0x112c13484450886 0xc0d481ea8303 0xb261c781cd004a) (w 0x9cc0c085ad07a1 0x8841138279067a 0xd5a0c0c43f032e 0xc5413581730a16)))) (q (q (q (w 0xb56009808284f3 0xcc21d2c1430749 0xc54135817306ca 0x3021b2c1450806) (w 0x16da045c08b075e 0x97a060c1810b72 0xdf41cf815d059e 0x5b4034817b070e)) (q (w 0xd1422184350806 0x8040a283650896 0x5140b785168303 0xd0c21a844b062a) (w 0xf9c0c0843d0696 0x30412182490876 0x111c224843f032e 0x26c27341818536))) (q (q (w 0xebe080856a86cb 0x3021e2c2af0b51 0x60421f819704a6 0x60607782788183) (w 0x138419682ab05f1 0x6ec0e9825b0746 0xf7e21f85428747 0x8fc11d80450425)) (q (w 0x6bc17c419d833a 0x75c0e5442f8366 0xaa40d982a28397 0x11160238136886b) (w 0x14da0cec18f0339 0x95a26ac18d0562 0x45c089450b8326 0x2ac2a1c13b0272))))) (q (q (q (q (w 0xae40cb456780b6 0x94412581968ad7 0x168e15a82a084a3 0x16ce15081b10b51) (w 0xabc2d682270b1d 0x8840ec84d8844f 0x63c15c858e89b3 0x16de0b7817a8b6b)) (q (w 0xcea2dcc16f02f9 0x163a2dec321028e 0x4ea2c7c18f036e 0x51c19e45bf8216) (w 0x170e09183288b83 0x17160c781930181 0xeb22e0c31d0b81 0xe7c115825b0376))) (q (q (w 0xabc22043ad8a3a 0x171e22182ed0a9a 0xe3a2e4c19f0541 0x8fa2e5c1e70362) (w 0x65a274c1a109d2 0x8c0f445cd863e 0x62c1df82ac8b9f 0xab60eb82f88317)) (q (w 0xf021dfc1f10ac5 0xab429b43c183ae 0xf061e08586855b 0x84a2b1c2af0b91) (w 0x1141d542138436 0x139a2e8c19f047e 0xeea2e9c2a10372 0x66c2d145d58736)))) (q (q (q (w 0x175e03685748b47 0x8b2056c0b30159 0x80411545d98402 0x145e18a85168457) (w 0x13740cf818d06c9 0xd9621f85b10872 0xe8c0ff80790b39 0x7ac0f381d70782)) (q (w 0xe8c0cf83d08747 0x1624224831506ca 0x1714289824f049a 0xc0421f85b10872) (w 0x100c225843d04d6 0xbf42bb424d8486 0x5f41ac80ef05a6 0xeb41c383d30a7e))) (q (q (w 0x90c126843b0402 0x16c421c85c50a26 0x112c21e826b087e 0x143c26e424d8806) (w 0x93413e827703aa 0x10e421f85c50a26 0x171c2c343658b62 0x634287836505f2)) (q (w 0x9f413b81d50b4a 0x10fc2e28513049a 0x11221b2c5b10872 0x153411382fd0302) (w 0x16940ea8365071e 0x93413e8277031a 0x10e42e28513087a 0xc04201843f0b62)))))) (q (q (q (q (q (w 0x175c13341818896 0x7040f381e90466 0x1714289858904de 0x89e21f85b10872) (w 0x144c06081b90a6d 0x3da119c43f0b8a 0xbfc15182df0166 0x26c12b82af05f2)) (q (w 0x1534119818d0862 0x10e42e28513044e 0x604180843f0b62 0x110c26a83c881ef) (w 0x9f413780c10a9a 0x1714289818101ee 0x3de21f85b10872 0x9f40c0c1b109f1))) (q (q (w 0x10e42e2851304ee 0xa6c0c6843f0b62 0x111c1a380f7088e 0x171c17c40f781ee) (w 0x1714289825505b6 0x16c421c80f7087e 0xf9c0a284e2844f 0x10fc2e285130486)) (q (w 0x10e407b80c105b6 0x30611384490b62 0x1534060818d0301 0x16c421c85c50a26) (w 0x66c1e440c1887e 0x144413a844309f2 0x171428980c104fa 0x3dc21f85b10872)))) (q (q (q (w 0xca2060c0f70686 0x48c19d40f78446 0x4e402a81128303 0x1140414113826a) (w 0xbbc2284227802e 0x514230423388b6 0x10140b98462828b 0x9de18a8304849b)) (q (w 0x2b214dc2ef08b5 0x13b2056c01301c6 0x6c40c784570a0e 0x7aa14dc29b08a2) (w 0x116c17784510a0e 0xe8e17b80ea86cb 0x11721d6c0f301d1 0xbbc22882e703ee))) (q (q (w 0x7a21b2c36508b6 0xf4601983c983ee 0xf9e22e82e708b5 0x86c10743d187a2) (w 0x15b405780ec8807 0x1164176845a8863 0x112e0fb83e6887f 0xe5a13fc27f05a1)) (q (w 0x117c202822b02da 0x14dc1a28341089a 0x3a407680ef053a 0x117422c819f08a6) (w 0x115422d82e705da 0x7840e381c30056 0x664121803307a2 0x10ca0f0c43306ca))))) (q (q (q (q (w 0xb9c22e81f70b06 0xa741ba42d188b6 0xb440f281c10a6e 0xd940fb83430696) (w 0xb9c22e843303c2 0x79622d82ed08b2 0x11640cf829b0a15 0xa6e1b2845b05da)) (q (w 0x332168c0cd01cd 0x7342c14365868a 0x79421981e10536 0x115c16d825483c3) (w 0x78417684590b5e 0x116c173845d0896 0x14dc0eb858283cb 0x78415785af03ca))) (q (q (w 0x10cc22e84590896 0x8cc22d82e705da 0x79601d81ea83c3 0x79214dc21b0b75) (w 0x2dc057414f829e 0xf4605080e6872f 0x8ee11d8227047d 0x5fa219c2f701d1)) (q (w 0x84c11f444b8a36 0x115e02180868427 0x10c4057808f0199 0x146e218802706ea) (w 0x164c275c4eb03d5 0xdaa0d0c1a10b1a 0x4e21b5c16d027e 0x20c076453f814e)))) (q (q (q (w 0x1740d0454d810a 0xac21841a18076 0x16360f581e9033e 0x5f2225c13f0895) (w 0x14b40ad45a582da 0x16c60cf82a88a5b 0x4a2109c2130481 0x172425841298202)) (q (w 0x16722ddc2910526 0x13ae0cf857f09d6 0xaa2153c19f054d 0x18a009c013002a) (w 0x115a2cec0030012 0x171e09c813500b6 0x7aa2aac55506a9 0x175e0fa85370366))) (q (q (w 0x6a22edc2af0545 0xdc2a741f583ea 0x17760cd85108a9f 0x6a22efc1d50399) (w 0x6c40d445e18366 0x59e0b380ec8363 0x2c003808501cd 0x178e00580070106)) (q (w 0x1796063802f01d1 0x3a4073802105a9 0x5a41a481108043 0xb5606380848223) (w 0xcba2f1c00d0bc5 0x76c1e345558aaa 0x69a2f3c2fb05fe 0x2d407345e9886a)))))))) (q (q (q (q (q (q (q (w 0x87410745eb8172 0x17b60fd82fe841f 0x3322f7c09b0545 0x1ea2f8c0eb005e) (w 0x149a2f9c05d006a 0x29409d45f580be 0x17e60b2813a8bef 0x84a2b8c5710925)) (q (w 0x10c08842138692 0x15d42a6411182d2 0x17ee01a80ec8aeb 0xa440c882930b51) (w 0x4c05480ea8bfb 0x17be1a485ee8bff 0x115c008801701d5 0x180e06f81348c03))) (q (q (w 0x2d404785f10bd5 0x7ec26a40b58172 0x6e416044d5831e 0xe9612383a48373) (w 0x13e215ac2b5032d 0x17ae1c781a903aa 0x17c6239824707d5 0x1816230824707d1)) (q (w 0xaf2303c1b70581 0x7f215ec1b70866 0x1c404141fd831e 0x46c09a443380da) (w 0x9bc0e282668237 0x182601180e6838b 0x1632305c02f0105 0x1824075458d8066)))) (q (q (q (w 0x17642ea830a8c13 0x2dc07545d58402 0xaf40f5460d8176 0x6342eb460f8bc2) (w 0x6340e684da8baf 0x184e15d85e68c23 0xa6a1cac36d0729 0xa541724235846a)) (q (w 0xb9600683d68537 0x16d2030c0610bed 0x142b343d78322 0x62e147818a8acf) (w 0x184a2c6c0030b19 0xd2c10945b5811e 0x53e01d814e8427 0xb8a2fbc56d0c1d))) (q (q (w 0xc541e542e381ae 0xc03a43cb8456 0x6c14e839680eb 0xf7e2f183de8c1f) (w 0xac309c0d70199 0x39c30486128c2b 0x185e0c683c68c27 0x7d62c181f50b25)) (q (w 0x1866149829505f5 0x7fe18981ff0621 0x4ea30bc617057d 0x6a230dc055021e) (w 0x187e0a7861d8c22 0x82310c02b0ab5 0x10d41604623804e 0x15404242c18546))))) (q (q (q (q (w 0x189e157833a8c4b 0x171e2e380a50105 0x18a602a805b0a99 0x1532315c0390ab9) (w 0x341c2462d801a 0x12e625c80070016 0x11122f4c5e90551 0x171c31484df00aa)) (q (w 0xc5425344458076 0xbdc2c1462f8946 0x222318c2a30bd2 0xa44003800b001a) (w 0x18ce05382c08523 0x20a31ac10305c9 0x87c1944637801a 0x105c13584ae8c73))) (q (q (w 0x18163028452882f 0xca608681030651 0x179a31dc0bb0581 0x16409b46178c2e) (w 0x18fe05381348c7b 0xcfa320c1f705fd 0x14fa321c33b01ee 0xac318464580be)) (q (w 0xec29a80eb06ea 0x26c2b380a70bd2 0x4ae080812a8c63 0x340058007001d) (w 0x1c04246478966 0x1c2104649801a 0x192e245800d0016 0x193604e80bf01cd)))) (q (q (q (w 0x2c006800706dd 0x4fc1f8464f8962 0x194e27d84ca8ca3 0x16aa284c50909f5) (w 0x29c31d45ab8152 0x1834160463b8a06 0xcc07446558546 0x4e00985e88caf)) (q (w 0x89a32cc03906e9 0x1ac2824227838e 0x140406b85e68a0b 0xa64250852f0cb7) (w 0x3d407984228cbb 0x13c03384de8cbf 0x14541be812b02b6 0x6c0a746618202))) (q (q (w 0x198e07684310006 0x1976077865d01d1 0x199624e82ed093d 0x97c1aa829f03fd) (w 0x2fc16782c701da 0xd8c0fb815d03d6 0xe241be839f07aa 0x128424c816f070e)) (q (w 0xbbc243803b05ce 0x5f432e852083ff 0x121c01d81ff02f6 0x5bc1a782e705de) (w 0xb2c12e41ff893e 0xd1c0ff429f86b2 0x127a0ffc4690cca 0xe1c330848705de)))))) (q (q (q (q (q (w 0x1944251816f02f6 0x11a40ff82cb88a6 0xb3e1b481fa83ff 0xe1c1be836302b5) (w 0x114c1f8813f02f6 0x11a41a3816f01fe 0x7fe23482cb03fe 0x562165c51304f9)) (q (w 0xd04253434f8c9a 0xd0c1b1464d83fe 0x129c32684a30aae 0x5dc1c3837d03fe) (w 0x5b41f88453027e 0x5de0778469081a 0x128c080834f0251 0xe1c28a837d0c9a))) (q (q (w 0x114c1f8813f02f6 0x5dc234840d02da 0xe1c1be855682ef 0x152c0ee819683ff) (w 0x5dc21d434f85fa 0x886110834e82ef 0x15aa14fc29f02b9 0xb7e17e82ff05be)) (q (w 0x14fc09a86090c01 0x1824168434f814e 0x2f42d342d1813e 0x46408e8134817b) (w 0xd8e01d83748233 0x121c26a81f70752 0x126c17382ef0942 0x199424f8177014e)))) (q (q (q (w 0x18ec07543a98876 0x159c2f486310076 0x127c176849d014e 0x5dc1d483410136) (w 0x14bc28143f18876 0x26c17382ed093a 0xfc424f83a90682 0x44a1d4c43b02ee)) (q (w 0x151c25d43f1813e 0xbbc249445389e6 0x8041844493898e 0x60c0c382308613) (w 0x127615d82fe8307 0x102a279c0ed0181 0x364280452f82e6 0xe4076454781ba))) (q (q (w 0x15ae17384ac8a97 0x169e17782e70921 0x180622c82af08b9 0x5162b0814507d1) (w 0xfbc1f4c2ef07f1 0x18ee00586488ac3 0x72a324c1990455 0x1a420541cb8056)) (q (w 0x28c089464d8912 0x1946157833e8227 0x197622881410929 0x198617d80dd0bcd) (w 0x16ba324c2430c91 0x34c31d466785b6 0x16ec2e9823e81a7 0x89c2874669833e))))) (q (q (q (q (w 0x139c30383ab033a 0x67c2dd85c90ba6 0x19a2113c2c10532 0x24408942c18532) (w 0x8fe0cf823e8227 0x174e00580070c6d 0x13e231bc19f09d9 0x67c28782fd03ae)) (q (w 0x19ae05d82a28cd3 0xc427540a38146 0x13560c884d48cdb 0x163a2a2c6190a89) (w 0x25c16f41918322 0x6460da819085bf 0x8820dac16f0a11 0x16c31242218c32))) (q (q (w 0x163e06b863a8a13 0x11a2140c2810ba9 0x42c04344698be2 0x12f417884908bab) (w 0xbb425f449189ae 0xbb426144bd898e 0x185c2a244bf8996 0x11b4176846a8987)) (q (w 0x103c176841089af 0x12a417684aa881f 0xfc604883f08953 0x16c416080b7044d) (w 0x13540cb40b78b92 0x1232113c26d04de 0xac074426d85de 0xb0604f860884df)))) (q (q (q (w 0x13d202ac05509bd 0x1bc1c2448d805e 0xac2e7454580d6 0xdbc176800e8b9f) (w 0x17c6027852886df 0x161a160c0f50581 0x79c0c6819503ae 0x27c073419589f2)) (q (w 0x9b425d41e781ea 0xbb4178848e84db 0x1322136c26d05e3 0x6c2a8461785da) (w 0x19be0e082548c4b 0xaa2338c0a50cb1 0xd7419c46738136 0xf0414982ac86bb))) (q (q (w 0xa4c14a82f88783 0x7741af85368ceb 0x8ec04485b083bb 0x44a044c19f0ba2) (w 0x19c2ab40bd817a 0x14de1a281768227 0x154e0b983150aa5 0x1522021c04309bd)) (q (w 0x24e04c80930296 0x16d204cc2af0b65 0x52c19f40b38166 0x16b415b82af0646) (w 0xade04d82b68647 0x65a2dac0c70861 0xdc03d45d1896a 0x15ae2b584aa806f))))))) (q (q (q (q (q (q (w 0x3a33bc5350181 0x11b233cc42105de 0x72233dc46705de 0xbac26241c983aa) (w 0xb9c1fd42eb8b4e 0x19f609f84c587f2 0x122233fc61305f9 0x10b2340c4ab05de)) (q (w 0xbac24741d983b2 0x5140bf442d8b4e 0x14be29784968b4f 0x6960d280a90551) (w 0x4da18bc3170765 0x15c424a4137846a 0x125417784c8846b 0x125c17784ca8767))) (q (q (w 0x18402c8084892b 0x19d433740618276 0x15c612781f70b96 0x30209bc1370621) (w 0x19be0f585cb8076 0x177a341c0f30181 0xe3e2f5838f0006 0x111a2efc58104f9)) (q (w 0x47c0a545eb8076 0xabc05985ee8d0b 0x7e60fc86668167 0x46e0a3811b0679) (w 0x2ae05581a30ce5 0x1332082c1050c79 0x2e41f840f181e2 0x85c01e80008c7b)))) (q (q (q (w 0xf618f85ac8003 0x85e2d780db0b2d 0x188a333c02f0759 0xcc04346238012) (w 0x3942a840878a96 0xaa605382a88d0f 0x53a344c16700f5 0xc542c841a38346)) (q (w 0x171e2e380c08b23 0x18b600580070c59 0xd8a345c58d0181 0xc7c19c43638b1a) (w 0xd962e78364863f 0x33400180330c41 0x177427c46218192 0xb6c15c82c88bbb))) (q (q (w 0xb2617e859705fe 0xbd419a838f06c1 0xb2616482b9055e 0x15da19ac5830181) (w 0x3021c7c0ef0a4a 0x137c0604577814e 0x1a3e0fb83348d1b 0xade15d8319056d)) (q (w 0xb7428080f30871 0x16b419082b70c96 0xb6c2d184248633 0xa44006800b000e) (w 0xc641df82170b5e 0xf415b82970642 0xd6c19c403d8b5a 0xbd41ef429785f2))))) (q (q (q (q (w 0xa5c15d867505ba 0x2c003836e85bb 0xa5c15d8675001a 0x1e16e82fd0d06) (w 0x13a405783630181 0xd0c0a382bb0592 0x1c190833d023a 0x7dc01e8345052e)) (q (w 0xf601e826d000f 0x6be2d481af0541 0x6fe0df839500fd 0xcfa0c0c11d0301) (w 0xf4214bc3390d0a 0x152a15dc0a10cd6 0xb9c24f42c98152 0xbfc0f182a485bb))) (q (q (w 0x197c15980a101d6 0xac42f642a58846 0x22a158c51104e6 0x1bc282408b8162) (w 0x45c2f380df02d2 0x3a2058c0950302 0xa942cb80c303c6 0x129415782a10cbe)) (q (w 0x16b42d980b1054b 0xa8c150801b0676 0xf12058c4a5055e 0xcdc08f83d7054a) (w 0x2b40f442a5894a 0x2541df85e7055a 0x19442d980f70446 0x126c0bb80b1054a)))) (q (q (q (w 0x129415782a30a6e 0x1032058c2dd0942 0xcbc1e6838d0722 0x88e253832b0a42) (w 0xbfc15081e3035d 0x128407482230556 0x9e4206422385ba 0xd2c24c822301de)) (q (w 0x17ba111c4a702ee 0xe2c270832f0556 0x3bc06f852102fe 0x3aa152c32b02ee) (w 0xc6601d814f050e 0x179c063832b0696 0x5dc06182dd0942 0xb74177848685bb))) (q (q (w 0x18bc24f8223054a 0x199429b84a30162 0xaac27240b18136 0x88e17e82f901de) (w 0x3de31380f70ca1 0x7aa058c0b10875 0xb1412e42a5815a 0xd2405842dd86b2)) (q (w 0xf0c2cc40b182ee 0x8ac2564177870e 0x8ae1a08343099a 0xc86265826b0821) (w 0x17242bf82f704dd 0x9be017805f0b1a 0x8bc19bc3670255 0xd8e123833980a2)))))) (q (q (q (q (q (w 0xd9e09585190b6d 0xec2cf80270579 0x17dc063862086df 0x1114001836f09ea) (w 0x254048803b028e 0x173c1cb83a286df 0x1a221c8c03b0006 0x7942f080cd00ae)) (q (w 0xe5c04280eb05ee 0x3321cac3910076 0x794315860f0d12 0x9940f643978076) (w 0xbdc075860f0afa 0xe441ca839703e2 0x183c0f242658076 0xdbc13280ed057a))) (q (q (w 0x254048803b055e 0xaf617384c684cb 0xb92110c4d90441 0x79c07382e581e6) (w 0x594076436f8206 0x84410d833c8723 0x16c2ea43958c72 0xdbe063836e872f)) (q (w 0x110c22082810879 0x65c0e284470876 0x13c07f82530486 0xae4085839500de) (w 0xe5c02f813306de 0x40c07b85490c86 0xca207bc10d0262 0xdbc07b833d0b8a)))) (q (q (q (w 0xe5c09981310a92 0xc429e40f7868a 0x4cc1cb80c10063 0x85a07bc0f7085a) (w 0x189a081c097059e 0x1702086c147063a 0x51c083831d026e 0x4ce028822e8263)) (q (w 0x21209bc34b0aa1 0x14d40558523008e 0xcfa023c4df0076 0x8dc0d8408584aa) (w 0x71616885e28157 0x74e0f681d303d5 0x90207bc0f70271 0x1660cf820d00b2))) (q (q (w 0x4d209cc0c70181 0x94400340f781ee 0xa542c7400783be 0x8360ef82ea826b) (w 0xc7a120c0c50ccd 0xd14059425384a6 0x88630c82208167 0x161a140c6750b35)) (q (w 0x9c411342cf8cea 0x22e145808a844f 0x187a145c14306c5 0x61c00042d18076) (w 0x2ae00c80aa8003 0x11d2175c1410b6d 0x5ce29c840702e6 0x3b2172c0f505c9))))) (q (q (q (q (w 0x7dc2e74087810e 0xca61a58374863f 0x177a19fc0f50939 0x77417c43638ae2) (w 0xdbe10083a483bb 0x14442e882e90961 0x10ba174c27504e6 0x7dc33a851106be)) (q (w 0x72622982710392 0x1374174803b09b5 0x1a3a1cac1c90922 0x72613683950392) (w 0x9d413681f709f1 0x7921cac1c904e2 0x124426e82e903e6 0x3f20e4c1c9072a))) (q (q (w 0x10b20f9c2af0176 0x181a0f7c27d03de 0x25c04781b70b9a 0xba61c685a6836f) (w 0xe5623782e708d9 0xfec26782470455 0x132414583f88457 0x8ac17382bd08b6)) (q (w 0xe542d383870a3a 0x139c1d581990162 0x87c0fe825308a6 0xd1404b80ef031e) (w 0x7bc0db83410136 0x36406d836104fa 0xc9c0a5808483fb 0x25c047809503fa)))) (q (q (q (w 0x9f40f781b70682 0x21606c80db06c2 0x21407c850308a5 0x26c1b081ef036e) (w 0x36406d827d0682 0x25c15a40858d06 0x724042827504e6 0x216042835d010a)) (q (w 0x104204bc14108b5 0x5b420540db85de 0x52e177864681f3 0x143c0f580250111) (w 0xc041eb402589d2 0x6de06183ac8113 0x7be28081db0b2d 0x16820fec03b0cc5))) (q (q (w 0x16c01b421f8b3e 0xfe417683f68457 0x8ae039822a84e7 0x154400c83910275) (w 0xc0608039014a 0xc1ba822b8456 0x2960608039014a 0x652008c0110ab9)) (q (w 0xc338428b877e 0xc01985b4856b 0x2460488584864f 0x102a1aec3270181) (w 0xb9c208439185de 0x174c14885da872f 0x16c417b82a48523 0x150a152c19f0b92))))))))) (q (q (q (q (q (q (q (q (w 0x17a400280190bf2 0x159a1d1c09b0ce6 0x17a400a80190d12 0x1a1a00ac0a70552) (w 0x4ba1d2c5b1033e 0x274027817d0a32 0xf461d980ed09be 0x13021ebc03b0765)) (q (w 0xf4417684610a6a 0xf4607784c907ae 0x2fc1e885250765 0x5540ab80670892) (w 0xcc1c2415588e6 0xf4605485fa82af 0x179a1b8c06b06e1 0xa942ce43df81be))) (q (q (w 0x195c0198535099a 0x26c24984bd05ce 0x101e22380c7098e 0x3b4206c29d0559) (w 0x108e01d814f0b06 0x108a206c40d03d1 0x12f417384cd03ee 0x111c1a2834b0926)) (q (w 0x15ca211c407098e 0xbf414d83c70a16 0x7dc07280e10bb6 0x95c165442589aa) (w 0xab40c981d5055e 0x135421281e9039a 0xb9c1d284cd03ee 0x26c25b8493097a)))) (q (q (q (w 0x108c0618407098e 0x7561a58345088e 0x1fc146836d0769 0x33c00e802d058e) (w 0x7aa03fc07706b2 0xec0fb84bd081a 0xdd212bc4cd088e 0xec12b80ed063e)) (q (w 0x6fa12bc4cd088e 0x974067801d005a 0xdfc1d0807702ba 0xaf412b401d8506) (w 0x1de1238132805b 0x7a2016c02d0925 0x7dc07482fd0c2a 0xe1c2ca84930bd6))) (q (q (w 0x111c0a9815d06fa 0x148a067c1530a76 0xac2a84117822e 0xac308413383da) (w 0x196a0a9c1a90ab6 0x29c2df41a9855e 0x3ac30781ea837f 0x78c15041ed85fe)) (q (w 0x124a0f1c597055e 0x111c25182a9054a 0x67c24942578136 0x133212bc4a304ae) (w 0x95e12b82bd857a 0x2dc127808503e5 0x6e2042c09b0b92 0x15cc24941b9849e))))) (q (q (q (q (w 0x12dc12b82b103e7 0x9ec29842b1857a 0x12dc15e82b10b12 0x124a158c2570946) (w 0x9ec17e81d70a1e 0x128c12b84b70b12 0x75401641f383e6 0x6740cb821d047a)) (q (w 0x7cc11381d90442 0xac412b84a3096e 0x19040d7419d857a 0x1ea0ecc2af0b2e) (w 0x111c0ea852b06e2 0x144078844a83ab 0x19c1f183fd019e 0xdac1fe40cf80f6))) (q (q (w 0x11c4067804f082a 0x67405f80e503aa 0x33e22380a9013a 0x111c06785250925) (w 0xd401d85e8819f 0x8a422380cf01d6 0x52067c09b033a 0x33c22f80a709e2)) (q (w 0x26c0ce8229088e 0x87c023845e819f 0x90c117804f00a2 0x14441c385730a3a) (w 0x754238802d0b4a 0x7942a781990336 0x124c266803b03ee 0x67422384b705ce)))) (q (q (q (w 0x105406780ef098e 0xb3a016c4bd07fa 0xb92023c18d05b6 0x33e31f834f020e) (w 0xf92078c0e30181 0x19a20c6c0c1056a 0x26c05b85b101e2 0x70431b824f0602)) (q (w 0x92428982730a1e 0x66e1fa858907de 0xfbc1a480590319 0xfec0a284e280b3) (w 0x66c016805905ce 0x9cc28781c303ae 0xffc2c4824307f2 0xfd41f78513049e))) (q (q (w 0xb202cc3e90492 0xe342ca418d868e 0x97416983a705fa 0x5bc135850d00d2) (w 0x6761a4802c8337 0x15840fb819f0049 0xfe2012c05904e6 0x94262405985ce)) (q (w 0xfec028845c804b 0x75613885dc8383 0x8041f98247095d 0xa2a0f9c22f0462) (w 0x63e15f818f0366 0x15420d9c3410059 0xb242a2421d80e6 0xc0c162825a8443)))))) (q (q (q (q (q (w 0xe7c1ea835706b2 0x5f41c38389082e 0x12bc0b580e901de 0x13241a58349005a) (w 0xe1c2698515025e 0x27425c817d02ea 0x3a407680d501de 0x5d601d846102d6)) (q (w 0x14d4113c6170981 0x5d60ba803b04af 0xe14035810b02d1 0x5d412b80330072) (w 0x5d402181688217 0xd44166825a8087 0x5f410083090616 0xb9c26782a5094a))) (q (q (w 0x14541c983b9070e 0x3bc097837906ee 0x21c32b8327013a 0x42c2308043070a) (w 0xd24016809b0992 0xd14269816901fe 0x10e0ba834b095e 0xe601c86250a95)) (q (w 0x10e1a580430006 0x1ac01080e30439 0x10c4021801b0006 0x8408580e30442) (w 0x3b2043c04300d6 0x1ac043854b02ae 0xec2b640438086 0x1ec0278042810f)))) (q (q (q (w 0x42e03580870076 0x181a01cc0390709 0x55e15081eb05ee 0x21c021804f0a55) (w 0xecc1a5810b0072 0x10e13a81d48073 0x21e1d083d505b9 0xb2083c1070059)) (q (w 0xc44016410b863a 0x756180832482eb 0xb204dc3010135 0xc3c016421d861a) (w 0x816102802c8443 0xb2104c2090059 0xc04108420b8416 0x85618082148423))) (q (q (w 0xb212bc3010699 0x43c016425d8636 0x9c61b4802c821f 0x64213ac42b0059) (w 0xc042a141918602 0xa2e18085c284f7 0x2da152c3010c61 0xc041f840b78602)) (q (w 0x2f618080bc8563 0x18f211ac3010469 0xc0431c42bd8602 0x436086802c857f) (w 0xb2081c1030059 0xc0400a41318262 0xb1618083a2802b 0x212163c61b0059))))) (q (q (q (q (w 0x33c01640858602 0x33e277846e805b 0x84a164c03b09d5 0x17400286890036) (w 0x15d433c4213806a 0x1ac109806f0597 0x15d41778420859b 0x3e109800f0426)) (q (w 0x12c11281210099 0x145c01c404b847a 0x90c1fc813f049e 0x183c17d842c8073) (w 0x37407380390476 0x137c093864701b2 0x132c0ce82cd00ae 0xe61a2816302d6))) (q (q (w 0xcf2026c1410aa5 0x1324313833b0372 0x104401c811d009a 0x132c1a584ab0642) (w 0x58402582070516 0xaec1a282cd00ae 0x9b40b1819d0136 0xb34007805709be)) (q (w 0x15c26f826c8073 0x1242c5404b859a 0x2b407284fd02d2 0xb3402b807b0bde) (w 0xe342a0817a8093 0x50418a832f079a 0xaac15784cb07ae 0xe4025842d0092)))) (q (q (q (w 0x49c0ce83450966 0x3c02b84df00f6 0xabc1364039859a 0x8d4197404b885a) (w 0x14bc0bd404d8cba 0xbbc02683cd071a 0xaac02583d70282 0xd140ce807b09be)) (q (w 0x366166812700ae 0xa8c02480ad0cc1 0x137c03d842d04da 0x26c1a282cd00ae) (w 0x15c26f848b033a 0xbbc06c82cd024e 0x1072007c00f0072 0xbbc28340398bea))) (q (q (w 0x15c22d82cd00f6 0x1240df826c8093 0x3c01c805709be 0xa5a007c2cd0426) (w 0xf54127857b0c02 0x9e4135838908c2 0x1154231840502fa 0x13c012844b08b6)) (q (w 0xd140ce856d0a56 0xa642f280ef0696 0x84c166848d0862 0xbc06380ed013a) (w 0x112c1264039801e 0xd14295804f004a 0x3b404e85e501de 0x31c01c848d005e))))))) (q (q (q (q (q (q (w 0xa7a01cc2cd001e 0x126034826b02e2 0x5b4056c0db01f1 0x2b2063c1010a5a) (w 0x14541c3817b084e 0x27409f8565025a 0x20a056c5f30c16 0x149206cc5f30a52)) (q (w 0xec2bf85750056 0x112c07780ad01b7 0x17cc04e80d9009e 0x11cc18a8222815b) (w 0x12c17b82f506ce 0x1824151842d092a 0xe1c0b9817a8097 0x12c04e812d0a2a))) (q (q (w 0x3bc22580248097 0x12c2d880db013a 0xc01c8529009e 0x4a433d404b8012) (w 0x27406cc3870a2a 0x5cc2bf80ed02f6 0xe40258029004e 0x3640bf4029805e)) (q (w 0x19ec05685608097 0xe402580ef0c46 0x212025c09d0012 0x16ec33680db04de) (w 0xe00480030532 0x13c0bf83af0cf5 0x3b407780270a52 0xa4001804b0c12)))) (q (q (q (w 0x92014c02f0072 0xa41654025827e 0x9602b81a5004a 0x842014c0a70589) (w 0xa6c1e382670326 0x9c00480d70686 0x1234012845a8097 0x18ca042c09b0a52)) (q (w 0x8dc09a82f50236 0xaa405e80eb04f6 0x2404d80a70a06 0x8e06b80c90046) (w 0x324013808504d9 0x14a2056c34501ae 0x9b405680290b3a 0x35c1a280c9004e))) (q (q (w 0x2b409c8256815b 0x29c0308028815b 0x17fc00785e88053 0xb8404d82a305ea) (w 0x35c06580cd068a 0xcba007c26d015a 0xd4c1ec84e10282 0x132415583150642)) (q (w 0x3c06f81a90bce 0xb84265802908b6 0x334065834502ca 0x35c16984ab015a) (w 0x214025400f84da 0xd2c06680c9004e 0x9b40e580d7001e 0x176c06f81a8801f))))) (q (q (q (q (w 0x15540b7867a810b 0x366177865c815b 0x2b206ec3df0545 0x12541d9831501b2) (w 0x8c04280dd0556 0xb4c12b82e10096 0x3c136809b0396 0xa8a011c0d70192)) (q (w 0x31a025c61305ea 0xbbc228865d0c9a 0x2b41778466815b 0x2740118343001e) (w 0x32404d804b014e 0x6ba056c26d01ae 0xabc2cb85ad04a2 0xb6c02580df015a))) (q (q (w 0x324136809b052a 0x10b4011835b01ae 0x14bc2aa40238272 0xbbc1d983150cba) (w 0x21400782d3092a 0x37415581650052 0xb84136809b0196 0x35c01180cd068a)) (q (w 0x9ac1c88320801f 0x8c1ee83588047 0x3c0ce81b302e6 0x3c0d9849505a6) (w 0xa6007818d0d02 0x4d426181070c05 0x33414a82c1005a 0x6cc170819d0192)))) (q (q (q (w 0x13ec24b40ad81ae 0x31e33d865305de 0x5bc0da825902b9 0x17c409640d981de) (w 0x9fa013c027013a 0x9c309804b01b2 0x32406680bf05a6 0x67433d80d705c2)) (q (w 0x9e00781b3092a 0xb4c07783210369 0x6cc24a819d0cf6 0x50411940d9801e) (w 0x3c014813d015a 0xa1409840298766 0x9c06c40ad821a 0xe1c28a837d0762))) (q (q (w 0x189c077813d018e 0x2b4119810b0352 0x76c064833f026a 0x35c1708029078e) (w 0x3c0ce818d0366 0x3c0c6868104da 0x7a401d80ca801f 0xf1c0f881d70b9e)) (q (w 0x332013c00f01ae 0x35c0138345063e 0x76c1b24027801e 0x3c01382e305c2) (w 0xd0c2b5400f81ae 0xa605a80c0804f 0xd5205ac0390181 0x109a063c38907aa)))))) (q (q (q (q (q (w 0x5b40ff40c9870e 0x10442368069084e 0xaac19940cb8956 0x366062865681af) (w 0x95416d81f105f9 0xbbc01e826d0962 0x146c2b240dd8976 0x14405881a10076)) (q (w 0x6ca073c1270962 0x30413680e70256 0x9942de40e788d6 0xd14073810788b2) (w 0x9b40bf83870a2a 0x3cc07a864f01de 0x41a073c0c101ba 0x3d4327826d027e))) (q (q (w 0x30422980dd01e6 0x3761fb845301ce 0xa42073c60d0c59 0x3cc32885ad023e) (w 0xadc14b40f381ea 0x42e0a5864a820f 0x19e207ac42d01ea 0x5040bd410d80d6)) (q (w 0x1cc0d185448237 0x8c4174839c823f 0x53c25781990402 0x47e08f807b009e) (w 0x7cc1ce838d0235 0x47a090c14f0332 0x2ec07e82af0696 0xc407582a301de)))) (q (q (q (w 0x7ca05dc09b0076 0x4b41bc839b0696 0x151403d804f028a 0x4b208fc03b08c2) (w 0x8bc1ce837b0cfa 0x6a414b824303c2 0x4c6050809d01be 0x5a40c080930ba5)) (q (w 0x1ec02784570262 0x16ac01d800900d6 0xa740cc80a10136 0x15d42ce852a8127) (w 0x66408f80930263 0x2ec04e809b0b56 0x179417b80908127 0xa4c073813703ca))) (q (q (w 0xec04d80930542 0x14240df82d48123 0x29c11585350062 0x64c0ea40318076) (w 0xd2c0b181cd024a 0xbdc14980e70b06 0xec07586550546 0x4b41f340938136)) (q (w 0x6640f9839d06f6 0x3c0a7831905f6 0x24c04e80df0696 0x13c1958145029a) (w 0xfc004800508ae 0x3e01d806b00f6 0x115423186050795 0x55c0b581990242))))) (q (q (q (q (w 0x15b407481690696 0x13c22b809b001e 0x24035807b028a 0x244195803b000a) (w 0x16aa002c0310162 0xc400281310136 0x1404d85e8800b 0xcba007c035068a)) (q (w 0x20a01fc3150556 0xd408681690212 0x10b2041c0e5005e 0x24608e81230c4e) (w 0x1252049c11b08c5 0x6f404b40238046 0x138412d804d065e 0xe0c1e983d9073e))) (q (q (w 0xc5410082ab0046 0x10b424a86810cc2 0xd2c04883d702d6 0x2c42fe85d30106) (w 0x3c05080a701c6 0x1a02007c345000a 0x3d407540838696 0x1408580050142)) (q (w 0xc1410080828123 0xcc40d6808a8107 0xe341e18179009a 0xb0c04183bd076e) (w 0xc5421682f305ae 0x197420f83b3092a 0x3bc2f3404d85de 0xf6c155838d02f2)))) (q (q (q (w 0x13404bc3550aaa 0xc5421682ef0cba 0xeca026c3b3092a 0x25e24a842d012e) (w 0x2861d9859107f1 0x34404083170519 0xe341db81790106 0x74405083cd0786)) (q (w 0xecc18a842d05e6 0x344122808a8103 0x13840bc8331065e 0xe0c1ed83d9071a) (w 0x10a42ac80970102 0xbcc18a804d08b6 0xa641d9842d092a 0x2c40028091022a))) (q (q (w 0x1504177852e809b 0xd140078005009a 0xf1404c8088801f 0x3c04d842d009b) (w 0x52007c345000a 0x1400780158136 0x122a002c0c1068a 0xa4c17c81f705de)) (q (w 0xb9c25a400f852a 0xcb2007c4b3001e 0xd2c10a40818486 0x147c1994083833a) (w 0x22e09980ec8113 0x26c218800304ad 0x80c2a685930056 0x11402e80390472)))))))) (q (q (q (q (q (q (q (w 0xe007803b0a26 0x18c2ce80170651 0x11400182150076 0x167400c85508007) (w 0xc102820900c6 0x3c28980450076 0x15d406040038182 0x1760228062802f)) (q (w 0x18e00182390cdd 0xc031801100b9 0x9f4130820e8007 0x176001805f008a) (w 0x100c10d82110319 0xc02f804500ba 0x195415e821c80bb 0x31407580fb01fa))) (q (q (w 0x20c2298535014e 0x86c03c80c10a9a 0x17c02e851303ee 0x3c022800300b6) (w 0x1162c980c08007 0x65a02ec28502e9 0x3c2884063801e 0x20e007851280f3)) (q (w 0x13b2048c00f03f5 0x3c12a4097801e 0x36007800c8133 0x942005c00f0015) (w 0x3c0d040a1801e 0x34600783be8177 0x18d206fc00f0bd9 0x3c31d40e3801e)))) (q (q (q (w 0x3ee007858081cf 0x34a084c00f0c59 0x3c0e240d3801e 0x43600785d28217) (w 0xd8a003c00f000d 0x3c148411d801e 0x486007818e823f 0x10a016c00f0059)) (q (w 0x3c1644043801e 0x3e00780f28247 0x3ce0c3818904ed 0x8fa092c2ef08ed) (w 0x36a096c3ab0006 0x1202bc12300ae 0x494114803b036e 0xf3c19940db833a))) (q (q (w 0xaac241814101e6 0x4b42e485630486 0xd1424280db08f2 0x3040ce809b024a) (w 0x4c602883ec81b7 0x97c054843308f5 0x61c0c280670ade 0xdd409f8578826b)) (q (w 0x4d426f859d07da 0xe741cc837b0742 0x49c01d81310306 0x8a409280db0182) (w 0xfb404e844a81b7 0x3bc17b804f054e 0x2ec02b812303ca 0x30406d8479033e))))) (q (q (q (q (w 0x11fa02bc47f024a 0x15c05dc47d05da 0x36e127812c80af 0x4c624082e708fd) (w 0x1a4204405780ae 0x4d60c3818504be 0x1022021c04304f9 0xdf41cf83d50092)) (q (w 0x3bc0bc83870712 0x29c016867f027a 0x674232816f086e 0x11ec2428057089e) (w 0x49209bc47f031a 0x6cc09b847f03ee 0x25a092c1310176 0x25e0cf812d0492))) (q (q (w 0x113c01c80310029 0x2ec21b812500ae 0xaac0408572802b 0xb9c28184770902) (w 0x9a423f809b05de 0xedc1e183d306ae 0x49418a80f302de 0xc602b844f086e)) (q (w 0x11ec1dd83930269 0x4640a840398686 0xc4c07f83610c7e 0x12c01c83050616) (w 0x10d405e80790c66 0x119401884850136 0x120c05d80a7002a 0x10dc09281870312)))) (q (q (q (w 0x120200ac057089e 0x11fc04d85db05ce 0x15c22780a7024a 0x5605d8015086e) (w 0xc603680550181 0x56405f859501d1 0x14541bf8387019e 0xdd404e812f06ee)) (q (w 0x2426f803b009e 0x11bc08080c100da 0xc422e4009831a 0x26216834b0012) (w 0xb1a018c3af084d 0x4fc0184039814e 0x12e09f84268077 0x3f200ac0150315))) (q (q (w 0x23c0574055857a 0x99c00184de80af 0xcc26d807101f6 0x302001c0c1038e) (w 0xdd4060403381aa 0xd601a80c080e3 0x7e0ac801f02b5 0xdd203cc1ff02f9)) (q (w 0x16b202bc0cd00ae 0x14fa040c1ef0142 0x15a40af408f822e 0x13fc08d40af89ee) (w 0x3c06040bb8aae 0x33629980c0817b 0x34a067c3970825 0x2e607580ed0172)))))) (q (q (q (q (q (w 0x81402ec25d00b9 0x1a403f815c81a7 0x2a6054865880ff 0xa640e4857305e1) (w 0x3a634182de81ab 0x145a061c0c30181 0xcdc2ec40ed82de 0x3ee077817e81e7)) (q (w 0x30204fc09f0181 0xcfc06041178c7e 0x46e04780c08233 0x14fa092c3ad0181) (w 0xb9c26540b98172 0x23c05c412d89a2 0x1da047c0c1014e 0xb406040a78a3a))) (q (q (w 0x2e615a80c0805b 0x2be28a837d015d 0x5ea045c08b0181 0x4be16980c7818e) (w 0xf22075c0eb0181 0x4c60fb85d70782 0x4d6060809b0a05 0x8f2082c1470209)) (q (w 0x7bc04080a1057e 0x2860a482b08103 0x4de15781e1020d 0x4f4189812f0a01) (w 0x19442d6800f02de 0x102a007c1e108c6 0xe841bf848f0092 0x22403b404987aa)))) (q (q (q (w 0x11cc1f584690286 0x12424b40778752 0xdca024c4670912 0xae414040898152) (w 0x7dc2b8811d04fa 0xbe01780c08153 0x302072c0e50181 0x31406040e181c2)) (q (w 0x4762b780c0818b 0x302097c14f0181 0x84060414382ce 0x52e31480c08043) (w 0x3020a6c1f50181 0x17dc060414f85a2 0x56e15280c082af 0x3020afc6450181))) (q (q (w 0xb04060416183ce 0x18603080c082c7 0x302084c1090181 0x42c06041658482) (w 0x59e0fe80c08217 0x3020b4c3d70181 0x48c060416b83da 0x9601280c08247)) (q (w 0x30207ac0f50181 0x21406040d981b2 0x5c61e880c0810b 0x30201cc0390181) (w 0x15c060405580aa 0x28605080c080af 0x302044c0890181 0x2bc060400f801e))))) (q (q (q (q (w 0x13c033868c815f 0x2be09580af0183 0x14e401880c10175 0xc1a018c1410832) (w 0x1a32060c28f0512 0xe1c027837d0226 0x13e0b785b706ce 0x460088075006d)) (q (w 0x104201bc06d0d19 0x10a036c3f90096 0x18c05881d30c92 0x168c06d85cb0106) (w 0xec06740758136 0x2c41fc80510077 0x70401d4083824e 0x2c404182e707f6))) (q (q (w 0x114c04d8127016e 0x3ca01dc395085a 0x94a041c13f00a2 0x3ac09980750c1e) (w 0xe04077838f0736 0x5b4034855700f2 0x172c0138343019e 0x49c21683950076)) (q (w 0x24044402788a6 0x4fc12b80590006 0x10b40968395009e 0x6cc004c02708a6) (w 0xe2400e83e0804f 0x12a00ec06900da 0xb9c04383fb0712 0x33c034826b003a)))) (q (q (q (w 0x4b40c6816f0ad6 0x240138395041a 0x172c08e868c8013 0x960128122803b) (w 0x2c40cc80a702ed 0x9433783eb08d2 0x11cc26b867b03ee 0x9e04d8009024e)) (q (w 0x5040808515015d 0x193405d403b8b96 0x12e06582ef01f2 0x50401d80c9081d) (w 0x3ea02cc22704da 0x172c01d816b070e 0xee0a0812703ee 0xec1a181410095))) (q (q (w 0xce201dc0270012 0xffc05881990486 0x940a2866f0086 0x16401d83b303ee) (w 0x9c04d8009024e 0x20c1fc403b8366 0x15c412784a90162 0x9b417680d50486)) (q (w 0x2409380dd09ae 0x41a025c1b30076 0x12c15781f90132 0xee01d8009024e) (w 0x12fc1138141009d 0x12e13684d70076 0x59c008802b00ad 0x12c05485cb066a))))))) (q (q (q (q (q (q (w 0x9b40fb803b024e 0x172c09840118012 0x12e136803b0012 0x15c06980d10d15) (w 0x3fc346801902a6 0x5bc0ae815900ce 0x2fc26b803b097e 0x172c09381670266)) (q (w 0x12c004818d04da 0x4fc13940118022 0x441be83870b6e 0x4626b803b097e) (w 0x76406f824f0645 0xfc151404b855e 0x155c0ac809d02aa 0x14541be84e10252))) (q (q (w 0x442db83870716 0xfe0b781010136 0xfc0a080250765 0x2012c09b0022) (w 0x157c06381d1048a 0x55418a838301da 0x56400f80c100fa 0xedc1ea81290aae)) (q (w 0xe24029851506fa 0x4042db8367070e 0x1674038400182de 0xc4269401d803a) (w 0x7e013803b092a 0x9405881450001 0x60938027003e 0x66415682ab00ed)))) (q (q (q (w 0x7dc0f580970792 0x4401d867b0b96 0x29c1c3401f8012 0x24c20080b10332) (w 0x7dc04b81eb02e6 0x49c24a84d30b96 0x9600480110076 0x7ac15682870039)) (q (w 0x172c0fb80970792 0x24008803b024e 0x104403f83e0803b 0xbcc024802305de) (w 0x634340816f0076 0xdf41ea82830012 0xecc17583870712 0x400f8025003a))) (q (q (w 0xabc15683348003 0x44004803b03ee 0x2f4025401d8002 0x7e04d804d049e) (w 0x8bc10c81ab0029 0xb64116835500ca 0xe241c5851d07aa 0x1440b785b9070e)) (q (w 0xb4c0588561027e 0x73c121824f022a 0x3bc05e80f50b5e 0x9c42f3809100c6) (w 0x125433d801f0206 0xcac15784d5003a 0x2401d80110002 0x71c0454001824e))))) (q (q (q (q (w 0x106a004c071008a 0x172c001814b006e 0x42a008c2570007 0x41f3401581b2) (w 0x7e30e8550803b 0x28c0148221022d 0x3ac062805501fa 0x15dc2e584f300e2)) (q (w 0x10fa00ec453003a 0x98c12b40238002 0x7dc1e485730086 0x400e81e10b96) (w 0x6ec0cd40238046 0x118c0fb83c9080a 0x172c0c681b308aa 0x74000844d0046))) (q (q (w 0x55c2de810c8047 0x6c40158009024a 0xd0c05c855b003e 0x4142934009803a) (w 0x7a405581090386 0x92c0f881d301d2 0x2e400e8009000e 0xbe41af8572800f)) (q (w 0x58c10f81210156 0xf243378047039a 0x7405c800303ee 0x42004c5cb0046) (w 0x2601180090172 0xc12b80070079 0x172c00480a50142 0xe011801d03be)))) (q (q (q (w 0x58c00586830029 0x82c02e4007803a 0x3a408c800c8013 0x2b4087800901a2) (w 0x6cc0984009831a 0x1a006c5cb003a 0x240c68017015a 0x74001800d014a)) (q (w 0xc7c03840038046 0xc2bb85cb09e6 0x149a001c023003a 0x1e0478035005e) (w 0x4da004c0030859 0x241578001026a 0x4007844c801b 0xabc09a800d0012))) (q (q (w 0x4119400d8012 0xc13640018006 0x57c08d8150801f 0x4d40ad82b300be) (w 0x460048001001e 0x36008800d001d 0x1384066824701ad 0xe2c0d385610752)) (q (w 0xecc0bd805b00be 0xb401c813d000e 0x6cc0b984d50006 0x4004800f001a) (w 0x5940b1800a8007 0x2e13a85c6800f 0x5240078103023d 0x63405680070016)))))) (q (q (q (q (w 0x2400680010006 0x2001c34b0003 0x1bc000400780e6 0x2e03580008013) (w 0x2006c3450001 0x30c000400f833a 0x5609c80008023 0x200bc1430001)) (q (w 0x38c000401d8222 0x9605980008047 0x2013c0f70001 0x2d4000402986ba) (w 0x1600280008057 0x9a000c5d50001 0x9a016c149013e 0x4407280e7028e))) (q (q (w 0x5c3464027805a 0x4bc00f801b0032 0x1ea00bc5cb0052 0x1ea00cc05b006a) (w 0x6e00a80270a12 0x9e01580a5029d 0xc136802b002d 0x340728130802f)) (q (w 0x29400a800100c2 0x38417f4001802e 0x54000801f0bc2 0x7dc0ca8017014a) (w 0x3c4055813a8003 0x340ee81310ae6 0x48417f86830046 0xc0ca800102c2)))) (q (q (q (w 0x9a000c1f7002e 0x9b2003c009000e 0x9b2000c4530002 0x55c1564007800e) (w 0xac2e5814d03ee 0x6c006845304da 0x1c00080170032 0x1040104001802e)) (q (w 0x78c1e28081003a 0x151c34181250322 0x214012811f042e 0x4006800f0136) (w 0x1a34019801c800f 0x5e21680158b96 0x400881710119 0x5c004c00b0012))) (q (q (w 0xac00280950022 0x1582005c00f0002 0x1254340831506de 0x3405880030466) (w 0x4940b48095002a 0x1c01580050022 0x400280950012 0xe007800b0056)) (w 0x19dc2e5809b0025 0x15dc01580050022 0x780010006 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2457762 : (runProg 5 (evenMask 217) (s2457762,get4 s2457762 0) p2457762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h32 h55 h59 h61 h79 h80 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2076,(R Z3939 u76 76),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2499,Z4095,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1248,Z2912,Z1248,Z1248⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3595,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z2154 98),Z3994,(R u65 Z231 65)⟩,⟨Z950,(R (R Z2641 u119 119) u123 123),Z4120,Z950⟩,⟨(R u82 Z1331 82),Z3004,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1790,Z3735,Z1790,Z1790⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2222 u111 111) u123 123),(R Z4028 u23 23),(R u65 Z443 65)⟩,⟨(R Z1046 u23 23),Z2699,Z4156,(R Z1046 u23 23)⟩,⟨(R u32 Z1401 32),(R u127 (R u125 Z3151 125) 127),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z1880,Z3854,Z1880,Z1880⟩⟩,⟨⟨Z558,(R u125 Z2308 125),Z4048,Z558⟩,⟨Z1158,(R Z2801 u117 117),Z1158,Z1158⟩,⟨(R u125 Z1480 125),(R Z3229 u128 128),(R u125 Z1480 125),(R u125 Z1480 125)⟩,⟨Z1985,(R (R Z3913 u72 72) u117 117),Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2096,(R Z3947 u78 78),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u18 Z2551 18) 34),Z4104,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1267,(R (R Z2935 u59 59) u61 61),Z1267,Z1267⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3615,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z238 65),Z2170,(R Z4007 u117 117),(R u65 Z238 65)⟩,⟨Z962,(R (R Z2646 u119 119) u123 123),Z4127,Z962⟩,⟨(R (R Z1363 u31 31) u59 59),Z3016,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R Z1796 u97 97),Z3756,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R u65 Z452 65),(R u112 Z2250 112),(R Z4032 u23 23),(R u65 Z452 65)⟩,⟨(R Z1071 u117 117),Z2706,(R Z4160 u117 117),(R Z1071 u117 117)⟩,⟨Z1429,(R u127 (R u125 Z3163 125) 127),Z1429,Z1429⟩,⟨(R (R Z1899 u97 97) u117 117),Z3861,(R (R Z1899 u97 97) u117 117),(R (R Z1899 u97 97) u117 117)⟩⟩,⟨⟨Z628,Z2329,Z4054,Z628⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u55 Z2811 55) 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1494 u95 95),Z3339,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z3923 u76 76),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2114 u97 97),(R (R Z3956 u78 78) u117 117),(R u65 Z125 65)⟩,⟨(R u82 Z907 82),(R u98 (R u82 Z2577 82) 98),Z4110,(R u82 Z907 82)⟩,⟨Z1285,(R Z2962 u123 123),Z1285,Z1285⟩,⟨(R u98 Z1737 98),Z3632,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2196 u47 47) u59 59),Z4014,(R u79 Z341 79)⟩,⟨(R u18 Z983 18),Z2679,Z4142,(R u18 Z983 18)⟩,⟨Z1370,(R (R Z3094 u59 59) u64 64),Z1370,Z1370⟩,⟨(R u98 Z1827 98),Z3801,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z522,Z2257,Z4038,Z522⟩,⟨(R u18 Z1089 18),(R Z2725 u61 61),Z4164,(R u18 Z1089 18)⟩,⟨(R (R Z1446 u76 76) u96 96),Z3196,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u34 Z1922 34),Z3868,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u79 Z659 79),(R u112 Z2358 112),Z4062,(R u79 Z659 79)⟩,⟨(R u32 Z1202 32),(R u63 (R u55 Z2823 55) 63),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1510,Z3489,Z1510,Z1510⟩,⟨Z2040,(R Z3929 u76 76),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z2125 34),(R Z3960 u78 78),(R u65 Z129 65)⟩,⟨(R u82 Z914 82),Z2594,Z4114,(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),Z2992,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1746,Z3718,Z1746,Z1746⟩⟩,⟨⟨Z345,Z2211,(R Z4022 u23 23),Z345⟩,⟨(R u82 Z1007 82),Z2690,Z4150,(R u82 Z1007 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3835,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z554,Z2285,Z4044,Z554⟩,⟨(R u82 Z1113 82),Z2776,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3201 u61 61) u64 64),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z1942 98),Z3876,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R u112 (R u80 Z2476 80) 112),Z4081,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z2906 u119 119) u128 128),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3578,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u112 Z2051 112),(R (R Z3935 u76 76) u117 117),(R u112 Z2051 112),(R u112 Z2051 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2091,(R (R Z3943 u23 23) u78 78),(R u65 Z24 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2511,Z4099,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1262,Z2922,Z1262,Z1262⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3596,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2157 98),Z3996,(R u65 Z232 65)⟩,⟨Z952,(R (R Z2642 u119 119) u123 123),Z4121,Z952⟩,⟨(R u82 Z1332 82),Z3007,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1791,Z3737,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z446 65),Z2223,(R (R Z4029 u23 23) u117 117),(R u65 Z446 65)⟩,⟨Z1051,(R u55 Z2701 55),Z4157,Z1051⟩,⟨Z1404,(R u127 (R u125 Z3153 125) 127),Z1404,Z1404⟩,⟨Z1882,Z3858,Z1882,Z1882⟩⟩,⟨⟨(R Z562 u76 76),(R u125 Z2310 125),Z4049,(R Z562 u76 76)⟩,⟨Z1161,(R Z2802 u117 117),Z1161,Z1161⟩,⟨(R u125 Z1482 125),Z3317,(R u125 Z1482 125),(R u125 Z1482 125)⟩,⟨Z1991,(R Z3915 u72 72),Z1991,Z1991⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2100,(R Z3949 u78 78),(R u65 Z29 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u18 Z2557 18) 34),Z4107,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1273,(R (R Z2938 u59 59) u61 61),Z1273,Z1273⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3616,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2191 u47 47) u59 59),(R Z4008 u117 117),(R u65 Z239 65)⟩,⟨Z963,Z2647,(R Z4128 u117 117),Z963⟩,⟨(R (R Z1364 u31 31) u59 59),Z3071,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 Z1803 34),Z3763,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z455,Z2252,(R Z4033 u23 23),Z455⟩,⟨(R Z1072 u117 117),Z2710,(R Z4161 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1441 u76 76) u96 96),(R u127 (R u125 Z3166 125) 127),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R (R Z1901 u97 97) u117 117),Z3863,(R (R Z1901 u97 97) u117 117),(R (R Z1901 u97 97) u117 117)⟩⟩,⟨⟨(R u79 Z656 79),Z2339,Z4059,(R u79 Z656 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u55 Z2814 55) 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z3341,Z1500,Z1500⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z3924 u76 76),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2115 u97 97),(R Z3957 u78 78),(R u65 Z126 65)⟩,⟨(R u82 Z909 82),(R u98 (R u82 Z2583 82) 98),Z4111,(R u82 Z909 82)⟩,⟨Z1286,Z2965,Z1286,Z1286⟩,⟨(R u98 Z1739 98),Z3639,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z342,Z2198,(R Z4017 u23 23),Z342⟩,⟨(R u82 Z997 82),Z2680,(R Z4144 u117 117),(R u82 Z997 82)⟩,⟨Z1381,(R (R Z3096 u59 59) u64 64),Z1381,Z1381⟩,⟨(R u98 Z1828 98),Z3813,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z532,(R u112 Z2261 112),Z4039,Z532⟩,⟨(R u82 Z1103 82),Z2753,Z4167,(R u82 Z1103 82)⟩,⟨Z1447,(R (R Z3198 u61 61) u64 64),Z1447,Z1447⟩,⟨(R u98 Z1932 98),Z3873,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u79 Z660 79),(R u112 Z2367 112),Z4063,(R u79 Z660 79)⟩,⟨Z1212,Z2859,Z1212,Z1212⟩,⟨(R u32 Z1516 32),Z3525,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 Z2042 112),(R Z3930 u76 76),(R u112 Z2042 112),(R u112 Z2042 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2145 98),(R Z3982 u23 23),(R u65 Z130 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2623,Z4117,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),Z2994,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1778,Z3722,Z1778,Z1778⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2217 u111 111) u123 123),(R Z4023 u23 23),(R u79 Z346 79)⟩,⟨(R u82 Z1009 82),Z2691,(R Z4153 u117 117),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1852,Z3840,Z1852,Z1852⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2297 u47 47) u61 61),(R Z4045 u117 117),(R u79 Z555 79)⟩,⟨(R u82 Z1115 82),Z2793,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u125 Z3208 125),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1943 98),Z3879,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u112 (R u80 Z2479 80) 112),Z4083,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R Z2907 u119 119) u128 128),(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3579,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u112 Z2054 112),(R Z3936 u76 76),(R u112 Z2054 112),(R u112 Z2054 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2093,(R Z3944 u78 78),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2537 u97 97) u117 117),Z4101,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1264,(R (R Z2933 u59 59) u61 61),Z1264,Z1264⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3613,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2158 98),Z4004,(R u65 Z233 65)⟩,⟨Z960,(R Z2643 u119 119),Z4122,Z960⟩,⟨Z1337,Z3012,Z1337,Z1337⟩,⟨Z1792,Z3739,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z447 65),Z2231,(R Z4030 u23 23),(R u65 Z447 65)⟩,⟨Z1052,(R u55 Z2703 55),(R Z4158 u117 117),Z1052⟩,⟨(R u32 Z1413 32),(R u127 (R u125 Z3154 125) 127),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z1887,Z3859,Z1887,Z1887⟩⟩,⟨⟨(R Z590 u16 16),(R u125 Z2322 125),Z4051,(R Z590 u16 16)⟩,⟨Z1167,(R Z2804 u117 117),Z1167,Z1167⟩,⟨(R u125 Z1491 125),Z3333,(R u125 Z1491 125),(R u125 Z1491 125)⟩,⟨Z1997,(R Z3921 u76 76),Z1997,Z1997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2106,(R Z3950 u78 78),(R u65 Z31 65)⟩,⟨(R u82 Z902 82),(R u34 (R u18 Z2560 18) 34),Z4108,(R u82 Z902 82)⟩,⟨Z1274,(R u125 Z2955 125),Z1274,Z1274⟩,⟨(R u98 Z1735 98),Z3619,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z262,(R (R Z2193 u47 47) u59 59),Z4010,Z262⟩,⟨Z964,Z2670,Z4129,Z964⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3092 u59 59) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 Z1813 34),Z3769,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u112 Z2254 112),Z4034,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R Z1074 u117 117),(R u55 Z2712 55),Z4162,(R Z1074 u117 117)⟩,⟨(R (R Z1443 u76 76) u96 96),(R u125 (R Z3175 u117 117) 125),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z1903 u97 97) u117 117),Z3864,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩,⟨⟨(R u79 Z657 79),(R u112 Z2356 112),(R Z4060 u117 117),(R u79 Z657 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u55 Z2817 55) 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u32 Z1503 32),Z3434,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z3926 u76 76),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2116 u97 97),(R Z3958 u78 78),(R u65 Z127 65)⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2586 82) 98),Z4112,(R u82 Z910 82)⟩,⟨Z1288,Z2966,Z1288,Z1288⟩,⟨(R u98 Z1740 98),Z3670,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u79 Z343 79),Z2200,(R Z4018 u23 23),(R u79 Z343 79)⟩,⟨(R u82 Z998 82),Z2681,Z4146,(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3112,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3817,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u112 Z2266 112),Z4040,(R u79 Z550 79)⟩,⟨(R u82 Z1107 82),Z2755,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1455,(R (R Z3199 u61 61) u64 64),Z1455,Z1455⟩,⟨(R u98 Z1936 98),Z3874,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R Z669 u78 78),(R u112 Z2369 112),Z4064,(R Z669 u78 78)⟩,⟨Z1215,Z2898,Z1215,Z1215⟩,⟨Z1533,Z3572,Z1533,Z1533⟩,⟨Z2043,(R Z3933 u76 76),Z2043,Z2043⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u98 Z2148 98),Z3984,(R u1 Z200 1)⟩,⟨Z917,Z2630,Z4118,Z917⟩,⟨(R u82 Z1325 82),Z2995,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1780,Z3724,Z1780,Z1780⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2219 u111 111) u123 123),(R Z4024 u23 23),(R u1 Z424 1)⟩,⟨(R u82 Z1011 82),Z2696,Z4154,(R u82 Z1011 82)⟩,⟨Z1394,(R (R Z3120 u123 123) u128 128),Z1394,Z1394⟩,⟨Z1866,Z3841,Z1866,Z1866⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2300 u47 47) u61 61),Z4046,(R u79 Z556 79)⟩,⟨(R u82 Z1120 82),Z2794,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u125 Z3209 125),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z1948 98),Z3881,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4091,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2909 u119 119) u128 128),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3589,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,⟨(R Z2060 u72 72),(R Z3937 u76 76),(R Z2060 u72 72),(R Z2060 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2094,(R Z3945 u78 78),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2539 u97 97) u117 117),Z4103,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1265,(R (R Z2934 u59 59) u61 61),Z1265,Z1265⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3614,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2160 98),Z4006,(R u65 Z237 65)⟩,⟨Z961,(R (R Z2645 u119 119) u123 123),Z4123,Z961⟩,⟨Z1341,Z3015,Z1341,Z1341⟩,⟨(R Z1794 u97 97),Z3741,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u65 Z449 65),Z2233,(R Z4031 u23 23),(R u65 Z449 65)⟩,⟨Z1063,(R u55 Z2704 55),(R Z4159 u117 117),Z1063⟩,⟨Z1424,(R u127 (R u125 Z3162 125) 127),Z1424,Z1424⟩,⟨Z1893,Z3860,Z1893,Z1893⟩⟩,⟨⟨Z618,(R Z2324 u111 111),Z4053,Z618⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u55 Z2808 55) 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u125 Z1493 125),Z3337,(R u125 Z1493 125),(R u125 Z1493 125)⟩,⟨(R (R Z2005 u111 111) u119 119),(R (R Z3922 u23 23) u76 76),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z2112 u97 97),(R Z3955 u78 78),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2561 18) 34),(R Z4109 u117 117),(R u82 Z906 82)⟩,⟨Z1277,(R u125 Z2956 125),Z1277,Z1277⟩,⟨(R u98 Z1736 98),Z3620,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2195 u47 47) u59 59),Z4012,(R u79 Z340 79)⟩,⟨Z967,Z2678,Z4131,Z967⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3093 u59 59) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1826 98),Z3794,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z512,(R u112 Z2255 112),Z4036,Z512⟩,⟨(R u18 Z1082 18),(R u55 Z2716 55),Z4163,(R u18 Z1082 18)⟩,⟨(R (R Z1445 u76 76) u96 96),Z3177,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z1905,Z3866,Z1905,Z1905⟩⟩,⟨⟨(R u79 Z658 79),(R u112 Z2357 112),Z4061,(R u79 Z658 79)⟩,⟨Z1182,(R u63 (R u55 Z2820 55) 63),Z1182,Z1182⟩,⟨(R u32 Z1504 32),Z3452,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2039 112),(R Z3928 u76 76),(R u112 Z2039 112),(R u112 Z2039 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z2122 34),(R Z3959 u78 78),(R u65 Z128 65)⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2587 82) 98),Z4113,(R u82 Z912 82)⟩,⟨(R u82 Z1316 82),Z2989,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3716,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u79 Z344 79),Z2205,(R Z4020 u23 23),(R u79 Z344 79)⟩,⟨(R u82 Z1000 82),Z2682,Z4148,(R u82 Z1000 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3113,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1837 98),Z3833,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 Z551 79),(R Z2273 u76 76),Z4043,(R u79 Z551 79)⟩,⟨(R u82 Z1109 82),Z2762,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1464,(R (R Z3200 u61 61) u64 64),Z1464,Z1464⟩,⟨(R u98 Z1937 98),Z3875,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R Z695 u16 16),(R Z2380 u78 78),Z4079,(R Z695 u16 16)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2904,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z3574,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R u112 Z2045 112),(R Z3934 u76 76),(R u112 Z2045 112),(R u112 Z2045 112)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 Z2151 98),Z3993,(R u1 Z211 1)⟩,⟨Z948,Z2636,(R Z4119 u117 117),Z948⟩,⟨(R u82 Z1329 82),Z3003,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1789,Z3733,Z1789,Z1789⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2221 u111 111) u123 123),(R Z4027 u23 23),(R u65 Z434 65)⟩,⟨Z1023,Z2697,Z4155,Z1023⟩,⟨(R u32 Z1400 32),(R (R Z3122 u123 123) u128 128),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z1875,Z3848,Z1875,Z1875⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2302 u47 47) u61 61),Z4047,(R u79 Z557 79)⟩,⟨Z1156,Z2795,Z1156,Z1156⟩,⟨(R (R Z1473 u31 31) u61 61),(R u125 Z3211 125),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z1958,(R (R Z3900 u23 23) u72 72),Z1958,Z1958⟩⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z2488,(R Z4093 u117 117),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,(R (R Z2910 u119 119) u128 128),Z1235,Z1235⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z3591,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,⟨Z2064,(R Z3938 u76 76),Z2064,Z2064⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2457762 ok2457762)
