import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2499738 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094009373) (lf 1974385) (lf 141838208024582)) (node (lf 1204243) (lf 6241755211) (lf 3211569) (lf 1204243)) (node (lf 1482921) (lf 119860996235410) (lf 131955220676686) (lf 1482921)) (node (lf 97318524510375) (lf 139103322218701) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 11208417415) (lf 1679561) (lf 1085497268139327664) (lf 11208417415)) (node (lf 116560313360530) (lf 43985767317574) (lf 3244381) (lf 116560313360530)) (node (lf 1044931881915957384) (lf 5906251846) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11216124826914795126800) (lf 123709555343520) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 11476885643) (lf 5973352521) (lf 2072701) (lf 11476885643)) (node (lf 120407060603027) (lf 53331750412305) (lf 123154966773776) (lf 120407060603027)) (node (lf 129204361715851) (lf 50583642390554) (lf 129204361715851) (lf 129204361715851)) (node (lf 12550840499) (lf 1925227) (lf 12550840499) (lf 12550840499))) (node (node (lf 96216999387275) (lf 50033081278475) (lf 3260675) (lf 96216999387275)) (node (lf 1812127759) (lf 123709085573265) (lf 123155772080156) (lf 1812127759)) (node (lf 15906218155) (lf 68725987057749) (lf 15906218155) (lf 15906218155)) (node (lf 32989308665882) (lf 68726792478765) (lf 32989308665882) (lf 32989308665882)))) (node (node (node (lf 9799024774) (lf 139100906021045) (lf 62129655578704) (lf 9799024774)) (node (lf 3422773267) (lf 7315628109) (lf 3326259) (lf 3422773267)) (node (lf 3154436103) (lf 6241820755) (lf 131956025983066) (lf 3154436103)) (node (lf 96768768688294) (lf 8265136760400524181660) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 109962438189190) (lf 1630279) (lf 6577340466) (lf 109962438189190)) (node (lf 10134634630) (lf 114912858300559) (lf 3309933) (lf 10134634630)) (node (lf 58827831877675) (lf 1777753) (lf 58827831877675) (lf 58827831877675)) (node (lf 132503030849705) (lf 6980124742) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 918828891648401546) (lf 15638012103) (lf 68727262117948) (lf 918828891648401546)) (node (lf 120409073868947) (lf 62128917192777) (lf 1277980) (lf 120409073868947)) (node (lf 1053937981860438154) (lf 120410684874907) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443154611) (lf 59380809154602) (lf 16443154611) (lf 16443154611))) (node (node (lf 113811198697611) (lf 12175328513094859710474) (lf 3244303) (lf 113811198697611)) (node (lf 1745010702) (lf 132506252353737) (lf 119858445107246) (lf 1745010702)) (node (lf 12684992653) (lf 68725987057693) (lf 12684992653) (lf 12684992653)) (node (lf 103916399648923) (lf 13429788191944845393964) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 2617434119) (lf 139100905971869) (lf 132507057856721) (lf 2617434119)) (node (lf 14161191059) (lf 13758980237) (lf 3260741) (lf 14161191059)) (node (lf 11342766215) (lf 14832804051) (lf 138553498501216) (lf 11342766215)) (node (lf 96218677297294) (lf 53332488618016) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 2885804043) (lf 5302181895) (lf 8389566549) (lf 2885804043)) (node (lf 50031738724379) (lf 114363102445710) (lf 3187075) (lf 50031738724379)) (node (lf 10994736874783114616842) (lf 729161) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 797232803100295312) (lf 1908841) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 3154255887) (lf 14027399305) (lf 139104597410012) (lf 3154255887)) (node (lf 981886983751221386) (lf 101553901283135817486237712) (lf 1785946) (lf 981886983751221386)) (node (lf 4094009387) (lf 120410617757850) (lf 4094009387) (lf 4094009387)) (node (lf 1466535) (lf 15839617194) (lf 1466535) (lf 1466535))) (node (node (lf 44533509398543) (lf 129207314800843) (lf 3227941) (lf 44533509398543)) (node (lf 6509830173) (lf 1728595) (lf 119859250413626) (lf 6509830173)) (node (lf 26941189349415) (lf 123709890977997) (lf 26941189349415) (lf 26941189349415)) (node (lf 103366643826842) (lf 132507057873069) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 13355786375) (lf 499761) (lf 132506990739664) (lf 13355786375)) (node (lf 12013756563) (lf 15906480269) (lf 3342667) (lf 12013756563)) (node (lf 15637749927) (lf 16443449557) (lf 15637749927) (lf 15637749927)) (node (lf 7583703087) (lf 123709823844560) (lf 7583703087) (lf 7583703087))) (node (node (lf 13624254603) (lf 13423403142) (lf 958569) (lf 13624254603)) (node (lf 6107127819) (lf 62127843434573) (lf 95667175669776) (lf 6107127819)) (node (lf 102815948431499) (lf 1794139) (lf 102815948431499) (lf 102815948431499)) (node (lf 1080961228892078224) (lf 132506789159081) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 3154239495) (lf 50033081294923) (lf 1139544861982818492) (lf 3154239495)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 2064508) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 68725987057755) (lf 7315365933) (lf 7315365933)) (node (lf 33539064487963) (lf 68727060930667) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 7674566190327676371080) (lf 981897982156300426) (lf 3211559) (lf 7674566190327676371080)) (node (lf 123705863938193) (lf 6107586579) (lf 138550948364346) (lf 123705863938193)) (node (lf 26391433527334) (lf 139103053766861) (lf 26391433527334) (lf 26391433527334)) (node (lf 4094124077) (lf 139104127393965) (lf 4094124077) (lf 4094124077))))) (node (node (node (node (lf 1138823) (lf 8389107757) (lf 62129722695761) (lf 1138823)) (node (lf 1812127763) (lf 7315497035) (lf 3162419) (lf 1812127763)) (node (lf 1482925) (lf 14228807826) (lf 138552290541646) (lf 1482925)) (node (lf 97318524510351) (lf 139103322218653) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 13355901063) (lf 1745097) (lf 7785431122) (lf 13355901063)) (node (lf 1237015) (lf 43985767317518) (lf 3318163) (lf 1237015)) (node (lf 1400875) (lf 5906251798) (lf 1400875) (lf 1400875)) (node (lf 97318524526737) (lf 1013430876934635680) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13624369291) (lf 7047094345) (lf 68727329366109) (lf 13624369291)) (node (lf 102814874558603) (lf 62127843434513) (lf 128652524994576) (lf 102814874558603)) (node (lf 129205167022219) (lf 50033282596890) (lf 129205167022219) (lf 129205167022219)) (node (lf 12550824083) (lf 58830516477995) (lf 12550824083) (lf 12550824083))) (node (node (lf 96216999387271) (lf 58829174300683) (lf 3293443) (lf 96216999387271)) (node (lf 2147696662) (lf 132505178595473) (lf 128653330300956) (lf 2147696662)) (node (lf 12685025453) (lf 53332555767837) (lf 12685025453) (lf 12685025453)) (node (lf 32989308600346) (lf 68727060930637) (lf 32989308600346) (lf 32989308600346)))) (node (node (node (lf 1105927) (lf 103916399599773) (lf 62129655578672) (lf 1105927)) (node (lf 5570256915) (lf 14027432139) (lf 3350935) (lf 5570256915)) (node (lf 161631296610310) (lf 6241853525) (lf 138553095848026) (lf 161631296610310)) (node (lf 792729753094504590) (lf 9298154428528259072156) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 109962438246537) (lf 5302198343) (lf 2007157) (lf 109962438246537)) (node (lf 1269787) (lf 114363102478534) (lf 3342701) (lf 1269787)) (node (lf 58827831894059) (lf 729173) (lf 58827831894059) (lf 58827831894059)) (node (lf 132503030849681) (lf 6980124710) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 918828892453707914) (lf 13490512009) (lf 68726725247036) (lf 918828892453707914)) (node (lf 120409073868939) (lf 53331750363153) (lf 1425454) (lf 120409073868939)) (node (lf 1053944578930204810) (lf 120960977617098) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12685058197) (lf 58830449360938) (lf 12685058197) (lf 12685058197))) (node (node (lf 113811198697607) (lf 12175328519691929477130) (lf 3244315) (lf 113811198697607)) (node (lf 1318945) (lf 123709085524113) (lf 123156980039726) (lf 1318945)) (node (lf 15906349229) (lf 105180088500219139439820828) (lf 15906349229) (lf 15906349229)) (node (lf 103916399583387) (lf 13429788193594314162220) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 4764917767) (lf 139100905906333) (lf 132507057856689) (lf 4764917767)) (node (lf 10403111059) (lf 14832771277) (lf 3293509) (lf 10403111059)) (node (lf 11745419399) (lf 16443416787) (lf 131957099724906) (lf 11745419399)) (node (lf 1450033) (lf 53332220182560) (lf 1450033) (lf 1450033))) (node (node (lf 5033287691) (lf 581639) (lf 139104664330421) (lf 5033287691)) (node (lf 3959644179) (lf 113813011087502) (lf 3219847) (lf 3959644179)) (node (lf 10994736881380184383498) (lf 6510288981) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1080961229026328744) (lf 925801) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 5301739535) (lf 15638143177) (lf 139104597409980) (lf 5301739535)) (node (lf 1286173) (lf 123709085573325) (lf 1835104) (lf 1286173)) (node (lf 7315234859) (lf 1810525) (lf 7315234859) (lf 7315234859)) (node (lf 1368215) (lf 129758144315562) (lf 1368215) (lf 1368215))) (node (node (lf 97317584773263) (lf 120410416439435) (lf 3309861) (lf 97317584773263)) (node (lf 270353) (lf 696403) (lf 123157785346106) (lf 270353)) (node (lf 26941189349391) (lf 139103322218715) (lf 26941189349391) (lf 26941189349391)) (node (lf 103366643761306) (lf 139104127639725) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 10134610055) (lf 401441) (lf 132506990739632) (lf 10134610055)) (node (lf 14161240211) (lf 1695823) (lf 3244369) (lf 14161240211)) (node (lf 11879653513) (lf 16443482325) (lf 11879653513) (lf 11879653513)) (node (lf 3288702993) (lf 1013430876934635680) (lf 3288702993) (lf 3288702993))) (node (node (lf 10403045515) (lf 1646665) (lf 958553) (lf 10403045515)) (node (lf 6107389979) (lf 53331750412361) (lf 102264245534736) (lf 6107389979)) (node (lf 129205167038635) (lf 51133398212635) (lf 129205167038635) (lf 129205167038635)) (node (lf 1466419) (lf 16108036296) (lf 1466419) (lf 1466419))) (node (node (lf 5301723143) (lf 58829174317131) (lf 3162371) (lf 5301723143)) (node (lf 8117414157133615939724) (lf 132505178595529) (lf 102265050841116) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 53332555816989) (lf 11879686315) (lf 11879686315)) (node (lf 33539064422427) (lf 62129722712141) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 7674638247921714299016) (lf 1053955576194228362) (lf 3162411) (lf 7674638247921714299016)) (node (lf 10805805200) (lf 679955) (lf 119860592590926) (lf 10805805200)) (node (lf 26391433527310) (lf 139103053766813) (lf 26391433527310) (lf 26391433527310)) (node (lf 4094124061) (lf 1080994218401956012) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1204359) (lf 8389107741) (lf 62129722695729) (lf 1204359)) (node (lf 3422740499) (lf 6241787981) (lf 3277107) (lf 3422740499)) (node (lf 12081004712) (lf 14631461010) (lf 123159932829786) (lf 12081004712)) (node (lf 96218744414351) (lf 139103053717661) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13356032135) (lf 1745101) (lf 7785431090) (lf 13356032135)) (node (lf 188435) (lf 43985767284750) (lf 3178861) (lf 188435)) (node (lf 32438747504683) (lf 5906153494) (lf 32438747504683) (lf 32438747504683)) (node (lf 132503030849709) (lf 876643) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 13624500363) (lf 14027399367) (lf 68727262249052) (lf 13624500363)) (node (lf 120407060603019) (lf 62128917192781) (lf 131951059927056) (lf 120407060603019)) (node (lf 837765199746654346) (lf 121510733439179) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102266662445202) (lf 59380809351242) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 113809185431687) (lf 58829979607051) (lf 3326211) (lf 113809185431687)) (node (lf 2147696654) (lf 132506252353741) (lf 131951865233436) (lf 2147696654)) (node (lf 11879686285) (lf 68725987057741) (lf 11879686285) (lf 11879686285)) (node (lf 32438948806682) (lf 68727060930605) (lf 32438948806682) (lf 32438948806682)))) (node (node (node (lf 1543626759) (lf 139100906021037) (lf 62129655382064) (lf 1543626759)) (node (lf 5570453523) (lf 14832738507) (lf 3178821) (lf 5570453523)) (node (lf 11745435815) (lf 7852499029) (lf 128657893703776) (lf 11745435815)) (node (lf 96768768688270) (lf 1843297) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1138699) (lf 598087) (lf 1024117) (lf 1138699)) (node (lf 3959660571) (lf 936862535504150670) (lf 3285391) (lf 3959660571)) (node (lf 58827026554891) (lf 6510288969) (lf 58827026554891) (lf 58827026554891)) (node (lf 132503030833297) (lf 6979895334) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1171471) (lf 14564335817) (lf 139104664527069) (lf 1171471)) (node (lf 837755303000948874) (lf 62128917192721) (lf 1523770) (lf 837755303000948874)) (node (lf 1417261) (lf 120960977617050) (lf 1417261) (lf 1417261)) (node (lf 16443220149) (lf 130307900137643) (lf 16443220149) (lf 16443220149))) (node (node (lf 783705509597364358) (lf 120410416455883) (lf 3178789) (lf 783705509597364358)) (node (lf 2214830097) (lf 132506252353681) (lf 131953073193006) (lf 2214830097)) (node (lf 15906218125) (lf 105181121517887267174711324) (lf 15906218125) (lf 15906218125)) (node (lf 102816351084699) (lf 139104396091627) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 4765048839) (lf 851282596235411612) (lf 132507057660081) (lf 4765048839)) (node (lf 12013723795) (lf 15906513101) (lf 3342661) (lf 12013723795)) (node (lf 95668787273862) (lf 14295916693) (lf 138554169589866) (lf 95668787273862)) (node (lf 3288719405) (lf 123709890961617) (lf 3288719405) (lf 3288719405))) (node (node (lf 2885902347) (lf 113812943986823) (lf 16913440948) (lf 2885902347)) (node (lf 6107127827) (lf 1712209) (lf 1179664) (lf 6107127827)) (node (lf 102816082665643) (lf 6510288969) (lf 102816082665643) (lf 102816082665643)) (node (lf 1080961229026328720) (lf 860233) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 3154239499) (lf 14564270217) (lf 139104597278908) (lf 3154239499)) (node (lf 6936696433977169445004) (lf 132505178595533) (lf 1917034) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 53332555817045) (lf 4094042157) (lf 4094042157)) (node (lf 11946737814) (lf 15772237994) (lf 11946737814) (lf 11946737814))) (node (node (lf 97317584773257) (lf 129206509461643) (lf 3326245) (lf 97317584773257)) (node (lf 794657) (lf 6107603027) (lf 128655343566906) (lf 794657)) (node (lf 26941189316623) (lf 123709890977949) (lf 26941189316623) (lf 26941189316623)) (node (lf 102816283967642) (lf 139104396091597) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 11208351879) (lf 4026925088) (lf 132506990543024) (lf 11208351879)) (node (lf 14161436819) (lf 44535523106831) (lf 3260753) (lf 14161436819)) (node (lf 15637815465) (lf 14832803989) (lf 15637815465) (lf 15637815465)) (node (lf 7583703085) (lf 123709823844512) (lf 7583703085) (lf 7583703085))) (node (node (lf 11476787339) (lf 5436416071) (lf 860249) (lf 11476787339)) (node (lf 85232590957988797898440714) (lf 62127843434569) (lf 113259361976336) (lf 85232590957988797898440714)) (node (lf 102816082649227) (lf 50583642456138) (lf 102816082649227) (lf 102816082649227)) (node (lf 3959840787) (lf 16108036264) (lf 3959840787) (lf 3959840787))) (node (node (lf 5301985295) (lf 58829979623499) (lf 3187075) (lf 5301985295)) (node (lf 8117414155484147122316) (lf 114912858284177) (lf 113260167282716) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 68725718605901) (lf 12684992683) (lf 12684992683)) (node (lf 32439015923739) (lf 62129722712109) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 7674638256168252850316) (lf 1053962173263995018) (lf 3244331) (lf 7674638256168252850316)) (node (lf 2392108) (lf 6107586579) (lf 123159127523406) (lf 2392108)) (node (lf 26391433494542) (lf 139103322218709) (lf 26391433494542) (lf 26391433494542)) (node (lf 8389107771) (lf 1135037413930401964) (lf 8389107771) (lf 8389107771))))) (node (node (node (node (lf 1204363) (lf 103916399665309) (lf 62129722499121) (lf 1204363)) (node (lf 5570224147) (lf 7315529805) (lf 3309875) (lf 5570224147)) (node (lf 1368103) (lf 1744981) (lf 128657491050586) (lf 1368103)) (node (lf 792729753094504590) (lf 139103053652125) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 7305658333200028598407) (lf 14228750536) (lf 7785300018) (lf 7305658333200028598407)) (node (lf 188423) (lf 43435675926542) (lf 3244397) (lf 188423)) (node (lf 58827026571307) (lf 5503500310) (lf 58827026571307) (lf 58827026571307)) (node (lf 97318524493969) (lf 7047241767) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 86321394720907) (lf 14564270279) (lf 68727262249020) (lf 86321394720907)) (node (lf 120409073885339) (lf 53331750395921) (lf 138548129792016) (lf 120409073885339)) (node (lf 1053944579064430763) (lf 121510733373595) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12685058227) (lf 59380809351210) (lf 12685058227) (lf 12685058227))) (node (node (lf 113811198713999) (lf 12175256455500821782538) (lf 3350935) (lf 113811198713999)) (node (lf 2147663886) (lf 123709085556881) (lf 138548935098396) (lf 2147663886)) (node (lf 15906250925) (lf 53332555702301) (lf 15906250925) (lf 15906250925)) (node (lf 103916399648939) (lf 13429734148749316948012) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 4764852231) (lf 139100906021021) (lf 62129386946608) (lf 4764852231)) (node (lf 10403094675) (lf 15906480331) (lf 3227973) (lf 10403094675)) (node (lf 96218610196615) (lf 14564368595) (lf 131956428636256) (lf 96218610196615)) (node (lf 96768768655502) (lf 53332488683552) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1812062219) (lf 647239) (lf 958549) (lf 1812062219)) (node (lf 6107144219) (lf 114363102478478) (lf 3252619) (lf 6107144219)) (node (lf 58827831861259) (lf 794713) (lf 58827831861259) (lf 58827831861259)) (node (lf 132503030800529) (lf 6577242150) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1140973579) (lf 15638077641) (lf 139104127525053) (lf 1140973579)) (node (lf 981870491076804746) (lf 101553310987325458780586000) (lf 1687630) (lf 981870491076804746)) (node (lf 3288703019) (lf 120960977551514) (lf 3288703019) (lf 3288703019)) (node (lf 1098981675319574676) (lf 15839617226) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 1187857) (lf 129206509478091) (lf 3195173) (lf 1187857)) (node (lf 270365) (lf 8265082710607389065360) (lf 113262180548666) (lf 270365)) (node (lf 1433647) (lf 123709890978005) (lf 1433647) (lf 1433647)) (node (lf 103366643826858) (lf 132507057873101) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 9597689991) (lf 1135011022027194524) (lf 132506789224625) (lf 9597689991)) (node (lf 14161207443) (lf 15906611405) (lf 3244363) (lf 14161207443)) (node (lf 11879653543) (lf 14832836821) (lf 138554572243056) (lf 11879653543)) (node (lf 3288719377) (lf 123709622460577) (lf 3288719377) (lf 3288719377))) (node (node (lf 5033385995) (lf 13826064583) (lf 16443408564) (lf 5033385995)) (node (lf 3959644171) (lf 53331750412365) (lf 85771570872336) (lf 3959644171)) (node (lf 129204361732267) (lf 14564360392) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080961229026295952) (lf 7584161865) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 5301723147) (lf 1663051) (lf 139104060407996) (lf 5301723147)) (node (lf 8117288054694580748428) (lf 114912858316945) (lf 1966192) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 53332555817037) (lf 7315267629) (lf 7315267629)) (node (lf 1531963) (lf 1941613) (lf 1531963) (lf 1531963))) (node (node (lf 6493974569610265067656) (lf 129207314768011) (lf 3162407) (lf 6493974569610265067656)) (node (lf 6509830173) (lf 745555) (lf 131953878499386) (lf 6509830173)) (node (lf 25841409253391) (lf 139103053766869) (lf 25841409253391) (lf 25841409253391)) (node (lf 1548349) (lf 139104396091565) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13355835527) (lf 178126521466952) (lf 132506722107568) (lf 13355835527)) (node (lf 7748434236364146507923) (lf 43435743043599) (lf 3342673) (lf 7748434236364146507923)) (node (lf 15637749897) (lf 5973368855) (lf 15637749897) (lf 15637749897)) (node (lf 7583703057) (lf 123709823778976) (lf 7583703057) (lf 7583703057))) (node (node (lf 13624270987) (lf 5973286983) (lf 7785480280) (lf 13624270987)) (node (lf 102814874558611) (lf 62128917192783) (lf 119856431841296) (lf 102814874558611)) (node (lf 129205167055019) (lf 50583642456090) (lf 129205167055019) (lf 129205167055019)) (node (lf 168229171781650) (lf 15638003880) (lf 168229171781650) (lf 168229171781650))) (node (node (lf 81605370723237347941498886) (lf 58829979639883) (lf 3227907) (lf 81605370723237347941498886)) (node (lf 2214813719) (lf 132506252353743) (lf 119857237147676) (lf 2214813719)) (node (lf 11611234445) (lf 68725718605853) (lf 11611234445) (lf 11611234445)) (node (lf 32989308665898) (lf 68726792478797) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 7674638256168252850312) (lf 5436448843) (lf 3309867) (lf 7674638256168252850312)) (node (lf 1417385) (lf 120410819158163) (lf 128656685744206) (lf 1417385)) (node (lf 25841342136334) (lf 123709890928797) (lf 25841342136334) (lf 25841342136334)) (node (lf 68723570860077) (lf 1135039063399170220) (lf 68723570860077) (lf 68723570860077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e60cf81990971 0xaba28cc24d044d 0x5ea28dc2b3048a 0x2ec071451d80a2) (w 0x148605d84f28a3f 0x10fa291c0f50725 0x9c41a545258766 0x146614585188a4f)) (q (w 0x11c4294c4af094d 0x123a295c0fd07d2 0x14a610f83e90a52 0xac2296c13f0321) (w 0x2ec072452f8452 0x14ce095817a8a63 0x14d607a80f30981 0x114a241c4b10905))) (q (q (w 0x106229bc15d02c2 0xc3c28c453987da 0xd3c1a6839d073e 0x14ee257848e8a33) (w 0xdae1b5821f0942 0xe8229ec3ed079d 0x83c0f8453f85be 0x150e17483a08a83)) (q (w 0x13c406080c50011 0x2fc06180088a8b 0x12522a2c5450a8f 0x152623a821f08ce) (w 0xe041be82d9044d 0x89a2a5c39d0742 0x89a2a6c38106fa 0xde4113454f85a6)))) (q (q (q (w 0x154e246821e8aa3 0x119e07e846708e9 0xac4155803f00d9 0x7f40fd84e688eb) (w 0x155e102821c8aab 0x14321d6c3b30759 0x2bc2824559874a 0x4f40c6455b89c2)) (q (w 0x93c1df455d80d2 0x107a2afc41d0836 0x14122b0c24d04a6 0x158e270851106be) (w 0xac4159828b04f9 0xd44146827a8acb 0x5740a44567869a 0x116a2b4c1f103ea))) (q (q (w 0x4236856b8962 0x49c096856d81fa 0x4b6095817e824f 0x22b7c1bb03a9) (w 0x8e222dc45d08b6 0x8c158445d848a 0x15ce21684268ae3 0x1176159845d055d)) (q (w 0x6440c7815b0295 0x15de16d82268aeb 0xf522bcc42d0891 0xaca2bdc0410086) (w 0xfc1ea457d84e2 0xfb41e8457f807a 0x160e21584508b03 0x15422c2c3ed08a1))))) (q (q (q (q (w 0xc6421b455186ee 0x108c1eb85828b0f 0x1626064834c8b07 0x162e0b081670319) (w 0x16360ae81630319 0xc0a2c7c1170319 0xb6c15845918626 0x16561eb83c48b27)) (q (w 0x140a2cbc31b08ad 0xb7c1cc4599885a 0x167613883508b37 0x92e12582490241) (w 0x13b627681970989 0x13b22cfc16f0332 0xdc411344b98972 0x13b608181b886e3))) (q (q (w 0x106420e811d077d 0x168e12382268b43 0x6d21b8c36f06e1 0xf120dac1b701fe) (w 0xb642a741b78b06 0x42b5848c85b3 0xba4113448d843e 0xe84149839c8a9f)) (q (w 0x15ae1108225066e 0xe722a4c54901f9 0x11422d2c39f049a 0x92c11c45a78632) (w 0x16a613882aa8497 0x12322d5c37308a9 0x9ea12cc25904c2 0x9861a6834b0086)))) (q (q (q (w 0xff22d6c1c9086d 0x77421445af852e 0x10ac21f41dd8796 0xf641e245b18762) (w 0x87c29d849a8b67 0xb942a742cf859e 0x97c05783408a77 0x16d605680e28a9f)) (q (w 0x3b625a80ed0991 0x11d22c7c58f0321 0xaba23ac2b1003a 0x12622dbc0430076) (w 0x413484650916 0x16e60fb81f284d3 0xe3a2ddc2bb0725 0x45c08a45bd86a6))) (q (q (w 0x17061b4838e8b7f 0x87a2e1c359071d 0xecc1d44495892a 0x171e15a84088b8b) (w 0x1726157801f0555 0x172411c45cb85be 0xa541cc45cd8556 0x123c10f45cf852e)) (q (w 0x174600e82b0891f 0x17322e9c0bb03c9 0x175611382d904de 0x87a2ebc0bb0681) (w 0x55c29444938926 0x176606583508a53 0xf441e7804504f1 0x17761ac83908bb7)))))) (q (q (q (q (q (w 0x177e1cf83170741 0x5122f0c3b10835 0x22f1c1e702ba 0x1194000446388c6) (w 0x117e22f800088cb 0x3f2000c4610001 0x11bc07e446188da 0x11be23880fc88db)) (q (w 0x87a07ec47301f9 0x12c423b421f8922 0x11ce258847a88e3 0x117a236c4b308d9) (w 0x12bc237445f895e 0x11de257848e88df 0x223dc4ad0939 0x12b410f4001895a))) (q (q (w 0x118e2518462843f 0x1222247c4a30925 0x122c23244898916 0x122e18985ac88cb) (w 0x1246198832b091d 0x59c07f83bf083d 0x12762d0849387fa 0x128e2058219088d)) (q (w 0x1522120c2410a91 0x1040a444ad876a 0x1c04d8568895f 0x12ce13685cc8963) (w 0x9f22d6c3f50b41 0x179615882ab007e 0x106420f816707f9 0x11540b583fa8bcf)))) (q (q (q (w 0x17ae05284648bd3 0xe7a2f6c20308cd 0xf40a445ef81f2 0x17ce02680e48be3) (w 0xc8c05582f10699 0xc11c82b08beb 0x17e613e85f7807e 0x11222fdc31308a9)) (q (w 0x17f6216835f040a 0xf542ffc16107fd 0x740044601879e 0x18161f685da8c07) (w 0x12a61f3848f0951 0x134297460782b2 0x17240044609864a 0x15221a4c3490b6e))) (q (q (w 0x11421f2c3e507c6 0x9c430045e98bd2 0x182e0fe821c8c03 0x10da306c1cd08ad) (w 0x7362288457039a 0xfaa307c28d079d 0xc820a9c3c502a6 0x184e17b8611845e)) (q (w 0xe161c28387044d 0x169a1c3c4670955 0x169e0e684ab862e 0x10621f3c4a707cd) (w 0x106a253c249048a 0xa8230ac41d049e 0xdb230bc2850502 0x14a21b6c4770942))))) (q (q (q (q (w 0xecc204840f0512 0xa2414083c48943 0x7d410681488a53 0x93412985388c33) (w 0x94e12984188c37 0x18760a180c303e5 0x187e1a7809b0605 0x111a310c53b073d)) (q (w 0x18961ec862383fa 0x97c313c0bb0685 0x10861eb84208c53 0x12c2315c43b0891) (w 0x10c41f244b1813a 0x1022218c44b0892 0x10821f1c2b907c6 0xfd40e644218762))) (q (q (w 0x18be13d834e8c5b 0x98418180070136 0xf5414b85fe8c63 0x11f409845ff879e) (w 0x95c0db413188de 0x6de1a6834f05e2 0x11f617d80a5064d 0xd2a319c3ef079d)) (q (w 0x83422b461f8c3e 0x84c22b463587e6 0x18de0b584548427 0x114a31cc293044d) (w 0x89430f463b87ee 0x17322ffc6010bfe 0x149a31ec2ab048e 0xc4c293463f861e)))) (q (q (q (w 0x9c42ff46418636 0x18fe18b863e8bff 0xd22137c26f0c65 0x9c4293834f0136) (w 0x18ce0ce84668693 0x89a2bbc2d50aed 0x12ae1f6861b0956 0x124e2d0828f0925)) (q (w 0xf2a321c485037d 0x8943164645825e 0x191e14a82268c5b 0xfea2d6c5ad044d) (w 0x8d41584649844a 0x193617b83228c97 0xcda327c2f70641 0x91c2f246518442))) (q (q (w 0x91c30d85e48ca7 0x122424a46558442 0x2741814657837e 0xa4614880488cb3) (w 0x7ca058c0b1067d 0x56407e465b827a 0x197e09f81f48cbb 0x1182330c3b707c9)) (q (w 0x65407e4663832a 0x7cc0e381f48ccb 0x19a6031818e8ccf 0xefa335c1ab0319) (w 0xc3c180466d8232 0x19be0e384548603 0xd2a134c03304d1 0x63a338c34f0136))))))) (q (q (q (q (q (q (w 0xc6419b46738356 0xf4414782788633 0xb841cf467587aa 0xac414685a28cef) (w 0x19c0c745a3855e 0x7cc04c81ee8cf3 0x19f60b1841c8cf7 0x35c06c81690091)) (q (w 0x36605780e481af 0x125a0b4c5510699 0x6942af467f88de 0x16cc288468181fe) (w 0xd3c18886388b67 0x111a122c24506a2 0x5442b643e187c2 0x18e6089857482a3))) (q (q (w 0x65c28782e30981 0x91415746838332 0x4242b642458566 0x1a1e12b83ca8d0b) (w 0x7c2344c16b07fd 0xc441a746198c32 0xc0a2ecc5d90606 0x8d42c9468b8622)) (q (w 0x179c12482b08b27 0x17ec0b4468d85b6 0xb621bbc22306ee 0x115a2fdc3a106fe) (w 0x92411c43f987f2 0x1a4612382388d1f 0xf52349c3a50849 0x12f234ac3d1051e)))) (q (q (q (w 0xa9234bc05d00a2 0x8dc0134699845e 0x1a7602e80e68d37 0x7ca1f8c3f107a1) (w 0x1a2634a83d10d12 0x180a34fc1fd03bd 0x180e0c681890076 0x4d4350c1f30cf6)) (q (w 0x114c18d84368d47 0xff2353c4570d4b 0x106e20d841f052a 0x18d204ec09d06a1) (w 0x1a9610683f30d4a 0x11422cbc597086d 0x4dc2ba44518c6e 0xfdc34046378322))) (q (q (w 0x4dc1f983d08d53 0x4d42c681f287e7 0x10d62cb84348b1b 0xb3616082cd0a01) (w 0x165e1ac835b09cd 0x412355c53b083d 0x142a356c4c30346 0x165e2cb84df06d2)) (q (w 0x7ba357c29707f5 0x4fc33a46b18412 0x1ad609f83d48d67 0x11522b1c5970ac5) (w 0x19a22cbc4530d5e 0x18c0c34669821e 0x89a357c1a7021e 0xe22173c2e705d6))))) (q (q (q (q (w 0xe14149854d0aa2 0x4dc1f842eb8636 0x55414282408d6f 0x102c22384450812) (w 0x90615f839082ab 0x1ae60c7803d0295 0x66435dc3b30815 0x1afe04281be8d7b)) (q (w 0x18361f6860d0b09 0xbae22982eb08ad 0xd02360c53b0731 0x31c1a6434184be) (w 0x1b1609583c68d87 0xeba363c271055d 0x5ac2af46c9874a 0x1b3619784d28d97))) (q (q (w 0x622367c25f0a29 0x63a01ec18f007a 0x1a32368c11d0232 0x9f428d468d8442) (w 0xdd428c46d38442 0x1b5621982268a33 0x1952148c0390521 0x40c3524655849a)) (q (w 0x168e18b85a28d4b 0x1812259c2210965 0x7ec10e46d78442 0x1b6e0b083fa8db3) (w 0x1b76021834704f9 0x33600180050199 0xeaa36fc3530699 0xb0426346e1874a)))) (q (q (q (w 0xb0426e46e38a06 0x5840a546e5896e 0x1ba61e680450dcf 0x1b9e0c4803d0dcd) (w 0x140a375c22107f9 0x40408a46ed845e 0x1bc6086855e8ddf 0x8e2375c6eb077d)) (q (w 0x11422e46f38da6 0xf3c02281448deb 0x11e4085414587a2 0x130416184fc8def) (w 0x1bee03585708df3 0x1bf61e8869507fd 0x1bfe001827508b9 0xf2a380c64d0a09))) (q (q (w 0x4fc350470384be 0x1c1e04980ce8e0b 0xf3a14cc2990095 0x1c2620e82a98552) (w 0x7c2385c09303e1 0x4540ea44af895e 0x18ea386c0050126 0x115a31dc3f7086a)) (q (w 0x8c054470f86e6 0x1c4e0e081048e23 0x171238ac42d0a2d 0xe5c31e4717874a) (w 0x32404e81f0872f 0x7cc1058712813b 0x18c0c8463d83ea 0x1c6e31984948e33)))))) (q (q (q (q (q (w 0x165c3538649086d 0x192600d81d4886f 0x1c7621b81670d4d 0xd42375c6eb0835) (w 0xbc436f471f84ae 0x1c8616f841e8dbf 0xe3a391c0c90c05 0xcc421f4725865e)) (q (w 0x7c2330c3e50cc2 0x2ac0f247278412 0x4d433d41e5869e 0x1cae05684de8e53) (w 0x1412396c0e50a62 0x1caa397c4fd04be 0x2bc26d472b8176 0x1cce171841e8e63))) (q (q (w 0x1cd6117805d054d 0x87239bc22f054d 0x17427e47398332 0x43e087818e8e77) (w 0x147239ec05101c9 0x55c223451d8256 0x1d061b0848e8e7f 0x12523a1c0310265)) (q (w 0xf523a2c36506c2 0x1d0c0be474784ee 0xcd42dd474382f2 0x1d061b287408b77) (w 0xf92343c1230d0d 0x17223a4c333066a 0x1a1c1a7474b84e2 0x2dc22d468783ea)))) (q (q (q (w 0x1d3e13885ca8e9b 0xb9a1f3c46f07cd 0xb9e1d0839d06fe 0x622169c2d30965) (w 0x48c0c5437f820e 0x11be162871a8317 0x2c2259c6150aa1 0xa5c11340b186b6)) (q (w 0x1d3238dc41d0ac2 0xd64224474d8166 0x77e09581de8ea3 0x1d4e02c805508c5) (w 0x10723aac0330685 0xbb42f7475787da 0xc5e18b871a8eb3 0x87238dc54d0739))) (q (q (w 0xaec150475b8326 0x126424a826b0456 0x12661d284288543 0xab21c3c38707d5) (w 0xecc20742ad84ae 0x1d7e1d283ca8ebb 0x8fe1d4823f087d 0x89a2f7c3750bdd)) (q (w 0x10b427347618772 0x1d9617b85728ec7 0x7c40fa815d042d 0x117c23580bc8ecf) (w 0x11ae0c784ca817b 0x64c026810702ea 0x1dae034858e8ed3 0x85a38cc13f0e31))))) (q (q (q (q (w 0x1ac0c842178382 0x12f415f84c48edb 0x68c0c642cd859a 0x4ec1f844bd826a) (w 0x69c086818e8277 0x1dc6184836c8edf 0x4123b9c0510989 0x4123bac20d0412)) (q (w 0x7ba0d6c1ad035e 0x9dc1e944af895e 0x1dde22d84a487a7 0x12523bcc48f0cc9) (w 0x15e21b3c36706c6 0x1d5c27f477b840a 0x7e407e477d8a02 0x76c0bd477f891e))) (q (q (w 0x1124143860683b7 0x1c4c3934607888a 0x65c28e4781820a 0x11dc24d82d08a3b) (w 0x126e0fd84b688ef 0xee60d783b90e65 0x1402092c12502f5 0x1b62399c4ff07b2)) (q (w 0xd6428340f781ee 0xbcc24647838a2a 0x96c15d81090f0b 0x11f4364832104c6) (w 0x8bc19787350d32 0x174e09585d284b7 0xcfa2a7c35b0a9d 0x1cd617b864d01be)))) (q (q (q (w 0x2e4132c2650685 0x4740ad81048f0f 0x13d42a784da8f13 0x1e2e30984fe8a9f) (w 0x13e23c6c0ad01c9 0x3c4264478f8a62 0x1e4615f839281e3 0xe4426782c10969)) (q (w 0xe342b1838e8f27 0x1cce39985028f2b 0x35406d831d0141 0x3562fa80e28143) (w 0xe4c15a860901cd 0x5161f6814481b7 0x196218ec57f0dfd 0xdec36181f106ee))) (q (q (w 0x1e3c2854377818e 0x13e409585148beb 0x19660e481c48c13 0x1bfe26d80af09e1) (w 0x1a4a3c7c0250229 0x137a38ac5130e2a 0x6da2dac5b50a3e 0x2b427181b7874a)) (q (w 0xda437247978156 0xe3c1c986e38dc6 0x1f412880288dcb 0xa3436e402980ee) (w 0x5b60b6829880fb 0x18ea04ac0950e15 0x26438642518206 0xdde10783768533)))))))) (q (q (q (q (q (q (q (w 0xc0c18882250c5d 0x1aec28443118ace 0x18ee0b081048c5f 0xe2411082930b41) (w 0xc6e22b84530636 0x5221c4c10703a9 0xf6428646dd82b6 0x1c3605187008e17)) (q (w 0x1e661d085df066d 0x1bbe0e386ef03a9 0x15e21b7c36f0a75 0x1e623cdc5110ac6) (w 0x1a62329c3a10ca6 0x15ac32942c38586 0x1e761b9839e8ca7 0x13ca3cfc1c30011))) (q (q (w 0x432147a1865e 0x145437686c88003 0x1bae375855e8c87 0x112c22383690ec5) (w 0x13cc2e084da8897 0x1b2c375476389f2 0x5561f281548d97 0x139a3d1c0ad03c1)) (q (w 0x115a273c4f90f1a 0x1ae40c447a58a9a 0x143a3d3c10d0d73 0x6640bc47a9865e) (w 0x19c37982b08f57 0x17b4332821c8f5b 0x1ebe1c787450e82 0x1ec60f9820d0f01)))) (q (q (q (w 0x4e63d881390f01 0x96a3c0c79f03e1 0x56435d425b80ba 0x12543198467043a) (w 0xb141648525061a 0xb161978393071e 0x7d2319c1410e8d 0x16223a3c13f0386)) (q (w 0x70c0ea80970b7a 0xdec1a64589865e 0x1ece10787808f63 0xf2162c0f50589) (w 0x7dc086821d0326 0xf609e81f30272 0x11a42dd82cb00bd 0x294232845f092a))) (q (q (w 0x1dfc10e405f801a 0x135a038c0710596 0xfc410b4139858a 0x50c2c081f503e6) (w 0x294116848c842f 0xb16326864f014e 0xe3c1ab83f186aa 0xd9a234c02d065e)) (q (w 0x29411c84650476 0x13ec06d85e5014e 0xf431684cb04b6 0xe4c2858353056a) (w 0x137c28385c1071e 0xcbc0168139042e 0x8ec2fb421788d2 0x13402882af05a2))))) (q (q (q (q (w 0x119405e849f01ca 0x13ec06d80a7014a 0x14a4016840104b6 0xad428383a5071e) (w 0x195a05ec32f0726 0x109421183b5011a 0x142c1b0842d087e 0x14a405e84e9007a)) (q (w 0x75c28383a5071e 0x10b4223403d865e 0x16041eb81f70a16 0xf40a183d10c3a) (w 0x4e4234821701a6 0x2be05784c8807b 0x1dea05ec0610cd5 0x34e28584df0ac6))) (q (q (w 0x36e1c685630e49 0x50e214823d0cad 0xe9417b83210102 0xd5c3c18009042f) (w 0xcbc1c7839306aa 0x119617b849884b7 0x7dc11e87790439 0x1e0417b83210933)) (q (w 0xe3c1c9835506ae 0x127e01e84cb065e 0x1792274c7470011 0x13740d4810d0496) (w 0xe4c3098105056a 0xd6c31681c30e4e 0x1aa41c783530012 0x4e427481d704b6)))) (q (q (q (w 0x96c3d9849f007a 0x127c0eb803d09d2 0xed43d7403d865e 0x1342125c42d087e) (w 0xcec0f1403d807a 0x1b141e5838702b2 0x13e43048783074a 0xcee1c783570b86)) (q (w 0x17d41aa835700e1 0xe3c1c984f9098e 0x16c429c40718b86 0xe4c1a982b50b0a) (w 0x50c327449f871e 0xd541ab814385ee 0xe94040838f0726 0x241c687a109ea))) (q (q (w 0x1e2c3c382c48b63 0x13429845f785ee 0x9f42fb861d88ba 0xcec23485b10c5a) (w 0xd541a981390802 0xf4265838f06ae 0x1340924469865e 0x1254247866508ce)) (q (w 0x8a411e86ed0562 0xd5c15a84f90c9e 0xe3c1c985c306aa 0x5741284125865e) (w 0x4940a2c1450b02 0x4e4234803d0996 0x50e1d28142824b 0x85e004821709e9)))))) (q (q (q (q (q (w 0xaac110828f0b41 0x8a42fb82ab8bca 0xd541ab82b50c9e 0xcbc09c838f0726) (w 0xac4033807088d3 0xad432782290dda 0x49419783930b86 0x1c240c7403d807a)) (q (w 0x41413c81a9021a 0xfb41e7860d0c5a 0x11a424f803c824b 0x16b201ec139065e) (w 0x12b216ac22505aa 0x182c21f844702ae 0xa141b0842d03fa 0x622234c393071e))) (q (q (w 0x1342256c1a9021a 0x196c3c0403d807a 0x13a413b85d88b5b 0x1bb419042778e8e) (w 0x7d40dd85730b63 0x12c40048273008a 0xd4c1a6834f05e2 0x1d6c0c645f7871e)) (q (w 0x1c2ec803f008a 0x10fc21084468bb3 0xad40c98421885a 0x7dc09c8393043a) (w 0xd4c34346578b5a 0x14541c781c3074a 0x7dc2ec86570012 0x17de01e85f70b5a)))) (q (q (q (w 0x16c232bc24b0995 0xd341a782f104e2 0x195c2d8c38f06a6 0xcbc01e85f704ee) (w 0x119c150877c84ef 0x7d40dd8429074a 0xce40168273008a 0x6541788303060e)) (q (w 0x7cc0fb821d0326 0xd3c2588009008a 0xd4c14282b5069a 0x132c200838f0726) (w 0x127c09c803d04ee 0xa8619782770272 0x22258c44f0965 0x107c08281190b12))) (q (q (w 0xe4c10e82b50326 0x16b40fb85d90412 0xf413b82a10d52 0x87213bc32f0272) (w 0x1d142f684670e7e 0xe3c1c9843f0486 0x4a41c34243885a 0xd3c12b83cb078a)) (q (w 0xe4c1d28353050a 0x90c27c8515071e 0x90c2d842a18802 0x4e401e82770542) (w 0x6dc26a4243865e 0x7260e4866e8543 0xf41c783530541 0x9dc09c8243028a))))) (q (q (q (q (w 0x84406e42a1865e 0x39414881050f2e 0x13403384ad0122 0x9cc158814b0012) (w 0x8bc0db84f509fe 0xc84114834f069a 0xd4c15a834d05e2 0x1aa424f838f0726)) (q (w 0x4e41508243065e 0x36a01ec277007a 0x2fc3ca40db8186 0x36c01e832f0012) (w 0x92c28540db807a 0x36c265832f0676 0x34a0dbc1390802 0x75c1c6825b0a8a))) (q (q (w 0x13642fe84c881a7 0x34c01e80c309a2 0x170c32140d3807a 0x41c02184d108ba) (w 0x1040db803b0322 0x190a121c32f007a 0x170c03882b50f5a 0x6dc0ea81070726)) (q (w 0x90c00480930132 0x13c2038c03d01a6 0x34c038850b08d2 0x32c0044071865e) (w 0x170427140d38192 0x15540f1812b0c12 0x16da0dbc38d0ec6 0x2f41c986e5056a)))) (q (q (q (w 0x10406281b70996 0x108427340418156 0x64c091818d009a 0xad42aa821d03c6) (w 0x132c1c687630726 0x10400480c1036e 0x1c419780d30156 0x22020c03d0272)) (q (w 0x15ec06d80718192 0x1d5205ec041007a 0xd5416280c585ee 0x142c234854481b7) (w 0x158c14280e501b6 0x2ac1c6838f0726 0x139a06dc32f007a 0x120422581a10ea6))) (q (q (w 0x53c23680fd07ce 0x1b8c0f1821d00de 0xd4c14285270aaa 0xe341c783930ec6) (w 0x20404d80c10782 0xcbc2bd80ab0012 0x100402080bd01b6 0xf2a020c03d0272)) (q (w 0x49c02e849704ce 0x29c052805f08be 0xe9407180e506c6 0xa141f8850709be) (w 0xb4061838f0726 0x2f601e80090156 0xf405e857b0011 0xd6c0a184e2817b))))))) (q (q (q (q (q (q (w 0x13ea06dc28506aa 0x1b24114822f0bca 0x75408380db0a0e 0xe4c1a982b50c5a) (w 0x36e04081d7071e 0xfb42c081eb0635 0x26404980bf01b6 0xf409c838d017a)) (q (w 0xf4069832f0082 0xb41f884d0817b 0xe4c142803d01a2 0xb619780bd071e) (w 0x8e4110827d0c39 0x99416240d18556 0x85c06882f70f16 0xe4c14282b506aa))) (q (q (w 0x1c05584d1071e 0x4e401e802d065e 0xcbc2de402d817a 0x5142bd8681024a) (w 0x10401e802d07da 0x1152016c0bd0272 0x164418383210932 0x10c1a5861f05e2)) (q (w 0xe4c14283530012 0x16dc00440d1871e 0x107c33686e681a7 0x11540fb821d0326) (w 0x98411183130b42 0x34426580d30c62 0xe4c1a982b50c5a 0xb409c803d071e)))) (q (q (q (w 0x107a068c0bd0082 0xa640ea81190b7e 0x17a04cc0930132 0xd8c06a80e50062) (w 0xd4c27a84db0ebe 0x17e1c78393050a 0xc8411d86d90ee1 0x63411482390326)) (q (w 0x52c02f85f30562 0x95c04c816f0d52 0xa14338862d04c2 0xe3c1c98353056a) (w 0x344003809b0182 0x4e4220803d0156 0x2f4020802d0672 0x10c01d845c80bf))) (q (q (w 0x17e197805e8087 0x183422b80c10429 0xf3c34083470012 0x17c1f681450af6) (w 0x4e402080bd005a 0x1c0a016c0f5007a 0x19c335403d874a 0x17e17d87848083)) (q (w 0x15d204cc30f0605 0x186204dc11300d6 0x4fc0d840bd8386 0x1fc0b2804a81a3) (w 0x56c068404b80f2 0x10741e88419023a 0x1fe145827a80f3 0xcfa068c295079d))))) (q (q (q (q (w 0x18ac1c740d38176 0x13f41a0850c81ab 0xa4c14b85a081b7 0x50e07984b4824b) (w 0x143a0a7c0ef0991 0xafc28441658e16 0x3c426941a189f6 0x6de07a84d281e3)) (q (w 0x43a10ac3ed0c29 0x59428842178352 0x8ee09e800882cb 0x90e1f682eb0b41) (w 0x10742e6828f0bf1 0x634265424b85be 0x38c28f8730831b 0x99618b83a084b7))) (q (q (w 0xe4213bc05d0549 0x372149c2b706ae 0x22c24640918122 0x440a840dd8612) (w 0x5f40bd8083006a 0x19f20a8c0e701ca 0x54410e417d87ee 0xa5605580e882a3)) (q (w 0x163a14bc1fd0861 0xa862658299827e 0x1ce2152c1f70439 0x91c2d442c5840a) (w 0x44c296424d849a 0xc6e089876c862f 0xc8606480970acd 0x7d219dc3370b9d)))) (q (q (q (w 0xbdc19f43638e26 0xfb410a87a4867f 0x108617b834287e3 0xfaa218c1a90995) (w 0xa3413c43eb8eee 0xa3612b82a284f3 0xabc03d803902d9 0xc03486f48073)) (q (w 0x1bd2034c1470296 0x51e0a485f10006 0x24606080910699 0xac20b6c1910995) (w 0x1ce20e84a700e6 0x112e097812907d5 0x18b2234c3730c61 0x3e41ce44818702))) (q (q (w 0x150c38d44998706 0x22401b8684893f 0xdcc36b854c8967 0xa36146834a89bf) (w 0x84a273c257054d 0xad4151421387ee 0xbdc19345278732 0xd1403e809e8a87)) (q (w 0x16d412d84f080fb 0xd161f682ea84b7 0xa2e1e7828b0bb5 0xfe22a2c11d0779) (w 0xa7c19343f9841a 0x6ca074c34301d2 0x1c120d9c1010206 0x16022c4c16b02ce)))))) (q (q (q (q (q (w 0x81c08245a9827e 0x4a42b645b18416 0x3940f18031001a 0x8bc19245b581c6) (w 0x111621684448b6f 0x155a2dfc1d103e9 0xa241f3455781de 0x5ac22785ae8b83)) (q (w 0xeac1bf84ca889f 0x143c1d983cb0256 0x132a1bfc3a50abe 0x10b421245af834a) (w 0x6ec35385d98a22 0x1a122f6c10303de 0xcc2118425011a 0x114c2888533085a))) (q (q (w 0x534081843502f2 0x17b4279812b0796 0x64c0b1816702b6 0x143427583a50a1a) (w 0x56c1d285ec8a67 0x56e286816302ce 0x114c288842d0c49 0x56c2798435886a)) (q (w 0x59c29981a50a1e 0x56e286810302c6 0xf5c0b1c6c509d5 0x144429b84530312) (w 0x14ce212842b085a 0xeac12883b30a1d 0x14cc21681070a22 0x4bc1e34533884a)))) (q (q (q (w 0x11842af845b07ae 0xeac11983b30a1e 0x8ce0a680ff0d92 0x14441eb842d0c45) (w 0x14de07f82510abe 0x10d41eb86e702c5 0x8cc08385370a1e 0x40c1d28533037a)) (q (w 0x58e286815b03ae 0x4ac0ef84b303c5 0xeac083818909d6 0xdfc1d2850f0766) (w 0x14340a680ff0abe 0x5740b581f702b6 0x59435e414d82c6 0x5ac106855f0a1e))) (q (q (w 0x14420b1c15b01fe 0x1af4216850f04a2 0x17b40dd83d7084a 0x13cc275816303de) (w 0x58e28683a5029a 0x8342df87230f35 0x1a840c481f70416 0x56c0a684f302c6)) (q (w 0xe940b283c6829b 0x5740b086a70abe 0x3fc081814d0246 0xf5207fc15b0a1a) (w 0x17020a6c2750282 0x47429c415b82ae 0x9c428d415d8eae 0x6960d2810482c7))))) (q (q (q (q (w 0x77e0e084ad0312 0x8ce27d846509fd 0x9d61c786df0645 0x5221bfc22f0a85) (w 0xfe203dc07b02be 0x1a4c28341498702 0x8720afc42705ee 0x1be428743818972)) (q (w 0x1dc29a42cd859a 0x83c0a7407781d6 0x10d609f83d087f3 0x132a181c3150605) (w 0x192c2ea41a38346 0x942b2431585b2 0x13ae24985ca8967 0x412021c0030085))) (q (q (w 0x1e3c2e845338f4e 0x14425a4115822a 0xe7c32a854c8a6f 0x150e16f854b0f3a) (w 0x1c8a18cc31908a9 0x1d84355454b83d6 0x89c2b086c08a9b 0x158619785248abf)) (q (w 0x18b22e0c0650b25 0x1c190437986f2 0x2f600380bc8643 0x4922c4c5890869) (w 0xb8c03941258442 0xa362a8828c80e7 0x43a1fec16b07f9 0x191c157410f80d6)))) (q (q (q (w 0x7fc1f0451b8a36 0xc3c255826083ff 0xb963ce862105ca 0x139a086c10d0995) (w 0x65c25a43e1845e 0x174629a821d09cf 0x13422eac5590755 0x17b61c884d906b2)) (q (w 0x176a0e4c1c90209 0x1e2420c43ff87fe 0x1a541f7828b083a 0x1cb437f80e487df) (w 0x17c6367850a8bb7 0x13e21f7c3ef0c09 0x8162aa84db040a 0x12fa0d2c1a90349))) (q (q (w 0x1a2c1a844db832e 0x18ec1ea4555869e 0xaec3a245f7879e 0x14622fcc38f0726) (w 0x14c24d45fd818e 0x182611787168937 0x137230ec72b0dfd 0x4ac0f1462183f6)) (q (w 0x18963b784ca8c47 0x542315c0f3097d 0x13162cf84c501e6 0x139402e80ef01b1) (w 0x10343b944e58a12 0x1c8c26584b901ca 0x18d40a4826105c2 0x2ac1fb816707ae))))))))) (q (q (q (q (q (q (q (q (w 0x5840f7848b03e6 0xe6415a820d08ae 0x11442c3839d01d6 0x119428941498206) (w 0x664206448b8a12 0x1a8c265848b0c5b 0x7bc0dd816707ae 0x115c1fb863502c2)) (q (w 0x161c1cc82b5041a 0x5260a4810308a2 0x7cc1fbc043019d 0xdcc0b0820d0cf6) (w 0x40c35381490706 0x40c3534451841a 0x19ec0674103841a 0x36427140cf83e6))) (q (q (w 0x18bc1a0805d029e 0x162c26584e50332 0x7cc01d80ab06a6 0x40c1eb8161019e) (w 0x5241c183730d4a 0x1824283403b841a 0xec19f84fa819f 0x40c0b081f30156)) (q (w 0x5241b98353041a 0xee106825108a2 0xd9a081c12302f1 0x5261c88523065a) (w 0xe4a0b0c3a509e9 0x934113432d865e 0x5740d8424d8c7e 0x183c30243418eae)))) (q (q (q (w 0x95c2ca436787da 0xfb4154834088a3 0x122e378818e8553 0x139617080f90bbd) (w 0xc5a291c2f70c4d 0x1d7c26a431780d6 0x75401182b304ae 0x1ac3b681230382)) (q (w 0x7522c5c113062e 0x155415981ed0046 0x1656089876d00d6 0x145435d842d0cc1) (w 0x1c7411383070ebe 0x75401381e7046a 0x1d72302c1930246 0x135c30286fb056a))) (q (q (w 0x162c08281a90236 0x63c0c9876d026a 0x9b4089831700d6 0x99a08dc59504ae) (w 0x99e14181590cfe 0x99c2c5c3a5078d 0x49a2cac17b0066 0x7bc0dd842905f6)) (q (w 0x165409183c305f7 0x5421e1c21d03ee 0x3b41e1459580a2 0x1d7c09182fa8787) (w 0x8740fb82fb874a 0x31c07683c30c0b 0x181426543c38672 0xd3418180d68c0b))))) (q (q (q (q (w 0x3ac29a80ed06ea 0x155412b826d0c0a 0x46c265800b0786 0x1542f540d78536) (w 0x12dc0a480e301ca 0x31c26082b501da 0x15542e585c90156 0x17841d541498016)) (q (w 0x1d7c1e2817107ae 0x65c1d2814904ae 0x132c06b81930b3e 0x65c2ca40d78236) (w 0x35c26180f3032f 0x1d0a06bc11b0996 0x167c100847f0d0a 0x52425b84630702))) (q (q (w 0x394052805100aa 0x132c00581d701c6 0x31c07680ab0782 0x46c06b82710aaa) (w 0x1544320845481af 0xf542ff851b03d6 0x58c2aa82e3079e 0x3b603282710d8e)) (q (w 0x46e28787a90725 0x52617182d70bd1 0x3c408d86cd0a49 0x52421585910d86) (w 0xb8c2a882e1056a 0xe4a08dc2dd01da 0x52615a82e10d9a 0xf1c26581230635)))) (q (q (q (w 0x143c28685590c5a 0x6dc0a4416382ca 0xad417182e102c6 0x16ca08dc0ed0236) (w 0x526287850d0ab2 0xdd41cd80990699 0x53c07580c7036e 0xea204cc0d70236)) (q (w 0xe943ae83c50806 0x58e0cc825709aa 0x58a03dc6dd00f5 0x19426b85c90a5e) (w 0x1c4c0ea41638996 0x12f437d81a702cb 0x1940b18113031e 0x58c2e084ea82c7))) (q (q (w 0x58e06b811b01da 0x132c03d85b90e71 0x48c3af86ac80f7 0x1ec3b6818f034e) (w 0x1bc0dd81c10e2a 0x10b42b0420180ca 0x52417d851505af 0x7a43b684cb0e2a)) (q (w 0x58c24e820103da 0x9b4076800b0132 0x46c2e48019046a 0x6ec001800501ae) (w 0x266011802503aa 0x7a4353871d0071 0x1d7a03dc40100f6 0x526289847d024e)))))) (q (q (q (q (q (w 0xe62d081ad0071 0x1ee0b7807b0291 0x1db40c781e70e39 0x3ac01c807b0996) (w 0x70404c83770096 0x9400c802303aa 0x3b40058229046a 0x19408d85c904da)) (q (w 0xac4001800501ae 0x19408d85c904ae 0xe6001800501ae 0xf441eb840b0989) (w 0x1794026817b0246 0x93c26584b90562 0x15140878221046a 0x12e1d883bd0776))) (q (q (w 0x1e1c19180850001 0x130c17b8465065e 0x14d40cb84bf0982 0x1b4412584cb00f7) (w 0x2c36983bf023a 0xe4001804b03ae 0xaac16f807a8133 0x264035801f0996)) (q (w 0xe402581d70016 0x12fc3b284c680f7 0x3ac06bc1970133 0x6ec389854d0bbe) (w 0x6c00e841303aa 0xb7c1a082b100f2 0xe4025813b04de 0x1e603d83170996)))) (q (q (q (w 0x164c1a281f70ba1 0x3b626582a90682 0x9c36685ed0e19 0x1c241df8119023e) (w 0xad4208824f082e 0x11d4324410f8072 0x35c0dd810f0562 0xe4025813b01da)) (q (w 0x14d403d83170996 0x178c121407980f2 0x177a076c0030b02 0x35c075807705be) (w 0x75408e81bb01da 0x6401183bf044e 0x1e411a801f004a 0x9bc09d84cb0092))) (q (q (w 0xc025807b062e 0x10ec327401f8072 0x1c740af842d0a16 0x4040ea81bb03ce) (w 0x15940dc82290046 0x1db418b818f026a 0xe4001806b0226 0x12623284c2804b)) (q (w 0x122025c62b01e6 0x65c25f40498b2a 0x12e4265804b0092 0x7ba024c039004a) (w 0x12e0ea81070206 0xc00d80230ac9 0x75400e84b280ef 0xc02481bb00ee))))) (q (q (q (q (w 0x18b426b401d8072 0xad409183d107ae 0x41c088811502f2 0x12625c84cb03aa) (w 0x7a410e83f90d11 0x12e400181f70bc6 0x95c055842080ef 0x48203cc3d503e6)) (q (w 0x662fb82b30032 0xf3435380510131 0x48c0bd804d0032 0xf5c03c862e8033) (w 0x132c00f801907a2 0x7040dd81b50972 0x9400e807703a2 0x103426b40198072))) (q (q (w 0x14dc0bd407787ae 0xad403b83d10246 0x12400d80230562 0x132c25c801d0032) (w 0xe4c3804019804a 0xad416f85350d9a 0x28c00d80230562 0x130200ec0190072)) (q (w 0x14d415a8393032e 0x12a012c01905be 0x87421381f70376 0x141434182f70876) (w 0x14d400e8025065e 0x9601c801905be 0x7cc055873d0131 0x6ec0a1821d03ee)))) (q (q (q (w 0x45c0ae83cd03aa 0x59c14781b104fa 0x172420f84190326 0xc265801d004a) (w 0x7600c801f0072 0x6a43b6813502c9 0x15940118113031e 0xc5c03580390006)) (q (w 0x134a00cc019003a 0xb840db86cd0726 0x197200ec019056a 0x1ce435e82c9091e) (w 0xa1426884d706aa 0xe42698393071e 0xb3a00fc6cd036e 0x14941168287085e))) (q (q (w 0x193c0cc875d0d7a 0xe3403784d109ae 0xa6c01c8019003e 0x1af414382ce804b) (w 0xcc419581990eba 0xa6c037802509ae 0x132c00c801f071a 0x14fc2d1839e803f)) (q (w 0x2ba012c0eb036e 0x95c3cc842101f2 0x6403285cb0b26 0x11da024c03909a2) (w 0xe3c116828506aa 0x1b34269864f0726 0xa6c26880250092 0xe400c806500de))))))) (q (q (q (q (q (q (w 0x7600e801f0802 0x8c3b784bd02c9 0x1c6401c80030aca 0x64032801d0226) (w 0x7600d85708033 0x26a00fc1c503a9 0x40427640238006 0xe621e8154804b)) (q (w 0xe4a024c5890df9 0x132a025c4070e92 0x4fc024406f8312 0x1de132839e8093) (w 0x2d407180870685 0xd040be825080f3 0x26e143852a80f7 0x86010801b0a59))) (q (q (w 0xd12057c4b10b09 0xbac20e40d7842a 0x29407440ed8c2a 0x1142b240e985f2) (w 0xccc1c740458566 0xb1c07e8741091e 0xb2079c19b0596 0x35c3ab41038226)) (q (w 0x1b0415884de81af 0x14e430d81830492 0x168411187570b02 0x95c0ee410f87da) (w 0x1ec41bd82f1069e 0x55c20283868223 0xf2c14186e102f2 0x10ac2924115874a)))) (q (q (q (w 0x46e16f828a822f 0x3ac0a783830739 0x47e10d840e823b 0x5261aa83570aa5) (w 0xdcc2a182e5093d 0x5761b9834c82ab 0xaaa0b1c2df055d 0x5961df824905b6)) (q (w 0x47a0bcc0530585 0x3920bec3b7057a 0x55c1f3418980ba 0xbdc21684228337) (w 0x3a605a80e8835b 0x115c22a83f50da9 0x6d62c584fe8363 0x1b820dcc32f0a09))) (q (q (w 0xb2423741c58766 0xd2c187861e83bb 0x2e406280e48403 0xe3c11e814908b6) (w 0x193405280a70726 0x8b607c82e6818b 0x6da11ac5fb0739 0x108a124c14f0706)) (q (w 0x162a125c2f3061a 0x10d4265424f87b2 0x9b61ba86c284cb 0xa52137c1bb0d3d) (w 0x1b32143c04d0146 0x39c191853705c2 0x742be80230996 0x28c05480190036))))) (q (q (q (q (w 0xc1200ec09705e2 0xc0200ec01d012e 0x50c11682e10bde 0x7404b81b7029e) (w 0x1b0200ec0970e22 0x2a611183730c36 0x1672116c1fb0f45 0x28c00e80e30156)) (q (w 0x18cc03884e8851f 0x11341cc40718226 0x15c05c80e4852b 0x9c4068874a8173) (w 0x16341b140d18c02 0x115a14cc13f0532 0x6641c342a9868e 0xed411f42bd82ae))) (q (q (w 0xb0e1b3860c847f 0xd0c01786170919 0xcac12c82a7067a 0xfba12cc2f70662) (w 0x84404842c78586 0x1c4c358409186f6 0xe9428942cb820a 0x1405f87b2859f)) (q (w 0x54c38142db800e 0x76c10e415384be 0x155216ec0e503b7 0x9ce13980070086) (w 0x872170c0ad03c5 0x132a102c14f040a 0xa1406e42e58aea 0x80c23040dd847a)))) (q (q (q (w 0x18c3394203843a 0x1ac00186b285cf 0xe0c12485da85d7 0x135a179c1d50392) (w 0x17d434f84ef02f2 0x7540dd81430132 0x48c031804d05e6 0x1ac0018675026e)) (q (w 0x4de175801b0226 0x44c09b8101003d 0x4de17580050036 0x9be266826f03a9) (w 0x4dc16381430bea 0x44c00186750246 0xbac0358063009a 0xf842aa401b8036))) (q (q (w 0x50c07280ab099e 0x1e3426e4137800a 0x782175c73709de 0x4dc00d41e18ade) (w 0x6e026806300d6 0x16ac266869f09b1 0x7540dd8659038e 0x14b400f81910246)) (q (w 0x4de089801b000a 0x8dc01380750ad5 0x81203ac3ff0442 0x64c03a831509ca) (w 0xc31b801f004a 0x6c296818f000a 0x1332012c1370226 0xf5c31782f701a6)))))) (q (q (q (q (q (w 0x940e4845306a6 0x64c0ea8659038e 0xc31b801f0202 0x14b409b818f000a) (w 0xa2a012c1130036 0x9a03ac2df082a 0xe843cc8255048e 0x48c13784d8804f)) (q (w 0x44c00d852d0322 0xae015869a81a7 0x58c2c983cd0b41 0x4dc16180d2826f) (w 0x7c0c7819100ea 0x6c2968005004a 0x94c2d040758226 0x34e1cc8201079a))) (q (q (w 0x64406982e90055 0x1d43a782e70202 0x6c2968005003e 0x9a00fc0250226) (w 0x7c1b7837501f6 0x6c01282e700ea 0x182c26c401f8226 0x14b40c78193099a)) (q (w 0x1342012c1130036 0x78c05580bb0a32 0x3ac26684d903fa 0x6440918025029e) (w 0x96089801b0a5a 0x169408282110631 0x9240a7811d0ede 0x792013c0eb0286)))) (q (q (q (w 0x38c37484d103b2 0x7dc26684570a3e 0xae0918383043a 0x11542c8834d04b5) (w 0xac0668005054a 0x940018637004e 0x6440c781930146 0x44c00d852d003e)) (q (w 0x1d41b9825a80eb 0xc31b80270056 0x64c00f80a3004a 0x6c2968191031e) (w 0x98c322401b8226 0x960188130803f 0x162a013c353067d 0x5041e9402b822a))) (q (q (w 0xbd419a848c8063 0xe3c1c8827f0066 0xd6c07285d70162 0xd6430684f88067) (w 0xe140d8407586a6 0xa041c840b18422 0x522066c2b70546 0xd7c26440d388b6)) (q (w 0x61c26541158af2 0x10602084ca823b 0x132a033c0670995 0x6cc01441318356) (w 0x6640a840298202 0x117c24b826a8203 0x2d605a80e2826f 0x52601a80370795))))) (q (q (q (q (w 0x132a09ac1350995 0xa6426541878b1a 0x316062864e831f 0x392097c12f08b5) (w 0x3741c941b38292 0x39c017800f071e 0x13f4192832301c6 0xdc39b400f8b6e)) (q (w 0x184402f805701ca 0xe4c05386170576 0xbe11785b7071e 0x141202fc6b50995) (w 0xcbc01740dd8a42 0x76619780c4838f 0x79627787a1005d 0xe8a100c0c50a11))) (q (q (w 0xc9c19480df004e 0x37e17b80eb0c9e 0x121a102c7a10189 0x64c0c5423788c6) (w 0xadc1b283908317 0x2bc18981688493 0xde406b8215044e 0x35e1f681cc815f)) (q (w 0x3ac0a182ed073d 0x85639d810082d3 0x94e1b081570951 0x16ec24a83330bf1) (w 0x2ac13a42558492 0x174080426381c6 0x76c3a6866284d7 0x19dc0a141db81ca)))) (q (q (q (w 0x153c279426f81d6 0x141213ac4f109de 0x188431140db81b6 0xcc27142998312) (w 0x1082019c5070a1a 0x18e215bc5050e5e 0x132c15b802d0006 0x187405280330532)) (q (w 0x176c12d800d009a 0x2c3bb403384ea 0x2e4016815300f2 0x13d40b0829304be) (w 0x2e627884ef09e6 0x3e007851f0371 0x193c02a823d01a5 0x34e1c9838f0a62))) (q (q (w 0x132c069802f09f5 0x12b40e481d4805f 0xc0a5802f0226 0xe3c1a98213005a) (w 0x29405380a3065e 0x1432007c2c7001e 0xb1c00780dd056e 0x110416380330172)) (q (w 0xb04151400f8802 0x40c17384bb00a6 0xbe27784f3005a 0x6ac10e849b0c41) (w 0xbac026848b0326 0x5141f683cf04ae 0x30433480088067 0x16843d881a905de)))))))) (q (q (q (q (q (q (q (w 0x18341118313020a 0xcc1bd80d70b0a 0xfb401886b706f2 0x7ec1704031828a) (w 0x95c018802e8067 0x3c1f68145079e 0xc60f284f2805f 0xeba05cc1c7099d)) (q (w 0x8bc36c878d0ed2 0x2e42ac84fd09c2 0xb2060c02f0062 0xd3c13d80d38006) (w 0x162a06bc1890156 0x13fc09583a50b06 0x35e13082f101ae 0x115429981f70eb5))) (q (q (w 0x18c411183130162 0x2c61bd82610426 0x1cec096810903b5 0x2c426580d70a1a) (w 0xbc01880c106f6 0xe3a007c00f06f2 0x85c3d0810500ea 0x51435b802d00d6)) (q (w 0x13cc29e827109e2 0x16f4306402f801e 0xb40358217020a 0x1adc29185050372) (w 0x14f41388257028a 0x1682017c00f005e 0xb8c2e085cd08a2 0x8c26581970976)))) (q (q (q (w 0x13cc0b084f5005a 0x112a018c02f001e 0x341e583c500f2 0xcb2035c51f0a62) (w 0x9f41578075856a 0x2c6001859305aa 0x19429884db05b9 0x8c26580b1009a)) (q (w 0xc4017800f005a 0x175c144806a80cb 0x11c42a9406b878a 0xea428e83b50216) (w 0x8a426083070d92 0xabc15982e30aee 0x34035825704ba 0x1434298851f009a))) (q (q (w 0x19420085590a0a 0xc4017800f0882 0x1184094875e80cb 0x4bc1e4406b8e9a) (w 0x16d40fc838708c2 0x98c05380a500d6 0xcb41978725050a 0x1ae26a84010882)) (q (w 0xcb415a85c90059 0xc4032806b04ae 0x1382007c00f005e 0xbe05580ad0222) (w 0x13ca007c00f09a5 0x682018c4f1040a 0x3c196832f018a 0x1844117825880cb))))) (q (q (q (q (w 0x147c02d80a505ee 0x19428284fd0a62 0x148c07b836c80b7 0xb24217825703ba) (w 0xa1410085250b92 0xcb41978725056a 0xa041344065805a 0x3419f8523014a)) (q (w 0x141406e85310a3e 0x110402d829b00ca 0x3601883c1001e 0x1282018c1c70a01) (w 0x1e4412085bb0666 0x1d43a5405b857e 0x3405c8065805a 0xc9c070873680d7))) (q (q (w 0x1ec41a782f104ae 0x2ac05684e106f6 0xae41f44075845e 0x103c35d81f9094a) (w 0x15c3b481e108b6 0x38c07280a3014e 0x11f41d6810700ea 0xecc1e08441045e)) (q (w 0x143c00684fd09e6 0xd2202bc06b001e 0xcc15a84e106f6 0xf541eb81230812) (w 0xecc02b8271079e 0x3c03584f30a1e 0x3c09c400d801a 0x116c17a855280af)))) (q (q (q (w 0x18a4115852900f2 0x13f406d872f003e 0x64200fc50d0a0a 0x6f43424045808a) (w 0x1af42e9805507ba 0x1ac02284ca80d7 0x540268107003e 0x171429881c50452)) (q (w 0x37428684f30a1e 0x3402b85590a0a 0x154133401f801e 0x62c1e540458796) (w 0xa7414f84cb081e 0x1ae02684fd042a 0x1af409580450e71 0x1ac14d827305ca))) (q (q (w 0xecc0728107009a 0x143c01785c5038a 0x15c2ac850d09e6 0x3c006801f0672) (w 0x11241298446801b 0x10b412481fd0c16 0x10041e085bb09b2 0x111c1b2819a801f)) (q (w 0x7e0fe860b0892 0xf0400785030b32 0x3e00681e50802 0x182c224815b088d) (w 0x1444216802f83fa 0x34007804589e6 0x181a007c4010782 0x17742e18333066a)))))) (q (q (q (q (q (w 0x194278405786b2 0xf0427c842d00ae 0x1ae0ec850a80af 0x194035842d003d) (w 0x3402283c100ae 0x3e00784010782 0x11627b82d709f1 0x16c28185ff00d5)) (q (w 0x142202bc3c10a2e 0x7f419787510a4a 0x101c196405b885a 0x344018860b088e) (w 0x16c21681fd005a 0x34007804500ae 0x3cc168400f89a6 0x80c222839107be))) (q (q (w 0x120c23d874104aa 0x6fc24284870912 0x100411f8425011a 0x584022842d0846) (w 0x1362018c4f509f2 0x1a0435c4045801a 0x2cc2b640578206 0x15c2658623016e)) (q (w 0x111c1eb8157003e 0xb4005860b0326 0x11421681fd0802 0x2e006800f0062) (w 0x8fa00fc04b0a25 0x55c00f8549074a 0x354223836506c2 0x13640fe860b085a)))) (q (q (q (w 0x3c00680310016 0x14a418485488017 0x108c2bc823f03fe 0x13cc288842d03fa) (w 0x3c00585590a1a 0x55c1e3400b801a 0x14c146400d8252 0x2427784bb05fe)) (q (w 0xbb429d82e90516 0x43c00d82b505be 0x3e2c0814107da 0xba425382b104f1) (w 0x90c22b81830152 0x7e0a083ed07e2 0x2ac3ab80af0235 0xfb410e81e30326))) (q (q (w 0x7c0fb85810246 0x5142c0853d001e 0x16da007c4d90016 0xea4085843d0022) (w 0x461d2822f0d92 0xaac04882730011 0x12b43488291020a 0x1a42cd80f9072e)) (q (w 0x133c16f85430046 0x11b41c184790022 0x1aa40b784d50992 0x12d407c85428023) (w 0x17402884c9099e 0x86400884cb05ba 0x460fc81fb0016 0xe0c2af82230361))))) (q (q (q (q (w 0x4200fc6f107ea 0x16d2008c4cd001e 0x1354056822d037a 0x84400f40238992) (w 0x64c35485330d72 0x139c265401f8016 0x8c1c18759003e 0x2c2668011043a)) (q (w 0x26a007c4d9001e 0x86435d840f02b2 0x461e084d70766 0x7e01980250f19) (w 0x169c1cf83d70b8d 0x13241c1849901f2 0x6640ce84b5003e 0x87426b83b3033e))) (q (q (w 0x2c00783c10022 0x124408b4011899a 0xe0c1eb83db08b2 0x135c26486bb01fa) (w 0x7ec0fb821909aa 0x5437b401f83f2 0x340cc846d0b8a 0x135426b83a5038a)) (q (w 0x1334008801f043a 0x2e26c800f0016 0x2c216802f0999 0x1252006c3c10802) (w 0xe94233823f0496 0x111c144815709aa 0x7f4216860b0af2 0x36005800d099a)))) (q (q (q (w 0x135c292849101f9 0x15e4223828902ae 0x13340fe842d0c16 0x132a005c00b001a) (w 0x124c0b1400d80c6 0x80a007c2df0d1a 0x1543a9845b0cca 0x9fc01b81368023)) (q (w 0x96200ac699054e 0x8bc074837f014e 0x6dc005401f8c26 0x9619580388047) (w 0x133c017c01f09a1 0x133405d84d08063 0xcfc1a9826e8067 0x2c018803309a2))) (q (q (w 0x86c35d40318046 0x47a019c5250886 0x3ac1c1839f056a 0xc2c01940378766) (w 0x5f41f1829706d6 0x14640a740338766 0x53c01b84d68073 0xc426c80eb02aa)) (q (w 0x149201bc0230016 0x9627b817d004a 0x3d4012803309ad 0x53c1ba81690672) (w 0xc4005802301de 0xf92012c037085a 0x149425183310656 0x10b401285010766))))))) (q (q (q (q (q (q (w 0x8c0a7837502d2 0x9bc01b80310016 0x2c011814f06ea 0xd4c33b400b8062) (w 0xbc438f83ca8047 0xda43c940258852 0x132a018c4c909b2 0x44c2654033827e)) (q (w 0x1160b7806c806f 0x132a025c13d0995 0x60c2654051830a 0x15603084ca80a7) (w 0x132a02bc1a70995 0x1574265405b8302 0x18e2c784ca80c3 0x1862032c6790995))) (q (q (w 0x1aa4265406982de 0x1b635784ca80d7 0x132a03ac6030995 0x1ca426540798d66) (w 0x26e39184ca8123 0x132a054c76b0995 0x16b426540ad895a 0x2ce0b786ee8163)) (q (w 0x15a205bc4e90995 0x5bc0a340b982de 0x30632f84ca8177 0x12ba05ec16f0179) (w 0xfcc26540c582de 0x3562d484ca81a3 0x132a06bc14d0995 0x152c26540db842e)))) (q (q (q (w 0x3860ef84ca81bb 0x1ea074c1a50995 0x19cc265407b82de 0x12602484ca81e7) (w 0x132a010c0210995 0x8ec26540f58206 0x1c603884ca81ef 0x132a07ec2e70995)) (q (w 0x5bc014401b8036 0x494126838a8053 0xb7c29f839f0bbe 0x3ce03380f28207) (w 0x42e1ea82570679 0x43e24084ab093d 0x1da027c04f0365 0x159203bc2ed0262))) (q (q (w 0xe243d541118de6 0x45e2c382948227 0x3f601680f501f9 0xcb203bc0770285) (w 0x75c005411b8582 0x64c078821c823f 0x7d40fb80dd018e 0x376005803303de)) (q (w 0x1c4c20680570599 0x2c0c984d701ba 0x3441eb806f04e2 0x994038804907aa) (w 0x17a068c00b0066 0x2a02fc00b04e2 0x82400540dd8382 0x4a6103800a824b))))) (q (q (q (q (w 0x2a019c0330015 0x32400540cb8196 0x31e063800a8193 0x2a095c1ed0015) (w 0x30c005412d83d2 0x2fe05f800a8187 0x2a097c1ef0015 0x7c4005413783e6)) (q (w 0x4fe107800a827b 0x4ca0a0c1f50015 0x47c0df4133823e 0x4d609a800a828b) (w 0x2a025c04b0015 0x79c00541478386 0x536106800a8297 0x2a0a9c20b0015))) (q (q (w 0x184005415583d6 0x55e33d800a80c3 0x2a034c0690015 0x47c35f407980f2) (w 0x56e0c3800a82b3 0x2a0b0c7130015 0x27400541638c7a 0x5a6393800a813b)) (q (w 0x2a048c0910015 0x1dd4005409b8136 0x5f62a3800a82df 0x2a058c0b10015) (w 0x1d9c00540b7816e 0x2e605c800a8303 0x2a060c0c10015 0x2f400541838642)))) (q (q (q (w 0x6162d8800a817b 0x2a062c0c50015 0x354005418784ca 0x62e150800a81ab) (w 0x2a04ac0950015 0x38400541918b7e 0x4ee09d800a81c3 0x2a01dc03b0015)) (q (w 0xfe4005419b8bfa 0x608f8000833b 0x2a024c0490015 0x8400540198032) (w 0x47e333800a8043 0x2a07bc0f70015 0x1c400541a184da 0x6963cf800a80e3))) (q (q (w 0x2a0c7c18f0015 0xb6c00541a78596 0x2e2a0800a8353 0x56c031c0630209) (w 0x740ea411f823e 0x41c12b8351003b 0xecc2ac85d50796 0x4e40d280c90a1a)) (q (w 0x48c26b801901ee 0x28c071415b8096 0x2ac09581ab83aa 0x13f4304850c8363) (w 0x3440ad81b38272 0x3240a0415b89ae 0x9cc00c81a50012 0x5b62f9816c8373)))))) (q (q (q (q (q (w 0x56c0dc81b309ad 0x12c41a740d181a2 0xde4082827b0862 0x56e0258033024a) (w 0x9628685590049 0xcc060807101c1 0x8401b81d480e3 0x26c2d781610012)) (q (w 0x2b403880cb0192 0x1d7c28640218066 0x12c4338802d04ae 0x840b481050862) (w 0x4d409180b1034a 0x9cc00c81b90012 0x13c053823680e3 0x9426080e702b2))) (q (q (w 0x134016850d0ab2 0x9600c80f308d6 0x48c012810d0dd5 0x9cc00480710102) (w 0x8400c81b9026a 0x19c312402581a2 0x940788535030a 0x872012c0190162)) (q (w 0x940c981310a6a 0x34400c80b103ee 0x9ec04e8310804b 0x13e1bc804b02b6) (w 0x1ac027819100dd 0x4340ea404f8042 0x60c035c6eb00cf 0x4d40258311028e)))) (q (q (q (w 0x1762038c04f0042 0x1bc07a81bb0ab2 0x8402780710282 0x584152813c8043) (w 0x840c985af0862 0x860688025036e 0x11aa012c0190011 0x1d407b80370be6)) (q (w 0x32406380f10156 0x16c0d5404f8042 0x8406380f10156 0x13c21885af02c2) (w 0x10c42d781a701a2 0x1382038c0d1009e 0x7dc09740818aae 0x136401880808137))) (q (q (w 0x13c0c9813100e2 0x32401280c701e2 0x8606880210196 0x1422012c57b00f1) (w 0x94018c4fb019e 0x1ccc0da404f85ee 0x2e0dd800a80e3 0x1e2040c0190059)) (q (w 0x62a067c08101a6 0x1240b780d9009a 0x158c17b810a81a3 0x3c427080d101aa) (w 0x2dc0d2817d025e 0x1414019801901ae 0x15fc0c740d18042 0x33c0688079004a))))) (q (q (q (w 0x36427040798042 0x2408881a9009a 0x502067c5050032 0x6ec067804b0086) (w 0x33e286850508ca 0x87c1ae83df0889 0xbd417e8145090a 0x10b42118425047e)) (q (w 0x143428280cf0a22 0x2c28840cf8ab2 0x3c40d6846502fa 0x14142868559019e) (w 0x8403c80190102 0x13ec08d84be8017 0x3f429a80fd03b2 0x1e600580210272))) (q (q (w 0x1e4282801f09f9 0x242005c0210016 0x47a010c105029a 0x1fc1cc403f807e) (w 0x52c21b4079869e 0x142c127850680ff 0x24602680d88103 0x106c375811908d5)) (w 0x2060408508819f 0x53a068c0fb0205 0xc7818e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,28038754549766),(5,1835054),(6,79724190687278),(7,9298244509317771944078),(8,4611897705203268444166),(10,262470492074342777899685363718),(12,1695879),(13,129207716864046),(14,116012369723558),(15,745551),(16,1139509673046728750),(17,1013423726350442589),(18,1058465773025189934),(19,14831804442),(20,594265928653931297529482231855),(21,558505180820488230),(22,1097825),(23,1785935),(24,1080992568060788826),(25,15771983918),(27,11208286254),(28,1013430323420282913),(29,16980385965),(30,58829979639850),(31,914324193180475438),(32,1085481321059459118),(33,13892804747),(34,648596970684858415),(36,138554573152302),(37,11476754478),(39,8855419053359451758638),(40,94019452526638),(41,97318255845422),(42,79724190720046),(43,97318121644078),(45,97318256042030),(47,129207314800686),(48,113811265773614),(49,810742502336348206),(50,932341891030196270),(51,97867877498926),(52,9335106441476708581423),(53,623994626214341403955243958318),(54,765704855117422638),(55,96768433111086),(56,9298240005716868448298),(57,8892393606853006991505),(58,792727003308638254),(59,1085491215992209441),(60,579423948580465091055545696394),(61,9335137998013805494319),(62,579422739617679909790434885779),(63,76473413581721956750033067),(64,9298240005717673852970),(72,78621188554781),(74,12617703571),(76,1135026962528878608),(77,11946770493),(78,120410080772243),(80,56826155070416369027793036),(84,932338592696590382),(86,132502561038382),(87,9335137998014543954074),(88,103364428873774),(89,851279845442764847),(90,50029926727699),(91,1058430584089526318),(92,1053940179675463727),(93,1053956123802296367),(94,1139539358921154607),(95,10537361555),(96,129204562903086),(97,10537361547),(98,1053945678844493871),(99,14698111009),(100,14698111123),(101,14698111115),(102,436892599731879950),(103,76171219020304247382196270),(104,76171219024834787393372304),(107,129206508937262),(109,1085460428459401262),(110,1482931),(111,1013424271475130401),(116,132503232192558),(118,1139543212715114672),(123,94018043166766),(127,128657894252640),(128,62125561348110),(134,11342766126),(135,1139543212648308896),(136,8634058125023820988550),(137,801723204627718186),(138,85770296320060),(139,9335156013512967979188),(142,792727004046802990),(146,16980091061),(147,481911001537724422),(148,12685058205),(149,12013887643),(150,12685041819),(151,12617924778),(153,1342130966025822218),(154,11611234350),(155,12617859226),(156,1966177),(157,16175161517),(158,12617924762),(159,16980091037),(160,11946770586),(161,1179681),(162,20535730194),(163,1466515),(164,58830448975883),(165,12685041835),(167,1277985),(168,26391433445390),(169,12684992669),(170,12684976283),(171,12617859219),(174,1139534415481421978),(175,128657491132466),(176,12013895848),(177,93469763936410),(178,8892384613948544639144),(180,139100369076378),(182,765703199205359642),(188,7583948817),(192,1135006074090520730),(193,1053962723153600659),(194,12684951709),(195,15839617070),(196,43433863675930),(198,96768432914478),(199,129202952192046),(203,3154378769),(205,123709756276893),(206,16980090913),(208,123709756686493),(209,97318390079534),(210,12013617286),(212,16979828883),(213,97867675205658),(214,8389410907),(216,94019385516064),(219,1835041),(226,7584178214),(230,139104060408020),(236,6510305312),(281,1053962173397188658),(282,1013428677307007133),(290,986402131404865678),(296,139104395690157),(309,62127708954656),(311,123709823770657),(313,14698537099),(315,43985767284783),(323,10403111055),(327,1058466322848079904),(338,12683968544),(340,9335115471219240435867),(341,8892384605701536342214),(342,936862535235256395),(350,558506282278330415),(354,563012078982660125),(355,1139543212648251598),(359,131957099724899),(361,123709756661965),(364,123709286916303),(392,8634062628074497917066),(398,15772278923),(413,1067476820973691080),(440,123709890977992),(476,1085481323140030609),(501,307042983687456023622700843014),(507,981898528690495634),(510,1135037413930401981),(528,6107512858),(536,132503030800430),(539,9335133493863080427692),(551,130307833176253),(558,113813010628742),(562,7181393970),(564,76473192180282118280691916),(565,96768164479022),(569,3186987),(576,139104395993293),(577,3186995),(658,7785554008),(659,8302025743839877742606),(670,139104396075210),(678,8892344070006086434985),(682,120410080493714),(684,128657893646432),(685,1008926173768187931),(687,8892344074404670046384),(691,8634062630277010899082),(697,8389279794),(700,8389361724),(703,15771754635),(704,139104396075178),(709,7248633898),(715,9335151511563211866284),(716,138552290484302),(717,1085491220020134095),(720,132506990543048),(727,132503030833198),(733,53331616145440),(738,7584104518),(742,114363102478536),(743,130307229155533),(755,9298244509318241714380),(760,9298212975317508284491),(761,9596829722),(792,8634067138824843673804),(801,1135035762783256614),(808,14564360397),(809,8634089656272956285088),(817,26038640687),(834,211693374359617546),(839,15637995654),(840,14564253830),(843,113259361722383),(844,5369356302),(846,43433863675926),(851,139104060145844),(868,7181221926),(869,9298244509315355771048),(877,1080994218401956011),(880,7181500454),(885,9298244509314483323048),(899,981870491076845706),(903,1139540463198101692),(912,1085495068646301872),(922,50583642505249),(924,62126433886240),(942,7583957040),(956,378344154973216815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2499738,get4 s2499738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2499738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x9bc11a83950ca5 0x1da069c14f01d6 0x134235407781d6 0x366091813681ab) (w 0x386075819b029d 0x49438380670209 0x19e019812f027e 0x10406881290209)) (q (w 0x5ac0338049015a 0x35c0d280b7025e 0x2c00d805f030e 0x15fc0d240338066) (w 0x2c00d818f0182 0x32406580088083 0x94020800b0036 0x7200dc0410066))) (q (q (w 0x2c0c281a1021a 0x6413981a50162 0x57417f81cc803b 0x91c1cc402586e6) (w 0x89c12282b100fa 0x75417f805105b2 0x50407b82d3013e 0x72c0058273034a)) (q (w 0x39a019c0190162 0x28c0e9804181aa 0x60410e81930066 0x1b6c05881f7004a) (w 0x50407b800b05a6 0x7400c8273034a 0x3ac01c401d8036 0x12d200ec00b003a)))) (q (q (q (w 0x67c082810d00ca 0x4a40a9821d0326 0x6405884d703ee 0x39c05181d4804b) (w 0x12c0a58111009a 0x2a40d240338032 0x41408680330282 0x6c005803b024a)) (q (w 0xce00c80b1003a 0x48c04080910221 0x64c03081a50282 0x7dc01984c9043a) (w 0x7400d80190162 0x2c00e80d3004a 0x10c42a6401d8036 0x574092802105fe))) (q (q (w 0xff4029841c8043 0xb4c07b8021001e 0x9cc05881a50282 0x3e00582df0032) (w 0x4443478053083d 0xb7c15580190096 0x5840a040218016 0x59420f85af004b)) (q (w 0xb7c0078021015a 0x3e00d801d0016 0x1e413d830f0ca1 0x159c0058373069e) (w 0xcdc03c401d8096 0x15e4321402186e2 0x84110863106a6 0x69400581d5020e))))) (q (q (q (q (w 0x159c07b82ff0306 0x7405881f70096 0xc4200ec01b001e 0x3c025801d000a) (w 0xfc18840058036 0x140a081470aaa 0x1fa002c01b001e 0x28c020401d81ba)) (q (w 0x8610e819303aa 0x7dc082810d033a 0x6c00e813d02d2 0x7c038401d826a) (w 0x7409180338102 0x7600d800f000a 0x67410e819300dd 0x5040fb8161021a))) (q (q (w 0x74005803b026e 0x58c08a86428073 0x4dc0fb8107021a 0x15c0d18160807f) (w 0x3402a81a48083 0x264020803f023a 0x5040dd823302f2 0x1400e80390062)) (q (w 0x1626b801b001e 0x82006c03b0049 0x4f408281f7021a 0x45a00ec13502d2) (w 0xdf409084550822 0x3b42a680db002e 0x52c0b081a503a2 0x120400e80dd01d2)))) (q (q (q (w 0x4d4005800500ee 0x16c0ea40178096 0xc4404b814700d6 0x7602581350ace) (w 0x4d4086805b0dd5 0x840fb813c804b 0x162c00f85068043 0x1a6415a841d07ae)) (q (w 0x3a4067804d0466 0x9401081bb01ba 0x48c09a8017003a 0x3c005800500ee) (w 0x64c365400f8036 0x3409b81f7043a 0x1dc00d800f015a 0xcea002c00b000a))) (q (q (w 0x1c3c1fd8221044a 0x140aa81350036 0x1440ea400d8016 0x6407b80930222) (w 0x14095804b0036 0x149200bc00d001f 0x761fd85cf0652 0xc400e802708ad)) (q (w 0x10ac26b80ab002e 0x55409a801b0b2e 0x36006800b000a 0x3dc01b80c70355) (w 0x1409580ab0192 0x5c0078032802f 0x36006801b0246 0x73c219844d0abd)))))) (q (q (q (q (q (w 0x41407b80ed011e 0x754086803700b6 0x2ac24080e30146 0x1dc0aa812b026a) (w 0x3e002800b001a 0x9400280770361 0x6c006800b001e 0x3740968436801b)) (q (w 0x18c14381d4801f 0x4bc0928105021a 0x6c0068005001e 0x632005c00b0076) (w 0x26c10e81930be6 0x3e00680050156 0x414004806d0285 0x30c05f812902a6))) (q (q (w 0x3bc264812f000a 0x692007c00d001e 0x3c00280190086 0x2ac0e8816c802f) (w 0x760078005001a 0x13c21085730be1 0x7406380310466 0x2ac00781bb002e)) (q (w 0x2e005801b000a 0x3740a380e900e9 0x14006800b001e 0x142c0ec8510800b) (w 0x7dc15e821c8017 0xf2c1eb82830d4e 0x542006c4410b16 0xfaa007c17702e2)))) (q (q (q (w 0x162c1e581090506 0x234000401782fe 0x42400986c88003 0x39c07281490002) (w 0xab41e54001884a 0x1d740bb8229056a 0x6e02681c50b8a 0xfb429e81550551)) (q (w 0x6a00ec2c70b02 0x9ac26740218332 0x42114025800a 0x9601284d68003) (w 0x15ca013c13302fd 0x164008808b0112 0x109a018c0e301ce 0x42019c085010e))) (q (q (w 0x10bc3bc403780b2 0x29c05280148073 0x8bc34e8189003e 0x561e0800500ba) (w 0x7e082816102d1 0x7c0d7869702f5 0xb1c05781230326 0x542818581003a)) (q (w 0x5600280250276 0x2f401680030621 0x1b2200ec1890156 0x5c34281270462) (w 0x15640a88149032a 0x20c02e801d0a1a 0x57a00ec69d0312 0x1a40dd81510072))))) (q (q (q (q (w 0xb406685bb0006 0xe0c480ab00ba 0x141409f80d90079 0x74001850d0ab6) (w 0x149a001c1890156 0x11a42aa830f04ae 0xbc240815d06e6 0x2ac02e80bd0006)) (q (w 0xe00284010312 0x52400b81710c85 0x14540a883a5032a 0x1a740c480830006) (w 0xe002840100ba 0x5c43648013024d 0x20c0a48195002e 0xe9407380e502a2))) (q (q (w 0x5cc0ba802a8027 0x10e400786e0802f 0x6ec06e8425001a 0x8740fb8251018a) (w 0x13fc1d28013002e 0x100400a80030a06 0x9a001c005004a 0x654331868508e6)) (q (w 0xe9c21f400d82a2 0x5142b98425063e 0x198c01a848302fe 0xcc0728151001a) (w 0xe94000400d8062 0x174000c42d001a 0xc40198036801b 0x342cc80018002)))) (q (q (q (w 0xe00280030882 0x2e2006c0a50169 0x3e0028273034a 0x48c00480950225) (w 0x1439c81f7025e 0x7626b8015834a 0x7200fc019063a 0x84080401d84e6)) (q (w 0x86287850d0ab2 0xec06280dd086d 0x14541d2801a804b 0x144c00b80128037) (w 0x940fb821d0e72 0xa405040258882 0x1c00280f9008e 0x3425f40078186))) (q (q (w 0x52006c0590022 0xb14264800d000e 0x66402681f70036 0x940cb81010e72) (w 0x7c00e81390042 0x6b428b4007800a 0x940038509059e 0x1409c801d0042)) (q (w 0xc00c8003003e 0x17341dc8104800f 0x11404e82e30166 0x9c4147845d0012) (w 0xc7400c813b000a 0x14142ad8420801b 0x1ec03985a08023 0xb400882df021e))))))) (q (q (q (w 0xfb412b80090352 0x6418e80050a7a 0x136421680008023 0x1c002800d0022) (w 0x32400440018006 0x4ba004c273001e 0x2ec00b81bb054a 0x141407f801308ca)) (q (w 0x1004220802d0a1a 0x6b4282400d8032 0x34005802d0ab2 0xfdc09b400b8032) (w 0x113c1c180bb02ae 0x8842cd81670bce 0x8e434887210832 0x2c16f82ab0d1e))) (q (q (w 0x1c00080190012 0x384000c003000a 0x2001c001036e 0x37c0db4007829e) (w 0xc2688277056a 0x400284cf045e 0x260db8000800b 0x8d419480230e69)) (q (w 0x1c268814301d6 0xc00080050012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h28 h31 h32 h55 h59 h60 h61 h76 h79 h95 h96 h97 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u91 := (R (R (R Z3923 u12 12) u27 27) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u43 := (R (R (R Z3929 u12 12) u76 76) u107 107)
  have u51 := (R (R (R Z3934 u12 12) u76 76) u115 115)
  have u57 := (R (R (R Z3937 u12 12) u76 76) u121 121)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2499738 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1514 32),Z2859,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z406,(R u34 Z1910 34),Z3546,Z406⟩,⟨(R u82 Z907 82),(R (R Z2112 u97 97) u107 107),Z4110,(R u82 Z907 82)⟩,⟨Z1156,Z2369,Z1156,Z1156⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1735 98),(R Z2911 u128 128),(R u65 Z128 65)⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3745,(R (R Z509 u66 66) u76 76)⟩,⟨(R Z1021 u92 92),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1205 u20 20),(R (R Z2486 u111 111) u128 128),(R Z1205 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1810 34),Z3177,(R u65 Z237 65)⟩,⟨Z651,Z2020,Z3909,Z651⟩,⟨Z1065,(R (R (R Z2300 u47 47) u61 61) u173 173),Z1065,Z1065⟩,⟨(R u91 Z1262 91),Z2700,(R u91 Z1262 91),(R u91 Z1262 91)⟩⟩,⟨⟨Z329,Z1867,Z3323,Z329⟩,⟨(R u15 Z735 15),Z2046,Z3952,(R u15 Z735 15)⟩,⟨(R u82 Z1109 82),Z2341,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),Z2762,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1533,(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z423 1),(R u34 Z1922 34),Z3561,(R u1 Z423 1)⟩,⟨(R u51 Z936 51),(R u34 Z2122 34),Z4129,(R u51 Z936 51)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2377,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1746,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),(R (R Z191 u66 66) u76 76)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1988,Z3816,(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z1032,Z2223,Z1032,Z1032⟩,⟨Z1215,(R (R (R (R u51 Z2615 51) u55 55) u59 59) u179 179),Z1215,Z1215⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1828 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z296 u66 66)⟩,⟨Z663,Z2028,(R (R Z3918 u12 12) u76 76),Z663⟩,⟨(R Z1072 u81 81),Z2320,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u82 Z1323 82),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z342,(R Z1875 u33 33),Z3385,Z342⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2054,Z4024,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1119 82),Z2345,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1479,(R Z2778 u50 50),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1545,Z2897,(R u1 Z102 1)⟩,⟨(R u65 Z441 65),(R u98 Z1938 98),Z3637,(R u65 Z441 65)⟩,⟨(R u91 Z951 91),(R u98 Z2148 98),Z4140,(R u91 Z951 91)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2459 u47 47) u64 64) u176 176),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),(R u51 Z1765 51),(R u60 Z2977 60),(R u1 Z206 1)⟩,⟨Z628,(R (R Z2009 u111 111) u119 119),Z3866,Z628⟩,⟨(R Z1046 u17 17),(R u60 (R u43 Z2231 43) 60),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1229 u96 96),Z2647,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1838 98),(R (R Z3224 u125 125) u128 128),(R u15 Z308 15)⟩,⟨(R Z670 u79 79),Z2034,(R (R Z3930 u12 12) u76 76),(R Z670 u79 79)⟩,⟨(R u18 Z1081 18),(R (R Z2328 u111 111) u125 125),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u123 (R u91 Z1382 91) 123),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩,⟨⟨Z363,Z1892,Z3491,Z363⟩,⟨(R u15 Z781 15),Z2064,Z4055,(R u15 Z781 15)⟩,⟨Z1130,Z2357,Z1130,Z1130⟩,⟨(R (R Z1496 u95 95) u125 125),Z2783,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R u28 Z1617 28) 32),(R (R Z2906 u119 119) u128 128),(R u65 Z118 65)⟩,⟨(R u65 Z449 65),(R u98 Z1950 98),Z3670,(R u65 Z449 65)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u32 Z1191 32),(R (R Z2482 u111 111) u128 128),(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1796 u97 97) u107 107) u115 115),(R u60 (R u28 Z3086 28) 60),(R u65 Z227 65)⟩,⟨(R u15 Z633 15),Z2014,Z3900,(R u15 Z633 15)⟩,⟨Z1057,Z2276,Z1057,Z1057⟩,⟨(R Z1234 u96 96),Z2692,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u15 Z317 15),Z1854,(R Z3229 u128 128),(R u15 Z317 15)⟩,⟨Z720,Z2042,(R (R Z3939 u12 12) u76 76),Z720⟩,⟨(R u18 Z1094 18),Z2332,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1453,Z2755,Z1453,Z1453⟩⟩,⟨⟨Z401,(R Z1900 u97 97),Z3500,Z401⟩,⟨Z818,(R u43 Z2077 43),Z4064,Z818⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2363,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1502 32),Z2799,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1515 32),Z2871,(R u65 Z24 65)⟩,⟨(R u1 Z417 1),(R u34 Z1911 34),Z3553,(R u1 Z417 1)⟩,⟨(R u82 Z910 82),(R (R (R Z2114 u97 97) u107 107) u121 121),Z4113,(R u82 Z910 82)⟩,⟨Z1158,Z2371,Z1158,Z1158⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1736 98),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),(R u65 Z129 65)⟩,⟨Z512,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3756,Z512⟩,⟨Z1023,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z1023,Z1023⟩,⟨Z1211,(R Z2487 u128 128),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1811 34),Z3194,(R u65 Z238 65)⟩,⟨Z652,Z2021,Z3913,Z652⟩,⟨Z1069,(R (R (R Z2302 u47 47) u61 61) u173 173),Z1069,Z1069⟩,⟨(R u91 Z1273 91),Z2719,(R u91 Z1273 91),(R u91 Z1273 91)⟩⟩,⟨⟨Z332,Z1868,Z3325,Z332⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2047,Z3956,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1113 82),Z2342,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z2767,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨Z88,Z1534,(R (R (R Z2881 u55 55) u64 64) u184 184),Z88⟩,⟨(R u1 Z424 1),(R u98 Z1932 98),Z3613,(R u1 Z424 1)⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u34 Z2128 34),Z4132,(R (R (R Z938 u17 17) u20 20) u27 27)⟩,⟨(R Z1178 u119 119),Z2380,(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u51 Z1752 51),Z2965,(R (R Z193 u66 66) u76 76)⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),Z3817,Z618⟩,⟨Z1038,(R u60 (R u43 Z2226 43) 60),Z1038,Z1038⟩,⟨Z1218,(R (R (R (R u51 Z2616 51) u55 55) u59 59) u179 179),Z1218,Z1218⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1829 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z298 u66 66)⟩,⟨Z664,Z2029,(R (R Z3922 u12 12) u76 76),Z664⟩,⟨(R Z1074 u81 81),(R (R Z2323 u111 111) u125 125),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u82 Z1331 82),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z345,(R Z1877 u33 33),Z3445,Z345⟩,⟨Z777,Z2055,Z4025,Z777⟩,⟨(R u82 Z1120 82),Z2351,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1481,(R Z2779 u50 50),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1546,Z2898,(R u1 Z103 1)⟩,⟨(R u65 Z443 65),(R u98 Z1942 98),Z3639,(R u65 Z443 65)⟩,⟨(R u91 Z960 91),(R u98 Z2151 98),Z4158,(R u91 Z960 91)⟩,⟨Z1182,(R (R (R Z2460 u47 47) u64 64) u176 176),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z207 1),(R u51 (R u43 Z1766 43) 51),Z3010,(R u1 Z207 1)⟩,⟨(R u15 Z630 15),(R (R Z2010 u111 111) u119 119),Z3868,(R u15 Z630 15)⟩,⟨(R Z1048 u17 17),(R u60 Z2235 60),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1230 u96 96),(R u60 (R u51 Z2652 51) 60),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),(R u15 Z309 15)⟩,⟨Z671,Z2039,(R (R Z3931 u12 12) u76 76),Z671⟩,⟨(R u18 Z1083 18),Z2329,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z2750 u119 119) u125 125),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩,⟨⟨Z387,Z1893,Z3495,Z387⟩,⟨(R u32 (R u15 Z785 15) 32),(R u57 (R u43 Z2067 43) 57),Z4056,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1132,Z2358,Z1132,Z1132⟩,⟨(R (R Z1497 u95 95) u125 125),Z2788,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 (R u28 Z1623 28) 32),(R (R Z2907 u119 119) u128 128),(R u65 Z125 65)⟩,⟨(R u65 Z450 65),Z1958,Z3691,(R u65 Z450 65)⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u32 Z1196 32),(R Z2483 u111 111),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1799,(R u60 (R u28 Z3087 28) 60),(R u65 Z231 65)⟩,⟨(R u15 Z634 15),Z2016,Z3902,(R u15 Z634 15)⟩,⟨Z1058,Z2285,Z1058,Z1058⟩,⟨Z1235,(R (R (R Z2694 u114 114) u115 115) u124 124),Z1235,Z1235⟩⟩,⟨⟨(R u15 Z318 15),Z1855,Z3317,(R u15 Z318 15)⟩,⟨Z721,Z2043,Z3945,Z721⟩,⟨(R u82 Z1103 82),Z2333,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1455,Z2756,Z1455,Z1455⟩⟩,⟨⟨Z402,(R Z1901 u97 97),Z3517,Z402⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u57 (R u43 Z2080 43) 57),Z4104,(R (R (R Z824 u76 76) u79 79) u96 96)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2365,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1503 32),(R Z2802 u114 114),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1516 32),Z2872,(R u65 Z25 65)⟩,⟨(R u1 Z420 1),(R u34 Z1916 34),Z3559,(R u1 Z420 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2116 u97 97) u107 107) u121 121),Z4124,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2374,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1739 98),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),(R u65 Z130 65)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3810,(R u43 (R u15 Z525 15) 43)⟩,⟨Z1025,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z1025,Z1025⟩,⟨Z1212,(R u57 (R u51 Z2499 51) 57),Z1212,Z1212⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1826 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u65 Z239 65)⟩,⟨Z653,Z2025,Z3914,Z653⟩,⟨(R Z1070 u81 81),Z2307,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1286 u81 81) u121 121),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨Z333,Z1872,Z3327,Z333⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2051,Z3957,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1114 82),Z2343,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z2768,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1535,(R (R (R Z2883 u55 55) u64 64) u184 184),(R u1 Z99 1)⟩,⟨(R u1 Z426 1),(R u98 Z1936 98),Z3632,(R u1 Z426 1)⟩,⟨(R u91 Z948 91),(R u34 Z2134 34),Z4136,(R u91 Z948 91)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2435,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u51 (R u43 Z1754 43) 51),(R u60 (R u57 Z2966 57) 60),Z194⟩,⟨(R u15 Z621 15),(R Z2006 u111 111),Z3823,(R u15 Z621 15)⟩,⟨Z1039,(R u43 Z2228 43),Z1039,Z1039⟩,⟨Z1224,(R (R (R (R u51 Z2619 51) u55 55) u59 59) u179 179),Z1224,Z1224⟩⟩,⟨⟨Z300,(R u98 Z1836 98),Z3220,Z300⟩,⟨(R Z665 u79 79),Z2031,(R (R Z3924 u12 12) u76 76),(R Z665 u79 79)⟩,⟨Z1076,(R (R Z2325 u111 111) u125 125),Z1076,Z1076⟩,⟨(R u82 Z1332 82),Z2736,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z347 u79 79),Z1880,Z3488,(R Z347 u79 79)⟩,⟨(R u15 Z779 15),Z2057,Z4030,(R u15 Z779 15)⟩,⟨(R u82 Z1121 82),Z2354,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1490,Z2781,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1547 u96 96),Z2901,(R u1 Z104 1)⟩,⟨(R u65 Z446 65),(R u98 Z1943 98),Z3641,(R u65 Z446 65)⟩,⟨(R (R Z966 u81 81) u115 115),(R u98 Z2152 98),Z4161,(R (R Z966 u81 81) u115 115)⟩,⟨(R u32 Z1184 32),Z2472,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z211 1),Z1779,(R (R (R Z3013 u114 114) u121 121) u124 124),(R u1 Z211 1)⟩,⟨(R u15 Z631 15),Z2011,(R (R Z3895 u12 12) u76 76),(R u15 Z631 15)⟩,⟨Z1051,(R u60 Z2240 60),Z1051,Z1051⟩,⟨(R Z1232 u96 96),(R u60 (R u51 Z2655 51) 60),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1840 98),(R (R Z3226 u125 125) u128 128),(R u15 Z314 15)⟩,⟨Z718,Z2040,(R (R Z3935 u12 12) u76 76),Z718⟩,⟨(R u18 Z1087 18),Z2330,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R Z2752 u113 113) u119 119) u125 125),(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R (R u91 Z1388 91) u92 92) u95 95)⟩⟩,⟨⟨Z396,Z1894,Z3496,Z396⟩,⟨(R u32 (R u15 Z787 15) 32),(R u57 Z2070 57),Z4060,(R u32 (R u15 Z787 15) 32)⟩,⟨Z1135,Z2359,Z1135,Z1135⟩,⟨(R (R Z1499 u95 95) u125 125),Z2793,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R Z2909 u119 119) u128 128),(R u65 Z126 65)⟩,⟨(R u65 Z452 65),Z1965,Z3692,(R u65 Z452 65)⟩,⟨(R u82 Z1009 82),(R u98 Z2161 98),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u32 Z1197 32),(R (R Z2484 u111 111) u128 128),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1800 34),(R u60 (R u28 Z3091 28) 60),(R u65 Z232 65)⟩,⟨Z643,Z2017,Z3906,Z643⟩,⟨Z1063,(R (R (R Z2297 u47 47) u61 61) u173 173),Z1063,Z1063⟩,⟨(R u57 Z1254 57),(R (R (R Z2695 u114 114) u115 115) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u15 Z320 15),Z1860,Z3318,(R u15 Z320 15)⟩,⟨Z722,Z2044,Z3949,Z722⟩,⟨(R u82 Z1107 82),Z2337,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1464,Z2757,Z1464,Z1464⟩⟩,⟨⟨Z403,(R Z1903 u97 97),Z3521,Z403⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),(R u57 Z2083 57),Z4105,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2367,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R u32 Z1504 32),(R Z2804 u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1532,Z2875,(R u65 Z28 65)⟩,⟨(R u1 Z421 1),(R u34 Z1917 34),Z3560,(R u1 Z421 1)⟩,⟨Z917,Z2117,Z4128,Z917⟩,⟨(R Z1176 u95 95),Z2375,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z139,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),Z139⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3813,(R u43 (R u15 Z530 15) 43)⟩,⟨Z1027,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z1027,Z1027⟩,⟨Z1214,(R u51 Z2598 51),Z1214,Z1214⟩⟩,⟨⟨Z275,(R u98 Z1827 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z275⟩,⟨Z654,Z2026,Z3917,Z654⟩,⟨(R Z1071 u81 81),Z2311,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u82 Z1319 82),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z336,(R Z1874 u33 33),Z3328,Z336⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2052,Z3960,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1115 82),Z2344,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1478,(R Z2776 u50 50),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1536,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u1 Z101 1)⟩,⟨(R u65 Z437 65),(R u98 Z1937 98),Z3635,(R u65 Z437 65)⟩,⟨Z949,(R u98 Z2145 98),Z4137,Z949⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2458 u47 47) u64 64) u176 176),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R u51 (R u43 Z1763 43) 51),(R u60 (R u57 Z2968 57) 60),(R u1 Z205 1)⟩,⟨(R u15 Z622 15),(R (R Z2008 u111 111) u119 119),Z3854,(R u15 Z622 15)⟩,⟨Z1043,(R u60 (R u43 Z2229 43) 60),Z1043,Z1043⟩,⟨Z1227,(R (R (R (R u51 Z2620 51) u55 55) u59 59) u179 179),Z1227,Z1227⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1837 98),Z3223,(R u15 Z302 15)⟩,⟨(R Z666 u79 79),Z2033,(R (R Z3928 u12 12) u76 76),(R Z666 u79 79)⟩,⟨(R u18 Z1077 18),(R (R Z2326 u111 111) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z1337 u92 92),(R (R (R Z2747 u113 113) u119 119) u125 125),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z353,Z1881,Z3489,Z353⟩,⟨(R u32 (R u15 Z780 15) 32),Z2059,Z4053,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1129,Z2356,Z1129,Z1129⟩,⟨(R (R Z1495 u95 95) u125 125),Z2782,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1552 u96 96),Z2904,(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R u98 Z1948 98),Z3665,(R u65 Z447 65)⟩,⟨(R u82 Z997 82),(R u98 Z2154 98),Z4164,(R u82 Z997 82)⟩,⟨(R u32 Z1190 32),Z2479,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1793 u97 97) u107 107) u115 115),(R (R (R Z3015 u114 114) u121 121) u124 124),(R u1 Z212 1)⟩,⟨(R u15 Z632 15),Z2013,Z3896,(R u15 Z632 15)⟩,⟨Z1053,(R (R (R Z2273 u76 76) u107 107) u124 124),Z1053,Z1053⟩,⟨(R Z1233 u96 96),(R u60 Z2664 60),(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨(R u15 Z315 15),Z1852,(R (R Z3227 u125 125) u128 128),(R u15 Z315 15)⟩,⟨Z719,Z2041,(R (R Z3936 u12 12) u76 76),Z719⟩,⟨(R u18 Z1089 18),Z2331,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1447,Z2753,Z1447,Z1447⟩⟩,⟨⟨Z400,Z1898,Z3498,Z400⟩,⟨(R u32 Z793 32),(R u57 (R u43 Z2076 43) 57),Z4061,(R u32 Z793 32)⟩,⟨Z1141,Z2361,Z1141,Z1141⟩,⟨Z1500,Z2794,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2910 u119 119) u128 128),(R u65 Z127 65)⟩,⟨Z455,Z1971,Z3696,Z455⟩,⟨(R u82 Z1012 82),(R u43 Z2174 43),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u32 Z1202 32),(R (R Z2485 u111 111) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1801 34),(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188),(R u65 Z233 65)⟩,⟨Z650,Z2019,Z3908,Z650⟩,⟨Z1064,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1064,Z1064⟩,⟨(R (R (R Z1256 u17 17) u26 26) u27 27),(R (R (R Z2697 u114 114) u115 115) u124 124),(R (R (R Z1256 u17 17) u26 26) u27 27),(R (R (R Z1256 u17 17) u26 26) u27 27)⟩⟩,⟨⟨Z323,Z1866,Z3321,Z323⟩,⟨(R u15 Z725 15),Z2045,Z3951,(R u15 Z725 15)⟩,⟨(R u82 Z1108 82),Z2339,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z2761,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z404,(R u34 Z1906 34),Z3524,Z404⟩,⟨(R u82 Z906 82),Z2097,Z4109,(R u82 Z906 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2368,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1509,(R Z2805 u114 114),Z1509,Z1509⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
