import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 120410416455883) (lf 3162411) (lf 141838208024582)) (node (lf 10805764239) (lf 1761367) (lf 3211625) (lf 10805764239)) (node (lf 3288719377) (lf 194621209395299) (lf 100066027552796) (lf 3288719377)) (node (lf 4094124061) (lf 1990866) (lf 131957099724906) (lf 4094124061))) (node (node (lf 43431850270727) (lf 43435743043599) (lf 3391803) (lf 43431850270727)) (node (lf 10805813401) (lf 66526426882073) (lf 3277173) (lf 10805813401)) (node (lf 11289920815357093109778) (lf 66528037642313) (lf 1917034) (lf 11289920815357093109778)) (node (lf 4228309039) (lf 1693419988130267224) (lf 4228309039) (lf 4228309039))) (node (node (lf 15944596496403) (lf 62127843434513) (lf 3211591) (lf 15944596496403)) (node (lf 58827026571307) (lf 12765570287405265141786) (lf 3441023) (lf 58827026571307)) (node (lf 12349530262) (lf 1941613) (lf 138550679928886) (lf 12349530262)) (node (lf 1630279) (lf 25636356158) (lf 1630279) (lf 1630279))) (node (node (lf 1269787) (lf 133605361361107) (lf 3473755) (lf 1269787)) (node (lf 1433647) (lf 139103053766813) (lf 133050571571216) (lf 1433647)) (node (lf 16644513944) (lf 1657386792527921232) (lf 138552290541646) (lf 16644513944)) (node (lf 7047028807) (lf 3514795) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 2617434119) (lf 128656686547147) (lf 3408175) (lf 2617434119)) (node (lf 10738679950) (lf 12617996333166656897046) (lf 3391851) (lf 10738679950)) (node (lf 3288670225) (lf 1612345848116297766) (lf 126454307012636) (lf 3288670225)) (node (lf 68723570860061) (lf 68727329415221) (lf 136355548954736) (lf 68723570860061))) (node (node (lf 9961593089371192508422) (lf 12322848423038629232654) (lf 3350935) (lf 9961593089371192508422)) (node (lf 30239724216359) (lf 5973286937) (lf 3375481) (lf 30239724216359)) (node (lf 4094107701) (lf 13282196226605859799080) (lf 2064508) (lf 4094107701)) (node (lf 3825606689) (lf 16712114409) (lf 3825606689) (lf 3825606689))) (node (node (lf 47830433718291) (lf 7583965201) (lf 3457359) (lf 47830433718291)) (node (lf 58827026554891) (lf 120960977551514) (lf 83572547584016) (lf 58827026554891)) (node (lf 3825655849) (lf 68727060930637) (lf 126456320278586) (lf 3825655849)) (node (lf 56630151012359) (lf 16913465584) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 50031738707987) (lf 133055538430163) (lf 3375457) (lf 50031738707987)) (node (lf 11142112670088899674150) (lf 6376087639) (lf 1245208) (lf 11142112670088899674150)) (node (lf 32439015923739) (lf 1990771) (lf 131955757547606) (lf 32439015923739)) (node (lf 14027399367) (lf 3211535) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13422952585) (lf 6241787981) (lf 3211569) (lf 13422952585)) (node (lf 2214830105) (lf 972895731106496662) (lf 3342701) (lf 2214830105)) (node (lf 132503030849681) (lf 1900775) (lf 138548935098396) (lf 132503030849681)) (node (lf 95509714816837451367415836) (lf 13724936101522781667380) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 13892968591) (lf 113813011087502) (lf 3506497) (lf 13892968591)) (node (lf 56628540137479) (lf 119311441666201) (lf 3187075) (lf 56628540137479)) (node (lf 1499191) (lf 58830516477995) (lf 102266795671606) (lf 1499191)) (node (lf 1441185969377509408) (lf 68727329235005) (lf 1441185969377509408) (lf 1441185969377509408))) (node (node (lf 47832446984199) (lf 1728595) (lf 3293523) (lf 47832446984199)) (node (lf 10994736881380184383498) (lf 6241869901) (lf 100065222246416) (lf 10994736881380184383498)) (node (lf 3825639449) (lf 13429788193594314162220) (lf 138550948364346) (lf 3825639449)) (node (lf 118211393167559) (lf 3227907) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 12550643867) (lf 7852466261) (lf 3490145) (lf 12550643867)) (node (lf 11812593806) (lf 5973352481) (lf 117657945423896) (lf 11812593806)) (node (lf 11584834533905444192282) (lf 63228563054643) (lf 128657491050586) (lf 11584834533905444192282)) (node (lf 15638143177) (lf 3522845) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 2885902347) (lf 14832738507) (lf 3424567) (lf 2885902347)) (node (lf 2214797329) (lf 5973401685) (lf 3482023) (lf 2214797329)) (node (lf 32439284424723) (lf 62129454243913) (lf 1687630) (lf 32439284424723)) (node (lf 516151) (lf 138555110105300) (lf 516151) (lf 516151))) (node (node (lf 3422740499) (lf 5436465225) (lf 3195205) (lf 3422740499)) (node (lf 3825606697) (lf 51133398278219) (lf 3416479) (lf 3825606697)) (node (lf 11437260579666835947542) (lf 1630361895557480490) (lf 126456051843126) (lf 11437260579666835947542)) (node (lf 1679561) (lf 1711436585126035516) (lf 1679561) (lf 1679561))) (node (node (lf 14429905047) (lf 12470404365078758055954) (lf 3211609) (lf 14429905047)) (node (lf 4094042157) (lf 8389369941) (lf 119856431841296) (lf 4094042157)) (node (lf 8120639513) (lf 1974385) (lf 128656685744206) (lf 8120639513)) (node (lf 117661570236615) (lf 3326211) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 85837127663781805736280084) (lf 14832804051) (lf 3342691) (lf 85837127663781805736280084)) (node (lf 1433742) (lf 1585318751787155488) (lf 131951596797976) (lf 1433742)) (node (lf 1532058) (lf 1666395090623021106) (lf 128658296356966) (lf 1532058)) (node (lf 50033081278475) (lf 3260709) (lf 50033081278475) (lf 50033081278475))))) (node (node (node (node (lf 1543626759) (lf 129207314784459) (lf 3244331) (lf 1543626759)) (node (lf 10403111055) (lf 48934106488855) (lf 3309929) (lf 10403111055)) (node (lf 7583703087) (lf 1892455) (lf 102265050841116) (lf 7583703087)) (node (lf 8389107771) (lf 2007157) (lf 136355146301546) (lf 8389107771))) (node (node (lf 43433863553039) (lf 12322848423588720623686) (lf 3473723) (lf 43433863553039)) (node (lf 10805813393) (lf 8120901717) (lf 3309941) (lf 10805813393)) (node (lf 3825639475) (lf 66528037642281) (lf 1966192) (lf 3825639475)) (node (lf 4094107697) (lf 1693419988130267192) (lf 4094107697) (lf 4094107697))) (node (node (lf 117108525703317) (lf 7583965261) (lf 3293515) (lf 117108525703317)) (node (lf 58827831877675) (lf 120410684874907) (lf 3473791) (lf 58827831877675)) (node (lf 1499286) (lf 68727060930667) (lf 113262180548666) (lf 1499286)) (node (lf 56630151028807) (lf 2072825) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 50029725442067) (lf 133605361377491) (lf 3490139) (lf 50029725442067)) (node (lf 26941189349415) (lf 778331) (lf 136349106503696) (lf 26941189349415)) (node (lf 1531963) (lf 1657386792527921200) (lf 119861129461846) (lf 1531963)) (node (lf 5973352521) (lf 3547567) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 4764917767) (lf 5436448843) (lf 3457327) (lf 4764917767)) (node (lf 10738647182) (lf 12617996333166656798742) (lf 3457387) (lf 10738647182)) (node (lf 7583703081) (lf 1612345848116068390) (lf 128653330300956) (lf 7583703081)) (node (lf 8389107765) (lf 68727597867093) (lf 138554572243056) (lf 8389107765))) (node (node (lf 11745239183) (lf 936862535504150670) (lf 3375425) (lf 11745239183)) (node (lf 56628540153895) (lf 8120901657) (lf 3424633) (lf 56628540153895)) (node (lf 3825639445) (lf 136355549880520) (lf 102266258800686) (lf 3825639445)) (node (lf 1441185969646010416) (lf 16712114361) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 47830433718279) (lf 114912858316945) (lf 3490127) (lf 47830433718279)) (node (lf 58827831861259) (lf 120410617757850) (lf 85771570872336) (lf 58827831861259)) (node (lf 3825655833) (lf 68727060930605) (lf 128655343566906) (lf 3825655833)) (node (lf 56630687883271) (lf 3162371) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 50031738707979) (lf 5973385299) (lf 3408225) (lf 50031738707979)) (node (lf 11142112670088899674126) (lf 6376087631) (lf 100065759117336) (lf 11142112670088899674126)) (node (lf 11584834534455804051498) (lf 64329148555347) (lf 136353804124246) (lf 11584834534455804051498)) (node (lf 14564270279) (lf 3244315) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1812062219) (lf 7315529805) (lf 3162419) (lf 1812062219)) (node (lf 2214830105) (lf 118761685827734) (lf 3285391) (lf 2214830105)) (node (lf 32439284441139) (lf 1892550) (lf 1425454) (lf 32439284441139)) (node (lf 139100906021021) (lf 13724936103172250435636) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 113261375783055) (lf 1712209) (lf 3522881) (lf 113261375783055)) (node (lf 10847144907794660253702) (lf 136903762043033) (lf 3219847) (lf 10847144907794660253702)) (node (lf 31339772796967) (lf 1630362445917470794) (lf 113261912113206) (lf 31339772796967)) (node (lf 1441184869865881632) (lf 1711436585663037532) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 12282175639) (lf 63227623530515) (lf 3342675) (lf 12282175639)) (node (lf 3288703019) (lf 8389369947) (lf 102264245534736) (lf 3288703019)) (node (lf 8120639541) (lf 139104396091627) (lf 117661569302606) (lf 8120639541)) (node (lf 127007486189767) (lf 3260675) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 14698127515) (lf 5973385237) (lf 3514795) (lf 14698127515)) (node (lf 1441967) (lf 1585318752055656528) (lf 119856968712216) (lf 1441967)) (node (lf 1540283) (lf 1666395641519816786) (lf 131956025983066) (lf 1540283)) (node (lf 1663051) (lf 3178789) (lf 1663051) (lf 1663051)))) (node (node (node (lf 5033385995) (lf 15906480331) (lf 3522871) (lf 5033385995)) (node (lf 2214797329) (lf 5973401673) (lf 3506545) (lf 2214797329)) (node (lf 63225878470707) (lf 62129454243881) (lf 1753174) (lf 63225878470707)) (node (lf 516143) (lf 2039929) (lf 516143) (lf 516143))) (node (node (lf 5570224147) (lf 62127843434569) (lf 3227973) (lf 5570224147)) (node (lf 7046832169) (lf 12765570287955625001034) (lf 3359103) (lf 7046832169)) (node (lf 11437260579666835849238) (lf 15839617226) (lf 128655075131446) (lf 11437260579666835849238)) (node (lf 1745097) (lf 16980549821) (lf 1745097) (lf 1745097))) (node (node (lf 117659959230615) (lf 12470512453668838203410) (lf 3359067) (lf 117659959230615)) (node (lf 3288702989) (lf 8389369933) (lf 126453501706256) (lf 3288702989)) (node (lf 94300641405253634983526424) (lf 62129722695729) (lf 131955220676686) (lf 94300641405253634983526424)) (node (lf 126457663258823) (lf 3350935) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 85837127663781805736280076) (lf 16443416787) (lf 3359079) (lf 85837127663781805736280076)) (node (lf 1450033) (lf 63229100089443) (lf 136349643374616) (lf 1450033)) (node (lf 1548349) (lf 16376553682) (lf 131956831289446) (lf 1548349)) (node (lf 58829174300683) (lf 3309861) (lf 58829174300683) (lf 58829174300683))))) (node (node (node (node (lf 2617368583) (lf 129207314800843) (lf 3309867) (lf 2617368583)) (node (lf 87971266216078) (lf 47834326425623) (lf 3342697) (lf 87971266216078)) (node (lf 3288702993) (lf 57731273482279) (lf 113260167282716) (lf 3288702993)) (node (lf 68723570860085) (lf 68727597867123) (lf 138554169589866) (lf 68723570860085))) (node (node (lf 43433863536651) (lf 12322848423588720623630) (lf 3522875) (lf 43433863536651)) (node (lf 10805780625) (lf 5973385241) (lf 3342709) (lf 10805780625)) (node (lf 4094074931) (lf 13282160193960348811304) (lf 1982578) (lf 4094074931)) (node (lf 4094107681) (lf 1693419988130136120) (lf 4094107681) (lf 4094107681))) (node (node (lf 1237015) (lf 7583965257) (lf 3342667) (lf 1237015)) (node (lf 32438747488267) (lf 120960977617098) (lf 3506559) (lf 32438747488267)) (node (lf 1515577) (lf 62129722712109) (lf 117660227125306) (lf 1515577)) (node (lf 56629748359175) (lf 2072817) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 50029725442059) (lf 119861130461395) (lf 3539291) (lf 50029725442059)) (node (lf 26941189349391) (lf 778327) (lf 138548129792016) (lf 26941189349391)) (node (lf 33539064487979) (lf 1657386792527724592) (lf 126458199326806) (lf 33539064487979)) (node (lf 7047094345) (lf 3383707) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 4765048839) (lf 6241755211) (lf 3506479) (lf 4765048839)) (node (lf 10335993998) (lf 12617996332616565440534) (lf 3178861) (lf 10335993998)) (node (lf 7583703057) (lf 1612345298024710182) (lf 131951865233436) (lf 7583703057)) (node (lf 8389107757) (lf 68727597867061) (lf 138555109113976) (lf 8389107757))) (node (node (lf 13892722831) (lf 114363102478478) (lf 3440961) (lf 13892722831)) (node (lf 30239724199943) (lf 103972048106303450790821912) (lf 3449251) (lf 30239724199943)) (node (lf 7852204085) (lf 1925227) (lf 131953073193006) (lf 7852204085)) (node (lf 1441185969646010400) (lf 1121530463204868280) (lf 1441185969646010400) (lf 1441185969646010400))) (node (node (lf 47832447000599) (lf 114912858284177) (lf 3539279) (lf 47832447000599)) (node (lf 10994520702001000833034) (lf 1810525) (lf 1179664) (lf 10994520702001000833034)) (node (lf 8120639543) (lf 13429734148749316948012) (lf 131953878499386) (lf 8120639543)) (node (lf 12027664488512367419398) (lf 3187075) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 10404224881745549475850) (lf 7852433491) (lf 3440993) (lf 10404224881745549475850)) (node (lf 11142112670088899641358) (lf 6241853473) (lf 102264782405656) (lf 11142112670088899641358)) (node (lf 11584834534455804051482) (lf 64329148555315) (lf 138552827412566) (lf 11584834534455804051482)) (node (lf 15638012103) (lf 3277083) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 2885804043) (lf 5436448781) (lf 3277107) (lf 2885804043)) (node (lf 2214830097) (lf 118211594469526) (lf 3375473) (lf 2214830097)) (node (lf 63225610018867) (lf 1908841) (lf 1490998) (lf 63225610018867)) (node (lf 16912982172) (lf 139104933028083) (lf 16912982172) (lf 16912982172))) (node (node (lf 7674566190327676371080) (lf 5436465229) (lf 3547567) (lf 7674566190327676371080)) (node (lf 3288670247) (lf 136903762026649) (lf 3375485) (lf 3288670247)) (node (lf 31339772796951) (lf 1630362445917470762) (lf 117659958689846) (lf 31339772796951)) (node (lf 630857) (lf 1711436585663037500) (lf 630857) (lf 630857))) (node (node (lf 14429659287) (lf 63228026216531) (lf 3424599) (lf 14429659287)) (node (lf 4094009387) (lf 6241869853) (lf 113259361976336) (lf 4094009387)) (node (lf 3825541145) (lf 132507057873101) (lf 119860592590926) (lf 3825541145)) (node (lf 127008023060679) (lf 3285391) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 14698373275) (lf 7852499029) (lf 3539297) (lf 14698373275)) (node (lf 11812593806) (lf 1585318752055656480) (lf 126454038577176) (lf 11812593806)) (node (lf 12617998490) (lf 1666395641519816754) (lf 136354072559706) (lf 12617998490)) (node (lf 50033081294923) (lf 3195173) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 13691486349) (lf 13758980237) (lf 3326265) (lf 13691486349)) (node (lf 270361) (lf 8120901719) (lf 3391859) (lf 270361)) (node (lf 63225610002451) (lf 66527500755017) (lf 1785946) (lf 63225610002451)) (node (lf 4228341815) (lf 66528305946681) (lf 4228341815) (lf 4228341815))) (node (node (lf 5570256915) (lf 7583965263) (lf 3293509) (lf 5570256915)) (node (lf 7046897705) (lf 12765570287955625000986) (lf 3383707) (lf 7046897705)) (node (lf 11437260579116744491030) (lf 1933547) (lf 131953610063926) (lf 11437260579116744491030)) (node (lf 1745101) (lf 1139544861982818492) (lf 1745101) (lf 1745101))) (node (node (lf 1253401) (lf 120410953392339) (lf 3391835) (lf 1253401)) (node (lf 7315267629) (lf 8389369885) (lf 128652524994576) (lf 7315267629)) (node (lf 136901614297241) (lf 62129722499121) (lf 133054732320846) (lf 136901614297241)) (node (lf 126458200129735) (lf 3449251) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 10805797015) (lf 16443449557) (lf 3424615) (lf 10805797015)) (node (lf 3288719405) (lf 194620672491619) (lf 138548666662936) (lf 3288719405)) (node (lf 4094124085) (lf 1999091) (lf 136354877866086) (lf 4094124085)) (node (lf 12175256455500821782538) (lf 3326245) (lf 12175256455500821782538) (lf 12175256455500821782538))))) (node (node (node (node (lf 4764852231) (lf 119860593524939) (lf 3359023) (lf 4764852231)) (node (lf 10738679958) (lf 12617996333166656897094) (lf 3359083) (lf 10738679958)) (node (lf 7583703085) (lf 1612345848116297798) (lf 119857237147676) (lf 7583703085)) (node (lf 68723570860077) (lf 66528306159669) (lf 133057014022256) (lf 68723570860077))) (node (node (lf 43433863536647) (lf 12322848423588720590862) (lf 3277117) (lf 43433863536647)) (node (lf 160532187676712) (lf 8120901705) (lf 3252619) (lf 160532187676712)) (node (lf 7852171315) (lf 13282196222757367775272) (lf 2031736) (lf 7852171315)) (node (lf 4094042145) (lf 1693419987324829752) (lf 4094042145) (lf 4094042145))) (node (node (lf 30238247673875) (lf 5436416017) (lf 3359055) (lf 30238247673875)) (node (lf 58827831894059) (lf 120960977617050) (lf 3539327) (lf 58827831894059)) (node (lf 3825655861) (lf 68726792478765) (lf 119859250413626) (lf 3825655861)) (node (lf 56630687948871) (lf 2040049) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 50031738724379) (lf 133055269994707) (lf 3318163) (lf 50031738724379)) (node (lf 25841409253391) (lf 778319) (lf 85772107743256) (lf 25841409253391)) (node (lf 33539064422427) (lf 1657386792259289136) (lf 128657222615126) (lf 33539064422427)) (node (lf 7047159881) (lf 3162383) (lf 7047159881) (lf 7047159881)))) (node (node (node (lf 110511187435657) (lf 7315497035) (lf 3522863) (lf 110511187435657)) (node (lf 1318945) (lf 118761685926038) (lf 3244397) (lf 1318945)) (node (lf 91882494582086001678942224) (lf 15571148998) (lf 136349911810076) (lf 91882494582086001678942224)) (node (lf 8389107741) (lf 13724918087124272185396) (lf 8389107741) (lf 8389107741))) (node (node (lf 113811198713999) (lf 114363102445710) (lf 3473729) (lf 113811198713999)) (node (lf 56628540203047) (lf 119311441764505) (lf 3473785) (lf 56628540203047)) (node (lf 7852236853) (lf 59930564976683) (lf 136351119769646) (lf 7852236853)) (node (lf 1441185969645944864) (lf 2072701) (lf 1441185969645944864) (lf 1441185969645944864))) (node (node (lf 47832446984211) (lf 132505178595473) (lf 3162451) (lf 47832446984211)) (node (lf 10994736874783114616842) (lf 6241869909) (lf 95667175669776) (lf 10994736874783114616842)) (node (lf 66524279136281) (lf 13429788191944845393964) (lf 136351925076026) (lf 66524279136281)) (node (lf 12027736546106405347334) (lf 3195139) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 10404368996933625331722) (lf 6241853525) (lf 3473761) (lf 10404368996933625331722)) (node (lf 11142112669538808283150) (lf 6241787937) (lf 113259898847256) (lf 11142112669538808283150)) (node (lf 11584834534455803985946) (lf 64329148424243) (lf 126458467762266) (lf 11584834534455803985946)) (node (lf 13490512009) (lf 3490077) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 5033287691) (lf 7315628109) (lf 3359031) (lf 5033287691)) (node (lf 270365) (lf 1777753) (lf 3457393) (lf 270365)) (node (lf 63225475784723) (lf 66528037642343) (lf 1523770) (lf 63225475784723)) (node (lf 516155) (lf 136905641320661) (lf 516155) (lf 516155))) (node (node (lf 1812127763) (lf 62127843434573) (lf 3178821) (lf 1812127763)) (node (lf 3825541159) (lf 1794139) (lf 3391869) (lf 3825541159)) (node (lf 11437260579666835947558) (lf 1630362445917274154) (lf 119858981978166) (lf 11437260579666835947558)) (node (lf 178126521466952) (lf 1711436585662906428) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 118209782161559) (lf 63227757748243) (lf 3490135) (lf 118209782161559)) (node (lf 7315234859) (lf 68725718605853) (lf 117657408552976) (lf 7315234859)) (node (lf 8120639529) (lf 138554573168844) (lf 126457662455886) (lf 8120639529)) (node (lf 127008023109831) (lf 3293443) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1286173) (lf 14564368595) (lf 3162467) (lf 1286173)) (node (lf 11812593806) (lf 1585318752055590944) (lf 128653061865496) (lf 11812593806)) (node (lf 12617998490) (lf 1666395641519685682) (lf 138553095848026) (lf 12617998490)) (node (lf 58829979639883) (lf 3227941) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1171471) (lf 1695823) (lf 3359035) (lf 1171471)) (node (lf 270353) (lf 5973401625) (lf 3424627) (lf 270353)) (node (lf 11289668611578937106450) (lf 66527500754985) (lf 1884262) (lf 11289668611578937106450)) (node (lf 4228341807) (lf 66527500640313) (lf 4228341807) (lf 4228341807))) (node (node (lf 5570453523) (lf 5436465169) (lf 3342661) (lf 5570453523)) (node (lf 32438747504683) (lf 12765570287955624935450) (lf 3408255) (lf 32438747504683)) (node (lf 1507511) (lf 1925322) (lf 136351656640566) (lf 1507511)) (node (lf 14228750536) (lf 778303) (lf 14228750536) (lf 14228750536))) (node (node (lf 7969822190145161576584) (lf 133605092925651) (lf 3440987) (lf 7969822190145161576584)) (node (lf 7315365933) (lf 121510733455517) (lf 131951059927056) (lf 7315365933)) (node (lf 16644513974) (lf 62129454063665) (lf 136353267253326) (lf 16644513974)) (node (lf 5973286983) (lf 3482023) (lf 5973286983) (lf 5973286983))) (node (node (lf 10805797007) (lf 9003002018649834406036) (lf 3457383) (lf 10805797007)) (node (lf 3288719401) (lf 194621209362531) (lf 1277980) (lf 3288719401)) (node (lf 4094124077) (lf 16376553682) (lf 138553901154406) (lf 4094124077)) (node (lf 12175328519691929477130) (lf 3162407) (lf 12175328519691929477130) (lf 12175328519691929477130))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133e0868103099d 0x8f42c7c2e70445 0x8c40f4822c8b23 0x11ee25e847a83d3) (w 0x10aa2c9c055051d 0xaac27c4595897a 0xf8c21945978b12 0x166625684aa8867)) (q (w 0x101a158c2b1037d 0x12b42364407897a 0x12ae17c84ab0b37 0xf022cec3170741) (w 0xf861f084c5898a 0x167e1f284bb0781 0x12f423445a18952 0x11a425e84ba8b47))) (q (q (w 0x169e17c85a58782 0x107a23dc47b0951 0x119c1fd441f897a 0x6dc2d4c0a7087a) (w 0x16b62d083a48b57 0xc3423fc3df08fd 0x16c62d0859c8b5f 0x5022d9c0530281)) (q (w 0x12f424a4141828a 0xf041b385b58976 0x66c07645b7862e 0x92c12681be8b73) (w 0x8c40f481dc8497 0x10ec253848e83d3 0x3a2126c1b7069e 0x40c0d8434f815e)))) (q (q (q (w 0xf041f184c68b77 0x16fe0c0850c8b7b 0x14aa2e0c0c701d5 0xd9a295c19b032e) (w 0x12540d882f9073e 0x104a1cfc42b08d2 0x16404644138962 0x17160a681368b87)) (q (w 0x6ba2e3c1830355 0x11cc23845c9832e 0x11222e6c4310b97 0x11cc22544498932) (w 0x1062206c40d0897 0x12f422d43dd87ba 0x10822e7c4690833 0x13041e045d18972))) (q (q (w 0x16f62de841a8983 0x102a158c2af0561 0x10bc07685d387be 0x175e172851a8bab) (w 0x12f420b45d980aa 0x176e09d842b082f 0x130a2eec4ad08a9 0x102e1e0840b0932)) (q (w 0xf8c20745df81da 0x14d414e853e881f 0x178625c84b68a6b 0x10522f1c03101e9) (w 0x4861fc812107aa 0xf5605383db07f9 0x4ae0db812b0b51 0x2321edc2e30a39))))) (q (q (q (q (w 0x1d428e43fd80ea 0x16a60cc8514882b 0x111a1cac39506f9 0x12e422e4447897a) (w 0x60c0c0851088bb 0x6bc2ca84ba8bcb 0x63c2c245958782 0xf7c24b45e78a16)) (q (w 0x121e25e848687bf 0x125e0c480c702dd 0x6c225ec1010361 0x17561df81010baa) (w 0x17a60f982510595 0x21a24fc4ad093d 0x17b602a85eb8142 0xb1c16582190411))) (q (q (w 0x14dc057856e8433 0x175605785d48597 0xf2a2f7c4a9074d 0x29c00083f30962) (w 0x30606080c90be3 0x3262a1802d09a5 0x224ec4b90939 0x13ea1e5c3cd0796)) (q (w 0x14ba1e6c14b029a 0x3ba297c54f018e 0xf8c21245f3815e 0x1096057830c87c7) (w 0x6c220fc41f0969 0xc5c2f745f5829a 0xd4e1a9833c8bdf 0x122a2f9c3bf0be5)))) (q (q (q (w 0x46c0b645f78932 0x122625c84888bf3 0x5aa2fdc2e70a31 0x12c422745fd87c6) (w 0xc42894437886e 0x14b408084de889f 0x17fe07081030a5b 0xee2267c4cf0a59)) (q (w 0x7ac0ed452d8686 0xd92300c295051e 0x12b423e46038686 0x12b60f5828e88fb) (w 0xf961f284b50771 0x181608981190be1 0x126a303c24905f1 0x12b414a449b88e6))) (q (q (w 0x48609080a6895b 0xbd2304c3850b59 0x117425f460b8b4a 0x183e1e082bb0c1b) (w 0x5d2308c2e305a6 0xf9422d461380ea 0xd0c19943e58576 0x122c24c846088b7)) (q (w 0xe9a245c3390576 0x126618b82ab0956 0xbd2255c4bf0781 0x118a25fc2bd0b9e) (w 0xb411743e187c2 0x185e052808a8c2b 0x126c2384619805a 0xc64122836088e3)))))) (q (q (q (q (q (w 0x28c03880888937 0x1cc044461b805a 0x186230fc0a30c3b 0x16f409c461980aa) (w 0x130e26183c08b7b 0xbd2310c1990271 0xbe222ac4550b36 0xb74305459b8472)) (q (w 0x12e625c84aa8c47 0xb4c30544b7896e 0x10fe21f81b68c4b 0xbca313c08f010d) (w 0x115a25dc4bb0b46 0xf8c263445788e6 0x106a0b8c3c102e2 0x53c2de441b886a))) (q (q (w 0x23c04545a3809a 0x18ae11e83648c53 0xc1a2dac5b50781 0x10ec0db462d862e) (w 0x108625c84208877 0x5742d944b982de 0x10f621e81b682bb 0xf022d9c0dd0499)) (q (w 0x10dc0db44bb8976 0x80e101833a886f 0x9fa19dc47308c5 0x10840b640438086) (w 0x10862d282f684ff 0x118e1e0860d0579 0x16422d2c1c70445 0x107c1db4591838e)))) (q (q (q (w 0x18360308086883f 0x171a317c14b0361 0x6642e245c7832e 0x189617186248b8b) (w 0x225fc2e3097d 0xf6400043d787ae 0xf3e1e7800087b3 0x21e8c3d10001)) (q (w 0xfcc053400187a6 0xfce1fa80a687a7 0x29a1fac3f7014d 0xfec05343f787f2) (w 0x6de21c81b6814f 0xfba1e0c4c70781 0x10d41f843ef88e6 0xfe6258847687e3))) (q (q (w 0xffa1f3c4b107cd 0x12c420043fb8962 0xf3e25983ce87ff 0x6da1f9c4b307e5) (w 0x129c1e841b78966 0xfd625383f487a3 0x2200c4a70875 0x124c1fb40018926)) (q (w 0x10d6233844287ef 0xf5a21cc46708a1 0x119c21e43d788ce 0x1076214841c8877) (w 0x125a1ecc42907b1 0x7dc2d2419f833e 0x10f60c081ac8853 0xc7618e831f0b55))))) (q (q (q (q (w 0xd92221c59f0855 0x9ec1c044518b6a 0x4341b2427b86fa 0x11ce0c683d488cf) (w 0x6c223bc5b506c1 0xf6423c44938886 0x129e06185aa892f 0x89a228c34308a1)) (q (w 0xeda010c0210392 0x7dc1f241c9896e 0x120419244b18686 0x114045448187e6) (w 0xd2c1a485aa8967 0xd2e1a183608693 0x165225bc205067d 0x7dc30744c78306))) (q (q (w 0x12ee11e84ba8b4b 0x6b2248c3d50921 0x123c1a645b5813a 0x183e02a8292869b) (w 0xe42221c4430b91 0x18c61d083a7025a 0x18ce108820d0445 0x88c00b800307b1)) (q (w 0xec12d43d9844e 0x80a12dc2870516 0x5c0ff420386aa 0x16ca0ffc2270446) (w 0xc5c1b08367042e 0x85c106833286ab 0xcce1ea8484841b 0x7b618981ed0621)))) (q (q (q (w 0x33a104c2090591 0x222067c3f50806 0x60c0d64361803e 0x16ce0c185c88807) (w 0x18d6260849f06e5 0xa4231bc315061d 0x8f41a5429184a2 0xb405180888697)) (q (w 0x43c1f984108c73 0x10461af81b0821f 0xa24143800b039d 0x73e0eb83128017) (w 0x6dc00684410399 0x42c1ea400d8612 0x2ac18441cd820e 0x128c1c740ab863e))) (q (q (w 0x4bc138863b8876 0xe9a1d9c3b90766 0x10ec25145a18b42 0x18f614e82f88947) (w 0xd5231fc0cb0671 0x10441d34641854e 0x172c2cc842b05f2 0x104626284c10b3e)) (q (w 0xd9a321c2630701 0x11c6124860708e2 0x183a303c2550511 0x167c2f7460f8562) (w 0x1916016808a8bdf 0x342323c0670579 0x4aa324c3d307fe 0x2e406d821504e6))))))) (q (q (q (q (q (q (w 0x110a03dc07b00f2 0xf0c29a40db8302 0x8560ac853e8257 0xf4a118c2c30461) (w 0x6b2139c0fd01fe 0x29a161c17d02a2 0xdea221c0fd01fe 0xaea13ec27d04ee)) (q (w 0x81a1bdc2f50b9e 0x14d619f833d0436 0xc2a251c4a30c61 0x67a23dc3a708f6) (w 0x74c0df419f80ce 0xeb61c183ac83a7 0xed2318c5db0361 0x176c0d6464b868e))) (q (q (w 0xefc0c0814b0bb7 0x3c607d80f08c9b 0x50a327c0d50be1 0x16428d465180b2) (w 0x176a32ac2e50ca7 0x3e22edc3bf079a 0x195e2fd80318062 0xc02318c14b0c61)) (q (w 0x190c2924497892e 0x147a32dc5d70cb3 0x13342ea865d839e 0xb400f844f0bae) (w 0x27432fc14b0bab 0x19562fd86550a2a 0x176632a85d909d1 0xa4c02f81d10021)))) (q (q (q (w 0x5140a685270566 0xb4266809f0baa 0x17642fd85150bae 0x462ec84e90286) (w 0x26c0a1865f0a29 0xb42ec8011099a 0x74604580118bf6 0x13fc28b80930c99)) (q (w 0x2bc044861d00ea 0x145418980938a3e 0x17540eb80928bab 0x145402a84e9008a) (w 0x175c2fd851300b2 0x441ed865703a2 0x24e25b85208023 0x108c23f830d05f6))) (q (q (w 0x46c1df818102da 0x8c414a41d1815e 0x75c0e8851e8463 0x190c29282310382) (w 0x13fc28b81430a2a 0x18403a80730a26 0x75e08180e883a3 0x4403e81d107b5)) (q (w 0xffc1e9407d8cae 0x2bc081863083a3 0x1f42e185148463 0xdde24e8376852b) (w 0x13a21ffc40f01d1 0x11402a85130462 0x440478657077e 0x46c09b4231852a))))) (q (q (q (q (w 0x1f4118808c852b 0x40c31742318cba 0x176c0578512877f 0xf1c28b85290306) (w 0x147c2918179078a 0x2340228055039e 0x1f411885c30a2a 0x17ec32b8011011e)) (q (w 0xce42f4837880fb 0x17cc2048489093a 0xa4a118c0c705f6 0x46c118440983aa) (w 0x147c28b865b0126 0x113c28a81cf02f2 0x20403f801f0286 0xf6c03e85fb0022))) (q (q (w 0x4040c181ae8023 0x1cc17082c880fb 0x20603a817880ff 0x4617280110a35) (w 0x674089818502d5 0x18c02080788127 0x1e617d83748083 0x61619e821b067d)) (q (w 0x3ba0cec1c7044d 0x40c1b1421b8816 0x6141ab833c8463 0xb862fe83c08593) (w 0xf5c20243578306 0x12fa066c0cd07b7 0x9ec1cc4405853a 0x7b40ec439986fa)))) (q (q (q (w 0x101612a840483b3 0x102e11f82490ab5 0x108e16982d50a21 0x139a227c1970a2d) (w 0x13ca2e1c50f0556 0x12622eac5750556 0x88a04dc09b0492 0xac266422383ee)) (q (w 0x175e32885a88933 0x15da2ecc19b0a25 0x108e211850705ba 0x181a283c31d0afd) (w 0x8f417b445588aa 0x17a618b83628bb7 0x7dc15f45f38206 0x11de1a184768bf7))) (q (q (w 0x7ae0f881eb061d 0xb220f8c40d01d9 0x104c1e9430f878e 0x816102822c881b) (w 0x104e04e814b0925 0x16be17d85af0985 0x17f627482a10a4d 0x17f42b582ab09e1)) (q (w 0x13bc14f855289e3 0x14f411e85328ad7 0x10a617584288bfb 0x1f2161c1970585) (w 0x6641df407d8336 0x131e0cb84c6877f 0xd5a303c1990c61 0x6642094357832e)))))) (q (q (q (q (q (w 0x176e17385da8827 0x169225dc2e70975 0xb3416345a585d6 0x18c606f85aa8c5f) (w 0x1392321c2fb0611 0x1412326c561047e 0x101232ac4cb047e 0x76c149440585a6)) (q (w 0xc440f6832a8caf 0x15fc18b858c83db 0x196e02980868657 0x160a199c333064d) (w 0xc4a32ec579062e 0x101429441d983b2 0xe142c344058a4a 0xfdc213465f8b16))) (q (q (w 0x198618b83a2884f 0x582088c11101e9 0x73421f405d80ba 0x1996128862e8cc7) (w 0x1472333c11b0271 0x1332334c4ff05aa 0xa5204ac4ff012a 0xffc1e04295832e)) (q (w 0x14fc057857c87ff 0x19b60cb84c28cd7 0x3b407480150c9d 0x9fe0cb827e8c9f) (w 0x16641d1838306f9 0xe641d5837c8cdf 0x19c608181ae8757 0x15e208cc1190279)))) (q (q (q (w 0x89c11281c703ee 0x124e0a684928ce7 0x167a088c02b0221 0x14c0a146758022) (w 0x19e607d80f28cef 0x10ea33dc0dd0769 0x5642da467d85b2 0x11ce0c584728cff)) (q (w 0x5d2340c6750855 0xac07a417580e2 0x1a0e0e684a481eb 0x10fa342c01501a1) (w 0xe3a343c2db05b2 0x3b2096c12d0d06 0x166a341c0e90d0a 0xb6c33e459b854e))) (q (q (w 0x1a1605e83328cfb 0x6c2344c363048a 0x24059468b8d02 0x2ce206811e8013) (w 0xc4208fc02b0111 0x85c126440d862a 0x1a3616a8420849b 0xbda347c5f70669)) (q (w 0xfd41a6469185a6 0xfd633a84b4869b 0x992349c343076a 0xafa132c38104f6) (w 0x1a4213dc3b9065e 0x90c33146918492 0x191e16a86468d2b 0xf4a1c9c26d0725))))) (q (q (q (q (w 0x65c33a43fb87f6 0xf0600883c08d2f 0x9fa2fcc1970bf1 0x1a040d646998022) (w 0x1a7608d827e8d37 0x131a346c1970d19 0x784194469f8206 0xc22186c309061a)) (q (w 0x31c17043298602 0xe4c1bc42e1832e 0x129417e839386ea 0x1a861e983d507f2) (w 0x189a074c0bf01d1 0x1a9603086a3808a 0x6de0db84590559 0x131a156c0c702d5))) (q (q (w 0xbec1bc44598022 0xe9c1388390898f 0x12441a846a78746 0x1aa60a685008923) (w 0x1aae2c682d30ae9 0x157a356c1010be9 0xbd417b829d047e 0x10ec10983b88d5f)) (q (w 0x144a109c1470886 0x4240d840f781ee 0x64621381908d63 0x1092213c18f0a09) (w 0xa7427146b3838e 0x18f2357c6af05ea 0x18f232ac50f0caa 0x195416e858d0c9a)))) (q (q (q (w 0x8f426f463d8d5e 0x12f2205c40b09aa 0x155225ec59f0856 0xbd417c82d3047e) (w 0x72616981c88cab 0x8561e6821509d5 0x177a357c1030b29 0x8f42d345df815e)) (q (w 0x138c0a684d08d6b 0x6bc0d681010d6f 0x18ae081862a8d73 0x136627282d309b1) (w 0x1aee286818f0b15 0x17362ed85cd0b75 0x67605781f10339 0xafa0f8c1410361))) (q (q (w 0x12ac210845d0416 0x16ec35d42bf85a2 0x11cc343445d835a 0x1afe31285408d7b) (w 0x18ea297c52f0b05 0x40c24946c183ca 0xf441f5806c8d87 0x53414e83a680db)) (q (w 0x15641a1855a87a3 0x1aa6354850e87d7 0x14ce299814d0abd 0x1454362c14d0a4d) (w 0x36e04b80da8d8f 0x15c62c282d30ae1 0x1a6034806b07ad 0x190a035c2970521)))))))) (q (q (q (q (q (q (q (w 0x19842a74291815e 0x160a14bc5490a9a 0x15d2330c54f018e 0x160c2c6850f033e) (w 0x31c2c0419f8a9e 0xaac2af46c98a9a 0xaac2a746cb89de 0x138c15584c88d9b)) (q (w 0xbd417b86cb047e 0x13f4155858c847f 0x1b3636684ec8993 0x141628282dd0ac1) (w 0xbe417a82d30c99 0x8fc16984c88c9b 0x13f414f856c8d9f 0x1936367864c8da3))) (q (q (w 0xbdc365823d0b2d 0xa7c27a459785ea 0x128e13a84a28d97 0x13642bb85d50ca9) (w 0x161211fc23f0c9a 0x128a2bbc551018e 0x16c42548243048a 0xc5c2cf85a70c16)) (q (w 0x160432f80788947 0x92430140798b0e 0x13b414f85448bab 0xc5c0cb85a089db) (w 0x147c29385170a46 0x195602a84e88c9b 0x5b232fc05309d1 0x65c0b7416d832e)))) (q (q (q (w 0x5ae0cb816a82df 0x88a2e0c1970b81 0xb8c323422385d6 0xb9e173859a8c8f) (w 0x1ab22cdc2e30d21 0x6842ef46918336 0x1ab60d086c28bbf 0x19ca0b8c19702e1)) (q (w 0x66424942e985d2 0x12e60cb84b88927 0x18f222ac2e308a9 0x65c33342e585ca) (w 0x16ee0cd85ba8c7b 0xab2175c2eb0bf5 0xb8c0e442ad832e 0xb8e0cd85cc8393))) (q (q (w 0x15ea0cec1a10339 0x82203cc58900f2 0x8641338279037a 0x99e2f485728413) (w 0x151213cc1c70add 0xa742b64545853a 0x15bc13385748adb 0x15be14e852684cf)) (q (w 0x17362c4829d0ad1 0xbaa2fdc5450a9d 0x19c16a85db0b9e 0x199e0ac84e88b9f) (w 0x13a2339c09f0931 0x19cc04546c3813a 0x50a367c08f00a6 0xac30b405780ae))))) (q (q (q (q (w 0xbc42db851e8c2f 0x126407c42f18206 0x13a4333851f0136 0xc5c08684708137) (w 0x14c30b851f099a 0xa7428d409b8136 0x1b3c36144718bae 0x1764238809b0ccf)) (q (w 0xd041de409b8a46 0xe0c166817b0be6 0x16c43058595092a 0x5d2238c1030b3e) (w 0x1c427f41938326 0x55c0a986308d9f 0xe7c2dd85f30486 0x167c357842b092a))) (q (q (w 0x11c415182a70206 0x26c1e4851f0a26 0x27432d84e888e3 0xbc428945f3811e) (w 0x147c0a085ee85e3 0x11c4178809d0cbe 0x17a20a0c5230136 0x7341ea859501be)) (q (w 0x55c0a98275087e 0x167c24a85ef0b62 0x169c3058243048a 0x6b40a2813e85e3) (w 0x15e02b84e888e3 0xaae14e82ab0a36 0x26e04d851f05e2 0x15e02b805d027d)))) (q (q (q (w 0x17604b809d09cd 0x26e04d86670281 0x148a0a0c0570a35 0x5fc18e409b8136) (w 0x56433f82c30b42 0xd20acc59f0856 0x26c293400f801e 0x9ac0918662806b)) (q (w 0x182c15f827f048a 0x19c3468647035a 0x10ac0c082d501b6 0x65c262833b0b3e) (w 0x36e050865a8137 0x195a091c19b0979 0x6ee13481bb04ee 0xe62135c255098d))) (q (q (w 0x6ec3004277878a 0x9fe0ab86b08377 0x108c0ac80db09f9 0x189206dc2d1059e) (w 0x36c3054159832e 0xe6206dc1590afe 0x65c06d415986a6 0x5e428b8035078a)) (q (w 0x147402b851b053a 0x19ec2ca40db8102 0x794343847307aa 0x12d40a981570742) (w 0x182c2d386090952 0x113c29283850b3e 0x50206dc0db0a52 0xd41e280db053a)))))) (q (q (q (q (q (w 0x36e01a83c50732 0x18428e84050a35 0x13fa02bc0db00ae 0x113c03985290c46) (w 0x36c02b82ab00ea 0x14a202bc035078a 0x9dc02b40db878a 0x54e2f98057806a)) (q (w 0x14820abc0970d9d 0x8a40f981f7067e 0x7c0168519038e 0x197c261808b0892) (w 0x147404f809d099a 0x55c29581410a3e 0x50602b8153011e 0x1cc0a9c09709fd))) (q (q (w 0x50602b81410be6 0x15e0a0866700ad 0x179415641418a4e 0x50c02981608453) (w 0x15430b4053827e 0x9de04f84d482c3 0xf82155c1970805 0x27432a42ad8022)) (q (w 0x44057821a857f 0xb0e00884b08437 0xbc62aa823d0ae5 0xe8626285cb0b2d) (w 0x6c21f0c1030355 0x442ca4403842a 0x109e2138560880b 0x13ca258c19b0ce1)))) (q (q (q (w 0x2bc26844bd8296 0x1c42f644c789b6 0x15e008805689ab 0x14f2295c14d0cdd) (w 0x13022cac57b015e 0x4424944c18022 0xe8600883a08927 0xa1a231c01108c5)) (q (w 0x4417c42878022 0xbd600882f485f3 0xaea15ec0110579 0x4417b42bb8022) (w 0xbce00882f285ef 0xa32145c0110515 0x44144428d8022 0xb0600882c08513))) (q (q (w 0x8921cfc011073d 0x4411342258022 0xf9600883e4844f 0x18222cbc0110c15) (w 0x442de459f8022 0x168e00885a28b63 0x12aa2d6c0110b59 0x4426244ab8022)) (q (w 0x130e00884c2898b 0xf620ffc01103fd 0x440b843d98022 0x96e008825a82e3) (w 0x18ca010c0110041 0x4424545bd8022 0x2e008800a8917 0xd5a2d3c0110b4d))))) (q (q (q (q (w 0x4423b43578022 0x16be00885ae88ef 0x104a2f4c0110c69 0x4421044138022) (w 0x17b6008866c8843 0xb8213dc01104f5 0x4422842e18022 0x17ce008869e88a3)) (q (w 0x177a1ffc01107fd 0x440ce45df8022 0x12e600884b8833b 0x1aba300c0110d59) (w 0x4434e46098022 0x128e00884a28c17 0x19322f7c0110bdd 0x4411f46318022))) (q (q (w 0x168600885a0847f 0x48a311c0110c45 0x4401a41238022 0x18ce00886b4806b) (w 0x16da208c0110821 0x4404d45b78022 0xdee008837a8137 0x159a008c0110281)) (q (w 0xcca0a0c1f705d2 0xba61b3836501be 0xa9615282a9087d 0x125417b821706c9) (w 0xbda154c24308d2 0x21a2b3c23505a2 0x7c231ac0710146 0x5f40d541f18866)))) (q (q (q (w 0x3141eb80a7028e 0x3ac05480ad017e 0x664219840f01da 0x191e33a846881db) (w 0x6aa326c29d05e6 0x66c30441ab8d02 0x195e06381708c13 0x26a32dc18f0961)) (q (w 0x49c059409b812e 0x2ce0cb837906e6 0xb021b9c25508c5 0x5cc2a6466384aa) (w 0x19b608d854c8ccf 0xa3215ec2550579 0x264091466f84aa 0xd9c33a84948133))) (q (q (w 0x19ee22b828c8ce3 0x89233fc1030d15 0xddc25541418282 0x1a0622484c286ef) (w 0x130a346c2d305e9 0x8040e9469d8bee 0x74e125822d045e 0x482100c24905ed)) (q (w 0x494090422d8072 0x1a7e11e82f88497 0x12022eac10d0ba9 0x4cc18644818176) (w 0x1ab60a6869a861b 0x10121dcc3f50771 0x82c0fe46af811e 0xa6414d843e8417))))))) (q (q (q (q (q (q (w 0x10a634084288d63 0x8de11d8237087d 0x169a11dc2dd0841 0x43420246b5832e) (w 0xee60c183b88da7 0x153a34ec69d0671 0x46c0b846d5829a 0xed413a838e8daf)) (q (w 0x19d425a81830772 0x155c1358552876b 0x154e2aa855d0ab2 0x17742cb86650511) (w 0x40c301455d8982 0x19be0e3866e8ccb 0x131200ec21d0039 0x40c2c5421d8336))) (q (q (w 0x132e0c784ca8db3 0x176236dc04d0515 0xeaa36ec5190062 0x5cc09f837d0776) (w 0xeae14e859c827f 0x1b221ddc29d05e9 0x6841a7459d8206 0x10f60cb843c869f)) (q (w 0xee20ebc19b03ad 0x66c35c43b9832e 0x11760cd845c8d73 0x84a0f8c19b03e1) (w 0xe6c02b42138346 0x6860d0821a80af 0x192a10dc0730bd5 0x9e42b14187830e)))) (q (q (q (w 0x13ca0a0c141044e 0xbdc14f86d105a6 0x1a6a13cc28105f2 0x1b5429844f38296) (w 0x14f40a685888ac7 0x157c31985888bd7 0x1b560a682aa8c97 0x13ba36fc2d30ac1)) (q (w 0x63c2a846e18826 0x1552281c5e50a06 0x71c14345e58dbe 0x1b8e00f81a08dbf) (w 0x1532372c04d09e9 0x28430e46e7847a 0x1bae26784048dd3 0xbd417c82390d0d))) (q (q (w 0x6406980ce85eb 0x1ea376c16d02d6 0x17d42c1407b83c6 0x7dc11245f58a76) (w 0x1bc606384b88ddf 0x1bce0d684b10bd5 0x15ea37ac24108cd 0x161c2b9858104d6)) (q (w 0x40c1b2426b8ad2 0x3600683068ad3 0x332172c3af05c9 0x19403180d301ca) (w 0xbac19b8603000e 0x106424383df0446 0x176c234846f088e 0x87c26f840b0686))))) (q (q (q (q (w 0x1bba031c1f705ba 0x173c2348063088e 0x87c26f840b0bb6 0xf1c172406385ba) (w 0x1382032c5d709ae 0x94412a838306fe 0x10642f082bb076e 0x18a066c46908d6)) (q (w 0x1dc10f809500ca 0x63c2eb84d7019a 0xf4a031c1f705ae 0x51c0a4827301d2) (w 0x31401281a080cb 0x34e0278118819b 0x2de05e80b70611 0x39612f82af051d))) (q (q (w 0x3a627d83cd0b69 0xffc21581330b8d 0x60c063867505c2 0x152c17d85488233) (w 0xb9614e85a6855f 0x5ba183c0c7069d 0x7ac0df4309883e 0xb4c32641eb84fa)) (q (w 0x15fc0c7850884fb 0xf36267868a86ff 0xee220cc3570b15 0x107e22c842106ba) (w 0x17ba235c09d0cbd 0x17cc291446f853a 0x175c0ec44878a52 0x1b2267c6dd043e)))) (q (q (q (w 0x12fc024804b03f2 0xa7c12a845506f6 0x994169809d0a4a 0x65c15b865f0ca6) (w 0x16a42eb81430dba 0x4240d9404980ee 0x18c02080b3016e 0x10cc1f8847f093e)) (q (w 0x1194230845f0222 0xaec1f2852301ae 0xb5c0cc82c30916 0x7dc17d8091031e) (w 0x148429282550dba 0x194c32f853504ca 0x1b7410f82b70a3e 0x12427f85d7099e))) (q (q (w 0x1062ec85a90286 0xdb4024c4a50769 0x24c19a8357039a 0xf8c2f685f70686) (w 0x65c0c186930782 0x65c0e680488097 0xdb436083628093 0x24c19a83570096)) (q (w 0xf8c2f685f707be 0x60c34982750782 0xd0c1dc8211032e 0x18c0f284a680c7) (w 0x11441b181490422 0x10cc2f683df0b8e 0x60c34982750782 0x18e1a183b9032e)))))) (q (q (q (q (q (w 0xa1c2af81cf0a35 0x112c198836b0b1e 0xc145406d88ae 0x7f412c83d7044e) (w 0xde422d82b9007a 0x79c18c857d00da 0x115c225843f03c2 0x12742f685f7098a)) (q (w 0x60c34982750956 0x32c1a183b9032e 0x1b622984450a9e 0x6d410682fb0665) (w 0x17b42fb835f00da 0xd0c02481cd0772 0x42c08380a70a9e 0x8dc2f1855e80db))) (q (q (w 0x46c2fc806d08ee 0x12c0e680490a26 0xf8c03180fb0206 0x60c34982750782) (w 0x160c1a183b9032e 0x1a9434c404b8a9e 0x51c08982ab0272 0xf0420d84330096)) (q (w 0x12e2a78183032e 0x3ec08f81970d5d 0x59c03084e301ea 0x1012031c52f0a9e) (w 0x18c33c8197013e 0x18e2a781670a5e 0x169c1678239087d 0x172c2b382a50b2e)))) (q (q (q (w 0x554345406d898a 0xfbc03d407781fe 0x1314311823b0d36 0x53c09d407b85ba) (w 0x2de15086da8167 0x89a065c2b90b1d 0x11cc35640f58506 0x59e340822282ab)) (q (w 0x100408b825306f1 0x1244246848f0796 0x37405d835b06a2 0xffc0f08017000e) (w 0xf04207864301de 0x12ac24e84c308fe 0x2ee17d869d041e 0xffa08bc2ad05d5))) (q (q (w 0xbca0cbc4b9034e 0x3fc1a640cb8196 0x38c0b541b381fa 0x14f20dac11b052a) (w 0x14920fcc4f9009a 0x18140b541fd8702 0x9441b881fc8447 0x8ee24f86a0846f)) (q (w 0x1602129c04d09d1 0x51c37642558cba 0x149205cc0b90236 0xdf4292425984c6) (w 0x9a61b4826884c7 0x149212fc25f0a49 0xe5c292426184c2 0xade1cc8524850f))))) (q (q (q (q (w 0x149215cc3950a49 0xda403c426584ca 0x5660ac852480f3 0x14920ddc3690375) (w 0xda410442bb8a56 0x4fe09f85248413 0x9aa161c3690aa5 0x7ac292426b86d2)) (q (w 0x396072852483d7 0x29c19380d7069d 0x85c0f3843b0906 0xf7c2e9856906ce) (w 0x16fc2a640d78206 0x10416b8116842f 0x94415682c08083 0x18432881fd0b52))) (q (q (w 0x148420a851903ee 0x45e03a80310a6a 0x16a40a580910d35 0x6ec02c86550a2a) (w 0x45c03a80310d9e 0xf0c0f6409182f6 0x1c40ca83c50122 0x96410c409182e6)) (q (w 0x2460488178822f 0xb5c0c4827b02dd 0xbec347416f80ce 0xa742ba41898986) (w 0x152c2d78548832b 0x96634483648433 0x152c2a482910a61 0xa46122869484f7)))) (q (q (q (w 0x195a156c4a10725 0xb4c21042c18236 0x18e031816a85af 0x15f2179c0970a1d) (w 0x16c2193c54f060e 0xcc608d81998332 0x1284242830d0725 0x51c0a483f707aa)) (q (w 0x143c0338574861b 0x4e4004813680cf 0x4e604b85088013 0x1332199c157010d) (w 0x5fc350434d813e 0xd7e1e281ec86a3 0x13121b4c14d0359 0xfd4296436b8cf6))) (q (q (w 0xdc61a1818886db 0x10421bdc2cd0779 0x10821bec14d053a 0x92423342918522) (w 0xe4e33f854c8703 0xbda1cac56d0b19 0xb54100439789b2 0x14f426885370a02)) (q (w 0xe9c1c283948733 0x13405943b58746 0x101413a812c8167 0x4b6349836d0d36) (w 0x60c15580b90b65 0xf9606a8648877b 0xe9c1d283870901 0xb540d38290874f))))))))) (q (q (q (q (q (q (q (q (w 0xa46083810b0322 0x1dc07e812507a9 0x104c03685b10d36 0x1022036c09d0296) (w 0xa3a16ac1bf03d6 0x6140f582d504be 0x19d421586f2830b 0x14cc33f419b8336)) (q (w 0x8f42db41eb8ab6 0x97e081853f0a72 0x8f42ed826f01ad 0x97c30081490c96) (w 0x172c261867f0252 0x35e0f5819b098a 0x97e01380250795 0x97c07781650ccd))) (q (q (w 0x124c01c812504e6 0x16242f5813b026e 0x7ac06b853d0b2a 0x130c2e984c107ba) (w 0x3e206bc19b02f6 0x5e42ec81430106 0x98a041c5a9089e 0x20c32341258706)) (q (w 0x7ae36585648287 0x131212fc29d05f1 0x20c1e042d58106 0xfbe04186748783) (w 0x169a17cc29f05f1 0x20c30843f18106 0x20c10b869a87eb 0xc962428324842f)))) (q (q (q (w 0x13ca1ffc0830955 0x50c17b44018106 0x102604185968287 0x47a1b9c08306e5) (w 0x2bc059411f8146 0x20c2d640b38106 0x3ae04180ea8843 0x6c2077c08301dd)) (q (w 0x20c0d741b18106 0x4ee041813a835f 0xe7a0d6c0830359 0x20c09b439f8106) (w 0x4f6041813c826f 0x189221dc0830b3d 0x20c2d1444f8106 0x115604184ba88a7))) (q (q (w 0x130a22fc0830981 0x20c2d244618106 0x119e04185ae88cb 0x1a0a23bc0830bd1) (w 0x20c32744838106 0x11460418450890b 0x722202c0830809 0x20c25141c98106)) (q (w 0x123604185ee8917 0x188a247c0830b41 0x20c31944918106 0x104604184108947) (w 0x118a201c0830805 0x20c23844638106 0x129e041868a88e3 0x1a7213fc08304fd))))) (q (q (q (q (w 0x20c21444ab8106 0x12ee041855c8853 0x192a1bbc08306ed 0x20c1d044bf8106) (w 0x130604186ea8743 0x1a6a261c0830da5 0x20c06944c58106 0x133604185f481a7)) (q (w 0x1da032c08300c9 0x20c33f40778106 0xf3604183cc899f 0x9f220fc083083d) (w 0x20c074427d8106 0x135e041867081d3 0x1ea08cc0830231 0x20c0cb407b8106))) (q (q (w 0x2ee04180ba832f 0xb920b3c08302cd 0x20c1f042e58106 0x556041815487c3) (w 0xda21bec08306f9 0x20c23743698106 0xdc6041837088df 0xb5a1b5c08306d5)) (q (w 0x20c1b642d78106 0x626041818886db 0x6aa10cc0830431 0x20c00441ab8106) (w 0xe4e04183928013 0x1afa096c0830259 0x20c14844e18106 0x1b6041806c8523)))) (q (q (q (w 0x4ea041c08301ad 0x165406bc3c10836 0x144a279c53d0a26 0x24428944fb81e2) (w 0x152c36a85828a4b 0x3aa295c5850a76 0x1ac2080c1010046 0x13c14183d90b7a)) (q (w 0x2f40be82e88507 0x135c2538405092a 0xdbc31040bd87de 0xb52174c14d074a) (w 0x13921b7c28908ae 0x7ec31f42018402 0x5ac00c816c83f7 0x11fc24f830c8a5b))) (q (q (w 0x117c25382fb02fe 0x124c22c840508c2 0x6940b5430d8b02 0xf041ee83e30c7a) (w 0x62223fc11b08be 0x1ec20240bb8176 0x19b429e407b831e 0x79e0f386848313)) (q (w 0x6bc0d8869f0252 0xdd2297c42b08d2 0x12041d14305860a 0xd9406f852e8a67) (w 0x3142f8453586ce 0x3143024553817e 0xf8c0b684b9017e 0xbb421040c58782)))))) (q (q (q (q (q (w 0xbb60ea81be82db 0x7f22aec67d014d 0x136a0fec46304a2 0x3e42894463813e) (w 0x13a432a821a81f3 0x182a0a9c153013a 0xb04072421b8a06 0x19cc29084e90a26)) (q (w 0x22c0308517013a 0x194428a808f010e 0x6f4103833e813b 0x2760a982bf013a) (w 0x27401682bf0115 0xb4314409d811e 0x5b40fe40e5857e 0x14820b6c5270d8e))) (q (q (w 0x60c1848185018e 0xa4c29481db05a6 0x144c0b682b30572 0x6e432881250c2e) (w 0xd4c0f641258a3a 0x60c29082b30a52 0x6ec30582c10b26 0x14540a9812504d2)) (q (w 0x144c07285170ca2 0x1b0c047860d0c2e 0x6fa092c09d057e 0x83c0d9416d895a) (w 0xfd42e3846507c2 0x14a416981830772 0x106c09b83c30226 0x2bc1f783c10856)))) (q (q (q (w 0x17c28f814502be 0xac40ea81ef04a2 0x144c307816d037e 0x147428c86c30c2e) (w 0x194428a8153011e 0x27415f851701ca 0x144a02fc34d024a 0x12c2c6409d8222)) (q (w 0x182c0d283308097 0x17402a833281cb 0x1b0a088c05f011e 0x17e02f811109aa) (w 0x144c088c06d0a39 0x135427480450122 0x186c28c86510a2a 0x35a048c6350102))) (q (q (w 0x11432a80af0296 0x73c289808b0a3e 0x35e28a8031005a 0x187402281110ca9) (w 0xf1c29341118116 0xd4c092c5290daa 0x40c06385230a42 0xfbc2ef81a10856)) (q (w 0x4420a9c51f00be 0x146428b8153003e 0x35c088851882a7 0x44605186510a2a) (w 0x128c05e81df044d 0x112c3008103047a 0x17c09240bd85aa 0x10ac05e8523078a))))) (q (q (q (q (w 0xc0c088801f07de 0x145402f851302a6 0x28c06b85190a2e 0x3c420940bd8ca2) (w 0x2f40b0802b09d2 0x24604886510a2a 0x16002800708cd 0x1e00c801b0955)) (q (w 0x100200cc1c703d5 0x8dc09e401b8306 0x172205ec0af0d66 0xba414440d782fe) (w 0x3c62cc83dd0bba 0x96a088c18308e1 0x16f416c8239086e 0x10241f885dd0892))) (q (q (w 0x2e2092c45f08c2 0xd440d740b98346 0x155c251857a82a7 0x160c0fb859082bf) (w 0xa742e681950abe 0x12740c4826a82db 0x9141f8418587fe 0xfbc21583bc8313)) (q (w 0x17cc0cac3ff0ba2 0x6ce0c1812c835f 0x15f42c1823d0851 0x6e62af85750b12) (w 0x8f436f81c70195 0x157c2ba85890afa 0x176c1dd855e8197 0x261fd80088377)))) (q (q (q (w 0x6f6077859d0b71 0x17e20dfc18d0a65 0x75629f858d0306 0x153c2b1843b0aa1) (w 0x7be2fd868c83b7 0x13120fbc1e5074d 0x9241cf41fd8306 0x158c2084207821a)) (q (w 0x14bc1b3420f8a9e 0xb6c17b4227847a 0xa9417a4235846a 0x8d40a883d5046f) (w 0xa9c0c581be82a3 0xfbc0ed84c50952 0x153c2a883850ac6 0x8e624a8226837f))) (q (q (w 0x5fc0be810b0011 0x10ac06b82388493 0xeec0dd858881af 0x14c40df84928377) (w 0x8e61248368837f 0xb9c21f82a305e9 0x61c1ea4249846a 0x120424741878c76)) (q (w 0x9ae2f9856084d3 0x12a017c02f03a5 0xa420e9c5eb029a 0xda414b82a3070e) (w 0x14c42b1820f0926 0x12541518640841f 0xb9c15183548513 0xa4611e84a30bb6))))))) (q (q (q (q (q (q (w 0x153c2a6820f0a8d 0x83e1f784a90856 0x124c0a686010471 0x10ac2bd85390236) (w 0x8e622f83dd07de 0xa5e06183470669 0x1aa02bc0570b19 0xde420883b5008a)) (q (w 0x150408d814d0332 0xcac31681c100ae 0x16342c2858b05f6 0x11f41f784a90afe) (w 0xcd202bc45f093e 0x1a9a035c0c301ba 0x50a061c3d5094a 0x3761f784a30512))) (q (q (w 0xa262be866f0ae9 0x150a0d8c10b0361 0x5240d842a38dce 0xa960ca85848363) (w 0x101215cc3570afd 0xafe1f784950a6a 0xa3c149825d05d9 0xba631b848e84bb)) (q (w 0x148212ec2b104b9 0xa9c0c442b18b82 0x2ee1b880ba8313 0x45405d81cb0181) (w 0x4f410c831b023a 0x14c42a480af04f6 0x117c23e83dd0a96 0xa41e783e88177)))) (q (q (q (w 0x4c01b81158006 0x16542cd857e8397 0x154210cc0af098e 0x102a0f7c54703de) (w 0xa9e1d0814302c2 0xb4416781890019 0x156c2af82fb062e 0x117c23e85570aaa)) (q (w 0x62611e8522801b 0xbc42c5816f0a19 0x108c0a185db0546 0xf8c16a85cb0676) (w 0x5be1f784b50782 0xde2092c44f0249 0xc141d142ed85fa 0xbc608d8385052a))) (q (q (w 0xca17bc051092d 0x3cc289403381c2 0xae015851281e7 0x144a182c4990a25) (w 0x58428943098bc6 0xcae30b851282c3 0x1302018c0310a25 0x3841e6433181c2)) (q (w 0xcd633985128667 0x13ca08fc11f0a25 0xa9c28940e181c2 0xbe0178512854f) (w 0xbda1a3c05f0a35 0x21a066c6b3019a 0x16e02f808f00b6 0xba200bc0170229))))) (q (q (q (q (w 0xd1c06e42e98382 0x2bc18440dd88de 0x8e420d80fb0b8a 0x46c09883c10926) (w 0x1532107c131041e 0x99a17bc54908de 0xcfc1a081f30cc6 0x1842fc81a7067a)) (q (w 0xcec1f180450c4e 0xb541e08199092a 0x46c1a3814d0d2e 0x83c1a382f704cf) (w 0x83e25b83af029a 0xe0219fc4fb094d 0xf9c19e80290682 0x4f40328003002a))) (q (q (w 0x16ec05785df069e 0x46c10f80310206 0x103c34b84950856 0x452014c3c10836) (w 0xd3c09e80d3002a 0xc408180af0bbe 0x106c0148347013e 0x15f408d83c1081e)) (q (w 0x87c107854f0b12 0xa8c06e85428053 0x3760a685490a9a 0x124c079c0fb01e5) (w 0xd3208ac1310106 0x1cc313420f8656 0x94c10780af0272 0x6640228115068e)))) (q (q (q (w 0xf0420d85c5029a 0x99c08a420f8236 0xebc19680dd041e 0xac27140dd8052) (w 0x456253833f021a 0xd940bf83190499 0x45405c840509ae 0x20c25f814304de)) (q (w 0x8f42be832d0262 0x1a5c24a85890abe 0xf6208ac3c107c6 0xa240fa86b1009e) (w 0x7cc03f85750196 0xd1c1798591038e 0x11a42258457022a 0x15f434b823d05aa))) (q (q (w 0x3742a7855f0b12 0xa61e283af0052 0x1b34300816109a5 0x12341a3851b040e) (w 0x15342a482f707de 0x1fe09885630a9e 0x158c2dd82bb0859 0x32e2a783170262)) (q (w 0xf7c117823306cd 0x32423d84af0382 0xd1c04f854507a2 0x2bc08180cb00be) (w 0x153c2b183170062 0xa409885490a9a 0x5f406140cb843e 0x1314254810b020e)))))) (q (q (q (q (q (w 0x30e0a683ef0926 0x38401680a30965 0x4c43008333042e 0x37601880a3829a) (w 0x11041c8826d0015 0x5f41fb83f30942 0xc8419183e102fe 0x148c005c29d08de)) (q (w 0x123c21084570856 0xa7410f821d07de 0x3740a683af068e 0x149c06580290062) (w 0x81c18280f88197 0x3e206ec52307de 0xa74318410b866a 0x149c06e814d068e))) (q (q (w 0x456098808281bb 0x9320a1c0dd0196 0x5fc315845504ea 0xa7419083e10016) (w 0x38406980cc83eb 0x7d42bd85950ab6 0x10ac24a841b08fa 0x117c247842108ae)) (q (w 0x1fc10e83ef0782 0xebc14e814d0262 0x32c06e8143068e 0x1aca066c32d0052) (w 0x106c23e80d3092e 0x9c01283c108be 0x40c08a8347033a 0x16242be866b047a)))) (q (q (q (w 0x374066854f0abe 0xa419681310196 0x9e07d8308804b 0x1012012c3c50049) (w 0x94164402982f6 0x33601384928197 0x70423c83010849 0x5f411783d5052a)) (q (w 0x3f407f841b08fa 0x117c262824f005a 0x2bc27284930782 0x5342a8857f0246) (w 0x81404881ee81bb 0x131412784690a06 0x48c26980c907de 0x33406e81fd043e))) (q (q (w 0x5340658025065a 0x123c04885fa8193 0x554084831f09a6 0x131423485030492) (w 0x15442a1849307de 0x14a2066c14d0a92 0x24426d40dd804a 0x5340fe80dc81c3)) (q (w 0x32601280c9019a 0x1840b486e30109 0x65c0b280c4819b 0x4ec0228051019a) (w 0x123c20d831f0b8a 0x15442bf80af0782 0x3760a68347011e 0x4840c680fd0355))))) (q (q (q (q (w 0xe342e2813b0072 0x10ec210841b063e 0x152405783c1091e 0x3340624109829a) (w 0x4ec0228051018b 0xf0420d80af0b8a 0x3360a681ab01fe 0x79421c827d04b5)) (q (w 0x334240844303c2 0x115c1c5838d01fa 0x123c21d84210356 0x60c0a6829d05aa) (w 0x9406e8109022b 0xd1c14e808f06b2 0x149c06580c90216 0x414123855c804b))) (q (q (w 0x32622c83f10812 0x15d4271802b0dd1 0x124422780c90a1e 0x14407f80c48193) (w 0x4ec0d58137008a 0x92062c3c10836 0x14424240cb8786 0x426057813d01a6)) (q (w 0x177c1a7801507c9 0x42435041218a92 0x4a4090811b02fe 0x40c30481b1099e) (w 0x106c20783ef0856 0x42622f849f0782 0x354068803907b5 0x4dc09d80150006)))) (q (q (q (w 0x2bc2ef834f052a 0x5f405486a0802b 0x152408d817f052a 0xe608183e1002a) (w 0x56081801507c1 0xcfc086802b09a5 0xc1e540d1894e 0x2bc2ef80d3027a)) (q (w 0x5ac05f86a107a6 0x6940a481470a5a 0x46c1a381030072 0xddc18a83ac8007) (w 0xa3c0e082510616 0x106c09e80450526 0x48622f847d0782 0x482065c0cb0591))) (q (q (w 0x2bc090c51b0566 0x5142bf810909fa 0xe6c26785f3077e 0x50e08d83ef0856) (w 0xbb20aac2510589 0xf4c1e5847904ae 0x14b41e5416587aa 0x19409e80d300a2)) (q (w 0x9e013845880cb 0x9606583c70049 0x32e22c841309f9 0x144037800107d9) (w 0x66434c852d009e 0x146a000c3c107c6 0x2d4004406f80a2 0x129c14a817f02fa)))))))) (q (q (q (q (q (q (q (w 0x46c1e0841b098a 0x51c05c81528013 0x654004814d0292 0x117c21583e3093e) (w 0x2d608d86970782 0x145a05cc02b01f1 0x94181832d016a 0x18042a640b58216)) (q (w 0x148a069c0b50a9e 0x54e05a80f98c02 0x5240a3817f0475 0x133c2f9860908be) (w 0xc0c19681530b12 0x34c08d80b5004a 0x12dc1b9854681a7 0x3ac2a182ef0396))) (q (q (w 0x37c06a862b0ad2 0x3c409783230322 0x10842478495081e 0xfbc1e0845f0356) (w 0x40c21d809f012e 0x17c05a854d0bf6 0x37e0a680d3068e 0x1b5c0d380e701d9)) (q (w 0xa5431380610d32 0x66420d8045009e 0x39e08d83470782 0x53406980b501be) (w 0xf8c0da85c681bf 0x3b60c184330836 0xbf41eb825706f1 0xf4c09e83f9015a)))) (q (q (q (w 0x18405f86a3014e 0x127c34c816b0a5a 0x5240a3841b07c6 0x39c1e0845f034a) (w 0xd1c06f854f0236 0x94181832d01a6 0x6fc2a740d3816a 0x941818131078a)) (q (w 0x7dc17240df86b2 0x24428d8395076a 0x1a4407e850309ca 0x124c1e283690daa) (w 0xd6405a8303029a 0x37c34b84a90856 0x80c12e4153804a 0x156048805500ce))) (q (q (w 0xdc02a806f0aa5 0x3fc0a380e3027a 0xaac1ab84e301d2 0x75403e81830b66) (w 0xf8c0a983c50b1a 0x1a5c1e0842b0836 0x9409880df0236 0x185201bc0d3016a)) (q (w 0xf140ed4055849e 0x4f2033c05f0bf6 0x34a037c051015a 0x534073407d878a) (w 0x14b405f816481bf 0x60c1ab8149028e 0x1bc06f858d01ce 0x117c20d83e3093e))))) (q (q (q (q (w 0x46c1a3832d0782 0xc0c098806700fa 0xdc06980b5004a 0x961af8024806f) (w 0xc4a033c40d07a1 0x1f6022828b0382 0x173407e817d04d1 0x5342678493098a)) (q (w 0xb940f2848e816b 0x146c26780b50b9a 0x5641e440b5829a 0x84a012c025006e) (w 0x131425a829b0532 0xfbc22782d708b2 0xf0c01240378306 0x156a012c025061e))) (q (q (w 0x77c0ff40bf84d6 0xb22069c445087e 0x126c2ae40df8786 0x1fe1e1807e81c7) (w 0x15442ea80b909a5 0x12542a5854d00fe 0x13fa03fc02507de 0x184039860b0302)) (q (w 0x156414885788173 0x125423485810b06 0x2e416340e787de 0xa9c0dd851a8173) (w 0xde412880b8827b 0x2e608d845f093e 0x4f20a9c2390af9 0x54c17d80b9059a)))) (q (q (q (w 0xfbc234813101ce 0x9403f8031075e 0x5f42f840b98786 0x1314058803b020e) (w 0x106c14a863d094e 0xfbc21581b10782 0x6dc0e181668077 0xec1ce814b0aea)) (q (w 0x3434f823d03f6 0xde413683ef08d2 0x46c22f849f06ea 0xbec1ff8489041a) (w 0x6e2006c13102a6 0x16aa006c00d06fa 0x2ac1c382e700d6 0x342c4830d0ab6))) (q (q (w 0xfbc234813d041a 0x9b41ff848908fa 0x54c17d837506f2 0x46c22f849f0262) (w 0x244205400d81ce 0x2e41e1800c8077 0x1fc01283af0062 0x184039821a801b)) (q (w 0x54c178804a80e7 0x4c403c81d300ae 0xf0420d83ef0952 0x46c012845f093e) (w 0x11a431785da8097 0xbec1bc825107de 0x15e08d845f093e 0xd0c20f838901c5)))))) (q (q (q (q (q (w 0xdd402b8561052e 0xffc244849505f6 0x6c422f849f0236 0x79a02bc3ef0856) (w 0x35c0a3834b020e 0x240af85570afe 0xa941f7849500ae 0x78c01040578736)) (q (w 0x16ac08783cb05ea 0xf4c1ea826d007a 0x7ec30581470292 0x1ac11a837906ea) (w 0x156c17d81830556 0x15c2bd858b061a 0xfbc234842b0096 0xffc24482d50896))) (q (q (w 0xc4152845f093e 0x94006811b00e6 0x18408f402180fe 0x107c26c860b0846) (w 0x125429485d50306 0x3401082a507de 0xb5a01ec07f004a 0x156c2b9816f0076)) (q (w 0x4c401e81850b16 0x340108031054a 0x392006c07f004a 0x22c010c061008a) (w 0x17c04783350412 0x22c01080888077 0x102c0a04021811e 0xb0c010801f0056)))) (q (q (q (w 0x117c24f82d50896 0xc401d811b00be 0x36012800d0a2e 0x10ac1b480630c15) (w 0x941e083e307de 0x474156403b8236 0x35400280c107ee 0x12c40a381bd03ae)) (q (w 0xe4c05783170636 0xabc13d854b0a9a 0xfbc21581310a92 0x127c23e83c1081e) (w 0x16006802508be 0x42405781450241 0x16042bc803909ee 0x46c20d83ef0856))) (q (q (w 0x117c0068005093e 0xe6c01283c1081e 0x160430083bf0b06 0x9400683ef0856) (w 0xc1c0d182948073 0xf608d82e1015e 0xe401e83c302a5 0x106c2078131000a)) (q (w 0x161d7800d0782 0x3041bc812708ed 0x14402781d7050a 0x2ec05784250636) (w 0xabc13d854b0a9a 0xf0420781310a92 0x9422f849f08fa 0x53400a4039801a))))) (q (q (q (q (w 0x10ac2c085790006 0xf8c20d840f07de 0x9422f849f0782 0xd1c01c83af001a) (w 0x1a9423f4003800a 0x12e06380158582 0x141a380390006 0x8ac2a14003801a)) (q (w 0x7cc1108233003e 0x116c33281bd0382 0x15342a880af084a 0x12542a482af0a96) (w 0x11f41e0840f07de 0x941ff848908be 0x14aa002c003001a 0x10ac09885810286))) (q (q (w 0xc006802507de 0xf415c4039800a 0xd1a01ec11b018e 0x3b40c180af00ca) (w 0xf42c285790072 0x3400180050236 0xf04207841b07c6 0x158c0684003804a)) (q (w 0x161e1854d0262 0xf0c18186c50011 0x82002c003000a 0x14004c517066a) (w 0x14a40798458800b 0x160048517000a 0x15342dd83c30ac5 0x962006c3ef0856)))) (q (q (q (w 0x1544010c343031a 0x18243008147001a 0x152c2a681030b76 0x10ac00183030262) (w 0x9400283ef092a 0x160408184cc801b 0x15e358807c8073 0x1aa400f80a10111)) (q (w 0x40c2dd85c10806 0xf0420783ef0856 0x18e098819b0302 0x124c05a80910bfd) (w 0x184031850d0b12 0x66c0c080390582 0xfbc21583030262 0x1400183c30073))) (q (q (w 0x1612031c00d004a 0x146a032c581035e 0x2840e7808500ae 0x89c15480cb0ac2) (w 0xc18180390736 0x8a416a8457092a 0xf54160806107c6 0xfbc215858b0362)) (q (w 0x7c170817f02fa 0x31c1ab86d90b82 0x3403180650236 0x1401283c1081e) (w 0xcdc3158016801b 0x644060834501d6 0xc8c1c38051009e 0xf441f083a501e2))))))) (q (q (q (q (q (q (w 0x4c42a785630bf6 0x12a424a842b08be 0x12241e0840f07de 0x40c012854b07fe) (w 0x17c04b809f0786 0x342a683af068e 0x2a42f84017800a 0x75c0be817f009e)) (q (w 0xb04170801308fe 0x103c29082b1018e 0xf0420d811b00de 0xe60818347004a) (w 0xe42c086c90029 0x340128005002e 0xc541888002802b 0x15441a1810306c6))) (q (q (w 0xfbc24a854b002a 0xe2a68025000a 0x148401c80c70831 0x140128015001a) (w 0xe3a001c0030236 0xecc204400584e2 0x90c0a484b50d7a 0x133c30483ef048a)) (q (w 0xd0c300810308a2 0x9041978224801b 0x5608086f50046 0x160a00bc3170185) (w 0x136a011c2550186 0x5e249810d002e 0x24428485c30915 0x53421e801702c2)))) (q (q (q (w 0x104a00bc3ef0856 0x70c27181b7021a 0xb3c28781670122 0xa9c04d823d0ace) (w 0x15f425f85750abe 0x146c32c8031002e 0xebc01183ef08d2 0x5e01280030a2e)) (q (w 0xa0c0f9815506d5 0x8f40e38591059a 0x12fc2af816d027a 0xa04018837d0afa) (w 0x112c1f78469002e 0x16aa00bc02505aa 0xb3c26f82e704fe 0x2442b9855b05a2))) (q (q (w 0xc32c8031054e 0x4c42f5821708d2 0xda40be849301b2 0x145c1f7842b0b12) (w 0x9d418e4039802e 0x97c1e884210422 0xe428d85cd0776 0x124c1b480d902fa)) (q (w 0x5c2bd85890bd6 0x11a421585170262 0xc9a00bc3ef0952 0xc30080230206) (w 0xf0420783af0a2e 0x20a011c017004a 0x5c01185890146 0xeac09c40178262))))) (q (q (q (q (w 0x994131861d0706 0x17c1f784a90006 0x8e0478335068e 0x8c179861d0371) (w 0x23c01283350062 0x8e2918017068e 0x18ac22a834106f5 0xf841c1800b02f6)) (q (w 0xf4414e814d0842 0xebc0018103064e 0xfbc25484950856 0xb5422b83c1081e) (w 0x148428b8023068e 0xc1a005c025002e 0x15ec2c480cd034e 0xd1c29080230016))) (q (q (w 0xf042078017011e 0xf0c0f680250a2e 0x10a00bc3c90017 0xa1c16f82b504c2) (w 0x7141854023805e 0xd241ad85790162 0x6cc16c80cf0446 0xf8c20f81070092)) (q (w 0x116422f847d0782 0xaac0a481470306 0x14a2017c3ef0856 0x4cc19440398016) (w 0x14b41ad84790af2 0xbc02481cd0366 0x117c23e83c107c6 0xaac0a3818308b2)))) (q (q (q (w 0xb5a017c3ef0856 0x19640b085730816 0xa6c14c81868087 0x71c092804f8d62) (w 0x156c11a80430a36 0x15ec2c084f90062 0xaac0a38149005e 0x11a425a80390036)) (q (w 0x145c00183ef0856 0xbe00b839b004a 0x434272802b01ed 0xc42b080d701f6) (w 0x2c28b858b07de 0xbc18180170736 0x8c06983ea8073 0x142c27b84dd07e2))) (q (q (w 0xb4c16d835d0ae2 0x7340d982dd05b2 0xe6c20f84c30092 0x60c16a844b08b2) (w 0x145c01380388047 0x13c0c483f0804f 0x156c11a80430a36 0x8c2c084f9004e)) (q (w 0x11a425a81470292 0xc1f7801b098a 0x5c1cd80250016 0x145c01c8183005e) (w 0x1614183857e8047 0x222013c1030be6 0x7c030802f814a 0x68425c833109f2)))))) (q (q (q (q (q (w 0x162c36481830036 0xf0420780270af6 0x94011800b0a2e 0x1a410583f0804f) (w 0x5c435883390026 0x2b4099851b05fe 0x75c0e7843507f2 0x158405383d307aa)) (q (w 0x5242c285770b82 0x122406b817d02fe 0x133c2f982a9081e 0xfbc1e083ff0c12) (w 0xe6c00585170006 0x9c1818025002e 0xba009c0230206 0x4cc03080ef003e))) (q (q (w 0x1bc4262840f09f2 0x60c1e0801b06ae 0x160436481190bfe 0x2c28b80130b16) (w 0x2009c0250046 0x11440d480490226 0xd0c1b682ef05a6 0x148c1a38183012e)) (q (w 0x5c1cd85210a52 0x9400185170016 0x2b409d40018026 0x2e17480b68007) (w 0x2001c0510005 0x60c2944013878a 0xf1c00985170076 0x145c01e80090002)))) (q (q (q (w 0x4c1e0840f0836 0x8b2004c0250a42 0x4dc09d818b01fe 0xfbc21581ad094e) (w 0x14a200bc3c10836 0x13c28d401b8026 0xedc2ba82db0cb2 0xfdc25080050392)) (q (w 0x27406484e3020a 0xaac07481470292 0x6c0c186d508b2 0x2400081310a56) (w 0x4c1f784b50856 0x41e38517004a 0x140c37484fc800b 0x6841b480b3003e))) (q (q (w 0xf0420d857f0b1a 0xfbc215852b018e 0x146c00285170026 0x4c400480250cb2) (w 0x1842b784ba8047 0xaac1ab86f1026a 0x196428d80230306 0x10ac29580c70012)) (q (w 0x4c4012801307de 0x146a004c0050a2e 0x1aac2ba8091006e 0x60c36a86b9033e) (w 0x10ac09880090036 0x4c1e083e307de 0xf1c0028517004a 0x2608580058002))))) (q (q (q (q (w 0x4c2c6839501b9 0x2bc062402380be 0x15f2013c347011e 0x4640d48027022a) (w 0x145c00480230306 0xd1c047800106b2 0xf1c00280250a42 0x1b5429340058002)) (q (w 0x145c1f7842b0036 0x2a00dc10b0013 0x2e16a8457029e 0x12011c4730649) (w 0xd1c1f784a900ce 0xc11140278012 0x1bc41fc82ff000e 0x9cc0d480fd01fe))) (q (q (w 0x4640c180930096 0x9c2a7858d0cc2 0x106c00283030a42 0x9400983c107c6) (w 0xf1c00d8009068e 0xe28a80018002 0x14c00140058022 0x160f68004800f)) (q (w 0x1a004c5f30a81 0x4a40104011878e 0x6e1e180068027 0x429880090a79) (w 0xc424385168013 0x1912008c0110036 0x1454047834d08d6 0x14da008c0110002)))) (q (w 0xa00dc54105ae 0x187c28240218ca2 0x158420f802b0bca 0x4411e82a30816) (w 0x1b4408884ec804b 0x10ac01283f102ba 0x141e1802107de 0x258006))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523767),(1,1523894),(2,16644964538),(3,2031802),(4,9298239979326978514976),(5,8522940745993075220505),(6,37783138229571552943661088),(7,62871558931738411075223692),(8,1695930),(9,7464236255425580095622086169927728),(10,911224825362320089969479507985),(11,2535583468316906537168282895826976),(12,69521130518900802700566599),(13,9298140897929308061728),(14,13624377485),(16,1761466),(17,37783064406563713448386600),(18,1080966172733980704),(20,12683968544),(25,113259362508847),(26,136355549855927),(32,4612167953620597448730),(42,132505044304017),(45,100065894137889),(46,10470228001),(47,1761313),(54,3357663236025424748566),(59,25841274978329),(61,68721624457242),(64,1794235),(65,74962256289203565623631904),(72,14429692049),(74,10470162465),(76,30789479899153),(94,7261870192064704909931283600498710),(95,76171182000661426742878240),(109,1974396),(111,16712073451),(112,1035946122332127248),(122,100948589850123809736286222),(124,1080930434713772064),(136,1441252494461591584),(139,8634062633025789968498),(145,30789479956497),(149,1139528365683449910),(150,37783359595007339110301728),(155,1396146674501828646),(157,1396146674501730326),(159,12550856818),(168,871547569503612963707502723097),(171,12550627361),(172,136355617005682),(174,16711606425),(186,12617998493),(201,16980074653),(206,255041945181199821217651351566),(214,175925887434784),(231,15503909071),(232,164380478373928),(235,1360149213027319846),(236,15503900878),(244,1035945575932575886),(245,1035945572240769113),(246,16644964583),(248,15975704609030874193952),(252,8855256894083166822423),(256,106394769933687040634486816),(266,136351656902713),(268,479159448174896393712337958476783993282592),(270,3506223),(280,1657386792527921199),(282,1585335793613381664),(283,123323420671513456575512601),(287,871585959134110393705593700384),(293,34456636623030742931537938),(305,1998962),(306,14631485554),(315,113259361976353),(316,106394770266968804477763616),(326,1540278906820018198),(340,1855545174051389472),(347,16913465458),(350,12765664863547799822362),(351,36271944012010681358745632),(356,16913400043),(357,8486484158686758821927),(362,428),(363,68725584298016),(369,4169378535258544529440),(370,66526292607008),(371,1585333594590093344),(373,12765628834750780792858),(380,1585314902959194137),(408,1080943079433035808),(409,1080943079164600352),(413,3514715),(419,704545),(422,1179681),(432,10738679823),(437,47834259308566),(439,48384350765078),(447,1135033560404377661),(459,106394770266964405961097232),(460,871582331249684748320582844448),(473,7707625170669437038695704552898632),(477,1585333595462623264),(480,432),(494,3449143),(495,3481969),(503,413),(510,120409073827982),(512,32989040082969),(515,3383599),(516,6174736416),(517,131955220938833),(519,3547439),(521,3691380761),(522,12550627418),(523,3383607),(525,3547447),(526,3350841),(528,66528238829624),(529,138553096110173),(531,1135020366264647741),(537,3547457),(547,3383631),(553,544983387359035417),(558,96723363809133159824875552),(559,420),(561,126453501706273),(569,224858516987944),(574,3449191),(577,747805852612901954708832616486),(583,66527433523256),(593,62128313196576),(595,3758489632),(600,1441214007192444960),(603,15772377295),(605,8080367507011749019670),(606,981868287690743863),(610,4026990624),(612,1135043455740772441),(613,702640715096104976),(615,62126165450784),(619,62129386946608),(624,9297978718315480530976),(632,136353804386393),(643,5111736710019457214804648511569964),(658,14429937710),(693,963883580156223566),(696,1135035763588415581),(714,8855473083357954695207),(733,1441214006924009504),(741,3514721),(749,1585329197416046624),(750,3449175),(755,1135035759427665981),(766,1080977172481056822),(767,131951059410991),(771,2029358041783033077782),(772,62126433886240),(777,14698381499),(780,118211392774289),(781,113812004118673),(796,113809990828177),(813,11806479219253095694365),(818,13577366650333239574575),(820,14631010397),(821,9150620988537844391975),(827,1499289),(835,224308761436232),(838,1585335794418778144),(840,11806461172968749006865),(843,3383355),(847,1585329197147611168),(852,1116992773615460380),(856,224306345467980),(858,48383880814624),(859,1116992772810154000),(860,96723215973965194959642656),(861,1135039057962598461),(865,1245217),(871,12550627356),(880,927825091356975152),(882,8486186877130685997079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x10ac1e181110b15 0x14012854d0d2e 0x7c41e040058006 0x14081800300b2) (w 0x150c1e180be8007 0x10740ad40058022 0xbe415f86b10636 0xaa411e84a309ae)) (q (w 0xfbc26786090252 0x4ac00440278206 0x429885fd0d6a 0xd401080250022) (w 0x8742e580268013 0x241cd80050002 0x1601280210a36 0x14001801103b1))) (q (q (w 0x57436140038a46 0xc00380010a2a 0x8d411b4001878e 0x600080068007) (w 0x5e4000400582c6 0x2603a8000800f 0x2008c0710001 0x5dc000402182e6)) (q (w 0x9e20a8000804b 0x120a015c6130001 0x1b3c000402f800a 0xd60ba80008063) (w 0x201bc13f0001 0x20400040398326 0xf60ab80008077 0x2021c61b0001)))) (q (q (q (w 0xff400040498a4a 0x12e002824a8003 0x1432002c005002d 0x9200bc58b00f6) (w 0x17f400d40298052 0x90c1a183b28037 0x1462027c53d0a76 0x18401880270082)) (q (w 0x12ec00c856a8083 0xaf200cc51b06d6 0x4403080270cd2 0x1c01d851b00a3) (w 0x99402482d50676 0x92024c03b0092 0x864165402582f6 0x3540e8802e80a7))) (q (q (w 0x18242dd814903ae 0x2f4146402f8206 0x182424a801280af 0x4e2ac83ef099e) (w 0x3fc0a884730359 0x10ac234800301fa 0x18240bd80208007 0x1a342c640218092)) (q (w 0xcc04440598aea 0x8601085228067 0x172c30485db084d 0x4421182d5002e) (w 0x13e432d84e6802f 0x18e22e814b09fa 0x142032c0250661 0xd1c00482d50676))))) (q (q (q (q (w 0x3e428a4051800e 0xaa033c0490a4e 0x10cc258806982f6 0x86028802080d7) (w 0x7ac14f80bd09d5 0x146c00c84bb0ad6 0x117c23e83c10836 0xc403d80da8033)) (q (w 0x71c02b403180c2 0x84018800680af 0xb41a6402180a2 0xf4018c08f0112) (w 0x131426584e480a3 0x104294406f8246 0x105c00140418a42 0x13d2038c6070276))) (q (q (w 0xf74024814b00ae 0x1202bc47d0bba 0x104a039c4a701fa 0x5a001c3ef0006) (w 0x1824024401780c2 0xae015817b0d86 0x6600480190091 0x16c038c14b00e1)) (q (w 0x14f427c85950b16 0x2402480450056 0x6407a869e8057 0x11d4226851b047a) (w 0x7c024808f00d6 0x600480870002 0x7e42ca80710b15 0x23c000853d09f2)))) (q (q (q (w 0x146c024802b010e 0x15c2dd40018012 0x9e41e0846d0866 0x1b0c11e80490036) (w 0x6c0ce86e48033 0x234047801f047a 0x40c00c8045010e 0x1b42b940198092)) (q (w 0x14f427c81f90037 0x12200cc0490032 0x37c0f686c30106 0x24400a83968057) (w 0x101c22383df0b96 0x10bc21885710846 0x17c2dd82e30856 0x2408b4015847a))) (q (q (w 0x12f416b84fc808b 0x17c11e80150296 0xf0c28a80450dc2 0xac02485230206) (w 0x8f415f40158042 0x4c2b040578206 0x162a009c10300ae 0x156c29e84f90006)) (q (w 0x400b80188007 0xf0c00180130606 0x124015839b0d86 0x1562000c0150a36) (w 0x14540008561001a 0x8436183c30006 0x129a000c02b0092 0x854024810300be)))))) (q (q (q (q (q (w 0x12ea001c5230002 0x13e40fc801b0012 0x13c4267855b0a7a 0x854001851b0d86) (w 0xdfa000c0490002 0x11c025400381c2 0xc057813b026e 0x26403b840101fa)) (q (w 0x84024814b0826 0xe1e0841b00be 0x562009c3c70001 0x2bc00240158042) (w 0x131427e84f5031a 0x1322001c003000b 0x108c27f8409031e 0x11a402f823f0122))) (q (q (w 0xf14262804507de 0x85400a805f0042 0x141a00ac0010026 0x84413a83b1025e) (w 0x108424783bb01fa 0x16426284a705ca 0x5e02483ef08d2 0x4c10a80690989)) (q (w 0xb9c01140198d86 0x2c24784ef09fa 0x11a407f830300b2 0xfbc26284a7002e) (w 0x14540248359078a 0x146c27886c30032 0x40098215002a 0x12426785228003)))) (q (q (q (w 0x401080368017 0x98c1d483108003 0xf1400540138042 0x8401b8013042a) (w 0x5e01082b6802b 0x13e2009c013002a 0x14c0a58147005e 0x18c00886390666)) (q (w 0xf042158469081e 0xdc28a832d07de 0x12dc00980490042 0x561e183c70002) (w 0x18c008863900c9 0xf0c1f7842b078e 0x13a00cc0490002 0x11cc27083190d0e))) (q (q (w 0xd0c09686650462 0x150429d853d00ee 0x6427585390a6e 0xdc1f78495096a) (w 0x841e380490736 0x5400983c30076 0x5410a800a802b 0x2e1e28021006e)) (q (w 0x12433580730b19 0x2c00140198042 0xdc0098015042a 0x12a001c0490042) (w 0xa84229836f007e 0x146c0028021009a 0x129c07e80ff0006 0x5410a8019098a))))) (q (q (q (q (w 0x1240058021006e 0x10c28040038026 0x48c26284d1031e 0x85400580030a82) (w 0x401b8049002a 0x4402e40038042 0x600080030062 0xfbc0c784690401)) (q (w 0x10401240038c12 0xf0c002c0490c12 0x73c132400b81be 0x148c01d80210016) (w 0xf1c00b400b80ce 0x1a005c00b078a 0xf400340138082 0x44019400b8016))) (q (q (w 0x7c11e819c802b 0x22428f85190a2a 0x146c00080a50092 0x661e18066802f) (w 0xb22004c0090051 0x1864132401b8032 0x148c0818009000a 0x6402480010042)) (q (w 0x3428840058036 0x108c2f383990006 0xfbc23483310042 0x5ec01a86bb0092) (w 0x1400d80190662 0x5a001c03b0092 0x1242918103007a 0xc028805f0016)))) (q (q (q (w 0x6740088360800b 0x17fc04a82770816 0x1454028800508c6 0x124001808f068e) (w 0xf1c0ac40038016 0xcec10e40058042 0x148428c866905d6 0xe40038061004e)) (q (w 0x14009803b0092 0x7400740058006 0x15412781e903ba 0x1401686190086) (w 0xc0058001014a 0x1e35b806e800b 0x1632004c3c50005 0x1aa40c785410d22))) (q (q (w 0x5ec01a800700de 0xf1c1e084330d72 0x1400180490012 0x23c02880148007) (w 0x1240028003012a 0x10cee 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h48 h55 h59 h61 h67 h69 h73 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1880,Z3517,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z755 79),Z2170,Z3794,(R u79 Z755 79)⟩,⟨(R u32 Z1190 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3944,(R u32 Z1190 32)⟩,⟨(R u32 Z1503 32),(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125),Z4158,(R u32 Z1503 32)⟩⟩,⟨⟨Z307,Z1971,Z3591,Z307⟩,⟨(R u79 Z804 79),Z2233,Z3847,(R u79 Z804 79)⟩,⟨(R Z1260 u17 17),Z2664,(R u81 Z4008 81),(R Z1260 u17 17)⟩,⟨(R u63 Z1571 63),(R (R Z3092 u59 59) u64 64),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z460,Z2021,Z3644,Z460⟩,⟨Z1027,(R Z2302 u61 61),Z3883,Z1027⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z2753,Z4049,(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨Z1746,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1746,Z1746⟩⟩,⟨⟨Z618,Z2096,Z3738,Z618⟩,⟨Z1129,Z2365,Z3915,Z1129⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z2880 u55 55) u64 64),Z4113,(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u34 Z1802 34),Z3337,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1901 u69 69) u97 97),Z3538,(R u1 Z102 1)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z2193 u59 59),Z3803,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u32 Z1199 32),(R (R Z2616 u55 55) u59 59),Z3955,(R u32 Z1199 32)⟩,⟨Z1510,Z2972,Z4163,Z1510⟩⟩,⟨⟨(R Z322 u15 15),(R Z1984 u55 55),Z3613,(R Z322 u15 15)⟩,⟨Z922,(R u48 Z2241 48),Z3858,Z922⟩,⟨(R u18 Z1299 18),(R Z2673 u50 50),(R u81 Z4016 81),(R u18 Z1299 18)⟩,⟨(R u32 Z1623 32),(R u128 Z3108 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩,⟨⟨Z516,(R u48 Z2031 48),Z3684,Z516⟩,⟨Z1039,(R (R Z2326 u111 111) u125 125),Z3895,Z1039⟩,⟨(R u32 Z1399 32),Z2767,Z4059,(R u32 Z1399 32)⟩,⟨Z1765,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z1765,Z1765⟩⟩,⟨⟨Z637,(R (R Z2115 u73 73) u97 97),Z3758,Z637⟩,⟨(R Z1151 u55 55),(R u63 Z2394 63),(R u81 Z3921 81),(R Z1151 u55 55)⟩,⟨Z1464,Z2912,Z4120,Z1464⟩,⟨(R u98 Z1826 98),Z3384,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u34 Z1916 34),Z3546,(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨(R u32 Z789 32),(R Z2220 u123 123),Z3817,(R u32 Z789 32)⟩,⟨Z1218,(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123),Z3960,Z1218⟩,⟨Z1525,(R Z2990 u50 50),Z1525,Z1525⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2010 u111 111) u119 119),Z3618,(R u79 Z346 79)⟩,⟨Z937,Z2258,Z3866,Z937⟩,⟨Z1341,Z2719,Z4034,Z1341⟩,⟨(R (R u32 Z1631 32) u64 64),Z3196,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩⟩,⟨⟨Z532,Z2064,Z3704,Z532⟩,⟨(R Z1048 u17 17),(R u48 Z2331 48),Z3901,(R Z1048 u17 17)⟩,⟨(R u32 Z1406 32),(R Z2779 u50 50),Z4064,(R u32 Z1406 32)⟩,⟨Z1777,Z3321,Z1777,Z1777⟩⟩,⟨⟨(R u79 Z647 79),(R u34 Z2131 34),Z3762,(R u79 Z647 79)⟩,⟨(R (R (R Z1176 u83 83) u85 85) u95 95),(R u48 Z2453 48),Z3929,(R (R (R Z1176 u83 83) u85 85) u95 95)⟩,⟨(R Z1473 u61 61),Z2932,Z4128,(R Z1473 u61 61)⟩,⟨(R u98 Z1839 98),Z3458,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u98 Z1936 98),Z3575,(R u1 Z211 1)⟩,⟨(R u32 Z794 32),(R u48 Z2224 48),Z3830,(R u32 Z794 32)⟩,⟨Z1247,Z2653,(R u81 Z3994 81),Z1247⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z3017 u90 90) u114 114),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u1 Z420 1),(R u48 Z2016 48),Z3633,(R u1 Z420 1)⟩,⟨(R u18 Z981 18),Z2281,Z3875,(R u18 Z981 18)⟩,⟨(R Z1364 u59 59),(R (R Z2726 u55 55) u61 61),Z4044,(R Z1364 u59 59)⟩,⟨(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z557 79),(R Z2086 u33 33),Z3726,(R u79 Z557 79)⟩,⟨(R u18 Z1087 18),(R u48 Z2341 48),Z3908,(R u18 Z1087 18)⟩,⟨(R u32 Z1413 32),Z2859,Z4109,(R u32 Z1413 32)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3327,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z694,(R u98 Z2148 98),Z3774,Z694⟩,⟨(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),(R (R u48 Z2460 48) u64 64),Z3936,(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4153,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,⟨Z1867,Z3493,Z1867,Z1867⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1886,Z3521,(R u1 Z99 1)⟩,⟨(R u79 Z761 79),Z2179,Z3799,(R u79 Z761 79)⟩,⟨(R u32 Z1191 32),Z2594,Z3945,(R u32 Z1191 32)⟩,⟨(R u32 Z1504 32),Z2965,Z4160,(R u32 Z1504 32)⟩⟩,⟨⟨Z310,(R Z1979 u55 55),Z3594,Z310⟩,⟨(R u79 Z805 79),(R u48 Z2235 48),Z3848,(R u79 Z805 79)⟩,⟨(R u18 Z1290 18),Z2665,(R u81 Z4010 81),(R u18 Z1290 18)⟩,⟨(R u32 Z1617 32),(R (R Z3093 u59 59) u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z498,(R u48 Z2025 48),Z3668,Z498⟩,⟨Z1032,Z2320,Z3884,Z1032⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z2755,Z4053,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨Z1752,(R u128 (R u127 Z3291 127) 128),Z1752,Z1752⟩⟩,⟨⟨Z625,Z2102,Z3739,Z625⟩,⟨Z1130,(R u63 (R u48 Z2385 48) 63),Z3916,Z1130⟩,⟨Z1447,(R (R Z2881 u55 55) u64 64),Z4114,Z1447⟩,⟨(R u34 Z1810 34),Z3339,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z1906 34),Z3540,(R u1 Z103 1)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z2195 u59 59),Z3806,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u32 Z1200 32),(R (R Z2619 u55 55) u59 59),Z3956,(R u32 Z1200 32)⟩,⟨(R u32 Z1513 32),Z2977,Z4164,(R u32 Z1513 32)⟩⟩,⟨⟨(R u79 Z334 79),(R Z2006 u111 111),Z3614,(R u79 Z334 79)⟩,⟨Z926,(R u48 Z2242 48),Z3860,Z926⟩,⟨(R u18 Z1302 18),(R (R Z2699 u84 84) u114 114),Z4018,(R u18 Z1302 18)⟩,⟨(R (R u32 Z1628 32) u64 64),(R u128 Z3110 128),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩⟩,⟨⟨Z521,Z2041,Z3686,Z521⟩,⟨Z1043,(R (R Z2328 u111 111) u125 125),Z3896,Z1043⟩,⟨(R u32 Z1400 32),Z2768,Z4060,(R u32 Z1400 32)⟩,⟨Z1766,Z3317,Z1766,Z1766⟩⟩,⟨⟨Z638,(R u34 Z2119 34),Z3759,Z638⟩,⟨(R Z1153 u55 55),(R u63 Z2396 63),Z3923,(R Z1153 u55 55)⟩,⟨(R Z1469 u61 61),Z2920,Z4122,(R Z1469 u61 61)⟩,⟨(R u98 Z1827 98),Z3445,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u34 Z1917 34),Z3553,(R u1 Z205 1)⟩,⟨(R u48 Z790 48),(R (R Z2221 u111 111) u123 123),Z3823,(R u48 Z790 48)⟩,⟨Z1236,(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123),(R u81 Z3982 81),Z1236⟩,⟨Z1536,(R Z2991 u50 50),Z1536,Z1536⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z2011,Z3619,(R (R Z349 u67 67) u69 69)⟩,⟨(R Z940 u17 17),Z2259,Z3868,(R Z940 u17 17)⟩,⟨Z1343,(R (R Z2721 u55 55) u61 61),Z4038,Z1343⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z3198 u61 61) u64 64),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨(R u79 Z544 79),Z2074,Z3706,(R u79 Z544 79)⟩,⟨(R u18 Z1077 18),(R u48 Z2332 48),Z3902,(R u18 Z1077 18)⟩,⟨(R u32 Z1407 32),Z2781,Z4103,(R u32 Z1407 32)⟩,⟨Z1778,Z3323,Z1778,Z1778⟩⟩,⟨⟨(R u79 Z648 79),(R u34 Z2132 34),Z3763,(R u79 Z648 79)⟩,⟨(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R (R u48 Z2456 48) u64 64),Z3930,(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4129,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,⟨Z1852,Z3488,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u98 Z1937 98),Z3579,(R u1 Z212 1)⟩,⟨(R u48 Z795 48),(R u48 Z2228 48),Z3831,(R u48 Z795 48)⟩,⟨Z1248,Z2654,(R u81 Z3996 81),Z1248⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3071,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u1 Z421 1),Z2017,Z3635,(R u1 Z421 1)⟩,⟨(R u18 Z983 18),(R Z2297 u61 61),Z3880,(R u18 Z983 18)⟩,⟨(R Z1366 u59 59),(R (R (R Z2747 u113 113) u119 119) u125 125),Z4045,(R Z1366 u59 59)⟩,⟨(R u98 Z1736 98),(R u128 Z3216 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z2089 u33 33),Z3733,(R (R Z562 u67 67) u73 73)⟩,⟨(R u18 Z1088 18),(R u48 Z2343 48),Z3912,(R u18 Z1088 18)⟩,⟨Z1418,Z2872,Z4110,Z1418⟩,⟨(R (R Z1795 u67 67) u97 97),Z3328,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z695,(R u98 Z2151 98),Z3784,Z695⟩,⟨Z1182,Z2499,Z3938,Z1182⟩,⟨Z1500,(R (R (R Z2959 u113 113) u123 123) u125 125),Z4154,Z1500⟩,⟨Z1868,Z3495,Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1892,Z3524,(R u1 Z100 1)⟩,⟨(R (R u79 Z772 79) u111 111),Z2185,Z3800,(R (R u79 Z772 79) u111 111)⟩,⟨(R u32 Z1196 32),Z2598,Z3949,(R u32 Z1196 32)⟩,⟨Z1507,Z2966,Z4161,Z1507⟩⟩,⟨⟨Z316,(R Z1982 u55 55),Z3596,Z316⟩,⟨(R u79 Z808 79),(R u48 Z2236 48),Z3849,(R u79 Z808 79)⟩,⟨(R u18 Z1293 18),(R Z2670 u50 50),(R u81 Z4012 81),(R u18 Z1293 18)⟩,⟨(R u32 Z1618 32),(R (R Z3094 u59 59) u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨Z512,(R u48 Z2028 48),Z3670,Z512⟩,⟨Z1037,(R (R Z2323 u111 111) u125 125),Z3885,Z1037⟩,⟨Z1394,Z2757,Z4054,Z1394⟩,⟨Z1756,(R u128 (R u127 Z3292 127) 128),Z1756,Z1756⟩⟩,⟨⟨Z627,(R (R Z2112 u73 73) u97 97),Z3741,Z627⟩,⟨Z1132,(R u63 (R u48 Z2388 48) 63),Z3917,Z1132⟩,⟨Z1452,(R (R Z2883 u55 55) u64 64),Z4118,Z1452⟩,⟨(R u34 Z1811 34),Z3341,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1910 34),Z3542,(R u1 Z104 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2196 u59 59),Z3810,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u32 Z1202 32),(R (R Z2620 u55 55) u59 59),Z3957,(R u32 Z1202 32)⟩,⟨(R u32 Z1515 32),Z2978,Z4167,(R u32 Z1515 32)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z2008 u111 111) u119 119),Z3616,(R u79 Z335 79)⟩,⟨Z934,Z2247,Z3861,Z934⟩,⟨(R u18 Z1303 18),Z2700,Z4030,(R u18 Z1303 18)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z3121 u123 123),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩⟩,⟨⟨Z522,Z2044,Z3688,Z522⟩,⟨(R Z1044 u17 17),Z2329,(R u81 Z3899 81),(R Z1044 u17 17)⟩,⟨(R u32 Z1401 32),(R Z2776 u50 50),Z4061,(R u32 Z1401 32)⟩,⟨(R Z1768 u33 33),Z3318,(R Z1768 u33 33),(R Z1768 u33 33)⟩⟩,⟨⟨(R Z639 u15 15),(R u34 Z2125 34),Z3760,(R Z639 u15 15)⟩,⟨(R Z1154 u55 55),(R u48 Z2448 48),Z3924,(R Z1154 u55 55)⟩,⟨(R Z1470 u61 61),Z2921,Z4123,(R Z1470 u61 61)⟩,⟨(R u98 Z1828 98),Z3446,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u34 Z1918 34),Z3559,(R u1 Z206 1)⟩,⟨(R u48 Z792 48),(R (R Z2222 u111 111) u123 123),Z3826,(R u48 Z792 48)⟩,⟨Z1239,Z2647,(R u81 Z3984 81),Z1239⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z2992,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩⟩,⟨⟨Z401,(R u48 Z2013 48),Z3620,Z401⟩,⟨(R u18 Z971 18),Z2265,Z3873,(R u18 Z971 18)⟩,⟨Z1344,(R (R Z2722 u55 55) u61 61),Z4039,Z1344⟩,⟨(R u34 Z1719 34),(R (R Z3199 u61 61) u64 64),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u79 Z545 79),Z2076,Z3719,(R u79 Z545 79)⟩,⟨(R u18 Z1081 18),(R u48 Z2333 48),Z3906,(R u18 Z1081 18)⟩,⟨(R u32 Z1411 32),Z2782,Z4104,(R u32 Z1411 32)⟩,⟨Z1780,Z3324,Z1780,Z1780⟩⟩,⟨⟨(R u79 Z660 79),(R u34 Z2134 34),Z3764,(R u79 Z660 79)⟩,⟨(R (R (R Z1179 u85 85) u95 95) u119 119),(R (R u48 Z2458 48) u64 64),Z3934,(R (R (R Z1179 u85 85) u95 95) u119 119)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z4131,(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨Z1854,Z3489,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u98 Z1938 98),Z3587,(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2229 48),Z3835,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1251,Z2655,(R u81 Z3998 81),Z1251⟩,⟨(R u63 Z1566 63),Z3087,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u1 Z424 1),(R u48 Z2019 48),Z3639,(R u1 Z424 1)⟩,⟨(R u18 Z985 18),(R Z2299 u61 61),Z3881,(R u18 Z985 18)⟩,⟨(R Z1367 u59 59),(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),Z4046,(R Z1367 u59 59)⟩,⟨(R u98 Z1739 98),(R Z3228 u125 125),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z565,Z2091,Z3735,Z565⟩,⟨(R u18 Z1089 18),(R u48 Z2345 48),Z3913,(R u18 Z1089 18)⟩,⟨Z1430,Z2875,Z4111,Z1430⟩,⟨(R (R Z1796 u67 67) u97 97),Z3333,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨(R u79 Z751 79),(R u98 Z2157 98),Z3787,(R u79 Z751 79)⟩,⟨(R u32 Z1184 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3939,(R u32 Z1184 32)⟩,⟨(R u32 Z1501 32),(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125),Z4156,(R u32 Z1501 32)⟩,⟨(R Z1874 u33 33),Z3496,(R Z1874 u33 33),(R Z1874 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1900 u69 69) u97 97),Z3536,(R u1 Z101 1)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R Z2191 u59 59),Z3801,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u32 Z1197 32),(R (R Z2615 u55 55) u59 59),Z3951,(R u32 Z1197 32)⟩,⟨Z1509,Z2969,Z4162,Z1509⟩⟩,⟨⟨Z319,(R Z1983 u55 55),Z3602,Z319⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2240 48),Z3854,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1297 18),(R Z2671 u50 50),(R u81 Z4014 81),(R u18 Z1297 18)⟩,⟨(R u32 Z1620 32),(R (R Z3096 u59 59) u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨Z515,(R u48 Z2029 48),Z3680,Z515⟩,⟨Z1038,(R (R Z2325 u111 111) u125 125),Z3886,Z1038⟩,⟨(R u32 Z1395 32),Z2762,Z4055,(R u32 Z1395 32)⟩,⟨Z1763,(R u128 (R u127 Z3295 127) 128),Z1763,Z1763⟩⟩,⟨⟨Z628,(R (R Z2114 u73 73) u97 97),Z3756,Z628⟩,⟨Z1141,(R u63 (R u48 Z2390 48) 63),Z3918,Z1141⟩,⟨Z1455,(R (R Z2884 u55 55) u64 64),Z4119,Z1455⟩,⟨(R u34 Z1813 34),Z3382,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z1911 34),Z3543,Z185⟩,⟨Z777,(R (R Z2219 u111 111) u123 123),Z3813,Z777⟩,⟨Z1205,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3959,Z1205⟩,⟨(R u32 Z1516 32),(R Z2989 u50 50),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z336,(R (R Z2009 u111 111) u119 119),Z3617,Z336⟩,⟨Z935,Z2253,Z3862,Z935⟩,⟨(R u18 Z1306 18),Z2710,Z4032,(R u18 Z1306 18)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3177,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩⟩,⟨⟨Z528,Z2047,Z3697,Z528⟩,⟨(R Z1046 u17 17),(R u48 Z2330 48),Z3900,(R Z1046 u17 17)⟩,⟨Z1404,(R Z2778 u50 50),Z4063,Z1404⟩,⟨(R Z1769 u33 33),Z3319,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨(R Z640 u15 15),(R u34 Z2128 34),Z3761,(R Z640 u15 15)⟩,⟨(R Z1155 u55 55),(R u48 Z2450 48),Z3928,(R Z1155 u55 55)⟩,⟨(R Z1471 u61 61),Z2922,Z4127,(R Z1471 u61 61)⟩,⟨(R u98 Z1829 98),Z3456,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u34 Z1922 34),Z3572,(R u1 Z207 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2223,Z3829,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1245,Z2652,(R u81 Z3986 81),Z1245⟩,⟨(R u63 (R u32 Z1557 32) 63),Z2994,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u1 Z417 1),Z2014,Z3632,(R u1 Z417 1)⟩,⟨(R u18 Z972 18),Z2276,Z3874,(R u18 Z972 18)⟩,⟨(R Z1363 u59 59),(R (R Z2724 u55 55) u61 61),Z4040,(R Z1363 u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3200 u61 61) u64 64),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z548,Z2080,Z3722,Z548⟩,⟨(R u18 Z1083 18),Z2339,Z3907,(R u18 Z1083 18)⟩,⟨(R u32 Z1412 32),(R (R Z2805 u86 86) u114 114),Z4108,(R u32 Z1412 32)⟩,⟨Z1789,Z3325,Z1789,Z1789⟩⟩,⟨⟨Z671,(R u98 Z2145 98),Z3765,Z671⟩,⟨(R (R (R Z1180 u83 83) u95 95) u119 119),(R (R u48 Z2459 48) u64 64),Z3935,(R (R (R Z1180 u83 83) u95 95) u119 119)⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4132,(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,⟨Z1866,Z3491,Z1866,Z1866⟩⟩⟩,⟨⟨⟨Z300,Z1958,Z3589,Z300⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2230 48),Z3837,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1256 u17 17),Z2656,(R u81 Z4006 81),(R Z1256 u17 17)⟩,⟨(R u63 Z1568 63),Z3091,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u1 Z426 1),(R u48 Z2020 48),Z3641,(R u1 Z426 1)⟩,⟨Z1025,(R Z2300 u61 61),Z3882,Z1025⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),Z4048,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3246 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z616,Z2093,Z3737,Z616⟩,⟨(R u18 Z1094 18),Z2362,Z3914,(R u18 Z1094 18)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z2878,Z4112,(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u34 Z1801 34),Z3335,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u79 Z752 79),Z2166,Z3789,(R u79 Z752 79)⟩,⟨(R u32 Z1187 32),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u81 Z3942 81),(R u32 Z1187 32)⟩,⟨(R u32 Z1502 32),(R (R (R Z2961 u89 89) u123 123) u125 125),Z4157,(R u32 Z1502 32)⟩,⟨(R Z1877 u33 33),Z3498,(R Z1877 u33 33),(R Z1877 u33 33)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
