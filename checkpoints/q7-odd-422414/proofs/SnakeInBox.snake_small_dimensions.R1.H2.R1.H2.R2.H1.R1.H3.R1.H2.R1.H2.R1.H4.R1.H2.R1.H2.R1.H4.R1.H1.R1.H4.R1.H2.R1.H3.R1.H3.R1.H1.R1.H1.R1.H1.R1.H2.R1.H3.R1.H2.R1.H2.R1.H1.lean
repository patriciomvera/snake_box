import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12416622741) (lf 8389369947) (lf 3293523)) (node (lf 118209782161559) (lf 139100906021037) (lf 1908841) (lf 3473791)) (node (lf 434217) (lf 12175328519691929477186) (lf 134156727894194) (lf 16912449571)) (node (lf 12684992683) (lf 133055538446547) (lf 3211535) (lf 133055269191766))) (node (node (lf 1400987) (lf 3825655849) (lf 1135028616360984732) (lf 3440993)) (node (lf 1286299) (lf 630857) (lf 59930564976683) (lf 16107307024)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 134706483601589) (lf 12214362166)) (node (lf 96768768688270) (lf 16443416725) (lf 3244331) (lf 1966309))) (node (node (lf 113811198713999) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 121508719763613) (lf 56630687883271) (lf 68726792478765) (lf 128653061865496)) (node (lf 11342766217) (lf 114363102478534) (lf 2072701) (lf 12483076154)) (node (lf 132503030800529) (lf 5973401673) (lf 3359035) (lf 16242311282))) (node (node (lf 3422740499) (lf 1548349) (lf 1892455) (lf 3252619)) (node (lf 2214830097) (lf 5973286921) (lf 132506789224625) (lf 128653330300956)) (node (lf 129205167038635) (lf 1728595) (lf 2072817) (lf 16912449603)) (node (lf 133053122248883) (lf 1117012018962432152) (lf 3227973) (lf 133053122248883)))) (node (node (node (lf 4764852231) (lf 31339772796967) (lf 6241820701) (lf 3424599)) (node (lf 31338296188951) (lf 4094107697) (lf 13282196222757233557544) (lf 85771570872336)) (node (lf 1482921) (lf 14698520779) (lf 68727597867123) (lf 113261375242286)) (node (lf 15906349229) (lf 7852466261) (lf 3162395) (lf 15369715802))) (node (node (lf 10537279629) (lf 66524279136281) (lf 6376087639) (lf 3162467)) (node (lf 14698127515) (lf 1745097) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 127005875314855) (lf 15906480331) (lf 66528306077785) (lf 12214640694)) (node (lf 3288719405) (lf 103366625961301253300994070) (lf 3506479) (lf 16644874360))) (node (node (lf 13892968591) (lf 32439015923739) (lf 128658297356515) (lf 3342701)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 139104396091627) (lf 138548666662936)) (node (lf 15637881001) (lf 1712209) (lf 68726792364093) (lf 16107651130)) (node (lf 32439284441139) (lf 8120901717) (lf 3506491) (lf 138554706460786))) (node (node (lf 5570453523) (lf 8389107771) (lf 1612345848116297766) (lf 3449251)) (node (lf 270361) (lf 14564335817) (lf 64329148555315) (lf 138548935098396)) (node (lf 15772115115) (lf 50033618214931) (lf 3187075) (lf 126457662455886)) (node (lf 4094074931) (lf 12765570287955625001034) (lf 3162439) (lf 4094074931)))) (node (node (node (lf 110511187435657) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3359067)) (node (lf 6789122479188201341064) (lf 175925887434800) (lf 136904835915945) (lf 102264245534736)) (node (lf 1876149) (lf 15772377291) (lf 68727597867093) (lf 15369355310)) (node (lf 26941189349391) (lf 14564368595) (lf 3178789) (lf 133055537627226))) (node (node (lf 43433863553039) (lf 8120639529) (lf 6241787937) (lf 3424615)) (node (lf 14698373275) (lf 1876181) (lf 129207851638955) (lf 102264782405656)) (node (lf 126456052383911) (lf 1695823) (lf 1693419988130267224) (lf 16107618358)) (node (lf 3288670225) (lf 119311441748119) (lf 3162419) (lf 16108011622))) (node (node (lf 82209907429036952849072140) (lf 1414162721943142426) (lf 827491) (lf 3391859)) (node (lf 87971266216078) (lf 126457663258823) (lf 139104127639725) (lf 102265050841116)) (node (lf 58827026571307) (lf 5436448785) (lf 1711436585126035516) (lf 13825065027)) (node (lf 92484965266054652776169490) (lf 8120901657) (lf 3408193) (lf 92484965266054652776169490))) (node (node (lf 1237015) (lf 4094074909) (lf 128108608643239) (lf 3375485)) (node (lf 10805780625) (lf 15638012041) (lf 1666395641519816754) (lf 13825064995)) (node (lf 4094009387) (lf 102158438020455122562727954) (lf 3326211) (lf 136353267253326)) (node (lf 7852204085) (lf 121510733439179) (lf 3244363) (lf 7852204085)))) (node (node (node (lf 1663117) (lf 101167352037526) (lf 121510733389981) (lf 3244381)) (node (lf 7969822190145161560200) (lf 581699) (lf 9150666052578913616040) (lf 119856431841296)) (node (lf 56628003282983) (lf 6241755211) (lf 112434676557187076642734132) (lf 133052584837166)) (node (lf 1360113478899384334) (lf 14832836821) (lf 3309861) (lf 15436914790))) (node (node (lf 11745239183) (lf 101717107875993) (lf 1585318752055590944) (lf 3309929)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 16712114361) (lf 12482797626)) (node (lf 97318524493969) (lf 118761685827734) (lf 3424567) (lf 16108044394))) (node (node (lf 7674638247921714299016) (lf 103366643826858) (lf 1876195) (lf 3178869)) (node (lf 10738647182) (lf 7047028807) (lf 16175177905) (lf 119857237147676)) (node (lf 102816082665643) (lf 132505178595529) (lf 16980353213) (lf 15704342595)) (node (lf 133602945179827) (lf 136903762043081) (lf 3522881) (lf 133602945179827))) (node (node (lf 47832446984211) (lf 8389107741) (lf 127558852821158) (lf 3359103)) (node (lf 352291) (lf 58829979623499) (lf 134706483716275) (lf 15435874339)) (node (lf 7315267629) (lf 133605361377491) (lf 3514795) (lf 15369683030)) (node (lf 12685058227) (lf 120410617757850) (lf 3490127) (lf 12685058227))))) (node (node (node (node (lf 2617319431) (lf 16443187381) (lf 6241869853) (lf 3342675)) (node (lf 14429905047) (lf 139100906021021) (lf 66527500755017) (lf 3506559)) (node (lf 434221) (lf 129206509478091) (lf 134156727763122) (lf 100067235512366)) (node (lf 15906218155) (lf 1744981) (lf 3490065) (lf 136353804124246))) (node (node (lf 1663131) (lf 3825655833) (lf 778331) (lf 3490145)) (node (lf 12550643867) (lf 696393) (lf 58830516477995) (lf 133050571571216)) (node (lf 88859811120682653817520134) (lf 7315496973) (lf 9298262528114529304756) (lf 113261912113206)) (node (lf 96768768655502) (lf 9003002018649834406036) (lf 3359023) (lf 16241279077))) (node (node (lf 1433743) (lf 1531963) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 8117288054694580748428) (lf 98531217785703672605851654) (lf 68726792233005) (lf 16107372568)) (node (lf 15637749927) (lf 114363102478478) (lf 68727329366109) (lf 15369453626)) (node (lf 1080961229026328744) (lf 8120901719) (lf 3391803) (lf 16644964472))) (node (node (lf 5570224147) (lf 4094124085) (lf 57731273482311) (lf 3375481)) (node (lf 270365) (lf 14027399367) (lf 16174948529) (lf 16107405340)) (node (lf 12550791339) (lf 50033618231379) (lf 2040049) (lf 117661569302606)) (node (lf 133053390684339) (lf 1117012018828214424) (lf 3260741) (lf 133053390684339)))) (node (node (node (lf 2617434119) (lf 1396146674501828646) (lf 8389369933) (lf 3490135)) (node (lf 48932092846101) (lf 4094107681) (lf 136905372803303) (lf 9663963152)) (node (lf 1876137) (lf 129207314800843) (lf 66528306159701) (lf 117659421818926)) (node (lf 15906218125) (lf 5973385237) (lf 3375389) (lf 126458467762266))) (node (node (lf 918828892453732493) (lf 3825639449) (lf 6376087631) (lf 3260771)) (node (lf 120409073885339) (lf 1876169) (lf 1630361895557480490) (lf 10200834072)) (node (lf 127005875364007) (lf 14832771277) (lf 66528306077753) (lf 15369420854)) (node (lf 3288719401) (lf 12617996333166656897046) (lf 3522863) (lf 16912449637))) (node (node (lf 1187857) (lf 1414163272303001642) (lf 133056343867619) (lf 3285391)) (node (lf 10805797015) (lf 127008023060679) (lf 132507057873101) (lf 10469269532)) (node (lf 15637749897) (lf 5436465229) (lf 1711436585663037532) (lf 133053390143546)) (node (lf 63225878454323) (lf 5973385241) (lf 3522875) (lf 138555109113976))) (node (node (lf 10182981059645284720658) (lf 68723570860085) (lf 1612345848116068390) (lf 3539321)) (node (lf 270353) (lf 15638077641) (lf 64329148424243) (lf 11677319203)) (node (lf 1053944579064430763) (lf 63227757748243) (lf 3195139) (lf 128656685744206)) (node (lf 7852171315) (lf 12765570287955625000986) (lf 3211591) (lf 7852171315)))) (node (node (node (lf 109962438246537) (lf 100617327796375) (lf 139103053766869) (lf 3391835)) (node (lf 7969714099905612644488) (lf 175925887434784) (lf 128108608430249) (lf 9664225296)) (node (lf 125356406571176) (lf 1053962173398221003) (lf 68727597867061) (lf 126455514972206)) (node (lf 25841409253391) (lf 14832804051) (lf 3195173) (lf 136354072559706))) (node (node (lf 43433863536647) (lf 8120639513) (lf 5973352481) (lf 3457383)) (node (lf 14698373275) (lf 125358554317000) (lf 129758144512202) (lf 10201096216)) (node (lf 1384489) (lf 44535523139655) (lf 1693419988130267192) (lf 133053121708086)) (node (lf 11215841098488869093392) (lf 118211661586583) (lf 3277107) (lf 133056342933606))) (node (node (lf 82209907429036952849072136) (lf 103916399583387) (lf 860261) (lf 3424627)) (node (lf 87971266216078) (lf 126458200129735) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 58827831877675) (lf 5436416017) (lf 16980549821) (lf 14362001475)) (node (lf 92487031301390908245950482) (lf 103972048106303450790821912) (lf 3440961) (lf 92487031301390908245950482))) (node (node (lf 30238247673875) (lf 8389107765) (lf 128108608413863) (lf 3391869)) (node (lf 88521223381137) (lf 1663051) (lf 1666395641519685682) (lf 14362001443)) (node (lf 3020251149) (lf 120410953392339) (lf 3350935) (lf 138552290541646)) (node (lf 4094074901) (lf 120960977617098) (lf 3342667) (lf 4094074901)))) (node (node (node (lf 1269903) (lf 100617260679318) (lf 139103053766813) (lf 3318163)) (node (lf 1269787) (lf 614467) (lf 1925227) (lf 9664503824)) (node (lf 56628540153895) (lf 6241787981) (lf 136905641320661) (lf 136351119769646)) (node (lf 1360112928808026126) (lf 16443449557) (lf 3326245) (lf 15704342629))) (node (node (lf 13892722831) (lf 136901614297257) (lf 1585318751787155488) (lf 3342697)) (node (lf 85837127663781805736280076) (lf 56630687948871) (lf 129207784521898) (lf 10201374744)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 136905641238745) (lf 113262180548666)) (node (lf 132503030849705) (lf 118211594469526) (lf 3473719) (lf 133056611369066))) (node (node (lf 7674638256168252850316) (lf 103366643826842) (lf 1908965) (lf 3277173)) (node (lf 10335993998) (lf 5973352521) (lf 132507057660081) (lf 10469810204)) (node (lf 11745468587) (lf 114912858284177) (lf 139104664395965) (lf 1966147)) (node (lf 133603213615283) (lf 119311441666201) (lf 3547567) (lf 133603213615283))) (node (node (lf 47832446984199) (lf 103916399665309) (lf 1044962122311188646) (lf 3383707)) (node (lf 417827) (lf 58829979639883) (lf 134706483585203) (lf 1966115)) (node (lf 7315365933) (lf 119861130461395) (lf 3547567) (lf 126458199326806)) (node (lf 12148170901) (lf 1810525) (lf 3539279) (lf 12148170901))))) (node (node (node (node (lf 1543626759) (lf 16443220149) (lf 68725718605853) (lf 3359063)) (node (lf 117659959230615) (lf 1135011022429913260) (lf 66527500754985) (lf 3539327)) (node (lf 10773348927599370633250) (lf 13893214411) (lf 133605831098546) (lf 102266258800686)) (node (lf 12685025453) (lf 7852433491) (lf 3277077) (lf 138552827412566))) (node (node (lf 1663147) (lf 8120639543) (lf 778327) (lf 3514795)) (node (lf 14698127515) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 100617059377319) (lf 14027432139) (lf 9298276040562678857908) (lf 117659958689846)) (node (lf 96218677297294) (lf 1761367) (lf 3408175) (lf 16242221170))) (node (node (lf 1695887) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 8117414157133615939732) (lf 98531217821732469624815622) (lf 13429720636300764741676) (lf 133051108442136)) (node (lf 12416589993) (lf 114363102445710) (lf 68727329366077) (lf 126456320278586)) (node (lf 1080961228892078224) (lf 5973401625) (lf 3440955) (lf 16913399932))) (node (node (lf 3422773267) (lf 4094124077) (lf 57731273482279) (lf 3408249)) (node (lf 2214797329) (lf 14564270279) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 129205167055019) (lf 63227757764691) (lf 16913465584) (lf 119860592590926)) (node (lf 1482805) (lf 1794139) (lf 3293509) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 1396146674501828630) (lf 6241755165) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 4094042145) (lf 132506789404873) (lf 95667175669776)) (node (lf 1482925) (lf 14698537163) (lf 66528306159669) (lf 119858445107246)) (node (lf 1433647) (lf 7852499029) (lf 3490077) (lf 128657491050586))) (node (node (lf 1171471) (lf 8120639541) (lf 6241853521) (lf 3309923)) (node (lf 1532059) (lf 1745101) (lf 130307900334283) (lf 95667712540696)) (node (lf 100067236446375) (lf 15906513101) (lf 66528305946681) (lf 126456051843126)) (node (lf 3288719377) (lf 12617996333166656798742) (lf 3211569) (lf 16913309820))) (node (node (lf 44532435656719) (lf 1414163272303001626) (lf 133056612303075) (lf 3482023)) (node (lf 10805797007) (lf 127008023109831) (lf 132507057873069) (lf 95667980976156)) (node (lf 1400875) (lf 5436465225) (lf 1711436585663037500) (lf 136351925076026)) (node (lf 32439284424723) (lf 8120901705) (lf 3350935) (lf 32439284424723))) (node (node (lf 117108525703317) (lf 68723570860077) (lf 1612345298024710182) (lf 3187075)) (node (lf 10805813401) (lf 15638143177) (lf 63228563054643) (lf 12214255651)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 3285391) (lf 16107814990)) (node (lf 4094107701) (lf 12765570287955624935450) (lf 3342663) (lf 4094107701)))) (node (node (node (lf 109962438312073) (lf 101167352135846) (lf 121510733455517) (lf 3440987)) (node (lf 7969822190145161576596) (lf 175925887369248) (lf 8855486620552901755048) (lf 113259361976336)) (node (lf 1368103) (lf 1679437) (lf 112434528969722038816768052) (lf 128654538260526)) (node (lf 1360113478899417126) (lf 16443416787) (lf 3227941) (lf 138553095848026))) (node (node (lf 1216014781417381894) (lf 101717107974297) (lf 1585318752055656528) (lf 3506535)) (node (lf 1286173) (lf 1630279) (lf 129758144512170) (lf 113259898847256)) (node (lf 3288670247) (lf 44535523106831) (lf 1693419988130136120) (lf 136351656640566)) (node (lf 97318524526737) (lf 118761685926086) (lf 3359031) (lf 136354877866086))) (node (node (lf 114910844690577) (lf 102816351084699) (lf 893029) (lf 3506547)) (node (lf 10738679958) (lf 1646665) (lf 9298240007367613317292) (lf 113260167282716)) (node (lf 58827831894059) (lf 132505178595533) (lf 16980484317) (lf 14630469699)) (node (lf 92487031319405306755432466) (lf 136903762043093) (lf 3473729) (lf 92487031319405306755432466))) (node (node (lf 47830433718279) (lf 4094009373) (lf 127008828350631) (lf 3416479)) (node (lf 88521156264080) (lf 50033081294923) (lf 1666395090623021106) (lf 14630469667)) (node (lf 4094042157) (lf 133605092925651) (lf 3449251) (lf 119861129461846)) (node (lf 7852236853) (lf 120960977617050) (lf 3359055) (lf 7852236853)))) (node (node (node (lf 1400975) (lf 1515577) (lf 1135028616763703500) (lf 3375457)) (node (lf 50031738724379) (lf 680003) (lf 59930565173323) (lf 126453501706256)) (node (lf 30239724199943) (lf 7315529805) (lf 136905641320629) (lf 138550143057966)) (node (lf 97318524477583) (lf 14564368533) (lf 3162407) (lf 15705350250))) (node (node (lf 11745239183) (lf 136901614297241) (lf 1859683) (lf 3391851)) (node (lf 103914654638221) (lf 47834057990151) (lf 1941613) (lf 15369175064)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 16711884985) (lf 117660227125306)) (node (lf 132503030849681) (lf 1777753) (lf 3506487) (lf 136355146301546))) (node (node (lf 5570207763) (lf 103366643761306) (lf 1941733) (lf 3309941)) (node (lf 1318945) (lf 7047094345) (lf 16175145169) (lf 15369207836)) (node (lf 129204361732267) (lf 132505178595473) (lf 3129438) (lf 16241279043)) (node (lf 133603213631667) (lf 136903762043033) (lf 3178821) (lf 133603213631667))) (node (node (lf 12282175639) (lf 139100906021045) (lf 127558852591782) (lf 3408255)) (node (lf 811043) (lf 12175256455500821782594) (lf 133605898215603) (lf 16241279011)) (node (lf 7315234829) (lf 133055269994707) (lf 3383707) (lf 128657222615126)) (node (lf 16443154611) (lf 6241869909) (lf 3162451) (lf 16443154611))))) (node (node (node (node (lf 2617368583) (lf 1499191) (lf 8389369941) (lf 3408215)) (node (lf 1253401) (lf 1135011022027194524) (lf 13282128667113555558440) (lf 83572547584016)) (node (lf 1417385) (lf 129207314784459) (lf 2007157) (lf 11677491246)) (node (lf 15906250925) (lf 6241853525) (lf 3375385) (lf 14630559834))) (node (node (lf 909820593553129612) (lf 66524279136297) (lf 778319) (lf 3539297)) (node (lf 12550643867) (lf 1679561) (lf 1630362445917470762) (lf 138548129792016)) (node (lf 127005338443943) (lf 14832738507) (lf 2039929) (lf 119858981978166)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3457327) (lf 16643981413))) (node (node (lf 13892968591) (lf 33539064422427) (lf 133606435250403) (lf 3309933)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 13429788191944442740780) (lf 136349643374616)) (node (lf 15637815465) (lf 113813011087502) (lf 68727329235005) (lf 128655343566906)) (node (lf 1466419) (lf 66526426882073) (lf 3473723) (lf 136355683172466))) (node (node (lf 5570256915) (lf 4094124061) (lf 1612345848116297798) (lf 3424633)) (node (lf 2214797329) (lf 15638012103) (lf 1990771) (lf 136349911810076)) (node (lf 15772016811) (lf 63228026216531) (lf 3162371) (lf 15369617486)) (node (lf 3825639475) (lf 51133398212635) (lf 3342661) (lf 3825639475)))) (node (node (node (lf 9740205152083657170950) (lf 1396146674501730326) (lf 8389369885) (lf 3211609)) (node (lf 119307817394325) (lf 3825606689) (lf 132506789404841) (lf 100065222246416)) (node (lf 1876141) (lf 15772278987) (lf 68727329415221) (lf 11677769774)) (node (lf 26941189349415) (lf 7852433429) (lf 3522845) (lf 16107913306))) (node (node (lf 43431850270727) (lf 3825541145) (lf 6241853473) (lf 3342691)) (node (lf 1794203) (lf 1876173) (lf 130307900137643) (lf 100065759117336)) (node (lf 126455515512999) (lf 15906611405) (lf 66527500640313) (lf 128655075131446)) (node (lf 3288702993) (lf 12617996332616565440534) (lf 3244337) (lf 128658296356966))) (node (node (lf 44533509398541) (lf 1414163272302936090) (lf 1876069) (lf 3359091)) (node (lf 10805764239) (lf 117661570236615) (lf 139104127639757) (lf 100066027552796)) (node (lf 32438747504683) (lf 5436465169) (lf 1711436585662906428) (lf 138550948364346)) (node (lf 63225878470707) (lf 5973286937) (lf 3375425) (lf 63225878470707))) (node (node (lf 116560313385109) (lf 68723570860061) (lf 128108608643271) (lf 3219847)) (node (lf 10805813393) (lf 14564270217) (lf 1666395641519816786) (lf 12482723875)) (node (lf 3288703019) (lf 102158438002440724053245970) (lf 3293443) (lf 133054732320846)) (node (lf 3825639445) (lf 12765570287405265141786) (lf 3162443) (lf 3825639445)))) (node (node (node (lf 1400973) (lf 101167352135830) (lf 139103053766861) (lf 3490139)) (node (lf 7969822190145161576584) (lf 175925618933792) (lf 9150634525732254580904) (lf 117657408552976)) (node (lf 30239724216359) (lf 5436448843) (lf 112434676543674628493180980) (lf 16107552814)) (node (lf 1360113478899417102) (lf 14295916693) (lf 3260709) (lf 15435874405))) (node (node (lf 1187983) (lf 136901614297269) (lf 1585318752055656480) (lf 3211625)) (node (lf 33537319477275) (lf 47834058006599) (lf 129758144315562) (lf 117657945423896)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 1693419987324829752) (lf 138550679928886)) (node (lf 132503030849709) (lf 118761685926038) (lf 3408183) (lf 138553901154406))) (node (node (lf 7674566190327676371080) (lf 846779546229620890) (lf 958565) (lf 3539315)) (node (lf 10738679950) (lf 5436416071) (lf 16175177937) (lf 117658213859356)) (node (lf 10994736874783114616866) (lf 114912858316945) (lf 16980484285) (lf 1876035)) (node (lf 102816619602099) (lf 119311441764505) (lf 3506497) (lf 102816619602099))) (node (node (lf 47832447000599) (lf 8389107757) (lf 127558852821190) (lf 3441021)) (node (lf 319523) (lf 58829174317131) (lf 134706483716307) (lf 1876003)) (node (lf 3288702989) (lf 133605361361107) (lf 3482023) (lf 14362124374)) (node (lf 12416622771) (lf 120960977551514) (lf 3457359) (lf 12416622771)))) (node (node (node (lf 1663119) (lf 3825655861) (lf 1135028616763637916) (lf 3408225)) (node (lf 1270064574820999186) (lf 811075) (lf 59930565173291) (lf 128652524994576)) (node (lf 56628540203047) (lf 5436448781) (lf 139104664576213) (lf 102266795671606)) (node (lf 96768768688294) (lf 16443482325) (lf 3326247) (lf 1966181))) (node (node (lf 13892722831) (lf 833265998702641304) (lf 63229100089443) (lf 3441003)) (node (lf 121506840682637) (lf 56630151012359) (lf 68726792478797) (lf 126454038577176)) (node (lf 12416524455) (lf 114912858300615) (lf 1121530463204868280) (lf 119859250413626)) (node (lf 132503030833297) (lf 5973401685) (lf 3522871) (lf 138554169589866))) (node (node (lf 1812127763) (lf 102816283967642) (lf 2007269) (lf 3342709)) (node (lf 2214830105) (lf 7047159881) (lf 16175145137) (lf 126454307012636)) (node (lf 12550774955) (lf 1080978823225868432) (lf 2072825) (lf 16643981379)) (node (lf 102266796671155) (lf 1117012018962530504) (lf 3195205) (lf 102266796671155))) (node (node (lf 14429659287) (lf 103916399599773) (lf 127008761233574) (lf 3441023)) (node (lf 368681) (lf 12175328513094859710530) (lf 134156727894226) (lf 16643981347)) (node (lf 11879686315) (lf 133055538430163) (lf 3293449) (lf 16107880534)) (node (lf 12685090997) (lf 6241869901) (lf 3277139) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda3e6c3790769 0xba415947cf884e 0xd1c17183428fa3 0x1f5615a84668fa7) (w 0x1afa3ebc07f076d 0x19ec2e747d987a2 0x1f0c1e886c28fb7 0x17662bd85d88fbb)) (q (w 0x199a3ecc7d90f69 0x174e2e987df8cd2 0xaca3f0c44708ed 0x19ec2d143db87b6) (w 0x1f9633486208fc7 0x14d421d87e78cce 0x1fae341855c8fd3 0x1fb62be86790ab9))) (q (q (w 0x19ec33147ef8cc6 0x1fce33d861c8fe3 0x157430e867b0cf1 0x17023fbc43b0feb) (w 0x1fe630e85c18cf6 0x4142f2861b0b31 0x14d23fec2a50ff7 0x15dc31947ff8fde)) (q (w 0x85a401c46d1003 0x1f6c2d14805827e 0x1fc63f885b48b47 0xfca403c07d042d) (w 0x1fbc29948098616 0x203610e82169017 0xfca407c1430931 0xc943e8481186f2)))) (q (q (q (w 0xd12409c3450fa3 0xd6c1594815803e 0x8c06b435786ae 0x206605783f6902f) (w 0x1f4c169481b861a 0x18942c1481d868e 0x207e0b281a48b07 0x962410c11f0329)) (q (w 0x100c371482383ba 0x15ec34248258f1e 0x99c37148278aba 0x108c21287749053) (w 0x204e40983469057 0x4a423e81490429 0x20be0aa8196905b 0x20c63ba82cd0f15))) (q (q (w 0x16442d8c66d0b61 0x36a0e9c10503a6 0x89410548338106 0xb9c2398496906b) (w 0x125e134829088e7 0xee2101c2030a49 0x77a41bc2e305d2 0x17042e7483983ee)) (q (w 0x1f461c887d09077 0x187a41ec12b08f1 0x36241fc6730cea 0x1fc06a484180fe) (w 0x1fc39248438e16 0x35a422c0d500fa 0x10c38148478092 0x212e021871c9093))))) (q (q (q (q (w 0x188a2bec57d0ce1 0x213e2eb884d8c4a 0x19342fb48518872 0x17e631285f890a7) (w 0x15d42dc45a98b52 0x19cc33a85d08aeb 0x184633d86108b73 0x15e42e448558c3a)) (q (w 0x216633a85c290af 0x165a42bc8570c2d 0x1ac08285850c96 0x1616166834080d7) (w 0x16fa42dc67f0ab9 0xf5c1ed4827904e 0x1c34024876487b7 0x217e022876490bb))) (q (q (w 0x664430c5770b4d 0x108c3ca45d58baa 0x219633d85b490c7 0x173a2e9c5d30a69) (w 0x21a6107886790ca 0x18222bcc5790b79 0x19ec302486b8cd2 0x1a02437c66310db)) (q (w 0x169e2ae85a70c9a 0x15ec2d548718332 0x1c9411287828b57 0x21d6095821a90e7) (w 0x1cd220bc4170565 0x187243bc7250786 0x19d4339487990da 0x21f611e821690f7)))) (q (q (q (w 0x2b443fc04501ad 0x220e02481a09103 0x165c0ea856d0b65 0x15b63bc811283ab) (w 0x44a2d9c5dd0549 0x15cc2cd48858f5a 0x7bc3fd4573820a 0xc341fb459b854a)) (q (w 0x221e02180d68ff7 0x1164444c45f0a01 0xfe41d983469117 0x96c0108258911b) (w 0x224600e825e911f 0xa52449c7e30c39 0x10c3844895909e 0x10c06d4897808a))) (q (q (w 0x36a44dc0ad1133 0x111c25a489d8092 0x228633d85f4913f 0x19d430948a38c3a) (w 0x229e095847c914b 0x94454c12b0349 0xd141a182d31157 0xd9c3c548ad808e)) (q (w 0x99c37448af8f66 0x1f6c33c48b184d2 0x1d2a3edc55d052a 0x1c72459c6e504ce) (w 0x13fa45ac6cd04f2 0x68245bc45908be 0x22ee02388b982c6 0x1c6a341c6250d05)))))) (q (q (q (q (q (w 0x12da45ec70b0786 0x135245fc1810312 0xd7a460c45d065a 0x14d2461c2a9055a) (w 0x55412748c58a12 0x6b414b48c784de 0x6b42ea82969193 0x232e1b083f88bab)) (q (w 0x193a329c6690ca5 0x3b406a48cd8cf6 0x902468c07f119f 0x195a120c107021a) (w 0x175434c46578af6 0x1d9442e803f023e 0x175601684270846 0xa4a42ec0c1050d))) (q (q (w 0x16da2dcc54f0b72 0x15f432748d38cea 0x134e22e84d28afb 0x193e0fb81ff04b5) (w 0xa4a46ac87b0cc9 0x20ec12648d78b9e 0x159a46cc2931077 0x42c888db8cda)) (q (w 0x5460a888dd820a 0x1a4246fc4810a65 0x14d2470c73b007e 0x19d432848e387a2) (w 0x23960aa819a8ca3 0xa52009c2ef0025 0x2177c1970b46 0x13ca2b3c5690ace)))) (q (q (q (w 0x1fc429b45698a12 0x19d42d245a3841e 0xe4c21045a58b86 0x88c11286c68fe3) (w 0x1d340aa871a91cf 0x23ae112870291d3 0x1c8a476c4270edd 0x109c3b848ef884e)) (q (w 0x23ce213877291e3 0x23d621184270ec9 0xaca47bc11f041d 0x47c0cd48f986b2) (w 0x15ee2bd85ca91f7 0x12ca2e5c5090a9d 0x8a447148fd8616 0x23fe08f846c91c7))) (q (q (w 0x19c2225c4590895 0x16ea480c24d0b82 0x8c25d45778aee 0x24042a749038042) (w 0x241618583469203 0x74483c01f0975 0x242e21287629213 0x12d2486c225052d)) (q (w 0x99c46c490f8992 0x104e209841691b3 0x242a20bc0af07f1 0x219c106490b884e) (w 0x1902489c2931223 0x6140d046418c9a 0x4f40d049158302 0x15de2bb8632922f))))) (q (q (q (q (w 0x18f2319c1cf0499 0x10fc255463d8cea 0x246e2bd824a9233 0x1cea48ec04511dd) (w 0x108c42f491f884e 0x1cfa42fc8f50662 0x108c3c549218846 0x249621387689247)) (q (w 0x17f2493c22511e1 0x24a62ee85fd8cda 0x1dca2f7c66d0bdd 0x6b4350492b8a12) (w 0xb42497c717125b 0x24c61dd83b705ca 0x18c2499c37907f1 0x201409749358cd2))) (q (q (w 0x24de1668346900b 0x24e60d0802101ad 0xd0a49dc3990565 0x195c27a493d8092) (w 0x195e108843f0b7e 0x71249fc32707e9 0x1f441dc4941821a 0x234e46986128fa3)) (q (w 0xaca4a1c1c70435 0x19d430349458726 0x25261e38534928f 0xd1a4a5c1670349) (w 0x4fc097494d8092 0x2546402821a929f 0xa9400088db0bb9 0x7240e688dc91b7)))) (q (q (q (w 0x255601b80d692a7 0x97a4abc1dd0435 0x10a4386495983ba 0x814143495b8e16) (w 0x1164224495d8ab6 0x257e213876a8893 0x10da4b0c4270e11 0xde41db4895912a)) (q (w 0x25961cf84fe92c7 0xa524b3c37707ea 0xa5a41dc2671076 0x4124b4c20d10ce) (w 0x5f43fe41d583aa 0x8b4118838f0646 0x2e405d854f0aa2 0x173c2c586710526))) (q (q (w 0xc8e49f83f882fb 0x1ffa1c7c1dd0a09 0x1fd421b493f8a12 0x25b6452867c92d7) (w 0x10044b7c55d07d2 0x234c10649718846 0x234e1b381cf07d6 0x11f24b9c2f511b5)) (q (w 0xfca4bac2eb05c6 0x25e61fa89778046 0xa4a4bdc2790525 0x2c412d45d38ba6) (w 0x1204283853092fb 0x10ea4bfc47709fe 0x236a4c0c3ad10f2 0x14d24c1c36906c6))))))) (q (q (q (q (q (q (w 0xeea4c2c4370516 0x10041f64987859a 0x245e48b81a49313 0x262e011801b0685) (w 0x153a4c6c67d0ab9 0x10da4c2c509130a 0x17ca42ac3eb10aa 0x417f85710b9a)) (q (w 0x17ce01f834485ff 0x20724c7c0f101b1 0x3c44c8c0d70046 0x7742804993807e) (w 0x265e1868342932b 0x12624ccc0a501ad 0x148428d8113099a 0x209e413820c9337))) (q (q (w 0x34601b80f101a1 0x228e21d88a3066d 0x15722bcc5790c15 0x132438e499d8d02) (w 0x1f9421b499f8e2e 0x100c4b547e58c12 0x268e0b489589343 0x2696094848f08f1)) (q (w 0x267a4d3c34d0875 0x26a64b5899f8802 0x182a4d5c3fb12d5 0xeb4341c55d0d06) (w 0x103c4b549ad8576 0x1c7414186cc935f 0x26324d8c4010806 0x26d633989b38cea)))) (q (q (q (w 0x10044b549b78a96 0x19cc33a867c9373 0x179e2f382a49377 0x22406e80950d59) (w 0x14d421b83ad043a 0x19d4332861f0c0e 0x1c74200854b0ce6 0x141c1cd851f0742)) (q (w 0x267e4cf84368113 0x1c433989470759 0x1c7420080890a96 0xeda044c5070a3e) (w 0x135c38b49478106 0x26fe0228343137b 0x1ab24e0c0810d59 0x271647189c380fe))) (q (q (w 0x36a2dac7f30b69 0x1141a347f3808a 0x270e1e889c2938f 0x225a4e4c2690e09) (w 0x3a44d449cb8662 0xef41eb86ad0856 0x37406a43d7876a 0x273e2b18716939b)) (q (w 0x26224e8c6250c15 0xd3406a89730136 0x10d4038807900f6 0x182c30b8623075a) (w 0x1fac4d4862501ba 0x1c3c37587070e06 0x132438e84010856 0x1542305c2bb0e2e))))) (q (q (q (q (w 0x1c14134855d1376 0x1c74200860b03ba 0xe0c28187170992 0x12f421582bb0112) (w 0x1c6c38588bd0c17 0x1c2416883d7139e 0xf5e389870d137e 0x1574128857b0d09)) (q (w 0xf5e20b83d684a3 0x26a61da830f05a1 0x182c4ddc30f0e11 0x12b427f851b0e36) (w 0x146c45e870d0e26 0xc4438584ad09fe 0x12b427f839b1352 0x17644bd43d787ae))) (q (q (w 0x37406b460b8c4e 0x16fe2ed85be937f 0x274e03b8229104d 0x26da4eac0e912d5) (w 0x147c38e85070802 0x2766137824c93af 0x11e409489c50e05 0x1c5c2668113091e)) (q (w 0x152c33986750cca 0xedc25e87110802 0x1c6c1cd85210a0e 0x13fc28f871d0a36) (w 0xb3a4e2c3d7088e 0x266c25d8477061e 0x266e22381070306 0x11dc15a88bd0111)))) (q (q (q (w 0x266c26a8113091e 0x1c344e2870b12b6 0x148438882ad097a 0x13fc28f851b0e36) (w 0x259a044c3d7088e 0x13fc1cf808912ee 0xed2044c3d7088e 0xfc34643d785a2)) (q (w 0xb4e169834092b7 0x1c5a4b3c0450685 0x2244bbc2b30996 0x4bc10a40898e22) (w 0x854084812e9337 0x2dc06286cc938b 0x2de06e82610136 0x18544cf855107d6))) (q (q (w 0x19ec334861d0ce2 0xaec1d386050c12 0x22f426b82d30e12 0xe5c1c9870b0ac6) (w 0x1c74159840106ea 0x1c4438b84c90996 0x1c4c0448361097a 0xaec4dd40c58846)) (q (w 0x181c2b188bd074e 0x10041f486130cea 0x1c2c38b84c90e3a 0xbcc19482b306ea) (w 0xd843888423018a 0x25da062c7130112 0x224062870d06ee 0x19b42ee40c58e22)))))) (q (q (q (q (q (w 0xeaa2eec2a50c52 0x11e24bbc62110d6 0x1402248c4910252 0xa924cfc51d03b2) (w 0xb3c23b45e18bc2 0x11dc407847e9377 0x170e4d985c2901f 0x81412d49b3849e)) (q (w 0x277600e834293b7 0x111c4efc30f0976 0xb3c096847e93c3 0x26ec247811303b2) (w 0x135c4f049e3888e 0xdd41ca850113c6 0x1c5c26684cb0566 0x31422380890e22))) (q (q (w 0x316134824a8113 0xfb24f1c7f50869 0x27964b980d50136 0x140a4f3c1430929) (w 0x10d24f4c51d03b2 0xc8a4f5c3ad10f2 0x179415249ed8042 0x14140fe852493df)) (q (w 0xd244f149f189fe 0x256e075895a93e7 0x27d61aa89dd096d 0x1c4415980890606) (w 0x28436649f78e2e 0xe9406e80e31086 0xef41f1896b1087 0x2c4f243e387ae)))) (q (q (q (w 0xd341b4836300e2 0x10d41d383ad08da 0x187430986090c62 0x37433d86750cd2) (w 0x25ac33c867d0cfe 0x1c3c37587070aba 0x184e45e82bb0846 0x27dc38483e30e16)) (q (w 0x10f438984230802 0x1c442a089cf13e2 0x19e62b0871c87c7 0x25ca1f1c71707c6) (w 0x120c005836906c6 0x119c2368337074e 0x19ec31a85f50c0a 0x27ac311861d0c4a))) (q (q (w 0x12da2fac2bb086a 0xacc183808913da 0xf8e1f1870d0e22 0xdc4302c9290549) (w 0x19ee10687028c6b 0xfe230bc6250c2d 0x944382467d8166 0x53404d892984aa)) (q (w 0x27960e384b707f2 0x184a2e1c5c30499 0x184e38587130802 0x225e051889701ad) (w 0x10d24f6c34905a5 0x5341a4824b0ff2 0xc3c3fcc4b705a6 0x10da4fbc70504d2))))) (q (q (q (q (w 0x5a412e460b8c16 0x27dc05188970182 0x15040e38089083e 0x38c4dc441f8e12) (w 0x3a44dc48978d9a 0x225c03689f78d5a 0x100445e841f0746 0x273c1f182ad0c26)) (q (w 0x13fc21e850307ca 0x107e2b087168747 0xe8e1d188978e3a 0x12d44fcc0250965) (w 0x1204332853093f7 0x70433984e50cea 0x5b40bd81130a9e 0x179430d8647098a))) (q (q (w 0xd2c1a782a50d1a 0x1c5c2fa8349069a 0x1c1c38489fb087a 0x126c388870f0dd6) (w 0x2dc2a745e58802 0x185433b84371312 0x27ea05bc4010c42 0xbcc4f644f989f2)) (q (w 0x100431080b7086a 0x85c03e86ac8beb 0x14d410e88eb0466 0x13e42fa86690cce) (w 0x1c7445e89d70bca 0x148428f83a1073e 0xe0c04483a30a0e 0x1c4c4e7871b07c6)))) (q (q (q (w 0x3ac4dc43a38e16 0x1c241f089930d1a 0x10f444b83bd0c26 0xf8c1d1839b09fe) (w 0x172406243a3939e 0xf4421a86230c4a 0xd0c1a4807f0d5a 0x5340b4801d0e0a)) (q (w 0xf5c1db89a9096e 0x71c4e7871b0112 0xf6c4fb40c58a06 0xab438880c5077a) (w 0x3161d1840107c6 0xf8647582331381 0xbcc1a4895b0685 0x188405b8435086e))) (q (q (w 0xf8429a86670cd2 0xe7c1eb83b71386 0x314283839b0742 0x273c38d83e30802) (w 0x18d205bc8970746 0xcdc03184830696 0x17dc1d683a708ce 0x19a432686090c62)) (q (w 0x157415d867f0d02 0x1c1c4f282f3018b 0x1c341c184e70e1e 0x9543fc87048743) (w 0x105425b83f9116a 0x1c24404830b07f6 0x22f438b85610742 0x13fc281843d038e)))))))) (q (q (q (q (q (q (q (w 0x273c38d83e30112 0x1c2c05b870d0e26 0x1c3c38380c484ab 0x1c6c1f1838309ce) (w 0x2dc38982f3139e 0x71c0a68928818b 0x31421e8505096a 0x202404d8709117a)) (q (w 0x9541cf83f307ea 0x1c344e783e30112 0xfca062c70b016e 0x3141eb83990622) (w 0x3161f180b70e1a 0x31412ac30b082d 0x1c3205bc0b70e1a 0x2dc4b0842304aa))) (q (q (w 0x3163fa8438816f 0x9562ae896d07d5 0x26ec45e84810a61 0xb341da43838e36) (w 0x227c22389f88743 0x97a05bc089016e 0x6c06c43a3815a 0x8cc2e943e381aa)) (q (w 0x13e615a833a882f 0x11ca290c45f0a45 0x117c101447388b6 0x148e22f85248407) (w 0x126224ac45b0929 0x117426a449988b6 0x55e07c815689ab 0x145a243c453090d)))) (q (q (q (w 0xa64162451788ae 0xc0614d8300858b 0x122217ec29b05f9 0x115c28c448988a6) (w 0x145622b85148a33 0x131a0e8c0fb03a1 0x115426244c788aa 0xdc614e8370898b)) (q (w 0xdba1b6c29d06d9 0x3dc091436f853a 0x48607b81208247 0x110a161c2990585) (w 0x3f4220444381fa 0x111607e84448883 0x2622292c0431295 0x3ec0e945e58846))) (q (q (w 0xbfe14d82fe83a7 0x26020a8c0f902a1 0xa6c4b945f5884a 0x182621388a28bef) (w 0x260a309c4231371 0x10944f54615853a 0x188e21188548c43 0x22b7c56f0001)) (q (w 0x15ac00045718ae2 0x15ae2c881048003 0x4122c8c5930209 0x165c08245938b2a) (w 0x4162cc81048b2b 0xa922cbc5df0549 0x1a142ae42a58bc6 0x1636312858c8abb))))) (q (q (q (q (w 0x18a22c7c5db0b1d 0x19b42f445998cda 0x162633685888bb7 0x22cec66d0b39) (w 0x19bc2c840018cde 0x165e33785968b23 0x17822c9c6610b25 0x192c31545df8cc2)) (q (w 0x165632585948bc3 0x15fa152c64b0549 0x186c300457f8c36 0x15be30d856e8bc7) (w 0x167a2f4c61b13dd 0x17342b8459f8b9a 0x110e14f84428ae3 0x1112220c29f0881))) (q (q (w 0x11442214445853e 0x110622884408887 0x1132222c4510889 0x50c239444d88b2) (w 0x173621488d288e7 0x2762300c2b50681 0x99c149461b813a 0x120c24287fc8c4b)) (q (w 0x18ae0c082868c53 0xd12318c7ed0b9d 0x45410c4635808a 0x2c418483f68c97) (w 0x19861c989648c9b 0xe5628083950a09 0x15ca332c0a304b5 0xadc46d466784ee)))) (q (q (q (w 0x18c414b4669857a 0x19be1b085028cdb 0x2032339c07101a5 0x2ac3824675838e) (w 0x25ec14986cd04d2 0x26c1b083f48cef 0xbc15f833a8cff 0xafe4da854e805f)) (q (w 0x1352340c6310525 0x1dc1d546858306 0x17de15b85f68d1b 0x17a431c47f9857a) (w 0x13142f486469013 0x121a42ac17b101b 0x23aa451c5910c6e 0x173c33b821d100e))) (q (q (w 0x1c406c46778fda 0x26c03880d491a7 0x252e17983f29253 0x1f6a4b2c361076d) (w 0xbec4b7496d84d2 0x25ce388811292df 0xe9c1f483330869 0x1fac43588a5109a)) (q (w 0xb124c0c85b131a 0x4ec24342c58012 0x26263ff85311307 0x25bc4c9c3610fad) (w 0x26e642184389353 0xd8425982f307d1 0x19224e0c0b7088e 0x17ac16246498ae6)))))) (q (q (q (q (q (w 0x10b42cb8339066e 0x3a414949c3879a 0x276643d854a93af 0x1ab24f2c509136d) (w 0xdfc1da49eb9086 0x153c0bd84c493db 0x191426249ef8a96 0x153c1a58854898b)) (q (w 0x210c28484390a96 0x1c1c38785610e3a 0x22f44c6887b0e2e 0xf4435683c9079a) (w 0x123423b46458e36 0x26a432248438596 0xef445e83d10d5a 0x191638d87eb109a))) (q (q (w 0x26162b089850e39 0x21343ef887b0c8a 0x1c6c3f5885b131a 0x3a44f546458e2e) (w 0x1914200867893d7 0x1fc1dc46458e2e 0x210e223884293ef 0x2221b7c06706dd)) (q (w 0x69c14b49f99086 0x17941b783e893fb 0xce4162833686df 0x11141998466858b) (w 0x17a42ff862d06de 0x10e4294834b054a 0x229443d884d0a96 0x216c4c687eb126a)))) (q (q (q (w 0x1c3c25e89f90e26 0x26a438a87190e0e 0xf0c1e483d10d5a 0x13922f2c3bd079a) (w 0x119c240852f13fa 0x1c4c1a484678666 0x229442689c10872 0x1fac4b885d9126a)) (q (w 0xd842ae885b131a 0x17a43168445016e 0x2dc1ba82b3062a 0x1c64383870f0e22) (w 0xf4435689a90e2a 0x17941de83cd0792 0x17fc233836e9383 0x10e41a4834b054a))) (q (q (w 0x176449a88a5109a 0x157442d898d0fd6 0x210c4fd8713087a 0x26a438a85e51382) (w 0xef438c87070e1e 0x1ab41e483c3079a 0x158438e89eb07a2 0x191438d88bd0e2e)) (q (w 0x119e4f5896a86df 0x111c4f845e586de 0x11b400585669353 0x16cc3168445075a) (w 0x213421a834b0bd2 0x216c3f5886b126a 0xaec4c0836306d2 0xb544d487131383))))) (q (q (q (q (w 0x126c26480890552 0x1bac383870f0e22 0xd8438b86450e32 0xdbc2f2870b1302) (w 0xeb4002833c93f3 0xd2c30a89fd857a 0x17e44268435069a 0xbec42d87eb10d6)) (q (w 0x1bac38789f90e2a 0xdbc2f2870b1302 0x2704223871293f3 0x126c05b82d513f6) (w 0x1c6437587070e1e 0x159a4e0c98106c2 0xd341a585b313fa 0x21ac2fc884d086a))) (q (q (w 0x1c5417d885b0fd6 0xda41b189f91382 0x1c3c2f2870b1302 0xdbc32286eb0e0e) (w 0xda622384b286c7 0xd8e1b18401112d 0xdbe29b81f10a2d 0x14c22f2c9eb0875)) (q (w 0x2041dc436f86de 0xfec4bc870c8c8b 0x216c43583a706c2 0xc6419b49818576) (w 0x142b849c18636 0xd8c4c049f98676 0x1ffa4c0c8bd0e16 0x121c080813b0a2e)))) (q (q (q (w 0x17a431b865d06de 0x40642d87df0b2e 0xe9c1d6806306e1 0x1964240836e93fb) (w 0x1c4c221859908ee 0x294069436f887a 0xdc44fc86028cb3 0x18e1d383ad00c6)) (q (w 0x111c38a894b0949 0x216c3ef836112fe 0x1c64386898d0c7a 0x12343f04371856a) (w 0x129438a46038112 0x27f415a83330c06 0x16cc31685fd0886 0x1c1c387834d0bd2))) (q (q (w 0x252e38c84bd0e26 0x35c4bfc01f07ed 0x252c21d80dd014a 0xd342f4494b8e1a) (w 0xa2c13b843b020a 0x24fc2a68231045a 0x101c366894b0a12 0x158438e840f0816)) (q (w 0x1bac383870f097a 0x1c2c1fd83630e36 0x216c4358981117a 0x21344c6887b0c7a) (w 0xadc031494b8fd6 0x2941fa4063869a 0x26224ffc36113f3 0x25ca4c4c85b0fbe))))))) (q (q (q (q (q (q (w 0x85c247816d03b2 0x87447584e5020a 0xa5414981a7026e 0x1c44c485130a8e) (w 0xd2421889ff0756 0x17641fd86eb0e1e 0x1c4c42d886b0aba 0x1962475c40f0d9a)) (q (w 0x196603880dd005a 0xbcc4b9c0a507ed 0xeac32c833913ff 0x10ec4c4854306e2) (w 0x110c4fe86cd11d6 0x18dc31685fd081e 0x165c2f485b30202 0x213438983fb0e1e))) (q (q (w 0x17e4031870d0e32 0x1bac42d886b0fd6 0xdc41d540638e0e 0xce415a865906de) (w 0xc644e086cd0876 0x102c20683210636 0x1c4c1fd870d00c6 0x17e442d87df10d6)) (q (w 0x2622031c7eb109a 0xcea080c5970c6e 0xadc21d83ad0cb2 0x14243668101069a) (w 0x158438e840f0816 0x1c6c383870f00c6 0x22f438583630e1a 0x17e442d886b1302)))) (q (q (q (w 0x18e4a587eb109a 0x18e03184070cf1 0xa921b7c60513f9 0xd842ff80b705aa) (w 0x1c1c38783a713fa 0xddc05b42a58e32 0x14d21b8c7110566 0x10422ffc5311306)) (q (w 0x1c5a208c5df0c32 0x1a41b6406380c6 0x12ca1b6c4f109de 0x179230cc4cb060e) (w 0x1c3c2848101069a 0x11843f5884d0e0e 0x17961bc89788203 0xfec38d81010e32))) (q (q (w 0x102c1b1870d00c6 0x5e414a4101880e 0x8b408282770a9a 0x10c6375870f0862) (w 0x118c21f8301066d 0x17c42fe843106da 0x120c2ef85e90b66 0x24fc2848531090a)) (q (w 0x15742ec87070e1e 0x21ec42d87df0ca6 0x102c3f585f9131a 0xde44fc4301880e) (w 0x10c620786cd07f6 0x1c6c08083010e25 0x18c2188719074a 0x1c5c33c83630e1a))))) (q (q (q (q (w 0x1c3c4ff89c28203 0xfec1e483a50e0e 0x10c618889728603 0xfec180843f0e2a) (w 0x103c366840b0e1a 0x1fac32985f906da 0x14242d985fd10b6 0xe94383870f0816)) (q (w 0x40444b83c9079a 0x4061b180630e36 0xc0619083190949 0x18c2f281010e31) (w 0x18e1b1870d07f6 0x1f7c43d884d1309 0x1c6c42d898d0fd6 0x228a080c0630e2e))) (q (q (w 0x5ec0f6813b05aa 0x153c29885350706 0x1c6c375870f0a96 0xc1c1b843218e26) (w 0x1f84301848d06d2 0xad428882a486e3 0x1c6c22383710642 0x1c4c38c870b0e1a)) (q (w 0x7b42b942a58e2e 0x14c409d863b0982 0x1ffc4c4854b0a9e 0x263443d885b0fbe) (w 0x14dc09c829083db 0x151426081050462 0x110c4fe8333094a 0x17a42d9862d0bfa)))) (q (q (q (w 0x1c540f685130a22 0x1bac383870f054a 0x1c2c1b1871b0662 0x21ac2ae85d90202) (w 0x21ec31e885b0fbe 0x10d41a5834d131a 0x7b603187eb109a 0x21ec3ff828b0a9d)) (q (w 0x14441b742a5931a 0x1c3c0f682bb054a 0x1c2c1b1871b0e0e 0x216c435896b0202) (w 0x213421a834b069a 0x40644b80630fd6 0x406080806308cd 0x7b62a7883f086d))) (q (q (w 0xc86149884f086d 0x1c1413781cf1201 0x26c05480b30d9a 0x204188870307f2) (w 0xf4435683bd076e 0x15f41b6436f8a12 0x191c2fe844113de 0xdc62f485b30c5a)) (q (w 0xc5415982cb13ed 0x126c1b7837306e2 0xef4383870f0e22 0x1c341e483c3079a) (w 0x118428483d10d5a 0x1ab41de87d686df 0x96c4e4437187a2 0xd8427981c70cee)))))) (q (q (q (q (q (w 0x14241e886ad06e2 0x10cc130885b0ca6 0x17f41b6849d058a 0x12fc2cb85b30bd6) (w 0x21ec2fc854b0a9e 0x216c4c687eb0ca6 0x1c3c230836f0e2a 0xf0c1e6870d0e0e)) (q (w 0xb1638c85090792 0xdbe2f4864713dd 0x126c1b7834b1371 0xf241e687070e1e) (w 0xdbe28483d10d5a 0x10fc25f860506d9 0x21342a5836f0e2a 0x26343f5865310f6))) (q (q (w 0x1424162871310b6 0xf34383870f0e32 0xdc2162c3c90786 0x22f403182c506f2) (w 0x1c6c08083630e1a 0xfda031c7170cf2 0xb9c23c41018622 0x25dc21b42c588fe)) (q (w 0x9740fc81e086c7 0x9721b8c25f06df 0x29c12e4383804a 0xd841d3443382d2) (w 0x119e296854e88c7 0x179a25fc1dd0429 0x1054159457d8816 0xcbc34244198832)))) (q (q (q (w 0x55a2efc4b30976 0x11e20abc5930b42 0x7dc0f145a1825a 0x13e22f2c21b0432) (w 0x13e606d83b9005a 0xaca2f5c4cb0965 0xa4a1eac3d907aa 0x9a414a43d984d2)) (q (w 0x216c32984ee8be3 0x148610285208c07 0x12e2302c9eb0871 0x9a444a464785e6) (w 0x19de19582b28cb3 0x18a33cc1dd04b5 0x17742224063939e 0x1bae1bd84fe8d0b))) (q (q (w 0x15aa381c1dd1335 0x1802387c4450b32 0x3bc06b460185e6 0x18041f447d7807e) (w 0x18064368611074e 0x185c1d5892907d5 0x11da44bc0dd13a2 0x225c4b548eb859a)) (q (w 0xb0a44bc3670fd6 0x15c417f85ed0542 0xfa41f5800d00be 0x1ff2150c3ab074e) (w 0x16442d642ff826a 0xbcc4e345ad8366 0x17b61da836107d2 0x18442f6833f0965))))) (q (q (q (q (w 0x18c38484390c3a 0x12f44ec433f8692 0xd2421c833f0c3e 0x17b61e2868c867f) (w 0x187e16688150b09 0x1b34346c0a101ad 0x240606e895b01c6 0xb0a4a5c3490189)) (q (w 0xb0e1d583a7001a 0x278a150c3670541 0x142419f4973877a 0x18c30f8708867f) (w 0x27b401d88c292ef 0x18c3848973059a 0x24da4b9c9770692 0x18c3848973061e))) (q (q (w 0x18c4ef870892e7 0xd2430249818896 0x25cc3f5884d1302 0x27ac4a589768c0b) (w 0x17ae18185ea92e7 0x25ac1de833f13bd 0x27ac38e89730896 0x1c2438686050ac2)) (q (w 0x273c38d871900c6 0xc2c0228936867f 0x181619f80630e12 0x25ce25989bd13bd) (w 0xcfc18586050896 0x10da19fc0630e12 0xd9c300861d1202 0xfda300c0630e12)))) (q (q (q (w 0x7b2302c30b1316 0x1c74284895b116a 0xb2430284130832 0x1c3418583410686) (w 0x1c2438c87110c02 0x7b64f9870b00c6 0x225c386830b12e5 0x1c2c45e81ed0896)) (q (w 0x1c640318709067e 0x203a0f6c9cf0e36 0x23ac30f84dd05d6 0x25aa164c711059a) (w 0xcfe03187091202 0xcfa1a0c7e7086d 0x18c38482c9117a 0xb260f6844d139e))) (q (q (w 0x9a40e3888f0e09 0x14242a784f104c2 0x19c438b85610e3a 0x10fc42d86530fda) (w 0x7b438a82c90e26 0x7b638c89cf0e36 0x46e242811b08d1 0x2da0f3c1e703a5)) (q (w 0xc3c1a142c9858e 0x17a432e8514867f 0x1816193893a8c03 0x234a32ec48108f9) (w 0xe24300470581ba 0x1f9e2a8854b03ea 0x23e2164c2c90769 0x27d4159435586aa))))))))) (q (q (q (q (q (q (q (q (w 0xb241ba87110112 0xb264e7871a8113 0x1c441598375016d 0xa9c15683de816f) (w 0x205e40b834687bf 0x25aa44bc4bd09c9 0x262c06b48b5877a 0x22d447cc0dd12b6)) (q (w 0xef44f980630e12 0x187c1ba8354916b 0x24ee38889018742 0x2da4adc2c70c69) (w 0x256a044c0890606 0x22604480b786b2 0x2041f081c70cf5 0xd661db850500e2))) (q (q (w 0xdd4159830512cd 0xf441a486ad06b2 0x112438884370872 0x1fb430e885b0aea) (w 0x18c384893b0112 0x18c38480b713d6 0x1c2447c896a8113 0x27cc29388bd00c6)) (q (w 0x22d40448527117a 0x226164871703da 0x14da05bc3271289 0x184415041ed8fde) (w 0xa8621b861d10da 0x1c22164c3c30875 0x1b3405280630ff6 0x1c74200840f0e1a)))) (q (q (q (w 0xdfa031c08907f6 0x107c03140898722 0x11dc176880e80c7 0xd664e88654864f) (w 0x4b21f0c36112f1 0xcb4159441f827a 0x19561b383aa865b 0x1f5a33dc367074d)) (q (w 0x14242e946ad8142 0x1c4625e89b68d9b 0x36238ec857049d 0x2741f547ef80fa) (w 0x1b3c4d08726901f 0x1cda42bc0a1015e 0x3bc2b086cf081e 0x1fdc1a7868f0e62))) (q (q (w 0x7c18680d70e46 0x25ac42b83fb07ee 0x98412e871e90af 0x1cdc2b08730916b) (w 0x215c3938613117b 0xc3444680da90af 0x1c9c39280af111b 0x24744778423084a)) (q (w 0x12dc26c81a091f3 0x196620086589277 0x97242bc8f910ad 0x174035494582c6) (w 0x5dc045838b03de 0x2ec05c83eb026e 0x163c3088293052a 0x99c313861d0bb2))))) (q (q (q (q (w 0x1abc4c983ea80bb 0x21dc0be83d10c22 0x15842b187370e6a 0x17421c82db0e62) (w 0x99c2018857077a 0x2bc367871f0e4e 0x1c8404d80a1015a 0x17647c87290dda)) (q (w 0x5dc18f838b0b35 0x1ae05d80b9026e 0x1a32045c5610e6d 0x1a3c3678177806e) (w 0x5f606e80eb01c6 0xc7e14a85f11169 0x65a1c5c5630e61 0x17642d5831f029a))) (q (q (w 0x10041fb8726863f 0x99c3ed458f87f6 0x182e207860a8b37 0x225613c840f1129) (w 0x10e245ac2330e69 0x5f418f86270b1e 0x163e03f86ae863f 0x2474016831f1179)) (q (w 0xd3c0d6801b003e 0xdc34780450e46 0x21442f8431f9092 0xf442c748498802) (w 0x1722c7c73510ee 0x111c25d405d82fa 0x22f6318849690a3 0x97a47cc26f0aa1)))) (q (q (q (w 0xe2c2c7491d82d2 0x35c06e80db10ae 0x25aa02ec31f00ba 0x1940e9431f87a2) (w 0xf44119832083a7 0x8b413982928643 0x6a40d5856a8717 0x98c11582928b1f)) (q (w 0x6a40d5810490af 0x25ce0fc825e92cf 0x1cac089497784ba 0x260e28484ee9303) (w 0x188a0cec19d083d 0xe4427f441f8806 0xa0c12e46238736 0x188e2238622930b))) (q (q (w 0xdea4c4c1b70341 0x4c40d249938722 0x1241a2499b922e 0xbde17b84a89343) (w 0xfd2463c09d118d 0xe641fa49b98826 0x4542d149bd8566 0x168e23b847f0902)) (q (w 0x6922bbc57708d9 0x69c41d49c3822a 0x88c489483b81ba 0x27260fc82869227) (w 0x71c48949cf830a 0x276612e825f04c2 0x277e0d2821304bd 0xa5a4b4c22312d1)))))) (q (q (q (q (q (w 0xe4c33b49e390d2 0xb8c33bc3f907ee 0x13fc0fe81de93d7 0x844cd49ed8a0a) (w 0x27ce01081a493df 0x15323e8c7d10689 0x21a414949f58982 0x27de133822310d3)) (q (w 0x844a682cd1335 0x35a4fcc0d70046 0x10c47a89ff815e 0x13fc0fe85049403) (w 0x77c2824a0386f2 0x2362501c3791406 0x86c10c81c7043a 0x28160b1837091b3))) (q (q (w 0x1c403f89690d69 0x6940d3802101b6 0x109421387630346 0x73c0218a0101ba) (w 0xb944de4a0791da 0x26f61dd83b70646 0x281c39d80b11409 0x281e10388f5084e)) (q (w 0x24cc00f80250349 0x109c3b188f5140e 0x2bc47a4a07884a 0x23c449388c49413) (w 0x83c43385f0918b 0xf540d08927034e 0xec41fc8323004a 0x109421387630ece)))) (q (q (q (w 0x45450080dd11ea 0x10c06d8071140e 0x11d422448679412 0xf62505ca030f9a) (w 0x283606e8563124e 0x231647883d11189 0x84443285cf1419 0x219c50588ed039e)) (q (w 0x4541038a0111ea 0x10c06d8071140e 0x1cec21287631412 0x219e213876d084e) (w 0x37407789f70da9 0xa5c0d381a09417 0xfdc43280250b9e 0x3d4111841b041e))) (q (q (w 0x281c08a8a0101ba 0x36c03f86b500e2 0x10943b18a090086 0x219c3b988f5084e) (w 0x1fc35a873b1416 0x36c03884250ec6 0x282450381150086 0xaa433c4271402)) (q (w 0x9c1978187017e 0x59c25b81a107ee 0x1cec50588670622 0x281c08a8a0111ea) (w 0x36c03f86b500e2 0x10943b18a090086 0x58c4ec402b884e 0x1c403f86b50056))))) (q (q (q (q (w 0x1d8c504804301b6 0x280406e8425084e 0x2fe02188328057 0x1d8c01588ef1412) (w 0x862015c425084e 0x1de433b48678256 0x21a647388688cef 0x12406d83b307f1)) (q (w 0xb8c33b830d129a 0x1094186894d127a 0x36a33bc0af0056 0x280601580490046) (w 0x1cfc04d81c71075 0x68405086d9015a 0x12406d802101b2 0x20ee21186770056))) (q (q (w 0x8d408981b70f1d 0x15441d821701ea 0x8448b899b0342 0x253449e82cd0142) (w 0x12406c80db1402 0x19dc3c484250eea 0x266a41dc02b0846 0xd141a182cd004a)) (q (w 0x281e28287909403 0x1c44b481c7039e 0x1cfc393807f0d72 0xecc0b3844902c6) (w 0x20c4cd8025129a 0x1dd441d802b0092 0x37421284230cee 0x88c4f14a0b834e)))) (q (q (q (w 0x694506c11513c7 0x282c166894d004a 0x1ae40388049034e 0x20ec041872700fe) (w 0x108c33b84250eea 0x281a505c0dd0056 0x16ec400846d087e 0x1ae40388223041e)) (q (w 0x1e3408a872700fe 0x11241d98831056a 0x4c408481df02ce 0x684012894d059a) (w 0x282c45d80490346 0x1dd441d80830056 0x4c621284230cee 0x15de21f85770421))) (q (q (w 0x20ec041813113f1 0xac02486770eea 0x205a015c4250846 0x23d41668131808a) (w 0x50c09646779056 0x1a6240bc47708fe 0x20ee0d6878f06ba 0x1fc42fc85f01b1)) (q (w 0x27e641582230d72 0x28439f89f70db1 0x1c403f80ad0d72 0x17562ea80d901ae) (w 0x1fc2ea80e90d71 0x20ac08f89f910be 0x19dc491802b0e1a 0x20ac041885e8bab))))))) (q (q (q (q (q (q (w 0x19dc2ea87268cef 0x38414a45d58846 0x10f4255467784ce 0x27de19784d490bf) (w 0x1cea2d2c5a50495 0x27e60e381cf04be 0x25a2503ca0901a9 0x39c47689f9035a)) (q (w 0x7c00e86951266 0x1fc02e86b5006e 0x282450380710106 0x175401587630e12) (w 0x11fa384c427084a 0x1143844969859a 0xd1c4f583428e13 0x1c244ff85d493d7))) (q (q (w 0x1c2616582b28bab 0x85a4fcc2cd102d 0x4bc084813f03c6 0x99c127412f8bca) (w 0x218441d8194940f 0x108c015870d0b8e 0x26c3c68155140e 0x20ee01584230e1a)) (q (w 0x281e25b84d70f1d 0xd1c418811f1076 0x8c01083a51316 0x1cfc05086d90e1a) (w 0x2b401580af0846 0x20ec08a88d89063 0x26c06e898b140e 0x28436c80230042)))) (q (q (q (w 0x20c439380ad0e7e 0x108c2ea80cb015e 0x20ee21f84ee9063 0xd7a46cc4bd096d) (w 0x19442794a078656 0x283e2d581949417 0x1ae2508c4230d31 0x108c3864a138846)) (q (w 0x285e0e7820a942b 0x116422d88eb0f31 0x276606e89d89433 0x285250dc4230e4d) (w 0x1f444c34a158056 0x1e3a3e8c2cd126e 0x20c406d4a1d8846 0xa7c22888dc943f))) (q (q (w 0x2886166847c91bb 0x285408a811f1246 0x288c0d689e29447 0x3741ae84dd1422) (w 0x248226eca150baa 0x21a4130826904ba 0xb340128923023e 0x218c26e83450686)) (q (w 0x1fc50985610ac6 0x285450e8a1f00e2 0x20cc2ea80dd1436 0x20c444644dd9062) (w 0x109c3b344dd89ba 0x137450480da9063 0xef416587cc90c7 0x141c1cf85350566))))) (q (q (q (q (w 0x249c10681c70a06 0x23bc038883111e2 0x23d419183f50106 0x175443180cb09ba) (w 0x140c41c853e90d3 0x11bc16582b3073e 0x1f7c43483d50f9a 0x12ac321863f0b7e)) (q (w 0x20c4501843d0892 0xbcc19183f50106 0xac4b081550486 0x32c1fc831112be) (w 0x137447a88630baa 0x190e21386b48c7f 0x2164125826f0dc5 0x158c111820d0b6e))) (q (q (w 0xb2c4dc841911e6 0x1754065807111ea 0x25840aa807f0c86 0x23bc47681cf0056) (w 0xf541da88630106 0x15da41cc4dd1062 0xad441c8925023e 0xac4b083d5076a)) (q (w 0x23b40e780711062 0x1374431808311de 0x26e446288f28aef 0x205a41cc83111ea) (w 0x10fc49288390596 0x219432086630956 0x15dc493820d0b76 0x18fc476844d039e)))) (q (q (q (w 0x1c4015896102aa 0x1fc321808311de 0x257c179832307ea 0x175406583f90622) (w 0x15de26e88f510c6 0x942bb89d9123d 0x32c03888f507f2 0x190c04188ef0baa)) (q (w 0x15de26e886300fe 0x24922ddc11f0cad 0x257c22685bb102e 0x7e412e81690b77) (w 0xac4b081c703c2 0x23bc2ea80cb00e2 0x218c1d983610106 0x23d42bb837911da))) (q (q (w 0x219446b41e189ba 0x18fe13085d501ba 0x104c13e84930225 0x172c46a85328827) (w 0x120420988f30a12 0x18fc107811508f6 0x20c447a88f1124e 0x1482209c3fb04c2)) (q (w 0x23dc492447b8ab6 0x258449384130c7e 0x125429f44138056 0x205c143810903fe) (w 0x108415384130ac6 0xfdc060847b0ab2 0x5a4012815f089a 0xac0f0825f04b6)))))) (q (q (q (q (q (w 0x23bc2ea80cb00e2 0x218c1d983b10106 0x15dc1bc88ed06e6 0x16ea0f0c4dd11ea) (w 0xac4b083f70622 0xd842ea80cb00e2 0x78448f81cf0766 0x23d42bb837911da)) (q (w 0x1374431808311de 0x60c0c580268197 0x249421f895e8317 0x23cc2aa88170966) (w 0x13cc27a8509087a 0x249c10685b70ca2 0xd84038802b11e2 0x78448f81cf0766))) (q (q (w 0x20c477837911da 0x15dc06583f110c6 0x244a065c4dd11ea 0x3742af88f304d2) (w 0x247c0e780cb0baa 0x15dc1bc88ed03c2 0x20c477807111ea 0x1374431807f0c86)) (q (w 0x786213876c8197 0x8641db853d11e1 0x13c408a83610a12 0x2184329819b09ea) (w 0xb412585c70b8a 0x5542ea80cb019e 0xfc6134802b12c2 0xac1f881c712a1)))) (q (q (q (w 0x10fc2ea80cb019e 0x73c2d243f1924a 0x9a41f888ef11f6 0x2584065802d02aa) (w 0x3d21f8c9250056 0x23c416883b907ba 0x30421085cb054e 0xdc00f83f707f6)) (q (w 0x33c4988373019a 0x23d447980cb0baa 0x247c066825d04c2 0x233433888f307e2) (w 0x33c498836109ea 0x249421f80cb0baa 0x104e065801d11da 0x104c23dc1c71121))) (q (q (w 0x33447683f1123e 0xfc647985d50196 0x32c2ea80cd08f5 0x11ee2ef83f68827) (w 0x12d2249c01d0195 0x2334338854d097a 0x23b41b0850909e6 0x98420988f30896)) (q (w 0xfc44af849304ba 0x23d4067893106f2 0x104e2ea80cb019a 0xc1c1fb832f0971) (w 0x12d40c484d4892b 0x104c4788563092a 0x112c066849304ba 0x24c41bc83f112be))))) (q (q (q (q (w 0x23d406585d5019e 0xfc4483895e8313 0x23d449883790896 0xfc62ea80cb019e) (w 0xfc40a685a50335 0x4bc477811f039e 0x23cc0c4891f04d2 0x24940158961005a)) (q (w 0x33c498837911da 0x33e47a80cb0baa 0x33e067856103c1 0x247a0c4c4270d29) (w 0xa5413085f104ba 0x742ea80cd01ba 0x258401b8189035a 0x71c2b443f18056))) (q (q (w 0x19f412f88f106c2 0x55423c891f0916 0x23340cc8197022a 0x6b41f885cf0fc6) (w 0x24cc476844d0312 0xb401b801f003a 0x23cc0158961019a 0x32c47a80cf0ac2)) (q (w 0x152a015c95f0baa 0xfec25e887b0a12 0xfdc25b85d111da 0x7c00e83f11266) (w 0x23cc015856311e2 0x175406580cd0ac2 0xee2015c1e111ea 0x20dc4ad40cd877a)))) (q (q (q (w 0x6260d685f0819f 0xae06580450055 0x32e052841b07ed 0xfda0f0c30d13d5) (w 0xfc633e837d0726 0x104e01580af1055 0x27aa1bec39306f9 0x104c1868779008a)) (q (w 0xac212890b1056 0x724135824a8057 0x104e284879484d7 0x12ea20dc1151285) (w 0x66a194c4b50652 0xac031448b8b4e 0x125607586a08927 0x12d225cc40f086d))) (q (q (w 0x2c412e44dd899a 0xba4175853e8a43 0x156648d855c8a7b 0x2c412f457784d2) (w 0x169e00d81a08b4b 0x9722dbc0ad04b9 0x6dc2d345bb8b4e 0x14041ca82028b8b)) (q (w 0xd061a085348407 0x11e22e3c2c5059d 0x7fc12c45d5888e 0x18fe1c9837a8bbf) (w 0x13460ae84d10969 0x190e0ac891504b9 0x1db22efc1f70bbd 0x100c3744657869e)))))))) (q (q (q (q (q (q (q (w 0x120c34247798802 0x1b9c1e886a88d0b 0x1e4c1e886b88fc7 0x20c620186d09057) (w 0x20de2b9862f0885 0x35a19bc2fb066d 0x2b44194839815a 0x21a606480f490c7)) (q (w 0x2236041801d01b5 0x1de436c840f0f29 0x2316495876e8ef3 0x143438086290f6d) (w 0x97246ac4530a12 0x23b605680d7003a 0x12ea3f2c7e50ca9 0x141c33748ef82ca))) (q (q (w 0xaac22d89ba8cdf 0xb84001800e8557 0xc2bf81048007 0xe028805302e6) (w 0xbfa007c02d0341 0x2ac1fa4051862e 0x5ce015865880a7 0x1f82170c155094d)) (q (w 0x15aa172c2ed05ca 0x197c28b42ff8b62 0x16c618583428aff 0x196607482230cd9) (w 0x200e21f88031339 0x23c61e183c50d8d 0x78a479c3d10d6d 0x1e0a0fec1fd09f6)))) (q (q (q (w 0x1efa27dc8f111e6 0xf143b148f585f6 0xb9c1eb48f78d6a 0x740cf48fb876a) (w 0x78e0f18214920f 0x68a485c0471401 0xd6427a4907920e 0x68a1acc3670caa)) (q (w 0x6820a1c1470286 0x51e4c5802109c6 0x1de245cc0431171 0x184a489c3fb07ea) (w 0x279a152c401054a 0xf0c479491b88b6 0x1956214865491e7 0x27c246ec0fd11b9))) (q (q (w 0x115c300491f916e 0x225607188948c03 0x18a2424c4231091 0x142c46a462988a6) (w 0xa8621182a08a17 0x19ea2f6c4250bd9 0x10ac4b7467b8852 0xc86074832091ab)) (q (w 0xaec1a780310675 0x148c2804921884a 0xfec1fa4523872a 0xb3e16787e09247) (w 0x1f863b9834f0d4d 0x2496344834f0da9 0x1eda493c1f9042d 0xee2495c7730576))))) (q (q (q (q (w 0x9440e494385a2 0x169e01085a692b7 0x257e23c82c50931 0x112a49cc0431271) (w 0x1f406a496189fa 0x26e6041812e92df 0x26ee25a832909a9 0x11fa4ecc7a90225)) (q (w 0xc3c40e45c78b8e 0x113427e83f893c7 0x1e04284878493cf 0x28060b285ba93e3) (w 0x11ce0d184730689 0x80a504c081042d 0xd9c2774a1183ba 0x1e9428487ac9427))) (q (q (w 0x44a3d6c1130f52 0x75c0894a1588b2 0x287628487349437 0x68227fc37909fd) (w 0x75c12b4a1f837a 0x15cc2be4a2384f6 0x28961e386548afb 0x289e12f801b1229)) (q (w 0x962511c0a71445 0x61c25a4a27944e 0x4ac10a49bb9376 0x248e1b089229453) (w 0x153a515c9b50b95 0x185c33883eb0cde 0x172a337c7eb0fda 0x83241fc437107e)))) (q (q (q (w 0x8ec50a4a2d839e 0x9f412d4a2f846e 0x276e4ed899484fb 0x28c601080251265) (w 0x44a519c6bd0225 0x20242444a358ece 0xac18f86b09013 0x28de3cc8112863f)) (q (w 0x16a60cb85a90671 0x1ed2507ca0f0ab9 0x26f251cc735023e 0xbb43e649bd86f2) (w 0xba43e642e785ce 0xc3447d42e385c6 0x181433087cd08de 0xc8c49982e70566))) (q (q (w 0xa52173c37907ea 0x258412f42e9835a 0x19f405981690976 0x284429c899485db) (w 0x9740a681948a73 0x19f61ae84e48c0b 0x136625a84d91375 0x1eba47dc1cd0421)) (q (w 0xcec19c82bb05f6 0x19b6112866c8f5f 0x287a4b0c1dd0a05 0x1c741f649bb807a) (w 0x284601587ec8e3b 0x6a429181e511b9 0x18400281c70356 0x83c41a81950336)))))) (q (q (q (q (q (w 0x10f43928873023e 0x27142914a1f8a4e 0x15dc39e42038406 0x287c10181c703ba) (w 0xac2ae85ab0b7e 0x128c21e87850a4e 0x10fc3c08461031a 0x128e2df88348407)) (q (w 0x14cc335c1c70cd6 0x15cc0f285130a46 0x10f427384450c5e 0x27144f8880a938b) (w 0xac3c186f30eee 0x27ea405c5610f0a 0x15843c2802b0e22 0xe2a388c77d087a))) (q (q (w 0x102c21786290c62 0x1d4c29487110792 0x1e1401587830de6 0x19ac29a46318ac2) (w 0x15cc0f285130a46 0x24fc3c084450c5e 0x21cc08f880b0c62 0x10f437987770e4a)) (q (w 0x15843c2802b0f06 0x1f401b80d88cd7 0x151429686808e23 0x111418e89e48d03) (w 0x15ac08285990bd2 0x15742ec838b0872 0xf341e487eb109a 0x271606e87109017)))) (q (q (q (w 0x27141c5857d1015 0x1d4c1e483cd09f6 0x1e143c186f30eee 0xac2b0855d0bb2) (w 0x27544e286b693cb 0x111250fc02b12d6 0x18a42cc85310a12 0x144c3ff4a3b8ad6)) (q (w 0x102c2038a3b045a 0x216c3ef89e5143e 0x6a40d686970cd6 0x1bcc3bb87530356) (w 0x15843c2802b0f06 0x11cc257867c8cd7 0xd7402081a10686 0x27c44ca873c8083))) (q (q (w 0xa4c29982690a0e 0x157442d85d90fbe 0x11ce2b087850056 0x71c283850113e1) (w 0x16fc3ef88350a66 0xac2b0855d10b6 0x24e406e8472895f 0x4d411884af0e4a)) (q (w 0x19f60d38783090a 0x1c3e28485130e1d 0x9841348a010e79 0x1c3a4f2c5610f0a) (w 0x28062a7855102f2 0x14b450fc1790a99 0x17a41c58293020a 0x21ec500840b085e))))) (q (q (q (q (w 0xf242ae898d0bb2 0x1ddc3a9867d079a 0x1e1401587830de6 0x69c335870b13ca) (w 0x1dfc21e877d0ac2 0x28fe20385e8947b 0x1a12520c23313ad 0x1772342c537127e)) (q (w 0x14243b18445069a 0x5e434b854d0082 0xa3c51d87f7035e 0x102c2038685045a) (w 0x216c43d87df1402 0x1ddc3a9867d131a 0x1e1401587830de6 0x69c335870b13ca))) (q (q (w 0x28f421e877d0ac2 0x130c2a840418efe 0x111431685e90816 0xf341e485090e1e) (w 0x130c217854e8987 0x3ac4b6442f852a 0x6f40b286970e7a 0x37449c44c389b2)) (q (w 0x27942ae85d9052a 0x1df421e84c30056 0x1dfc2b087850056 0x208c4f844c38082) (w 0xa44299814d04c2 0x1f7c392873d032a 0x12bc45e88610bb2 0xac4ce855d10b6)))) (q (q (q (w 0x121411885610f0a 0x1dfc3c1843d0232 0x466261870b0082 0x202c14586310a65) (w 0x1c3c08285e90816 0x1f7c217827304ee 0x263442d85d910f6 0x1bcc3bb87530aba)) (q (w 0x1042b087850056 0x1dfc1e683c90232 0x9cc333442f8f06 0x1adc4e286968bbb) (w 0xa54520887301d6 0x1812318c7830522 0x14c43ba84650156 0x9dc39e870f054a))) (q (q (w 0x1b5c318826104d2 0x17643ef842f112a 0x26742ae885b10c2 0x1ddc261870b0232) (w 0x1e1401587830de6 0x106020877f0ac2 0x1a5c36b803d0d19 0x46606e80eb01c6)) (q (w 0x1a5a152ca110b9d 0x23b2217c0eb0e22 0x37421744c381ba 0x141c4ca89f0885f) (w 0x199e01e81a08c0b 0x130a335c20b0e49 0x1cf4148829704c2 0x9a431844c3892e))))))) (q (q (q (q (q (w 0xdea318c5610f0a 0x148c4ed83950166 0x19f639e81dd071e 0x1e1426188730c62) (w 0x24a410746318ac2 0x554392824f023e 0x37408c870b085e 0x9a452082930d6e)) (q (w 0x31402884ae885f 0x1a042a387250952 0x14cc23983c9079a 0x1bcc3bb87530a6e) (w 0x216c3ef899d0c82 0x176414981750716 0xac2b087850aba 0x15244a584e480a3))) (q (q (w 0x18a2239c02b097a 0x1fdc06283c90816 0x134c15382d28a93 0xd241a784e50ec6) (w 0x11cc25482f30a92 0x12142c985af0366 0x5340ac80510902 0xa4c13081750b76)) (q (w 0x1d4c0c681190716 0x126c23086f30eee 0x1cf40d3899d0c82 0x17642df857b085e) (w 0x15843c2802b0aba 0x47c25740518efe 0x158429986050e4a 0x566015885b0fbe)))) (q (q (q (w 0xb4e36b80a312a9 0x12be14980dd01c6 0x96441181c70cd5 0x11cc10184a9029a) (w 0x11942578261051a 0x6b434b81590902 0x10bc39e80510e16 0x16fc4ce86410f06)) (q (w 0x176431881a70af6 0xac2b087850aba 0x10421f87810efe 0x74c1274051887a) (w 0x56624f81790aee 0x17a40aa83530365 0x5bc2c981050b5e 0x140421d81c70aee))) (q (q (w 0x141c288852d0816 0x10f40ac854d0aa2 0x1fac426855d0af6 0x8c4112898d10f6) (w 0x19f4147822d0512 0x1764318805110e6 0x158401587850aba 0x1bcc3bb87530efe)) (q (w 0x10fc3c08783087a 0x12f44fd40418082 0x102c20385e680a3 0x6ce2b1877e82b3) (w 0x10043ba40418082 0x80e1e689a683a7 0x2112217c40b147d 0x53c04d85730442))))) (q (q (q (q (w 0x143c27485770b86 0x1442a6446584d2 0x101c0288550895f 0x12bc0f884650a2a) (w 0x1ddc29387ed0ce2 0x18bc3be843d0de6 0x10422085e10cb6 0x21120f8c2690056)) (q (w 0x1e0c11284658142 0x1adc38586d703e2 0x374074811901c6 0x1cf415284c30be2) (w 0x38c169869683e3 0x1b5a169c0dd01d6 0x10ce13082790866 0x7c415282d3052a))) (q (q (w 0xf3424341f18efa 0x4ac48344d38a66 0x464149887309d3 0x9a40d3877b0e16) (w 0x1040f882a50366 0xac4da84ae8a1f 0x143c0d581a90e1e 0x1ddc13481b30f06)) (q (w 0x7c43be843d0de6 0xa4c0958872895f 0x1c2c0b289e5033e 0x1e0c169838b0b1e) (w 0x12bc39e877f0ac6 0x1dec3798777054a 0x10422085990efa 0x1dea0f8c1f1034e)))) (q (q (q (w 0x1b5a257c04109d2 0x144c41b446588ca 0x38c232450f8a12 0x125c2f8822501ba) (w 0x12bc43982928a93 0x16642c7870b0232 0x1ddc28485130886 0x69c3c180410de6)) (q (w 0x8745148872895f 0x14c22d7c1190526 0x73c42245e185ba 0x1b5c0d6869701e6) (w 0x7942b94631881e 0x1e0422185230c5e 0x16bc38581ab0c62 0x15ec0e3824f0136))) (q (q (w 0x127c0bc855d0aee 0x1bcc3bb854d0a9e 0x1504020877b087a 0x1524257802b03e2) (w 0x158c3c18a410d6e 0xa9439e82690efe 0x10ea0f2c02b136a 0x153c21783cd0bc2)) (q (w 0x1fb430e86630ce2 0x21cc274870b12ce 0xe2c14981a7095e 0x1e0c01582d3052a) (w 0x1bcc3bb87530366 0x79415280410ef6 0x95f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170374),(1,203543699398976242476939802418115188018589915515330574),(7,96768768688143),(9,119308287082633),(21,95),(23,100949106390483070995275783),(32,117654657196118),(40,15772434541),(41,990912328639144093),(46,1490998),(49,11677712430),(53,212523165492200682788326650029407069528578917757329434),(68,133055538471123),(69,132503365976118),(91,1026942225236975816),(95,118209782341786),(98,51683221176352),(101,139102919409821),(102,118210788769881),(103,118211393167510),(104,84672664223889),(128,129207382007962),(130,14905419600110310195234),(140,117659488927777),(141,13208413748962376736809),(144,10847144907794660253702),(145,10847144912192706764806),(151,8929260061856581927062),(152,13893157024),(161,128104850071694),(163,1085481321395085454),(168,2170465435547780508135207559380998),(171,262473513392659557448776220706),(172,15053106169082238533698),(185,4612095894375950057504),(187,10738704529),(190,12214255649),(196,11806479189566281744401),(197,1067464173972308110),(206,100067437764751),(217,16711860310),(232,11289668611578937106450),(233,981902374900310102),(234,2312442300355490579888528234397714),(240,1026941125456511118),(241,8929061902373466046630),(242,963872583228088406),(243,282280554205729115229634494482),(246,544992735825428536),(248,963839046848372822),(254,134704335896755),(257,12987052815128784871456),(288,136351858475181),(296,423370803921633306),(298,423388948615282714),(309,11585118260682304167978),(318,1139513522210095258),(336,156547503123609431374476603121202731696160),(338,321),(341,1040457423172321486),(351,563013731404709948),(353,6937391252185562137352696987500616),(354,127008761258150),(356,12987052815129321799712),(359,73450914556265487358607560),(361,117660294234145),(368,13355929156955920621615),(369,1094495120404390089),(370,1094503917571219657),(371,8966167083895043580058),(372,1441184869261770769),(374,1058472370967756987),(375,2213825487468602064910),(379,13355929156954645700650),(382,1486237360290627659),(383,11326751249810657181730),(384,1630361895557636173),(399,6862873409089941487648),(400,544987238132842521),(401,120410617782426),(403,74962256293719262833090758),(404,129207784546474),(406,1067478470241165512),(411,100949253964441708053258310),(415,129206576603278),(416,36574286111356581564579872),(426,1085492868750647503),(427,1026937277300465809),(428,284755831186615783449415794710),(433,28413151358217949630693398),(436,1094504467595583690),(438,916177787583101432530488442964),(439,8929066404873313271962),(440,1089973926376063130),(446,133055739773139),(449,111613048217754),(453,1441220608355901472),(455,1094498968359362743),(458,133605831123122),(464,1040450275608510671),(465,12550815914),(490,1121521666105204940),(491,8486475169637500305608),(492,1441220604195176480),(493,1026940026482163865),(495,136354006221005),(496,14765744211),(497,1310870),(504,8929210537655118815386),(520,2515266406971510306941989988876316),(521,9298140864396686942298),(523,4464634531777024884761),(524,1026942225773822109),(525,100615380688935),(527,3357703783264471457818),(535,14942425704639981224002),(536,129207382007965),(537,8670933587776473055293),(544,194620672491619),(545,194621209362531),(546,194621209395299),(548,15705358563),(549,16242229475),(550,16242262243),(561,12618523257621661278278),(562,7895927123606478700572),(563,114852565094394337404878905),(569,72846340713733870217306144),(573,76171182131347190535766170),(579,1621353597059530792),(580,1621361843598065704),(581,423364206314962958),(584,1121523315976364201),(585,1425454),(586,16107307041),(587,1441220604195176496),(588,1117024664621220008),(593,1950125162796302374),(599,963839046378504252),(604,12987070829527897997341),(607,1094477526137757862),(609,11806880046219618877488),(610,1783485382936592428),(611,1639378441399271468),(616,1139539913509036205),(617,931039717331005822825417605160),(618,1135039063399170220),(620,1135036313881682090),(622,1085496717980573866),(628,127005875372207),(636,827009236169686802115452338255),(637,136353804386393),(639,1099011914909573335),(645,5111736709112615321188628100038700),(647,2535600817310809674953263623241762),(650,13724918087124272185396),(651,13724936101522781667380),(652,13724936103172250435636),(656,120409141239978),(657,9298276039463032750258),(658,15772016806),(668,9298253512116429856951),(670,1121530461661241528),(684,423371354281492522),(686,3539038),(691,1751936541212688390),(692,13651153631026661179442),(693,14315123789751604543522),(694,963869287847886934),(695,1823994135250616326),(696,1842008533760098310),(697,15089887040847405711394),(698,3449143),(699,563001634427650090),(700,2810167),(701,3547451),(702,20771215905381913087085431165752246306),(703,15053101674829869383732),(705,3514641),(706,1040449725382910154),(708,3186971),(710,3514653),(711,14315123789751940145186),(712,14499591230488700059682),(713,14647165183078376472610),(714,14794739135668052885538),(715,14499591248083033849922),(716,3187043),(717,423370803787333661),(718,3186983),(719,3350823),(720,8560329705972183711912),(721,571996609764109550677930729494),(722,120409074057386),(723,11812593819),(724,232756908816962640674497576974),(725,3547439),(726,247603725700719154157431570448),(728,1058466322915647630),(729,14315123807345938333762),(730,2892087),(731,12617998506),(732,4612208486565724749856),(733,846779546095444138),(735,3547447),(736,3383611),(737,423371354281492506),(738,1085463729074946203),(739,1040455773099507878),(741,14020088512500852293692),(742,2332704912893443004169322554933270),(745,4464634531777025081376),(746,1094503917638443174),(748,3547457),(749,3187015),(750,15089999657227509891106),(751,102816753819818),(752,13872496542762075299913),(753,3318099),(754,1089973376687325334),(755,15052993570294320398402),(756,14942313105852063088706),(757,1085496717980852429),(758,1540278906819895321),(759,3187019),(760,1441220604195110944),(761,114363102445713),(762,3247018814125625311254),(763,16617195862012337906097615151594356742),(764,3514703),(766,3187027),(767,113652309244507546731610184),(768,297140974714950986839901093940),(769,522480785271013458),(770,623990092004688622388970954838),(772,3246987288378746650656),(773,4612109405174630711325),(776,3383643),(777,68725584363552),(778,247615514129579597174357114886),(779,3514715),(780,1085496717980950733),(781,11585118278274758623261),(783,127008023118031),(784,3394597274163891191830),(785,1094503917571219669),(786,1441184320109936669),(788,2454431560583041301546289728946210),(789,1135011022027186332),(793,11585073225236054728730),(794,13960339654),(798,3416427),(799,121510666354899),(800,3481963),(801,842269349196808334),(802,972895730301067417),(803,1062978719843696715),(804,13466573562360965169186),(805,101167351906343),(806,120960977576123),(807,102816753819802),(808,3416435),(809,3449203),(810,12618090910408166268950),(811,131955220422673),(812,51680737886233),(814,127006881923177),(816,133605831188693),(818,103366643826845),(819,96768768688273),(820,2028456387322359838346025126608914),(822,544987235649716256),(823,601692660903777071975251804186),(825,87971266150423),(826,100615380738099),(827,1441184319573041169),(828,1094478076094898330),(829,12618090910408166268998),(831,120960976576539),(833,2809950),(838,10738704526),(854,13892821137),(870,37783396492985339107278880),(885,9003105606939157643476),(897,73450729886136926427529384),(898,9529729047),(900,8523422700980582056135),(904,100616052613265),(910,232760536037143348928926007322),(956,138553096110173),(982,76171477310752275358351477),(983,6774904233074746505169469876854798),(998,1094495120471548102),(999,1504246261309063238),(1000,8523422700980246069390),(1001,113813011112078),(1002,1612398074985767010),(1003,113809990828177),(1004,1117019161626460249),(1005,51681073430560),(1006,136355549216857),(1007,3449209),(1008,1135020365459718225),(1009,1116978479696125980),(1010,284754622187009192525402734614),(1011,517249969341432039186687935647780430217282),(1012,36574286111354382004453408),(1013,3506270),(1014,3383390),(1015,100616052613262),(1016,1135028616293875868),(1017,13892796566),(1018,2891870),(1019,51682952740896),(1020,2028466291749552967052931537059858),(1021,120960977592474),(1022,2028448957264014187371642338213922),(1023,544999332895195192),(1024,3481959),(1025,4243233078744483151910),(1026,8486326530506415726742),(1027,101167352135833),(1028,297137347420983308888509530152),(1030,269902968788159846498022473772),(1031,104575551798932480008347677),(1032,1094495670428688586),(1033,8412692695292820635790),(1034,114363102486726),(1035,1040455772025569454),(1036,14765744330),(1037,14765744335),(1038,1035945575932575886),(1039,1058448728514674830),(1040,11142297321521979711530),(1041,1094478076094898346),(1042,131956026343517),(1043,423369154989801494),(1044,131951864815675),(1045,1117012564556595289),(1046,1040440377856114857),(1047,11142315338119512449038),(1048,837755298839748666),(1049,118209782169742),(1050,1396182408629731366),(1052,12550668430),(1053,13651113095330943262802),(1054,1044962122311065775),(1055,309521584070562937158926565408),(1056,118208238657678),(1057,8966203116541158547657),(1058,720660613042978870),(1059,113811198836890),(1060,4612095889977903546400),(1061,138548062683182),(1062,3514721),(1063,2892097),(1064,1094503917571096746),(1065,3481935),(1066,269902968788159846498022473789),(1067,1441184319908610073),(1068,3416379),(1069,3440734),(1070,9298154412583192723617),(1071,1630427866859126826),(1072,3481903),(1073,118210050842766),(1074,3383607),(1075,1040432681274695830),(1076,544750442739634438176733528204),(1077,3449175),(1078,3383639),(1079,3088727),(1080,423364756406321166),(1081,1117010367546572857),(1082,1040432131183337622),(1083,1117010367546597430),(1084,2892119),(1085,3416445),(1086,1121496924475826326),(1087,13892845722),(1088,13893066912),(1089,113811266068650),(1090,1135006073687965820),(1091,11745362074),(1092,133606032556210),(1093,16309330098),(1094,118209782309018),(1095,12617998514),(1096,102816283836559),(1097,2892079),(1098,563001636373790749),(1099,1085495067505197165),(1100,11745312918),(1101,12550791318),(1102,113811198787734),(1103,1094504467595583658),(1104,3383631),(1105,259998239548003133278107533346),(1106,3416411),(1107,1044962120432017583),(1108,1040432130981970062),(1109,1040443126635159694),(1110,7896143326083057901743),(1111,8929260079443331440723),(1112,138548934582331),(1113,1089973374874959933),(1114,1116992766971658265),(1115,16309330130),(1116,12550799535),(1117,113812004274351),(1118,563001634427699248),(1119,129206173802669),(1120,1135039063399211180),(1121,131955691233424),(1122,9298248997517256466510),(1123,94905289007702009469853725),(1124,1441182670238515217),(1125,120410080493651),(1126,3383667),(1127,86321998798998),(1128,118208037339289),(1129,10738581527),(1130,481935743771099215),(1131,226503422312480),(1132,129206173646957),(1133,247613398103517356855681761286),(1134,3652689537967054798854),(1135,1693481561117065272),(1136,837748151007264784),(1137,1693419988129865753),(1138,11142315338119445266446),(1139,136349642858551),(1140,9150422825756194070571),(1141,1044962122311327951),(1142,12617998496),(1143,1058470170803527855),(1144,136349643120727),(1145,117657945710681),(1146,9298212923638247186507),(1147,963883580156223566),(1148,14020088505352482938909),(1149,11437247068317056942099),(1150,1062978719844098255),(1151,13208332681418425950255),(1152,73451135912689123112706255),(1153,15772434587),(1154,1058466322848465038),(1155,11812593830),(1156,15772434575),(1157,968388282986971311),(1158,1441218404903419936),(1159,1139543212648317098),(1160,1445686270402904086),(1161,1135022565288525917),(1162,103915594293390),(1163,96218677321870),(1164,13355960682153647882282),(1165,1080992019110232231),(1166,129205167079578),(1167,9298276039463033012434),(1168,12322888959833657434129),(1169,120406858768467),(1170,927827294809628700),(1171,851281496925184150),(1173,9298194954321929101383),(1174,131951059410991),(1175,131953073455153),(1176,1035946125889749142),(1177,1094495120404332698),(1178,3449191),(1179,1040449725315760270),(1181,8892389100502855794830),(1182,114363102478511),(1183,4612231017210527285304),(1184,1080963428250878096),(1185,8486475169637231820950),(1186,103366643802266),(1187,118761685926071),(1188,13872496542762007986201),(1190,113813011087535),(1191,126456253759655),(1192,1035928531555958934),(1193,2028404386284037923462673126932486),(1194,10738679953),(1195,1094477526070509718),(1196,1094477526070542490),(1197,1035945575932321934),(1198,1103503417425625244),(1199,9150666051479267508390),(1200,1099011913835569335),(1201,1094495120471548054),(1202,118761685434451),(1203,14905419600110645796898),(1204,1040455773166624934),(1205,51683221241888),(1206,563001634427633696),(1207,100616052621465),(1208,68725584314442),(1209,851283146058317978),(1210,127007620407462),(1211,102816485294234),(1212,14765744338),(1213,1441220603993653277),(1214,120409141239986),(1215,120960977158287),(1216,819754099772031030),(1217,13651153631026661310546),(1218,1139513521471725722),(1219,1040449725517127830),(1220,1085463729074946190),(1221,13960339611),(1222,3407966),(1223,84122707042446),(1224,1035945575932231822),(1225,119861331804371),(1226,1099011914909311159),(1227,120410483581070),(1228,120407261945998),(1229,1035927981598785678),(1230,3473502),(1231,1121529913046130869),(1232,114363102445743),(1233,1094503914618151066),(1234,1085494518957400233),(1236,623996742166823858302160109778),(1237,121502343823392),(1238,3800452665933491200022),(1239,563001636373659677),(1240,6973711528656282279982),(1241,423371354281426970),(1243,563013732344250460),(1244,8929260077799701930158),(1245,132502896590993),(1246,8966144560948835467414),(1247,10335928353),(1248,12322848430735546228806),(1249,96218677100583),(1251,13893189830),(1252,1135011021960085660),(1253,13892706350),(1254,10335993889),(1255,1135011021960126620),(1256,3514711),(1257,4464535452035131523097),(1258,51683221241881),(1259,175925887434777),(1260,1116991675178483832),(1261,73450582312183786861117594),(1262,114363102478507),(1263,56524034363538295227605134),(1264,1094503917571145935),(1265,1058472370632253582),(1267,8634098664021563957402),(1268,1121529911972389045),(1269,8412701699742960402574),(1270,1094498968359354550),(1271,1035927981598662798),(1272,9298249001915302977622),(1273,96218408771726),(1274,14020088509751536091181),(1275,1135039063399309484),(1276,8523413693780991590574),(1277,15839617250),(1278,6937420966373282454330931436748870),(1279,14698152078),(1281,8966135553749580988598),(1282,1089973926376104090),(1283,1080985420631179408),(1284,968375087236792473),(1285,1878064824006098994),(1286,6161460244988922372118),(1287,423364756406353958),(1288,413),(1289,13651113095330339184727),(1290,124806650757288),(1291,11437499272096421175334),(1292,125908511481958),(1293,8412557571359201657000),(1294,9150404784419448447030),(1295,14020088509748381884461),(1296,1044962121573064870),(1297,842273747780321437),(1298,103367622207080622914215958),(1299,842270998598623402),(1300,1040432681274720431),(1301,4612231017210527318076),(1302,11437499272096421175318),(1303,1121521114201645228),(1304,133605361377451),(1305,810742502202212376),(1306,927840490828922958),(1307,1035926881885814886),(1308,9150620988537844391975),(1312,175929981108249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15262a081b30ac9 0x10f441e84df09d1 0x48a26fc0410ef6 0x1e0ca8197000e) (w 0x9744db80ab03a5 0x16ac003814d093e 0x167426f870b0aba 0x89411886050ad6)) (q (w 0x152401584c310e6 0x150421e86f30eee 0x9e436b81b30f06 0x12bc130827304ee) (w 0x1040f882a503ca 0x74e0b185ba800f 0x198c3ff863b09a5 0x6ac3f6850f0ae6))) (q (q (w 0xa2401581d30e16 0x6cc3c18007034e 0x12bc130827304ee 0x104379877703ca) (w 0x1061528296800f 0x1ada005c00b0241 0x15843bf412188ca 0x482003c0070f0a)) (q (w 0x48606e80e301d2 0x50e23c814312bd 0x19b20d9c163144d 0xb1415941d38056) (w 0x74617f81d083cb 0x77414a8261111d 0xbfe03e886683e3 0x35a232c1dd111d)))) (q (q (q (w 0x59c0d0449f807a 0x312269c909095f 0x59c44144df8806 0xbb618882ec8a1f) (w 0x25b445e82250241 0x1e0c2b087850056 0x742090c77f0ac6 0x13c4118827700d2)) (q (w 0x194426182950716 0x1fb44c6866d0b9e 0x1c37987770c06 0x48439e41d18056) (w 0x173c0f887248243 0x1e0c01587ed0cda 0x1dfc09082d30ac6 0x90c0e8878483e3))) (q (q (w 0x27c43c0812105a6 0x15842b1878303e2 0xd2444b41218efe 0x14bc29587f70a9a) (w 0x241c08a84690902 0xa4c43984e90ef6 0x26742e786711002 0x1e0c01580070fda)) (q (w 0x9a409081a70ac6 0x4642b087850e7a 0x119c4b541198efe 0x278a0e8c7ed0ce2) (w 0x1df40d686970076 0x6b434b835d13c2 0x1dfc09081190e16 0x5640e8403b8efa))))) (q (q (q (q (w 0xe2c14982030ae6 0x1b5a0f8c7ed0c3a 0x119e06e80e302ee 0xec0aa82fd0955) (w 0x1d8c2f784010816 0xa4c0f8858f03a2 0x267432084670716 0x1bcc3bb8753054a)) (q (w 0x158c3c1802b000e 0x15843c2873d04d2 0x6b434b81a90356 0x1dfc09081190e16) (w 0x72c2fe858e8077 0x100420384f106da 0x27c44c68a2b0ca2 0x464385803b0f02))) (q (q (w 0x1bcc3bb873d04d2 0x15843c2802b000e 0x4843bf85630f06 0x4840d388b88077) (w 0x74446b41198076 0x173c0f841d18fda 0x2ac3fd41f18fda 0x103c3b187750dae)) (q (w 0x7440f883fb0802 0x46438581ab0352 0xac37987770ea6 0x158c3c185610f0a) (w 0x1dfc01d82d30242 0x158421987848233 0x1df43bf81190076 0x151446f847283a3)))) (q (q (q (w 0xbf601587ed0cc6 0x1c940e3818f0415 0x16ec41182590e16 0x190417e84a7029a) (w 0x7442ae899d0b7e 0x1c08c82610512 0x1e0c2b087850056 0xb4c09081a70ac6)) (q (w 0x412003c77f0076 0x26dc21785330272 0x1fb417e83cd0cc6 0x9cc13b82890ffe) (w 0xb4c00389f10232 0x1d4c09081a70076 0x1e1401586f30eee 0x1dfc2b187830ac2))) (q (q (w 0xee0b1825e800f 0x131208cc0a31289 0x69c24b41218b26 0x132c18184b683a3) (w 0x132c18384b685a7 0x10ce508867086db 0x119e282839506f5 0xfb2239c34f0d2d)) (q (w 0x412250c5510942 0x45441a44c3885e 0x53408a819e898b 0x1526201880e8a83) (w 0x15aa28cc3850a31 0xac2ae45938b3a 0x16be01585c28b3b 0xa9414945ef8136)))))) (q (q (q (q (q (w 0x170e0e785c28c0b 0x18c63e98a070685 0x1222328c34d0911 0x1226234846d05b2) (w 0x19ca2acc1550ab1 0x146427a466b805a 0x197c220851989e2 0x19b62b585730b32)) (q (w 0x27320cac14f0329 0x19f604d867380e2 0x796223851f03c9 0x27aa28fc4470b8d) (w 0x1a0625d89090042 0xf4a342c42f12cd 0x92a1e9c5970c1e 0x7ac406859782aa))) (q (q (w 0xc741c486010206 0x170443d85510a9e 0x5cc2e785d105b6 0x100413482951092) (w 0x1706015896c8207 0x93c125806503cd 0x79e21f84f480cb 0x7922e8c0310671)) (q (w 0x192426341e5899e 0x7e40ff8214898f 0x1b9428486e883f3 0x183e11286ce899f) (w 0x19263e584010f25 0x11f2387c1ad1219 0xd3c3b8447d856a 0x1c9621b84390786)))) (q (q (q (w 0x18ae12d862b04bd 0x259c2f4831d0aa1 0xa741d747fb843e 0x6c414b480b8532) (w 0x203e15d88fe901b 0xadc1e0834d0be9 0x10dc1e186a49047 0x249416447258e4a)) (q (w 0x1f8416448378dce 0x1c9441b840f0f96 0x195e32b86a08593 0x2322392c1a70fb5) (w 0x1d9241bc7ed0b9e 0x10ec2008873869e 0x100415f48bd886e 0x239c45a86ae857f))) (q (q (w 0x13760b084dc916b 0x44a438c11f10e1 0x1e920dfc1bf0382 0xc417741c1916e) (w 0x89434742ef835a 0xa5414981ad0d4a 0x237e18884b691af 0x243635384010d31)) (q (w 0x24a637182790f89 0x24e620684090bcd 0x78a4a5c2310bb9 0xb5c4fe41e38252) (w 0x115c2298530934f 0x8c41328104936b 0x23243ed85e9045a 0x87410c49b786a6))))) (q (q (q (q (w 0x27160cc8297022a 0x21524f0c14d0335 0x21562a5854f063a 0x314452831707d9) (w 0xa4a4f2c3ff131a 0x286c13e4a019252 0x17740ac427d8226 0x23a647487bc940f)) (q (w 0x289e11a81d91411 0x28ee07180eb0d11 0x11b251ec9210f69 0x4545074a3f887a) (w 0x14da521c14d0432 0x11b2522c2250786 0x3ac3ed4a478576 0x183e30786e69493))) (q (q (w 0x26064c0822513b1 0x24ba525c2250f95 0x38c2cd4a4d81a2 0xf041a687f6949f) (w 0x73c1b384f494a3 0x1bd43aa87fc94a7 0x1d6c3fe4a558f0e 0x1e323fec6fb0f3e)) (q (w 0x19523c6c7bf0802 0xd9446d4a578d06 0x5fe0bf811286cb 0x236e3a681550f79) (w 0x1f2c37388c70f25 0x1ee2463c74d0f7a 0x1b0a52cc74902aa 0xaec3d84a5b81d2)))) (q (q (q (w 0x1ad41e8877094bb 0x29863c4811294bf 0x1a1a531c3d10e99 0x297c1a786a507a2) (w 0xda252fc4370872 0x1f2a1b4c8510306 0x1ac2532c6c907a2 0x103c3734a6394c6)) (q (w 0x1b54207877294cf 0x10dc20087e094d3 0x10045324a6b8876 0xf143c24a6d94be) (w 0x299c3e54a6f8d92 0x29b65368a6a94cf 0x1b8a538c7dd086d 0x1e0a06fc6c301be))) (q (q (w 0x112251ec6a5147a 0x24244f14a739346 0x1e5441588bc94eb 0x22f652f8a6d121a) (w 0x1f02536c3270771 0x29b253bc7c5127e 0x1efa536c2cd1432 0x29b253cc74f02aa)) (q (w 0x4240f14a6d88c2 0x29ee22d847683c7 0xee253bca770f85 0x5a425d4a7d859a) (w 0x204e166881294ff 0x2492418c8310e7d 0x1fdc540c7e1081e 0xf143bf4a8392d6))))))) (q (q (q (q (q (q (w 0x28443f4a858d86 0x1ac41e2873c90ff 0x1aa41e286d6950f 0x27fe01b89fe9513) (w 0x2a2e01b808301b1 0x1d32546c0450fa1 0x22dc4de4a8f863e 0x1dc245bc379015e)) (q (w 0xb9a548c6a50062 0x10ac19b42e788b6 0x10ae2118548866f 0x276a0bbc0ef02ed) (w 0x109c101454983ae 0x109e0ff89268407 0x792090c4550241 0x115426341e588be))) (q (q (w 0x1ebe21487ae898f 0x1f92493c0fb12a5 0x109416447e58846 0xe07c80028593) (w 0xd620a3c047028d 0x108c15f43598852 0x108e071860a857f 0xce2212ca3d0ee1)) (q (w 0x7c1f84429869e 0x60e0c181128c17 0x1db220fc09d083d 0x1dc2490c7b11242) (w 0x71c12b49538576 0x276e04e86e884af 0x1d4a51ec2bb0f15 0xf1c3604a939016)))) (q (q (q (w 0xf0c39e4a958efa 0x1edc49588028e7b 0x2a5e3e487850f7e 0x1e1254cc04713c5) (w 0x10c4314a9b8786 0x25961de8964953b 0x276254fc15504a1 0x1dfa4ecc56d0786)) (q (w 0x1d32550c7c30786 0x100c3c94aa38e7a 0x13d420d846c954b 0xedc1dc8361056a) (w 0x494483441b887e 0x2a9e07486b0824b 0x1124554c5490a45 0x255a555c1dd1346))) (q (q (w 0x2302402c1dd100a 0x68425b8343030e 0x61e0b3830f008e 0x362460c07d1135) (w 0x2ab606e807d0086 0x10bc2ee89670fb5 0x106a557c96b02b2 0xf44c7441b8102)) (q (w 0xa4c134874a9563 0x1a72559c52d0a12 0xfc3f74ab582ee 0xe4014805a956f) (w 0x156c1fb402981e6 0x1124012899508ce 0xe64d1825b04be 0x16e12e828104f9))))) (q (q (q (q (w 0x156e54e88c109f5 0x9f201cc1dd0071 0x3d202dc05b02be 0x35401b801d130a) (w 0x295c34c427d81b6 0x97234bc6a30d2e 0x1a0c51248c19486 0x9842e789d68d07)) (q (w 0xfc4012825d0fda 0xe43e086830f1e 0x1c404182330efe 0x9f62b286c304fa) (w 0x1a8446082611491 0x8e403180d1149a 0x1f42b287a100b6 0xd8a13ec0ad04fa))) (q (q (w 0xfe41fb836107f6 0x1a0e273812e86c7 0x3a44b789550d0d 0x1a460c0dd01d6) (w 0x26161de83c3076e 0x2896050807d0d51 0x5dc350892d136d 0x25ac18d882507fa)) (q (w 0x1e7c3ad86fb0fee 0x26de3c787ed0b9e 0x29340768a4f0dc5 0xf0c3ee884500fa) (w 0xeac0034845840e 0xd8406d883300e2 0xfec1fb83f5003e 0x18c422896b136e)))) (q (q (q (w 0x9f43f589d10e92 0xa4c0f78966908b 0x99c52780b90bd2 0x1b8c41283c9079a) (w 0x1d6c37d80a1136e 0x1fb42c585cf0f3e 0x18c04d878f13ca 0x9f442280af0e92)) (q (w 0x7be0bb86a08173 0x9f607180eb0dc6 0x3a435440b98172 0x4c048484581c6) (w 0x26843b64013812a 0x1fdc15a82bb0692 0x1c43bf8aa1075a 0x1fac06d883313a2))) (q (q (w 0x24605c87b10086 0x137c2c5804f0175 0x1a8413387ed149e 0xc84361807d1562) (w 0x1b8c3c7882504ce 0x2b405080af0e92 0x13e05c80910136 0x215c0f682650c51)) (q (w 0x1fb42e782331482 0x3cc00880568123 0x13c5568a5a8023 0x20cc003404f8172) (w 0x25ac4b283ea80af 0x2aaa04ac7eb0c2e 0x13c3e140398072 0xad41d68006809f)))))) (q (q (q (q (q (w 0xd7430e834510da 0x1f427d80f5086e 0x11406b80db00e2 0x1f406884728173) (w 0x25ac1e184fb0ec6 0x1de205cc0b9018a 0x95a05cc0b90ac2 0x10fc3f283591362)) (q (w 0x1c4c38c87150e16 0x1b1433d86b68177 0x23241a28233056a 0x1a5c2ec886b0692) (w 0x2ec2ae885b0fee 0x94076807109f6 0x11440e868d01b6 0x158453540bb82ee))) (q (q (w 0x25ba068c7ed0c3a 0x944ef425781da 0x11440e80bb01b6 0x34402780390172) (w 0x2e412b84fb02ee 0xaec3b740bb809e 0xeac1d68655115e 0x1c430e800710da)) (q (w 0x29d448780db117a 0x112c05d81691212 0x2e412b84fb02ee 0x298205dc04f0072) (w 0x22e448b8a23036e 0x1c32068c1630086 0x1a6411980d1106e 0x5dc12b80bb0d72)))) (q (q (q (w 0x250a05cc04f0172 0x24c41bf82a90722 0x20c02288050177 0x2e4068c833017e) (w 0xd6601289dc8173 0xa4a239c36703cd 0x1d84285829702ea 0x1ffc2e783ff0f92)) (q (w 0x1fb44b5861303da 0x11242b08aa889bf 0x142e0ee825f02ca 0x14c41188483155d) (w 0x1f7c284893f0716 0x120e3f685cf10b6 0x1d3a346c5610f29 0xf9c4d946978ac2))) (q (q (w 0xb8425584c702f6 0x1edc1168231087e 0x1f2426f878d0e02 0x263431e874f14f2) (w 0x5ee4b583ff0c26 0x1bf416082d70c29 0x1ecc32a83ad0756 0x1c409742e18caa)) (q (w 0xffc4da82e1025f 0x25ac3fb89d10fbe 0x1c1e187eb10b6 0x22621f3c0b91372) (w 0x26d417084df80e2 0x1fdc4e887df07fe 0xf0c3f5885b12d6 0x1ade12b86c085c3))))) (q (q (q (q (w 0x2032170c2e1000d 0x2fc170470b8462 0x1fd453542e187ce 0x3ec12886ee87cf) (w 0x95c364470d81f2 0x1d84048c7790122 0xf0c3a787138e02 0x184c2b083ff07fa)) (q (w 0x1c5600383c312d6 0x1c543f2c5610f6d 0x1c5600383c30c26 0x13a3fac22d12cd) (w 0x1c4a402c6130d2e 0x20142b083ff07fa 0x2e4027861312d6 0x1f6c4a582968e27))) (q (q (w 0xbe42f385e912ce 0x1fb42e7838b12e2 0x1ce437787470d2e 0xbe61e683c90e82) (w 0x15dc458825714c9 0x1b82402c1550ab2 0x185c21588050d6e 0x71c17c85610fd6)) (q (w 0x20c4c2895106c2 0x18c027871507a2 0x1c4c3f242f98172 0xbe602782f90c26) (w 0x2354179893d0e75 0xd241db836112e2 0x3141de8aa30102 0x1d3c2008613063e)))) (q (q (q (w 0x24235bc5610e8e 0x1d844b583fd07fe 0x184c3db80918e02 0x2fc00347138786) (w 0x158435b87130e2b 0xbe605c804f05f2 0xa5a35bc6130d2d 0x21542f4852d12ce)) (q (w 0xe2c4b880c5062e 0x1fb433885cf0802 0xd8434b83cd0792 0x1adc5518083130a) (w 0x126c3a087390dde 0x19234bc063009e 0x242406d46b78356 0x20c4c2895109fa))) (q (q (w 0xbe430983c3000e 0x95c37442e185c2 0x20c4c283610856 0x185c0488a9b14ca) (w 0xbe434b87b70fd6 0x13c2b082e10172 0x24f426d84b68123 0xb860b3830f0a1e)) (q (w 0x134a26dc1bb0249 0x1c5226cc16709b2 0x26ec1f3850f8786 0x2442b082e102ce) (w 0x13a048c04f05f2 0x5e431442e18ac2 0x25b41c585310a9a 0x173c203850904d2)))))))) (q (q (q (q (q (q (q (w 0xc6c3f686710cc6 0x1a3417cc7f712d6 0x1cfc3c586f50eaa 0x13c00383c30f22) (w 0x28ac1e6868487cf 0x9a4241896d0716 0x1e5234bc7ed0b9e 0x8c452a42e185c2)) (q (w 0x5e41e483cd0816 0xe2c51582930a9a 0x1424134896d05f2 0x19c42e786f50eaa) (w 0x1e2c027868d0fda 0x2e4048873f0f22 0x2abc2f189a685f3 0x101c1c581ab12ce))) (q (q (w 0xf0c3fb896b12da 0x1fac4e887ed0b9e 0x1e1c3aa868d0e27 0x1c56273873f0dea) (w 0x29543f2c2d708d5 0x201637a87550c52 0x20140d780290d31 0x69c1a48907022a)) (q (w 0xa4c52082310d72 0x1de420584070716 0x1fdc4b685cf126a 0x9a43f6885b12d6) (w 0x1c5403185610f2a 0x1cfc3c580070786 0x1940c788048053 0x101c14981a90356)))) (q (q (q (w 0x1e1c134896d0716 0x216c49a87ed0b9e 0x1fdc18d855d0af6 0x139c103868d12d6) (w 0x10bc2a7468d8f16 0xe2c14989670a5a 0x19c42e7826912da 0xb8438ac3cd0fda)) (q (w 0x1e1c3aa80630d1a 0xb86027873f0dea 0x24417c8029017e 0xfc2014c04f0172) (w 0xfc2048c521004a 0x120c3c240b98622 0x2a4c3bd86f30f02 0x1bf40f842f98756))) (q (q (w 0x1a3628488c50eba 0xb743ae86fd155d 0x1fdc346853109e6 0x198c4da885b0ca6) (w 0x8b43ed81ab0352 0x1a363f685cf0526 0x225a37ac7250341 0x1c96298854d0902)) (q (w 0x1edc3e481e70f7d 0x97c13081c70d1a 0xd84186802504ba 0xfec32983f507ee) (w 0xa4031896b10b6 0x58c00f86f483cf 0x9844b583fb07ee 0xbb401481e7128a))))) (q (q (q (q (w 0x1a143ed41e78052 0x27c41c582610a9e 0x24437987530eee 0x173c1e683c31536) (w 0x972346c7ed0ce2 0xa40f3868d111a 0x1bf40f8876e8ef7 0x97c0e384f30eba)) (q (w 0xfdc1b0830d004a 0x15341fd845507ea 0x216c32986710a9e 0x106c53241f18fda) (w 0x7c43db87c90f7e 0xa4c0d481ab0a5a 0x1a343bd82610fb6 0x216c2e789350ca6))) (q (q (w 0xef401480630fda 0xbb40f3855b03ce 0x79e02785610052 0x1fac4e8812f05f1) (w 0x18c3f68663136a 0x79c00f883306c2 0x17c41c58684825f 0x7c637c87450f6e)) (q (w 0xfec1fa812f07ed 0x402097c02912d6 0x20ec3a342f99356 0x153c13487450e96) (w 0x14a43ea441b9566 0x10fc04086030772 0x1edc3e487bf0d92 0xfdc1b083fb0836)))) (q (q (q (w 0x19c42e783bd07f2 0x216c32989350fda 0x10fc34b874689e7 0x13bc07d829f08a2) (w 0x1bf438a45298ad2 0x156e3a587a30eba 0x14a414f845103e1 0x2acc20d855b09de)) (q (w 0x1fb433885cf079a 0x1efa20dc85b0ca6 0x1edc3e48a791232 0x28ac1348a6289df) (w 0xfd44c283fb0102 0x13bc2ad841b06c2 0x263431e84f305e6 0x106e1e1800707a2))) (q (q (w 0x152a277c31107f1 0x13ce33885cf1566 0x13cc36480110fc1 0x27ac15980c50692) (w 0x117425e83fb0842 0x12cc1fb8909002e 0x1fb430c83d10976 0x106c27783730622)) (q (w 0x112c09783c3000e 0x13c01481e700c6 0x15cc50f87da8023 0x3f414f81590bba) (w 0xfd416e83610c06 0x8b41188531136a 0x24fc331867107f6 0x14243f6896b0fee)))))) (q (q (q (q (q (w 0x4543f2842e825f 0x5340a9819f020a 0x150c29582f30952 0xa4c39283f70462) (w 0x18f41fd83490716 0x173c3318671126a 0x26344b587f7034e 0x9a44b687ed10b6)) (q (w 0x1e8c3ae86fd0f76 0x4be097874b0f66 0x54c1498231098d 0x12ac252850d048a) (w 0xd84179860309ea 0xfec18d83f507ee 0x10fc2e786530c7a 0x216c4c6896b0fee))) (q (q (w 0x1f243a787bf0fda 0x4be09787b70e02 0x4ba0cfc34f0d21 0xa40f3801105f2) (w 0x1584008850f009e 0xaec0f84011809e 0x1cea097c299000e 0xa6449586f10e26)) (q (w 0xe9c16b812f061a 0x173c33189d1136a 0x1fb43f5896b0fee 0x18c00383c307ca) (w 0x274426f83aa83cf 0xf0c0f380070fd6 0xd841bc8aab000e 0x4427383f507ee)))) (q (q (q (w 0xde44a341e78052 0x25ac1de83c3000e 0x79c1fd80290022 0x2b4008c04f0ac2) (w 0x79e04180068053 0x1e520f8c3c3130a 0x1d543c587910906 0x1fb4331817b136a)) (q (w 0xf0c4dc800682f7 0xa4031870d02f6 0x2a5a0bdc0110136 0xa41f3881d0c26) (w 0x6c0d281150046 0x8c6008802102f6 0xbe60a380830175 0x13c008817b0462))) (q (q (w 0xf0c17c80068463 0x13c0bd80110462 0x2a0c1a4898a82f7 0x2bc0bd42318fee) (w 0x240c008417b8022 0x1a620bdc17b0896 0x15840bd42f990e6 0x6c40e417b809e)) (q (w 0x2843bc43e78046 0x20c454f86e08837 0x106a241c1c70142 0x1c1e1896b0ac2) (w 0x254220dc011009e 0x18c04d80830906 0x26c04180950806 0x5ec170841b0022))))) (q (q (q (q (w 0x28411842e18052 0x22145138a648463 0x25620080948907 0x20c04a896d0e7d) (w 0x17140d382310906 0x8426d89bb0342 0x106c008809b0036 0x13c0bd82e10ac2)) (q (w 0xa600880af0052 0xa1c08485df0e05 0x84053888f117e 0x2560ee85610046) (w 0x1de4170c0ef1515 0x2542118c96b0462 0x240c0f8808309fa 0x8425b84c90462))) (q (q (w 0xa4027841b0046 0x24ea0f8c01102f6 0x8c6011801b0042 0xa4027801103e2) (w 0x2944097846283e3 0xfec53489b507e6 0x25ac3ef886b0bb2 0x1c1e1885b0aba)) (q (w 0x135c2d8412f93c6 0x1084154839907ae 0x132c097837907e6 0x8405484b70992) (w 0x25403180230036 0x5ec014804f0022 0xd24272406383e2 0xa41188062812b)))) (q (q (q (w 0x1a1a008c04f0022 0x42014c0eb01d2 0x3a451240639182 0x37400d80d901c6) (w 0x1952008c01100c6 0x36c038807d09f6 0x18e3c18425008a 0x214c03180d11371)) (q (w 0x1f1c42d899d10d6 0x18e008871b0f26 0x1f2a01cc0d10071 0x1d3408180a98ac2) (w 0x6b403184e70072 0x1e9c3af804f0d4a 0x4438d87931182 0x13ec20189d48073))) (q (q (w 0x3c441986e70d8e 0xe44aa803702ee 0x1f2a01cc0110f26 0x1f427d85610c26) (w 0x13c01c80bf1132 0xe600887931182 0x1d3438d81890151 0x244446852080c7)) (q (w 0xeb418689528123 0x13ec038878307e2 0xdc07880db1066 0x27440d686a512aa) (w 0x24413087eb0fb6 0x18c35240d18e36 0xb041b5856680c7 0x215c1d683ab0b1e))))))) (q (q (q (q (q (q (w 0x13ec0388783149e 0x36c41986e70d8e 0x255401b817701e2 0x1fac2e789d100c6) (w 0x1f1c068874d0fda 0x1e9c3af86ff009e 0x1ed438d80391182 0x158455540638022)) (q (w 0x13c4b680a881a3 0x4435281ad1182 0x40e04189bc8153 0x2a600880a90e99) (w 0xd8c18689ad0ee1 0x3c406d84fb00e2 0x1e0c0548955006e 0x1c6c03180d10206))) (q (q (w 0x23043da87a9009e 0xd92031c0110072 0xeac16082b906d6 0x25ac4e8831b075a) (w 0x1bfc3e387eb0fee 0x1e0c3da87a70ebe 0x226403e84fb00e2 0x9a437a40a9817e)) (q (w 0xd8c3a687cb004a 0x13ec054850b0ac2 0x22643c1807100fa 0x13c03180bf0086) (w 0xe601c88c10022 0x172414986750499 0x2c441940638bae 0x34605787f28153)))) (q (q (q (w 0x322081c0831261 0x2cc1f8412f80de 0x7c64bf80da82f7 0xcfa118ca7b064d) (w 0x2b444842b9808a 0x5ea160c86303ba 0x47c41a417b861a 0xcfe03f8ab0864f)) (q (w 0xc9e39883270f61 0x1c5a080c0af0201 0x1c243e64327864e 0xf5e0b1899a86cb) (w 0x1e521f8c90901ad 0x3ac34c43f393b6 0x1096075869e8837 0x352231c02b12d5))) (q (q (w 0x3b4241c07f0142 0x37424180288953 0x1744353448382ee 0x131e01587730fc2) (w 0x122e015811f0915 0x132608884590a45 0x2822265c03701a5 0x213453844d7847a)) (q (w 0x38c36c44df8fd6 0x13ce0de81a289df 0x1b8a27ec1770cad 0x22d414b450b81c6) (w 0x14a601587da8a1f 0x1a42295c2230d71 0x28c468453182ee 0x156e01580108a87))))) (q (q (q (q (w 0x4601580110e99 0xa4c0d382610b75 0x1ec408f87308abb 0x16ee015885a8b63) (w 0xa5a2e2c07f131d 0xac26f455d8aba 0x956015825489bf 0xe9a1a0c02b0681)) (q (w 0xac21d43a78056 0x10de01584368877 0xfaa1f6c02b07d9 0xac1f443eb8056) (w 0x10e6015843887d3 0xeb221ac02b0869 0xac1d743ad8056 0xeae01583aa875f))) (q (q (w 0xea21f7c02b07dd 0xac19c43a98056 0xcee015833a8673 0x24fa19ec02b0679) (w 0xac41345c98056 0x177e01589d28ba3 0x2632342c02b0ffd 0xac3f5468d8056)) (q (w 0x1bc6015899c8d2f 0x27f2128c02b04a1 0xac01746f58056 0x1c0e01589c0805f) (w 0xc8227cc02b09f1 0xac16143218056 0x1c2601587f68587 0x22522bbc02b0aed)))) (q (q (q (w 0xac401470d8056 0x180e01586028e27 0x196238ac02b0fd1 0xac2cd46598056) (w 0x31601580c48b37 0x28aa2d4c02b0b51 0xac38e47178056 0x19be015866e8e37)) (q (w 0x1562250c02b0941 0xac50745598056 0x1c9601588708e3b 0x26ca211c02b0845) (w 0xac405477b8056 0x1e0e0158a5e8f03 0x170a3c5c02b149d 0xac53b45c38056))) (q (q (w 0x10a601584288f67 0x22f225cc02b0971 0xac0f647bb8056 0x1f3601589ae83db) (w 0x20da3eac02b107d 0xac02747db8056 0xd8e0158362809f 0x124a015c02b0071)) (q (w 0x27441d640398342 0x1fa60d184928fcb 0x1df238dc09d0e35 0x179a3bec2fb0f5e) (w 0x16a21e5c3cb079e 0x10ea1e7c2fb02aa 0xffc21c45a9909e 0x16a446447af8696)))))) (q (q (q (q (q (w 0x1fb607780d48fd7 0x16ac4e247f78146 0x98c14847ff8bb2 0x53c2b78105043e) (w 0x6640cb8117023a 0x1872401c5d90b56 0x202e21a88059422 0x1a8a065c3110195)) (q (w 0x38c07586e502ee 0x202e1e1880a901b 0x2622413c2b50759 0x2b448e48378086) (w 0xa9615282909077 0xe740fd808f00dd 0x96c00b80c9018e 0x942047c0a704ba))) (q (q (w 0x21b41d640c782aa 0x190c48b811283f7 0x2c4305439d82c6 0xd7e02a835e8c17) (w 0x95241fc9cf0341 0xd9c1f7425586ce 0x5ac023895a909f 0x215604d83ea82d7)) (q (w 0x1d2242bc01d12b5 0x1dc39a425984b2 0x2b402d485b8d8e 0x218e022899680b7) (w 0x1f6a438c3490189 0x194c2dd40e581ca 0x15760b2855c90e7 0x13d2446c9d10d2d)))) (q (q (q (w 0x27441d7487390e6 0x22562df859c9123 0x1a323bec77d0671 0x214c37848979416) (w 0x22f60d68528915f 0xfe22aec55d0925 0x100421b48c58616 0x42408681c29193)) (q (w 0x190632086f08387 0x20e2487c2610c09 0x1840ea491981e2 0x24ae0f481d4923b) (w 0x1fda1f6c40307d9 0x4e4451493b80e2 0x13160e384c49147 0x181249ec2090911))) (q (q (w 0x6741a2493f844a 0x10ce2198550833b 0x179a4a1c0dd0a51 0x3124a3c3bf0782) (w 0x2741f64953881e 0x274133877a87db 0x386070859a92cb 0x166e15d87e50d2d)) (q (w 0xe9a219c2690865 0x190425546158c2a 0x1906112874c8957 0xdbe41d816906dd) (w 0x9423f2c1550955 0x12943ac4251839e 0x12ea4b5c29b053e 0x1a024b6c30f02ce))))) (q (q (q (q (w 0x21e41d5430b8616 0x25fe2d48a408d03 0x5940d0813d103d 0x19961418664827b) (w 0x83a40fc1690b6d 0x75c10b49898446 0x1fc41fc4235846a 0x6dc08947f187ee)) (q (w 0x1da42398762836f 0x11ce3b2876f0ed6 0xeaa3b4c3c50d0d 0x16ec43584631246) (w 0x1e5453786548ed7 0x248e03e8a848edf 0x1a5c4e88a850ca9 0x7743e0878f0efe))) (q (q (w 0x1f4041856300e2 0x2a142cd876c931b 0x1c400385c70f62 0x5ec226807d0426) (w 0x7744c680b90ac6 0x31205cc0ad0106 0x24a414a498d8806 0x2cc05387789253)) (q (w 0x24dc187844c931f 0x9e4344499792d2 0x269e0b284b4933b 0x26ae09f864f0225) (w 0xeb24d6c12b0b8d 0x59c45449af80ee 0x26c602480831532 0x26ce01088a907cd)))) (q (q (q (w 0x26de2d380551315 0xd12092c1250225 0x862192c347064a 0x9fc23249b98172) (w 0x8e42118a150daa 0x148c40389c1843a 0x1d8c1e1877303ba 0x1f411a48078ee2)) (q (w 0x8d62b18561100e 0x258415a8361074d 0x173c283882d10da 0x9ec52085d3146a) (w 0x156c232826104fe 0x108c36a80e903ba 0xf0c11a86b50466 0x1dcc2b187710ec6))) (q (q (w 0xde402942358ac2 0xc841fd84010eca 0x108c36a846504c2 0x3322e9c3d10466) (w 0x148c10d89c108ea 0x1ad45138a090102 0x1dc411a855b0ba6 0x158c2b081dd0ee6)) (q (w 0x44c0d98950819b 0x289c50480810472 0x1324480855b0d8e 0xf9c015423583ba) (w 0x7e411c81128ba7 0xd1c1ca8475097e 0x60400e802506aa 0x1194056895906b2))))))))) (q (q (q (q (q (q (q (q (w 0xef411a84fb0ba6 0x158c2b081dd0992 0x8e401485f48ec7 0x12fc0fc80710226) (w 0xad423a800712ae 0xd541a38937072a 0x74012834906ba 0x77426483590302)) (q (w 0x7e623285630ac2 0x11d44ab80710c41 0xd1c1ca8007056a 0x6c1a48355126e) (w 0x97c4c5898f0046 0x15840ee84c903f2 0xb4a0fcc7630ac6 0x148c4a8844902ca))) (q (q (w 0x8d4513808107b6 0x7e42ad86c70ba6 0x158c2b081dd0992 0xd644c5825e82cb) (w 0xe6c1c8896083f3 0x13240fc890106aa 0xd244bf423583ba 0x77423281f904c2)) (q (w 0xba2169c3d101d2 0x22ec31384930bb2 0xd74271843b0d4a 0x11940fc82610692) (w 0x158c0ee80e905a6 0x158c2b0823509f6 0xe520b2c165010e 0x7e41aa80ad14e6)))) (q (q (q (w 0x15840ee84c902ca 0x3363b680cd0ac6 0x12fc232821d121d 0x1194129801d137e) (w 0xe3a0b2c1dd0746 0xd1c40e84490766 0x152422f811283f3 0x7e409484750a02)) (q (w 0x60400e8025068e 0x59405689591346 0x22220b2c46503ba 0x25640c089ab142a) (w 0x7e60ff813f03ba 0x77428085530a71 0x28540d9894e846b 0x6c1a3823508ea))) (q (q (w 0x4fc0ff81f90046 0x11940b2821b042e 0x19e2066c0cd03ba 0x77410b821b03f2) (w 0x6ce1e1843682cb 0x60a0fcc9b90429 0x56c41b418388ba 0x55e07c815683ff)) (q (w 0x26ca10ac4531145 0x2b4048401b8036 0x8d6056839c8123 0x156a129c2890ff5) (w 0x10c11a42d38a4e 0xba629387b2846b 0xd021c7c0a5119d 0x2cc01d43918786))))) (q (q (q (q (w 0xe560d482148077 0xd0a1a0c2290681 0x27d2196c7d3065a 0x141c342426d84da) (w 0xcec51e87748737 0xc4350439d8efa 0x29bc4a98a888747 0x2a0423144c98e12)) (q (w 0x88c30244e38e12 0xfae1b083ea8a73 0x1cda2a4c4d513f5 0x154e3e586c911c6) (w 0x156e35882330e99 0x4622fac2290d09 0x100c19042838506 0x1d8e47a87948c43))) (q (q (w 0x1f0a320c6410e3d 0x1df63988775844a 0x1dca3d9c22507b1 0x9e43a747d38802) (w 0x1d923fdc8b10da2 0x18a410a47658fa6 0x6de0dd81b68fa7 0xfe20ddc2bb074d)) (q (w 0x122a1bec3f706fa 0x124c0a68807805a 0x12cc47784bb065a 0x12ea181c303055a) (w 0x1c220c1c4b30306 0x29743b640e781ce 0x12ce52d8436865b 0xeac39680770d7d)))) (q (q (q (w 0xc4440841bb8376 0x204607689988e5b 0x562416c92f0a51 0x56621b843b069a) (w 0x55e125816f02ad 0x5be10e8083042d 0x1952035c2db00d5 0x192c2354837911a)) (q (w 0x25c10080928c97 0x3860d680e08127 0xa4a100c1550ef5 0x3ac35248898efa) (w 0x249420182f89147 0x1a9217cc4630e12 0x1aa2458c6e701de 0x6542b548bb8466))) (q (q (w 0x65610f82210b1e 0x1292467c07911f5 0x275a18bc317063a 0x125a18ec6c711ce) (w 0x156438e85cf0412 0x129613481551422 0x1d12471c0e30d51 0x1c22477c747087e)) (q (w 0x1244cd48f58786 0x24060aa882091f7 0x26ea492c98b0fe5 0x25324a7c49f0042) (w 0xb94159494d861e 0x100440542e58c46 0x39e1a780e68c47 0x1b7e3db82790dbd)))))) (q (q (q (q (q (w 0x13d427883670825 0x1e8c50987768827 0x1dde22b84510f0e 0x1023c3c3c3074d) (w 0x69c38e492f925e 0x15dc3e24951829a 0x25fe13488bc92af 0x2a1c1e28a6f0d0e)) (q (w 0x7742334999800e 0x105e47984169357 0x1de21ebc04707ad 0x2102479c3fb07ee) (w 0x3a451d88e3006e 0x20643bc484181ba 0x158c37149b387f6 0x250608489409373))) (q (q (w 0x58c05689770469 0x155c011825c937f 0x1aa22abc89f10a2 0x3740748a3b0e22) (w 0x98423287fa8e23 0x181421787f490a3 0x124c36882d50b82 0xddc45489590566)) (q (w 0x244c012801f0612 0xfec3bc80af07ee 0x1b4c36586db0dba 0x26e437382d30dd2) (w 0xc26371856110a2 0x181426088590d6d 0x554219868d0b82 0x256437084930da2)))) (q (q (q (w 0x9400f83111152 0xb4c10386e90db6 0x214427389b90dce 0x2bc18486e30ac2) (w 0x1b5c1e184628983 0x1b9c05784c11266 0xafa260c3091372 0x1ade30284630a5a)) (q (w 0x21444dc86e70dd2 0x1b6418486e30ac2 0x105c35443098982 0xa1c213808300fa) (w 0x158418484cf04c2 0x105e4dc86e70dc6 0x12f4338898f0a95 0x5a425b88cd04ba))) (q (q (w 0x269421e844d09e2 0x105c44781c71436 0xc2426786e50dd2 0x26e437382d30ac2) (w 0x12da20bc6dd0dc6 0x57c2db4427899a 0x263c4794417882e 0x19c420b82610b96)) (q (w 0x1b8c2b086e91422 0xc2437289b90dce 0x1b8c2b089b2882f 0x1ba44dc86e70e2e) (w 0x105c3fd83090dca 0x1ba2184c6e30ac2 0x1b9c37185610e2e 0x1adc36c44179372))))) (q (q (q (q (w 0x1ba420b86e50982 0x1b8c4dc86e70ac2 0x98412e87fa882f 0x8b410184c28983) (w 0x181430e81ab0352 0xc3436a8a110a52 0x124c26084170ef2 0x8c012801f1152)) (q (w 0x1b2c36d82d30612 0x1ba44dc86e70da6 0x1812184c6e30ac2 0x105e4dc83090c1e) (w 0x19344c783830fe1 0x1de420b82610ff6 0xe0e371856107f6 0xbf42f482f70da9))) (q (q (w 0xd240d389670686 0x1a3406281d30c7a 0x1b8423183c9079a 0x7401281690926) (w 0x1b2c36d814d02c6 0x183c36786e70da6 0x9cc1c189b90612 0x1b8c2b087fb0dd2)) (q (w 0x15843fd82610b6e 0xc2430786050dc6 0x71c33742f79372 0x1fec2e686e50ba2) (w 0x26c05680710da2 0x35c06c86d90ef2 0x27fc36b86cf0c1e 0x28ec4208711006e)))) (q (q (q (w 0x158437482f701ba 0x257a17bc9b90dc6 0x12620a4c4790292 0x16720a5c2f10296) (w 0x28426542f18ffe 0x205c1d989ec85fb 0x8d40b189728613 0x13840ce4235928a)) (q (w 0x67616688eb12d2 0x1f3a1c1c3250565 0x204a20bc61d1142 0xbf224cc459008a) (w 0x28641c142fd81de 0xe0e1d08375059a 0xf8a260c1d908cd 0x111c48144c380fa))) (q (q (w 0x133e0a686668997 0x133c0d38943093d 0x1d34123809b0d4a 0x3ac29444cf91d2) (w 0x10c0d0454b834e 0x23a40a684cf0a96 0x20e20d0c74d048e 0xb743e94247806e)) (q (w 0x7b40fa8175071a 0xc6c30280410d0a 0x1bf440284370876 0xf4411980e90eba) (w 0x15843e444cf8d8a 0x1f042b187c68a97 0x15843e044cf899e 0x17360d386588b6f))))))) (q (q (q (q (q (q (w 0x179a326c5630f81 0x118c38483fd069a 0x1a5c42687af0796 0x6ac11780408ccf) (w 0x8cc1e887ea845f 0x3c44ff466f81d2 0x23b2365c4cf0d6f 0x9e43a586e501da)) (q (w 0x1b5e267826104d2 0x5dc36dc8bd0d45 0x14a2388c80d0e32 0x1c423e9c80d0dae) (w 0x1b2c36d47118dae 0x1b2e36b880d0e32 0x254c302858d00d5 0x1b6e20786970f9a))) (q (q (w 0x3c4123874b013a 0x1e443e981ad0d46 0x1b5c38886e50d96 0x1c643d1875d0dfa) (w 0x1f042a584cf101a 0xb7c2978808848f 0x284443413b8276 0x91c297c0ed099f)) (q (w 0x91c3d282348a97 0x8a410746cb815a 0x1c461e389ae8daf 0x8cc2a5c54b0d89) (w 0x7dc43a46c58f8e 0x1c66071898c83ef 0x24fa3c8c025068d 0xf442a547a58bba)))) (q (q (q (w 0x254c372864d0f8e 0x203438485b70f92 0x17c4365874a8a97 0x203450885cf0f92) (w 0x1b2c45986c50abe 0x193640680410a52 0x91a362c2dd0429 0xf2423146cb807a)) (q (w 0xd44082842f0bd2 0xe2c38581af06a6 0xb4a1a8ca110b9e 0x24ec3a545e98256) (w 0x25ec1ec820f0dca 0x4542f48733044a 0x16ec2ba86cb0346 0x28442e78247034e))) (q (q (w 0x158c3e383510d46 0x152c32685b70f92 0x1bf43ae87a3101a 0x22bc19b42478f82) (w 0xd4602485c6866f 0x28a427481d9036d 0x13a6496882e83b3 0x17ea2a5c26f0e2d)) (q (w 0x35427c80dd0ffe 0x150412545b78106 0x73c2df857b142e 0x1dec146871c8a83) (w 0xff41ff85b28c9b 0x105e20b84348d47 0x10d6014817711c5 0xd5c15982c70be5))))) (q (q (q (q (w 0x285c0c7824a8d97 0x19fc44b46e5839e 0xcea33fc1cf04a2 0x1dc39845fb8bf6) (w 0x21942c346fd8d86 0x141628282468b0f 0x1412399c9270495 0x13b61b0843d09da)) (q (w 0x8423a5c0af110d 0x261421b475d912a 0x1f0607484348f47 0xce23e3c5090c05) (w 0x87c0ab47c98ff2 0x1db20abc137039e 0xde412343a38746 0x76e0ed824686f3))) (q (q (w 0x91a28ec51d048d 0x140c12345018a02 0x111e22382468a07 0x91a226c4e70899) (w 0x139c1bf44f789ee 0xdd61ba824686ff 0xe021bbc377048d 0x774123438189ce)) (q (w 0x146e28d824683bb 0x112a3e9c933048d 0x247c123444b89ce 0x1fc64d182468fd7) (w 0x91a3fac9e9048d 0x210c12347f99352 0x198633082469013 0x91a375c6eb048d)))) (q (q (q (w 0x139c2f2480d9406 0x204e2738a048bcb 0x91a291c523048d 0x13fc12342cf859e) (w 0x1eb627387ac89ff 0x91a41cc995048d 0x258412344bf897e 0x21464f682469087)) (q (w 0x91a432ca31048d 0xb8c12342e785ce 0x21d64de824685c7 0x91a44fc99f048d) (w 0x794123446788ce 0xda61b4824683cb 0x91a174c4e705d1 0x139c0f148a1916e))) (q (q (w 0x182e273860a83c7 0x24205dc4e70175 0xb04123409189ce 0x5ee273817a8583) (w 0x91a232c465048d 0x2564123436586ca 0x17562ea8246915f 0xdba33cc679048d)) (q (w 0x334123436f89ce 0x11ce2738472819b 0xdc20b2c165048d 0x139c044437189ce) (w 0x22ce27389968113 0xdf2445c88b048d 0x1cb4123437d89ce 0x155e2ab82468e5b)))))) (q (q (q (q (q (w 0x91a260c4c1048d 0x132c12342e585ca 0x139e27387768997 0x91a184c309048d) (w 0x258c12343838706 0x22de4d582468eef 0x91a0ecc1d9048d 0x20a43a442478a3e)) (q (w 0x1f4602487d08a3f 0x1dcc3b184290d4d 0xde40e082348853 0x70605680bf1026) (w 0x190c50a855709b1 0x204c021813d1336 0xc4a09ec16312ee 0x116415781c5033a))) (q (q (w 0x26fc45c899b122e 0x5dc05f813d0382 0x97405e802704fe 0x58c02180ad110e) (w 0x97412f8043107e 0x28ca013c0ad02c6 0x8d43d48a610c42 0xa042af82f7122e)) (q (w 0x70413080270506 0x10c0b1825d12ee 0x9e44d807f015a 0x101413784a1049d) (w 0x6d408940bd813a 0x59c4cd413d8372 0x28444c419d8086 0x24dc0128882836b)))) (q (q (q (w 0x225410741b98092 0x93e11186c28383 0x1672140c3c30f25 0x128c2ce42838b56) (w 0x2362c3808c855f 0x118a189c42b0dcd 0x73c06344059062 0xe6e1cd8502818f)) (q (w 0x10ea215c40f0a95 0x11f41d644a18c3a 0x6160c2828488fb 0x92a142c4010189) (w 0x2543e741a18342 0x239c488850e812b 0x152e07186e68947 0x225a2abc0e30da1))) (q (q (w 0x73c2e8458786ce 0x1d3439e84048c43 0x1d8e18987928c87 0x31447a8aa50dcd) (w 0x20c60ad88829027 0x196c31d893d0a31 0x87c11085950ae6 0x1b9c04e87928a33)) (q (w 0x834005820a907f 0x4b402184ae8017 0x18e42ff44af8212 0xb0e1b382c28bff) (w 0x1ca42178a1d0bfd 0x82a2ffc7350e42 0x944145814d1386 0x21642dd85750c66))))) (q (q (q (q (w 0x150231cc1cf0d1a 0x28442ce85cf03a2 0x99433641d184d2 0x1d2420f86e28a83) (w 0xaae22c82aa8cdb 0x44a44dc2330fb5 0x8de155823b046e 0xa4a0a1c3510285)) (q (w 0x224434b42ab844a 0x1c9c295820e86a3 0x1cdc4c486c88a57 0x117422c88fc8e4f) (w 0x2a601680a89123 0x168451b811f055d 0x42c22d84590926 0xabe395810f0222))) (q (q (w 0x1c403b838f0d79 0x108c36e8895041a 0x71c2b1898113b2 0x43c27f856d1116) (w 0x20e4395810b0222 0x1c5a45cc45908be 0xfec2e484630516 0x1e740b484b4917b)) (q (w 0x16ec32984f1087e 0x4443d6845d08b2 0x238e0e3810b021e 0xd844bc89851179) (w 0x1e6423c8213112e 0x116c22c81c711c6 0x22e42b187a90f5a 0x444087810b110a)))) (q (q (q (w 0x2041d6856c917b 0x8cc10b86bd00e2 0x44408585c9043a 0x15b62dd886b021e) (w 0x2cc05489e104bd 0x1bc4430856d13b2 0x1ea4087810b0222 0x1af4040821b022a)) (q (w 0x4442b689d907a2 0x124c3d4810f0216 0xad423b82d28153 0x1ea422d84590152) (w 0x221445c8563117a 0x2a6088810f0216 0x194c27881c70075 0x28dc3ce843f0b76))) (q (q (w 0x1eb4054883d134e 0x117422d84590ac6 0x43c08588851172 0x9c4ec403b8222) (w 0x43c088810b0b92 0x260444287a91172 0x43c01d810b0222 0xbcc04a87668153)) (q (w 0x12d40c1889112a2 0xee415a87130f3a 0xef44ec820f00e2 0x172408f857510a6) (w 0x168451b85bb0de2 0x1ea44c080a90926 0x1cac22e845b08b2 0x42c44288b90076)))))))) (q (q (q (q (q (q (q (w 0xee2b18111021e 0x9e435e85430db9 0x172438b83d113b2 0x100408781110216) (w 0xec3c485630f52 0x444087810b110a 0x2a623082d2812b 0xa2c44782130f45)) (q (w 0x284438b861d04c2 0xdfc054879908f2 0x11642b187a91302 0x444085845b0562) (w 0x2543c48401021e 0x43c08588850076 0x9c15740958222 0x1bac0e385630f52))) (q (q (w 0xec04a888b1072 0xee158845f08b2 0x44444582d303bd 0x158c3d484610076) (w 0x19fc169872a812b 0x1e2438b83fb08c2 0x180a054c269057e 0x12d43ce843f07c2)) (q (w 0xfec3c480a9029a 0x2543d68717057e 0x1d0c134845d08b2 0x43c08588850076) (w 0x2562b187a90222 0x72c1e483cd0af9 0x6a4280856d0e2e 0x156438e81c70356)))) (q (q (q (w 0x1bdc227845f08b2 0x1e740aa82690eae 0x117424989fb0b42 0x42c442803b0e86) (w 0x158c3d48111021e 0x11dc15a8479022a 0x116422d80950f32 0x4440ef888a8153)) (q (w 0x20f4395898103a2 0x158c04a87990152 0xec3a1845b08b2 0x444087810b110a) (w 0xe0201dc7a10ac2 0x25619880cd02f6 0x118445989750705 0x6401180c28153))) (q (q (w 0x42e10984668187 0x692087ca9b0f95 0xad41a841118f22 0x74640d838082f7) (w 0x68c418812b02d5 0xdea0b5c0491106 0x1e3a0f0c03b03c2 0xd844228a850cda)) (q (w 0x1f40bb8083012a 0x74401d835706ee 0xec1ab83930106 0xea443684a083a3) (w 0xdec05781e0855f 0x11404181d11186 0x1c40bd834483a3 0x74402281e706c2))))) (q (q (q (q (w 0x13ec2af899883a3 0x3ac02583490876 0xd5e2b184fa8563 0xac41a282b50752) (w 0x173c2eb886d109a 0xdfe04a804506c2 0x35c00c839710d1 0x262c1a1837b0c7e)) (q (w 0xac2227c04510c6 0xa54130844f100a 0x12c07581ad06fe 0x1a0421d404b812a) (w 0xd241ae80290ed2 0x1f5c48642b186c2 0x21b430e84370ef2 0x3742b188f10752))) (q (q (w 0xd1406b82b50ac2 0x1c415888631316 0x7440f3807d06c2 0xe0444f42b1808a) (w 0x229c18684490056 0xaba1bfc01b068e 0x13841bf82b506ae 0x78415488ad0692)) (q (w 0x6c0ff816b0226 0x12c24989b109b6 0x1f41b0807101d6 0x25402281d103ce) (w 0x6e01d82b10106 0x12e1b0807106a1 0x1f8a04ac01b0109 0x98441584030192)))) (q (q (q (w 0x1874149843b0872 0x8c00c8a110b9e 0xd541cb839306e6 0xecc40a803b0692) (w 0x22d204ac563012a 0x25600d80950ac6 0x22d44b8855f0e4d 0xd84038820f0a56)) (q (w 0x16ec2ba87310b62 0x5ac4cd849282d7 0x221a0b5c0450036 0x27e417581b906be) (w 0x16d421c41d191d6 0x32447383fb041e 0x8fc03789150a7a 0x25040e280f500ba))) (q (q (w 0x1140dc8917110e 0x143a0f0c3750692 0x284409f85cf0a7a 0x784249812d125a) (w 0x13dc1ba83830d96 0x2a408a81d1089a 0x1c40b584610c3e 0xec02283b10036)) (q (w 0x8c1828019004a 0x254179830d061e 0x1d3204ac01b010a 0x157c40940a98ec6) (w 0x18d44388779085a 0xd444e882b50756 0x35c07683610d2e 0x8c022800700e2)))))) (q (q (q (q (q (w 0x8e186809500fe 0x1a04ac4fb06c5 0x1c415a83b3075e 0xad4025412d86c2) (w 0x8c4e383b3000e 0x12e4e8812c8047 0x1b2c05b83970185 0xc94014884506b6)) (q (w 0x2141d98347068a 0x11401180dd0036 0x374098401b8076 0x1c1b0807102f6) (w 0x6e011801b00fe 0xf6a011c03b0565 0xec3fc40b78076 0x44e01d81128187))) (q (q (w 0x1062096c03b07a9 0xec1aa41318076 0x74601d8a1a82d7 0x2a320f0c03b10e9) (w 0xec0df41e78076 0x7fe01d8364837f 0x5fa02dc03b00b5 0xec092417f8076)) (q (w 0x6de01d81b6824b 0xb92157c03b0605 0xec11a42b18076 0xace01d830a846b) (w 0x1f420ecc03b03b1 0xec09e42e58076 0x4f603b86d68077 0x260a175c7c90675)))) (q (q (q (w 0x124a181c29d053e 0x1ce414f829b0fca 0xe8400d8a7c8617 0x534007833c86ab) (w 0xa6434b84ab0bf2 0x1d7a007c29f0536 0x1340e983578ac6 0x1a5c2fc833d0f9e)) (q (w 0x6f4349829b0532 0x83a007c00f034e 0x1d7c11281d30e0a 0xb40c881930ac6) (w 0x12ac2fc85bf067a 0xa6c14c86970b3a 0x1d440078493053e 0x28843c38752801f))) (q (q (w 0x27442df8835022a 0xa7414c86970b3a 0x123c2b1875f009b 0x20c219ec1c7001e) (w 0x151429941b7836e 0x1340c784810522 0x1d7c41a896b044a 0x173c33185bf0c7a)) (q (w 0x167434684ab0ac6 0x126c14f829b1422 0x1d4a026c493001e 0x6dc026429186aa) (w 0x15843b0833d0226 0x13600781c703b6 0x1d520dbc12d06a9 0xd6e3b0833d92e2))))) (q (q (q (q (w 0x12ac0a685610b4a 0x13414e829f0536 0xef41e18290809b 0xc0c46686630a6a) (w 0x1d7c3b082250a12 0x13400785630ac2 0x107c1e18356809b 0x3b405786d30eaa)) (q (w 0x227406c86b301ba 0x1ce414e807100ee 0x3c026830b0092 0xfbc05787548523) (w 0xc0e14e829b0136 0x3b411286250da5 0x37439c85630ebe 0x214007830b108e))) (q (q (w 0x17644528303113a 0xa443c0860d0c0e 0x3c026830b040e 0x28343594291874a) (w 0x1c403f80291442 0x26840d381bd09c2 0x1d4c16681b905ca 0x3c026830b0522)) (q (w 0xf640ab85f0801f 0xe7c396404d84d2 0x202430c84ff0046 0x131428041b9888e) (w 0x14d424085070baa 0x21b42df8663148a 0x8941e183a70c1a 0xa7414c85630ebe)))) (q (q (q (w 0x1d4c0078759088e 0x6e42b0835a837b 0x1d6414e829b037a 0x1f1c3b0400f801e) (w 0x3c2b185610ebe 0x1f1a007c29d053e 0xcf20dcc29d053e 0xa7414d807f0eee)) (q (w 0x1acc1de85610ec2 0x6f62b1875f07a2 0x105c0df834f0d25 0x12b43a8897709ca) (w 0x231417187eb0962 0x4c420a82e70fa6 0xa6402980ab07f6 0x1aca029c3790536))) (q (q (w 0x181407480a511a2 0x1d54029873904d2 0x1b4c14e829b12e2 0x158c0de87610846) (w 0x19844bc40538ac2 0x25c43aa83790fd6 0xa7414d80530892 0x14e2b087610ac6)) (q (w 0xf0c055c88d074d 0x8940dc80530ea6 0x158c2b0875f0ec2 0x1d6c007829d0532) (w 0xa7414c8786801f 0x4c622382b280a7 0x2aa0dcc1c710e5 0x60a055c29d0532))))))) (q (q (q (q (q (w 0xde408141bd8622 0x6fe04188a08207 0x1c82148c5610ec1 0x27ca171c00f037e) (w 0x10c3af80db0bd2 0x3c390830b0ac6 0x592172c7590eb6 0x3c39082e50162)) (q (w 0x1acc1e280aa8163 0x3c39080b100fa 0x2c608082e30ea6 0x1acc172c07d071d) (w 0x1c8407180e90da6 0x21e40d94303801e 0xfec181835700a6 0xb8c3a9875b0162))) (q (q (w 0xa7414d897080a7 0x14c3aa85610ec2 0x6b42db40538eb6 0x18241de80bf0e0e) (w 0x3740778693069e 0xa6441980d5005a 0x3c39080830536 0x6b417840b18142)) (q (w 0x2c43a880490e0e 0x1a4c06e8833005a 0x20c05080d501de 0x1d4a024c00f0e42) (w 0x21f2058c0490156 0x1d7c359807d0372 0xa7c05883c3078a 0x1d4c0078721053a)))) (q (q (q (w 0x21ca024c0530092 0x71c029829d053e 0x1acc03e887d00a7 0x2ac1e183c50ebe) (w 0x1d6a055c00f0e42 0x87430282790522 0x1d4c0418053042e 0x12436980e30156)) (q (w 0x30a007c00f0e42 0x852024c2a906f6 0x14e29b85350a1a 0x1cc435080eb03a5) (w 0x7a42b940ab8f86 0x1744302822f0352 0x3a411186590cce 0x111c29140b1801e))) (q (q (w 0x118c201878e8187 0xa4648180da8373 0x222214cc4471212 0x159a14dca110b9e) (w 0x96214ec00f0066 0x66c12cc14d048a 0x1840f4858f053a 0x83c10581d3038e)) (q (w 0x1cc42d887c30efa 0x15d43b6879f0df6 0x98437888610b76 0x98412c429f8536) (w 0x142b34259838e 0x1843d882590916 0x163c2d8877d041e 0x16ec2ba832703d2))))) (q (q (q (w 0x6340e9879f0536 0x3c37d87c30e62 0x199c1178572800b 0x1b0c37d879f001e) (w 0x157c251425994b6 0xaa633c87310dfa 0x1c7403a859f0245 0xaa441b86670cb2)) (q (w 0x1b8c0518665038e 0x9d40b887c50e92 0x3fc13b82650352 0x1184361877f0f3e) (w 0x1d60078a8504c2 0x1cc437e808d0419 0x1d2405185870cf2 0x7a40f981f50dc6))) (w 0x964115827104c6 0x1b0c3bf8a8500ea 0x7584c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170374),(1,24846642993039092099235815724867576661325478240270),(2,9150666050926557913120),(3,1753174),(5,767611684168065468537604784168),(7,67),(8,1117019163908825146),(9,55616786528941771532173456),(13,14161666199),(17,14228750536),(19,14429937839),(20,10201727009),(21,136354878382234),(23,12322888955985366491143),(28,96768432914478),(29,98967926202513),(32,3758489632),(36,623996741871657931576532607090),(37,235859405758615),(38,53175488817531951890484527190117826592),(39,136355549855927),(40,15772434541),(41,62476170258210127769589112657001414690),(43,100615649869910),(45,139100771770536),(46,1490998),(49,129361814882669232803545114),(50,52174511276858908223245567086349860904),(53,25942769225122153660669548427196984680334556897306),(58,4868350297857690316886413148545056),(68,119861331779699),(69,132503365976118),(71,990911227651121309),(72,986391685038006387),(73,7969808679346279465096),(74,5030579864127805789325674978476054),(84,104581233963612967367802962),(85,1117024661198209072),(88,247615513834305575259969101846),(91,119311441690777),(92,1121499123834839191),(93,8486484176836486152307),(94,940939013525403961419945697309),(95,118209782341786),(97,76171477279255116050219122),(98,6174670880),(99,4243233054552609906714),(101,139103993290909),(102,102816619053134),(103,118211393167510),(104,14698537110),(111,131951865561121),(112,32438747373585),(114,30789479899153),(115,48383813427217),(128,15772385499),(129,8486488680436113793138),(130,14905419600110310195234),(133,68312352552513622515048562),(135,1135043459901522009),(136,932353986262253710),(137,12081004712),(140,103366643802269),(141,13208413748962376736809),(144,32947139636544433371283490),(146,824257699667894444),(150,136903762043084),(151,544757697290793402271590973580),(152,1058472920723611762),(157,31737992514565309171515449),(158,11437526309087280939033),(161,74962256293718162515812518),(163,132505044115611),(164,9150666051479267647654),(165,136355549880457),(168,2170465435547780508135207559380998),(171,52174531574135881641439197620817240110),(172,1010265462141132818458998226976),(178,842273745968218226),(181,132505379938511),(183,118209782366265),(185,4612095894375950057504),(187,1286289),(189,109407246106646),(190,12214255649),(191,98967926169768),(193,1058470170803470504),(194,1135011022429913265),(195,1135039063264977071),(196,11806479189566281744401),(197,1067464173972308110),(202,7870322672225898957079418149060642),(206,129208052793519),(207,837748700964577338),(208,6369290704535133238451958136061979),(217,1585333595462623264),(218,11745337494),(219,1121523315238363340),(220,1080983763242188829),(221,846820506821127387566534443087),(222,1058470171944321192),(223,120410953146482),(224,30790016876566),(225,131953543487662),(232,842273747646120104),(233,66524144861216),(234,2312442300355490579888528234397714),(236,8892371076209278574706),(237,102816485367922),(238,102816619585650),(240,986406526230118514),(241,8523233532751855820915),(242,76473598062703732787036274),(243,127008023109782),(246,66527433523256),(247,16107413520),(248,120960977158294),(251,8523229028602338467990),(252,1121499123901980838),(253,1860035030454681622),(254,134704335896755),(255,69823546729544850863652978),(256,481918149437284378),(257,1585333594590093344),(266,31738066224962816346259490),(279,25841274978329),(280,9150666051479267909830),(282,12550791322),(283,75264155630656302309892268),(288,136351858475181),(291,8671010163818981802098),(295,131951596347447),(296,517946396431958042),(297,34712057819312087065533747433496526225899220492322),(298,517964540790104090),(299,100615851294873),(309,11585118260682304167978),(310,14020088509751536082989),(318,1966113),(320,1117012560395837527),(321,303),(322,68725584298016),(328,129207784095886),(332,129208119640178),(333,1117024661197520928),(334,14351922699557398528015),(335,74962256289203565623631904),(336,156547503123609431374476603121202731696160),(338,4026990640),(341,1441218405239021600),(343,71032730763038616089059383),(344,1058472920589369458),(345,129207784661199),(348,15772287183),(351,68727262109756),(352,118210050842738),(353,6937391256114866212516770131591240),(354,127008761258150),(356,871585959134056323021737222176),(359,71032952232058840738758770),(361,15436537977),(368,118209782194321),(370,120408805449881),(371,1049459124130234482),(372,9298239943588354654264),(373,55497297290311987246705503494408912910),(374,129208053096635),(375,2914855805465093472273),(376,6752183897313234911246),(379,1277980),(380,8043708243432174190624),(382,10537320593),(383,1040432681274695833),(384,1630361895557636173),(388,571996610391591634844800704626),(393,104581233684353502224728123),(395,1630361895557537869),(398,11807033183452638183479),(399,6862873409089941487648),(400,66526627987481),(401,120410617782426),(402,113813212414094),(404,129207784546474),(406,1080990368231252039),(411,481935193277063238),(412,1504246261309063182),(413,1504246261309030414),(415,118209245290641),(416,36574286102347181071794201),(424,47834259308566),(426,127008090284239),(428,13960339627),(436,1058472919582482546),(438,1085496717511073962),(439,1058448728984338547),(440,842273197286178931),(442,118211795902578),(443,120410819158130),(444,120410953375858),(446,986405979695562867),(453,1441220608355901472),(455,120407060586646),(456,4464634533977860276256),(458,31738066224962816346284066),(461,7748434218219788238904),(462,827014676889565655717609332750),(465,1080977169930641423),(467,1540279456911474758),(469,1540279456911474710),(470,1540279456911376406),(471,1540278906820018198),(485,15052993573043099418649),(487,264946674421302480245042307086),(489,2434136767347830231678982132613144),(491,1035941726299537583),(492,1441220604195176480),(495,136354006221005),(496,14765744211),(497,1310870),(499,126458200187035),(500,1558296054712647754),(501,1558361475721682970),(502,1558295503815794717),(503,1558295504352788506),(504,129207784177818),(505,9298140883638609731611),(514,8043618171435868438560),(520,2515266406971510306941989988876316),(521,916151799441142539984130727986),(525,119856431841313),(530,128652524994593),(531,1085496716369961130),(532,827020117203327869744820748302),(533,563016481592795165),(535,14942425704639981224002),(536,129207382007965),(537,68726725247035),(538,10200817688),(539,193520221224992),(540,193520221159456),(541,193519952724000),(544,194620672491619),(545,194621209362531),(546,194621209395299),(547,129208120270962),(548,15705358563),(549,15436898419),(550,15705333875),(561,6174736416),(562,103366643867762),(563,1017933376915914866),(569,7505070978810781986970028349177906),(573,76171182131347190535766170),(574,103371717906723774963310614),(577,14429691937),(579,1621353597059530792),(580,108816532174561988472799270),(581,463901001343385614),(584,1121523315976364201),(585,1425454),(586,16107307041),(587,1441220604195176496),(588,8523418198480667705551),(591,96218006110353),(594,4612167936026800947247),(596,14429692057),(597,58830449360938),(599,1058445980138340519),(601,1585399020431048792),(604,1585335794216992797),(607,842274297670320242),(608,8338910223695510675570),(609,12282232985),(611,100954604024655382099607599),(612,9298122869241979469856),(613,129208119681138),(615,11745362077),(616,1139539913509036205),(617,129207784308911),(618,1135039063399170220),(619,1121514516997619865),(620,138554237534383),(622,1085496717980688557),(623,1117024659184517152),(625,9298086840444423700512),(627,1666451723256750181),(628,91282754466637057448337422),(630,97863179329587),(631,119857237147681),(633,1085463728604979342),(636,100953275899619970961244239),(637,136353804386393),(638,131955221045329),(640,134155586650226),(641,134154512908402),(642,124258908258418),(645,16107405345),(650,13724918087124272185396),(651,13724936101522781667380),(652,4126125166683064173639764228620411048397471778),(653,136905641074802),(654,136905640812658),(655,131953878859837),(656,120409141239978),(658,15772016806),(660,4026925088),(663,11745337497),(664,102265117949968),(668,32989040082969),(672,33798608172834084806772845579677294219875745857570),(673,118210050629785),(676,9298240006267967471788),(677,136349911810081),(681,113648325319781065383968884),(683,102265050841121),(684,481918149437308975),(685,1116994972370288697),(686,11806974655894640771104),(691,1751936541212688390),(692,13651153631026661179442),(693,14315123789751604543522),(695,1823994135250616326),(696,1842008533760098310),(697,15089887040847405711394),(698,3449143),(699,68723436568618),(700,2810167),(701,3547451),(703,15053101674829869383732),(705,3514641),(706,1040449725382910154),(708,3186971),(710,3514653),(711,14315123789751940145186),(712,14499591230488700059682),(713,10884029392041627942946),(714,14794739135668052885538),(715,11585037196439035723823),(716,3187043),(717,463919145969901590),(718,432),(720,8560329705972183711912),(721,571996609764109550677930729494),(722,120409074057386),(723,11812593819),(724,176477522493472),(725,3547439),(726,247603725700719154157431570448),(727,32989308665882),(728,1080990366620311591),(729,14315123807345938333762),(732,4612208486565724749856),(733,420),(735,3547447),(736,68723436552224),(737,517946946456313882),(738,118207768830094),(739,1040455773099507878),(740,563016481593032760),(741,14020088512500852293692),(742,11878719513),(744,30790016974870),(745,1117019165788070071),(746,1058473471284396146),(748,3547457),(749,3187015),(750,15089999657227509891106),(751,544983387359035417),(752,13872496542762075299913),(753,3318099),(754,837770147146154099),(755,15052993570294320398402),(756,100617059360889),(757,1085496717980852429),(758,1540278906819895321),(759,85216178167858),(760,1441220604195110944),(761,114363102445713),(762,544999332492271641),(763,16617195862012337906097615151594356742),(764,3514703),(765,1945599024791339022),(766,3187027),(767,62478746290120709115696003224871436342),(768,297140974714950986839901093940),(770,4026990624),(773,986405978688839795),(775,1116992773615460380),(776,3383643),(777,68725584363552),(778,56826525286097205461726660409856114694),(779,3514715),(780,1085496717980950733),(781,11585118278274758623261),(784,517946396499173398),(785,563016479982411856),(786,1441184320109936669),(788,2454431560583041301546289728946210),(789,9298001285247925452954),(792,8855432564711244300430),(793,11585073225236054728730),(796,52895744001403356337938458),(798,3416427),(800,1116994974383554617),(801,74961444560395731504414752),(802,972895730301067417),(803,1062978719843696715),(804,1135043460169924701),(805,108205650081569638412247110),(806,2176927492972508094490),(807,102816753819802),(808,13282196222755958546472),(809,3449203),(810,12618090910408166268950),(811,131955220938833),(812,3691380761),(814,127006881923177),(818,139100771729565),(820,2028456387322359838346025126608914),(821,87971265175567),(823,544979538531262481),(825,10335035415),(826,100615380738099),(827,1441184319573041169),(828,846779546565034098),(829,12618090910408166268998),(830,2214813719),(833,8486340044054076768371),(834,66528238829624),(838,416),(843,428),(849,14315123812294747291714),(854,13892821137),(859,14698094737),(866,31738066265495212992593954),(870,37783396492985339107278880),(877,2535548808413805732673688350990362),(879,1135033560404377661),(882,6369444173129812637842476311650351),(888,424),(890,846853145309220565352855535686),(894,1080963976328306711),(897,1504253408134668358),(900,5906235424),(901,1441218403963764753),(902,68725382709277),(903,11806461172968749006865),(904,12618117929805699014681),(905,517972787932479526),(906,4464634531778367258656),(907,563016481593065532),(908,6107562013),(909,27808651491857247890653213),(910,26391433527334),(914,463901001410535438),(921,52174227238944534428444760434744295430),(926,963872582959571002),(933,14698274976),(942,30239925518358),(946,1135026966689980494),(948,684626314170916880),(949,8080367507011749019670),(951,6937208072123024176724667607474198),(954,136355548438583),(955,986407080079573106),(956,138553096110173),(957,32989308600346),(958,136355549462585),(961,106394622638973023098208288),(965,3959816221),(966,1135035763588415581),(968,113812742430862),(978,1012672735531866478068896120864),(983,1585317101915709472),(985,11806479223651947700256),(989,871585959134110393705593700384),(992,1245217),(998,68725382578205),(1002,37783396492987540009615392),(1003,113809990828177),(1004,1117019161626460249),(1005,30789479956497),(1006,136355549216857),(1007,3449209),(1008,1135020365459718225),(1009,1116978479696125980),(1011,517249969341432039186687935647780430217282),(1012,96768164479022),(1014,86321998774417),(1015,100616052613262),(1016,1058448729051447410),(1017,13892796566),(1018,1121511768218574962),(1019,102814874517649),(1021,138550948626493),(1022,72538648572195291275821096),(1023,130872972157180921396854798),(1024,3481959),(1025,71946493676244855658828510660783128590),(1026,353),(1027,644071375254183978),(1029,66526628208720),(1030,8338914727845095194738),(1031,108202661326189092844003375),(1032,120407060586638),(1035,1040455772025569454),(1036,14765744330),(1038,1035945575932575886),(1039,15772123323),(1040,11142297321521979711530),(1041,391856603189739542),(1042,131956026343517),(1043,1540340479873966102),(1044,131951864815675),(1045,1117012564556595289),(1046,1080959577744703520),(1047,11142315338119512449038),(1048,113811266068653),(1049,118209782169742),(1050,1396182408629731366),(1052,1099002566443196530),(1053,15772115122),(1054,1044962122311065775),(1055,9150566931048664883227),(1056,14429683745),(1057,1098993770350174322),(1058,10470228001),(1059,113811198836890),(1060,4612095889977903546400),(1061,138548062683182),(1062,3514721),(1063,12765664862997775466522),(1064,1017928976990388338),(1065,3481935),(1066,1558330689396105298),(1067,126458200187051),(1068,3416379),(1069,9150404799263056519191),(1070,9298154412583192723617),(1071,1630427866859126826),(1072,3481903),(1074,120410953048178),(1075,1040432681274695830),(1077,3449175),(1079,3088727),(1080,14026506272),(1083,1117010367546597430),(1085,3416445),(1087,13892845725),(1088,13893066912),(1089,113811266068650),(1091,11745362074),(1094,343),(1095,12617998514),(1097,2892079),(1098,311),(1099,63779392602162),(1100,11745312918),(1101,544961395582771217),(1102,113811198787734),(1103,1121520564311597170),(1104,120410952876146),(1105,136349106503713),(1108,1040432130981970062),(1109,1040443126635159694),(1110,7896143326083057901743),(1111,842273747041992818),(1112,1116981226327212048),(1114,136351656902713),(1115,8338910223695779127410),(1117,702645112874147868),(1119,129206173802669),(1120,12282183713),(1121,131955691233424),(1123,6369300612288459218998474782474287),(1124,1585335794418778144),(1125,120410080493651),(1127,11437373171306787553299),(1129,10738581527),(1130,481935743771099215),(1131,96723215973965194959642656),(1132,129206173646957),(1133,9150639005135377129515),(1134,3652689537967054798854),(1135,129758144454826),(1136,837748151007264784),(1138,11142315338119445266446),(1139,136349642858551),(1142,12617998496),(1143,8634112156672665083962),(1145,1135018167242014813),(1146,66526292607008),(1147,963883580156223566),(1148,14020088505352482938909),(1149,1035941725963935914),(1151,13208332681418425950255),(1152,91277847448039477437923375),(1153,15772434587),(1154,1058466322848465038),(1155,11812593830),(1156,15772434575),(1157,968388282986971311),(1158,1135026962529230864),(1159,12684034080),(1164,102814606041230),(1165,1080992019110232231),(1166,2312442300355490579888528234397719),(1168,100954161410918086504472593),(1169,1080981570595250265),(1170,13960339606),(1171,247607957310063223078939590662),(1172,11807051246232075108384),(1173,2312442301262406305528384630046738),(1174,131951059410991),(1175,1080959577744670752),(1176,1035946125889749142),(1178,3449191),(1180,15052993575241854238749),(1183,66524480462880),(1184,131953543487632),(1187,15052993573043837698114),(1188,13872496542762007986201),(1189,123617277286604795088936994),(1190,129206509420719),(1191,132502896509073),(1194,10738679953),(1195,1135039051452530730),(1197,1035945575932321934),(1198,1103503417425625244),(1199,9150666051479267508390),(1202,50031738830877),(1203,14905419600110645796898),(1204,1040455773166624934),(1206,129207784562863),(1207,100616052621465),(1208,68725584314442),(1211,102816485294234),(1214,120409141239986),(1215,562982392168710161),(1218,115458788237401),(1219,1040449725517127830),(1224,1035945575932231822),(1225,119861331804371),(1230,702640715096104976),(1234,1085494518957400233),(1238,8523413693231168676015),(1240,1058459724167897239),(1242,206716307021912),(1243,932341340938920081),(1245,132502896590993),(1252,1135011021960085660),(1253,13892706350),(1254,10335993889),(1256,3514711),(1265,1058472370632253582),(1267,8634098664021563957402),(1271,1035927981598662798),(1273,96218408771726),(1275,1135039063399309484),(1276,8523413693780991590574),(1277,15839617250),(1279,14698152081),(1280,11807051246232075173920),(1283,309515236398254127625273671714),(1288,413),(1290,124806650757288),(1291,11437499272096421175334),(1294,9150404784419448447030),(1296,1044962121573064870),(1300,1040432681274720431),(1302,11437499272096421175318),(1303,1121521114201645228),(1308,9150620988537844391975),(1309,10470162465),(1311,1612413468081176614),(1312,175929981108249),(1314,1693419987324821559),(1315,13208332681419566997542),(1317,1135043453861175351),(1321,111829881506892948957519927),(1324,1080992565912002603),(1325,16107372577),(1329,1116994972370542650),(1330,1135043455740772441),(1331,1135043456009175133),(1334,74962256293718162583183510),(1343,129207784521915),(1346,131955757875289),(1349,118209782218897),(1351,9150422813659686715424),(1352,9150512881256066572303),(1354,8634040080387332194393),(1360,136355549724761),(1361,1117010367815032890),(1363,102264782405665),(1368,96217536315537),(1370,126454374121488),(1371,932345738918305937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1402046c3610a05 0x1be207fc1c70a0e 0x48e07b80fd148e 0x1324271834f0ed1) (w 0x7a61e1843a82e3 0x1f520f9c3c50875 0x19a212cc40f04de 0xb34118426f801e)) (q (w 0x9c628f86048463 0xa54149813700c9 0x121a032c5d90af6 0x2a1425942758c76) (w 0xa7c2e7855c8553 0xa0c41742e39422 0xfc06942838f72 0x37c21b430381e2))) (q (q (w 0x3bc24f40df904a 0xc9e33a85ae8617 0x4f206fca8501bd 0x3c0a8433d823e) (w 0xd5e007856e82a3 0x10421adc00f0ae1 0x3c2d9435f801e 0xd9600785e686c7)) (q (w 0x21bfc00f0acd 0x3c3f34001801e 0xe0e00786008703 0x18a2150c00f0541) (w 0x3c2174393801e 0xe860078926872f 0x94a1d4c00f1271 0x3c1e54253801e)))) (q (q (q (w 0xf1600788028763 0x251a1e5c00f07a5 0x3c03543d3801e 0x566007815880d7) (w 0x1b6a09dc00f0275 0x3c50343d5801e 0x1046007873287b7 0x1f12007c00f0d45)) (q (w 0x8d220ac6130abe 0x16c40e04235815a 0x22ba0e0c7310926 0x2cc0f044178146) (w 0x41c11f853e8833 0x157c0ff89c9073e 0xc843e181c1025a 0x1b0c13080c10446))) (q (q (w 0x35c2d2852112ee 0xb9c191802700fe 0xfe400f841900e2 0x1cc41bc83f507f6) (w 0x41e0598865115e 0x296a0ffc7f70dc5 0xe0211fc50b0a86 0x1f142008971093a)) (q (w 0x149c20a855f05be 0x10f415787b9000a 0x24d42d8846d08d6 0x1a342dd849310f6) (w 0x8c39883d7062a 0xd5416380cd0f62 0x41c3c7879f0662 0x195a157c2b5047e))))) (q (q (q (q (w 0x235419b88250fee 0x1e3c16882990f72 0xabc3b682b5020e 0xedc1dc836106ea) (w 0x46441288d4858f 0xb8c24982610f72 0x1df414f85d90556 0x1f0c027859d0e62)) (q (w 0x236208cc76d0f1e 0xbd43dc838102d2 0x25c446a887b05e6 0x149c1b0879f0d1a) (w 0x10542af87c50802 0xb1c16a82cb0232 0xabc3b6823f0f1e 0xee41db836106ea))) (q (q (w 0x69c0d14119820e 0x7fc32b42af8926 0x4641de87090372 0x12620dcc23f020e) (w 0x7fe536898706ea 0x7fc00280270925 0x10540dc8331019a 0x41c3c78119077a)) (q (w 0x3341eb4005847e 0xad451f41198662 0xf740e383b50a0a 0x15d449a86c30422) (w 0x16c42dd82230efa 0x1ec408c84930382 0x1cc4002801b00e2 0x1208cc331019a)))) (q (q (q (w 0x14ec3e141b980fe 0x4542838a210bea 0x15d40e3820f0a06 0xd541de85bb0ba2) (w 0x1c40dc86c30446 0x33439880050036 0x1b0a08cc1190662 0x1bec3cf80b100fe)) (q (w 0x1403881070f1e 0x1db401384930e62 0x1600280830232 0x1192013c4530275) (w 0x6c1fc40918122 0x34618680af01a2 0x1ef2083c40f0b71 0x1efc39787470f66))) (q (q (w 0x6b401881968233 0x87448784648277 0x87430241b98e9e 0x6e612181b883ff) (w 0x158c3e588f30641 0xbbc3e286a702ee 0x5340b180250926 0x98405686c904be)) (q (w 0x6e410b846500fa 0x1b220b1c1dd019a 0x58c0b2807d01d2 0x28c07186e88373) (w 0x312051c1630372 0x13ac10641638632 0xeaa0dcc2250a6a 0x1e2c3a7420d911a)))))) (q (q (q (q (q (w 0x69c05086e9015a 0x69c020423f8b4e 0x20043298518858f 0x16ec020843f04ca) (w 0x74c2e085290de2 0xb4637d879f0f72 0x60a16ac44710a1 0xa2c1254183942a)) (q (w 0x16742ba857b145a 0x14a2171c1cf0b76 0x237a173c27907aa 0x15544fb42f582ce) (w 0xc4405780430316 0xf2a0c5c10105ea 0x7dc43342f585b6 0x298c1a086b083ef))) (q (q (w 0x854299430d8e9a 0xd2c0b183388633 0x15aa0b1c6970bf2 0x53c278837f08ae) (w 0xe82190c0f9039e 0x15ec126877b029e 0xb2c011424d8b3a 0xc8e1cb81048597)) (q (w 0xeea19bc0eb0d4d 0x1a72044c3b90112 0x5140bf433981d6 0xd520a2c1a3034a) (w 0x120c420417f877a 0xd064dd84928347 0xdd62e1828b0c41 0x92a1c0c57306c9)))) (q (q (q (w 0x15ac0ca814f0412 0x87c14583c5053a 0xe7e2d5828f0442 0x109407181770dc1) (w 0xeee134853881c7 0x203c10881c709d9 0x19543c943cb823e 0x1a142a3860487ab)) (q (w 0xeaa1ebc23308c6 0x1f7c2ba886b0372 0xfd608a820e8373 0xb5c16185db001d) (w 0x118c38489d10cf6 0x26b4249400f8d2e 0x1bd42fe83628587 0x214c3818407069a))) (q (q (w 0x1bc4231870910d6 0xa240ab42d78b76 0x21ac0dc83d482af 0xd8e2a082948373) (w 0x2a8c1eac6130e9d 0x201416444158e7e 0x107e1e186128833 0x216450885cf0099)) (q (w 0x3dc0cd404d8d1a 0x514433442381f2 0x10961338604828b 0x2a17fc23d05fd) (w 0x6a4032400b8b26 0x11141ad862e80cb 0x10b64da87a686b7 0x51609581f70289))))) (q (q (q (q (w 0x18ca0fbc2770631 0xc6639a87cb04d2 0x1ae441582330d99 0x5fc003442f8f26) (w 0x1c8c3d9877282ff 0x1d3a227c73b0ee2 0x11663a686410b92 0xc3c26083690305)) (q (w 0x17ac1588355088e 0x22a20c1c447134a 0x2322023c0470f22 0xb4472430f9546) (w 0xda623f8345022a 0x1812023c2cd008d 0xd54551445b84d2 0xd54003445d877a))) (q (q (w 0x124a22fc3bd0786 0x8c41aa4145828a 0xd2c20584388463 0xec61d881588697) (w 0x8ae1a5822b0ae6 0x1b443fd840f0e2d 0x74c39b446d8e9e 0x9cc0fb44778b82)) (q (w 0x11643028663079a 0x142432086ef1422 0xb520fbc74d0e9e 0x6cc3e1447986ee) (w 0x120e1e9815888ff 0x7de38f81f703a5 0x80c1b283c902b1 0x17842ff43658696)))) (q (q (q (w 0xe0c13685728793 0xe0e10a81ec84db 0x12762e0826900c9 0x128620182670e35) (w 0x129a088c1110925 0x15320a9c15302f2 0x6f20bcc45708aa 0x6f62238491113e)) (q (w 0x11563cd804d0f7d 0x1e3a248c5770f6d 0xdcc16544a39192 0x1dda165c3b70772) (w 0x19740f643b987ba 0x2dc16544a7822a 0xac61ef82b0816f 0x111c23c86190045))) (q (q (w 0x114c22884688047 0xd6e07e835a87bf 0x601a80010b01 0xf5201ac03f1209) (w 0x5fa1eac73f08ba 0x1a5c42684630366 0x11761b3897082ff 0xc3e39f830f0e9d)) (q (w 0x23ea234c01b10a1 0x195a010c8470042 0x11e626f80c5067e 0xdf21f8c90307e1) (w 0xd42256c0af0622 0x233c1ad807b0796 0x126c08f82bb101e 0x16ec49a859d0b7e))))))) (q (q (q (q (q (q (w 0x1dc43b281b286a3 0x12ce4ff86568797 0x1e3c3e280bd0dc5 0x15ec34b86170e92) (w 0x12d650886710b3a 0x12aa202ca630809 0xccc15d862d0886 0xf0c0d982d7072e)) (q (w 0x1a5c426820311ea 0xb5e30982d68577 0x13161de83550fb1 0x13d226dc40f11f1) (w 0x5c447b44df8882 0x298c073417189c6 0x139635886910e76 0x1a243f180e70da9))) (q (q (w 0x6ec35a40e78d52 0x103c3c141bb8bda 0x39e27180e714ca 0x1402207c4c509f5) (w 0x1ec1ad44c583be 0x12f625e864686b7 0x124a0b3c1670925 0x694249415d82ba)) (q (w 0x4ae0958492834b 0x124a021c0430925 0x49c249403d807a 0x56e0ad8492824f) (w 0x124a275c8ad0925 0x6342d044ed8a4a 0x13fe0c6868289ef 0x124a280c90b0925)))) (q (q (q (w 0x63440b450593de 0x14660c689f88a1f 0x124a28fc9070925 0x51c2494523913a) (w 0x14964548492828f 0x124a295c83d0925 0x61c24944d389a6 0x14de4438492830f)) (q (w 0x124a05fc0bf0925 0x1364249453b9132 0x127e24f849289b3 0x124a29ec8830925) (w 0x13442494541908e 0x150e4b6849289a3 0x124a0e1c18d0385 0x26dc249433f867e))) (q (q (w 0x49609284928a8b 0x124a2a6ca290925 0x26c424945559562 0x159e0c6882c8abb) (w 0xc222b6c18d125d 0x23ec2494309831a 0x15c64a784928adf 0x124a279c4f30925)) (q (w 0x133c2494235846a 0x7660ec8492899f 0x124a2bec5e90925 0x14bc24941438286) (w 0x160631c84928a5f 0x124a01dc03b0925 0x253424945879062 0x6760ce84928b27))))) (q (q (q (q (w 0x124a0dac1b50925 0xc2c249459f93e6 0x8fe11f84928617 0x124a0c6c18d0381) (w 0x62c24941c185fe 0xbfe23c84928317 0x124a23cc8ab0925 0x11c24940218042)) (q (w 0x124e3a58492808f 0x278a2d0c1a3000d 0xd6c40745a7808a 0x10f4529844686b7) (w 0x129e15a84a68b67 0x71c283808d0755 0x2a542ef894900ee 0x27445088663000e))) (q (q (w 0x1fa2046c6c10d2e 0x20d408a811f1396 0x74c3d885bf034e 0xeae3a481cf0b3a) (w 0x12ec179884f0f1d 0x273404d8251029a 0x1a5c2e8861700e2 0x73c2d082250896)) (q (w 0x3441d587490897 0x10408a82ae8757 0xabe2ce85bf142e 0x239c25dc0ed10fd) (w 0x1f0a2dac9cb055e 0xa7c0ce43ab8756 0x68c25645b7840e 0x112c2db45b98b6e)))) (q (q (q (w 0x1f0c1d587490b72 0x81c0ce43ab8ac2 0x16de07788d28897 0x15b4138818d007e) (w 0x112c2dcc225040e 0x17860d185a68bb7 0xa7a2edc7c30bb6 0x179e22585db040e)) (q (w 0x1db40c688cf06b5 0x16fc49a87b10b62 0x81c3a4859d0b76 0x179c2d0835b844a) (w 0x126c1d585db0896 0x69c29e43ab8f86 0x15841d545e9829a 0xba41ad819c8757))) (q (q (w 0x168424d82070786 0x176c1d585e7044a 0x28429142e98f86 0x1fa408a820f00e2) (w 0x18140d385bf0ff6 0x8941d581d30b3a 0x111447f435b9396 0x285c15a862f0bb7)) (q (w 0x24d413183450ae6 0xfc0d481ab0b7e 0x16742dd860506ba 0x1f6c08f86a703a6) (w 0x1d3c38087ab0f6e 0x5dc3fd45e7844a 0x1f6c34886050bd7 0x126c1ad85e708b6)))))) (q (q (q (q (q (w 0xba611282e90756 0xd943d281b10a61 0x2844302861d0ff6 0x1d043a7873b03a6) (w 0xaba1adc2250dde 0x1a9a22dc2251096 0x1fec13485e782ee 0xd6c22587db0c0a)) (q (w 0xba617482250756 0x26c124880701a5 0x1934122824c8493 0x83c038807b0492) (w 0x7b42df8485106a 0x1eac3db811f0b3a 0x8942d080dd0e9e 0x9dc0d482a4848b))) (q (q (w 0x20d4107806103aa 0x1a142df84850a26 0x47c2ce81ed0b92 0x89437787410e8a) (w 0x926124824c86b7 0x20d4107807100f6 0x6ac2ce85bf023e 0x1bd2126c225054a)) (q (w 0xb6416e85e30c46 0x93437c821512ce 0x114c28885130352 0x172434282a513a2) (w 0x8941e1869703da 0x9141ad845384d2 0x16841e180dd0756 0x67610382e9033a)))) (q (q (q (w 0x118c0d783530645 0x2042174c5c10e12 0x1b9c3c986a5007a 0x1bfc3e6861305d2) (w 0x194419d42e98f4e 0xc0c006877108d6 0x17c0c8807111ba 0x170c2bb82110136)) (q (w 0x18dc2448445039e 0x6540d485990b22 0x170446b8221043e 0x1e9c37f82070c0a) (w 0x16ac50885cf04d2 0x1a5c2fc859d0b7e 0x922006c5bb126a 0x82c038807b0356))) (q (q (w 0x16742df820f054a 0xe7c2d387708323 0x68c2d088cf0322 0x15ec18e800d01ba) (w 0x28442ce85cf0b7e 0x1ed4134844b1472 0x1d3437f87a70f96 0x126c10383ab033a)) (q (w 0x3fe07f820a801b 0x13c20cec55f0019 0xc0a124c45708a2 0x170c36180710136) (w 0x9a41dd82110ace 0x67410387c50b62 0x16742df8749039e 0x136c200809e8607))))) (q (q (q (q (w 0x1624090805f0866 0x170c0d481ab043e 0xf640ca82110696 0x16c43b682690b82) (w 0x92418187c50df6 0x19c42d585bf0ca6 0x16ec0e785cf0c3a 0x112c3a48a110b3a)) (q (w 0x27e0ce849b040e 0x1a44181c0a10615 0x1602191c55701d6 0xdac26f433b8136) (w 0x15cc2b5837f0c5e 0x87c08f811d06b7 0x19cc2e882110442 0x170c07c814f0136))) (q (q (w 0x9243e282690aee 0x16fc3298749039e 0x1684225859d0b76 0x27e0ce849b013e) (w 0x1a8447f82b50069 0x10f43e281890f62 0x28442e7819d0566 0x112c3a485bb126a)) (q (w 0x1c03f83b8806b 0x1ec43b686c306a2 0x67401a87c50776 0x342258749013e) (w 0xe2416d8252806b 0xafc14286130802 0xf6437d879f0f1e 0x173c3e282690b82)))) (q (q (q (w 0x10ca159ca110ce2 0xd415941218242 0xd60ce844b0e92 0x1dca159c0dd0925) (w 0xd21cfc7b706a2 0x242ed43ab8bc2 0x3e40ca80010b32 0x64414788210e4a)) (q (w 0x168406e811f119e 0x24d42ce85bf0b56 0x168424d83510b76 0x9a40bc80eb0f62) (w 0x1d241cf8a110ce2 0x27c0ce844b0756 0x1cfa004c0350b42 0x15c201ac74f08ba))) (q (q (w 0x158c006409f81e2 0x1ec00340098012 0x1d14407873a801b 0x6761668592832b) (w 0x183a1a8c3c3001d 0x16d415781570f16 0x16ec2bd865309ce 0x272c103849b0b3a)) (q (w 0x240ce874901a2 0x1c2429787dc833b 0x3121cfc1770cae 0xaba1d5c657104a) (w 0xeac01e833f116a 0x81c3a4818b073e 0x23d43e1418b833a 0xaba0cec19d0cae)))))))) (q (q (q (q (q (q (q (w 0x1d240ce803d0eea 0x2a0c5c18b000e 0x994131813501ee 0x16fc3028041142e) (w 0x16ec32982490b3a 0x1bfc1b1400b839e 0x894110821f02ae 0x194c124804d0016)) (q (w 0x16742dd85cf0af6 0x13b209ac1cf1422 0x16742df8835022a 0xcec24f4157839e) (w 0x3740ab88a3007a 0x1cea0abc18b0646 0x10041a7873f01a2 0x12a4531830d0e2a))) (q (q (w 0x19043a681770d22 0xc2c0cf418b840e 0x1cfc06880a50e76 0x2a8c1c887150802) (w 0x19043a6818b000e 0x41c368418b840e 0x1d3c284818b0ff6 0x81c3a686410ac2)) (q (w 0x21343dd410782ae 0x4d4083418b8bae 0x41e00484610936 0x211209ac0dd099d) (w 0x41c09a8a3b013e 0x24b4055410782ae 0x4d60bb82708157 0x41c11282070156)))) (q (q (q (w 0x64c1e241578f86 0x26c2d78251051a 0x285c12480f7139a 0x16fc329807100f2) (w 0x16842ce85bb0ba2 0x41c3a48193839e 0x125a0cec22502ae 0x17642df857b0dca)) (q (w 0xdac27a419f84d2 0x166408e844106ae 0x19cc082856b0422 0x16bc125809b029e) (w 0x87c2df857b0ca6 0x16742dd828b0442 0x1bfc3d381cf0326 0x55c2d0819d0e9a))) (q (q (w 0x41c00484610936 0x15840fb874c820b 0x55e0048461040e 0x1ecc38785e70ff5) (w 0x41c2b0819d8556 0x7de0ab8a110b9e 0x1fc41f836d016d 0x3419040b782ee)) (q (w 0x18bc02f80b70882 0x5340c785730422 0xc740d481ab043e 0x17c41ec85770d4a) (w 0x1f2c18c818904d2 0x9240fb86ff0ac2 0x173c2df857b0ca6 0x73c508859d0b76))))) (q (q (q (q (w 0x118424d820702ae 0x3608281070012 0x116205bc35d0be5 0x55e0d18aa30ac2) (w 0x63e03d811d0421 0x64a0fbc5610209 0x53c1ad42af844a 0x15dc110821f061b)) (q (w 0xabc37f87cb0326 0x16fc329818f0492 0x168424d859d0b76 0x81c0ab81f7039e) (w 0x414083800908c2 0x1f742d1400d801a 0x1fc16a88b50766 0x111c103829900e2))) (q (q (w 0x212082c009001a 0xfc40e2853b01e2 0x49c08984af1206 0x111c2b084d10286) (w 0x4142e686c6820f 0x41c14c807f09a6 0x81c00484470ac2 0xd2415c4105801a)) (q (w 0x49e2b08748820f 0x50e22383090531 0x1c41d682b50a1d 0x6a4131838282af) (w 0x74c30286fb1542 0xb740f641c5844a 0x1c0e28aa111ea 0x158423081c5844a)))) (q (q (q (w 0x2400681050286 0x1f0a093c127040e 0x1362093c1270ac2 0x7143a441f7888e) (w 0x81c0fb814308c2 0x1f0c0938009001a 0x4240ef80c2838b 0x111c011848d09ee)) (q (w 0x1b14522402383ee 0x9a4131870111ea 0x198c30281a9061e 0x284411281d30c3a) (w 0x7dc0a1800708c2 0x2400681c50046 0x94a061c127040e 0x181433883c1077e))) (q (q (w 0x284430982850b82 0x1e9c3e5825384d2 0x1e4c324874d0dfe 0x1c0e280230186) (w 0x3409381f70286 0x3fa061c2070012 0x3fe2ce86850b7e 0x7b408a84810ba9)) (q (w 0x13da07fc44701fe 0x111c0a585d50282 0x90409f8112824f 0x83a049c0970126) (w 0x24c03881570af2 0x55a09fc207022a 0x120404b8a4510de 0x10d409f85d50292)))))) (q (q (q (q (q (w 0x37422380e90786 0x89410381270b42 0x143c02585bc812f 0x24c038820f05aa) (w 0x49c06180dd022a 0x3408284470ac2 0x1312025c2070012 0x257c08489fb03ca)) (q (w 0x3422385610096 0x3fa025c2070012 0xac4112804b09f6 0x3400480c30346) (w 0xb54065837a8127 0x12c10e809900da 0x24c2a580e9086a 0x30c0d180dd0562))) (q (q (w 0x340828561024e 0x25a025c2070012 0x7dc06181a30562 0x1f0c004800d0096) (w 0x16841e180fe8127 0x2400680c3044a 0x19240288432812f 0x8c04b874d0f96)) (q (w 0x3422382070126 0x9c2006c04b0012 0x157c006402383de 0x12c2b185488097) (w 0x240c23d4051801a 0x14430c83070127 0x26c46540518096 0x194c0e7825109ea)))) (q (q (q (w 0x11bc1da40978b76 0x87428383610a7e 0x73c51684f109ea 0x194c2ce85bf087a) (w 0x1c43a480998b76 0x24006812d0596 0x12c404b40c380a2 0x12b204bc43d029a)) (q (w 0x30e00685630186 0x14425b80970e91 0x2062028c0c3060e 0x30c1838051065e) (w 0xeda028c00d0ac6 0xd84096809900e2 0x194c0e7843d09ea 0x1343ca40978b76))) (q (q (w 0x13d404b800706ce 0x12c004849b087a 0x73c2dd86530492 0x1d240258549001a) (w 0x5dc277409780a2 0x244fd85b30836 0x1442dd86530b42 0x25c191804b09aa)) (q (w 0x92402687c4812f 0x1360e785bb0ca6 0x266025849b0e92 0x9a420d85ef0615) (w 0x127a061c79509de 0x32e06e8337047e 0x32c2bb814d0651 0x16ec32980c30b66))))) (q (q (q (q (w 0x26419181cf0b42 0x1440258009012e 0x3a60838284812f 0x3fe025874f0e7e) (w 0x9a437181770acd 0x1e3c3e2861b020b 0x3fc0e7859d0af6 0x1c40bd40ff8096)) (q (w 0x26c17980d3068e 0xd9c4708255006a 0x1d3c39f80eb0802 0xd62d080dd0662) (w 0x88412580f90619 0x9240c9828b043e 0x16fc2bd8653031e 0x73c2d0859d0b76))) (q (q (w 0x126c07f803501a7 0xd6025800908c2 0x53c0d5821f0241 0x17040cf84010df6) (w 0x1e3c3e287af0aee 0x126c3a481cf0eda 0x284430e859d0096 0x34c3a44035806a)) (q (w 0x126c04b803501a7 0x158c028800908c2 0x126c0264051801a 0x159c35b86c2809b) (w 0x1f14134804d0776 0x262026c04b0e92 0x342b1804d006a 0x3ac35b8690806b)))) (q (q (q (w 0x3e41ad404d954e 0x8840c782490496 0x15ec329828b043e 0x16742dd81930b7e) (w 0x73c2d0849b0566 0x1440b68461009a 0x12f2026c009006a 0xd9c2a883e90b66)) (q (w 0x185c32982690802 0x16ec06580c30ce2 0x73c2d08a110d2e 0x12c004815d0646) (w 0x34c026803500a2 0xd400484610936 0x150a01ac00d0ac6 0x1004129404b888e))) (q (q (w 0x9a40bc86fb0f1e 0x1d2450886710f8a 0x3440258143000e 0x81c004800d0abe) (w 0x157c0fb404b806a 0x136004800d006a 0x6ac10f85730905 0xf640bc86fb0352)) (q (w 0x1f141a582690b82 0x187433887490eda 0x50c0038a110b9e 0xd42af804b009a) (w 0x12e1038009001a 0xdec08682ad0a91 0x13616a846703be 0x111c2af83110125))))))) (q (q (q (q (q (q (w 0x144223804c80a3 0x342af804b0346 0x158c01a82070012 0x157c45a4009801a) (w 0x1c4516895b00fe 0x534128809b0a46 0x16fc10389cb0ade 0x11fc003400d8b3a)) (q (w 0x54c3fe403585fe 0x1db408d850d0406 0xd418087c305a2 0x18f449a8a110c3a) (w 0x13c427a83850d1a 0x16ec32987b1087e 0x342af87b9039e 0xba006c7490012))) (q (q (w 0x16b41bf815905b6 0x15cc1c280670ffa 0x170c10f82210ad6 0x54c1a584f509e2) (w 0x1db421f826907b2 0x1bec3d887c505a2 0x17e4508861d0b9e 0x924346863d0d2e)) (q (w 0x34422a85bb0ca6 0x1d24004800d039e 0x3244a0806e805f 0x5c3f488c30c62) (w 0x256c08a8501004a 0x12ec18580710422 0x26c13087fb0a46 0x15bc0a682510496)))) (q (q (q (w 0x15ec2df82071396 0x343a481cf0b3a 0x12d427e8284806b 0xd422a87c50f1e) (w 0x1d24004800d005e 0x26c0388374801b 0xbe06e80d901ae 0xb401e86570739)) (q (w 0x1a5c2fc8473005e 0x73c0d185bb0ca6 0x37419180210566 0x360048207001a) (w 0x173c15581a10b85 0x242ce857b1422 0x243dc4021839e 0x24041448a16806b))) (q (q (w 0x12e0e78559023e 0x16ac3a480350f62 0x36006859d0b7e 0xd6063867d05c5) (w 0x73c0aa804b0921 0x99c29786e68097 0x2c112802111ce 0x1d242af800b88c2)) (q (w 0x10c017400d801a 0x36006802f8646 0x10c0d3814d0071 0x343e285c10aee) (w 0x360178749039e 0x1f0c0e981771259 0x81c14d82670dc6 0x1363a4800d0abe))))) (q (q (q (q (w 0x1ee40e7815512ad 0x340048749009a 0x1ee452c8034809b 0x134004800d0e92) (w 0xd61c48514801b 0x1361668325036d 0x1462028c49906a9 0x6dc1aa82ad0932)) (q (w 0x1c41fa859e80cf 0x141423485228127 0x2422482071396 0x80c38587fc812f) (w 0x1db41ff83fd0d42 0x25c17f81770f1e 0x1874224800d101a 0x5d4103877d04e2))) (q (q (w 0x1f0c155826303a6 0x1d240048a110b9e 0xc6c1c68392812f 0x7a452286850133) (w 0x25c0038aa10366 0x74c155817504c6 0x1bec3d887c30efa 0x18742e78749040e)) (q (w 0xa7a04bca110cc6 0x81c04b87c30b72 0x374267850a812f 0x2402065c0970187) (w 0x1ec43e1824d051a 0x168407180cb0f3e 0x16742d5809701ba 0xfd204bc0090e92)))) (q (q (q (w 0x69c0da851f00e2 0x16740e982710b7e 0x32e103877d0f86 0x1df406587db0045) (w 0x1e414e4023840e 0xd8415b83a68197 0x71c0e4839b042a 0x168414681a90b2e)) (q (w 0x34e2ce857b03da 0xe842b580cb0ba1 0xcc08b826304ca 0x34c141871d054a) (w 0x29644e8887f0eda 0x1df455084cf0d2e 0x1bec3cf850b0f86 0x3740d185a101c6))) (q (q (w 0x11843a480090046 0x8e0068207012e 0x24c06b40338abe 0x24e06e804301b2) (w 0x9b204bc0330f89 0x32e1e983c1077e 0x1b8c06880bd0f1d 0x15ec50886710976)) (q (w 0x1ee434b86170b3a 0x1d2404b83bb0d86 0xa143c740bd8012 0xcfc03f86571142) (w 0x3cc25984a281a7 0x1f3438486e30cae 0xd2c06980070196 0x1ee436180bd0eda)))))) (q (q (q (q (q (w 0x87c11081790df6 0xeec302861d0ce2 0x149c004800d1422 0x1d2404b82690046) (w 0xb407880d6801b 0x1b0c104809b0336 0x15dc10086050b56 0x24b4134859d0776)) (q (w 0x1f143dc8a59094a 0x2400680330e92 0x8e08e820e801b 0x142c17e841100e2) (w 0xa3c49681a90356 0x25c13484a502f2 0x284433880e302aa 0x30c2ce857b0b7e))) (q (q (w 0x3600680090e92 0x832019c4a70e21 0x1ec011409786c2 0x272c2cf85228047) (w 0x30e2b0800c817b 0x734104829d11c9 0x16ac29485590b1e 0x2da069c21f0b3a)) (q (w 0x23fc0ca8691056a 0x3ce3a288ef01d6 0x7540a881a90e39 0x83c0f5806100f6) (w 0x47c3428485106a 0x1d043a28aa3148a 0x284433182250dde 0x11b2030c59d0b7e)))) (q (q (q (w 0x11645518a630952 0x3e606182070e9a 0x84134845b0f95 0x11b207cc0c301f2) (w 0x30c3a6870f0a62 0x81c08c80f90096 0x16fc2d58a110b9e 0x158c00480c30b3a)) (q (w 0x3cc19140f9801a 0x24d407c85a1001a 0x3e2079c0090b76 0x16fc079804b005e) (w 0x38c061859d0b56 0x1a12017c00901f2 0x14bc531831f0a8e 0x1d3432082ab0ff6))) (q (q (w 0x1d3c50885cf040e 0x342b1804b8186 0xaac2f5869081e7 0x30c07cc74d0e1e) (w 0x9cc0d5891c81ff 0xa4c020820b041e 0x16742df8a110b9e 0x342b180fe821b)) (q (w 0x3ce0798a110b9e 0x7b4384809908c5 0x98c2978a650aa6 0x89415582650ff6) (w 0x81c38087b70f96 0x30c50886630b9e 0x32c003409981e6 0x153c3c9840b101a))))) (q (q (q (q (w 0x165432d8035057e 0x27c17486a5035e 0x1bfc18e821f0442 0x5e43d985c107b2) (w 0x81c08c809904d2 0x173c0178449001a 0x240618a110ce2 0x266006856301e6)) (q (w 0xb43fd88110d91 0x1f2c24582ab067a 0x5542ce85bf0f6e 0x30c50885cf0232) (w 0x2034003809901e6 0x81c01780090892 0x34c068844e8197 0x5e43d983d90dfe))) (q (q (w 0x46433880cb04d2 0x240618a110b9e 0x32e04c80f3040e 0x83c35385b70ff5) (w 0x89438782ab005a 0x1edc3e5811f0916 0x4640aa859d0b7e 0x240618a110b9e)) (q (w 0x3fe04c80f3040e 0x1ecc46b8177118d 0x81c06580ff04d2 0x16742bd8a110b9e) (w 0x26407980090186 0x1d3204cc00d0ac6 0x68c017832300c2 0x26400480e30b42)))) (q (q (q (w 0x239c04f88a2805f 0x16fc0068093044a 0x24e04c859d00c3 0x30c3e5810f0489) (w 0x47c0c840cb8346 0x1ed2079c5a101ba 0x129414780f308a6 0x24c065826902f2)) (q (w 0x3745088671005e 0x26400480e30b42 0x7b2017c00d0ac6 0x14bc53287090d8a) (w 0x11dc13287fb04c6 0x1c043e582250556 0x173c0178461040e 0x24e02580c31422))) (q (q (w 0x19c42a7852f14cd 0x6bc2ca40999422 0x27c01a86a50cb6 0x87c11082e90132) (w 0x17041ec86ff063a 0x24c13481790f66 0x3450886710b9e 0xbc025800b0186)) (q (w 0x28442e780f88017 0x1fb201ac00b0186 0x1c3c51686a700e2 0x1fec04d87cb044a) (w 0x16fc01080c704d2 0x28442e781190b3a 0x2c10380090186 0x173c0ce4021806a))))))))) (q (q (q (q (q (q (q (q (w 0x12aa025c0c31422 0xfc221834305e6 0x163c227859906ba 0xf6413588d701a6) (w 0x1f2c37f82690b82 0x554010804b0f4e 0x15ec0178461006a 0x28442e781190b3a)) (q (w 0x81c00480c3001a 0x1674030800b8016 0x7b409c871c8043 0x4f201ac227022e) (w 0x16742df82290066 0x1bd2019c69713a2 0x259c10a85e305b2 0x177413a404b8352))) (q (q (w 0x83c335819880c3 0x202c16e8061022e 0x29402582a50a8e 0x16742df85ab07ca) (w 0x144c522869713a2 0x198c11285350a22 0x9bc000404b9422 0x1ec03c83170c2a)) (q (w 0x13dc1078199087a 0xa940308133022e 0x1cfc31182dd072a 0x120428985110096) (w 0x3ac52284590a6a 0x1d043a785570e7a 0xbc23082070dde 0x16fc2d58a110cc6)))) (q (q (q (w 0x18f434b89d10b3a 0x68c06e80c30d1a 0x2407180210b42 0x15fa000c2250016) (w 0x6a41ca85730546 0x12e2ac82a50392 0x197c24382a30a2d 0x99413185730c76)) (q (w 0x291429a80350096 0x198c38087ab021e 0xd60aa82251422 0x5e4011c0230821) (w 0x129413481a90356 0x40aa8193006a 0x19c40178461044a 0x16742bd85bf1422))) (q (q (w 0x842d081a30186 0x6005800901c6 0xa3c0d481ab0045 0x1f2c46d84a504d2) (w 0x38c000874d0f4e 0x30c2ce857b0b7e 0x8400585a10012 0x1cc4000c00d0ac6)) (q (w 0x4027805c8013 0x36000805c8017 0x272c006855d0289 0x9842d482948043) (w 0x2504461806f0192 0xd2402a80f50c62 0xd642a081a709f6 0x1fa4041807d002e))))) (q (q (q (q (w 0x514292859f08f2 0x2c4e5800d0256 0xbe2af81868047 0x1fec29485e90ef5) (w 0x20c41981b50136 0x17043b740359396 0x148c0d3807100fa 0x20741f380250a7a)) (q (w 0x1d244e88035000e 0x3442af89cb0d2e 0x49201ac00d0046 0x7f429f404b8b0e) (w 0xf7410c83b71236 0x3d426b823d0102 0x3640da80cf0a8a 0x1e64e580831066))) (q (q (w 0x3d428d841d025d 0x6c03e82130a06 0x148c0c2803b034a 0x12c0128019060a) (w 0x1e440e83e70a6e 0x3440178449113e 0xd44e5800d0abe 0x61406440198046)) (q (w 0x250431880f500de 0xd6400b80551186 0x6943f484790a82 0x157c4e581c10b3e) (w 0x8c00c800d0256 0x3741f385368033 0x150200dc0190346 0x8e09580430b3e)))) (q (q (q (w 0x6406e817d0036 0x51c41940198002 0x272c00680190ba6 0x8400dc0190ac6) (w 0x147c27084ea8043 0x11342958969058a 0x6c09580190042 0x7ec2e74021801a)) (q (w 0x69c15a84fb052e 0x1fa4088807100fa 0x11c00389cb017a 0x840ec821d0256) (w 0x158c00680190036 0x8c00d40198032 0x400c817d01ba 0xb401f84e88033))) (q (q (w 0x1c6403584368037 0x1e2c3128403013a 0x1a5c426858d04ce 0x32010ca110b9e) (w 0x8437340118022 0x1bfc3c980a10047 0xbe169802b0f4e 0x46006801101a2)) (q (w 0x65a01ac0711249 0xee46d86a5035a 0x3740d180451321 0x9a43ea40118022) (w 0xda4179885e807f 0x11e0aa82cd0b0a 0x4422f81070e11 0x20c0f3404b8f86)))))) (q (q (q (q (q (w 0x78c00940558022 0x87403e80ed00da 0x19bc2ec82970d92 0x7a44868627035a) (w 0x641a4835d02d6 0xa843bc82b90022 0x118419887010f2a 0x1c06885610936)) (q (w 0x34008845f00aa 0x12ec36c40138096 0x9a412c841f085e 0x15420a80070026) (w 0x4422f80d10ac2 0x95a009c04b001a 0x185c031406d8142 0x1b4189883f00df))) (q (q (w 0x9a4150840f00fa 0x1bfc3e5864906ce 0x1c20a80130f26 0x118419880d100aa) (w 0x3402585610936 0x4c40c140138022 0x12c00680130022 0x1e3c216800e8027)) (q (w 0x8c450880070cc6 0x4c22684610662 0x12e008845f01a2 0x15843c6803f0f7d) (w 0x344025845f0e8e 0x12a01fc0110026 0xd41d6404b8ac2 0xda401ac007056a)))) (q (q (q (w 0xd2402583d5008e 0x1c242d589d10c7a 0xfc2ce86970d1a 0x4c226801908be) (w 0x15a01fc0d10022 0x103c01d800f005a 0x16ac050806d0fae 0x1e4c010859d0dce)) (q (w 0xfc3a687a70dfe 0x118400c833101a2 0x3e00680110026 0x6c02380350689) (w 0x16ac31e83490f72 0x1674346870913a2 0x4c00c87490d2e 0x5fa00dc01108be))) (q (q (w 0x1c441340358f1a 0xfe0228925068a 0x18f41a48047000e 0xf5438489d10b56) (w 0xd434b859d0d1a 0x6422f801b0ac2 0x4606880110026 0x1f0c2b0849d0f95)) (q (w 0x1d343d388db0b3a 0x4c00c80010022 0x194313400f801e 0x28ec55b88448023) (w 0x5f406e887f01ba 0x3e000800f0027 0x157c007401b8ac6 0x1f145428612801f))))) (q (q (q (q (w 0x3a43e240358f1e 0x11e00780d10f1e 0x412025c0f10fdd 0x1e3c3e28a5912ca) (w 0x11c00780d10e92 0x4a007c01b0032 0xd7a007c00f0002 0x4ac2f24013870e)) (q (w 0x13a00cc04f0106 0x6e007844d0586 0x6c3e1857d09d9 0x14ea004c0090032) (w 0x6605d8083015e 0x6200dc07d0aa9 0x3c04185e50256 0x10c0b380388033))) (q (q (w 0x157c3e285c1034e 0x1f4542859a808f 0x4542f2805580e2 0xcb402387b90e26) (w 0x3c3b687490f62 0x340048019000e 0xb0c276844c8013 0x3400c80090256)) (q (w 0x1ffc2fd4009801e 0xdc49687fe80af 0x1b8a032c083005a 0x2bc050878f0042) (w 0x1bec00680651066 0x242ce87490f3e 0x1ec402a84fe80f3 0x1ee00780070eda)))) (q (q (q (w 0x72c20684090ff9 0x4dc15488230352 0x3c403885290ab2 0x36c41486e304e2) (w 0x1a8401b817713fe 0x2bc3dc8a590276 0x284430e876d095a 0x1c2ce85ab0e92)) (q (w 0x2060048079001e 0x5dc12b80750acd 0x1e3c01086e30142 0x1db403c807b0102) (w 0x3437d879f0e92 0x512004c00f0012 0x20c02780758086 0x1ee1bc893080f3))) (q (q (w 0x24c41b08855017d 0xdc06d40818106 0x1b0c11981348127 0x1c47a86570036) (w 0x1cc400787c300f2 0x11c3a4401b8002 0x184404040478036 0x1e620084390c3a)) (q (w 0x1b8c04d806f07d9 0x195c01e82e11066 0xbec3e2826900f2 0x20c03d878f0abe) (w 0x9c325406f8eda 0xefc1ec834b047a 0x20042ec861d150a 0x167450887c505ae))))))) (q (q (q (q (q (q (w 0x157c19680550de2 0x1e7c3d8806f000e 0x4398876d0e92 0x1ee4007801b0012) (w 0x279c2a64027808e 0x56c0b982370f1e 0x149423c859f034e 0x1f142e380430a3e)) (q (w 0x7042af8083150a 0x11c013812b00ea 0x1cc43a4800f0036 0xe8c1e7401b8002) (w 0x1b8c1708657125a 0x1ee452c82fb0942 0x20c0df82990f1e 0x1db43a480010e62))) (q (q (w 0x2bc4124027801e 0x195c01b817701b6 0x1f0c00788f508c6 0x2c0138aa1000e) (w 0x9c2023c0090036 0x1b0c11988f509fa 0x9c003804700fa 0x1cc400487c30016)) (q (w 0x2e007801b0002 0x3c32b892d1091 0xfaa023c01b0e92 0x27403189310c2e) (w 0x100402382e10dc6 0x1f1413480830f1e 0x4398800b0abe 0x20c03d8749001e)))) (q (q (q (w 0x43988009001e 0x18e0578092808f 0x18c06c80f101bd 0x2484350803702ee) (w 0x1bc450888530c3a 0x1ec4023800700aa 0x6c00087310eda 0xe8c1784047801e)) (q (w 0x3c0008731125a 0x1be03180558036 0x1d622380370521 0xbec25081770dc5) (w 0x1e3c03a87b914b2 0x1d24004805500de 0x11c00d800f0eda 0x6f4085824680ab))) (q (q (w 0x157c005406f888e 0x1c3400884b880eb 0x20a437180750f8a 0x1f454287490f3e) (w 0x9c02a806f14b2 0x4398800b008e 0x4600d800f0012 0x1a840f988930275)) (q (w 0x4203ac76d0cae 0x1bc52c807502ee 0x1c02a807d0d86 0x6c0058047004e) (w 0x2400780010e62 0x27419386248013 0x2e34c868904ce 0x4600780830175))))) (q (q (q (q (w 0x40be80dd0985 0x240bb88450012 0x28ec03680288037 0x6c000800902fa) (w 0x6e1cb89668013 0x17041c582690b96 0x11e2b983a8804f 0x8aa02ac5630011)) (q (w 0x1be2e083d90352 0x2203ac34b0761 0x941be40798ac2 0x241a080af0032) (w 0x1de40178a8e80f7 0x3403c830300f6 0x106203dc009013e 0xe3c0038081801e))) (q (q (w 0x24e006807d0032 0x3c04080bb000d 0x3403e809300da 0x1dc41a788b08103) (w 0x1dac03880d505a6 0x187405280b50876 0x13ec0b880939422 0x340078019000e)) (q (w 0x18743dd40998102 0x264508809d801e 0x1ee03d80790102 0x19c410180270115) (w 0x1cd450885cf0c3a 0x1c7c37687290e46 0x9e00780090002 0x1ba040c07d00c5)))) (q (q (q (w 0x1dc436387cb045e 0xb4c3a687a70dfe 0x173c34b884d0102 0x3c00485611422) (w 0x9c03e84fe80df 0x624352408b80f6 0xfdc17984c705a6 0x39c3c180a507f6)) (q (w 0x173c037808b09ca 0x1a5c50885f9109a 0x9c00780090ac2 0x8b4001406f80f6) (w 0x1c2c09d81990e12 0xc40d6834f0fb6 0x3c3a0873b0d22 0x28442e786970b06))) (q (q (w 0x1b52001c59d0b56 0xea045c69501c2 0x139201dc00f1522 0x266007846d05ca) (w 0x242b0802f061d 0x1a5c4268011016b 0x226c34a4011804e 0x1bc00840278d6a)) (q (w 0x22d4212401180f6 0xc0c09586cf0e3e 0x401e809f09e6 0xf341c0403d8012) (w 0x6bc205838b080e 0x1c2406285d90362 0xd3c2ce84770e6e 0x1c8c39a868f0ac2)))))) (q (q (q (q (q (w 0x438f86ed0e52 0x13b2037c009001e 0x64161407b8256 0xf4037807b089a) (w 0x1d32008c011001e 0x204364401988da 0x1fec302842b0466 0x342b081770032)) (q (w 0x20c03140198012 0x643e687ca807b 0x5dc17b803d09f6 0x3404080090ac2) (w 0x31410180128033 0x58c2e086770e12 0x6b41a785cf0c3a 0x1cd43478a110062))) (q (q (w 0x438f87290e46 0x15a43f04013801e 0x5bc27c8361038e 0xef44c28605015e) (w 0x138c3fd808b000e 0x3c03e838f0592 0x214c04c8a110c3a 0xf62dd86530de2)) (q (w 0x1ffc47281ad0d3d 0x20cc2f2802d022a 0x1a1a037c5ab0106 0x23d41a787e107ae) (w 0x10c4037800709f6 0x9c07383fb014a 0x167430e803d0f06 0x4c00780991422)))) (q (q (q (w 0x25fc352401387ca 0x1584009874d0f96 0x4e00880190012 0x190c20280f11515) (w 0x1aac35d80208033 0x861e8882b0fc6 0x1eac38083f300d5 0x10ac3128463018a)) (q (w 0xbdc3bc87fb0f16 0x162c2e780090ac2 0x340bb80191422 0x8c3c940278026) (w 0x9c011c7a70dfe 0x4c00681770032 0x95c2b0809c804f 0x9c00680090142))) (q (q (w 0xa01ec0131422 0x15a001c74d07a2 0xad401881ad069e 0x1c03e86450016) (w 0x28442e783c30042 0xbe4001808b077a 0xc011800b801e 0x44007803d05f2)) (q (w 0xe013800d0026 0x5f4008c06d0f81 0x8e00080030027 0x15843bc825509dd) (w 0x28ec2d080090102 0x374422896f0136 0x8c001800102fa 0x1f343b9400380aa))))) (q (q (q (q (w 0x8b402340238daa 0x181423181ab0352 0x782013c2670f16 0x3c04940318106) (w 0xfec03881f0807b 0xc400384630ed6 0x1a023c003014a 0xc01884fb007a)) (q (w 0xc600680a504ae 0xc00781030019 0x9e01388ba807b 0x1c403e80250129) (w 0x2bc021853b0072 0xf40038529034e 0xc403c87fb001a 0x48c0138a668073))) (q (q (w 0x8c2168463069a 0x20427d855b0992 0x1874003800f0592 0x1bc44008a110cc6) (w 0x1e401c87fb0c0a 0x8e01e8031001a 0x5dc508806d0139 0x34011802780f2)) (q (w 0x16ac005803a8063 0xbc00c400b8b3a 0xd8416980a8805f 0xbc17c83bd076e) (w 0x20c34b8617001e 0xbe00680230062 0x284430e80230169 0xb22011c02f001a)))) (q (q (q (w 0xb1c28f402f8ac2 0x240ec812b043a 0xc60018023001a 0x29412b84fb008d) (w 0xe60068003037e 0x1c403e84fb0ed5 0x18741648063015e 0x1c01c800f1422)) (q (w 0x240018561037e 0x34013800f801a 0x13342608112804f 0x269448489fb1066) (w 0xc00484470996 0xdc02580208007 0x2c46384630032 0x1de42ce857b0006))) (q (q (w 0x240118561004e 0xe018800f001a 0x2e00180010025 0x37400584c31089) (w 0x158c000800302fa 0xe12180018012 0x2004c1d70001 0x9ec000400b83b6)) (q (w 0x3e0b08000801b 0x2009c1690001 0x2b400040198166 0x8e05380008043) (w 0x2013c25d0001 0x97c000403184b6 0xee0ee80008073 0x201ec15f0001)))))))) (q (q (q (q (q (q (w 0x223c000404384fe 0x12e3f88000808f 0x202ac5210001 0x193c000405791da) (w 0x1b60e8800080d7 0x2037c8390001 0x210c0004079897e 0x22e176800080f7)) (q (w 0x2049c60b0001 0x29fc00040958c56 0x27645780008133 0x204fc83b0001) (w 0x16c000408f811e 0x28648c800080b7 0x2052c6790001 0x207c00040a786de))) (q (q (w 0x2b606680008153 0x2057c1f90001 0x59400040b38172 0x2e62328000816b) (w 0x205ec3710001 0x137400040bf8cca 0x31e4be80008187 0x2064c2350001)) (q (w 0xb0400040cb916e 0x33e2d28000819b 0x2048c0910001 0x105c00040d39102) (w 0x28e051800081b3 0x24aa000c0050001 0xc08640058006 0x1f1417386e28007)))) (q (q (q (w 0x118a070c6fb0f3e 0xb7c03040e389f6 0x198c15585330a6a 0x65a073c2250b9e) (w 0x1952074c6f110c2 0x6ca079c795021e 0x1c43b88f50792 0x2ba07cca1d0e6a)) (q (w 0x44a07fc23b0252 0xe40358129001e 0xa4a007c2170436 0x6a40d5822b0bba) (w 0x173c30e806b80ea 0x1c5c0bc801a80eb 0x80c1ca85330512 0x19c43318697109a))) (q (q (w 0x16742ec838b1422 0x252c020401b8a12 0x21341b2801b0a52 0x9401c401b8d2e) (w 0x23243e5410387f2 0x104c37941058f26 0xfa207ec0fb01fa 0x9bc2fb82eb0636)) (q (w 0x844aa4107857a 0xdc04280da8217 0x1cc2086c95501e2 0x16742ec8a01049e) (w 0x5dc2af80370142 0x24b41d180e88143 0x28406480bd029a 0x26c01180e08143))))) (q (q (q (q (w 0x2862af80a10137 0x1674032c0651065 0x941be80de81c3 0x36c07880b30072) (w 0x3a60bb803712aa 0x9c018803d00d9 0x3a4496829504c2 0x16742ec8697109a)) (q (w 0xe8c0cc402781c2 0x8ec49680af022a 0x2134070802701d2 0x2842ce85ab0d2e) (w 0x9e2af809b0192 0x24a2018c0450099 0x167449680ed0bb2 0x1fcc069810d010a))) (q (q (w 0x157c0648031007b 0x93c5004031804e 0x24b42d8871c809b 0x1fc398804d01de) (w 0x2f43f980d3029a 0x9c2ce85d90192 0x157c01e855f0062 0xc601080270192)) (q (w 0x232201ec0830fe5 0x1f143c787f31246 0x34401e8697109a 0x8401880270abe) (w 0x3ac01b86a0804f 0x8401380dd01ae 0x14c07887dc804f 0x10449681a90216)))) (q (q (q (w 0x11843be87c30406 0x1a5c426829f0eda 0x9c37d8a110cc6 0x14640c640318192) (w 0x1c403f844d116a 0x9c06487f3014e 0x1df402040318062 0x324018810d125a)) (q (w 0x1b0a018c021004e 0x9842b38a410102 0x1f0c2ce80910bb2 0xf601880270192) (w 0xfbc02f8335020d 0x195433d83fd0666 0x2a8423f88f506ce 0x185c42680e10efe))) (q (q (w 0x1e3c34b85f913a2 0x1db43cf86fb0f86 0xc401380c9007a 0x13c2308350807b) (w 0x1e7c3e1878f0efe 0xcc4068859d00ca 0xc401380c9007a 0x158c013c27d0042)) (q (w 0x98449f831c8063 0x22d42e881c7008e 0x17406d807100fe 0x16742ec80bd003a) (w 0x3b4017403d8062 0x43406d80d7010a 0x213401380bd003a 0xf400380310d2e)))))) (q (q (q (w 0xfec1f081ba805f 0x14e2b08026809f 0xc4408088bf10b9 0x35400780090122) (w 0x9c2b0808b0106 0xa4a004c4ad005e 0x1b410e82390316 0x11d413084270432)) (q (w 0x242400980a9003e 0x20cc0078089006e 0x158c01585610106 0x3c43bc80e2801f) (w 0xb22009c17712aa 0x213400987bb04ae 0x3c015c0070d2e 0xbc01385630ac2))) (q (q (w 0x14b417a40098012 0x138c06284570712 0xc5404388970c0a 0x3040e3842101ea) (w 0x9841b0837307f6 0x2441fc8819019e 0x354031801f003a 0x3e1d280831066)) (w 0x2cc27d876b000d 0x36c067807100fa 0x3c1be8093004a 0x7c02f00a6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107888754),(1,20771499876439061652454516574141038624),(2,282280554353289553171869614098),(3,1753174),(4,1058459172465434656),(5,12148170866),(6,12685058205),(7,986401578427506720),(8,12282208289),(9,76171477202684574790983712),(12,1794203),(13,2535600816706346765134954120888352),(16,155),(17,1286299),(19,1966195),(20,10201727009),(21,623996741244392065277592027168),(23,927841589132156960),(24,2039923),(25,8522940745993075220505),(26,9298239996921312903200),(28,11946770586),(29,12282388594),(30,968373985778491424),(31,1540345435662254167),(32,3758489632),(33,12684992669),(35,1540274),(36,623996741871657931576532607090),(37,129204898447474),(38,96723363809133166267392032),(39,56829162316293997052841414609928380471),(40,1040456322922479823),(41,2072691),(42,14698381482),(43,1540256),(45,16980041896),(46,1490998),(48,309516747887696143326615240738),(51,9187518998432672301103),(53,58492522495124702823944874095550922777),(55,134155586691186),(58,8356662271940369856366590334074905),(60,101167352037490),(61,134154512949362),(70,579420621525262547955529220151),(71,120960843219101),(74,1135006074090520730),(75,116004383023126),(76,15772434634),(78,100616723710066),(79,1925298),(81,138550747037810),(82,103366375194738),(85,1117024661198209071),(86,12281856078),(88,247615513834305575259969101846),(90,100615649935474),(91,132505044304017),(92,12617965682),(93,8486484176836486152307),(94,100066967896179),(95,16980000925),(97,132506923581613),(99,14698381490),(100,46),(101,1017933376915955826),(102,14429905010),(103,14698299562),(104,1794255),(105,1695904),(108,100616723734642),(111,12987588811663223259288),(114,30789479899153),(115,68457777383740176032766089021243015200),(121,6937208081190115677010152991154198),(124,62480855824154475146544016288903512096),(126,111834936455268722906390563),(127,136904701305001),(129,120410617561242),(130,106394770402113079397253152),(134,117659959246993),(137,12081004712),(145,1612415116274950179),(187,1286289),(190,12214255649),(198,8855473083354196598806),(209,1761313),(217,1585333595462623264),(220,1042420474522404676952757035030),(225,131953543487535),(246,66527433523256),(255,12415631392),(257,1585333594590093344),(262,48384350765078),(279,25841274978329),(295,131951596347447),(320,1117012560395837527),(333,1117024661197520928),(349,20771641887984023778738863484141125664),(356,871585959134056323021737222176),(359,71032952232058840738758770),(375,2914855805465093472273),(379,1277980),(412,126453501706273),(414,93696215596118192817561625),(426,127008090284239),(443,120410819158130),(457,299613227610234533879222730786),(471,1540278906820018198),(485,871585959134110393701231083552),(493,37782621630646255477915682),(495,196819494412326),(497,1310870),(519,1117006517242740825),(529,166029410197518),(532,827020117203327869744820748302),(534,206724829847640),(539,193520221224992),(547,129208120270962),(548,15705358563),(561,6174736416),(563,1017933376915914866),(574,103371717906723774963310614),(586,16107307041),(596,14429692057),(637,136353804386393),(652,8523413693780991590447),(654,136905640812658),(660,4026925088),(668,32989040082969),(691,1080943079433035808),(694,1080943079164600352),(698,3449143),(718,432),(720,704545),(725,3547439),(733,420),(735,3547447),(738,118207768830094),(744,30790016974870),(748,3547457),(751,544983387359035417),(764,3514703),(770,4026990624),(809,3449203),(812,3691380761),(834,66528238829624),(843,428),(854,13892821137),(879,1135033560404377661),(894,1080963976328306711),(900,5906235424),(901,1441218403963764753),(942,30239925518358),(949,8080367507011749019670),(956,138553096110173),(989,871585959134110393705593700384),(992,1245217),(1003,113809990828177),(1005,30789479956497),(1017,13892796566),(1018,1121511768218574962),(1023,130872972157180921396854798),(1036,14765744330),(1049,118209782169742),(1058,10470228001),(1062,3514721),(1067,126458200187051),(1069,9150404799263056519191),(1074,120410953048178),(1077,3449175),(1080,14026506272),(1098,311),(1105,136349106503713),(1114,136351656902713),(1120,12282183713),(1131,96723215973965194959642656),(1146,66526292607008),(1158,1135026962529230864),(1172,11807051246232075108384),(1174,131951059410991),(1178,3449191),(1198,1103503417425625244),(1207,100616052621465),(1225,119861331804371),(1230,702640715096104976),(1256,3514711),(1288,413),(1303,1121521114201645228),(1308,9150620988537844391975),(1309,10470162465),(1317,1135043453861175351),(1330,1135043455740772441),(1346,131955757875289),(1370,126454374121488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1a6c352801b0d29 0x1ffc2148423035a 0x1a5c2ce85f90b56 0x20c05d803708c2) (w 0x3244198031005a 0xbc004800f0ac2 0xc40154009804e 0xbc00785610012)) (q (w 0x1de44384009804e 0x11415a80ed068a 0xa041b383af01a6 0x198c42680f90372) (w 0xc407985bb1422 0x24068869713a2 0x214038800700a6 0x215c05e400f807a))) (q (q (w 0x2401e800f08c2 0x1e12007c0090fe6 0x1c2c01f852907b6 0x24341a48353035a) (w 0x4c231870901fa 0x198c3298105085a 0x16ec4e8884d0bb2 0x13ec34b859d1422)) (q (w 0x20c03e85610ac6 0x2406880270192 0x8400487f3001e 0x25bc01b80288013) (w 0x35c00e80bc801f 0x35c007800901ba 0x26010800901ba 0x1a9a007c0dd01a5)))) (q (q (q (w 0x4e3ed8605133a 0x1ca4357806b0e6d 0x1040d480028037 0x284403a8658803f) (w 0xa4011810c804f 0x240004029908a 0xb6058878e8057 0x1e7c37d80270f89)) (q (w 0x157c3b687310d86 0x9e064802b0052 0xb4017c0190ed5 0x1b0c3cf86fb0dfa) (w 0xa427d876d0e62 0x324013802b000e 0xb655a86de804f 0x1cc07d83df0009))) (q (q (w 0xb408f820f0416 0x39411785390352 0x2406482230cb2 0x24d42ce85bf0346) (w 0x1d4294402d8b76 0x158c01340319422 0x9dc08f8002807b 0x1aec35586c90d7e)) (q (w 0xb601680038c0a 0x299201fc86500a9 0x1de417b846304f2 0x18740d187bb02ee) (w 0x1814130803f1422 0x22d40d180090ac2 0x26201fc027007a 0x11600484470622))))) (q (q (q (q (w 0x44c2478049059d 0x30c02284670016 0x2e0048561088e 0x10da022c561004d) (w 0x13ec00387c1009e 0x1a5c4e88a110c3a 0x9c01e803f0016 0x1c8c00d80408093)) (q (w 0x114024817d0dda 0x284430e85cf116a 0x1eda00dc0c9007a 0x151c0fa81230726) (w 0x6a41e5831b071a 0x23d434281ed0366 0x187408286050082 0x3242dd89351422))) (q (q (w 0x22d42b087c1008b 0xfc00584fb000e 0x2e00d8027007a 0x23435a82bb0d91) (w 0x71c2e8885b00ee 0x10b402a80c7029a 0x2844302866304c2 0x13ec00380090ac2)) (q (w 0xf445a802707ca 0x17401f800b0052 0x1b2410180608017 0xcc0f686ab0d6a) (w 0x6ac2308105085a 0x104022861d0cc6 0x3242b08a110c0a 0x13ec014800b00ba)))) (q (q (q (w 0xf445a803f000e 0x1bf40c6400b804e 0x4a40ff80788037 0x162013c00900b6) (w 0xcac08481c3002a 0x9c2108287054e 0x3d44ae806f0892 0x206406b83770182)) (q (w 0x7400b82610206 0x23040258181004a 0x32400c80cf018e 0x56004800b0076) (w 0x5e00480cd0015 0x5c508861d01bd 0x24005803b017e 0x264c29f4017802a))) (q (q (w 0x44c238851d0fea 0x32c51780ff00f2 0x27422481810aca 0x32c05c8021013e) (w 0x2c01d80170056 0x211200ac0150012 0x2406640118022 0x81404b807a802f)) (q (w 0x29405a809500e2 0x1c00480210076 0x1a2c0184019802e 0x98417786870d36) (w 0x3640bb80a5029a 0x158c27d80190046 0x28c06480ad002e 0x2400580150ac2)))))) (q (q (q (q (q (w 0x1a005c00b0022 0x225419e40118036 0x1dc0178034802b 0x158c2af8a850d86) (w 0x1740648067000e 0x240058331015a 0x103c01987c2802f 0x1584015800708c2)) (q (w 0xcc4056805d002e 0x158436180090016 0x98404780128033 0x14430280b70732) (w 0x14641aa82cd0056 0x2419880ad0192 0x181413080468037 0x39c2a38462804b))) (q (q (w 0x3dc35d86c9081e 0x1744105885b00ee 0x16fc0d58025038e 0x28442ce86050082) (w 0x32400c801b000e 0x2b402e88b508c2 0x2c00b80090662 0x1f5c127856c802f)) (q (w 0x28442e7804d0046 0x2419880ad00ba 0x157c2b1800b0192 0x32401580108033) (w 0x2b400b8019116a 0x1584004800b0662 0x28e400f87ca8023 0x2406487a70dfe)))) (q (q (q (w 0x22d4008802c8037 0xcc405680170032 0x7e00580c90012 0x1be410680690009) (w 0x1dc1e385df0f2e 0xc00480c9002a 0x6a40d5801f000e 0x22d400d86050082)) (q (w 0x2c19880ad0032 0x5c06480110012 0x9e435686ce8007 0x1cdc3ed86050d1e) (w 0x6445a80110006 0x2c19880ad0192 0xe005800f0012 0x15a002c0210219))) (q (q (w 0x24a4130800b81da 0x173c002892d0ace 0x3242af80011422 0x15a000c0030012) (w 0x984055800301e2 0x606480010536 0x292a007c0f107c5 0x235c008c01304f2)) (q (w 0x32450885cf001e 0x1fc25482f70006 0xb22007c05d0006 0x1446b82610016) (w 0x32450885cf0c3a 0x34a003c0070006 0xbda005c00301e2 0x235c06980ed0022))))) (q (q (q (w 0xc0648a110b9e 0x3c003800b00ba 0x600085610ac6 0x1254003c1a30009) (w 0x3e2b180010017 0x84408a83c308f9 0x44c01c848f038e 0x340218071003a)) (q (w 0x8c02b80d501ae 0x228c51d857510d6 0x3c00580070b76 0x406e85a102fa) (w 0xc01b85c4800f 0x71c3ae4005800a 0x35c038801d0072 0x5f4011811f01aa))) (w 0x419c8a3b01ba 0x60648007000a 0x403e80210169 0x30012))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h69 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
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
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1328 82),(R u48 Z2332 48),Z3704⟩,⟨Z548,Z1535,Z2647,Z3884⟩,⟨(R u18 Z891 18),(R Z1877 u5 5),(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨(R u82 Z1107 82),(R (R Z2116 u73 73) u97 97),Z3384,Z4121⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u32 Z1399 32),(R Z2381 u112 112),Z3760⟩,⟨(R u79 (R u69 Z646 69) 79),(R u34 Z1719 34),Z2710,(R Z3914 u56 56)⟩,⟨Z940,(R u34 Z1922 34),Z3001,Z4036⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3521,(R Z4146 u56 56)⟩⟩,⟨⟨Z336,(R Z1442 u96 96),Z2511,Z3806⟩,⟨Z713,Z1766,Z2762,Z3935⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z3177,Z4057⟩,⟨Z1227,(R u48 Z2228 48),Z3589,(R Z4162 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z1500,Z2594,Z3854⟩,⟨(R u32 Z791 32),(R u34 Z1814 34),Z2904,Z3956⟩,⟨Z1058,Z2064,(R u128 (R u127 Z3292 127) 128),Z4101⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2274 u112 112),Z3635,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1343,(R u48 Z2342 48),Z3719⟩,⟨Z571,(R u32 Z1617 32),(R Z2673 u56 56),Z3896⟩,⟨(R u82 Z907 82),(R u69 Z1887 69),Z2966,Z4022⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),Z3441,Z4126⟩⟩,⟨⟨(R u69 Z275 69),Z1404,(R u63 Z2394 63),Z3765⟩,⟨(R u69 Z653 69),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨Z952,(R u98 Z1937 98),Z3085,Z4042⟩,⟨(R u32 Z1184 32),Z2192,Z3542,Z4150⟩⟩,⟨⟨(R u79 Z346 79),Z1464,(R (R Z2537 u81 81) u97 97),Z3817⟩,⟨Z722,Z1778,Z2781,Z3939⟩,⟨(R u82 Z1011 82),Z2011,Z3197,(R Z4061 u56 56)⟩,⟨Z1236,(R u48 Z2235 48),Z3595,Z4166⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1836 98),Z2921,Z3960⟩,⟨(R u69 Z1069 69),Z2077,Z3318,Z4108⟩,⟨(R u18 Z1293 18),(R Z2297 u61 61),Z3642,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1367 u31 31) u59 59),Z2354,Z3733⟩,⟨Z612,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2682,Z3902⟩,⟨(R u82 Z914 82),(R u69 Z1898 69),Z2977,Z4027⟩,⟨Z1132,(R u98 Z2145 98),Z3488,Z4130⟩⟩,⟨⟨Z310,(R u32 Z1412 32),(R u48 Z2450 48),Z3787⟩,⟨(R u79 Z660 79),(R u98 Z1742 98),Z2745,Z3924⟩,⟨(R (R Z967 u67 67) u81 81),Z1958,(R (R Z3092 u59 59) u64 64),(R Z4046 u56 56)⟩,⟨(R u32 Z1199 32),Z2200,Z3553,(R Z4154 u56 56)⟩⟩,⟨⟨Z377,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z1795 u67 67) u97 97),Z2788,Z3945⟩,⟨Z1027,(R u48 Z2026 48),(R (R Z3201 u61 61) u64 64),Z4079⟩,⟨Z1256,(R u48 Z2242 48),Z3615,Z1256⟩⟩,⟨⟨Z512,(R u32 Z1512 32),Z2624,Z3873⟩,⟨(R u79 Z808 79),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨(R u18 Z1081 18),Z2089,Z3327,Z4112⟩,⟨(R u18 Z1303 18),Z2307,Z3665,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1392 u95 95) u123 123),Z2364,Z3745⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),Z2699,Z3908⟩,⟨Z924,(R u34 Z1910 34),Z2991,Z4031⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3495,Z4142⟩⟩,⟨⟨(R u69 Z329 69),Z1428,(R (R u48 Z2459 48) u64 64),Z3799⟩,⟨Z694,Z1754,(R Z2751 u125 125),Z3930⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R u128 Z3110 128),Z4051⟩,⟨Z1214,(R (R Z2221 u111 111) u123 123),Z3575,(R Z4158 u56 56)⟩⟩,⟨⟨Z402,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3842⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1802 34),(R u128 Z2900 128),Z3951⟩,⟨Z1051,Z2043,(R u128 Z3219 128),Z4093⟩,⟨Z1265,Z2257,Z3619,Z1265⟩⟩,⟨⟨Z528,(R u32 Z1516 32),(R (R Z2642 u119 119) u123 123),Z3880⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,Z2947,Z4005⟩,⟨(R u18 Z1089 18),Z2102,Z3337,Z4117⟩,⟨(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3686,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1329 82),(R u48 Z2333 48),Z3706⟩,⟨(R u79 Z557 79),Z1536,Z2655,Z3885⟩,⟨(R u18 Z894 18),Z1881,(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1109 82),Z2117,Z3397,Z4122⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u32 Z1400 32),(R u63 (R u48 Z2385 48) 63),Z3762⟩,⟨(R u79 Z647 79),(R u34 Z1720 34),Z2719,Z3915⟩,⟨Z941,(R u34 Z1924 34),Z3016,Z4038⟩,⟨(R (R Z1180 u95 95) u119 119),Z2166,Z3536,Z4147⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1447,Z2512,Z3809⟩,⟨Z719,Z1769,Z2773,(R Z3936 u56 56)⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3194,Z4058⟩,⟨(R Z1230 u96 96),(R u48 Z2229 48),Z3591,(R Z4163 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1501 32),Z2597,Z3858⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1826 98),(R u128 Z2905 128),(R Z3957 u56 56)⟩,⟨(R u69 Z1063 69),Z2065,(R u128 (R u127 Z3295 127) 128),Z4103⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2275 u112 112),Z3637,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1363 u31 31) u59 59),(R u48 Z2343 48),Z3722⟩,⟨Z581,(R u32 Z1618 32),Z2678,Z3898⟩,⟨(R u82 Z909 82),Z1892,Z2968,Z4023⟩,⟨(R u82 Z1121 82),(R u34 Z2132 34),Z3451,Z4127⟩⟩,⟨⟨(R Z299 u66 66),(R u32 Z1406 32),(R u63 Z2396 63),Z3771⟩,⟨Z654,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨Z961,(R u98 Z1942 98),Z3086,Z4043⟩,⟨(R u32 Z1187 32),(R Z2193 u59 59),Z3543,Z4151⟩⟩,⟨⟨Z353,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),Z3823⟩,⟨(R u79 Z751 79),Z1780,Z2782,Z3941⟩,⟨(R u82 Z1012 82),(R u48 Z2013 48),(R (R Z3198 u61 61) u64 64),Z4062⟩,⟨Z1242,(R u48 Z2236 48),Z3596,Z4167⟩⟩,⟨⟨(R Z483 u2 2),Z1507,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1837 98),Z2922,Z3981⟩,⟨(R Z1071 u81 81),Z2080,Z3319,Z4109⟩,⟨(R u18 Z1297 18),(R Z2299 u61 61),Z3644,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1381,Z2361,Z3735⟩,⟨Z613,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2683,Z3904⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1899 u97 97),Z2978,Z4028⟩,⟨Z1141,(R u98 Z2148 98),Z3489,Z4131⟩⟩,⟨⟨Z319,(R u32 Z1413 32),(R u48 Z2453 48),Z3789⟩,⟨(R u69 Z664 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z970,Z1959,(R (R Z3093 u59 59) u64 64),Z4047⟩,⟨(R Z1205 u56 56),Z2211,Z3559,Z4155⟩⟩,⟨⟨Z378,Z1481,(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z1796 u67 67) u97 97),Z2804,Z3947⟩,⟨Z1032,(R u48 Z2029 48),(R u128 Z3216 128),Z4081⟩,⟨Z1259,Z2247,Z3616,Z1259⟩⟩,⟨⟨Z515,(R u32 Z1513 32),Z2630,Z3874⟩,⟨Z814,Z1852,(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨(R u18 Z1082 18),Z2091,Z3328,Z4113⟩,⟨(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3670,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1393 u95 95) u123 123),Z2365,Z3756⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2700,Z3910⟩,⟨Z926,(R u34 Z1916 34),Z2994,Z4032⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3496,Z4143⟩⟩,⟨⟨(R u69 Z330 69),Z1429,(R (R u48 Z2460 48) u64 64),Z3800⟩,⟨Z695,Z1763,(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z3111,Z4053⟩,⟨Z1215,(R (R Z2222 u111 111) u123 123),Z3577,Z4159⟩⟩,⟨⟨Z403,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1810 34),Z2901,Z3953⟩,⟨(R u69 Z1052 69),Z2044,Z3222,(R Z4095 u56 56)⟩,⟨Z1268,Z2258,Z3620,Z1268⟩⟩,⟨⟨Z532,Z1532,(R Z2644 u123 123),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2948,(R Z4009 u56 56)⟩,⟨(R u18 Z1094 18),(R (R Z2112 u73 73) u97 97),Z3339,Z4118⟩,⟨(R u82 Z1322 82),Z2329,Z3688,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),Z2339,Z3716⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1548 u96 96),Z2656,Z3886⟩,⟨(R u18 (R Z900 u2 2) 18),(R u69 Z1882 69),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3417,Z4123⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u32 Z1401 32),(R u63 (R u48 Z2388 48) 63),Z3763⟩,⟨(R u79 Z648 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z948,(R u98 Z1932 98),Z3017,Z4039⟩,⟨(R (R Z1181 u95 95) u119 119),Z2170,Z3538,Z4148⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1452,Z2513,Z3813⟩,⟨Z720,Z1770,(R Z2776 u56 56),Z3937⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3195,Z4059⟩,⟨(R Z1234 u96 96),(R u48 Z2230 48),Z3593,(R Z4164 u56 56)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1502 32),Z2598,Z3859⟩,⟨(R u32 Z794 32),(R u98 Z1827 98),(R Z2908 u119 119),Z3958⟩,⟨Z1064,Z2067,(R u128 (R (R Z3316 u96 96) u112 112) 128),Z4104⟩,⟨Z1288,Z2276,Z3639,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1364 u31 31) u59 59),(R u48 Z2344 48),Z3724⟩,⟨Z588,(R u32 Z1620 32),Z2679,Z3900⟩,⟨(R u82 Z910 82),(R u69 Z1893 69),Z2969,Z4024⟩,⟨Z1129,(R u34 Z2134 34),Z3456,Z4128⟩⟩,⟨⟨Z300,(R u32 Z1407 32),(R u48 Z2446 48),Z3773⟩,⟨(R u79 (R u69 Z658 69) 79),(R u98 Z1739 98),Z2732,Z3922⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1943 98),Z3087,Z4044⟩,⟨(R u32 Z1190 32),(R Z2195 u59 59),Z3546,Z4152⟩⟩,⟨⟨Z362,(R (R Z1470 u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3830⟩,⟨(R u79 Z752 79),Z1789,Z2783,Z3943⟩,⟨Z1023,(R u48 Z2016 48),(R (R Z3199 u61 61) u64 64),Z4063⟩,⟨Z1247,(R u48 Z2240 48),Z3613,Z1247⟩⟩,⟨⟨Z498,Z1509,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u79 Z804 79),(R u98 Z1839 98),Z2932,Z3983⟩,⟨Z1076,Z2086,Z3324,(R Z4110 u56 56)⟩,⟨(R u18 Z1299 18),(R Z2300 u61 61),Z3651,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1389 u95 95) u123 123),Z2362,Z3737⟩,⟨Z614,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2696,Z3906⟩,⟨Z917,Z1905,Z2989,Z4029⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3491,Z4132⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1423,(R (R u48 Z2456 48) u64 64),Z3791⟩,⟨Z671,Z1746,(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨(R u18 Z971 18),Z1965,(R (R Z3094 u59 59) u64 64),Z4048⟩,⟨Z1211,(R (R Z2217 u111 111) u123 123),Z3572,Z4156⟩⟩,⟨⟨Z399,Z1490,(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1799,Z2805,Z3949⟩,⟨Z1038,Z2040,(R u128 Z3217 128),Z4083⟩,⟨Z1260,Z2252,Z3617,Z1260⟩⟩,⟨⟨Z521,(R u32 Z1514 32),Z2636,Z3875⟩,⟨(R (R Z829 u96 96) u112 112),Z1854,(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R u18 Z1087 18),Z2093,Z3333,Z4114⟩,⟨(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3680,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1394,(R Z2376 u112 112),Z3758⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2706,Z3912⟩,⟨Z934,(R u34 Z1917 34),Z2995,Z4033⟩,⟨Z1161,(R u98 Z2158 98),Z3498,Z4144⟩⟩,⟨⟨(R u79 Z334 79),Z1430,Z2488,Z3803⟩,⟨Z711,Z1764,Z2753,Z3933⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),(R u128 Z3116 128),Z4054⟩,⟨Z1218,Z2223,Z3578,Z4160⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z777,(R u34 Z1811 34),(R u128 Z2902 128),Z3954⟩,⟨Z1053,Z2047,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4097⟩,⟨Z1274,Z2259,Z3632,Z1274⟩⟩,⟨⟨(R u79 Z544 79),Z1533,(R (R Z2645 u119 119) u123 123),Z3882⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1874 u5 5),Z2958,Z4011⟩,⟨(R u18 Z1095 18),(R (R Z2114 u73 73) u97 97),Z3341,Z4119⟩,⟨(R u82 Z1323 82),(R u48 Z2330 48),Z3697,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1341,(R u48 Z2341 48),Z3718⟩,⟨Z565,(R Z1552 u96 96),(R Z2670 u56 56),Z3895⟩,⟨(R u82 Z906 82),Z1886,Z2965,Z4020⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),Z3432,Z4125⟩⟩,⟨⟨(R u69 Z244 69),Z1403,(R u63 (R u48 Z2390 48) 63),Z3764⟩,⟨(R u69 Z652 69),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3917⟩,⟨Z950,(R u98 Z1936 98),Z3071,Z4040⟩,⟨Z1182,(R Z2191 u59 59),Z3540,Z4149⟩⟩,⟨⟨(R u69 Z342 69),Z1455,Z2525,Z3816⟩,⟨Z721,Z1777,(R Z2779 u56 56),Z3938⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3196,Z4060⟩,⟨Z1235,Z2233,Z3594,Z4165⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u48 Z795 48),(R u98 Z1828 98),Z2912,Z3959⟩,⟨(R u69 Z1065 69),Z2076,Z3317,Z4107⟩,⟨(R u18 Z1290 18),Z2285,Z3641,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z1366 u31 31) u59 59),(R u48 Z2345 48),Z3726⟩,⟨Z604,(R u32 Z1623 32),Z2680,Z3901⟩,⟨(R u82 Z912 82),(R u69 Z1894 69),Z2972,Z4026⟩,⟨Z1130,(R u34 Z2137 34),Z3458,(R Z4129 u56 56)⟩⟩,⟨⟨Z307,(R u32 Z1411 32),(R u48 Z2448 48),Z3774⟩,⟨(R u79 (R u69 Z659 69) 79),(R u98 Z1740 98),Z2736,Z3923⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1948 98),Z3091,Z4045⟩,⟨(R u32 Z1196 32),(R Z2196 u59 59),Z3547,Z4153⟩⟩,⟨⟨Z369,(R (R Z1471 u31 31) u61 61),Z2541,Z3833⟩,⟨(R u79 Z755 79),(R (R Z1794 u67 67) u97 97),Z2787,Z3944⟩,⟨Z1025,(R u48 Z2020 48),(R (R Z3200 u61 61) u64 64),Z4064⟩,⟨Z1248,(R u48 Z2241 48),Z3614,Z1248⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1510,Z2623,Z3868⟩,⟨(R u79 Z805 79),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z3985⟩,⟨(R u18 Z1077 18),Z2088,Z3325,Z4111⟩,⟨(R u18 Z1302 18),(R Z2302 u61 61),Z3661,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1390 u95 95) u123 123),Z2363,Z3739⟩,⟨Z616,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2697,Z3907⟩,⟨Z922,(R u34 Z1906 34),Z2990,(R Z4030 u56 56)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3493,Z4141⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1424,(R (R u48 Z2458 48) u64 64),Z3794⟩,⟨Z674,Z1751,(R (R Z2750 u119 119) u125 125),Z3929⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),(R (R Z3096 u59 59) u64 64),Z4049⟩,⟨Z1212,(R (R Z2219 u111 111) u123 123),Z3574,Z4157⟩⟩,⟨⟨Z401,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 Z1800 34),(R u128 Z2899 128),Z3950⟩,⟨(R Z1046 u5 5),Z2041,(R u128 Z3218 128),Z4088⟩,⟨Z1262,Z2253,Z3618,Z1262⟩⟩,⟨⟨Z522,(R u32 Z1515 32),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z2946,Z4002⟩,⟨(R u18 Z1088 18),Z2096,Z3335,Z4116⟩,⟨(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3684,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1395 32),(R Z2379 u112 112),Z3759⟩,⟨(R (R Z640 u5 5) u15 15),(R u34 (R u1 Z1669 1) 34),Z2707,Z3913⟩,⟨Z935,(R u34 Z1918 34),Z2997,Z4034⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3506,(R Z4145 u56 56)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1441 u96 96),Z2499,Z3805⟩,⟨Z712,Z1765,Z2761,Z3934⟩,⟨(R u82 Z998 82),Z1985,(R Z3121 u123 123),Z4055⟩,⟨Z1224,(R u48 Z2224 48),Z3579,Z4161⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u48 Z790 48),(R u34 Z1813 34),(R u128 Z2903 128),Z3955⟩,⟨(R u69 Z1057 69),(R Z2063 u112 112),(R u128 (R u127 Z3291 127) 128),Z4099⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2270 u112 112),Z3633,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z545 79),Z1534,(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨(R u18 Z890 18),(R Z1875 u5 5),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R u82 Z1103 82),(R (R Z2115 u73 73) u97 97),Z3357,(R Z4120 u56 56)⟩,⟨(R u82 Z1325 82),(R u48 Z2331 48),Z3703,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
