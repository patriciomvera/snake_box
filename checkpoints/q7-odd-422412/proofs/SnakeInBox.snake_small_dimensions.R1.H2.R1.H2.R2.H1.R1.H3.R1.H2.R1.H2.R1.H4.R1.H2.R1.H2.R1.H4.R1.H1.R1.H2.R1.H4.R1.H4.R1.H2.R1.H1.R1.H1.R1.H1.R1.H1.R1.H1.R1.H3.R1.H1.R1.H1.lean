import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2573787 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439284441139) (lf 123709622509721) (lf 3342667)) (node (lf 936845489248239752) (lf 106115288719529) (lf 53332555800609) (lf 3441023)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 1666395641519685682) (lf 123159932829786)) (node (lf 450599) (lf 120410953392339) (lf 8658034785) (lf 450599))) (node (node (lf 891803995751907463) (lf 837769598330101906) (lf 12765570287955625001034) (lf 3440993)) (node (lf 15944596496403) (lf 1531963) (lf 123709555343520) (lf 102264782405656)) (node (lf 981886983818403978) (lf 1486237360156401674) (lf 13724936101522781667380) (lf 981886983818403978)) (node (lf 11879653513) (lf 6241853525) (lf 3383707) (lf 11879653513))) (node (node (lf 614411) (lf 1098979476296319124) (lf 53332555816989) (lf 3441009)) (node (lf 100615582834835) (lf 35738221977629) (lf 16644907208) (lf 136349911810076)) (node (lf 18143888220177) (lf 15906513101) (lf 13872528070710125199448) (lf 18143888220177)) (node (lf 4094042157) (lf 52232641470535) (lf 3309875) (lf 4094042157))) (node (node (lf 112711552966797) (lf 35737953558569) (lf 139103322218709) (lf 3408249)) (node (lf 84122774184073) (lf 106115221553312) (lf 139104127393965) (lf 117660227125306)) (node (lf 106113677861009) (lf 6510223377) (lf 14020102025498824769596) (lf 106113677861009)) (node (lf 4362477609) (lf 1777753) (lf 3408193) (lf 4362477609)))) (node (node (node (lf 9799024774) (lf 63225878437907) (lf 136904298930389) (lf 3408215)) (node (lf 3422740499) (lf 136901614297257) (lf 106390194929471084095537184) (lf 83572547584016)) (node (lf 50031738724379) (lf 15638012103) (lf 16376553650) (lf 136354475212896)) (node (lf 11275657350) (lf 120410819158163) (lf 8657838145) (lf 11275657350))) (node (node (lf 110510650499207) (lf 1482805) (lf 121510733439131) (lf 3539297)) (node (lf 117108257235091) (lf 1414162721943142426) (lf 7047012391) (lf 123155503644696)) (node (lf 88521223397525) (lf 14698504331) (lf 136905641320629) (lf 88521223397525)) (node (lf 15637749897) (lf 14832804051) (lf 3522841) (lf 15637749897))) (node (node (lf 11476885643) (lf 1396146674501828630) (lf 68725987057693) (lf 3539313)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 7315480619) (lf 1572928)) (node (lf 53328528777233) (lf 15906480269) (lf 136905641238713) (lf 53328528777233)) (node (lf 15906218155) (lf 12617996333166656798742) (lf 3473719) (lf 15906218155))) (node (node (lf 139271) (lf 66524279136297) (lf 139103322218653) (lf 3539321)) (node (lf 101715631349911) (lf 1745101) (lf 7315726385) (lf 136351925076026)) (node (lf 864779649611399312) (lf 15101206729) (lf 16980541676) (lf 864779649611399312)) (node (lf 401425) (lf 66526426882121) (lf 3522881) (lf 401425)))) (node (node (node (lf 581639) (lf 100617462112403) (lf 123709622395033) (lf 3539287)) (node (lf 12013707411) (lf 136901614280857) (lf 123709890961617) (lf 105562780467216)) (node (lf 102814874558603) (lf 14027399305) (lf 2007157) (lf 138555109113976)) (node (lf 3825606697) (lf 133605361344659) (lf 3227907) (lf 3825606697))) (node (node (lf 110511187435657) (lf 4094107701) (lf 990912328639266970) (lf 3457383)) (node (lf 954862087250813074) (lf 102816283967642) (lf 196819158614054) (lf 1277980)) (node (lf 121506572181645) (lf 6241787981) (lf 139104933028021) (lf 121506572181645)) (node (lf 368683) (lf 16443449557) (lf 3260709) (lf 368683))) (node (node (lf 86321394720907) (lf 100617327796375) (lf 123709890977997) (lf 3473779)) (node (lf 963853893275631750) (lf 11806492703664571351088) (lf 199018852991018) (lf 1982578)) (node (lf 53330676293657) (lf 1712327) (lf 136905573990584) (lf 53330676293657)) (node (lf 1062946280693907596) (lf 119311441649815) (lf 3359035) (lf 1062946280693907596))) (node (node (lf 5436219409) (lf 35737953443865) (lf 9298154428528259072156) (lf 3391869)) (node (lf 119307817394325) (lf 5839052807) (lf 1657395038865129520) (lf 123158187999296)) (node (lf 160532187676712) (lf 123709085524113) (lf 139104597410012) (lf 160532187676712)) (node (lf 4362477585) (lf 66526963769417) (lf 3227973) (lf 4362477585)))) (node (node (node (lf 13355786375) (lf 102816619585683) (lf 8265118743802991411352) (lf 3539291)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 123709823844560) (lf 138548129792016)) (node (lf 120409073868939) (lf 8560262142083443769480) (lf 68727329415221) (lf 120409073868939)) (node (lf 12416524455) (lf 1089990970954113170) (lf 3350935) (lf 12416524455))) (node (node (lf 900812294652502150) (lf 12148170901) (lf 120410617757850) (lf 3457387)) (node (lf 47830433718279) (lf 35738222026781) (lf 860201) (lf 117658213859356)) (node (lf 990879889489084556) (lf 14832738507) (lf 1135043461982617780) (lf 990879889489084556)) (node (lf 12483657899) (lf 16443416725) (lf 3440943) (lf 12483657899))) (node (node (lf 112711552835723) (lf 100617260679318) (lf 121510733455517) (lf 3309941)) (node (lf 1253401) (lf 106115288670369) (lf 893005) (lf 117659958689846)) (node (lf 123705863938201) (lf 6510223437) (lf 2072701) (lf 123705863938201)) (node (lf 166029477363750) (lf 118761685926038) (lf 3522875) (lf 166029477363750))) (node (node (lf 114910844559497) (lf 94298575369917379513745432) (lf 6376087639) (lf 3539325)) (node (lf 7969714099905612644488) (lf 118210990497927) (lf 64329148424243) (lf 123159664394326)) (node (lf 12081004712) (lf 63228026216531) (lf 1056893) (lf 12081004712)) (node (lf 97318323159184) (lf 136903762043093) (lf 3162439) (lf 97318323159184))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 136903762043081) (lf 3244369)) (node (lf 936845490254913676) (lf 106115288719513) (lf 53332555735073) (lf 3473791)) (node (lf 1269787) (lf 7047159881) (lf 1666395090623021106) (lf 136354072559706)) (node (lf 319495) (lf 133605092925651) (lf 8658034753) (lf 319495))) (node (node (lf 22541666230281) (lf 1089973376620331187) (lf 12765570287955625000986) (lf 3473761)) (node (lf 46731190509587) (lf 1414163272303001642) (lf 1013430876934635680) (lf 105563317338136)) (node (lf 981886983751221386) (lf 14698520779) (lf 13724936103172250435636) (lf 981886983751221386)) (node (lf 15637815465) (lf 7852466261) (lf 3211535) (lf 15637815465))) (node (node (lf 10403029131) (lf 1499191) (lf 68725718605853) (lf 3457393)) (node (lf 118207768879251) (lf 68723839311925) (lf 16644907176) (lf 138548935098396)) (node (lf 35736342732825) (lf 14027432077) (lf 13872528070710125199416) (lf 35736342732825)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3359031) (lf 7315365933))) (node (node (lf 918828891648401546) (lf 35737953558553) (lf 123709890928797) (lf 3424633)) (node (lf 101715094462613) (lf 178126521466952) (lf 16913375436) (lf 119859250413626)) (node (lf 123705863905425) (lf 12396644407632368042000) (lf 14020102025498287898684) (lf 123705863905425)) (node (lf 401449) (lf 66526426882133) (lf 3440961) (lf 401449)))) (node (node (node (lf 1105927) (lf 11289920813158069854226) (lf 123709622493337) (lf 3424599)) (node (lf 5570224147) (lf 136901614297241) (lf 106390194929471084095471648) (lf 85771570872336)) (node (lf 50031738707987) (lf 13490512009) (lf 134156727763122) (lf 138553498501216)) (node (lf 12215181446) (lf 133605361377491) (lf 3162371) (lf 12215181446))) (node (node (lf 92919001325703) (lf 4094074931) (lf 121510733373595) (lf 3359079)) (node (lf 99516339658901) (lf 12550815914) (lf 196819561496646) (lf 133051108442136)) (node (lf 121506840682651) (lf 119860459298954) (lf 139104664576213) (lf 121506840682651)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 3522845) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 1396146674501730326) (lf 68725718556701) (lf 3359091)) (node (lf 118209782145171) (lf 1581121) (lf 6644391979) (lf 1753174)) (node (lf 53330676293661) (lf 8707854109071898132620) (lf 136905641107641) (lf 53330676293661)) (node (lf 11879686285) (lf 12617996332616565440534) (lf 3506487) (lf 11879686285))) (node (node (lf 148435143573510) (lf 66524279136281) (lf 139103053717661) (lf 3187075)) (node (lf 119307817394327) (lf 14228750536) (lf 7315529777) (lf 138550948364346)) (node (lf 1008894837687255184) (lf 14027399313) (lf 16980541660) (lf 1008894837687255184)) (node (lf 4362477613) (lf 66526426882073) (lf 3547567) (lf 4362477613)))) (node (node (node (lf 4765048839) (lf 133602945179827) (lf 136904298930329) (lf 3391835)) (node (lf 10403111059) (lf 106115288604825) (lf 123709890961569) (lf 123154966773776)) (node (lf 120407060603019) (lf 15638143177) (lf 68727597867123) (lf 120407060603019)) (node (lf 7046832169) (lf 981902380739747986) (lf 3285391) (lf 7046832169))) (node (node (lf 110512261177481) (lf 7852204085) (lf 120960977617050) (lf 3359083)) (node (lf 954862087519248530) (lf 102816283967642) (lf 1908841) (lf 100066027552796)) (node (lf 720662262378037388) (lf 7315529805) (lf 136905641074869) (lf 720662262378037388)) (node (lf 483371) (lf 14564368533) (lf 3309861) (lf 483371))) (node (node (lf 112709673787531) (lf 101167352135846) (lf 139103322218715) (lf 3506547)) (node (lf 963870386017198226) (lf 11806492703664571351072) (lf 199018181902378) (lf 2031736)) (node (lf 53330676293649) (lf 1663175) (lf 1121530463204868280) (lf 53330676293649)) (node (lf 3288686631) (lf 118211661586583) (lf 3391803) (lf 3288686631))) (node (node (lf 97316510998665) (lf 66524816023593) (lf 9298167940976408625308) (lf 3416479)) (node (lf 119309428072601) (lf 1468220762355195910) (lf 1657395038864932912) (lf 133053792796736)) (node (lf 1417385) (lf 1008921229187940496) (lf 1056863) (lf 1417385)) (node (lf 106114751766673) (lf 66526963769369) (lf 3260741) (lf 106114751766673)))) (node (node (node (lf 11208417415) (lf 133603213631667) (lf 9150562459341049888920) (lf 3318163)) (node (lf 14161240211) (lf 9150449853405433594024) (lf 1013430876934635680) (lf 85772107743256)) (node (lf 837755303000948874) (lf 1663051) (lf 68727597867093) (lf 837755303000948874)) (node (lf 11342766217) (lf 1744981) (lf 3449251) (lf 11342766217))) (node (node (lf 900812294652559497) (lf 16443154611) (lf 1810525) (lf 3285391)) (node (lf 47832447000599) (lf 68723839311931) (lf 8121032777) (lf 119857237147676)) (node (lf 990878240020267148) (lf 15906480331) (lf 2039929) (lf 990878240020267148)) (node (lf 11544125578) (lf 1761367) (lf 3457327) (lf 11544125578))) (node (node (lf 95118293082253) (lf 1515577) (lf 139103053766861) (lf 3342709)) (node (lf 84628054144109948558278664) (lf 12953518256) (lf 892973) (lf 123157516910646)) (node (lf 106113677893777) (lf 5436448785) (lf 68727329366109) (lf 106113677893777)) (node (lf 1450033) (lf 972895731106496662) (lf 3277117) (lf 1450033))) (node (node (lf 114910844690577) (lf 106115288719541) (lf 1843297) (lf 3359103)) (node (lf 7969822190145161576596) (lf 14430036103) (lf 63228563054643) (lf 133055269191766)) (node (lf 1368103) (lf 50033618214931) (lf 8658067553) (lf 1368103)) (node (lf 105564995944592) (lf 119311441764505) (lf 3211591) (lf 105564995944592))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 119311441666201) (lf 3162451)) (node (lf 936845490254913672) (lf 136902151184567) (lf 53332287299617) (lf 3506559)) (node (lf 32437539397651) (lf 14027399367) (lf 134706483585203) (lf 138553095848026)) (node (lf 100616656707719) (lf 118211795902611) (lf 1056865) (lf 100616656707719))) (node (node (lf 40133852274697) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3490145)) (node (lf 29139004497941) (lf 1414163272303001626) (lf 942179) (lf 117657945423896)) (node (lf 1286173) (lf 13758980235) (lf 139104933028083) (lf 1286173)) (node (lf 12416524425) (lf 7852499029) (lf 3490067) (lf 12416524425))) (node (node (lf 11476770955) (lf 31339772796967) (lf 68725987057749) (lf 3482023)) (node (lf 100615582834823) (lf 68723839311917) (lf 15638003880) (lf 1490998)) (node (lf 53328528777241) (lf 15906611405) (lf 13872528070710125068344) (lf 53328528777241)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 3408183) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 66524816023607) (lf 139103322218701) (lf 3449251)) (node (lf 119307280507029) (lf 1679561) (lf 15906472108) (lf 123157785346106)) (node (lf 123708011454617) (lf 15101206733) (lf 139104664527069) (lf 123708011454617)) (node (lf 4362477585) (lf 66526963769431) (lf 3473729) (lf 4362477585)))) (node (node (node (lf 188423) (lf 11289920815357093109778) (lf 136903762026649) (lf 3473751)) (node (lf 82814444134824463330082835) (lf 106115288703129) (lf 106390194929471083827036192) (lf 1179664)) (node (lf 102814874558611) (lf 14564335817) (lf 134156727763122) (lf 136355683172466)) (node (lf 1384489) (lf 120410953375891) (lf 3187075) (lf 1384489))) (node (node (lf 110511187370119) (lf 3557187605) (lf 120410684874907) (lf 3408231)) (node (lf 117108525703317) (lf 12550815898) (lf 196819561496614) (lf 136349643374616)) (node (lf 121506572230805) (lf 7315497035) (lf 139104664576181) (lf 121506572230805)) (node (lf 1400875) (lf 14295916693) (lf 3178789) (lf 1400875))) (node (node (lf 13624500363) (lf 1396146124410372118) (lf 68725718491165) (lf 3391859)) (node (lf 118209782145159) (lf 35738222010401) (lf 199018853187658) (lf 1785946)) (node (lf 35736342700049) (lf 14027415751) (lf 136905574121688) (lf 35736342700049)) (node (lf 15906250925) (lf 119311441748167) (lf 3522871) (lf 15906250925))) (node (node (lf 1187857) (lf 35737953542169) (lf 139103053652125) (lf 3219847)) (node (lf 119307280507017) (lf 1630279) (lf 7047094321) (lf 117660629778496)) (node (lf 1008911880453062808) (lf 15101206673) (lf 16980476124) (lf 1008911880453062808)) (node (lf 3288702993) (lf 66526963769429) (lf 3178821) (lf 3288702993)))) (node (node (node (lf 10134560903) (lf 102816485367955) (lf 136903761928345) (lf 3440987)) (node (lf 12013723795) (lf 136902151184553) (lf 123709890896033) (lf 133050571571216)) (node (lf 120409073885339) (lf 14564270217) (lf 66528306159701) (lf 120409073885339)) (node (lf 7046897705) (lf 1089988771796639890) (lf 3293443) (lf 7046897705))) (node (node (lf 756688309946753158) (lf 7852236853) (lf 120960977551514) (lf 3391851)) (node (lf 1237015) (lf 35738222026805) (lf 991337) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 1117027414004367540) (lf 8117288054694580748428)) (node (lf 352267) (lf 16443482325) (lf 3326245) (lf 352267))) (node (node (lf 95118293049483) (lf 101167352135830) (lf 123709890977949) (lf 3539315)) (node (lf 963870386017198214) (lf 11806492703664571285536) (lf 1941613) (lf 2064508)) (node (lf 88521223381137) (lf 13960298694) (lf 136904768684216) (lf 88521223381137)) (node (lf 401451) (lf 118761685926086) (lf 3440955) (lf 401451))) (node (node (lf 114910844559501) (lf 66524816023577) (lf 6510338139) (lf 3441021)) (node (lf 119309428007049) (lf 14430052551) (lf 1657395038596497456) (lf 136352327729216)) (node (lf 1482921) (lf 1728595) (lf 25636634718) (lf 1482921)) (node (lf 106114751733905) (lf 66526426767385) (lf 3293509) (lf 106114751733905)))) (node (node (node (lf 13355901063) (lf 133602945163411) (lf 9150593986187708924056) (lf 3375457)) (node (lf 14161436819) (lf 9150418326558640242840) (lf 123709823844512) (lf 1245208)) (node (lf 981870491076804746) (lf 6107537483) (lf 68727597867061) (lf 981870491076804746)) (node (lf 15637749927) (lf 5973385299) (lf 3482023) (lf 15637749927))) (node (node (lf 1138699) (lf 12416622741) (lf 53332555817045) (lf 3375473)) (node (lf 47832446984211) (lf 33539064438813) (lf 8121032745) (lf 123155772080156)) (node (lf 990879889489035404) (lf 13758980237) (lf 66528305946681) (lf 990879889489035404)) (node (lf 12483649674) (lf 52232775721043) (lf 3522863) (lf 12483649674))) (node (node (lf 112710479126669) (lf 31339772813337) (lf 121510733389981) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 12953518240) (lf 8389501005) (lf 136351656640566)) (node (lf 123705863938193) (lf 6510223433) (lf 14020102025498824900700) (lf 123705863938193)) (node (lf 4362477613) (lf 118761685827734) (lf 3350935) (lf 4362477613))) (node (node (lf 792721505079361672) (lf 101717107974297) (lf 53332690018385) (lf 3383707)) (node (lf 7969822186296669536392) (lf 117661167575174) (lf 1666395641519816786) (lf 136353804124246)) (node (lf 3691323431) (lf 63227757748243) (lf 8658067521) (lf 3691323431)) (node (lf 105564995911824) (lf 123709622509769) (lf 3342663) (lf 105564995911824))))) (node (node (node (node (lf 1204363) (lf 63225610002451) (lf 136903762043033) (lf 3359063)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 106390194929471084095537232) (lf 3539327)) (node (lf 32437539397643) (lf 14564270279) (lf 16376553682) (lf 133055940280416)) (node (lf 12215189671) (lf 133605361361107) (lf 1056833) (lf 12215189671))) (node (node (lf 84122371432583) (lf 1089973376486105234) (lf 121510733439179) (lf 3514795)) (node (lf 86321931657363) (lf 1414163272302936090) (lf 7047241767) (lf 119856968712216)) (node (lf 85837127663781805736230924) (lf 120410282221707) (lf 136905641320661) (lf 85837127663781805736230924)) (node (lf 15637881001) (lf 14564368595) (lf 3490073) (lf 15637881001))) (node (node (lf 13624254603) (lf 1396146674501828646) (lf 68725987057741) (lf 3506545)) (node (lf 118207768879239) (lf 68723839311901) (lf 7315677227) (lf 1523770)) (node (lf 35736342732817) (lf 14832738445) (lf 13872528070709319761976) (lf 35736342732817)) (node (lf 11611234445) (lf 12617969311018801217558) (lf 3424567) (lf 11611234445))) (node (node (lf 139275) (lf 31339772715033) (lf 123709890863261) (lf 3473785)) (node (lf 88520954929289) (lf 1745097) (lf 7315726417) (lf 133053390143546)) (node (lf 123708011454609) (lf 14027432081) (lf 139104597410012) (lf 123708011454609)) (node (lf 532529) (lf 53332287348761) (lf 3506497) (lf 532529)))) (node (node (node (lf 319495) (lf 102816619602099) (lf 136904298930377) (lf 3490135)) (node (lf 10403094675) (lf 136902151184565) (lf 106390194929469984315408416) (lf 102264245534736)) (node (lf 120407060603027) (lf 15638077641) (lf 16309174450) (lf 138554706460786)) (node (lf 3825541159) (lf 133605092909203) (lf 3195139) (lf 3825541159))) (node (node (lf 92919001391241) (lf 7852171315) (lf 120960977617098) (lf 3424615)) (node (lf 954848893111279762) (lf 12550750362) (lf 196819561267238) (lf 138548666662936)) (node (lf 121506840682645) (lf 5167996941) (lf 139104933028053) (lf 121506840682645)) (node (lf 3959791659) (lf 14832836821) (lf 3227941) (lf 3959791659))) (node (node (lf 909820593553113227) (lf 101717107957911) (lf 123709890978005) (lf 3424627)) (node (lf 819738705199775878) (lf 35737953509409) (lf 199018853187626) (lf 1835104)) (node (lf 53328528744465) (lf 1712331) (lf 136905574121656) (lf 53328528744465)) (node (lf 15906218125) (lf 119311441748119) (lf 3277113) (lf 15906218125))) (node (node (lf 5435957257) (lf 66524816023605) (lf 8265136760400524181660) (lf 3375485)) (node (lf 119309428007063) (lf 5839069255) (lf 1657395038865129552) (lf 119859653066816)) (node (lf 1008911880453062800) (lf 123709085556881) (lf 139104597410012) (lf 1008911880453062800)) (node (lf 4362477609) (lf 66526426865689) (lf 3195205) (lf 4362477609)))) (node (node (node (lf 11208302727) (lf 133603213615283) (lf 9150593986187843240136) (lf 3490139)) (node (lf 14161207443) (lf 136902151184537) (lf 123709622460577) (lf 136349106503696)) (node (lf 120409073868947) (lf 15638012041) (lf 66528306159669) (lf 120409073868947)) (node (lf 11879653543) (lf 1089990970819895442) (lf 3326211) (lf 11879653543))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 990912328639266970) (lf 3441003)) (node (lf 47830433718291) (lf 35738222026797) (lf 860233) (lf 105563585773596)) (node (lf 990879889489084564) (lf 14027432139) (lf 1135041812513849524) (lf 990879889489084564)) (node (lf 102815948431499) (lf 14832803989) (lf 3359023) (lf 102815948431499))) (node (node (lf 112710479093899) (lf 101167352037526) (lf 139103053766869) (lf 3277173)) (node (lf 963870385950048390) (lf 11806492703664302850080) (lf 1024109) (lf 105565330604086)) (node (lf 106113677893785) (lf 1712209) (lf 1121530463204868280) (lf 106113677893785)) (node (lf 401447) (lf 972895731106496662) (lf 3473723) (lf 401447))) (node (node (lf 97317584773257) (lf 66524279021593) (lf 6510338135) (lf 3473789)) (node (lf 6789122479188201341064) (lf 13490512007) (lf 1990771) (lf 138551351017536)) (node (lf 1482925) (lf 50033618231379) (lf 8658067577) (lf 1482925)) (node (lf 105564995944616) (lf 123709622509781) (lf 3342661) (lf 105564995944616)))) (node (node (node (lf 13356032135) (lf 133603213598867) (lf 1794139) (lf 3408225)) (node (lf 7748434236364146507923) (lf 9150449853405299277976) (lf 123709823778976) (lf 100065759117336)) (node (lf 981886983818403986) (lf 6107521035) (lf 13724918087124272185396) (lf 981886983818403986)) (node (lf 12416589993) (lf 7852433491) (lf 3547567) (lf 12416589993))) (node (node (lf 352267) (lf 16443187381) (lf 68725987057755) (lf 3408241)) (node (lf 47832446984199) (lf 68723570860061) (lf 136904835670185) (lf 133051376877596)) (node (lf 1318945) (lf 14832771277) (lf 66527500640313) (lf 1318945)) (node (lf 1417261) (lf 52232775721031) (lf 3277107) (lf 1417261))) (node (node (lf 112711552868493) (lf 66524279136309) (lf 139103053766813) (lf 3375481)) (node (lf 84628054252200188107210760) (lf 12953452704) (lf 8389500973) (lf 105565599039546)) (node (lf 123708011454621) (lf 5436416017) (lf 14020102025498824900668) (lf 123708011454621)) (node (lf 401453) (lf 118211594469526) (lf 3375425) (lf 401453))) (node (node (lf 936836693155217544) (lf 136901614297269) (lf 53332555800657) (lf 3408255)) (node (lf 7969822190145161576584) (lf 1646665) (lf 1666395641519816754) (lf 138552827412566)) (node (lf 335911) (lf 12470512453668838203410) (lf 1056889) (lf 335911)) (node (lf 1466419) (lf 136904298930391) (lf 3244363) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4a389c38b07a9 0x79c348471583d2 0xc34175471783d2 0x1c6e17683d48e33) (w 0x18aa38ec71709e9 0x19942dc471f8cfa 0x1c8e25a87088e43 0x17a2392c67d0bbd)) (q (w 0x199433145e98b3e 0x19022f1c5e30e4f 0x1072394c6630cca 0x1014175472b861a) (w 0x1cbe33e85b68e5b 0x198e33186650c41 0x1502398c545091a 0x19ec2ba4733896a))) (q (q (w 0x19f432f47358b42 0x1ce633e867a8e6f 0x123439dc5750c3a 0x1cfe38f865e8e7b) (w 0x1d0625a87330956 0x1a322e8c67d0ba1 0x186c2d9474386c2 0x1d1617181710bea)) (q (w 0x12c43a3c59d0c61 0x1ce639c865e8e93 0x1d36399874b8aea 0x170a2dbc7250b6d) (w 0x96c12a47378e6e 0x1d4633e863c8e9f 0x1d4e2ba84f50cf6 0x1d561b3836b05d5)))) (q (q (q (w 0x762331c6630a89 0x79c16b47578302 0x1a1634285748eb3 0x1d6e2ba859f0d0d) (w 0x1c723aec0c707b9 0x11d4366471d896a 0x14fc27a475f8d9e 0x187431e82d7091a)) (q (w 0x87c00447618bbe 0x1d9613282468ec7 0x13c23b3c23f0a71 0xe23b4c1e3097a) (w 0xc341ee476b802e 0x1d443154305860a 0x13c23b6c4ef0c57 0x12d43b7c5470e52))) (q (q (w 0x1dce2bb877189ae 0x15a23bac2370441 0x17442ef47778392 0x17c23bdc2a30ef3) (w 0x101c2aa477d8cba 0x1e06292850a8eff 0x187a3c1c28d02f1 0x3da30fc6710ce6)) (q (w 0x189c3124785850e 0x1e2624585e70f0f 0x17823c5c59b0b8d 0x1b323c6c6710ce6) (w 0x44c004478f88f2 0x19cc2e94791821e 0x43408880088ba7 0x1e561b482ea8f27))))) (q (q (q (q (w 0x1274250846508c2 0x1e5622887948f2f 0x127a340c6810ae9 0xbac232879986ca) (w 0x1e6e3cb84110816 0xbaa3adc75b0b99 0xb7a3cec46508c2 0x1e0a3cfc56d039a)) (q (w 0xc8c21a47838526 0x1cb23d1c45b0f43 0x814362472d87f6 0x16ee2ce85ba8f4b) (w 0x47e0908007023d 0x170a090c36505d5 0x1cdc12547a78cfa 0x182e332860a8f53))) (q (q (w 0x159a303c67d0c0d 0x1eae17585350682 0xbaa2dec59f0b79 0xf9436e47ad88b6) (w 0x187236cc6db0db2 0x19cc33846078c0e 0x1ec60ce81788f5f 0x1b6c37882650e11)) (q (w 0x8342c985be8f67 0x17b417145938b62 0x5c42cc85b48b7f 0x16d629285508b33) (w 0xaaa23bc4770d9d 0x1ec23dac2db038a 0x1ec62a885550a52 0x123a3dbc38d07b1)))) (q (q (q (w 0x1494284461f8c3e 0x184e33986128f73 0x15dc36a47bb8c12 0x1efe292854c8f7b) (w 0x1f0636785810da5 0x127a390c7210b8d 0x59416e47c38672 0x1b2a3e3c2830f8b)) (q (w 0xca4217478f8f1e 0xaec15c86c28f93 0xb54392867a8f97 0x12d4257467b8aea) (w 0x1f3631584f48e4b 0x23c1db812d0165 0x1f3e23b86ca825b 0x2ca3e8c4a50da1))) (q (q (w 0xe141ec47d38472 0x83c15547d587f6 0x30410c82548faf 0x1f6e2ce86428fb3) (w 0x1af438584430e01 0xb9c17483728fbb 0x1f7e33e863286e7 0x1ca42a347e18cbe)) (q (w 0x6cc15347e389de 0x5dc14e47e5857e 0x79416b47e782e6 0x1fae332864e8fd3) (w 0x4540b545d58baa 0x1fbe022807c8fdb 0x13c4319c7510c65 0x192e33e864a8ea3)))))) (q (q (q (q (q (w 0xa6e0b981770535 0x8233ec199030d 0x192c31e47f185f6 0x193433985c48fe7) (w 0x1fd60ff82aa8b8b 0x1f8a3fbc1a70631 0x1f8e2b984d7096a 0x19823fcc2370559)) (q (w 0x1fee2a1855d0f5e 0x16b43fec66b0b15 0x6d43ffc1710002 0xfcc2a248018362) (w 0x201628986d29007 0x18b2403c6730c99 0xb52326c64d0ce6 0x201436a48098bbe))) (q (q (w 0x202e18d84cc900b 0x162e2c6858b0001 0x7fc2d085c30491 0x1ebc31f458d8cbe) (w 0x92c39b8546901b 0x203e1d484728e6f 0x204613182650d59 0xea3bcc779054d)) (q (w 0x61e0c387f10622 0x1332409c1b30dd1 0x814154481589ae 0x167e2cf85d8902f) (w 0x200a2ecc5130ac1 0x1744337480384d6 0xd840f484f49033 0x151a40ec5731037)))) (q (q (q (w 0x16742f2481f896a 0x208e28885669043 0x190a412c1a50fe1 0x209e16b88219042) (w 0x1b22414c5110ad5 0x115c3d6482b84ca 0x14d2416c42f0f5b 0x30c1eb482f8762)) (q (w 0x8ec2b543d78e5a 0x13f426a88229063 0x18e632286389067 0x13542b345d78bae) (w 0x18d63398634906b 0x135441bc5110ad1 0xa9c2eb84ce9073 0x20ee1d583948baf))) (q (q (w 0x18da41ec4d50ad9 0x13f4269864f0cca 0x20fe2cf82a28c9f 0x15b2420c7db1039) (w 0x19ac3024843876a 0x211628885448c0b 0x1e52423c4b30955 0x12742508795889e)) (q (w 0x212e297856a9093 0x158a40fc573103d 0x9ac37a484d89ae 0xbd41fb82ea909f) (w 0xf72428c3df07b2 0x21561fe885385ea 0x13ca42bc38b0871 0x1994317485989ae))))) (q (q (q (q (w 0x4861b481208c5f 0x1ada332c45105d5 0xebc175485b857e 0xcfc18283d910bb) (w 0x218600f835490bf 0x13c2431c09307b1 0x21960ec84ad098e 0x219e1fb83fd05d5)) (q (w 0xbaa434c2fb07bd 0x7fc12c486b881e 0x21be0b9829e90db 0x14da438c3a905d5) (w 0x21ce2a68555047e 0x151243ac44f0cc9 0x5cc0fd487787d6 0x109c1aa41fb83fa))) (q (q (w 0x21e617a83d503fb 0xd5243dc1ff0565 0xd341ea487d8646 0x2206090849890ff) (w 0x18f2419c8330999 0x14442a648838f4e 0x13c42ae88858966 0x221e2b9863d0cde)) (q (w 0x18f42dc863110c9 0x17242d0859b0b3a 0x12d412585c30b8e 0x166e0c0857304d6) (w 0x15342a881a70989 0x16860f4859a8b3b 0x6222e1c4a709e1 0x18c612a85c78332)))) (q (q (q (w 0xd441ea486584b2 0x17b2445c4a11113 0x17b617180010ffa 0x1ffa3fec77505b9) (w 0x12b2100c2010406 0x15cc25a81810f9a 0xb740cf829c8f9b 0x6cc2eb488d85be)) (q (w 0x223e10d82588baf 0x106c250833f0939 0x1f0a448c2e505d2 0xaca3e1c32b069e) (w 0xa0416e42b38436 0x127c186849c9127 0xce01982ea912b 0x191a44bc3610919))) (q (q (w 0x1cb43ae46478c4e 0x22661da85068ebb 0x15aa44dc3870866 0x69c2a8489d88a6) (w 0xc1c1ec41a78a9a 0x164c0b8489f87be 0xcfc1a380808b27 0x10e419c84329143)) (q (w 0x229610d850e9147 0x229e0b3836f093d 0x1ce62ba87390a89 0x1cec24448a98a26) (w 0x184e309867e9157 0xb4a456c3ff07b1 0x14d2457c57d058e 0xe2458c23b0a0a))))))) (q (q (q (q (q (q (w 0xb7201cc0190616 0x1df430148b382ae 0x17b21b1c36305c6 0x15d21bbc37b06ee) (w 0x17b6322837b8d06 0x180e208840b05d5 0x1092322c40910d5 0x191c3124683887e)) (q (w 0x191e10d85088c4b 0x1df625b835d09dd 0xb723adc75b0491 0x10ec455486b8506) (w 0x22de0cb8188916b 0x19cc33fc67f0ae9 0x112445546718ce2 0x22e6338855c8ce7))) (q (q (w 0x22ee0c2828704ad 0xb8a45ec43f1155 0xd5c24c45f78bee 0x23060b2879a917f) (w 0x183a3b6c76d0955 0x58c250460f8c4e 0x23162cf86869187 0x1732463c5750552)) (q (w 0x741ec45cd8bd6 0x54445548c987aa 0x233615f82a49197 0x1552467c3e107a9) (w 0x17b432148d18512 0x1672321c4ef0bdb 0xffc24c48d387fe 0x235e00d818891ab)))) (q (q (q (w 0x235a46cc25304aa 0x235e129825502ea 0x126246dc62f0955 0x151a46ec3450682) (w 0x14442ce48df8e96 0x238e25a84aa91c3 0x1886310860b0789 0x15722f8c5f105c5)) (q (w 0x14942b348e5901a 0x23a614b88b291cf 0x1554475c19d0989 0xa2c062825491db) (w 0x23c6292856891df 0x14e22fac5f505c5 0x23ce283850f0476 0x10e230bc6270c2d))) (q (q (w 0x23142ba48f58232 0x11842b348c5854a 0x96c16e48f78a56 0x1cee39d848a91f3) (w 0x184c21148fb8876 0xebc25046138aea 0x6c12948fd893e 0xa142a848ff84aa)) (q (w 0x1dae0cd876a9203 0x1c5a048c0910fa5 0x15fc39947d38596 0x1f5606187d48e67) (w 0x22ea401c5811005 0x11d434148bb818a 0x1da62bf87688d07 0x225a3a0c57f0e81))))) (q (q (q (q (w 0x11d445e48978b0a 0x1d862c18760917b 0x22cac5950001 0x163c00045978b2e) (w 0x62c880008b1f 0x5c2046c5a50119 0x16bc0b845918b5a 0x16b62d881708b4b)) (q (w 0xb8a0b8c5b302e1 0x17cc17145af8bde 0x15d6343857485c7 0x2322d3c6270b4d) (w 0x17ac2d4408d8c4e 0x16ae2f585aa8b53 0x163a2d8c66b0bf1 0x19b42d7458f8cda))) (q (q (w 0x632e80008b5f 0x17c22d2c65d0b49 0x18ec2d645b38cba 0xb8e31d82e28b5b) (w 0x17d22cac61b0b29 0x17742cb45eb8c36 0x17761d588b08b2f 0x1c722f7c34109c9)) (q (w 0x15ec45e45f18afe 0x17d608488cc8be7 0x14222fcc0170311 0x1d1230dc393013a) (w 0x1240dd43018602 0x1404b88648c4f 0xab4024811c8c77 0x19ae04d82ac8cbb)))) (q (q (q (w 0x13ca336c7350bbd 0x16542e046878bda 0x22c62e682488e3b 0x143a44cc3a91131) (w 0x166245ec5090756 0x25c1c948cd858a 0x24160ae849e9207 0x157a483c46706de)) (q (w 0x19b416b480d901a 0xb5c2f185468cdb 0x242e1ba850a9213 0x22343c4d70d0d) (w 0x94a486c0cb019a 0x86c156490f832e 0x244e0ed82de9223 0x108a48ac6710ac1))) (q (q (w 0x17d62b085f509f2 0x13f248bc3ab0ad5 0x201c27e49198a22 0x1ccc3f088149237) (w 0x223f0c513094a 0x13743a2491d8126 0xc6c217491f89be 0x14442a8492186ea)) (q (w 0x19ea491c56104b6 0x4242fa49258576 0x208427a45f58886 0xa142aa492785ae) (w 0x18ee04e863a9253 0x15b2495c2831165 0x11b4175492d8876 0x135c2ae492f88d6)))))) (q (q (q (q (q (w 0xf5404b83969263 0x8cc290493387ba 0xe0c28342338a8e 0x8cc2a045218a56) (w 0x24d629685088467 0x11ca49bc33d00fd 0x144c49849398226 0x24f604880fc9277)) (q (w 0x235a310c6210911 0xbaa46bc5390ece 0x444157493f85f2 0x250e2ef82d69283) (w 0xe524a2c0a7013d 0x19aa4a3c4350136 0x7bc1684949813a 0x147428d891f04e6))) (q (q (w 0x13ba4a5c5630ac2 0xdd4280494d89ba 0x86c129494f83fe 0x254e224848a92a3) (w 0x255622e845905d5 0x20ca4abc28505b5 0x10cc21a83750636 0x256607485509067)) (q (w 0x96412b8237044d 0x100c1fc82ea92b7 0x105420682ea92bb 0x258614b82e092bf) (w 0x1c624b1c3b510e5 0x154238cc3af067e 0x251c21749658a6e 0x259e14b8554928f)))) (q (q (q (w 0xb524b4c2bb05a5 0x9fc2a7496b8576 0x14c42b5496d8a62 0xabc04c822492df) (w 0xc3c43949718556 0x1fac27e497385ce 0x86412c49758d02 0x25e613f855092ef)) (q (w 0xab21edc37507b5 0xbc07f497b841e 0xcdc19c88d492fb 0x13140ba853692ff) (w 0x24b626a892c9303 0x1fa4c1c4b310e5 0x14a44bc4985827e 0x261e1c8850e92f3))) (q (q (w 0x26261a2833b085d 0x2572473c45b11cd 0xbaa4c4c38b1312 0x2624473498b867e) (w 0x7fc12348e792ba 0x263602d807c9313 0x17d230dc61b0a0d 0x68c26245f5857e)) (q (w 0x26461918946931f 0x264e173852f0b39 0x2642425c84b05d5 0x1894279499585d2) (w 0x26664aa8434932f 0x266e17382f51265 0x10ba04fc0a9013d 0x16bc2fd40a9869a))))) (q (q (q (q (w 0x17ee173846e8b5f 0x16624cec16105b9 0x150a0f5c1eb03de 0x56c16e41ef848a) (w 0x267e14282dc848b 0x147e2f586590a3d 0x1e0a4d0c33910b9 0x268e16e82df03e6)) (q (w 0xe8e11a83a30a3d 0x147e1c780cb07b1 0x15724d2c5270a0d 0x105a1d1c5630746) (w 0x21c24d3c2e505d2 0x14ac2b549a98672 0x26b60ff85029357 0x211232cc5eb0cb1))) (q (q (w 0xe9c1cb484584b6 0x26c617484e4935f 0x12342a384ed05ad 0x1cd43c387270bbe) (w 0x13d24d9c6850d02 0xd8444b86258c4a 0x26de292856a936b 0xf0a4dcc3790789)) (q (w 0xe3c1ea49bb86f2 0x7fc12949bd85ea 0x27061e68354937f 0xec42a749c3885e) (w 0x159c38c854c938b 0x127c207879c938f 0x246c30449c98942 0x246e2cf82a68c13)))) (q (q (q (w 0x19124e5c09d0729 0x46c21949cd86ca 0x27460e68568939f 0x14da4e9c1db05b5) (w 0x275e2a789d58762 0x265e1b08997112d 0x247a4ecc09301a1 0x150a4edc51d0a36)) (q (w 0xbec1ee47b38f66 0x277e20083dc93bb 0x224f0c2750db9 0x1e244b549e38092) (w 0xafc2b14789887e 0x2086410885893cb 0x279e13782c305a5 0x1de615d877912d5))) (q (q (w 0x27a6233846305d5 0xae440449eb8932 0x45415748098e6a 0xec41d3850693db) (w 0x27c61d3839293df 0x10ba332c3af0cc9 0x240a4f9c4350136 0x19641194903874e)) (q (w 0x19661b6849e8467 0x27d60fa829305c1 0xb7a146c28d05b9 0x68401c49f783e6) (w 0x242201cc07f0106 0x12ba484c1e7096a 0x15b239fc5470e7e 0x26415549f9839a)))))))) (q (q (q (q (q (q (q (w 0x1f8436a49fb855e 0x1c9c40f49fd8da6 0x15b426a84cd0c6e 0xc6c1f084a513fa) (w 0x2574369826b0856 0x1d7c191872d0d3a 0x2d445849fd8f9e 0x2440188690cd2)) (q (w 0x141c0ff80990a22 0xca44fe86d10a1e 0x2574369826b085a 0x1d7c191872d0d3a) (w 0x21b436248038f9e 0x205e0d988170552 0xee07a81a50075 0x61c0ba82250555))) (q (q (w 0x76436981ad080e 0x95c36281810f9a 0x1fc440b86c70076 0x1b4417d83dd000a) (w 0x1d7c434838b0fa2 0x7a408183570f9e 0xee2cf85bd0d1a 0x194436a87db10b1)) (q (w 0x15cc0ff85030ada 0x6b40d986c70556 0x16f401d817b03b2 0xe2c3e886d106ea) (w 0x1c641ab875f10d2 0x7a43e782fb07ba 0x208c36a403b8d1a 0x192432a885909fa)))) (q (q (q (w 0x10d434681e90076 0xd5c38c83670682 0xdd417d83dd0ae6 0x21a41c587d10da2) (w 0xee17287cf0ebe 0xd5207ac1490d61 0xee3e782fb0076 0x2574396872b06a9)) (q (w 0xe0417d83dd0076 0xee3e7875f10d2 0x2a61ef885f0151 0xe0421783af1111) (w 0x61e3e7875f05d6 0x200c00480cd0d89 0xf5438c84330126 0x2a40c38329069a))) (q (q (w 0x1f3c17583810d9e 0x2a61b3836b0ebe 0x1db20c3c3b50b39 0x1294402874108fa) (w 0xd3636984b50ae6 0x175a23ec42f0ebd 0xbec1aa45d7857e 0x143c3e885d68cab)) (q (w 0x1d7c08b80990d8e 0x2064426472b8206 0x1b1c3e6c2bf0fca 0x135c39580090232) (w 0x10e4081875f0ae6 0x11f421d89550d62 0x1d7c41686d508fb 0x1cae3e780a90caa))))) (q (q (q (q (w 0x1cac3f2c2f506a9 0x2462395c0a90f9e 0x1b5431b856b0fd6 0x13540d985d7099e) (w 0x44c1a586c70d62 0xdd408184290232 0x18dc25988da8baf 0x135c1a684cf10e6)) (q (w 0x13c3d181ad0daa 0xbac3e880530bae 0xd5417682f5079a 0x1b441c080a90d9e) (w 0x1f3c3af872b0716 0x1d7c1c6872a869b 0xd34004472b8f9e 0x2a43e786550e56))) (q (q (w 0x1cae3d68432869b 0x9ac0c087a9103d 0x1b4c1ef80b507c2 0xc8c3e783d512ba) (w 0x1f3a3d4c75f069a 0x1ea43624817921a 0xf7c202869d102e 0x1d7c1a6832907aa)) (q (w 0x20ca3d4c7cf05ea 0x1b4a411c635100e 0x12cc25a831912ba 0x217e40b86c49067) (w 0x12b40bd81810fe2 0x1f44411862d1066 0x109c00486d10052 0x1ea41c6842d0716)))) (q (q (q (w 0xc8c05487cf05ea 0x18b61a6875f0652 0xf541ef880310bd 0x1ea63af83290f9e) (w 0x1c7c32f874f103d 0x14843e884b50956 0x1f3c1c083d907c2 0x1b4c362874f8ebe)) (q (w 0x2641ec83f91006 0xbb417d80090126 0x1eb41c084330f52 0x1b3c3e7862d05d6) (w 0x1d7c1a683290646 0x18b61a9834c87f3 0x1f8442fc50f0da1 0xf844ae80950da6))) (q (q (w 0x21b61c683d507be 0x1b441c5889b11e5 0x1b5436983f30fc2 0x18dc31784ac91b7) (w 0x1b1441988150302 0x205c00a87d105d6 0xf541ee87130702 0x1d7434e88db12ba)) (q (w 0x1b3c3e7886d0012 0xca4191831b0152 0xfe436a834d0ebe 0x10b43d440a98c5a) (w 0x1d7c1a6862d0152 0xd843f140a98d9e 0x1b3c40b86c504d6 0xf8436a80a90d1a)))))) (q (q (q (q (q (w 0x1a744ae86d307be 0xd363e783d50e5a 0x10bc21c83af1271 0xf543af834d0652) (w 0x1c641aa434d8f9e 0xc8c1ea842f07f3 0xd363af87cf069a 0x187e1b0861f1099)) (q (w 0x1d7a316c9630a99 0xbd417d86d508fa 0xd341a987cf069a 0x11f610284fe869b) (w 0x18de43989810b39 0x13f4389c7f309dd 0x15cc3698805096a 0x193632684fc8fc7))) (q (q (w 0x1fce175895d12e5 0x1ac415f84490c3d 0x53c08c81130d8e 0x101c01d869d0012) (w 0x10d431b83e1079e 0x1fcc1728323067e 0x2a434686cf0ae6 0xe2c1c0838d0daa)) (q (w 0x1d7a30fc7cf0ebe 0x6c42cc47f390fa 0x146417985fd02fe 0x12b426784fd0026) (w 0x18f438f87df0c96 0x11dc2b9876d09de 0x1b3c054868d06c2 0x257417f898309ae)))) (q (q (q (w 0xe0430f87f305d6 0x2a434683610fc6 0x1f4436a84d70d9e 0x1f3c3af838b0da2) (w 0x18da23bc34d06ea 0x1f8c23b82f5079a 0x1b443e8836109ae 0xd341ba838b0702)) (q (w 0x1a34367875f0f9e 0x8921a6c6d50152 0x82404644778476 0x42d980a3020a) (w 0x193c32983210bfe 0x1b4c4e3851109fa 0x207427984b509b2 0x6cc0f483610ae6))) (q (q (w 0x28e2d285fe811b 0x136426d8321045e 0x134c27e850302fe 0x1f7c32581d9099e) (w 0x8be324863d0b7a 0xc3c04680b50609 0x6cc0348355045e 0x1a617f81e90d8e)) (q (w 0x14c4156824f0449 0x25742a6855507ba 0x23625984b50da6 0x192c0d6887b0a05) (w 0x23440e863d045e 0x13ca046c1e90da2 0x6cc117c4d5045e 0x1ac404686c700d2))))) (q (q (q (q (w 0x10a43d6845b08be 0xe341ba841f0ae6 0x7a41b0838b0da2 0x6cc117856c80d3) (w 0x1a421a81190d8e 0xdd420f8573007a 0x7a41b0838b0da2 0x13f42e2824a80d3)) (q (w 0x15342aa851104b6 0x207431584ac811b 0x1684369808d0966 0xf3c34e86c50302) (w 0xec06380cd016a 0x1a3436780690012 0x1b441c683750152 0x1f3c3af838b0fa2))) (q (q (w 0xd042b6403b869a 0x1b4421a80430bae 0xbec004838b0fa2 0xbac1a687ad071a) (w 0x1f3c1c0803b05ea 0x20f4279403b8ebe 0x15cc1b081e900d3 0x10b421388230c7e)) (q (w 0xe2c36887d10076 0x2a434686cf0f9e 0xf6201dc34d0ebe 0x1ea440182fb123a) (w 0x1f3c3e4842f0866 0x1d3c369422f8ebe 0x2442582eb0132 0xbb417d82f5102e)))) (q (q (q (w 0x8bc19187a90d8a 0x1f3c3e4842f0866 0xec1a6875f0d9e 0x20cc4208622845f) (w 0xf8438c8315091e 0xbd435883d50292 0x10ec3d6845b08be 0x1f3c2b98361045e)) (q (w 0x2a434686cf0ebe 0x133a01dc03b069a 0x18e427884ad03a6 0x2a62b987db0e8e) (w 0x19da0a4c8150e15 0xea44c541d38152 0x882117c439086a 0xc1628785070476))) (q (q (w 0x143a18ac38b0a1d 0xd361c585070476 0xe2c1a682210a1d 0x7c4410896a869b) (w 0xae40a382d483e3 0x21a41d383dc891f 0x6cc372451985f6 0x66411382548b43)) (q (w 0x16964ad818902ea 0x1ffa2d9c7330e11 0x11ba2e2c18302fe 0x175e2b58569068a) (w 0x14022fec4a509f9 0x2034278461f840a 0x15542a884b30a22 0x16be2d782f28c47))))))) (q (q (q (q (q (q (w 0x762315c8070a01 0x814123463f8b7a 0x16de2db81d88c9f 0x19de189830907b9) (w 0x73e0e481cf009d 0x25aa3a7c5130a85 0xea421a475f83ca 0x13923b6c8f5072a)) (q (w 0xb6c2b487a9839a 0xa8c0bd89be8f9f 0x1f8e2de859f03b2 0x1caa3f9c3a90729) (w 0x1ffe1738457122e 0x200e25084630241 0x15b2406c7a70495 0x27344e4481789c2))) (q (q (w 0x20864e6849e903b 0x1532411c03b093a 0xc2417e4833908e 0x211e0e881789083) (w 0x207a436c30705f9 0x9d41f582d70bc6 0x129427f45e38ae6 0x24360c086da91b7)) (q (w 0xe5a48cc57909dd 0x14d248ec4290752 0x24e62b68569076a 0x1d9e28488bd0ecd) (w 0x14d24adc3a90725 0x210e3bb81c91086 0x6ea4b1c02d01f1 0x8dc155496b8eee)))) (q (q (q (w 0x10fc22086c29303 0x1b041f9869a9307 0x127c1a1813c9317 0xe1417549bf88ce) (w 0x1fe411282ac938f 0x1aec22487048ff3 0x144c34a47059306 0xd1427246958d32)) (q (w 0x242e288890a9307 0x272617282e708e1 0x2252382c7050fb9 0xa5417047dd9392) (w 0x27fe1f586ca93fb 0x260e2b489830ad5 0x28061ec88c9019d 0xdbe1b7837105d5))) (q (q (w 0xcfc3ce87ad08dd 0x23aa501c3b5125e 0x28162a785510626 0x14dc1d882e711d9) (w 0xcc418048ed940a 0x13bc0e081910462 0x15e4278855f0aba 0xc0608984348323)) (q (w 0x79c503c4b509e1 0x282e01880f89413 0x15b22d8c5b10b21 0x232a501c5691406) (w 0x232e23d803b0b12 0x10ca506c29505b5 0x19342554a0f822a 0x15e426b86428c9b))))) (q (q (q (q (w 0x28464ae89f08c87 0x1b22509c1b3099d 0x12c0914a1582ca 0x940118744942f) (w 0xf942aa86d28047 0x24bc2b8402587c2 0x286614282528ae3 0x1d26252874906f5)) (q (w 0x286e37483eb0d41 0x28761f283eb0d51 0x287435683e70e11 0x1be41f986a4943f) (w 0x288e1f9869c9443 0x8ec282809d044d 0x287c51086fc944b 0x94c04a8226944f))) (q (q (w 0xc4401b4a2984ae 0x1ac41b089529457 0x4fc0b081570d1a 0x10c1a4806292a7) (w 0x18e09b813d0ada 0x15521a4c2970f89 0x289a516c3d50612 0xda517c3e10aaa)) (q (w 0x54c3674a318616 0x10ec0344a338d1a 0x28d60fa817880d3 0x28de24f83f70241) (w 0x199251cc8670941 0x7342f74a3b87fa 0x240e1e789028bdf 0x1b2248ec09b1239)))) (q (q (q (w 0x55c1464a3d9466 0x27d60b089f4947f 0x216250eca1d1441 0x15dc2ec48598af2) (w 0x21362bc884c8bb3 0x279a4dcc4791371 0x15fc50449e78aee 0x28862018a2c9413)) (q (w 0x7c23e6c5790f99 0x15fc3a641f18b0e 0x22a62bb88a88e9b 0x265a3c4c4750f11) (w 0x16144a949978b0a 0x188e2bc862292a7 0x34e069800501a9 0x26ea06ac5850ef9))) (q (q (w 0x100c4cd447988f2 0x24ee2bf893a8efb 0x1d7a3bcc57d0ef1 0x16243c4475f8afa) (w 0x24962be89248f13 0xb6a484c5871211 0x10ac19549bb8fce 0x14e42844a2d8096)) (q (w 0x1408d4a41917a 0x70c3a24a438006 0x291e25284ac948b 0xb6a524c4d90e89) (w 0x9ec0bc4a4b84f6 0x2402527c281149b 0x140c44a518c8a 0x26c2874a53844e)))))) (q (q (q (q (q (w 0x1b3c0b3868c94ab 0x296625a871094af 0x13c252dc5150bed 0x4fc16e48e591ca) (w 0x297e25a870c94bb 0x298637d85130dfd 0xf62531c5110a19 0x24c1564a658756)) (q (w 0x189e31382ac94cf 0x15b23ebc1770fae 0x32412a4a6988a6 0x29b610d876694d7) (w 0xb72537c15b0d61 0xd7c48f4a7182ce 0x29ce107817886bf 0x1c0a53ac3ab0a6d))) (q (q (w 0x176a53bc6c10886 0x191424c45db8b5a 0x47253dc32314f3 0x29f64fd82af0096) (w 0x150a53fc3b50c6d 0xe2c2834a81896a 0x2a161c588c89507 0x2a0a543c1150869)) (q (w 0x7d45394a898a22 0x86c1554a8b83e6 0x254400d8254951b 0x29cc12a4a8f8436) (w 0x15aa548c01b030a 0x2172549c5dd123a 0x21761ec83df060e 0x14d23c9c7930d61)))) (q (q (q (w 0x26c64c189391362 0x13fa215c42b14f9 0xc342aa4a7d8fa2 0xbdc1aa4a95861e) (w 0xffc20980d0952f 0x86c10785369533 0x2a6e064869c8a6f 0x2a764d881cd1271)) (q (w 0x26c254fc1e90d19 0xf3c4524aa1841e 0x15dc33885d89547 0x108c48585608bb3) (w 0x1a1439a86170cde 0x1f4425a84ac8ce3 0x275e4eb89289217 0x1552552c57b1155))) (q (q (w 0x157a553c54f13aa 0x15e428984b503a6 0x2ec39b41d389ae 0x92239bc26b07d6) (w 0x14942a74aa9840a 0x21c643888c89557 0x1ac2556c5810e79 0x1c843274aaf8212)) (q (w 0x1c86368818103b2 0x15d2558c1b303b1 0x60436e463f8c7e 0x228c42e84329567) (w 0x15e41bd48a38716 0x79c4138a08956b 0x2ade0f382d4904f 0x7da30fc3790c3d))))) (q (q (q (q (w 0x135c5094ab9833e 0x1fc0d081f69577 0x9943364abd8106 0x2afe0db8a8c8cdb) (w 0x21ba560c09507b1 0x1d2c2a1486f82ee 0x2b0e22285ea8e97 0x2532466c2c31199)) (q (w 0x11142fb494d86b2 0x111c5614ac5888e 0x2b0e0628256888f 0x22563c4f71451) (w 0x18e42674ac9821a 0x2b3621f848a9597 0x2ad2567c4130aa1 0x15d2568c4d71596))) (q (q (w 0xdb4250491b9236 0xe4a56ac41315a7 0x109256bc50f117a 0x2642212c5630992) (w 0x1542264c2e908a2 0x2b3256cc529051e 0x180a566c57906c2 0x2b6e24e849f06ca)) (q (w 0x180a56ec4b50e95 0xe7c2914adf8682 0xec229878e873f 0x2b861d9813c8a47) (w 0xdba571c36109e5 0x102e24e849f0816 0x2a02572c2051189 0xd8439d4ae78afe)))) (q (q (q (w 0x2bae0f3892495d3 0x2bb6134817d048d 0x1912577c4d709e1 0x1912578cad3120e) (w 0x59c569882308a2 0x57c22a882295e7 0x2bde228860295eb 0x128257cc28f05b9)) (q (w 0x118c23381210c8a 0x1284233864495f7 0xe7c2814afd893e 0x274110439f89fe) (w 0x2c060b3865895ff 0x15b2581c3e10931 0x114c24f849d15be 0x2c160d982a295bf))) (q (q (w 0x23b2568c4a515a1 0x140a583ca050476 0x3040044b09894a 0x2aac189898e9617) (w 0xc4c497498f8b6a 0x2c362da8aab136e 0x154247dc8fb0ad9 0x25b429884c50626)) (q (w 0x2c3e298898292db 0x84c49a4b1182ee 0x2c560f3867a9627 0x1664104865b073d) (w 0x2c3c0bc42098b8a 0x196e25a87528b8b 0x129433f863509a5 0x241622a8904961f))))))))) (q (q (q (q (q (q (q (q (w 0x157a58bc6030931 0x19144404885910a 0x220258cc4c90a5e 0x58c2054b1b9326) (w 0x2c6658c889c8817 0x1b0a58ec9f702f1 0x1b52361c6bf0a26 0x1b5258fc6cd087e)) (q (w 0x1402590c6cd0be6 0xbb41aa4b2386f2 0xb262ed82c8964b 0xda2edc02f01f9) (w 0xed429b4b27862e 0x1cd42ef87e89653 0xebc18984188fd3 0x2452595c5510a9e))) (q (q (w 0x278434f4915887e 0x213c351469f9022 0x2ec34e48119022 0x2786292861a909f) (w 0x27ea3a9c3610ea5 0x2cb611280070376 0x242313c6270555 0x7fc46240918772)) (q (w 0x2cc612d8256965f 0xab2599c05d00fd 0x16c03f4b3594e6 0x2ce602d8138966f) (w 0x2cee00180050239 0x1d6259ec0491519 0x23345624b3f8bd2 0xc0028122958b)))) (q (q (q (w 0x2d0e018807e9683 0x4d25a2c05d0269 0x116622c8b47815a 0x95a5a4c0ab01ed) (w 0xa1c4be4b4b8336 0x160c0f3866c92fb 0x2d3e028807e969b 0x154258ac5871629)) (q (w 0x163c2d145378a6e 0x314585406b80d6 0xa4429485508b1f 0x168e0a588088523) (w 0x168a585c45f0ad9 0xc45a745a38b12 0x17e60cd85f896a3 0x2d4e03e80510011))) (q (q (w 0x141c284809d0ee9 0x257c029807c96ab 0x2d2c07f405381da 0x2d2e0e2817881db) (w 0xaa221bc375086d 0x291a154c5030baa 0x1cc1a545d58302 0x24f4535407380f2)) (q (w 0x6cc41f40798192 0x5dc0fc46298c52 0x3d4346483f82ea 0x24f642c86d481eb) (w 0x1b2c36983e51369 0x260a535ca9f0d1a 0x5e2296c1770a5a 0x3ac12b4b5783e6))))) (q (q (q (q (w 0x2d6e141899c96b3 0x29320a8c1510d39 0xb7c16e81f303ea 0x1a740a286b0949b) (w 0x2d7e0ad89f696bb 0x1a325b0c3f30dd1 0x2d960bc8b6396be 0x2d9e35783f30e21)) (q (w 0x1b025b0cb610d41 0x2d943584b698892 0x51634e8145029e 0x1bfa5b2c32b152d) (w 0x1c425b5c6af07ce 0xa040a24b6996d2 0x51609f82dd04f6 0x2db60fa815b13f9))) (q (q (w 0x275a5b7c15b05c1 0x5d40cb81a312a2 0x53c34e4b718502 0x13125b9c68d029f) (w 0x2dd655585b50626 0x16d44f784bf0831 0x24c4884b779556 0x2a3c12a8b7981a2)) (q (w 0xe941194b7b8436 0x1d341ae83310e4e 0x2ab44558681096a 0xe9654588d88467) (w 0x272a4e7c7c9139d 0x117c50782ad0ffe 0x7d40b547ff822a 0x7d45b782dd05b6)))) (q (q (q (w 0x2dbe0f989569397 0xb6a5bec1a312ad 0x6cc3754b7f832e 0x1c344098ad09703) (w 0x83c3eb470d8e22 0xb9c18989648faf 0x236410789d7098a 0x2dc44ab4965850a)) (q (w 0x2dc60fa82da95a3 0x2e0e09584291675 0x141a4e8c9d11305 0x2e1629285b51206) (w 0xf641ef83070839 0x10762928a04860f 0x6223f2c7e505d5 0x12d446f4b8796fe))) (q (q (w 0x94c5bf88d89713 0x89a5c5c1ff16ff 0x141134b8d8476 0x28a40ce818911b2) (w 0x89e49485510a62 0x29964178a650a69 0x225c7c82f0ad5 0x2e0e2b682df1706)) (q (w 0x2996532885d0ad5 0x29ca1d2c1f50749 0xb6c12a8257032e 0x2e460ad899e94e7) (w 0x2e4e5ae814f0d1a 0x2e5654f89970d19 0x112415f86290911 0x2e4446c86b103fe)))))) (q (q (q (q (q (w 0x11ec26b8b951396 0xa1436386d501b2 0x2a7c3a9868c8c53 0x18a41f089290966) (w 0x28823a9c0d91726 0x272c46c84c5144a 0x24a42a886cb0ea6 0x2e4c31483e107ce)) (q (w 0x18a606c847b050a 0x281c22381df02e1 0x156c1ae863d04ee 0x22ac39a88df0a3a) (w 0x1b5425a874d155a 0x18a40a286d307e6 0x239c5bb414581b2 0xc4c12b84c5170a))) (q (q (w 0x11ec55585b5083a 0x20f45094447850a 0x19fc21d86350fa2 0x111c11383e11156) (w 0x1b1c06c82851726 0x53c5b14447828a 0x1564119414f96ba 0x514314c4f707e6)) (q (w 0x1d4e52e84470da6 0xa040bc814f0c51 0x51406c875304f6 0x1f8a0a2c4470da6) (w 0x1ac40d781df057a 0x9dc2f5824502e2 0x237c28a85170d1a 0x12d43a6889706ba)))) (q (q (q (w 0xfcc55688ab0662 0x1b4439a861d0aea 0x111c36986c7028a 0x96c5c4414594ba) (w 0x111c36983f3028a 0x95404989e2828b 0x86c54782ad0556 0xb740ad8742829f)) (q (w 0x22ac24684490d62 0x25920d7c6850f0e 0xfcc369892916fa 0x29740d741df87c2) (w 0x1b540a2814f03be 0x22a453686d0835f 0x96c14286d307e6 0x6be0a286d5035e))) (q (q (w 0x25bc34681cd1469 0x1cf421d83610ada 0xb7409f82db1156 0x26d41d2868c83bf) (w 0x76c0ef86d3096a 0x6bc16e813f05b6 0xdd451041af828a 0x68c2888975098a)) (q (w 0x1b4c49485510fa2 0xf841f383f30d96 0xb6c0a786d1035e 0x26c5c14145828a) (w 0x229415681c50392 0x53e10d8abf151a 0xa1436983f31711 0x7e20a2c14504b6))))) (q (q (q (q (w 0x20fc4ab41af839a 0x9164768a2883bf 0x62215ec4b51035 0x7c0c443a585f6) (w 0xe0c0cd8078888f 0x1e606483d904ae 0x16b417184df01a9 0x146c28e82790b9e)) (q (w 0x253432f873311be 0x9e639a863d096a 0xb8e46c8a531451 0x1cd430e895305b9) (w 0x137e36a81450d3a 0x51426f82830d39 0x514495869c89bf 0x18a60a2869c8b9f))) (q (q (w 0x263c20e8b5912c1 0x26d220ec2830b6a 0xe941ee475383d2 0x1b2c064825700f2) (w 0x1b4c14183e107ca 0x13dc20e86d30466 0x18a42e784df0ab2 0x11044c886cc80f3)) (q (w 0x101c4af88ab0876 0xa0c11383e1081a 0x18f415e86d2844f 0x3d403c8735044e) (w 0xa0c358899d0d1a 0x1e626f85cf0c52 0x9545bd8aa30f61 0xa1410d89510f6a)))) (q (q (q (w 0xe965688964844f 0x1e40a286ad044e 0x103626b88b8844f 0x1a5a20ec1b71281) (w 0x112457444df95c6 0x1b5445980f50d62 0x1a340a2869d0506 0x3d40d788fa8b9f)) (q (w 0x29ca314c68d06c2 0xa0c16e892901d6 0x29ac0648a728d2f 0x68c34b86d3096a) (w 0x22cc07a862902e6 0xa0c5ad85cf05b6 0x1e60a280790d3a 0x1b820a2c3290011))) (q (q (w 0x1ae22e7c6a107ce 0x1a62314c69b07ce 0x1d3234dca590ea6 0xce451647538a26) (w 0x20f604a8a669037 0x1d6245cc2930f89 0x15e44a648e78b0e 0x24ae2bf8a0691f7)) (q (w 0xaf24a6c4751599 0x11842b542bd8afe 0x1cc62c0873092c3 0x26d2413c587104d) (w 0x2bd401d49918b0a 0x26d6579803a933b 0x275a48ac57b1229 0x10ac15749cb850a))))))) (q (q (q (q (q (q (w 0x74e25281d28857 0x25824a5c5871295 0xc344b9452b8a56 0x160e2c1866c92c3) (w 0x2452336c5790d0d 0x3ac029447588ea 0x1a1e3eb8a9c80a7 0x264248ac1c902f1)) (q (w 0x1a3c0f48973896a 0x20fc52549918dd2 0x281e0e281ba93af 0xd7a13dc27b05b9) (w 0x13d428e851b04ee 0x9de2a0854709e2 0x18f43a688391255 0xd7e38a87090e6a))) (q (q (w 0x1b4c36888050e99 0x1c561f5869c8a8f 0x151e36985470d96 0x24aa41cc0790d9d) (w 0x18f454f8a2d89ae 0x59c36986d50e6a 0x211416d4a359072 0x134a343c687113a)) (q (w 0x1b1c0d988c709f6 0x10bc081831b0d0e 0x1b341ba84530866 0x1e436789b9078a) (w 0x183c39a865f0da6 0x1b441bd86390d0a 0x144444e86cc89f7 0x7fc28184ff06f2)))) (q (q (q (w 0x1a1e26781ad0556 0x1f5c49c84d50fa2 0xbbc52d48458da2 0xc841bc847912ea) (w 0xcb403385970c02 0x1a343e88b0f1426 0x183c365869d07d6 0x1b441bd86390d0a)) (q (w 0x59c42286c70366 0x1a043f5837b0c72 0xfac27d80b9016e 0x59434e8a350da6) (w 0x19e36580790d9e 0x23dc2b384530c35 0x24ac3a684d50a22 0x1cd431e83eb153e))) (q (q (w 0x59c0b2869d00ce 0x1b2c36980790d9e 0x7244d84067946a 0x10ba05bc939055e) (w 0x20ec24c80b9869e 0x114c08b889d105e 0x6ea27dc7d7016e 0x2a341568049029e)) (q (w 0x2a7c577414f8436 0x10ec45f45678daa 0x18061d280668b2f 0x21160d98a9f0fc5) (w 0x21120efc1df0489 0x1b5436386b1057e 0xa1430088458aea 0x20e4033816702be))))) (q (q (q (q (w 0x1b3426a8a688c03 0x18e43f583790d0e 0x14441bd868112ea 0xb6c36887d113a2) (w 0x5ec0d9863e8d0f 0x2a7c3438a290d8e 0xa140b389d70d96 0x1806300883900ce)) (q (w 0x2112343c28516f5 0x1a1c0b3815f050a 0x19c41c87c70c02 0x16d424989b68d0f) (w 0x19c14286010d0e 0x17b449540679072 0x40c43d45ed89ae 0x128447e841a8c03))) (q (q (w 0x237c4548a588d0f 0x118c570849c9073 0x21ac2a344638242 0x19c16e454780ce) (w 0x21ae30184a0908b 0x102c227845106de 0x5d40d189ca90f7 0x19c4cf8546917f)) (q (w 0x1e743d5849e8a8f 0x1c245138b888f57 0x23f65c7849c91ef 0x23f4230853513a1) (w 0xa0c16f88f71397 0x9ec03c884504b6 0x19c4cf80670a8e 0x211603388928a8f)))) (q (q (q (w 0x224e54681c5149d 0x12f425d835b0e89 0x9dc336851d0a36 0x1bac50d868f10ee) (w 0x18f437086a10dd2 0x19b213bc7350cbe 0xfac25086af06ae 0x2aea25dcb8907c2)) (q (w 0x12ec38884d70b86 0x1cd431e81b30c7e 0x1bf225dc67f0c6a 0x18f425d86ff145a) (w 0x6fc0f982770e6a 0x224c47b81db149e 0xb7c16e825b0506 0x9de03c854700ce))) (q (q (w 0xd7a25dc1090f99 0x1c240bc8a1d03e6 0xf8439c86d286bf 0x2744288825b0f2e) (w 0x9ec42282df06be 0x9dc16e828300f2 0x1ca4399406780ce 0x86400442779256)) (q (w 0x237c41c8a5e86bf 0x3d607a86ce8a8f 0x170e2508a2b0201 0x165e32185971099) (w 0x1b52347c9130ee5 0x1b860ed86d30bda 0x1c2c28987230e95 0x16ba394c7070dfb)))))) (q (q (q (q (q (w 0xd6c47184ad0026 0x12941fa83ef09ea 0x1c3c3578a590d32 0x18bc39a863d0bda) (w 0x1a5454040138d02 0x151c32f801303d2 0xeec39481670e6a 0xb6c369825b00f2)) (q (w 0x1b8416f86e100ce 0x1c1c37e87088027 0x1b4c25a856683d3 0x86c3eb8a4086b7) (w 0x242a009c0130acf 0x1b8416d45af82f6 0x4e00982830bdb 0x1a56514819705c5))) (q (q (w 0x1a6626c817f0e89 0x57c2cb82bf0d85 0xfcc1ab81e90942 0x135c35586e709de) (w 0xf84337863d0a26 0x1cd432f85430a8e 0x7a4402870e83d3 0x197c14184b50a86)) (q (w 0x17b412d80130e6a 0x24aa0f4c0130e1a 0x1b5426b85ed93a6 0x1a4a361c7350c7a) (w 0x135c385469380e2 0xf841ab84a10dc3 0x12d45c4892b09ea 0x96c03c87350c7a)))) (q (q (q (w 0x1b9e36182d903b6 0x112e28d844b0ab9 0x1af237ec0130d8d 0xd8434446bd9316) (w 0x1a260ad869307e6 0x1a2438289e50d79 0xafc038868a8d13 0x1a242cb816702be)) (q (w 0xb7c1f0864309ae 0x13c42a185111506 0x2e243ed865f0cde 0x135c37e8ab50e6a) (w 0xa0c12d81e900ce 0x1b5425a86e70d86 0x157c5448a7680e3 0x165e36082bf13ca))) (q (q (w 0x56c38489d309bd 0x1f6c26b82dd02be 0x89c38444df956a 0x18fa113c28302be) (w 0x13c44098abb094e 0x137c11382df03b6 0x1f6c31c866f0b2e 0x1ba40338ab50e6a)) (q (w 0x7a4038871109ae 0x20fc34a40138026 0x7a648f819080e3 0x12ea113c38b085d) (w 0x1b1c35886cd0886 0x93c5498a64894f 0xb6c27089150556 0x26c449c8a9d02e6))))) (q (q (q (q (w 0x1c0a05bc7d7016e 0x2dc03344bb9256 0x2de009814f0026 0xb6403881670d9d) (w 0x272c367407180f2 0x1e4009807104f6 0x145c34c4071816e 0xfbc1fa8a13095a)) (q (w 0x1c8c5c484a50a86 0x1c1c38486a9037e 0x19fc31a86e502f2 0x137e340862f0e4e) (w 0xf5428bc3510931 0x20bc29a83ab08c2 0x124c4cd879c8b2f 0x1a262cb889d0ad6))) (q (q (w 0x96c141828109be 0x1e400982db1496 0xb7c03880b700ce 0x1e742b6407180e2) (w 0x24ac1ea84d505ea 0x1b4c3a687db07c2 0x274428886cf06f6 0x1e403382db03b6)) (q (w 0x243c46c40b78026 0xa0c28280b68507 0x4c03882db13a2 0x93c42a879c816f) (w 0x1b4a141c5090ad6 0x137e288825b15ba 0xd4c27080590695 0x2144090879d0012)))) (q (q (q (w 0x5e442a886907be 0x166127821d0a0a 0x2dc36784df0505 0x4c038806700f2) (w 0x1ac40a0868c8027 0x1c65ab80678d3a 0x1a3205bc5af04ad 0xd2e36986cf12e6)) (q (w 0x14442b684d504ed 0x16be55786cc89bf 0x15b2345c46911f9 0x11a424f82df0bde) (w 0x1aac25a874e8bdf 0x1cd41f98b670cbe 0xec418346938a8e 0x147c10e80cb0a16))) (q (q (w 0x32c3db4307871e 0x1a5613a89088a17 0x5b20a8c1510d91 0x1a66042808100a2) (w 0x1bca0cdc19b0311 0x1aaa35ec6f70ea6 0x1af413a86af0ea6 0x289c00985470d57)) (q (w 0x25ec520454788f6 0x18c444746bd8436 0x151c5bc86c18436 0x2ab41b086908d87) (w 0x1a6c38b8991124a 0x1b8c57586ee8d23 0x10d234dc2330be6 0x13dc34d8329116a)))))))) (q (q (q (q (q (q (q (w 0x1b0c23d8a270026 0xe41aa46e78a8e 0x44c0b68aad06ae 0x11ec51386910d36) (w 0x1b9c025804309ee 0xe600985470d86 0x24348c21d130d 0x4c27b869b0072)) (q (w 0x11ec51385470d86 0x1a4a01cc01302a2 0x32c43245478d56 0x135c0c846ab8432) (w 0x14fc29e83ed16ce 0x1a4c2a3863d0cde 0x2c820c8c0130e6a 0x288c00486bd0232))) (q (q (w 0x11ec0c88151060e 0x2229ec0390026 0xc1c219842f0096 0x22ac34d843b0716) (w 0x64427b847b0026 0x4c0a8853d0072 0x24944f381ea8073 0x23ec4a585f70902)) (q (w 0x1cd43ed85df0cde 0x12d43518ab50576 0xfb41f88b6116ce 0x4c29e803907e6) (w 0x1f642e389768073 0x7ae26d87448323 0x1b520c8c0c10321 0x2192183c6d10ea6)))) (q (q (q (w 0x144c06483d9129e 0x136e37b86f30dda 0x14fc1398a4509e1 0x1d84473823106b2) (w 0x136c0f3853d962a 0xfc41f683e507c2 0x201c39a863d0bbe 0x23342fb45478cfe)) (q (w 0x296425e84dd0bb2 0x79c27a84f314be 0xf941f084da89bb 0x120424284dc89b7) (w 0x18f41f883ed0a8e 0x19fc40384db0e6a 0xc1e18380390026 0x2435e811915ad))) (q (q (w 0x86c36081910192 0x14f20c8c039060e 0xfb439a863d0bbe 0x1da226dc1e707e2) (w 0x2ad413c87db09ae 0xd744ed42798dee 0x12d43a6892b09ea 0x9cc36a87350c7a)) (q (w 0x36413c81e71712 0x9e601c82430026 0x162a26ec1131331 0x108c2df81830216) (w 0x1d1c30b88fb0e4a 0xf421f86850fb6 0x2437784b5156a 0x196a085c6f70dbe))))) (q (q (q (q (w 0x136c0c1c1e7090a 0x147c1f883ed0216 0xe2c1ee82ed06ea 0xf9436580c907b2) (w 0x644183827907c2 0x25da01cc0130072 0xca43b6410b8c62 0x9e614385da8323)) (q (w 0xc1e15781b71669 0x28221f6c0130d91 0x18f4288843b106a 0x147e39a874d1156) (w 0xbaa29ec3ed0072 0x14f22a3c2f50f46 0x162e00981511446 0xabc15681b71541))) (q (q (w 0xab22dfc0391222 0x16fe2df85c786be 0xa1c076827902dd 0x5be06486ca81db) (w 0x13540c48b31104d 0x17741d6856f01da 0x21941ec8397123a 0x4640b786c10d96)) (q (w 0x11ec00980070222 0x2435586ca81db 0xf841f285bf01da 0x162c1f680390a7a) (w 0x52c3c985be81db 0x642076c3ed01da 0x16dc16a416f800e 0x242413a869c8323)))) (q (q (q (w 0xdd421d862084f3 0x1692143c439086a 0x9bc522453d89ee 0x136c28f456f84e6) (w 0xc44978b3889b7 0x1b2228fc07f157a 0x136e01c801309b6 0xd9c4978b4705d5)) (q (w 0x1ac4028851f06d6 0x1b240a58151147a 0x4c26d813f08f6 0x24bc09b451f8072) (w 0x55407b458b8062 0x29c2c545b7814e 0x28f435880c10b6e 0x237c12d800902a2))) (q (q (w 0x121425a813f08f6 0x79c26d814b0cb6 0xe4009851f07da 0x22dc0cd80808073) (w 0xb340d9891a8337 0x40c0c186c71712 0x3b401c86c909b6 0x52c35840398026)) (q (w 0x117c21940ed8d92 0x60e56480ec8297 0x42a01cc0390da5 0xde4584410b8432) (w 0x87431d850e87db 0x136e2f986ea890b 0x29520b7c16f0b8d 0x4440c1451f8132)))))) (q (q (q (q (q (w 0x2c6436a418381da 0x79409f81b30ef2 0x1154411815d0d1a 0x162e4ce86c90076) (w 0x26dc36a81b30ef1 0x267436481e50b16 0x208c0ae868d027e 0x1b1c521803b08aa)) (q (w 0x484430458b8206 0x143c12c88bd085a 0x4841aa45bf8076 0x16fc45e842d003a) (w 0x162c01d821b114a 0x1ebc44280a88b7f 0x135c16a85e10bca 0x171e0f38573058e))) (q (q (w 0x176e01d85231635 0x171e35887d10b8d 0x1b222f0c8490075 0x178409f85c7074a) (w 0x132432285db0daa 0xec2c581150b7e 0x18dc46e8a02874b 0xbe446a803b05d6)) (q (w 0x2a141ee84290702 0xe9406683ff07b2 0x162e3c783a58076 0x223c1cb83ab11a5) (w 0xf7400f82f91682 0x162c06683ff07b2 0xe9601d8005074a 0x9642e881ff1609)))) (q (q (q (w 0x64416a817b0bbe 0x19120c8c1b30ae6 0x29ec21a458b8646 0xcbc09345bf8076) (w 0x13441058321045a 0x1f7c2e085ff160a 0x165400085ab0b3e 0x41408386790cde)) (q (w 0x1f340d984d7109a 0x4fc35886c7057e 0x115436a86450bc2 0x16fc21d845308a2) (w 0x2c27b889b0242 0x77a000c41f0076 0x1262082c285136a 0x1154083c435069e))) (q (q (w 0x4fc08286c90b8e 0x19142ed85e10daa 0xe9412180010992 0x135c3a840018076) (w 0x7c2093c5731576 0x1b1c24c868d06ae 0x1b242e3845502ba 0x178409f86d5020a)) (q (w 0xea082c03b0c8a 0x25943644107820e 0x18b417585c7097e 0x1b54083844f08aa) (w 0x19142f085db027e 0xec00089110992 0x114421a4001874a 0xe0417c82eb12fe))))) (q (q (q (q (w 0x3341ff83d907ba 0x1e3c1d2803b0002 0x3341ff89dc8003 0x601d800103bf) (w 0x4fc0ac85e30d39 0x27bc090420b8076 0x8b601d85e1093e 0xec22a81e70416)) (q (w 0x178c062869c8487 0x7da0c8c1e70322 0x22ec042807f0396 0x50c346869d004e) (w 0x4840c8813f028e 0x290c35882b91136 0x1b2400086d30076 0x1b4c12186cb0d8e))) (q (q (w 0x90e36486cb0002 0x1a72197c1270da9 0x1b5409f814315be 0x1b4c01d81d30322) (w 0x64615c86d10002 0xf8426a82750edd 0x2b7c3cb8a690d3a 0x49c35886d50416)) (q (w 0x12940f384b50322 0x4369803b0ae6 0x1b2c36382430da2 0x96c3f141278d92) (w 0xd6c15f87730c92 0x6cc36985730daa 0x137c2b54191953e 0xfac0c885230417)))) (q (q (q (w 0x5940b3869d153e 0x90e01d80010da6 0x19944798427152d 0x90c2f0822d08a6) (w 0x290c358889b0242 0x1b1c01d81270002 0x11540af822c8487 0x90c365435b8076)) (q (w 0xe52121c12706b6 0x41c1adc433074e 0xafc0e941078a46 0x290c35881070daa) (w 0x41e36886c7000a 0x2c043458a9f065d 0x41c22a815f04f6 0x1b1c36884b5094a))) (q (q (w 0x49c01d80010da6 0x57c2f741078486 0x11540af849e824f 0x90e27d803a83a7) (w 0xcbe1de83bf0c99 0x135c05486670a82 0x1f4412186d5100a 0x1b4c25a85730da2)) (q (w 0x40a78566874b 0x96c5c5414f820e 0x199c328854311b6 0x135c25a84a50152) (w 0xe9436a8a610df6 0x1b4c2b9814f0486 0x106a0a7c1070002 0x8b454b849901e6))))))) (q (q (q (q (q (q (w 0x22f4214842d0242 0x2a3c10d88a51222 0x3ce08380010076 0x18f412d871f016d) (w 0x12641ab85f1124e 0x1a7406281630c06 0xec2b9813f0bc6 0x82a05bc4b50d92)) (q (w 0x148c05b85e107c2 0xec26480010da6 0x2de0a786c903ce 0x201426b832f04ed) (w 0x1b443e880b70daa 0x436981e7096a 0x3cc365814f0d92 0x3ce5368a8e816f))) (q (q (w 0xbaa083c805065d 0x1464090814f90fa 0x2dc066885505f6 0x219c01d40b78076) (w 0x1b5454f87708417 0x2c44df42438ae6 0xba401d815f04f6 0x9ee05b878e84ef)) (q (w 0x23241ee8383127d 0x19521d2c03b10ce 0xa0c12181670f86 0x96412b85dd04b6) (w 0x2dc00086d30006 0xf741f0836510d2 0x9ec06683a505f6 0x129c36a42838076)))) (q (q (q (w 0xcec4d4856d077b 0x14141886104ee 0x277c1b28869016e 0xe94172803b05f6) (w 0xa7a13bc27b019a 0x96412b8213104a 0xec17d89df0002 0x9e2141c27b019a)) (q (w 0xa0c43087c3027e 0x1b4c00182770d92 0xe941b280b70002 0xf741f0803b13be) (w 0x9de13d80cd05f6 0x127c59d815f053d 0x24d4156879d030a 0x2a3c10d80f3111e))) (q (q (w 0x277c42a800104ee 0x14434839705f6 0x2dc28c803b0242 0x21a2000c27b019a) (w 0x2de0028519072e 0x104433280eb0459 0x1dec247422d8076 0x1b1c35881b30572)) (q (w 0x58c36487170d1a 0xec2b9815902ca 0x9dc11685e084ef 0x3444a8825303fe) (w 0x1e5c3b342778002 0xa2c12780ef01d2 0x12642298a4081df 0x22f4090822d0aaa))))) (q (q (q (q (w 0x9440ba819d0076 0x34407782770312 0x3be000803b090a 0x12620c4c32906a9) (w 0xe1c090835510da 0x676194803b0f92 0xafc4f288190545 0x1b1c35884d70366)) (q (w 0x10ec22984550daa 0x21940ff8009033a 0xec2b986c1090a 0xbaa077c0ef0002) (w 0x114422788f31442 0x93c0a2842f08a6 0x143c34880010076 0x11443e4422d8716))) (q (q (w 0xec11688510012 0x3bc1c586910002 0xb64140884681df 0x8b6023804d16fe) (w 0xa7c55c81a50101 0x5a40cd825310de 0x15941aa8047045a 0x2c4c3cb849908d2)) (q (w 0x24064803b0f72 0x4077878f0196 0x28644e488ea8337 0x2342116c15f1252) (w 0x7ec0e88179097e 0x26a4271847102ba 0xd544bf804d008e 0x23544bc84a1045a)))) (q (q (q (w 0xf4c090819b11ae 0x142428788bd1206 0x1e3c06580090076 0xd520cdc00101de) (w 0x12641e88867064a 0x8b6290803b0242 0xfbc13bc33306c5 0x1b44848827124e)) (q (w 0x1b240b4827503ce 0xf5409f85050f9e 0x219c17f82f50f2e 0x11a4232869d0f3a) (w 0x2e1436984b5045a 0x11ec2b9819b049e 0x406580090192 0x5a601d80ef0f1e))) (q (q (w 0xffc1fb890311e5 0xec1c18880845b 0xf5428b803a84f3 0x1e3c01d822d04f2) (w 0x249a13cc16901de 0x129a13dc4b504ea 0x209a141c03b02be 0x1b2413a82a389ae)) (q (w 0x1b4c1d2c28305ff 0x86c12785050aa2 0x1a74250819b027e 0x5a411686d50192) (w 0xec13c88990242 0xef20cdc0ef0f1e 0x22941ea82f513d6 0x8b444c81210336)))))) (q (q (q (q (q (w 0x3bc3c781690076 0x15cc13d416984f2 0x8b629388d28337 0x9e610e838f0a1d) (w 0xe0c17583251381 0x9e4004803b10aa 0x4077878f02d2 0xec3ce849884f3)) (q (w 0x436083bc84f7 0x215413c827b13d6 0x3bc3c781690076 0x242414086c884f3) (w 0x14e412b825b00b2 0x1c940bd83f70426 0xf84399865f0e3e 0x1b4c1ef82ed0a22))) (q (q (w 0x4fc01d83d907fe 0xfdc29c879d093e 0x141c1ec821307fe 0xec42a82790a1e) (w 0x166077878f02d2 0xd94090838310a1 0x1e3c0b480590427 0x1ac202cc03b01de)) (q (w 0x1b42077c6c70322 0x1f8437d41698fc2 0x114c0b486d48323 0x25c21c84330636) (w 0x191406886d30126 0xec26483e10c06 0x27fc07742798f1e 0x1a7422a816702de)))) (q (q (q (w 0x25c21984530182 0x1e3c2f080090126 0xec000805904f2 0x1a7436982ff0da6) (w 0x10cc22986d50182 0xec0048093012e 0x9e43c785e1027e 0x412077c00100b2)) (q (w 0x16426480ef02de 0x24c04b843308a6 0x1e3c01d80010012 0x5a425a81068127) (w 0x1b4c36586d10fa2 0x114c18d86d5020a 0x42c04c84330872 0x132400088650c76))) (q (q (w 0x2663c7803b00b2 0x197c1e0864b0bf9 0x201419787330e82 0x1b4c25a86d10fa2) (w 0x24049809881df 0x20ec2b540938002 0x1c3c785230f92 0x1c08c876c8133)) (q (w 0x1b2c08280ee820f 0x41c01d84c90132 0x24c02c878f0652 0x2662cb856a8127) (w 0x262082c0010011 0x1e7402c8b0113ae 0xec04980cb10aa 0x9d409f88268133))))) (q (q (q (q (w 0x15b434e87ab09aa 0x8441ec840107ee 0x1e7400088650c76 0x1b4c01d80cb10aa) (w 0x21544e3885082df 0x2640b786c88423 0xd9446a809300b2 0x32c42a879d0422)) (q (w 0x24c000803b0012 0xe041e788808133 0x233a0b7c03b085e 0x17f42a082ed06ea) (w 0x1c7c325872711c6 0x12942b9866f0cea 0x21fc2174279896a 0xcbe191821085ff))) (q (q (w 0xcbc4f984510415 0xec08280cb0a16 0x42c1d241058126 0x100434e813f0002) (w 0x8441b2849f0932 0x24c36a803b0196 0x119c08583bc865f 0x401d8211065e)) (q (w 0x2404c80930196 0x18da082c1050002 0xba408286d307fe 0x2406588550422) (w 0x164000803b0132 0x4642d240998126 0x164000816f086a 0x26419480070126)))) (q (q (q (w 0x130c01a83188197 0xec09087e4820b 0x9e449d416f8126 0x264194816e8423) (w 0xec065844f08a2 0x5be1ba85fc8197 0x2392108c5130421 0x275c5c742798ae6)) (q (w 0x4fc34a86c91602 0xfdc34e8121093e 0x24c02c83e10802 0x1a22197c6d30076) (w 0xe9601d805913ae 0x1a74064891710a1 0xe9436487170336 0xd5c1b683650242))) (w 0xcbc3cb8499027e 0x66e369803b0126 0x197c3fd1335 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12282028127),(9,1116998822741934174),(17,25390246351217788077613065),(18,1044936275129999447),(25,954875282531164297),(28,9150409292967616192606),(29,1835103),(41,75263638950656313262219403),(44,16308953183),(49,76472675432724834878128272),(51,85772108693537),(52,13577943119330940682288),(53,9896678473734),(56,58337312421501896609693729),(57,71334740848004539675189385),(60,869295341987176542),(70,5050894460773731803735194545209366),(72,134702188167317),(73,14362796127),(76,12282052703),(79,64383048328715367900954771),(81,181972664418344),(84,1914089222240485471),(91,1089990971020722311),(92,120960977617105),(101,14698340447),(105,117659959230615),(106,202317388062793),(118,105563586043937),(119,1135043461780332631),(121,9298276039460415529095),(122,123155772473377),(130,5030572434674144652301118462886022),(131,8929210537655118815371),(133,842273745699758214),(143,119859250954395),(144,15101231313),(147,139103321989277),(150,121508115734677),(162,120410147537030),(164,13356577739623692501066),(165,1139531116342124698),(167,986404880586965190),(168,105563317608481),(180,1089939837421289546),(183,203423812059251),(184,222104838832168),(193,7084391982655930638369),(195,1121517817747382472),(196,120410483507339),(200,73147907856165092538892362),(205,1139547059932029023),(206,73450361095387130033651807),(211,136905573990569),(215,130304007536784),(231,1067464173972308107),(233,1013430326641827997),(239,1121520016703283335),(244,517290344743221004575411198405677370736680),(245,4021768552223655493672),(247,930969599633468175430514532391),(248,4612046342135665131537),(253,12886352016),(254,995415928333795526),(256,17833685210871661313736710),(260,503638508511097500389920046915833322332170),(261,119311441690719),(264,7932662968176700285020),(265,1094498418939273366),(275,1094495670428688586),(278,9187573047126296010952),(279,986403230916870298),(281,316950131222090933406446321696),(289,9297807598022784909368),(290,76171514204243722117767348),(315,4021822599817834594320),(316,37783211994028203062296624),(317,1139529466940817503),(321,8043649713130833944671),(323,36391713812676230963383885471431262230),(326,106115020095641),(328,1121529912375025817),(333,1116998273120780461),(337,563016478237327392),(340,34760233245086644238106650),(345,1094477526070542490),(350,202318260477969),(356,37478951172067865624117276),(369,8929061902373466046632),(383,8117553799512282775761),(384,990912328102027403),(386,1094490170655686802),(387,842273746907775115),(394,133605361377458),(407,1089994819513278665),(420,136904298733721),(421,74961665606022060004737056),(422,8966104026351219949714),(429,73148129640485127040745618),(431,842273747645841542),(433,3542153209056254820368),(439,123709286916241),(441,123159598211216),(443,27506272503542194532073478),(445,28455207006),(463,921139219441970303187357696050),(465,63140926257734053179022696360545189960),(491,7933045819780329840787),(493,972895730300797011),(502,1666395090153300018),(508,121510599147718),(517,123709823328401),(518,576529479565557852),(526,102815948316811),(530,63145347830456799898220095703066435610),(533,995407130629849244),(539,990912328102002771),(547,13356040359),(549,114852675792889122365546525),(556,66196547657538609962229900),(561,1013424825862168716),(570,563013731606028348),(571,1103514961828012178),(572,12618090910408166268998),(574,13651113095330338922551),(595,119859250954365),(605,13577920650811833794608),(612,1089994819580379341),(621,76169189261416255499747360),(622,986399382491603083),(652,118211795402887),(655,16308723859),(656,139104530129109),(661,139104530211029),(662,16980533429),(667,623997043402050974995499638963),(670,6863013036624933077107),(675,9335038907827155951770),(695,299614435835041842712264810553),(696,1139544861982654621),(698,28992077918),(705,4464535439940503601184),(709,1121520016971997387),(710,1697955469567909910),(711,100615582834826),(712,213308745809960),(713,34456525915544702910005266),(716,224853617901608),(717,4464539938042102882326),(718,136905573990600),(719,3547451),(720,123157785346091),(721,3579091724402713559069),(723,3514649),(724,3547417),(726,220455571390504),(727,119857236893723),(728,179773641162792),(729,13873068559290258423896),(730,1139547611231617208),(731,55616380669045303061651592),(733,3481903),(734,3547439),(735,9187469461035861360735),(737,4564077006535383658608659358941318),(738,139104932429992),(739,616567287545902132075082293280),(742,3547447),(743,7896044216647773003834),(744,3383611),(745,3416379),(746,196820299743287),(747,9335151502766045298844),(748,4612231017210527318076),(756,3547457),(757,222656742391880),(758,1657430778093445228),(762,63145348290971402350547985950191345693),(763,224306009833544),(764,1368201),(765,8265136760399987286172),(766,203417436708946),(768,102815746121755),(769,123709622419609),(770,3187027),(771,2892119),(772,1544798451580813394),(773,3449175),(775,3514711),(777,4722789871818260496410),(779,3514715),(781,1099011914372661460),(783,111829918476942290041921591),(785,75263602093181566812913712),(786,1589841044185940016),(787,12550815916),(788,7895909108658951888924),(789,1878064824006098994),(791,3449191),(793,3023211),(794,3416427),(795,9298280542512233480392),(796,3481963),(799,576512432571498534),(801,68726456827984),(802,136904298930380),(803,134156727574711),(805,3383667),(807,11437499272096421175334),(810,118211460284551),(812,123709823385745),(813,576527279065792560),(814,8043622687135694553234),(817,13023977843319485694008),(821,116011027546259),(822,68725785624624),(824,4929066279031579845472555744329754),(825,38690238350587407785787421),(827,128107534688406),(829,4722789856972772868128),(830,12416630951),(831,27918336094),(832,28186771550),(833,12765709902292852490266),(834,28723642462),(835,74961702814824861019668632),(839,7121163857119863832632),(842,544983937785790489),(843,75264192429558412059443353),(844,554660008826812765283393036424),(847,1116992773347090489),(864,1094477526070378630),(876,9150593984536427307062),(880,138553498378336),(898,1135030266030686301),(905,1670905837747241040),(906,83571004612695),(907,12886081585),(908,14832836817),(909,118761685925959),(910,168776242905094),(911,3383655),(912,8928489874843454799914),(913,136354475090016),(914,196820702117926),(915,3449209),(917,1139531116342476954),(918,119311441690777),(919,3383599),(920,299616551934922587820161171488),(921,206716307144792),(922,27717009502),(923,38690090808156164995727385),(924,4722911482202540408888),(925,4722803383716721328160),(926,4722803383716452892704),(927,38690090808156715758321702),(929,9664471121),(931,3481959),(932,576523980530827302),(934,66528238878808),(938,14228791441),(939,166029947174954),(940,1441222253865271328),(941,4722789852024635015190),(942,968386083359498375),(943,11806479192865621934097),(945,1094477525801844870),(946,11437526296992653131814),(947,1135043461848178866),(949,109962371203209),(951,38690090826179911568785456),(953,563016479780831280),(954,837771247731761298),(955,139104596893867),(958,1121529362753708233),(959,1121523864993988761),(960,1139547611231568050),(961,106115288629401),(962,55314591967526261657600136),(963,3514721),(964,309514329630138468605683433504),(965,3449143),(966,3121473),(967,14631485535),(968,120407060603014),(970,123709890978001),(971,139103322177696),(972,123709823754400),(973,139103321718937),(974,139103322218696),(975,1139531664957218976),(976,120960977576090),(977,139102919434394),(978,100063276130355),(979,3383607),(980,15906472113),(982,139103053766856),(983,3416445),(984,9187573042176412975271),(985,62478746394127924395127306217507848288),(986,869297544769192109),(988,139104933011634),(989,2842967),(990,16912490617),(991,1139547611231748312),(992,16644833409),(994,123708011643033),(995,123708011634841),(997,1134992872366907451),(1000,1982563),(1001,9664208945),(1002,118211795427475),(1004,842274297670213779),(1005,3481969),(1006,9298172442926029996188),(1011,1116994424628682904),(1012,4722789856972504301585),(1013,3449203),(1014,67707926414585169974591632),(1015,6494024117452704669832),(1016,968365189417205895),(1017,1089992620221554834),(1018,12550750259),(1019,65289669010057027776749704),(1020,8929066406522781909138),(1021,316950433453554850310979813432),(1022,7121280982050149761170),(1023,9335142492817742848157),(1024,234210822807764998),(1025,1013431426690056349),(1026,138555109056627),(1027,3416435),(1028,38689094508320405579890717),(1029,199025228611682),(1030,1860017436120891414),(1031,9298167940976341516444),(1032,1116998270905163831),(1034,199019994038346),(1035,139102986543277),(1037,14832722075),(1038,1139547610023665824),(1039,1693419986720849976),(1040,1121520017039106208),(1041,136903962919007),(1043,544994932902264864),(1044,16980344949),(1045,105561236906039),(1046,1139531116342493384),(1047,1117027414004408500),(1048,139102986346675),(1049,13208990287238169116742),(1051,16980476021),(1053,1103514963975757970),(1054,12550594707),(1055,12148154512),(1056,128107467563142),(1057,9335169527057608974507),(1060,123709756735648),(1061,1139547609688015048),(1062,208915598639164),(1063,83568722632727),(1065,118761685852310),(1066,123709488177302),(1067,1094495120404332698),(1068,202318528774192),(1069,7084252354570109820987),(1070,995413729243398294),(1071,14094319730),(1072,114362766647431),(1073,972895731106144403),(1074,100617260548230),(1075,123709622509772),(1076,118211594076295),(1077,1013424279059169433),(1078,119311374540934),(1079,1116998273120706712),(1080,8154433776310325674119),(1081,9298280542513307254996),(1082,123709890977992),(1083,113643749955257344492765209),(1084,8154447287659701862601),(1085,1013430323420274833),(1088,123709823844564),(1089,3023159),(1091,1020137855972980806358955425840),(1092,118761685926097),(1093,1013428677844287648),(1094,9150454355355659141272),(1095,1094477526070509718),(1096,9150598488137598763160),(1098,123709823721632),(1099,12986944728738331623441),(1100,16309264597),(1102,139104597319899),(1103,118211594494102),(1104,995408229403074696),(1105,1094495120403939478),(1106,133604757168311),(1107,1013430876196315281),(1108,4612231017210527285304),(1109,4722803383716721393696),(1110,1121520016703504534),(1111,11806479192865420607517),(1112,1950089428668399638),(1113,106115221397657),(1115,11879637126),(1116,123708011520153),(1118,16309199026),(1119,76171514204247570341306537),(1120,139103321989273),(1121,1013428677374058641),(1122,4722789854223926706202),(1123,4722789853673566847002),(1124,118761685926023),(1125,436899747295928345),(1129,1121530462735098056),(1130,1121520017039089872),(1132,101167352135848),(1133,203417436708914),(1135,4722911475605470642232),(1136,136903694811253),(1137,196820702347334),(1139,175926222979104),(1140,136902150955161),(1142,9298280542510085734567),(1143,1121496924475826311),(1144,139104933011692),(1145,1135043461848400082),(1146,986403780672577675),(1148,12953321529),(1149,1657393389329195085),(1151,101167352135815),(1152,1121530462130938039),(1153,119861331779735),(1154,1013430326641533073),(1155,123708816728209),(1158,123157516910631),(1160,133603213631642),(1161,12953321521),(1162,130304208887976),(1163,139102986608851),(1164,1657393389597687888),(1165,4722789854223926640666),(1166,133055739748507),(1168,120960976576587),(1169,940909693458729988909940834361),(1170,4612109392530448449568),(1172,1121523865061171383),(1173,202318260568112),(1174,16979435613),(1175,139103053611165),(1176,1711438235534524508),(1177,8929206035155875692742),(1179,7674768884197953249416),(1180,1139547061408858292),(1181,1711436585998639196),(1182,202327051599920),(1184,102815746990219),(1185,15200693613226860347424),(1186,63475173277808086433841299),(1187,8929215044004330766538),(1188,14161502355),(1189,940931148534689183821977886780),(1190,12987070831177366765585),(1193,106392593294463480296644702),(1194,121510733349021),(1195,136902151168176),(1196,9187577545774496686231),(1197,995415378779332754),(1198,136903762043084),(1199,136903761952921),(1200,1135044011537080521),(1201,65289410570967669760229511),(1202,76171514204247570609791144),(1203,1121523865061171353),(1204,96718788498638895130804256),(1205,139104596877450),(1206,9335173998771600531624),(1207,139104932823221),(1208,1089973926376145066),(1210,4722888963654916227154),(1214,65288746528717261354746001),(1216,102816753819818),(1217,16980541612),(1218,936828446482432033),(1220,1396214294534086694),(1222,6494033124652764766344),(1223,1139547611231355057),(1225,139104932790485),(1226,1089992070801309901),(1227,32644576221332034076016657),(1229,1089990971088363721),(1231,136902151168160),(1232,121510599155912),(1233,106113610752145),(1234,136905506857170),(1235,1117015867454570701),(1236,121510196502728),(1237,139104530170069),(1238,1666430276136091730),(1239,1089990971155439762),(1240,1139547061408399532),(1241,316949223642192429954210660384),(1243,139104933011676),(1244,12618090910408166268950),(1245,9150454355355390812312),(1246,1094493471136882835),(1249,8117553800062038573258),(1250,1121523865128444088),(1252,1135028616763613340),(1254,136904298930385),(1255,8117553796211801292946),(1256,16980541617),(1258,1135041812513890484),(1259,106115154485392),(1260,963855542610223238),(1261,4612231018311045414952),(1262,118761685434503),(1264,9335174031209542631636),(1265,94018647244934),(1266,114852675792881974466011165),(1268,123709890822301),(1270,120409073991837),(1271,16309231829),(1272,981904030141407378),(1273,120960977551507),(1274,106114214731921),(1275,106114483224721),(1276,139102986313901),(1277,12550750355),(1278,1121502421899878560),(1280,7969961829223346929810),(1281,139104060317896),(1282,136905573728423),(1283,11879669898),(1284,202318260568129),(1285,65289410570967669760229521),(1286,136902151110825),(1287,990912328639144093),(1288,9187460452737296728210),(1289,199018853187643),(1290,123705863905344),(1291,981896331680506002),(1292,1121502422369714342),(1295,1117015863091470423),(1297,83571004678233),(1298,134704335896755),(1299,1117015867252736089),(1300,8929061902373466046630),(1303,8560298174177856389209),(1304,896308694488260742),(1305,123154966519841),(1307,1013430877001801888),(1308,1013428127618662560),(1309,1013431426891849943),(1310,123158188392481),(1311,106115020071065),(1312,1135043461848137906),(1313,102265051635847),(1315,196820299743270),(1316,4021768550023289995304),(1318,106115154313361),(1320,9187577550725185020087),(1323,106113677393936),(1324,138555109113961),(1327,136355683123305),(1329,133604757094517),(1331,102816283811987),(1332,139104060448987),(1335,106113677795356),(1336,123708011643025),(1337,7121285486749557293206),(1338,1135041812513841332),(1340,1121520017039032524),(1342,1666464910819614770),(1343,76171514217785309808754888),(1344,1693423836756607032),(1345,134156727836887),(1347,990912328102273181),(1349,7121285486199533084817),(1350,133603213631658),(1351,1094477526137757831),(1352,6899911046515666509959),(1354,136903225057464),(1355,114362766925959),(1356,9187491977930661314694),(1357,118209782145048),(1359,1179697),(1362,4612122919274464084000),(1363,9298280542513306992820),(1364,11437499272096421175318),(1367,85768014356507),(1368,166030215610406),(1369,136351656640551),(1371,1441222253865304096),(1372,105565532856492),(1374,7674710320360367202444),(1376,972895731106341011),(1377,828762947891437703),(1378,37782510950181813489213480),(1379,6863017558368784269427),(1381,233653469462570),(1383,1121530462734844057),(1385,123709554950289),(1386,1121520013012050065),(1387,1094494570581213330),(1388,1121529912375124149),(1389,123709823385753),(1394,38689869402176441069002778),(1395,206716307144760),(1397,563001634830376992),(1398,1396182408629731369),(1399,1657395040005980208),(1400,1121520013012082833),(1403,1013431426891849881),(1404,136902151151776),(1405,1121520017105748125),(1406,1121520016233332893),(1407,950361788171845811),(1408,123709823656081),(1409,123709823778905),(1410,172627352576050),(1411,9298280542510085726375),(1412,203417369329714),(1413,139104060399773),(1414,1139547611231355037),(1415,576523980530860074),(1416,16980582581),(1418,51681409073184),(1419,1013430876397731993),(1421,1139547610023690456),(1422,869293695404605585),(1423,138553095626845),(1425,13651113095329869389874),(1426,13960298567),(1427,1049431081818857606),(1428,9298262516566905512115),(1429,75264635291046463315312792),(1430,8929066404873380454572),(1431,6604510890821396422682),(1433,7674768860558251925640),(1435,7674624745370176069768),(1437,119857237680263),(1438,1094477526070419595),(1439,1950129011758137376),(1440,119859250946183),(1441,7674750846159474008204),(1442,66498483964537087903039633),(1444,55617266144289887205113992),(1445,98967926169768),(1446,544987236320862240),(1447,7674566196924947456136),(1448,62871558931740610635374731),(1449,53198639728292686321483910),(1450,1099011912224940214),(1454,85772108308513),(1455,106114483200145),(1458,8043717277023533613191),(1460,9298275991627162722397),(1461,9298122867041077305433),(1462,1121502421430018193),(1463,1121502422369673361),(1464,106115221495953),(1465,83572548182049),(1466,1139547611231355048),(1467,626472924476799973564548980888),(1471,106115221610674),(1472,138550948364331),(1474,9335174031209542385815),(1475,106115221479558),(1476,576527279065858104),(1478,1103514962096447634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573787,get4 s2573787 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573787 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c197879d0335 0x66e01d80590126 0x90c12d8b8704ad 0x1b24580835507a2) (w 0xc9424f813f0d2a 0xfdc433869d0242 0x401d83e10802 0x66c36980990126)) (q (w 0x144c0b783d48003 0x18f432586d106a2 0x15cc24c835709de 0x426b84b50076) (w 0x1b5436980590126 0x10ec10840018336 0x66c00086d50133 0x16436880930da6))) (q (q (w 0x264c090827a8003 0x222446a416f8076 0x5bc31b83b50756 0xcbc00083ff11a6) (w 0x164065803b0126 0x133431984ee8003 0x1c4c2fe40598ae6 0x2272049c57309ae)) (q (w 0x15b42728177105e 0x32e01d84c908a6 0x4820cdc1e709e1 0x59c36442118702) (w 0x9ee19188668487 0x9ac1328a150d39 0x270c13d803a874b 0x1b121dec03b0932)))) (q (q (q (w 0x3bc0c843bf8002 0x132432286d307c2 0xc6c01d83bd0daa 0xc6c0b44191885e) (w 0xf840c883a7128e 0xec26486450da6 0x191406583bd0daa 0x12641de803b0992)) (q (w 0x129402c40cb8076 0x82c17f405989ae 0x84401d80cb06ca 0x1b420b4c03b0196) (w 0x41a0c8c6d50a26 0x248404941078652 0x3bc25a86fb00b2 0x64436a80cb06ae))) (q (q (w 0x1b2202cc1690da6 0x2e406540938b8e 0xe2441d859c81df 0x2734090836901de) (w 0xec02c81690196 0x15ac1d580b880b3 0xec02c80cb0242 0x1ccc054866680b3)) (q (w 0x129425a84d70a26 0x1b4c01d8b030da2 0x12b40f788da8153 0x190438f864b0e4e) (w 0x12d425284ef0c7a 0x15cc054835709ae 0x1b443698513077e 0xe9401d40a98daa))))) (q (q (q (q (w 0xeac44440cb877e 0xffc09089610b3a 0x2a446a803b0f1e 0x2a602c878f0076) (w 0x197c38f81810959 0x32c252881f096a 0x1b4424c849f07c2 0x2354369803b077e)) (q (w 0x3be02c878f0076 0x197c38f871b11c5 0x15ac28883ab0a86 0x1e5c06581210ae6) (w 0x1294054836510ce 0x1b4c3c784b50da2 0x5bc02c803b01de 0x3bc1b4836510ce))) (q (q (w 0x16401d80a90f1e 0xef413d82fe80b3 0x16401d838b085e 0x2a7c41382428153) (w 0x3be065813f0076 0x127c06584d70ee6 0xf8436a86d30076 0x4841c380b882d3)) (q (w 0x16401d81690173 0x16405c849882d3 0x1cfa05cc03b02d2 0x15cc25a8181164a) (w 0x1b2a0b4c0cb077e 0x604125816f909e 0x151433485cd03df 0xc8c301856b0a22)))) (q (q (q (w 0xf841df857302d2 0x2e424f80cb0932 0x2a605486d30076 0x2e4054852b0241) (w 0x2352054c0590076 0xec1c583ff05fe 0x2e4001819c8173 0x13ca0b4c0590152)) (q (w 0x1f6c06d806f80de 0x184430680a10b52 0x97413383c71002 0x1b2c358869d109e) (w 0x2861df857303b2 0x14143da81bb0555 0x18bc25784b30a9e 0x57c08d80a10b72))) (q (q (w 0x6041ba813f0076 0x135c004800b077e 0x1a3454f8b2504b6 0xec13186c902ce) (w 0x1ba050c69d077e 0x1b240b3868d153e 0x169c2ef80df11ce 0x17242e587a70fb6)) (q (w 0x15cc26b80a10496 0x1a740c0813f0076 0x1b52037c3bf02de 0x10bc0b4806f136e) (w 0xf842c5841313e6 0x2e441184990b7e 0x1be01d80a900b2 0x4844e685270b39)))))) (q (q (q (q (q (w 0xec054806f06d2 0x131c0ec406f80b2 0x1b240b38a9f1256 0x1f6c0c08695095a) (w 0x197c33385bd0e3e 0x4fc40f84b50cd2 0x1a7413583e1093e 0xec46a86d30802)) (q (w 0x126403783bf0f1e 0x7fc53140a18076 0x2a62b982490a86 0x1c9c05480cb0939) (w 0x13bc32486410b9a 0x8b426b86d3096a 0xe0c29580b50daa 0xd94090821310ce))) (q (q (w 0x15cc050835706d2 0x1bc3c783bf0076 0x21e4175405980b2 0xec51d805880df) (w 0x113c228806e8143 0x1be01d80590142 0x1bc02c87950075 0x19843d7893080df)) (q (w 0x1a7413585450143 0x10ec2b983e10c06 0x114422986d5077e 0x1ac2054c03b00b2) (w 0x2e602c803b08aa 0x1643ca80cb0941 0x2842a140db8076 0x1b5421d8573096a)))) (q (q (q (w 0x16401d84530322 0x114c0c880a901b6 0x24a050c03b00b2 0x144413c81db05b6) (w 0x12cc22a843b0aa2 0x21cc26b84a1027e 0x28436986450f2a 0x114c36a844f08a2)) (q (w 0x221a049c0590076 0x59454f816f101a 0x171c0c086c902ce 0x4fc26b809304b6) (w 0x28436986450942 0x1b541df84550876 0x164228879508a6 0x1a72049c06f0076))) (q (q (w 0x114413580db0c06 0x2861df80590076 0x144440f858d0a11 0xf8430180a902de) (w 0xec02c8451077e 0x1bc36980a10126 0x1284077892a8143 0x604392871f0c7a)) (q (w 0x1643ca83bf05da 0x23cc21383550076 0x114c36a844f09ae 0x24c01d80590f2a) (w 0x7ba050c0a10da6 0x173445786c912ce 0x14442ae86790bd2 0x15cc2aa854d04b6))))) (q (q (q (q (w 0x114c36a83bf0876 0x1914250813f0172 0x1643ca84510142 0x90a037c06f0076) (w 0x19142508a9f03ce 0x16422880a10f2a 0x7f428340a18076 0xc2405082790a22)) (q (w 0x10ec26b806f0966 0xbac04984530daa 0x1643ca844f08a2 0x264369406f8076) (w 0xcbc3ce86d50da2 0x1bc01d80590f1e 0x1b2445c85c28127 0x96c13582650d3a))) (q (q (w 0x1e7204cc3bf0076 0x15cc3fd40a185ea 0x13c444182468153 0x59c2848a9f03fe) (w 0xa8c05486c90a22 0xec2b9813f0196 0x12d404980590876 0x135c1df81810da6)) (q (w 0x2e60f386c88153 0x1a74135876f0d1e 0x2a425083e10802 0x1e3c01d857309ae) (w 0x1bc36984b5077e 0x1a7454f859a8153 0x239c36488c102ce 0x32c12587a70bbe)))) (q (q (q (w 0x21543cb80b5027e 0x2a436a879d07fa 0xefc02c803b0302 0x2a6037878f0da6) (w 0x7fc32480991161 0x135c25a850d09de 0xedc1da80b50daa 0x84c43887970706)) (q (w 0x12441b683690242 0x2a41ab8365092a 0xefc02c803b0ae6 0x1bc3c780930da6) (w 0x26653f859c8127 0xab4155894913c5 0x2d40ff828307b2 0x239c12582470d92))) (q (q (w 0x12bc259855504b6 0x1c7c1aa82ed05f6 0x19bc19c85e90b9a 0x6042ae82eb0cf2) (w 0x167426b8511076a 0x4fc1df843b0ae6 0x24c3c783ff0942 0xec02c879d0daa)) (q (w 0x16d44e440a980de 0xd52065c15901d2 0x33c00180db8656 0x266c4de88550196) (w 0x128405482e505ea 0x24c1ff80590002 0x6037878f0076 0x41b481870241))))))) (q (q (q (q (q (q (w 0x1bc3c7809307fe 0x192000c03b00b2 0x1fc042803b8396 0x1960fe849880b3) (w 0x8a037c2c71099 0x8e06e80df014a 0x1bfa049c4d70c45 0x1272052c6b900de)) (q (w 0x219c3cb40a993d2 0x3fc11e80b281bb 0x439a40df81f2 0x5a640886d681df) (w 0x1b3a0c3c0010d09 0x4492419196e6 0x7be00088aa833b 0x7f60008b2f0ce1))) (q (q (w 0x7f2105caf902f1 0x2bf20fec2bf0212 0x439d421182be 0x90e0008aea845b) (w 0x230a03bc0770631 0x3b4367424986e2 0xc1404a850e81db 0x30c07c425d87b2)) (q (w 0xb942fd4265814e 0x9e60f382d084cf 0x27f213dc57f0da5 0x433d428383ea) (w 0x1a740a186b08547 0x1e3455b42ff8d92 0xdc65608a00865f 0xe26028805b0375)))) (q (q (q (w 0x21321d2c4010941 0x15e4385432f865e 0x434043b58b0a 0xefe0008582877b) (w 0xf0635881470d19 0xf1e4c189d11375 0x184a1efc65d0555 0x67c4c743ef8002)) (q (w 0x121659e891087ef 0x12321e1c0010785 0x4244448d8002 0x108e00084228913) (w 0x122a210c0010841 0x4243448b8002 0xf2600083c8890f 0xf121e5c0010795))) (q (q (w 0x444b43c58002 0x124600088a8891f 0x1ce2268c0010eb5 0x42ba44df8002) (w 0x13ee000867e89c7 0x231a1bdc00106f5 0x42fa450b8002 0x145e00089968a1b)) (q (w 0x190a291c0010e79 0x43a445458002 0x159e00089748abb 0x20222b9c0010e61) (w 0x43a645758002 0x163600089528b07 0x23122cac0010bb1 0x421245978002))))) (q (q (q (q (w 0x166e000866c884b 0x2a922d2c001161d 0x431f45a98002 0x16e6000891a8b57) (w 0x2d322d1c0010b45 0x458a45bf8002 0x170e0008ae48b83 0x1e2119c0010465)) (q (w 0x45c440798002 0x1036000840c8b8f 0x19ca2e4c00111bd 0x400945cb8002) (w 0xd2e000834a8027 0x1fa201cc0010071 0x44d945d98002 0x1776000865a8bb7))) (q (q (w 0x1b12000c001050d 0xafc582416f82de 0xa1e37b86b70dbe 0x178616d828f12e1) (w 0x18f4245833509e5 0x277219ac3590c3a 0x8ec50245e3819a 0x17be33b84c48bcb)) (q (w 0x17c6001800701a1 0xf940c38787090d 0x1c6408045f38b02 0x1c6404345f5826a) (w 0x1d409e408781f2 0x127409680f880eb 0x17ee077866e825b 0x119c3cc45fd8ac6)))) (q (q (q (w 0x19bc4a545ff8c06 0xaec27180ef0bd2 0x3bc2ef460d8afa 0x2c2168c2d10c23) (w 0x4e41d9823901e2 0xabc15680450276 0x142a078c111000e 0xb1c55b42398366)) (q (w 0x144e28988768c27 0x1254310c81b06a9 0x18c61bc83ee8c5b 0x1b22319c98112e1) (w 0x115c2b5463b8b0e 0x11942b544578a5e 0x5a634f81688c7f 0x9321e1c6090785))) (q (q (w 0x3bc4a14609840a 0x190e1bc84228c83 0xef2308c61105a5 0x18f2324c4ff0fd6) (w 0x130a325c4f501de 0x110c0fe44c38346 0x193630783ca83fb 0x61a2afc5fb0abd)) (q (w 0x79c32046518c76 0x18ae31584fa8cb7 0x1e1232ec0271309 0x1d52330c02b018a) (w 0xedc0594665815a 0x19a614782da8ccf 0x157a336c63906f5 0x16d22afc4d70af2)))))) (q (q (q (q (q (w 0x274112467192be 0x19d61b0848a8ce7 0x1e74124c4110491 0x161c32d46778816) (w 0x19ee42186328cf3 0x7140e688f10c65 0x1a0604485928cff 0x19d2342c17712e1)) (q (w 0x292034c36100d2 0x29635c86ff0892 0x195c4c181bf0b59 0x156427f839f0a22) (w 0x16b6077865e873f 0xe4a32bc26b09bd 0x1a261d484290136 0x2d2a345c7bd0da5))) (q (q (w 0x1a3e16f82dd033e 0xf9c24686071371 0x15ec224822c8c0f 0x1e7424983188af7) (w 0x18ec1514691892a 0x51e16581470572 0x13ea165c2bb0bf9 0x19b426945fd8c76)) (q (w 0x18ec32086c88cdb 0x10444d086588d27 0x9c436441195a6 0x180c1a3807f06aa) (w 0xdb4569840b0802 0x79c0ec43478822 0x10462bc818683b3 0xf241e5839d06fd)))) (q (q (q (w 0xcde19b893686ff 0xab450389570449 0xb407e439d855e 0x1a6e0aa8a0a8793) (w 0x1a7e2348159093d 0x1aae16e82370d1d 0x1d235bc10d0265 0xa403f407580f6)) (q (w 0x10d4407843880f7 0x1af61e780988d73 0x1b0e1ff8acf01a1 0x131417383130a6d) (w 0x14de107821b154e 0x1b3a324c4a50c91 0x161436746e780f2 0x29f237ec6e70df7))) (q (q (w 0x1fb237fc5fd100e 0xb6c1ce899f1516 0x1c0e10782190436 0x1b3a386ca8b05c1) (w 0x644386815182a2 0x2ca4595470d827e 0xe541d385508e23 0xf9c2e5471394ea)) (q (w 0x1a7436586d50d62 0x1c4c507870d076a 0x1c4410d8219041e 0x93c1af80c5019a) (w 0x1904138839e8b97 0x17040f387eb0582 0x1b2435887d1077a 0x1c0c31d86d10d3a))))) (q (q (q (q (w 0x14ec38685cb0ffe 0x314127821b03fe 0x2162138c35f019a 0x9c436742c183ce) (w 0x1a8c30386ec84e3 0x13d40f386f30dde 0x18ec2468a2f0966 0x10642b68636873f)) (q (w 0xb9417483390676 0xe7c1ab83550656 0x61c3c3837b0fb6 0x9c4062870d0c76) (w 0x93c1af80cd003a 0x2c221cfc21b016a 0x1c041bc83bd0fd6 0x7fc1cf87070df2))) (q (q (w 0x18ec10d8271019a 0x1ea2138c6fd06be 0xe7e2b6842f0676 0x14da2e5c24f05b5) (w 0x172c127821b117e 0x114c41d839e8c0f 0x9c410c8607113a 0x172c1af80cd0436)) (q (w 0xe7c08e839c873f 0x86410d899f02be 0x1b521cec271041e 0x71c0dd439f95de) (w 0x1f6c0cd45cb8102 0x1b2436a837b09ae 0x2a9c259839d0c76 0xe76107824f0436)))) (q (q (q (w 0x264a31bc81d0f2d 0xcaa37cc121139a 0x15b2380c45308ca 0x126432287038676) (w 0x1c3637c83550e02 0xe72388c465102d 0xd7c138801d0e1a 0x25744af80d084e3)) (q (w 0x1bc4370819a873b 0xeac1cb419b8c76 0x3c623680f08e1b 0x1b0a389c1b703a1) (w 0x79c37b471b93aa 0x11602282ae8e3f 0x1c964d7870d0aa1 0x1b3a361c6c30aa1))) (q (q (w 0x1f451e4727963e 0x75c27a4729827e 0xef431e862f095e 0x15520ebc2ed01de) (w 0x15b40758267098a 0x25040d7811902d6 0xb7416d83071696 0xe74078816a84cf)) (q (w 0x5cc0d189290d2e 0xb7416d800304ce 0x1e74229877c81e3 0x2a643e38b1b01a2) (w 0x181c16d8a8b01e2 0xc10782190436 0xc1a078c24f04e2 0x2a5425f83090c42)))))))) (q (q (q (q (q (q (q (w 0x144437f86d084cf 0x3c40ff83078aa2 0xbf2303c21b049e 0xd04501469787a2) (w 0xb94192869706aa 0x9c40018607073a 0x1af421a46078432 0x464083814511ea)) (q (w 0xe7404c41458006 0xd9c34c46979142 0xe76001871b073a 0x75a34cc4990d31) (w 0xe741ea869906ae 0x18ec55384b30192 0x14c18341d78e4a 0xc34b81d701a2))) (q (q (w 0x14c38b839e80a7 0x6a4077863d028a 0x7fc29b81a3097e 0x12cc31d82710432) (w 0x3c4107824f154e 0x2bba029c6070436 0x95a078c6af03ce 0x86c0bc8289160e)) (q (w 0x7ba0a2c053041e 0x20f400441d787ce 0x9c61d683948433 0xb6c0cb83f71451) (w 0x13bc26b871e860f 0x239a1cec63b09ea 0x104c2aa43f78bd2 0x218412b44bf8516)))) (q (q (q (w 0x111c316856c8a6f 0x5cc4cf82af12ca 0x4c1428b7e888f 0x295c4cf425184a2) (w 0x1e6009807900da 0x188a303c52513a1 0x1ac44e782bf0926 0x129e36384a709ae)) (q (w 0x124c4818a430f41 0x289448086c314a2 0x2540098285094e 0x181c37386d502be) (w 0x255c0ed883f1452 0x1e40098a19050a 0x1e6009899f04a2 0x76c55885bb06f5))) (q (q (w 0x1e412b817b12ae 0x293203cc013050a 0x1e4363425182ce 0x94612887c080f3) (w 0x59c1da828512d9 0x5e403c8251133e 0x2dc403c825116de 0x94603c8251050a)) (q (w 0xa061408175060d 0x1e4183c5790da9 0xa0603c827b0502 0xb8a253c27b00f1) (w 0xa144eb862396ea 0x1b54253828104a2 0x47203cc0790af2 0x9ec009425188a6))))) (q (q (q (q (w 0xa0602982568027 0x111a253c2851432 0x29cc16d81cd038a 0x129c37e828500a6) (w 0x189a223c0790026 0x4c14284470f6a 0x299c54c444780f2 0x2a3c3da82550f62)) (q (w 0xa1425384470436 0x4e03c86fd0026 0x7e00f801d111d 0x1a4a03cc51f1221) (w 0x1d54142c71705fe 0xa12223c42d06aa 0xd5407987550516 0x1a2408a842d0ada))) (q (q (w 0x229445e825b15ae 0x2cea079c01f0436 0x29043ae856d08da 0x178c1c5854b053e) (w 0x7c546891501e6 0x9640cc891100f2 0x954284823f114a 0x3ce00986c10436)) (q (w 0x22f400f84471675 0x2b5a00fc8a50436 0x1e410d801f022a 0x2a3c12d80cd018a) (w 0x3cc48884850432 0x50c320401f8026 0x50e4ec886481e7 0xbfc394846315f9)))) (q (q (q (w 0xfdc3644199827e 0x540ccc19909c6 0x18ec0cc42198c76 0x50c10c8259002e) (w 0x71c46c825b0516 0x4c15682ab038a 0xfb4377414382e6 0x196a0ccc6ed0de6)) (q (w 0x192437941c78c76 0x257c1e442198c76 0x116c4ca421b8516 0xa06140825284b3) (w 0xa1617383810e55 0xa7e0c282890501 0x3461c8838b01a1 0x1b220a5c14b01d9))) (q (q (w 0x149428343c98782 0x111e2be896887ef 0x19d2231c587156d 0x15dc225446d8b0a) (w 0x129e2c080388897 0xbfa085c0050215 0x161c309407180e2 0x144e2bb85128b03)) (q (w 0xd1a19ac5850669 0x15e4197434782c6 0x15de04e83d8865f 0x1772206c5790819) (w 0x104c06545878afe 0x16262c485da8197 0x129a011c1410045 0x15fc2e341418a76)))))) (q (q (q (q (q (w 0x15de04a8576894f 0x25b2165c57d0595 0x31410d457d84fe 0x171e0bb867a8437) (w 0xbaa2edc2ed0795 0x12d439b45dd85ee 0x4a405946138302 0x4a641586c48167)) (q (w 0x1272316c7e70f69 0x15fc374464982be 0x1b542fd85608aff 0x19d65128a048bf7) (w 0x148c5b5857b0c51 0x18a641881788af7 0x48c08f80430279 0x1b543c486c8823f))) (q (q (w 0x143a091c6cd0d8e 0x8b2287c38f043e 0x4e4076467b8e4e 0x1c8c3d94697827e) (w 0x1b4a34cc7c10e12 0x2a0436946bd8252 0x822d6c5ad0d83 0x1c5c09141a5834a)) (q (w 0x16de06185b68247 0x1b3a132c72d04c9 0xb1c375467b8cf6 0x4da35ac7cb0d6a) (w 0x2841ea411f823e 0x10d43f984388dcf 0x1bb651f80f48dd3 0xca426e46f38322)))) (q (q (q (w 0xd5417684ae89bb 0xd5c3ab818109da 0x13b64af8966895f 0xa2c01680b301fd) (w 0x1b4a059c21b018a 0x127a37ec69d04ea 0x1ada38dc24910ea 0x144420646b7814e)) (q (w 0x241c1b68a388e47 0x1cae23486d48e53 0x4c36482c70b29 0x1cd656a82fe8e63) (w 0x16b239cc13f0782 0x1a2c369869d04d6 0x1b14368879d100a 0x1b2412d87c48b5b))) (q (q (w 0x165432f82c70a86 0x16b436884b501de 0x27a435886d50876 0x1e74402868b0da6) (w 0x10ec36987310da2 0x27a4358879d0daa 0x18041f645438da2 0x6b446986cb0c62)) (q (w 0x1f4420684cf0a22 0x201c28686c709ae 0x185c337859f0c6a 0x104407784e309f6) (w 0x21d4366843b0af2 0x27a4358879d0daa 0x1c8a208c5430da2 0x14363ce86d50876))))) (q (q (q (q (w 0xabc2a281ad095d 0xfbc3698103096a 0xdd44d486c511a6 0x226428386470c36) (w 0x1d1c27185bd0876 0x7f4363850d06f6 0x27a435888750d9a 0x10443ce86d50af2)) (q (w 0x1a343af86c883fb 0x110c358815d02be 0x12be07785df027e 0x1436234879b00cd) (w 0x13cc25c84b71491 0x20dc2b3454389ea 0x1e94154457986f2 0x1a143638aaf0366))) (q (q (w 0x7342bc863b0026 0x11a42528379038a 0x1b340e688f113f2 0x1b42154c9f908a6) (w 0x16560e6857991e2 0x24cc36542a98552 0x11843ce83090552 0x27e422981cd11e2)) (q (w 0x16b616c86368553 0x1552300c7bb0795 0xb422d6c2a90b5a 0xaa40ed855504b6) (w 0xb4631d86c90572 0x1acc1bc82050c55 0x114c23482d10d76 0xaa42a6851113f2)))) (q (q (q (w 0x11a435842d18c76 0x424318462b93f2 0x3cc37746478876 0x96c31586470d4e) (w 0x18ec16884bf0aaa 0x165415481db0b5a 0x1b32079c9f908a6 0x1b1a168c9f908a6)) (q (w 0x18ae08185ad855e 0xb5c59187f50dbd 0x186430a85e90fd6 0xde4038862b0846) (w 0x5cc0bb81db05a2 0x1444234843b038a 0x18ec25f89f90a9a 0xaa42aa825b0026))) (q (q (w 0x23c40e2868480e3 0x3cc03886c7039a 0x24ca038c6cb0b2a 0x73447880710142) (w 0x1c64fc845308c2 0xa6c06480a107b9 0x1e6c3f340a190de 0x27e4050801305b2)) (q (w 0x5408240a180e2 0xbd442a84c30632 0x12540f981730f3a 0x1c405082dd02ca) (w 0x1dc0fd40a193f2 0x48406e82f50986 0x119423080a10f3a 0x246203bc07113f2))))))) (q (q (q (q (q (q (w 0x8f407c40a189ae 0xcc04240dd81fe 0x14940d3403383ea 0x4160d985b881e7) (w 0x69e40388290c3d 0x8f617385350ad5 0x2c6a14dc27b0cad 0x13ca154c7110c8a)) (q (w 0x1f4c27942d183ce 0xd5c31d821906da 0x4c31d837b0fb6 0xaac0ff84d50a22) (w 0x20bc24c856d0392 0xaa60bb856b0552 0x297c36586310975 0x2cec310886d0a9a))) (q (q (w 0x6640f384f10966 0xef41bd87eb0fb6 0x159421d80130c76 0xabc15581ff0206) (w 0x11a422984d50392 0xf4431041998552 0x1c440cc885d0dce 0x27ec1578461072e)) (q (w 0x48415484530392 0x36a0ccc2a908c2 0x1554262830904ce 0x128409f88e704b6) (w 0x7fc10c85e908a6 0x1c34373814309c6 0x144409081730216 0x18ec154846108a6)))) (q (q (q (w 0x24e42b486450026 0x36e38881770332 0x14c38686e70285 0x15a432280db107a) (w 0x1c440bb81991272 0x942029c2a908a6 0x1e40e4856d08d2 0x14c54684851222)) (q (w 0x72c03f81fa80f3 0x42e38a86d281b7 0xab415782170d1d 0x6540c784ac8287) (w 0x4fc24f8a3c8333 0x94623589aa8433 0x11ba133cb550aa1 0x15ac28383a90852))) (q (q (w 0xb660d987568553 0x2caa184c24910e9 0x149433885b50c8a 0x6a60d48b2687a3) (w 0x1b22230c28b1585 0x202c1aa44658026 0x542235c35709ce 0x28c190446f8026)) (q (w 0x133a051c32d0386 0x1040c780a3094a 0x8c41bd86390b56 0xdf40cc88008083) (w 0x132c15581ff0a06 0xdec3a38041035a 0x190411884fb100e 0x1061e086d10546))))) (q (q (q (q (w 0x2004155837d1359 0x12942d28199035a 0x13ec403837b0e8e 0xa8c32082310147) (w 0x1040c7c6cb0da2 0x107c08a86cb0782 0x4c31d818e8083 0x10cc1388136831f)) (q (w 0x4fc51e83c908aa 0x104374831b031e 0x4c232800b0c76 0x10623287d3003e) (w 0x3bc32f85230b65 0x3f412d88e6831f 0x63c51380c5004e 0xec41dc8a0f01da))) (q (q (w 0xd5c2b585111076 0x7c27185e906da 0x212c3aa80130c76 0x63e1b583670f5a) (w 0xf9407e828b16d1 0x15ec05280c5004e 0x19bc2178a87075a 0x12341f0822d01de)) (q (w 0x4c31d81870f0e 0x3f41dc85528387 0x9c606280270516 0xd5c3aa834f0385) (w 0x18ec37082d08387 0xe9c07c43218026 0x3140138a0f015a 0x70c09f846f01da)))) (q (q (q (w 0x3bc31e83210eaa 0xd5c1b680130c76 0x2554076822c8387 0x63c19081c30876) (w 0xdac1b680ef0c7a 0x63e009863b06ae 0x126a0a4c4a50291 0x27b20e1c45506b6)) (q (w 0x1ba418d85a5035a 0x1b44009863b022a 0x9c02c4321803e 0xc8407682ff0992) (w 0x63c00f8013027e 0x2cfa190c4650082 0x5412b84e304b6 0x18ec01380290ed6))) (q (q (w 0x139c255432d8026 0x6c42528543099a 0x1d1c077863d0b4a 0xe6c368837b0c72) (w 0x18ec21584990836 0xd3e0f3831b0026 0x291a1adca070b95 0x2a440df854308d6)) (q (w 0xbb41cd802102f6 0x3bc31e834f0836 0x79c1bd86390e8e 0x129429b842b0932) (w 0x7c009863b0da2 0x8c421584990c8a 0xcb412d85370b82 0x18ec27185e90eb2)))))) (q (q (q (q (q (w 0x201437f434f8026 0xa0412981ff0da2 0xdf600f80130036 0x1294523881514b1) (w 0x5ec12a8b070da2 0xd3c18d82f70042 0x96c1ad837d0a6e 0xcb402c81630eb2)) (q (w 0x18e43a384e30bd2 0x7c009863b06f6 0x4540ae81c2865b 0x63c00f84c9065a) (w 0x70e19084650082 0xabc50383890105 0xd3e1ad82ae865b 0xa43b5801504ad))) (q (q (w 0x239c12d82af06b6 0x4c31d84e30bd2 0x454232832d02aa 0xc842328041031e) (w 0x52405180a48053 0xdec31c80ef0cde 0x1c3c224806e8147 0x14da037c6bf0e0e)) (q (w 0x28a052c355003a 0x20bc24c40a38462 0x1640b687010ad6 0x94c0628015041e) (w 0x526001801304ae 0x7c38080530c51 0xee441780fc80a7 0x10ac11e856b05d6)))) (q (q (q (w 0x164107805302da 0x6c00b88d906b6 0xc0098149030a 0x5260528323003e) (w 0xbac0b6841501f9 0x115c02980590122 0x236400d8017140a 0x1ffc0a4829f0502)) (q (w 0x294191801f0026 0x104232818f04b6 0x1ba00dc003000a 0x70c01485c10146) (w 0x3bc337801b0642 0x18ec12d80a50636 0x63c00f800b0026 0xc002804108ca))) (q (q (w 0x18ec190865a8037 0xc232801b0026 0xc3c5b2401b800a 0x28f2014c00305ca) (w 0x201436040418026 0x2bec4e6849c80a7 0x4fc037cafd00b3 0x18c1d981208123)) (q (w 0x143403c8219093a 0x1041e4809100a6 0x190432f813f0da2 0x4c31d871701de) (w 0x18e12d801f08ca 0x201c36583ed0d99 0x6c009863b09f6 0x23fa048c01f0da2))))) (q (q (q (q (w 0x18c048c09103fe 0x1c2434a86a880c7 0x119434a86d28147 0x16241ae856e81fb) (w 0x1ab421e85c11412 0x7bc19880fd0d4e 0x18f423280a30a46 0x6c009863b01de)) (q (w 0xd8a051ca2708de 0x1ccc17783330a2a 0x11e40f385871412 0x161c13b8a0881fb) (w 0x1a941f483e303ce 0xfac13a84a68293 0x1a9c0a480fc82db 0x1b2c36886d302da))) (q (q (w 0x18f432f80a308f6 0x18ec32880ef0c1e 0x18c03684650026 0x1772036c01b003e) (w 0x25f401089a70766 0x36c0fb81970cc2 0x9c1a380c5010a 0xc1a740a38026)) (q (w 0x28c0aa8b3b004e 0x1b603680630036 0xd5c36981e70b0d 0x9c2036c46500da) (w 0xd9c3aa84c512be 0x9c14f835b06d6 0x55459b40a38006 0x14bc1578755023a)))) (q (q (q (w 0x28c0bc8b07140a 0x2a3c1408255041e 0x1406280270516 0xa7c031801b0006) (w 0x4c0e3401b80da 0x11bc57882fe8147 0x119206dc013027e 0x18c00d80db0146)) (q (w 0x6e036809104b6 0x18e372819d0e15 0x1b8a036c19d0da9 0x18e031806d09b6) (w 0x3fa048cb810a15 0x11cc18b821b025e 0x257c14580c505d6 0xd0c1a081d081b7))) (q (q (w 0x2a543aa82eb03f6 0x3f600181bd0026 0x6c23281e700c5 0x102031c3e10646) (w 0x1554031813f00fe 0x5c172833d098a 0x23b429380fd014a 0x281411d862302f2)) (q (w 0x11840c280c504aa 0x10ca00bc28b0036 0xcac2aa80b301b6 0x29400b895f05d6) (w 0x5e4476852701fa 0x2814512823b0c46 0xa2c230818504aa 0x6c0018005018a))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c15d8090802f 0x79c04940638206 0x24c04886ea8127 0x232a048c10300c6) (w 0x18f4078819b07ce 0x244219843b01de 0x289411d80290c46 0x15542a884b3098a)) (q (w 0x1b2c23280130c76 0x23640ff80170036 0x1b94121870a8053 0x10cc03185c08123) (w 0x2a5c2a7832b144a 0x7fc0018a950626 0x106426289c480c7 0x10ec17280628127))) (q (q (w 0x8ec311809103de 0xf8404983130a9e 0x4c31d88d90052 0x5c237801b08ca) (w 0x18e12d80a28053 0x5c23784650052 0x24e0f3806c8053 0xb140b880d50bd5)) (q (w 0x9b446584d7088a 0x173c0f385c1066a 0x18f404986a10dd6 0x2ddc0e380ef0122) (w 0x6340c282891452 0x18ec237802902ea 0x5c00d84650026 0x2ce30783c48053)))) (q (q (q (w 0x12640ac833908e1 0x269409085370942 0x23bc5128b8d07ee 0x3141458acf0826) (w 0xce419540db800a 0x48400180f18932 0x1b5425785fa81fb 0x4ec35a86c70d9a)) (q (w 0x19144d0833d093e 0x4c31d80fd081e 0x2c428884651682 0x484052800501b6) (w 0x3f629385290a4a 0x152c250813f0145 0x149c09080fd04b6 0xe4c28380fd88ca))) (q (q (w 0x10242ce411d800a 0x3f607e811d05ce 0x79c0ba857d00d9 0x1194051825b1452) (w 0x23642f282e280db 0x1b4051818504b6 0x1b636380fd08ca 0x1be09f806f05fd)) (q (w 0x77c06d801300da 0x4fc38d82fe80db 0x29e2051c63b05aa 0x28c35a84530f46) (w 0xdb4482836d1486 0x96c2c580a48147 0x28c10c84990c82 0x1b431d84e30bd2))))) (q (q (q (q (w 0x4c0ef84650036 0x190412d824481b7 0x167409f85270a66 0x191417586f9093a) (w 0xd941b480130c76 0xf0416a40fd8f2a 0x36c22984550d6a 0x138c2f480a301fa)) (q (w 0x4c31d806d08ca 0x1c7a051c1df0036 0x96c2a885110ac2 0x19bc250813f0c22) (w 0x28c009863b01de 0x119422986b50876 0x77c00d806d08aa 0x6c03684510c8a))) (q (q (w 0x18c05240db83be 0x127c24c813f0b16 0x6c036846501b6 0xdb43e9406383be) (w 0x18e23280a300c6 0x4c31d87430a45 0x18c01485e307c2 0x148c1ab814e80db)) (q (w 0x146405b83e10806 0x18ec2f180cd05f6 0x28e03180290026 0x742052c0630051) (w 0x4ea06dc2d703b6 0x1e1c24487051682 0xcec4db80db0bce 0x1d5402f86551352)))) (q (q (q (w 0x2c40de817912ba 0x7c1f084030716 0x178c06688690a32 0x9fc14480a3014a) (w 0x14001825b0516 0x1b403180130c76 0x95c33a825480bf 0xa601480cd10d2)) (q (w 0x2574270845b0ad9 0x33405b8a91160e 0x2a3c14088d90bc6 0x17c014801b053e) (w 0x119403186cf00c6 0x5c20385e28053 0x5e031802908de 0x1d743aa83370ca9))) (q (q (w 0x146409f802705f6 0x9f45a44029818a 0x3e41d7807480bf 0x16c03f8755015a) (w 0xbdc20b4063931a 0x25f401080ad00db 0x18c0bc81850cc2 0x9c01480ed00be)) (q (w 0x5c009813f0082 0xb418c4029818a 0xa4237402d85ee 0x3b41a383c88053) (w 0x13ac165404185fe 0x1ad202fc19d045a 0x14fc0f44063890a 0xf7a03ac26f04e6)))))) (q (q (q (q (q (w 0x149431f40a38cd6 0x151436a40a58c8a 0x2de0f886c88163 0x1c22066c3ff0941) (w 0x36e36d86a90e6e 0x1ca207ec6250915 0x2be4347411d82ba 0x4ee08a82ac825f)) (q (w 0xb44181819503d5 0xe841bd87db0c96 0xd8419a846d091e 0x3bc30e85d903ca) (w 0x53e1f985888293 0x95a0b6c16515b5 0x59443541858192 0x291c27485aa831b))) (q (q (w 0xf1a0c7c37b0e8e 0x11a424e41958026 0xaec4918446832f 0x2b6448a82ae833b) (w 0x26f442a80cf1676 0x114c00988f101e6 0x4c2928266837b 0x71e18a86d08387)) (q (w 0x7465b68b5f0415 0x1a631e861d00d1 0x77e34485050ad5 0x1bec34e81d70d9d) (w 0x10ec347813f0d96 0x72449c82970ada 0x1a140e282db02ee 0x180421141d78026)))) (q (q (q (w 0x2cec01a869105da 0x7a6229843b0206 0x194c348860f0bb5 0x7fc0028501006a) (w 0xde40f482ad0ff2 0x59c229816f0d9a 0x152414b81d702be 0x14442b6893905b6)) (q (w 0x1ddc0e4868f038a 0x4c36586d10d0a 0x26ea01ac17302ee 0x4c3bb81c50a4a) (w 0x1b4c14d86c483af 0x1a7436983eb0d3a 0x7a636585110a4a 0x4c0f483f7078d))) (q (q (w 0x75c4fd852b0726 0x19fc44641e9806a 0x5dc00982dd05be 0x26dc0d789ba83d7) (w 0x7c60b980130ada 0x59c0f8845303d1 0x4b20f4c03503d6 0x6343ce86030622)) (q (w 0x114c4fd8b3b01ae 0x50c3cf868f08d2 0xd40bb801302ca 0x121a096c1e90e22) (w 0x1b3c3a183e50cc6 0x1f042b485110da6 0x96c14b81cd0876 0xb7416f89f70f3e))))) (q (q (q (q (w 0x15ca0f4c12d0d96 0x1b2c36783e50e86 0x7a40b0813f025a 0x145c34641f784b6) (w 0x135436783e5153e 0x1b2c0fb85110ad2 0x7a40b0813f025a 0x3f20fbc2970da6)) (q (w 0x1b3c3698743096a 0x15b4478843b0f82 0x7dc16d81db039a 0xd40f4813f02c2) (w 0x4ac0b540fd825a 0x4b416d81f303e2 0x3f40eb82af03d6 0x77c1fb412d806a))) (q (q (w 0xabc0b98177053a 0x3f40eb82ab025a 0x260a01ac013006a 0x7ba07ec0350a4a) (w 0xf8424986cf0df6 0x68c0cf843b0aaa 0x4fc01a8179141a 0x3f400989710d1e)) (q (w 0x2caa0bbc531025b 0xb6c16e81af02ce 0x15a40968175046e 0x23c057412d82ee) (w 0xa3c120408f876e 0x155c249816a815f 0x28340cf81a303ea 0x4ac04780af02f2)))) (q (q (q (w 0x4b415682ab025e 0x189a047c03502ee 0x1c0dd40af806a 0x25bc4b880af08ee) (w 0x4c07e808f0ad6 0x9ec309408f806a 0x1b2c34e86c50da6 0x36a047c013011e)) (q (w 0x1f04384890d096a 0x1b3c012834a815f 0xb7409f82db03b6 0x4c365897101fa) (w 0x7e40d1883f02ca 0x1e0c16d82dd02c2 0x281a012c035011e 0x1e0c16d80250092))) (q (q (w 0x1d5a012c08f006a 0x1b3c2c280690e5e 0x76c00986c50d1a 0x58401282af035a) (w 0xb6c16e813f02ca 0x9601a808f0f06 0x1e7201ac5850b41 0xffc4b889b7037a)) (q (w 0x9409383491622 0x6cc2bf40498026 0x100403b40698c6e 0x85c0cf817903d6) (w 0xaac16e82df0c66 0x18ec0098069004a 0x25c2034c307035a 0x1f0458882df0c0e))))))) (q (q (q (q (q (q (w 0x4c0348035076a 0xaa201ac1ad0c76 0x23c44db83450256 0xabc58889710a4a) (w 0x18ec00983b50f82 0xc1c024863a80d3 0x9ec01a81ad00d2 0x20fa01ac1b30d8e)) (q (w 0x181c111828f14e2 0xc1c13d863b0026 0xffc339837080ef 0x8ec13d86070692) (w 0x4c03b802513a2 0x281a03bc3070c76 0x2c444b88477000e 0x181c31d801313a2))) (q (q (w 0x23c5888222811f 0x4c03b87c10c0e 0x2cb203bc3070c76 0x18ec00982230b8e) (w 0x2741fb408f846e 0x23c448a80690eea 0x1f0414a8013046e 0x152c1ec40698c76)) (q (w 0x17840bc883d0eee 0x88c1128673004a 0x4c3e0829500d2 0x18ec16d823705be) (w 0x20f4456406980ee 0x894339808f004a 0x8dc31d80130446 0x245402481c2811f)))) (q (q (q (w 0xa544db88f10926 0x1a4047863b04f6 0x18ec16f82db046e 0x10ca024c30700ee) (w 0x1d9c368406988a6 0xf7c051886280ef 0x29a42a58025055a 0x189c0e487770fce)) (q (w 0x18ec09380130556 0x2763dc86d0811f 0xbb41bc87d10785 0xcec12c83550d9a) (w 0x124c365856d09ca 0x14441f083ff092e 0x1ee44c185550da2 0xb7416d83070346))) (q (q (w 0x9ec31d82950092 0x36e31b83068147 0x28c13d85c5060d 0x2a7c39086c68147) (w 0xb6c12d808f0d8a 0x1ee41a480350026 0x12431d80db02ce 0x15b201ac27b060e)) (q (w 0xd40d780710926 0x5cc18380db02ce 0x1bec13d863b0146 0x12621d81a6806b) (w 0x1b42038c7810da1 0xd4271408f84ce 0x1b243e986928147 0x4fc43d40db8d7a))))) (q (q (q (q (w 0xf2207ec2ff0792 0x7440c841278e6a 0xd413c412b96ba 0x5ae01a864a825b) (w 0x536346814d0d39 0x1b420b9ca230da5 0x85c36841778716 0x6be28486d0834f)) (q (w 0x1b420ddc5070da1 0x13dc11241bd8ec6 0x75e27b83968393 0x1b420efc0350919) (w 0xd42a041e98a4a 0x7c61c186d083d7 0xe520f9c3870da1 0x13dc1cc41f589ee))) (q (q (w 0x7e61c886d083ef 0x1b42105c38f0da1 0xd427942178a0a 0x86e01a84ee8433) (w 0x13c2111c0350ac5 0xd42b04225806a 0x8ee29386d0846f 0x1b4210fc21f0da1)) (q (w 0xd4169421d843a 0x90601a84f4847b 0x20ea122c8570da1 0x13dc417425389ee) (w 0x7be01a81ee84ab 0x1b4212cc03509a1 0x13dc49942678a56 0x9c629086d084df)))) (q (q (q (w 0x137a077c03501dd 0xd41de4275806a 0x9e601a84fa84ef 0xdea0c3c035030d) (w 0xd4285427b806a 0x9fe45e86d084fb 0x251a144c0350745 0x186c368428f89ee)) (q (w 0xa6e4f786d0852b 0x1b4214ec4f70ef9 0xd4291429f869a 0xb2e27b891c8553) (w 0x159a168c0350ab9 0xd42ba42d3806a 0xb5e54186d085ab 0x1cda116c0350459))) (q (q (w 0x13dc4d842e3806a 0xc0e18286d085df 0x1b42182c0350b2d 0xd421243079146) (w 0xa8e01a82a28627 0x1b4218ac9b70da1 0x2c3436843178b6a 0xc8601a85aa8633)) (q (w 0x170a196c4f712e1 0x14b43684331806a 0x8ce01a82328667 0x172219acb850da1) (w 0xd44f24337806a 0xe601a80388673 0x1b42000c0350001 0x13dc08342138426)))))) (q (q (q (q (q (w 0x32e06586d0820f 0x1b4219dc51f0da1 0x89c368425d84ba 0xcf601a83ee844f) (w 0x18c204cc4f70131 0xacc3684341806a 0xd0e01a86408567 0x1b421a4c9e10da1)) (q (w 0x1efc368434b87ee 0xd3e27b8476869b 0x1b421b1c0350cd9 0x13dc392401f803e) (w 0xdc601a839e86cb 0x1c32068c0d10da1 0x13dc342437b89ee 0xe0e27b86e886fb))) (q (q (w 0x18420a1c1430da1 0xd411c4387806a 0xe2601a86c08473 0x1b421c5c0350cad) (w 0x13dc20840f381e6 0xe4601a867a871f 0x1b421cac50f0da1 0x944368406380c6)) (q (w 0xe5e1e886d084a3 0x17a082c0350209 0xd4029405f806a 0x52601a814880a7) (w 0x1b421ccc4f70ce5 0xd40c740a5814a 0xd601a819c831f 0x1b420cec1c30da1)))) (q (q (q (w 0xc2420541c38522 0x24604886f08523 0xe1a184c0ef0cdd 0xc4c153438784c6) (w 0x4260848443057e 0xa9e13d84a51595 0xc4e36787430431 0x291a1cfc4a51425)) (q (w 0x5d42be43a1896a 0x81411c4175958e 0xebe30582768747 0x19221d8c8f90921) (w 0x28e21d9c15f146e 0xecc4f4846706d2 0x200c24e43b382be 0x57c02c8210876b))) (q (q (w 0x846200849c80b3 0x28f21dcc15b0285 0x9c08043bd8de6 0x2d7436743c18f06) (w 0x1a6034814a8787 0x71c19d8095060d 0x152c12a414b853e 0xae01580f684ab)) (q (w 0x61a14fc0ab0265 0x216c37b43078c9a 0xc24426433b8d6a 0xf1e26b82a68613) (w 0x19a1e8c3570b35 0x42a1efc3c9031a 0xfb6004858f002e 0x1e5c0ec84a906e1))))) (q (q (q (q (w 0xfb42f881590366 0x16ec35883c50796 0x9ec0a3863d0c16 0x2d40f280ef04ee) (w 0x4c364809706ea 0x51e34686c70d96 0xfbe00f810703ed 0x182c1e283e1028d)) (q (w 0x2d41ba86cb04ee 0x230a0a3c09707de 0xf141f0814706da 0x1b2c2c782770c16) (w 0xe4a0a3c0b506ea 0xca42a883650476 0x12cc058423b86aa 0x1d541d589930aa6))) (q (q (w 0xf84176823b06ae 0x9dc30583c50796 0x1b5211dc6cb06ea 0xdcc0fa8317016e) (w 0x28f4346809706ae 0x1d0c19a8122816f 0x2dc1aa832906ca 0xf141e583e105da)) (q (w 0x8ec51e82770c16 0x1b3c0a086d30516 0x1b2c0098375016a 0x163c1f786c7018a) (w 0xf1205bc147012e 0x17c41f68123875e 0x25c1ba80b5016e 0xf9409140b78d96)))) (q (q (q (w 0x1b3c0a3c6cb0da6 0x16bc01a872a8477 0x3bc19e85df0cde 0x235421d84a1027e) (w 0x16ba01ac6cd06ea 0x183419e86d508d2 0xfd424c86cd0876 0xd436986fd094e)) (q (w 0xdd400f80d10d8e 0x2a6c06480130d92 0x2dc1e785e30242 0xd40c4826e806b) (w 0x178c00483d30242 0xd604b80b7079e 0x34612d86c30df9 0x1c5c06880130d25))) (q (q (w 0xea424c836d029a 0x4c36480350756 0x2dc1e785e30192 0x1bf40a74035812e) (w 0x2a6c364859d0da6 0x32400981510d9e 0xf3c01a82e70756 0x93c04e40d1816e)) (q (w 0xe412186d5062e 0x1b1c2f180130d92 0x13402581d70566 0xd40a886cf0652) (w 0x2406880c90026 0x2dc04b83cf0bc6 0x1a4c13681488097 0x1b3c54d86c90d1a)))))))) (q (q (q (q (q (q (w 0x2e4064803502a2 0xd5201ac0b70026 0x12c01a804d8eaa 0xd605b83d301a2) (w 0x128a025c4a102a1 0x2c5a05bc36d02c6 0x2e61aa84270646 0x2a7c05c83570b0d)) (q (w 0x7406986d30522 0x34601a809701ae 0x48424e83ab12b1 0x34420980b90f2a) (w 0x25c06b801d01a6 0x1ad436f40b9806a 0xea409b40d18676 0x13b43ba80768293))) (q (q (w 0xc3c18681010286 0x255422f845d06aa 0x5240fa8137084e 0x52607182dc80ef) (w 0xa5c3c1879f0a71 0x183c1e283e10202 0xdcc0fa8187035e 0x10b408a83550ffa)) (q (w 0xef40a480770d12 0xdd405a8a3d01ea 0x2e400a80d30d96 0xd404b80d7003a) (w 0xf944864077827e 0xf1412581499566 0x61c051860f0b9a 0xeac080859d04b6)))) (q (q (q (w 0x1d541b583a7075a 0xf0455c414f86ea 0xe9c1d681018202 0x48e1f081228313) (w 0x1b2c1ba80b50202 0x35c0698015027e 0x68c01641f5812e 0x2ac072802d82f2)) (q (w 0x72c0c482eb03ea 0x1fc04283230076 0x1b1403b814f06aa 0x34c36580b5027e) (w 0x35c00e80150006 0x1de01a80b9012e 0x72c17580ab0059 0x1fc04283230076))) (q (q (w 0xeb4072875506aa 0xb600a801d0006 0x1fc04281cb0201 0x2160a786c48077) (w 0xb404281230075 0x34c3658375016a 0x2e404b80d7002a 0xf94048402d806a)) (q (w 0x1a6201dc2af0da6 0xec2b58511028e 0xf14077865f06b6 0x1b2c1ba81870c1e) (w 0x11fc20686f68077 0x3bc31e839d0b82 0x274156819b01a2 0x144412982170966))))) (q (q (q (q (w 0xf1401d85510aaa 0x3bc0c3863d0c1e 0xdd41aa842d084e 0x8ea01dc0030d96) (w 0x1d541b583ab0b3a 0x3ac07481550076 0xdd405a802d02c2 0x35c00e801501a6)) (q (w 0x1dc01a80b9012e 0x2c41b086ce802b 0x131c046402d8d1a 0xf842598313062a) (w 0xaa40b5863d0876 0x3bc0a38321045a 0xd8454f859b0daa 0x1b140c086cf0d1a))) (q (q (w 0x2d405c8077002a 0x36a00ac03506ea 0xdcc0b6849d027e 0xb9c2ce832b06aa) (w 0x7400180d305d2 0x256c4f8803501ae 0x25c00a83930756 0x1b640a4824c803b)) (q (w 0x7fc30785cd078a 0x167413f81870146 0x7405b82e70d96 0x256c1c981f70756) (w 0x2d4069801513e2 0x5601a809706ea 0x60436984b30119 0x2a7c15e816b094a)))) (q (q (q (w 0x1b1434686cf0e86 0x2d402680ef0c7a 0xf4c1e7803506ea 0x7600a81770702) (w 0x134c10281ad0b59 0x12943f586350a06 0x10b4362827704f2 0xdd40bb801d0636)) (q (w 0x1b5200ec015006a 0x144401dcb1f081a 0x1b4c1b28551062e 0x604125825b04d6) (w 0x2d400480c70d3a 0x173436783cf012e 0x7401a86c50146 0x2a7c1204077802a))) (q (q (w 0x2161aa804d06ae 0x108422088b30d61 0x12d412d80850636 0x27436983890252) (w 0x197c31e86cd06ea 0xec0c3861701de 0x7fc0c0824c8077 0xf4c05a803b010b)) (q (w 0x1b1405185cd0d9e 0x1dc00180cf003a 0x540f88097006a 0x2d404281ae8077) (w 0x173401d85110d8a 0x1b4a01dc0350146 0xe84259825b0aa6 0xdec0c085d50496)))))) (q (q (q (q (q (w 0xf3c04b80b50076 0x9dc31780a30b9a 0x5400e80350d8a 0x11c5a182ea803b) (w 0xee3aa804d064a 0x11e1c0812100c9 0x1b4a032c0f106a9 0xeac2ce8a9f0b0e)) (q (w 0xd5c1b4836d0242 0xf4c1e7804700ca 0x482032c01d002a 0x5940b684a10752) (w 0x2161b680da80ef 0x23636486bd0cf1 0xea424e813f0109 0x58c06d40858242))) (q (q (w 0x1dc04284a1027e 0xd40328003019e 0x541e7801d012e 0xf4c023801c810b) (w 0x7f2023c015079e 0xea402381d70196 0xc06784a10932 0x7404b803500ca)) (q (w 0x11e0428015079e 0xea41b280e90939 0x11c090838103e2 0x7400a83cf010a) (w 0xd40328003019e 0x6dc55e4015812e 0x1440aa83b9009e 0x154389401d8222)))) (q (q (q (w 0xb2023c111039e 0x38c29c877f0966 0x4e409983b7125e 0x69c0dd80450222) (w 0xb2022c11110be 0x6ac25984c10696 0x55c0fd804702f2 0x7402280e901ce)) (q (w 0x217c0de81a71402 0xd441a9825d1192 0x23240c583d505ea 0x604168401d802a) (w 0xf54176801d0d8a 0x604304401d802a 0x9dc3c586c50d8e 0xecc009801c808b))) (q (q (w 0x76009800301ae 0x11e02b81570265 0x11c08880450605 0x5400e80e50e5a) (w 0xc06780d7016a 0x684170401d8026 0x11e1e6886c808b 0x12ac28182ed07b5)) (q (w 0x10d44f9811a80ab 0x196105889e80af 0x1b22042c385013d 0xd641444091829a) (w 0x27e1f381de812f 0x2ae0ac85ff0769 0x952058c1ff04b1 0x1c00e40b7847e))))) (q (q (q (q (w 0x2e6009862c803b 0xa1c065c0d10b81 0x21940ff8a250ad6 0x7c00182790ba6) (w 0x44c0208429006a 0x1d545a840cf8026 0x137422a8a3302a2 0x6e206bc13f0082)) (q (w 0xc2c0278081038a 0xca43aa804d00a2 0xe45028256809f 0x28941a186cf04b6) (w 0xd400187d310ca 0x10d4009846501ae 0xca421c81f3009e 0x73c2b4404f803e))) (q (q (w 0xc4328a251306 0xca421c8035003e 0x7cc172804f08e6 0xd619484350872) (w 0xd411782fd06a9 0xd619482450006 0x7cc00980d70b81 0x119422a80630872)) (q (w 0xca421a803508a6 0x34418286c6806b 0x273c081801308a6 0x7fc00f80070226) (w 0x13e01a80cf10be 0xd2c01c82390dc9 0x217c0ff804f08e6 0x40c00182e505ce)))) (q (q (w 0x33c0038113139e 0x1baa027c01f006a 0x1bda031c6df065e 0x177c337823708c6) (w 0x7fc03182a50ba2 0x40c0dd885f0a22 0x1c4e7843b0082 0xca4027882d01a2)) (q (w 0x44c00f8013019e 0x4c0654035806a 0x13c08286de809f 0x104081801301a2) (w 0x5429e404f8026 0x1c001843900c7 0x40c0350652 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,542278793642921171429886263318),(9,1581239),(10,1728663),(11,16711606407),(13,117660295028871),(14,106113409409163),(15,12550856818),(17,46524764912514075155380629188968103953),(18,139102583791803),(20,123157584338977),(21,55616823422429918951276679),(22,138553498665064),(25,64080743203950447631270033),(26,120408805302386),(28,136351723864161),(29,7822311287950268309643),(32,12886179873),(34,869295894494969993),(35,119311173214342),(36,1032518461565267796313330114615),(37,7969930294128874291233),(38,116561790156945),(39,1135009372960948379),(41,1693492015000346680),(42,7505377983709173423882154294394930),(43,8117553791813754781834),(44,136904298733725),(47,4612122918173140279328),(49,7785363769251234627699),(50,968384430870782066),(51,85772108693537),(52,9335038905077034336289),(53,9896678473734),(54,74961665934850811823186055),(55,1121520015159525409),(56,1139547609016713330),(57,71334740848004539675189385),(58,63145794036039231885080750860878225465),(59,1013428677575712921),(60,1139534413333717165),(61,7674750846158937096327),(64,986390585257705611),(66,64987621918987124745617555),(67,4482848325663525781442146834940040),(70,136352328237088),(71,9187577545776174645362),(72,105563317993505),(73,138542827659296),(75,63140865398124028221017731345622376520),(76,9298280530967361290355),(78,139104932479090),(79,12986944724889504055321),(80,202318528970832),(81,432),(82,1139547610023665778),(84,1013428676837245085),(85,15100780697),(87,9150593966942228054103),(88,98410049232918),(89,1932092624492707862),(91,134704738541683),(92,9150454358104304099480),(102,1121520016703488160),(105,117659959230615),(106,202317388062793),(110,7969808679346279465096),(111,534854175943384603354314457224),(118,123158188490785),(119,413),(121,1139547609419292786),(122,123155772473377),(126,1013430325567782945),(130,4027015194),(131,986405978688807027),(132,114860719424487787185266717),(133,136349643120727),(142,123709487816849),(143,66498963696978244131782802),(144,15101231313),(147,9187491964187370029089),(149,75263897281638387218653217),(150,175926223011896),(151,136902151069856),(157,120409074057373),(160,100614307520609),(161,869297543158382706),(162,9298280512273448853676),(165,986406528377864306),(168,123158188458017),(180,1116998272919207993),(182,123709823656089),(183,117659959230487),(184,222104838832168),(185,136349643186265),(186,76473745406944700699820147),(187,120410953375858),(193,7084391982655930638369),(194,968375087236694169),(195,428),(198,1013424279059439769),(199,63229233807398),(200,123155504037921),(202,1139547061542723736),(203,1139534415279685789),(204,196819158507561),(206,9335174016364457705586),(210,7305743912039919829127),(211,102816485367922),(212,128102769434758),(215,16376021106),(221,16376283250),(222,842271545871089778),(225,1121515066619011186),(227,120410953105522),(228,819754100241612915),(232,1121502420826038417),(233,1013430326641827997),(236,166030618214438),(244,139104933027954),(245,1693419988130267224),(247,53332488683552),(249,120410819158130),(252,120410684416114),(254,15101305032),(256,17833685210871661313736710),(260,503638508511097500389920046915833322332170),(261,118211661160562),(264,1013430876867133593),(265,1013428127685329010),(267,134704335839346),(268,202317387923504),(269,202317388120144),(270,100617327632498),(271,102816350888050),(273,1711436585126035516),(274,202317388120112),(275,990912328974811250),(278,53332488618016),(281,4575337528513553694752),(286,1441187618913452064),(288,202317119488048),(289,68723839295520),(290,986406529451376754),(292,123708548259985),(296,139102516387954),(300,30790016974870),(302,7969961829223615610994),(306,64987289796530653948436616),(307,139103322153074),(312,139102651064434),(314,66528238829624),(315,420),(316,416),(317,424),(318,32438948806682),(320,1121499123901980838),(321,1121502421430042769),(322,1139531116678127770),(324,7707625170669437038695704552898632),(326,106115020095641),(327,8117553798412569755763),(330,1098998170208862322),(333,14564368498),(334,1121516168412733555),(335,6678442016945235763340),(337,35738154827808),(339,7718404138),(340,53332220182560),(350,202318260477969),(352,202318528774209),(356,37478951172067865624117276),(357,121510196109427),(360,7718092838),(361,63779392733266),(362,292766414593589277),(363,134155117191282),(364,166030215667760),(369,4464580488031405129753),(375,1139547057247584371),(383,105563586494497),(384,990912328102027403),(387,47834259308566),(388,8389361724),(394,139104932823154),(396,1139547607271710834),(400,3221569574),(406,842273197957398643),(408,517946946456313882),(409,16980025458),(411,66527433523256),(412,14020088505352482938909),(414,50583642456090),(416,517964540790104090),(417,35737886392352),(419,15100747921),(420,9335174017465378832498),(421,139104932741234),(422,1139547610493419634),(423,1103481976277581939),(431,842273747645841542),(433,6577274922),(439,123709286916241),(440,202327051796528),(443,27506272503542194532073478),(445,1103501769634365555),(446,842273197487636595),(447,846853145309220564801958363154),(449,8080637785666051260531),(451,292766964819165209),(452,206724829970488),(453,544999332492271641),(455,123709890822259),(456,1135030266030063648),(458,118210050547826),(459,76473745564587181741637746),(460,950359589014364275),(463,199019323031611),(464,196820702486566),(465,63225878470682),(466,1013428127618302105),(472,7121163857119864053848),(473,123709488111773),(474,123709554950301),(479,544971292731113504),(481,123155772538913),(483,8389550122),(484,105563586428961),(488,14026776624),(491,7933045819780329840787),(495,8301971694052447485985),(508,121510599147718),(526,102815948316811),(539,990912328102002771),(549,14020088512500382474269),(556,66196547657538609962229900),(566,1585320401322639377),(570,563013731606028348),(574,13651113095330338922551),(595,8120893496),(649,113643639274792352479641625),(675,9335038907827155951770),(687,8389558332),(696,1139544861982654621),(699,118761685672083),(700,139104932954226),(704,1441220604597633053),(705,8121122904),(707,8120827952),(709,1121520016971997387),(710,12987377111140561559649),(712,213308745809960),(713,34456525915544702910005266),(716,224853617901608),(717,8389263408),(718,136905573990600),(719,3547451),(721,436884901942657053),(723,3514649),(724,563003285909995552),(727,119857236893723),(728,179773641162792),(731,64986551913254707258335368),(733,3481903),(734,3547439),(735,66524816007200),(736,4362567712),(742,3547447),(746,196820299743287),(747,9335151502766045298844),(756,3547457),(757,222656742391880),(758,1657430778093445228),(759,128107534418070),(761,544988887400505424),(762,4239479217460481894408915371786376),(763,224306009833544),(764,1368201),(766,3408064),(770,3187027),(774,4612231004564666982459),(775,3514711),(779,3514715),(784,121509995135131),(787,12550815916),(791,3449191),(794,3416427),(795,139104932864160),(796,3481963),(801,12765664863547799822362),(807,11437499272096421175334),(812,123709823385745),(814,7674534665130150518817),(818,941338644052091025),(819,995394484165582994),(820,136902151151792),(827,139103321661585),(828,4362534944),(830,12416630951),(832,34456525915544702910005271),(833,12765709902292852490266),(835,74961702814824861019668632),(843,8265132242503352811553),(845,65289410557456870878118033),(847,1139534414742790297),(853,106114885968032),(859,6899802945829683224716),(860,76170591763467142023053466),(862,136352328237113),(886,8265010639266032779297),(894,136349642924089),(897,139102986543307),(908,14832836817),(910,168776242905094),(913,16442695772),(915,138553499271261),(918,119311441690777),(921,206716307144792),(924,9187491964187100848161),(929,9664471121),(931,3481959),(938,14228791441),(939,166029947174954),(946,11437526296992653131814),(961,106115288629401),(963,3514721),(965,3449143),(968,120407060603014),(970,123709890978001),(971,139103322177696),(973,139103321718937),(977,139102919434394),(982,139103053766856),(983,3416445),(986,869297544769192109),(1002,118211795427475),(1004,842274297670213779),(1005,3481969),(1006,9298172442926029996188),(1013,3449203),(1015,6494024117452704669832),(1016,968365189417205895),(1019,65289669010057027776749704),(1024,234210822807764998),(1026,138555109056627),(1027,3416435),(1034,199019994038346),(1040,1121520017039106208),(1044,16980344949),(1046,1139531116342493384),(1049,13208990287238169116742),(1056,128107467563142),(1060,123709756735648),(1061,1139547609688015048),(1065,118761685852310),(1066,123709488177302),(1074,100617260548230),(1075,123709622509772),(1078,119311374540934),(1082,123709890977992),(1088,123709823844564),(1093,1013428677844287648),(1096,9150598488137598763160),(1098,123709823721632),(1103,118211594494102),(1107,1013430876196315281),(1115,11879637126),(1120,139103321989273),(1129,1121530462735098056),(1130,1121520017039089872),(1136,136903694811253),(1140,136902150955161),(1146,986403780672577675),(1149,1657393389329195085),(1161,12953321521),(1163,139102986608851),(1173,202318260568112),(1174,16979435613),(1175,139103053611165),(1181,1711436585998639196),(1182,202327051599920),(1186,63475173277808086433841299),(1190,12987070831177366765585),(1194,121510733349021),(1197,995415378779332754),(1198,136903762043084),(1201,65289410570967669760229511),(1203,1121523865061171353),(1205,139104596877450),(1214,65288746528717261354746001),(1217,16980541612),(1220,1396214294534086694),(1225,139104932790485),(1233,106113610752145),(1244,12618090910408166268950),(1252,1135028616763613340),(1261,4612231018311045414952),(1268,123709890822301),(1270,120409073991837),(1274,106114214731921),(1275,106114483224721),(1277,12550750355),(1280,7969961829223346929810),(1282,136905573728423),(1283,11879669898),(1288,9187460452737296728210),(1291,981896331680506002),(1295,1117015863091470423),(1304,896308694488260742),(1310,123158188392481),(1335,106113677795356),(1359,1179697),(1364,11437499272096421175318),(1378,37782510950181813489213480),(1385,123709554950289),(1389,123709823385753),(1395,206716307144760),(1398,1396182408629731369),(1400,1121520013012082833),(1403,1013431426891849881),(1404,136902151151776),(1407,950361788171845811),(1408,123709823656081),(1413,139104060399773),(1416,16980582581),(1422,869293695404605585),(1433,7674768860558251925640),(1442,66498483964537087903039633),(1447,7674566196924947456136),(1449,53198639728292686321483910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573787 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x202065c0390d9d 0x44c040404f809e 0x514065404f809e 0x219400182af036e) (w 0x21d2067c0150006 0x5406780d190aa 0x464194843511ea 0x13e01a804f020e)) (q (w 0x114c1ee895d0195 0xa1421a80150a8e 0x41c08c88f50f46 0x13c01a83290006) (w 0xf52040c0810197 0x1eb417a8621061a 0x18c21740cf8596 0xca40038003019e))) (q (q (w 0x204065804f006a 0x10bc48b828e80c7 0xca401a8063009e 0x1ac40f385a2806b) (w 0x114c36786c90d8e 0x4c0408113006a 0x1ac201ac0cb009e 0x17a436486d50b02)) (q (w 0x114c22a83c90146 0x1b3a027c329086a 0x61c3c3806388da 0xca421a843b0d1a) (w 0x13e0278a3d0103 0x5bc0578a1f0001 0xc2c1a680df0003 0x10e41d4886d1082)))) (q (q (q (w 0xe0c365843508be 0x33e43683f88197 0x1b4a06bc7430459 0x24f206dc68d057a) (w 0x18f43678a9f0e86 0x20407a845f01de 0xc1a040c329086a 0x1b2c17680e382de)) (q (w 0x11440688355031a 0xdd400a80810f2a 0xd41948439086a 0xca421c404f809e) (w 0x26449d86d28103 0x1eb402686d5008e 0xca4001843b0752 0x13c077866f0102))) (q (q (w 0xe0a040c329086a 0x204173804d05ea 0x2060278329000e 0x33c5698b4f0d71) (w 0xc2c1728755086a 0x134122800305fa 0x13c040843903e6 0x55407140d18652)) (q (w 0x92407140e58d96 0xdd406880e508e6 0xbb421a80350d96 0x91400182fd05ca) (w 0x20421c81f3009a 0x2068c329009e 0x1b2c065808d02c2 0x10d4229824505fa))))) (q (q (q (q (w 0x4fc06f83c28003 0x114c22f834d0002 0xbf4420830b01a2 0x540f980cf009a) (w 0x2041228439086a 0xca40038003009e 0x11441ef4001806a 0xdfa001c4550f2a)) (q (w 0x80430282f1001a 0x183c0f186cb0b22 0x52c11582030382 0x9f408281870642) (w 0x1b1c0d981810746 0xd401e841f0d8a 0x600081190206 0x9640c384f90165))) (q (q (w 0x3613580bb0716 0xd61a680f30bdd 0x1bf201ec18f054d 0x9c06e404d8192) (w 0x9ac19b404f818e 0x9ac0b984a68103 0x4ac00986c50da6 0x2ce34e847b027e)) (q (w 0x1b3a05dc26b094d 0x229a059c0b3023a 0x2b4c1fe886703fa 0x2ce05983c3027e) (w 0x2cc0c883b300cd 0x100403b888a8167 0x32e09f80b300ef 0x31c00ec01d0011)))) (q (q (q (w 0x4fc4fa8b1c819f 0x4fc059828d0166 0x2cc06586ed01a3 0x1e0c015817881bf) (w 0x30c00e402b818e 0x32c06880f50166 0xac0e582de803b 0xa4c02280f681c7)) (q (w 0x99451883d681cb 0x26c072817900c2 0x10c071801d0012 0x2cc09f8137027a) (w 0x37c06580d101ea 0x11614980448087 0x18620280c712c5 0x38e202830b07b9))) (q (q (w 0x4fc0718045006d 0xde00e80d10166 0x1b4c1f0825b094d 0xdc07b80f9052e) (w 0x76059813f003a 0xf7438c82fb0c41 0x72c09980c705f6 0x10c09f80df0056)) (q (w 0x7406580d101ea 0x7609f82df0166 0x3fc1ee80190351 0x101c14b8967019e) (w 0x2cc00e80a7027e 0x6606580d101ea 0x76077863d01b5 0x32c36780d10032)))))) (q (q (q (q (q (w 0x5e417c87f68033 0xae02e805b05d6 0x4fc32e84a11479 0x1ec4f440378032) (w 0xdc0a880910946 0x12a01bc019027e 0x182021c019027e 0x11625189e90262)) (q (w 0x3fc07c80ad0055 0x11451e8027009e 0x4fc01b8043018e 0x1284076402b8032) (w 0xae00c813f0056 0x3b451e80271665 0x6409f84010e5a 0x474048402b8056))) (q (q (w 0x544021c2ff006f 0x2a2015c0190056 0x24451e83c90802 0xac1888019027e) (w 0x54408e82fe808b 0x6402280270097 0x13e00c8042808b 0x3e401580ad0241)) (q (w 0x4fc0278401018e 0x199c24e4061808a 0x100406e80f900c2 0x1409f804f018e) (w 0x199407c4005808a 0x544022813f018e 0x640028a3d01da 0xfec3aa40458056)))) (q (q (q (w 0x140a88a3d008a 0x10c2002c0190056 0x22015c38d021e 0x3b4002802b0602) (w 0x4004402b8032 0x1a6a027c005008b 0x30c05389550e5a 0x544015845d009e)) (q (w 0xae00c8a3d01da 0xe3408780690da9 0x14022801901da 0x13e0288138808b) (w 0x1f41ab81db0b35 0x1164175803100fe 0x54409f8051064e 0x18600c8a3d01da))) (q (q (w 0x11744aa803104c9 0x18400480a7026e 0x3b40a88005027e 0x1143c88019147a) (w 0x1400c80ed0056 0x115409f82108057 0xac00c80370056 0xdc00c80fc806f)) (q (w 0x227c175402b8056 0x11609f84a0806f 0x1b52030c0190d91 0x183426a85110ae2) (w 0x12041f8821b15ce 0x3bc19b863d0cbe 0x1b4c01c86bd096a 0x238423a406981da))))) (q (q (q (q (w 0x1a44c986d50576 0x1b3c00c86cd000a 0xdac3aa872d00c2 0x54451e86c706ce) (w 0x1861ab802b0032 0xdb404880ab0791 0xf52030c01900c2 0x215417a8069802a)) (q (w 0x2441d28a3c80f7 0x11203ec019027e 0x15dc432404580c2 0x2ce10583d88153) (w 0x1b1412d81810c9e 0x30c05380a901f6 0x1b3a054c005027e 0xb6436280cb8282))) (q (q (w 0x24028808303b6 0x28c2de85cd0152 0x18403e8005027e 0x11436986c701da) (w 0x5ec0c240458032 0x6ec2ea83a10d8a 0x129c399825b0a22 0x9dc32f862f096a)) (q (w 0x11436983e101de 0xb4c49788048153 0x82c04d84a5026a 0x11c01d8009014e) (w 0xbac02e80a906ea 0x10041fd840501da 0x1400c813f008a 0x1f4025806100fa)))) (q (q (q (w 0xe9201dc0610032 0x1c8c2ce4045827e 0x2d3c018892f0daa 0x28f40768151027e) (w 0x30c05940478876 0x101c00280470012 0x6409f80cd02a2 0xa744978098808f)) (q (w 0x3340a8840701da 0x11e0238019027e 0xf64175809b1689 0x12e06180a70faa) (w 0xf741bd82ed1065 0x38408f407d87b2 0x129413b862f00fa 0xa740258009169e))) (q (q (w 0x101c51e80ed000a 0x4fc066804702a2 0xac030803b0032 0x2b403982ea80fb) (w 0x5e409e8a17039a 0x20c0178031009e 0x4fc0048051169e 0xc651e80ed02a2)) (q (w 0xc406180650095 0x14023807d0386 0x101c51e80ed0056 0x4fc03080cd02a2) (w 0x22015c03b0032 0x4fc02d86b7083a 0x3b40a8802b000a 0xaa018c019147a))))))) (q (q (q (q (q (q (w 0x3244be403b855e 0x3b4088803a808f 0xc8201dc02b0032 0x11c362804b8302) (w 0x28f40a8813f061a 0xcfc34b40478032 0x17d4056804705d6 0x1fbc03f81db033e)) (q (w 0x5e4017803b035a 0xac09f8111053e 0x6451e80ed02a2 0x67c043403b8062) (w 0x4d40bc802f0b6e 0x43406180a7053e 0x1409f803b0012 0x28f407681510056))) (q (q (w 0x21201dc0310032 0xbc1758179042a 0x43406180a70d36 0x174004872d04ca) (w 0x28f4018803b00a2 0x6409f815101da 0x10a002c02b000a 0xae00c800501b2)) (q (w 0x1401580450d39 0xf22017c00506da 0x1a74200802f076a 0x1400c813f0056) (w 0x120c0e08222800b 0x17ac10d822502e2 0x6628d88fb13b6 0xd742f9855b0435)))) (q (q (q (w 0x9a412f81eb0032 0xcdc3d7863d0cbe 0x661f2827901de 0x3e007801105a1) (w 0x46393805f0da9 0xc22015c35d0551 0x1b2436a87270576 0xc64968218805f)) (q (w 0x874060810f1289 0x57432c403b83f2 0xec004404388d2 0x2ac32c80908077) (w 0x16c41794045827e 0x13e41484fe808f 0x146396885305d5 0x16e1f483e300e9))) (q (q (w 0xd5c25382cf0481 0x11a40cb849f07c2 0x212202ec4b5027e 0x59456d8af702ca) (w 0x212443a882080bf 0xae1f8802a80c3 0x35418e83770679 0x18f426b8683087e)) (q (w 0x1960c3861701de 0xbd4396806900a1 0x244c16c405185d6 0x1a605185bd0d8e) (w 0x1d0c54f80310459 0x63a018c0ef0c7a 0x9e431a839f0302 0x1b52039c6c70366))))) (q (q (q (q (w 0x1d6366868d129a 0x1f600980690d89 0x1fe26b84490671 0x8cc0b981610061) (w 0x1b4c039807d0ab2 0xb403f8a6e8063 0x12d433780310daa 0x1f436386d301de)) (q (w 0x27457f834a805b 0xb400983330063 0x52c365402d80e6 0x56c3a18075013e) (w 0x1fc2c686b10d3a 0x19bc00986c70daa 0xb40c380ef0f0e 0xb6367807300fa))) (q (q (w 0x1e5c34e83e10101 0x152039c4b51182 0x12941028aa9016a 0x1fac31780a30b9a) (w 0x8840d7405584ee 0x154199825d0416 0xf8408585110d96 0x1a7413584a70712)) (q (w 0x3bc32f807302ca 0x4c36386d3096a 0x361f5800c80ab 0xb2039c4b505c5) (w 0x7f4440405580aa 0x1f61ff807b1326 0x672024c0490681 0x1f43658049014a)))) (q (q (q (w 0x12631b815f0b5e 0xc42528205009d 0x1b1c00984531622 0x1b1c02482788063) (w 0x9dc3f580310d9a 0x11f2018c02d00aa 0x1fac36384a5100a 0x9ac011404984ee)) (q (w 0x1a740b7810b03da 0x1134580816d0d1a 0x1ac419c844b0876 0x284495835703a6) (w 0x1b5436984d7096a 0x18f40c385a70d8e 0x52c36580ef0cde 0x2ea011c0130092))) (q (q (w 0x2ac1da869d07c2 0x1b3408486b102be 0x185c36386d50da6 0x19bc051859f030e) (w 0xc4016802301de 0x10ec44a80608047 0x1ac408483390d9a 0x12636a84d700b2)) (q (w 0x140c081831b086d 0x12941028331102a 0x9e431a82770fd6 0x42c58056809f) (w 0x10ec288804f011e 0xafc19c86cd0abe 0x1240af86b10212 0x4c36386d509ae)))))) (q (q (q (q (q (w 0x28c2cf81870c2e 0xc401180ef0cde 0x143654023805a 0x8c09f8068805b) (w 0x175a011c0130d8a 0x7a433c825b0632 0x96c1cb83148063 0x2ac04840498cf2)) (q (w 0x892027c13f15e2 0x1e8c425405583ce 0xa242d440578f5a 0xd64130866f158a) (w 0x19e42e080ef06ba 0x135c2df81e70b36 0xb240df898280b3 0x8c36440618ab2))) (q (q (w 0x16f40f382d880d3 0x1f603486c70146 0x11602084690089 0x1fe0d881dd0ead) (w 0x92c16181e10d01 0x177c11e8343048e 0x20605185cd01de 0x5f419b81930641)) (q (w 0x44367408384d2 0x4601186c90d8e 0x1ac2042c0150069 0xa406540878156) (w 0x1f603e86c4811f 0x8407f839b00d9 0x3143f881550bee 0xe43a1802b004e)))) (q (q (q (w 0x5ec26c869f0d9e 0x1541ab86b10b32 0x1bf413983210c7a 0xb5415a82b704b6) (w 0x6cc07784b50b0e 0x79c2e086790126 0x8c36986c70d92 0x1e6c17f402180fa)) (q (w 0x23c25a837100ba 0x4fc36986c903ce 0x1f401080ef0c7a 0x10c17f40218046) (w 0x2c2c35840278122 0x1b1c1cf82b909aa 0x8c2fe85c10c6a 0x24c363402b80d2))) (q (q (w 0x822015c0690056 0xadc0bf8807063e 0xc842fe83630462 0x79c0d983430546) (w 0x1a436384a50d9a 0x8429d80230ab2 0xac00840438056 0xa6c4c940118086)) (q (w 0x2400080308057 0x1b5404e802b043a 0x4436386c90486 0x8403e80170046) (w 0x1564ad83148023 0x2410e81f900e1 0x234a02ec0170002 0xd2c14a801510aa))))) (q (q (q (q (w 0x174034c1e904ce 0x1b24021809280db 0x24a021c6c70046 0x1b1c364804300da) (w 0x1f401080230022 0x1b1c0d983c68023 0xac1a440438daa 0x401d402b80ba)) (q (w 0x5d4021403b82a2 0x5ec03e81510516 0x4436381b30642 0x8c36481e70042) (w 0x14015802e8087 0x10c00b80ed0076 0x8c008802100fa 0x13c39c40178d8e))) (q (q (w 0x8c00886c9002e 0x1ec0fe40118042 0xd2a00bc3ff11aa 0xa84008402180aa) (w 0xae1a789828047 0x1b52017c9ed0021 0x83c008403b878e 0x1760d380108087)) (q (w 0x42036c1bd0021 0x4540084071822e 0x1f6088801080f7 0x42047c2ab0021) (w 0xac40084091855e 0x26615680108127 0x4204dc0230419 0x1f64008409f843e)))) (q (q (q (w 0x2963da80108143 0x42053c9fb0021 0xcb400840a98306 0x2ce3138010815b) (w 0x4200fc01f0021 0xa0400840b98172 0x30601185928177 0x42061c37d0021)) (q (w 0x50c008407980f2 0x3261ca8010818b 0x42065c13b0021 0x94008401b8036) (w 0x461af8010804b 0x202030c02300c1 0x1c0c41640238046 0xde44f80370f5a))) (q (q (w 0x1b22040c4290629 0x23a066c6c5077e 0x1b4a015c0a70056 0x9402240a7819a) (w 0x2041a54045800a 0x3360d680908103 0x281c4b580b705b5 0xe6404a800707b2)) (q (w 0x1e04c80250392 0xea04ac25b0161 0x1e0488007035a 0x9dc3c58181048d) (w 0x16ec0f387568163 0x1c36486c504f6 0x1d5a003c091035a 0x96c2894091819a)))))))) (q (q (q (q (q (q (w 0x19a40ed8090816f 0x93404585028123 0x7640078801040e 0x12e436980910d92) (w 0x12940c085d50742 0x9ec3a385bb0452 0x1b1413b87eb0f16 0x5844d14007800e)) (q (w 0x7541e883548117 0x18e401d88150636 0xbb436a84a504f6 0xaa01dc18105a2) (w 0x60401e81ad0186 0x1a72015c6c50076 0x59c1a382dd016e 0x2cc02182ee8077))) (q (q (w 0x10e50280ba807b 0x4600080110131 0x2201ec0790079 0x26000801100e2) (w 0x12dc0d8800f008d 0x3e25684b103b2 0x5ec05d804d04ad 0x4c36483bb001e)) (q (w 0x1b3a007c19904b6 0x10c01c8805007a 0x1b341bc84fd0a22 0x3c365801b0012) (w 0x19e42e0825b0462 0x16f425280130d92 0x9dc3f5862f0146 0x1aac01740098056)))) (q (q (q (w 0x2c7407a400f8196 0xa2c05d4011827e 0xae03e8a068037 0xbe09f804f024d) (w 0x1ac24080bd1371 0xfc366800b0c86 0x12c081807b0152 0x54c07686c5000e)) (q (w 0x183c36481e70d9e 0x2401681870c2e 0x17e445b8b52800f 0x4fc145801b0142) (w 0xa40a880ed147a 0x2400380290072 0x16c2c140078d9e 0x1b5440280530da6))) (q (q (w 0x197c3378045005e 0x2401680ef0c7a 0x42003c0070d92 0x4fc57c80f50506) (w 0x74447481908023 0x1b4a008c13f0022 0x4436983e50762 0x1b54016813f0d9e)) (q (w 0x2b200dc005004a 0x4c09f8af9025e 0xe3a014c0070012 0x5b405580031392) (w 0x3432f869d0076 0x4c362802d01de 0x6c00280250daa 0xa436980070012))))) (q (q (q (q (w 0x8a003c01f0007 0x1ca004c2c50302 0x1b5c37a800d8302 0x6e0b486790d46) (w 0xb5c03480310d91 0x8e001827103d2 0x8c0b486790d91 0xa62011c003003e)) (q (w 0x15ac1cb867d034a 0x1b43d1805705ee 0x27c02a80010102 0x2c440f4809d0696) (w 0x8c001801f01a6 0x7c01186cb0036 0x9c0a8401b8006 0x1c64113401b8036))) (q (q (w 0x257417d832306aa 0x3240e38a0100da 0x4001801f02ee 0x98c00483868047) (w 0x1b14001869d0daa 0x6c001801f0d92 0x1b4c006869c8013 0xb40a886c500de)) (q (w 0x26001801f0012 0xd1400a8a110069 0xc542bc80230696 0xc00480250192) (w 0x2405c80b2802b 0x1a7413586d28037 0x9e00d81ff0162 0x160c36e4029802a)))) (q (q (q (w 0x85c50083e10052 0x540ca85110036 0x4c00180250192 0x29405940158012) (w 0x93412581ff04b6 0xe4404b81ee8037 0x6c0b780230e4e 0x1b3c0c084d701aa)) (q (w 0x18f4337878b0daa 0x5400980ef04ee 0x5600480030a76 0x2d40b78213002d) (w 0x9dc3c581810036 0x2400980150006 0x9c00480130d8a 0x5600480130d8a))) (q (q (w 0x5e16e8095011d 0x3435784b50031 0xb40028025015e 0x4436980130d8a) (w 0x5a006c0150012 0x5bc362813f025e 0x240098015000a 0xdbc01981788033)) (q (w 0x27dc00280191122 0x5409f800f00ce 0x2ca00dc009001a 0x2c04227801b00ba) (w 0xc007806713ee 0x240068015027e 0xb7c01580168037 0xdb43434017818a)))))) (q (q (q (q (q (w 0x9409f80670fba 0x6400d8017000a 0x4fc001816f001a 0x4c00a86c5000a) (w 0x117c18a40098012 0x842038084801b 0xc04e834b013e 0x16436a40138012)) (q (w 0x2043d18048802b 0x1b240f4801305ae 0x1b2400180150006 0x1c04686c50d9e) (w 0x341288348802b 0x540018041000a 0xb344c48092801b 0x76424181ad0612))) (q (q (w 0x5e077863d0582 0x1b24020807b0302 0x9dc3c586d50d9e 0x1b14006827b0b76) (w 0x2c0324019802a 0x76408180a9036a 0x16ec13b878b002e 0x60400a802d04f6)) (q (w 0x3436a80190d9a 0x2e36286c90d9e 0x4b425e823500c1 0x177c3648041024a) (w 0xcdc13a851101de 0x1b4c36783e50d7a 0x3600a802d0016 0x26c0da80bf0e39)))) (q (q (q (w 0x2bb4041824b0112 0x9dc3c5800302fa 0x92c04480c0802f 0x5c0c0807f0eca) (w 0x9d43c585bb0a3a 0x3436a827704f6 0x1b2436786bd07ca 0xc362800b0da6)) (q (w 0xc00f8015005a 0x3600183148017 0x29c00684530025 0x19dc364868d03ca) (w 0x21a006c00b0012 0x1a340f282a3058e 0x3436486d5068e 0x102006c00b0012))) (q (q (w 0x2c004800d0156 0x31c0364007800e 0x5dc00081c7006e 0x9400182710012) (w 0x1e0c2f64001800e 0x9c402884d509c2 0x94369827b0fb6 0x1c00180010026)) (q (w 0x18c34640018012 0x22c000856d0876 0x187401280050012 0x3a000c00701de) (w 0x22c003400382ae 0x112436a40058012 0x436786b101ae 0x240038003000a))))) (q (q (w 0x140c3878700ea 0x1b3a000c6cf0002 0x140008011003a 0x2402f8001800e) (w 0x27240fe4003800e 0x940018adb0156 0x24000816500ee 0xe)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h55 h59 h61 h79 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u51 := (R (R (R Z3975 u15 15) u79 79) u115 115)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2573787 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1236,Z2256,Z3670⟩,⟨(R Z402 u71 71),Z1425,Z2448,Z3883⟩,⟨Z617,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z4124⟩,⟨(R u51 (R u23 Z935 23) 51),Z2091,(R u63 Z3270 63),(R u51 (R u23 Z935 23) 51)⟩⟩,⟨⟨(R Z139 u71 71),(R Z1282 u81 81),(R Z2297 u61 61),Z3760⟩,⟨Z460,Z1447,(R (R Z2486 u111 111) u128 128),Z3924⟩,⟨(R Z668 u79 79),(R (R Z1874 u33 33) u39 39),(R Z2990 u50 50),(R Z668 u79 79)⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),Z3341,(R u82 Z1008 82)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1337 u94 94),Z2333,Z3828⟩,⟨Z541,Z1512,(R (R (R Z2694 u114 114) u115 115) u120 120),Z3959⟩,⟨Z788,(R u98 Z1943 98),(R Z3092 u59 59),Z788⟩,⟨(R u18 Z1087 18),Z2181,Z3560,(R u18 Z1087 18)⟩⟩,⟨⟨Z293,Z1399,Z2367,Z3859⟩,⟨Z593,(R (R Z1657 u95 95) u128 128),Z2799,Z4054⟩,⟨Z820,(R u56 Z2031 56),(R Z3200 u61 61),Z820⟩,⟨(R u23 Z1187 23),Z2223,Z3615,(R u23 Z1187 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1254,Z2261,Z3718⟩,⟨(R u1 Z420 1),Z1429,Z2458,Z3895⟩,⟨Z628,(R u98 Z1828 98),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4139⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),Z2097,(R u63 Z3274 63),(R (R (R Z966 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z174,Z1288,Z2309,Z3764⟩,⟨Z489,(R (R Z1473 u31 31) u61 61),(R u51 Z2604 51),Z3931⟩,⟨Z698,(R u103 Z1893 103),Z2995,Z698⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3439,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1364 u31 31) u59 59),Z2345,Z3832⟩,⟨Z548,Z1525,(R u53 Z2710 53),(R (R Z3966 u15 15) u79 79)⟩,⟨Z792,(R u98 Z1950 98),Z3112,Z792⟩,⟨(R u82 Z1109 82),(R Z2195 u59 59),Z3577,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 (R u7 Z306 7) 23),Z1403,Z2371,Z3864⟩,⟨Z597,(R u98 Z1739 98),(R u56 Z2872 56),Z4063⟩,⟨(R Z824 u79 79),(R u103 Z2042 103),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z824 u79 79)⟩,⟨(R u56 (R u23 Z1192 23) 56),Z2231,Z3619,(R u56 (R u23 Z1192 23) 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1264,Z2267,Z3724⟩,⟨(R u65 Z440 65),Z1436,Z2472,Z3903⟩,⟨Z652,(R u98 Z1838 98),Z2965,Z4167⟩,⟨(R u18 Z981 18),Z2109,Z3321,(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R u18 Z1299 18),(R Z2324 u111 111),Z3789⟩,⟨(R Z509 u66 66),(R (R Z1498 u94 94) u125 125),(R (R (R u51 Z2620 51) u55 55) u59 59),(R (R Z3940 u15 15) u79 79)⟩,⟨Z715,(R u34 Z1916 34),Z3004,Z715⟩,⟨(R u53 (R u23 Z1027 23) 53),(R u98 Z2157 98),Z3493,(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨Z275,Z1381,Z2357,Z3839⟩,⟨(R Z560 u79 79),(R Z1628 u31 31),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3978 u15 15) u79 79)⟩,⟨Z796,(R u119 (R u103 Z1990 103) 119),(R (R Z3120 u123 123) u128 128),Z796⟩,⟨(R Z1126 u94 94),Z2205,Z3589,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z363 7),Z1411,Z2380,Z3874⟩,⟨Z604,(R u51 Z1766 51),(R u56 (R Z2881 u55 55) 56),Z4070⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2055,(R (R Z3229 u94 94) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u56 Z1202 56),Z2240,Z3635,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1273,Z2271,Z3741⟩,⟨(R u65 Z449 65),Z1441,(R (R Z2482 u111 111) u128 128),Z3917⟩,⟨Z664,Z1850,Z2972,Z664⟩,⟨(R u82 Z998 82),(R Z2116 u97 97),Z3328,(R u82 Z998 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3806⟩,⟨Z521,Z1503,(R u56 (R u51 Z2654 51) 56),Z3950⟩,⟨(R Z721 u94 94),(R u98 Z1936 98),(R Z3017 u114 114),(R Z721 u94 94)⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R u98 Z2163 98),Z3539,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z283,(R (R Z1393 u95 95) u123 123),Z2362,Z3848⟩,⟨Z565,Z1649,(R u56 (R u53 Z2756 53) 56),Z4039⟩,⟨Z816,(R u56 Z2025 56),Z3177,Z816⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3596,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z398,Z1415,(R u63 Z2394 63),Z3879⟩,⟨Z613,Z1781,Z2922,Z4115⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2076,(R u63 (R u56 Z3266 56) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2252,Z3642,(R (R Z1231 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2257,Z3691⟩,⟨(R Z403 u71 71),Z1426,Z2450,Z3884⟩,⟨Z618,(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z4131⟩,⟨(R u51 (R u23 Z936 23) 51),Z2093,(R u63 Z3271 63),(R u51 (R u23 Z936 23) 51)⟩⟩,⟨⟨Z158,(R Z1283 u81 81),(R Z2299 u61 61),Z3761⟩,⟨Z466,(R (R Z1469 u31 31) u61 61),(R Z2487 u128 128),Z3925⟩,⟨(R Z670 u79 79),(R u103 Z1880 103),(R Z2991 u50 50),(R Z670 u79 79)⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3384,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1341,Z2339,Z3829⟩,⟨Z542,Z1513,(R (R (R Z2695 u114 114) u115 115) u120 120),Z3960⟩,⟨Z789,(R u98 Z1944 98),(R Z3093 u59 59),Z789⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3572,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1400,Z2368,Z3860⟩,⟨Z594,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2800 u114 114) u117 117) u120 120),Z4055⟩,⟨Z821,(R Z2033 u39 39),(R Z3201 u61 61),Z821⟩,⟨(R u56 (R u23 Z1189 23) 56),Z2226,Z3616,(R u56 (R u23 Z1189 23) 56)⟩⟩⟩,⟨⟨⟨Z88,(R Z1259 u17 17),Z2262,Z3719⟩,⟨(R u1 Z421 1),Z1430,Z2459,Z3896⟩,⟨Z637,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z4140⟩,⟨(R (R (R Z969 u81 81) u87 87) u115 115),Z2102,Z3317,(R (R (R Z969 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z175,(R u18 Z1293 18),Z2311,Z3784⟩,⟨Z497,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3937⟩,⟨Z701,(R (R Z1903 u97 97) u117 117),Z2997,Z701⟩,⟨Z1021,(R u98 Z2151 98),Z3458,Z1021⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1366 u31 31) u59 59),Z2348,Z3833⟩,⟨Z554,Z1606,(R u53 Z2719 53),(R (R Z3970 u15 15) u79 79)⟩,⟨Z793,Z1955,Z3113,Z793⟩,⟨(R u82 Z1114 82),(R Z2196 u59 59),Z3578,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R (R u7 Z322 7) u15 15) u39 39),Z1404,Z2374,Z3866⟩,⟨Z598,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u56 Z2875 56),Z4064⟩,⟨(R Z825 u79 79),(R u103 Z2044 103),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z825 u79 79)⟩,⟨(R u56 Z1197 56),Z2233,Z3620,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1265,Z2268,Z3735⟩,⟨(R u65 Z443 65),Z1437,Z2474,Z3909⟩,⟨Z653,(R u98 Z1839 98),Z2966,Z653⟩,⟨(R u18 Z983 18),(R Z2112 u97 97),Z3324,(R u18 Z983 18)⟩⟩,⟨⟨Z186,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3801⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),Z2647,Z3944⟩,⟨(R Z718 u94 94),(R u34 Z1917 34),Z3007,(R Z718 u94 94)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R u98 Z2158 98),Z3495,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨Z277,(R (R Z1389 u95 95) u123 123),Z2358,Z3840⟩,⟨(R Z561 u79 79),(R Z1629 u31 31),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3979 u15 15) u79 79)⟩,⟨Z797,(R u119 (R u103 Z1996 103) 119),(R Z3121 u123 123),Z797⟩,⟨(R u23 Z1130 23),Z2211,Z3591,(R u23 Z1130 23)⟩⟩,⟨⟨Z391,Z1412,Z2381,Z3875⟩,⟨Z610,(R (R Z1768 u33 33) u39 39),(R u56 (R Z2883 u55 55) 56),Z4076⟩,⟨(R u82 Z906 82),(R Z2063 u120 120),(R u63 Z3235 63),(R u82 Z906 82)⟩,⟨Z1222,Z2242,Z3637,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1274,Z2273,Z3756⟩,⟨(R u65 Z450 65),Z1442,(R Z2483 u111 111),Z3918⟩,⟨(R Z665 u79 79),Z1852,Z2977,(R Z665 u79 79)⟩,⟨(R u82 Z999 82),Z2117,Z3333,(R u82 Z999 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1323 82),Z2329,Z3823⟩,⟨Z522,Z1504,(R u56 Z2664 56),Z3951⟩,⟨(R Z722 u94 94),(R u98 Z1937 98),Z3071,(R Z722 u94 94)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2170,Z3540,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z287,Z1394,Z2363,Z3849⟩,⟨Z587,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u56 (R u53 Z2757 53) 56),Z4041⟩,⟨Z817,(R u56 Z2027 56),Z3194,Z817⟩,⟨Z1182,(R Z2220 u123 123),Z3602,Z1182⟩⟩,⟨⟨Z399,Z1421,Z2435,Z3880⟩,⟨Z614,(R u103 Z1790 103),Z2932,Z4121⟩,⟨Z917,Z2077,(R u63 Z3267 63),Z917⟩,⟨(R (R Z1232 u87 87) u120 120),Z2253,Z3644,(R (R Z1232 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2258,Z3697⟩,⟨(R Z404 u71 71),Z1427,Z2453,Z3885⟩,⟨Z624,(R u98 Z1826 98),Z2948,Z4132⟩,⟨Z951,Z2094,(R u63 (R u56 Z3272 56) 63),Z951⟩⟩,⟨⟨Z159,(R Z1285 u81 81),(R Z2300 u61 61),Z3762⟩,⟨Z471,(R (R Z1470 u31 31) u61 61),(R u53 (R u51 Z2499 51) 53),Z3929⟩,⟨Z671,(R u103 Z1882 103),Z2992,Z671⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3408,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1343,Z2341,Z3830⟩,⟨Z546,Z1515,(R (R (R Z2696 u114 114) u115 115) u120 120),(R (R Z3964 u15 15) u79 79)⟩,⟨Z790,(R u98 Z1948 98),(R Z3094 u59 59),Z790⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),Z3574,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1401,Z2369,Z3861⟩,⟨Z595,(R u98 Z1735 98),(R (R (R Z2802 u114 114) u117 117) u120 120),Z4056⟩,⟨Z822,(R u103 Z2039 103),Z3220,Z822⟩,⟨(R u23 Z1190 23),Z2229,Z3617,(R u23 Z1190 23)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1260 u17 17),Z2265,Z3721⟩,⟨Z429,Z1432,Z2460,(R (R Z3897 u15 15) u79 79)⟩,⟨Z650,(R u98 Z1836 98),(R (R Z2962 u113 113) u123 123),Z4165⟩,⟨Z970,Z2103,Z3318,Z970⟩⟩,⟨⟨Z176,(R u18 Z1296 18),Z2320,Z3786⟩,⟨Z498,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3938⟩,⟨Z704,(R u34 Z1911 34),Z2998,Z704⟩,⟨Z1023,(R u98 Z2152 98),Z3488,Z1023⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1367 u31 31) u59 59),Z2349,Z3835⟩,⟨Z558,Z1618,(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z3971 u15 15) u79 79)⟩,⟨Z794,(R u103 Z1985 103),(R (R Z3118 u123 123) u128 128),Z794⟩,⟨(R u82 Z1115 82),Z2198,Z3579,(R u82 Z1115 82)⟩⟩,⟨⟨Z353,Z1406,Z2375,Z3868⟩,⟨Z600,Z1746,(R u56 Z2878 56),Z4068⟩,⟨(R Z826 u79 79),(R u103 Z2046 103),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z826 u79 79)⟩,⟨(R u56 Z1198 56),Z2235,Z3632,(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1267,Z2269,Z3737⟩,⟨(R u65 Z446 65),Z1438,Z2476,Z3915⟩,⟨Z654,(R u98 Z1840 98),Z2968,Z654⟩,⟨(R u18 Z985 18),(R Z2114 u97 97),Z3325,(R u18 Z985 18)⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3803⟩,⟨Z512,Z1501,(R u56 (R u51 Z2652 51) 56),Z3945⟩,⟨Z719,(R u34 Z1922 34),(R Z3015 u114 114),Z719⟩,⟨(R u53 (R u23 Z1039 23) 53),(R u98 Z2160 98),Z3496,(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨Z281,(R (R Z1390 u95 95) u123 123),Z2359,Z3841⟩,⟨(R Z563 u79 79),(R Z1630 u31 31),Z2753,(R (R Z3980 u15 15) u79 79)⟩,⟨Z814,(R (R u103 (R Z2006 u71 71) 103) u111 111),(R (R Z3122 u123 123) u128 128),Z814⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z2217 u111 111) u123 123),Z3593,(R u23 (R u7 Z1132 7) 23)⟩⟩,⟨⟨Z395,Z1413,(R u63 Z2385 63),Z3876⟩,⟨Z611,(R u103 Z1777 103),(R u56 (R Z2884 u55 55) 56),Z4077⟩,⟨(R u82 Z907 82),Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z907 82)⟩,⟨Z1225,Z2243,Z3639,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1277,Z2275,Z3758⟩,⟨(R u65 Z452 65),Z1444,(R (R Z2484 u111 111) u128 128),(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z666 u79 79),(R u53 Z1860 53),Z2978,(R Z666 u79 79)⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3335,(R u82 Z1000 82)⟩⟩,⟨⟨Z194,(R u82 Z1328 82),Z2330,Z3826⟩,⟨Z528,Z1508,(R u56 Z2665 56),Z3952⟩,⟨(R Z723 u94 94),(R u98 Z1938 98),Z3087,(R Z723 u94 94)⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2171,Z3543,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z288,Z1397,Z2364,Z3854⟩,⟨Z588,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u56 Z2767 56),Z4048⟩,⟨Z818,(R u56 Z2028 56),(R Z3198 u61 61),Z818⟩,⟨(R u23 Z1184 23),(R (R Z2221 u111 111) u123 123),Z3613,(R u23 Z1184 23)⟩⟩,⟨⟨(R Z400 u71 71),Z1423,Z2440,Z3881⟩,⟨Z615,(R (R Z1796 u97 97) u115 115),(R (R Z2933 u59 59) u61 61),Z4122⟩,⟨(R u23 Z922 23),Z2080,(R u63 Z3268 63),(R u23 Z922 23)⟩,⟨(R (R Z1233 u87 87) u120 120),Z2254,Z3651,(R (R Z1233 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1251,Z2259,Z3716⟩,⟨Z405,Z1428,Z2456,Z3886⟩,⟨Z626,(R u98 Z1827 98),(R (R (R Z2959 u113 113) u123 123) u125 125),Z4138⟩,⟨(R (R (R Z965 u81 81) u87 87) u115 115),Z2096,(R u63 (R u56 Z3273 56) 63),(R (R (R Z965 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z172,(R Z1286 u81 81),Z2307,Z3763⟩,⟨Z486,(R (R Z1471 u31 31) u61 61),(R u51 Z2598 51),Z3930⟩,⟨Z697,Z1887,Z2994,Z697⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3437,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u59 59),Z2343,Z3831⟩,⟨Z547,Z1516,(R u53 Z2707 53),(R (R Z3965 u15 15) u79 79)⟩,⟨Z791,(R u98 Z1949 98),(R Z3096 u59 59),Z791⟩,⟨(R u82 Z1108 82),(R Z2194 u59 59),Z3575,(R u82 Z1108 82)⟩⟩,⟨⟨(R u23 (R u7 Z303 7) 23),Z1402,Z2370,Z3862⟩,⟨Z596,(R u98 Z1736 98),(R u56 Z2871 56),Z4062⟩,⟨Z823,(R u103 Z2041 103),(R (R Z3224 u125 125) u128 128),Z823⟩,⟨(R u56 (R u23 Z1191 23) 56),Z2230,Z3618,(R u56 (R u23 Z1191 23) 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1262,Z2266,Z3722⟩,⟨(R u65 Z437 65),Z1433,Z2461,Z3902⟩,⟨Z651,(R u98 Z1837 98),(R (R (R Z2964 u113 113) u123 123) u125 125),Z4166⟩,⟨(R u18 Z972 18),Z2106,Z3319,(R u18 Z972 18)⟩⟩,⟨⟨Z184,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3787⟩,⟨(R Z507 u66 66),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3939⟩,⟨Z710,(R u34 Z1912 34),Z3003,Z710⟩,⟨(R u23 Z1025 23),(R u98 Z2154 98),Z3491,(R u23 Z1025 23)⟩⟩,⟨⟨(R Z244 u71 71),Z1370,Z2356,Z3837⟩,⟨(R Z559 u79 79),Z1623,(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3972 u15 15) u79 79)⟩,⟨Z795,(R u119 (R u103 Z1987 103) 119),(R (R Z3119 u123 123) u128 128),Z795⟩,⟨(R u82 Z1121 82),Z2200,Z3585,(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z360 7),Z1407,Z2377,Z3873⟩,⟨Z601,(R u51 Z1754 51),(R u56 (R Z2880 u55 55) 56),Z4069⟩,⟨(R Z827 u79 79),Z2052,(R (R Z3228 u94 94) u125 125),(R Z827 u79 79)⟩,⟨(R u56 Z1200 56),Z2239,Z3633,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1268,Z2270,Z3739⟩,⟨(R u65 Z447 65),Z1439,Z2479,Z3916⟩,⟨Z663,(R u98 Z1841 98),Z2969,Z663⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3327,(R u82 Z997 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),(R Z2327 u125 125),Z3805⟩,⟨Z516,Z1502,(R u56 (R u51 Z2653 51) 56),Z3946⟩,⟨(R Z720 u94 94),(R u98 Z1932 98),(R Z3016 u114 114),(R Z720 u94 94)⟩,⟨Z1057,(R u98 Z2161 98),Z3536,Z1057⟩⟩,⟨⟨Z282,(R (R Z1392 u95 95) u123 123),Z2361,Z3847⟩,⟨(R Z564 u79 79),(R Z1631 u31 31),(R u56 (R u53 Z2755 53) 56),Z4035⟩,⟨Z815,Z2011,(R Z3123 u128 128),Z815⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z2218 u111 111),Z3594,(R u23 (R u7 Z1135 7) 23)⟩⟩,⟨⟨Z396,Z1414,(R u63 Z2388 63),Z3877⟩,⟨Z612,(R u103 Z1779 103),Z2912,Z4078⟩,⟨(R u82 Z910 82),Z2065,(R u63 Z3265 63),(R u82 Z910 82)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2250,Z3641,(R (R Z1230 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1280,Z2276,Z3759⟩,⟨Z455,Z1446,(R (R Z2485 u111 111) u128 128),Z3923⟩,⟨(R Z667 u79 79),(R u53 Z1872 53),(R Z2989 u50 50),(R Z667 u79 79)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3339,(R u82 Z1007 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u82 Z1329 82),Z2332,Z3827⟩,⟨Z532,Z1510,Z2693,Z3958⟩,⟨Z777,(R u98 Z1942 98),Z3091,Z777⟩,⟨Z1076,Z2175,Z3559,Z1076⟩⟩,⟨⟨Z289,Z1398,Z2365,Z3858⟩,⟨Z590,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u56 Z2768 56),Z4050⟩,⟨Z819,(R u56 Z2030 56),(R Z3199 u61 61),Z819⟩,⟨(R u56 (R u23 Z1186 23) 56),(R (R Z2222 u111 111) u123 123),Z3614,(R u56 (R u23 Z1186 23) 56)⟩⟩,⟨⟨(R Z401 u71 71),Z1424,Z2446,Z3882⟩,⟨Z616,Z1799,(R (R Z2934 u59 59) u61 61),Z4123⟩,⟨(R u51 (R u23 Z924 23) 51),(R Z2089 u33 33),(R u63 (R u56 Z3269 56) 63),(R u51 (R u23 Z924 23) 51)⟩,⟨Z1235,Z2255,Z3665,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
