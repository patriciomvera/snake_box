import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123158187999296) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 133602945179827) (lf 7852433491) (lf 136905775456473)) (node (lf 79724190736521) (lf 136901614297241) (lf 16980353237) (lf 3424567)) (node (lf 990895282651873428) (lf 1441222253865304120) (lf 66528037642281) (lf 3539313)) (node (lf 1384615) (lf 13758980237) (lf 16175177961) (lf 15369207836))) (node (node (node (lf 11208302727) (lf 123159127523406) (lf 11208302727) (lf 11208302727)) (lf 4094107701) (lf 188022394601542) (lf 114852675792886373586534460)) (node (lf 14161240211) (lf 1414163272303001642) (lf 1843297) (lf 3260741)) (node (lf 532497) (lf 1630279) (lf 59930564976683) (lf 3359103)) (node (lf 129204361715851) (lf 999913480378728590) (lf 134706483585203) (lf 15033720928))) (node (node (node (lf 5033287691) (lf 15705350250) (lf 5033287691) (lf 5033287691)) (lf 1396146124410372118) (lf 136903762026649) (lf 8658067521)) (node (lf 100615582834835) (lf 68723839311931) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 1466531) (lf 14564270279) (lf 1941613) (lf 15369109520)) (node (lf 15906349229) (lf 123709085573325) (lf 112434528969722038816768052) (lf 12886327360))) (node (node (node (lf 918828891648401546) (lf 138554572243056) (lf 918828891648401546) (lf 918828891648401546)) (lf 66524816023607) (lf 122060556353690) (lf 3514795)) (node (lf 972878684850651272) (lf 103916399599773) (lf 1612345848116297798) (lf 3457383)) (node (lf 10846928731713944436742) (lf 129206509478091) (lf 130307900154029) (lf 15369175064)) (node (lf 16174817453) (lf 8265082710607389065360) (lf 16712130803) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 128655746220096) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 14564368595) (lf 1121531563521933496)) (node (lf 936828446616682632) (lf 106115288604825) (lf 16980353181) (lf 3277113)) (node (lf 221207) (lf 614467) (lf 132506789404873) (lf 3309941)) (node (lf 1384585) (lf 14832738445) (lf 1990771) (lf 133051376877596))) (node (node (node (lf 13355835527) (lf 133054732320846) (lf 13355835527) (lf 13355835527)) (lf 12148170901) (lf 1777753) (lf 139104127525053)) (node (lf 99516339626131) (lf 103916399648939) (lf 6510288977) (lf 3244363)) (node (lf 4362313753) (lf 5302181895) (lf 1630362445917274154) (lf 3473791)) (node (lf 8633913990596238000266) (lf 53331750412365) (lf 1108019665061036242) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 16643981413) (lf 11476770955) (lf 11476770955)) (lf 100617327796375) (lf 136903761928345) (lf 8657969249)) (node (lf 100065759912070) (lf 68723839311925) (lf 1089997568963535010) (lf 3539287)) (node (lf 1417379) (lf 15638077641) (lf 68726792478797) (lf 133050571571216)) (node (lf 11745419407) (lf 132505178595529) (lf 136905641320661) (lf 1425509))) (node (node (lf 5301723147) (lf 66524816023593) (lf 1810525) (lf 3408159)) (node (lf 3959644171) (lf 139101174472885) (lf 135805189808295) (lf 3342697)) (node (lf 100616656707719) (lf 129206509461643) (lf 139104127393965) (lf 136349643374616)) (node (lf 16174620817) (lf 8855446076609772716176) (lf 16577880247) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 6863008549520194945170) (lf 14832836821) (lf 2072701)) (node (lf 10134659219) (lf 7084382990303170461848) (lf 123709890863261) (lf 3326269)) (node (lf 157231907782670) (lf 11953940565911115726914) (lf 136905372803273) (lf 3424633)) (node (lf 58827831877675) (lf 1504246261309063238) (lf 63228563054643) (lf 1425571))) (node (node (node (lf 7305658333200028598407) (lf 15369764960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16443187381) (lf 8120967257) (lf 139104060407996)) (node (lf 1237015) (lf 846779546229620890) (lf 1013431976714764496) (lf 3490127)) (node (lf 6509764625) (lf 113263121064070) (lf 130307900137643) (lf 85771570872336)) (node (lf 7315365933) (lf 62128917192783) (lf 1108019114164240562) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 1107986675685277846) (lf 14967087307) (lf 3187075)) (node (lf 5973155865) (lf 68723570745373) (lf 860261) (lf 3375457)) (node (lf 1876137) (lf 15638012041) (lf 68726792233005) (lf 10939990040)) (node (lf 16174669997) (lf 132505178595473) (lf 134706483601589) (lf 16107552880))) (node (node (lf 113809185431691) (lf 106115288719541) (lf 53332555702301) (lf 3195173)) (node (lf 10537361547) (lf 139100905971869) (lf 1108013067185733798) (lf 3195245)) (node (lf 127005875364007) (lf 5436448843) (lf 1974385) (lf 11678220316)) (node (lf 1466419) (lf 12470512450370236071954) (lf 66528306077785) (lf 15369453626)))) (node (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 14832803989) (lf 14020102025498824900700)) (node (lf 10403111059) (lf 1531963) (lf 9298167940976408625308) (lf 3547567)) (node (lf 794653) (lf 1745101) (lf 9150634525732254580904) (lf 3375485)) (node (lf 102815948431499) (lf 114912858300615) (lf 1666395090623021106) (lf 12886237248))) (node (node (node (lf 92919001391241) (lf 133055940280416) (lf 92919001391241) (lf 92919001391241)) (lf 31339772796951) (lf 66526963769429) (lf 2015454)) (node (lf 188435) (lf 102816283967642) (lf 123709823844560) (lf 3162451)) (node (lf 352291) (lf 5973352521) (lf 1062978719843958954) (lf 102264245534736)) (node (lf 1548461) (lf 62128917192777) (lf 66528306159669) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 131957099724906) (lf 86321394720907) (lf 86321394720907)) (lf 35737953558581) (lf 14967005339) (lf 3326211)) (node (lf 972861642219094152) (lf 106115557187741) (lf 1908965) (lf 3309923)) (node (lf 1026919682631073954) (lf 58829174300683) (lf 132507057873101) (lf 105563317338136)) (node (lf 12953444497) (lf 132506252353737) (lf 9298276040563618513108) (lf 102266795671606))) (node (node (lf 113811198697611) (lf 106115288719513) (lf 15101305045) (lf 3211559)) (node (lf 1286173) (lf 9298010295745849426076) (lf 62129454243913) (lf 3441009)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 1657395039200706640) (lf 10469531676)) (node (lf 32439284424723) (lf 133055135768722) (lf 13872528070710125199448) (lf 136351925076026))))) (node (node (node (node (node (lf 1138823) (lf 12885729344) (lf 1138823) (lf 1138823)) (lf 102816485367955) (lf 6241853525) (lf 136905641238745)) (node (lf 9731956877) (lf 106115288703129) (lf 14832803997) (lf 3506487)) (node (lf 990895282651873420) (lf 12953559225) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 12416524455) (lf 14832771277) (lf 16175177937) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 15369617486) (lf 13355786375) (lf 13355786375)) (lf 7852204085) (lf 188022394601494) (lf 139104664527069)) (node (lf 14161436819) (lf 1414163272303001626) (lf 53332555800657) (lf 3293509)) (node (lf 794641) (lf 5302198343) (lf 58830516477995) (lf 3383707)) (node (lf 129205167022219) (lf 999913480378695822) (lf 135805995344083) (lf 1876003))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 101717107957927) (lf 136904298930377) (lf 8658034801)) (node (lf 100615582834823) (lf 68723570860085) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 1859747) (lf 15638012103) (lf 68727060930667) (lf 126453501706256)) (node (lf 15906218125) (lf 132505178595533) (lf 112434676543674628493180980) (lf 1425475))) (node (node (node (lf 918828892453707914) (lf 138555109113976) (lf 918828892453707914) (lf 918828892453707914)) (lf 66524279136297) (lf 122060556288154) (lf 3547567)) (node (lf 1269787) (lf 139100906021037) (lf 1612345848116297766) (lf 3506535)) (node (lf 10847144904496058220550) (lf 15772262603) (lf 139104396091597) (lf 126454038577176)) (node (lf 16174653585) (lf 8855378520966094717072) (lf 16712130791) (lf 15369420854)))) (node (node (node (node (lf 1335435) (lf 131954281152576) (lf 1335435) (lf 1335435)) (lf 133603213631667) (lf 14832804051) (lf 1121531563521802424)) (node (lf 1204243) (lf 136902151184553) (lf 139103322218709) (lf 3391803)) (node (lf 221199) (lf 680003) (lf 132506789404841) (lf 3342709)) (node (lf 1908905) (lf 15906480269) (lf 64329148555347) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 16443154611) (lf 6510288981) (lf 139104597410012)) (node (lf 99516339658901) (lf 103916399648923) (lf 12987084341976316444752) (lf 3342667)) (node (lf 6509797401) (lf 127007486189767) (lf 1630361895557480490) (lf 3506559)) (node (lf 1417261) (lf 62127843434573) (lf 1108019665061036210) (lf 15704342563))) (node (node (node (lf 10403045515) (lf 16644874360) (lf 10403045515) (lf 10403045515)) (lf 135801968418967) (lf 1117015867454554312) (lf 8657969217)) (node (lf 100065692762246) (lf 68723839311917) (lf 1089999767986790562) (lf 3244381)) (node (lf 1482915) (lf 14027399305) (lf 68726792478765) (lf 136349106503696)) (node (lf 96218677297294) (lf 114912858284177) (lf 136905641320629) (lf 1876142))) (node (node (lf 5301723143) (lf 66524816023577) (lf 68725987057749) (lf 3490079)) (node (lf 102814874558611) (lf 106115557073053) (lf 1108013067185963206) (lf 3391851)) (node (lf 127005875314855) (lf 15772246155) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 16174817425) (lf 1728595) (lf 16577781943) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 13825065027) (lf 1543626759) (lf 1543626759)) (lf 8929061901273753084066) (lf 16443449557) (lf 68727329366109)) (node (lf 10403094675) (lf 9150449853405433594024) (lf 139103322218653) (lf 3350935)) (node (lf 237593) (lf 1679561) (lf 136905372803241) (lf 3449251)) (node (lf 58827831861259) (lf 1504246261309063182) (lf 1666395641519816786) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 126458870415456) (lf 84122371432583) (lf 84122371432583)) (lf 12685058197) (lf 6510288921) (lf 1139544861982818492)) (node (lf 1677910035) (lf 103366643826858) (lf 123709958095064) (lf 3211601)) (node (lf 6510092313) (lf 126457260597382) (lf 129207851638955) (lf 10939924496)) (node (lf 1417387) (lf 53331750412305) (lf 2007157) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 1107986675685179542) (lf 14832787659) (lf 3195139)) (node (lf 101715094462613) (lf 95507501207548606221221916) (lf 893029) (lf 3490145)) (node (lf 1482925) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 11678187544)) (node (lf 12953444521) (lf 132506252353741) (lf 139104933028053) (lf 16241770610))) (node (node (lf 96216999387271) (lf 101717107974297) (lf 68725987057693) (lf 3309861)) (node (lf 12550643867) (lf 139100905906333) (lf 1108012517094375590) (lf 3285391)) (node (lf 127005338427527) (lf 6241755211) (lf 62129722695761) (lf 100066027552796)) (node (lf 32439284441139) (lf 16309199059) (lf 66528306077753) (lf 126456320278586)))) (node (node (node (node (lf 4765048839) (lf 15704342595) (lf 4765048839) (lf 4765048839)) (lf 3825639475) (lf 9003002018649834406036) (lf 14020102025498824900668)) (node (lf 12013723795) (lf 33539064487979) (lf 1843423) (lf 3178821)) (node (lf 204817) (lf 1876173) (lf 9150666052578913616040) (lf 3391869)) (node (lf 129205167038635) (lf 122609439694991) (lf 135806129692883) (lf 1335363))) (node (node (node (lf 110511187435657) (lf 136354475212896) (lf 110511187435657) (lf 110511187435657)) (lf 30239992635415) (lf 66526963769417) (lf 8658067577)) (node (lf 3691175955) (lf 1548349) (lf 1859683) (lf 3277139)) (node (lf 811043) (lf 7047094345) (lf 129758144315562) (lf 105562780467216)) (node (lf 1417357) (lf 62128917192721) (lf 68727329415221) (lf 16912769148))) (node (node (node (lf 95118293082253) (lf 136355146301546) (lf 95118293082253) (lf 95118293082253)) (lf 66524279136309) (lf 14966939803) (lf 3350935)) (node (lf 972878684850667668) (lf 139101174472891) (lf 1941733) (lf 3342691)) (node (lf 1368103) (lf 12175202411205714526218) (lf 132507057873069) (lf 10201096216)) (node (lf 16174817455) (lf 123709085524113) (lf 9150688575524852891828) (lf 105565330604086))) (node (node (lf 113811198697607) (lf 136902151184567) (lf 15101305037) (lf 3260711)) (node (lf 121508719730837) (lf 9298023808193998979228) (lf 62129454243881) (lf 3457393)) (node (lf 3825541159) (lf 14027432139) (lf 1657395039200673872) (lf 113260167282716)) (node (lf 63225878470707) (lf 1744981) (lf 13872528070710125199416) (lf 138550948364346))))) (node (node (node (node (node (lf 1204359) (lf 15369502784) (lf 1204359) (lf 1204359)) (lf 133603213615283) (lf 7852466261) (lf 136904835801273)) (node (lf 9731956873) (lf 136902151184565) (lf 16980353229) (lf 3522871)) (node (lf 8117414155484147122316) (lf 12953551032) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 15637749927) (lf 15906513101) (lf 16175145169) (lf 128653330300956))) (node (node (node (lf 10134610055) (lf 126457662455886) (lf 10134610055) (lf 10134610055)) (lf 12416622771) (lf 188022394503190) (lf 139104664527037)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 6510321753) (lf 3342661)) (node (lf 794689) (lf 6912811079) (lf 1630362445917470794) (lf 3408255)) (node (lf 6862972516324592599178) (lf 999912930287337614) (lf 135805995344051) (lf 1876131))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 101717107957911) (lf 123709622395033) (lf 8658034785)) (node (lf 83573018345606) (lf 68723570860077) (lf 133606435250403) (lf 3473751)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 62129722712141) (lf 128652524994576)) (node (lf 11745452199) (lf 114912858316945) (lf 112434676557187076642734132) (lf 13825851470))) (node (node (lf 1171471) (lf 66524279136281) (lf 120960373571738) (lf 3383707)) (node (lf 3959660571) (lf 139100906021021) (lf 1612345848116068390) (lf 3211625)) (node (lf 100617059377319) (lf 15772278987) (lf 139104396091565) (lf 131951596797976)) (node (lf 12953395345) (lf 8855446076609906966672) (lf 16712130743) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 133053792796736) (lf 1335443) (lf 1335443)) (lf 133602945163411) (lf 16443416787) (lf 1121531562716496056)) (node (lf 5570224147) (lf 136902151184537) (lf 123709890928797) (lf 3473723)) (node (lf 188431) (lf 811075) (lf 136904835915977) (lf 3252619)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 64329148555315) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 12685090997) (lf 8120901717) (lf 139104597409980)) (node (lf 117108525703317) (lf 103916399583387) (lf 123709890961617) (lf 3359055)) (node (lf 6509797393) (lf 113812943986823) (lf 130307900334283) (lf 3539327)) (node (lf 4094009387) (lf 53331750412361) (lf 1108019665060905138) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 828762948696850582) (lf 1008925627771322520) (lf 8657838145)) (node (lf 1253401) (lf 68723839311901) (lf 1876069) (lf 3342685)) (node (lf 1417385) (lf 15638143177) (lf 68727060930637) (lf 138548129792016)) (node (lf 12953444525) (lf 132506252353743) (lf 139104664576213) (lf 15436464230))) (node (node (lf 9961593089371192508422) (lf 66524279021593) (lf 53332555767837) (lf 3522847)) (node (lf 10537361555) (lf 139101174472877) (lf 1108013067185963174) (lf 3457387)) (node (lf 127004935774343) (lf 1053955576194228362) (lf 9298226494919463764140) (lf 10469269532)) (node (lf 1080959579624636560) (lf 7718215763) (lf 1117028513516142774) (lf 105565599039546)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 8929043885775664726162) (lf 14564368533) (lf 68727329366077)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 139103053717661) (lf 3375425)) (node (lf 237585) (lf 1745097) (lf 136904835670185) (lf 3187075)) (node (lf 102816082665643) (lf 1504246261309030414) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 92919001325703) (lf 128657893703776) (lf 92919001325703) (lf 92919001325703)) (lf 16443220149) (lf 8120901705) (lf 3129472)) (node (lf 204823) (lf 103366643826842) (lf 123709958095056) (lf 3244369)) (node (lf 6510092305) (lf 1646665) (lf 129758144512202) (lf 11678122000)) (node (lf 12684992683) (lf 62127843434513) (lf 68727597867123) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 1107986125593821334) (lf 14832722075) (lf 3227907)) (node (lf 119309428007061) (lf 106115557187765) (lf 958565) (lf 3514795)) (node (lf 1876141) (lf 1663051) (lf 110016824881924623227781164) (lf 100065759117336)) (node (lf 11745435793) (lf 123709085556881) (lf 139104933028021) (lf 16644423800))) (node (node (lf 113809185431687) (lf 136901614297269) (lf 12839366271999003951132) (lf 3326245)) (node (lf 12550627475) (lf 7084401006900703232156) (lf 1908841) (lf 3375473)) (node (lf 127005875298439) (lf 7315497035) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 63225610018867) (lf 14295916691) (lf 66528305946681) (lf 128655343566906)))) (node (node (node (node (lf 9597689991) (lf 16107044931) (lf 9597689991) (lf 9597689991)) (lf 4094074931) (lf 5973368903) (lf 14020102025498824769596)) (node (lf 14161207443) (lf 33539064487963) (lf 15101321423) (lf 3195205)) (node (lf 532505) (lf 1876181) (lf 1925227) (lf 3416479)) (node (lf 102816082649227) (lf 999913480378728646) (lf 135806129692851) (lf 13825761358))) (node (node (node (lf 900812294115631238) (lf 138553498501216) (lf 900812294115631238) (lf 900812294115631238)) (lf 1396146674501828630) (lf 136904298930389) (lf 8658067569)) (node (lf 188423) (lf 35738222026797) (lf 63229100089443) (lf 3342675)) (node (lf 1368227) (lf 7047159881) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 1941677) (lf 101553310987325458780586000) (lf 68727597867093) (lf 12215238710))) (node (node (node (lf 112710479126669) (lf 133057014022256) (lf 112710479126669) (lf 112710479126669)) (lf 35737953558569) (lf 14161633435) (lf 3449251)) (node (lf 7969822186296669536392) (lf 103916399665309) (lf 2007269) (lf 3359079)) (node (lf 56628540153895) (lf 12175328511995280900106) (lf 139104127639757) (lf 113259898847256)) (node (lf 16174669969) (lf 132505178546321) (lf 9298262528114529304756) (lf 12214362166))) (node (node (lf 783705509597364358) (lf 101717107875993) (lf 16980386013) (lf 3309863)) (node (lf 846763051944411276) (lf 1581121) (lf 66527500755017) (lf 3482023)) (node (lf 7046766631) (lf 14832738507) (lf 13577380161132188991568) (lf 123155772080156)) (node (lf 102816619602099) (lf 5973385299) (lf 13872528070710125068344) (lf 12885450816))))) (node (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 133602810945683) (lf 7852499029) (lf 1121531563521933528)) (node (lf 14026940557) (lf 136901614280857) (lf 14832738461) (lf 3211577)) (node (lf 990895282651824268) (lf 581699) (lf 136905372803303) (lf 3195253)) (node (lf 1515689) (lf 15906611405) (lf 132506990739664) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 131955220676686) (lf 11208351879) (lf 11208351879)) (lf 12685058227) (lf 188021991850006) (lf 139104664395965)) (node (lf 86321931657363) (lf 1414162721943142426) (lf 6510321745) (lf 3162443)) (node (lf 1946361873) (lf 6912860231) (lf 1630362445917470762) (lf 3441023)) (node (lf 8633859947400709554314) (lf 1712209) (lf 135805995212979) (lf 15435874339))) (node (node (node (lf 10403029131) (lf 16242221170) (lf 10403029131) (lf 10403029131)) (lf 135802102669491) (lf 136904298930329) (lf 8658034753)) (node (lf 100065759912082) (lf 68723570860061) (lf 1053968771944571042) (lf 3490135)) (node (lf 1384611) (lf 14564335817) (lf 62129722712109) (lf 131951059927056)) (node (lf 11745452175) (lf 123709085573321) (lf 139104933028083) (lf 15033811040))) (node (node (lf 5301739535) (lf 66524816023605) (lf 122059885199514) (lf 3244303)) (node (lf 3959644179) (lf 106115557138589) (lf 1612345298024710182) (lf 3309929)) (node (lf 127005338443943) (lf 13893197963) (lf 132507057627309) (lf 133051108442136)) (node (lf 16174817449) (lf 8855446076609906933904) (lf 16577880295) (lf 131953610063926)))) (node (node (node (node (lf 89070240874630) (lf 136352327729216) (lf 89070240874630) (lf 89070240874630)) (lf 133603213598867) (lf 14295916693) (lf 1121530463204868280)) (node (lf 5570453523) (lf 136901614182553) (lf 139103322218701) (lf 3522875)) (node (lf 1812127759) (lf 696397) (lf 136904835915945) (lf 3375481)) (node (lf 1400875) (lf 1695823) (lf 64329148424243) (lf 1425443))) (node (node (node (lf 13356032135) (lf 15033213024) (lf 13356032135) (lf 13356032135)) (lf 12416622741) (lf 6510288969) (lf 139104597278908)) (node (lf 954862087519248530) (lf 102816351084699) (lf 1013431976714764496) (lf 3457359)) (node (lf 6510092317) (lf 127007486173319) (lf 130307900334251) (lf 83572547584016)) (node (lf 7315234859) (lf 62127843434569) (lf 1099011914909499570) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 1107986675685277862) (lf 14967087315) (lf 3162371)) (node (lf 3825410071) (lf 68723570810909) (lf 827491) (lf 3318163)) (node (lf 1482921) (lf 14564270217) (lf 68727060930605) (lf 85772107743256)) (node (lf 11745468561) (lf 123709085573265) (lf 139104664576181) (lf 15704899690))) (node (node (lf 96216999387275) (lf 94300641436780481642561560) (lf 68725987057741) (lf 3178789)) (node (lf 102814874558603) (lf 139101174472861) (lf 1044962122311188646) (lf 3178861)) (node (lf 100617059360903) (lf 1679437) (lf 9298240007367613317292) (lf 10940022812)) (node (lf 1080969475229286544) (lf 7718199315) (lf 2039929) (lf 123157785346106)))) (node (node (node (node (lf 4764852231) (lf 1876035) (lf 4764852231) (lf 4764852231)) (lf 8929061900174174208146) (lf 16443482325) (lf 68726792364093)) (node (lf 14161191059) (lf 9150449853405299277976) (lf 139103053652125) (lf 3522881)) (node (lf 532509) (lf 1876169) (lf 8855486620552901755048) (lf 3219847)) (node (lf 129204361732267) (lf 1504245711217672206) (lf 1666395641519685682) (lf 12885426211))) (node (node (node (lf 110511187370119) (lf 131956428636256) (lf 110511187370119) (lf 110511187370119)) (lf 1499191) (lf 8120901657) (lf 2023647)) (node (lf 3691192343) (lf 103366643761306) (lf 123709958062288) (lf 3342673)) (node (lf 319523) (lf 5973286983) (lf 129758144512170) (lf 100065222246416)) (node (lf 15906218155) (lf 62128917192781) (lf 66528306159701) (lf 16644333688))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1515577) (lf 14967005387) (lf 3293443)) (node (lf 828746454143238280) (lf 106115557187757) (lf 1876195) (lf 3162467)) (node (lf 1876149) (lf 58829174317131) (lf 139104396091627) (lf 102264782405656)) (node (lf 16174669993) (lf 132505178579089) (lf 136905641074869) (lf 16912859260))) (node (node (lf 113811198713999) (lf 106115288719529) (lf 12839492372788570325020) (lf 3162407)) (node (lf 12550627467) (lf 9298023808194401697964) (lf 66528037642343) (lf 3408241)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1657395039200706664) (lf 105563585773596)) (node (lf 63225878454323) (lf 16309182611) (lf 66527500640313) (lf 131953878499386)))) (node (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 7852171315) (lf 5973270551) (lf 14020102025498287898684)) (node (lf 12013756563) (lf 33539064422427) (lf 1827023) (lf 3227973)) (node (lf 794649) (lf 125358554317000) (lf 59930565173323) (lf 3441021)) (node (lf 129205167055019) (lf 936862535504150670) (lf 134706483716275) (lf 15033172003))) (node (node (node (lf 2885804043) (lf 15436914790) (lf 2885804043) (lf 2885804043)) (lf 1396146674501730326) (lf 123709622493337) (lf 8658067553)) (node (lf 450583) (lf 35738222026781) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 1400995) (lf 14027399367) (lf 129207784521898) (lf 123154966773776)) (node (lf 12684992653) (lf 101553901350691461164236816) (lf 68727597867061) (lf 12483674170))) (node (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (lf 35737953558553) (lf 122060556353738) (lf 3482023)) (node (lf 972878684850667656) (lf 139100906021045) (lf 1892455) (lf 3424615)) (node (lf 56628540137479) (lf 13893214411) (lf 139104127639725) (lf 123155503644696)) (node (lf 12953428113) (lf 132506252353681) (lf 9298276040562678857908) (lf 113261912113206))) (node (node (lf 927820697673220230) (lf 136901614297257) (lf 15101304989) (lf 3359031)) (node (lf 990878240020267148) (lf 4362575929) (lf 66528037642313) (lf 3506545)) (node (lf 7046897705) (lf 15906480331) (lf 132507057856721) (lf 10469810204)) (node (lf 100617462112403) (lf 6241820755) (lf 13872528070709319761976) (lf 113262583201856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1382432c3b10721 0x138a433c307061a 0xc7a434c1370276 0xcfc1d0486b868e) (w 0x1c8c36e486d874a 0x20cc27b883a90df 0x21ce1e283a090e3 0x1c4234bc6630d2d)) (q (w 0x1c4c37c48758e26 0x13aa388c7110df3 0x13dc2fc4877898a 0x1994390863490f3) (w 0x21ee391870e8ccb 0x1b4443ec7230e41 0x21bc387487f8c6a 0x21be27b887909c2))) (q (q (w 0x51435186cf0ce5 0x197c37048818622 0x1c3a442c4e71107 0x221e31a887d90fa) (w 0x21ec33f488990f2 0x22361b2845e9117 0x21aa447c1850a35 0x1c8c37a489186f6)) (q (w 0x18d42bd87211127 0xf141e5831e912b 0x2266331866c912f 0x94a44dc19f0395) (w 0x18d244ec0c302de 0x198c396489f8e56 0x19b633688a18c6a 0x15ea451c2bf0f0d)))) (q (q (q (w 0x48439f48a589ee 0x83c00748a7824a 0xb0418048a98282 0x22b611885de9157) (w 0x18ec2df82c30c35 0x15d444986dc915f 0x17fc38885769163 0x1c4631d854309ee)) (q (w 0x161a459c2250421 0x102444848b58aae 0x118c23084b3096a 0x1c3434f48b78936) (w 0x11d418886cb1173 0x22f60b884ec9177 0x1f6c40385e50a0e 0x22fe407880b0f82))) (q (q (w 0x35a460c2e50569 0x1b5436948c384fa 0x231e37e86ae918b 0x1ac2464c3d9096d) (w 0x197434046b18daa 0x3b4078800e8cbb 0x19a438e868a8d03 0x1fbc172883c8cd3)) (q (w 0x1fb432687ee8d17 0x2336320883c9197 0x3a467c7bb001d 0x1e8400747998f32) (w 0x1e563ca800e8f43 0x234618281b905f1 0x122c469c3c7063d 0x235625984b7091e))))) (q (q (q (q (w 0x18d2469c47b11a5 0xf0425a48d78e4e 0x111421f831f091e 0x1a1246cc49d11aa) (w 0x122c18f48a19142 0x6f431848db891e 0x118a46fc2ed11bb 0xc7a470c48506be)) (q (w 0x1e9400748e38782 0x19fa472c31f0f4b 0x1374315467f8e46 0x117c44888e789b6) (w 0x23a624d847d096a 0x1afa475c7130d85 0xe1431548ed8e46 0x3a477c31f0bb6))) (q (q (w 0x5c412a47938f26 0x23ce242831e91e3 0x23d63f084310fd1 0x1c6a47bc8ed0da1) (w 0x198433548f98e3a 0x19ae0c281588cc3 0x1f8440082611075 0x1a1c38b867091f7)) (q (w 0x7340ac4687828a 0x21343dd87d711fb 0x23fc0e987d691ff 0x240634d831091ff) (w 0x240e26d84dd0c59 0x1eee42687bb02b1 0x196e0a2865b0ce9 0x72a33ac5e90c71)))) (q (q (q (w 0x90c00789058096 0x65415b82b3013e 0x23f60e988fc8487 0x183426e85cb0cd5) (w 0x16aa335c13d0c16 0x144159490789ba 0x242e47584249213 0x14da486c5c70b55)) (q (w 0x127431c490f898a 0x244e39186ac9223 0x2456320863b101d 0x245e321864b101d) (w 0x246632186491075 0x246e4008645101d 0x246c32686471075 0x4f40a0824e9237))) (q (q (w 0x106407d80ae923b 0x89c12744198466 0x10660488418923f 0x24740b8891f11f9) (w 0x24760b884f091fb 0x1e3248fc1710395 0x1f5a15fc2c1057e 0x1392490c771059a)) (q (w 0x241415b492389ee 0x1e440074905833a 0x1e763ce800e924b 0x3fa493c4bd1069) (w 0x1b543954929890e 0x20dc322885e8e57 0x7f415949199232 0x1374304492b85aa)))))) (q (q (q (q (q (w 0xc74225492d89b2 0x824128492f862e 0x197c37d49318182 0x24ce21887d48cbf) (w 0x24d60da81c10a75 0x24de18a831907d1 0x1c1249cc32f0745 0xdf41b647058e26)) (q (w 0x15b249dc46108ce 0x8b415a493d89b6 0x1c54327493f844a 0x250e2db85fc9283) (w 0xf2381c71d0e05 0x193c0004945869e 0xcfc199464f8ca2 0x1bde47c86f68ca3))) (q (q (w 0xe824a3c02d0745 0x6a2328c3a50ca2 0x72a4a4c1cb0366 0x25244a5c13d027e) (w 0x97c13087689293 0x1ef413087c0929b 0x254602a8466929f 0x1a3a4a9c3c9063d)) (q (w 0x16d430e46638cc6 0x138425d853492ab 0x50c26b84c892af 0x144029853e92b3) (w 0x25761b283a492b7 0x257e026804f0a7d 0x15ec449c8930d59 0x178c2f084c892c3)))) (q (q (q (w 0x17a42f584c892c7 0x23ce24088f28993 0x104c2ed496588be 0x1bb637e86ec92cf) (w 0x8d4315468d8d1a 0xac0bc49698c62 0x72a4b5c1cb0302 0x252c3c8496d80a2)) (q (w 0x1c74375496f801e 0x25c61f9845e8dd7 0xfe24b9c6370902 0xf241d14975881a) (w 0x25e633182a092ef 0x1ae24bdc5410b0d 0x1a9a35cc69b0e2a 0xd6c34d897d8e2a))) (q (q (w 0x16d4416435b8622 0x234e23c88d292ff 0x260631b84b3096e 0x187a4c1c3cd095d) (w 0x99440749858a86 0x26262a18578930f 0xc7a4c5c7130dbd 0x104418f498d88f6)) (q (w 0x264623d845e931f 0x7ba43dc87b0d59 0x62c28c499382a6 0x110c18f45198b0e) (w 0x183411885dc932b 0x11e44c649978c0e 0x266621b85fc931b 0x266e40384bd1011))))) (q (q (q (q (w 0x18324cec5b30c0d 0x63428b499f89ea 0x18324d0c6070c16 0x5dc27649a38316) (w 0x238e1e388e2934b 0x1a6a3a8c751001d 0x250618880011282 0x269e31382350bbd)) (q (w 0xa520a3c147001d 0xc7a14ac305030e 0xe0c25949a987b2 0x82c15c49ab896e) (w 0x12d41a384b2935b 0x26c6209862a935f 0x131a4d9c40908bd 0x193440844c789ae))) (q (q (w 0xd0419849b58c7e 0x26e636a86fe936f 0x26ee10585e904a9 0x18ba4dec3650739) (w 0x63430549bf88fa 0xdf423049c18c0e 0x82c2d849c388ce 0x271e0ff8250938b)) (q (w 0x17f24e4c3d50969 0x16d44e5c63510fa 0xd2419f84f0939b 0x117c029836c939f) (w 0x7040ac49d188c2 0x182c4e0862b045a 0x8ac2d085da93a7 0x15b61c3856c93ab)))) (q (q (q (w 0x16a427a85b30bf1 0x150c29249d789d6 0xc4445c86b493b3 0x13ec0b043bd877a) (w 0x18d227dc4e709c2 0x22e637e86b58e52 0x178c30449db8dc2 0x111421f831e93bb)) (q (w 0x265621e899493bf 0x15b24d4c3d31351 0xaca2b6c587037a 0x1d3a4f0c22b046a) (w 0x72a4f1c72f022a 0x12c1d049e58302 0x26e4369405380a6 0x13e41dc85749373))) (q (q (w 0x5642ad851a93cf 0x14fa4f4c5d10b92 0xba42b749eb86d6 0xc1449a81eb02b2) (w 0x27be450823c93db 0xe5c4f8c8b90d5d 0x27d62ab87d693e7 0x2684112855b02b1)) (q (w 0x18dc4fbc60b1382 0x182412b823c93f3 0x1a0c37184e109ea 0x27ee21286c70daa) (w 0x18ec4fac9f50fa1 0x4643b849fd8c86 0x11943e3848313ff 0x18fc4fa4a018936))))))) (q (q (q (q (q (q (w 0x2dc4fd49f58c92 0x464340877093f7 0x126c3e34a038f22 0x28065008a03140b) (w 0x13b2501c05900ad 0x7944f64a078a16 0x282e17783049413 0x1f1a506c11f0ea5)) (q (w 0x16b44fc899513ea 0x27d64fe87d50b92 0x1c74507c7250c69 0x284e30d8a118e36) (w 0x280250ac1050ee1 0x1cac3634a1786d6 0x2866212872b8c6a 0x1e444fa4a1b864e))) (q (q (w 0x27d631b83190f96 0x1c9c49980bf1215 0x1f34193890b8c6a 0x3c10687bd143b) (w 0x126c3e387c50f22 0x17243ea89fd093e 0x18dc29685a90b62 0x27a250bca171402)) (q (w 0xcc427584f3030a 0x14b42d4849f142e 0x18dc3e587911402 0x1f0413d8a089403) (w 0x1e4409881330e6a 0x1ef2504c7c70f96 0x1f141938a0913f6 0x26542208753093e)))) (q (q (q (w 0x12ec0f889f90852 0x1e442e485a90b5a 0x1f3431b83190f96 0x27ee508861893f3) (w 0x28260b4827d04a5 0x30c504827913d9 0x4943a987350f82 0xc124f6c11f0246)) (q (w 0x1c743924a0985b2 0x1a94188471b8e36 0x156c0b481588d4b 0x95c3e880b104a6) (w 0x1b0c2fe8879084a 0x1c9c39187130e1e 0x16cc2e886350e42 0x1ef238ec7cb0f22))) (q (q (w 0xc643e5879113da 0x2fc50c47258c6e 0xc9c499872513db 0x27e424f8a050f8a) (w 0x1f52392c7cd1402 0x1c762d485c90e3a 0x253c23982d90ee1 0x1c3c38c85fd0c42)) (q (w 0x109415d86bf0e46 0x1ef410880bf056e 0x1f1419389330e3a 0x126c24f845b0f8e) (w 0x17242e687d50fae 0x16a42d885b30ba2 0x1f34392852d0a62 0x1431b85410f22))))) (q (q (q (q (w 0x5b450346219402 0x13b20b6c1590ade 0x27a4275871d805e 0x17442e6816d029a) (w 0x5b618c84c50b52 0x28040b689f50c41 0x5b63e587910c6e 0x1382310c4bb0a7d)) (q (w 0x1c963e884f713b6 0x18824edc16d0c71 0x22c42704621836e 0x27a62f086389163) (w 0x15d437dc8b90df5 0x1f1c21e89f69173 0x13dc1d888b093eb 0x27e636a86c693ef))) (q (q (w 0x187a500c06b0221 0x22a238dc6350e36 0x240d241a38346 0xe9c1c84a078422) (w 0x287e19389ec942f 0xa9c510c6630e59 0x4643e34a238c6a 0x117c34084790ee2)) (q (w 0x1a060b6879108ce 0x27ba342c6990d09 0x1dc2512c0b704ca 0xb1c38d4a27858e) (w 0x1dc42d788a90f7e 0x28a62348483082e 0x24cc515c4b30f8d 0x28a44f68a2d8852)))) (q (q (q (w 0x118404f85ae9453 0x28a43eb84810b9a 0xdac3e2800f064e 0x17a42f087bd06ca) (w 0x1e44340852d13b6 0x12063e6816d0a82 0xe72340c1250f81 0x12aa514c3a10052)) (q (w 0x28c61d38a2f90fe 0x1d41d283211161 0x13dc51483a707d2 0x1f1419389f69467) (w 0x28ce3e387d11466 0x28d621286fd0d89 0xd943e28a1d1455 0x1ef4209841708be))) (q (q (w 0x12aa50ec5e10bd2 0x28a24dcc5751372 0x18842b74a2b879a 0x1f342a087cb1466) (w 0x28ce15781a48c43 0x1efa51bc5a50a7e 0x1c6c15d82c70566 0x156c51b85af0a5e)) (q (w 0x11e43eb87710c42 0x117c4b984690906 0xc642a0879108ce 0x28742f087d50006) (w 0x14be0b6848113b6 0xec443288930ae9 0x25ce1d384b48c43 0x1afc39186f50aea)))))) (q (q (q (q (q (w 0x28e621484b2946f 0x28e405f8a370849 0x13dc31087c708f2 0x17a43de85410fa2) (w 0x1f1419385e10faa 0x242e48587bc8c43 0x1a0c11e81e7129d 0x2fc21286c70daa)) (q (w 0x1f2c3c8820502b2 0x1d4a51bc1f10f7a 0x8a4512841b087e 0x11e451c8a370422) (w 0x18842ad890b0f8e 0x16bc3e281f1064e 0x14bc1aa852d06ca 0x17843de87d5143a))) (q (q (w 0x120400289db0bd2 0x5b60b687910f9a 0x5b60b685e713b5 0x268432489950f8d) (w 0x27d2240c7cb0fa2 0x12042ab87d70c7e 0x17242d485ad098a 0x5b44fe87d50bc2)) (q (w 0x5b63e587910632 0xcce1ce8a290665 0x14b6017802d04a5 0x1b82297c27f0c19) (w 0x2c42738429146a 0x93c128815b0cd6 0x18862e5815904fe 0x14fc335c0511465)))) (q (q (q (w 0x262c27046e18b62 0x276e31a84f50e4e 0x27b43de82810c12 0x167c4d08429089a) (w 0x1f343e8863d0f96 0x13d445849f58976 0x1d4c147860d1163 0x1ef44f684290866)) (q (w 0x16b42e5862102b2 0x12ec4fb87d513ea 0x1f1419383b10dc2 0x119424d849f0f8e) (w 0xdfc2a0879108be 0x1f4431e8561070e 0x15643e6855d0fae 0x1b863e5816d063e))) (q (q (w 0xdfc370863708bd 0x1f2c0b6831f070e 0x5ac0d18a068dc3 0x143c27584ed005e) (w 0x14fc11581590bbe 0x13142f385a90b62 0xdfc2ae85610dc2 0x1f2c3c8816d063e)) (q (w 0x68e091873482db 0x1afc39186f50af1 0x22c2370c3b10842 0xa3c36c860d0986) (w 0x172c35181590d9e 0x10ac4d087530622 0x1a6a458c42f0866 0x130c18886d70e2a))))) (q (q (q (q (w 0x21e427083af0b7a 0x1bd438786e30aea 0x1afc36387230daa 0x1b1e19384f70842) (w 0x24ca36bc49f0c71 0xc9c37084291162 0x158436b87c50762 0x1e443c787c306de)) (q (w 0x14742c487cb0f92 0x1f340b683eb0a82 0xc7a371c7d10c92 0x1f2c37188b187e6) (w 0x13dc27046e382da 0x1b0c37c85749343 0xc9c36384210756 0x61c12946c389ee))) (q (q (w 0x18e43718a048d8f 0x1f040f587348dc7 0x281e09281230df3 0x22c250ec72b0841) (w 0x1f2c3718a338ab2 0x60c30646e382da 0x56251ac50f09da 0x10342e5831f0ac2)) (q (w 0x131451a860b146f 0x28f60b584ec9477 0x28fe2e582010b55 0x102420589d30c5d) (w 0x274e2ae85c7063e 0x158429f866b08c5 0xfcc18f837f070e 0x1a7c188466b898a)))) (q (q (q (w 0x290605f823c8d3f 0x16ac11482271429 0x26e451b815908e6 0xc8427584f50a1e) (w 0x13141f585410dc2 0x5b44e987d70dc6 0x26e61d887910f96 0x28ec3a9828702b1)) (q (w 0x26e42148433146a 0x1f1c3e285610716 0x113c24d849f063e 0x1e4431c845907e6) (w 0x1b8c262816d0f96 0xbc19849b98fa2 0x13d450ac4eb09da 0x28de19784f2946b))) (q (q (w 0x223e275888f09e5 0x3c2fc8a291469 0x118c2d580510b66 0xe141c383f70cd6) (w 0xfcc18f837f0a7e 0x1b843e24a35898a 0x1c8c3878a35093e 0x1e4449984210d7e)) (q (w 0x1f440b683eb0a82 0x26e444783210faa 0x1afe3e586e3098a 0x1c72370c2350569) (w 0x1440a7800f0a36 0x16ac29f84630bbe 0x19ac1bf855d070e 0xfcc1fb849b063e)))))))) (q (q (q (q (q (q (q (w 0x26e444786bf0f8e 0x13140b687cb0f22 0x141c303466b8dc6 0x1f2c519866a8d7f) (w 0x1034303466b82da 0x15642838995063e 0x18f431f87d10f8e 0x27f43ea89d30fae)) (q (w 0x1f2c3c886e30cd6 0x28b4361466b82da 0xe1419987d70f8a 0x1f0c1bf855d070e) (w 0x150428e87c90f1e 0x1f443ea89fd0f9a 0xfac2c487cb1162 0x17842f3816d0c6e))) (q (q (w 0x2fc211466b8cd6 0x5b4519866a8d87 0x171c315416d8f96 0x1b8e1aa853a8cd7) (w 0x19aa38ec27b0f81 0x19243eb87c711b6 0xcca4dcc7cb0c7a 0x274e18f88e306c2)) (q (w 0x139a4c8c3631321 0x19f426184fb002a 0xc4435186cf0db2 0x12ac1ca842f0856) (w 0x1bf436886df0d5e 0x1c9c39487230e26 0x1f243c787c30e42 0x145a27dc3b1064e)))) (q (q (q (w 0x12ec2704721830a 0x28b605a875293fb 0xe54353804106b9 0x1a6c357871510ca) (w 0x10ac39483110dfa 0xec44f68635085e 0x109447b84aa8d37 0x1f243e1869a8d4f)) (q (w 0x1f440b689b90a3a 0x16b234dc7cd064e 0x1886105819b0c42 0xa9412782c10e39) (w 0x139c07189f502b6 0x11a434786df08ca 0x1c9c27d86990e26 0x18843df86350e5a))) (q (q (w 0x63c193869b0f7a 0x14d429d87c50976 0x126c1b1849f0f8e 0xdbc28e85890f22) (w 0x1f444dc87cb063e 0x13ee31c87cd02da 0x1f5c310c8f30cd5 0x13ee3e5816d09f6)) (q (w 0x15ea347c6a30621 0x12ac36986d50dfe 0x1a661d884f70c86 0x1a6e31a887d0bfd) (w 0x16a42d8822b0bbd 0x12ac234862a8d47 0x1b742d987230da2 0x13dc32184e110de))))) (q (q (q (q (w 0x1b4e3e883b10f9a 0x13dc32186f50af5 0xec427086dd0e46 0x14d43e284bb064e) (w 0x126c1b1849f0f8e 0x13ec3ea84f70c72 0xc7c3e6816d0fa2 0x5f428244fb8f96)) (q (w 0x562282c4e109ce 0x89c49a85870a26 0x16b4316837d0706 0xc1236ac5c70cd6) (w 0x172c14285ad044e 0x161a36ec1e102b2 0xf5c0d146df93b6 0xc9c31f86df0dff))) (q (q (w 0x126c24f87c70f8a 0x1e4436a87d70c72 0xd8c29a84bb0f96 0x1ae635c83108dab) (w 0x126c28c86ff0f8d 0xc7c27d86d50c72 0x13ee3e6816d0f96 0x18d236ac0f708cd)) (q (w 0x270436e46df9442 0x19043e387c1132a 0xc643e587910c7e 0xbb43e046dd8b92) (w 0x1f1c4e081590c9a 0x18b42458411044e 0x120436e87d70cd6 0x16b418c87cb0f22)))) (q (q (q (w 0x110450644818b92 0x1b744ed86068dbb 0x127c3e387c5064e 0x12ec31c84810936) (w 0x1f340b685c90b52 0x22243e8448189f6 0x1bfe39287cc8dbb 0x21e236ec6dd0f99)) (q (w 0x106a389c86510f6 0x1b7c151441b815a 0x27dc309886e8dbf 0x12c234cc3270d32) (w 0x122c315471d874e 0x1f5c3e385cd0e4b 0xe52393c63b0c8a 0xe9c39a86af00ce))) (q (q (w 0x1ca428c83df0dfa 0x1c9c3e586350dfe 0x1b4c3eb46af8faa 0x12ec39387d10d32) (w 0x1b4e3e683270b52 0x1b4a37ec62b0fad 0x1abc3e38933140e 0x1f543e687c5064e)) (q (w 0x18e424f85a90976 0x1abe0b684fb0902 0x1f14369c3270dfd 0x12ec1aa85348e53) (w 0x1a6619386990e26 0xf840f481e302b1 0x1f1434c87d10a32 0x24cc3e687cb0f22)))))) (q (q (q (q (q (w 0x17343eb849b0f8e 0x18e435785b30ba2 0x13ec18c87d50e4e 0x18e424f848102da) (w 0x11e451c8a1e8903 0x1f142f487bd0c6e 0x12da27dc7cd0902 0x18dc34cc4b50822)) (q (w 0x13ec23c888c8d5f 0xad227dc4810c6e 0xc9c485471385b2 0x21be2f487cd0bc2) (w 0xd942348a310665 0x18dc43787c5111a 0x178427d87c71266 0x287c3e644fb8902))) (q (q (w 0x21ee46d862a90df 0x1ca243ec9a90a31 0x117c25d83830666 0x1ca63e683630a6a) (w 0x14641bd838308bd 0x1f2c27d831f0e52 0x17843ea863702da 0xc9c43244fb8902)) (q (w 0x1f4443e87c68e53 0x13ec32186450e4e 0x1f2c24085e10faa 0x146c4d2448182da) (w 0x3c0d2820d029a 0x18e227dc32f1152 0x12744c147278936 0x23de2f3872690fb)))) (q (q (q (w 0x1202485c363063d 0x13d42fc493591ee 0x1c3c3ea8a151266 0x1f1443286ad0e46) (w 0x223c19087d106aa 0x1e4444784fb0f96 0x13ee02a85e70f96 0x562356c5e70c71)) (q (w 0x1f2c50a850b0366 0x172427d87910456 0x16c42d485b30f8e 0x14d448783650bce) (w 0x24d4240816d098a 0x131429a87cb1216 0x1f5a27dc48102da 0x191431f87d50b8e))) (q (q (w 0x16a427d88f70f8e 0x120624084c50bce 0x13ee128802b049d 0x1c8e4dc86430fa9) (w 0x131a3c8c0670e69 0x50410b44c78286 0x5de09e8176842f 0x176a2ecc4dd0bb1)) (q (w 0x13742ee45db89ba 0x132e0a184ca8bbb 0x69210ac1410429 0x4fc0d441a5827e) (w 0x69e09f81a68353 0x84a0bcc13d02f1 0x50410842138282 0x22b626e88ac8423))))) (q (q (q (q (w 0x15aa2efc4dd0bbd 0x136428b456b89b6 0x146e26c851a8a2f 0x23822b7c4db0add) (w 0x50445948e1893e 0x23de2f5891c9167 0x258a485c4dd12cd 0x50c264491d8286)) (q (w 0x24d62f489c48993 0x269a4b1c4dd13a9 0x178c35f4967882e 0x21e632188788d7f) (w 0x170a281c4d10a05 0xc241ae45c389aa 0x171626a85c486bb 0x5822e0c4d50b81))) (q (q (w 0x134c2aa4161826e 0x154e26985528aab 0x58a1f8c30b07e1 0x4ec2604163826e) (w 0x12fe09d84be8983 0x28aa261c13b0985 0x127c4464983893a 0x235624e88d4911b)) (q (w 0x23f24a5c94b12d5 0x123425948fd8606 0x90e0a4824292d7 0x2477c8e711dd) (w 0x196400046578cae 0x194e32980008cb3 0x512000c6550001 0x19c40a246558cde)))) (q (q (q (w 0x51633981448cdf 0xc42338c69d0621 0x1cb431a43118d42 0x19ce38a86768c6b) (w 0x1c1a33bc7170de1 0x1c5c329469d8e2e 0x19be38b866e8ca7 0x2338c7170ce1)) (q (w 0x1c3434f40018e1a 0x19ee379867a8d3f 0x195a188c6f30621 0x1b3c34746578d9e) (w 0x1a4634986908d1f 0x3a32cc6930cb1 0x52c007413d827a 0x50e0a1800e8297))) (q (q (w 0x3a09fc13f001d 0x52400741418282 0x1a4e3cd800e8293 0x3a350c7a9001d) (w 0x1ec400746cf8f66 0x1bce3b7800e8de3 0x3a383c7b7001d 0x1ccc007470d8f5a)) (q (w 0x1e0038158801f 0x562005c00b02b1 0xc34260400d801a 0x12fe18684be82b3) (w 0x562260c30d0985 0x133c25f4159899e 0x130626784c0897f 0x258a261c4d70995))))))) (q (q (q (q (q (q (w 0x13744b344cb881a 0x1c5e32088aa8e2b 0x2292396c5eb11f9 0x1f2c45847338c86) (w 0x10b4347476f8902 0x28e4437479b886a 0x1f5c3e2863b06fa 0x21ec4e987d50a6a)) (q (w 0x166c2f085a30f7a 0xc6439386370bd2 0x12040b687cb0ede 0x1f5a2d1c49b0d5a) (w 0x15d42a0854310f6 0x168c3e787cb09ee 0x1eb60de893c8f53 0x1ec635a865f0aed))) (q (q (w 0x1ece00580070281 0xe9c1e987a90fa1 0x21be2b185188f6f 0x69a43dca270c39) (w 0x6d40d348ab80a2 0x15e2458c2b9056a 0xd7c19948fd8df6 0xf4c39187d0927b)) (q (w 0x1a1411e4723870a 0x2dc13281f10e02 0x104c3a985af0f52 0xf343e88981087e) (w 0x131c3e687cb074e 0x1f542f487bd0b46 0x274435783f30bc2 0xc7c23c83f30b46)))) (q (q (q (w 0x842357c6390f96 0x16bc17482db013e 0x1f5c3e085cd0c5e 0x1184357863b0c8e) (w 0x1f2c18f83f308f2 0x1f542f485a3098e 0x1f422d1c6390bc2 0x18ec32187d710de)) (q (w 0x17843ea87cb0e46 0x1eda357c5a30c72 0xdec22f859b0df6 0x12d423d85e10faa) (w 0x18e42d186af08f6 0x168e356849b0f9a 0x1ad2357c7ad0b0d 0x1f3c3e889d90dda))) (q (q (w 0x1c8e0e0856a8e03 0x1c9639287a98c5e 0x2502165c2cb0cb5 0xe4a3d6c3290646) (w 0x1ede1d383df0f22 0x187a437c4911391 0x95c47c83050576 0x1ef405b89ef141e)) (q (w 0x186a4b1c1f10416 0x1c49246f78dee 0x7844b3c00b001a 0x1f2c18282890506) (w 0x269e13289ca934b 0x1c6a4dcc1911101 0x27163e787d10a86 0x168a4e9c5070ad9))))) (q (q (q (q (w 0xb6c31845a38936 0x276e2a188fc93ab 0x27d607183eb08c1 0x18724fbc37b08bd) (w 0x11e418f4a1f9422 0x95c1824a218f96 0x28ae2f18638944f 0x1f2c142828b12cd)) (q (w 0x28ce2a085789463 0x14fc51ac1b70add 0x1f32521c5351477 0x27e42114a45911e) (w 0x29262f58638948f 0x292e33786e50a05 0x293624d8a210965 0x1f2c19083271489))) (q (q (w 0x14c5148924948b 0x1ac43db4a4f88ba 0x29243de47b7913e 0x29462da86dd134e) (w 0x1f5c315854111f9 0x25cc3e8849b14a2 0x294e21489738936 0x1f1424d87b70969)) (q (w 0x1ede24d845f06aa 0x1edc52ac3cd0969 0x10fc209875314a6 0xc7c24d8a4d0812) (w 0x1f4c3ea8a210f96 0x15344404a218b46 0x17cc2bd4a538a9e 0xc140dc81ec94af)))) (q (q (q (w 0x1c3c52b85fe83db 0x295e38785f90dea 0x186c52cc2bb0609 0x29762a1857494b7) (w 0x293252fc49b0965 0x1f2c18f8a21087a 0x1ea63d4862a949b 0x29861aa80e308c5)) (q (w 0x290a531c5d30c55 0x16d437e4a4386ca 0x8d42ed46fd8b66 0x299e13c830494cb) (w 0x18c2528ca510ea5 0x259a532c62b14ca 0x4bc3e049678f96 0x6e44b382e914d3))) (q (q (w 0x125c2c387710a16 0x158c315862d0706 0x1f342628a448a17 0x12041f58421064e) (w 0x29ae0358940948b 0xc7a536c3b1145d 0x26c224ac495092e 0x78c4b349b18822)) (q (w 0x29c64d88a6494df 0x15ea539c1330ea5 0x150c30c4a758a02 0x4944d287c094ef) (w 0x154e0d8855294f3 0xad24bdc4f512f5 0xaec53c4a7b8456 0x4c437c4a798c3a)))))) (q (q (q (q (q (w 0xa0c4b34a7d8266 0x13143514a7f8512 0x4c1cb46a38bce 0x14d2540c329084a) (w 0x88c2e14a83898a 0x16aa542c5f90bfe 0xdcc1c84a878b9e 0x4c32c4a8986ee)) (q (w 0x4e1ca83910082 0x1084212808d07e1 0x4bc09686f89517 0x10941f780128df3) (w 0x1b3434f83230842 0x1af2546c4770d96 0x109404683f10026 0x142443b408d8842))) (q (q (w 0x232547c5e702da 0x2a2a548c3ad0646 0xcd418846b98d72 0x2a2c1f586bb0902) (w 0x1f4c3e187c90842 0x5142a785788d77 0x1b6425f85950436 0x29d42fc84ff0d1e)) (q (w 0x21d438285b5139a 0x2a2e35a865f11ae 0x2a4e2ba86130bf1 0x1aec2f3832110ed) (w 0x1f2428e8a8b0fa6 0x235c475878f0f86 0x26243e74a8b8f9a 0x1ad432f8a8b1313)))) (q (q (q (w 0x2a4c27a84f70fa2 0x235c43a846f08d6 0x1f441d886b50cbe 0x2a560f289669527) (w 0x237c1828a9785d2 0x4bc09687c10e6a 0x2a6e1bc85789533 0x1f2412b8a99151a)) (q (w 0xec4234878f0f86 0x6ac53f4a9d8fae 0x2a640a287c10ea6 0x2a34347812f0256) (w 0x11a43c787c30f92 0xbc44b34a8d8fae 0x16cc37e862f0abe 0x1ef42f584f102d6))) (q (q (w 0x434211858f047a 0x2a243b883930642 0x11c6234847106e6 0x140423884ff1519) (w 0x272c2ff85b909ea 0x23ac31a8685153a 0x197c35888d710ea 0x1f5c1d8889f0d6a)) (q (w 0x95c06f875288e3 0x108c2ff80b1019e 0xfac27a8351069a 0xc8452289d709d6) (w 0x1f4c04685e7098a 0x23ac3c787c308e2 0x227c35888d710ea 0x281c54987d10762))))) (q (q (q (q (w 0x108a067c7d51266 0xe4c292810d0b16 0x13fc546837906e6 0x272c2ff85b90a02) (w 0x235c43a88eb153a 0x197c3588a0f0dd6 0xd461d8889f0d6a 0x11c634f86cb08ed)) (q (w 0x1f2412b8a991536 0x11de3eb84690f86 0x86414488df12cd 0x2a642e187c10ea6) (w 0x11c4384812f0256 0x11a43e187c90d1e 0xfac2d4412b8fae 0x149408684bb0846))) (q (q (w 0x4ac1bc83730726 0x179c23b89cb0b66 0x1f3c1a887d31522 0x1e3c3e187cd019e) (w 0x283c37588d711d6 0x227c35a865f0d62 0x281c54987d10762 0x232067c7d51266)) (q (w 0x21e437f84210b16 0x1f0c06784df064e 0xec449987d50f1e 0x1ac446b887511d6) (w 0x33e50387d1113e 0x8e43de85eb04a1 0x95c058859703e2 0x95c50586808257)))) (q (q (q (w 0x11b420387711396 0x281c54987d7019e 0x14d2067c7d51266 0x2a11cc55906c6) (w 0x1041ae435185ce 0x222236c3950722 0x281c3e843818702 0x33e0678a6d08e3)) (q (w 0x1dc2095c12b0845 0xd8c3b744778df2 0x2a3c2848a830b17 0x29da365c5e710ee) (w 0x24cc06746f98b6a 0x1bf622a82b4819f 0x5b40db83130add 0x1bfe2628a830a7e))) (q (q (w 0x275e279834309d9 0xad2522c2db056d 0x1a44a04a7781e6 0x2a3e1138214951b) (w 0x22d2548c2b9056e 0x8f2549c347069a 0x3bc15b4a9b83e2 0x118c05083f8953b)) (q (w 0x11ec1b18991153f 0x15e2550c49b0632 0x277c38e8a8b0a9a 0x126c3e589730ea6) (w 0x13d443c86b50cbe 0x235c43a85b50bf2 0x33c3e387b70fa2 0x4ac1f6838f0faa))))))))) (q (q (q (q (q (q (q (q (w 0x23ac2da86dd1396 0x1f1c3db88d70e0a 0x25ce1c787d5019e 0x196c2a682c50c35) (w 0x7dc36c86db0f36 0x10742c98597097e 0x1c741c88a75064e 0x1e3c3e187c90852)) (q (w 0x1ac432f89730b6a 0x227c35a870511f2 0x1edc3e888d7141e 0x1f541c7845f06aa) (w 0x33c3e3849b0a3a 0x1dc41638a1e83ef 0x1f542da846908fe 0x22da20ec0cf0f8e))) (q (q (w 0x28406787c70f96 0x10740fb871d87f2 0x2a8451083150bb2 0x1f5c3e980cf0f8e) (w 0x10764d484b483ef 0x126c2ecc7cb0632 0x1c724b9c0cf0f8e 0x25cc51089d1062a)) (q (w 0x33c3e3849b071e 0xc641fc845e92e7 0x22dc526837b01da 0xb1c3b889af096a) (w 0x25cc3e885430c36 0x1f543e985b50f96 0x126c3e78a0f11f2 0x21ea4b9c0cf0f8e)))) (q (q (q (w 0x1f1c4b9846908fe 0x1f543e985b5019e 0x1f5c0fb8a0f11f2 0x26bc2d141f78f7e) (w 0x21ee06787c70936 0x15042c3834d096d 0x126c50788f90c3e 0xc543e589a9058e)) (q (w 0x11fc3b884690b46 0x33c3e381f710f6 0x1f324b9c7bf0fae 0x130435686d38da6) (w 0x15342de868f0db2 0x283c47c861f0c3a 0x25cc3e889c50a3a 0x11a423f8771058e))) (q (q (w 0x1f0c3e4849b10f6 0x16243df87d70faa 0x1f1c0fb85a3066a 0x176452641f7819e) (w 0x33c3e38a4d08f6 0xe3c38e87b68bb3 0x1c7618a80cf0f8e 0xc1421482571395)) (q (w 0xaec49087c1096e 0x1c74234847f0c3a 0xf643ea87d30b6a 0x1f5c2ec80cf0f8e) (w 0x1f1c24d8a0f11f2 0x2dc50c45d9819e 0x19d43e687bd064e 0xc9c21046cb8d96))))) (q (q (q (q (w 0x1d4c36586ae8e3b 0x10a42228341069a 0x168c1ec8313095e 0xd0436587528f6f) (w 0x12dc2d18429088a 0x33c3e385a307b2 0x21ee1f584208d97 0x12dc3e5834d0ad9)) (q (w 0x168c1ec87b70d96 0x126c06787c70bb2 0xfe22ecc0cf0f8e 0xdec22f846301ea) (w 0x293418c847b096a 0x7de0fb80cf0f8e 0x12dc214844514a1 0x4ac36e46cb8fae))) (q (q (w 0x294c3cd83ed1286 0x6c4167854d028a 0x11fc30e86190ee2 0xe9c53a89af08d2) (w 0x1e3c3e187c90d96 0x21d438288eb0fa2 0x197c50788f911ae 0x1f5c3e985b50d6a)) (q (w 0x33c3e381f7066a 0x1dc2095c7d50bb2 0xc9c21241f78252 0x1ef42f380b70f9a) (w 0x22aa3dbc6750c72 0x258c15982b50366 0x1f3c4e285430576 0x1edc3a948ab8fa2)))) (q (q (q (w 0x23ac25b8429088a 0x1f1c09585a311ae 0x26243e847b7819e 0x21da490c6b50cbe) (w 0xdd43cd48778bce 0xe442ba8a570db2 0x1b4c19384f70982 0x248428e88770f9a)) (q (w 0x1edc1d38349067e 0x1f5c3ea87c30f92 0x197c44f86b10cca 0x16242ec87d10d6a) (w 0x33c3e3812b0b46 0x176643b87cc8257 0x16f452982690601 0x1b4e30f861d0b7e))) (q (q (w 0x4aa3dbc19b0add 0x4ae06787c70936 0x1ede29f87b70a69 0xc1406f841901c1) (w 0xeac2a685748833 0xc4c28486ae90ef 0xe1418c8a648a13 0x11f44d784b5149a)) (q (w 0x248606787c70256 0x23f24b1ca9f08bd 0x118a47ec7d1074e 0x24050897386da) (w 0x24824c4c9d107f2 0x248606787c70936 0x24842d1847d135d 0x4ae09580cf0f8e)))))) (q (q (q (q (q (w 0x24862f4820b049d 0x33c3e3849b0255 0x38404880ae819f 0x196c385412b81be) (w 0x288651587cc943f 0x29462438483063d 0x14d429f83871469 0x11b44be8900946b)) (q (w 0x10bc193837312fb 0x299620183b10e52 0xec43e885111169 0xa3420c4a75874e) (w 0x94c11282169517 0x274c3e84a9f84aa 0x274e3e583a70762 0x161c0c38a6f07c1))) (q (q (w 0x2a961f5845e9547 0x2a9e1f780b9084d 0xfb41d683a91519 0x2a9c2108391072e) (w 0x13aa546c3271502 0xa3c5064aa98a1a 0x2a8c2ad8aab92ce 0x18342eb83150632)) (q (w 0x1f2c28386bf132e 0x12aa2ebc5e30f8e 0x2832551c46b0856 0x225427a860d051a) (w 0x1f441d881250f82 0x178c3e3838f0bae 0xd0450a45d7819e 0x281c3e34a0d89d6)))) (q (q (q (w 0x1124220831e955b 0x2a52558c753155f 0xa3418282eb05ce 0x48c08f87350ea6) (w 0x29b43e084730ee2 0x10a455687d1024a 0x1f5c3e380cf0bae 0x10ac0348a6a8baf)) (q (w 0xc9c5538a8d072e 0x11b2535c3a9075a 0x6dc354856f06de 0x1ac29a853f0002) (w 0x1ca41ca835500d2 0x2a9c50387d10762 0x1ad447588c7064e 0x175c3e6895911ae))) (q (q (w 0x1f1c3e9878f0f86 0x105c4cb45d78a3a 0x1afe28385e30d7e 0x21ae208838310d5) (w 0x2a3618a8511132d 0x259a54ac50d132d 0xa341824aad830e 0x1dc43a987c105de)) (q (w 0x33c08c811f024a 0x2ad6146860c9567 0x175e2eb8ab30f8d 0x28524ffc48913fd) (w 0x2a362f18507151a 0x276a559c0ed08c1 0x1f3c3e88ab78762 0x1f5c55dca071573))))) (q (q (q (q (w 0xe4255ec5d70f8e 0xc9c4fc86b114d6 0xbbc519863094d7 0x46409287710f82) (w 0x1bd450387d10762 0x28ce55e87c70cca 0x640b086570cf9 0x27b4212835902fa)) (q (w 0x29ac27084e7154e 0x1e3c3e187c9064e 0x1f4200cc9f9097a 0x274c546816193b6) (w 0x130c067838f0f96 0x1412546c7d70f9e 0x10bc215868f0dce 0xc9c535801906ae))) (q (q (w 0x12f43c787c30f92 0x235c2b880199316 0x2a343e68ab9113e 0x1f3c3e980cf0bde) (w 0x274c5174a6b8fae 0x274e2148469019e 0x227c46b8a6d0031 0x29ac21489d30f9a)) (q (w 0x1f3c3e980cf0bde 0x175c51989ff08d2 0x29cc3e040198f8e 0xadc04f82148baf) (w 0xd544b149d38566 0xc9c5268391062a 0x624ffc49b1542 0x178c54a4a3394be)))) (q (q (q (w 0xe441d384b694d7 0xc9c4648a3506aa 0x227c35889590936 0x11ec5268a6b0f9a) (w 0x33c00c8a3308f2 0xd5c4404a738f96 0x1c041f682cf05a2 0x2fc4648427138a)) (q (w 0x5f44cb85e50f7a 0xc9c27084e709ea 0x126c3c787c30f92 0x11fc3b884690fae) (w 0x262c44f89f9066a 0x1f4c3e784bd11ae 0x11ec5268a6b0f9a 0x33c00c8a3308f2))) (q (q (w 0x2882168ca730f96 0xe9c44f86b113fe 0x33c168847d095e 0x258a440c0190936) (w 0x12bc18c899786f6 0x6424d82d108fa 0x235c382859293ff 0x293418a89889443)) (q (w 0xb4423e888113fe 0xb4600c849b071e 0x22064b188910969 0x265423d843d0936) (w 0x6406782d10f96 0xb4613a860a8033 0x27fe16e81fd0569 0x1b8a519c2350bb9))))))) (q (q (q (q (q (q (w 0xbcc31846e38366 0x14ba539c55f14d7 0x37a297c5e30a1e 0x17544b34a8d8072) (w 0xc5418c8a4c952b 0xbc41798966954f 0x2af601689b69573 0xb4255fc4c51419)) (q (w 0x1cd2560c5e10b96 0x1bfa561c3b303c6 0x16c2286c50d0b16 0x5b4310458b87ee) (w 0x150431646218f96 0x1dc41768a688dff 0x29a61168ab912ce 0x17842d486ad098d))) (q (q (w 0xe1c1bf845e958b 0x2ae454c8770958f 0xc7a54cc6050a1e 0x82c15a4ab98706) (w 0x1b1444189569593 0x2a0c3e683270842 0x5b43b783eb06c6 0xec452e416d8902)) (q (w 0xc9c43d85a892af 0x1f4428387cd098e 0x227c37a89f912ae 0x180c0b687cf0cca) (w 0x33c2f084f5069a 0x5b600c84290f8e 0x1ac44fc846b0119 0xec4193889f14da)))) (q (q (q (w 0x12042248a2c94bb 0x10a4210842507d6 0x2afc3e683270e56 0x6406785e1071e) (w 0x1f1c3eb8abb02da 0x1aac187846c82db 0x244c4768013011a 0x12ac35386d10166)) (q (w 0x2ce1168aaa811b 0x11a4335862f0abe 0x2afc3e68327011a 0xd3453a87530c12) (w 0x1f0c28e86210892 0x17842c4838f0f1e 0x33c2e384290f8e 0x1f42046c01902da))) (q (q (w 0x10a43e38a6d0a16 0x640b680cf0b8e 0x1f4453e8ab0861f 0x1f1c3e5830f14da) (w 0x1822187c0cf0852 0x18bc0e08a990166 0x178418784690cd6 0x640b685c70f8e)) (q (w 0xfac50e40b3819e 0x1f3426383270b52 0x5b42e3808d0166 0x33c00c85e10852) (w 0x28c414385d6811b 0x61c53740b392ce 0x8e20b6c3b30e6a 0x1f343b7832713fa))))) (q (q (q (q (w 0xc3e27a85070a22 0x11b4193850d0f99 0x2a8c217869f0d52 0x1f441d88a6d10ee) (w 0x1f0c3e4851d061e 0x643eb87c7019e 0x1ac433286f50da2 0x13d446b898b113e)) (q (w 0x2ec25480128903 0x1a943a982810f7a 0x10bc215843306de 0xfcc2108427063e) (w 0x1f2c30585a907d6 0x17843c787c30f92 0x6404687c7019e 0x2b0c1c84013864e))) (q (q (w 0x172c30c89670a3e 0xc9c27080130b66 0x144c28887cd098e 0x1f3c4ab87d10a0e) (w 0x6406784f50902 0x1c6437a87d70f8e 0x227c4fc86b10cca 0x176205dc8d71316)) (q (w 0x25f2240c321064e 0x181c2d986190a9a 0xec45368aa3085e 0x33c2f087c30f92) (w 0x1b443eb808d0f8e 0x227c35886650e32 0x6405d84810a3a 0xe4437180b28a17)))) (q (q (q (w 0x15042c383a7030e 0x181c30685b30c32 0x1784240850b0fa2 0x1f5c04687c7019e) (w 0x1ac433287190032 0x1862285c0bb113e 0x642f08543133a 0x1c643eb808d019e)) (q (w 0x142c3e780bb0cca 0x1d4c14686808a17 0x172c0b684ab0866 0x142c3e886070c1a) (w 0x178433286d10176 0x2343e380cf0032 0x1f345328a5c8177 0x15c44ab87cf0a1a))) (q (q (w 0x16243c787c30f92 0x199437a87d70f8e 0x33c05d889f0d62 0x1e420b6c4f50032) (w 0xe541aa838d07ae 0x11cc3b8805f0722 0x259c2b387c70fae 0x4c2e4831f0b96)) (q (w 0x262c18784c7064e 0x144c28387cd11ae 0x1ac44fc80bb08d2 0x1f442888019113e) (w 0x4e3e580cf02da 0x4c1d684a30d71 0x1f4428387cd064e 0x16243e187c902da)))))) (q (q (q (q (q (w 0x11bc235889f13f2 0x33c05d87c70fae 0x10bc34f40138032 0x120423686bb0d52) (w 0x16243e187c90a3a 0x5b455b87ce82db 0x227c4fc86b10762 0x1f1c3eb846f08d6)) (q (w 0x11c400980190176 0x156c55640138f8e 0x29a437f40bb8b0e 0xec433286f50aea) (w 0x13d430589c10f8e 0x178404685c70c0e 0x5b606780130032 0x2cc53485650c59))) (q (q (w 0xc7c2b1866a8167 0x1f42187c3f311e6 0x27043e3816d0166 0x23400985c70c16) (w 0x4e06780190bc2 0x62046c2c70f7d 0x4a00cc0cf13d2 0x258a009c0190936)) (q (w 0x665218a350632 0xd6a059c18b0a2d 0x24f418f40cf8086 0x1d4c1d384490882) (w 0x1994368811f0956 0x10a400987c50f96 0xe741a0833282db 0x11c6204888c86b7)))) (q (q (q (w 0x5b2240c35f12c5 0x5b63e386390bc6 0x2492285c1b70349 0x1712038c07500e2) (w 0x87e2c98599043e 0x2232286c5d3063d 0x1202206c417081a 0x298c18f451f8632)) (q (w 0xd9400c456791e6 0x164e11586e08033 0x28a402681eb00f9 0x183a03ec53f0742) (w 0x126416e80bb0bba 0x28c15a86291486 0x258c0d280f508ce 0xc541a1804d124a))) (q (q (w 0xe741d08a290626 0x14fc29a81b70666 0x150447e434386ca 0x4c3e283650a6a) (w 0x1f022ebc7cb123a 0x10343078a31026a 0xf242bf8735063e 0xd0c1c285d707a2)) (q (w 0xd9429a853f036e 0x24742f180130f8a 0x1f1c0b686390f96 0x47c5458752826b) (w 0xe7418a834512c6 0xd0e00987c50666 0xbb44b381890255 0xa3418282ef05d2))))) (q (q (q (q (w 0x159c18a811f0ea6 0x1c0429287d70a82 0x1f2c1a1835506be 0x1bac25e80130f8a) (w 0x1f4c3e787cd141e 0x122423b412b8d02 0x14444b186af0687 0x11de1998313062a)) (q (w 0x5142dd81f50b29 0xfec3eb85490d1e 0xc7c2b3815d064a 0x13d428884e309c2) (w 0x14ac2a081af0b0e 0x11dc1aa835f0a4a 0x1f0c3e487cb0256 0x12f400987c50f1e))) (q (q (w 0x1bac46b87051316 0x1f4c3e787cd141e 0x1dc409687348257 0x117c47984890796) (w 0x1a3c384821f07d6 0x23f42a185450fae 0x1f143e187c90f96 0x1c1425e85ef0026)) (q (w 0x12ac215842f11ae 0x1f3433286d1074e 0x68a0d7c7d10bc6 0x1f5c2a085670796) (w 0xd541af87010a4a 0x4c3e287cb035e 0x1f3450786eb097a 0x68a0d7c7cf0bc6)))) (q (q (q (w 0x4d409581af07a2 0x18e42f185e50f7a 0x1f1c00987c502da 0x1341d0412b8fa6) (w 0x4d62088470809b 0x223423180a1149d 0x151c2bb416d86ca 0x138c347817b028a)) (q (w 0xedc2db85b90bfe 0x1f4436e84f70772 0x12f43c787c30f92 0x262c332870f0dea) (w 0x259a0d7c7cd11ae 0x77c54b41f585d2 0xbb40fa421f860a 0xfee16d82b283eb))) (q (q (w 0x46423380ed0ee1 0x1c4190842107d6 0xeec1d0839d0e6a 0x27e42558365074e) (w 0x1f14332889f0da2 0x4ac49987d10026 0x11c63e38a070f8e 0x11de12b821f129d)) (q (w 0x1a0410fca7f043d 0x14042dc81450356 0x250c2ff85fd0d1e 0x1f5c2f5873508ee) (w 0x6bc1dd83b70772 0x47c25586f90ea6 0x1994368870f0e32 0x1e3c3e187c90fa2)))))))) (q (q (q (q (q (q (q (w 0x15b428f41af8f9e 0x21d42fc84f50d5e 0x47c3a98a790e3e 0x1f4c3eb85b50f96) (w 0x1f1443f84ab074e 0x151e3e981af0026 0x7d22a4c1f50c5d 0x1a044d2856d83ce)) (q (w 0x151c2dbca7d0ea6 0x1f543e98471035e 0x1f1c09589330c72 0x6be13d83048257) (w 0x11c634787090b81 0x1aea2a3c37d131d 0xe9c1db839d0642 0x16f436889f90956))) (q (q (w 0x1f4436e8665113e 0x162400987c506ca 0x24941b483a08b83 0x17242d445d780e2) (w 0xe8c19685d68bb3 0x1dba2ebc0710796 0x1c42eb83a1078a 0x3d423343c586ca)) (q (w 0xd8443945d787ee 0x18861e1895286c3 0xc7c1e485110d5d 0x18342e580ba8d3f) (w 0x26c418f40bb8c0e 0xc12353c5571526 0x1aa62ef88ad046a 0x1ec235cc20f0571)))) (q (q (q (w 0x17043e746bb8a86 0x1f343e884f70d76 0x24cc2f387d7140e 0x18e42f087d50f8e) (w 0x11dc34d45c18256 0x24cc2f483bb0e6a 0x179c3e687d109ee 0x24cc51785e10faa)) (q (w 0x18e42e085b70bc2 0x1f1424f87c70256 0x1a3c384412b8026 0x149c4f380ce88ef) (w 0x1ad438086eb0cbe 0x1f0c3e484bd141e 0x1f3c3e885430026 0x1c419783a4819f))) (q (q (w 0x2840788937124a 0x64231896312b2 0x127c0b6888d06ca 0x16de1f58ab280e3) (w 0x28da2e0c1930a55 0xfdc55946dd82ea 0x13ac1a6888e8dc3 0x1bfe38785f88dc7)) (q (w 0x178c287828f0c19 0x1c261958aa88e03 0x1dbe00986d70f89 0xc7a3c7c9f90d85) (w 0xe143914791870a 0x15aa391c62f0c56 0x129c0b047b18632 0x127c234816d0f9e))))) (q (q (q (q (w 0x4c3e287c70256 0x79c175896682c3 0x58434089a505ce 0x47c3a984730ee2) (w 0x5863e3812b0fae 0x95c4a7871914b5 0x16d44e685430cca 0x17ac03887d50f9e)) (q (w 0x1f143e8876f0bc6 0x1dc425284690026 0x1f4c3e3812b08e6 0x1c4067416d8fae) (w 0x5841e8816d0f9a 0x4c3e281230e6a 0x1dc4237846b08d2 0x1f1c09587d708e6))) (q (q (w 0x276c3e740718fa6 0x1b842538735078a 0x127c239877100e2 0x1f1c3eb80130f8a) (w 0x48c3e8812b08d2 0x1c63e38a070f8e 0x4943e088df043d 0x11a4038811f0ea6)) (q (w 0x1f1c0d187c70256 0x33e23f84b480e3 0x12d2095c8a90569 0x1c455388e3093a) (w 0x11fc3e580130f8a 0x1b2c3ea416180e2 0x127423d8a4d132a 0x1f140388aa711c6)))) (q (q (q (w 0x127425a87cb0026 0x1f140388aa711c6 0x1aba0b6c7cb0026 0x29341a68341137a) (w 0x1f2c55388e3093a 0x87e23d84b48347 0x87c0d143c5893a 0x2a9c471849d02da)) (q (w 0x1f2c00987c500e2 0x2a9c471849d096e 0x1f2c00987c500e2 0x2714455808c82db) (w 0x7dc3e084b508d2 0x68c3a9839d06ca 0x238c24e84450682 0x1f2c00987c5154e))) (q (q (w 0xc4c0b087710fae 0x1c40b687d30b46 0x144405d869e811b 0x2ee18987cb0bc2) (w 0x2a9c471808d096d 0x4c3e2849d0f96 0x11ec4b1408d80e2 0x11f425a4161932a)) (q (w 0x2a9c471808d02db 0x4c3e2849d0f96 0x180c2a4401380e2 0x175431740718a26) (w 0x15940f3896703ea 0x1432038c0710b0e 0x7d4318862f0ac6 0x2363e585110a26)))))) (q (q (q (q (q (w 0x28c44b385d50c1d 0x68e2c3856503ce 0x7d431681e11529 0x68c289858103ef) (w 0x87e2b686308347 0xe0c3168417063d 0x15fc289808d03ea 0x7da253c7cb0692)) (q (w 0x175430441f783ce 0x7840f38a3112ce 0x12d422188da83cf 0x28c4307450d896e) (w 0x198c15245498c46 0x183c14581f4854b 0x18aa0fac4a70c5e 0x15b62b185870c06))) (q (q (w 0x1f542248a7d0ea5 0x23cc32487d10c8a 0x19343e087cb00e2 0x19243e886450faa) (w 0x27422bfc63f0fae 0x188e18f85818812 0x7dc340c5630aae 0x1f5c2bf834710d6)) (q (w 0x18fc3e087d50fa2 0x1f2c32686450c92 0x11ec20e46af8026 0x1f54365c995087a) (w 0x1f2c31e863b0fa2 0x168c3408a708e6b 0x1f5a340c47d0f96 0x1abc3e3873502da)))) (q (q (q (w 0x10f44cb47538026 0x190c3e8476f932a 0x168c3b787d50d02 0x1f5c23e8753068e) (w 0x1f2c35787c70e6a 0xf144ca46818026 0xf163e5863f0f8e 0x1f043e8834300e1)) (q (w 0x1c63eb864d0c92 0x10f423e85a30901 0x1c43e38443132a 0x4c3e583c50fae) (w 0xf044ca40718d02 0x149434682a28687 0x1f4c3de84bd03f6 0x2b142f287cd0f7e))) (q (q (w 0xaec16d835501c6 0x117c230860913ba 0x104c2048a310c5e 0xc7c2a085650f9e) (w 0xf0c04685670d4e 0x18fc3e087d10fae 0xd0c3e3864d0c92 0x1f2c038834710d6)) (q (w 0x2952038c6810026 0x1f5c3e8808d88fa 0x191431d86430f8e 0x4c34080710faa) (w 0x1f440d187d680e3 0x192431f87c10faa 0x1f1a1e2c64d0c8a 0x1c400983c5096e))))) (q (q (q (q (w 0x1a0623c84b28b47 0x18f43e387d11352 0x4c3e587d70c7e 0x2622346c5a300e2) (w 0x174c10f85630aae 0x152210fc1f50b8e 0x129c10f81f70aca 0x193432487c10fa2)) (q (w 0x168c03880130f8e 0x11f425941f78d1a 0x7dc038868d043f 0x18ec10f87d683ef) (w 0x1f5432287c700e2 0x7d20fbc01303ee 0xf24479831f0ba6 0x1f043e887d70786))) (q (q (w 0x1934324863f078a 0x256403e41f58f96 0x2ec34f86bf06ca 0x18f432087d10f82) (w 0x11e423d87d7063e 0x1f1c3e584af08fa 0x1a04471407d83ea 0x1f2c0fa87c700fa)) (q (w 0x2ee23e887c80fb 0x190c3e387d70fa2 0x1f43ea86450c76 0x1c6009807103ee) (w 0x1f5c03ec58503cd 0x15fc3e087d50fa2 0x193432286490c7e 0x18dc009849b0f8e)))) (q (q (q (w 0x192450241e780e2 0x28120fac0710026 0x1f5c03880130c7e 0x1f603e81a283ef) (w 0x1f43e0864d1409 0x79c0fa87d103ee 0x1f603880130c6e 0x1f43ea86451409)) (q (w 0x18e2009c01300e2 0x104c2ee40718c02 0x179431c407d8c12 0x16fc2de8a528347) (w 0x7d62f2860c83cf 0x4f20fbc8fb0bf5 0x14ea1e1c02b013a 0x67415b43c58342))) (q (q (w 0x129e13587e88793 0x14fa2a4c19f0571 0xb1c30f457f898a 0x13fc2808a528b47) (w 0x39c07486588ba7 0x1244246831e8bbb 0xadc11382b88c03 0x3400587928d03)) (q (w 0x3cc15b468d8fc6 0x1a36003868c8d3f 0x1abe20984090b51 0x15a35fc49f1379) (w 0x67c15b47358342 0x1dbe03c83a48ea7 0x1dc64f281790395 0x117a017c02f0395))))))) (q (q (q (q (w 0x18ba3c9c4630142 0x16bc2f647bf85e2 0x81415947c5898e 0x11de23b8a848f93) (w 0x12d2346c7e30d19 0xa0c18247cb879e 0x1ef23e7c2e70f9b 0x83c15a47d583b2)) (q (w 0x1f5e43789de841f 0x1a32439c2e70609 0x41a43ec2eb05ce 0x28ea43fc1030126) (w 0xc7a447ca83098a 0x172c2d548ab869a 0x27c15948ad840a 0x6fc03048ed856e))) (q (q (w 0x1a3247ec0ff0202 0xc7a489c2830512 0x276441e491d8656 0xc7c2088460924b) (w 0x24de04d81409267 0x119c231840b1571 0x16a411582109287 0x152c30d494f8b62)) (q (w 0x255e0ce8a9092a7 0x94a499c9c31265 0x4f40e5496782e2 0x6140bb497d827e) (w 0x14d20bbc4eb09e6 0x3620c2c53f0a16 0xcfc4a14345868a 0x212a19fc3a50742)))) (q (q (q (w 0x1c0c2cb450b925a 0x189e3138a328b2f 0x250e013802909e5 0x15e24cbc02d09e5) (w 0x102c231499d874e 0xfe236ac6d507f2 0xcb44bb49a58816 0x7cc16182a092ef)) (q (w 0x271624688e2937b 0x186a4f3c3430a19 0x12f42ca49fd8a86 0x14462888586940b) (w 0x22cc0ab88ab0c11 0xaa410848ab8422 0x18b41be82270a7a 0x14f21bec55d0c56))) (q (q (w 0x18ac31684530552 0x287622b8638940f 0xaa431c844f0c5d 0x18244598a1d0a7e) (w 0x28c1be831f069a 0x1abc2e385ab0b52 0x281c108437d8bc2 0x28c1be815709b6)) (w 0x171c2f085ab0b52 0x6fb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,174),(12,76171255940846431783076047),(23,896312544523829383),(38,8191291231262544846987),(41,999913480378343563),(56,136904835842265),(62,623997044508990752148120076468),(70,1139543211977195727),(89,131957033582792),(93,1139543211977146575),(103,123709957996701),(149,8965964399367460831366),(154,129207180632271),(158,91819019944070),(159,94018043199622),(160,98416089710726),(161,124804368777350),(162,14905419600110310195234),(163,92918531571846),(164,95117554827398),(165,99515601338502),(172,194621209362531),(176,616567287988934791552902529226),(177,1324114368224616454),(182,139103322226896),(187,74357461319984127709397126),(188,1035927981128999046),(194,8670987639222433071242),(209,16711925943),(210,837765199746654346),(211,1053937981860438154),(212,1053944578930204810),(215,136902151209143),(243,20771641895413477735266988153133924386),(246,8855306451275415355536),(250,1121523865061097655),(251,62478746394127924395127306217507848288),(263,1094478076094660755),(264,837769598330101906),(265,1089973376620331187),(266,1089971177462849682),(267,1089973376486105234),(271,139103322226904),(284,132506923581645),(289,56826413437437686706446470),(330,9150454358654328406168),(338,1950091627960025114),(351,1134992872366907451),(357,1012672734756945604285477224482),(360,9187586568370605449397),(391,76473745663681218561597640),(392,14794739153262386675778),(409,8486502187386772472008),(415,8412715210541842514062),(417,9187505493132019638479),(418,7969898772779303616660),(424,68915893012521213693763723),(429,8486502192334641946826),(430,1486246156249423882),(432,8670969627573977489550),(446,76473745663677919892545718),(448,7674768884196946591880),(478,2028478670243140771177216585777168),(481,116009685147786),(482,1062978718233125003),(484,846779546028163211),(504,1522279351851835410),(509,1139516821147631786),(518,134705946730703),(524,8154433764214355206280),(525,73752592536779443454320793),(526,8892357587953002447060),(566,100957481266335730660638790),(568,2434178864865468816033824912195636),(571,4192714342501109059612010883309064809450373186),(576,8929224051753207062733),(586,1139536064882999453),(595,9150404751430072582169),(607,194620672491619),(608,194621209395299),(609,16242262243),(611,15705358563),(612,135804988711095),(613,136355885244595),(637,1107986675685277831),(641,13282160193960348811304),(642,7302553858654636807934968194465862),(644,9298244509318174605513),(645,135255299653752),(646,9335174022963675250896),(648,1121528814205796553),(651,1080992019110232232),(652,74962293209726508034818248),(653,1117024664621220008),(655,1089993170379989197),(662,1107994922089635975),(663,1121523315305275561),(675,1026942225639629000),(676,1058448728716075162),(681,13429734148749316948029),(682,13429788193594314162220),(691,9335174027361922941128),(693,1080994218401956012),(694,76473745654662473696542925),(695,1135039063399170220),(703,1094503917571096746),(704,70730351792735763090227404),(709,1108019114163978387),(713,134702725243034),(715,1878064824006098994),(721,114852675792881974466011165),(731,999920074092601427),(736,13355924648406880313355),(737,13724936101522781667380),(738,13724936103172250435636),(745,20771641885508748347590385332159676450),(747,1094496768799236243),(748,9187586567821520969938),(749,1117027414004367540),(750,15089733922307694616582),(751,1135043461982617780),(768,1026944424931295389),(784,1085492868750647503),(785,579424855348621282471648526536),(787,1103514964445528253),(794,3539072),(807,14351864145614343323654),(808,8486502186836680622214),(809,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3449143),(815,3481969),(816,3514655),(817,3547451),(818,3383424),(820,2580767),(821,1139547611231781084),(822,2351232),(823,14499591230488700059682),(824,14499591248083033849922),(825,3186983),(826,16309272759),(827,3219821),(829,3285287),(831,3383607),(832,102816485294234),(834,3547447),(835,11548112178695171801122),(837,8264992611671437213754),(838,819754099772031030),(839,14942313105852063088706),(840,3350845),(841,80273610948675),(843,3547457),(844,123709958037712),(845,576527279736946744),(846,3219829),(847,103366643761309),(848,1035908187906162790),(849,623996742166823858302160109778),(850,15052993570294320398402),(851,9335137998015148269772),(852,1135043461982617793),(854,16309346526),(855,1108019114164297941),(856,3514703),(858,3473536),(860,1094477525197996179),(861,576529479364337768),(863,129206576603334),(865,188022394601527),(867,1107986124989841558),(869,9187564041576979874009),(871,1089951383434608754),(873,34714232180086052712446159812967899255549509206050),(874,73148203350883731512639627),(875,2015439),(878,9076838540037728952455),(879,576493741612089370),(880,1094496770006950035),(881,614092617278932528298211352774),(885,3416427),(886,3481963),(888,1080944184179867760),(889,702641815480746012),(891,13614273655877214765116),(892,940873120095347694268727517276),(893,3022976),(894,995407130697097394),(895,15200693644017212915800),(896,1121523315305160857),(897,3416435),(898,3449203),(899,1116972981198831736),(900,9187586561224451154121),(902,1053922586415644778),(904,37783396483988588098945080),(905,869297544366366874),(906,136355885326525),(907,1441220604597854264),(909,576529479028670524),(910,1540287703315791951),(912,8855486620552901755047),(913,9335151511563212128465),(914,626471413208890032881827225804),(915,2015457),(916,12322934004627232383050),(917,2809984),(918,8523422688884410474671),(921,1657391190909968464),(922,71031845175179849388621963),(936,684627416971264024),(937,1058449279075868826),(951,8191286724913870004363),(952,8486322025257252274310),(967,235851150409783),(968,1067478470241165512),(969,122060556288147),(970,837749804301860922),(972,864771402066083904),(973,14942407690241203339330),(974,927821796849270862),(976,1008886590141939808),(978,125903880405126),(980,9335151511563212128460),(982,2028448958170856148560897942634506),(984,1080994218402029740),(985,8412526043962317013138),(987,76171182131347189529133243),(989,1135006073687965820),(991,1139544860908757149),(994,614092919657974896442501152946),(996,1094478076094881962),(997,1013431976714690705),(998,106115490029721),(999,106115020071065),(1002,106115087081526),(1003,68917073752785457081688209),(1074,12322934001327489499206),(1075,196819561537603),(1076,196819561537571),(1077,125359158403281),(1078,999912930287362190),(1079,1013431975707648145),(1080,9150621011627119288416),(1081,106115221594269),(1082,3449209),(1083,111225898334040836526432333),(1084,13872496542763753201752),(1085,188030649040966),(1086,7121294492848293650486),(1087,990895282651816076),(1088,73148424815414653340033236),(1089,3481959),(1090,1914086473058533414),(1091,3088512),(1092,4722911482203815600216),(1093,3088695),(1094,129207381934287),(1095,76171292834334579537576138),(1096,1026940026280878283),(1097,3023183),(1098,70376328331344),(1099,1026937277300465809),(1100,3547423),(1101,1058448728514674830),(1102,9076626847213594812551),(1103,3506304),(1104,2547840),(1105,8855139778499468304443),(1106,13577380165530571038800),(1107,15033565249),(1108,1094477525801844870),(1109,41377211445748336074373277402172645522),(1110,9187586567821520756917),(1111,14020088512500382261301),(1112,8633918497494601515146),(1113,837771247731761298),(1114,1139543212648366288),(1115,125359426863258),(1116,576522881959002192),(1117,247617025508219547944967749660),(1118,9076843046387410460847),(1119,68311392898444387619962934),(1120,1139513522008596634),(1121,6752269523437428572296),(1122,3514721),(1123,3481935),(1124,1085491220154351817),(1125,1008911882130563130),(1126,1135030260057505857),(1127,1134987379708313724),(1128,9298028310144627409052),(1129,1026944424931369167),(1130,1139536065151566031),(1131,3440768),(1132,1139536065151492249),(1133,1139536065151606984),(1134,139102986404013),(1135,139102986444973),(1136,139102114128026),(1137,1026944424327389391),(1138,7822338331537795268742),(1139,16980418780),(1140,1139534415347220690),(1141,3449175),(1142,103366643761299),(1143,626472622208433566263493066932),(1144,9076838516396282732694),(1145,139103523545288),(1146,1117015865104736310),(1147,1044962120432017583),(1148,3416445),(1149,9150593972441799458873),(1150,66498447057536491931697290),(1151,138551418585212),(1152,14315123807345938333762),(1153,16980418748),(1154,846779546028261515),(1155,1108019114365698226),(1156,846779546229497995),(1157,1117027414004408500),(1158,9335174032860487893170),(1159,1094504467595583658),(1160,16510623951),(1161,7121276478450052571190),(1162,136352327803005),(1163,136352327802993),(1164,136355549806721),(1165,136354475802753),(1166,8523422699330979070151),(1167,1040432130981970062),(1168,1094477526137757862),(1169,13208413754460270542886),(1170,896344759033901351275193958474),(1171,8634085096041432768608),(1172,923324245609709708),(1173,869297544702107818),(1174,136905708314808),(1175,136354811609305),(1176,9076640358562769608851),(1177,8412715216039937900698),(1178,1094498968359362743),(1179,98416425255046),(1180,8523395675534191083655),(1181,8634076141075893010570),(1182,8486502187386772496584),(1183,102816753819802),(1184,2028448957264014187361744988487686),(1185,1108012517093924999),(1186,977373487780929670),(1187,8191291231259122057351),(1188,8633913992245169733770),(1189,8486322025257252348046),(1190,1116976274834137143),(1191,74357904041848494076903570),(1192,999914577474044043),(1193,114852675792886373519163437),(1194,114852675792889122835365948),(1195,73146911988719982226849931),(1196,16242229475),(1197,129207784136843),(1198,1058467972115906702),(1199,129207784038539),(1200,1508776251497447504),(1201,1089993170380030154),(1202,9335079444071958790344),(1203,9076838516946374090902),(1204,139104060407989),(1205,1013431976446304413),(1206,788221204657979531),(1207,80273879416966),(1208,1094496770007408842),(1209,70730351792729715171868810),(1210,134706416476306),(1211,8892330556458223648903),(1212,1950091627960090666),(1213,132505110683753),(1214,788210208669253766),(1215,9298086821201158496334),(1216,1112514467387343055),(1217,1085491219147604103),(1218,114852675792884724251983932),(1219,9150449786876590481433),(1220,73148646162831638923952332),(1221,3449191),(1222,125359426871496),(1223,1026942225639637192),(1224,1058469622390079693),(1225,1080969475833266320),(1226,1121521666642092236),(1227,9076838540034977226887),(1228,13872528070710124806169),(1229,8634112159971199967296),(1230,1657439570428305516),(1231,1121531561642492009),(1232,13208413754460270772294),(1233,1121531561642492073),(1234,133055739748498),(1235,4722911482202137485337),(1236,1085492869623087313),(1237,123709958062285),(1238,1094477526070542490),(1239,123709958095049),(1240,139104060383445),(1241,999920078119674058),(1242,138551351058529),(1243,119310837670022),(1244,145657470096019569166547312004427082432546),(1245,1094477526070509718),(1246,11585118260682304167978),(1247,139104597319868),(1248,1121531563521802409),(1249,122059885224090),(1250,8412728729037776216221),(1251,9076626847213997441171),(1252,1013431976714674321),(1253,576527280542253112),(1254,4722929499351238246456),(1255,1108012515953549478),(1256,8634076146573720010956),(1257,8929070911221921120426),(1258,1139540462862344379),(1259,1108012517094400166),(1260,13356005721448725102666),(1261,576529479364337744),(1262,1121530463204991160),(1263,1026944424662892697),(1264,134702725243050),(1265,85772108693528),(1266,96218677321870),(1267,76473745596118427655413967),(1268,16712098014),(1269,129207784259723),(1270,70374650331191),(1271,576491542320398358),(1272,2744448),(1273,576504187979350030),(1274,122060555313179),(1275,999920077649879245),(1276,3514711),(1277,576529479565672540),(1278,114852675792886373922201660),(1279,842273747780214938),(1280,1288072925882269703),(1281,61057026490673648194666635),(1282,13651113095330943262770),(1284,106115422945437),(1285,139101174431901),(1286,9076843046387410739406),(1287,3408000),(1288,3121280),(1289,576529479565672508),(1290,9076843046387410649288),(1291,1504317179809054790),(1292,70374650331158),(1293,576517383058481174),(1294,16510509259),(1295,13761721467540317995042),(1296,576524531696156754),(1297,576493191252230170),(1298,576527276448301081),(1299,12953550905),(1300,999913480378728583),(1301,16711999710),(1303,576514084792107088),(1306,9298240006267967611082),(1307,9076838540037728813191),(1308,123709958094937),(1310,9076843046387410460841),(1311,9187586567821520724149),(1312,170428060852274),(1313,9298240006267967496396),(1314,1139516821147566234),(1315,235851150409750),(1316,15503966391),(1317,2271889873848535090615370251567138),(1320,125359158263965),(1321,20771479616325677961960456857401491490),(1322,1085491220154384591),(1323,124524082331787358938792016),(1324,12953518141),(1327,15101296856),(1328,122060555247643),(1331,106115490046105),(1333,1139540462862180509),(1334,4722875442960026763343),(1336,9335169527061367455961),(1337,1139539913106366621),(1339,103366643826845),(1341,1103485275349622938),(1344,12619077197076688879623),(1345,1094504467595583690),(1347,9335160520411197120690),(1348,1504253408134668358),(1349,9187473962985214648456),(1350,7969822195092963901585),(1351,1089975025887764626),(1352,8929066404872709161106),(1357,1396214294534086678),(1358,846779545692643467),(1359,74357866968201516813566098),(1360,133056679387341),(1362,122060556288083),(1367,1121521666105114777),(1370,9187586561773535764633),(1374,119310837670039),(1376,1121529912375042229),(1379,130307027779789),(1380,1094478076094898330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc2af82e30c59 0x181c459822509b2 0x28c1be860b1382 0x17842e385ab0b52) (w 0x14dc1bf853e86fb 0x281e1da857a86ff 0x844516c19f0025 0x28c1a68517029e)) (q (w 0x28c62f085ab0b52 0x28ce40081230e75 0xd3418f8a3106fd 0x28c62f086af09b2) (w 0x14f251dc5e10e4d 0xa3c3d985610336 0xc4c18d8363089a 0x28743db453d844a))) (q (q (w 0x1abc1be8a3b0a7a 0x28c51886091166 0x14f62f085ab0b52 0x69400189b702ed) (w 0x1fdc072878682ef 0xb401180d6834b 0x6840a0817309e6 0x1ecc102822902ee)) (q (w 0xc4c302850f089a 0x14fc50684db0ac2 0x126c24f8a83111e 0x28c1be86ad08ae) (w 0x178435785ab0b52 0x61c30441778a7a 0x136c3d9831f0a2a 0x14d429f88ad0336)))) (q (q (q (w 0x18e411c84571156 0x16a405186af02ee 0x28ca0bbc5e10b56 0x28742d4437d914e) (w 0x14f632588608a2b 0x22cc0cd85150a7d 0x270430582250f66 0x28c0bb860709b2)) (q (w 0x5de2f085ab0b52 0x18d228ac327072d 0x20322b0c2c112f2 0x1b3a302c74903b2) (w 0x1abe423800b000e 0x1b3e0e981cd000d 0x1ede0e981cd0f65 0x1fc400580070f29))) (q (q (w 0x67409f4795801a 0x18b420b85da911f 0x343cc48ab8c62 0x25e640280070016) (w 0x26de0b780c304a9 0x13ca50ec32f0061 0x275c1984a318bd6 0x293626284f29467)) (q (w 0x13b2527c327100d 0x8b41594a5b898a 0x298e17189d294bb 0x29960e581971291) (w 0x29a60cb855f0a6d 0x29be0ca81b9056d 0x209a52ec22514b9 0x72a1d9c3b30776))))) (q (q (q (q (w 0x1b6c0ac4a7582de 0x25fc41441598cb6 0x1d342da87489053 0x29e62e3862c92ff) (w 0xc123efc3270fbd 0xe1c2b54a7d85aa 0x18bc316819f070f 0x2a0e1188a5d14ff)) (q (w 0x3416a82030561 0xac60e381cd03a6 0x1f12542c19f0a7d 0x130c27747c58bce) (w 0x136450a4a938bce 0x18ba50ac4d7062e 0x8c41c3c62d070e 0x2a5e2348a38952b))) (q (q (w 0x2a0e16a8a830609 0xc7a54cc6eb13b1 0x18c21eac3d507b6 0xd343904aa391e6) (w 0x15da390c6090c16 0x3c42314aa78c7a 0xc4c1f34aa986d6 0x14415a43e587ca)) (q (w 0xf9e115823513c2 0x3624f0c4f70aed 0xb9434f4aab8076 0xc544d48508955b) (w 0x2ac624d89d08a13 0x2ace2ea82df0c59 0x18b255bc27f03e9 0x17543154ab98aae)))) (q (q (q (w 0xf761ee831e9577 0x22e255fc0f308c1 0x146a45cc63d0a86 0x62c2764ac3869a) (w 0x2b2e1b283a0958b 0x12741e780770741 0x26d44668800959b 0x12541798632919b)) (q (w 0x12f444286b4936b 0x1fe421b8756910b 0x2b461a4851a959f 0x2b4e21884370ebd) (w 0x2b4c3b484331075 0x2b5612481ca95a7 0x2b5e18a831907c5 0x15d256cc22b049d))) (q (q (w 0x26c10b45758dea 0xf256dc253049e 0x277c464403d8696 0x17842d84add8626) (w 0x1364226860695bf 0x2b8618b84dd063a 0x22da571c28d1411 0x2ac0704ae588fe)) (q (w 0x1322573caaf050e 0x105c31344c989ae 0x1c262f187088c4f 0x2432489c2791225) (w 0x343d9490d8bc2 0x255631d89548f67 0x11c24c2c63d1309 0x54c541447189aa)))))) (q (q (q (q (q (w 0x1c8649687209507 0x22224dac1551369 0x55c57348898c86 0x273631d89cc95cf) (w 0x29b249ec3131279 0x134c5294a6d8c92 0x174e26885d294a7 0xcfa0f3c4d303cd)) (q (w 0x10f40b0433f893e 0x295e3218a5682c3 0x31e06380050191 0x22b2064c49b1321) (w 0x18f443b48ad8bc2 0x1be632186f890ef 0x24f24abc00912ad 0x127c00c493d893e))) (q (q (w 0x158632085608033 0x15aa0b0c49b02c1 0x199c0364991836e 0x4643c640018002) (w 0x1fc43ca406d907a 0x1e560b78a9e8ccf 0x1c82574c365067d 0x146a575c5e502e2)) (q (w 0x23da4ebc4ed13ae 0xe8a576c4f50642 0xed44104aef893e 0x1ec4a34af18e7e) (w 0x259e2f5896695e7 0x21b257ac2c712a9 0xdfc2b74af786ca 0x13dc42d437f8a6e)))) (q (q (q (w 0x344be4af9909e 0x74c367800b12fb 0x343504afb839a 0x74c0e686cf0016) (w 0x20fc403827115fb 0x2c006870695ff 0x9ec580c84b000e 0x2c0e0c381cd04e2)) (q (w 0x1942519ca3309e5 0xad2582c00306d2 0x16d44264b0781d6 0x1aba584c84b108e) (w 0x3438388cf0b6a 0x2c2658480070016 0x14da585c8ed0e0d 0x340a14b0d833e))) (q (q (w 0x2c3e26b80070016 0x2c462f5817113ad 0x4f2589c1fd0f65 0x16d442e4b15801a) (w 0x13dc2fd4b1790c2 0x2c6e24f84669633 0x2c4a58ec0f308c5 0x2c7e15c82b705c2)) (q (w 0x942590c0730395 0x2c8e10589210056 0x176a54ac1531529 0x176e1c388ab0f62) (w 0x1ec6013802504a5 0x2c961a483470c19 0xaca593c0990571 0x257c44d4b298412))))) (q (q (q (q (w 0x176c0de88aa9657 0xdfc0de85369157 0x2cbe1aa8466965b 0x17ac598c171049d) (w 0x94c0b58b129667 0x222259ac5eb04a2 0x28444aa4b37886e 0x13dc2714b398c76)) (q (w 0x2cf60fd823c9677 0x2cfe52e8187161d 0x2d0613a827f161d 0x1d425a1c2df0569) (w 0x1c3b0800b001a 0x1c38647518ec2 0x2d16420800d0016 0x18dc13e816504a5))) (q (q (w 0x2d260ca88ec968f 0x2d2e0068007027d 0x3400580070f39 0x7fc127479d9046) (w 0x2d3e0ed8012969b 0x2c00680070f41 0x404023806096a3 0x2d43aa4047820e)) (q (w 0x47c39f4b53817e 0x2c0074b558236 0x2d464188b5096af 0x2c00680070d41) (w 0xba418246a1907e 0x1abe00686ae96b3 0x8fa5adc63d0d69 0x6e459f4b5d817e)))) (q (q (q (w 0xe2e1c5856e96bf 0x13540bd82230289 0x23342ea891a8adf 0x2cc631b8b3096c3) (w 0x181a1c4c3890201 0x217a303c4dd09b2 0x1d8a5b1c64b0c8e 0xc9c1ca4b65823a)) (q (w 0x2b2e24f8aca96cf 0xb2a5b4c46b0d1d 0x67c55642c98592 0x11bc23586a48597) (w 0x2da62378b6896d7 0x28da5b6c58915b5 0x80c15a4a3782e6 0x13b40c589d696df))) (q (q (w 0x98c12d865a96e3 0x15dc2f9861a96e7 0x2dd602c80fc8be7 0xdac03780590e69) (w 0x1bb4293405981e2 0x2dde1b287928e6b 0x28a25bcc07b1291 0x3a43274a2986ca)) (q (w 0x2df628389dc96f7 0x2dfe2a1873516b5 0x14ea152c2a50c69 0x12da1b1c55906c6) (w 0x1f5c2acc49d079e 0x12341ea47d7893a 0x277c5c0c4b70966 0x56c1204b8390de))))))) (q (q (q (q (q (q (w 0x2e1e0d0853e970b 0x26025c4c3c11279 0x11ec240498193be 0x442240c49b0632) (w 0xa1430546698cd2 0xf044ef4b8b8b96 0x2e364ef84b28783 0x36c06b80211289)) (q (w 0x17125c7c22d0466 0x39415145c58802 0x89c115862e8547 0x2e4e24d84609723) (w 0x2e5620e843d0965 0x12cc25a843f07a9 0x2e663218b18972f 0x19545bdc0e716f5))) (q (q (w 0x2e7614283049737 0x12da5cfc9951191 0x12444718ba1932a 0x12444ca4ba3891a) (w 0x16625d2c4b5096e 0x12fc2e2c5950b8a 0x16e42ca470b8e16 0x51636c8145097e)) (q (w 0x1c2a2dcc0a30421 0x236c259470b8db6 0x257c028833e974f 0x65c29d4ba98a7e) (w 0x28fe2f28a3e9757 0x14ee0d981bd0a75 0xe1a1eec3d707b9 0x2eb60a985d5044e)))) (q (q (q (w 0x28f62f5818d1479 0x2a1e2f48201150d 0x17ec2ff84050b85 0x283c375852a880b) (w 0x93a5d7c4bd0b87 0x22225d8c227045a 0x12ba54bcb39152e 0x59456d4bb393be)) (q (w 0x2ede4ca84b2976b 0x9325dcc3db11b5 0x2e3e113814f171e 0x227254ec19d1539) (w 0x4f412a489d8c6e 0x2c4c00680070016 0x6d417d4bbb8c6e 0x1b0a5dec2b50572))) (q (q (w 0xc2c2134bbf87d6 0x1e44f24bc1860e 0x2f1601c80dc9787 0x72a590c19f1641) (w 0xec43a34bc780f6 0x2a1d9c3b30e7a 0x143c27843e787ce 0x2f2e31e88369793)) (q (w 0x129e4a684a70ea9 0x25364a689870eb1 0x2d2a27dc63709f5 0xa1c30549878016) (w 0x18dc3034b4b8baa 0x9f41398bba8c0f 0x1aba5ddc63704a2 0x98439b46af908e))))) (q (q (q (q (w 0x4f41274bcd8e96 0x2f46003800b179f 0x29ea377c64f0ddd 0x261c15c4a7b85ba) (w 0x2c4c5dd4bd38f66 0x2f560b58ada9777 0x2f5e26a84d10bf1 0x287253dca7b0c15)) (q (w 0xcc061807502ea 0x287602d810282eb 0x2d0e0058b131685 0x2d5e003800d16ad) (w 0x2f4e16f82e317a5 0x3fa5ecc22b0f65 0xbcc50e4bdb80ba 0x1836289860c943b))) (q (q (w 0x2f425eec0ab01ad 0x4025e8c6370f66 0x2f3a5efc0ab05e2 0x3c40768bcf8282) (w 0x9f459a4be18c6e 0x9f45464b359776 0x157c1798a78951b 0x11c619d847094f3)) (q (w 0x2d42583c209160d 0x7ec36f4be384fa 0x18dc147860c97cb 0xa1c2e5860a8c1b) (w 0x2fa619384e697cf 0x2c025f5c2050569 0x1bca5f6c68d04c2 0x2fbe0058007001a)))) (q (q (q (w 0x2c003800d0de1 0xbdc0df80fe97e3 0x16ac05188b2837f 0x16e42d542f78b52) (w 0x14da2dcc6370b52 0x1a1c13748b38382 0xd5423484648d0f 0x2fd62e5860897e7)) (q (w 0x1dda4a0c3ed1281 0x6cc4c34bf78232 0x1fdc58c87f897f3 0x48c39847f38fe6) (w 0x8d42d54bfb8232 0x21825fec637044e 0x1f325ffc6490c7e 0x345e84c0185d2))) (q (q (w 0x300e08a877c97a3 0x93c27d80c10279 0xe1a27dc63704a2 0x2a6a1c3c1530b9e) (w 0x4cc4054a9b817e 0x47c3ac41338eca 0x1d42603c125180b 0x48c08f872f03be)) (q (w 0x47c08c874e9813 0x2fc64228bf09817 0xfea606c32710a1 0x1d045ab4c0f930e) (w 0x304e2508ad29823 0x30560ef81eb17e1 0x305e091811f0e5d 0x243260cc50b0f65)))))) (q (q (q (q (q (w 0x257c5824c1b8f66 0xd461758350960b 0x307643089cd10b9 0x2f560a785eb17a9) (w 0x217a275c4d909d5 0x1c58a4c1d983a 0x13dc34d4b158016 0x30861158216983f)) (q (w 0x29b433286130ae9 0x15d61d884f71112 0x308e3e782eb17e1 0x2fec3a087cf16ad) (w 0x3044e34b578246 0x6161b28184938f 0x1d143a3854313c1 0x2c5c5024c258e9a))) (q (q (w 0x27f2502c85d10b2 0x215c429884f0b6a 0x7945f7484f90a2 0x27f62a189fa90a7) (w 0x5ae2f5816b1589 0x2fba613c13f0a7d 0xb5c4294bef8f02 0x28243c0830505aa)) (q (w 0x30a6219876490a7 0xeee39883bb0f0d 0xe2a615c5b51111 0x4dc2b741c38386) (w 0x15be0f28c148717 0x2572284c3170a11 0x20fc57e495d893e 0x2a561168a9495fb)))) (q (q (q (w 0xf9a3e5c49d0f95 0x190c4f043e789ba 0x30266048c0693c3 0x2e3a245c48b0e49) (w 0x12745d14725845a 0x2e8e22a82b6971f 0x1b4a23bcbd708ed 0x179c2d446d38c96)) (q (w 0x17a45914bd7898a 0x22f62f588bc9647 0x122a56ec31715b9 0x18f44ed448b8b9a) (w 0xacc26d87b28b9b 0x21e2495c92b0a6e 0x20a641388251052 0x276e42f8a0510a1))) (q (q (w 0xfe4205831912e5 0x2c5c4cc440b9276 0xae24b9c76510be 0x6dc4c349998282) (w 0x28163d98c0e836f 0x20d25acc27116b1 0x91c1594c0f8a86 0x2c0421b89ca848f)) (q (w 0x1cc260ac7511612 0x44c3c64c2d8236 0x30c60898786985f 0x30ce16b82d51601) (w 0x2d4234fc2d90d3d 0x277c25b4c3585ce 0x11e423d83d5186f 0x30b261dcb971873))))) (q (q (q (q (w 0x1072616c9e30226 0x18ba21fc4b3087e 0xdfa485c4b31216 0x4f45194c3d8382) (w 0x30fe003800b001a 0x4a620c47d11cd 0x8240a04c4383a6 0x24ae0cf892a988b)) (q (w 0x1d8a623c4310fdd 0x7344954763886e 0x281c00c88289257 0x19944bf86f50e1e) (w 0x31264ac84f71112 0x1d3c3b38af50ed5 0xe9c2578469086e 0x199437a87190af6))) (q (q (w 0xdfa57ac42909ee 0x1a821bfc2d7033e 0x186c38f887510f2 0x2fc43a88543086e) (w 0xb5c5a28b090f76 0xdfc61982bb05aa 0x95c1388c148e3f 0xc1260ac1cd03a6)) (q (w 0x135c587872d04e2 0x312e0e681d31622 0x1cfe5fd8c030e7d 0x222457e4c0383b2) (w 0xb9c5f88b011612 0x300c5698c15060a 0x313662581cd03a6 0x2c2457e84311111)))) (q (q (q (w 0x1f3c6118b511602 0x7346258c4d14ce 0x299e0098c0303a6 0x1d445f884370e21) (w 0x2c0c57f8b4511fe 0xc14495825704e2 0x1c7c0e681d305fa 0x29244ac801303a6)) (q (w 0x150c37b89e08e23 0x256457e837f168a 0xb540e98bf10576 0x30cc5848a490372) (w 0xb5447f801303a6 0x1c4413c83050372 0x2184234895486ff 0x10a457a84b310ba))) (q (q (w 0x309408d89e28def 0x199437a8719109e 0x44c3c147118576 0x1c444f18c311892) (w 0x312c60a830503b2 0x1bdc56747118026 0x299c38887631422 0x312c60a83050576)) (q (w 0x1d2a37bc37f0026 0x1bdc3c58769024e 0x2cda37bc01303b2 0x1d445f88b011612) (w 0xc1437b82e715fa 0x312c0e681d3182a 0x11142a346f78026 0x20a425a84b706b6)))))))) (q (q (q (q (q (q (q (w 0x1c3c52b8a07074e 0x2224332897f0dea 0x4543a3435b89ee 0x3821adc35b0f0e) (w 0x1d0a01ec4b7007a 0x10a41ad8783022a 0x8cc39280c3007a 0x7640e982f902ae)) (q (w 0xf613c8305039a 0x2bf45848a970d5d 0xf41738c2311fe 0x312c0e681d314ce) (w 0xc1415d837f0026 0x1e2a01ec6f704f2 0x2c043a582e7022a 0x1bdc13c8305007a))) (q (q (w 0x4c0e981d9039a 0x20f201ec675169e 0x30c43b242338862 0xd6e089877c85f3) (w 0x2a9a1bfc14f1769 0xb1c15146f794a6 0x1c4613888728547 0x1c7e580843116a1)) (q (w 0x1c9642f8431106d 0x2fea3b1cc470ff1 0xc14177882983b2 0x2c043508c1f04ae) (w 0x7345ac81d316a2 0x74c5f8803d0026 0xf45ac8013039a 0xf40e68b590e3e)))) (q (q (q (w 0x5b2427c01303a6 0x13dc3328a57074e 0x12dc1d3889482db 0x13dc427816d0852) (w 0x74c5f88b010d42 0x4c01e8b59039a 0x242a01eca49169e 0x261a0b6c49305de)) (q (w 0x7f43db484f832a 0x203247fc209112b 0x201c40588111856 0x19d4218803d024a) (w 0x24ae05884249217 0x25fe15b82e31685 0xb9454e8b070f31 0x284613e8bc493c7))) (q (q (w 0x6664bf81991685 0xadc15a8209027d 0x299e05380d692ff 0x40454bc2f10019) (w 0xec553c495143a 0x27aa567c0a70072 0x82415c49eb8342 0x4945fb4af5833e)) (q (w 0x2bf409289e295fb 0x8a45ba8afc93c7 0x203257fc217044e 0x2c0e0928809097a) (w 0x2c14583c1250ffd 0x139427183271606 0x2c164ac824d02b6 0xfac59bc48908c1))))) (q (q (q (q (w 0x2bfc58280b10846 0x10c457e84a106fa 0x11dc1db873295ff 0x24ac21183250802) (w 0x162421884f70162 0x28741b3879c8e67 0x12ec543848908c6 0x59427284e3064e)) (q (w 0x17a4399825302b6 0x2bf41be861115fe 0x27e4332870f0dea 0x235c4c58867113e) (w 0x307c12b84f70942 0x13964f184311112 0x1394399c125100d 0x24ae092879889cb))) (q (q (w 0x24bc55344e589ca 0x299c06d80390076 0x12842188c1f04ae 0x2bf4250837d014e) (w 0x1ccc01e8c070182 0x4c485803d09ca 0x278e0788afc89cb 0x251606d894501ad)) (q (w 0x18bc581855f152d 0x112c24a84e31362 0xec2f4815b125e 0x94412680db0072) (w 0x222412b85b314ce 0x13dc46b898b183e 0x2bf4250837d180e 0x26404984310e66)))) (q (q (q (w 0x13944f1892b013e 0x202a24ac90b007a 0xf424a84e5824a 0x17a4106858a892b) (w 0x242e07a87068b17 0xf424a8125101d 0x13602a804c892b 0x266657a819f1331)) (q (w 0x1ffa1e4c3c912fd 0x2842d8497f949e 0x49440240a1813e 0x278e0e887b29363) (w 0x4c25081dd06f9 0x2502543c03d092a 0x10241fc494187de 0x2a9e0b78b78952f))) (q (q (w 0x213a3aec11d0eb9 0x1b52427c1cb030e 0x161a36ac00901ee 0x1b5a57ac4d909b6) (w 0x14c2314aff8bd6 0x13ac3714b0386ce 0x1b8e51e8bd489d7 0x2742582ca2d0a6d)) (q (w 0x18a5a1c31907e6 0x1dc2031c0890376 0xdec1b641bb833a 0x2dd6422831e968b) (w 0x183a3e2c7c50b59 0x54426e84d90522 0x8bc057429182ae 0x1f6a117c0d901be)))))) (q (q (q (q (q (w 0x18ec430494d929a 0x18f442f4b798c86 0x45c3984bb58c76 0x2d543af47318242) (w 0x2c1c4104b55982e 0x2f160928808960f 0x4743af4bd5906a 0x2e72601c80117ef)) (q (w 0x44c3ac4b9d85ce 0x4743a74c158eee 0x308e5ce8b50982f 0x12da612c2190bbd) (w 0x57411f4c2b87b6 0x1904405423f84c6 0xa2c4d14c318c7a 0x2de65bc88629347))) (q (q (w 0x30ce0f287cf0f75 0x20da60bc117182d 0x74c5874c0f981e 0x1cf2623c7cf039a) (w 0x202a39ec7ff0242 0x1f6a48bc91716c6 0x1df25b1c94d13de 0x2bf657e8801022e)) (q (w 0x3126324864d1015 0x312e4158643104d 0x30040e681e517dd 0x31360ec8b549803) (w 0x4ca451c8a31015 0x191c40841338762 0x305248ac91510c6 0x45c4084c15982e)))) (q (q (q (w 0x2ed45bc4c4f8f1a 0x8140ca87b296f3 0x4ae54e812a98a3 0x314615b8c510569) (w 0xaca5e4c1671791 0x4ac45480eb027e 0x303c41e412b953a 0x30c429e8810981f)) (q (w 0x2ffc5e5883c8a7b 0x2ffe092883a9797 0x306a618c1250fc1 0x144c2c34c1b961e) (w 0xf9c168800a98a7 0xb440c58ab685a3 0x50401281ca85a3 0x29d21f3c2090492))) (q (q (w 0x6e44824ab7804a 0x2134320880498ab 0x315e0e88012909b 0x2e2a62cc11b0e75) (w 0x18f43dd4b8b8bc2 0xa2c1428c5b97e2 0x317e0cf8b2c98bb 0x1f4a630c3210729)) (q (w 0x2b6430546058c0a 0x11a44c24c6384ea 0x2c7e0798b1e98cb 0x2df21bfc18706fd) (w 0x31256cc27515b2 0x28ba633c0030012 0x1f4a517c6450862 0xa0c3574c6983b2))))) (q (q (q (q (w 0x31a43a44c6b8512 0x31b6092880d0246 0x442043c087020d 0x74c3e9466d8cda) (w 0x31a408d874898df 0x7343e94c698ece 0x1e2408a86048fa7 0x6e463786af05ce)) (q (w 0x31aa302c2fd060a 0x181663486050fa6 0x199434b87190da5 0x1abe32082c10c6a) (w 0x1d2430281211019 0x45c5c187888da7 0x20346368839108e 0x1d9a369c6d30c0a))) (q (q (w 0x181440686d3023a 0x1b4e0cf89e48c0b 0x1d261a383410d7d 0x5023b3c16f1135) (w 0x2c9a3c4cbc700f2 0x46c3ac47d38412 0x3d404e893a908f 0x31a60d1880e964f)) (q (w 0x4f2632c2bb18c9 0x94c128816f0412 0x31be0cf877098d7 0x4a638c1711461) (w 0x315c4bc4c738ea6 0x2a8c592818718eb 0x18b42ea88050c6e 0x161c2898c749547)))) (q (q (q (w 0x17544008c491546 0x2a8e48d88cd0c5a 0x8b44b4886b0c15 0x4a592c637046a) (w 0x20046248c7583ae 0x31e6479862a98ef 0x25e263dc1b91545 0x246c5928c7b18ee)) (q (w 0x31de5518805119a 0x144c4bc88f312d1 0x31dc2c385110372 0x20144008c491546) (w 0x31e2551c8cd1236 0x20dc28888cd1062 0x246c551864d0c96 0x175462b8b5098ef))) (q (q (w 0x246c2c3851318ee 0x19343258837119a 0x315c41b4c779546 0x315e551864d0c96) (w 0x246c5b08b250c59 0x2a8c3268831119a 0x31d441b4b2598ee 0x2d4263bc64d0c96)) (q (w 0x19345928c7718ae 0x2d2c5a84aa39546 0x2fdc31b8aaf0c1a 0x192c41b85650ac6) (w 0x246c4668aa309b6 0xa1c6034b259002 0x30125a5cb251236 0x2d845a5860b155e))))))) (q (q (q (q (q (q (w 0x158c26d891b0c6e 0x19344668aa31892 0x3346034b4b964a 0x2abc3064b61964a) (w 0x18345b087588c1b 0x15942b18b4b12f2 0x136c5928c490c9a 0x183648d88cd1546)) (q (w 0x1832551c22d0c5d 0x1bbc2aa460d8936 0x1bbe4c684b48aab 0x14f442686cb1229) (w 0x12da365c60d119a 0x245636588cd0c1a 0x14f448a83d91319 0x1b2c25988cd109a))) (q (q (w 0x25f229ec8cd0c1a 0x12ca365c00b000e 0x183431c484d931a 0x25e43268b50919b) (w 0x20dc3258800922b 0x55448a497d9892 0x2452592c15702a2 0x14f4559862d05c6)) (q (w 0x201a289c5131567 0x2c925a5c8330c9a 0x20225b0caf5079a 0x274a5fbc8350c9a) (w 0x17842d64c0594ba 0x87c4be4c498b8e 0x159a10fc53d0c1a 0xa1c30745838b06)))) (q (q (q (w 0x20e4326880c98af 0x87c05d837c98ef 0x1e402b40bb8a7a 0x1361b38053009a) (w 0x14e48b844312f9 0xd1c02bc60d0969 0x87e05d853d08fa 0x191e580864712f1)) (q (w 0xdf210fc21f06f9 0xd7c5b0831f087a 0x246a63cc0bb043e 0x2d844798c7914aa) (w 0x295629e860d043e 0x265263cc1cb0025 0x25f423e8c7b91ce 0x2ec1af8a55122e))) (q (q (w 0x238c25a4a558a7a 0x25f423e843d11ce 0x14f405d860d122e 0x102418783f898fb) (w 0x183447989650f26 0x295429e821f0176 0x191a05dcc7d16c2 0x1e4c0a481470296)) (q (w 0xf3423e89831606 0x295463e80bb1236 0x4a05dc53d0c1a 0x17842d4414780f2) (w 0x192c402831e8293 0x25a4323421f96ea 0x192e0ee8012861f 0x15c4b4c0bb12fa))))) (q (q (q (q (w 0xf441e7897c9307 0x11f44b440bb8176 0x2ee05d853d1306 0x2ec3ff864d1041) (w 0x64c0c8855492d3 0x20bc32688028aab 0x23cc2b686228c9b 0x188e63a897c8adb)) (q (w 0x5f437281910cdd 0x139c2828527026e 0x1b1444186ed09c2 0x245410c8b53084a) (w 0x15c42f785e50c46 0x31dc25e864d12fa 0x2d2c193844917ee 0x10a419a891b12d2))) (q (q (w 0x14442a08565119a 0x14f430689e90ada 0x2c944be891b0176 0x144403888b48a23) (w 0x25f448d853d0c1a 0x314c3018ab280e3 0x246c29e8557116a 0x180c289451192fa)) (q (w 0x144e4be891b0b0e 0x1a7415981f10b89 0x141429386e5031e 0x1b0444186ed0e06) (w 0x8645a984250d8a 0x15c42f784290c22 0x25a4193864d12fa 0x12f429e85e5066a)))) (q (q (q (w 0x2fdc48d85e118ee 0x69c02a86d48b8b 0x171448a89d303ae 0x17942f089890c52) (w 0x15942a080bb0c1a 0x14f44be8563155e 0x233418a8b251236 0x232c28885130ada)) (q (w 0x14f43068b4b00e2 0x2c944be891b0176 0x283435684c280e3 0x1c42f18507116a) (w 0x246c05d853d0c1a 0x1a9c4e8407192fa 0x183405d886b07ae 0x25f403883dd0812))) (q (q (w 0x24521ebc53d164a 0x14f40e881d71576 0xf841c2897d1236 0x21ac1a3801307ae) (w 0x1c605d8b2500e2 0x1c4256830f0a79 0x14f40e881d718f6 0xc3e03883d3095a)) (q (w 0x136c2ab85810839 0x2ec29e860d061e 0x2ee03883d3095a 0x16bc2d684c90f89) (w 0x2ee05d8012861f 0x191a1ebc4a71299 0xf760ab815102aa 0x11f403880bb00ad)))))) (q (q (q (q (q (w 0x220202bc0710a7a 0x87c247860d0636 0x245c29e8053087a 0x143205dc05700e2) (w 0x183405d866b070a 0x10f410f848f0636 0x1c402b8053122e 0x2643cc40538a7a)) (q (w 0x1c644d801280af 0x25f4029860d0965 0x2be05780d88177 0x14f44be847d0175) (w 0x87e4648ba68177 0x2ec306853d00a6 0x160a1eec91b07ba 0x2ea1ecc3d307b2))) (q (q (w 0x11f421ec37d0c96 0x1594535448f8a7a 0x301c08e8800894f 0x14c1ec84ae8993) (w 0x183424788e70176 0x14e29e83dd087a 0x2ee2ca870511ad 0x4a1ecc1d50025)) (q (w 0xc9427043dd82ca 0x2cd2247c4c1087b 0x73400945078182 0x144e4fc84268a23) (w 0x283a29ec1950025 0x89c2d645578b2e 0x22ca2b1c637046a 0x2bac0094565832e)))) (q (q (q (w 0x16061b28b1a8adb 0x10fa2c1c49117b5 0x230a21fcadd0c02 0x40201ac0350186) (w 0x2ba2cbc2bb08d2 0xada057c315068e 0xa145fa434785b2 0x150c31e8a128b8b)) (q (w 0x183663084f08c07 0x2ff415a84590b61 0x59c5624623840a 0xe8c1af891c8c53) (w 0x852323c8970742 0x1114615464d8146 0x1a765cb88db0cdf 0x2f1a28fc49f0a3d))) (q (q (w 0x2f1c00946c182e6 0xebc1d586a48dab 0xc140c38bf88f8b 0x22d60c58ad09167) (w 0x18dc51584ef0b0a 0x1c6e160871a9187 0x151a464c5b513f5 0xd061d083a30682)) (q (w 0x11f4465c49b0969 0x236e0ec8012919b 0x4943a389159016 0x23c248bc8370246) (w 0x3d437848f18bd6 0xb7c1718bf09237 0x247608b880a85bf 0x2fc416e82d50f0e))))) (q (q (q (q (w 0x25a60dc8165129b 0xf224bec1170f0d 0x1bc24c1c96902de 0x5bc4c1809f01ee) (w 0x14c13d8b78941b 0x3ac07786f09427 0x65450682b294ab 0x242448d4a0d92d2)) (q (w 0x5944228a0d1626 0x24260b7898312d2 0x202a48dc1c51651 0x1edc4b4c7470242) (w 0x72c0fe898380de 0x244848845049a 0x6e45f84a0d833a 0x284a535c22d030e))) (q (q (w 0x2832509c05305b6 0x12c1e44a0d94d6 0x67450680030396 0xb5c5f843c99212) (w 0x952506c22d04ee 0x23fa123c24d048e 0x1c144ed48ff908a 0x1d1a559c8ab11ae)) (q (w 0x2b160ea8abb8242 0x6e40de85371565 0x17945628bf1032a 0x26ec4b38c6b12b2) (w 0xf240fe81f11212 0x2ace47f880b00a6 0x211442780731575 0xf2410486f103fa)))) (q (q (q (w 0x242455988ff1016 0x23fe4a1891e8793 0xf241268a6b048d 0xb944be42479212) (w 0x2fc4387827d12e6 0x283411686651016 0x93412b89bb1426 0x65448482550bca)) (q (w 0x2fc24a1c3c9048e 0x176a506c27304fa 0x1d9421b8c1d152a 0x67c0ca8943141a) (w 0x95c2f2885f048e 0x26ec1e4824d04aa 0x47440542479212 0x2fc43b282770793))) (q (q (w 0x1bc0f745db941a 0x9c41e449438396 0x176e50687650bb6 0x176c0ca8a6b0565) (w 0x1bc22edc247048a 0x91c0e58ab70096 0x1b2c16a891c9427 0x12c3c388450372)) (q (w 0x5940b786f114aa 0x91c3e982b91426 0x72c4c183e6923b 0x211448e81fd0492) (w 0xf9a48ec2470fa6 0xf9e12481cb0096 0x91c48e82b3056e 0x1d1c5c18786923b))))))))) (q (q (q (q (q (q (q (q (w 0x48408b8765106e 0x260e422811d024a 0x19945e9870f12e5 0x93c3b2816504d6) (w 0x176c422863709f6 0x14c15682a910be 0x260c48e819d1016 0x131c49a49739016)) (q (w 0x67c49081710786 0xb5457d4983833a 0x176c4c1884512e6 0x24740e3891d048e) (w 0x1d9418283c892e7 0xad404c86f10186 0x91c2ed819d0496 0x1d92125c91d12e6))) (q (q (w 0x24dc3db80c30792 0x92c127820903fa 0x91c2ed819d108a 0x246c378424b923a) (w 0x6744b9824b02de 0x267c270424b923a 0x235c50d898b0852 0x1bc21e4c327097a)) (q (w 0x91c59189830fa6 0x265c519491d8bb6 0x209c1e4885102e2 0x17942ed82470162) (w 0x1f40fa43c98496 0x179436b83c880fb 0x247442e84c30496 0x2adc37843c990b2)))) (q (q (q (w 0x1f4e123819f0fa6 0xf263e980530791 0x2bac48d823517e1 0x24dc378824f02ca) (w 0x92c0e685e5048e 0x225412741658bb6 0x21140b280050056 0x92c2f285db048e)) (q (w 0x14c50741658792 0x165438187b70793 0x25645958859097a 0x594004884510a2) (w 0x93c0fe81f110ba 0x24842d9824b0bca 0x2af45e446f18bb6 0x18223e9c5e50a5e))) (q (q (w 0x2f0c3e986f10316 0x17940b2819d048e 0x2c4a123c5db0496 0x93c42282470372) (w 0x24142ed824b0bca 0x15620b2c90902ca 0x12741e780770682 0x91e24e83cf096a)) (q (w 0x92e3c281171011 0x176e3fc82610fd9 0x1bc640781170f15 0x2002123c2470025) (w 0x152400947d3980e 0x225654d82b490bb 0x166c15a871508c1 0x166e2f086370b3a))))) (q (q (q (q (w 0x288a20fc41f1245 0x474397459d83f6 0x246e2f38a5a9213 0x19a615180e50cd1) (w 0x109421383fd07e1 0xda61b48b8687e3 0xe021fec3651751 0x1224318438186f6)) (q (w 0x894459463185ca 0xd3c4c7491d860a 0x1f21a7c0d701b6 0x7f4105818b0bca) (w 0x75c4f1407d848a 0x1eca4b9c1fd1247 0x179449681fd18aa 0x1f603e8249048a))) (q (q (w 0x173205dc4bd0175 0x126c22649838762 0x263c2218b54931f 0x62c0fa86090826) (w 0x7f455b8bf903aa 0x17944968c450186 0x300a4c7c013048a 0x249c4194997980e)) (q (w 0x263e4c781a2924f 0x267e300886f176d 0x23523e8c1650fa1 0x25cc00948d593ce) (w 0x278e12285e5125a 0x20da4f3caaf0189 0x67456a4a139852 0x8240624a55931e)))) (q (q (q (w 0x2412062c98f0006 0x926009898f0492 0xe3203ec07d131d 0x189452a804f008a) (w 0x18241f289e70c4e 0x82c0c581d503ea 0x6644f180030412 0x9142f2892d0556)) (q (w 0x4c03e8249131e 0x263c17182d083eb 0x111c009807d125a 0x179412280c503ea) (w 0x26c441840c58492 0xecc578883683eb 0xe3624e88d485a3 0x4a1d9c5e51221))) (q (q (w 0x179449681991786 0x31412482a90556 0x4a062c245131e 0x2b8203ec0c500fa) (w 0x3162f2892d0502 0x6660ce80f70571 0x3132122c1cd17a1 0x74c5ac824504f2)) (q (w 0x113c2d442459206 0xc0c5e842498c6e 0x76c536884484f3 0xba413c88e708d2) (w 0x127c411871f05da 0xbb417481d304f2 0x7643a54245848a 0x74c0e68b0084f3)))))) (q (q (q (q (q (w 0xc0e08c878b0e22 0x131c22b83c50785 0x2f2a1e1cbfd0ac6 0x20cc41a8885169e) (w 0x13ec089875e878b 0x20e44ac83c513d6 0x127c41083270786 0x56c173877d05d2)) (q (w 0x94459888331762 0x2d441388637044e 0x9c418281cd03a6 0xf0e0e681d316a2) (w 0x20ec4f0865f16b5 0x8d439687211066 0xc1441e88371762 0x20c431b8b59169e))) (q (q (w 0x2d4413883c30a82 0x20a21e1c1cd03a6 0x2f421e2c3c30e22 0xf140e6827b018a) (w 0x127c2ba879c87cb 0x2c4438f87bb0d42 0x2c3c1f282450606 0x74c5a78bf10c92)) (q (w 0x9161e181cd078a 0xed41ca43038026 0x60c49f89868787 0xf961aa89d8878b) (w 0x13ee24d83cf1749 0x91648882450c71 0x18e431b85e50079 0xfec5d18b908aeb)))) (q (q (q (w 0xdec1d1462585b6 0x6040f64627874a 0x2fc43218b0083db 0x7945ac81df0e43) (w 0x15d40d1872d96f2 0x5b6388816c8f3b 0x1da2122c2450025 0x1d2c3c588d9024e)) (q (w 0x17a40b686431096 0x1c4648c8b79048a 0x1e1c46c81270ec9 0x5b438888450e8e) (w 0x24645bc82450bd2 0x68c3ce85751896 0x9c45d88304824f 0x91603b83a282db))) (q (q (w 0xc0a093cb4f024d 0x94a093c1270936 0xf3457a407d80fa 0x15d60b7801284e3) (w 0x6d41e28b0f120d 0x60c10585e9135a 0x94412a8ac9045a 0x20320c1c20b0bd2)) (q (w 0x14c40488070176 0x6d6242851e8177 0x93a12ac15314c5 0x21ea03ec5e500fa) (w 0x126c34e43c5864e 0x5a413e824c890b 0x104c440469d8186 0x1d44bb44138966))))) (q (q (q (q (w 0x1e7603980128e23 0x6da414c07b0025 0x2cdc57e41b789b6 0xe5e530839690f7) (w 0x29da440c3030079 0x45439d48d585ca 0x2f22482c7310eee 0x171c0a449078bc6)) (q (w 0x24b65a780528293 0x14a264c0cd0991 0xc64245472d8e5a 0x25de13989c68917) (w 0x23fa4c7cc5d00a5 0x191454348ff8bd6 0x26c62f28c628c8b 0x2b624e3c009164d))) (q (q (w 0x18dc31149e38bca 0x279e0de8b0c8c47 0x1462046c49d0119 0x14c543451995ea) (w 0x2be1a580ae94ab 0x28ca1f3c2af07cd 0x18f44fe4a5b8c6e 0x2506185894093fb)) (q (w 0x1552530c05316c5 0x263c5bc45558272 0x17162f085c4931f 0x132322c5ef0c89) (w 0x190c60f404d893e 0x18ee31d88c894c7 0x1a320c6410e35 0x219238dc2890506)))) (q (q (q (w 0x166c2d748c986aa 0x754580459b8b62 0x21b43c883a094d7 0x1e4616289528743) (w 0xf2436c355142d 0x2202181c303125a 0x2de2181c3031232 0xf423e8881969e)) (q (w 0xf24a9c3030936 0x2206181849b1102 0xf4c20486a71561 0x233424d88e7083a) (w 0x7b4265824e87a7 0x9dc0e9862b0bd2 0x1c841c288ef11d2 0xf4c39683e315ae))) (q (q (w 0x237c2598b59135e 0xf4093838f119a 0x254c181849b1102 0x49e0338c10807b) (w 0x7b616d89031409 0x142c60c8b15049d 0xf42f2827b0bde 0x5b411a856c84ef)) (q (w 0x1e3431e878682db 0x17940b68276846b 0xf40d7827b0372 0x1d7a01ecb4f1886) (w 0x4020b6cc0b06b6 0x60436341af837e 0x14004807e837f 0x40e0818afc84ef))))))) (q (q (q (q (q (q (w 0x20dc41d887103ed 0x2ffc40741f79232 0xc0e2ed87d884f7 0x1f9c405826110bd) (w 0xe160e7801286b7 0xafc3ba82cd0ff5 0x10762e787be857f 0x119a265c7890395)) (q (w 0x1cfa285c463134a 0x25c22b6cb550f9e 0x1afc1b288e311a6 0x1a9e54280128bb7) (w 0x6de29a81b70a7d 0x2f3a35fc95d1291 0x18dc1398977113a 0x14cc0e288c28d8f))) (q (q (w 0x1e2660688268e5b 0x31e23dfc0bf0fc9 0x2abc55a47d982b6 0x4ce09984aa8fcb) (w 0x220640583b10ffd 0x5da461c1d306f9 0x2f9a0bbc5cb147e 0x1f7c3df48df8bc2)) (q (w 0x1efe21184210d86 0x1ffa3efc1a11285 0x23be02988071436 0x22ea481c0f315c9) (w 0xf6c4cf494386f2 0x19bc2a34953974a 0x12745668559172e 0x126c33786ee8a8f)))) (q (q (q (w 0x1bbe08a8bee8ab3 0x202c40388a5101d 0x12f44d048a580a6 0x4543c24971864e) (w 0x171c4e0499f8e8a 0xf41778294934b 0x1f6c0908736852b 0x26964d28c1a85df)) (q (w 0xb8e23e82e311b9 0x23765618ad1096d 0x9ac3b9803d0eed 0x1d743ff426b84ca) (w 0x28161188aa29383 0x1d3a50bcb471775 0x814459426b84d6 0x29f2459c2b5056e))) (q (q (w 0x5ec2714a6d850a 0x131405044e382fe 0x178417b860a94ef 0x18fe31f89fa85ef) (w 0x4d609a8749063d 0x1d260298a4f13e5 0x1d22526c5e71499 0x1cac38e4a4f86aa)) (q (w 0x3054222822e8e57 0x201423c847f131a 0x231c1cb8110845f 0x109436486c51132) (w 0x3241f5872a872f 0xe5c05a875913be 0x25fc11784b30852 0x14c24d85db0ffe))))) (q (q (q (q (w 0x8be5268807100a 0xdf21cbc27312f1 0x74014822f0f3a 0x1940028025004e) (w 0x12c0768798803b 0x1ffc0328748804f 0x9c23383550b02 0x12a438e4027803a)) (q (w 0x227c35889f916ce 0x200402980650ffe 0x1e64554847f028e 0x7401383eb07ee) (w 0xec4c6402789be 0x2bf461c8c14828f 0x20140278463120a 0x293c3ff422f804e))) (q (q (w 0x1e641fb858108ce 0x137c00e8065045e 0x12cc0a380d8845f 0x2bf460a80c913be) (w 0x26320a3c80500fe 0x176c06489df068a 0x22344028afd182a 0xfdc0498099028e)) (q (w 0x9c117804b0f32 0x7744404027803a 0x14c44f86b116ce 0x20041be80130ffe) (w 0x194013849b093e 0x56c4508240804f 0x1f6c51981f1017e 0x29dc2c585810b62)))) (q (q (q (w 0x13144af879907ee 0x14c01388070bce 0xb545f5401d803a 0x24e16a87c8804f) (w 0x201439d843f108d 0x1cbc3a0843e828f 0x51e0a3811d0242 0x8be482847f06f9)) (q (w 0x22921a2c0e315d1 0x149440885410ace 0x5d440384bd13b2 0x1bd437684c90eb2) (w 0x201402986650d6a 0x5d601e880b06aa 0x20340ba83651011 0xf441e583cf007a))) (q (q (w 0x189c1d283a3074e 0xf43cc849f00ea 0x159e03a8aca82eb 0x157c06e8a11072d) (w 0x4d44b28535081e 0xf4402831f0032 0xe64400811f0eb2 0x25641b08567079e)) (q (w 0xb4325803d00ea 0x8e197832d0046 0x1ad444189a118d1 0x202c0118809097a) (w 0xc8419788070c96 0x1e6424f805302ea 0x265a011c03d101a 0x127c33a40dd807a)))))) (q (q (q (q (q (w 0xf3c34c40238046 0xe66553801282eb 0x157e01e80c3108d 0xe6601e83990f31) (w 0x1a74126827317f1 0xa9c3ac81f10186 0xf440286630236 0x1cec0298635031e)) (q (w 0x1e640b78bc70fda 0x20141a242a7807a 0x1e6403d82a7007a 0xa9e0098399007a) (w 0x4c1a2c07b0ecd 0xf401182a70f32 0x159e2f586dc8733 0x9343ac8273109d))) (q (q (w 0xe94157802d0236 0x201c5d783550a16 0x19d440684c30ace 0x5bc5e3818f093e) (w 0xe64404801300f6 0x1e64011873b054e 0x8e01e8053100a 0x213c49f80f30e61)) (q (w 0x2bcc1e688a6854f 0x53c0fe81ef049a 0x5bc5e38195007a 0xabc016824c83fb) (w 0x127c33a850b074a 0xabe0b78bc700f6 0x14a45d7854310ad 0xe6409087448733)))) (q (q (q (w 0x14c12682a91156 0x159c03e818f007a 0x2ebc5b243998986 0x2bcc1d3857b15f2) (w 0x1bd437683990186 0x75c0b286650d6a 0xf402981fd0d96 0x1ec5e38195031e)) (q (w 0x19d41a284c30ace 0xd54302816f00fa 0x1ec0b782a7055e 0x1d020fec49f0cea) (w 0x8c00981fd0242 0x23cc206862e83fb 0x6426d83a1055a 0x25641e885350a7e))) (q (q (w 0x2bfc5658af70a16 0x1d424f867506ca 0xab60928830854f 0x2b4157c40901b1) (w 0x2bf40618033157e 0xf4156889701ba 0x2bf21a2c49f079e 0xf3c156834514a2)) (q (w 0x2492156c03d0796 0xd1641b8835124e 0x11fc2588a971725 0x2c7c0f483448733) (w 0x2ebc35a818f0dda 0xe6441888351066 0x14c079850b06aa 0xa9c2618567007a))))) (q (q (q (q (w 0xe6624f86750c0a 0x3054240803300c5 0xf4092839915fa 0xab424f867500ea) (w 0x14001802303fa 0xe6601e8afc80c7 0xe6455689910c61 0x18c0da8005054e)) (q (w 0xe66325849f0cea 0x2654538864b0ad5 0x11f417184af11ce 0x8c15382ad0732) (w 0x18c0da80050006 0xc0fe849f0cea 0x10c42104063800a 0xa9e01e837c83fb))) (q (q (w 0x1a156c11d0ed1 0xc0318a65018a 0x2572062c07b02de 0x3140c382e38a5a) (w 0xc03189490bca 0xb8a062c07b02de 0x25242f280c504ea 0x1ec001816f00c6)) (q (w 0x143ca40c58026 0xe66012894685c7 0x2f72062c3b30189 0x104404343a184e6) (w 0x22444b80ad01b2 0x112a043c05b0372 0x2a3401880ad065a 0x21c0038169006a)))) (q (q (q (w 0xcc57e81f50742 0x31401e82a700ea 0x103c15740318186 0xcb401b8352806b) (w 0xc601880dc806f 0x4a043c49f1451 0x2642c040898ede 0x1e40dd40c5813a)) (q (w 0x45c3c041698006 0x1dc00941bb900a 0x2bf41238904855f 0x45c37942478376) (w 0x19bc42643538f32 0x151c00943b38936 0x305c398877b0f02 0x264a206c2fd15fa))) (q (q (w 0x5a40094411829e 0x112e0b98b7082d3 0x12be276818d13ad 0x99c13485f70ded) (w 0x9a606182e284cf 0x1b4425585730c75 0xb143ba42e38cca 0x8843bb865b10a6)) (q (w 0xeec2b9861b0592 0x95c2b8876d0efe 0x86c0a242c982fe 0x15e42a1854f0ba6) (w 0x13fc5b58b690592 0x1dfc44485f902fe 0x11ac2da87790eda 0x199438c870f0dea)))))))) (q (q (q (q (q (q (q (w 0x86e32188d70e0a 0xb2601e8b730ee5 0x99c2bc87770a9e 0x86c21d84a316d6) (w 0x1db43bf86650dea 0x86e23586430ef2 0xafc16282c90eed 0x18443b6877f0eea)) (q (w 0x10c44e6878a857f 0x86e3be878b0436 0x14042e9821d0289 0x16d432185fb1632) (w 0xa6416941458a9e 0x5141338221057e 0x1534352868f0d22 0x18ec37a87050a9e))) (q (q (w 0x1dfc33288d71672 0x27f432187790eda 0x199438781458b6a 0x1e2c32184390876) (w 0x1bfa10ec21b0efa 0x86c10e866505c6 0x1e2c2da86430efa 0x12fc1f68a208437)) (q (w 0x153c2e9865b0db6 0x1dfc59c863b0442 0x27f432187790eda 0x17f42fc817f0b6a) (w 0x221c2da88890c86 0x15ea10ec78b0c86 0xa6632184ff0672 0x1c3c14c842d0289)))) (q (q (q (w 0x190c10e86650dea 0x267425a41458f16 0x1bd423486170936 0x277a10ec6430cca) (w 0x1e1424d84b31542 0x16243c0821d0c06 0x16d410d814508d2 0x10dc4e641458f16)) (q (w 0x1e2c0a2826b0e9e 0x86e61e8536828b 0x8fc0ae841f0d35 0x18d434284f704c6) (w 0xf04259415d8c86 0xbac006421d896a 0xe9c4bd426b85ce 0x1940e4860c8533))) (q (q (w 0xb260e68666857f 0x8f2169c893140d 0x9640f986df0212 0xb8e16086350d0a) (w 0x15842c684710aed 0x1bb432f89bd0a4e 0x101c31a866316b6 0x19041bb82c10c06)) (q (w 0xcec4dc43398a86 0x15dc12e83770672 0x2d6c32f87170b9a 0x180c20386350d2e) (w 0x9762a186410582 0x2ed4424881f0f6a 0xb8c3fc885b0ae2 0xb8e3fc8571176a))))) (q (q (q (q (w 0x265219cc3a70b99 0x1c4a1ddc4b31392 0xaec51343c181e6 0x11ec5cf898c87db) (w 0x612203c49b172a 0x122458e418587fa 0x20452880fe87fb 0x20605380d91556)) (q (w 0x3fe19384310849 0x226a20fc9370a91 0x56221cc02b004a 0x127410e41598a02) (w 0x12741a084b68877 0xa042f282508683 0x126c636883884a3 0x5c432244718c0a))) (q (q (w 0xb540f744a382de 0x2c82258c1b9029e 0x1af41f844bf82e6 0x2ccc52e897887e3) (w 0x20144b981d703a2 0x2d7c1594501807a 0x73c62c450b9666 0x1f41408b3f0eb2)) (q (w 0x1c0c2ca85b5101e 0x12ec28581f1141e 0x5c4029861118be 0x14b601e819f0a02) (w 0x13c41c984f512c1 0xd5439d8029076a 0x6e429d81cf0486 0x201402981871626)))) (q (q (q (w 0x1ffc44d80650bd6 0x202c0b882090996 0x90e01e819f0a02 0x1bc40882e51209) (w 0xf9c5e7852d0ea6 0x11c412189670f62 0x226c2f582090416 0x1e62121c03d02e2)) (q (w 0x142c04c8ab712b6 0x67c12188f10a92 0x12c02b4243807a 0xe4e1398c6680af) (w 0x23c401e853b12f2 0x247c0278b33030e 0xafe27a82be809f 0x13e01e804f0f31))) (q (q (w 0x240e780c500fd 0x20c07e8c14818b 0x25e45d8858100fe 0x2740608091018a) (w 0x61c02b804f0012 0xf40b885eb123e 0x265a027c8f11666 0x14cc23380918936)) (q (w 0x5c42f585811466 0x1e640608099013a 0xf4478804f0342 0x203c21b869a809f) (w 0x28c43ac84f51682 0x940618a6509e2 0x95c0278003005a 0xf402988f11666)))))) (q (q (q (q (q (w 0x13e12181710bd6 0x1cea062c0530d35 0xf9e01e81dd0abe 0x15dc15081b10ca9) (w 0x288c37a866316f6 0xf9c40586650c6a 0x63c27a80c504da 0x440168ab709e2)) (q (w 0x85c54f87990432 0x200c3fe879700a6 0x7c43f681710bd6 0x31601e8243009e) (w 0x26c56d81bf052d 0x5c42f5803d03fe 0x6fe066804f0486 0x6fc54f8c670189))) (q (q (w 0x33412181710bd6 0x27c41e140c58bde 0x231c15f857a837f 0xed433286b50dea) (w 0x9b42c087fe84db 0x73c40582978e76 0x9fc4bc8a651246 0x7fc04f80a315b6)) (q (w 0x17ac40280530012 0x203c121804f02e2 0x165215fc03d018a 0x1c2c2bb82a10c2a) (w 0x177437a86630e06 0x288c3328635141e 0x28c40c784f50976 0x440168ab709e2)))) (q (q (q (w 0x278c40587df0f32 0x2a7c0a781530432 0x31440782bf042e 0x137c3fe879700a6) (w 0x1fb428e81710bd6 0x90c238804f03e2 0x24443ff40c5807a 0x73c405873b04da)) (q (w 0x25e40048a651246 0x203c4d8852f042e 0x10a421984371002 0x17ac4028053018a) (w 0xf4121804f02e2 0x247c0e78296818b 0x248c5fc89791016 0x14c0ff809f0146))) (q (q (w 0x90c1bf804f100a 0x9b601e87c10bd6 0x204433480fd0eed 0x2ae40328057008a) (w 0x2c40d087df123e 0x5040a982270452 0x9b46108217153e 0x7c43f6817106fe)) (q (w 0x3143ac8269009e 0x17ac01e87c10486 0x25e40de890e808b 0x246c100818b17f2) (w 0x13c0b8803d100a 0x11601e87c1008a 0x13e01e81c70f81 0x14c50c84291361))))) (q (q (q (q (w 0x1142618c710642 0x2c401e87c102e2 0x16140268a3280af 0x12454f805713ae) (w 0x25245fc80030012 0x17ac40286e3009e 0x11426188bd02e2 0x2c4a024c03d0f82)) (q (w 0x2014024819502d6 0xf43e080450986 0x136423873a8093 0x12bc5fc81dd04e6) (w 0x1245998a3d100a 0x1f040b880450986 0x3162027c03d0bd6 0x9d45fc405780ee))) (q (q (w 0x1245998a3d100a 0xf43e080450986 0x1e45194049809e 0x130c2f588ff123e) (w 0x1f040b88049008a 0x304423404f807a 0x25e4027814b018b 0x275c0ee81d10e76)) (q (w 0x23fc2f5862902e2 0x1f0402480450986 0x15c3ac404f807a 0x17ac01e80c11466) (w 0xb4c1e1405782e2 0x1bc3ff873b02d7 0x22fc02b879900f2 0x14c11b804f0bde)))) (q (q (q (w 0xc8445e84f509be 0x11426188ff18e2 0x1f04024891f00ca 0xa044234049807a) (w 0x248c0e784af0e76 0x259c478822512f2 0x201426186290092 0x1143e081710bd6)) (q (w 0x3144784049807a 0x1ec03c8799041a 0x13e01e87c10092 0x2a02bcaed0849) (w 0x201403f81d10726 0x248a062c03d004a 0x63406288f1044a 0x1f0439d804f100a))) (q (q (w 0x319c47840c5807a 0x744005820104e6 0x23dc014807f03ae 0x1f040248805018a) (w 0x31601e873b009e 0x85e59982011245 0x1243e08805018a 0x1bec50340c5807a)) (q (w 0x1cec405805309ea 0x23dc19081be8487 0x202c3e080530486 0x1cec02787ff018a) (w 0x14c0df404f807a 0x244415340c58642 0x62c47b80c50ffe 0x1cec2f5880b03de))))))) (q (q (q (q (q (q (w 0x1f04027891f0366 0x9cc42340c5807a 0x31410b81d712f2 0x2014027891f0366) (w 0xf439d80490f82 0x8c03387fe809f 0x26ec427893f0132 0xf440289491242)) (q (w 0x61c1cb409980ca 0xcfc3ff40c5807a 0x154028880500ce 0x5c4024873b0132) (w 0x1f040278065123e 0x15a022c03d008a 0x10dc44f869b13f2 0x31413a8759101e))) (q (q (w 0x23c459980b104ae 0x73c0ea89790402 0x12401e87c100a6 0x319415b4045808a) (w 0x149c1aa818f08c6 0x180a027c54313b2 0x124c25940518b6a 0x15e092875e80ab)) (q (w 0x7ec2ce89f50aad 0x77c5ce875080cf 0x173c53f409983ca 0x74c0e681ed0126) (w 0x7b2062c2db03b6 0x6ce0ed81d31506 0x3140d9819504a9 0x20ea062c013007a)))) (q (q (q (w 0x29020cac74b0246 0x2dc3f341b39116 0x14c431241bf8eca 0x18b411586fc83bf) (w 0x77e16d81df13aa 0x90e24689a91749 0x126c04683d3043d 0x18f43a3408d88fa)) (q (w 0x1ab4238421f8e9a 0xa5e26e8bd884db 0x11c2153c47d1725 0x2b7c23842bf8b62) (w 0xb4e1f584bb0b22 0xb6e5f8864916a1 0x126c2868bb90775 0xbb417487208727))) (q (q (w 0x55462d439780a6 0x18aa1dac15702a2 0x137426d83b508fa 0x2b5c4488160876b) (w 0x23341c9838d0966 0xed424d8a3b08fa 0xe361f58a4682c3 0x11c21c9c28505b5)) (q (w 0xa2c1c943b59892 0x1a24137439380a6 0x4c0ed89188787 0x8c418243d380a6) (w 0x76c0e681d30e42 0xf4c4df80530026 0x2d3c0b083928463 0x14c18280530462))))) (q (q (q (q (w 0x8c60298013039a 0x74c1cb816105b5 0xba4176801303b6 0x1a320b0c0530462) (w 0x27a4238423183a6 0x316c4c7887285b7 0x74c4968161039a 0x87a176c01300a6)) (q (w 0xbb411a81d9022a 0x14c0098161125a 0x58617b847080a7 0x1da441d85470e95) (w 0x212c0898119022a 0x484407421f8f16 0x212c07a82b1046b 0x1d2c5e1807b0e0e))) (q (q (w 0x87a03dc9e500ee 0x23b43408b0105c2 0x2c02158c07b01ea 0xbb634082b70372) (w 0x6e458082dd043d 0x9e440742f780f6 0x35c3b482ad0236 0x2a74383802b0042)) (q (w 0x2c041128229043e 0xbdc15984cb00f6 0x4843a540218562 0x73c10fc80f00f7) (w 0x1ea010c021039a 0x87a13cc04500de 0x1ae40e5806f0f6e 0x87e42586810572)))) (q (q (q (w 0x26b410f818102f1 0x29ac3a541798006 0x203c378812105c2 0x212c36782b70d02) (w 0xae40bc88a90d02 0x29d4039807a82f3 0x5e4547803d101e 0x2c2c03dc2b7000a)) (q (w 0x10a406d8c128303 0x290405f8a1904ae 0x24ec24d883b064e 0x24dc0f888551056) (w 0x8243f480950146 0x18d4342807b0e0e 0x145210fc0530042 0x70458086d300ca))) (q (q (w 0x87c5428b0d06aa 0x2154415889f0d62 0x80c0bc89590042 0x14c0c0807b0e0e) (w 0x1e2c097883a80f7 0xf44078aad054e 0x26145f989d88303 0x7044b9885e8383)) (q (w 0x16641f5818110c6 0x1ad438287190dda 0x216c25e88d70cca 0xadc4ab82bb13d6) (w 0x215442581f100f6 0x14c0bc895908e2 0x29bc580407b8572 0x5e60cf86810da6)))))) (q (q (q (q (w 0x2a3a0c0c19f05d9 0x1fc13b843912ce 0x61c0bc82b70572 0x7540b3818b1236) (w 0x67c010818100f6 0x87c13c8956843f 0x6040b3818b1236 0x1ee0cf807b02f2)) (q (w 0x8d20bcc1210089 0xc14208418183b6 0x274c602874b0302 0x1d2c0bc819f149a) (w 0x317c0ef841082f3 0x67c4ac89d3150a 0x1edc11a41df8556 0x212c0c081df040a))) (q (q (w 0x77e3a5807b013e 0x5e40ef803d0469 0x72403980290e96 0x12c155809f0e0e) (w 0x1b3c11a417980f6 0x84425807f0962 0x5e4159807b0096 0x242a0bcc74b033e)) (q (w 0x1ec025817900e6 0x1d2a03dc1dd0097 0x12e025807b0302 0x9dc0ec849b04f5) (w 0x160c4ef808080f7 0x25c37882ad04f6 0x203c03d893b138e 0x2407a827703b2)))) (w 0x1c1a025c04b1096 0x1e2a039c07300de 0x212c0ca81151206 0x12e02580730e96))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193138594659002634868287946758),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,174),(12,9298249016216605442255),(14,1094503914953367616),(16,9150517408498885935224),(17,932345737978658880),(19,1094480824873951386),(23,896312544523829383),(24,123159195345031),(26,959382729375531144),(27,70125667467950870095929479),(30,1581239),(34,15503646784),(35,66498447197157976588845200),(36,133056410607680),(37,9150512904899258343544),(38,105563317993536),(39,7708211985078360140937538699092066),(40,4612231017211802509372),(41,129),(42,1139534415682797725),(43,123155503390744),(44,1058442130236776587),(49,113812004331655),(51,549711873085676610312118657066),(54,138553498763388),(56,129205166981262),(62,1121499123901980838),(67,129206576603271),(68,999912930287337611),(70,139104396017889),(72,14966849688),(73,1094480824873951402),(76,9187347829757303726104),(80,1108019114163789971),(87,63173790476715710720688274),(89,131957033582792),(93,73148646198845036336513074),(98,16980123835),(99,12215058583),(100,129207717478605),(103,123709957996701),(110,15033884824),(127,12618117938603604172822),(129,8265132242505634627724),(147,6641602578039987363855),(149,8965964399368870273158),(153,7140002449738292699976076913999951),(154,1058471271321952460),(158,91819019944070),(159,94018043199622),(160,98416089710726),(161,124804368777350),(162,9150287690829002579996),(163,8892344075502839111824),(164,1139547611231699154),(165,99515601338502),(172,20106885910747855812945443345226104866),(174,13208413754460270420009),(176,75264635300050911911919730),(177,1324114368224616454),(178,1080966727188471920),(180,1035941726299537547),(181,38689795660246588602851342),(182,15033663640),(186,1013431976244928657),(187,1121529913650462901),(193,1094477526070411414),(194,8670996659617236730030),(204,102816284008587),(209,16711925943),(210,1080966175620202523),(211,1053937981860438154),(212,1053944578930204810),(215,623988277804297955955510034580),(217,207261700382770),(218,139104462954701),(219,1058470170803470504),(221,15369502876),(223,1080963976328511511),(224,7708211981450365066373799678328892),(225,138554573168781),(243,2535600817311215543840439949131810),(246,9334921798841533825192),(250,15369765056),(251,7626800101776549316084055187292256),(254,1540297599524421702),(263,1094478076094660755),(264,837769598330101906),(265,1089973376620331187),(266,1089971177462849682),(267,73451135912689120964960431),(269,9298240006267967348906),(270,8412728729588270227609),(279,14832631952),(280,7121262966551860314166),(281,1135030259722166361),(284,132506923581645),(287,11437526317883373985814),(289,75264524628598619127914653),(290,8191291231262276444305),(291,13893107868),(292,1099011914909606109),(293,128655746629738),(296,1121496924475826326),(298,9335142475223409205418),(302,1427417853830132464298362376892951666593529890),(307,500916415749506920921031025089968054149154),(308,74357866968201517417570439),(309,8412584596254762442899),(310,15503966322),(312,132506520920271),(317,136354475802744),(328,9187509991782166741144),(330,9335169500119573962904),(331,134702188298408),(332,132498466873425),(337,1414199006430904349),(338,576493741612023834),(339,139103322128538),(343,13892722831),(351,1108009767241400434),(356,7121280980950369763386),(357,1139539910891790493),(360,1080987069696835665),(361,1121494170394583091),(365,16711925874),(367,9335133469124001595504),(369,614088988508747883508341940279),(375,105565331259446),(380,131951865561200),(385,9150449853955188408377),(391,9150684072475383972018),(392,14794739153262386675778),(409,8486502187386772472008),(412,114907354636395),(415,1026934528051200142),(416,8412728729037709107342),(417,9187505493132019638479),(418,7342856270845887814182767992504394),(419,869297543829495962),(423,68916926097749931902288020),(424,8412584596254762442891),(425,864776900161126534),(429,9150666030035837517881),(430,1486246156249423882),(432,8670969627573977489550),(433,132506923409578),(436,1058470171138973835),(446,15033958544),(447,9076888057641786794153),(448,923349533773119624),(450,1417361),(451,9335147007963584495797),(452,7564011833272860573837),(453,1819518574713471015),(454,235859404849174),(460,999913480378310791),(464,6752323568832181616776),(473,1026944424595366033),(474,1139547609016713330),(477,9187505493132355272849),(478,2028478670243140771177216585777168),(480,106115422896285),(481,120897009468302323486097432),(482,1540347077950373967),(484,3408064),(490,1026944424327389329),(491,1116998272919207993),(492,1384593),(494,12282306727),(498,13356357008817132494946),(502,12952510521),(504,15054083457896415412242),(509,1139516821147631786),(510,1139532765072941213),(514,7627107077052457967525339045756980),(515,136905372762337),(517,73148646162823938449752202),(518,85767141990428),(521,9039994592586930831580),(524,8154433764214355206280),(525,73752592536779443454320793),(526,1139544311152943261),(527,71031291772857638706036870),(541,1026944424864243865),(542,1612345848116297801),(543,8892357587953001930905),(549,74962477695182193261142151),(566,100957481266335730660638790),(568,1982578),(571,511805950012342414503419243233543486767170),(576,133056008151245),(578,1139536065151049873),(581,9335147007963584798933),(583,108211921663782136115421257),(586,614090803521227667738425557089),(593,8191178623677325320289),(595,1139543211641249949),(607,8671010148973494280327),(608,194621209395299),(609,16242262243),(611,15705358563),(612,15033958425),(625,1612345298024603689),(626,131954281152609),(629,74962477695182193261486278),(637,9187505493131348123793),(641,13282160193960348811304),(642,7302553858654636807934968194465862),(643,571997215149653851487989866643),(644,9298244509318174744777),(648,1581229),(649,235850747658262),(651,1080992019110232232),(652,9150670557827942711496),(653,1117024664621220008),(655,133055672606925),(669,15772237997),(670,12550774955),(676,1058448728716075162),(681,13429734148749316948029),(682,20605305834445075151186452002658992134),(683,576524531696025650),(684,1026944424058495121),(688,562985691509047338),(689,1094497319091937461),(690,1058470169931014317),(694,123158255804560),(695,106114952863856),(698,12282290311),(703,1094503917571096746),(704,129206710821018),(705,8301958157414907936913),(709,133605830877331),(713,134702725243034),(715,707149813825380413),(717,8966135548799899549850),(718,4722884429266077171738),(721,114852675792881974466011165),(731,999920074092601427),(732,73753441132048326315131060),(736,13355924648406880313355),(737,576519582752784426),(738,1121529913448865973),(742,68727060914256),(745,2535600816102142132265419658395682),(747,1094496768799236243),(748,9187586567821520969938),(750,15089733922307694616582),(751,1135043461982617780),(761,7708226811946787259666526789664825),(768,1026944424931295389),(769,563013732679901244),(771,136904567415000),(784,1085492868750647503),(785,1094498969231777973),(787,999912930488664206),(794,3539072),(799,563013732344275036),(800,563009333223759931),(802,8486502173637977514081),(803,69823878797958125796335758),(805,1974417),(806,1089987120515678387),(807,14351864145614343323654),(808,8486502186836680622214),(809,14499438098204019736582),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(814,3449143),(815,3481969),(816,3514655),(817,3547451),(818,3383424),(821,1139547611231781084),(822,70370489188366),(824,14499591248083033849922),(825,3186983),(826,16309272759),(827,3219821),(829,3285287),(831,3383607),(832,102816485294234),(834,3547447),(835,2434136759790973803798492227059736),(837,8264992611671437213754),(841,80273610948675),(843,3547457),(845,576527279736946744),(847,106115422830749),(848,1035926881885814886),(849,623996742166823858302160109778),(850,15052993570294320398402),(851,129207784521915),(852,1135043461982617793),(855,20771641885506027784754795814830170146),(856,3514703),(858,3473536),(860,1094477525197996179),(861,576529479364337768),(863,62569216913475997873062026),(864,1040445325121503367),(865,188022394601527),(867,8228072115123816439946),(869,8412526041763293757582),(871,1026926829993582727),(873,1058448728514699406),(874,113810863341703),(875,2015439),(879,576493741612089370),(880,1094496770006950035),(881,8929264587446643253417),(885,3416427),(886,3481963),(887,810742502202245137),(892,114852565094406983399596124),(896,1121523315305160857),(897,3416435),(898,3449203),(900,1121523315976560841),(902,1053922586415644778),(904,8892330556458223673479),(906,136355885326525),(907,1441220604597854264),(909,8412584594056007590023),(910,1540287703315791951),(911,9150593965844059193433),(913,9335151511563212128465),(914,1117024664016519257),(915,2015457),(916,12322934004627232383050),(918,611613412322217341253833842859),(921,126456722931809),(922,1914089222441812010),(926,113262583742542),(927,15033663632),(936,810742502202212376),(942,113259898847297),(945,1117015865373171770),(951,8191286724913870004363),(952,8486322025257252274310),(964,1080990368231456839),(967,235851150409783),(968,114852675792886373519155245),(969,122060556288147),(973,14942407690241203339330),(974,9731956871),(976,1008886590141939808),(978,125903880405126),(980,9335151511563212128460),(982,2028448958170856148560897942634506),(985,1026919683100868776),(989,1135006073687965820),(991,12618608887593540714578),(994,123314603015258981840576578),(997,123709823770769),(998,106115490029721),(999,106115020071065),(1000,131953946189936),(1001,123158188458048),(1002,106115087081526),(1003,8412728721337704718481),(1004,11409670183),(1010,75264709114055402792165529),(1017,7626800101776549144912080545464376),(1044,13892706439),(1063,68915671633582329186009230),(1070,129205167079578),(1074,12322934001327489499206),(1075,196819561537603),(1076,196819561537571),(1077,125359158403281),(1078,1504317188130594886),(1079,1013431975707648145),(1080,9150621011627119288416),(1081,106115221594269),(1082,3449209),(1083,13577366650333038239821),(1084,13872496542763753201752),(1085,9335061429673449226394),(1086,7121294492848293650486),(1087,990895282651816076),(1088,8855365002463449587776),(1089,3481959),(1090,4722884455657577693222),(1092,544999334170386520),(1094,129207381934287),(1095,842269349062525062),(1098,11437828105244540076087),(1099,1026937277300465809),(1102,8228076619822955438215),(1103,3506304),(1105,8855301932278463569979),(1108,1094477525801844870),(1110,1121529913046163637),(1111,14020088512500382261301),(1112,8633918497494601515146),(1113,8966144546653372637338),(1114,136355549880529),(1115,125359426863258),(1116,563012083009781840),(1117,247617025508219547944967749660),(1120,1139513522008596634),(1121,123157047746704),(1122,3514721),(1123,3481935),(1124,12323339334091253866566),(1125,15101296848),(1126,16980386000),(1127,1134987379708313724),(1128,9298028310144627409052),(1129,1026944424931369167),(1130,139100771729565),(1131,3440768),(1132,1139536065151492249),(1133,1581201),(1134,9150666052578712469672),(1135,1121529912375025817),(1136,139102114128026),(1137,1026944424327389391),(1138,7822338331537795268742),(1139,16980418780),(1140,1139534415347220690),(1141,3449175),(1143,8486430120988654436374),(1144,1040432131183337622),(1146,1117015865104736310),(1148,3416445),(1149,9150593972441799458873),(1150,66498447057536491931697290),(1152,14315123807345938333762),(1153,125359426592925),(1154,12886179984),(1155,1121523314097250473),(1156,83572547919888),(1158,1139547611231699122),(1160,16510623951),(1161,869296444452053046),(1162,131951127035968),(1163,16107962480),(1166,1026926830530486443),(1171,8634112177563386011744),(1172,923324245609709708),(1173,864771402066083937),(1175,136354811609305),(1176,9076640358562769608851),(1177,8412715216039937900698),(1178,1094498968359362743),(1179,98416425255046),(1180,8523395675534191083655),(1181,8634076141075893010570),(1182,126457797533901),(1183,102816753819802),(1184,284756435243629658348332335110),(1185,269901155251897008759276847132),(1186,55616786497414924738887814),(1188,8633913992245169733770),(1189,8486322025257252348046),(1190,8855288438526039097456),(1191,74357904041848494076903570),(1192,999914577474044043),(1193,9187505493132354756753),(1194,14020088512500852293692),(1195,8929066404873044705419),(1196,16242229475),(1198,129206509420686),(1201,1089993170380030154),(1204,131954281414768),(1205,1013431976446304413),(1206,788221204657979531),(1207,80273879416966),(1208,108203325485551235583762511),(1210,134706416476306),(1211,1107986125795041427),(1212,864790096045736000),(1214,131951865233473),(1215,1035941176878358592),(1216,9113718516836510302361),(1217,563012083009724495),(1218,14020088508102268911676),(1219,1026919682631098536),(1220,73148646162831638923952332),(1221,3449191),(1222,125359426871496),(1224,1080994218401956011),(1226,1121521666642092236),(1227,15033958552),(1228,71031291808897980798419078),(1229,8634112159971199967296),(1231,128653330612330),(1232,13208413754460270772294),(1233,1121531561642565801),(1234,626472924587566014098455298220),(1235,4722911482202137485337),(1237,123709958062285),(1238,1094477526070542490),(1239,123709958095049),(1241,999920078119674058),(1242,9335151509361906786461),(1243,9076622340865188372615),(1248,113262583808078),(1249,122059885224090),(1250,8412728729037776216221),(1252,1013431976714674321),(1253,576527280542253112),(1254,563016481593032760),(1255,1108012515953549478),(1256,8634076146573720010956),(1257,8929070911221921120426),(1259,74962477695182193261084838),(1260,13356005721448725102666),(1261,7505115550093248009750285254524978),(1262,1121530463204991160),(1263,1026944424662892697),(1264,1657391190910009447),(1266,96218677321870),(1267,1058470169796796589),(1269,129207784300683),(1270,70374650331191),(1271,576491542320398358),(1273,576504187979350030),(1275,999920077649879245),(1276,3514711),(1277,576529479565672540),(1278,563013732679901276),(1279,842273747780214938),(1280,1288072925882269703),(1281,61057026490673648194666635),(1282,139102986379445),(1284,106115422945437),(1285,139101174431901),(1286,8855270421928506237040),(1287,3408000),(1289,1080987066072694873),(1290,135255434240206),(1291,564568062428483459448483029142),(1292,70374650331158),(1293,576517383058481174),(1294,9335043388333347782801),(1295,13761721467540317995042),(1296,576524531696156754),(1298,576527276448301081),(1299,12953550905),(1301,16711999710),(1302,15772115115),(1303,66526963794000),(1305,9076838540037661704326),(1306,9298240006267967611082),(1307,9076838540037728886919),(1308,123709958094937),(1311,1121529913046130869),(1312,170428060852274),(1313,9298240006267967496396),(1314,1139516821147566234),(1315,235851150409750),(1316,15503966391),(1317,2271889873848535090615370251567138),(1320,125359158263965),(1321,2535581007851665260734022372622370),(1322,74961887318285597900062817),(1323,15200662114420969373776),(1324,12953518141),(1325,8523413698178970861702),(1326,102816753819818),(1327,15101296856),(1328,74960485185570012660121622),(1329,544997684231733304),(1331,6789108968389319221384),(1332,1139539913509036205),(1334,136902151200949),(1335,102816082665626),(1337,1139539913106366621),(1340,9335174031210683146397),(1341,616568496471861390734070620314),(1344,12619077197076688879623),(1346,1058470170803527855),(1348,1504253408134668358),(1349,9187473962985214648456),(1352,8929066404872709161106),(1353,9113745542284175786150),(1356,15385147569556775780426),(1360,133056679387341),(1362,122060556288083),(1364,1058467972987986059),(1366,139100771664029),(1367,1121521666105114777),(1375,999920077649698973),(1376,1121529912375042229),(1379,130307027779789),(1383,626466574443091730571835089033),(1384,1117024664621293736),(1385,136354475475033),(1392,1121531562515234968),(1393,1121502422637977753),(1394,125359426347162),(1395,9187397382547679944840),(1396,1058471270650429582),(1399,114363102445710),(1406,15033958556),(1410,129758144512187),(1411,123159128309838),(1412,76171477310752275358351477),(1414,1062978719843836079),(1415,124806650757288),(1416,74962256293718160435437736),(1418,1026919682631073959),(1419,9298249016208954138736),(1423,8412557571358597644445),(1424,8670811983992216232071),(1430,1135039063265132714),(1431,122059884806219),(1435,1139532765609566362),(1436,563016481593065532),(1437,13208413754460270772262),(1438,11437499272096421175318),(1439,1022419932166848682),(1440,1121521114201645228),(1441,8966171584196203159758),(1442,1053957225595887754),(1444,846779546028318867),(1446,9076626847213997572243),(1447,1974465),(1448,1008905284121591904),(1449,12215058455),(1450,15033630864),(1451,7121217923957040218209),(1453,28455182449),(1454,170428060852262),(1458,126454038577217),(1459,1504258905759932430),(1460,122408351372412926619615298),(1462,74355800923858063028699251),(1463,846779546430816403),(1465,123617129618052973334986786),(1467,1058467972988395667),(1470,1121530463808970936),(1471,563012083009732650),(1472,8412728729588001382545),(1473,8412728729584041926801),(1474,1396207697397170198),(1476,126458938384589),(1477,1121529912375124149),(1478,8412728729588270203033),(1479,9187505493132288057501),(1480,139102986346675),(1481,123709823795354),(1482,9187564041576979874012),(1483,8412728729588269785233),(1484,13872496542763753201720),(1485,2028404386283927211470834052063238),(1488,9187505493132355174604),(1490,9187505493132355174557),(1493,1062978718233125037),(1494,9335174029561348661427),(1495,4722884455657577725994),(1497,68917073752787109772099737),(1502,76169411027718040785748122),(1503,188030649040951),(1504,22951780374),(1506,128655746220129),(1510,9150404794861318774800),(1511,9076626847211648532614),(1514,128657894408298),(1515,1099011915513651410),(1519,9335043392731394293913),(1520,8228076619821747495046),(1521,67706672017984205716922464),(1522,4722884429816101527578),(1524,1612345298024783910),(1526,74960116241692341310070841),(1527,810742502202245148),(1528,1080962878159519856),(1533,10470162529),(1534,1094498969231794357),(1536,76471679322053454152736796),(1539,12886147169),(1540,98967322034273),(1541,10470228065),(1543,9298240005718076661856),(1544,810742502202146832),(1546,12886179992),(1553,75263897281644985362653280),(1554,1135043461982617653),(1555,8670987639219748421766),(1557,1013431976446206097),(1558,10470228112),(1559,138548935098393),(1560,123157516656694),(1561,76169447853639547732762748),(1562,67706967192906584519057504),(1563,8412728729587464896665),(1565,1026944424998019217),(1567,609136323207223064474328334504),(1568,16980418785),(1569,1581225),(1570,842273747645841542),(1571,1022423230030520473),(1574,123158255755416),(1575,138551351279740),(1576,73450656103665879947215002),(1579,9187577554574280925337),(1583,9298240006267967332527),(1591,71032878246906568029356166),(1593,129205234262170),(1596,11409866894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82039c6b908e1 0x202a025c04b038e 0x1ee408880900a2 0x24140dd849b1875) (w 0x5e657e8081982a 0x1bd427f83af0af5 0x25e20c0c0530cca 0x73c1be419583aa)) (q (w 0x15c3ac419f839a 0x656092819480af 0x302c5aa811f0131 0x71e60380998942) (w 0xdf4461851116ad 0x7260e380130942 0x202a0cac1cf0329 0x4945ea88110d76))) (q (q (w 0x182427a80530942 0x7740ca82870b96 0x71c0e481d90c6e 0x48440341c78026) (w 0x5cc00941c98e86 0x816029889e83bf 0x1e1a10fc1211211 0xdd44fd4145828a)) (q (w 0x1964355846d1512 0xe441ca804100d6 0x106029889f0d62 0x2f5a035c2dd161d) (w 0x280a11ac6a30ba2 0x13140bb406f80de 0x9de2f4847082ef 0x11c213cc5e108e1)))) (q (q (q (w 0x81c23842018402 0xaae2e58470840f 0x11c2156c5cf08e1 0x16a423842b18b56) (w 0xbde2d6847085db 0x11c21bac5af08e1 0x22a42384393898a 0xebe2c484c2872f)) (q (w 0x11c21e9c59f08e1 0x14c18043e78b4a 0x8562c482148603 0x17f2208c5c708e1) (w 0x14c2ff443980a6 0x12be02985f888db 0x11c2258c0530bf5 0x16241fc43f387e6))) (q (q (w 0xfde1fb847087f3 0x11c2261c5a708e1 0x14c2be44c58b42 0x13fe02986188997) (w 0x15da280c0530c3d 0x14c30d450b80a6 0x12ae02984aa8a1b 0x11c228ac0530c39)) (q (w 0x16242f6452d8bce 0x82e10584708a5f 0x11c2109c5890425 0x83423845318b92) (w 0x14d6029857a841b 0x25622a3c58912e9 0x24d4238454d8b12 0x159e33a84708abf))))) (q (q (q (q (w 0x11c22b5c05313dd 0x14c51245738cd6 0x15e602989ec8aef 0x1992245c48b08e1) (w 0x14c4e5457b80a6 0x163602986348afb 0x283a2c8c05311ad 0x14c35a459f80a6)) (q (w 0x16962c489888b43 0x11c22d3c58912c5 0x175c23845a99582 0x16b62c48aa08b57) (w 0x11c200cc5890031 0x22b423845af8dc2 0x171e2c489568b63 0x221223bc05308ed))) (q (q (w 0x83c23845c980a6 0x172e0298a20841f 0x2c5a2e7c90d08e1 0x162458445d18b12) (w 0x176e4a784708baf 0x27ca2f0c0530dbd 0x28fc23845e780a6 0x101602984048bd3)) (q (w 0x11c2240c5890901 0x14c5d7457f8afe 0xa9602982a48bdb 0x1fca2fbc58913a5) (w 0x16e423845f980a6 0x17ee5fe84708b73 0x11c22fec05317c9 0x2f5c2384387870e)))) (q (q (q (w 0x18162c489da8bff 0x168a306c0530d35 0x14c24a45a380a6 0x162e2c58470892b) (w 0x11c230bc5890dc5 0x4ac23840a18142 0x18665a184708257 0x11c230dcc5108e1)) (q (w 0x26b4238461d94f2 0xdfe2c4837e8c3f 0x11c2205c5890815 0xc3c23841498292) (w 0x18965c58470861f 0x1672311c62308e1 0x14c50d459d80a6 0x17162e284708c53))) (q (q (w 0x11c22e1c0530b85 0x162428f45638ac6 0x18c6029866c8a3f 0x11c231ac0531431) (w 0x162405d42498492 0x60e0c184708177 0x2a420dac5890369 0x1624209463b8b12)) (q (w 0x155e02985568827 0x1e422cdc59b08e1 0x162412a463d80a6 0x17662ec847084ab) (w 0x11c2099c0530265 0x10742384643934a 0x19264598470883b 0x11c232dc053134d)))))) (q (q (q (q (q (w 0x24c2384027804e 0x7600e84708127 0x9a212ec05304b9 0x162432642698b12) (w 0x5ae029816a8c9b 0x11c2024c5890091 0x14c2f94217842e 0x14e02980668b13)) (q (w 0x11c2033c8df08e1 0x8d423841c7838e 0x5de0bb8470846b 0x13b2238cbcd0e75) (w 0x18dc3d98b0f09b2 0x17ce45187f689db 0x19960ea81cf0015 0x199e2d084bd0e69))) (q (q (w 0x26d2334c57b0de9 0x7ec05d45698ad2 0x7ec2b540bb8fb6 0x19b64d985a68cd7) (w 0x1f82337c44716a5 0x143233ac7730232 0x1a362da89551286 0xc1443e81d30f79)) (q (w 0x1a4647585908d1f 0x1cda34cc2571399 0x1f8234dc7db0faa 0x1f543ed469d8246) (w 0x126c5cb46a39862 0x1d543f087370d5b 0x1f8c0898119022a 0x21ac1d946b58ee6)))) (q (q (q (w 0x1d5408a87370fc6 0x1f8c35a85590226 0x44c3aa81150e6e 0x1a521d9c7730cea) (w 0x1f6a2acc3010af6 0x160c4ef46759862 0x8b611682928b07 0x1a8c3f18b830765)) (q (w 0x1a5634783b28527 0x17c0918b8d0fc1 0x1a5448982eb020e 0xa4c39b83b30fc6) (w 0xbba02fc29305de 0x7343de46958526 0xd2c07086a39226 0x21ac149869507c6))) (q (q (w 0x1ad602f83830fc6 0xd2c07081e11225 0xecc35a843f07c2 0x1f8c43586950526) (w 0x1cda0f0c05f0706 0x1f8c0f089c50d3a 0x78602f82930766 0x78434e8491186d)) (q (w 0x1cdc1d987e300be 0x1a8c182405f8526 0x1f841778a5f01f6 0x17c14987370246) (w 0x35434740fb8766 0x17c14982ef01f6 0x734118405f8766 0x4c33a83b30f9e))))) (q (q (q (q (w 0x35424d805e81ab 0x3560f882f680bf 0xbb207dc3930491 0x46c34d41e187d6) (w 0x17e02f8755023a 0x142a118c8c70b41 0x154428042938dea 0x174c0d88a4a85df)) (q (w 0x17c419e84ff0a2a 0xcf61db84aa8363 0xdf21c1c7331065 0x4643c043b38ada) (w 0x7ac39f43b79062 0x3821f0c48915fa 0x3a248c71b0066 0x4a27fc7a10246))) (q (q (w 0x236c3a04551989a 0x19d6418856d8246 0x5b2347c43114c5 0x15444cb469588fa) (w 0x1d022a8c6950926 0x4c641887610262 0x4b6608812d17dd 0x1d0234ac47d0e7d)) (q (w 0xba45a8469b822a 0x7643e342e983a6 0x3004009469d8232 0x154423e8afd0d3a) (w 0xa9c43d45518d2a 0x3562d980d48d2b 0x85219dc33b0879 0xad40808229012a)))) (q (q (q (w 0x89e11382128453 0x1f843f780b71679 0x1a763828590887b 0x9fc13a8b41187d) (w 0x144c1024275942a 0x1a8e03d880e8a27 0x178c21986290d41 0x5440ab8ae11062)) (q (w 0x1e0235ac76102aa 0x1fc235cc47f0226 0x15ac0f881fb0782 0xc7418d86b90932) (w 0x1d8405b827904ae 0x137426c860f051a 0x167c25e8a988933 0x2d3c1b288451082))) (q (q (w 0x178c35086b51046 0x5440ab82790f76 0x169c259835502aa 0xa343b080b70932) (w 0x13643078607063a 0x6ea24cc27909ba 0x126431b84b308fe 0x6ee62085e50fc6)) (q (w 0xd5422f84ad0665 0x21042a184bd0a4a 0x9c452183eb108a 0x23ac37588230846) (w 0x1eec2c8859f0c52 0x111c3b080b71882 0x1a843f181bb0852 0x55c13c85e30bca))))))) (q (q (q (q (q (q (w 0x5540a8831709ae 0x6c20ddc6370636 0x95c5ae84b102fa 0x1e8c266842d060a) (w 0x1f8c0dd884b102e 0x289c4e641b1807a 0xf429784df0362 0x1e0416682cf100a)) (q (w 0x212c59c82bb08fe 0x163434284690376 0x167c47c859110ea 0x5443dd81bb0bae) (w 0x1a6a0d8c15702aa 0xc1412b8b990ade 0x11fc3c082cd100a 0x1a843dd81bb1096))) (q (q (w 0x55c0a881550a5a 0xaec2c888750362 0x12b65a78844859f 0x18dc25b83a70996) (w 0x11fc3c044b18cbe 0x17c42588979059a 0x5540a881570852 0x18542d081bb1096)) (q (w 0x14641ef81468963 0xb345318781108a 0x136c18b897917da 0x1a840dd884b0c6e) (w 0xb360ab815102aa 0xc1412b8a630959 0x55435081bb1096 0x12c4166815702a2)))) (q (q (q (w 0x14b43dd82bb059e 0x9dc0ab815102aa 0x2fb418042cd8362 0x55c0a8815504ee) (w 0x294c36d848e859f 0x174c0ae854f16e6 0x2d3c4228a630a86 0x1e8c26682cf100a)) (q (w 0x55429686a1102e 0x9dc3f1815702a2 0x16444c5858d0d2e 0x14542de85bf0a02) (w 0x212c2cf88f908d2 0x5740f342cf8376 0x25e20aec8170f46 0x5744228b4f0ab2))) (q (q (w 0x145416784350bea 0x262c47c82cd0a02 0x6ec42585910b3e 0x14b435084690f76) (w 0x1f8c0ab815102aa 0x20120aec1b104ee 0x6c612b8261060a 0xb1c2ab85b70f01)) (q (w 0x17dc47287f103f6 0x14a415d818f0d82 0x21041b380510a86 0xc6c18b84d70032) (w 0x1bac11b85710f76 0x5540a881570b3e 0xc7431b85a706aa 0x63c02987f0858f))))) (q (q (q (q (w 0xb1c2d28537161a 0x136c18e831b09ae 0x175c0ae884b0c6e 0x14bc0aa815102ae) (w 0x14e00982370376 0x295a163c6371471 0x18dc16384b5074e 0x15ec0dd884b09ee)) (q (w 0x544029852d0d42 0x14e0ae815702aa 0x10b421a82671731 0x168444488750cbe) (w 0x25e42eb86a10b22 0x1f8c01e82770bd6 0x212c40b87a300a6 0x5540a887bb0376))) (q (q (w 0x49c5b3405382ae 0xe9c0aa815102ae 0x208c26d84d90b0e 0x4a093c5a1118e) (w 0x14dc1c883210e5a 0x135c2d385a506aa 0x18dc26d831d0636 0x20fc2968823074e)) (q (w 0x5742d088c7024e 0x136c26c858707be 0x3104029884504e2 0x17f2093c67500a7) (w 0x122417a415d81ca 0x18b40aa8157024e 0x49e47384db09ba 0x18b4172812f0f01)))) (q (q (q (w 0x14c41884db09ba 0x54409381ed12f2 0x199a093c15502ae 0x290c411412f8a86) (w 0x135c0db83550e52 0x231c02988310636 0x5440ab81270b42 0xccc41141bb908a)) (q (w 0x12f44ec83550762 0xc5c42281bb1082 0x1eec02988310c6e 0x49c2cf86eb0d42) (w 0xe9c0aa815102ae 0x11ac2e984ac8377 0x201415d89550a1a 0x2fb412d81b1095e))) (q (q (w 0x167c2be887511f2 0x175c3f1871f0b22 0x205c3d1852d0bd6 0x49c3dd80531062) (w 0x212c0ab815502a2 0x7ac5ab81308363 0x5540a880531062 0x36c12b860c8263)) (q (w 0xfdc0538375126e 0x7b626e84d70f4a 0x16441ba88eb177d 0x137426b81570422) (w 0x130c4a8425b8fc6 0x3c412d83c1068e 0x99e01e86370012 0x95c0f881b308d9)))))) (q (q (q (q (q (w 0x1412d8a090782 0xf43f1826703da 0x1d84132868e8367 0x1c7c49788310366) (w 0xf429787e300a6 0x1a84098884509ee 0x55c0a881550362 0x7d402983b71096)) (q (w 0x6ec255413180a6 0x1e04096847303d6 0x178c3dd80531062 0x49c13c857b0da2) (w 0x10a40aa815102ae 0x1364098828d0c1e 0x704422412d89ba 0x166400983eb03b6))) (q (q (w 0x63c29b8841097a 0x7ec2fe82a101c6 0xaec0968ae30fe2 0x136c26b828d060a) (w 0x1f8c2f186a10f76 0x1c142c686630bca 0x167c47c86eb0b22 0x55c093813104f2)) (q (w 0x14c0fa815502a2 0x113424c8290825b 0x4c42f287e3025a 0x14c18e8317024e) (w 0x2afa093c63900a7 0x1c9a096c49b08fe 0x14e2b681f500a6 0x49c029849b1061)))) (q (q (q (w 0x33a093c48500a7 0x30dc61640cf8936 0x24ac3d0413180a6 0x273c1f9831e82a3) (w 0x25741cc8627075e 0x14c01284f3093e 0x87c1e780ce82ab 0x3a0abc997182a)) (q (w 0x30c1a987a10fae 0x8c092812102ae 0x3e029803d013a 0x3c24f83670111) (w 0x8e1f58512801f 0x3e00783210162 0x238c1f9852f0c71 0x274065849f0732))) (q (q (w 0x2eca044c053001e 0x127c1cf845306be 0x62c28d415780a6 0x24e454983c7079a) (w 0x127c015808902aa 0x32c012802d12ba 0x297a044c00f013a 0x224223815711a6)) (q (w 0x32c012802d018e 0x226029800f013a 0x183c62b884f1291 0x4c2c2815780a6) (w 0x940158003018e 0x151c0638aaf0196 0xfe418a83e912ba 0x9431380890732))))) (q (q (q (q (w 0x274065802d093e 0x55a0d8c053001e 0x852059c0030166 0x18ec45881a702a6) (w 0xf44059801282af 0xfe42a383150362 0x2abc1cc895d0056 0x127c0128627018e)) (q (w 0x3c04e80cb005a 0x1f941be40b380a6 0xfcc18f88970692 0x22406380b304f2) (w 0x9401683990c4e 0x3c24f809d0196 0x8cc43140b380a6 0x6c6044837c834f))) (q (q (w 0x108c39285cd034d 0x20d20d3c20513f2 0x282c0d387450246 0x23f405680d30c42) (w 0xfac05881b10e7e 0x189c0448003018e 0x114c22e8399074e 0xb44ae849f074a)) (q (w 0x3c04e80cb004a 0x55a056c0530166 0x14c0018491039a 0xb94218834481a7) (w 0x34c57e827b0202 0x38412b8b3d0ec6 0x1a14375842311ea 0x8142c6859f13f2)))) (q (q (q (w 0x225c204840f07e6 0x2c405980ad07a2 0x257400f80c707d6 0x11741aa83990112) (w 0x9401683a508a6 0x127c007809d0196 0xf4445a401f80a6 0x2b42c283e8815b)) (q (w 0x1cfa056c3490bc6 0x2b454940b391fa 0xe64313801f02aa 0xb44ae849f0056) (w 0x3c04e80cb004a 0x50c29f400f8112 0x14c1a8401f827e 0xae029831e804b))) (q (q (w 0x22da016c05311b1 0x14c471408980a6 0x31e0298994815b 0x32065c05313bd) (w 0x14c005400d80a6 0x1e02980068017 0x2aba069c05314a1 0x14c1a140e180a6)) (q (w 0x55e029833e82ab 0x24ca0d3c0530f65 0x14c36741b180a6 0x6ee02983d48367) (w 0x2e3a0f5c05311a5 0x14c4c041ed80a6 0x8ce0298ba483eb 0x261a12dc0531705)))))))) (q (q (q (q (q (q (q (w 0x14c30d426780a6 0xa36029898c84e3 0x1b2a148c0530c01 0x14c35642c780a6) (w 0xb3e0298b1e859b 0x141a17ac053087d 0x14c572430180a6 0xc5e029834e862b)) (q (w 0x13ea18dc053112d 0x14c58a431d80a6 0xcce0298412863f 0x190a19fc053142d) (w 0x14c324434380a6 0xd1e0298902868b 0x191a1a7c05312a5 0x14c574435180a6))) (q (q (w 0xd06029834086a7 0x872135c05304d5 0x14c21d421d80a6 0x616029818486eb) (w 0x101a1ccc0531239 0x14c09a439f80a6 0xede02983ba826b 0x30ea1ddc0531729)) (q (w 0x14c04643c780a6 0xf360298ba0811b 0x85a11ac0530469 0x14c121421780a6) (w 0xf5602986648487 0x160a1f4c053159d 0x14c5c043f980a6 0x734174830480a7)))) (q (q (q (w 0xc1415d858885d3 0x74c61a440784ae 0x2d42204c1cd060a 0xa14145840f839a) (w 0x17140ae87ee850b 0x142c5a884f505aa 0x74c0e682bb0efa 0x19a414283050812)) (q (w 0x20dc01e87e1181e 0x57414282e882bb 0x103c1418c4c82bb 0x10243be4285830e) (w 0x44e3af81130517 0x2dfc4f081590a15 0x16cc31e86030536 0x1c6445786f50562))) (q (q (w 0x7641d941598af6 0x1e7c0ac8c4711a2 0x44c41e883b105e 0xa1417487ef181e) (w 0x44e41a883702ba 0x56629689e11065 0x44c145c2a30515 0x5642c68663107a)) (q (w 0x303c41d857b0dea 0x57414282e90fde 0x7c41454113906e 0x198c41e87ef0226) (w 0x44e14282e90b1a 0x71429384bb13ad 0x2d444198093031e 0x20dc0e981cd13c2))))) (q (q (q (q (w 0x20ec0ac81131076 0x1bac2bd86f5181e 0x57414282e90b3e 0x142089c835106e) (w 0xba441e811314b2 0x20dc0ae883b050a 0x2252089c1db106a 0x13c20acc2bb05fe)) (q (w 0x2fc289415d8a5a 0x34c0768100838b 0xe4414c85248203 0x262c46386ed09c2) (w 0xc2418385910b42 0xc1c0fe41db861a 0xc1c0e241fd8616 0x1a742cc41c58616))) (q (q (w 0x1f7413b8726850b 0x8c4432428b838a 0x204a118c309060e 0x1f7413b82310dae) (w 0x20741458815038a 0x7142b387dc8463 0xa6e2ad8baa8533 0xa6c29f81d7161d)) (q (w 0xa8c0eb82668547 0x1a4438e41d78536 0x16a40bb84291032 0xa6e0e287dd0616) (w 0x94444e820d0d25 0x10cc058875b0502 0xdac34884211782 0xc2c183829b03ae)))) (q (q (q (w 0xa643e1849f1026 0xa2c40a81c50fba 0x9d410b41d78462 0x9dc0ed881903a2) (w 0x1f743e1849f1026 0x75c40d8231038a 0x1a440fe41d18532 0x207a0ebc28b102a)) (q (w 0x1ff20e8c1d703a2 0x1f7440a803d024a 0xec429a41d7838a 0x219c2f8842083b7) (w 0x172c2c889f91316 0xc2c1868307040a 0x74640f881903a2 0x7440e28a490fb9))) (q (q (w 0x1f740d181d70936 0x7160eb849b038a 0x27ac4cc80f50279 0xc842bc416f82de) (w 0x75e16e8b6e83a3 0x75c4bc82e11691 0x1ae035827083af 0x12e20fec1650fed)) (q (w 0x1944b7421788fe 0x9d65c882148463 0x2d92026c21f0099 0xcdc257421f8c52) (w 0x17fa145c4fd09c2 0x1e9a11ac235055a 0xa6609b813b17d2 0x4c033819506f9)))))) (q (q (q (q (q (w 0x2cb214dc4290942 0xafc14b819714d2 0x275c09e83f705da 0x18dc1c9844b13d6) (w 0xa8e31b837e852f 0x7143d642b18026 0xc1e5a68b6c85d3 0x66e170819b0bed)) (q (w 0x1d1a184c1d91015 0x46408a8837024e 0xf1a093c78705f2 0x20dc3a3830b8936) (w 0x1e1c17c8119022a 0x22c219bc0ed061b 0x11fc41b437f82ca 0x1026186811f078f))) (q (q (w 0x118448b847f0619 0xf1a207c3f7066e 0xf44058179024a 0x4ae0958012878f) (w 0xd54299852b10b1 0x1bb428a846908ca 0x12ec2bd85a10e32 0x1cc1da8861031e)) (q (w 0xcdc10782bb0b36 0x241cb82f70b66 0xfdc2078637000a 0x14cc2e188588827) (w 0x104c38a846506aa 0x83c17b84bb031e 0x141cb859b00e6 0x18dc1fb83370012)))) (q (q (q (w 0x1224093420f881e 0x2452093c4170bbe 0x48c28a87470582 0x15ec38c849b106e) (w 0x2fc40e782d08827 0x4c17489070722 0x14ac18981930662 0x11ac232835506da)) (q (w 0x2184209846908de 0x2400282ab076a 0xcdc42187af0116 0x1fdc24d8837104e) (w 0xbdc2d984bb041e 0x168437682050d62 0xafc2638859093e 0xb461fb840f0c6e))) (q (q (w 0x193c3088c250ca9 0xdbc0c981910aaa 0x14ac2928a810632 0x22c004835506da) (w 0x1bb410289f90d62 0x202a174c1c50b42 0x49c15681250d52 0x5fc1748465082e)) (q (w 0x217c39284af0afa 0x210c3d7885905a2 0x126c41b8827066e 0x16cc25d820f0fee) (w 0xafc2bd870f05ee 0x103c24f83f70c6e 0x95c12687e6824f 0x3fc2be85790162))))) (q (q (q (q (w 0x27e441b885f0e4a 0x154c28a40ff840a 0x1b9c33b8b690c7e 0xea41d685050dca) (w 0x17bc1da88610082 0x1e24273815b01fe 0x49c28e839310a2 0x15ec2d087191106)) (q (w 0xafc17b84bb0b66 0xfdc42187af0116 0x20dc24f88270c6e 0x1060e2840f0936) (w 0x18a421480db1425 0x9040ad8a3310a2 0x16442b5865d04ae 0x18dc1e980bf104e))) (q (q (w 0x7c4207849b093e 0x140048937012a 0x3fe020820d0fce 0x13b41b68569038d) (w 0x214423283930a1e 0x10a41a6862901a6 0x182c304878702b6 0x197412b81190482)) (q (w 0x3fc17685910ad6 0x18dc1fb83370012 0x126c41b849f104e 0x1f9c05f820703e2) (w 0x3fe2078041041a 0x4640098c470f0d 0x15dc2b5876506b6 0x1f9c05f849b106e)))) (q (q (q (w 0x1ba4281412790be 0x12bc5b9832304c6 0x1c3c0d584250872 0x1a0c33f8bf113f2) (w 0x56c009824102ce 0x49c2dc8a330b66 0x217c392862910a2 0x81c3f380bf01fe)) (q (w 0x1402081f1041a 0x126c31b88430f5e 0x83c207849f104e 0x3fe24d89168083) (w 0x1782093c03d09c9 0xf43fb85f3034a 0xc5c0e78a0c82ff 0x24dc04a81af090e))) (q (q (w 0x7fc01e80050012 0x25a40518337166e 0x4c01e81f102fe 0x6ae002894482ff) (w 0x35c01d81010619 0x140048937012a 0x2449b80950356 0x8940a78227000a)) (q (w 0xee0bf80410426 0x4ca080c2a7106d 0x11fc099c8371426 0x231423481290f0e) (w 0x97c11e868308c2 0x6fc11283051016 0xcdc3f382270426 0x209c02080a303e2))))))) (q (q (q (q (q (q (w 0x4a607f803b0eca 0x11a4099847f05f1 0x15ec368803d08c2 0xec41380a3066e) (w 0x40201dc12901fe 0x217c302852f0c8a 0x138c0af8b9a8203 0x86403282410222)) (q (w 0x84c3b880bf1482 0x1ebc08085e50fce 0x63c25e81f11086 0x81433087f70322) (w 0x167c38185a11106 0x17b400985910cba 0x2164233835510a2 0x195a080c1c50b02))) (q (q (w 0x2904120838b02be 0x18e2094c1c5017e 0x28c02080050202 0xc5c3b24101866e) (w 0x11844e184090267 0x4045248213044a 0x140048937012a 0x28c19b803b01fe)) (q (w 0x74c5f8403b8082 0x80c0098101839a 0x4b441b417f8076 0x202c0d5c30d024a) (w 0x5fe051803b02fe 0x6fe2e4823b084d 0x7fe004820906fd 0xcdc24f83c708c1)))) (q (q (q (w 0x95c2438132840f 0x18c42b581a50812 0x69627788508267 0x8260918375106d) (w 0x55a106c11b0ec9 0x127c231420f88a6 0x56c1a481a48427 0x166412083a3097a)) (q (w 0x144c381865d0642 0x127c05f859f0b22 0xd4c1d7885907d6 0xa120d2c041066e) (w 0x1f9c5248851097a 0x21641f5849f034a 0xac020833706a6 0x20d2c3f506be))) (q (q (w 0x64c2e480170242 0x21444a485ed02b6 0x7fc52481fd1016 0x1ebc0458009007a) (w 0xd4c42c849f071e 0x1941aa8041066e 0x2b40594017838a 0x21441a8832b0746)) (q (w 0xae4045c18f0bda 0x5c3f381fb0fee 0xd541af802b034a 0x25c1fa849f0012) (w 0xd4c42c820f0146 0x118c020833700ca 0xcdc24f8065041e 0x83c0d28212802f))))) (q (q (q (q (w 0x22c01540b3866e 0x118c28f82b906aa 0x127c00481fb0fee 0x83c051809707ea) (w 0x10419b835310b2 0xc6c1d1408b8166 0x56c2e4832112d2 0x23c40b288511292)) (q (w 0x216404587e7007a 0x127c020800906a6 0x27419b80a307ea 0x1dc01e89688117) (w 0x82410640b38116 0x1043fb81fb0266 0x1dc3a38017012e 0x2cc3f380bf0116))) (q (q (w 0xf041864017813a 0x1dc00b80b392d2 0x5e00980a30116 0x25a4092831d106d) (w 0x19ac405823706b6 0x22e02080b10fee 0x29c099c11d0ec9 0xec405808b014a)) (q (w 0x402045c337002e 0x5c19b80a50152 0xee009808b0076 0x29618281d304d5) (w 0x22e045801304ae 0x217c39285d10871 0x2c4045866a8153 0xc343fb80410076)))) (q (q (q (w 0xec10387e68077 0x5fc1e0403b802e 0x5c18681ab1016 0x3fc49d40178076) (w 0xcdc0bf82b48077 0x4c2a4803a8117 0x2619b80170012 0x95c14783f90151)) (q (w 0xcdc17d8a6701b2 0xe40a6814f0082 0xb5c1708bbc802f 0x22c16f894d02a6) (w 0x5c099403b866e 0x2cc1e082e51016 0x274045803b061a 0x15ec3878009012e))) (q (q (w 0xc54186400982fe 0x47c3b24017866e 0x294009403b906e 0x4643c381251016) (w 0x5c41b856b04ae 0x10400487f703f6 0x94424a408b817e 0x1f9c060801311e2)) (q (w 0x5c41b803b0116 0x20da00bc17f000a 0xee00b849b024e 0x95c3c380a509c9) (w 0x1f9c05f8b3d0232 0x4c2c8865d0076 0x1fdc00b849b106e 0xa42004c0410012)))))) (q (q (q (q (q (w 0x2b200bc21d088a 0x5c25b84b3091a 0xee0e2879a802f 0x1962020c1c50cad) (w 0x714188408b838a 0x2960e28900813b 0x19c2054c1c50d49 0x71432740b3838a)) (q (w 0x4060e2865281ff 0x79a093c1c51175 0x7142ee4133838a 0x5960e28476829b) (w 0xef20bfc1c50d5d 0x7143e24193838a 0x60e28000834b 0x1a320d5c1c504b9))) (q (q (w 0x223c00941c5838a 0x15f406a856a83cf 0x7f613c85d881ab 0xd0a0bac49d02e9) (w 0x90c1dd41ff84f2 0x66e0a9819a840f 0x51e1be81471209 0x8263f685fd0fb5)) (q (w 0x1dbc274896d02ad 0xd9c00180790ca2 0x4c2001c6d7093e 0x127c23f81eb08f6) (w 0xe001801280f3 0xc24f8b77184d 0x127c3c980030286 0x20442888c3282af)))) (q (q (q (w 0x494036874d0ed6 0x126c41e8123023e 0x29607f80a4841b 0x4543c6847f0965) (w 0x30ac3a6420f8196 0x83e065802b041e 0x1d3408a896b0f19 0x83e10780cb0616)) (q (w 0x1b0c0ad858f02b9 0x23ac19084f516ba 0x15e430688570cba 0x18a432d85770b22) (w 0x10dc05a8175105a 0x2d61a7886304ca 0x1fac05a81bb019d 0x4743a68811007a))) (q (q (w 0x83c3b5811b185e 0x33e0ce8012816b 0x127425981eb096d 0x8142c78a4682bb) (w 0x99405b865b0ad6 0x10e42c7823c82eb 0x49441e419d84c2 0x4743b5420f888e)) (q (w 0x16cc0f0420f841e 0x17020f0c8790e3a 0x96c3b2421386b2 0x25a4092811d106e) (w 0x7ba10cc80b12fa 0x1be0d0853b00de 0x55a07fc0ff0ca9 0xc22043c08706ca))))) (q (q (q (q (w 0xa2460841ef83ba 0xb9c608421d8506 0x4943f6422585d6 0x8ee0928810844f) (w 0x41e02d82f3020d 0x15e2121cb0f036d 0xa82126c3270862 0x19743318b3d05fe)) (q (w 0x9460fd85910b1a 0x2ce05986b3077d 0x212ec3270bcd 0x754461425f807e) (w 0x9e608f876884d7 0x7ec2fe83ed0ad5 0x8960e98224850b 0x267a0a2c1450f19))) (q (q (w 0x41c00642898b9a 0x44c0094107814e 0x20dc08c87868227 0x6ce0d98012851f) (w 0x2e003800b09fd 0x20f2113c2270fdd 0x45c3ba423b8476 0xa9e17188628523)) (q (w 0xb462fe82ff0cd5 0x3f216fc1170289 0x11c207ec0ab05ba 0x15742b942e38242) (w 0x4ce099850a85d3 0xee451786130995 0x1c3c13184af0266 0x10c42bd860d0dea)))) (q (q (q (w 0xbae46d8bc48267 0x48e17581230e89 0x1a2416282ef0139 0x145204ec26f0d0e) (w 0x27604e82210446 0x15a137c1fb0481 0x26402b42eb860a 0x18dc49f8a7a85df)) (q (w 0xbde537801285e7 0xbbe56982ef0ebd 0x29b45a842f98866 0xf428889a3087a) (w 0x18dc2c68685132e 0x10cc0688ad30852 0x14445a840d185de 0xbe44cb86251346))) (q (q (w 0x2b4c214863701a2 0x24fc2c9860a81a3 0x7c416942ef8c6e 0x34624d80d085a7) (w 0x17c0ba82791075 0x9e60688997007a 0x1df217cc44b0025 0xe3406a42fb8912)) (q (w 0x2dc06ac637040a 0xb8413840b784ca 0x2dc41d406b80d6 0x9e406e805f023e) (w 0x87c47740b781a2 0x126c05b40dd9382 0x23ac0ce8422816f 0x282a08fc8750cba))))))))) (q (q (q (q (q (q (q (q (w 0x5b42448295140a 0xb9c604419d8936 0x87e3af82eb03ca 0x15e05b849b00ad) (w 0x2d543b58699043d 0x34424d819d02da 0x67602b80b70ed2 0x1d440f2849b16a9)) (q (w 0xc141f581b90ac6 0x3544fc82570d86 0x1d543b480d1040a 0xf45a980b7033a) (w 0x1b4c163405780ae 0x13ca05bca850736 0x18dc25d82d3170a 0x356091883481a3))) (q (q (w 0x2d5428881e51845 0x24402b809902da 0x10433e40578936 0xbbc5a8404182c6) (w 0x1a407486308123 0x98c0b186790202 0x1a140fd8b3d0482 0x75c09e40998b1a)) (q (w 0x76a080c16702e6 0x40427881ef09ea 0x26411380f30b8e 0x1b0c190832907de) (w 0x1143ed80bf0af2 0x18dc21881250f2e 0xdf457e84df0026 0x8144fc857b0dea)))) (q (q (q (w 0x1641d74101960e 0x9a45a88a330d8e 0x4c0b881cf0562 0x296a02cc63700ae) (w 0x27fc1ea80c30286 0x164079833f0602 0x15c0098171039e 0x8ec0ac81c480b3)) (q (w 0x10d421688d501e6 0x2cf408f81f10ec6 0x17c47d80bf0ad6 0x404400882f00b2) (w 0x164457e80f906fa 0x1634342857b0e32 0x49402c410184f6 0x17541064045808a))) (q (q (w 0x1c04305809d12f2 0x10a4215842f094a 0x17bc02b80cd0c6e 0x16612b88030f2e) (w 0x165433d82230785 0xc8419480d102c6 0x73c02c85790d86 0x7ec59e824102f6)) (q (w 0x1c6426f8057019a 0x1c0c10289f90af6 0x17bc2c686850b3e 0x38202cc125017e) (w 0x2ac16e80fd0712 0x89c079819505e6 0x2c1c02b801300b2 0xdf4022805f0202))))) (q (q (q (q (w 0x2ac494405995fa 0x2140418b5115ce 0x72c0cf826b01c6 0xbfc0c7815b0bfa) (w 0x7ec59e82510482 0x163434280570026 0x1c040484083817e 0x241c5a8408580ae)) (q (w 0x15e402e832101fa 0x73c042842901c2 0x2004041822701e6 0x4c022805f00b2) (w 0x4041be8afd00ae 0x185c5884045893e 0x17605f826e80b3 0xcfc22d8b21083d))) (q (q (w 0x15c4f38a8502de 0x65c29b408593d6 0xe6c1634091837a 0x1b1c05b82a3036e) (w 0x2db204ec36900ae 0xa0412786090456 0x20ec0ad84f5016f 0xc9c4b885c909c2)) (q (w 0x1f2068c0570c6e 0x172441d815b0502 0x6da07ec32712e2 0xc9c27282a31192) (w 0x27ac0ee80850d8e 0x4c399837d160e 0x406022854d00ae 0x4c08080910139)))) (q (q (q (w 0x9ea048c0450a9a 0x7742728971016e 0xdf402b80130c6e 0x1ccc19385c902b6) (w 0x65204ecbc5008a 0x13d404e80f313fe 0x2c1c25e832709c2 0x4c3998afd06fa)) (q (w 0x127c0488bc5008a 0x8142c886b11316 0x159402d887e8123 0x6dc5a8815108a2) (w 0x21436382690546 0x15c009863713d6 0x2bf404880450a9a 0x77441b405b86fa))) (q (q (w 0x21641a801301a2 0x21407e81dd122d 0x20d402b80131042 0x249c419837d093e) (w 0x16444c5809100b6 0x192c1be405b808a 0x246085859c810b 0x63c0488a85044d)) (q (w 0xec41aa8b670a7e 0x2c1c04284e50e52 0x16c02f854d0026 0x11439982050d62) (w 0x6fc2cc4091893e 0x13e41ab83591282 0x13440ee84e50e52 0xc9c2e484e102be)))))) (q (q (q (q (q (w 0x16c02f80130532 0x1c0c10289f90d62 0xdf42c8898b0b3e 0x2f140228733097a) (w 0x127c58340918122 0x23ec59e40918122 0x163434288010106 0x24405f837d15fa)) (q (w 0x317a041c05b00be 0x153400980850596 0x8a204ecafd008a 0x704106868b0912) (w 0x20d449381dd106e 0x89c079809d02b2 0xc9c28983eb0106 0x20cc40080131042))) (q (q (w 0x167c375857b0e32 0x2bf4022858d0d0a 0x17c04880bf06fa 0x11624d849f00b6) (w 0x1e003831f1465 0xecc0e6800d0015 0x114005c1d903a6 0x18dc00340458936)) (q (w 0x1160228012800f 0x93a005c00b0025 0x18dc0b882730402 0x2df202dc04500ae) (w 0x11402b82870556 0xab407d83868107 0x246022841d05e2 0x1e5c04ec4f70265)))) (q (q (q (w 0x18ba05bc12509ca 0x1142fd82ad0492 0x53c035862281a3 0x774225406b808a) (w 0x115c1fb857f027e 0x18dc1c9823513d6 0x1a07dc013008a 0x8e40304007961e)) (q (w 0x11642278297020a 0x8d407d85fb13d6 0x54c00980450726 0x1392030c0570156) (w 0x8345838bc51306 0x127c03080850122 0x2440e3406182f2 0x5e403081770106))) (q (q (w 0x2441064061808a 0xdf434b81dd0e2e 0x20040bc88fb0b1a 0x4c02d80610fde) (w 0x15ec27a829280b7 0x27740488837181e 0x5dc1558083050e 0x15c022806100b6)) (q (w 0x67c003405b82f2 0x16e24f801300b6 0x16c030c3d906f9 0x90c22b82be80b7) (w 0x11431b8b0f034e 0x20a048c1cf0107 0x5e4244841d14e6 0x1ba055c061008a))))) (q (q (q (q (w 0x1b1c44e8be106d6 0x24402b801304e6 0x4c0bc837d03ba 0x2fc02f406180c2) (w 0x2c1c126838280df 0x16c24f827b00be 0xb042ac409180c2 0x20043f788fb01f7)) (q (w 0x184055820d0122 0x18241b1851680c3 0xaac22480e10342 0x18dc0a785a90d8e) (w 0x15c1408013008a 0x73c0ea80828123 0x16c1be80130122 0x77428b408380c2))) (q (q (w 0xaac14384490c12 0x15c31b814f00ce 0xa6c3144091808a 0x1bc58383830157) (w 0x16c24f804500ae 0x2d42037c08300c2 0x2440e7808383aa 0x4c030806f06fa)) (q (w 0x774272406180b6 0x4c31b843103c2 0x9ec1be8045098e 0x8144fc8383160e) (w 0x127c030857b0e1e 0xf545e7406f80b6 0x2e6412b8091913a 0x8042d981dd106e)))) (q (q (q (w 0x4c31b82bf05da 0x114263858b00ae 0xd641b880a481fb 0x10b421a825d16ce) (w 0x1c7408680b9017a 0x20bc07e83eb0a26 0x1c3c4c5829900de 0x15ec2c886b113f2)) (q (w 0xe0c5ea8327040a 0x1841be827b160e 0xafa037c05b093e 0x15ac28981f107d6) (w 0x15e421888fb017e 0x17c5838383064e 0x11431b806f04f6 0x16c24f8061098e))) (q (q (w 0x17a42c5809080df 0x4c02286370502 0x3442dc409180ae 0x6ba052c0450822) (w 0x284053851508d2 0x19c0b085db0b66 0x15e4289842907d6 0x71c40080bf0582)) (q (w 0x24402f80a5041a 0xe0c193857b0e32 0x5e41be8227160e 0x16c03084c700de) (w 0x127c02280570c6e 0x157c22c861e80b7 0x1860228143027e 0x18406080f50305))))))) (q (q (q (q (q (q (w 0x18dc1058199136e 0x18602b8013008a 0xe1424f81d5000d 0x5e4079806b06fa) (w 0x18a2003c01300b6 0x2fc24f8b070862 0xe0c02d806100be 0xe1413d8083000e)) (q (w 0x5e4079806b06fa 0x2aa037c01300b6 0x114030805f017e 0x1c1c1805700b6) (w 0x20c037849f160e 0xdf4079838500d6 0x2c009805b02f2 0x1162b380078936))) (q (q (w 0x9b202bc0071491 0x1c31c405b800e 0x1ae003821880c3 0x1f2a037c1bb0969) (w 0x16400940838926 0x8ec16089548123 0x8ea050c46907c2 0x34c244833502fe)) (q (w 0x2f8a052cafd08d2 0x50c0e7830712ee 0x17ac02c817104d2 0x20dc0528aa90026) (w 0x9ec1138997010a 0x20bc3cf837d15fa 0x19aa02cc007024a 0x2ae02f88fb017e)))) (q (q (q (w 0x166092822700b2 0x1c19583cb0739 0x3f6019803481a3 0x22340ab85a7001e) (w 0x3461b280d101a6 0x166003805904d9 0x1c0a383df1195 0x406166875681a7)) (q (w 0x1ce2082c47f0599 0x47e02f82e30cd6 0x2fc08f811d0201 0x20423f805700be) (w 0x19aa080c12100b2 0x47c080810507ae 0x48402b805f017e 0x16602d80590102))) (q (q (w 0xfbc04c41018092 0x2fc2bc86c30652 0x8144fc804900be 0x1e5c26f87ff0133) (w 0x203c40084310fda 0x265c0bc80d100b2 0x34602d800706fa 0x7ec53080cb0965)) (q (w 0x1fb4080805f017e 0x16b402c817908fe 0x16602d800701a2 0x242055c0ab044d) (w 0xdf409280ab0c96 0x262048c059075e 0x203c40087ff0862 0x137c04887970fda))))) (q (q (q (q (w 0x6d424487a88133 0x4cc257823b0b66 0x2bf40ad84ef09ea 0x1243ed81d100ba) (w 0x15ec21886850e1e 0x2004042880b0b1a 0x2443cb87ed101e 0x9b402c83af0132)) (q (w 0x1c8c4664049800e 0x1c23e808d0666 0x34c284828c811b 0x19b40788b448123) (w 0x11fc25a84b3062a 0x1dc1a84099800e 0x98415340d1800e 0xc2c3ab410186b6))) (q (q (w 0x40408f866b0247 0x48408e808d00be 0x24402b805f017e 0x47e02c8049011a) (w 0x14a400a829f0c61 0x11d4339837302c6 0xffc366805d0caa 0x1bb45b9865d04c6)) (q (w 0x16442b589fd0aae 0x2d6c2a182c3058a 0x1a8c0fd80f90b6a 0x20240bc88111016) (w 0x1e5c40187ed101e 0x137c0468091023e 0x2fc02484a100b2 0x1e3a00ac05700be)))) (q (q (q (w 0x10a4474820507d6 0x24600380550916 0x1d3208fc1230e71 0x186408f806f01f6) (w 0x244080811d0242 0x540bc847f01a6 0x16402b804900be 0x1f2c026406f800e)) (q (w 0x1bc00bc007002e 0x1be024817908fe 0x13ac22f84bb07c9 0x15e4361832107d6) (w 0x27e425980070852 0x202c5ad82050dda 0x24403788091022 0x14b40bc847f01a6))) (q (q (w 0x12402b805f002a 0x97200ac00700b2 0xfac1aa8513021e 0x1df42448b3708c6) (w 0x1c19380e301ca 0x4c00382448093 0x6442a5852680df 0x34e00382f48123)) (q (w 0x38c1a980770309 0x203c4f0880a81f7 0x2ce41ff81c48203 0xbea087c0e5053a) (w 0x134c286411f88fa 0x96c5b2412389aa 0x15141bb84ca827f 0x21e430989e0828f)))))) (q (q (q (q (q (w 0x4fe09f81c882a7 0x55e39e825b0eb9 0x5fc093840302a5 0x1c3c37a818110ee) (w 0x542093c4f70af6 0x63418d802b006e 0x36406f8035014e 0xe4001800f0852)) (q (w 0x2d44583835f0846 0x2874024846307d6 0x27e408f869517be 0xdf457e8997040a) (w 0x3e003810901c6 0x10d421683710165 0x49c3148b6704ba 0x43a01ac2050d62))) (q (q (w 0x249c2e585950516 0x1c3c2da80a1010e 0x1c144c5857b0e32 0x2c1c1be83d10b22) (w 0x42c007823b006a 0xe0c3cf882f0212 0xde0908117024a 0xe62c084c705d9)) (q (w 0xfcc0a887110055 0x1c001837d07ee 0x152c09487e08093 0xc3c01c81f104ee) (w 0x1c6432085150b66 0x1e7c2c8865d0af6 0x11a42c088350582 0x24f401b804908c2)))) (q (q (q (w 0x3a4071837d07a2 0x8ec01a8b0701ce 0x20bc084810b001e 0x4941c1827b0f3e) (w 0xde0038121022e 0x1534028801917a9 0x51c05440398476 0x53421a842d130a)) (q (w 0xd940088423106a 0x1184231815107d6 0x29427b80390b5e 0x2c1c0018037106e) (w 0x3c11d82c1006a 0x48407181090216 0x15ec38c86f5022e 0x9ec1c1820513f2))) (q (q (w 0x494417879f15fa 0xeac29a4035800e 0x280421380691282 0x19842bd86f50222) (w 0xde0c0820513f2 0x1e4c22f80fd02a1 0x43412e83550b4e 0x249c55480370162)) (q (w 0x1e7c1be8afd132e 0x49408b811f105e 0x16444c589a109ee 0xde0038383064e) (w 0x274436c851d0981 0xcc1d583810076 0x3c41aa81510722 0x1941f5869508be))))) (q (q (q (q (w 0x19840888629084e 0x265c10289f90d62 0x16444c589a106fa 0x1c57e85af064e) (w 0x22c1ac84c08073 0x10b401d81a50db2 0x17c1d5827703c2 0x2f405c8b6704ba)) (q (w 0xdc01c810d017e 0x21441b89a10976 0x15ec3878821064e 0x262c10289f90d62) (w 0x1e7c13d83830b22 0x543f78035105e 0xde0928117023e 0x2f7c06b827d020d))) (q (q (w 0x3b405383e90182 0x2bf44cb803102a2 0x1f6201cc00306fa 0xf4425380870352) (w 0x2bf42d7815100ea 0xee003837d0006 0xa9420282bd143d 0x441b803f09ee)) (q (w 0x57c0f981f90076 0x8fc5ae823d0222 0x2ac3f088fb017e 0x47c01b838f0072) (w 0x1c3c08b81210476 0x197410286610af6 0x1e7c13d83830b22 0x4943f78035105e)))) (q (q (q (w 0x10d44a04001802a 0x18a4500842700d2 0x2f5201bc3270222 0x9741aa85210a72) (w 0xde42a08037021a 0x15342da8b390a1a 0x27e4330857b0e32 0xde0c78383040a)) (q (w 0x1a4047808b07e1 0x19840888a01084e 0x148c19d403993f2 0x1aac35b835d077e) (w 0x9741b880430116 0x43405e80b916ce 0xc9c09380370072 0x81435881170242))) (q (q (w 0x1e7c1c185911316 0xa942f08125105e 0x77460740378582 0x11a40a88b770026) (w 0x16d459c80310a1a 0xdf42bd87190156 0x2c1c00182c10c22 0x9ec01a8001006e)) (q (w 0x1c00a81250fde 0x7e412f81108073 0x4401887e1017e 0x20dc05285af02a2) (w 0x2c1c0018039010a 0xb042f082a5006e 0x1e7c41780350002 0x4843f7827b15fa)))))))) (q (q (q (q (q (q (w 0x541028661024a 0xc540404001800e 0x409f8080806b 0x117a01bc007002a) (w 0x10a41f5821710da 0x1c23f8425084e 0x117c21483c48073 0x9741d38355042e)) (q (w 0xc9c01c810d16ce 0x11fc10289f90d62 0xdc0ab8039800e 0x5c00380010102) (w 0x6000808108fe 0x1c400803114a9 0xe840f489788063 0x2954440803303c6))) (q (q (w 0x2c4086805f16ce 0x81431485790d62 0x10c41be8997100e 0x25fc3ff880f1002) (w 0x540bc8033800e 0x1dc35f40378002 0x1fb402e815b0026 0xc43ed800306fa)) (q (w 0xee1908001002a 0x202201fc3d100dd 0x594446833d028e 0x222411d84010912) (w 0xfc40580b709ee 0xc9436183eb0076 0x1c3c4fc865d0642 0x16442bc86d10dea)))) (q (q (q (w 0x201c0bc857b040a 0x203c400843106fa 0x5401b80310fb6 0xe440340318002) (w 0x40bc80150ffe 0x11fc00b40018062 0x60bc80310002 0x68a018c0071455)) (q (w 0x2b1c3154037800e 0x16642d983eb0f52 0x2dfc3dc40398b2a 0xee09c813b0f56) (w 0x10201fc00705b5 0xa32020c17b026e 0x10e00384b31856 0x2cf407380410481))) (q (q (w 0x4d40ae404183f6 0x55425a40498b5a 0x1a6003815d051a 0x512037c4890aa1) (w 0x39418a80890aa2 0x17c05f828501c6 0x101c4e64075807a 0x1fec37a87190a86)) (q (w 0x1fd404684290af6 0x1fe43fb804902ba 0x12602483ae810f 0x1d60058075010d) (w 0x12403a870900d1 0xf3c1a040498016 0x1d5a034c0770f96 0x10c185842902ea))))) (q (q (q (q (w 0xa3203ac03d00be 0x1c02183b70886 0xe54012877a8087 0x12dc0e583a700fe) (w 0x18d41508429031e 0x4400d81d30576 0x1040ec830502b6 0x394074825700ba)) (q (w 0x1ac432e86630216 0x16442c682850ad6 0x7ec00980bf040a 0x46003803d00be) (w 0x1c25a89af07c5 0x124008800a8037 0x1f3c164401189be 0x4543ab877503a6))) (q (q (w 0x10c3fc40258236 0x44012873900ea 0x9b45a7800b0026 0x46c3a84011800e) (w 0x960e682e7044a 0x5242e783f70421 0xe9401787708083 0x14bc488402f800e)) (q (w 0x5745c481348087 0x1d603480128093 0x2a012c1d30049 0x872024c0110092) (w 0x10640e982830dde 0xf8c23f834b185a 0x1c25b84b31356 0x32c23f8c2c80ef)))) (q (q (q (w 0x108c1f580c90036 0x7340ec80770852 0x27e402f80bf0016 0x4c01e8049040a) (w 0x940234049969e 0x30b405681cd082a 0x2e2403c80cb096a 0x96003806902ba)) (q (w 0xfac0ec89f70035 0x12cc25a84290d86 0x11e003820513f2 0x4c41d382890169) (w 0x11fc23e830d03b2 0x17c012804708f6 0x124008803d0016 0x1efa008c013000e))) (q (q (w 0x6c214837b154a 0x1c01e84b3096a 0x465a780108037 0x962a184730b45) (w 0x170a01cc0070071 0x1c142cc83eb165e 0x12da023c0070b22 0x1c22f4049800e)) (q (w 0x1de00389c880d3 0x16aa03cc00710dd 0x1c0d84087800e 0x22e00389388113) (w 0xd82046c0071275 0x1c119408f800e 0x29600386448143 0x2cda054c0070929)))))) (q (q (q (q (q (w 0x1c20540ab800e 0x2ce00388dc8163 0x13a05ac007069d 0x1c1e6404f800e) (w 0x2e60038206816f 0x4c205ec0070945 0x1c02940c1800e 0x32600383fc80a7)) (q (w 0x18a2003c00700a9 0x252c00940558852 0x3664f280128197 0x4a06fcb210025) (w 0x1b0400940e5858e 0x3b662f801281cf 0x4a078c4bf0025 0x84009404b8096))) (q (q (w 0x2f605e80128043 0x4a07eca370025 0x9ac009410798de 0xbe01780128213) (w 0x5e2009c0d10025 0x440004007800e 0x1fec2da85f881a3 0x187403381fe8217)) (q (w 0x6b4110868680cf 0x3ec0bd82090b3a 0x19c2a68b3d00ba 0x8dc157808f01c2) (w 0x200c3cb87ed0bde 0x3442c686850022 0x1bc034408f817e 0x1ca4289835507d6)))) (q (q (q (w 0x2fc0478b0712fe 0xdf43e984c915fa 0x200440582050d62 0xb42047c011100e) (w 0x4409280bf001e 0x2bf407c8227011e 0xba2007c0110706 0x3c03380e1092e)) (q (w 0x344008899715fa 0x13542678594801f 0x13403c8c1480cf 0x440038447018e) (w 0x3e007800781a2 0x144c51a83eb00d1 0x202c43280bf06aa 0x1a610286b11002))) (q (q (w 0x70c32084690205 0x38c29b821b0a82 0xb042b085fd031e 0x64583832700d2) (w 0xe0c11381fb0476 0x3e2a6800f0022 0x1ce200cc0530e99 0x1a61488121016a)) (q (w 0x241200bc1ed002d 0x11fc23c80798376 0x16b406380b714be 0x3e068800f0022) (w 0x1a600880690fd9 0x3e068800f007d 0x3c047c0110109 0x3e068800f073e))))) (q (q (w 0x3a02cc01100b2 0x89a007c0590062 0x5c12340598022 0x1a1c07482d0802f) (w 0x290409b817b0252 0x163434280bf00ba 0x164438281fb00ce 0x1bac2da80910b76)) (q (w 0x16641f785950b3e 0x7ec2c88705097a 0x8ec037803880bb 0x12f40fd80cd00ba) (w 0x2f541c18059132e 0x3c2c887050022 0x3c0070073 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644571322),(1,1695883),(3,9335133491663922421815),(4,16107331696),(5,1835201),(6,98967590600851),(7,15772106807),(8,1581242),(9,127007821783185),(10,136354945564858),(11,136904298848448),(12,9298172441823565283344),(13,846823530906892690564140507280),(14,1058451475145834560),(15,1058456972905496710),(16,1117006519592108152),(17,14160543766),(18,114852565058373787259985949),(19,869297544567668850),(21,14228750536),(22,139103322103961),(23,8486434630092149047438),(24,2040039),(25,74961887327300494340366400),(26,15101067418),(27,2039991),(28,8855473106452665491511),(29,138554169499683),(30,1581239),(31,2039922),(32,76473745587089785239273586),(33,9150621012183183966323),(34,1499250),(35,5682115147490138669098),(36,15101264080),(37,136351992373368),(38,12886147216),(39,940943844543340039500693594210),(40,4612231017211802509372),(41,123709554925713),(42,119303924473878),(43,1892535),(44,15033909306),(45,1892466),(46,37783175096035903843786776),(47,1490998),(48,246),(49,113812004331655),(51,203417369485362),(52,136904298676282),(53,16107700336),(54,138553498763388),(55,2072797),(56,129205166981262),(57,842266599142613106),(58,15101190289),(59,123709823754385),(60,1013426478418231452),(61,623994323982949520452337795132),(62,1121499123901980838),(64,15101067420),(65,1139534414675681425),(66,16175071424),(67,111063224967282),(68,119311106113690),(69,1040445877024571527),(70,1053957775351300234),(71,16175071418),(72,13356005718149585920045),(73,869297544567799922),(76,1053966021688533107),(78,37783396483986388672765986),(80,136904298856605),(82,1035928528602734689),(84,9150666050926625734753),(85,139102315061402),(86,123709286916303),(87,63173790476715710720688274),(88,8634004052691502841971),(89,1117024664621424808),(90,136904298438801),(92,136905372737693),(93,579425458704555253046377447483),(94,100616522113121),(96,1013424279059136656),(98,16980123835),(99,136904298930380),(100,139101778436253),(101,1035927981263085710),(103,12550758539),(104,2031802),(105,132506251927705),(106,15705309290),(108,11409891470),(110,8486430120992949600278),(111,1058448727910523015),(114,98967590600846),(115,127007485935751),(118,1135039063265132731),(120,1058472918575620231),(126,1108012517094449287),(127,247603725516224686323537100806),(128,111230326070575914944356416),(130,123705595469969),(131,8671005645374336647302),(132,1835177),(133,62478827583201969768491270606204387384),(137,128657894416480),(145,208915598712892),(149,846779544820039794),(150,123709152518301),(151,4612203994514123972650),(153,37783396483986938428579874),(158,91819019944070),(160,98416089710726),(161,124804368777350),(162,9298276037809067155484),(165,99515601338502),(180,1035941726299537547),(181,4169432578455012253710),(188,1573020),(201,247617025176164644919093821456),(205,8670811987840976789619),(211,98968060395688),(213,20771621603098540048385073601634009122),(217,12953485447),(228,126456723275878),(239,15503515783),(243,102815814008966),(245,123709890896079),(250,1112512816911843481),(251,7626800101776549316084055187292256),(254,1121520566325100658),(258,428),(261,102816619585650),(263,1135044009858662465),(265,13355924648407215857675),(266,819754100241612915),(278,9150449855604658192552),(279,14832631952),(280,80273610948623),(285,138553499058300),(291,13893107868),(293,128655746629738),(298,9334894774494520754291),(302,56630151036942),(307,98967590625448),(314,9335043393282626437235),(317,136354475802744),(326,15101305032),(327,131956428996720),(343,13892722831),(359,842273747042107549),(367,9298276037809067155521),(379,12550774938),(380,9150693078025170075783),(385,9150449853955188408377),(389,15100747921),(390,16107405424),(397,116562259992721),(412,114907354636395),(418,869298094726135922),(419,15101026461),(446,15033958544),(449,126458871152742),(459,842271545871089778),(460,106115490013355),(463,16712081633),(471,15705333875),(480,106115422896285),(484,3408064),(492,1384593),(494,12282306727),(499,135804921208946),(505,14295916658),(507,14161174642),(509,1139516821147631786),(518,85767141990428),(525,73752592536779443454320793),(576,123708951339123),(610,134704335839346),(611,15705358563),(640,1711436585126035516),(648,1581229),(663,1117028512710443123),(664,136905641074802),(670,12550774955),(678,15436898419),(693,30790016974870),(698,12282290311),(700,5906153527),(701,413),(710,432),(712,420),(715,707149813825380413),(717,8338874180054748971122),(719,416),(720,424),(728,1121520564580032626),(740,517972787932479526),(742,68727060914256),(743,1139547610090455154),(758,517972787932512298),(763,6936818044912748806259),(769,563013732679901244),(792,1745010702),(797,6899902032168378056819),(805,1974417),(806,950359589014364275),(823,1121520016837492759),(832,102816485294234),(834,3547447),(847,106115422830749),(849,623996742056138868812214173756),(851,129207784521915),(865,188022394601527),(874,113810863341703),(885,3416427),(886,3481963),(892,114852565094406983399596124),(898,3449203),(902,1053922586415644778),(926,113262583742542),(974,9731956871),(976,1008886590141939808),(998,106115490029721),(1000,131953946189936),(1004,11409670183),(1044,13892706439),(1070,129205167079578),(1076,196819561537571),(1080,9150621011627119288416),(1081,106115221594269),(1089,3481959),(1114,136355549880529),(1116,563012083009781840),(1120,1139513522008596634),(1127,1134987379708313724),(1130,139100771729565),(1133,1581201),(1136,139102114128026),(1148,3416445),(1149,9150593972441799458873),(1150,66498447057536491931697290),(1154,12886179984),(1160,16510623951),(1176,9076640358562769608851),(1207,80273879416966),(1208,108203325485551235583762511),(1215,1035941176878358592),(1217,563012083009724495),(1221,3449191),(1224,1080994218401956011),(1227,15033958552),(1229,8634112159971199967296),(1264,1657391190910009447),(1276,3514711),(1302,15772115115),(1312,170428060852274),(1314,1139516821147566234),(1326,102816753819818),(1327,15101296856),(1329,544997684231733304),(1349,9187473962985214648456),(1353,9113745542284175786150),(1366,139100771664029),(1384,1117024664621293736),(1399,114363102445710),(1406,15033958556),(1410,129758144512187),(1411,123159128309838),(1415,124806650757288),(1437,13208413754460270772262),(1439,1022419932166848682),(1447,1974465),(1454,170428060852262),(1458,126454038577217),(1476,126458938384589),(1481,123709823795354),(1494,9335174029561348661427),(1533,10470162529),(1539,12886147169),(1543,9298240005718076661856),(1546,12886179992),(1558,10470228112),(1569,1581225),(1570,842273747645841542),(1575,138551351279740),(1593,129205234262170),(1596,11409866894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x443fc83030215 0x15ec387823700d2 0x205bc0070072 0x3fa00bc011002e) (w 0x13841f7817d02be 0x84c2cc85bb0b92 0x266c05d897f0122 0x201c40887ff1012)) (q (w 0x1bac4c582370f2e 0x1c140fd80670b3e 0x2d43a240678b22 0x62048c24b0242) (w 0x474040805d041e 0xc2c0e440198242 0x19c048801916ca 0x2dc01c801701a2))) (q (q (w 0x1e008800f000e 0xc400380110029 0x1a40004007800e 0x1d3200ac01100b2) (w 0x5e6278121016a 0x8dc2e78bad0081 0x131a00cc007001e 0x3c068801900b6)) (q (w 0x12a42e64019800e 0x2bbc0fe831a8073 0xdf400784c7055e 0xc841f5897f0022) (w 0x1c01c85790d86 0x2044404880b01a2 0x6410289f91002 0x106a01cc011001e)))) (q (q (q (w 0x14c4241844107e6 0x1ddc06880070026 0x542bd8719004a 0x64408800f1012) (w 0x200460380391016 0x1ffa003c01106fa 0x202440580071306 0x3c00c88011022)) (q (w 0x7cc52040078022 0x20dc41e81ab04b2 0x1a14092879f105e 0x17bc00380d50b1a) (w 0x54007801901a2 0x204419c80a0800f 0x15aa012c06b1012 0x88c0f98a5f0cde))) (q (q (w 0x140430181ab08d2 0x24416085430246 0x1ac01d8025002e 0xf2447c80d10bde) (w 0x5411b801102f2 0x1e0078019000e 0x2e4000400f811e 0x3c003801102f2)) (q (w 0x1e06989048003 0x3052007c03701a1 0x46016804d0106 0x6000800f00bd) (w 0x3e061857504a5 0x209200ac0a50f41 0x1504413882b13c2 0x28b429f8365160a))))) (q (q (q (q (w 0x19412e40178002 0x153429f8355020e 0xfea00cc001145a 0x18ec22a810104ea) (w 0x14fc0768019000a 0x5c5828541145a 0x1e0a002c0010a9a 0x1bd400288330232)) (q (w 0x15340768aad0af6 0x9d2002c001145a 0x29141fd809f08aa 0x31400040178002) (w 0x28b45568afd0033 0x310c58740258002 0x3b451685110126 0x2cec403402d8002))) (q (q (w 0x203c00e8c7902b6 0x3b425d802d1016 0x28b42d08883004a 0x5aa002c001000a) (w 0x1ffc39d806512fe 0x2f436a80df00e2 0x200440384f70152 0x1401e87d1101e)) (q (w 0x2bf2002c001145a 0x1534076801d955a 0x400282fd145a 0xbf4516801c804b) (w 0xae40798afc803b 0xb600082fd145a 0x76000801d0009 0x7407683e700c1)))) (q (q (q (w 0x40128005005a 0x1a9c4148142800b 0x5a41b2802f010e 0x15340228001145a) (w 0x7600083650d4e 0x14fc556801715f9 0x4516854d01da 0x1401b8005007e)) (q (w 0x5e2978060800b 0x2012c2af0fb1 0x80c000402d8d3e 0xde16a8000805f) (w 0x201cca2d0001 0x3dc000403b872e 0x16607a80008083 0x202ec0f30001))) (q (q (w 0xb64000406181de 0x1a6075800080cf 0x2041c2b30001 0xad40004087856e) (w 0x2461728000811f 0x204fc2b90001 0x14f400040a18416 0x2a60678000814b)) (q (w 0x205ac2d70001 0xb8400040b78552 0x2ee49880008173 0x2039c0730001) (w 0x1c400040bd8b62 0x30e17b800080e3 0x2062caad0001 0x2cfc00040cd94ba)))))) (q (q (q (q (q (w 0x3460958000819f 0x2069c5f70001 0x217400040df98e6 0x3a6167800081c3) (w 0x2075c7d10001 0x1f400040ef91aa 0x3ce31d800080fb 0x207ac59b0001)) (q (w 0xd1400040f784aa 0x3ee1a3800081f3 0x2013c0270001 0x3b400040938126) (w 0x3fe1e0800081db 0x2031c0630001 0x13c00040f181e2 0x4063408000809f))) (q (q (w 0x2025c04b0001 0x79c00040218042 0x41e09680008207 0x2085cc450001) (w 0x66c00040c98192 0x64608000821b 0x4bc1aa80c90475 0x35457e83830bda)) (q (w 0x2c002818f00d6 0x36606c80e48193 0x362072c0c515f9 0x36608080c38186) (w 0x8ec02e84bd009d 0x1ac06a8afd0706 0x1bb400580c901ca 0x142bd85a10e32)))) (q (q (q (w 0x26442628632809f 0x3bc24488e10156 0x6ca048c05d0122 0x17403380d1004e) (w 0xec1fb80f48157 0x310c133403b8206 0x34605280270193 0x640bc80910189)) (q (w 0x31646d8bfa8123 0x21a409940ab8156 0xe0c035823b09ee 0x24402f80ab04f6) (w 0x142d08883009e 0x10d41b881928157 0x298c45c85290b7a 0x303c0fb88010242))) (q (q (w 0x20bc47d883d10e2 0x44c41b883b1066 0x168438786ed0156 0x2441c780d50af6) (w 0x2460c78005009e 0x23ec1be802516b9 0x163434280ab0226 0x96048800500be)) (q (w 0x44c068805d0189 0x8a048c04f000a 0x174193808d017e 0x2440bc8383160e) (w 0x94002805f0152 0x1e0c3b6809c8047 0x464147806d0f16 0xb60898019005a))))) (q (q (q (q (w 0x7c401982610ad5 0x5e402e809f017e 0x94011802d04f6 0x99a011c00500be) (w 0x9605e80a50212 0x27c05c83d9034d 0x5e41be805d010e 0x8c05e80250016)) (q (w 0x2e00284c7009e 0x27a011c0a90161 0x18c085801500b2 0x1f200ac0030042) (w 0x112012c27f07ba 0x23c11d82bb00a2 0x2bf402e80eb01de 0x52016c03d04f6))) (q (q (w 0x25c40238b07031e 0xb40f880a1097a 0x17406a80eb04f6 0xe0c2d0888315fa) (w 0x16002800b007a 0x3a405d800f0205 0x142f280250502 0x2c01e899715fa)) (q (w 0x145a78084800b 0x2e15d8082800b 0x27c0a088290185 0x52a007c0730202) (w 0x1200ac06100d2 0xcb457740258086 0x2e4a015c0ad0056 0xaa016c47907e6)))) (q (q (q (w 0x131c01d8b891052 0xb4001801d001e 0xdc3e64003800a 0x64008400f8366) (w 0xe01280028023 0x2e2402e81f51859 0xc00280751222 0x26403c80488007)) (q (w 0x192c003804c803b 0x27c62181a6800f 0x3e405a802701a2 0x41421480dc804b) (w 0x15452f402780a6 0x9c39e822f0392 0x9e0bc805f017e 0x5c0018005004a))) (q (q (w 0x236c0078c2c804b 0x16402e8103001f 0x30406580ae8057 0x18c423d828d00ca) (w 0x8144fc80bf0036 0x2d3c071800300be 0x30b4015809300b2 0x174002801711b6)) (q (w 0x140018027004a 0x745458c2c8007 0x11e4076834b07b6 0x297c0f5806f051a) (w 0x5e07d839f0092 0x31c14680771859 0x3ec00b8443088e 0xfc00280030a9a))))))) (q (q (q (q (q (w 0x3ec04040038006 0xe001803d000a 0x512002c0370191 0x6408980ff0232) (w 0x3bc028823a802f 0x35400b8afd04f6 0x384004808f0576 0x294002808e8013)) (q (w 0x5e07d8246800b 0xfd404b801311f9 0x4e001847f020e 0x1a8c00981170819) (w 0xe3c04784810576 0x24002801101c2 0x22d427740098152 0x77c197882915de))) (q (q (w 0xc1d780090206 0x8c001805b01c2 0x165c37c400981c2 0x411d806b00a2) (w 0x265c57e827b014e 0x1401a80e101aa 0x16c2bd87190012 0x2a4a000c09f0006)) (q (w 0x20a4045814f15a2 0x40c10a81df065e 0x40c07e80390006 0x1601c83af0006) (w 0x2600080b70731 0x132009c0a30119 0x5c084401b81ae 0x294002802f04ce)))) (q (q (q (w 0x4c01c8022800b 0x40548039000a 0x16001805b0012 0x40407985110019) (w 0x69a004c0051886 0x222009c0f70202 0x2bf460a80db088a 0x193404a809b021a)) (q (w 0x404079822d161e 0x5e00980df01da 0x12c03d80b905bd 0x36407982bb001a) (w 0x4c00b80870202 0x1600480050002 0xf6404a809b0035 0x53c0c38189042a))) (q (q (w 0x16c0008009000a 0x1c04240018006 0x60008005969e 0x1e00c801115f9) (w 0x402e802b02f1 0x164020801e8013 0x3600180e706ca 0x462888037161d)) (q (w 0x142009c07f12dd 0x233c38681410016 0x164020830d000e 0x1e00180e700ba) (w 0x2e00a806701a5 0x24010800d000d 0x4418240078002 0x310c28880ed019e))))) (q (q (q (w 0x10409e400d8032 0x18c4032807100b2 0x17448280f1017e 0x40718003001a) (w 0x21ca006c05f0012 0x2e00581b3019a 0x16402088db0025 0x1c004800b001e)) (q (w 0x10411840078002 0x38c05f863100b2 0xdf40c580b28017 0x31e4014879d1526) (w 0x1c00581df05f2 0x4001800d075e 0x16c002805f0012 0xc400180570006))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4070,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1265,(R u34 Z2125 34),Z3105⟩,⟨Z380,Z1430,(R u109 Z2361 109),Z3575⟩,⟨(R Z720 u80 80),(R (R Z1628 u24 24) u31 31),Z2665,Z3832⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1938 98),(R u88 Z2898 88),Z3954⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4105,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1299 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3203⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2435,Z3637⟩,⟨(R u16 (R u15 Z785 15) 16),Z1746,Z2710,Z3880⟩,⟨Z1065,(R Z2008 u119 119),Z2948,Z4000⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4144,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1367 u31 31) u59 59),Z2265,(R u63 Z3268 63)⟩,⟨Z541,Z1504,Z2512,Z3718⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),Z2753,Z3911⟩,⟨(R u82 Z1120 82),Z2039,Z2989,(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4164,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1401,(R (R u109 Z2325 109) u125 125),Z3337⟩,⟨(R Z617 u80 80),Z1534,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R Z938 u23 23),Z1881,Z2789,Z3933⟩,⟨(R u88 Z1223 88),Z2059,(R u127 Z3045 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,(R u98 Z2145 98),(R Z3119 u128 128)⟩,⟨(R Z401 u80 80),Z1437,(R u109 Z2365 109),Z3585⟩,⟨(R u16 (R u15 Z725 15) 16),(R u34 (R u1 Z1666 1) 34),Z2679,Z3848⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u98 Z1949 98),Z2912,Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1322 82),Z2223,Z3223⟩,⟨Z491,Z1478,(R u16 Z2453 16),Z3665⟩,⟨(R u16 Z789 16),(R u43 Z1764 43),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨Z1074,Z2013,(R Z2959 u125 125),Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4149,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1381,Z2269,(R u63 Z3272 63)⟩,⟨(R (R Z563 u79 79) u107 107),Z1513,(R Z2538 u97 97),Z3724⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2761,Z3915⟩,⟨(R u88 Z1161 88),Z2043,Z2994,(R Z4026 u23 23)⟩⟩,⟨⟨(R u15 Z315 15),Z1412,Z2329,Z3462⟩,⟨(R u15 Z632 15),Z1539,Z2640,Z3800⟩,⟨Z951,Z1894,Z2799,Z3938⟩,⟨(R u88 Z1227 88),Z2063,(R u127 Z3057 127),Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,Z4078,Z88,Z88⟩,Z1282,(R u98 Z2154 98),Z3177⟩,⟨(R u65 Z434 65),Z1441,Z2370,Z3604⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2690,Z3860⟩,⟨Z1032,(R (R Z1979 u47 47) u55 55),Z2932,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,(R u82 Z1329 82),(R u43 Z2229 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z512,(R Z1494 u95 95),(R Z2483 u80 80),Z3686⟩,⟨(R u16 Z795 16),(R (R Z1794 u97 97) u107 107),Z2736,Z3896⟩,⟨(R u18 Z1094 18),Z2019,(R Z2964 u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1390 u95 95),(R u109 Z2304 109),Z3318⟩,⟨(R u16 Z584 16),Z1520,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2773,Z3921⟩,⟨(R u88 Z1212 88),Z2047,Z3001,(R Z4030 u23 23)⟩⟩,⟨⟨Z330,Z1421,Z2344,Z3489⟩,⟨(R u109 Z653 109),Z1545,(R Z2645 u119 119),Z3811⟩,⟨Z961,(R u34 Z1906 34),Z2859,(R Z3943 u23 23)⟩,⟨Z1235,(R Z2089 u45 45),Z3085,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨(R u65 Z443 65),Z1447,Z2381,Z3620⟩,⟨(R u16 (R u15 Z781 15) 16),(R u98 Z1739 98),Z2697,Z3873⟩,⟨Z1057,Z1985,(R (R Z2938 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨Z184,Z4138,Z184,Z184⟩,Z1344,Z2235,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1499 u95 95) u125 125),(R (R Z2487 u80 80) u128 128),Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R Z2749 u119 119),Z3902⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2028,Z2969,Z4015⟩⟩,⟨⟨⟨Z275,Z4158,Z275,Z275⟩,Z1395,(R u109 Z2315 109),Z3327⟩,⟨(R Z613 u80 80),Z1529,(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),Z1868,Z2782,Z3925⟩,⟨(R u88 Z1216 88),Z2054,Z3012,Z4034⟩⟩,⟨⟨Z342,Z1426,(R u109 Z2356 109),Z3500⟩,⟨Z671,Z1551,Z2653,Z3828⟩,⟨Z967,(R u34 Z1922 34),(R (R Z2883 u24 24) u55 55),Z3947⟩,⟨Z1247,(R (R Z2114 u97 97) u107 107),(R Z3092 u59 59),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4071,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1267,(R u34 Z2128 34),Z3111⟩,⟨(R u88 Z382 88),Z1432,(R u109 Z2362 109),Z3578⟩,⟨(R Z721 u80 80),(R u88 Z1643 88),Z2670,Z3835⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),(R u88 Z2901 88),Z3955⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1303 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3220⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),Z2446,Z3639⟩,⟨(R u16 (R u15 Z786 15) 16),(R u43 Z1751 43),Z2719,Z3881⟩,⟨Z1069,(R Z2009 u119 119),Z2952,Z4002⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1369,Z2266,(R u63 Z3269 63)⟩,⟨Z546,Z1507,Z2513,Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),Z2755,Z3912⟩,⟨(R u82 Z1121 82),Z2040,Z2990,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4167,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1403,(R (R u109 Z2326 109) u125 125),Z3339⟩,⟨Z618,Z1535,(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨(R Z940 u23 23),(R u109 Z1886 109),Z2793,Z3934⟩,⟨(R u88 Z1224 88),Z2060,(R u127 Z3049 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4075,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1274,(R u98 Z2148 98),(R Z3120 u128 128)⟩,⟨Z406,Z1438,Z2367,Z3591⟩,⟨(R u16 (R u15 Z726 15) 16),(R u34 (R u1 Z1668 1) 34),Z2680,Z3849⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u98 Z1950 98),Z2920,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1323 82),(R u43 Z2224 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z497,Z1479,(R Z2456 u47 47),Z3670⟩,⟨(R u16 Z790 16),Z1778,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z1076,Z2014,(R Z2960 u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4150,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1383,(R Z2270 u107 107),(R u63 Z3273 63)⟩,⟨(R (R Z564 u79 79) u107 107),Z1515,(R Z2539 u97 97),Z3745⟩,⟨(R u82 Z903 82),(R u98 Z1838 98),Z2762,Z3916⟩,⟨(R (R Z1181 u95 95) u119 119),Z2044,Z2995,(R Z4027 u23 23)⟩⟩,⟨⟨(R u15 Z318 15),Z1413,Z2341,Z3465⟩,⟨Z650,Z1540,(R Z2641 u119 119),Z3803⟩,⟨Z952,(R u109 Z1898 109),Z2802,Z3939⟩,⟨(R u88 Z1228 88),Z2064,(R u127 Z3062 127),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1283,(R u98 Z2157 98),Z3194⟩,⟨(R u65 Z437 65),Z1442,Z2371,Z3613⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z1735 98),Z2691,Z3861⟩,⟨Z1043,(R (R Z1982 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,(R u82 Z1331 82),(R u43 Z2230 43),(R Z3229 u128 128)⟩,⟨(R u43 Z516 43),(R (R Z1495 u95 95) u125 125),(R (R Z2484 u80 80) u128 128),Z3690⟩,⟨(R u16 Z796 16),(R (R Z1796 u97 97) u107 107),Z2745,Z3899⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2020,Z2965,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1392 u95 95),(R u109 Z2307 109),Z3319⟩,⟨Z594,Z1521,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u82 Z910 82),Z1850,Z2776,(R Z3922 u23 23)⟩,⟨(R u88 Z1213 88),Z2051,Z3003,(R Z4031 u23 23)⟩⟩,⟨⟨Z332,Z1423,Z2345,Z3495⟩,⟨(R u109 Z654 109),Z1546,(R Z2646 u119 119),Z3823⟩,⟨Z962,(R u34 Z1910 34),Z2871,Z3944⟩,⟨Z1236,(R u109 Z2096 109),Z3086,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1290 18),Z2166,(R Z3199 u61 61)⟩,⟨(R u65 Z446 65),Z1452,(R u127 (R u109 Z2411 109) 127),Z3632⟩,⟨(R u16 (R u15 Z782 15) 16),(R u98 Z1740 98),Z2699,Z3874⟩,⟨Z1058,Z1999,Z2941,Z3991⟩⟩,⟨⟨⟨Z185,Z4139,Z185,Z185⟩,Z1355,Z2240,(R u63 Z3265 63)⟩,⟨(R u43 Z528 43),Z1500,Z2488,Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3903⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2031,Z2972,Z4016⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,Z1398,(R u109 Z2317 109),Z3328⟩,⟨(R Z614 u80 80),Z1530,(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z917,(R Z1874 u45 45),Z2783,Z3926⟩,⟨(R u88 Z1217 88),Z2055,Z3015,Z4035⟩⟩,⟨⟨Z345,Z1427,(R u109 Z2357 109),Z3503⟩,⟨Z716,Z1552,Z2654,Z3829⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R Z2884 u24 24) u55 55),Z3949⟩,⟨Z1248,Z2117,(R Z3093 u59 59),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1268,(R u34 Z2131 34),Z3117⟩,⟨(R u88 Z385 88),Z1433,(R u109 Z2363 109),Z3579⟩,⟨Z722,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2673,Z3837⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R u88 Z2904 88),Z3956⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4108,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1316 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3221⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),(R u16 Z2448 16),Z3641⟩,⟨(R u16 (R u15 Z787 15) 16),(R u43 Z1754 43),(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨Z1070,(R Z2010 u119 119),Z2953,Z4004⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1370,Z2267,(R u63 Z3270 63)⟩,⟨(R (R Z560 u79 79) u107 107),Z1509,Z2525,Z3721⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2756,Z3913⟩,⟨(R u88 Z1156 88),Z2041,Z2991,(R Z4022 u23 23)⟩⟩,⟨⟨Z300,Z1404,(R (R u109 Z2327 109) u125 125),Z3341⟩,⟨(R u15 Z621 15),Z1536,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨Z948,(R u109 Z1892 109),Z2794,Z3936⟩,⟨(R u88 Z1225 88),Z2061,(R u127 Z3051 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1277,(R u98 Z2151 98),(R Z3122 u128 128)⟩,⟨(R u1 Z421 1),Z1439,Z2368,Z3594⟩,⟨(R u16 (R u15 Z729 15) 16),(R u34 (R u1 Z1669 1) 34),Z2681,Z3854⟩,⟨(R u82 Z1011 82),Z1955,Z2921,Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1325 82),(R u43 Z2226 43),(R (R Z3225 u125 125) u128 128)⟩,⟨Z498,Z1481,Z2472,Z3680⟩,⟨(R u16 Z792 16),Z1779,Z2732,Z3886⟩,⟨(R u18 Z1081 18),Z2016,(R Z2961 u125 125),Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1388 u95 95),(R Z2271 u107 107),(R u63 Z3274 63)⟩,⟨Z565,Z1516,Z2541,Z3749⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),Z2767,Z3917⟩,⟨(R u88 Z1210 88),Z2045,Z2997,(R Z4028 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),Z1414,Z2342,Z3467⟩,⟨(R u109 Z651 109),Z1541,(R Z2642 u119 119),Z3806⟩,⟨Z953,(R Z1901 u97 97),Z2804,Z3941⟩,⟨(R u88 Z1231 88),(R u43 Z2067 43),(R Z3068 u107 107),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1285,(R u98 Z2158 98),Z3195⟩,⟨(R u65 Z440 65),Z1444,Z2374,Z3614⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z1736 98),Z2693,Z3866⟩,⟨Z1051,(R (R Z1983 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,(R u82 Z1332 82),(R u43 Z2231 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1496 u95 95) u125 125),(R (R Z2485 u80 80) u128 128),Z3691⟩,⟨(R u16 Z797 16),Z1799,(R (R Z2747 u119 119) u125 125),(R Z3900 u23 23)⟩,⟨(R u82 Z1107 82),Z2021,Z2966,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1393 u95 95),(R u109 Z2311 109),Z3321⟩,⟨Z607,Z1527,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z912 82),Z1852,Z2779,Z3923⟩,⟨(R u88 Z1214 88),Z2052,Z3004,(R Z4032 u23 23)⟩⟩,⟨⟨Z333,Z1424,(R Z2351 u45 45),Z3496⟩,⟨(R u109 Z663 109),Z1547,Z2647,Z3826⟩,⟨Z963,(R u34 Z1911 34),(R Z2880 u55 55),Z3945⟩,⟨Z1239,(R u109 Z2097 109),Z3087,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4095,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1293 18),(R u43 Z2172 43),(R Z3200 u61 61)⟩,⟨(R u65 Z447 65),Z1453,(R u127 Z2416 127),Z3633⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z1742 98),Z2700,Z3875⟩,⟨Z1063,(R Z2005 u119 119),Z2942,Z3994⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4140,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2261,(R u63 Z3266 63)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1502,Z2499,Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),(R Z2751 u125 125),Z3906⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2033,Z2977,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z288,Z4162,Z288,Z288⟩,Z1399,(R u109 Z2320 109),Z3333⟩,⟨Z615,Z1532,(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨Z926,(R Z1877 u45 45),Z2787,Z3928⟩,⟨(R u88 Z1218 88),Z2056,Z3016,Z4036⟩⟩,⟨⟨(R Z347 u79 79),Z1428,(R u109 Z2358 109),Z3505⟩,⟨(R Z718 u80 80),Z1606,Z2655,Z3830⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R Z2885 u24 24),Z3952⟩,⟨Z1262,(R u34 Z2119 34),(R Z3094 u59 59),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1271,(R u34 Z2134 34),(R Z3118 u128 128)⟩,⟨(R u88 Z395 88),Z1436,(R u109 Z2364 109),Z3582⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1663 1) 34),Z2678,Z3843⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4110,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1319 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3222⟩,⟨Z486,(R (R Z1473 u31 31) u61 61),(R u16 Z2450 16),Z3661⟩,⟨(R u16 Z788 16),(R u43 Z1763 43),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨Z1072,Z2011,Z2954,Z4005⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4148,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1371,Z2268,(R u63 Z3271 63)⟩,⟨(R (R Z561 u79 79) u107 107),Z1510,(R Z2537 u97 97),Z3722⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),Z2757,Z3914⟩,⟨(R u88 Z1158 88),Z2042,Z2992,(R Z4025 u23 23)⟩⟩,⟨⟨(R u15 Z309 15),Z1407,(R (R u109 Z2328 109) u125 125),Z3385⟩,⟨(R u15 Z630 15),Z1538,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z950,(R u109 Z1893 109),Z2795,Z3937⟩,⟨(R u88 Z1226 88),Z2062,(R u127 Z3055 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4077,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1280,(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨(R u1 Z426 1),Z1440,Z2369,Z3596⟩,⟨(R u15 Z735 15),(R u34 Z1723 34),Z2682,Z3858⟩,⟨Z1023,Z1958,Z2922,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1328 82),(R u43 Z2228 43),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1490,(R Z2482 u128 128),Z3684⟩,⟨(R u16 Z793 16),Z1791,Z2733,Z3895⟩,⟨(R u18 Z1083 18),Z2017,(R Z2963 u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1389 u95 95),(R u109 Z2303 109),Z3317⟩,⟨(R u16 Z571 16),Z1519,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2768,Z3918⟩,⟨(R u88 Z1211 88),Z2046,Z2998,(R Z4029 u23 23)⟩⟩,⟨⟨Z329,Z1420,Z2343,Z3488⟩,⟨Z652,Z1542,(R Z2643 u119 119),Z3810⟩,⟨Z960,Z1905,Z2805,Z3942⟩,⟨(R u88 Z1234 88),(R u43 Z2080 43),Z3071,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4088,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1286,(R u98 Z2160 98),Z3197⟩,⟨(R u65 Z441 65),Z1446,Z2375,Z3619⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z1737 98),Z2696,Z3868⟩,⟨Z1053,(R (R Z1984 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨Z176,Z4137,Z176,Z176⟩,Z1341,(R u43 Z2233 43),(R u127 Z3258 127)⟩,⟨(R u43 Z522 43),(R (R Z1497 u95 95) u125 125),(R (R Z2486 u80 80) u128 128),Z3696⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3901⟩,⟨(R u82 Z1109 82),Z2025,Z2968,Z4014⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,Z1394,(R u109 Z2313 109),Z3325⟩,⟨(R Z612 u80 80),Z1528,(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨(R u82 Z914 82),Z1855,Z2781,Z3924⟩,⟨(R u88 Z1215 88),Z2053,Z3007,(R Z4033 u23 23)⟩⟩,⟨⟨Z336,Z1425,(R Z2354 u45 45),Z3498⟩,⟨(R u109 Z664 109),Z1548,Z2652,Z3827⟩,⟨Z964,(R u34 Z1916 34),(R (R Z2881 u24 24) u55 55),Z3946⟩,⟨Z1242,(R u109 Z2109 109),Z3091,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1297 18),(R u43 Z2179 43),(R Z3201 u61 61)⟩,⟨(R u65 Z449 65),Z1455,(R u127 (R u109 Z2422 109) 127),Z3635⟩,⟨(R u16 (R u15 Z784 15) 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2706,Z3876⟩,⟨Z1064,(R Z2007 u119 119),Z2947,Z3999⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1366 u31 31) u59 59),Z2262,(R u63 Z3267 63)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1503,Z2511,Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3909⟩,⟨(R u82 Z1119 82),Z2037,Z2978,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z293,Z4163,Z293,Z293⟩,Z1400,(R (R u109 Z2323 109) u125 125),Z3335⟩,⟨(R Z616 u80 80),Z1533,Z2594,Z3787⟩,⟨Z937,(R u109 Z1880 109),Z2788,Z3931⟩,⟨(R u88 Z1222 88),Z2057,Z3017,Z4038⟩⟩,⟨⟨(R Z348 u79 79),Z1429,(R u109 Z2359 109),Z3572⟩,⟨(R Z719 u80 80),(R u16 Z1618 16),Z2664,Z3831⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z2897,Z3953⟩,⟨Z1264,(R u34 Z2122 34),(R Z3096 u59 59),Z4067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
