import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (lf 90119) (lf 106114751783081) (lf 16443482325) (lf 3293443)) (node (lf 44533509398543) (lf 101717107859607) (lf 139103322218701) (lf 102264245534736)) (node (lf 990879889489035404) (lf 35737953509409) (lf 1080992019110232232) (lf 136352327729216)) (node (lf 1400875) (lf 14832738507) (lf 134706483585203) (lf 1400875))) (node (node (lf 13355786375) (lf 32439284441139) (lf 972895731106496662) (lf 3244331)) (node (lf 10403111059) (lf 11511308765289750364200) (lf 53332488618016) (lf 1835104)) (node (lf 35736342732817) (lf 14228750536) (lf 1941613) (lf 131956831289446)) (node (lf 129205167022219) (lf 7583965261) (lf 13724918087124272185396) (lf 129205167022219))) (node (node (lf 2885902347) (lf 133603213615283) (lf 123709622509769) (lf 3293509)) (node (lf 47832446984199) (lf 33539064487963) (lf 16242229475) (lf 136349911810076)) (node (lf 56628540153895) (lf 5436416071) (lf 1135039063399416012) (lf 56628540153895)) (node (lf 1433647) (lf 1080987069898653896) (lf 66528305946681) (lf 1433647))) (node (node (lf 1140973575) (lf 12416622771) (lf 1810525) (lf 3178861)) (node (lf 3959644171) (lf 35738222026781) (lf 66528037642343) (lf 138550679928886)) (node (lf 1035923583082487942) (lf 1663051) (lf 62129386946608) (lf 1035923583082487942)) (node (lf 35737416622125) (lf 133055269994707) (lf 68727329366077) (lf 35737416622125)))) (node (node (node (lf 1204363) (lf 106114751766673) (lf 48934106587207) (lf 3277079)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 139103053652125) (lf 126453501706256)) (node (lf 1812127759) (lf 35737886392352) (lf 59930565173323) (lf 128657222615126)) (node (lf 32438747488267) (lf 15906611405) (lf 134156727763122) (lf 32438747488267))) (node (node (lf 11208417415) (lf 63225475784723) (lf 118211594469526) (lf 3162419)) (node (lf 14161240211) (lf 106115288719529) (lf 123709823844560) (lf 1982578)) (node (lf 123708011454621) (lf 56630687899719) (lf 68726792478765) (lf 131957099724906)) (node (lf 4094009387) (lf 6510223377) (lf 136905641320661) (lf 4094009387))) (node (node (lf 11476770955) (lf 133603213598867) (lf 136904298930377) (lf 3277139)) (node (lf 100065692762246) (lf 32989308665882) (lf 57731273482279) (lf 128654538260526)) (node (lf 56628540137479) (lf 7047094345) (lf 1974447) (lf 56628540137479)) (node (lf 25841409253391) (lf 1728595) (lf 66528238829624) (lf 25841409253391))) (node (node (lf 3154239499) (lf 1098979476296319124) (lf 6510321693) (lf 3285391)) (node (lf 102814874558603) (lf 68723570860061) (lf 66527500754985) (lf 126456320278586)) (node (lf 3825606697) (lf 614411) (lf 16175145169) (lf 3825606697)) (node (lf 62125695688745) (lf 5973385299) (lf 68726725247036) (lf 62125695688745)))) (node (node (node (lf 2617368583) (lf 132504104607913) (lf 48384350765126) (lf 3260709)) (node (lf 1812127763) (lf 35737953558581) (lf 1135030266232406172) (lf 136349106503696)) (node (lf 1745010702) (lf 12953518240) (lf 59380809351210) (lf 138552827412566)) (node (lf 10994520702001000833034) (lf 5436399631) (lf 68727597867123) (lf 10994520702001000833034))) (node (node (lf 92918464454791) (lf 63225878437907) (lf 53332287348809) (lf 3211577)) (node (lf 116560313360530) (lf 136902151184553) (lf 1013430876934635680) (lf 102265050841116)) (node (lf 160532187676712) (lf 56630687883271) (lf 13429788191944845393964) (lf 133057014022256)) (node (lf 7315365933) (lf 62128917192721) (lf 139104933028053) (lf 7315365933))) (node (node (lf 13624369291) (lf 1482805) (lf 6241804363) (lf 3318163)) (node (lf 1269787) (lf 102816283967642) (lf 56631426072614) (lf 102266795671606)) (node (lf 100617059377319) (lf 15638012103) (lf 131957100691630) (lf 100617059377319)) (node (lf 25841342136334) (lf 63227623530515) (lf 136905641107641) (lf 25841342136334))) (node (node (lf 122887) (lf 31339772698647) (lf 68725987057749) (lf 3342709)) (node (lf 51131384569883) (lf 68723839311901) (lf 13282196226605859799080) (lf 136351925076026)) (node (lf 12416524455) (lf 1679437) (lf 1990771) (lf 12416524455)) (node (lf 35737416605713) (lf 7852466261) (lf 16980541660) (lf 35737416605713)))) (node (node (node (lf 4765048839) (lf 8855234388183685070992) (lf 119311441748167) (lf 3211559)) (node (lf 5570256915) (lf 66524279136297) (lf 53332555800609) (lf 1490998)) (node (lf 6509830173) (lf 178126521466952) (lf 15906726059) (lf 133055940280416)) (node (lf 102815948431499) (lf 5369282574) (lf 68727329415221) (lf 102815948431499))) (node (node (lf 1138699) (lf 102816619602099) (lf 66526963769417) (lf 3350935)) (node (lf 47832446984211) (lf 1116998273120780456) (lf 194621209362531) (lf 126454307012636)) (node (lf 12081004712) (lf 127008023044231) (lf 139104127639725) (lf 138554706460786)) (node (lf 11879686285) (lf 132506252353737) (lf 1135041812513849524) (lf 11879686285))) (node (node (lf 112710479126669) (lf 4094107701) (lf 6174687306) (lf 3342691)) (node (lf 237595) (lf 102816283967642) (lf 15504007335) (lf 126456051843126)) (node (lf 100617059360903) (lf 15638143177) (lf 62129454063665) (lf 100617059360903)) (node (lf 11745452199) (lf 7718199315) (lf 136905573990584) (lf 11745452199))) (node (node (lf 79174434898054) (lf 30790016876566) (lf 68725987057693) (lf 1179664)) (node (lf 720662262378037388) (lf 1581121) (lf 136905372803273) (lf 126456722931776)) (node (lf 12416524425) (lf 6241787981) (lf 63779392602162) (lf 12416524425)) (node (lf 62126769446929) (lf 16443416787) (lf 3187075) (lf 62126769446929))))) (node (node (node (node (lf 141838208024582) (lf 132503030849705) (lf 14832803989) (lf 3326211)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 123709890863261) (lf 105562780467216)) (node (lf 2214813719) (lf 35738154893360) (lf 1117020816129196200) (lf 138551351017536)) (node (lf 32438747504683) (lf 14832771277) (lf 133605898215603) (lf 32438747504683))) (node (node (lf 10134610055) (lf 63225610018867) (lf 118761685926038) (lf 3309867)) (node (lf 12013723795) (lf 11511308769138242388008) (lf 53332220182560) (lf 1884262)) (node (lf 53330676293661) (lf 1630279) (lf 68727060930667) (lf 133056342933606)) (node (lf 1053937981860438154) (lf 6510223433) (lf 13724936101522781667380) (lf 1053937981860438154))) (node (node (lf 5033385995) (lf 102816619585683) (lf 136904298930391) (lf 3342661)) (node (lf 10256777044238822162438) (lf 33539064422427) (lf 16242262243) (lf 138548935098396)) (node (lf 30239724199943) (lf 5973286983) (lf 1080994218401956012) (lf 30239724199943)) (node (lf 26941189349415) (lf 1008921229187940496) (lf 66527500640313) (lf 26941189349415))) (node (node (lf 3154255887) (lf 16443154611) (lf 6510321749) (lf 3244397)) (node (lf 221195) (lf 68723839311931) (lf 62129454243913) (lf 105565599039546)) (node (lf 1384489) (lf 630859) (lf 16175177961) (lf 1384489)) (node (lf 26941189365777) (lf 117661972979858) (lf 68727262249052) (lf 26941189365777)))) (node (node (node (lf 9799024774) (lf 132504104607917) (lf 48934106587159) (lf 3178789)) (node (lf 7674638256168252850312) (lf 101167352037526) (lf 1135030266232471756) (lf 128652524994576)) (node (lf 2147696662) (lf 106115288670369) (lf 59930564976683) (lf 131955757547606)) (node (lf 58827831894059) (lf 14832738445) (lf 1099011914909499570) (lf 58827831894059))) (node (node (lf 13355901063) (lf 32439284424723) (lf 1777753) (lf 3277107)) (node (lf 14161436819) (lf 136902151184567) (lf 123709823844512) (lf 2031736)) (node (lf 123708011454609) (lf 6912925767) (lf 68727060930637) (lf 133056611369066)) (node (lf 7315234859) (lf 7583965201) (lf 136905641320629) (lf 7315234859))) (node (node (lf 13624254603) (lf 837769598330101906) (lf 1008925627905638600) (lf 3342675)) (node (lf 117657878806662) (lf 32989308600346) (lf 57181517660230) (lf 131953073193006)) (node (lf 10846928735012546469894) (lf 7047159881) (lf 1925351) (lf 10846928735012546469894)) (node (lf 26391433527334) (lf 5839167571) (lf 66527433523256) (lf 26391433527334))) (node (node (lf 122891) (lf 1499191) (lf 8389369941) (lf 3178869)) (node (lf 85772310036618) (lf 35738221977629) (lf 66528037642313) (lf 128655343566906)) (node (lf 7046832169) (lf 7181262859) (lf 16174948529) (lf 7046832169)) (node (lf 35737416622097) (lf 6241820755) (lf 139104664527069) (lf 35737416622097)))) (node (node (node (lf 4764852231) (lf 132503030800529) (lf 48384350765078) (lf 3309861)) (node (lf 3422740499) (lf 66524279136309) (lf 1135028616360984732) (lf 138548129792016)) (node (lf 1318945) (lf 12953452704) (lf 59380809154602) (lf 126458870415456)) (node (lf 10994736874783114616842) (lf 5033746447) (lf 66528306159701) (lf 10994736874783114616842))) (node (node (lf 110510650499207) (lf 11289668611578937106450) (lf 66526963769431) (lf 3178813)) (node (lf 1237015) (lf 864792845495992488) (lf 1859683) (lf 105563585773596)) (node (lf 1417385) (lf 12027736550504451858438) (lf 13429788193594314162220) (lf 136355548954736)) (node (lf 11879686315) (lf 132506252353741) (lf 139104933028021) (lf 11879686315))) (node (node (lf 86321394720907) (lf 3825639475) (lf 6241804315) (lf 3162467)) (node (lf 1946378259) (lf 12550815914) (lf 128108608643271) (lf 105565330604086)) (node (lf 96218610196615) (lf 13490512009) (lf 1974385) (lf 96218610196615)) (node (lf 97318524510375) (lf 7718232147) (lf 136904835801273) (lf 97318524510375))) (node (node (lf 3154239495) (lf 30239992635415) (lf 53332555767837) (lf 3252619)) (node (lf 88521223397517) (lf 68723570745373) (lf 136905372803303) (lf 138550948364346)) (node (lf 15637749927) (lf 5436448843) (lf 63228563054643) (lf 15637749927)) (node (lf 62126769446957) (lf 7852499029) (lf 16980476124) (lf 62126769446957)))) (node (node (node (lf 9597689991) (lf 8855301943827497320592) (lf 119311441748119) (lf 3326247)) (node (lf 5570453523) (lf 66524816023605) (lf 53332287299617) (lf 1523770)) (node (lf 4362346513) (lf 1679561) (lf 130307900334251) (lf 136354475212896)) (node (lf 129205167038635) (lf 4966629390) (lf 68727597867093) (lf 129205167038635))) (node (node (lf 1812062219) (lf 100617462112403) (lf 12691900403601495457864) (lf 3178821)) (node (lf 3691175943) (lf 1116998273120764072) (lf 194621209395299) (lf 128653330300956)) (node (lf 1368103) (lf 126458200129735) (lf 139104396091597) (lf 138555109113976)) (node (lf 15906250925) (lf 123709085524113) (lf 1135043461982617780) (lf 15906250925))) (node (node (lf 112711552966797) (lf 7852204085) (lf 6174687258) (lf 3178857)) (node (lf 3959660571) (lf 102816283967642) (lf 15503777959) (lf 128655075131446)) (node (lf 127005875364007) (lf 14564270217) (lf 62129655578704) (lf 127005875364007)) (node (lf 11745452175) (lf 12470512451469814947858) (lf 136904768684216) (lf 11745452175))) (node (node (lf 95667176464522) (lf 30239925518358) (lf 105181121531399715324264476) (lf 85771570872336)) (node (lf 990879889489084564) (lf 35738222010417) (lf 136905372803241) (lf 128655746220096)) (node (lf 15637881001) (lf 7315529805) (lf 63228495937586) (lf 15637881001)) (node (lf 91882494582086001678942224) (lf 14832836821) (lf 3195139) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1138823) (lf 106114751783057) (lf 16443416725) (lf 3350935)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 139103322218653) (lf 117657408552976)) (node (lf 2214813711) (lf 35738154893344) (lf 1117024664621220008) (lf 123159664394326)) (node (lf 58827026571307) (lf 15906513101) (lf 134156727894226) (lf 58827026571307))) (node (node (lf 11208351879) (lf 32439150206995) (lf 972895731106496662) (lf 3211569)) (node (lf 14161207443) (lf 106115288719541) (lf 123709890961569) (lf 1917034)) (node (lf 106113677893777) (lf 5839069255) (lf 62129722712141) (lf 136354877866086)) (node (lf 1417261) (lf 7583965257) (lf 13724936103172250435636) (lf 1417261))) (node (node (lf 5033517067) (lf 133603213631667) (lf 136903762043081) (lf 3162439)) (node (lf 118209782145171) (lf 32439015923739) (lf 1892455) (lf 105564793733166)) (node (lf 56628540203047) (lf 7047028807) (lf 1974507) (lf 56628540203047)) (node (lf 26941189349391) (lf 1080978823225868432) (lf 66528238960728) (lf 26941189349391))) (node (node (lf 139279) (lf 12416622741) (lf 6510321741) (lf 3309933)) (node (lf 483355) (lf 68723570860085) (lf 62129454243881) (lf 117660227125306)) (node (lf 3288670247) (lf 7181279307) (lf 16175177937) (lf 3288670247)) (node (lf 62125695688749) (lf 133055135768722) (lf 68727262249020) (lf 62125695688749)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 48934106488855) (lf 3195173)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 1008927826794610844) (lf 131951059927056)) (node (lf 2147696654) (lf 106115221553312) (lf 58830516477995) (lf 133055269191766)) (node (lf 58827026554891) (lf 15906480269) (lf 133605831098546) (lf 58827026554891))) (node (node (lf 13356032135) (lf 63225878470707) (lf 53332287348821) (lf 3309875)) (node (lf 46732801122323) (lf 136901614297257) (lf 123709823778976) (lf 2064508)) (node (lf 105563922071696) (lf 5839052807) (lf 68727060930605) (lf 136355146301546)) (node (lf 4094042157) (lf 62128917192781) (lf 139104664576213) (lf 4094042157))) (node (node (lf 10403045515) (lf 1089971177462849682) (lf 1117012018962530504) (lf 3211609)) (node (lf 117659959222418) (lf 32438948806682) (lf 57181517660198) (lf 136351119769646)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 1925295) (lf 10847144907794660253702)) (node (lf 26391433527310) (lf 63227757764691) (lf 136905641238745) (lf 26391433527310))) (node (node (lf 3154239499) (lf 31339772796967) (lf 8389369933) (lf 3277173)) (node (lf 102264984453258) (lf 68723839311925) (lf 66528037642281) (lf 131953878499386)) (node (lf 7046897705) (lf 7181262859) (lf 132507057856689) (lf 7046897705)) (node (lf 62126769446959) (lf 7852433491) (lf 139104597410012) (lf 62126769446959)))) (node (node (node (lf 2617434119) (lf 132504104607889) (lf 48384350666774) (lf 3326245)) (node (lf 5570224147) (lf 35737953558569) (lf 1843297) (lf 1277980)) (node (lf 2214830097) (lf 106115221553312) (lf 58830449360938) (lf 128657893703776)) (node (lf 10994736881380184383498) (lf 5369315398) (lf 66528306159669) (lf 10994736881380184383498))) (node (node (lf 109960827576454) (lf 11289920813158069854226) (lf 66526426882121) (lf 3277117)) (node (lf 3691175955) (lf 1116998273120780468) (lf 63229100089443) (lf 117658213859356)) (node (lf 1482921) (lf 127008023060679) (lf 139104396091627) (lf 138554572243056)) (node (lf 11611234445) (lf 123709085556881) (lf 1135043461982863540) (lf 11611234445))) (node (node (lf 112710479093899) (lf 4094074931) (lf 6241738779) (lf 3260771)) (node (lf 1946378251) (lf 12550815898) (lf 15638257831) (lf 117659958689846)) (node (lf 100616656707719) (lf 14564335817) (lf 62129722695729) (lf 100616656707719)) (node (lf 11879702699) (lf 5839151123) (lf 136905574121688) (lf 11879702699))) (node (node (lf 385039) (lf 30790016974886) (lf 68725987057741) (lf 3187075)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 136904835915977) (lf 117660629778496)) (node (lf 12416589993) (lf 6241755211) (lf 63779392733266) (lf 12416589993)) (node (lf 35737416572945) (lf 14564368595) (lf 139104597410012) (lf 35737416572945)))) (node (node (node (lf 10134560903) (lf 8855301943827497287824) (lf 118211661586583) (lf 3162411)) (node (lf 10403094675) (lf 66524816023593) (lf 53332488683600) (lf 1572928)) (node (lf 6509830161) (lf 1745097) (lf 15772442795) (lf 138553498501216)) (node (lf 102816082649227) (lf 1712209) (lf 68727597867061) (lf 102816082649227))) (node (node (lf 2885804043) (lf 133602945179827) (lf 123709622509781) (lf 3195205)) (node (lf 5838659591) (lf 1531963) (lf 133606435250403) (lf 131951865233436)) (node (lf 30239724216359) (lf 126457260597382) (lf 139104396091565) (lf 30239724216359)) (node (lf 15906218125) (lf 132505178546321) (lf 2039929) (lf 15906218125))) (node (node (lf 918828892453707914) (lf 7852236853) (lf 6174621722) (lf 3309929)) (node (lf 3959644179) (lf 35738222026805) (lf 1044962122311188646) (lf 131953610063926)) (node (lf 127005875298439) (lf 15638012041) (lf 62129655578672) (lf 127005875298439)) (node (lf 792729753094504590) (lf 133605092925651) (lf 1121530463204868280) (lf 792729753094504590))) (node (node (lf 95667109314694) (lf 101717107957927) (lf 139103322218709) (lf 95667175669776)) (node (lf 990879889489084556) (lf 35738222010401) (lf 136904835670185) (lf 131954281152576)) (node (lf 15637749897) (lf 7315628109) (lf 134706483716307) (lf 15637749897)) (node (lf 91882494649641645356941328) (lf 16443449557) (lf 3260675) (lf 91882494649641645356941328))))) (node (node (node (node (lf 1204359) (lf 132504104607919) (lf 1761367) (lf 3162391)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 139103053717661) (lf 123154966773776)) (node (lf 2214780943) (lf 35738154827808) (lf 1925227) (lf 126458199326806)) (node (lf 58827831877675) (lf 14027432077) (lf 134156727894194) (lf 58827831877675))) (node (node (lf 13355835527) (lf 63225878454323) (lf 118761685827734) (lf 3244337)) (node (lf 12013756563) (lf 136901614297269) (lf 123709890896033) (lf 1966192)) (node (lf 123705863938193) (lf 6912811079) (lf 62129722712109) (lf 138553901154406)) (node (lf 3288703019) (lf 7584096337) (lf 139104933028083) (lf 3288703019))) (node (node (lf 10403029131) (lf 133602945163411) (lf 136904298930389) (lf 3162451)) (node (lf 118209782145159) (lf 32989308665898) (lf 57731273482311) (lf 123156980039726)) (node (lf 56628003266567) (lf 5973352521) (lf 1974503) (lf 56628003266567)) (node (lf 26941189316623) (lf 1080987069898621072) (lf 66528238960696) (lf 26941189316623))) (node (node (lf 3154255887) (lf 16443187381) (lf 8389402717) (lf 3342701)) (node (lf 102814874558611) (lf 68723570860077) (lf 66527500755017) (lf 123157785346106)) (node (lf 3825541159) (lf 876619) (lf 16175177905) (lf 3825541159)) (node (lf 35737416622121) (lf 1744981) (lf 68727262117948) (lf 35737416622121)))) (node (node (node (lf 1543626759) (lf 106114751733905) (lf 47834326425623) (lf 3227941)) (node (lf 1204243) (lf 1515577) (lf 1135030266232471708) (lf 133050571571216)) (node (lf 2147663886) (lf 12953518256) (lf 59380809351242) (lf 136353804124246)) (node (lf 58827831861259) (lf 5436432399) (lf 2007157) (lf 58827831861259))) (node (node (lf 7305658333200028598407) (lf 63225610002451) (lf 66526426882133) (lf 3326259)) (node (lf 116558702747794) (lf 136902151184565) (lf 123709555343520) (lf 100066027552796)) (node (lf 123156108116112) (lf 6912794631) (lf 13429734148749316948012) (lf 138554169589866)) (node (lf 7315267629) (lf 62128917192777) (lf 139104664576181) (lf 7315267629))) (node (node (lf 11476885643) (lf 1089973376486105234) (lf 1117015867454554312) (lf 3178845)) (node (lf 117659959222406) (lf 102816351084699) (lf 57181517430822) (lf 138550143057966)) (node (lf 10847144912192706764806) (lf 14564270279) (lf 1892527) (lf 10847144912192706764806)) (node (lf 26391433494542) (lf 7718215763) (lf 136905641238713) (lf 26391433494542))) (node (node (lf 3154239495) (lf 31339772796951) (lf 8389369885) (lf 3309941)) (node (lf 1286173) (lf 68723839311917) (lf 13282160193960348811304) (lf 133053390143546)) (node (lf 11879653543) (lf 13691871370) (lf 1085497268139327664) (lf 11879653543)) (node (lf 62125695688721) (lf 6241853525) (lf 16980541676) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 8855301943827497320616) (lf 47834259308566) (lf 3162407)) (node (lf 3422773267) (lf 66524816023607) (lf 53332555800657) (lf 1425454)) (node (lf 4362346525) (lf 106115221553312) (lf 15906726115) (lf 131956428636256)) (node (lf 102816082665643) (lf 5369315342) (lf 68727329415253) (lf 102816082665643))) (node (node (lf 109962438189190) (lf 11289920815357093109778) (lf 66526963769429) (lf 3309885)) (node (lf 5838659603) (lf 1116994424628740264) (lf 194620672491619) (lf 123155772080156)) (node (lf 1482925) (lf 118210990497927) (lf 139104127639757) (lf 136355683172466)) (node (lf 15906218155) (lf 132505178579089) (lf 1117027414004367540) (lf 15906218155))) (node (node (lf 95118293082253) (lf 7852171315) (lf 5570650139) (lf 3309923)) (node (lf 3959660571) (lf 12550750362) (lf 15504007367) (lf 123157516910646)) (node (lf 127005875314855) (lf 15638077641) (lf 62129722499121) (lf 127005875314855)) (node (lf 11879702695) (lf 63227757748243) (lf 136905574121656) (lf 11879702695))) (node (node (lf 96216999387271) (lf 30790016974870) (lf 53332555702301) (lf 3219847)) (node (lf 121506572230797) (lf 95509714830349899516968988) (lf 136904835915945) (lf 123158187999296)) (node (lf 15637815465) (lf 7315497035) (lf 63779392733234) (lf 15637815465)) (node (lf 62126769446953) (lf 14832804051) (lf 3162371) (lf 62126769446953)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 118761685926086) (lf 3195179)) (node (lf 14161191059) (lf 11511056563710617616424) (lf 53332488683552) (lf 1753174)) (node (lf 6510092321) (lf 1745101) (lf 1062978719843958954) (lf 128658296356966)) (node (lf 129205167055019) (lf 6510223437) (lf 66528305913909) (lf 129205167055019))) (node (node (lf 5033287691) (lf 102816485367955) (lf 136903762043093) (lf 3227973)) (node (lf 5838921751) (lf 33539064487979) (lf 15705358563) (lf 133051376877596)) (node (lf 56628003282983) (lf 1646665) (lf 139104127393965) (lf 56628003282983)) (node (lf 1062946280693907596) (lf 132506252353681) (lf 66528306077785) (lf 1062946280693907596))) (node (node (lf 1171471) (lf 4279914871868140961812) (lf 5503533082) (lf 3342697)) (node (lf 221203) (lf 35738222026797) (lf 1908841) (lf 136351656640566)) (node (lf 819750800968704134) (lf 8560262142083443769480) (lf 62129655382064) (lf 819750800968704134)) (node (lf 1450033) (lf 133605092909203) (lf 2072701) (lf 1450033))) (node (node (lf 1187857) (lf 101717107957911) (lf 123709890928797) (lf 100065222246416)) (node (lf 990878240020267148) (lf 35738221944865) (lf 1117024664621465800) (lf 133053792796736)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 134706483716275) (lf 8560118009301034123400)) (node (lf 106114751783085) (lf 14564368533) (lf 3285391) (lf 106114751783085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cf634381ef0d8d 0x1b160f781f90d89 0x1b1433e81ed0d05 0x1cfe1d383948d8b) (w 0x7323a0c3550641 0x138438d474380c6 0x138435147458e26 0x1d26072810a8e8f)) (q (w 0xb523a5c6f1023e 0x394373474d81a2 0x1d4627085c48e9f 0x1a223a9c0e50dd1) (w 0xa223aac7210762 0x3940864757851e 0x1d6e33986628eb3 0x1d7609885310c1e))) (q (q (w 0xc64298875b0c7d 0x1d6e0a281ca8a63 0x3443afc18105ad 0x34416b4761839a) (w 0x1d960f683088ec7 0xa223b3c2e10d79 0x62c0e647698166 0x47c08d86868ed7)) (q (w 0x1dbe219869e8edb 0x128c3b8c5c30ac1 0x92400547738612 0x18a633a86288eeb) (w 0xc0a3bbc29704e9 0x99c2dd477985c6 0x167417285e48ef7 0x7a4276855c8efb)))) (q (q (q (w 0xd341aa84268eff 0x1e0e1a6833c8f03 0x17ba3c2c2610495 0xb8c1824787836e) (w 0x17fc30881308f13 0x1e360ce800a8f17 0x12ba3c7c2110629 0x3a400547918772)) (q (w 0x1814321479381ce 0x1e5e30a83190f2b 0x1e66240847d0641 0xc4a3cdc21f0591) (w 0x10cc36f479d83fe 0x4e236ac6d70daa 0xa5c38d479f82e6 0x18323d0c6d70dee))) (q (q (w 0x1e8e09886310cee 0x18aa3d2c1ff0271 0x17fe30882370bfe 0x1852308c63b0631) (w 0x1762302c1310c0a 0x8043d246158b4e 0xc3c0d982d28f4b 0x176c2d5879e8f4f)) (q (w 0x1834098479f8bb2 0xb5402782d28c1b 0x1eae103830e8f53 0x161a3d6c2450d51) (w 0x13c00547af8b4e 0x1ece121800a8f63 0x12a23dac3b90f31 0x13e43cc83210766))))) (q (q (q (q (w 0x1ede2ec85db0b62 0x1752151c7a30545 0x82c18947b98b4e 0x1ef615281390f77) (w 0x1c8a3dfc3110552 0xb8435c47c187a6 0xf4c37f47c38dd2 0x1aec178872e8f8b)) (q (w 0x1f2627084ce8f8f 0x1c52150c7a30541 0x35c35c47a3896a 0xb4a3e6c6e90f97) (w 0x11bc38e47cf8472 0x62c16547d18d6e 0xad23eac2e90fa7 0xada15ac2b9026a))) (q (q (w 0xc2215cc133026e 0x29c12647d783d6 0xb523ecc2d305ae 0x98416a47db8486) (w 0x1f7e0d981388fbb 0x182c3f0c6750bed 0x6343f1c1310006 0x62c0e847e5830a)) (q (w 0x1cb414b86fa8fcf 0x17e42fb80028fd3 0x17e62c885788bef 0xc3a3f5c2970d55) (w 0x62c36647ed8422 0xc8c21046cd8de2 0x1fbe050800a8843 0x13423f8c5910bcd)))) (q (q (q (w 0x11e42f147f3828a 0xec40f785608feb 0x1fe627085ca8fef 0x15823fdc58f0be1) (w 0x5bc0b047fd8762 0x20061fe85b68fff 0xc3a401c22d0591 0x98c12648058552)) (q (w 0x202629085f2900f 0x17ca405c14504e9 0x19d4323480d8802 0x7ac34646478c76) (w 0x203e0e081ed0d96 0xb6a408c5230bd1 0x16ec2c348138302 0x205e1a7833c902b))) (q (q (w 0x157a40cc4290846 0x93c144481b8a46 0xa40168428903b 0x20861fd8320903f) (w 0xc82411c3fd0641 0xc82412c3fd06b6 0xc82413c43d0882 0x87c14648298892)) (q (w 0xaee09982ba9057 0x1f92416c3f70641 0x99c2dc43318662 0x86a417c5d50bb6) (w 0x1bea10dc21d0266 0x176a10ec6f9096a 0x984159483189be 0x17640bd85009067)))))) (q (q (q (q (q (w 0x5dc2ed48358baa 0x1326264855c906f 0x20e6144817102c1 0x864189483b851a) (w 0x18ea41ec135026e 0x18ee18c80030fc2 0x1f862a7854d097d 0x20fe110822b0fc5)) (q (w 0xada420c7e10b0d 0xc4c188884382ea 0x211e1dc8320908b 0xa32424c4b30b0d) (w 0xe0c255484b848a 0xc7c226884d895e 0x150c2f6444d8636 0x21461dd8320909f))) (q (q (w 0xc42429c24505b5 0x1e5c09848558552 0x15142a384be8f2f 0x12b41aa84aa90af) (w 0x216e2d385ec90b3 0x124242ec1450d45 0x128a247c48f063e 0x10042c244918762)) (q (w 0x13f422285d490bf 0x17540bd85d890c3 0x17fe2ff813090c7 0x21961c1838b010d) (w 0x1e92433c2450b19 0xed42564869854a 0x16442e4486b8256 0x21be233845890db)))) (q (q (q (w 0x21c61b183690c75 0x16da439c2f10609 0xf1243ac2630b02 0xc7425484ab024e) (w 0x148c2874877863e 0x21ee072845c90f3 0x21f61ea83cb0c75 0x211a414c4471051)) (q (w 0x36422e43b38766 0xd9c28a484786ce 0x220613182d290ff 0x42a441c0650219) (w 0x45434a488581ae 0x6c01b48878cf2 0x117200dc08d0112 0x9142c3403788ce))) (q (q (w 0x19dc326843a8113 0x156a21dc3190c7a 0x4e2271c4e3075e 0xe9c2ad464d8562) (w 0x222e0d088529113 0x127a446c3a30945 0x119c24f488f88f2 0x190e32183189123)) (q (w 0xc52449c2a90271 0x6843ba489582f2 0x226617485e8912f 0x226e20f802b0845) (w 0xc5244ec2e90591 0xcf420f489f82f6 0x228e21588a19136 0x12a2452c4431069))))) (q (q (q (q (w 0xa40b048a78886 0x22ae14382891153 0xa1c14481351151 0x168a454c77b0b76) (w 0x2fc08548ad84b6 0xe241c284a8915f 0x22ce15681389163 0xa1a45ac4e10995)) (q (w 0x29414448b78552 0x18fe31f83189173 0x175245dc4f30ba9 0x174414448bd87f2) (w 0x230607282cc917f 0x179a0b9c1730a01 0x113c21148c38b1e 0x19063208318918b))) (q (q (w 0x16ea463c4b30b09 0x23262c2858d04c6 0x186e18c87950c35 0x14c23cac44f1141) (w 0x110c4504531835e 0x233603283969197 0xf54467c3cb10e1 0x191e323831891a3)) (q (w 0x9da469c4df0995 0x10f445048d5817e 0x236623384a091af 0x17b246dc17b061d) (w 0xcac1ca45ed8f32 0x237e15585d891bb 0xa43bc47f10ed 0x180c00146018c02)))) (q (q (q (w 0x17ee2fd80028c07 0x4c2001c5fd0005 0x183c09845fd8c16 0x4c630981308c17) (w 0x194a18cc63d0631 0x19d4322460f8cea 0x181e33a86068c27 0x187230bc6750c2d)) (q (w 0x19dc30f461d8cea 0x17ee33b85fa8c3f 0xc62306c6770c19 0x19cc30543198cee) (w 0x18f6339863e8c17 0xa31fc6690ca9 0x194430040038cd2 0x190632886408c03))) (q (q (w 0x180a317c6390c5d 0xfe443a46038c72 0x10d421786408c73 0x105c084839a8c8b) (w 0x16ac09c465188be 0x19561b388dc8ca7 0x1e12334c0db1139 0xbec2e3467384fe)) (q (w 0xc1233ac55d0bca 0xd1c3cb467785c2 0x139c274879690eb 0x237602781a2913b) (w 0x238600380a51075 0x116a471c0eb05a9 0x84409c474d8e9a 0x239e300862c91cb))))))) (q (q (q (q (q (q (w 0x217a474c0d9115d 0xfe42c6485f87ee 0xbbc30248eb8b0e 0xba423785e891db) (w 0x22ee2d488ba91df 0x23c619683250c75 0x231a479c46f108d 0x2941f148c78792)) (q (w 0x23de05583e291eb 0x12b247cc6030cb1 0x120c1da88fb824e 0x1c41d2887c91fb) (w 0x77c18448ff80d6 0x240e1e485889203 0x241603283ab072d 0xa1a424c21f1091))) (q (q (w 0x91416a490782de 0x242e19c84289213 0x220a486c1df0625 0xf64438490f822a) (w 0x244e14783109223 0x193248ac36708b1 0x14242f1464d855e 0x4e248bc4590aea)) (q (w 0xa940ba89198412 0x2476188891b8626 0x109a48fc3f90be1 0x87c3b449218166) (w 0xcb419288708ed3 0x14bc32086649247 0x226c3f746658362 0x14ac3cb47ef8846)))) (q (q (q (w 0x14a43cb452d8a5a 0x249e1958398924b 0x22f2494c5230ab5 0x16c42f848bd8ad2) (w 0x24b61e484229257 0x24be06c846f08b5 0xb52470c0ab11c1 0x24ce0688931843e)) (q (w 0x14ca49ac0270851 0xf6a49bc50f0356 0x4c19946478c8e 0x24e61d3849c8667) (w 0x24ee1b384b50a1d 0x24f624384890641 0x199a49fc3c908b1 0x5a42e349418c0a))) (q (q (w 0x178a4a1c4ed0ac2 0xf2420f49458a46 0x107c05283e4928f 0x198c2974949884e) (w 0x252e1e4845a8a5f 0x15da4a6c2150625 0xccc1ca494f896e 0x22b42e54333872e)) (q (w 0x16b41ee8584915b 0x22b645685c492a3 0xe524a9c5af0b0d 0x180a4aac37906ea) (w 0xe641ca803f001e 0x2566137823292af 0x1612052c0a50015 0x31c485495b8792))))) (q (q (q (q (w 0xff41a7844e9217 0x257606285890852 0x1584298c37d0a61 0x109a4afc4e10ab6) (w 0xdd428749618646 0x85418b496386fa 0x259619a841e862f 0x16ea4b3c5911289)) (q (w 0xce421345bb863a 0x25ae10f827692d3 0x6844b6c0e905ad 0x25c61d984ac92df) (w 0x21c24b9c2e3060d 0xcac2084975817a 0x25e61e4841092ef 0xc0a4bdc5c10bcd))) (q (q (w 0x166c296829d03ee 0x25f62f485e70b3a 0x156a4bfc19b05ad 0x260e1d089818a56) (w 0x26164b8843d0955 0x261e18e834d1291 0x262618e83351291 0x15e2496c0b31259)) (q (w 0x263610f898b8792 0x17224c7c245050d 0x18840c947fb8ff6 0x264e0d389918c16) (w 0x12824cac337084d 0xaac1874997874e 0xa2c130824e9333 0x10ac2ec499b851a)))) (q (q (q (w 0x105a4cfc28f133b 0xc824d0c3d7016e 0x20ba21fc445087e 0xe0c3a049a38802) (w 0x13e4417474187f6 0x16e42ec49a5863a 0x26a629c85f2934f 0xa40b8828102bd)) (q (w 0x175a0afc42709ba 0x17c24d5c5b3054e 0x14dc2f949ad8b66 0x26c62a584c0935f) (w 0x26ce18e8357105d 0xa324dac7db0015 0x8e416a49b78486 0x26ee15685da9373))) (q (q (w 0x182600186090185 0x16cc09c49bd80e2 0x140409a85b8937f 0x24461e789109383) (w 0x25da4e1c2390271 0x22fc2c349c587a6 0x271e106856e917f 0x16224bcc9790b09)) (q (w 0x17ba4e4c5ab0482 0x14f42f749cb8b4e 0x161447b8586939b 0x273e12288aa91ef) (w 0x18924e8c1770a01 0x20d20fdc1fb0c1a 0x17ba312c31d0b62 0x24ac19049d38a72)))))) (q (q (q (q (q (w 0x27564d783209257 0x18124ebc31d0919 0x13324ecc1f303ee 0x43a0a0c4e90282) (w 0x49418844e9817e 0x2776155831093b7 0x277e1ef80c50845 0x1d224f0c3e90c8d)) (q (w 0x92416d49e3817e 0x20b61c0882c93cb 0x19ba315c62b0465 0xd2426549e78c82) (w 0x27ae0c7851493d3 0x17ca4f6c3f507c9 0xc7c2a149ef8a76 0x172c2ac830893e3))) (q (q (w 0xf4c20945598946 0x27d61e9841093e7 0x27523bac77505a9 0x18bc32149d58f32) (w 0x193418849f78466 0x27ee2d985d893f3 0x12bc25684490f31 0x27fe2d785f093fb)) (q (w 0x1932500c20b11c9 0x6ec2f74a038a7a 0x281e1fe85b8940b 0x166c2964a098bae) (w 0x36c22d4a0b8b3a 0x283e26f8560941b 0x292508c7a10b8d 0x18740ca40a58052)))) (q (q (q (w 0xbc43704a138bfa 0x13ac276852c942b 0x28661208138942f 0x286e06e80e10c05) (w 0x287614d82ed0609 0xbb4182825b0bcd 0x7840f385fc943f 0x37c07186009443)) (q (w 0x120c23f83209447 0x14ca513c4a9144b 0x79c0984a2986f6 0x28543574a2b83c2) (w 0x161250ac4830902 0x23d2516c3fd07ea 0x90416948f587ea 0x279e4f388ac945f))) (q (q (w 0xb52518c2090625 0xd7400d4a338492 0x17ca00dc08d02fa 0x16ac2c3435d8376) (w 0x16fc2f14a358482 0x28de01384268b7f 0xb4a463c8c710f1 0x43251cc2d7014e)) (q (w 0x4ec0e74a3b81b2 0x268e4d185d4947b 0x270641789c11069 0x157a51fc5210a21) (w 0x2942134a418a42 0x27b421340a5883e 0x1614131824a9487 0x6dc09c4a458b1a))))) (q (q (q (q (w 0x292629485e4948f 0xb5a525c1a90fc5 0x7e44b94a4d833a 0x23e647c84ba949f) (w 0x2072528c5010bad 0x266c0b0813502e2 0x51c09f87e2903b 0x17bc1c4848c94a7)) (q (w 0x7bc3404a558be2 0x2966116827494af 0x109a52dc20b061d 0x12da52ec35906a2) (w 0x19c0e74a5f828a 0x108c013881694c3 0x10ac4b048178852 0x146431c85ee92c3))) (q (q (w 0x109a531c2d705aa 0x7b40e64a65866a 0x29a60a2871294cf 0x29ae11082e5058d) (w 0x20aa536c53f0be5 0x148c2f2482b8276 0x17ec30c814e94df 0x29ce25a857694e3)) (q (w 0x17ba53ac5a70111 0x10fc47b4a778a6e 0x29de51685a714ee 0x98453cc9d30271) (w 0x161c53b85d910c6 0x299c34e4a778b4e 0x29f624f86a094f7 0x158253fc07514f5)))) (q (q (q (w 0xeac2b04a81874e 0x2a1653f86969507 0x1c84543c14503a1 0x1a5c03a8a850dba) (w 0x174c0c0819f061e 0x140409a824b02ee 0x161c2c280ab06b2 0x1cd44488716950b)) (q (w 0x2a2e03a810e9513 0x1b5a546c145039d 0xe9c2514a6994d2 0x92a548c6a1151f) (w 0x2ac280813505ae 0x2a4e2c283590b0e 0x110c2158a911511 0x2a265168a7711ee))) (q (q (w 0xbc4548c1ed060d 0x2a5e02f810c952b 0x1ec07580590119 0x1a7203dc113009a) (w 0x1ec045808d8eda 0x2ac51688f70886 0x2a2408985870b0a 0x5dc549830f02fa)) (q (w 0x2a142a685d30a02 0x1ee51683590642 0x1a64351880b0d2d 0x175c147854d150b) (w 0x1ee2c3821f00f6 0x2a2637680d70d79 0x2a1610f828f1509 0xc3c02f8a7b0d4d)))))))) (q (q (q (q (q (q (q (w 0x175c0b98177005e 0x66c09c8031150a 0x15342c38a35112e 0xf1c2c284190836) (w 0xe141bf851f0302 0x28b447b84430782 0xf1e2a5807b06aa 0x92c3c2813514a1)) (q (w 0x10641e386968833 0x152c03d83550a9a 0x15142c385850156 0xf1e1d8867880f7) (w 0x40403a81130219 0x32400280eb0162 0x106624580d10d2e 0x12a425780f50925))) (q (q (w 0x225c1308418912f 0x153453b878505ae 0x29741ab831d0636 0x66c2a2854b106a) (w 0x176413081390f0a 0x161c2c280ab10c6 0xdba20cc07b0baa 0x10640de851f0096)) (q (w 0x15142a588350636 0x98409c87850336 0x161405588630bb2 0xe5a025c07b0b0e) (w 0xcac1cd4419874e 0xc7402588f68f0b 0x1ec2a2854b106a 0x1ee17182c68097)))) (q (q (q (w 0x644528c6010c45 0x148423085f294f7 0x2a4e1fb83e4950b 0x16da54cc3ab1035) (w 0x4e254dc5ef0802 0x23ac3bd4a9d832e 0x2a6c4d44a9f8b0e 0xfdc1f14a9b8a72)) (q (w 0x203640685b69543 0x68c1c485490a85 0x2a8e3c385f10bde 0x772552c26105a5) (w 0x16d2553c17502e2 0x11a436145b5901a 0xa9409c480d88ce 0x181432c84b89553))) (q (q (w 0x2ab61b383949557 0x402557c367072d 0x2ac624184ad070e 0xa32559c3df1031) (w 0xf944624ab582b2 0x2aa2462c31b063e 0x22743934ab78552 0x1a3a55cc5910b2a)) (q (w 0x124a55dc6930b22 0x232255ec4ab109a 0x5d43ef4a2d945a 0x2b0625a86d8957f) (w 0x20c045838700b9 0x2b0e1c48542870f 0x2b162f885ef033e 0xada563c267154a))))) (q (q (q (q (w 0x163c48142b784c2 0xc6c18e84929207 0x1f4640687d09593 0xc52565cac910b1) (w 0x2b0c2f84acd8562 0x10ac2554ac38bde 0x2b1c1884acf88c2 0x108c44d80c8958f)) (q (w 0xed61da885095a3 0x24f41c187990919 0xd640b94ad38802 0x2b5e2eb85d915ab) (w 0xff418e81730bb5 0x21d20b9cad70b72 0x6b40b4825906f2 0x15742f285e30ab6))) (q (q (w 0x2b66270855c90eb 0x15fc2604adb83da 0x94c04989588983 0x2b7629a85f292b3) (w 0x17ca56fc4f90add 0x140a569c5ef15a6 0x17ba281c56f0a8e 0xac41874ae18b66)) (q (w 0x2b961d984a895c7 0x1442573c7990be1 0xd9c22e4ae98316 0x2bb61de832095d7) (w 0xf944a480070679 0x5ec1ac850495df 0x13d4190417b8ba6 0x174e25a84d08a0b)))) (q (q (q (w 0x2832578c0db08b9 0xaac2ed4af387a6 0x1aac21986a095eb 0x804154831495ef) (w 0x1604055824e95f3 0xc7c1e24afb84c6 0x2bdc34f4afd863a 0x2bfe1b3872e95ef)) (q (w 0x2a580c263050d 0xd444504b03818a 0x1e941874b05883e 0x2c260ff830e960f) (w 0xa2c14380a3049d 0x2c360a881389617 0x213a587c39d0951 0x176a427c31f08fa))) (q (q (w 0x2bda588c41f06a2 0x157a589c42b0bb6 0x24e458ac4611012 0xe9c36e4b17874e) (w 0x2c6e41384ae9633 0x2c761d983b50431 0x2c7e32180690c05 0x2a4a47ac41b11e9)) (q (w 0x31c55a4a938152 0x261e1aa8986956b 0x2c4254dc1371535 0x4dc5634b11888a) (w 0x2ae62c98ab8958f 0x3360668007019d 0xc3a067c1b70a85 0x23ac40a4b218572)))))) (q (q (q (q (q (w 0x24d60118934902b 0x1e5a591c1591335 0x12d42664b258362 0x2ca6152830e964f) (w 0x12ea267c32b099d 0x1c0b04b2b8cb2 0xcac3934161849e 0x2cb619e8426849f)) (q (w 0x22ca597c0230515 0x56c56b48b3854e 0x18c414f4b318516 0x138439d429f8c1a) (w 0x208425746318e4e 0x52a599c44d095a 0x2adc1884b358c32 0x2ce620280b0966f))) (q (q (w 0x1a1a59dc32910f9 0xba43f84b3d8756 0x1c8c2708736967f 0x1c7c270872c8e6f) (w 0x2d0e1b3845e9683 0x2d1638685910e21 0x2a5a3c3f90845 0x9f41694b4981ce)) (q (w 0x2d3610589989697 0xb525a7c0a105a9 0x4dc3e788dd91ba 0x2d4e108880496a3) (w 0x17ca5aac245153d 0x55c25f4b578a7a 0x9144c78b59902a 0x204e068881296b7)))) (q (q (q (w 0x2d7629e85b51399 0x2a0a5afc483104d 0xbcc0984a8389c2 0x273c0b7898e85e7) (w 0x2d2e5a581dc96c3 0x1cc25b1c7cf0271 0xc3a5b2c7350b22 0x18d20e9c7cf03a6)) (q (w 0x164436f46358f16 0xac4100830e96cf 0xb5c02880ea96d3 0x10044e040519472) (w 0x2dae2c08ad09383 0x1b6a5b6c4e10b8d 0x180a5b7c5230a9a 0xb42069c0d501a6))) (q (q (w 0x26c428f40d58472 0x82410789c29363 0x2dce12282d296e3 0x2bd2168c0e705a1) (w 0xa41444b758856 0xa225bbc245131e 0xa601481551386 0x17ba5bcc7a70271)) (q (w 0x2a4c2f845b58b6a 0xd3c4104b7b8c72 0x2c0a410c4230852 0x27c42db4b03956a) (w 0x99c4f8cac30b6a 0x2cbe0128b2e96fb 0x2dfe1ab83550bb5 0x16e612282390b71))))) (q (q (q (q (w 0x16d25c0c0e901a9 0xa225c1c9f10376 0x106c4334b85818a 0x116c48185e68837) (w 0x28265048af49207 0x281c2ed4b8789f6 0xac427b8b898bae 0x285c21a85c49717)) (q (w 0x8b413b4b8d8a5a 0x2e4629186a4971f 0x1a5a159c2b30bb1 0x1943ac4b938fc2) (w 0x2e5e0cb8a38972b 0x175a5ccc2d70d35 0x26fc18785ef0ada 0x15b6187820b0fda))) (q (q (w 0x15b24dfc5a70bad 0x13e45734a039406 0x15ac2574b9b8b9e 0x129c2b7456b8616) (w 0x17442f9856b0626 0x15ae2b68b9b0bde 0x17542d885eb15c9 0x2e6c2b5853b1052)) (q (w 0xd9c43d456b8ada 0x2e76326856c9737 0x1a625cfc5490d2d 0x2e8e34f8ba191aa) (w 0x43c5d2c0bf0d3d 0xd344a48ba78d32 0xe0c4e583c300ea 0x49424643c38226)))) (q (q (q (w 0x15bc1c183130786 0x17bc2e785d10b62 0x82c2b5856d0556 0xf0e5cf8a03173a) (w 0x15ae368818b0db5 0xf0e50183c30be5 0x19e22b6cba50d31 0x18c3454a0380c6)) (q (w 0x1b7c0a28724973b 0x2eae03a839a9753 0x2fc13c4bad8656 0x72c01e8a4a975f) (w 0xa3c1864bb1839e 0x13342c788489767 0x254a424c5c70eee 0x66c5b94bb58482))) (q (q (w 0x2ee6115827a976f 0x2eee0b3825b0261 0x73a5dec2ab050d 0x1642454bbf80ea) (w 0x267202cc0fb01f2 0xd9c38f499d8b1e 0x2f061cc83970656 0x1b1640786c50df9)) (q (w 0x2ba210bc175042d 0xa5c184480f8a46 0x270c0e982869787 0x2f1658482010272) (w 0x8141894bc7861e 0x2f2e0cc8b729793 0x108a5e6c2450b11 0x4dc15d4bcf8146))))))) (q (q (q (q (q (q (w 0x2f46031810c8577 0xbb44764bd381ca 0x26061d6898091db 0x190a5eac9d90ce1) (w 0x16825ebc47508e2 0x22322d0c25b17aa 0x195c25c488d8872 0x16442ce8aaa97b3)) (q (w 0x2f76275864297b7 0x72c0e68011029d 0x2f8600a814c97bf 0x18122dfc5bf0939) (w 0x17225f1c2990526 0x39c16a4be595ee 0x17f430b8bde97cf 0x2fae0a284cc97d3))) (q (q (w 0x5325f6c29d0a59 0x16320a6c5fd0c2e 0x14b25f7c2471172 0xf6a5f8c4370872) (w 0x3842fb4bf387d2 0x2fde27985d697eb 0x43a297c60b0a5d 0x148c2884bf98166)) (q (w 0x2ff608f830497f7 0x12bc255847f0769 0x163447583e297ff 0x300609d827a91d7) (w 0x300e2d582af0bb1 0x17da602c4790941 0x35c1644c078176 0x252e4a585889813)))) (q (q (q (w 0x2832605c1b901f1 0xfb42d24c0d88d2 0x303e30b85fc8b4b 0x12aa4c5c58f1315) (w 0x4024b8c971088e 0x169c2f8410187fe 0x304623484a087ff 0x1334268834509e1)) (q (w 0x6e00d856e9827 0x305606e822b0599 0x305e0e8810904f5 0x50c60cc13d0fc5) (w 0x3841738c171837 0x29ac60a82cd058e 0x2d405d87e294d7 0x2fd606e8bf4982b))) (q (q (w 0x2eec4a74c1d8bfa 0x301e05a8c06929f 0xc4260fc4390939 0x308e09c8c21855e) (w 0xb1a612c4670bcd 0xa3c13b4c278316 0x30ae0f48a0a9853 0x12b425784831051)) (q (w 0x15dc2d2857a985b 0x183c33884b70b4b 0x29da338c5fd0c0a 0x1a430044bd897a) (w 0x60c0e54c2f80de 0x30ce055824a9863 0x23ea61ac5ad0be1 0x1e6425548fb877e))))) (q (q (q (q (w 0x152c26184dc986f 0x119c07289029873 0x30f60388a1a9877 0x30ea5f4c18b17d1) (w 0x2bb261dc0e50f36 0x8f44554aed876e 0x98c0b94c3f8272 0x99c2f74c4195ae)) (q (w 0x311625a857a9887 0x18544df835913a1 0xffc1ac893c93a3 0x1762623c615137e) (w 0x26ac2d9850106b2 0x312611e89529357 0x171c2e583f10b45 0x168e4a0853287e3))) (q (q (w 0x25061bb86670a65 0x304a625c4b50a29 0x1582626c6050cbe 0xe9c58b842b1062) (w 0x2c5e0d7852e9063 0x7b44b94c4f86fa 0x314e03a875898a3 0x2c2a62acc2f1455)) (q (w 0x20a42554c5782a2 0x316e059828a98b3 0x31760e8810f0276 0x4e262fc0750399) (w 0x239c11b4c619462 0x239e233873a846f 0xc22631c19d12d9 0x319e14a8c6583ea)))) (q (q (q (w 0x95417ac63505e9 0x31a619587f28c6b 0x12a635c2910bf9 0x1a5a636c5810b06) (w 0xe9c3464c6f9516 0x6cc16b4c718752 0x3d416a4c73861e 0x31de032810e98eb)) (q (w 0x175c1fd83590895 0x1fac34c444b8bb2 0x31ee3f5869c98f3 0x116a63ec5a711ed) (w 0x1bc58f4c7f8816 0x28ec1ec83e906e6 0x127c1a3845b08ba 0x2c7e06c84690942))) (q (q (w 0x1aea640c0630d21 0x42a641c72b163e 0xb4a63fc49f18fe 0x7ac3a148dd91ba) (w 0x1a4414b867e990b 0x321e183830503d6 0x1a4a01bc367006d 0xbc439a4c8988ce)) (q (w 0x36435e4c8b8d7a 0x323e2fb8660991b 0x190a648c6411455 0x1812239c47708e6) (w 0x10dc30842eb85d6 0x324e51e828a88ef 0x31fa64ac28f0bb5 0x2cc6494c7f81ca)))))) (q (q (q (q (q (w 0x29440ca4c97821e 0x55e0ab8b0a9933 0x25cc16581c50eb1 0xa2a64dc0e505c6) (w 0x73c184813b051e 0x327e1b3868a993b 0x18ea279c4f30bb5 0xdec3324ca181be)) (q (w 0x1172332c5e30bce 0x11942508ca386e6 0x329e5bb800a994b 0x212654c9c31155) (w 0x1c0754cab873a 0x2c7c3864cad800a 0x270c16a4caf8d6a 0x32ce4768bd69963))) (q (q (w 0x32d636082f10e75 0x3b6002800701d9 0x176265bc0e50da1 0x1b343964cb98b62) (w 0x32ee6038a208d9b 0x2f9a65ec1ed1785 0x2dc0854be78486 0x32fe0378c2f1446)) (q (w 0x1582660c1b105e9 0x16e42ec4cc3942e 0x33160c0875a8b73 0x116a60fc3a3183d) (w 0x133a663c45d1222 0x90416a44cf828a 0x234e46985da9993 0x1cba665c6630a65)))) (q (q (q (w 0x15fc2f74ccd88ce 0x16ac2eb4ccf85a6 0x334e1e6863a99a3 0xdac1b283a3028e) (w 0x249c4d085d30822 0x26861958433175a 0x2cee2098b3b0829 0x19bc32184e71159)) (q (w 0x127c65f860308c6 0x2cec08380b71122 0x2cee219806f00d2 0x127c24e81051945) (w 0x2cee2198b3b08ca 0x2302651c1190d65 0x11a442348c18316 0x38c1b6845e997f))) (q (q (w 0x1bac65f86b086db 0x33560a28b26997f 0x432472c8e513e1 0xd9c4824cd781ae) (w 0x1ca45b6872c920b 0x2db43784cd98e3e 0x19ea66dc6e90dda 0x2b0a66ec119023a)) (q (w 0x35c3ea4cdf826e 0x1bb40c5872899c3 0x339659e881a99c7 0x339e09a81370431) (w 0x220a52bca570dd9 0x4644424ce981ae 0x33b623c899699d7 0x7bc34080d70cf5))))) (q (q (q (q (w 0x2cf44934cef9512 0x33c638b87050e26 0x33ce09b85af1585 0x1ea616a87a901d5) (w 0x1a7267ac11d17a5 0x314c34d4cf7823e 0x33ee0318c9699f3 0x33f60ef81250cf2)) (q (w 0x33fe08e89190cf1 0xc4c1888175054a 0x46434a4d018226 0xc3c10a812e9a07) (w 0xcac3904d058622 0x342603a8a3a9a0f 0x1d40864d0b8d2a 0x28c2687c0d11a1b))) (q (q (w 0x13b45384d11824a 0x29c60f78561039e 0x344e25083a90cf1 0x77c68ac075192d) (w 0x346663884a29a2f 0x1a5268dcd110271 0x11e436048999132 0x1ab42338d129a3b)) (q (w 0x345e0898d169a3f 0xc3a690c30f0622 0x347439d4d179a2e 0x280e501810c9a3b) (w 0x1a9a691c0d10219 0x1a6a692c69519da 0x127a693c69501ae 0x4945664d298fa2)))) (q (q (q (w 0x49418a4d2b841e 0x5dc4c78a089a5b 0x34be154813502de 0x1a9a698cd090d85) (w 0x19e2699c4a1074e 0xaa43c74d35823a 0x34a624a8d288f1f 0x179a69bc9390d4d)) (q (w 0x34e6388870f168a 0x3e407e84030161 0x494104830c81f3 0x34f609283169a77) (w 0x242269fc1251299 0x2ddc14480cb0142 0xfcc4f34d41848a 0x2d7609b8b5c93cf))) (q (q (w 0x2b7418880f51a09 0xb5409c82a516a2 0x2b761e18b5d1386 0xa2c214802d1031) (w 0xec40f7881a9a87 0xc3c107812e9a8b 0xdbc28f4d478622 0x16e0da805b037a)) (q (w 0x351a0dac30b1815 0x1bca0dec20f1a5a 0x2d6445b4c0b81ca 0x2d841874b59826a) (w 0x34b65db8ab70a96 0xb546a3c0d10215 0x12fa6a4c2450166 0xaac5aa8d4b89b2))))))))) (q (q (q (q (q (q (q (q (w 0x353612282891096 0x1cc26a4cd2d1a92 0x1cba6a7c73510da 0x20726a8c6f30316) (w 0x109c470899b005a 0x4d40ab4d538846 0xaac5a68ca882af 0x22ac52d89c2969b)) (q (w 0x2d4611c8b509953 0xce44b4817b09b9 0x90c13e81990016 0x4e20bdc2d505ae) (w 0x23142a0496992fe 0x23166a787328a83 0x140418e8359134d 0xaac45582391412))) (q (q (w 0xaa409a8b86934f 0x355607a8cac970f 0x113a56ecb5315b9 0x10a41a784d712a2) (w 0x2814561434f8846 0x185447a8584940b 0x5bc1874d578b4e 0x16da6acc2871156)) (q (w 0x329a5a3c801168e 0x219c09c88e10552 0x15445db851d1892 0x2dcc12282d5009e) (w 0xc4c6aa800a9893 0x20842f84ca78be6 0x7940984d55968e 0xeb41d789e69ab7)))) (q (q (q (w 0x1384251849f0ea2 0x35765c38b4c93cf 0x6cc0db80a9194d 0x2f2c5b9886705aa) (w 0x18c3b54ca7848a 0x357e37687290d1a 0x1a526b0c1bb0431 0x3514670867913b6)) (q (w 0x1a6c35686a70d4a 0x330e661855e9ac7 0x31726b2c1df061d 0x29c262ec11d00c6) (w 0x6240488a71802a 0x3174086810f039e 0x47403183b103de 0x19e26b3c4c504d6))) (q (q (w 0x1ab435386a51a8a 0x151c2a58d629a8b 0xec408e84a29ac7 0x10ac5078af49ad3) (w 0x1a9c1d881ef1ad2 0x2c2a507c6790a8a 0x4944ee417382e6 0x22ac10f86690d2a)) (q (w 0x125434d86ad037a 0x6f66b181c1141e 0x1a9a3fbc4e10fed 0x1a8c3fb8a0f8a8a) (w 0x335a6b4c6ab0cf2 0x358c6b44d6b80c6 0x1da467541bd837a 0x276c6b4c6950cd2))))) (q (q (q (q (w 0x6f60de869b0d5a 0x2c2a6b6c4e10ac1 0x30fa0b0c8ab02c2 0x35146b181c114b6) (w 0x6f46a28b53037a 0x34f433c4c3f93b6 0x12d45fd86a718ba 0x62c6b48c3f0d52)) (q (w 0x1a6c35686a50d46 0x2b620decd63037a 0x1a4c345868d0a46 0x1ca45b28a72987f) (w 0x16445374c5d8e62 0x344467a86789a7b 0xaa415281390d36 0x3745384cf5837a))) (q (q (w 0x43c08681cf01c2 0x47403181ef0762 0x1fc448186a8823b 0xba433480d7043e) (w 0x1aac67a869508f2 0x6f4155869b0d5a 0x29c60898cf8837b 0x1d40e681df0626)) (q (w 0x1a6c2a286a50316 0x359c3fb86a299eb 0x1a9c34d8c470d56 0x6f44ed867919ea) (w 0x18c51e8b0a837b 0x77c33c8ce7037a 0x33d40e0830f13b6 0x19e43fb811c837b)))) (q (q (q (w 0xaa435581391a22 0x1a9c0de82a50556 0x476135869b19ea 0x1a5406b8d031a19) (w 0x18b208ec69b023a 0x206a0dec235185e 0x77c33c82358762 0xaac188830f024a)) (q (w 0x152c35285470d4e 0x26742f149db8d5a 0x276c34a8479093e 0x1a942a386a70a46) (w 0x267615586ad0a96 0x350425f841b0f3d 0x263c69687a70512 0x266220dc2ab048a))) (q (q (w 0x106c6ae89a71a5e 0x4740e086ab133a 0x1e7e5e581388837 0x106c08989dd0d55) (w 0xc4467e830e8837 0x1e9c5ac8138933b 0x1a9a4d3c24516a2 0x1aa42c889451a0a)) (q (w 0x267434a8479134e 0x12540e0854b0d4a 0x1ab420d85bd023a 0x4740e08d48933b) (w 0x84406a8138934f 0x1a9c068818114b6 0x18c3fb810d039a 0xc3c09281df0cf2)))))) (q (q (q (q (q (w 0x356351811d0622 0x1a5423c8d051a65 0x2674356849501aa 0xea41cc40d58836) (w 0x10ac05984270646 0x16444368be5021e 0x19e40318d490d52 0x106c2de84950382)) (q (w 0x1ab408e80d5051e 0x276e2a386a6933b 0x269c3548591128a 0x2674688869508f2) (w 0x1ab420d854b0d4a 0x35415282a90272 0x2d5469684be933b 0x15d425a86a4934f))) (q (q (w 0x108c06883c912fe 0x1d408780b3021a 0x16444368be50856 0x267435189a70d52) (w 0x16f408e84950382 0x4e414786ad0836 0x35606a82a50552 0xc4415282a91a35)) (q (w 0x35668080d48837 0x2de23cfc79f0015 0x263c5b084d912a6 0xb5a4bfc30f048a) (w 0x35840d985f301ea 0xc3c4bf8add0432 0x27c24bfc311025e 0xc3c0ef854b1062)))) (q (q (q (w 0x128a418c6a701aa 0xc440898af50856 0x26743fb86aa933b 0x1a9c1d888310d46) (w 0x5bc0bb8211131e 0x19e44bf81350266 0x35418784950382 0x60462f47f7823a)) (q (w 0x1fdc5b882d31063 0x1fde08e830f03be 0x60435381ef0399 0x18c5b98ca710ae) (w 0x7bc1d8855e92ff 0x2b742da86a70a42 0xaac24a81c112fe 0x47415482a50272))) (q (q (w 0x265a4bfc7f701aa 0x6dc35385f308c2 0x26765b98ca710ae 0x16d40db8d0f05ad) (w 0x19e46888d03133a 0xaac154813912fe 0x47406a87f7054a 0x4762c8875081ab)) (q (w 0x1fde14684d9153d 0x2d72362c1c10d89 0x28c5a7497f8786 0x269e09a8b8a933b) (w 0x2e1a56eccff19ed 0x11f42f84b4f8786 0x28261558a0896f3 0x2de25adc13516b5))))) (q (q (q (q (w 0xd544d94b798b5a 0x74e15281d286ab 0xe5a4d9c119163d 0x31743904b1f8752) (w 0x9c5214b878e66 0x339c5944a43926a 0x1a040338b1e9717 0x31760d981a29797)) (q (w 0x4e267ac2a50621 0x4e23c7c7bb0f1e 0x148c38a4cfd99ea 0x340606a86a099ff) (w 0x2cc3168c2f021d 0x87c12982890466 0x9ac2ba857707ae 0x16443564d05851e))) (q (q (w 0x259c07885e49a5b 0x1a9435680f18a46 0x34b43538a030d2a 0x35062a586a29a5f) (w 0x34bc69686a70ea2 0x1a6a697c6ab0d52 0x34406b821f05b6 0x73450185790302)) (q (w 0x18c0f7810f0816 0x1ab435386790b22 0x34bc34f86950d52 0x151c3514d2f8d56) (w 0x34142a286a5096a 0x172434a8a0301ae 0x34163548d2f1a5a 0x34406b82d50d35)))) (q (q (q (w 0x102c2bc8a03043e 0x19e40318591021e 0x341434a86a90d5a 0x4a409586ab0d3e) (w 0x1b9a682c1131a02 0xa24086824501ae 0x1a6a696c10f0166 0x280c06880d71212)) (q (w 0x3404094812b0d2a 0x2012682c1131a0a 0xb5c52381b711ca 0x34450148058b6a) (w 0x44c0e08b51100a 0x23966828d010256 0x2394697cd271405 0x44c68081290256))) (q (q (w 0x73456c8c8091cb 0x291c154830f03be 0x280c06882d70302 0x7045c586a30d4e) (w 0x7045c585b50a42 0x2394089854b0a8a 0x34bc680812b1a0a 0x44c68081290256)) (q (w 0x329c6a5828c91cb 0x13c0d180eb0142 0x280e1228b7305aa 0x1a6a5c5c1c11a5e) (w 0x351634a867919d2 0x2e2c2a2854b1892 0x239468081290256 0x239668281130382))))))) (q (q (q (q (q (q (w 0x15142a5806719e1 0x11845874b8b8d0e 0x31260598a8a961f 0x239647282ab1a2d) (w 0x33c622683c51665 0x2b3e3f88acf10d9 0x1b0a682c36f1361 0x1ef41884d1781b6)) (q (w 0xb4612182d08f7b 0x35262e5886d0c61 0x10ac354886d0d59 0x352e188828f095e) (w 0x35762268acb0789 0x40623f81010955 0x142c30c861f0329 0x73c22e814f008a))) (q (q (w 0x216403a8461039a 0x1e4c00681010642 0x357416880f901a2 0x15842af84ed09c2) (w 0x6cc3558d4b073a 0x70410c81a50372 0xaa422682bd04d6 0x1a9c18981df054a)) (q (w 0x239406a86a10622 0xa9415483131232 0x1a52285c8e50622 0x28ea30fc7f108de) (w 0x1a3c35f8063022a 0x12bc1ce8cc2822b 0x10ac34d842f05ca 0x1aa4356886d159e)))) (q (q (q (w 0x77c35386ab0d3e 0x23941888313051e 0x142e06a86a10a16 0x142e28588e50f7d) (w 0x282609a81771411 0x142e47289dd0a15 0x2d8a567c8e50621 0x16d45c18539148e)) (q (w 0x13b42708be896c7 0x2f942e587150b2a 0x4e457b81a51536 0x1c6c38c87170dce) (w 0x12ac40085f097cb 0x4e454d8a0497d3 0x2f945f4847d0b6e 0xaa418981df16c6))) (q (q (w 0x9ac06a8acf051e 0x1e3c472850b19ea 0x23944ee88e519ea 0x215647288548a17) (w 0x2ade5b981b3156d 0x2e2c567cce50e29 0x1c7438b81390412 0xdcc30d4b6383be)) (q (w 0x62c40d851317be 0x1384275859b0a46 0x172c2e4863109da 0x1ab41ce881a8c37) (w 0x186e30d842b095e 0x1c9429184c9101d 0x62c0e5861b0e76 0x1df455544c98d4a))))) (q (q (q (q (w 0x1ab4291880f0efe 0x1a943b58c81098a 0x1a6c353826b0992 0x19e454186a28993) (w 0x1df61d589268c37 0x2a0e34887251902 0x152c353861b0e1e 0x2aa40d282090992)) (q (w 0x2adc5b181df0ae2 0xc4c188828f054a 0x354285885511ca 0x132647288550f7a) (w 0x15423dec0750731 0x1f7c1894aa98382 0x1a6c555ccf516e6 0x142e472850b10aa))) (q (q (w 0x142c35280750ed5 0x142e472831303be 0x1cca30dc61b0d4d 0x1c1a541c61b1506) (w 0x2a0c387870b16da 0x70410c89d30b1e 0xc4c147891903be 0x152c4728cf50622)) (q (w 0x1e3c42a84c90a16 0x1a5a264c8e519ea 0x2714389450b8402 0x353a3c7c7050e32) (w 0x1b9a42ac6a91a92 0x18aa372c6e50866 0x352439b462b8006 0x164435448e58b96)))) (q (q (q (w 0x171c55bc6ad1507 0x2d8e35386a309c2 0x1a8c56c85230d59 0x2d8a5c5c6a70d4a) (w 0x2e2c0ef830f051e 0x153434b4b8b8d56 0x1a8c55b875097bf 0x2cfc3564ab78d4e)) (q (w 0x2f9623086950d52 0x2e2e2648bdf1715 0x2e2c5f4c54f0d2d 0x223c3504b8b8992) (w 0x12d420688b49903 0x330e34a86a9110a 0x352633c8ce90d29 0x2e2c6a5c4c9173d))) (q (q (w 0x353e26486969717 0x1a5c6aec2070625 0x20540e9898e9ac7 0x91434b87e116aa) (w 0x35a63d286969acf 0x223c3aa81250d71 0x49434847558946 0x347624f84911a3a)) (q (w 0x2c3e4948b0f1021 0x1c72640cc810d29 0x44c6404d6f93ce 0x1a8424886789903) (w 0x35bc64081250923 0x1c4a640caf70226 0x1d5608987270eaa 0x1d546408d1d0e35)))))) (q (q (q (q (q (w 0x44c2b88af70d4e 0x4340408ad88eab 0x1a9406b85231252 0x138434d86790d2a) (w 0x1a8c35386ad0d56 0x15343aa81290256 0x44c2648d670d2e 0x10cc38847559716)) (q (w 0x153c3aa4b8b8e3a 0xc4a3aac4c90d2e 0x4e2434c31110d2 0x1d544344c818f3a) (w 0x22aa264c4c90d2e 0x9145aa854916b2 0x13223aac545097e 0x2e7464b44c99a96))) (q (q (w 0x347667d8688973b 0x12ac23f89870641 0x1c526a5c84d095e 0x1c6438b871d1a7a) (w 0x16443a285c69acf 0x7bc54c4d6f8e3a 0x1aac0ef861a9ae3 0x1c5c6b7871a8c37)) (q (w 0x247430d4d6f8e32 0x25a230dcd210616 0x44c03a810d01a2 0xa94154861b0626) (w 0x186e34b85511a42 0x91425f8b511029 0xa2c11c8b0c92d3 0x186a690cb090512)))) (q (q (q (w 0x2e140054bc5978a 0x2f165e2830e9ae7 0x3cc13f8541037d 0x4bc16882d705a6) (w 0x3492079c1970626 0x13246b780f3024a 0xaa409c83130226 0x2f1415287a5051e)) (q (w 0x28dc03c40f38c36 0xb5c169804d04fe 0x2d2c079812b032e 0x10ac26487a50626) (w 0xaa409c819710aa 0x186c5e2828f054a 0x3ce191892080f3 0x17c25a84cb021e))) (q (q (w 0x1cbc39386310226 0xc4c5a587390e6a 0x4e40cb807903fe 0x186c26488550856) (w 0x2f1415482a5051e 0x1f3c40a40798d56 0x2d54122898f03b2 0x186c2a684bf00f2)) (q (w 0x2c2c0b7816080f3 0x18c654185c68a83 0x1a942918d6515b1 0x248635386a30d5a) (w 0xe742578cff0e39 0x1fe456c85610856 0x1a5c06a86a309c2 0x77c152828f0f4a))))) (q (q (q (q (w 0x1a6a51bc9210616 0x2043ac4bc580f2 0x4941e386871a4b 0x1f4444c4d758226) (w 0x349433d48999aea 0x2c3c095812905d2 0x24a429181131132 0x1fe42ae83130856)) (q (w 0x24841478523178a 0x1ab435284e1146e 0x226635586a70d46 0x1534490cd010d2d) (w 0x339c2a04a379132 0x28dc095854d061e 0x1a322a0c0791132 0x28de0958a891106))) (q (q (w 0x44c3f884790e2e 0x11e635e82e90d7a 0x4322a0c5410621 0x2c3e03a8c9719de) (w 0x4ac35b80751a59 0xc4408980d5161e 0x1e42a0854d0d2e 0x2f4434445419132)) (q (w 0x2a0c2e384e10f9a 0x44c06a8d6f0256 0x1e4147889917be 0x11e437647cd8a82) (w 0x11e603c87cd0e62 0xa3c377859119b5 0x1584615855a8f9b 0x12aa541c4e10b8e)))) (q (q (q (w 0x10ac06a8d6f17ca 0x11e43e6828f10aa 0x1a5a3e6c0790a82 0x4e43e68b0f8f3a) (w 0x150415482a508f2 0x1f36674869288f3 0x1ab25e2c1130256 0x44c629447988f2)) (q (w 0x22841ee832097cb 0x21341ce8a83067e 0x1a8c3fc842b095e 0x30ae1ee88a09507) (w 0xa3c5388a830d41 0x1a5c06a84c90a82 0x1e444c84790a9a 0x28de0898a3694e3))) (q (q (w 0x36c481821f0cd1 0x1af4174846f192f 0x1e423c8a710dda 0x10ac6158abc94e3) (w 0x1c745e28acb0ff2 0x1cd439386f30d86 0x153434b80d514e2 0x13242a0828f08f2)) (q (w 0x315a03cc89900f2 0xf1c2b04479826a 0xf1e270830f03be 0x1a822a0c52d10e9) (w 0x4a409286a3078e 0x13841478630878f 0xc441e3c6a3078e 0x320434b463180f2)))))))) (q (q (q (q (q (q (q (w 0x10ac6a54a7181aa 0xf1c53888e51ade 0xa9414784c900f2 0x1ab435386310552) (w 0x1cf467d8686878f 0x44c09481250e2e 0x18c634b831101aa 0x15341478a830d2d)) (q (w 0x1a8435381290992 0x1a5c06a80790c62 0x1ab444c83c70a9a 0x31cc09c40798d56) (w 0x2aec078867a878f 0x732078c68f0d16 0x34407881ef0ebe 0x4ac318c075021a))) (q (q (w 0x1ab408980d50d42 0x1d7e03c854b0d2e 0x22661e489310af1 0x4ac3468c8d1105) (w 0x1d7c36580d50e2e 0x1b2e03c854f0226 0x1adc37382e91acd 0x1a923afc54b0e3a)) (q (w 0x43467780f11532 0x1f3436140f180ea 0x152c078c0f10de6 0x1a5c06a875f0256) (w 0x1d7e365811300f2 0x1d7a0abc2a902ad 0x1a323afc0790a9e 0x1c5c0958a8917a2)))) (q (q (q (w 0x153c089869701aa 0x1b2e03c86cb0ebe 0x2d4406380c50f3d 0x9142a78d4d16b2) (w 0x338438a475f8a96 0x1f3635b86e70f3f 0x1af43948a890fa9 0x7bc3a147d58dda)) (q (w 0x354438e812b0d26 0x2a6437547438e6a 0x1a5c3408a570a96 0x44c3e6812b18a6) (w 0x1d7c34b80d50a96 0x1f5426480790d96 0x1b2c3af86970a96 0x3543a184c900f2))) (q (q (w 0x1b2c3af854b0d2e 0x1e42a784c900f2 0x18c23a1c3110d97 0x1e041e24631910e) (w 0x10ac059884d095e 0x1f3638b88c51516 0x220c05980d102f5 0x18c409c869318ee)) (q (w 0xa9414788870f9a 0x1d0c34b80d50552 0x1e4365854b0986 0xa943658c610992) (w 0x1f320bdc7430552 0x1b2c630888701e2 0x1d0c15482a5051e 0x5ec34b80d50992))))) (q (q (q (q (w 0x1a02078c0790a96 0x1d640bdc6eb1532 0x221c48680751abe 0x1cbc48286928c63) (w 0x246c31887438e6a 0x152c3af86970622 0x1b2c03c84c901e2 0x2a62078c0790a9e)) (q (w 0x1c5438b86870e7a 0x49434b80d50e3a 0x339438b46318252 0x242c00546cb8e2a) (w 0x1ab4365810107ca 0x6cc16880f901d2 0xaa415282190372 0x1a5c06a831303be))) (q (q (w 0x346c2a586310622 0x18c418882a50552 0x1e4264854b0ebe 0x4a435042d181e2) (w 0x18c634b80d501e2 0x5ec365c76b0d49 0x5ee34b890d00ea 0x1bcc34981ef0ed5)) (q (w 0x1d4353817b0e5e 0x152c16886310d2e 0x55c67e417b80f2 0x344416880790c62) (w 0xc820bdc0f102f6 0x2c4558882714ca 0x161454f83df04fe 0x34408842d18ef6)))) (q (q (q (w 0x1d7e05980c501f2 0x1d7c21485830fed 0x6e408082d109ae 0xaa403a82a50432) (w 0x1d7e4b2832085a3 0xc4456782d10625 0x1e42a584c901aa 0x1a9c356890d0d2e)) (q (w 0x3c4318817b0836 0x1e635580790a9e 0x3c636780d50e39 0x2cc144898d1a85) (w 0x1aa42c88075021e 0x5ee26486970226 0x21b421588990845 0x34408a82d18b22))) (q (q (w 0x1d4087810d0166 0x1a5c089817b051e 0xb4208ac6ad0992 0x2cc0688ca9051e) (w 0x1c64031810f021a 0x2d4c34b80d50d0e 0x132408a812901e2 0xa2208ac11300f2)) (q (w 0x3124211417b9892 0x5ec147886d0856 0x15d42bb83c9043e 0x1c6438a8591096a) (w 0x3c434b80d50e26 0x151408981150256 0x1e43df80790992 0x15dc25a8b9c822b)))))) (q (q (q (q (q (w 0x19a4377417b8b22 0x77c68e817b0d7e 0x1fb4455821f061e 0x2cc6a9417b8d2e) (w 0x1a5c436842b1516 0x1bbc670872a85a3 0x5ec14782d10d7e 0x248409581290d2e)) (q (w 0x35ac349417b8226 0x4ac0bd86f30d86 0x44c34b89210252 0x45403c84c90a8a) (w 0x4543df8078822b 0x45603c85470d56 0x1ada0bdc0db0595 0x35437380f10f3e))) (q (q (w 0x44c69740f18d2e 0x217c46442d18256 0x151416880f08837 0x45403c87550d2e) (w 0x1b9c5e9868681e3 0x3540788129024a 0x1e408a87550d2e 0x151c03c87bf0226)) (q (w 0x1e603c854900f2 0x3552078c2a908f1 0x291c169827f16f6 0x2e0c099830f0a7e) (w 0x2d4440289f10b6a 0xb460898a8a822b 0x2ca444944798d2e 0x329c0d144c9861e)))) (q (q (q (w 0x4e41528ca88a7f 0x14fa318cb5316ba 0x2dcc25f82d5009e 0x186c3188545048a) (w 0x7543e7453f80f2 0x44c085461b9706 0x74c14280b301a2 0x270c5c182d50616)) (q (w 0x1e429f820103fe 0x1dc68c878e83a7 0x2e5c0898af70016 0x4a40754077809a) (w 0x2e5c5a5804d00ee 0x16d409c8805148e 0x74c1878b290552 0x205a03bc53f00f2))) (q (q (w 0xb4c5a5827f16f6 0xaa42da8805148e 0x153430d830f1652 0xc4c67a8b8283a7) (w 0x14fc2a681d300ee 0x22dc09c407780f2 0x12fc4a981d9032e 0x1dc2a6824516e6)) (q (w 0x1de03c853f0a92 0x34520e9c18b0599 0x44c34b81df0616 0x1e42a88a9b0992) (w 0x1e42a88a9b166e 0x132648388aa850b 0x6f604982550379 0x1dc29fccf90d2d))))) (q (q (q (q (w 0x18c6188861b8226 0x17cc25683b51ac1 0x24644434669890a 0x16b435086690a7e) (w 0x33d406a831314f2 0x186c31882a90aa2 0x1e403b8697050a 0x1a9c57b8490850b)) (q (w 0x81418744918226 0x1aa2248c2850922 0x1a7c34a869b15e6 0x2b6429085f508c2) (w 0x4a435386a303be 0x1a9c18787510b1e 0x330c34f46318d46 0x18c4334c69b0d4a))) (q (q (w 0x4a435386ab0d46 0x1dc08980790922 0x1aac3fc86a28923 0x1b3e57b86318d4e) (w 0x1aac35186690c61 0xa3c36781290d4e 0x153408980770922 0x163c4bc4491850a)) (q (w 0x1aac35187510656 0x279c3824631897e 0x177c318870f0e0e 0x18c635385710226) (w 0x18c2334c6e50de1 0x4ac6a2463195ee 0x12442a686310252 0xa1403b80790226)))) (q (q (q (w 0x1e7457c81388923 0x12462488cf5050a 0x18c6191813b0f91 0xc8c2bd882b09a1) (w 0x1b3e21184270792 0x44c6998a851111 0x1b9635084e100f2 0xe5c09280650d21)) (q (w 0xe9c1b38c110d82 0x44c372872d0e36 0x21a414286a30a9a 0x2b0a372c2850d4e) (w 0x1d44147858f1612 0x241434446ef8ff2 0x2414348470f8e3e 0x1c3c37787558e5a))) (q (q (w 0x4ac03c82850a9a 0x1e1c56146ef8dca 0xa34185863903ba 0xc8c3e4813b0516) (w 0x2cc02f8423084e 0x44c34d87490eb2 0x1d5403c854d0856 0x1dc09586ef0e1e)) (q (w 0x1b9414284910a9a 0x28da248c28510d2 0x1b9424888690252 0x1efa03bc077050a) (w 0x1dc2a480770c36 0x2e0c1548aaa80ef 0xa1667a83130622 0x152c50181151a9d))))))) (q (q (q (q (q (q (w 0x2484094807900ee 0x1bac4828680822b 0x33bc0e642a98dda 0x1a5c03a818b021a) (w 0x1aec674868a8923 0x1dc2a582a90922 0x248409581290226 0x24340e64115822a)) (q (w 0x1a6c35280750316 0x152c08a82850d2e 0x1dc2a7807900ee 0x2e1203bc0770a8e) (w 0xc8c45a40798486 0x13843fe8c3e822b 0x277c123895c850b 0x314434e42a987be))) (q (q (w 0x2202248c6a70d5a 0x2d5440a898f03b2 0x186e12287e11082 0x222c25f89b91029) (w 0x20e44254639848a 0x2bdc54746e5848a 0x1dc67b86a7092a 0x90c062883a8ddf)) (q (w 0x19d412c8bec8e1f 0x1a742c88a9116c6 0x1ab435387470d52 0x1a5c55b84370872) (w 0x148c43a467580ee 0x10dc35686a70d4a 0x2d8c55b85c30b82 0x153467b86748eab)))) (q (q (q (w 0x18e233ac0770eaa 0x20ec059800b1a8e 0x91467b861b0552 0x1bbc03b84950cea) (w 0x19d654786a68c37 0x2762377c07719ee 0x190c24c8973143a 0x1a74171898112fa)) (q (w 0x1a6c35686a70e8e 0x186c37784370872 0x2ac4cd461b80ee 0x1dc34e46ef851a) (w 0x318c5f3800a8e8f 0xb5c0cc8cb08eab 0xb5c0c081ca8ef7 0x1a544d986a88f1f))) (q (q (w 0x1ae44d987228f3f 0x1f3603a89a08f7f 0x2c923e7c7490dd1 0x2b6c1d6829d0536) (w 0x7b454887730eca 0x279c2c987508fab 0x35b41d787d5086e 0x1a8c34b85df03da)) (q (w 0x1dc67b87470c36 0x156c284895e8e8f 0x138422f845b092e 0x1a7a284c439086e) (w 0x1f5621584330846 0x265a3a3c7470d4d 0x1fde35a87ed88d2 0xf2421385090229))))) (q (q (q (q (w 0x10cc3ea869f022b 0x3940598a8f0856 0x2b62284c6e30e92 0x276430283070362) (w 0xa7414d83f30c86 0x1a6a3fec7f90ea2 0x205e05988058e92 0xc2412e8bd507e1)) (q (w 0x15c414785c7060a 0x1f2409d899b0516 0xb74164482b89c2 0x17dc3b9809313b2) (w 0x116c3088643092e 0x1d64072800f194a 0xc8c41586e90f9e 0x205c3ea84270792))) (q (q (w 0x10cc21b84390d3e 0xe40048a8f0856 0x109c191882a8f9f 0x1a742ef87ce9057) (w 0x1d1c30d8a4d00ee 0x3a43f686b28e8f 0xeb41d787fc8f9f 0x42a1d6c4a3093e)) (q (w 0x45421147fd8166 0x10ac21987fd0fee 0x1fb435c4115875a 0x1dc07487cf022a) (w 0x1be208ac0d10bbe 0x1ff441545098a12 0xeb421584330d3e 0x1dc08a85090d46)))) (q (q (q (w 0x344004861b0bbe 0x3144db41158e8e 0x109c31886ee875b 0x1a7c06289df0faa) (w 0x2c547842b0866 0x30e30380c28a13 0x4544da85090d45 0x184400780c28a13)) (q (w 0x1ad46528a3b0216 0x2843ea8a8e8187 0x454284800b0152 0x142608f8ca2822b) (w 0x1a52303c11f0df1 0x2d0c37d461b8246 0x1d1e03b8cf68c63 0x45635586a7022a))) (q (q (w 0x2cb2202c40501fd 0xfd61f2831d07ea 0x1afa202c4050b6d 0x10cc24f84690f9a) (w 0x1efe65787bf1906 0x1a5a3e6c1a105ad 0x24243e68a4d0f7e 0x2dc194863a8f7f)) (q (w 0x1f364f989f5017a 0x11540c085210a25 0x2cec08682d70be6 0x22443e687390e56) (w 0x127c232846308c2 0x2dc1a0863a8f9f 0x1c8c4f989f5017a 0x119423184a30f9e)))))) (q (q (q (q (q (w 0x60451f4723893e 0x12d416b85f30f9f 0x1c1c38687090e22 0x127c44884610e46) (w 0xf641bd89f68e23 0xbb448b85e30aee 0x1c3469c8b8b168a 0x4d43e785b48e47)) (q (w 0x1c423e7c77b05ae 0x1d5401c86970ede 0x1c463df896f1212 0x1a523aac79f0d2d) (w 0x29343aa476f81b2 0x1efe25a87ce8f3f 0x1be437f86fb0e06 0x1f5c1478cfa8f9f))) (q (q (w 0x61466547ed83d6 0x223428785150c7a 0x1fde2a984b506ce 0x14c09a84050be1) (w 0x333434584058ef6 0x1014347482b88c2 0x101434448398e72 0x20ac41c87f70e4e)) (q (w 0x118c23287cf0fda 0x1a5c24f889108c2 0x3124367440580ee 0x1992367c42b096a) (w 0x333439784a10b22 0x10e421b85530d9e 0x1b3c3df86a48d9f 0x1a5c20286a90d46)))) (q (q (q (w 0x10163cf8711022a 0x1014367c5490229 0x1b92202c1150a8a 0xb6c0ce86971892) (w 0x1c8a202c405048a 0x10e43838709096a 0x127c2508433086e 0x2a388c4950fa2)) (q (w 0xf4c622470f8e1e 0x101620289b48e47 0x1bfe37f886d0e05 0x2ae418481ad0609) (w 0x172c2e484650e72 0x1bfe37f849f1122 0x168c0d884550595 0xa7425a8ae90a2a))) (q (q (w 0x333438187270536 0x1bcc6a887390dfe 0x1bfe24f84651122 0x1a6a39cc7490dc5) (w 0xfd440c479f81ca 0x1efe14e8c6487eb 0xc223e7c9150d49 0x199432085c11456)) (q (w 0x287443784a106e6 0x170621c843708ce 0x1a5a332c5450229 0x101429f47d198a6) (w 0x2ac45c44058d9e 0x1b3e0328b1e8157 0x2a3fbc8e11039 0x39c69446398c72))))) (q (q (q (q (w 0x1c44386482b8016 0x20ac21987930dea 0x101403b826b0e1e 0x3a43aa470d857a) (w 0x1f52386c4050e1a 0x205c3fb470f902e 0x1c3434b86ff0e1e 0x152408a855300ee)) (q (w 0x1ae237fc665022a 0x11a435f86b50f9a 0x127c251837908c6 0x1c363fe83f486f3) (w 0x34401c80e906f2 0x1fea1bcc4050016 0x28424f84610eae 0x1bfc2028379014e))) (q (q (w 0x42c04a845a86f3 0x30e35a80c308d2 0x9ac00580e90e1a 0x10dc219840501a2) (w 0x30a37fc3790872 0x28405480e70846 0x1014068826b0dfe 0x10e421b84330856)) (q (w 0x1ff440e40c386f2 0x20ea1bcc54901a2 0x10141bc80a70142 0x30e08a85490186) (w 0x1a5435284691229 0xf24054800b01d2 0x12fc061840510ce 0x30e08a85490a7e)))) (q (q (q (w 0x29e05380a90b19 0x30e3a386650185 0x1aaa1bcc4b510fd 0xf5c66944058186) (w 0x1bfe17086948ccb 0x109a386cb5516ed 0x1c521402d805a 0xc6c29b85ec8e1f)) (q (w 0x1c462d488a48bdb 0x91e12383df0b19 0x73a3a3c3550789 0x614098475583da) (w 0x67c34b47578c82 0x1f364e08834833f 0x48634a81210cf1 0x161a3eac2f11021))) (q (q (w 0x1fde2ec88631066 0x1bca40bc5230a25 0x1ac437586ed0faa 0x22ec1ee88ca8fab) (w 0x10042c5481d8886 0xd3420f458b87ee 0x27e04f80b09057 0x1b4a025c5810095)) (q (w 0x2bac397483398f6 0x9c01184269073 0x21a61d984ae804f 0x1a4a43ac0e508b5) (w 0x2cc3a4488180ca 0x224e69a86a09117 0x1c7c44cc0751519 0x47c37d48ab8db6)))))))))) (q (q (q (q (q (w 0x33dc35048b78e2a 0x22ee5cd87149173 0x2042470c36715e1 0x148c2898aeb0586) (w 0x241e57586a491cb 0x127c08f89390df9 0x1e6e3cd89029217 0x3945cd86bb05d2)) (q (w 0x345c575490388c2 0x151423089030e5e 0x12bc5f286969207 0x240c23f83b30a92) (w 0xc6c18e848a9207 0x246e1e48914922f 0xb8c3cd49319142 0x3943cd495381ca))) (q (q (w 0xb8c4aec4610f37 0x127c4bd8bfc92cb 0x1d641c7887a92f3 0x1bdc230897b91b2) (w 0x1bdc67b89651206 0x106a4b2c90312ca 0x2534449497d8966 0x26361e488749303)) (q (w 0x25ec4c0c1131301 0x220c69f868692f7 0x2594247898101ca 0x1eac34b49a19206) (w 0x11844bd89a09367 0x6a481c90312ca 0xe241c18215024a 0x13ec4dd401b8716)))) (q (q (q (w 0x240e48186ac92cb 0x1bec472c36711c9 0x46c33c497b8dfa 0x26d629186a69343) (w 0x107a4dbc2e9192d 0x1a9a4dcc34d131a 0x240c23086a511ca 0x11844a986fc91cb)) (q (w 0x254c35949bb9206 0x22d24e0c461136e 0x107c46483230966 0x152c43a86f90792) (w 0x270423f895d05c6 0x257647284611376 0x1c024ddc3bb095d 0x254e230895d12a6))) (q (q (w 0x10dc29685e11285 0xe9c49c8c1f1112 0x1bf437c86f709c2 0x1aac3cd82e305ca) (w 0x240c23089530a96 0x2634450452d91ca 0x1184564854b0bc3 0xf7c125495391ca)) (q (w 0x28944dc84ae92bb 0x14b423089530252 0x245c23085e08a5b 0x2394296854b1373) (w 0x120c28285d48a5b 0x26d4394450588fe 0xb8c2f48b910bd2 0x152c481846112f6))))) (q (q (q (w 0x20d417188c291cb 0x25ee2308ac90d66 0xd3439c81131859 0xf24211841f0166) (w 0x28943cd82e310ea 0xaf423089b712f6 0x1e6e230898c8e73 0x240c47287391371)) (q (w 0x153c0af47398a5a 0x13d419a857d0bb6 0x57e2828a250ebe 0x2c442c680a30ce5) (w 0x230c41a45058846 0x1aea339c4611592 0x1612461c2e915d6 0x1a92472c5d509a6))) (w 0x25ee2a584611736 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(13,8892326051758547902609),(19,118761685377159),(20,6899911046515666509959),(22,972895728220422279),(27,68726658179098),(37,75264598447100660375011507),(40,111612980969628),(44,623989487467870227298170077329),(45,8670987623277568041098),(59,16644579511),(60,968376736571383955),(61,562985691509047338),(68,1099011914909311159),(70,123158188392481),(79,116562393989269),(82,972895730300936330),(83,133605830647955),(85,116010826260627),(97,9150620989088540336225),(102,14362787991),(103,1080994218401956011),(105,224852074258438),(106,106115153797167),(118,12483518599),(120,8929093428670369226921),(121,118761684787223),(124,6641548528797816602764),(128,1013427024885424268),(138,9150666050926625734753),(142,4612231017211802476632),(144,85771571175457),(152,222104838832168),(160,544992186337779753),(166,30829527068746484547903494),(171,8929264569304701395113),(175,41377150566335502281676800138623418525),(176,599232499111769452597506064552),(185,5111783787408652625982233968566452),(189,32989308600349),(207,129205167022126),(218,58337496888945382551404692),(222,34456636605016344623243279),(233,481917599077490714),(253,33851841631294956146851856),(267,8855301948225745174700),(269,1080969475564880016),(270,8634112159971199967296),(282,4612194984015662809105),(283,34456525915544701164929030),(291,1094498968694874259),(295,1135033558256771143),(322,5111761502066551584113378206687280),(335,2361439976303886696488),(336,4427475312559356477480),(337,4427506839406015512616),(340,9150679558429120848019),(345,75264635255001721230229672),(346,136352328261814),(347,1116994424628732072),(348,136351858475181),(349,136352328261805),(360,10804912150),(373,15089729419808250069021),(377,14905532195049333653533),(378,37478951172067865624117276),(395,1085473625417711761),(396,216059672625224),(408,2170472869535577772188658445910034),(409,12027736550504988753992),(423,626472622245376600604285747350),(426,1135044011537080521),(430,139102986313901),(438,7181320203),(444,63229100089386),(451,435806883542358030672054009992),(470,968376736504135827),(473,132506252378321),(474,123709286916241),(481,139104932995265),(483,7121285486749355933850),(504,112434676561689027270869044),(506,8929260077797285707910),(511,139104933011676),(514,1117019163707097185),(524,62128917135374),(525,9298276039463033086162),(528,972895731106103367),(541,4427619445341766123592),(543,136903762043084),(549,9187577550176570228920),(550,1117016417008984224),(569,1837521980522823709),(571,14315218390085811142728),(572,11678261270),(583,138553499295900),(584,9298239982617259008032),(606,1139547611231772903),(608,134705611301043),(612,8486331036855090684078),(615,468430991934283823),(625,508966138433773641),(628,47832447057934),(633,1121528813870317752),(641,74962293209714411527602344),(642,616567590146562182669951115450),(644,105563586043937),(645,106114751733806),(662,623996742166760799660166586427),(663,33853944816841031007174696),(664,37480722275694266527842353),(671,12483674144),(672,20771540473459218341595872759017537576),(684,36574175444400737622622240),(693,8633913996085943459883),(694,14362787863),(709,1094498969097773234),(720,297140974715081595626671513649),(721,37480832969660159670714408),(722,112434676557185976996626482),(730,1139547061408858292),(732,623997043402050974995499638963),(733,1135043461982527668),(735,37783396461469490047844432),(736,20771641883031961279457467935647719456),(745,517972787932479526),(752,8486475169636828282939),(758,1139544861915750605),(763,213856219643910),(764,563016481592983602),(765,216055242899462),(766,213308745809960),(767,34456525915544702910005266),(768,222652312666118),(769,224851335921670),(770,224853617901608),(771,1035933474257379361),(772,3173083187703512645638),(773,218256548134952),(774,216057524879400),(775,3187043),(776,213310893555784),(777,3187015),(778,1139547611231617208),(779,3186983),(781,85768417058849),(782,3186987),(783,702630269467648060),(786,9335174029561080512725),(788,3186995),(789,17531416866987303042629638),(791,3350835),(792,1053947871424413722),(794,37478951172067315868303388),(796,5111781311830436381587432015020166),(797,3099395317538511470598),(798,218258695880776),(799,3285347),(800,222656742391880),(801,224306009833544),(802,1824024375511933004),(803,34457559077345613054541842),(806,136902151184556),(808,47834259341382),(809,1121531013698519208),(810,58830785011792),(818,34759827421229969580310534),(820,9150593984536695742522),(824,2515315931222764106895402796941352),(825,5111783786803820740777539338739772),(826,131947905613856),(827,292766415130460189),(866,1080969473349263407),(869,1053874751619325966),(870,9150639005139001606187),(871,6510166033),(874,9150593984536427307062),(882,73450729886136376067539078),(887,8929174493463661822102),(895,85766269542459),(902,76171477315281164759916679),(903,1089989317391147143),(904,616567590663134072626495529160),(913,517972787932618802),(923,9150675058121249792105),(924,623995230197807023581041762363),(926,8264925050529462878257),(927,62128917135430),(928,14832836817),(929,1135039063197352060),(930,9150621011627119288416),(931,76171514204273410609610896),(932,3959685142),(933,9150422796067836272662),(934,102816283328594),(935,123157785346075),(936,544999334170386520),(937,126456320278555),(938,508942495175196686),(939,264944558653512673008560726056),(940,3959685134),(941,463901001410535466),(942,37480722275684918531293224),(943,8523368657785053659340),(944,842199521751687182),(945,12550750235),(946,508942495779250208),(947,8855139778499468304443),(948,101167351095319),(949,481917598943272974),(950,123154966519841),(951,1277979),(952,4464621021529240969264),(953,36574175444396339576045600),(954,1094477524124123270),(955,544971292731129894),(956,562985691509096496),(957,842273746907775115),(958,508963388580306958),(959,544997684566941737),(960,118211527385238),(961,126457864577158),(962,56630687907854),(963,139104596893867),(964,562985691509096480),(965,220455571390504),(966,842269349062525062),(967,842257795935232038),(968,1085491219751575712),(969,102814874558598),(970,74961887327305443485302984),(971,3099395317540793450536),(972,139103322218696),(973,14832787515),(974,106114617548960),(975,1523739),(976,9150593972441799458873),(977,8634085096041432768608),(978,106114953126063),(979,869297544769192109),(980,102816283852946),(981,132504104665263),(982,102816619585650),(983,1139547611231699122),(984,94018647244934),(985,842273747645841542),(986,1139543211977187537),(987,9335174030110500782264),(988,1139547611231748312),(989,132504104575136),(990,5369282607),(991,544971291791458321),(992,1089997560506671187),(993,8486340029205837258813),(994,1089976668779077696),(995,9298212941231439749181),(996,544997684231585830),(997,1035913683047768091),(998,623997044361407791259945992392),(999,15704227922),(1000,11677425696),(1001,481918149437284378),(1002,623994323982922518094483562554),(1003,292764765259038737),(1004,1089973926376145066),(1005,102816619380883),(1006,102816753819802),(1007,98967926169768),(1008,1859759),(1009,1918659564040838266886),(1010,32340684347767820887670790),(1011,481917598876090382),(1012,9150639008432972570679),(1013,136343804387383),(1014,824194469091082257),(1015,972895731106144394),(1016,563016481593065532),(1017,463924642386993199),(1018,563013732344274973),(1019,75264635376617605148704950),(1020,544997684231733304),(1021,1139531660124684344),(1022,10133700634),(1023,1035925232752582790),(1024,1117027414004408500),(1025,517946946456313882),(1026,12482510870),(1027,1103514961828012178),(1028,16980344941),(1029,463901551636135983),(1030,138548934877277),(1031,4612194984015730008111),(1032,563012083009683516),(1033,102816282927131),(1034,9298276039463032750258),(1035,563012083009536042),(1036,1035946125889290374),(1037,563012083009585200),(1038,75264598474121708652110024),(1039,118211594215559),(1040,995413729243398294),(1041,134704738697416),(1042,134704738697353),(1043,123709622509772),(1044,136904298930380),(1045,972895731106586825),(1046,121510196502728),(1047,9298280542513307254996),(1048,11476009007),(1049,1116998272918487097),(1050,9187577558973267247304),(1051,1121515066820534441),(1052,1135035757280067610),(1053,8486326530506415587462),(1054,8855306449626147848336),(1055,17833685210871661313736710),(1056,134156727500975),(1057,1116994424628740273),(1058,1116998822675251360),(1059,7181402141),(1060,601675432936124829964601581606),(1061,1094477526070509718),(1062,123709555318944),(1063,76473561182725834091962540),(1064,1013426478418329745),(1065,1094477526070542490),(1066,623996742129952887595940380728),(1067,1974499),(1068,123709823721632),(1069,1139547611231781084),(1070,126447528566823),(1071,133605831188693),(1072,1121530462063894697),(1073,136905573990569),(1074,8154384215269987958920),(1075,1094498968359362743),(1076,1085491219751665824),(1077,1013430876196315281),(1078,563016481593032760),(1079,68725986967626),(1080,378343605217148934),(1081,562985691307573277),(1082,6174687291),(1083,1080987620124303517),(1084,563012083009732682),(1085,6174621755),(1086,3210107309380807507974),(1087,7181451306),(1088,138548129792015),(1089,2147696657),(1090,32437740740630),(1091,10470162465),(1092,62129655578721),(1093,10133921824),(1094,66526963638304),(1095,563003285641101341),(1096,68725987016736),(1097,15033565217),(1098,869291496448458889),(1099,76170628643448889009602715),(1100,56628540211247),(1101,118761685926023),(1102,36573880323514957748928556),(1103,1049444827861950624),(1104,1035946675981140168),(1105,1035946125889699929),(1106,75264635363109005894017224),(1107,1121520017039089872),(1108,623996742240588306150480822446),(1109,8634112154473037430831),(1110,112434676561689027271131220),(1111,47832447057946),(1112,130307229155533),(1113,136901614297260),(1114,544997684231815238),(1115,1053965470992777249),(1116,15033958433),(1117,1053965464550211643),(1118,9187564034979104710865),(1119,75264598406563314047271062),(1120,58827831918639),(1121,70727916394607339150729242),(1122,76171477310785256679997496),(1123,73753440677124285508771914),(1124,9298276039463033012434),(1125,9187514500331140169928),(1126,5369315345),(1127,3210107308831051759622),(1128,391858802347540486),(1129,9187451427388851503174),(1130,47832514355250),(1131,8486515702034347999432),(1132,68725986951200),(1133,128106058088617),(1134,1053945129088696492),(1135,1121530462130938039),(1136,58830046584861),(1137,842270997323333770),(1138,75264635376620353927921863),(1139,1135043453593067613),(1140,47832447057949),(1141,1094498968627724434),(1142,1842040971433844776),(1143,68726724976669),(1144,3210111812980367835146),(1145,8389484573),(1146,14564352151),(1147,1099011914909532372),(1148,4206335084793312657414),(1149,1085491220019650705),(1150,123708816728209),(1151,4169356019461108891663),(1152,97311141593120),(1153,9298253520365049020475),(1154,7584178193),(1155,15704227866),(1156,133603213631642),(1157,1080969470195499096),(1158,12953321521),(1159,1946370065),(1160,517959591913914374),(1161,12953321529),(1162,7181402194),(1163,138553499295945),(1164,869293696008650897),(1165,14160846940),(1166,106115154313361),(1167,139102986608851),(1168,123158255820974),(1169,391859352103346194),(1170,309517956997911143298609086504),(1171,56630687957006),(1172,563012083009781840),(1173,1139547609688015048),(1174,118761684885527),(1175,8389279773),(1176,8486475169636828405852),(1177,12549775387),(1178,118211594018951),(1179,901257829432717505183217172523),(1180,62128917282904),(1181,63229167231079),(1182,139103053611165),(1183,14160724042),(1184,15053101672080754696236),(1185,544999334170198057),(1186,563013732679901276),(1187,118761685827667),(1188,1089989871509602502),(1189,1099011911687307290),(1190,132504104468625),(1191,8194969976183617383572034726232103),(1192,1139544311555875029),(1193,623995230197807023578625843259),(1194,6241755206),(1195,1842016232757452818),(1196,1378133375638200343),(1197,134156727894099),(1198,73450176591902205642440883),(1199,2515318406498379772374779905572936),(1200,118207567044679),(1201,58830449516621),(1202,1121528812863414441),(1203,4612231017211802509404),(1204,623996742166819354150025224366),(1205,98410049232918),(1206,102815746990219),(1207,129205166907531),(1208,1121528813467697312),(1209,562985691509030944),(1210,3210111812430679171090),(1211,56630755123282),(1212,37783396411922745173442592),(1213,15503958075),(1214,9298276039462697451619),(1215,1139543762806513837),(1216,132506185113633),(1217,68727060889677),(1218,1085491220020125856),(1219,133055337078985),(1220,1089998117913944265),(1221,134704335314994),(1222,14160724027),(1223,1094477526137757862),(1224,32038452888361113923944458),(1225,32038452901873012317683722),(1226,972895730502123655),(1227,62128917282848),(1228,136902151168176),(1229,8929061901822569136274),(1230,12550594707),(1231,136905572950073),(1232,9664208929),(1233,9298280542513307295960),(1234,9298280542513911234761),(1235,9298280542513239957673),(1236,139103993299117),(1237,626472924366146514227314466984),(1238,139104932823221),(1239,139103993299149),(1240,1090000867967975594),(1241,132504104665134),(1243,1094443435102265373),(1245,1013428676904353937),(1246,3173083187703512686602),(1247,1139547611231748280),(1249,842273747646120104),(1250,63228831531095),(1251,8892393620597372199057),(1252,1121529911972421813),(1253,139104933011692),(1254,139104597450925),(1255,73450729886136926427529384),(1256,76473745663680668939780273),(1257,139104597401773),(1258,1139539913442230472),(1259,1008927826257715356),(1260,1842034374364004401),(1261,1892464),(1262,136902151168160),(1263,1094493471136735379),(1264,34457669766817254566592530),(1265,47832715681824),(1266,1094477525197996179),(1267,307045703955184262902547415072),(1268,463924643125338182),(1269,481939041164943371),(1270,133055471313042),(1271,139104395952333),(1272,76473708765688922161709228),(1273,63227824889878),(1274,63227824889926),(1276,136902151078048),(1277,1139547609419415733),(1278,1139547610023592096),(1279,139104530170037),(1280,132504104632497),(1282,1139544862251368625),(1283,1135041812513890484),(1284,76171514204247570341306537),(1285,37783396502006285545832488),(1286,50583038287901),(1287,1925232),(1288,614085966415816481548637372512),(1289,32038674276311596202786826),(1290,68010231737541454230691894),(1291,37783396483989687744757812),(1292,1094477525802123432),(1293,224854087524358),(1294,563016478237302816),(1295,563000535318700064),(1296,1747432393037717551),(1297,27179311110),(1298,123709890822301),(1299,1013428677374443677),(1300,13429788193594314203180),(1301,1819489987075645487),(1302,9298276039463033053394),(1303,133603213615274),(1304,106114483224721),(1305,133603213394067),(1306,1121529913046163637),(1308,12550750355),(1309,2147721230),(1310,91812442529806),(1312,130299711848496),(1314,8966135548799832473746),(1315,130304208887976),(1316,563013732276863021),(1317,18438037404183536125165574),(1318,102816082509963),(1319,4612194960923368357905),(1320,164378196393990),(1321,31131758528153741401669642),(1322,1139544861177446556),(1323,8855274904080005603375),(1324,517946396499173414),(1325,132504104665261),(1326,128107534688406),(1327,13060772240176380764199),(1328,26391433494545),(1329,9335169523211398766746),(1331,508942495175229454),(1332,8486511180284925698087),(1333,4611951761045328355370),(1334,139102986543277),(1335,563013732679901244),(1337,522480785875066930),(1338,9335174031210079281335),(1339,1139547611231772898),(1340,1139544861915381928),(1341,17531121683048928624328710),(1342,123151477047328),(1343,105560699953194),(1344,62129387085872),(1347,463901001343385614),(1348,1080966175620202523),(1349,3154378774),(1350,463901001410535438),(1351,62128917250080),(1352,508942496047685664),(1353,133055739748507),(1354,4612194960922563051549),(1355,9596829722),(1356,563012083009323025),(1358,842272098110234792),(1359,9298276039463032791218),(1360,121510397894802),(1361,1139544861848199306),(1362,102816753819818),(1363,833262149740863630),(1364,131957100691503),(1366,7181303878),(1367,7181303822),(1369,8966153565944704819334),(1370,968374537145409671),(1374,9298172441827256565916),(1375,101716906614955),(1376,8486321992267675230262),(1377,1139544862251368620),(1378,76473561182699992212930731),(1379,76473413397078220452782240),(1380,138553297805468),(1382,1121502421899878560),(1384,972895731106365586),(1385,139104060317896),(1386,1080992019110371495),(1387,9187577558973266985127),(1388,544997684567400496),(1389,4464621031976145002543),(1390,810745250980831265),(1391,9187564045973885362352),(1392,139104932954293),(1393,136902151110825),(1394,1085491220020134100),(1395,139104597319880),(1396,486447590205251631),(1397,7181402138),(1398,132505379938449),(1399,73148498561854702704287944),(1400,50582501416989),(1401,517964540521439261),(1402,1121523865061171383),(1405,134704335896755),(1406,131955691233424),(1407,138554169589835),(1408,1103483076057931942),(1409,7932924208295196156042),(1410,1049465171511795922),(1411,106115221586095),(1412,106115221545133),(1413,8929061902373466046630),(1414,824257699600760999),(1415,106114483224622),(1416,1121514518809747640),(1417,1044958273215070297),(1418,1139472834373484592),(1419,33853944816841031007215656),(1420,1080963972637270070),(1421,1013428127618662560),(1422,68009899714159784504950952),(1424,1116998822675218605),(1425,73146875099735434166681735),(1427,517972787999858726),(1428,106115154485424),(1429,224308023345251),(1431,101167351849095),(1432,75264635363083714307678358),(1433,9150598488137800417440),(1434,14462490573459618586630),(1436,134702255218834),(1438,1008885488952279121),(1439,4612231017210392829981),(1440,9150639029324163661929),(1441,7181320218),(1443,9150688575523980214422),(1444,842259452384067718),(1445,56524108186546687029100686),(1446,616566985831122729758635704488),(1447,9187568552321285021865),(1448,1053945129424298158),(1449,132504104657065),(1451,139104395952301),(1453,623996742166819330510323900585),(1454,1139547061408899245),(1455,1013431426757615773),(1456,73450729886136926427553966),(1458,9298249016208954138736),(1459,9150404784419448447030),(1460,136902151102633),(1461,74055672541911589020131474),(1462,544999334170386488),(1463,6715403041492127555638),(1464,7121285486199533084817),(1465,133603213631658),(1466,1121523863517585497),(1467,1094477526137757831),(1468,139104530211029),(1470,626472622319213125292392915116),(1471,136903225057464),(1472,6899906541816393212043),(1474,968375087236792467),(1475,623996742129952889802278699058),(1476,9298280542513306992820),(1478,2535600817008984088945030200721448),(1479,517946396499173398),(1480,128651249983597),(1481,1859630),(1482,3959685137),(1483,102816082665619),(1484,11409768506),(1485,7181402171),(1487,1974318),(1488,100061397057586),(1489,117659958444082),(1490,14361747479),(1491,117659958247438),(1492,9150620988537844391975),(1493,4966629423),(1494,56630687907887),(1495,47832514355238),(1496,151044402599570505968350543878),(1497,106114684551225),(1498,1139544311555645621),(1499,1094503914618151085),(1500,265742617134940179),(1501,1819518574713471015),(1502,1121502422369714342),(1503,3221610534),(1504,1053968762481016846),(1505,544971292731113504),(1507,869297544769233071),(1508,106114617442449),(1509,6862837367097575030831),(1510,1099011913835569335),(1511,972895731106341011),(1515,1837537373954220104),(1516,222109000056931),(1517,37783396502000237560561704),(1518,15053088161831360036940),(1519,1925166),(1520,10847144907794660253719),(1521,1842038771873669164),(1522,10805010479),(1524,1892398),(1525,468430992672481327),(1527,1094498966614499475),(1528,309521583996843517607345029160),(1529,12470512453119216607250),(1530,213858971246598),(1531,1121530463808970936),(1532,10133700622),(1533,563012083009732650),(1535,1013428674152865937),(1536,91812912316438),(1537,1121529912375124149),(1538,563003285104230429),(1539,213858702778378),(1540,32989308665885),(1541,138550948364315),(1542,53331817357341),(1543,162181455118376),(1545,108807751488354105707266086),(1546,2029376059480614297610),(1547,2029367053930761338907),(1548,136189122091238943172161781766),(1549,16624648692778191305195530),(1550,2176950012070290743302),(1552,136902151151776),(1553,1121502421631434912),(1554,68727262158908),(1555,481918149437308975),(1556,101708516966422),(1558,1121520016233332893),(1559,222654258888719),(1560,265738769448411174),(1561,950361788171845811),(1562,139104530170069),(1563,1139534415280013472),(1564,1089998668676251814),(1565,1094443435437817915),(1566,224854087524367),(1568,623997044361407791257462661287),(1569,139104060121269),(1571,1139547611231355037),(1572,10133823520),(1573,517972787932512298),(1574,297139463151911136130586968102),(1575,33853944816850376856051752),(1576,4612194960923368480800),(1577,3959808032),(1578,2398310943704054120463),(1580,1121520017038999712),(1581,101167352037399),(1582,1053939631262097546),(1583,3221610538),(1584,869293695404605585),(1585,102816082534539),(1587,292764215100571665),(1588,463924643527843887),(1589,14314966166514163875880),(1590,9187573052623585460403),(1591,11677204502),(1592,131951059804241),(1593,869297544769151130),(1594,995398333932773533),(1595,2147663889),(1596,136351656190009),(1597,136352327213111),(1598,9335174031210079502548),(1599,436899747228770336),(1602,35737282363409),(1603,74960116079503923604742176),(1604,1134986277444886544),(1605,9298239962829606625341),(1606,131951865233435),(1607,200662080110598),(1608,25390246441301327309316143),(1609,6789226060323517489166),(1610,136904768684089),(1612,32038674240282247750041606),(1613,562985691509022752),(1614,55313890563351764820819982),(1615,128652524740624),(1616,3099395317539115450374),(1618,53331481591834),(1621,5903611203607747166289),(1622,10470252679),(1625,37782510950181813489213480),(1626,9298275991627162460221),(1627,102266795638811),(1628,1139547609419653304),(1629,19647073944799953952104458),(1630,4464621008333423632416),(1631,1053944577855856698),(1632,37480722073013039694938140),(1634,770172164820566063),(1635,517964539514535942),(1636,133603213615258),(1638,1135035756072149085),(1639,9335147005764091469994),(1640,1121529913448792245),(1642,4243233079294842822703),(1643,32437740740622),(1644,74962256307231153843945528),(1646,85771571437601),(1647,1139544862251368629),(1649,8855491099955487432747),(1653,53330273607702),(1654,563012082338103325),(1656,74962256266689966742175888),(1657,1139544312495554741),(1658,106115154485408),(1659,12885696545),(1660,12482633760),(1663,8634085101539662078048),(1665,10469777441),(1666,8929287110393790283914),(1667,1080990361923018823),(1668,3154378781),(1669,10469367840),(1670,3154378778),(1671,10402258976),(1672,106114483200145),(1673,79171347513376),(1679,138548129570848),(1680,7121285486749557317782),(1681,10402136078),(1683,12483526683),(1685,1121502421430018193),(1688,1134992876326215712),(1689,131947905646624),(1690,9664471073),(1691,131947905646680),(1693,869295894763380881),(1694,4612231017211802509372),(1695,132504104444049),(1696,1925222),(1697,8486470663287348846742),(1700,85771571126304),(1704,9298212957725321977899),(1707,9335174031210079256727),(1708,8486371569801828384942),(1709,14905478146905801613352),(1710,132504104591520),(1712,8855504605810728960144),(1713,132504104468526),(1714,12953518129),(1716,106114953125934),(1718,544997684231667760),(1720,563012083009314833),(1721,7932928714643803816070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16142c382af12b9 0x19ca46fc8df0bb2 0x19ce23080e51186 0x3b432681b50625) (w 0xaac1ef80c90162 0x12bc5bf85050f02 0x16ac3398129144a 0xaf425f885f11be)) (q (w 0x240c4bd852d0e72 0x6d60948c2c8163 0x22942ea8ac906ae 0x193402d80f88a0b) (w 0x15f4064800501da 0x1e04155841f07be 0x28942578b7f069a 0x14142d589530252))) (q (q (w 0x1ce448182bd0162 0x2b3202dc97b0a5a 0x1782058c2b1106e 0x11844bd805b122e) (w 0x1004472841e80b7 0x16c35640ed87ee 0x14b655a869680b7 0x1a522d5c1170d29)) (q (w 0x16c2308b5f136e 0x19ce48588ba8bc3 0x19ca39cccff0e2d 0x10ac230854b0a8e) (w 0x1612339c5e100b6 0xd9c2f3858f127e 0x20de37b871505c6 0x1a942c7895b1229)))) (q (q (q (w 0x12fc41b82e3184a 0x11842f086730d3a 0x11842a28d368ce7 0x19cc35088378856) (w 0x2b32339c05b0bc2 0x118443d48c38402 0x1ca2481c71506ce 0x254e49c890b9736)) (q (w 0x118400d8893093d 0x25ee5b4813892b7 0x10ac230895b12a5 0x240c1fd848b091e) (w 0x19ce339805b0bc2 0x2f7a2f0c5e10d41 0x20dc2f0490381aa 0x21e202dc67300b6))) (q (q (w 0x19ce35285e186ce 0x1a8241bccf7093d 0x16c35649539a6e 0x246e48d88c880b7) (w 0x1aea4adc72f097e 0x108a4dac915141a 0x26d4445c3c91116 0x44c4dd8886936f)) (q (w 0x12143cc8461136e 0x1cfc35b49b780b6 0x107c06d83230d7a 0xd9c4da83c915d6) (w 0x1bdc08b86b68e7f 0x28c2c645098a12 0x31ba4dcc423148a 0xf2421180b30a92))))) (q (q (q (q (w 0x22ea4e0c46110ea 0x27044db846119ee 0x118469988ba9383 0x26de4e089b71172) (w 0x1174250838f0eb1 0x27de07288bb1383 0x1184072888b08b5 0x280e24286a09117)) (q (w 0x26524ebc31b13ad 0x283435b4995818e 0x118445083c90f32 0xf245068694946f) (w 0x44c257834d083e 0x11842a58a3713ae 0x280c44589b700b6 0x7b418149b780b6))) (q (q (w 0x222c67b89b6946f 0x161c13f87f69117 0x1e6427a8a5d097e 0x26de2d385d50c2a) (w 0x27da212c8e50849 0x1e6452a48e59a06 0x16c2a384bf12a2 0x275c5f2879093ef)) (q (w 0x27de2a4869713ee 0x22ea51fc73f0e29 0x16c3cc846111ca 0x21044ae85849177) (w 0x322420c54f097e 0x108c44d85890146 0x239603a81108147 0x290e059895d81ca)))) (q (q (q (w 0x161c25f8335084e 0x1a5c05183df0496 0x28e66f82bd1082 0x1614125c75f097d) (w 0x28a420c31d0636 0x16c4fb88bb00ee 0x1e6c42040a39116 0x28e051805b127a)) (q (w 0x1e6e28188db0add 0x17ac56988419402 0x222c02d80a30b5e 0x12fc4c689b89177) (w 0x236e15e84610a8e 0x82c2b7898d1609 0x22ec4eb83b30272 0x118446d854716a6))) (q (q (w 0x16bc2f585ad1116 0x1aea45dc05b0146 0x2cc51f873f19d6 0xf244da473f8846) (w 0x16c23087990e7e 0x92c4dc473f9176 0xc6c15e824b931a 0x222c230873f00ee)) (q (w 0x1cfe02d80a30b5a 0x16b415e84610495 0x28c02d873f0912 0x82e105856e8147) (w 0x28e44580770145 0x108a125c12b1375 0x28c2a686971486 0x224a051c461131a)))))) (q (q (q (q (q (w 0x1a8239fc1131792 0x33cc42281131a66 0x236e0928bc89177 0x107a4c6cb950d0d) (w 0x13d4269832107ee 0x274c4e584bf0712 0x218c46f82af0272 0x28c2d386150baa)) (q (w 0x28e02d82bd1116 0x113a269c4410f31 0x28c26983fb13ae 0x222e02d8a0300b6) (w 0x222c2158461106d 0x48c35e48378146 0x48e24f89390dfa 0x34da3b3c7670df9))) (q (q (w 0x31e4184488b8856 0x82e29e820a91bf 0x16c05184d30d41 0x11844c0849e936b) (w 0x26d405184950856 0x10ac2308d37106e 0x295241bc9b50146 0x110c02d85a707f6)) (q (w 0x16c49e80a3106e 0x16e0518837088a 0x22a2051c76f08b5 0x28a222c089048a) (w 0x11842a388a10792 0x245438f40a39592 0x31e450a8275028a 0x245437d476f88c2)))) (q (q (q (w 0x34416a821f0ede 0x1aca3b7c46108b6 0x26d637d8837908e 0xc124dcc5ab0d39) (w 0x1dbc4da8c790b56 0x15241e48697088a 0x1a6c2a384bf1192 0x118405183fb0926)) (q (w 0x1b8a051c48f00b6 0x31e418245ab8faa 0x1bf440886fa8edf 0x32d23eac76f0e06) (w 0x26ee6458a15197a 0x1f5623087d5136a 0x2c0d182bb00f1 0x2dcc16a8cad009e))) (q (q (w 0x1a5c24987d5048a 0x118402d85ab0a9e 0x28e4dc848f0146 0x3643eac9150d75) (w 0x12fc46483c908b6 0x231a051c4610146 0xd9c4a289150b1e 0x107c26b88a0918f)) (q (w 0x28c1fb885f087a 0x1a6a051c48f1592 0xfdc46b49d380b6 0x212c01686e491af) (w 0x1dbe4dd876e805b 0x116a4ddc1130d3a 0x147442989f781a2 0x1a5c23089bb088a))))) (q (q (q (q (w 0xf2424784930a9a 0x274c2a284a51142 0x123c051854b11ae 0x20cc3fc49bb9592) (w 0x1dbc38086fd0df2 0x235c4dd8abc8edf 0x28c564848f0a96 0x23d4656883a9377)) (q (w 0x22a428e858910a6 0x10ac3b78245088a 0x153434b85451376 0x152c46b849313a6) (w 0x28e564848f0146 0x1dbe36181170e05 0x1f52051c9b90145 0x20ee69887d5925e))) (q (q (w 0x227c2b748538226 0x221c41d489f8a06 0xf24429889f042a 0x124c46483830712) (w 0x151c42b869711ae 0x28c56484610a92 0x135c20d4215891e 0x106e1fb843d083e)) (q (w 0x1cba339c6730d4d 0x19ca429c6c3108e 0x1f541e488c90966 0x123c230841b10a6) (w 0xf243ea895a8837 0x106c25f88d71192 0x123c5648461042a 0x190417985e8842b)))) (q (q (q (w 0x13b42ce859b1416 0x172c2e486b909d6 0x1a9c23089130ff2 0x44c68542f38856) (w 0x1aac17986ac8837 0x1a5c1b8841b157a 0x235c24784930a9a 0x28c2478ac90a8a)) (q (w 0x1cba051c2150a96 0x20ec34b42159262 0x44c46583c90a92 0x118440e8abd0a8e) (w 0x28c24784431592 0x1af454c867a85e7 0x2a44353441b8d76 0x1bea275c69505e2))) (q (q (w 0x34c427586b311e6 0x44c179854f0d2e 0x16043d485aa89d7 0x232c1ef8443106a) (w 0x2b2402d846109d6 0x13ae179848f0146 0x3b622180ed0e21 0x106a276c1131a11)) (q (w 0x13b435e867b03de 0x157a20dc1131a62 0x1a5a276c3ab03de 0x106e095854f0836) (w 0x232c1e487d50e85 0x2af4275812b0836 0x2b2423082f301da 0x3b624780a30886))))))) (q (q (q (q (q (q (w 0x3b2179c075150d 0x51433f441b8a8a 0x2a1c36944eb8d12 0x238a2cec0750df2) (w 0x24bc37945ab8342 0x147c02d85ab0d62 0x106c41a85810afa 0xf7c41684930712)) (q (w 0x152c46588d70792 0x123c051844301da 0x90454e40a39592 0x3d463a82d701db) (w 0x123e1b386ce8837 0x1dd2249cbcf15a1 0x3b416a45ab98c6 0x1e4c2d540ed85ae))) (q (q (w 0xe6c1e484208b57 0x191a320c367122a 0x190439685c1086e 0xe7c059810d01be) (w 0x1284545842b068e 0x1d42b88407093e 0x191e49f84228b83 0x5760ae80c71095)) (q (w 0x2dcc484804f1691 0x1f3a367c15d0ce7 0x12fc46487438792 0x1f3e25f885f08c2) (w 0x2dac16a47d58a8e 0x225c2ea89091466 0x110c51283b309f2 0x245438a481d8906)))) (q (q (q (w 0x22ac0218cba905b 0x21bc22d8a8b0db6 0x228450f83c9122a 0x20ee24f842b042a) (w 0x31bc1b380b30c8d 0x127c41d842b0df6 0x1b5a41dc6970d42 0x20ea429c7131132)) (q (w 0x274c40e891708c2 0x12fc42f80a30faa 0x207445c85490a8e 0x217c05187d513a6) (w 0x22fa41dc547097e 0x31c339489791ea 0x9144338897005a 0x1f542a489d31076))) (q (q (w 0x1f562a384bf0146 0x151c25f885f1235 0x20ee02d84610dd6 0x2a7a44bca1911b9) (w 0xc4c1888211056e 0x1d8422d42118252 0x1e6c0ef869700ea 0x245c24583830712)) (q (w 0x217c46483c90422 0x20ec2a384bf12d2 0x28c3ea854908c2 0x110c09488688423) (w 0x122c00d8bca856f 0x1a5c1b382b70dce 0x190434547618dd6 0x2a2c21583a90166))))) (q (q (q (q (w 0x224c350849f0942 0x118434b864180ea 0x1d8440e848b0036 0x15242a384bf10be) (w 0x1f54051821100b6 0x84620d83128037 0x11fc2418b5f0ebd 0xf244be85e08837)) (q (w 0x1bac37986ed122a 0x160c3a6448b88c2 0x106c2c1c3c908c2 0xb5c36288308837) (w 0x1e3a3b0c0f5024e 0x137409d80a501d2 0x12bc1da83570d8a 0x11fc2a786970ec2))) (q (q (w 0x2d7c51283350836 0x1c544638716814b 0x231c37e441b8e3a 0x1cd23b0c7030df6) (w 0x1d8467b89970b82 0x153c23086970836 0x28c00d848b014a 0x110c0af40a580b6)) (q (w 0x1bb20afc47f0906 0x122e37586f30bc2 0x29f226bc4d7083d 0x3a42e0c0f90226) (w 0x28ca3b0c42b0016 0x57c230876101ce 0x1d8621f838b1392 0x3d4042808d1a19)))) (q (q (q (w 0x7434b85c101a2 0x1c19c89350852 0x10fc3a0838b0ec2 0x122c4e484d70856) (w 0x2940af854f0966 0x118402d801b0146 0xce623089f6810b 0x2121c5c7390e39)) (q (w 0x6c259848b0b06 0x1b1462f408580b6 0x135e2c087f68917 0x1e4c51982d515a2) (w 0x135c16a45838d36 0x160c44d83c90672 0xce634d86cf0d36 0x254a26bc7930ee9))) (q (q (w 0x57c23085838856 0x16c05280850672 0x1bb2042c01b0146 0x29637586f3118e) (w 0xc443c987dd1089 0x12bc15c8b1c8673 0xc440ba847f16be 0x4a403b854f0626)) (q (w 0x494689841a8b83 0x29433983390226 0x118402d801b0b82 0x225a19cc0a3010a) (w 0xc4c18881750572 0x68c15c8c728837 0x57420d80f505ae 0x153c0528339000a)))))) (q (q (q (q (q (w 0x6c051805b08c2 0x1e744fc40a5810a 0xce65b480ed01ea 0x3e420dc1250c81) (w 0x28cc16a80490482 0x1a5c3c984d705ae 0x3e6230841a8093 0x241c0688c5d05ad)) (q (w 0x12400280f90626 0xce4024c69708c2 0x214052815f0d36 0x1f3c042c0a300b6) (w 0x1fdc2c0874c814b 0x12fc2d5889b0792 0x163207cc44308c2 0x3e42a843398926))) (q (q (w 0x214052805b0d36 0x19ca07cc0a30036 0x110c51280f9132a 0x28c02d80a50d36) (w 0xc4c3d2855081f3 0x1a6c51a80f90252 0x29402d80a30036 0x20d207cc085097e)) (q (w 0x1a9a20dc8a10b02 0x32440c44d7918e 0x170669b87148b57 0x135c39a89390e39) (w 0x236226bc42b0b82 0x1ca445b85c1874e 0x8541e4882d122a 0x3e448b84d71142)))) (q (q (q (w 0x6e230801b010a 0x1cd438e811f132d 0x3d418942158e06 0x2da43d2821089af) (w 0x28d407c801b0092 0x12fc051805b0d36 0x153400dc0a5010a 0x2162a2801a8093)) (q (w 0x1a22052c1ed11bd 0xe741da8d6d0236 0x7b40528113095e 0x1d43aa40f98d4e) (w 0x3e607c87331752 0x3e2108c2971091 0x116a07ccb5f08fe 0x107c32b83c91446))) (q (q (w 0x1334191832f0976 0x1b4c27081450f92 0x3e437e86f90e02 0x2d7c283857108c2) (w 0x124042854b0d2e 0x210a07cc0a30036 0x92c1898311107a 0x2d7c51280f90252)) (q (w 0x3e604280a30092 0x277c4ca87930c71 0x3e42a58b5f144a 0x3e64e9801b0146) (w 0x18e61fb83fb1141 0x1a64320c85d04e9 0x202a39ccc790d9f 0x1ce437c86d31066))))) (q (q (q (q (w 0x26c1b482368e73 0x1e4c22d845d001a 0x15c417682d501a2 0x33dc38b4237843e) (w 0x8dc181830503da 0x1ce410a869d18f2 0x28c02d84610d2e 0x3e42a5804913a6)) (q (w 0x214a10ac0850036 0x4943538d330e7a 0x99c4a542378226 0xb54422831101a2) (w 0x211239cc46118ea 0x118439c8241046e 0x28c04282150d2e 0x6c2a5804913a6))) (q (q (w 0x14745b9408581f2 0x245c31c8445042b 0x2f3211bc01b0a96 0x212222c3f70802) (w 0x274c02480f9046e 0x3e608d810e810b 0xb5428e804b15a1 0x110c07a82d71466)) (q (w 0x734409845a8097 0x175420f83c90b02 0xd5c1a686c500ea 0x11840258c2d076a) (w 0x1a5c2218a2508fe 0x2144e980490a8a 0x220a025c0a30036 0x130416942378236)))) (q (q (q (w 0xdbc0dd81b30a3e 0xc4c6168505163a 0x4a415b80b112de 0x6c4e980490096) (w 0x28c0af848308fe 0x1a02024c0850886 0x12e08981270fda 0x1e0434080b301f1)) (q (w 0x12c61640f9876a 0x289423f86e301f2 0x6c2a6869700ea 0x16c04280490146) (w 0x2bd41ab8c2c8097 0x19cc025405b8252 0x2894024899500b6 0x12604280a30886))) (q (q (w 0x228420d83c90e99 0x1c840a286dc8097 0x11842c1804a80b7 0x152c4e980850a8a) (w 0x6e00d8049122e 0xaca024c1df1989 0xfdc20089c910c6 0x21668486c08097)) (q (w 0x28e35788470db5 0x118426987430ebd 0x3e600d847d0902 0x20842c680b312d5) (w 0x57e23089150792 0x57c35242b38e5a 0xade25f829702bf 0x106e36088470e59)))))))) (q (q (q (q (q (q (q (w 0x118420d82b71369 0x28c00d80f90902 0x211c38a40a388c2 0x211c35e40f98d6e) (w 0x1ca215bc4a1074e 0x142407c82b7132e 0x28c2308547056f 0x127c1e488a28837)) (q (w 0x342435d4483922a 0x1a5c28480f90906 0x106c23089d70a92 0x118405182b70146) (w 0x1a9c65e80848147 0x28c2a2854d0d2e 0x1a0c3628a60810b 0x216042869c81f3))) (q (q (w 0x1a5c0428d090d5d 0x482042c0a30a9a 0x11f426984af076a 0x3e2090c1130036) (w 0x12bc1da86d3028a 0x44c09086f909a6 0x151423e8697010a 0x6c051854d0a96)) (q (w 0x840138864810b 0x48a010c427067a 0x9e405980210856 0x5145e181df0d8a) (w 0x1ccc3908717052e 0x265c38d402188c2 0x11840108cbd004f 0x265c36e402193ae)))) (q (q (q (w 0x151401080f98dae 0x18e42a6848d0d2e 0x275c051854b08c2 0x186c3504021810a) (w 0x8634e80850042 0x21638d8cbd0e2d 0x1ca448a888b128d 0x265c39940a3932e)) (q (w 0x151c05180848243 0x24f419a848508c2 0x153c34b801b0042 0x31ec0af40858d32) (w 0x6c0108489097e 0x1a9a042c699010a 0x9c39940a3997a 0x9c05180f8804f))) (q (q (w 0x2142a2854d0d2e 0x6c010848508c2 0x21608f871a804f 0x8424288b9004d) (w 0x20b2010c69d0036 0x113c45083c91a66 0x1f845da88450226 0x674656800a804f)) (q (w 0xf7c2c082d305aa 0x152431c80268147 0x843cc84610a9e 0x2c82013c01b13a6) (w 0x22ea091cac3140a 0x843cc854708c2 0xe24420415f8036 0x15445da848d0706))))) (q (q (q (q (w 0x6c3cc84bf0c72 0x274c010802702be 0x160465682d4804f 0x109c1ef81230192) (w 0xc7419a85470ebe 0x191a0afc31b104e 0xd7c352841d06ce 0x159c09c830f02f2)) (q (w 0x2ed42f789cd0ac6 0x12fc19c82b7897e 0xce41ef87a90b02 0xc6c413831d0766) (w 0xce220dc15f097e 0x106c2a881230146 0x275c413815f097e 0x274c23080270636))) (q (q (w 0x333a013c01b0042 0x19fa051c51d0a2e 0x348c531415f9106 0x1d405188870672) (w 0x134c125854d0d2e 0x274c01080270f32 0x16043d4441b8036 0x275c52a879507be)) (q (w 0x152c051841b12a2 0x9e00d89d3004e 0x3241ac881f09b9 0x15fc2c0834f0926) (w 0x211407a8a3305aa 0xcd424281230b5e 0xada1a7c93d0a8e 0xce42c085ef0aca)))) (q (q (q (w 0x127c41642b7897e 0x68c00285ab0792 0x10ac3a083590416 0x44c49e8549056e) (w 0x3d416a82d71466 0xd3c25f8bb5108a 0x844e98027090a 0xaca105c4610036)) (q (w 0xa3c21580f90b92 0x163c2c0830f0926 0x82c2a8812303aa 0x44c07a82d705aa) (w 0x12142448461108a 0x9c1a784bf176a 0x3e64e9801b0042 0x298c03a8bf91041))) (q (q (w 0x2ed4422811301ea 0x3e42a680a30d2e 0x274c01080270912 0x110c4db40218036) (w 0x28e0ba89d0804f 0x274c52a83fb0095 0x6c01080270b4e 0x146c65682d8804f)) (q (w 0xf7c63689cb0192 0x1e642ea8b0514ba 0x152c2d389d30886 0x6c010802714ee) (w 0x275c31c8a548097 0x9c2a585a70096 0x2972013c01b0042 0x12e3cc8cad0192)))))) (q (q (q (q (q (w 0xfdc2128cad0191 0x12c4eb8a55106a 0xabc52382d71472 0x10fc30a85d510c6) (w 0x9c1e185ef0712 0x6c01085a713a6 0x13d425f87f6804f 0x12e2d3843f0baa)) (q (w 0x14e428d8aa50271 0x311c430804b14ee 0x12e49e85a70912 0x291c50284d705ad) (w 0x13e402582af14f2 0x10fc62388610baa 0x9c24489cb127a 0x6c4e980210b4e))) (q (q (w 0x2dcc4ca87b08043 0x91c3cc84d31212 0x263c15d8ac2804f 0x134c3af84d90afa) (w 0x120401384bf10ae 0x274c01084450036 0x3e615d8b768097 0x2dcc027800b0346)) (q (w 0x152442b82471212 0x24240278b728417 0x574123c00b009f 0xade01089d30567) (w 0xadc2a88ab5048d 0x844e9820b048a 0x12e010804b0552 0x12c00d8215004d)))) (q (q (q (w 0x91a013c02113a6 0xaa4227802d018e 0x9c4eb854b0a9a 0x844e9804b088a) (w 0x94041848a804f 0x1a5c4258217003e 0x3dc0638b770302 0x24243398b7301ea)) (q (w 0x2edc2a280270a9a 0x7e010804b13a6 0x7e00f80770041 0x169c5e683df0565) (w 0x185447a8288804b 0x9425f8bb71166 0x169c53a8245179a 0x6c010801f13a6))) (q (q (w 0x228431c8aee8037 0x2d7c4c4401f8036 0x2c0c1464021944a 0x9e19586a2804b) (w 0x23da016c46f15e1 0xcac20b404b8ca6 0x82e1e984168107 0xe5c1b38bc10e11)) (q (w 0xc3c15787d8842b 0xaa6326830e842f 0xaa2159c1370fb1 0x1df210bc217032e) (w 0x18c08742a980ca 0x8e011870e856f 0x2fa2079c0f30731 0x2c042ec42bb9522))))) (q (q (q (q (w 0x8ec5c24339854e 0xe7c23284a08477 0xfac04c863a869f 0xfee0b381ca8713) (w 0x10400a81671495 0x4340e781cd0122 0xc241838259021e 0xa4416e83028837)) (q (w 0x60c0c486010262 0x73c0e6813d0286 0x10761c289b08607 0x1eca028c0511361) (w 0x1096145828902b2 0x117a222c3d308b5 0x12d4396444f87a6 0x130664785328907))) (q (q (w 0x12a21b7c38106dd 0x228400f8ae5117a 0x2a943ec43818a8e 0x135e11686ec89a7) (w 0x14160c781870981 0x14260d881ab0595 0x27ba28ecc791065 0x49c255451f8902)) (q (w 0x2c142ea4565890a 0x15fe3c88c368afb 0x16c41f0caef07c1 0x1b9c33b86b68b07) (w 0x1db437b45ab8dee 0x2a942ec45d599ba 0x7e42af461b8b66 0x194e3b883088c73)))) (q (q (q (w 0xe6a339c46108b5 0x113a33bc111081e 0x1114395470f86ce 0x15e239ccaeb0e12) (w 0xdb4650474187a6 0xc94236846b08be 0xd9c3288915065a 0x1d0e095891c864b)) (q (w 0x1a5a192c3d30649 0xe4c20b474d91ca 0x32aa3aac45f0222 0xabc668475f80be) (w 0x1db6157830e8ec3 0x12823b8c0a907c5 0x272c26947758762 0x17fa3bec1b30376))) (q (q (w 0x2c543ba45ff8126 0x16cc56143b18762 0x310c2da4775826e 0x1e3e1368c128f03) (w 0x13ce5fb8a0709e5 0x144a3c9c2b914b5 0x2ec069479586ce 0xf8a069c10d021e)) (q (w 0xf8e16a858d014e 0x1dc23cdcaed0add 0x1f1431843f787ee 0x1ea638786da8ee3) (w 0x2541f4803f0c75 0x3c6528a0d10f6 0xd1c06b810b021a 0x1f8a1a3c4a1093e))))))) (q (q (q (q (q (q (w 0xb2c01e800f030e 0x190a1f4c10b021a 0x190a3d8c42d0862 0xc423e2c3a50742) (w 0xd7a3e7c313157e 0xd7e2538799094a 0x17a2253c32b0829 0x16442f145e985c6)) (q (w 0x229c221801e8fab 0x1fde1b388cc8fdb 0x202e346872918e2 0x674553804d05b5) (w 0x129c21588d285b7 0x1aea409c32b096a 0x1bea40ec72f08de 0x1b8a410c6bb022e))) (q (q (w 0x1bb2416c6f1052e 0x33dc37b483181ca 0x20ee11682cc9067 0x2f1a41ec1ed0395) (w 0xd642804841854a 0xb7c60e810c9087 0xc1c05d8291052a 0x17f2423c10f0612)) (q (w 0x42460382c905ba 0x9dc5fa8c6a9093 0x212641f88490216 0xa54425c06b00e2) (w 0xc1c184884705be 0x9d415f8304908f 0x932429c16502d2 0xb5c16a8c5d1332)))) (q (q (q (w 0xf0643b83c090af 0x16e2430c0eb05ad 0x2e24280831d06b2 0x2d321acc239048a) (w 0xeac52045b9969e 0x2cc16848638be6 0x22e45b8831490cb 0x3124434c1131126)) (q (w 0x1e8c389488b84fe 0x1c1440987148f47 0x24a466648138e32 0x156c29085f30d5a) (w 0x2a3c2308b1309be 0x1a8c40983a7132e 0x15342a4854f0d4e 0x2cc434888b0d2e))) (q (q (w 0x9143d980c704fe 0x17cc0bb835e9117 0xb5c42b85190fbe 0x215e13f830e86bf) (w 0x3ac1af8a09078d 0x2c1c42b89dd0252 0x7411c8243048a 0x9fc44587b30056)) (q (w 0x23f40938c5886bf 0x26e408543c7944a 0xb5c06883c710af 0x1f7c27a854f0436) (w 0xd7c059817706b2 0x9fc44582451712 0x2e442ae421b8472 0x49c06c86b4912f))))) (q (q (q (q (w 0x1caa045c6850116 0xe44289841707a6 0x31bc0ee8181071e 0x42c08780810116) (w 0x30b44dc4081873a 0xe74040808b8226 0xcac10540818ab6 0x225c5c880808723)) (q (w 0xa0c05986a70d5a 0x31c1af801d165e 0x9145c484df0f66 0x86c11c827f1116) (w 0x86e4f986f48103 0x4e43cc8a6d1255 0x1a1661c84f709ea 0x1d8a35ac48114d9))) (q (q (w 0x44c0bf810b03aa 0xe1445889fd0b9a 0x1ad42408ac30be6 0x21823b1c6b50272) (w 0x12a409c8485032e 0x18941908b7f09fa 0x15443b188290bb6 0x90c12280810d0a)) (q (w 0x7414180b30472 0x1ecc13f888b0056 0xdbc0cd89b0803b 0x13f425481390bd6) (w 0x176c312832116fe 0x31ba015c8290bb2 0x12044d740819372 0xb44256402b8056)))) (q (q (q (w 0xdfe1bf841c85a3 0xb445458a251371 0x1d420d42d186fe 0x122c1e3808086ff) (w 0x13f434b82d10302 0x152c0158b8906b2 0x2cc1af801d0a9a 0x8e413f888b048a)) (q (w 0x20a443b808085a3 0xd6427e82d10642 0x15342a5802b1712 0x8e413f82450166) (w 0x761af888b003a 0x15a434b808b1515 0x8e41228b890a92 0x741af827f0166))) (q (q (w 0x1e644f7402b9116 0x1edc22488290103 0x9fc445801d0056 0x3a41e18856803b) (w 0xae099877b01a2 0x44c04683b313f9 0x29cc344408b8786 0x43c031868b0d1e)) (q (w 0x15ba045c2130116 0x209401a853b076e 0x1a5a01ac17f06b6 0x163c01a82030116) (w 0x13ec4b285d707fa 0x91410f802b0272 0x1414180b30472 0x15142a3827f003a)))))) (q (q (q (q (q (w 0xd621f80ca8057 0x2a2a045cc490d2d 0x16e434b80b31372 0x13ec09c819912da) (w 0x8e401584f31712 0x7413f8549048a 0x80e53986ba8057 0x1ae2109c0d90d7e)) (q (w 0x163c085821301b2 0xb460bb85d70427 0xb441ac82131409 0x87c2a781dd18c6) (w 0x67413f82830166 0x84e0158245003a 0x2cc109805f021d 0x84e2a6827f10d2))) (q (q (w 0x2c12168c3f907c9 0x17642ed82d10a9e 0x9fc12282130886 0x90c00e80050196) (w 0xe3406740cb8d2e 0x3a42f980fd05ae 0x744dc896f090a 0x9fc08983110056)) (q (w 0xd43a384b08427 0x289407e805500a6 0xd64dc800501d2 0xd2029c11309fa) (w 0x2e24029835909ea 0x8e412182450426 0x44c188802b003a 0x7613f886904fe)))) (q (q (q (w 0x32a015c1a100a1 0x6fa00ec01d1892 0x111c65c40358332 0x31c459e871680a3) (w 0x77c5df869680a7 0x1c64222870480ab 0x3f64208b0c8197 0x6660b780a31615)) (q (w 0x11fc09383b51859 0x12b422388508427 0x84e47e82130956 0xe6213fc46718fd) (w 0x62c0e5435b8756 0x1c5c39e81ce86bf 0x107609489dc87fb 0x2ef2104c2091331))) (q (q (w 0x8f4601876115aa 0x1a6c66b8694847b 0x42c3b482c88917 0x2d442a584c889e7) (w 0xa965948239054a 0x35645b08a0906b1 0xa1a1acc2ab1332 0x2c24690801d01fa)) (q (w 0x7414540fd8556 0x13ee1558bbd0993 0x29c3f084d90dc9 0x1c4ce828d1212) (w 0xacc2a144d9848a 0x10cc24f453b819e 0x132626482868ad3 0x7ac394879b0d15))))) (q (q (q (q (w 0xab426445b983da 0x7b4671415582aa 0x1a162d385848bd7 0x1c42347c46f11c1) (w 0x162c1f146bf863a 0xf0618e83c087c7 0x16e2015c96f0055 0x17342c1458b83be)) (q (w 0x30e2de80c28b07 0xf022dcc2a71355 0x169c2c1431f863e 0x160e2de88548783) (w 0xb542f883f70b11 0x1c1621985c88dcb 0x1e9a041c0bf0105 0xb9c52447118572))) (q (q (w 0x1cf609484aa8e33 0x7f6305862703f9 0x182e22f857310fd 0x4d403b82ab0331) (w 0x189e0a886968333 0xaac27b89bf02ad 0x6660cc815780ee 0x154227bc99900ed)) (q (w 0x277403b476183ba 0x216c00d844a8ec7 0x169c2a88d570a2e 0x1dc155828b1616) (w 0x35844e5415782ae 0x2c241048b0b061e 0x13ec15581370266 0x55c09c451780ee)))) (q (q (q (w 0x55e03b84fb0a2e 0x1dc09a854f0b71 0x1dee25386a28ed3 0x1a4c06b82e909e5) (w 0x4a4089848a8f37 0x1a02245c76300ca 0xaac245867b0f36 0x4a4095811300ee)) (q (w 0x1d451e448b8ec6 0x132433dc15b0d2e 0x77c03b82ab0916 0x3f41ac479b89ee) (w 0x3f63cd848b00ee 0x16e409c8b0902c1 0x1dc15589d10332 0xb5c65687fe8917))) (q (q (w 0x16cc09c87df1612 0x122c2648ad702de 0x3f420e82ab09ee 0x13542ed441d80ee) (w 0x4ac6b085f3094a 0x13244ee816f02b6 0x107407e80770556 0x15609d8054883b)) (q (w 0x15428b87430431 0x15607e841d0332 0x86658487690271 0xaac20e819900aa) (w 0x1dc4cc80fd00ee 0x1dc155821880ab 0x33d207ec4f70332 0x1a5c06a86e717ca))))))))) (q (q (q (q (q (q (q (q (w 0xd7a0ccc05501fa 0x152c0ab87150276 0x1a5c06a86e70332 0x77c02a848b01fa) (w 0x35406540fd89ee 0x17cc23080d116e6 0x1f7c16b81390376 0x5bc02a81d7054a)) (q (w 0x13dc03b82ab0992 0x123c36440cb81fa 0x82406586c70cfa 0x2a4c26d84290a96) (w 0xb5c09c81bb0be6 0x1f7c169801d16e6 0x5bc02a81d7054a 0x1dc27b82ab0992))) (q (q (w 0xac1b740cb81fa 0x17cc06585511362 0x1f7c09c8b730376 0x13240b781d7054a) (w 0x1dc15584f701fa 0x3f602a89208197 0x98c19c88430bad 0x32c155817301e2)) (q (w 0x13ec5de80fd0a9e 0x1e944cc40f180ee 0x3f42a780f1047a 0xaac5f740f180ee) (w 0x3c40ac800b00ee 0x55e07e854f097e 0x1a9440d8c770d25 0x204c389416f98e2)))) (q (q (q (w 0x2c5c286a702de 0x2cc08981df040a 0x310414489dd061e 0x153c15580cb02ae) (w 0x3c40ac807700aa 0x3f607e854d01fa 0x15437380551319 0x206457d8b3082af)) (q (w 0x1403b82ab0512 0x240c10a8bf901fa 0x55c06a869718e2 0x137c5ba416f80ca) (w 0x1a2c03b89290946 0x1a4c346815718e2 0x35434b854d0196 0xff20abc16f02ae))) (q (q (w 0x15434b80d500ea 0xaac0ab84c90276 0x2e04097416f80ee 0x67458481510272) (w 0x1544ee80fd02de 0x1dc15581570992 0x1dc065835882a3 0x55e10284f68197)) (q (w 0x542065c1510196 0x221435b415782ae 0xa2c4ee80b3024a 0x5be37380770556) (w 0x3540b787ff1331 0x54406581570d2e 0x3f4002805500ee 0x15408989dc80ab))))) (q (q (q (q (w 0x77c33d405580ee 0x15602a80f109ee 0x1a5a065c12b062d 0x1543b1820710ca) (w 0x81c34b80751926 0x15403b82ab03be 0x19e202ac0771332 0x1fdc343407783d6)) (q (w 0x3c602a869c81ab 0x33da07ecd030d41 0x20e20a8c113108a 0x3945a141579816) (w 0x5ce4f7832082df 0x4e20ccc6750d41 0x9242c6415582aa 0x170438141d787be))) (q (q (w 0x4141cb42098dfa 0x284210ccaeb06ce 0x8f638b871b0e8a 0x1b42152c0850e01) (w 0xa5c39942ab905a 0xd1a19cc6dd0dfa 0x2a3c399434788d2 0xd7e686869686b3)) (q (w 0xc4a1b7c1ed0835 0xe3c22e43fd8226 0x2fc36c441d8942 0x122e1d386fc8853) (w 0x10a2247c3a70dd9 0x104620984110656 0x127c25183a317ad 0xb1c02089928827)))) (q (q (q (w 0x24f40b944d58592 0xed41df831e82e7 0x159442c882289b7 0x209c26d44f7890a) (w 0x1a6226dc8fd1636 0x118448a44fb80aa 0x1baa28bc3d306ba 0x111406880db05ae)) (q (w 0x12140d985170d76 0x1aa228bc35d08c2 0x19d60dd85d79396 0x252434f45178a2e) (w 0x11f43cc83510a2e 0x145e1ae81bb1396 0x19ee3578af10da1 0x19ec26787c108b1))) (q (q (w 0xac0b0869f0d2e 0xd442a68d051292 0xd842e7879909ea 0x137c28b89b10bde) (w 0x11840d98133026e 0x272c240847d090a 0x1a520b0c35d0376 0xd74242846115e6)) (q (w 0x3445cc43618cea 0x11840d983d308b6 0x1a7c33a836106ba 0x13d6184883686c3) (w 0xfd228bc3090df5 0x34142a680090116 0x13d428b408b8902 0xc2c24284610116)))))) (q (q (q (q (q (w 0xcd419b84af0226 0x176c3cc834d051e 0x272c0b083611292 0x11f40d981bb03be) (w 0x12d445a408b86ba 0x22c42241618656 0xc2e02a81370626 0x1d419acbc90d2d)) (q (w 0x19cc1e986a886bb 0x13d63ca86da86c3 0x13ca28bc3d302dd 0x2fc0af44f3851e) (w 0xe74258415f8216 0x19ce25b85748b9f 0x1a5a33ac0551089 0x45c51d467b9a16))) (q (q (w 0x15b4545467d80ea 0x1c243a0872a8d6f 0x2a4419c46c78f2a 0x45c35e46c9860a) (w 0x1d453386a68e57 0xd9c33b845e8e87 0xeac31c467780ea 0x137402f87608e8b)) (q (w 0xd341ab810d04fa 0x2164254811316fe 0x1ad4261892b1052 0x34429e81bb1352) (w 0x17cc0db82d305ae 0x1ca43918720869b 0x32b2261c70b0e62 0x29ec363431f863e)))) (q (q (q (w 0x1cdc038857907b2 0x153c353855b021a 0xe44b6867b0382 0xaf40d2831f0016) (w 0x87c51c85210b1e 0x6dc16b80d105a6 0x16dc2f9853d1352 0x12ac08984a9073a)) (q (w 0x4dc2f8834d1002 0xe43fe8b468073 0xd3440084ab0226 0xb5c06885f1026e) (w 0x341201cc5f3036e 0x1ad429c819b0056 0x20a404580348057 0xb5c07586b5008e))) (q (q (w 0x16d42a88b97032e 0xac01c8485026e 0xb5c51c80ea806b 0xa0c6a18738808f) (w 0x11842a881dd1696 0xb5c02680d105a6 0x11f451c83e5008e 0xac01a81bb036e)) (q (w 0x2622015c039090a 0x24cc2bc4035904e 0x1184023c3d3088a 0x1a7c01c858f009b) (w 0x344222869e8377 0x11840dd878705ae 0x1e620ddc6a90072 0x1ad401581bb006a))))) (q (q (q (q (w 0xecc56f402b8072 0x20a4045847d0f32 0xe40158b5d0a7a 0x272c07c402b8d6a) (w 0x13c26c81b70016 0xae02a802b16e6 0x1c6a01ac2670be1 0x1c559403986b2)) (q (w 0x3e62b889a48117 0xb5416b82410f9d 0x288461885fc8377 0x2a1a120c291052a) (w 0x2ee2141c18900da 0xdec287431f8172 0x59c266434d86e6 0x121c61a416d82da))) (q (q (w 0x1bac25a86e886b3 0x137656086da890f 0x13c229cc18b0eb5 0x143463444f18cbe) (w 0x1546195839b150e 0x21fc020832f0c75 0xd341a083d9079e 0x245425a8aeb0736)) (q (w 0x2b8a2dbc367155e 0x28e51781390146 0x169c30a88290895 0x1b1e4d0869c8cf7) (w 0x22e2385c3d310e9 0x39422f473180aa 0x148c393473787a6 0x106a39cc5131896)))) (q (q (q (w 0x1ae2031c1eb00c6 0x19e23b0c72705e2 0x314435642b7856e 0x1da60038b228ec7) (w 0x6fe18481df037d 0x219c47580a91211 0xfac1ed4245848a 0x12842ab85e887b7)) (q (w 0x7b43b945e992e6 0x1e6e6038a8a8ee7 0x15023d2ca2d1135 0x150614d829d0b86) (w 0x1dac3ad8c2f17b1 0x2a1c25c47a78316 0x17f4098860f185e 0x203c3d381e503d2))) (q (q (w 0x24c1f447a78316 0xb2408581f504a6 0x94e1718973060a 0x14e1ce88a700a5) (w 0x1ede34581f90df5 0x22823e0c443095d 0x165c33947fd9056 0xd9c30088710cae)) (q (w 0x2bac38a459786d2 0x1ffe07288028ce7 0x43c085806117e9 0x136e09384da80c3) (w 0x203e2ab8bf10945 0x13dc0808057109d 0x121425688fd076a 0x11ac1e5891480af))))))) (q (q (q (q (q (q (w 0x13de61087ce8203 0x37c085809508bd 0xcac21984149027 0xdee1bd875c9047) (w 0xaca3aec09314a1 0x1d52412c1970056 0x1ec23aac3d5016e 0x20ae206895712aa)) (q (w 0x23b4537825b0609 0xa5c182482d93b2 0x5640ad80c2906f 0x1e463c88a2482b7) (w 0x42c18282c104ed 0x8a41e8857a8583 0x198433185f70c7a 0x5ac2aa85330b46))) (q (q (w 0xd1401f8013035e 0xddc59381d10396 0x48a114c4b50a2a 0x2b6c34b412380aa) (w 0xf4635585210a9a 0x1d442b0859b0f89 0x13842f986ad11da 0xed44d0453383da)) (q (w 0x14cc1838113095a 0x1a5c0f687f9053a 0x10f421583d10a9a 0x1a7400d84430d56) (w 0x5140f78a6087a3 0x1a6434b86790a67 0xf4402a854d10d6 0xf4635188270036)))) (q (q (q (w 0x1aa44ea811d0d59 0x110421583d10d56 0x283c22186a3087a 0x2f8c5ee411d8a96) (w 0x25142e485c508d6 0x17843ca818517b6 0xdc41e8c5230efe 0x19e221ec0550d32)) (q (w 0x17cc435852109da 0x1a9421e86ad0f32 0x10f635586a70d2e 0x3422276c1ed10c5) (w 0x19e447e86951372 0x1a5c3cc869d09da 0x153c2a3843d0d4e 0x1104413811d098a))) (q (q (w 0x1d5a276c42b0886 0xa6c14e846b074a 0x21b43ea881b0f2a 0x91a2d1c52303da) (w 0x168c354815d09b2 0x13b435683d10d32 0x1a5c353843d0d3a 0x1104215854f0a8e)) (q (w 0x209c1b884430d56 0x576262811d0d4a 0x1a54123c4db0cf1 0x1a940c5868f190a) (w 0x23cc34a43d1823a 0x94a2d1c129087b 0xb434a824701ca 0x261408985a30d3a))))) (q (q (q (q (w 0x1a941b3815d0d36 0xb627686ad023a 0x6c34a8b3f0d51 0x11040168461144a) (w 0x57434d84430d56 0x2fa2016c4ed0d5a 0x1a5426d86791ae2 0xb4353852311de)) (q (w 0x57434d84ed0d5a 0x1a72016c11d0d4a 0x2b644ec801b10d6 0x96c2cd86790c86) (w 0x172c3a883ab074a 0xdc421585231252 0x138408e86a5104e 0xb435184430d56))) (q (q (w 0x91e2c7875082bb 0x110c355842b0be2 0x11043cc802d0d46 0x576353815d0d5a) (w 0x164435686b51585 0x209c21587510b1e 0x1aa422186ab0d4e 0x47401686a302ba)) (q (w 0xb8c1f585e682bb 0x8b4113829f113a 0x171438c816d0aee 0x1ab443685910aea) (w 0xdc435484b50102 0x2e7a0b6c6ab0d46 0x26142d1869d07a2 0x1a6c0b686ad0036)))) (q (q (q (w 0x474352802d02ba 0x10ac2218441104e 0x57441384410102 0x209c220808082db) (w 0x2d6c4e7408182ba 0x4ec18081ce84a7 0xa1c0598a8b00ea 0x15dc1e4821f1a86)) (q (w 0x94c35484b50aea 0x1a8c34b85c9051e 0x152434e86ab0d4a 0x94c28e85c884a7) (w 0x19c54642538d56 0x77c103869704b7 0xc3c143c0550d32 0x172414780cb0cf2))) (q (q (w 0xb4351842b04a6 0x20408e816d02ba 0x1472129c4430d56 0x1a5c4c286cf0b46) (w 0x161c2a4801b043e 0x163c2c886a90112 0x5b404086ad04a6 0x1a9401684bf02ba)) (q (w 0xb622186ab023a 0x16141ee801b15c9 0xb42c785910d52 0x17f2040c4bf0d56) (w 0x44c0f1818d0f36 0x19c18a8a8d150e 0x19e402a8699050e 0x1a8c35286970196)))))) (q (q (q (q (q (w 0x1a6435582930532 0xa3c3d5828f00aa 0x87c38888dc8113 0x152434b814504ea) (w 0x1a8c02a86990112 0xefc03b83068113 0x118425584a90226 0x18a065c02d0bce)) (q (w 0x1e444c2411d8226 0x1a5426d8679023a 0xb434b80cb05e2 0x20404485490d3a) (w 0x2612040c5450d5a 0x1e242f3811308c2 0x22634e851d05c6 0xba434a81290f21))) (q (q (w 0x32e01684610bce 0x44c08ec12b1a91 0x32c0aec4ab0e7a 0x1a6c356802d0112) (w 0xf743fe40898102 0x6c065c4a915ca 0x2242c886a902db 0x22635586ad005a)) (q (w 0x1fc40f1c01b0d51 0x1a7417186ab08c2 0x1a6c356808900aa 0x14bc2f242538102) (w 0x15d4236829b096a 0xc1c18281f103ea 0x19e41e485910fe2 0x44c1df87fd0d52)))) (q (q (q (w 0x94c25584a90196 0x22402a869d05c6 0xb435580810d36 0x20635186ad0aa6) (w 0xb445383b90701 0x6c4d240898102 0x2040168089003e 0x151c0b6401f8a8e)) (q (w 0x152423c4081805a 0x7c016857f0166 0x151435283670c8e 0x2260168ae508c2) (w 0x12d41b388090a1d 0x20435485450d4a 0x7c044847d0d46 0x1214255401f8a8e))) (q (q (w 0x22608989b90103 0x1a9c01089b90575 0x1f32065c69d003e 0xf2420f89a306a2) (w 0x32c3f8845b0d56 0x1ab4230801f005a 0x1aaa065c01b0d52 0x25241a887f1105e)) (q (w 0x36434a8a2508fe 0x1ab4230802d0d52 0x1782065c01b0196 0x288c663416d896a) (w 0x73c09f81470262 0x153434b81ed00ea 0x84351816d0d4a 0x289419f801b0d52))))) (q (q (q (q (w 0xbc417782ed0d2a 0x7c35386ad0196 0x331a010c4610d3a 0x1aa451d810b001e) (w 0xcfc016808908c2 0x121434a80d90f32 0x1ff2010c01b0042 0x1d434b854f123e)) (q (w 0x15941da86951476 0xb401084a90112 0xe7440486388197 0x1a7406584a90cf2) (w 0xb400f86a70042 0x1a5c2a686a48197 0x4fe0fc80631036 0x1a5c2a688f30d49))) (q (q (w 0x19e426d8695152a 0x7c353869d027e 0x12a41ce80cb0d5a 0x8401684ab0226) (w 0x1a942708d408043 0x1a5a065c81b0ac2 0x152c2a686a30a66 0x1a9c01080550d32)) (q (w 0x2414353413f803e 0x4fe09f86a5003e 0xe74356890d0195 0x92c25584af0f32) (w 0x7c353802d0256 0x4fc33c40cb8042 0x4e2065c6ab0196 0x13dc058830b0c36)))) (q (q (q (w 0x19e406c890e827f 0x7c609486950256 0x32c010802d027e 0x7c60f88020827f) (w 0xc443a382af18c1 0x12bc42680b10036 0x8400f802d03e2 0x31da058c13f0196)) (q (w 0xe74089806501e6 0x12ac09586790952 0x2c6010802d0162 0x84016801b02b9) (w 0x57200dc0b10d36 0x2c434d8021005a 0xe0c4c383c48197 0x36e06d880281e7))) (q (q (w 0x1e6434a86ad05d2 0x32c079824b09b6 0x1a64016801b0d52 0x2c434d802100aa) (w 0x4a408e401b803e 0x1a6c00d84af0226 0x6e01680210162 0x7e23184650c21)) (q (w 0xb1a016ca770d51 0x32e1168a590386 0x1e9a079c18b14d5 0x3cc11682210456) (w 0x99c1078adc823b 0x4fe08983110626 0x126421b8a170b7d 0x164443685c70936)))))))) (q (q (q (q (q (q (q (w 0x2cc21087bc82bb 0x24e408883c90856 0x7c603a83a708b6 0x7d66958d111845) (w 0x7c607281f10d41 0x1d7a129cc3b0d51 0x734005855f0066 0x39c290893d01ee)) (q (w 0x310c2f8896f0302 0x1a9c55281df0fba 0x19d409f86971586 0x2534188831303ea) (w 0x340c449873f1462 0xec2019c6a10226 0x153c35140f783be 0x14840c08511096a))) (q (q (w 0x85c3c084d30d4a 0x1aa402a830f0a9a 0x1a8407b86a6827f 0x44c10286790162) (w 0x7fc1008139158e 0x1540af40b1840e 0x1a7c5638113040a 0x98c16a80d10162)) (q (w 0x4e4103854d140a 0x2b0a058c1ff0402 0x2c409f40f796fa 0xb4c10f8ba08163) (w 0xcea09fc69f03b6 0x17cc01785430636 0xb3c05383e30016 0x196032867e82bf)))) (q (q (q (w 0xb5410f80551745 0x15414780cd02be 0x2ed409c817902e2 0x4fc0ee819d061e) (w 0xc3c147813902e2 0x1f845da85490a9a 0x1a1209fc0550a9e 0xb5c15c83ff07ee)) (q (w 0x1543f0813f032e 0x16bc562413f861e 0x8040ff8139145e 0x2c6058813f040e) (w 0x6dc2c7804d0be5 0x1a7c35482b30f0e 0x169c590404d80aa 0x4fe02a87870366))) (q (q (w 0x1540afc56d0215 0x13409f82d701a2 0xc4c3be8844809b 0x4fe09b80550622) (w 0x13609f81130099 0x28a09fc3c30f25 0x2b0c25e8a770a36 0xf0c02685a71396)) (q (w 0x10ac2528a7c8147 0x5dc0ba84610bb6 0x44c026813915c6 0x28c02a87d90f9e) (w 0x112a0dbc5b302e3 0xc3c1888d610256 0x2c40b8813504c2 0x5c61e181b70bde))))) (q (q (q (q (w 0x276201809d015d 0x4ba057c2af04d1 0x5dc10785dd094a 0x2bc09c8ae302ea) (w 0xb4c27b80f5013a 0x1340db817105aa 0x1f3c08982b6813b 0x15434b89ad0fb2)) (q (w 0x28c02a80b10ada 0x26b409c8ae3041e 0xd82026c04d013a 0x1f742f886e501a2) (w 0xc44422826704c2 0x13602680550d3e 0x13204ec0550ad9 0x13604e80b108f2))) (q (q (w 0x27623f83b31859 0x28e11782230fc9 0x2be2fb865b1825 0x15b2058c01b0d3d) (w 0x70446e40f58036 0x5c62c686a8825f 0x5d61e180550f25 0xf24259857302e1)) (q (w 0x13ac0f7805a836f 0x2c20f7c1d1039a 0xc5c44940b1817e 0x27cc34f41ff8226) (w 0x1a5a100c42b0886 0x10fc4fd420792f6 0x18f44f48aac842f 0x64453d8621065e)))) (q (q (q (w 0x1aa2134c3670a2a 0x22c354428793ca 0x1bec69e86fc8117 0x1cac183429f8e06) (w 0xade37686fd0ece 0x20ca174c4f30609 0x224a185c1130f3a 0x12540898d0303ea)) (q (w 0x31dc3a4868083eb 0xd865a08728862f 0x15d21c0c3670e71 0x178a1d8c3d30b22) (w 0x117a1dcc46d0a56 0x1d521e8c0e306d2 0x248c1cb43e381be 0x8b414884d487ef))) (q (q (w 0x72413d440382d2 0x85a210c83b045a 0x1dd4570804d0a6e 0x161c3544217855e) (w 0x11062c286a8887f 0x932225c5890d51 0x15c41f2424d8ae2 0x11e62d386a887cb)) (q (w 0x1aa223ec5ad0d51 0xf7c35443dd87ba 0x11fe2c086a887bf 0x1aa224cc5a90d51) (w 0x15c440042498492 0x12f65bc86a8894b 0x1aa226ac5711291 0x15c41aa44ed90be)))))) (q (q (q (q (q (w 0x13ce2b8898686ab 0x266a28dc8f70d51 0x28d4354452b8ae2 0x14ce2b889a28a5f) (w 0x1aa22b2ca330d51 0x205435445738f5e 0x16062b88b5c8aff 0x1aa22c2c57116c9)) (q (w 0x15c42da458796e6 0x16362b889f08b13 0x1aa22cdc571134d 0x291435445a3937e) (w 0x16a65da86a88b4f 0x1aa21ffc3ff0d51 0x23ac35445ad8c2a 0x16ce2b88c408b5f))) (q (q (w 0x23122c1c5710b05 0x15c44bf45b58ae2 0x172e2b88b868b7f 0x8a2eec6bf0d51) (w 0x15c437740238ae2 0xfd62b883f48bcf 0x1aa230ac70d0d51 0x13c35440a7814e)) (q (w 0x3b607686a8809f 0x1f32108c2110d51 0x15c4269461b8ae2 0x18862b887d889a7) (w 0x1aa21f0c57107c1 0x12c354463998fa 0x18f634286a88097 0x201a331c7b90d51)))) (q (q (q (w 0x2424354467f8ae2 0x14ee2b8853a8d0b 0x1aa2347c57113d9 0x15c416844d989b2) (w 0xace2b882b285a3 0x1dc2261c5710985 0x27fc35446b58ae2 0x6ee0dd86a88d7f)) (q (w 0x1aa20ebc1d70d51 0x19ec354435986b2 0x1b3e66486a88cf7 0x1da2372ca2f0d51) (w 0x1e9435446ef8ae2 0x91612286a88e1b 0x3da388c5711049 0x33cc35440f78ae2))) (q (q (w 0x1aa63b386ec8ae3 0x1ce637188c10df5 0x1be2018c03102fd 0xd9c305417f86f2) (w 0x15943c682d68c17 0x11be2378aea8acb 0x144239ec5910b8d 0x174c3744747896a)) (q (w 0x303436047558dd6 0x138459347578e36 0x4d609a85b88ebf 0x1bac3748cd50da1) (w 0x1bec66a86d28b73 0x2a3c37347678df2 0x8b40e947698dda 0x1df603881108ee3))))) (q (q (q (q (w 0x38c086803f089d 0x127c1a0801f0bee 0x27cc05b80bd0946 0x1e065b786968eff) (w 0x2ffa220c3c90881 0x4a44224787824e 0xc1c63382ea8f23 0x1b0438086910f62)) (q (w 0x12542ea849f0866 0x1a1c1de856e85d7 0x1544108806709be 0x1bdc38a8a690e26) (w 0x1fac182406784d6 0x1a0c14781be8423 0x8343ef81b90bb6 0x12841ce83a90ade))) (q (q (w 0x6e627c8133026e 0x14f42b78c951201 0x10ac53e41bf89f2 0xef61de89c68bab) (w 0x11f4190854700cd 0x1a5c2a2853d0bde 0x232343c70500cf 0x140a046c1130f76)) (q (w 0xede24689d7076e 0x163c34f85490d0d 0x8341db82a50912 0x14f42f985ef08fa) (w 0x16043dd808d0266 0x10ac2e4408d8226 0x23435583b3095e 0x14f42f7858f08fa)))) (q (q (q (w 0x17ca046c5810226 0x14f42c083b783c6 0x1eec63d408d811a 0x27f2046c08d0226) (w 0x11f608989710f6a 0x1a1e04683c31171 0x2d5a382c4f90779 0x1c1629e8705127a)) (q (w 0x236046847d0d0d 0x11f629e84850be5 0x14f40df81b90ded 0x11f4046893d0786) (w 0x3520dccb5708c2 0x151425087150e0a 0x2340dc839d08c2 0x11842ea8b5708fa))) (q (q (w 0x356046847d16ae 0x19c34f41b98b02 0x15bc1ce83b70942 0xa5c2e3890109be) (w 0x1214230808d0d3a 0x17bc2c785f30912 0x19e2a4853d0372 0x78c26f84cf0d3d)) (q (w 0x14e417a41bf877a 0x1f5c0f58c670522 0x5cc0df8c870d22 0x19c380872d0e4a) (w 0x9ac2ef85490d2e 0x354077808d034a 0x14f40dc85f306b2 0x2fac37c40678a8e))))))) (q (q (q (w 0x5d42a2806681ab 0x4fe135813e80cf 0x5ce18482eb0ded 0x19b432f878f0b49) (w 0xa4414a878b0c0a 0x6e60f38c4c82eb 0xc242a48697028a 0x88c0ba81a50aa6)) (q (w 0x154c2f7858f0aee 0x23429e81a50bbe 0x17341e08b04876f 0x1a7c0e5858b09f2) (w 0x51415980470302 0x11842c785b10d2e 0x121c2f985ef0a92 0x14f413583b7096a))) (w 0x23c5450b7a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(13,1843415),(14,1121499123834839191),(15,213311766110280),(16,15101255872),(17,118207097659507),(18,7932924208295196278922),(19,15435751495),(20,6899911046515666509959),(21,1139534413333717165),(22,1139547610694828146),(24,70124486732194071538966663),(25,1139533863980589089),(26,139102986379445),(27,68726658179098),(28,9150666047623862616096),(35,42041886283445892299791014915723444279),(36,797231149201416239),(37,75263971163218862876721266),(38,139102583791803),(39,102816619257970),(40,1139547610023633080),(41,9187559533578634264657),(42,1581239),(43,76473413581746694486466705),(44,623989487467870227298170077329),(45,8855473083357954695207),(48,1751932692787806225),(49,35737282281489),(50,100065222246415),(51,1139543208487002167),(59,79169199677487),(60,968376736571383955),(61,562985691509047338),(64,1139534415279685789),(65,56630687973431),(66,1117015860943790113),(68,1139534415279947809),(69,1035946121862733938),(70,1139543208486166561),(78,9187564039927443488925),(79,116562393989269),(81,284758549830683712087677796358),(82,9150404777818888462368),(83,124255217016946),(85,116010826260627),(87,2434166482140455973135272902737926),(88,15099944983),(97,1035928528602734689),(101,34758831188952601950822447),(102,14362787991),(103,1080994218401956011),(105,1842002486312017934),(106,69520318645993723625136175),(109,517946946456313885),(118,842269348861263986),(120,1499200),(121,4612167936026800963631),(122,15100985367),(123,76473708756678421083684979),(124,9298280541962477576307),(126,15033663521),(128,68726658097237),(138,9150666050926625734753),(142,4612194984013112729647),(144,9150665990447714500640),(145,9335169528161147633857),(151,1053945129088679983),(152,222104838832168),(154,9335174029561080242357),(159,1139543209829310519),(160,544992186337779753),(166,30829527068746484547903494),(168,1116992775226400801),(170,9187320822455069933703),(171,1135035761441079388),(173,824254950284402785),(174,309521584070648508298478125089),(175,117659958247450),(176,4464630041924447559767),(182,563013182924087399),(183,7181320251),(184,124258908258418),(185,22655773323454011324042302896952031134622027186208),(186,20605468108578696989517223633793507372),(189,32989308600349),(191,8486367028263948648490),(204,131956428439584),(207,129205167022126),(218,1121520016233603229),(219,97863179329587),(220,19940691821694616254324426744403427366),(221,869297543158382706),(222,34456636605016344623243279),(223,40047780568917304735247489992239800367),(233,481917599077490714),(235,1017931725836279922),(241,14832820338),(247,72544035498885957049204750),(248,8265109681070345248815),(250,136902150463521),(253,33851841631294956146851856),(254,33852284366665173325643792),(255,1085490668452118561),(256,1121520016836943894),(257,70727916354087589706612764),(259,1121502422168338478),(260,9298239982619809284128),(261,63227757641750),(264,1116928445742768160),(265,1121520013012082833),(266,1053968771003842574),(267,9335174029558597247157),(268,58830046756897),(269,7896071217903967928342),(270,8634112159971199967296),(276,2515303550009019421672902249234470),(282,4612194984015662809105),(283,4362289169),(285,968375087236817043),(286,614090803521236679888703750240),(288,117268202845092329975832614),(290,1017931176080760946),(291,1103448436743397464),(292,102816350888050),(293,1013428676904624273),(294,819754100241612915),(295,1135033558256771143),(297,563012632094146619),(301,463901001410535441),(308,17780513774474063868454860364988956682),(319,563003285574213664),(321,463903200903553035),(322,5111761502066551584113378206687280),(323,842266599142613106),(335,623994323982949520452337795132),(336,4427475312559356477480),(337,4427506839406015512616),(338,1117015865776078881),(340,62129319895057),(341,9150449853955188408377),(345,842273197487636595),(346,136352328261814),(347,8855301948774091194416),(348,136351858475181),(349,1040393640692121632),(352,2398342472750273396758),(360,134704335569011),(365,6899915547366716153995),(372,6751801097942783492122),(373,337592012621882247957437796015975701020716),(377,56628540203050),(378,37478951172067865624117276),(385,19647221532262792754774030),(389,1008902535408779297),(395,102264245321750),(396,216059672625224),(399,391845606865551379),(402,68727195131991),(408,2170472869535577772188658445910034),(409,12027736550504988753992),(410,106113610686510),(412,9150666030035837517881),(419,53330273632285),(422,58830449418317),(423,6510190624),(426,1135044009322422387),(428,139102516387954),(429,62127104729102),(430,106113610686479),(431,11677204506),(432,9150666053128802877545),(438,7181320203),(439,508942495175147534),(444,63229100089386),(445,37480722275687667310362664),(447,35737349513248),(448,9298194904293412003882),(451,435806883542358030672054009992),(452,28110587807869520008265734),(453,9298240005718076661856),(456,63228831522838),(470,968376736504135827),(472,563016481593114711),(473,132506252378321),(474,123709286916241),(476,68727262289997),(481,139104932995265),(483,1121520015696437393),(488,671755),(493,12470512455318239862802),(494,118211795902578),(495,118211661160562),(496,8486475167988299923571),(497,712723),(498,116562393710707),(500,264937304471315608136763785234),(504,112434676561689027270869044),(506,8486470630299449475187),(507,3210111815179391090702),(509,256731570193645609),(510,12953452577),(511,139104932823154),(513,2332739567355529043142499535036462),(514,1117019163707097185),(520,1035927975759634514),(521,1837537373954179104),(524,62128917135374),(525,292760367212527630),(526,436899743537512463),(528,34758794277445106273533967),(530,6899911046515867697290),(532,1035927976699158551),(541,4427619445341766123592),(542,10470006891),(543,134155586650226),(544,134155586125907),(546,63228093325338),(549,134154512908402),(550,1117016417008984224),(551,63227757674522),(567,68726657622042),(569,1837521980522823709),(571,14315218390085811142728),(572,139104933027954),(575,134704335839346),(577,9150638968851158327395),(579,8634112156672665083962),(581,1080969470195408960),(583,1080966171660525626),(584,9298239982617259008032),(585,972895731106365619),(588,136905641074802),(594,1117027412326383731),(595,56630755123222),(606,139103322153074),(608,307042983687456023622700843014),(609,72544183289049816310349874),(612,1121499123901980838),(617,842274847359058035),(618,972895731240714355),(619,8855274888140710928435),(620,102816619323506),(621,123709487816849),(622,8634112154473641828406),(625,508966138433773641),(628,47832447057934),(629,8486322008206566809616),(630,124259646742642),(632,15053083657681976754216),(633,118211527385203),(634,1053942375611023402),(635,136902151069856),(637,1581110),(641,74962293209714411527602344),(642,2515296122368783587787465577086982),(644,59927343505434),(645,106114751733806),(651,63229099958331),(653,1099002568255373426),(654,136352328237113),(655,139104395993293),(661,6863013045421294633075),(662,968374537145081902),(663,1121520564580032626),(664,37480722275694266527842353),(665,9298280537015010918515),(668,3948067134974747607087),(669,72544293987523164351414387),(671,12483674144),(672,2535600817008983998871387580670009),(680,3948067150367910387726),(684,36574175444400737622622240),(690,842269347921576050),(692,544988887400505376),(693,8633913996085943459883),(694,14362787863),(696,1139542662825025650),(697,1139547610090455154),(702,9187577553474769576146),(703,9298276030114096889970),(704,1139547061341233267),(705,76171182108771461058199608),(706,9298239943588489093232),(707,102816619511922),(708,1139547061005746291),(710,76473708756678420748140659),(715,309519770202164116756264796166),(717,9298280536463375671411),(718,8486367065094702358570),(720,297140974715081595626671513649),(721,1139547610493157490),(722,112434676557185976996626482),(723,8338874179505261527154),(724,1139534963089514610),(725,67706930285898837292154912),(726,1139547609419415666),(727,1017931175476478066),(729,623997044287575753677247668339),(730,76171477301709337948520504),(731,517972787932659726),(732,579425458483194323611368767535),(733,1135043461982527668),(735,1139543209829310579),(736,68727060832288),(741,623996742056138889702935494706),(743,1013430876934242385),(745,517972787932479526),(747,139104932954226),(750,75264487744117670493724786),(752,68727060914274),(755,7785363769252576936051),(756,37783101264017565820608544),(757,72544183090809514660061227),(758,1139544861915750605),(763,213856219643910),(764,563016481592983602),(765,216055242899462),(766,213308745809960),(767,34456525915544702910005271),(768,222652312666118),(769,224851335921670),(770,224853617901608),(771,1035933474257379361),(772,3173083187703512645638),(773,517972784442589210),(774,216057524879400),(775,3187043),(776,213310893555784),(777,3187015),(778,76171477238698530349047922),(779,3186983),(781,623997044287575774020696080499),(782,3186987),(783,702630269467648060),(784,842273197957398643),(786,9335174029561080512725),(787,100616656707630),(788,3186995),(789,17531416866987303042629638),(791,3350835),(792,1053947871424413722),(794,37478951172067315868303388),(796,9335174021863425343602),(797,3099395317538511470598),(798,1139547610090717298),(799,3285347),(800,1035858704312188975),(801,224306009833544),(802,1824024375511933004),(803,972895727079096394),(806,136902151184556),(808,47834259341382),(809,36574175408367542557081632),(810,58830785011792),(817,1139547610493419634),(818,34759827421229969580310534),(820,9150593984536695742522),(824,2515315931222764106895402796941352),(825,1053965464550211610),(826,136352395329696),(827,58829710942234),(829,76473745564587181741637746),(830,4362461213),(831,1103481976277581939),(834,102816619380850),(839,119311172780147),(852,8855301948774091194429),(858,8633940980852282884122),(859,117659958370336),(863,139102986346610),(866,1080969473349263407),(867,12886081569),(868,614090802119094909275252056096),(869,1053874751619325966),(870,9150639005139001606187),(871,102816485163122),(874,9150593984536427307062),(882,102816485294194),(887,6863013050369096867955),(895,85766269542459),(901,63228093325371),(902,76171477238713925323776114),(903,63229099958298),(904,9335065914029274144883),(908,563013732276854829),(913,517972787932618802),(917,1080949679992610849),(920,15033884705),(923,63227757674555),(924,8633941019883402051631),(926,563016481593163832),(927,123158255755297),(928,63779392643122),(929,131945757794346),(930,62129655259153),(931,517973337956999210),(932,3959685142),(933,9150422796067836272662),(934,11677155350),(935,123157785346075),(936,544999334170386520),(937,126456320278555),(938,70730646787462470421659686),(939,9150593952646429294651),(940,3959685134),(941,463901001410535466),(942,1346604327673872390),(943,4464630041924447559718),(944,9298194926832661831741),(945,9297667955645594591264),(946,508942495779250208),(947,579425458704555252495883436079),(948,8855446063957603205152),(949,481917598943272974),(950,136902151151792),(951,1135012669683630113),(952,4243233054552609906714),(953,36574175444396339576037408),(954,1139547611030438069),(955,544971292731129894),(956,562985691509096496),(957,126449743486998),(958,1745010695),(959,4243188034501402484768),(960,6715177854913420378158),(961,126457864577158),(962,56630687907854),(963,123709554925713),(964,562985691509096480),(965,220455571390504),(966,842269349062525062),(968,9150598476591183331485),(970,7248633898),(971,3099395317540793450536),(972,139103322218696),(974,106114617548960),(975,1523739),(976,9150593972441799458873),(977,8634112177563386011744),(980,8633895944856009097242),(982,102816619585650),(984,1837521980254511180),(985,842273747645841542),(987,8633940996796946661425),(990,5369282607),(991,544971291791458321),(992,1121520016703488160),(993,8486340029205837258813),(995,9298212941231439749181),(996,544997684231585830),(997,1035913683047768091),(999,106114953076896),(1000,11677425696),(1001,481918149437284378),(1003,292764765259038737),(1005,102816619380883),(1006,102816753819802),(1009,1918659564040838266886),(1010,32340684347767820887670790),(1011,481917598876090382),(1012,9150639008432972570679),(1014,9187514500331140153544),(1015,972895731106144394),(1016,563016481593065532),(1017,463924642386993199),(1018,563013732344274973),(1019,7181303825),(1020,544997684231733304),(1021,1139531660124684344),(1022,1035946675981140177),(1023,63225945612343),(1025,517946946456313882),(1026,12482510870),(1029,1080992563093962849),(1030,138548934877277),(1031,2535600816102142096219029312438304),(1032,563012083009683516),(1033,4966318099),(1035,563012083009536042),(1036,1035946125889290374),(1037,563012083009585200),(1038,1135035759427666013),(1039,118211594215559),(1040,1053947876390813729),(1041,544992186270933014),(1043,123709622509772),(1044,136904298930380),(1045,29319882620920668423905298),(1046,1012672735236750103585097056288),(1048,131953878499355),(1050,9187577558973267247304),(1051,544971293066715168),(1052,1135035757280067610),(1053,517946396431958042),(1054,508942495175229478),(1055,17833685210871661313736710),(1059,292766415063482400),(1060,1318502717786347765770225310580742),(1061,19647221532260593261871119),(1062,123709555318944),(1065,19647221532263342242340896),(1068,123709823721632),(1070,126447528566823),(1078,563016481593032760),(1079,68725986967626),(1080,378343605217148934),(1081,562985691307573277),(1084,563012083009732682),(1085,6174621755),(1086,3210107309380807507974),(1087,7181451306),(1088,138548129792015),(1089,2147696657),(1091,10470162465),(1092,62129655578721),(1094,66526963638304),(1095,563003285641101341),(1096,68725987016736),(1097,15033565217),(1098,869291496448458889),(1100,56628540211247),(1101,118761685926023),(1102,36573880323514957748928556),(1104,1035946675981140168),(1106,75264635363109005894017224),(1107,1121520017039089872),(1110,112434676561689027271131220),(1111,47832447057946),(1112,130307229155533),(1114,544997684231815238),(1116,15033958433),(1120,58827831918639),(1121,1121502421832769696),(1126,5369315345),(1127,3210107308831051759622),(1128,391858802347540486),(1130,47832514355250),(1132,68725986951200),(1133,106114617417873),(1138,3154329622),(1139,1135043453593067613),(1140,47832447057949),(1144,3210111812980367835146),(1148,4206335084793312657414),(1149,1085491220019650705),(1150,123708816728209),(1151,4169356019461108891663),(1152,97311141593120),(1157,1080992560946315323),(1160,517959591913914374),(1161,12953321529),(1162,7181402194),(1164,869293696008650897),(1170,309517956997911143298609086504),(1171,56630687957006),(1172,563012083009781840),(1174,118761684885527),(1179,901257829432717505183217172523),(1180,62128917282904),(1181,63229167231079),(1184,15053101672080754696236),(1185,544999334170198057),(1186,563013732679901276),(1190,132504104468625),(1191,8194969976183617383572034726232103),(1194,6241755206),(1195,1842016232757452818),(1196,1378133375638200343),(1198,3959808022),(1199,2515318406498379772374779905572936),(1200,118207567044679),(1201,58830449516621),(1203,4612231017211802509404),(1205,98410049232918),(1208,1121528813467697312),(1209,562985691509030944),(1210,3210111812430679171090),(1211,56630755123282),(1212,37783396411922745173442592),(1216,132506185113633),(1217,68727060889677),(1221,134704335314994),(1224,32038452888361113923944458),(1226,972895730502393991),(1227,62128917282848),(1231,136905572950073),(1241,132504104665134),(1244,12886179873),(1246,3173083187703512686602),(1248,436899745349500954),(1249,842273747646120104),(1250,63228831531095),(1259,123160135016604),(1260,1842034374364004401),(1261,1892464),(1264,34457669766817254566592530),(1265,47832715681824),(1267,307045703955184262902547415072),(1269,481939041164943371),(1273,63227824889878),(1274,63227824889926),(1275,10402627666),(1278,1139547610023592096),(1282,1139544862251368625),(1289,32038674276311596202786826),(1293,224854087524358),(1294,563016478237302816),(1296,1747432393037717551),(1297,27179311110),(1299,1013428677374443677),(1300,13429788193594314203180),(1301,1819489987075645487),(1307,508942496047759407),(1308,12550750355),(1318,102816082509963),(1319,4612194960923368357905),(1321,31131758528153741401669642),(1323,8855274904080005603375),(1324,517946396499173414),(1327,13060772240176380764199),(1332,8486511180284925698087),(1335,563013732679901244),(1341,17531121683048928624328710),(1343,105560699953194),(1344,62129387085872),(1347,463901001343385614),(1348,1080966175620202523),(1349,3154378774),(1350,463901001410535438),(1351,62128917250080),(1352,508942496047685664),(1355,9596829722),(1360,121510397894802),(1361,1139544861848199306),(1364,131957100691503),(1366,7181303878),(1367,7181303822),(1370,968374537145409671),(1377,1139544862251368620),(1388,544997684567400496),(1392,139104932954293),(1395,139104597319880),(1396,486447590205251631),(1397,7181402138),(1406,131955691233424),(1407,138554169589835),(1410,1049465171511795922),(1415,106114483224622),(1416,1121514518809747640),(1419,33853944816841031007215656),(1420,1080963972637270070),(1421,1013428127618662560),(1427,517972787999858726),(1429,224308023345251),(1433,9150598488137800417440),(1434,14462490573459618586630),(1436,134702255218834),(1451,139104395952301),(1459,9150404784419448447030),(1462,544999334170386488),(1471,136903225057464),(1478,2535600817008984088945030200721448),(1479,517946396499173398),(1481,1859630),(1483,102816082665619),(1487,1974318),(1488,100061397057586),(1490,14361747479),(1491,117659958247438),(1493,4966629423),(1494,56630687907887),(1495,47832514355238),(1496,151044402599570505968350543878),(1497,106114684551225),(1501,1819518574713471015),(1505,544971292731113504),(1515,1837537373954220104),(1519,1925166),(1520,10847144907794660253719),(1524,1892398),(1529,12470512453119216607250),(1533,563012083009732650),(1536,91812912316438),(1538,563003285104230429),(1539,213858702778378),(1540,32989308665885),(1541,138550948364315),(1542,53331817357341),(1543,162181455118376),(1545,108807751488354105707266086),(1546,2029376059480614297610),(1547,2029367053930761338907),(1548,136189122091238943172161781766),(1549,16624648692778191305195530),(1550,2176950012070290743302),(1552,136902151151776),(1554,68727262158908),(1555,481918149437308975),(1556,101708516966422),(1559,222654258888719),(1561,950361788171845811),(1566,224854087524367),(1575,33853944816850376856051752),(1576,4612194960923368480800),(1577,3959808032),(1578,2398310943704054120463),(1581,101167352037399),(1582,1053939631262097546),(1588,463924643527843887),(1595,2147663889),(1597,136352327213111),(1599,436899747228770336),(1604,1134986277444886544),(1606,131951865233435),(1607,200662080110598),(1608,25390246441301327309316143),(1610,136904768684089),(1612,32038674240282247750041606),(1613,562985691509022752),(1614,55313890563351764820819982),(1615,128652524740624),(1618,53331481591834),(1622,10470252679),(1625,37782510950181813489213480),(1627,102266795638811),(1630,4464621008333423632416),(1631,1053944577855856698),(1632,37480722073013039694938140),(1635,517964539514535942),(1638,1135035756072149085),(1643,32437740740622),(1644,74962256307231153843945528),(1647,1139544862251368629),(1649,8855491099955487432747),(1654,563012082338103325),(1656,74962256266689966742175888),(1660,12482633760),(1665,10469777441),(1667,1080990361923018823),(1668,3154378781),(1670,3154378778),(1671,10402258976),(1679,138548129570848),(1683,12483526683),(1689,131947905646624),(1690,9664471073),(1693,869295894763380881),(1694,4612231017211802509372),(1695,132504104444049),(1704,9298212957725321977899),(1709,14905478146905801613352),(1710,132504104591520),(1713,132504104468526),(1714,12953518129),(1716,106114953125934),(1718,544997684231667760),(1721,7932928714643803816070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec43f81810c41 0x11c37186fb096a 0x4fc09b826b0a8a 0x200a023c5810d46) (w 0x1f2c35c86f905c2 0x36e17080da876f 0xef609f869d008e 0x17bc2c785450405)) (q (w 0x8b41db83bd0a7a 0x11e09f8067008e 0x11a101c7a10b55 0xbac34f40478a8e) (w 0x1f5c34842eb83c6 0x6fe3808725037e 0x15bc1dbc9010d39 0x2340df85c709be))) (q (q (w 0x151c2a486970b1e 0x17bc20083b30f32 0x11c29e85d70be6 0x175c09f8c7b027e) (w 0xbaa0dfc53d008e 0x77c1b88461034a 0x4fc106826b0f42 0x100424683830a06)) (q (w 0x6fc4eb81330bde 0x14f42eb80670be6 0x5cc34f42eb808e 0x77c10682eb03c6) (w 0x12341b883830a06 0x118420081bf13ae 0x11c2f985ef0bae 0x14f40468067027e)))) (q (q (q (w 0x9d2023c133034a 0x1b42033c27717c2 0x260445c408d8eb2 0x4fe21987f88267) (w 0x27ca0b9c4210221 0x2c4443824b0856 0x1a7c07e80550d32 0x6c07e87991372)) (q (w 0x152c35241a581fa 0xcc0f8869a837f 0x1a5c09984610d4e 0x69424288b90e7e) (w 0x134385869a8267 0x121445c81330d3e 0x73a099c461034a 0x301c2fe813d03d2))) (q (q (w 0x6b40e641a5820e 0x7c6161825905ee 0xb1c6138183129d 0x180432b863703e2) (w 0x41406e81450286 0x5cc13b827b01c2 0x297c2bb41f1845a 0x195c12c825d14b2)) (q (w 0x60c0c48601034a 0x40c0e988031076 0x8b40f880bb016a 0xf341f9857483e3) (w 0xd2419484ca841b 0xbae2e884a48497 0x1c6a1a4c0b31939 0x148c3a343b391ce))))) (q (q (q (q (w 0xf0623085f4877b 0x1bba1e6c39d0ab5 0x1d943714401818e 0x47c37e44218dda) (w 0x12263a5870088fb 0x123628781ab14f5 0x1bc2252c4791069 0xf940f144cf8eae)) (q (w 0x140e3d088d489f3 0xc1418383f30b41 0xe621f9ca6f1022 0x11841ff439987ee) (w 0xa9c01484c887ef 0x6a45094029826e 0x156e1708c088a7b 0x15be38e804d0ded))) (q (q (w 0x3fa014c02902a9 0x38c08640ff9672 0x163c4cf415580d6 0x16062bc827713e6) (w 0xffa2c5c3b5114d 0x1ad437a45a183c6 0x8de11b86888b57 0x16c60fc811b0611)) (q (w 0x1b6039806d0bed 0x60415f82d30dd9 0x954510806d03a2 0x9d45e1821f0126) (w 0x16c399833904f2 0xbe436480a50dba 0x132c1a185c480e7 0x255431d40a589ce)))) (q (q (q (w 0xe6c22c845f0076 0xf4c21a842f10e2 0x139e603801e857f 0x128c24f83a302aa) (w 0x7c1a18aac8b8b 0x10b44384497892e 0x1aa4182442d8862 0x71466b45cd8dfa)) (q (w 0x1af437682b70596 0xade37e872b0d52 0x1802165c3390b69 0x235413d8bbb0292) (w 0x31540e545b5817e 0x12d439445d58fce 0x197e1ce83988bdf 0x120658d84810959))) (q (q (w 0x1a1e1b3893710fd 0xbaa35ac2ef1139 0x13e455042eb84ce 0x27604e897089f3) (w 0xa121a3c119068d 0xa3c18442858aa6 0xb0e16181cc8d7b 0x105a364c10d060e)) (q (w 0x25843e446f5817e 0x123443f47058ff2 0x2e4415448d86ce 0x1bf415486828e17) (w 0xa742fe472b8df2 0x2874183830905de 0xade54482b68e7f 0x1d444bb858f0881)))))) (q (q (q (q (q (w 0xdae1b589ea8883 0x167c056822504bd 0xc6430682dd0536 0x2b60a586190bf6) (w 0x89616380410591 0x97e164826f0215 0xc2425a82df02e9 0x1ca45e18973060e)) (q (w 0x167e01e89908633 0x1d640c788531091 0x1ca439083191076 0xea44a686788633) (w 0x44c49c86a7093a 0x1ab423384951172 0x1a841028d348753 0x1d5e1fe88b8893b))) (q (q (w 0xb1a3c7c11f0dc5 0x1e4e1168b8f05fa 0x1d1a3cdc4610889 0x10b432847a58452) (w 0xcac4e283d307c6 0x135e26b86dc885b 0x1e9e0aa888d09cd 0xfc1e784390c75)) (q (w 0x303424f84a106e6 0xdce234810d10f6 0xe7c1cb83750941 0x4340388cc688d3) (w 0x1ebe03a836e8f57 0x1ed6038832f0735 0x7a3dcc0e50dc5 0x4c1a187bb8bee)))) (q (q (q (w 0x37c22a8395072e 0x26f43a4445582aa 0x17123e2c1550eb2 0x11de0aa8c0708ee) (w 0xb7416f816503f5 0x1f2e41b8bc30eee 0x1f36116891304ed 0x20ec17281890349)) (q (w 0xbe40f881731006 0x200a0c4c0550d32 0xbe40f8818905ce 0x34ea0c4c0550d32) (w 0x35b20d2c0550572 0x2abc0df41f1874e 0x7c43518075074e 0xc34102869703be))) (q (q (w 0x44c35581ff0d4e 0x6fe24a889303ea 0x1540a881e30069 0x112a01ac1bf03ea) (w 0x27da0a8c26704c2 0x9940a880fb0792 0x116c068805881f7 0x1661e483dd013e)) (q (w 0x124c45085bb0895 0x1a9407d854b00b2 0xea4215849b0432 0x7d402a811303c6) (w 0x119c0df88931a06 0xd624a80350d5a 0x69409c820f07f9 0x12544498d0303ea))))) (q (q (q (q (w 0x1a5c102875680b3 0x340c07788930312 0x27e24a80e5006a 0x224c04f8d3f0d4d) (w 0x1ab204fc4951a06 0x34fc353815d0066 0x6fc147809f0d36 0x1aac01a805904a2)) (q (w 0x12544498d0303ea 0xd600d86a08067 0x6c45c40338066 0x181c38940338066) (w 0x27e3c786e680b3 0x2e3a07dc1170d61 0xf920a8c80305fa 0x77434b415d8152))) (q (q (w 0xd6c64f839a8313 0x176c2158198834b 0xb1a0ccc28f0066 0x17f4120818304da) (w 0xa4417e830300da 0x116a036c301052a 0x11da0dfc10b125a 0x42a0f8c749069e)) (q (w 0x4c2e941f588ee 0x10c28a41ff8022 0x8b413d42198082 0x9b60b483fa84cb) (w 0xae605b840d12ad 0xba20cbc1970d2d 0x87c0db42e585c6 0x6de0a28c6904f6)))) (q (q (q (w 0x23443018b2b0495 0xb9e3bf89f48497 0x17da181c56d13e5 0x10c3c2435b86da) (w 0x25dc332806b021a 0x128c05e89550746 0xea619584a7093e 0x9921fdc2fb0805)) (q (w 0x2a3c3904265817e 0x2dc05e835a87fb 0x1cb41e98c7f003e 0x10c421986690912) (w 0x135c261401f8d3e 0xebe1d784a286b7 0x1a72201c3a907f9 0x1e22206c6c50836))) (q (q (w 0x1bca1fdc97307f6 0xe42218c6e113c6 0x1e6c258444b817e 0x27d420b842b0206) (w 0x1ea2244c3d30226 0xb8c1f944b1915e 0x130e1d3865487e7 0x135e39987250e5a)) (q (w 0x1ec2033cc0f00cd 0x17ac0e742b98572 0x257437445bb83a2 0x1b441a386ae8bd7) (w 0x223423b43478dae 0x11de1a786f10da2 0x1714303cc07092d 0x55436f872d0ccb))))))) (q (q (q (q (q (q (w 0x1b9c01b86ea8cd3 0x11de23b86e6806f 0x18441b388130bed 0x22340f881550db6) (w 0xd3c20e866908c6 0x19a608680710216 0x1b7c39d82e31005 0x59403346af8e02)) (q (w 0xaac43686f28d63 0x153c3e846c58de2 0x1dfe6868be88eaf 0xb7401e81f71829) (w 0x211c3ac874905be 0x1ccc11682c9059a 0x1712164c0e50dbe 0x33020f8c1f10872))) (q (q (w 0x16c43df87450536 0x49c2a580568e8b 0x349c06c87450d02 0x2fa23a2c5df0dda) (w 0xdbc5f4478f9516 0x1e3e3bf878f0212 0x1e6e3ab85470dda 0x11ea3d4c0bf02a1)) (q (w 0x196425b83b1041a 0x1142fb86030c9e 0x2f405b81cd0ed6 0x1a5c0f688e5020e) (w 0x117c1ba86ab0a9e 0xf4c08b811f088a 0x1a7c4ed869b01ca 0x1a74262879b0066)))) (q (q (q (w 0xdd60f88748808b 0x12821d8c7570de1 0xe9c3bf8a8f08aa 0x11ee4ed87570dce) (w 0x196430789d90e7d 0x1bcc43c8a1d0972 0x1bac15d83670e8a 0x152c262877f01ca)) (q (w 0x11ec2a389db0762 0x2c436d42bb808a 0x2bac32583da8763 0x2fc1d886030c62) (w 0x1c4035854b016a 0xdd43ac87490dee 0x1ee402280f10da6 0x11615d87010dc6))) (q (q (w 0x1a5c15dc6770d49 0x1a6c072854b0a9e 0x11602280330d3e 0xec61cf84750941) (w 0x1821edc2270541 0xe9c3b94061980e 0xb740fb806688f7 0x1040e8406785be)) (q (w 0x7dc42544b7829e 0x183e423810f03e6 0x1bb2318c0750d91 0x482325c6e7132e) (w 0x36c36041218ad2 0x20da06dc6f10dbe 0x10dc209406780ce 0x104e1d8888d0c86))))) (q (q (q (q (w 0x42a2b4c0bb021d 0x9ea327c10f187a 0x1ebc39942c5858a 0x1b063d786ec8cef) (w 0x323a364ccbf0dcd 0x30c3438813001a 0x121c1a7836702aa 0x1bc437386eb0da2)) (q (w 0x2cc37786968e8b 0x1cb43a480c318a6 0x100406147578e2a 0x1dce1e4816e8ed7) (w 0x207c295477f8846 0x14ae20280070d1e 0x204c28780710a09 0x19cc4b1875910fe))) (q (q (w 0x14ac3d1874f06ce 0x1d5c3a480b30efe 0x14162a285530bbe 0x27d403483410f75) (w 0x1a5c251849f0eb2 0x2cc00f84050dde 0x1a7c3a480b7017a 0x1d3c387401f808a)) (q (w 0x1a7c0228757003e 0x7e02285050a8a 0x7c36b8cb70cd1 0x177c02285450e8a) (w 0xb840bd401f8aa6 0x80c1ba80da82f7 0x18d206dc26b0d92 0xde40a08277034e)))) (q (q (q (w 0x121c23b8bc3106e 0x1bc437582ab0dd2 0x36c077804504d6 0x80e072866881b7) (w 0x220c3e542ab84d6 0xaac3a7871b18a6 0x1514155c0db045a 0x7e2a985df003e)) (q (w 0x194a0eec18103b9 0x22341d384630a62 0x1bc43258a8f1112 0x1ba427086ed0dce) (w 0x177c02286f10dda 0x4521a0c507003e 0x1b7c34b80b30dde 0x20c2202c6770e96))) (q (q (w 0xb9a23bcd0d08f6 0x1a62173c69f0866 0x11dc34b82e70ed6 0x11ee022801f080a) (w 0x43441d805f03b9 0x4ec00a8165183a 0x77c16082dd05be 0x2f0c14b88370eee)) (q (w 0x8b403986970592 0x11400f847b04d6 0x4ec147870482cb 0x20641fa85e70156) (w 0xcac15f40ab8802 0xb0605b83d312ee 0x16540d388531321 0x1b5c11e883b1786)))))) (q (q (q (q (q (w 0x2cc160869f0156 0x1d240aa869700e2 0x1c4c62987170eb2 0x7c0b2874f0e36) (w 0xd0428380ab808a 0x2ec16e814c82cb 0x20dc3bb81f303ee 0x1b641168bc30c1e)) (q (w 0x223421b895e829b 0x8f61d38a8f132e 0xb9c3b584770d2d 0x7c022826b080a) (w 0xb2616486f08583 0x5942ef80db0da1 0x177c15586dc81b7 0x193a155c165003e))) (q (q (w 0x184432180ad180e 0xdac2658963065e 0x138425a81f303ee 0x5343af8653086e) (w 0xaac1d38a8f132e 0xb2444680db0156 0x11400f82c100e6 0x17dc1e786108157)) (q (w 0x5bc19389631026 0x1c54339836706d6 0x1c5c45a875f0032 0x1c54373871b0e26) (w 0x59405587a30e9e 0x19a00fc045003e 0x8b45e18297197a 0x772033c7210db2)))) (q (q (q (w 0xa7458b40ab83be 0x7c35640ad8bca 0xb8c2c88c2481b7 0x10e42a085c6829b) (w 0x13842c88751086e 0x1bc437686f30dd2 0x1cec11e873482cb 0x17a20eec5070e4e)) (q (w 0x7740a6873308ce 0x7c2a2804502ca 0x18bc209414d8d42 0x22741a684a082cb) (w 0x171c1778cb3086e 0xa5c41b81410d8a 0x26c0b2823304d6 0x15d450e80a50aee))) (q (q (w 0x1bcc37484870b22 0x15da0b2c6f10dd6 0x14a428841dd87b6 0x166415042ab830e) (w 0xa8413581dc8543 0x17520eec26b02d2 0x38406e822714a6 0x1a5c36687d3184e)) (q (w 0x77418242a18e5a 0x7ea0eec97305c6 0xa4407085fd00c2 0x7040ee86df0d5e) (w 0xc140b482ab0542 0x1c9439684b512e6 0x59406d82e30aa6 0x186022801f029a))))) (q (q (q (q (w 0xc1423a829b0159 0x2b6171897312f2 0x152434b8c1d0fa5 0xa742f281af015a) (w 0x344b983050536 0x77617185530186 0x137436c80a50f2d 0xa5c14d829d0e32)) (q (w 0xc14056847508e2 0x7742c882e312f2 0x154c06d80610b22 0x11400f814d02ca) (w 0x148c2718bd680c3 0x1cb43998811105a 0x203c39440ad8e4a 0x1e5c25a80a481b7))) (q (q (w 0x6bc06d8d3d0e42 0x25e42f2847508e2 0x5a40568591143a 0x1ab417189730f12) (w 0x7c022816500c2 0xfac3cb4061829a 0x29438c816912c6 0x15d418287f1143a)) (q (w 0x1c742c882e312e6 0x1c54373871b0e26 0x7c0a680610f46 0x6bc288401f808a) (w 0x2c45c74061830e 0x170c00a84a6815b 0xcac2e984cb0296 0x183434f8619096a)))) (q (q (q (w 0x70435186a50042 0x18c434b40db808a 0xa5c14e82fb01b6 0x36e16f82dd003e) (w 0x181457489410a29 0x1ae40a6c4b50316 0x53434441658d76 0x59424288fb0d16)) (q (w 0x152434b81eb03ce 0xb7416f80db0612 0x154c355801f05c2 0x36e34d80450a8a) (w 0x35c2ad823107d1 0xa7414d86950d4a 0x1dc34b40d7860a 0x35c24288fb0a92))) (q (q (w 0x7c34d80db060e 0x1de35685450d56 0x158406bc1b106f5 0xa6c14e82fb15b2) (w 0x141c35386a309c2 0x163c5b686a681b7 0x1a8c34a84850be2 0x335a06dc0db05c2)) (q (w 0xf320a6c17b0b3e 0x17cc25681658a42 0x53434a8485024e 0x7e40f681f30cf2) (w 0xa6c35386a309c2 0x36c1828307053a 0x11403b86ab0a0e 0x91a06dc69b003e)))))))) (q (q (q (q (q (q (q (w 0x148429285f50c8a 0x2b6434f8131090a 0x1a9c01086a30d2a 0xb8414e82fb0d4a) (w 0x2cd20a6c2df05ba 0x1834265817b8032 0x1d940fb875f096a 0x1aa43e186bb09c2)) (q (w 0x15e0938056830f 0x5942fa41b18d12 0x2db4215858f0952 0x16c40d884e10ff2) (w 0x2b40c384850d4e 0xc2416f82dd05c2 0x5ec45a40ad829a 0x1d7c03081ed0c1a))) (q (q (w 0x1a9435386a3096a 0xc1c41b829b053a 0x1a6c06d80ad060a 0x11403b86ab003e) (w 0x5a462740618d5a 0x25cc3c487f10bca 0x164450e869b05c6 0x141c2a980610d56)) (q (w 0x294106864280ef 0x8425a86050d3e 0xdf40d786a50d46 0x1fc40b4829b0bca) (w 0xb8c2c88973060a 0x7c03b86ab0d36 0x1a7a03bc061008a 0x843a881310c8a)))) (q (q (q (w 0xdf40d786a70d46 0x1fc40b4829b0bca 0xb8c2c88973060a 0x1dc00f86ab0d36) (w 0x7e34e8061008a 0x1861d38455132d 0x49c1da88591665 0xa2a03bc48509b6)) (q (w 0x7cc42440ad82b6 0x36e423806b03ee 0x2f7a0a6c54906bd 0xb320b2c10d00ea) (w 0xa3c10f83090156 0x30c056815b156a 0x2cc086805f006a 0x11468686970216))) (q (q (w 0x2ae3cf869b0d56 0x2b4230828f0ff5 0x1102056c4330242 0x1c5c389816f0816) (w 0x1f220adc4bf0e2a 0x2db4195829d0296 0x17ec30c86a70d46 0x2f4135804500d6)) (q (w 0x163c086810b016e 0x2b40ad84bd0a36 0x59425f8d0d0d2e 0x2ac34f810b0166) (w 0x1aac0a6801f008a 0x1b72055c79f0d36 0xdd436c40ad83e2 0x2b608580ad047a))))) (q (q (q (q (w 0x52e36e80b10e2d 0x42c086800f01b6 0x1dcc2d3415b8d32 0x12fc08580b30116) (w 0x56c056815f0a0e 0x53400f80450156 0x1ab43cf869b0d56 0x1e7c172869a803f)) (q (w 0x10ac0df40ab803e 0x1e22056c4671122 0x2ac00f869b0a3a 0x17dc515873e803f) (w 0x2ae50e8069185e 0xafa00fc01f0d39 0xcac1f18391017a 0x22e400f415b938a))) (q (q (w 0x40c1c8875282cb 0x197a0bdc0330d3e 0x271424483ef020e 0xcac222839107c6) (w 0x61e019869f0e4a 0x56c0d7c0450d45 0x5ec0c380330d3e 0x5ee022801f02ca)) (q (w 0x1ac253843510f9 0x117c3c2810700e2 0x25d20d8c0330d3e 0x11444bb8417086a) (w 0xf8c236846b0362 0x6fe019869f0656 0xf2c1b186451159 0x19b432b845b08ba)))) (q (q (q (w 0x11444bb41dd8c7e 0x7744aa81b10c8a 0xcc34f832b0cae 0xd9c4aa81b083bb) (w 0xcc34f832b15d6 0x21f400887c88363 0x102c21a84090222 0x1e1447f83948023)) (q (w 0x105a0f5c32b08be 0x7c6195878508ae 0x41c05e824b124d 0xf540d884a706d2) (w 0x11740fdc0330d3e 0x12bc230842b08b6 0x44c36383bf11f6 0xc042b0420d9372))) (q (q (w 0x12b4215839d0ff2 0x138408984850102 0x6c40ee84ba8103 0x1384040824f116a) (w 0x26e4019869f0d4e 0x1e7c10686a68103 0x5ec0b281af0d56 0x440fd41b1803e)) (q (w 0xcc34f898306d2 0x20422e845b09c2 0x6bc355879f041a 0x11400f817b02ca) (w 0x83404081bf0362 0x1aac0bd81650f3e 0x1a74022801f035e 0x7e2a7853e8023)))))) (q (q (q (q (q (w 0x2062a3878f0d4d 0x1bca0b2c1f70611 0xfdc63f417b91b2 0x59614a8164835f) (w 0x183a038c0710ad1 0xcbc5d541b1817e 0x198430e85f70322 0x55428786870356)) (q (w 0xd9c4098515069e 0x64637484870dd6 0x6440a6c0e50299 0x6ae2a985df0a8a) (w 0xe3c45083c910dd 0x23641c8810f0d3e 0x21c20dfc8910856 0xf8419e83e7001a))) (q (q (w 0x77645084270c8e 0x77434f80bd0859 0x3e406f81bf0166 0x22441d1842b0f56) (w 0x1ba4379846711b2 0x6fe153823a81f3 0x440d5814d01f1 0xd9c2a286ea829b)) (q (w 0x6bc37480750f0a 0x152434b85a10d3e 0x1a5c5d689e08357 0x15241b3891501be) (w 0xe8c2a286eb006e 0x119c46c8891073e 0xde0d586e90de6 0x94a0d5c1ab0d59)))) (q (q (q (w 0x53401b81ab05c6 0x22a01bc0110102 0x1b045ef408b818a 0x5346298bde829b) (w 0x204c0aa85f68357 0x12841b38497065e 0x123c37584a3155a 0x23c3e241af8dd2)) (q (w 0x101c3a480b307ea 0x1f4420081af04d6 0xdc04081ab035e 0x180c3d889f483bb) (w 0xfc00780b711e2 0x1d243ac8ca508c6 0x5340728c7f0e6e 0xff419489f4829b))) (q (q (w 0x2dc30186430f62 0x3294231803f001e 0x31fc39b87490eb2 0x1a7c0a681af01ca) (w 0x2de01b808103ba 0xe9c3a482b9151d 0x31fc232827f0e6a 0x6ae01b81aa829b)) (q (w 0x1a7c0f183ff02f5 0x1ba424786eb0caa 0x119c4cb890a835f 0x78c0d783ff0d5a) (w 0x11841ff814c83bb 0x6bc0ee869f18fe 0xdc00880810356 0xf8201bc6a1016e))))) (q (q (q (q (w 0x108c21d8625067e 0x42c34f80b3016f 0x22bc21583ef02f6 0x123c030834f132e) (w 0x16f437686d10ed2 0x6442ef80f8829b 0x171207cc5530022 0xb7c3118193092e)) (q (w 0x200c05a8c070c02 0x314c0aa841d1076 0x1d243ac800f0d32 0xc6207cc0f901ca) (w 0x1a6440182df01b6 0x1d643a4800f01ca 0x20400880f9029a 0x21ba06dc1ab006e))) (q (q (w 0x1684379889117e6 0x1ec420a40f9880e 0x3e434f832b017e 0x1c400186030c92) (w 0xd9c409834f02aa 0xe37486d10dd6 0x1b840ab81550cc9 0xffc3a480ad0e5e)) (q (w 0x3e600180e503c6 0x31fc23083ff0861 0xc07c869f04fe 0x20400881ab01b6) (w 0xea2001c6a1006e 0xfec39740378f62 0x1ee03d872681b7 0x38403782df1091)))) (q (q (q (w 0x5943b8836f1522 0x107c1ef80c881f3 0x127418a40c9884e 0xc2c09c414d8226) (w 0xc320abc2b1055e 0x21641e2417b83be 0x19644a74191895a 0x37450d81830c02)) (q (w 0x200c6138225058e 0xb0a0c9c143045a 0x64c0b981ab820a 0x9dc147811302f6) (w 0x1a7c132822d017e 0x5ce02a86990066 0xc3441f828f11a9 0x77c0f481e50286))) (q (q (w 0x38441886cb0fce 0xcc34f8113020a 0x5ee35280550d32 0x15434c80bf12b9) (w 0x1a5c00f80330d3e 0x1b8200fc69b0a9e 0x1b6c36e856b17f6 0x3cc393419389ba)) (q (w 0x8b43b88c17028a 0x9920c9c18b0326 0x1a7c34c8173028a 0x18da0b9c0550066) (w 0x24c11382f70c02 0x1f4c284806f00d2 0x1d1c07787491182 0x1b641a38cb7011a))))))) (q (q (q (q (q (q (w 0x1540b9818b05f2 0x8b44604173803e 0x1540c985df02e6 0x1c9a0b9c6a5003e) (w 0x79441f4193823a 0x64c39041af83d2 0x77c5d982788327 0x64c0eec539028a)) (q (w 0x64e02a86990226 0x1d240e981bd0fa5 0x1a9402a8cb7011a 0x302a046c69702e6) (w 0x72a08ec831023a 0x1cd20dec18b035e 0x6f438b81e5815a 0x1a7c05d827300d2))) (q (q (w 0x22bc08581d3021a 0x1bc0d7411d823a 0x14e40a28a87182e 0x62c3a980e11062) (w 0xfc40b5883e835f 0x6b417b80ef099e 0x72c31b866f0792 0x1a4617857302e2)) (q (w 0x87c110827304de 0x1f4c08680b50176 0x177c0d7810b03a6 0x12fc17c808d023a) (w 0x5cc352818b003e 0x149c17b408d8d2e 0x1c8425c811915d2 0x77432b86370e26)))) (q (q (q (w 0x88411585df185e 0x74c3e981930222 0x1a7c34c817b017e 0x5cc04681130066) (w 0x7c02a82f90d2e 0x7c351408d8d4a 0x4665eb899681df 0x46450d80bb0e91)) (q (w 0x20c4605852309c6 0x13ec35086a50ea6 0x2b4393411d803e 0x4663018118815b) (w 0x46401f803d0a25 0x466086852309c6 0x2d435086a50d5a 0x2b40f2810b0176))) (q (q (w 0x1a8408e88af0d3e 0xbda08ec01f09f6 0x18cc33585a506e6 0x63c2bb8c0704ba) (w 0x8b441d84b50352 0x42c05d80b51006 0x78c1ff820282e3 0x22bc34f86a302e2)) (q (w 0x13ec08e85df01ca 0x1a9400f805505f2 0x2fc3e6411d8d42 0x53417c815682e7) (w 0xa3c09f86ab02af 0x1a9c019869f029a 0x23408e86a10d46 0x1f44046c54d003e))))) (q (q (q (q (w 0x4fe21c83ae823b 0x5360a282c5150d 0x1a7c05f810501de 0xcc04686970d32) (w 0x2392077c055023a 0x1a5c077817b817e 0x1a64019869f011a 0x532046c055023a)) (q (w 0xcc34f80bf020a 0x1f442a4808c81df 0x63e0898d5c823b 0x15434c80ef0ea5) (w 0x63c34b88e5003e 0xcc34f80bf011a 0x1a6c08e80550d32 0x3be0308a8e811b))) (q (q (w 0x28a08ec3bd0f49 0x28e087827b00de 0x8bc11183310239 0x16e413d875509ca) (w 0x1bac36886e9028a 0x1040d38c98823b 0x2ec0848a87151a 0x10c20c4041816a)) (q (w 0x232021c06b021a 0x15434c806b8162 0x1ae035810a831f 0x64e34d84fb01ca) (w 0x15424286bf0f21 0x6be215877a835b 0x1df422d88cf10f5 0x3941f1833f08c2)))) (q (q (q (w 0x44c2268cf10322 0x646019869f017e 0x1e1c21584a70bd5 0x7c43a941bd817e) (w 0x1a5c03a811103a7 0x1a7c05f801f0a9a 0x1540c986990066 0x136c2b6880483bb)) (q (w 0xc5a0f2c08d00aa 0xcd20c7c1e5031e 0x1a7c00f8129037a 0x15434c818f0066) (w 0x5343a941bd811a 0x53634b874d00ea 0x5cc57e88c30095 0x5343ce8191036a))) (q (q (w 0x1a7c05f81bd0d36 0x1a64094818f0066 0x7c0468055097e 0x349c035414d83ba) (w 0x1ae02a8699029a 0x2fc088811306b9 0x1a640198d270d3e 0x221c035814d00aa)) (q (w 0x2532035c14d00d6 0x4140e941298252 0x2e7a0a6c0330d3e 0x5340b9c11100ea) (w 0x1a640588129062e 0x1ac0468055003e 0x1a6405f8172803f 0x1540c980330d3e)))))) (q (q (q (q (q (w 0x7e00f8d2700d6 0x1cd2035c2290fe5 0xecc2198891151e 0x1ac574408d8242) (w 0x125c309833280d7 0x3040db84168243 0x31a4141831f11f2 0x4a628381450656)) (q (w 0x5362b98c330c79 0x24a20b9cd070fe5 0x81434b418f8756 0x1bcc0c786808323) (w 0x93c1d58aac831f 0x295c12d41938d26 0xeac1ca41b78d02 0x1a041b385e1098e))) (q (q (w 0x1bb437986eb031e 0x64e0c98734831f 0x1a5a0acc1590d2d 0x7040d1415382a6) (w 0x6760ce86968347 0x1f20dec1db0d2d 0x76434b407d8382 0x7560ea869683a7)) (q (w 0x1a5a0ecca4d0d2d 0x3b434b41db972e 0x96012869681db 0x1a5a0eec4250d2d) (w 0xb6c34b41e591b6 0x7060e08c5c83d3 0x1a5a0f8c7110d2d 0x159434b41f78f1a)))) (q (q (q (w 0x55e0ab869683f7 0x1a7a101c8c30d2d 0xf4c2c042058066 0x88600f8010841b) (w 0x22e2113c01f0d39 0xc7c0364229803e 0x17644c58b0480db 0x3045d8422b8bb6)) (q (w 0x8c60a2827b063e 0x2a343ad803d0a79 0x8c4338423b8dd2 0x96411d822d05be) (w 0x7b454881650eca 0xa3c33d83fe8463 0x8ac34f42478eca 0x9ec215870b051e))) (q (q (w 0x514547899704ea 0x1bdc37e848b045a 0x92e00f86e30df2 0x137c2b080d70ab9) (w 0x9640f685df0332 0x35c118869e81af 0x16f454881650eca 0x35e353824b0bbe)) (q (w 0x7c37181290df1 0x91c29b85d68333 0x91c0b98720848f 0x12cc2d0869f0332) (w 0x2f7c28380d7005a 0x1d740ca40d78442 0x9e401e800f0352 0x2a343ad8a5904ea))))) (q (q (q (q (w 0x4f43384173828a 0x8b416f8a5905ba 0x7b451b81730dd2 0x35e11480d68333) (w 0x5ce0f68173146d 0x1b602d806d14b1 0x20a436388fd1371 0x2c413d42478112)) (q (w 0x8aa125c6f9028a 0xa3c34f822b8886 0x16f428387650462 0x9ea118c2210bbe) (w 0x92c118805b0296 0x9ac00f869b045a 0x52e5ef80d7092a 0x2a440b282910475))) (q (q (w 0x1b8c376842103da 0xa3c0284231803e 0x27f40b981b7076a 0x7c37486e30dda) (w 0x8845ef80d70a0e 0x17da028c14b0226 0x2a3418f827b001e 0x60c33885fd028a)) (q (w 0xa541488225058e 0x8140f6819905fa 0x1a740368183845a 0x7c0a5820500a2) (w 0x177c2de850704d6 0x352028c22117be 0x27f408985cd0eca 0xa3c24284df06ae)))) (q (q (q (w 0x16b41ff84a50cc6 0xb42f684b31052 0x35c5ef805108f2 0x1ab2016c221003e) (w 0xb4283822707f6 0x1bc42440518d36 0x7c248406980d2 0x1442838231005a)) (q (w 0x84a036c22900a3 0x84c36340d5824e 0x49e08989b901af 0x186a0a5c01f0041) (w 0x84c340419986aa 0x3ee08980fb0236 0x6de1028c0b0f51 0x3ec0db82e30ffd))) (q (q (w 0x89c110806d005a 0x30411285f680db 0x3ee120827b063e 0x1ab2028c06d00a1) (w 0x7c001402d805a 0x39412f406d844e 0x89c01682e30f12 0x84c4dc402d8d36)) (q (w 0x1a6c09486a2836f 0x144016820517be 0x119c4e0402d8a8a 0x7c37b87b90e06) (w 0xb62a5802c80a3 0x296416f82dd0d61 0x4a611683050612 0x32e17180cb0ef1))))))))) (q (q (q (q (q (q (q (q (w 0x896060814304f5 0x27c00f80030dc5 0x82437b409f803e 0x1bec3dc81708413) (w 0xb400f86f90dee 0x27c00f80030bbe 0x5c4001805082e3 0x542001c01f013e)) (q (w 0x59c2da82a301c2 0x81405f826511aa 0x16441558599045a 0x12d42bd83d70aee) (w 0xa028c205045a 0x1c7a001c01f1172 0x1c54394872d047a 0x19e0338724813f))) (q (q (w 0x2540f982dd0fc5 0x2e3c18483050292 0x1c820a4c16514b2 0x8ac5d241518bde) (w 0x4a4033828f0c1e 0x8b41358151096a 0x8641e08aea8253 0xfb41ec858f04d2)) (q (w 0x149c290857b0aee 0x59e1b3850f0a4a 0x1a7a0b8c4430af9 0xb435241b18362) (w 0xa5c1b581488457 0x5943c5866d0b4a 0xb7411684b50af6 0x9ac033821105be)))) (q (q (q (w 0x5c4391869e80cf 0x15ec2bb83c90b1e 0x19c351822d096a 0x1a6c34e85df0456) (w 0x19e353801f0006 0x1bf40a4c16d0df5 0x8820b6c6f90e06 0x15dc1e4858f02e2)) (q (w 0xc09481b10af6 0x7c0b680db045a 0x36e34d802d00ce 0x9ac06d814b06b5) (w 0x4206dc003005a 0x36c001801f048e 0x46c109868a8253 0x1ab20b8c1131042))) (q (q (w 0x1a740b886a300a2 0x4a434d80030442 0xe00f802d01b6 0x1d9c29c855515d1) (w 0x1be437e86fb043a 0xbec52c405184d6 0x8b461381450a72 0x7c02886e281b7)) (q (w 0x15d2028c003005a 0x103c3f2857b04ae 0x139406080b9107a 0x1bb408e81450fe6) (w 0x1ba424385b90dd6 0x144001802d04d6 0x60c14b81728183 0xc01687290e3e))))) (q (q (q (q (w 0x81406085df00a2 0x10a43c9411d80ce 0x30408e818b01b6 0xc1358067040a) (w 0xe4c2dd406780a2 0x1bcc0a287f310f2 0x1ba424386eb0dda 0x19c0288003005a)) (q (w 0xb43b187288183 0x30403380510006 0x62c06d807a823b 0x3ec102407b845a) (w 0x47406582e3028a 0x8b403d872f0e3e 0xc02880670182 0x1465f48003805a))) (q (q (w 0x1dbc08d82130d25 0x8b439c40678226 0xb4028801f0dc6 0x11600f804480f7) (w 0x30662880f90e5d 0x30439a80f30e51 0x3e433840c1845a 0x1d94548829105be)) (q (w 0x8b42ef85bd02ca 0xb7416f8c1a8197 0x309c60b80e101ba 0x32c3948ce30ee2) (w 0x114262869b045a 0x144016807b0006 0xc060869a8007 0xe016805100f6)))) (q (q (q (w 0xb7416f80b91831 0x309c01d8793107a 0x1a94365818b0ee2 0x814016822d044a) (w 0xbfc0d5403b83da 0xec3948771184e 0x144113869b045a 0x532001c003005a)) (q (w 0xc016826b0eea 0xec5f484be8077 0x175a022c221005a 0x1143528ae90a42) (w 0xb4110803b0966 0xee356869b0006 0x1a9c2de83f30d49 0xec110802d0006))) (q (q (w 0x8a4001c2270d36 0x1a4c57f88cc8077 0x88408980d6808b 0xc01d801f1372) (w 0x23ea01dcb9f0007 0x7843ad4051890a 0x514035407b830a 0x1bec37c821d0316)) (q (w 0x1a8c06d86a480d7 0x177c016801f00d6 0x168a035c03b0d36 0x53413085d70ac6) (w 0x9ac25f806b0ae6 0x151c1108003005a 0xbb40dc406b8006 0x17fa05cc3050612)))))) (q (q (q (q (q (w 0x9d413c82ed03ce 0x1a2060c3050612 0x1d6c543807b03ce 0x1ac3978d510e4e) (w 0x89c01d869b005a 0xb464d803a805b 0x8a4016c2270d36 0x26e404e82208077)) (q (w 0xec0168113003e 0x151c001402d8006 0x25ca001c699005a 0xffa016c72f0f6e) (w 0x52c036403b9542 0x9e013820a80d3 0x35407286ff05d1 0xc113806b80da))) (q (q (w 0x145c345407b8442 0x1a6c03d8bdf0552 0x8da034c0690d3e 0x1be4374875300d6) (w 0x88400f800300d2 0x78c2c540698d4e 0x1fdc37d407b8bba 0x206a065c01f0d06)) (q (w 0x35e34086eb03f2 0x35c527816f0d15 0x1143fe83c90196 0x1ec1ff88a700a6) (w 0x1b45ef844303c6 0xe840f5404580d2 0x3541b386551a4e 0x1ac00140538dd6)))) (q (q (q (w 0x1ae25e86388007 0x1a7c113800300a5 0x1b41108bdf008a 0xb41f981928007) (w 0x89c0358003031e 0x16f400f80450d3e 0x1b41108bdf097e 0x1c9a001c6a700d2)) (q (w 0x12fc38f806b07e6 0x4402285bd17be 0xc39086f90dd2 0xe034806d003e) (w 0x7c00180750819 0x46110806d01aa 0x1b8c03a8cd70d65 0xadc3d7802d803e))) (q (q (w 0x2fa4001801f0022 0xb406a840c8007 0x88400f806d00ea 0x1a9c00187af0006) (w 0x6dc00f88b90007 0xc1108113003e 0xc00f86c68023 0x33e45cf80038022)) (q (w 0x26e404e88b88023 0x7c11080110226 0x93c2e940038006 0xa008c7270e5e) (w 0x754187401f857a 0xb6001819701ee 0x28e4022c67f1585 0xc01682b305a6))))) (q (q (q (q (w 0xe4c069847280a7 0xef439d4069932e 0x1fa439e406d8e4a 0x1b6c396872f06c2) (w 0x22d403486e0813b 0x4fc25a83bd0a2a 0x32e676872680d3 0xe3c069406980d2)) (q (w 0x5442098c050a2a 0x1a603486dd0e6a 0x1d1a069c06d0e65 0x29ea06bc7130716) (w 0x43408780910432 0x77c0d3818900be 0x22d4540813b0032 0x7c25a84e10ebe))) (q (q (w 0x249200cc0690196 0x50411187f5086e 0x16141d8888d111e 0x1c8439a81510b96) (w 0x1b8200cc0190dba 0x32e69e829f106e 0x36e0018217040d 0x1c5206ec2d70005)) (q (w 0x8e400140d781ae 0x39611f800281c3 0xa079c19b0005 0x67c00140f78342) (w 0x3ee167800281f3 0xa074c0e90005 0xb4c00140e781ce 0x4a616c8002823b)))) (q (q (q (w 0x6520a5c2d50005 0x7c119414d803e 0x5ce3d6800282df 0xa0c1c1970005) (w 0x924001418b833a 0x64e1218002831f 0xa0cac2870005 0x14bc00141979472)) (q (w 0x6760ec80028337 0x25620cfc01f14f5 0x1f7400141a1803e 0x6c64e180028357) (w 0xa0dbc5870005 0x16a400141b983b6 0x76e00f82f483b3 0xa03cc0790005))) (q (q (w 0x13c00141eb8c2a 0x3b60768002809f 0xa0fcc3ad0005 0x134c00141dd83ba) (w 0x84631080028417 0xa10bc7db0005 0x1a14001412f825e 0x7a60f480028443)) (q (w 0xa112c53b0005 0x7400142278992 0x8a61598002803b 0xa015c02b0005) (w 0x75c00141bb8376 0x8ae367800283af 0x18aa116c6e50005 0x9140014231803e))))))) (q (q (q (q (q (q (w 0x13602680028467 0xa0f8c1f10005 0x7ec00141f783ee 0x8de3d9800283f7) (w 0xa11cc56f0005 0x136400140298052 0x8ee00f848c8007 0x59a020c01f0081)) (q (w 0x7c0604167803e 0x157c183848a803f 0x30629381a70352 0x24c04a84dd0af5) (w 0x3040cf423d816a 0x8fe01e819e8183 0x90639688170e75 0x22e2121c4791585))) (q (q (w 0xedc0c4415782ae 0x189c1134245952e 0x16cc1134249855a 0x10cc04187248497) (w 0x20e34f84110daa 0x13743708b670ae9 0x95e241872484a7 0x7dc072c0e50b19)) (q (w 0x9665ef814b0306 0x60c12c80070089 0x96606e8bdf0296 0x32e06588370db9) (w 0x96e64489670d25 0xa1412d82350e4d 0x10dc1a686b4846b 0x1cd446c82230b8e)))) (q (q (q (w 0xce42e582cb02a2 0x32c39086dd0b0a 0xef4370425b813a 0xe042e5425d8db2) (w 0x9860928d1e84bf 0x1a434a81e51a3d 0x20a0f2c0d317be 0x794019820507a6)) (q (w 0x20e5ef80d70d4a 0x149c370816503b5 0x96c12f82550a46 0x34c0b680690196) (w 0x47c034c09d0f2a 0x60406b808302da 0x20e06e825917be 0x11fc547842b1135))) (q (q (w 0x7ec56180330d4e 0x60c07c814b009a 0x1841a781f48197 0x4fc36986f913ce) (w 0x10cc44d869e81a7 0x2a8c23f8a8f0856 0x3e40c581fb0296 0x42a06bc0830d4e)) (q (w 0x10c03089970c0e 0x35c39986df0072 0x35e07c85df013e 0x1a9402c84c308f9) (w 0x20c06580d7040a 0x32e06e86a101f2 0xc4c130880d1a65 0x18ea06bc22b1ad2))))) (q (q (q (q (w 0xc84352836d06e2 0x2cc05a8427066e 0x156413b842b086e 0x59609f800d052e) (w 0x79658c88d90dc1 0x59412083670e59 0x8240a5821f03ca 0x1c341e483dd01ae)) (q (w 0x1a7c35381d703ee 0x12fc0c08083011a 0x208a041c0cb01f2 0x81401986a30ada) (w 0x20c10284d70197 0x20e35080dd01f2 0xb4352860b04bd 0x3e40c0808301a2))) (q (q (w 0x35e1bc86d8805b 0x171c250858f0781 0x59629085550aae 0x5920fac3790e41) (w 0x1c920b2cbc3052e 0x35c0fa816506f2 0x177c04f879502fe 0x60407c802d00d2)) (q (w 0x64411a880a805b 0x1a54130831303be 0x239c4cb40198032 0x1a9402980190e66) (w 0x47200ccbdf005a 0xb41148197008a 0x6a4183402d97be 0xf411e819f034e)))) (q (q (q (w 0x5b4085810d0176 0x6401681e500d2 0x6604180d117be 0x301c69984970b91) (w 0x49401f828f00ca 0x1f3c28980eb061e 0x42c0c0818b03aa 0x108a016c0d1021a)) (q (w 0x11fc547803d8856 0x42c059802d023a 0x1a942b8808301a2 0x1a9c5ef84bf03ae) (w 0x17cc29085f10b1e 0xb600c804d03c6 0x138c4cb804309cd 0xb439286df0216))) (q (q (w 0x1a9c0f185f30a42 0x6404180d1009a 0x301c1b28610805b 0x144c2ac803f086e) (w 0x14e09f8165052e 0x2d402981f3047d 0x43434c800f1786 0x177c04f80d30216)) (q (w 0x10c30340538d4e 0x1b7c01c810b132e 0x177c04f86a700a6 0x3445ef8019005a) (w 0x1e9c41c40198106 0x42c05d80b50232 0xb408c873a805b 0x1a9408580bb016a)))))) (q (q (q (q (q (w 0x794046869f015a 0x3445ef86a70032 0x32c35540198106 0x1b7200cc6a10032) (w 0x544394823b00e2 0x2f7c06f80e301de 0x118c21580b6805b 0x101c2de841d151e)) (q (w 0x329408580b3021a 0x54411d872880a7 0x8f4007805302aa 0x2f7c016810b021a) (w 0x1c8422586dc805b 0x1a7c20184b100c2 0xea016cbdf005a 0x15cc31e818f0b42))) (q (q (w 0x645ef84bf005a 0x108c312815c805b 0x14e409823a8077 0x265c40985f7092d) (w 0x2bfc547815500e2 0x79435385c10e5e 0x640ab802d17be 0x26ca00ccb9f0d42)) (q (w 0x12d4029402d8c9a 0x554393872f15fe 0x10c40980c080c3 0x1a9c02a836706f2) (w 0x482034c115001a 0xd9c4cb83a70866 0x1a9c09f806907fa 0xd9c021805280d3)))) (q (q (q (w 0x34353806904ae 0x177c04f8043822a 0x1a6666899680a7 0x10e35380530086) (w 0x1a9402c81610549 0x1543538043040a 0x10e5ef8019173e 0x554029c7b50475)) (q (w 0xd9c0ad82051026 0x1c4c38a871b0f46 0x2a021cbdf0086 0x8cc296808b009e) (w 0x2f7c25f804302e6 0xa40fb40438032 0x34409440298306 0x76059801d0216))) (q (q (w 0x62401d82eb1409 0x56401181dd01ba 0xa400e83f5000a 0x6e409c400597be) (w 0x92409a8005003b 0xdc1f18956800b 0xe9c1a7832b0722 0x59a01bc71f0e12)) (q (w 0xa425a811d043e 0x2f7c01b8249003a 0x1c1c077870e803b 0x4d43538037003a) (w 0x182002cbdf000a 0xe9c2f08aad065e 0x2b200ec069096a 0x17da00ec01d01de))))) (q (q (q (q (w 0x2abc24b88130026 0xd9c5568155132e 0x7401b83a7151e 0x10c5ef86a7000a) (w 0x12d402940058032 0x2e7c002401386ce 0xf4c1b38650800b 0x81435280590656)) (q (w 0xde0aa8012803b 0x1c4c38a83671026 0x1545ef801d000a 0xa40db40058032) (w 0x2f7c25f82330116 0x1600c8043000a 0x665cf81830485 0x1200ec2030271))) (q (q (w 0x5fc37d40438036 0x2e7c072814a809f 0x14e0c18bdf03ee 0x1c5cf80450295) (w 0x1160c18bdf00a6 0x9a029c0f50215 0xf4c1298027817e 0x2f7c02280430d3e)) (q (w 0x116126814a8087 0x1e52021c04301b9 0x163c2f98cd90a42 0xc3c09181e3051e) (w 0x142c07c8181009a 0x1660c1822b0272 0x13d2034c0b104ed 0x1b8436e80718f02)))) (q (q (q (w 0x87c187828f00d2 0x4e428580590afe 0x60402180050456 0x16607c84bf0306) (w 0x3fc15a80310259 0xe141c684ff0902 0x2a8c2f980cf0636 0x2e82018c00703c6)) (q (w 0x1a7c2d7821f0a3a 0x54c003818b0062 0x3e425f805903f6 0x10c1158139000a) (w 0x1b82018c1d50306 0x1474034407180e2 0x52c10f8071000a 0x16401881810d4e))) (q (q (w 0xc606e8b9f01f2 0x16636d825d0db9 0x1a3434583bd0d11 0x35c36d40699102) (w 0x344029800480e3 0x2c403240838062 0x23619287268117 0x81404e86a702c2)) (q (w 0x250c1118b8c813b 0x17e4230839d0bc6 0x93c25584af0b22 0x105c215842f1a0e) (w 0x2fc0c383d313e6 0x44c0028d63009a 0x20c34c82050066 0x27204fc04301a2)))))))) (q (q (q (q (q (q (w 0x61c208842b0112 0x34404f8b9f07a6 0x20c10280050086 0x15c363404397be) (w 0x8140d7878680af 0x1a6410280bf0d8e 0x99c21f409d9372 0x44c07d87cf0622)) (q (w 0x8b46b48312813f 0x12fc0418113013e 0x274018804317be 0x36a018c0050106) (w 0x308400e40438786 0x31dc034401d8306 0x7409580b1021e 0x60c021802d00b2))) (q (q (w 0x2f7c01880050302 0x60c103401d81ba 0x30040c4402d8456 0x2c4087805f00ca) (w 0xb406e40438d32 0x43200ec031003a 0x14a016c10b0116 0x76002801d01a2)) (q (w 0xb60af807b0059 0x10ac22184110d3d 0x13cc1f087fc80a7 0x174043812c80b3) (w 0x1f0418d8353090a 0x135402c87ed114e 0x110c31281bd03aa 0x22c4112405d83e2)))) (q (q (q (w 0x174013869e80cb 0x2f7c018818100e2 0x3740ce8005003a 0x1641fc88a4803b) (w 0x9e22184f30ffa 0xc74299835109a9 0x110c01387ed114e 0xe44046871e80b3)) (q (w 0x1c60c080dc80bb 0x1a7c34c80bf00b9 0x14018801d00b2 0x7a43f7401d97be) (w 0xf941268b110272 0x189405087ed15c2 0x110c01d802700ca 0xc4002815f03e2))) (q (q (w 0x9e00e80d117be 0x344013805902bd 0x2e7c0188005003a 0xffc0ca84f8803b) (w 0x2f7c00c863d097a 0x126441a40199726 0x7da013c3b50776 0x5dc0668043005e)) (q (w 0x2dfc280817d0676 0x9dc09d828f0bb6 0x52c10f818f04f6 0x1a6402f84a9004e) (w 0x6c5d3815f0212 0x14018801d173e 0x87c6148b7e8077 0x9c1c1814b078a))))) (q (q (q (q (w 0x1b0c4a286ba8087 0x325413b4065991a 0x52c076821f09fa 0x163c0218065144e) (w 0xec23084ed0a36 0x57c084869911d2 0x2e7c00d869f174e 0x7400c8bdf1726)) (q (w 0x1a9200cc0050062 0x93c0af8453128a 0x163c02984151a0e 0x1a7c035851b0ada) (w 0x6e2158443088e 0x6c00c80d10059 0x745cf8bdf1726 0x66200cc0050062))) (q (q (w 0xbfc408401b809a 0x5b40b880671036 0xcc00d82470d4e 0x12ac23084af073a) (w 0x2f7c5cf801b8226 0x7600280310032 0x81400e842b0605 0x12a00ec0190066)) (q (w 0x5c2016c203161e 0x8543958881128a 0x146c2c7802d0d4e 0xe74013846109da) (w 0x81408984af0956 0x2f7c5c9803300d6 0x35a418a4027800a 0x111c28d85d1024e)))) (q (q (q (w 0x745c9819b004e 0x640898033173e 0x207200cc0050062 0x76222844f06ce) (w 0x52c070858d02e5 0x9e0c18bdf0032 0xc8c26d80690349 0x21cc2d8802f0d2a)) (q (w 0x6c40ee828f02f2 0x8c29680c700c2 0x1a9c002800d02b2 0x8e00c8bdf0066) (w 0xb634887050d11 0x136c3e380130ec1 0xa3c18285b1005a 0x7e403c80c50276))) (q (q (w 0x13c01181f7011e 0x2f7c02a800502aa 0x62c0c181810d4e 0x88400c8033004e) (w 0x56c2cb40138032 0x117c0c383a515fe 0x41c08180bd042a 0x8e102805d07a6)) (q (w 0x1a94016c5230f29 0x12fc00c823300c2 0xf8c011402f97be 0x340174023840a) (w 0x8cc011814b046e 0x6040c580270026 0x1a9c5ef84bf000a 0x1c1a009c0dd0032)))))) (q (q (q (q (q (w 0x1741028709006e 0x4d40df82890166 0x6c40478003054e 0x2f7c0c180290272) (w 0x1a52001c0190492 0x46c2248679078e 0x2f7c002801b022e 0x4c00180dc8037)) (q (w 0x14b46b94013973e 0x116c19f8910804f 0xa6230879908ba 0x1cb438f842b0ea1) (w 0x14842a187951162 0x434007810a805f 0x17cc0148133001f 0x1a9c0c080d1005e))) (q (q (w 0x60c5ef8ac30b1e 0x92014c0050026 0x64014823303a6 0x3ec0c58bdf097e) (w 0x1b439640298026 0x2a401e8582805f 0x9c0fb828f0502 0x62c00c852d004a)) (q (w 0x1af2012c01301f6 0xbc430f402783be 0x56414640318d2a 0x18401880e703ee) (w 0x8c085800f0166 0x140178025009e 0x3ec0c080d100aa 0x2f7c00c86a70026)))) (q (q (q (w 0x29c00540238052 0x64014802303d6 0x4c0c58bdf097e 0x8e08e800b973e) (w 0x2c08e80e10b19 0x1400c802b17be 0x9600c800b036e 0xa3c014cc5b0215)) (q (w 0xbe02a8159048a 0x17c01480270311 0x11bc3844027821a 0x1a541fa8061003a) (w 0x2cc017823701d2 0x2c068810b001e 0x9401180130326 0x2bfa007c01917be))) (q (q (w 0xf4c22781870bf2 0x8c10f800f040a 0x2f7c00980d1000a 0x2c00c81b7004a) (w 0xe001800b973e 0x6c013400f823a 0x92c13e80590b56 0x3c0b981b10056)) (q (w 0x3445ef80550006 0x2c12480050026 0xe5f48b9f0032 0x27d436a83d30de9) (w 0x140c36b40058d3e 0x3e19286fa8017 0x1d40f740138e06 0x6409287ce8033))))) (q (w 0x22541c3401b8302 0x3f4684401d8256 0x6c03e801d0d2a 0x641078045000e) (w 0xc07b80f30272 0x1e0018aa90302 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,46),(2,9150593984536427520070),(3,594280739212873339680716963955),(5,74961665822243221167333426),(7,8633940986351720259648),(8,76170960747844225811013670),(9,9298212961023253209152),(15,2535583470432526721493883951562784),(16,15101255872),(22,68727060914218),(25,1761313),(26,1761376),(28,9150666047623862616096),(32,3911173644627768205335),(35,139104395567159),(36,797231149201416239),(38,16980295873),(40,1139543211976663185),(42,1581239),(43,76473413581746696633950241),(45,8855473083357954695207),(49,35737282281489),(56,1261611),(57,74962256289190363632361504),(59,9335169517713907490961),(64,15502680096),(66,1117015860943790113),(68,1139534415279947809),(81,2332742040212813377453618920423446),(82,544999333499256905),(85,309521582225676827615438168070),(87,2434166482140455973135272902737926),(92,170161124152290926347941646155927305633824),(97,1035928528602734689),(100,7969961822626277015666),(106,136904298438801),(110,1392794),(116,10537361547),(119,62128916791323),(120,1499200),(122,15100985367),(128,68726658097237),(142,1458346),(148,11946770586),(151,128654807236655),(152,222104838832168),(160,544992186337779753),(164,70729244560193294112186432),(165,1458330),(166,1342130966025822218),(168,8855491124144945102947),(170,262155),(173,66528171843671),(183,1378131176279400466),(186,20605468108578696989517223633793507372),(189,47832447180826),(208,168229104672791),(209,1053936882281431087),(213,12416622746),(214,9335169517712632422514),(218,1121520016233603229),(219,12282314866),(221,106113610760306),(224,1053939631060500527),(236,139103388999794),(237,4575067278447493840924),(241,14832820338),(254,33852284366665173325643792),(255,517972787932028935),(256,1121520016836943894),(258,704545),(261,101717040775283),(262,9186996510496951517206),(264,100067639115891),(265,1121520013012082833),(266,1053968771003842574),(267,12282183827),(268,58830448975883),(269,7896071217903967928342),(270,8634112159971199967296),(272,12282183794),(275,136901547188390),(278,12148097138),(280,1992482575180009390086),(284,1008923972597448768),(286,8634112154473641205779),(291,1139547610023460897),(294,819754100241612915),(297,623996741834759920031632080950),(299,9150639029324633497699),(310,31339235852329),(349,128648699306010),(360,134704335569011),(377,56628540203050),(402,68727195131991),(412,9150666030035837517881),(420,55310754540297489769226254),(422,58830449418317),(426,1135044009322422387),(428,139102516387954),(444,63229100089386),(447,35737349513248),(452,28110587807869520008265734),(460,391859352438456334),(476,68727262289997),(481,139104932995265),(488,671755),(497,712723),(506,8486470630299449475187),(510,8855473039376483287072),(525,292760367212527630),(532,1035927976699158551),(542,10470006891),(564,53331481591822),(575,134704335839346),(580,8301971645119548932129),(585,972895731106365619),(603,5963280979563838061115823297224710),(608,307042983687456023622700843014),(622,8634112154473641828406),(628,47832447057934),(629,8486322008206566809616),(632,15053083657681976754216),(635,136902151069856),(654,136352328237113),(655,139104395993293),(680,3948067150367910387726),(694,14362787863),(708,1139547061005746291),(715,309519770202164116756264796166),(717,9298280536463375671411),(718,8486367065094702358570),(720,139104932782194),(731,517972787932659726),(735,1139543209829310579),(741,623996742056138889702935494706),(743,1013430876934242385),(745,517972787932479526),(764,563016481592983602),(768,222652312666118),(769,224851335921670),(770,224853617901608),(772,3173083187703512645638),(779,3186983),(782,3186987),(788,3186995),(800,1035858704312188975),(803,972895727079096394),(826,136352395329696),(830,4362461213),(859,117659958370336),(867,12886081569),(920,15033884705),(928,63779392643122),(929,131945757794346),(931,517973337956999210),(936,544999334170386520),(941,463901001410535466),(943,4464630041924447559718),(946,508942495779250208),(950,136902151151792),(954,1139547611030438069),(955,544971292731129894),(961,126457864577158),(976,9150593972441799458873),(978,307043890308155370335036063782),(983,62126769430560),(990,5369282607),(1009,1918659564040838266886),(1010,32340684347767820887670790),(1016,563016481593065532),(1017,463924642386993199),(1043,123709622509772),(1054,508942495175229478),(1062,123709555318944),(1070,126447528566823),(1078,563016481593032760),(1094,66526963638304),(1096,68725987016736),(1097,15033565217),(1100,56628540211247),(1116,15033958433),(1138,3154329622),(1144,3210111812980367835146),(1164,869293696008650897),(1181,63229167231079),(1205,98410049232918),(1226,972895730502393991),(1244,12886179873),(1273,63227824889878),(1294,563016478237302816),(1296,1747432393037717551),(1297,27179311110),(1300,13429788193594314203180),(1301,1819489987075645487),(1307,508942496047759407),(1321,31131758528153741401669642),(1332,8486511180284925698087),(1343,105560699953194),(1347,463901001343385614),(1349,3154378774),(1350,463901001410535438),(1364,131957100691503),(1367,7181303822),(1395,139104597319880),(1427,517972787999858726),(1451,139104395952301),(1459,9150404784419448447030),(1493,4966629423),(1495,47832514355238),(1505,544971292731113504),(1539,213858702778378),(1545,108807751488354105707266086),(1552,136902151151776),(1559,222654258888719),(1608,25390246441301327309316143),(1622,10470252679),(1647,1139544862251368629),(1670,3154378778),(1671,10402258976),(1709,14905478146905801613352),(1714,12953518129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1c9a00cc28f12d5 0x84200dc71f005a 0xce45d74007800e 0x1cc2ce401d80b6) (w 0x10a408288e48047 0x8140f681cd0eb6 0x74001869d0d32 0xc01182050d32)) (q (w 0x43200ec181000e 0x1cc34e40238082 0x8e011810e804b 0x1c34e402780ea) (w 0x7600e80dc8053 0x1a9c00187af0051 0x1be40a487028053 0x88c14882748057))) (q (q (w 0xbe2838026805b 0x72c1368c2f1ab5 0x4a2018c145150e 0x88c01880378302) (w 0x2ebc13d821f045e 0xc605f86f9028a 0x13ac53480d50d71 0xda01dc003028a)) (q (w 0x9ec41e8037843e 0x47c08b811b0076 0x1a6410280bf0062 0x1c01486a70006) (w 0x240d14007803a 0x52c2df824d0a8a 0x14d42c4400981ba 0x2174001401d800e)))) (q (q (q (w 0x1ddc1178c2e8053 0x174a018c72d1456 0x2a1c3ad80310f4a 0x79c3f24031805a) (w 0x2a34011823d0176 0x5d201dc02d021e 0xc1c5e181a904ae 0xc401d81c50612)) (q (w 0x30bc0e840318aa6 0x8bc51580bb0fca 0x1ddc5e1816304f2 0x1c9438f8139052e) (w 0x11c014802d0062 0x1622014c0030bbe 0x106a016c7470a42 0x182201ec1c90386))) (q (q (w 0x43c11e80170656 0x134436d818d038a 0xdfc36c84dd007a 0xa436c86db005a) (w 0x2400e869d0006 0x196a00ec003000e 0x28c0c68c13180e 0x1fcc09c87a502c6)) (q (w 0x1bec10e8145008e 0x177c2a986f90da6 0xbcc03a803a8053 0x1302016c6a3028a) (w 0x1d1c28a814706ee 0xb434c403b83a2 0x742de85450052 0x2600380030012))))) (q (q (q (q (w 0x9d200ec545000d 0x4c2014c2230526 0x61425a86010282 0x8c11e80bb031a) (w 0x514014810f150e 0xf60018075005b 0x2ec0b5818d015d 0x43c5468a87047a)) (q (w 0x1d4020c145099a 0x154c01e82570e5a 0x288c32e403d8006 0x21b42e3834b09de) (w 0x2ec2c8813d04e2 0xa640b585c68087 0xa40e781d10fca 0x43411e80bb0086))) (q (q (w 0x1d42c8871f021e 0xc01e87250e4e 0xfc3f140298aa6 0x1d1c28a81ff0a52) (w 0xdf41c4403d950e 0x8c412a87f10bca 0x5c2e9403f8136 0x43410c803f028e)) (q (w 0xfe0528577021e 0x1b7c5b386db00ea 0x1b6412986e109ba 0x1c001801d0052) (w 0x12d402040098012 0x1f9401e40238046 0x154c03a8022807b 0x10600180238b7a)))) (q (q (q (w 0x1c004801d0d46 0x5ac30184f08013 0x2c9c0e78017068a 0x2434c401d8ba6) (w 0x5a40d381fc8013 0x1fc5468a870602 0x2a340ef83150d8e 0x1d414781130aa6)) (q (w 0x51413c827b0446 0xc1028699017e 0x1e00480070d46 0x6043518d650eb5) (w 0xc00380dd0356 0x29fc01787208013 0x2400180dd0302 0x98c66f40098d32))) (q (q (w 0x1aaa021c137025e 0x1160a286a50ebe 0x504117806f0079 0x54439485cb005a) (w 0x94402287330e6a 0x6c390402d8086 0x6e021802d00e2 0x77c016c0710eb5)) (q (w 0x6e00d86a30eda 0xaa012c7750049 0x6c01286a70f5e 0x1c00180090d32) (w 0x1a8c01780028013 0x6ac187401b8d32 0x240118028804b 0x8e00186a30036)))))) (q (q (q (q (q (w 0x9402080310d39 0x8c2ef889903be 0x2400386a3028a 0x294a011c0030036) (w 0x43c0c68185047a 0x294a014c1cd039e 0x1db400e86d303c2 0x77c2a982510b7a)) (q (w 0x94c5b3803e8057 0x8f410c802b0dbe 0x1d4087810d0052 0x137436c82510dc2) (w 0x1d4014402b8db6 0xa636d86d904a2 0x1804529801709a1 0x43c086823d0432))) (q (q (w 0x7143d284d0805f 0x784515802f038e 0xa40ef80250da6 0x137436d802b0bbe) (w 0x2400d80230db2 0x2600382510006 0x8e08981ab0621 0x1a64001802d0d45)) (q (w 0x2ebc180869c804b 0xc10286a3028a 0x1a6400380250046 0xc68780078012) (w 0x8e07780348013 0x13a434f810d0d4e 0x742012c00300ea 0xa4413880298fca)))) (q (q (q (w 0xb621586468057 0x1a6400485470049 0x1d41a48a8a8013 0xbe0788008804b) (w 0xc604880e30c11 0xc00487af01e1 0xf601f8574806b 0x151c01ac0350d4d)) (q (w 0xec0e1801c807f 0x10604884b50432 0xbb405c821914a5 0x2443528041096a) (w 0x72021c30503c2 0xa3c10c82270276 0x16f43528043096a 0x946868a8b0122))) (q (q (w 0x15142a986a300ea 0x185c0a78028804b 0x3c2014c1e71442 0x24001803f004a) (w 0x185c25b4025806a 0x79c5158a210c02 0x74428685768087 0x5c00a816f1756)) (q (w 0x5e51080290c52 0x54014c14d03a1 0x2884021861d0002 0x5a000c1e10122) (w 0x25c2fc401580ea 0x43c03780ab0132 0x2542bc40178216 0x164c64840438126))))) (q (q (q (q (w 0x151401a40458b2a 0x106c0f080408097 0x3434545872d0e4a 0x1d04018404180ea) (w 0x52c10f841b008a 0x30c234888d001a 0x34403a8a8b04d6 0x1c41bc400d9a1a)) (q (w 0x34400687150e26 0x1ae2006c0411a1a 0x18c33e868900a2 0x26541688ae68063) (w 0x11641383f50846 0x12d42db84530ae9 0xc03a815b0e12 0x56c49d8708809f))) (q (q (w 0x165430286671452 0x106c0f081e7009e 0x8540018d0d00ea 0x3428f8031008a) (w 0x2a2c0598075042e 0x154c0208d0d01a2 0xcbc304400d8006 0xec0e185d30022)) (q (w 0x106c25a81e10432 0x24400687270e5e 0x9ac03a8a8b1a1a 0x2402580030aa6) (w 0xbc012803f006a 0x106c50e8000801b 0x187401440018e4a 0x106c0f08a2114a6)))) (q (q (q (w 0x1aac008ca1d02aa 0x2a2c68680910002 0x141c001826b00ea 0x5c02180108003) (w 0x15dc0d083048023 0x18042cc82ed0c5a 0x78400e814714a6 0x1c9412b841b0432)) (q (w 0x343404880750e5a 0x5420d40179516 0x343404880750e3e 0x12d401e40159516) (w 0x287400a85910022 0x403a80170b22 0x9401f802f001a 0x154c004826b0006))) (q (q (w 0x34401b4001806a 0x1d4472820d039a 0x23c2004c205017e 0xe84478400d8772) (w 0xf8c0718399082e 0x27cc472842f07a6 0x2fc03a87010dfa 0x23c41d083988023)) (q (w 0x1d420b83d1085e 0x1cec1e989f307c6 0x6a40ed40158e6a 0x28dc111813d039a) (w 0x1d40058baf03da 0x177c04487a10e2e 0x45c08f82f90d32 0x38c006400b840a))))))) (q (q (q (q (q (w 0x164421788e507c6 0xcc04280050d4e 0x27cc215800b002a 0x161028699017e) (w 0x11641cb84610b9d 0x105c1a1832d0b2e 0x44c03a83d307c6 0x2fc4f9842b0006)) (q (w 0x126c557400b840a 0x3c10d82470472 0xcc00980750df6 0x2464449400d840a) (w 0x3e0898c210626 0x1aea009c0d90d85 0x239400980d9064a 0x8044264013840a))) (q (q (w 0x6d406a8355078a 0x1342cd800f0026 0x2fc0198113001a 0x4102854b0d32) (w 0x6cc105400d8006 0xa3c13b821f025e 0x3400883130622 0x81434c80bf0226)) (q (w 0x362a580030002 0xc35381ed0011 0x2c00a40098002 0x27cc002842b0112) (w 0xc00682f90012 0x41028699017e 0x1a62002c547098a 0x344001820502f6)))) (q (q (q (w 0x160008005000e 0x15a003c9b90001 0x1a92004c0550a96 0x152c3568205064a) (w 0x1cc402a80070012 0x1e2a38001000a 0x1ef41ce84890e61 0x1400386a30656)) (q (w 0x600082050006 0x322002c0e90381 0x1da003c4a90f06 0x44dc86c706b2) (w 0x2e54580028013 0x362a588b90035 0x3e00680f50015 0x1474351814504f1))) (q (q (w 0x1a64363856d0426 0x3c08980331372 0x36001854b001a 0x6dc0c087430005) (w 0x342a2869d0002 0x3e00085a0801b 0x202008c56d0015 0x1f92009c69d1172)) (q (w 0xc14543864104aa 0x1a8c352813902c6 0x11c00580b50176 0x12fc0ec87650d4e) (w 0x1d4000800d0026 0x1a74007851d0006 0x7a005c6991172 0xdfc0f081e70056))))) (q (q (q (q (w 0x2ec42e86ad0d4a 0x1d40008a8b016a 0x3400586990006 0x44009869d1172) (w 0x44010800b9172 0x23c425c834c801f 0x2abc071839b0cae 0x50c08083671446)) (q (w 0x44413b8097175e 0x2435686a50aa2 0x15b410980750a3a 0x8144dc86990d8e) (w 0x400781130066 0x260058003001a 0xa005c0010441 0xaec102400f9a1a))) (q (q (w 0x2c0688003001e 0x1a004c00d0012 0x146441380dd195a 0x6b40f185f30a6e) (w 0x1342a585a100aa 0xe2003c0010012 0x1a8421583fd0ea2 0x163c08e847f0926)) (q (w 0x78c2f985f10a32 0x152c35385a1000e 0x402680550a8a 0x8c68640078012) (w 0x13400185470d4e 0x172436f400b8012 0x124c147842b0c82 0x4bc187821f08fe)))) (q (q (q (w 0x17c45ab85670b1e 0x2aa41e181e30be6 0x13402a80030016 0x1e00380090002) (w 0x152c28380270d45 0x2402a86990006 0x3607a8a8a8017 0x119c1b3802d1121)) (q (w 0x2a2c05986ad0d42 0x2c3528003000e 0xc00480550d6e 0x2402a8003001a) (w 0xc4400c811c800f 0x1a6408984f70017 0x15400380330ada 0x124116400d8012))) (q (q (w 0x1a6408980010626 0xc0048055000e 0x44c2a586750d46 0x360068009000e) (w 0x6ec18980050015 0x1ab421e86a4800b 0x340028033009a 0x44c00080030ada)) (q (w 0x15400386990066 0x12 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h31 h39 h55 h59 h61 h64 h76 h79 h94 h95 h109 h119 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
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
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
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
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1213,(R u98 Z2160 98),Z3325⟩,⟨Z363,Z1375,Z2369,Z3902⟩,⟨(R Z723 u94 94),Z1623,(R Z2696 u114 114),Z4077⟩,⟨Z1023,(R u98 Z1936 98),Z2948,Z1023⟩⟩,⟨⟨(R u65 Z118 65),Z1236,(R Z2218 u111 111),Z3521⟩,⟨(R u65 Z443 65),(R Z1418 u12 12),(R (R (R Z2459 u47 47) u64 64) u176 176),(R (R Z3931 u12 12) u76 76)⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753,Z4154⟩,⟨Z1069,(R u39 Z2014 39),(R Z2989 u50 50),Z1069⟩⟩,⟨⟨(R u1 Z211 1),Z1268,Z2254,Z3639⟩,⟨Z532,Z1453,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3959⟩,⟨Z926,(R u34 Z1800 34),(R Z2800 u114 114),Z926⟩,⟨Z1129,(R Z2058 u103 103),Z3087,Z1129⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1316 82),Z2329,Z3810⟩,⟨(R u15 Z632 15),Z1503,Z2652,Z4049⟩,⟨(R Z966 u81 81),Z1852,(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z966 u81 81)⟩,⟨Z1184,(R (R Z2111 u97 97) u109 109),Z3195,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1222,Z2172,Z3427⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),Z2375,Z3912⟩,⟨(R u15 Z735 15),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2706,Z4119⟩,⟨Z1037,(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),Z1037⟩⟩,⟨⟨(R u65 Z128 65),Z1245,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨(R u65 Z450 65),Z1425,(R (R Z2482 u111 111) u128 128),(R (R Z3937 u12 12) u76 76)⟩,⟨Z819,Z1754,Z2762,Z4158⟩,⟨(R u18 Z1081 18),(R u39 Z2020 39),Z2994,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1280,Z2266,Z3703⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2598,Z4029⟩,⟨Z937,(R u34 Z1811 34),(R u127 (R u119 Z2841 119) 127),Z937⟩,⟨Z1141,Z2064,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1141⟩⟩,⟨⟨(R u15 Z314 15),(R Z1337 u94 94),(R u45 Z2333 45),Z3823⟩,⟨Z652,Z1510,Z2656,Z4059⟩,⟨(R u18 Z981 18),(R u45 (R u39 Z1867 39) 45),(R u119 Z2891 119),(R u18 Z981 18)⟩,⟨Z1189,(R u34 Z2119 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1226,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3493⟩,⟨(R u1 Z417 1),Z1395,(R Z2379 u109 109),Z3916⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4123⟩,⟨(R Z1044 u17 17),(R u39 Z1965 39),Z2966,(R Z1044 u17 17)⟩⟩,⟨⟨Z173,Z1254,Z2228,Z3582⟩,⟨(R (R Z509 u66 66) u76 76),Z1438,(R Z2487 u128 128),Z3945⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1766,(R Z2778 u50 50),Z4162⟩,⟨(R u18 Z1094 18),Z2031,Z3003,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R u45 Z2281 45),Z3756⟩,⟨Z618,(R (R Z1494 u94 94) u95 95),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4034⟩,⟨Z948,(R u98 Z1828 98),(R u119 (R Z2855 u103 103) 119),Z948⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2074,Z3113,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1349,Z2341,Z3849⟩,⟨Z681,Z1516,(R Z2673 u50 50),Z4063⟩,⟨(R u82 Z998 82),Z1905,Z2912,(R u82 Z998 82)⟩,⟨Z1196,(R u34 Z2131 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1231,Z2198,Z3500⟩,⟨(R u1 Z424 1),Z1403,Z2448,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u15 Z781 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2730 119),Z4138⟩,⟨Z1057,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2972,Z1057⟩⟩,⟨⟨Z194,Z1262,Z2240,Z3613⟩,⟨Z528,(R Z1445 u76 76),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3955⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1792,Z2788,Z4166⟩,⟨(R u82 Z1114 82),Z2054,(R Z3016 u114 114),(R u82 Z1114 82)⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3774⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1498 u94 94) u125 125),(R u119 Z2633 119),Z4044⟩,⟨Z960,(R u98 Z1839 98),Z2878,Z960⟩,⟨(R u119 Z1168 119),(R u45 Z2083 45),(R (R Z3120 u123 123) u128 128),(R u119 Z1168 119)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2345,(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z718 u94 94),Z1606,Z2690,Z4073⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u82 Z1010 82)⟩,⟨Z1202,(R u98 Z2151 98),Z3318,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1215,(R u98 Z2161 98),Z3327⟩,⟨Z400,Z1381,Z2370,Z3903⟩,⟨(R u15 Z725 15),(R (R (R Z1628 u31 31) u64 64) u160 160),(R Z2697 u114 114),Z4078⟩,⟨Z1025,(R u98 Z1942 98),Z2958,Z1025⟩⟩,⟨⟨(R u65 Z125 65),Z1239,(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨(R u65 Z446 65),(R Z1420 u12 12),(R (R (R Z2460 u47 47) u64 64) u176 176),(R (R Z3934 u12 12) u76 76)⟩,⟨Z793,Z1746,Z2755,Z4155⟩,⟨(R Z1072 u81 81),(R u39 Z2016 39),(R Z2990 u50 50),(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),Z1273,Z2255,Z3641⟩,⟨(R Z536 u12 12),Z1455,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3960⟩,⟨Z934,(R u34 Z1801 34),(R Z2802 u114 114),Z934⟩,⟨Z1130,(R Z2059 u103 103),Z3091,Z1130⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1323 82),(R u45 Z2330 45),Z3813⟩,⟨(R u45 (R u15 Z633 15) 45),Z1504,Z2653,Z4050⟩,⟨Z970,(R u45 (R u39 Z1854 39) 45),(R u119 Z2886 119),Z970⟩,⟨Z1185,(R (R Z2112 u97 97) u109 109),(R (R (R Z3198 u61 61) u64 64) u190 190),Z1185⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1223,Z2174,Z3488⟩,⟨Z404,(R (R Z1392 u95 95) u123 123),(R Z2376 u109 109),Z3913⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1649,Z2710,Z4120⟩,⟨Z1038,(R u98 Z1949 98),(R Z2962 u123 123),Z1038⟩⟩,⟨⟨(R u65 Z129 65),Z1247,Z2223,Z3559⟩,⟨(R u65 Z452 65),Z1427,(R (R Z2484 u111 111) u128 128),(R (R Z3938 u12 12) u76 76)⟩,⟨Z823,(R u39 Z1763 39),Z2767,Z4159⟩,⟨(R u18 Z1083 18),(R u39 Z2021 39),Z2995,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1282 u81 81),(R Z2271 u76 76),Z3706⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4030⟩,⟨(R Z938 u17 17),(R u34 Z1813 34),(R u127 (R u119 Z2843 119) 127),(R Z938 u17 17)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u45 Z2065 45),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1341,(R u45 Z2335 45),Z3842⟩,⟨(R (R Z666 u79 79) u109 109),Z1512,Z2664,Z4060⟩,⟨(R u18 Z983 18),(R u39 Z1868 39),(R u119 Z2895 119),(R u18 Z983 18)⟩,⟨Z1190,(R u34 Z2122 34),Z3220,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1227,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3495⟩,⟨(R u1 Z420 1),Z1398,(R Z2380 u109 109),Z3917⟩,⟨Z777,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4135⟩,⟨(R Z1046 u17 17),(R u39 Z1971 39),Z2968,(R Z1046 u17 17)⟩⟩,⟨⟨Z174,(R Z1256 u17 17),Z2229,Z3598⟩,⟨Z512,(R Z1441 u76 76),Z2488,Z3946⟩,⟨(R u82 Z906 82),(R Z1770 u33 33),(R Z2779 u50 50),Z4163⟩,⟨(R u82 Z1103 82),Z2051,Z3004,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R u18 Z1290 18),(R u45 Z2283 45),Z3765⟩,⟨(R u15 Z619 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2623,Z4035⟩,⟨Z949,(R u98 Z1829 98),Z2859,Z949⟩,⟨Z1156,(R u45 Z2076 45),Z3117,Z1156⟩⟩,⟨⟨(R u39 Z319 39),Z1355,Z2342,Z3854⟩,⟨Z699,Z1520,Z2678,Z4064⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2932,(R u82 Z1000 82)⟩,⟨Z1197,(R u34 Z2134 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1232,Z2200,Z3506⟩,⟨(R u1 Z426 1),Z1407,Z2453,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u15 Z785 15),(R u98 Z1735 98),Z2733,Z4139⟩,⟨Z1058,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2977,Z1058⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R Z2247 u12 12),Z3632⟩,⟨(R u15 Z529 15),(R Z1446 u76 76),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3956⟩,⟨Z917,(R (R Z1793 u97 97) u103 103),Z2793,Z4167⟩,⟨(R u82 Z1115 82),Z2055,(R Z3017 u114 114),(R u82 Z1115 82)⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3793⟩,⟨(R u45 Z628 45),(R (R Z1499 u95 95) u125 125),(R u119 Z2639 119),Z4045⟩,⟨Z961,(R u98 Z1840 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z961⟩,⟨(R u119 Z1171 119),(R Z2088 u33 33),(R (R Z3122 u123 123) u128 128),(R u119 Z1171 119)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2355,Z3896⟩,⟨(R Z720 u94 94),Z1617,Z2691,Z4074⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u82 Z1011 82)⟩,⟨Z1205,(R u98 Z2154 98),Z3319,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1216,(R u98 Z2163 98),Z3328⟩,⟨Z401,(R Z1388 u95 95),Z2371,Z3907⟩,⟨(R u15 Z726 15),(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z2699 u114 114),Z4115⟩,⟨Z1027,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z1027⟩⟩,⟨⟨(R u65 Z126 65),Z1241,(R Z2220 u123 123),Z3546⟩,⟨(R u65 Z447 65),Z1421,Z2474,(R (R Z3935 u12 12) u76 76)⟩,⟨Z817,(R u39 Z1751 39),Z2756,Z4156⟩,⟨Z1076,(R u39 Z2017 39),(R Z2991 u50 50),Z1076⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2257,Z3642⟩,⟨Z554,Z1464,Z2594,Z4019⟩,⟨Z935,(R u34 Z1802 34),(R u127 (R u119 Z2834 119) 127),Z935⟩,⟨Z1132,(R Z2060 u103 103),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1132⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1328 82),(R u45 Z2331 45),Z3816⟩,⟨(R u45 (R u15 Z634 15) 45),Z1507,Z2654,Z4054⟩,⟨(R u18 Z971 18),(R u39 Z1855 39),(R u119 Z2888 119),(R u18 Z971 18)⟩,⟨Z1186,(R (R Z2115 u97 97) u109 109),(R (R (R Z3199 u61 61) u64 64) u190 190),Z1186⟩⟩⟩,⟨⟨⟨Z88,Z1224,Z2179,Z3489⟩,⟨Z405,(R (R Z1393 u95 95) u123 123),(R Z2377 u109 109),Z3914⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R Z1653 u94 94) u95 95),Z2719,Z4121⟩,⟨Z1039,(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z1039⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2224,Z3560⟩,⟨Z469,Z1429,(R (R Z2485 u111 111) u128 128),(R (R Z3939 u12 12) u76 76)⟩,⟨(R (R Z824 u76 76) u79 79),(R u39 Z1764 39),Z2768,Z4160⟩,⟨(R u18 Z1087 18),Z2025,Z2997,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1285 u81 81),(R Z2273 u76 76),Z3726⟩,⟨(R (R Z561 u76 76) u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4032⟩,⟨(R Z940 u17 17),(R u98 Z1826 98),(R u127 (R u119 Z2847 119) 127),(R Z940 u17 17)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2067,Z3111,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 Z316 39),Z1343,(R u45 Z2337 45),Z3847⟩,⟨(R (R Z670 u79 79) u109 109),Z1513,Z2665,Z4061⟩,⟨(R u18 Z985 18),(R u45 Z1872 45),Z2898,(R u18 Z985 18)⟩,⟨Z1191,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128),Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1228,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3496⟩,⟨(R u1 Z421 1),Z1399,Z2435,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u15 Z779 15),(R (R Z1657 u95 95) u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4136⟩,⟨(R Z1048 u17 17),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2969,(R Z1048 u17 17)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R Z1259 u17 17),Z2231,Z3602⟩,⟨(R u15 Z524 15),(R Z1443 u76 76),Z2499,Z3950⟩,⟨(R u82 Z907 82),Z1780,Z2781,Z4164⟩,⟨(R u82 Z1108 82),Z2052,(R Z3013 u114 114),(R u82 Z1108 82)⟩⟩,⟨⟨Z282,(R u18 Z1293 18),(R u45 Z2285 45),Z3771⟩,⟨(R u15 Z620 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u119 Z2627 119),Z4039⟩,⟨Z951,(R u98 Z1836 98),Z2872,Z951⟩,⟨(R u119 Z1159 119),(R u45 Z2077 45),(R (R Z3118 u123 123) u128 128),(R u119 Z1159 119)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2343,Z3866⟩,⟨Z701,Z1525,Z2681,Z4068⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u82 Z1007 82)⟩,⟨Z1199,(R u98 Z2145 98),(R (R Z3229 u94 94) u128 128),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1233,Z2211,Z3517⟩,⟨(R u65 Z437 65),Z1412,(R (R (R Z2456 u47 47) u64 64) u176 176),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u15 Z786 15),(R u98 Z1736 98),(R u119 Z2739 119),Z4140⟩,⟨Z1063,Z2011,Z2978,Z1063⟩⟩,⟨⟨(R u1 Z206 1),Z1265,Z2250,Z3633⟩,⟨(R u15 Z530 15),Z1447,Z2525,Z3957⟩,⟨Z922,(R (R Z1795 u97 97) u103 103),Z2794,Z922⟩,⟨(R u82 Z1121 82),Z2056,Z3071,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1306 18),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3799⟩,⟨(R u15 Z630 15),Z1501,(R Z2644 u123 123),Z4046⟩,⟨Z963,(R u98 Z1841 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z963⟩,⟨(R Z1176 u95 95),Z2093,(R Z3123 u128 128),(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1369,Z2367,Z3900⟩,⟨(R Z721 u94 94),Z1618,Z2693,Z4075⟩,⟨(R u82 Z1012 82),(R u34 Z1922 34),Z2946,(R u82 Z1012 82)⟩,⟨Z1208,(R u98 Z2157 98),Z3323,Z1208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1217,Z2170,Z3422⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2374,Z3909⟩,⟨(R u15 Z729 15),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2700,Z4118⟩,⟨Z1032,(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z1032⟩⟩,⟨⟨(R u65 Z127 65),Z1242,(R (R Z2221 u111 111) u123 123),Z3547⟩,⟨(R u65 Z449 65),Z1424,Z2476,(R (R Z3936 u12 12) u76 76)⟩,⟨Z818,(R u39 Z1752 39),Z2757,Z4157⟩,⟨(R u18 Z1077 18),(R u39 Z2019 39),Z2992,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1277,Z2261,Z3697⟩,⟨Z558,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2597,Z4025⟩,⟨Z936,(R u34 Z1810 34),(R u127 (R u119 Z2837 119) 127),Z936⟩,⟨Z1135,(R Z2062 u103 103),(R (R (R Z3093 u59 59) u64 64) u188 188),Z1135⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1329 82),(R u45 Z2332 45),Z3817⟩,⟨Z650,Z1509,Z2655,Z4056⟩,⟨(R u18 Z972 18),(R u45 (R u39 Z1866 39) 45),(R u119 Z2889 119),(R u18 Z972 18)⟩,⟨Z1187,Z2117,(R (R (R Z3200 u61 61) u64 64) u190 190),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1225,Z2185,Z3491⟩,⟨Z406,Z1394,(R Z2378 u109 109),Z3915⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4122⟩,⟨Z1043,(R u39 Z1962 39),Z2965,Z1043⟩⟩,⟨⟨Z139,Z1251,Z2226,Z3561⟩,⟨(R (R Z507 u66 66) u76 76),Z1433,(R (R Z2486 u111 111) u128 128),Z3944⟩,⟨(R (R Z825 u76 76) u79 79),(R u39 Z1765 39),(R Z2776 u50 50),Z4161⟩,⟨(R u18 Z1089 18),Z2028,Z2998,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u81 81),(R Z2275 u76 76),Z3742⟩,⟨(R (R Z563 u76 76) u79 79),Z1490,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4033⟩,⟨(R Z941 u17 17),(R u98 Z1827 98),(R u127 (R u119 Z2850 119) 127),(R Z941 u17 17)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u45 Z2070 45),Z3112,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z317 15),Z1344,(R u45 Z2339 45),Z3848⟩,⟨Z671,Z1515,(R Z2670 u50 50),Z4062⟩,⟨(R u82 Z997 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z2911 u128 128),(R u82 Z997 82)⟩,⟨Z1192,(R u34 Z2128 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1230,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3498⟩,⟨(R u1 Z423 1),Z1401,Z2446,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u15 Z780 15),(R (R Z1658 u94 94) u128 128),(R u119 Z2727 119),Z4137⟩,⟨Z1051,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2971,Z1051⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1260 u17 17),Z2235,Z3603⟩,⟨(R u15 Z525 15),(R Z1444 u76 76),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3952⟩,⟨(R u82 Z910 82),Z1781,Z2787,Z4165⟩,⟨(R u82 Z1109 82),Z2053,(R Z3015 u114 114),(R u82 Z1109 82)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),(R u45 Z2294 45),Z3773⟩,⟨(R u15 Z621 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u119 Z2632 119),Z4041⟩,⟨Z952,(R u98 Z1837 98),Z2875,Z952⟩,⟨(R u119 Z1162 119),Z2080,(R (R Z3119 u123 123) u128 128),(R u119 Z1162 119)⟩⟩,⟨⟨Z332,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2344,Z3868⟩,⟨Z706,Z1526,Z2682,Z4070⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u82 Z1009 82)⟩,⟨Z1200,(R u98 Z2148 98),Z3317,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,(R (R Z2217 u111 111) u123 123),Z3519⟩,⟨(R u65 Z441 65),(R Z1415 u12 12),(R (R (R Z2458 u47 47) u64 64) u176 176),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u15 Z787 15),(R u98 Z1739 98),(R Z2751 u125 125),Z4153⟩,⟨Z1064,(R u39 Z2013 39),Z2981,Z1064⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2252,Z3635⟩,⟨(R u15 Z531 15),Z1452,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3958⟩,⟨Z924,Z1799,Z2799,Z924⟩,⟨(R Z1126 u94 94),Z2057,Z3085,(R Z1126 u94 94)⟩⟩,⟨⟨Z300,(R Z1311 u154 154),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3800⟩,⟨(R u45 (R u15 Z631 15) 45),Z1502,Z2647,Z4048⟩,⟨(R Z964 u81 81),Z1850,(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z964 u81 81)⟩,⟨Z1182,Z2106,Z3177,Z1182⟩⟩,⟨⟨Z353,Z1370,Z2368,Z3901⟩,⟨(R Z722 u94 94),Z1620,(R Z2694 u114 114),Z4076⟩,⟨Z1021,(R u98 Z1932 98),Z2947,Z1021⟩,⟨Z1210,(R u98 Z2158 98),Z3324,Z1210⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
