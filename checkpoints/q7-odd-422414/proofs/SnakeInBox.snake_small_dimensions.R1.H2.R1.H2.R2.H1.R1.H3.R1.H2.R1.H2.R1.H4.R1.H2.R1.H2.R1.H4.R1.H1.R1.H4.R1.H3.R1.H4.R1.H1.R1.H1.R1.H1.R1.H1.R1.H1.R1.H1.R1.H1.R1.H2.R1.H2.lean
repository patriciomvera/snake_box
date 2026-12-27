import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 155655) (lf 133603213631667) (lf 120410684874907) (lf 3457327)) (node (lf 12013756563) (lf 16980123829) (lf 1892455) (lf 3162467)) (node (lf 2214830105) (lf 120410282221707) (lf 1925327) (lf 119856968712216)) (node (lf 102816082665643) (lf 7718199315) (lf 13872528070709319761976) (lf 136354072559706))) (node (node (lf 13355901063) (lf 1482901) (lf 68725987057749) (lf 3309881)) (node (lf 119307817394325) (lf 1441222253865205792) (lf 66527500755017) (lf 3408241)) (node (lf 1417385) (lf 14832738507) (lf 16175177961) (lf 131951865233436)) (node (lf 1417357) (lf 7852499029) (lf 139104597410012) (lf 138554169589866))) (node (node (lf 9597722763) (lf 35737953558569) (lf 139103053766813) (lf 3227973)) (node (lf 50031738707987) (lf 6912794631) (lf 1630362445917470762) (lf 3219847)) (node (lf 127005875314855) (lf 14027448523) (lf 134156727894226) (lf 105565599039546)) (node (lf 35737416622121) (lf 22951903302) (lf 3293443) (lf 35737416622121))) (node (node (lf 5301723143) (lf 1414162721943142426) (lf 123709890961617) (lf 3473751)) (node (lf 10478164982626875817996) (lf 14027399305) (lf 68727060930605) (lf 1523770)) (node (lf 15637749927) (lf 132505178595529) (lf 136905641320661) (lf 133053792796736)) (node (lf 32439284441139) (lf 136904298930329) (lf 3522847) (lf 32439284441139)))) (node (node (node (lf 1204363) (lf 1089973376620331187) (lf 120960977551514) (lf 3211569)) (node (lf 46732801122323) (lf 16980025501) (lf 1612345848116297798) (lf 3424615)) (node (lf 6509830169) (lf 129207314768011) (lf 1695919) (lf 131951596797976)) (node (lf 129205167055019) (lf 120410819158163) (lf 16712106200) (lf 131956428636256))) (node (node (lf 110511187370119) (lf 1396146674501828646) (lf 68725987057693) (lf 3473723)) (node (lf 972861642219094152) (lf 178126521466952) (lf 13282196226605859799080) (lf 3391859)) (node (lf 1368103) (lf 14027432077) (lf 1085497268139327664) (lf 119858445107246)) (node (lf 26941189316623) (lf 14295916693) (lf 8658067553) (lf 138554706460786))) (node (node (lf 11476885643) (lf 35737953542169) (lf 123709890863261) (lf 3293515)) (node (lf 120407060603027) (lf 126457260597382) (lf 15906726091) (lf 3441021)) (node (lf 1035927981531660455) (lf 62127843434573) (lf 2007157) (lf 126456320278586)) (node (lf 62126769446953) (lf 6510288969) (lf 3482023) (lf 62126769446953))) (node (node (lf 113259295359110) (lf 102816351084699) (lf 123709823844512) (lf 3391835)) (node (lf 121506840682645) (lf 8560262142083443769480) (lf 13429788193594314162220) (lf 1835104)) (node (lf 1044931881915957384) (lf 1008921229322191048) (lf 139104933028053) (lf 123159127523406)) (node (lf 63225475784723) (lf 1794139) (lf 3309861) (lf 63225475784723)))) (node (node (node (lf 4764852231) (lf 3825639475) (lf 53332555817045) (lf 3326259)) (node (lf 100615582834823) (lf 1135012671697289372) (lf 15638257891) (lf 3391851)) (node (lf 106113677893785) (lf 1053962173263995018) (lf 62129722695729) (lf 100066027552796)) (node (lf 1053944578930204810) (lf 133055135768722) (lf 14020102025498824900700) (lf 128658296356966))) (node (node (lf 109962438312073) (lf 100617327796375) (lf 123709890978005) (lf 3375425)) (node (lf 3959660571) (lf 14228750536) (lf 136905372803273) (lf 3309941)) (node (lf 30239724199943) (lf 1695823) (lf 63228563054643) (lf 113261912113206)) (node (lf 1360113478899384334) (lf 16443482325) (lf 8658034753) (lf 1360113478899384334))) (node (node (lf 112710479093899) (lf 66524816023577) (lf 9298154428528259072156) (lf 3457359)) (node (lf 120409073868947) (lf 5973286983) (lf 1062978719843958954) (lf 3441023)) (node (lf 1384489) (lf 62128917192781) (lf 68727329415221) (lf 136351925076026)) (node (lf 106114751783081) (lf 8120901657) (lf 3244303) (lf 106114751783081))) (node (node (lf 3422773267) (lf 12953542813) (lf 1859683) (lf 3342685)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 132507057627309) (lf 1982578)) (node (lf 58827831877675) (lf 1080987069898653896) (lf 1135041812513849524) (lf 133054732320846)) (node (lf 11289668611578937106450) (lf 50033349713947) (lf 3309863) (lf 11289668611578937106450)))) (node (node (node (lf 13355786375) (lf 11363716797751741530132) (lf 68725718605909) (lf 3473719)) (node (lf 100065692762246) (lf 35737953509409) (lf 1908841) (lf 3244397)) (node (lf 105563922071704) (lf 6241787981) (lf 13577380161132188991568) (lf 119857237147676)) (node (lf 7315267629) (lf 6241820755) (lf 139104664527069) (lf 138553901154406))) (node (node (lf 5033287691) (lf 12282282134) (lf 139103053766869) (lf 3522881)) (node (lf 6107127827) (lf 6912811079) (lf 1080992019110232232) (lf 3408249)) (node (lf 10846928735012546469894) (lf 1504246261309063238) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 792729753094504590) (lf 5973368903) (lf 3162371) (lf 792729753094504590))) (node (node (lf 3154239499) (lf 32439015923739) (lf 12987084341976316444752) (lf 3342675)) (node (lf 981886983818403978) (lf 14564270279) (lf 62129722712109) (lf 1245208)) (node (lf 7046832169) (lf 12396716473473078755400) (lf 13724918087124272185396) (lf 123158187999296)) (node (lf 1080961229026328744) (lf 123709622493337) (lf 3408159) (lf 1080961229026328744))) (node (node (lf 12013707411) (lf 12550774941) (lf 194621209395299) (lf 3440993)) (node (lf 157232310468622) (lf 12175328519691929477130) (lf 1974503) (lf 100065759117336)) (node (lf 58827831861259) (lf 63228026200147) (lf 66528305946681) (lf 126458467762266)) (node (lf 100617462112403) (lf 1558295504352788506) (lf 3326251) (lf 100617462112403))))) (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 120960977617098) (lf 3506479)) (node (lf 14161240211) (lf 12953428125) (lf 57731273482311) (lf 3260771)) (node (lf 4362346525) (lf 129206375243915) (lf 1925295) (lf 123155503644696)) (node (lf 129205167038635) (lf 63228026183699) (lf 136905641238745) (lf 138553095848026))) (node (node (lf 13356032135) (lf 2007221) (lf 53332555767837) (lf 3359035)) (node (lf 119307817394313) (lf 11806492703664302850080) (lf 66527500754985) (lf 3457393)) (node (lf 1482921) (lf 15906480331) (lf 16175177937) (lf 133051376877596)) (node (lf 1941677) (lf 14564368595) (lf 3129472) (lf 133057014022256))) (node (node (lf 13624254603) (lf 35737953558553) (lf 139103322218709) (lf 3293509)) (node (lf 50031738707979) (lf 113812943986823) (lf 1630362445917274154) (lf 3375485)) (node (lf 100617059360903) (lf 936862535504150670) (lf 134156727894194) (lf 113262180548666)) (node (lf 62125695688745) (lf 1777753) (lf 3326211) (lf 62125695688745))) (node (node (lf 43433863536647) (lf 12550824107) (lf 123709890961569) (lf 3490135)) (node (lf 88521223397525) (lf 15638143177) (lf 62129722466349) (lf 1572928)) (node (lf 11879653513) (lf 132506252353743) (lf 136905641320629) (lf 136352327729216)) (node (lf 63225610018867) (lf 136903761928345) (lf 3178789) (lf 63225610018867)))) (node (node (node (lf 9799024774) (lf 1089971177462849682) (lf 990912328639266970) (lf 3162419)) (node (lf 117108525703317) (lf 16979959965) (lf 1612345848116297766) (lf 3457383)) (node (lf 6510092321) (lf 1053962173398221003) (lf 1080992568866095278) (lf 133051108442136)) (node (lf 129205167022219) (lf 133605361344659) (lf 16712007896) (lf 133055940280416))) (node (node (lf 110512261243017) (lf 170428060852274) (lf 68725718556701) (lf 3506491)) (node (lf 972865490711134344) (lf 1679561) (lf 136905372803303) (lf 3424627)) (node (lf 30239724216359) (lf 15906611405) (lf 1990771) (lf 136351119769646)) (node (lf 25841409253391) (lf 14832836821) (lf 8658067521) (lf 138555109113976))) (node (node (lf 13624369291) (lf 66524816023605) (lf 139103322218653) (lf 3342667)) (node (lf 102814874558603) (lf 126457663250566) (lf 15906726059) (lf 3359103)) (node (lf 1035923583082487942) (lf 53331750412361) (lf 68727597867123) (lf 128655343566906)) (node (lf 11216124826914795126824) (lf 8120967257) (lf 3514795) (lf 11216124826914795126824))) (node (node (lf 113261375774858) (lf 102816283967642) (lf 123709823778976) (lf 3490139)) (node (lf 14832378013) (lf 1663051) (lf 139104396091627) (lf 1884262)) (node (lf 1400875) (lf 1080978823360118984) (lf 139104933028021) (lf 126457662455886)) (node (lf 32439284424723) (lf 51133398278219) (lf 3326245) (lf 32439284424723)))) (node (node (node (lf 4765048839) (lf 7852171315) (lf 53332555817037) (lf 3391797)) (node (lf 83573018345606) (lf 1135009372759752860) (lf 15638257831) (lf 3457387)) (node (lf 123705863938201) (lf 5436448843) (lf 70926084186161) (lf 102265050841116)) (node (lf 3288703019) (lf 133055538421906) (lf 1711438235534524524) (lf 131956831289446))) (node (node (lf 1138699) (lf 100617260679318) (lf 123709890977997) (lf 3408193)) (node (lf 6107144219) (lf 1630279) (lf 136905372803241) (lf 3342709)) (node (lf 56628540203047) (lf 44535523139599) (lf 1666395641519816786) (lf 119858981978166)) (node (lf 1360112928808026126) (lf 14832803989) (lf 8657969249) (lf 1360112928808026126))) (node (node (lf 94568470126730) (lf 94300641405253634983526424) (lf 9298167940976408625308) (lf 3490127)) (node (lf 120409073868939) (lf 7047028807) (lf 1941613) (lf 3473791)) (node (lf 3288670247) (lf 62128917192777) (lf 68727597867093) (lf 138550948364346)) (node (lf 132504104607919) (lf 66526963769429) (lf 3244315) (lf 132504104607919))) (node (node (lf 5570256915) (lf 16980123835) (lf 63229100089443) (lf 3318163)) (node (lf 2214813711) (lf 50033081278475) (lf 1080994218401956012) (lf 2031736)) (node (lf 32438747488267) (lf 1728595) (lf 1135043461982617780) (lf 136353267253326)) (node (lf 11289920813158069854226) (lf 1558296054712647754) (lf 3162411) (lf 11289920813158069854226)))) (node (node (node (lf 10134610055) (lf 1482931) (lf 68725718605901) (lf 3506487)) (node (lf 1253401) (lf 1441187618644951072) (lf 66528037642343) (lf 3342701)) (node (lf 123156108116120) (lf 5436448781) (lf 13577380161132188991536) (lf 123155772080156)) (node (lf 1417387) (lf 7852433491) (lf 16980549869) (lf 131957099724906))) (node (node (lf 2885902347) (lf 100617260679318) (lf 121510733455517) (lf 3547567)) (node (lf 3959644171) (lf 6912860231) (lf 1925227) (lf 3424633)) (node (lf 10847144907794660253702) (lf 1504246261309063182) (lf 134706483716275) (lf 131953610063926)) (node (lf 1450033) (lf 188022394601542) (lf 3187075) (lf 1450033))) (node (node (lf 5301723147) (lf 172627285393450) (lf 12987084341976316444704) (lf 3359063)) (node (lf 1286173) (lf 15638012103) (lf 68726792478797) (lf 1277980)) (node (lf 7046897705) (lf 123709085573325) (lf 13724936101522781667380) (lf 126456722931776)) (node (lf 1080969475564880044) (lf 136903762026649) (lf 3440927) (lf 1080969475564880044))) (node (node (lf 10403111059) (lf 16980074669) (lf 15705358563) (lf 3490145)) (node (lf 19193397262) (lf 120410416455883) (lf 1974479) (lf 102264782405656)) (node (lf 10994520702001000833034) (lf 63227623530515) (lf 13872528070710125199448) (lf 128657491050586)) (node (lf 133602945179827) (lf 121510733439179) (lf 3359023) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 990912328639266970) (lf 3522863)) (node (lf 14161436819) (lf 16980123821) (lf 57731273482279) (lf 3309923)) (node (lf 6509830173) (lf 129207314800843) (lf 1892559) (lf 126454038577176)) (node (lf 129204227498123) (lf 12470512453668838203410) (lf 136905574121688) (lf 126458870415456))) (node (node (lf 7305658333200028598407) (lf 1499191) (lf 68725987057741) (lf 3391803)) (node (lf 720660063086346376) (lf 12953460897) (lf 66528037642313) (lf 3482023)) (node (lf 1482925) (lf 14832771277) (lf 16175145169) (lf 136349911810076)) (node (lf 1433647) (lf 14832804051) (lf 8658067577) (lf 136355548954736))) (node (node (lf 10403045515) (lf 66524816023607) (lf 123709890928797) (lf 3342661)) (node (lf 85232590957988797898440714) (lf 126457663258823) (lf 1630361895557480490) (lf 3391869)) (node (lf 127005875364007) (lf 1712209) (lf 134156727763122) (lf 119859250413626)) (node (lf 62126769446959) (lf 6510288981) (lf 3350935) (lf 62126769446959))) (node (node (lf 5301985295) (lf 12550824091) (lf 123709622460577) (lf 3539287)) (node (lf 10805813403) (lf 14564270217) (lf 13429734148749316948012) (lf 1687630)) (node (lf 15637815465) (lf 132506252353741) (lf 139104664576213) (lf 138551351017536)) (node (lf 32439150206995) (lf 1008925627771322520) (lf 3195173) (lf 32439150206995)))) (node (node (node (lf 1105927) (lf 1089973376486105234) (lf 120410617757850) (lf 3277107)) (node (lf 954862087519248530) (lf 1135012671697354924) (lf 1612345848116068390) (lf 3309929)) (node (lf 35736342732825) (lf 981897982156300426) (lf 1974385) (lf 136349643374616)) (node (lf 837765199746654346) (lf 133055538430163) (lf 2072701) (lf 136354475212896))) (node (node (lf 109961364447366) (lf 170428060852262) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 972865490711117960) (lf 1745097) (lf 136904835915977) (lf 3178869)) (node (lf 56628003282983) (lf 14832738445) (lf 64329148555315) (lf 102266795671606)) (node (lf 1360113478899417126) (lf 16443449557) (lf 8658034801) (lf 1360113478899417126))) (node (node (lf 13624500363) (lf 66524279119897) (lf 9298167940976811344028) (lf 3359055)) (node (lf 120407060603019) (lf 1646665) (lf 130307900137643) (lf 3383707)) (node (lf 1035927981128999046) (lf 62127843434569) (lf 66528306159669) (lf 131953878499386)) (node (lf 11216124835161333661736) (lf 6510288921) (lf 3547567) (lf 11216124835161333661736))) (node (node (lf 113261375774854) (lf 12953542837) (lf 123709555343520) (lf 3539291)) (node (lf 10537312397) (lf 50033081294923) (lf 139104127639757) (lf 1917034)) (node (lf 32438747504683) (lf 1080987069898670284) (lf 136905641074869) (lf 128656685744206)) (node (lf 63225878470707) (lf 51133398278171) (lf 3162407) (lf 63225878470707)))) (node (node (node (lf 10134560903) (lf 3825639445) (lf 68725987057755) (lf 3408183)) (node (lf 100065759912082) (lf 1135012671294636188) (lf 15504007335) (lf 3506539)) (node (lf 123708011454621) (lf 6241755211) (lf 62129722499121) (lf 105563585773596)) (node (lf 7315234859) (lf 1744981) (lf 1711438235534524508) (lf 133056342933606))) (node (node (lf 1812062219) (lf 12282380454) (lf 139103322218715) (lf 3473729)) (node (lf 50031738724379) (lf 5302198343) (lf 132506789159081) (lf 3252619)) (node (lf 56628003266567) (lf 44535523106831) (lf 1666395641519816754) (lf 123157516910646)) (node (lf 11879702699) (lf 16443416725) (lf 8657969217) (lf 11879702699))) (node (node (lf 112161729912970) (lf 94300641436780481642561560) (lf 1843297) (lf 3244369)) (node (lf 837755303000948874) (lf 5973352521) (lf 68727060930667) (lf 3506559)) (node (lf 3825541159) (lf 12396644407632502292552) (lf 68727597867061) (lf 113262583201856)) (node (lf 132504104607917) (lf 66526963769417) (lf 3490077) (lf 132504104607917))) (node (node (lf 5570453523) (lf 12550840477) (lf 194620672491619) (lf 3375457)) (node (lf 157232310468622) (lf 58829174300683) (lf 1135037413930401964) (lf 2064508)) (node (lf 58827831894059) (lf 6107603027) (lf 2039929) (lf 138552290541646)) (node (lf 11289920815357093109778) (lf 1558296054712647706) (lf 3244331) (lf 11289920815357093109778)))) (node (node (node (lf 11208351879) (lf 12148170901) (lf 51133398229021) (lf 3522871)) (node (lf 119307280507029) (lf 1441222253865271344) (lf 62129454243913) (lf 3285391)) (node (lf 123158188531868) (lf 7315628109) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 1450157) (lf 6241853525) (lf 16980549853) (lf 133056611369066))) (node (node (lf 5033385995) (lf 35737953558581) (lf 139103053766861) (lf 3178821)) (node (lf 6107127819) (lf 5302181895) (lf 59930564976683) (lf 3449251)) (node (lf 100617059377319) (lf 1504246261309030414) (lf 134706483585203) (lf 136351656640566)) (node (lf 35737416622125) (lf 22951952466) (lf 3195139) (lf 35737416622125))) (node (node (lf 43433863536651) (lf 172627285393434) (lf 12987084341976316379168) (lf 3408215)) (node (lf 51129505521691) (lf 14564335817) (lf 68726792478765) (lf 1425454)) (node (lf 11879653543) (lf 132505178595533) (lf 13724936103172250435636) (lf 128655746220096)) (node (lf 1080969475564880040) (lf 136904298930377) (lf 3473695) (lf 1080969475564880040))) (node (node (lf 12013723795) (lf 16980074653) (lf 16242229475) (lf 3514795)) (node (lf 19193348110) (lf 113813212455051) (lf 1974447) (lf 105563317338136)) (node (lf 10994736874783114616842) (lf 7718264915) (lf 13872528070710125199416) (lf 131956025983066)) (node (lf 133603213615283) (lf 121510733439131) (lf 3408175) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 837769598330101906) (lf 120960977617050) (lf 3178801)) (node (lf 7748434236364146507923) (lf 16980123805) (lf 56631493189671) (lf 3342691)) (node (lf 4362346521) (lf 120410416439435) (lf 1892527) (lf 128653061865496)) (node (lf 102816082649227) (lf 133605361361107) (lf 16712106216) (lf 128657893703776))) (node (node (lf 92919001325703) (lf 31339772796967) (lf 53332555702301) (lf 3440955)) (node (lf 972865490711134356) (lf 12953452704) (lf 66528037642281) (lf 3359091)) (node (lf 12081004712) (lf 15906513101) (lf 132507057660081) (lf 138548935098396)) (node (lf 26941189349391) (lf 16443416787) (lf 8658067569) (lf 138554572243056))) (node (node (lf 13624270987) (lf 66524279136281) (lf 139103322218701) (lf 3162443)) (node (lf 102814874558611) (lf 113263121064070) (lf 15906726115) (lf 3416479)) (node (lf 127005875298439) (lf 53331750412365) (lf 133605831098546) (lf 123157785346106)) (node (lf 62126769446957) (lf 8120901717) (lf 3449251) (lf 62126769446957))) (node (node (lf 9961593105863866925062) (lf 12550758555) (lf 123709823844560) (lf 3359067)) (node (lf 10537361557) (lf 15638012041) (lf 13429788191944845393964) (lf 1785946)) (node (lf 15637749897) (lf 132506252353737) (lf 139104664576181) (lf 119860592590926)) (node (lf 63225878454323) (lf 1117012018828214424) (lf 3227941) (lf 63225878454323)))) (node (node (node (lf 2617368583) (lf 1482805) (lf 1810525) (lf 3309875)) (node (lf 100615582834835) (lf 1135012671697354908) (lf 1612345298024710182) (lf 3342697)) (node (lf 53330676293657) (lf 1053955576194228362) (lf 70926084186217) (lf 138548666662936)) (node (lf 1053937981860438154) (lf 119860996235410) (lf 68727329366109) (lf 138553498501216))) (node (node (lf 109962438189190) (lf 170427993702438) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 1269787) (lf 1745101) (lf 136904835915945) (lf 3277173)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 64329148424243) (lf 105565330604086)) (node (lf 1360113478899417102) (lf 14564368533) (lf 8658034785) (lf 1360113478899417102))) (node (node (lf 7453250302387237781643) (lf 66524816023593) (lf 9298167940976811278492) (lf 3440975)) (node (lf 120409073885339) (lf 5436416071) (lf 15772442795) (lf 3408255)) (node (lf 1035927981531652230) (lf 62128917192783) (lf 68727329415253) (lf 133053390143546)) (node (lf 106114751783085) (lf 8120901705) (lf 3383707) (lf 106114751783085))) (node (node (lf 1204243) (lf 12953542829) (lf 1013430876934635680) (lf 3244381)) (node (lf 14832345237) (lf 58829174317131) (lf 139104396091597) (lf 1966192)) (node (lf 58827026571307) (lf 1080987069898670280) (lf 1117027414004367540) (lf 131955220676686)) (node (lf 63225610002451) (lf 51133398212635) (lf 3211559) (lf 63225610002451)))) (node (node (node (lf 11208302727) (lf 7852204085) (lf 53332555816989) (lf 3424567)) (node (lf 100065759912070) (lf 1581121) (lf 1044962122311188646) (lf 3178861)) (node (lf 123708011454617) (lf 7315497035) (lf 62129454063665) (lf 113260167282716)) (node (lf 3288702989) (lf 5973385299) (lf 1711438235534458972) (lf 136354877866086))) (node (node (lf 2885804043) (lf 12282380438) (lf 123709890977949) (lf 3506497)) (node (lf 3959644179) (lf 56630151028807) (lf 136904835670185) (lf 3375481)) (node (lf 56628540137479) (lf 43435743043599) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 11879702695) (lf 9003002018649834406036) (lf 8657838145) (lf 11879702695))) (node (node (lf 1171471) (lf 1531963) (lf 53332555800657) (lf 3260753)) (node (lf 981886983818403986) (lf 7047094345) (lf 62129722712141) (lf 3539327)) (node (lf 3825606697) (lf 12396716465226540220488) (lf 66528305913909) (lf 119859653066816)) (node (lf 132504104607913) (lf 136904298930389) (lf 3359007) (lf 132504104607913))) (node (node (lf 10134659219) (lf 16980074677) (lf 194621209362531) (lf 3408225)) (node (lf 19193397274) (lf 58829979607051) (lf 1974507) (lf 85772107743256)) (node (lf 58827026554891) (lf 7718215763) (lf 66528306077753) (lf 123159932829786)) (node (lf 102816619602099) (lf 1558296054712582170) (lf 3309867) (lf 102816619602099)))) (node (node (node (lf 11208417415) (lf 16443154611) (lf 68725718605853) (lf 3211577)) (node (lf 119307817394327) (lf 1441222253865271328) (lf 62129454243881) (lf 3375473)) (node (lf 160532187676712) (lf 14027432139) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 15906250925) (lf 5973385237) (lf 16980484317) (lf 136355146301546))) (node (node (lf 5033517067) (lf 66524279136309) (lf 121510733389981) (lf 3195205)) (node (lf 6107389979) (lf 56630151012359) (lf 1630362445917470794) (lf 3187075)) (node (lf 100616656707719) (lf 1504245711217672206) (lf 133605898215603) (lf 138550679928886)) (node (lf 62125695688749) (lf 22951952454) (lf 3227907) (lf 62125695688749))) (node (node (lf 3154239495) (lf 172627285327898) (lf 12987084341976047943712) (lf 3424599)) (node (lf 10478164982626875818004) (lf 15638077641) (lf 68727060930637) (lf 1490998)) (node (lf 11342766217) (lf 123709085573321) (lf 139104933028083) (lf 131954281152576)) (node (lf 1466419) (lf 123709622395033) (lf 3490079) (lf 1466419))) (node (node (lf 14161207443) (lf 12953493661) (lf 16242262243) (lf 3539297)) (node (lf 1318945) (lf 129207314784459) (lf 1925351) (lf 113259898847256)) (node (lf 10994736881380184383498) (lf 6107586579) (lf 13872528070710125068344) (lf 133055537627226)) (node (lf 102816619585683) (lf 121510733373595) (lf 3440943) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb636e81c50dc5 0xac23d7c34f0671 0x1b342eb47b185ba 0x17fa3d9c6310baf) (w 0x1ede34487b58d7a 0x1ee63c2849b0f19 0x3da3ddc6cd0c61 0x1d4408587bd817e)) (q (w 0x173431c47bf8f02 0x1f0635e86ba8c73 0x17ea3e1c0bf0e8d 0x1af433c45fb8d9a) (w 0x42c22f46798d76 0x1f1624d857a8d77 0x1f1e3bc80bf0e91 0x3ec3e4c5d70ce9))) (q (q (w 0x173c36585a28f97 0x19d23e7c6b70f9b 0x1b3436547d18d9a 0x1f562d187d38cea) (w 0x1b3431147d788be 0x1a2e2e4868a8c47 0x1f3c3e247d9891e 0x1f7618284028fb7)) (q (w 0x1a7a3d8c31f0f61 0x17823efc6cb0d9a 0x1ad434c45e18b9a 0x139e15484e70c82) (w 0x8e23f0c1330359 0x17ec34f47e38286 0x1f3e3e7857e8bf7 0x172c3f2c6d50b45)))) (q (q (q (w 0x2fc07c47e78bbe 0x1e4c0a0873a8fd3 0x1fb60ba81ae8fd7 0x1f5a3f7c10b0dd1) (w 0x81400547f18796 0x178c35f860a8fe7 0x1ec20f9c11f03e6 0x101c234846b0746)) (q (w 0x1ad4320460b8812 0x10b4154866f0feb 0xa843d980fa885b 0x1d9413887528f67) (w 0xa1c13e87408fef 0x1b1c33b47f78fee 0x173c36147f98d8a 0x19ee33e867a8b9f))) (q (q (w 0x1a9432846378c6e 0x8ba3fdc6d30ca3 0x75c15347fd84b2 0x20061b3846c8fff) (w 0x49a329c67d0ca5 0x171c30b48038502 0x20163e4845c8b8f 0x18ce36286c70c65)) (q (w 0x201e06380cb0015 0x18aa333c6cd0ccd 0x1b1c31248098b96 0x19aa406c5d91017) (w 0x9f43c748099012 0x199c361480f8e8e 0xa9c0ce82928ccf 0xaa42e286449023))))) (q (q (q (q (w 0xd7c15848138bd6 0x11b42238443102b 0x10cc40a481788d2 0x1b4636885a2902b) (w 0xac4223835b08d5 0x206640b83df07b2 0x206e22384430561 0x207621e82fb0811)) (q (w 0x35a40fc5c90c01 0xac206bc0d90012 0x172c30d40d986b6 0x11ac3d884028c37) (w 0x1af432f4821886a 0xefc411c5db0cbf 0x196e366865a904b 0x168c30086a50da5))) (q (q (w 0x1812414c1b1104f 0x197c32746058b9a 0x20ae21e82b08c9f 0x1b12416c65b0ce9) (w 0x172c2ef482f8d8e 0x20c60b081268b97 0x1cd43ac82450f19 0x187c36085e49067)) (q (w 0x744093461f823e 0x20de0e78126906b 0x17aa41cc63d0551 0x19142e2c11f0b8a) (w 0x102210ac2a9042a 0x157c2c445eb860e 0x20de0e888369077 0x16242c585631061)))) (q (q (q (w 0x18de31b82a09063 0x185241ec1870015 0x20fe117825d1016 0x150a420c3070015) (w 0x1b3432648438abe 0x211636386688c9b 0x206c158836508cd 0x16242c585690962)) (q (w 0x21262af8584908f 0x1e32425c6510bb9 0x1e32426c5a90b4a 0x1982427c5ad0b66) (w 0x185a428c48d0d16 0x59409346178f6a 0x6742c4858b0446 0x1ed608b82a707c2))) (q (q (w 0x8841d980ef0119 0x17242ee80fa81df 0x86c11a43b38c02 0x209641280fa8c03) (w 0x20da429c07701dd 0x1b2a42ac1450c02 0x1eee2d182a10f76 0x94a42bc49b0919)) (q (w 0x11cc3c342538c3e 0x87610e808c8c3f 0x216638d80b30eed 0x216e3a480b10e39) (w 0x177c36ac67d0da9 0x21763f380fa8bbf 0x213c3c485af0f49 0x23c0ff8236909f)))))) (q (q (q (q (q (w 0x17262e486a290bf 0x1c6c3c7841f0eed 0xab415783708d47 0x218e0ba825e90c3) (w 0x189c355c6bd0d55 0x1a9a432c5350c4f 0xc8418746cd8d9a 0x1de2433c407081a)) (q (w 0x1a9a434c7330266 0x1adc2c045cf8b9e 0x21ae41786b88d4f 0x6ca436c631053d) (w 0x66c0c746178c2e 0x16e2438c26b10df 0xc2f188738d7e 0x5bc0bb8875823e))) (q (q (w 0x5de36386a882df 0xba354c1750365 0x9143ae42e585ca 0x16e400148778f3e) (w 0x20bc35045b98b76 0x1a860cd81908b77 0x17f243cc54b0a6d 0x1896312887b8d8e)) (q (w 0x49a43ec3a508a5 0x914386487f84ea 0x48c14948818486 0x5d439548838242) (w 0x86c105472b8ea2 0xd861b082b0910b 0x16522e6c5cd0c59 0x4cc247462d8a96)))) (q (q (q (w 0x222631186c2910f 0xa8a445c4290b21 0x15242d0488d848a 0x22460ae814a911f) (w 0x20aa024c0490319 0x20ae201818d8872 0x223e29984d3111d 0x1a4a449c0d1080d)) (q (w 0x1a9631486938d4a 0x15ba44ac2230b41 0x97244bc5a10446 0x1a9412f489983da) (w 0x1a42352c1750986 0x227630a889b8d8e 0xe4244fc21b040d 0x149c27948a1874e))) (q (q (w 0x228e2e6825a8a4f 0x1a422fdc5fb035d 0x1afc323469190f6 0x21ee2a587748c8f) (w 0x2052452c285024d 0x11a423688158862 0x22a60e286ee914f 0x165a455c7ad0ddd)) (q (w 0x15cc2a148ad89aa 0x22c61118126915f 0x1472459c2470ec5 0x1af434448b589aa) (w 0x1af610682368d13 0xac245bc4330561 0x8c1a148b98756 0xf741584023803a))))) (q (q (q (q (w 0x134427f847c9177 0x22fe160816e917b 0x76a460c431116d 0x1d720edc1dd0242) (w 0x162a0eec75b08e6 0x5942c548c38932 0x231e34984c2918b 0x1684279c1a309e5)) (q (w 0x3661af80d89193 0xa9a465c81f035d 0x2336091812503b2 0xaa400188730c79) (w 0x141c281847a8c7b 0x7840f5887490e7 0x23461118572919f 0x21cc2a148d38b3a))) (q (q (w 0x235e1b382b091ab 0x11a246cc2010475 0xf9c46dc46d064a 0x11a246ec2ab055e) (w 0x9aa46fc46b0f62 0x204c08f48e18402 0x238e0ce82a69027 0x239623582dd08d1)) (q (w 0xac4473c3ad0b41 0x1b92474c3650a46 0x23b645588eb89f6 0x23be2ce82230529) (w 0x116a16cc2d9058d 0xabc22746378c6e 0xbfc204444d889a 0xec42a0444f887a)))) (q (q (q (w 0x23ce1c3840711e3 0x101a47ac7c908b5 0x35247bc40d0642 0x151a47cc08104ca) (w 0x7e411b48fb8402 0x23f636385d883f3 0x116a47fc54b0f9d 0x211436749018faa)) (q (w 0x24162d183f31207 0x241e17682f30c79 0x3dc484c80d04bd 0x12c187490b8162) (w 0xa7a486c4070806 0x14f42b7490f8b56 0xdac233456f843e 0x13d2488c2af055a))) (q (q (w 0x96429c44f58656 0x135425f4913898a 0x19a647e8668922b 0xd5415487f50ca9) (w 0xdfc1ba863c86ab 0xf7c1ec82b08feb 0x22ee1eb88ba91fb 0xfda46bc36511ad)) (q (w 0x117a48bc2f10166 0x2c407b47c98f92 0x168c2ef80f89233 0x8042a145df80ca) (w 0x12741a985189237 0x186e30d8662893b 0x24761de882301f5 0x117a0c5c18b11c1))))))) (q (q (q (q (q (q (w 0x1b54331491f8696 0x168a36ac3bf0b46 0x10a448049218d9e 0x249609f82389247) (w 0x1b3a493c4151201 0x168c362c6c50d8e 0xaa2494c5910d9f 0x45c40c46458c8a)) (q (w 0x1b2c3e884589033 0x198e33e86628d97 0x1f462d186c50b2d 0x984495c5cd0dad) (w 0x18ec30e492d8b46 0x168c11586d70c3b 0x168c36285928c77 0x24be30e822e8d8b))) (q (q (w 0x8d411b801f0295 0x24ce05f892c9263 0x24d6195832708cd 0x12223efc7df0b45) (w 0x197c1de49378936 0x24ee03f82369273 0xaa249ec4af0b15 0x98c10346418c82)) (q (w 0x25061d38584927f 0x12e24a1c55f0b41 0x10cc201494582ca 0x58425c494785fe) (w 0x252e2a485949293 0xbe24a6c0bf07ed 0x190c154494f8072 0x151c10f85728c87)))) (q (q (q (w 0x66427345738a82 0x19e633c857a89cf 0x168a4a8c6b10ab1 0xdd448346cb8d96) (w 0x19aa4aac37f12a7 0x34c206466b8cfa 0x24ae49585a292af 0xdaa4acc4990911)) (q (w 0x24ac12e495b855e 0x257622185a09257 0x11724afc1d5024d 0x10543e9c5a30fa6) (w 0x168c48183f492c3 0x258e40d85a09207 0x2a3d7c2bb0f5d 0x1fec2d1496580fa))) (q (q (w 0x8dc00f82348ff7 0x87603c821c92cf 0x234a455c2971155 0x16b43e248d38762) (w 0x1aee2db86ba8f8b 0x2492476c29711d9 0x111448849258122 0x23a623088e89223)) (q (w 0xa31bc5b70c6d 0x170c00145c18b82 0x16f62de80028b87 0x47a001c5bf0005) (w 0x179408f45bf8bc6 0x17962f3811e8bc7 0x86208fc5e9023d 0x18fc15442198c26))))) (q (q (q (q (w 0x179e36b85a28553 0x8622d1c6d30b45 0x19f42ea42198d8e 0x17a635f86808bab) (w 0x17ca2f6c6bf0bd9 0x1b042de45f38d7e 0x178e36085e28b7b 0xa154c6c10551)) (q (w 0x1ad42f240038d6a 0x184e35a86408bcb 0x195a31fc69d0d05 0x19cc32446418d3a) (w 0x170633985c08c93 0x17e2321c6730c85 0x18bc30845f98c5e 0x170e31785c28c23))) (q (q (w 0x149a2b7c3a70add 0x16ac14e4527864e 0x195e1b388e88c5f 0x249a339c1011215) (w 0x16a44b0467d8b52 0xf3c1e386428d03 0x1b4432f83c08d07 0x1ad62b181268d3b)) (q (w 0x164a35fc80b04b9 0x5c0a546c19112 0x1b4e0ce81268d8f 0x1b5e004808310e1) (w 0x1472444c7cd0c61 0x75c09348e98fbe 0x249e33480f89217 0x242a4b0c5c10c1d)))) (q (q (q (w 0x1afc2ec496983aa 0x193e327833e8d7f 0x23c24b5c0b301ed 0xe9c2a348f1874a) (w 0x13cc4ae496d8a86 0xaf415a863c92bb 0x25c6422892092df 0xe3a4b9c41f122d)) (q (w 0x2141c7497580fe 0x25e62e1868692ef 0x16ec2c9497b88ee 0x25f644482a28b77) (w 0x15124bfc5c30cb1 0x12bc093498186e6 0x26160b888129307 0x23a24c3c4d50fa1))) (q (q (w 0xdcc1de48e989aa 0x262e0ae82349313 0xef40578373080d 0x21be43788e0931b) (w 0x3da4c7c7e701ed 0x222414f49918b96 0xaf415a89069113 0x1a36321868c9327)) (q (w 0x19824cac639053d 0x11cc1dd84bf0d26 0x265e1be82f10576 0x72e2f186090395) (w 0x204a304c27f024d 0x762270c4e109be 0x204a4ccc2a7033a 0x1f7c28c499b89ba)))))) (q (q (q (q (q (w 0x24342928940933b 0x267e2b488c89283 0x2686059841f07e9 0x13a24d1c0851275) (w 0x24124d2c4bf032a 0x18431e490585e2 0x1b2e1a786ca934f 0x239a34dc5c50d35)) (q (w 0x26a644b88e78756 0x13922c8c4d50b21 0x11d429a44e58d32 0x26b615e83be9357) (w 0x15ec2c082170ab5 0x159e2b385428ab7 0x26be18c83150671 0x10ba4d8c323061d))) (q (q (w 0xce2337c6130cde 0x139a4a7c33d129e 0x126c28c851f063a 0xc7418a84be89cf) (w 0x1fe63fc845a9367 0x26d606983090811 0x102e06983090815 0x63a4dbc5f10275)) (q (w 0x26da4dcc26b04f6 0x221413549b78b82 0x26ee40280f6910b 0x26f620480830721) (w 0xabc21982ff128e 0x270646b846a937f 0xeea4e1c2bb0775 0x15e42ca49c586e6)))) (q (q (q (w 0x1b5e04286d6938f 0xaec1df49c98722 0x93c0e4829c9397 0x16542aa855309c2) (w 0x214c05649cd8b2e 0x137c28c48538156 0xc3c20449cf8692 0xe44004808313a3)) (q (w 0x80411a49d3921a 0x2b403b808c93ab 0x9ec09340778156 0x2766425833a93af) (w 0xac24edc27713ad 0x5f221dc43f0876 0x5f60c985e50bea 0x17d64a786471071))) (q (q (w 0x16224eec4ef0b41 0xe041e049df8786 0x10841e2845893c3 0xf8c1ed82b093c7) (w 0x279e258858a93cb 0x100a4f4c5710b11 0x32420349bd937a 0x27b62b5858693d7)) (q (w 0x113c276826709a1 0x170c325426785fe 0xcf44a7805b00c2 0x14ca17fc2bb13c2) (w 0x15c2227c6d10d56 0x12cc2c5494f8446 0x12e4091857093df 0x27ce0ff800a93e3))))) (q (q (q (q (w 0x5044fac1f7024d 0xb6601082d893ef 0x16224fcc37d1385 0xc8c20149fb8ac6) (w 0xa0c30449fd8656 0x280619282b093ff 0x250a4e2c9c50a81 0x150a501c2b109de)) (q (w 0x24c24bbc54112ee 0xe8c3ee4a058402 0x281e17d89bc8fbb 0x1572504c5690b11) (w 0x282e29985390426 0x16124cfc99f0561 0x10ec2044a0d85be 0xac427688968877))) (q (q (w 0x1f761d587dc941f 0x1712508c2851005 0x122a509c1c70392 0x7ca251c4a3025e) (w 0x34c0054a158422 0x190c4a84a1781a2 0x28662b0854092a3 0x9aa1aec35d06c1)) (q (w 0x12ac2c54361840a 0xc2e880669437 0x174632186b080cf 0x27aa0bcc1790989) (w 0x19e422f46b18716 0xabc27788968cf3 0x287619382b093d7 0x13ce2d0832709e5)))) (q (q (q (w 0xa8a50fc4af0b0d 0x18c422f85810a2e 0x1b443e6867b0f82 0x68402a45178fca) (w 0xdf41de405581e2 0x288e1be83ba9443 0x97a48ec37d1239 0x10cc4de48099012)) (q (w 0x206c5074a259176 0x289e0ef8234941f 0x28a60f886110c89 0x15ac2c442138426) (w 0x11ac1ee881a9457 0x194c34a4a2d88da 0x28be2e6825e8d2b 0x22ea518c61d0459))) (q (q (w 0xec44a74a3386b6 0x9b40934a358b12 0x28e61d68570946f 0x4940ec4a3b8b0e) (w 0x154c27041d98246 0x9f438845538aaa 0x28f620a84170e7e 0x65c18d839f0429)) (q (w 0x37e07080df02ae 0x1382070c2510e79 0x21fa0cbc4a5094e 0x2ec2e1421584f2) (w 0x92c14f431b816e 0xa7c10b8594873f 0x6f40e085be894b 0x112422282b0894f)))))))) (q (q (q (q (q (q (q (w 0xa7a51fc46710ff 0x70408f42498492 0x86c1354a41837a 0xeb41d185409487) (w 0x291e1d1838e948b 0x100a45bc3ab116d 0x25d2524c4090106 0x23941f349758746)) (q (w 0xaec32789f89497 0x17462e8855a8c9f 0xac2526c5b70fc9 0x158c2a14a4f85c6) (w 0x9bc51b41fd83fa 0x294e05980f894a3 0x122a52ac18d080d 0x27c42c44a578d12))) (q (q (w 0x5d42fd49f18b16 0xc7c1b445fb916a 0xac41d5840686d3 0x1024196804e94b3) (w 0x296e10d8294865b 0xe945004a5d833a 0x81a500c40d0812 0x297e2a38541043e)) (q (w 0x2212530c4dd0b25 0x23dc52c4a63830e 0x25e64bc847894b3 0x96a532c5010f0d) (w 0x48c35e46258c4a 0x21d235ec2390296 0x14da096c135025a 0x16ec28d4a6783da)))) (q (q (q (w 0x162c2c484990a92 0x29a62f985be8b77 0x6b2535c1770a6d 0x7b41144a6d8c0a) (w 0x253e2ce894e94df 0x1022312c6250365 0x255e4ab8391074a 0x6b412d8129144d)) (q (w 0x164a513c6050b9a 0xe941c8486b90d6 0x29ce0f0825a94e3 0x11a4236844501b1) (w 0x29de519846a94eb 0x14d253cc4d50b25 0x293c2c34a7b88e6 0x86c49f84d0949f))) (q (q (w 0x293c27685a10642 0x157c2a18541010a 0x24fe2af8589148a 0xcf2527c0650dc9) (w 0x209c0d94a7d8576 0x29fe032885c904f 0x24e607c89390bb5 0xcea540c7ef0dc5)) (q (w 0x2c438b4a8380ca 0x2c43904a858e86 0x2c438d4a878e9a 0x2a2e214845a9513) (w 0x1d52546c34f0675 0x228c2f34a8f838a 0x2a4603287549147 0x17de0bd85c10bed))))) (q (q (q (q (w 0x5360dc85070299 0x8ee0a180910475 0xe3a549c2bb0eb5 0x68c2d04a95874a) (w 0x105420b8726952f 0x6060c086dc9533 0xce254dc283024d 0x10a43c14a9d85e2)) (q (w 0x1bc254cca990e32 0x11ea54fc6f50a96 0x1142550c4f709f2 0x1cda551c46911b6) (w 0x9b441b4aa588e6 0x26062a48980954f 0x2522351ca990d45 0x161c2c48aa985c6))) (q (q (w 0xab44a4858a9557 0x25265558571075a 0xdba556c5a70b25 0x11721b6c36d0556) (w 0x126c28d436f869e 0x2ac629d847c955f 0x462559c04b01a9 0x235c2334ab584fa)) (q (w 0x2ae617883f6956f 0x267255dc0cf080d 0x13024cec5a709aa 0xc240054abd82ea) (w 0xa3c09282908613 0x1e3c2d787aa851f 0x141425c4291909a 0x1f642d1484d89f6)))) (q (q (q (w 0xf4437d47d988e6 0xf4437c4abf8ea2 0xf443814ac18e7a 0xf343c64ac38796) (w 0xa9a562cac30e1a 0x2141064ac783a2 0x256a564c21f0a7a 0xbc43d0495b855a)) (q (w 0x2b361e686fe9597 0x1462567c21f0469 0xf343834ad18d3e 0x1f41064ad38f0e) (w 0x49a56ac239046a 0xd142334ad7827a 0x2b6e170802e95b3 0x2b7615588fd1001))) (q (q (w 0x2b1256fc10101ed 0x1a8a570c3c30b16 0x1fea571c40f080e 0xfc0d74ae58b66) (w 0x191c2d182f9103e 0x278c22c8839082a 0x16cc28e84df0faa 0xcec19e82b50fbe)) (q (w 0xfe1a785b315ca 0x1c42323c34f11d2 0x10dc30549e38162 0x191402c85c295cb) (w 0x67e0cf852695cf 0x22d2293c3b1129d 0x169431648b58b4e 0x22b62d388ac8c5b)))))) (q (q (q (q (q (w 0xe7a4a7c10112d5 0x16cc1b7439f8b4a 0x1f6e2d687da86df 0x1b2a47fc5a511fd) (w 0x16ac25246cb8b66 0x19e62d78678894b 0x1b12512c3d71449 0x169c2dd4ae98b4a)) (q (w 0x191e2d386468b77 0x1ae035800500d9 0x1b604a8007012d 0x273a04ac5b30939) (w 0x2453140978b4e 0x273e2d587ba893b 0x17ea531c5ab1145 0x16b427345fb8b4e))) (q (q (w 0x12c1ff831089cf 0x22be4b688ae87ff 0x356002800701a9 0x6e2575c41f0c59) (w 0x11cc24546a18d42 0x2bbe27e86dc95db 0x2bc6214867b08b5 0x193a579c8bb0b11)) (q (w 0x1c0a54af585e2 0xaec3cc4af7841a 0x6c11c4af98eea 0x2bf60a28aaa95f7) (w 0x8e257fc5950de9 0x22e42364b0195fa 0x4e245cc8dd08d6 0x12542a14b038bde)))) (q (q (q (w 0x2c1e0ae8ad4960b 0x161a584c2b90fe9 0x7ec11a4b0b8446 0x1e4424d879e961b) (w 0x2c4617883f8961f 0x154e2ca85530b2d 0x2762589c2f10989 0x14a207ac0f505e2)) (q (w 0x50423d49d988ca 0x5744ea4b15915e 0xe9c2b84b17940a 0x173e2e785369633) (w 0x2c6e3d3854b0f45 0x191258ec3b113e1 0x33c20445f98bf2 0x252e4a58588963f))) (q (q (w 0x2c86135827913e9 0x8da591c3c30b15 0x2c9610089d5003e 0x7c09f89f5046d) (w 0x2bee00e8afa964f 0x2ca616f82dd0b15 0x15c2595c3e10125 0x14d22b8c20103ee)) (q (w 0xbac2064b2d82ee 0x2cc60a28234965f 0x27de11b89f70471 0x2cce2d286cf0c59) (w 0x26061fa89810b29 0x12cc51dca3b0b15 0x2cde2578a3a966b 0xa9c234816310a5))))) (q (q (q (q (w 0xf3c2bd4b39822e 0x2cee2d284e1032e 0x8aa59ec117054d 0x88c48d4b3f83da) (w 0x1f94329833e9683 0x2d1636b85449687 0x2d1e3b581330e61 0x1baa5a4c1750dc1)) (q (w 0x2d3636f8b4b8266 0x1fa45a7c0b10e31 0x2c438f4b5181f2 0x202c12d825d02ea) (w 0x1d225a9cb510bb2 0x1d0c178874f0c9e 0x77c5a9874b0e8a 0x35c527838d010e))) (q (q (w 0x1b7408d809f0142 0xd743d884fd1492 0xf0c27c852911ae 0x16742cd855f0ad2) (w 0xa1c13985870b16 0x12cc15380ff09ee 0x161a043ca1103ae 0x2bd43a240a18abe)) (q (w 0x35e3a5874f0e92 0x6cc1aec1750dd9 0x35c5a885dd103e 0x13e405080ff0dca) (w 0x1b7452783c309ee 0x5a4094827309fa 0xa1c08d858b0146 0x284425981d7054e)))) (q (q (q (w 0x28c450882a8147 0x166c2948b2906d2 0x12cc05080870b0e 0x21e27d8a1103ae) (w 0x2d3a051c4730ef1 0x166c4ec40d7817e 0xa9c04385870b16 0x21e50881d70966)) (q (w 0x4cc55e889d0451 0x1a321b4c1ed08e6 0x56425483170736 0x131429c853505a6) (w 0xda40d6848b091e 0x1a2c40f847302ea 0x18540bb86190d26 0xda609981ed0452))) (q (q (w 0x1c4a1c6c5af0fad 0x42437446158166 0x193e1ae81ac8c33 0x18f2346ca6d0bcd) (w 0xb3c03983990632 0xdbc03287ca913b 0x29262d385a293b3 0xaec536c065067d)) (q (w 0x2d3e0588ade95eb 0xa7a5aac1c50541 0x8ba5abc243020e 0x85c08f4b5983d6) (w 0x1943b44b5b82aa 0x299e1be8a6696bb 0x1eb645487ad0ebd 0x23f25afc4d51579))))))) (q (q (q (q (q (q (w 0x9144be4b618892 0x99c281804896c7 0x8042a2404989a2 0x21cc267818e84cf) (w 0x202640483f696cb 0x1aca5b3c4210c85 0x10843224b699426 0x2da42ac4b6b884a)) (q (w 0xf5448f4b69842e 0x2d9e2128b66923f 0x2b525b6c0910471 0x1a1423b4b6f8a56) (w 0x146c2bb859296e3 0x2dce4fa82348aef 0x24ee101893b0a8d 0x13825bac6930981))) (q (q (w 0x2a5bbc3d307aa 0x271c48045eb8bd6 0x1f3443687cd0d86 0x271e05d85b890db) (w 0x16225bcc4ab0b0d 0x17942724b7b87c2 0x179651785e689cb 0xe3a517c10b1111)) (q (w 0xfda5bec54712da 0x260225ec597097a 0x182a4c0c82f108a 0x281a5bfc437022a) (w 0x6e25c0c2af0866 0x203407e4b838252 0x23f25c3c25f170b 0x26443154b8986b6)))) (q (q (q (w 0x26ea4c8c0b104ba 0x26ee2d480bf082a 0x29c052801705c9 0x19a448b40178442) (w 0xb9619388fc814f 0x22ea5c5c0d908cd 0xe6c2ae4b8d89de 0x27041eb84688737)) (q (w 0x2e3e40588988abb 0x122c24782d30951 0x271e05b89c68953 0x2d6c4d54b918b7e) (w 0x2e4e2e086871357 0x16525cac4331175 0x5d44514b97882a 0x2e6645d88009147))) (q (q (w 0x3645cdc8bb08d9 0x22ea222c4450892 0x1126235846d0892 0x11d429a839b0a71) (w 0x16fc2e285e90d66 0x17c02c85c08737 0x2e7e0b681ac973b 0x47a5d0c085040d)) (q (w 0xb944d44ba3973a 0xb9621a846b08d2 0x125a5d2c81b08d1 0xc6a5d3c4ff08fe) (w 0x5d412d4ba980c2 0x96c0388a149757 0xd2c19c4a1584be 0x192c32282f9056e))))) (q (q (q (q (w 0x2aac10f89488c97 0x2ebe2398538975b 0x25125d8c08f0015 0x251641d80a105c6) (w 0x15ac25c82e30b11 0xf0c4614bb393da 0x159e0fd85669187 0xd0a34dc69b09d1)) (q (w 0x226c2624bb585d6 0x2ee62398bb79242 0x13925ddc68f0951 0x7144e74bbd8332) (w 0x2f0647e8466977f 0x2b525e1cb9d1481 0x5c1194bc5827a 0x24c200bc21b0246))) (q (q (w 0x1c9a5e3c4ab03a6 0x1c425e4c7230a96 0xdf443c4bcb848a 0x7d64b081f4979b) (w 0x25863d584150f01 0x21723e5c7cb08bd 0x66c14a4bcf949e 0x174c0624bd184d6)) (q (w 0x170452040038006 0xdf42e7862c818b 0x77c100878b0a96 0x174e0c486dc8b9f) (w 0xd0a0fac07103e9 0x10543734bd38566 0x2f5e057898e97ab 0x16fa5ecc2bb110d)))) (q (q (q (w 0x1840014bdb847a 0x12dc2c54bdd80b6 0x1b74548885c97bf 0x2f8e4b586da97c3) (w 0x116c5f2c3cb0de5 0x2fa61e5890097cf 0x2f9c36d84290de9 0xd3c3774be78faa)) (q (w 0x20dc36e4beb8dca 0x2fbe1be89a097db 0x15c25f8c05710b9 0x149c2c443b18762) (w 0x20f641e86dc97e7 0xf925fac5a70f11 0x161c1d58bf785c6 0x38437c4bf98b12))) (q (q (w 0x22cc37e40e19102 0xf3436c46f99102 0x22ce03280fa9103 0x19ba5fdc1c50f75) (w 0x157c4bb4bfd8732 0x25ac20b88f497ff 0x30063ef851e91eb 0x300e37485b70dc5)) (q (w 0x2b9a414c1331051 0xe0c1cb831300be 0x17841fa83f714a6 0x179c480884505aa) (w 0x2cc20b89210fa6 0x2b9e12286f28707 0x30163ce83830e3d 0x263c33183ed0779)))))) (q (q (q (q (q (w 0x1f5a603c7e51202 0x91436f4c0997d6 0x26c2606c6f31817 0x1bd2266c04d099a) (w 0xed410e49b197aa 0x1c84059877c843b 0x2f562dc8696876b 0x1912053c0a714a5)) (q (w 0x294a211c4270846 0x2fc4c744278bc2 0x1b72608c6e7181f 0x172c07d4c1394fe) (w 0x305e4d8845a982b 0x30663b380b50e2d 0x179260dc2cf077d 0x2e431e4c1d82ea))) (q (q (w 0x30860a089d4983f 0x24c2189c31307ed 0xecc0d74c2393ea 0x309605f86e08767) (w 0x1e7a608cc110dc1 0xb5c4a8472b8e56 0x185e30b822e92a3 0x3f25fdc5b517f5)) (q (w 0xd62613c7e50b96 0x16221acc6130caa 0x7b449546558ae2 0x30ae52781ae9853) (w 0x162a5d8c0911761 0x13543b7495992b2 0x2f2c3924c2d8eda 0xf241a587d69797)))) (q (q (q (w 0x7b41be8538985f 0x57e0af86c69863 0x1b1e3d084150ef5 0x30e06080c30b81) (w 0x161a619c7f70e29 0xddc31e4c358ac6 0xbbc1a5813506ef 0x27843ec83bb05ea)) (q (w 0xaec1e58af514fa 0x1b4432f85a30ca2 0xef458483be85df 0xf2c02f805915eb) (w 0xc4a584c6d10cbe 0x104c480845901e6 0x248433a88451612 0x1c52189c3cb0f9a))) (q (q (w 0x105c48b4459820a 0x2f417b83f89613 0x30de0998aec85ef 0xbba61cc1330459) (w 0x7b411742ef80ca 0x30f615d86d49877 0x2c2408284270cd9 0x1e6c043879e884f)) (q (w 0x2014529466d8f42 0xd743704805882e 0x30fe08286da9613 0x1d4439280b110c5) (w 0x1bd449186da9883 0x16cc2d487a69247 0x1d340ba879a9887 0x1bd42fd86ee988b))))) (q (q (q (q (w 0x17ee52786e10dda 0xa9a623c7e90ea5 0x1943a14c499216 0x18960ba86249897) (w 0x1762626c1d7146d 0xd3c4024b8f971e 0x313e0828918900b 0x1b6a628c5b30ddd)) (q (w 0x27fc61f4c538162 0x315e542898e98ab 0x23d262ccc530dc1 0x9bc09348f5820a) (w 0x2f8e5f186e698b7 0x1bea62ec09f0471 0x301a62fc701181e 0x42436c4c07879a))) (q (q (w 0x12bc0508ad498c3 0x2c44c74c638282 0x301c38c874518cb 0x41437b4c5f98be) (w 0xd3c3e44c678212 0x2a1c4c747c99166 0x31ae15d879298d3 0x1b82402c0651009)) (q (w 0xfa460b4c6d84e6 0x31be3de86e0982f 0x1c92638ca8501ed 0x10a43ba4c738852) (w 0x10a43904c758e2e 0xf343874c778f4e 0x31ce63987aa98f3 0x3ea63dca7f18e9)))) (q (q (q (w 0x275451d4c7d949e 0x31fe091815d02ca 0x8e2640c8b30ee9 0x253c3934c83975a) (w 0x30b43ba4c858e1e 0x32263008ad4990f 0x322e3ba8c2d0b2d 0x1b444c7865f1319)) (q (w 0x424646c40f131b 0x26c4647c1091202 0x293c5f587ca9923 0x31be63786e68f97) (w 0x200a649c67f0bc2 0x213254bc55f152e 0x3256050883b05c6 0xd8447d84cf10dd))) (q (q (w 0x24c00489a300f6 0x133e1008b25046e 0x2402437ca7f18ad 0x315e1e681091922) (w 0xef264bc3cd191d 0xd4c0588bfd97fa 0x1d143be865f0632 0x263c48086d10fae)) (q (w 0x16340438c97180e 0x32661e6810918ae 0x301c64b8a7f0ecd 0xe842e84c9b8212) (w 0x1f6c1a983190f82 0xe3448086d10936 0x325c3c0877d0ef2 0x301c64d84fb0a0a))))))))) (q (q (q (q (q (q (q (q (w 0x4242958c570b1a 0x116a2e8cc99079a 0x323c0848c931922 0x208c3de4c8f879a) (w 0x1d0c3b387711442 0xf340848c9714fe 0xd4c5fe45d18ba2 0x1df406d865f0632)) (q (w 0x317c48086d10fae 0x174464b84fb180e 0x42404d8c8f0b1a 0x13e450245d1879a) (w 0x236600d88d89047 0x17462e8827318ad 0x3ec07b80651509 0x315e1a787d697fb))) (q (q (w 0x6160c281a309a1 0x1e0a623cc470f05 0x1b9a62fc753017e 0x30943734c8f817e) (w 0x48c58a82349923 0x324e1008236962b 0x31d2620cc410f3d 0x31d622d845f069e)) (q (w 0x2f265e487c50e39 0x325e3a981750f41 0x28ea611c26f1845 0x24c264cc26d0926) (w 0xb8c4f44c839906 0x7dc51d84b9055a 0x2a7c3e249e99262 0x1adc37986eb0dde)))) (q (q (q (w 0x48c59a4c9b8f9a 0x9c463d8900993b 0x327e28287ca98f7 0x1bca353c7cd0d4d) (w 0x25d42a04ca1810e 0x1c92651c55f1076 0x1dcc3d28781100a 0x32962af8aaa900b)) (q (w 0x832353c49b0d4d 0x1c1064ca7843e 0x2b540b0814b1262 0x15ae2c585890ad6) (w 0x2b42578caf10c55 0x1f6c36587cd0b1e 0x47a568c34f0936 0x32746114ca9837e))) (q (q (w 0x32b62e886d89957 0x2a1c3908af110c5 0x1e9c3a6879b13fe 0x1804249858695e3) (w 0xb6424b4caf8ac6 0x8d42c3853b0a0a 0x50449e84af0472 0x27fc65782929963)) (q (w 0x32c407f82a7033a 0x27fc3ea8c74995f 0x13fc27c850515e2 0xa9c0eb8c9e8fab) (w 0x48436c82930222 0x1f562e887d50246 0x1bb437081df1145 0x31540a08af1846a))))) (q (q (q (q (w 0x1b6a3eac4ff0faa 0x77c37089919322 0x1c4c059874498ab 0x23e04781f8993f) (w 0x1d440fccc650e49 0x32ce282886e9963 0x1f541e1893d13fe 0x124c56a4caf995e)) (q (w 0xf0c2c585890446 0x1f52249ccaf0faa 0x1b92249c49317ca 0x6ec37786f5007e) (w 0xfe5278111054e 0x19fc2f08c5901f1 0x293c01f8c3f08be 0x594153403f97d6))) (q (q (w 0x117233fc11113fe 0x175c025867515c6 0x2444b28bfd030a 0x2ac410e82e70152) (w 0x24c409384b91592 0x27ec2c48beb08aa 0xf0c2c5867f187e 0x69427b8501007e)) (q (w 0x6162498cad0976 0x19fc0c281210525 0xfc1e1858b13f6 0x32b427b84bb0a02) (w 0x6164a48ad4807f 0x320c4cc809f0b11 0xfc0c281230446 0x124c0d28cad09ee)))) (q (q (q (w 0x1bd432386e4807f 0xa9c52781bb0dde 0x32b408884f70a02 0xcbc265804e843b) (w 0xb2c17482b10606 0x259404580ed01ce 0x8e411a8853015a 0x24940b2815d02c6)) (q (w 0x2664153836d00d6 0x8741e181110a02 0x124c27b8cad08aa 0x30fc49140ed834a) (w 0xf2c658416381da 0xfc0768c3f02c6 0x3b658382a6807f 0x58e4988af715a9))) (q (q (w 0xa9c10ec15d15e1 0x32b401f89ff0222 0x69462a8930807f 0x220c249803f187e) (w 0x2c6c53d403f807e 0x29e2165c7a30f36 0x1e643ca87910a96 0x25a415344938f26)) (q (w 0x191e143803e8997 0x1bdc0588c67131d 0x17462e886fb0c8e 0x25146528c5d054d) (w 0x63454b467f9076 0x12b424883db12ee 0x20ec2af867f095e 0x174465086f30142)))))) (q (q (q (q (q (w 0x191c659467f807e 0x304464689008fab 0x30fc33f89658796 0x1ef438c467f8c8e) (w 0x191c4374a979232 0x1d3c1c1874490df 0x1f942e58a970e26 0x20744f2856a952f)) (q (w 0x263c62780af0e4a 0x69454b87e50b96 0x27940c68a0695e3 0x1d442b583db07c6) (w 0x191c4378a9715e2 0xfc2e8867f0faa 0x191c61f8965034a 0x31d463b8900807f))) (q (q (w 0x24a21edc7cd0cea 0x14145e7456b89aa 0x62c06988048ba3 0x2c54005850109ee) (w 0x584153809f0b16 0x281458b885f046e 0x69410089d5164a 0xfc65682710ba2)) (q (w 0x1f343618afe8c8f 0x16242a488a115c6 0x8d411c8265013e 0x48c63f8949054e) (w 0x694655885f13d2 0x1bcc01f827108aa 0x17462e88cad0c8e 0x9b41378c7f024d)))) (q (q (q (w 0x1bcc33fc2a70c8f 0x174601f85d101fe 0x27541368495115d 0xf2c1ed44958402) (w 0x174413884f90a0a 0xf2c3e543db807e 0x281458a850109ee 0x17442ba81a50402)) (q (w 0x316a3e5c03f07b6 0xf2c63d47d583ee 0x20162e8803f09f6 0x21be2ba83cb1935) (w 0x20141ed87cb0ba2 0xf6c1388c3e87b7 0xfe01f8273007e 0x1bda1edc3cd0e11))) (q (q (w 0x2c2c51d45d1879a 0xffe19083fe8f97 0x2cda3d6c1a50f59 0x16a444548058246) (w 0x25962598bc69117 0x32724f4c5ad155d 0x8145a24a07810e 0x28be2db8a2e952f)) (q (w 0x247a4e6c5b51399 0x16a45cb491f8b5e 0x25762b2895c955f 0x2d8a578c12318c5) (w 0x169c4744af78b62 0x126276804891d3 0x255a1c1c1050705 0x31341534aff808e))))) (q (q (q (q (w 0x32645b94b1584de 0xb2c3c94b37900a 0xabc4e842cb8f4a 0x27464338391074a) (w 0x2d1628d84d50dd9 0x1c7a5b1c2851891 0x1b9c451892b016a 0x2e5e26a878696e7)) (q (w 0x10ac2bd81970b25 0x2ccc12687c1105e 0x152c47f86d11242 0x15ec2418532832f) (w 0x196c36687c11446 0x9361be86c30d92 0x3ea215c03f0dd1 0x8440f8860f173a))) (q (q (w 0x89422785350702 0x1b4435585e70bc2 0x29e42828c808907 0x1bbc3ed84930dda) (w 0x179c36185e1153e 0x13fc37546c98f9a 0x1b2454f86ef0fb6 0xf4436c46c98de6)) (q (w 0x1b2637986c90d9b 0x1bb423984f90dd5 0x3dc058848309ee 0x2a7c2f087cf0db6) (w 0x1b3437886c90bce 0x45408b86f30907 0x263253cc0ff0856 0x1b9c370826711a6)))) (q (q (q (w 0x1f9433183bd06e6 0x2f1e36686f284cf 0x3dc05980b104ce 0x45c3f286db0b96) (w 0x3fc53c842b022a 0x1d2415d874284cf 0x99e139826694f3 0x1f942e58c5901ed)) (q (w 0x10ac08a826717fb 0x103c56c426781fe 0x2e04456899d1176 0x1bd428086e70dda) (w 0x263c36d8a4f0166 0x1f3436186ef10ba 0x69465587cb0932 0x10ac133811501fe))) (q (q (w 0x10ac08a80ff17fa 0x99c1378b368f97 0x45407f8bfd0f96 0x1404947cb8856) (w 0x2ff413987ca95b3 0x1f2e215811501fe 0x133c08a80ff17f9 0x99c21587b50f96)) (q (w 0x1f7c4f44267834a 0x2bac3bd44cf89aa 0x1ae4267882f0e3e 0x18b2267c54b0f8a) (w 0x1c843be841f049a 0x22e2126c54b099e 0x2c1a267c8dd06d6 0x1e0a0ecc99903b2))))))) (q (q (q (q (q (q (w 0x23a437646b9990a 0x1c2c4a787228f97 0x2ccc20f86da9173 0x1ae437986e71172) (w 0x1ae613887e50b96 0x1e2c3c786a31665 0xacc24b48b98f1a 0x30b4126833d0926)) (q (w 0x6bc0b588bd08fe 0x152c2c98b89149e 0xf0c2d18651103e 0x1ec41a287cd0d86) (w 0x164c23584d307b2 0x1b0c599854b081e 0x1e02126c6f50f9a 0x1bc4126872517de))) (q (q (w 0x2ce40b2815d0dea 0x211415381bb1332 0x9c40d288b91242 0x93601f82670d72) (w 0x76615381a503b1 0x1c9a126c24d04ce 0x404390447f8202 0x1f74249849b0d73)) (q (w 0xf9c267857b0a0a 0x1b0c23488e50786 0x2ccc3e6840f0d6e 0x1b2436c847f0a96) (w 0x93413386f304e2 0x26f223fc6f10856 0x22dc364c46b0f62 0x49c59c83df07b2)))) (q (q (q (w 0x10ac23f826f04da 0x99c0ec824d04ce 0x93647e846c83b3 0x11fe36c81010db5) (w 0x99c3ff89ff0906 0x2702241c6f303b2 0x270245cc46907b2 0x1bd43788b33081e)) (q (w 0x24401780ad07b2 0x2b741498221002e 0x1ffc153819d146e 0x764241803f0dd2) (w 0x7643ff89ff04ce 0x28ea017c6f304ce 0x26620ecc12302ca 0xa9c0ec8483834a))) (q (q (w 0x161a575c02f04ce 0x259610d822312ca 0x259451d84ab02c5 0xa9c32381d915d6) (w 0xbe13381a5005e 0xefc51082bb0ef1 0x2bae1a28a7c8957 0x99c139828101d9)) (q (w 0xbe0178a11005e 0x1d1a076c495162d 0x87224ac7871146 0x8760d2802f01da) (w 0x69410e82671331 0x23942078552843b 0x1440274553859a 0x23f4035800b0606))))) (q (q (q (q (w 0x1bca028cb39124a 0x5ac02884cf0aa6 0x179c05786c3144e 0x14040d2892b0f9a) (w 0x80c0ef826702a2 0x48c14986f5005e 0x8d401f86e9033a 0x3b410e86e102ba)) (q (w 0x1bbc0dd81a5005e 0xa9c13381a51332 0x208c370405184ce 0xbc02882670ffe) (w 0xd7451340ed834a 0x99c15381bb0bce 0x146076805109ee 0x239421a88d312ed))) (q (q (w 0x205c46e8a450562 0x69423d850b1032 0x876636805081db 0x256c4b1853d1041) (w 0x11ac23488e5033e 0x141410e8b73086a 0x77c24a828701da 0xbc153815d046a)) (q (w 0xfc133805104e6 0x3b60288281114a 0x67e38e80b50ef1 0xf0c0d58aeb08d9) (w 0x67c15d83bf091e 0x1a243288a271832 0x168c2f3892b0cbe 0x234c4bb84710da2)))) (q (q (q (w 0x133c15688e5086a 0x272c0cf421d8dc2 0x1b44495865f1832 0xdac29f8048833f) (w 0xc24204846b1056 0xf0c1ef819f086a 0x1ba410e8b39124a 0x1b8411a81df0406)) (q (w 0xa9c14381bb02ba 0x9cc133803f0242 0xbc07684ff0a02 0x10d4235402f80a2) (w 0xa0401788a48093 0x1441408b6300a2 0x74436e402f84ce 0x322c53e86ea80a3))) (q (q (w 0x19d433b864d105e 0x1dda076cbeb08ba 0x3b43c6878f0b9e 0x2bec0348aff0d46) (w 0x99428481b900ae 0x8d40ff827104c6 0x3fc36e813d15aa 0x3b601780510246)) (q (w 0x1f40dc8afb0125 0x4f411a823904c6 0x2cf408a82930dba 0x144090812301da) (w 0x141c36e40ed805e 0x3b601780ed033f 0x1b7210ec86b0f89 0x3b401782678a06)))))) (q (q (q (q (q (w 0xc261e5874681db 0x2f9c3eb81111585 0x140437480ff17d6 0x14fe1e88704892b) (w 0xefc15d85010e85 0x152c3e286b70cb6 0x1d3c3a6874907a2 0x154e3a886fb0ea6)) (q (w 0x1c3a2e7ca9f0fb5 0x103c1e8870b0c5a 0x1b0c28f834508ce 0xf0c24d87cd0d3e) (w 0x152c26a8aac8c9b 0x1e3c3c587890f0e 0x1bcc3e686c310de 0xdbc28087728cb7))) (q (q (w 0x1f3433a87a518e6 0x196c24a878d13fe 0xbc36e850701fe 0x152c10e449581da) (w 0x1d343a484d5157e 0x8763a587530e9e 0x173c1e889190ded 0x1c8232dc7e50b96)) (q (w 0x172c249865b1232 0x8743e687e50d86 0x31943a8421d94a2 0x87610e872514a2) (w 0x1e643ca81970e09 0x1f3435b8bc90b9e 0x154c0fc8c690d9a 0x67c0cbc21d14a2)))) (q (q (q (w 0x3b424a8115022e 0x2bba076c0ff005e 0x3b607681f9805e 0x3b436e8aa7054d) (w 0x172c48c421d805e 0x21bc3f2871b0e8e 0x125661f86e88927 0x215424a84930de5)) (q (w 0x73c0e88609054e 0xbc36e821d054e 0xbc36e449381da 0x1e9c207862c8aa7) (w 0xf0c32684690f46 0x173c080871c8c13 0x7440cb86d90d72 0x65e01786dd10aa))) (q (q (w 0x65c29f86cf0c11 0x1b7442a81bb0926 0x27fc37980ed005e 0x65e01786dd03a2) (w 0x2b229fc5cf0ddd 0x1baa2e7c46d15b6 0x2442e783c30a7e 0x7441498221002e)) (q (w 0x74424989ff039e 0xbc10e86dd10aa 0xa9c37980ed032e 0x74c153401781da) (w 0x5c0e9c6dd032f 0x22ba00bc02f01da 0x80436e887304da 0x7ec0db823481db))))) (q (q (q (q (w 0xbc00b86dd17da 0x1d2448c871c843b 0x3fc49186e88443 0x24044c689b08927) (w 0x3fc24980eb0dd2 0x4545fe453f958a 0x3fc01780ed0a7e 0xf2c3744017802e)) (q (w 0xf2c3c740ed822e 0x44407684928a7f 0x31cc45640ed822e 0x1e343d587a50f3e) (w 0x45c3e686c301da 0x1b7428180170222 0x8741534017805e 0x2b5a00bc1f9002e))) (q (q (w 0x9bc11b823903ee 0x3b605980f4805f 0x2f1207ac15d1331 0x1384556421d8246) (w 0x173e058825c8927 0x1bb2215c42b0db9 0x9cc00b460988e6 0x196e4c589308c9b)) (q (w 0x200a30cc6190e05 0x154c00b8285043a 0x2f9437446778c9a 0x1e941e587888d73) (w 0x1b363668cb08def 0x1f6c15d85491389 0x1bee658822118e2 0x1c2e07f8c090dd1)))) (q (q (q (w 0x6e2184c3090ea1 0x96c0b5882397e2 0xc2407f85e70b9a 0x74409e823503be) (w 0x159c3858285024e 0x198c37d456788f6 0x3fc63487e50b96 0x14242b3811508f6)) (q (w 0x19342a986770a06 0x45408b86cd002e 0x19dc28185090ace 0x154c326801701fe) (w 0x193656381268acf 0x159c1408553050a 0x154a00bc1f9002e 0x29f200bc0170a0e))) (q (q (w 0x2d0445741f9869e 0x154e100818b08f6 0x2a022b3c34517a5 0x1fe4557467788aa) (w 0x33421d46cd882a 0x2df42ce84088877 0x9ac23d804d1236 0x1b6237dc2010316)) (q (w 0x2437d470b84a2 0x1de41c187948df7 0x284c3dd43838e3a 0x1f6c12583a10c8a) (w 0x24041a883530d4e 0x1b8c37583cb071a 0x7fc1354353802e 0x105c5f441898312)))))))) (q (q (q (q (q (q (q (w 0x116608584588ff3 0x101a42ac10b0ea9 0x42c3ad486b8882 0x19de00b867690df) (w 0x208a1a9c6ef06a6 0x276c09e87bb0376 0xd4c379498b830e 0x80c1c5854686a7)) (q (w 0x154e37d85528407 0x1f3433a827d182d 0x26c615d8770931b 0x1c8c17784fb0e2d) (w 0x30141e58901082e 0x1c521c1c6dd0706 0x262c54c44178ff2 0x13dc1c1841717d2))) (q (q (w 0x26321c1c553002e 0xe0e1a983830796 0xbbc20bc4fb0ecd 0x28a2177c77b0ef2) (w 0x14d429984a100ea 0xe7c210854b0af6 0xbbc394898b0f06 0x1adc355889b1366)) (q (w 0x1b4449089010c62 0x8943bd87cd08e6 0x13dc1e5877904ae 0x154c1c187570efe) (w 0x2fa2177c353002e 0x2c0ff89b90d46 0x1534514438388aa 0x1bc2278539059e)))) (q (q (q (w 0x2c239837d0776 0x104c36387a90f32 0x24041c6867d0822 0x1b4435587e50cc6) (w 0x2eba2a6c2250796 0x9f42a6455386fa 0x13dc17782570706 0xe0e1a984fd06a6)) (q (w 0x66c27e84f7031d 0xd4c1c1820104d6 0x1e52177c6e705de 0xe0e51083bf1362) (w 0x1fd2189c3130fd1 0xefc1de82c1059e 0xd4a2a6ca210f2a 0x104c2a646c789ee))) (q (q (w 0x1f94480838d0cc6 0x1b821c6c3cb0066 0x1b743f285cb0626 0x26b4060863c8a9b) (w 0x77c3b5892d185e 0x1e440ba8b7d09f6 0xcc004854d0e92 0x10443f2866308f6)) (q (w 0x1b741e589010826 0x13f41778353071a 0x84a060c6c706a6 0x288c29c844f059e) (w 0x1aac3f2866306fa 0x117c20884130da2 0x1f3433a822508b6 0x1d243a5847300de))))) (q (q (q (q (w 0x1d3c00584550612 0x1f942e583128427 0xbbc06082130dba 0x84c51087948427) (w 0x84e1e587e50cc6 0x11ec177c93b0015 0x30636380c10426 0xd4a109c67d0ea5)) (q (w 0x30637380c109fa 0x3052189c4f70eb9 0x86c106438d80ca 0x103c4c48406841b) (w 0x30431ec9010a9b 0x3061e587e50cc6 0xef233eca930ea9 0x1ca63f286c78cc6))) (q (q (w 0x2f5c060474f86e6 0x1e56041838e8183 0x20e04080830a8d 0x1b623d4c9890805) (w 0x19dc060410f821e 0xdde1c083768183 0x11aa33bc2fb1175 0x1bfa3f4c437022a)) (q (w 0x13b44b147f9820e 0x61c135498b8556 0x240698956931b 0xabc19189bc92af) (w 0x26c6594836a935b 0x26e618080d30811 0x271638b85cf0e85 0x255a313c6271131)))) (q (q (q (w 0x91437149cb860e 0xd6c4ae80d89447 0x2c742c44a2786c6 0xabc1c3890c9453) (w 0x2a661e886fe9527 0x1cb2086c10d0db5 0xc3a54fc73910c6 0x23045494aa7863e)) (q (w 0x43608686d8955b 0x1cba557c5a50de9 0x16943d346f98df2 0x91c3834abf8b5a) (w 0x16942d387a49587 0x2bae08186da95b7 0x186257fc0bf07e9 0x21543b4461998c2))) (q (q (w 0x1e1c085875c90ab 0x2c5e0858756960f 0x2c7638a81010df9 0x202617880b51011) (w 0x2d424c3c5a7130d 0x35c0328863101a 0x43e08786e890c7 0x209a59bc6691571)) (q (w 0x2c5c3bb48278266 0x2d062d486e8962f 0x199e45686671571 0xa9a5b1c1150891) (w 0x2afc3d548c5918a 0x2dce5cb8788957f 0x2e063b3834f0ef9 0x44413f82830c99)))))) (q (q (q (q (q (w 0x2e5e17889148c9b 0x2ebe3aa85b10ee5 0x2f163c085b10ead 0x11643ac81030e35) (w 0x43e08786e288b3 0x9825e4c1c50539 0x16bc3b94261901a 0x249c1fa480d8ed2)) (q (w 0x1bca493ca4f017e 0x14a25e9c6ef0b5a 0x287c23d4be783aa 0x43458e4be9824e) (w 0x2afe56d8abe821b 0x2b6e37185ab0de9 0x2d5258ec9a10e2d 0x169c37746338c66))) (q (q (w 0x2cde59b80f897df 0x30163b485a90ee9 0x1dd43b68c2d0981 0x2dce5b9878e9813) (w 0x1cea319c6331159 0x49a60ac7930266 0x2fd43c74c17918a 0x16c43794bf59886)) (q (w 0x29c3ae4c198dc6 0x2bac3714c2f8e2a 0x3136085878c9887 0x25ca617cc2f0ead) (w 0x28d42344c4f92e2 0x14a251ac11707c2 0x2e3646b8ab7171a 0x1cba62acaa10a81)))) (q (q (q (w 0x81a62ec73f0b56 0x81e10d812704de 0x31863cc85ab0eb5 0x19f2428c8510775) (w 0x4cc4288af90b56 0x12cc1038c5d18c2 0x13ec1e185870932 0x19942f088b2840f)) (q (w 0x21464e083bb01fe 0x31762d58af90eea 0x317433e88510ea9 0x194419f89c490a3) (w 0xeec33286610b9a 0x88415d89c48cc3 0xef2110c5e10b9a 0xbac33082210cca))) (q (q (w 0x49c52781a1065e 0x12cc29080ff022a 0x161c46b88bb1382 0x81c48d81fb10a2) (w 0x13e427d84fd0dba 0x2a842a181df010a 0x280c1e18c5506e6 0x4cc30b420787ba)) (q (w 0x324c49d80928443 0xb60168169029e 0x14a20a7ca4f1049 0x9bc4fe812703ae) (w 0x173c4b987490ef2 0x148615d87910e3a 0x1cc430bcb47045d 0x148629089c5164a))))) (q (q (q (q (w 0x1482278c4f117cd 0x176c40588450b8e 0xb40a780fb0bb2 0x14f409381d71106) (w 0x1bd4527847b03be 0x2bc49c402d89e2 0xa4c36b8b7d0812 0x13c427e85290646)) (q (w 0xb42a3890b06e6 0x293c27e847b0ac6 0x1b7408a84f109f6 0x270456d80ff09fa) (w 0xf0c27c88d71176 0x160c1ee8a0307c2 0x25da016c4f7040e 0xb455b42078d6a))) (q (q (w 0x15841eb8588805b 0x1622016c6f1005a 0x2eac3a044f18ac2 0x22ec4f345218eba) (w 0x1c4a330c4471036 0x1d143a1874b014e 0x249c0ba877a814f 0x151c405837304be)) (q (w 0x35c5a881df0bb2 0x9bc52780a716a6 0x81c1418aa301fe 0x13f447886dd1182) (w 0x279c27d84f71542 0x198456d840f13de 0x49a053c6f1005a 0x25dc2b186b591c6)))) (q (q (q (w 0x198456d8aa10ffe 0x29c23183d70de2 0x29c1ee88b7005a 0x279c460402d805a) (w 0xabc4a040a7972a 0x13dc27d8ab708ce 0x2a7c44c8a788ac7 0x5240368025142e)) (q (w 0x23dc05788f91262 0x202c32f83bd06e6 0x281c07d85d90bb6 0x293c41286dd0a56) (w 0xc407f811500d6 0xb144e983010d92 0xf0c1eb83dd137a 0x28d436e80a70ac6))) (q (q (w 0x13dc27c84fd140e 0x21c016852b09f6 0x24c410f81628063 0x1c72035ca1b0b12) (w 0x29e38287490ce6 0x1dd43b3837d1639 0x158e5f984668293 0xb429584fd00d5)) (q (w 0x1ae08a80871106 0xf0c27c84ab082d 0x197c44c873300d6 0x24642ec85db1016) (w 0x45401680d70e32 0x1852035c03101fe 0x1c7220bc0f70f7a 0x52457c82bb1342))))))) (q (q (q (q (q (q (w 0x197c1e084fb06fa 0x105c2ec85db108a 0xc4043837d09f2 0x105e07f8115005a) (w 0x105c018806b0e89 0x1ae5038a368063 0xb4295841784de 0x2fbc37a40318062)) (q (w 0x19862d386f48c2b 0x1eca389cb55033d 0x1622428c1c500ca 0x9cc3234883959e) (w 0x2266032833c8c8f 0x22de1a3841308b9 0x2c8247cc40f1159 0x24049490b819e))) (q (q (w 0x5540d6491b800a 0x47c11e829c924f 0x4c40b681730b82 0x18140d881af0256) (w 0x162c00b49398c72 0x268619388bc9283 0x1f3431c86c31399 0x27362d589c58bce)) (q (w 0x1d5a4f3c1751259 0x1ec13549ef9442 0x9a44e84a0383fe 0x1fc433426983fe) (w 0x3440c48a3581a2 0xa5407584088313 0x80423d86fb16fa 0xd0c28083fe8df7)))) (q (q (q (w 0x2974090814c87ff 0xdf4481414d94b6 0x19a63348ade946f 0x29e605f80b31865) (w 0xfe254fc3450671 0x17844a74aa386fa 0x189e3138a66929f 0x1d32186c3210619)) (q (w 0x16d43774a6783da 0x2b7e37184fb159f 0x2c763cf85b10eb9 0x2eba5a9cc031176) (w 0x2e566018adf1176 0x1d6c2d888bb0f2d 0x239c4e045b19806 0x2fbe1b288ba97cf))) (q (q (w 0x2fce60183d71831 0x300c23084651381 0x2a845224bf397e6 0x265c27c85b09867) (w 0x2e541e189a909a6 0x2f1461986f116a6 0xabc1d184f7121a 0xf5c56d8adf0756)) (q (w 0x38437c43ab9806 0x1be621a89d281c3 0x21144d4840f07e5 0x265c1be865d09a6) (w 0x1be45e282f113f2 0x300c1e18adb0b62 0x16c658e8adf175e 0x16c24cbc44713d5))))) (q (q (q (q (w 0x2b6c4cb84f709f2 0x16c660186f10756 0xa6a4cbcc031176 0x1c1439b829b8486) (w 0xa6c39c49f98eb6 0x27e423983130e0e 0x14cc29b81df0cb6 0x199432e863902ee)) (q (w 0x2b7c1be83830376 0x2cb432e429b89fa 0x1d9c3bd84ab08e6 0x32244e4826511ee) (w 0x196c0ef812702ba 0x2ad456d4313833a 0x3fc0a786dc8707 0x2b6c5f984fd145a))) (q (q (w 0x2b7c1e18c030b62 0xda43a1414f8576 0x1bfc39882430706 0x143456f87550eda) (w 0x2b7c189814f0dba 0x152407f829b0aea 0x2e341e186f109f2 0x225427e89dd0b06)) (q (w 0x111c5f98a2d09de 0x16c41f08adb132e 0x13e437583ab1806 0xb460c414f89ee) (w 0x53e601814f0a56 0x53c14dcacf0dc5 0xc4e248847a829f 0x30621b4c8011749)))) (q (q (q (w 0x53c14d8c03108e 0xd1419d414f95b6 0x1774207865108ce 0xa6e17880f9166e) (w 0x1b821c1c37d07e9 0xdf41e043ab81ae 0x14d435586d087eb 0x13be5ef81268923)) (q (w 0x1dd2299c3d10779 0x107c4c045378b4e 0x196e08380f68b63 0x162a32ec1c512f9) (w 0x29ac4904665895a 0xfe417b8c1e9003 0xad4422841b0832 0x1a744908905057a))) (q (q (w 0x3f217bc37d05e2 0xcdc1e0489580ca 0x2e9a482c3f901fa 0xb642c549818566) (w 0x231e46385a285b3 0x265e56e887f1171 0x9e01380910149 0x13c2052c41508b5)) (q (w 0x169c36244f1948a 0x1f742c446c589aa 0xabc1568569133e 0x21410547dd8872) (w 0x265e08989969393 0x27765bc8a391435 0x1e52463c2f1118d 0x1b721fec3a507fa)))))) (q (q (q (q (q (w 0xf2432247958a12 0x20b451049f9878a 0x1f4a416c3cd08be 0x24a250dc5a90852) (w 0x112455f4a6b8a96 0x305a567c46b0896 0x238c0a74adb8446 0x100c559840695bf)) (q (w 0x1d7c081898e9567 0xf0c4ac4b1d829e 0x11cc3688c3d0d12 0x88c57e49598576) (w 0x2cde0a78920965b 0x1d325a9c0b30e3d 0x13d25bcc77d017e 0x179a27ac1a30b3e))) (q (q (w 0x7b4496459f925e 0x24be0e281ac925b 0x2e3636c82470de5 0x2e162e780b11709) (w 0x12e216ec2dd06e1 0xe5c1c2437185c6 0x15625cac3bf0782 0x1b0c3e885930742)) (q (w 0x271c5ed45598f9a 0x53c467898f0c76 0x16c0308ba5852e 0x2f160a787ba975f) (w 0x18c45aa4bdb852e 0x34436b886697bf 0xa405446d78012 0x2fce08988e48153)))) (q (q (q (w 0x300e225811308d5 0x283e1ec83df141d 0x21f6204887d0819 0x24a52bca570da1) (w 0x2a0442e4c1996f6 0x6c02b8c190b4e 0x27c60c811a983f 0x28e460f8ac704e2)) (q (w 0x8e400d84b30dde 0x24a08dca3b02c2 0x217260fc01b022e 0x15c60f8c3397ea) (w 0x281c462827301fe 0x7dc62d81ff0402 0x3fc60c8c32983f 0x7dc139867f1472))) (q (q (w 0x307c3ea8a0700ae 0x1f5610081ff0036 0x7dc0ff811b0de9 0x256c2b1411b8402) (w 0x28ec25b811b13e2 0x13f428481f70402 0x2a040a78bf08237 0x2fac3744c1f8faa)) (q (w 0xab417186549867 0x7dc1008a3b0972 0x315627e85070cab 0x307c62a85070235) (w 0x307e1a788e88237 0x263a503ca071845 0x31560578c23829e 0x30aa62dc0ff14fd))))) (q (q (q (q (w 0x53c53f4c2b8f5a 0x1db42a9876a98bb 0x19fa630c7670ee2 0x187c3c24c6384e6) (w 0x1e1460387048c3f 0xec45fc4c078ef2 0xe441d1858898cf 0x2fd44c74c699632)) (q (w 0x31a420380af0c32 0x319c10081ff03ee 0x308a636c9f30122 0x101c0578c6d082e) (w 0x7fc1008c6718d2 0x27cc048861903ee 0x105c62a89d098cf 0x116a62ac4fb09ee))) (q (q (w 0x2bc203840f1102 0xe443f2898f0cf6 0x53c0d2850b0fba 0x228426485a08fbb) (w 0x2fe2264c4070812 0x132613284c90b3a 0x1f74282826513a1 0x319c62a84c904e6)) (q (w 0x2440ff82010c32 0x197c31e44c993e6 0x71445a463d8da2 0x132626486e88fbb) (w 0x20dc28482690371 0x1b740fb82010a06 0x13244f98afb0462 0x14245eb89d084d3)))) (q (q (q (w 0x2440ff82010c32 0x9a436e8503029e 0x1bf2134c9f30992 0x7143b08757105a) (w 0x2b841ed84990a3e 0x1d5a1edc14f08be 0x1bf661184c994f2 0x27c42c687ad0542)) (q (w 0xc4415582af07ca 0x13ec1ed83450686 0x179c31c8c5d18c2 0x1b4435585a30b92) (w 0x22d60a787e50cf6 0x1d9c02c835115e9 0x29fc42e876f159a 0x22d427b850107b6))) (q (q (w 0x1f942e4865f0cf6 0x53c60385a30da2 0x1dc441686fe86a3 0x21443ab43db94fe) (w 0x2fac1ed87670efa 0x341a884f90a0a 0x9a40488619029e 0x8044f98afb0042)) (q (w 0x141430f435183be 0x1aac3b485390a02 0x1ddc1be86d114fe 0x9a40ef83510f16) (w 0x24430c814f0402 0x25643c3435193e6 0x98c0dc43db8f16 0x126428f81bb0ee3)))))))))) (q (q (q (q (q (w 0xf6c1a78c5715c2 0x1b442e486ab18c2 0x141c3778c070b46 0x1b7428184fd0a12) (w 0x77c0a7861906a2 0x27cc0488afb0462 0x1dc2134c20104d2 0x216451b4351906e)) (q (w 0xfc351878b0eee 0x8041398bf504e2 0x1ba4628803e87b7 0x80420b87718dba) (w 0x27cc57d826906a2 0x1b9a134c1f70462 0x1b4432f86f11442 0x263a416c3c30c2a))) (q (q (w 0x1bbc2d386c516a6 0x1b143bd485181fe 0x140437a88510efa 0x27c42b1854912b6) (w 0x20b6138882d0b12 0x12dc41688c1080d 0x28ec6348265095e 0x9bc13982a7024e)) (q (w 0x9a40ff81f7082e 0x76a20bc6470402 0x105c0b286550a0e 0x76e0fb82011476) (w 0x1d7438381070f75 0x1f7a323c14f09aa 0x191c28d47df829e 0xdf43bd4647829e)))) (q (q (q (w 0xcd426183c10f3a 0x219c0b58c610666 0x20b628485070372 0x1d745f08bb50985) (w 0x20b436e81c5034e 0x226c4c7885d015e 0x1b4432f8b3702ee 0x4320d3c345029e)) (q (w 0x69c416c0ff0892 0x69e0a78519068a 0x1dec1fac2bb07e9 0x141c61688670f22) (w 0x196c36e80af0a12 0x1e743ae8707038a 0x178432f81a709aa 0x53c32385e70da2))) (q (q (w 0x77c37786f50fbe 0x840488afb0462 0x7fc4f98c69082e 0x9a41008a3b0932) (w 0x28b20d3c1db03ee 0x28220edc8171466 0xc42323c0d91466 0x1d8232dc435088e)) (q (w 0x5a40dd87bb13de 0x197c13d8583024e 0x19dc19186d10b42 0x196c23383c31176) (w 0x76c07f86470686 0x275a32dc14f0a16 0x13223cecba7095e 0x4340dd898f0f76))))) (q (q (q (q (w 0x99413e81b910ce 0x53c157839104c6 0x2ca42b147df8b1a 0x1f7c45d8a090562) (w 0x69c3ce865b0a12 0x8c40fb81ff0402 0x8400a809115f6 0x69e4f9841704d2)) (q (w 0x166418681831179 0x12dc2338127086a 0x162c50482b11652 0x237a0c1c8bb0b12) (w 0x98c13e88bd0232 0x60c157844709da 0x11ac07f8c7c8307 0x158e18f89a0861b))) (q (q (w 0xc3463e887f0219 0x5ac615430d8ac6 0x179c30285e1061a 0x195425b86dd029e) (w 0x13fc28081831476 0x24420b81a70a06 0x7dc134820113e6 0x53c4548be0861b)) (q (w 0x22ec488810d0dba 0x195425b830d0562 0x140c27f81831476 0x69c28081f70402) (w 0x27cc048841704d2 0x158c60086ee8ac7 0x22ec5148467068a 0x195424c84b7061a)))) (q (q (q (w 0x13fc28081831476 0x2440fb8201034e 0x27cc20b814f04d2 0x318405789d08307) (w 0x5dc0a78c5d131e 0x149436e882d166e 0x28ec4ee84fd09f6 0x7dc0ff820103be)) (q (w 0x13dc4f984170122 0x28b20d3c2690306 0x69c4238657156a 0x24413484170306) (w 0x11cc248418393e6 0x53c37686f10dd6 0x161c2a48087034f 0x77c13d81270966))) (w 0x13dc27c81f70402 0x4d3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27202970889757340920266758),(11,136352395354240),(17,936862535503896711),(19,6752269527285920596103),(22,1121528813466951794),(23,869297544702058646),(24,9187564039925564448897),(31,869295341987176495),(36,1139534415481405600),(40,106114751733806),(42,66498447071048940483936394),(51,2877899250978160459782),(53,9187568552321285054636),(54,12215058583),(59,65289816489413132611166344),(65,133605830647955),(67,139104932995265),(71,100617461899411),(74,13577312604388663763017),(75,13577366650333038239821),(80,139104933011688),(81,8486484121854260568154),(82,106390195055573522862243872),(83,8486340029209193005098),(84,7969898747490334834823),(96,74961887142613322904313953),(97,1824007880823758854),(98,19646963250823611354791942),(106,102265051635847),(107,119857236893723),(108,123709286916303),(111,47189460052425859838996917693020610586),(112,1116998272919207993),(118,32342123342444148608442382),(119,14832279698),(122,8855306447427124650144),(134,105563586494497),(135,123158188458017),(141,623997042332009209932501147791),(143,222104838832168),(150,31131758528153741401669642),(164,104581381537576552160452686),(166,5111642644108036047927687804731526),(167,1572993),(175,126455515504777),(177,73148498426729119549341864),(183,32340684347767820887670790),(187,3416435),(188,13355924648406880313355),(190,32038452901873012317683722),(192,102815948431406),(193,9187320822455002652810),(194,623997044361407791257596911796),(196,542280003786613252324896956554),(197,8966176068551893532811),(198,139103053766856),(203,132504104591520),(207,1892398),(211,8929278100444950724658),(229,4132304886632685076520),(233,132504104468526),(236,1135044011536818345),(237,1139547610023583904),(238,8634112159971199967296),(249,34456378341592113233592338),(250,34456525915544701768908806),(252,12322934004627232382990),(254,1121529913046163637),(257,1094498968963309715),(259,75264598406563865749192872),(262,133053390676114),(265,76169189261416255499747360),(266,12550733981),(268,15385107005820423782420),(270,1089973376687399081),(272,3800277004654618165262),(285,824256600088977543),(292,11806492703664101392409),(294,1013424279059169433),(297,36269877760486248263516184),(304,1292565532004139034),(307,1925166),(308,9335174030107950375091),(327,138551351525532),(328,138555109933185),(333,557138303620693416452831789070),(340,216059672625224),(357,7505115550093248009750285254524978),(364,1121523864390131863),(366,1080987070435565772),(370,76473708765680674817704089),(375,1094498966547021958),(379,4722929496052166516815),(383,6937411063155642406598052764311628),(388,1117015865373171770),(393,15705383139),(397,224854087524358),(406,66196252698791761784455307),(424,58337570689435776014663822),(425,9150666050926625685601),(426,3542153209056389070920),(428,4132503064260091936840),(430,128646820257835),(432,1094477525197996179),(436,1139543211977146528),(438,131956429430990),(439,12987016787981905813536),(440,1080992019110371496),(443,4243124977508542398470),(449,1558308699163549722),(454,235850546143264),(461,61479310120983581885907971940762877992),(463,11806479223652350337056),(469,119859250954267),(472,9298262516566905512115),(473,216198623455870990),(474,1080983767806246939),(493,594278926746530664867429769263),(506,1540294301392265295),(510,14832787611),(511,8154397743114857177230),(517,8670960626972128403595),(529,1837521980522823709),(531,3948040130970779885582),(533,1008912431685419136),(534,29017651170518961222123548),(541,986399382491603083),(546,9187491980133442781341),(548,1121520016233332893),(550,1135030266232520860),(551,576524531696156754),(556,123158188490785),(575,10470228001),(577,1080970024716599343),(585,940872213068905544127873450024),(586,15033663521),(590,8929066404873044705419),(593,13208413748962376736809),(594,114859759342597481028821024),(595,1747432393037717551),(596,891425031574052344718489354278),(597,12618608894186114187343),(606,7708172342585058639872490431930394),(612,981890280205058075),(613,132504104632480),(614,130305953980587),(615,74962256266685568695664792),(624,37783101318056363772248104),(626,33853944816841031007174696),(627,61147003124512628533347499552801423432),(631,1121515067961409708),(632,136905506963669),(633,9335151511563212128465),(634,15906717917),(651,316949224232501751111798423584),(656,94909310780768273616486447),(659,16443654365),(665,188024609194009),(667,1135020364452995150),(671,1135030259722166361),(678,1540351479419478104),(681,13651108587333000847410),(684,112434824153659314663161908),(685,7627107077052457967525339046019156),(686,1121528813467697312),(691,932356183070220359),(693,4722929496602325114972),(695,136355885244595),(696,9298262511619103187123),(697,9298276039463033012434),(699,7708226811946787259666526789640240),(712,114852675792886373922201692),(719,70372435574822),(721,3473536),(728,1032515441575166157706720682010),(732,213856219643910),(733,9187451394953929654320),(734,216055242899462),(735,213308745809960),(736,222652312666118),(737,224851335921670),(738,224853617901608),(739,3449143),(740,3481969),(741,3514655),(742,3547451),(743,172627285393437),(744,702645111263797276),(745,129205167022126),(746,3514653),(747,3383583),(751,576504186167099418),(752,3547423),(753,216057524879400),(754,70372703944730),(755,3539072),(756,3187043),(757,8117553794560386285702),(758,3186983),(761,3186987),(762,6774587278111916776881606179225670),(763,17531121683048928624328710),(764,164382626119752),(765,623994323983012606578899943471),(768,12282405030),(770,3547439),(772,128650578813027),(773,1013430877135569050),(776,3350835),(777,218258695880776),(778,16913399937),(779,767592345192441868000164200495),(780,15033630753),(781,2810167),(782,3547447),(783,8634112177563386011744),(785,3383611),(786,3947868971642804027406),(787,4280162589089502519322),(790,1711436585998639196),(791,1441220604597829680),(793,316950433158366403936270016544),(795,3579082729848245190688),(796,3547457),(797,70372502724658),(798,8080367529002653122592),(799,3285347),(800,3285329),(801,222656742391880),(802,224306009833544),(803,1139547610023600335),(804,3318091),(805,67797402372312750923445173886997069834),(806,106114617417881),(807,11142887295272188502054),(808,3481935),(809,3514703),(810,623997044287575755326783643816),(814,4722875425365424463904),(815,3449175),(816,16912490609),(817,3514711),(818,136904701575369),(819,37783101309053563839307802),(820,190767213789209),(821,3514715),(822,8633945489401927565418),(823,37480131907821365445066780),(825,32438411829273),(827,9187491979034602627275),(828,36574286156395326617550880),(829,3514721),(830,1035941176878358592),(831,9298280515572252205216),(832,563003285842821152),(833,222659225526348),(836,3449191),(837,3481959),(838,576487143736950822),(840,2973999),(841,3481963),(842,2974031),(845,37480832969660159670714408),(846,8590606406),(848,70729023428980979499384970),(849,1135030266030686301),(850,3984978645767281827866),(851,4722911480553876947000),(852,11142315338119445266446),(853,3449203),(856,1094495670428213395),(858,106114953052320),(860,16644833369),(861,1585320401054597185),(862,599232499111764944048062873734),(863,157783878418458),(864,1418704259755442284),(866,68727262290027),(867,28790423634),(868,73148314112430563477061792),(869,508960090381549647),(870,38690238436157450175053856),(871,3121280),(872,3440768),(873,12081045672),(874,8590655558),(875,8634062628076712738963),(891,1117024664016519257),(892,626470808524578760987007107276),(893,22199165617244660621968667378823211748981138931851),(894,981890280205058080),(901,83571004416057),(905,11806956609064363630624),(916,8590655570),(917,9150639005139001606187),(935,14161018968),(952,1080987068824740014),(970,1695790),(980,1540352033538261080),(982,131954280636463),(983,12322934004627232383050),(984,119311240405195),(985,576496489652813838),(986,136904298733721),(987,2941231),(988,9150621011627119288416),(989,70373106647072),(990,157236270161952),(991,86447346669393527331102785),(992,3449209),(993,1008908577555570715),(994,13872496542763753201752),(995,1035947773545725979),(996,38689795628726339617808416),(997,1053911039865389104),(998,3383424),(999,576527280542253112),(1000,70377133670492),(1001,576514084792041504),(1002,75262753556496865658331279),(1003,576514084523606048),(1004,4722884455657577693222),(1005,544999334170386520),(1006,111225787599529898595065903),(1008,11142297321521979711530),(1009,100617059221639),(1010,3506304),(1011,2351232),(1012,1013430326641827997),(1013,8855198355534348337206),(1014,11142315338119512449038),(1015,15032918049),(1016,576527279267119136),(1017,1094477525801844870),(1018,3357681261970483920902),(1019,86319984803898),(1020,927825091357057057),(1021,2744448),(1022,11437247068317392617499),(1023,132504104542368),(1024,576524531696025650),(1025,139101174333608),(1026,1135044011537260713),(1027,102814874558598),(1028,32342160285471893740666909),(1029,3416379),(1030,1117015866715676750),(1031,1008892636516057146),(1032,9298028310144358809756),(1033,3099395317540793450536),(1034,1013431426891784399),(1036,1139534414675976345),(1037,139103322218696),(1038,1139531116141191322),(1039,3481903),(1040,76472860111866094232944800),(1041,6494042137350181486624),(1042,48383209504782),(1043,4722830383870988599310),(1044,4722830383871055749134),(1045,1139531116342493384),(1047,3416445),(1048,1121529912374952103),(1049,9150593972441799458873),(1050,869293696008708268),(1051,106114953126063),(1052,213310893555784),(1053,139104933011672),(1054,842267148361449518),(1055,265742617940377626),(1056,986402131471908998),(1057,1139547611231699122),(1058,3416411),(1060,1139547611231748312),(1061,2744607),(1062,128106997809320),(1063,136355549806721),(1065,995414275643351176),(1066,1008919579114192929),(1067,13208413754460270542886),(1068,1008926173768187931),(1069,1035930179346415643),(1070,8590196750),(1071,102816619372691),(1072,131956429463761),(1073,65892213035076882199339040),(1074,1418697662014439474),(1075,8634062630277010899082),(1076,8486484158686758821927),(1077,1139531116342124698),(1078,38690238458675448378826784),(1079,1035933474257379361),(1080,8633918497494601515146),(1081,1859759),(1082,1918659564040838266886),(1083,9150639008432972570679),(1084,13651153631026661179442),(1085,9298086821201158496334),(1086,76170591763467142023053466),(1087,123709890822301),(1088,10201342041),(1089,1121515066753458342),(1090,8929066404872709161106),(1091,13208332681418425950255),(1092,70373106712608),(1093,14020088509751603503133),(1094,96718788480624496352821280),(1095,111834973357709642949214290),(1096,1035925232752582790),(1097,990912328639144083),(1098,157235464757274),(1099,9335169527061367455956),(1100,1504246261309030447),(1101,3416427),(1102,28110587830386968389304326),(1103,102266796662930),(1104,134706416476306),(1105,576519580135342127),(1106,139101174399144),(1107,1013430327178813600),(1108,131945757810735),(1109,131953072807985),(1110,1711436585461702748),(1111,9298276039463032750258),(1112,16443080872),(1113,157235464757280),(1115,106390194929469433955590176),(1116,1085491220019675289),(1117,136904298930380),(1118,1090000867967975594),(1119,264950300866598327018450124818),(1120,123709890977992),(1121,16710967385),(1122,1121515067424448672),(1123,4722852930459380867114),(1124,9335151511563212128460),(1125,1914056233065988110),(1126,1080970025589129376),(1127,17833685210871661313736710),(1128,138555110105300),(1129,16645005533),(1130,134156727500975),(1131,132506252378321),(1132,8965959893569615552647),(1133,123709555318944),(1134,1117016416404635800),(1136,1094477526070542490),(1137,12953428128),(1138,123709823721632),(1139,139104060383445),(1140,563012083009585200),(1141,1974350),(1142,95662746640433),(1143,1103503417626951836),(1144,133605831188693),(1145,1094498968963555482),(1146,576514084724998173),(1147,120410617782426),(1148,1711489362825191531),(1149,1094498968359362743),(1150,123709622419609),(1151,563016481593032760),(1152,576514084792107040),(1153,576511335945879578),(1154,104584702257691367655989274),(1155,27506161805062804009533446),(1156,157783878352922),(1157,8080516178031825715357),(1158,8634067138824709456076),(1159,1441220604597829664),(1160,8855450584058294812829),(1161,7505387856700126030729720984199195),(1162,13356005721448725102666),(1163,12765628834750780792861),(1164,157234122457117),(1165,10201784459),(1166,517963990832513038),(1167,12987052816778052313120),(1168,3408000),(1169,9297861645066738270240),(1170,100616656593031),(1171,11142090152090762821673),(1172,576529479565672540),(1173,70372704010266),(1174,4722884429266077171738),(1175,11142342363015744405542),(1176,1035928531555958952),(1177,576510784042319914),(1178,130307229155533),(1179,13208413754460270772294),(1180,8782600290678451883182326737420302),(1181,133605830877331),(1182,136904701575337),(1183,9335174031210683580598),(1184,1044953873759264896),(1185,1139547611231781084),(1186,9335174031211019157681),(1187,1058469622188753101),(1188,76171514204273412018700455),(1189,14020647011082321240156),(1190,1558296054712582203),(1191,238050374557721),(1192,297140974715045566830726447156),(1193,27506124911574656590430214),(1194,3357681263619953197062),(1195,1089991519904424075),(1197,131955691233486),(1198,76473524289237686672859340),(1199,1085473625149415592),(1200,9298276025712023183453),(1201,1139544861982859464),(1202,9187564022332707479729),(1203,12282380423),(1204,132504104632497),(1205,157236269940765),(1206,133605831123122),(1207,3099408830539973672970),(1208,2842752),(1209,12765709907790410670109),(1210,119861331779735),(1211,1099011914909565140),(1212,4206335084793312657414),(1213,4206317070394803175430),(1214,576496490189815840),(1215,186368428949510),(1216,1089998668675989575),(1217,1121524415823511724),(1218,264944558653512676857186967592),(1219,68727060914268),(1220,22952960088),(1221,1139544861915750605),(1222,842270998598467723),(1223,8590196762),(1224,85765866799136),(1225,3357685767219580559378),(1226,1950129011758137376),(1227,132506251927705),(1228,1080970025119318176),(1229,309517956997911143298609086504),(1230,563012083009781840),(1231,76473745650166570851860680),(1233,14161469587),(1234,7383693401798483610300883088785451),(1235,25390357139784014084825098),(1236,9335169527061367455961),(1237,67133519155187911042231414372339908647),(1238,1090001416717295821),(1239,1504253408134668358),(1240,1121528262638026956),(1241,1630361895557636173),(1242,1058466873409495179),(1243,30829305680793252013359110),(1244,990912328303599755),(1245,4612122917624391098400),(1246,1089992070801293514),(1247,1090000317541212365),(1248,1085491220020101280),(1249,1540287703315791951),(1250,38690238458684244471906369),(1251,213858971246598),(1252,1089987120515678387),(1253,1089991520239968395),(1254,4612231016110881308737),(1255,68723839205408),(1256,73148646149313139567640714),(1257,73148646153823889913397452),(1258,133603213631654),(1260,4169401060405050466336),(1261,16980074664),(1262,9298280542513911357620),(1263,16712106073),(1264,188024206442515),(1265,819740898048262171),(1266,136903761952921),(1267,4722848400468722704410),(1268,13577348635934797389872),(1269,9335169527061703000269),(1270,139104932921525),(1273,842273747645841542),(1274,842273747646120104),(1275,1040434330542112918),(1276,224306882355276),(1277,136905506881717),(1278,130306826453197),(1279,12953387165),(1280,986403230916870298),(1281,842273747041968275),(1282,8966153550553756844200),(1283,616567288468572639522555617454),(1284,139104932790485),(1285,921139219441970303187357958226),(1286,1121530462131069129),(1287,76473708765686172778963097),(1288,16980123816),(1289,1842034374364004401),(1290,777460801234050365134383431720),(1291,120409073868934),(1292,1121529913046376658),(1293,563003285104230429),(1294,130306356682952),(1295,136905574113449),(1296,188024206614616),(1297,105561236906039),(1298,9187568543526937108682),(1299,9335147004664445804751),(1300,623997044361407791259945992392),(1301,139104932790453),(1302,1139547610023592096),(1303,6510092344),(1304,238048025960486),(1305,1121520016837714127),(1306,70730241049204429214081162),(1307,576523980396781594),(1308,1135041812513890484),(1309,1135044011537268916),(1310,6899901992032109551670),(1311,1013428677374443677),(1312,1819489987075645487),(1313,102816485294234),(1314,133605831155925),(1315,119861331779730),(1316,28455182449),(1317,74961702841851407391522968),(1318,28723388481),(1319,13824811023),(1320,12953542824),(1321,1288079523354746894),(1322,1139531116342476954),(1323,576517933821083686),(1324,986407629500252314),(1325,1135012671227527324),(1326,1135012671227568284),(1327,8966135548799832473746),(1328,14020102025498824892461),(1329,562985691509047338),(1330,123159194714208),(1331,8855274888140710928435),(1332,164380478373928),(1333,4722929499351238410332),(1334,1504245711217672239),(1335,11437499272096421175334),(1336,133055739748498),(1337,1414162722278776874),(1338,1013428677307007133),(1339,9187491979584358441120),(1341,13651113095330943262770),(1342,1504258905759932430),(1343,70374046162976),(1344,15033958433),(1345,1504246261309063215),(1346,927843788289327131),(1347,1080966175620202523),(1348,1008892084880891931),(1349,106390195055573522660458525),(1350,12322934001327489499150),(1351,7600923311624432263215),(1352,927847080649941007),(1353,8966171583096624423118),(1354,121510666330258),(1355,9003105611335123452051),(1356,927825094242934862),(1357,106114953052317),(1358,12322906976431257542726),(1359,1504317179809054790),(1360,1974499),(1361,1558308699096301594),(1362,8486321992267675230262),(1363,1053957225595887754),(1364,1080992019110371495),(1365,1121530463741853863),(1366,73450877631245545411035336),(1367,16912490617),(1368,134705611301043),(1369,8117553796211801292946),(1371,1085491220020134100),(1372,12765628834750780792858),(1373,990912328639144093),(1374,13355929156955920621615),(1375,138555110064257),(1376,1116992773347287094),(1377,8633760840166997958711),(1378,136354475475033),(1379,106114617516192),(1380,134704335896755),(1381,9298212923638247186507),(1382,927825092632322126),(1383,8855450579656691130497),(1384,316950433453541336762848837711),(1385,1053965468308422745),(1386,1089973376687440038),(1387,824257699600760999),(1388,83573018345611),(1389,9187582049376271696032),(1390,1085491218744606873),(1391,11611144321),(1393,9298167934925336166493),(1394,1013430323420307610),(1395,136343804387383),(1396,68727597858924),(1397,10469515297),(1398,13208386729564038815782),(1399,1974318),(1400,9335174024610325127337),(1401,136905574064332),(1403,544971292731113504),(1404,1135033563760001095),(1405,12282093703),(1406,9187577558970112794791),(1407,1558296054712647739),(1408,9187577558970112794774),(1409,14462490573459618586630),(1410,1099011915244781735),(1411,1053965470992777249),(1412,128655343083563),(1413,16712007861),(1414,133602945179814),(1415,9150639029324163661929),(1416,12765628834200420999194),(1417,13355924648408021327914),(1418,132504104689824),(1419,1008926176184057889),(1420,1135041812513841332),(1421,9298249016208954138736),(1422,1080969471201615898),(1423,990912328102273181),(1424,6899906535768945041562),(1425,16712007769),(1426,133603213631623),(1427,842273747176317063),(1428,16711819465),(1429,9187491977930661314694),(1430,9187559513235387703463),(1431,120410617364555),(1432,127005875388591),(1433,68727597850716),(1434,9298280542513910939817),(1435,3408064),(1436,1013428676367556761),(1437,7626495532557135621407211329585192),(1438,123708011577497),(1439,1396179110363332663),(1440,15033442429),(1441,576504187979350030),(1442,111229809057301859507437616),(1443,8486430115490425069607),(1444,102261762416683),(1445,126447528566823),(1446,126456051392551),(1447,157234122432537),(1448,10552519480646496944142),(1450,11806492730053185888288),(1451,1441222253865263129),(1452,1396148323769171987),(1453,1819518574713471015),(1454,1008919572671488015),(1455,109412398870107956040917039),(1456,1013431426757140633),(1457,1121520016233603229),(1458,124806113878154),(1459,1824026575072108616),(1460,297140974715081595626671513649),(1461,1837537373954220104),(1462,100616455266439),(1463,837770148085809267),(1464,222109000056931),(1465,9298240005718076661856),(1466,1914089222441812010),(1467,309521583996843517607345029160),(1468,1080983769819512859),(1469,136905574064281),(1470,1094498968896159890),(1471,1013430325634900122),(1472,8855419053355559501905),(1473,792729753094307879),(1474,32438948700174),(1475,32438411804686),(1476,1013429227197423769),(1477,1013430876934668495),(1478,136349642858551),(1479,1292596318933803034),(1480,2176950012070290743302),(1481,4549855657513092737182362124116101405744381958),(1482,12619095225769587687442),(1483,109412398870107956041179215),(1484,9187564039926302974112),(1485,1121520016233693344),(1486,222654258888719),(1487,11142099159290017587238),(1488,950361788171845811),(1489,1918673077040220094479),(1490,160950038792278780001248165894),(1491,1089998668676251814),(1492,1842015682263474191),(1493,1414189110826254383),(1494,76171514204273412018692263),(1495,195614173428622344027323498511),(1496,100615582834826),(1497,9335174029561080225960),(1499,576519582752784426),(1500,4722884455657577725994),(1501,1010267275345448851108805279782),(1502,33853944816841031007215656),(1503,563012080190742560),(1504,1013430876397731993),(1505,2398310943704054120463),(1506,105557478735904),(1507,16644243545),(1508,11806492730053185962031),(1509,9150404801458388541468),(1510,13651153631026661253170),(1511,113258287980576),(1512,76169411027718040785748122),(1513,16644964481),(1514,200662080110598),(1516,13208332681419029930031),(1517,4362469408),(1518,27203745788116975902408719),(1519,15200693639615743385632),(1521,157244793782304),(1522,16643792985),(1523,76473450484242045187334304),(1524,9187577555674530742444),(1525,131955220553809),(1526,106114953125934),(1527,1121528813467672785),(1528,9597616160),(1529,1013430875927584921),(1530,138554573062273),(1531,1049461873043996824),(1533,62126769430560),(1534,102265051414560),(1535,9335174031210079535316),(1536,576522881690370096),(1537,1139534414742790297),(1538,1135030265225158734),(1540,896344759624742151614636867626),(1541,100063678832697),(1542,136351656190009),(1543,70374851567648),(1544,119859250724896),(1545,95666102198304),(1546,8855473083357954695207),(1547,9187451432341821816992),(1548,9187577550721627865222),(1549,188022394593353),(1550,576519580135317530),(1551,4612194984015663063088),(1552,1094501715594895529),(1554,12482994203),(1555,8590147598),(1556,576523978181894170),(1558,8855491110951476633678),(1559,4746623647145814445031311307702286),(1560,13651108582384392953911),(1561,131956429406289),(1562,136905507012789),(1563,108203104088588605979025455),(1564,1396172513092231215),(1565,1396179110363324454),(1566,70375657111631),(1567,10469777441),(1568,94909827478753528008081455),(1569,12886179873),(1570,8855491099955487432747),(1571,86447494243346117275418638),(1572,1085473625149374624),(1573,927843781712404495),(1574,1117015860943790113),(1575,4722929491653046165533),(1577,10469466139),(1579,4722875442959758254112),(1580,12483526683),(1581,88519276617775),(1582,105558418251808),(1583,1135026965348057115),(1584,916148777717380262761379512370),(1585,1121502422638190752),(1586,70372703862813),(1589,1080990361922953287),(1591,157244794028064),(1593,9298275991627162722397),(1595,9298239962829606887517),(1596,1134990677303369817),(1598,157243987583008),(1603,9298240005716868702286),(1604,133053390708902),(1605,940910601039015841513018720334),(1607,14630215707),(1608,14631256091),(1609,133603213631638),(1610,1139547611231543464),(1611,9298212957725321977899),(1615,981886983817609243),(1617,9335174031210079535255),(1618,9335174031211019157671),(1619,1103514962096447634),(1620,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3a186c9e50125 0x116436e8417829e 0x30644ee8a0704f2 0x13ec25981271472) (w 0x7fc0c1800509fa 0x7dc10082691476 0x158e0658b208923 0x152427b8a07034d)) (q (w 0x27740ef84910b12 0x13f410081f704d2 0x1dfc53d877a834f 0x1c8c53d871e84d3) (w 0x1de2248c2690166 0x5dc248871d0166 0x12460a78b37131e 0xfa2cccc3d0dd5))) (q (q (w 0x1f9232bc27317ea 0x12ac3b3465b829e 0x53c62b86e88957 0x1c8c3dd87548e47) (w 0x49c0b2858b0786 0x53c0d386ef033a 0x6e40dd81f706a2 0x1c8e1188183030e)) (q (w 0x1dfe0ff8ad90305 0x7dc3ea83510db9 0x59432a479d8462 0x28ec08d85070372) (w 0x69c11881f70402 0xcba08dc183030e 0x166c39180470082 0x161c1b6830d0a4e)))) (q (q (q (w 0x7fc10081650b16 0x60c4ed81a7000a 0x1b7408d827d08b2 0x9f422c88230f3a) (w 0x60c0c3814f0462 0xdb63ce86dd0236 0x140c52a80ff0921 0x276c2348507096e)) (q (w 0x77c132827d0a4e 0x15243ce86dd0236 0x8040ff8b7b1142 0x1dfc1b683e10b16) (w 0x162c0b3807686db 0x4345bd83e10ad2 0x26c4237407781fe 0x1dfe51c8c188e47))) (q (q (w 0x146c3cec2a10ebd 0x17742eb85c90c62 0x1dbc2dd87748fbf 0x1d9a2ddc7df1166) (w 0x1dd40598c2d0816 0x102e07b88b30e2e 0x1f7e3b78b550ea9 0x137c1a685f902fd)) (q (w 0x1bd40ca851f09aa 0x1f7c03283b30f3a 0x17742eb85c90c62 0xcc12b85bb0816) (w 0xd36547876e8067 0x28ec24c87ad0065 0x143bf85891632 0xece3da80928067))))) (q (q (q (q (w 0x1132205cb1d0e41 0x12bc4ed856312ae 0xc8419588bd0a16 0x16242c3830d1832) (w 0x2c62226c0050a4e 0xc3449e858913b6 0x26e44da84070a16 0x2fc40274563800a)) (q (w 0x49c13781a108b2 0x2fd4185850b127a 0x994131844d0ac6 0x60c0d3836d034a) (w 0xabc10081ff03ee 0xa520d0c5890ae2 0x13fc32a812107b6 0x98c22685630342))) (q (q (w 0x69c1b681a504ca 0x8040ff81f70306 0xac418188bc8343 0xc0e49e84b70a16) (w 0x6844ed85690b36 0x6940d381830402 0x162c2c4826306da 0x1c8447a877c8343)) (q (w 0x18dc5ae430b8f12 0x1d521edc1c50f66 0xc2c1ed8a91185e 0x296c090865509fe) (w 0x2fd40d083c308b2 0x98c22685630d46 0x69c1b681a504ca 0x7dc10081ff0306)))) (q (q (q (w 0x19fc62d876887b7 0xdb45fa83db0cae 0x2f7c3ac43db834e 0x53c45987c90bae) (w 0x1da447a87668ad3 0x53c18585690e2e 0xf0c1ed827308b2 0x98c22685630342)) (q (w 0x69c1b681a504ca 0x8040ff81f70306 0x27645fd87548343 0xf6e53f876e8617) (w 0x1d9c3b484150615 0x53c1ed8c5d0eea 0x684138827d1502 0x99422681f70ac6))) (q (q (w 0x69c1b681a504c6 0x68610081ff0306 0x98c22680ff0e45 0xabc0d3836d034a) (w 0x6843bf85890ae2 0x7fc0fb8183000a 0x53c019430b8402 0x143bf83951222)) (q (w 0x1dfc2c485710616 0x11340d081f7000a 0x69c1b681a504c6 0xecc10081ff0306) (w 0x6840ff8183000a 0xc2e1eb8a088067 0x166c59583030b15 0xcc4ed830b1832)))))) (q (q (q (q (q (w 0xdb40d282630342 0x60c00281ff0402 0x212c5364033834e 0xec423441a19166) (w 0x7fc5408c191656 0xc0e0c180ff000a 0x9f44ed807708b1 0x3fc63181f70606)) (q (w 0x2104196887c80ef 0x1b7401f898f10b2 0x99413883b317ea 0xcc0d3800504c6) (w 0x60c3ea835100ee 0x9cc0fb81ff0462 0x1406985ea8607 0x13c1948342865b))) (q (q (w 0xc3415582fd0592 0xcb4248404f800a 0x13c2c485490a4e 0x99413e85010a0a) (w 0xc0c03b81df04c6 0x8040ff81830066 0xc0c0a7807717e2 0x1bd45a286ee809f)) (q (w 0x53c3e6869f0f5a 0x1b740fb8a3b0932 0xcc28082010606 0xce0d3804f0236) (w 0x27dc5d6404f8472 0x8040938b35009e 0x2b5a03bc03303ee 0xea41c8411b84da)))) (q (q (q (w 0x69e04f8bf68307 0x7de0ae894515a9 0xb2640680871809 0x162a17ec2eb1229) (w 0x1b143b6430387c2 0x140c284876f0eea 0x152410f8127050a 0x8e411b8b01027a)) (q (w 0x15c5c24329802e 0xd460ef82310372 0x2bf41b6c5490d89 0x140c3b68351046a) (w 0xa0c3ba87170336 0xca400b81cf050a 0x2bf2194c76f0e86 0xca400b813d1162))) (q (q (w 0xb8c28384b886a3 0x20dc441821f0b0e 0x74600b823503a2 0x26ec3b38acd0c79) (w 0x39408a876917d6 0x1d0c3ba82930222 0x1d3c2a040e581fe 0x39441d855f0786)) (q (w 0x1804644850308f6 0xd440e882a70a0e 0x39628480170652 0x30420e8c5cb18dd) (w 0x2cac03d807f080e 0x3fc4a086e908c6 0x224449882a702c2 0x1b7401f80170a0a))))) (q (q (q (q (w 0x299200fc231003e 0x2642118c7471756 0x98407b432981fe 0x1b84130cc5906ba) (w 0x45407f81df06a3 0x8d401f86e90a02 0x1b021aec6dd003e 0xfc118878f16e6)) (q (w 0x8c6280823503be 0x1b3c2ca840f14ed 0x1d4c45187a0872b 0x2842a48231072a) (w 0x32240b285010b0e 0xd741538999118a 0x5c00f823503be 0x246436d401f8dba))) (q (q (w 0x4541a842318b96 0x574369435181fe 0x86c0ef8351054e 0x7c11b82390dba) (w 0x98623f8260803f 0x7a07ac0f5054d 0x1b7401f86e90a02 0x1b8200fc0e50dca)) (q (w 0x45c37440e584c2 0x8dc0ef86dd01ca 0x1b92072c23901ea 0xa1c07282618a02) (w 0x7c2d98239027a 0xd460e8860281cb 0x316428986a50dd9 0xcbc17583510c9e)))) (q (q (q (w 0x1fc02988bb080e 0x2cac48d86e100f6 0x27c07f812108ca 0x166c37285010dd2) (w 0x2aac2c582870b3a 0x5040b086dd01ea 0x16cc094813d027e 0x2072029c0e5003e)) (q (w 0xf941588b2b01aa 0x140423d8ca309e2 0xa9c04f82e3095e 0x2840b282871076) (w 0x2a1435f891881ab 0xa1c06a87430e2e 0x2840b282a701fe 0x8d456a81df00fa))) (q (q (w 0x14e09180e500a6 0x8d456a807d01a9 0x1c2206ac1230472 0x1c843a6809f0ce6) (w 0x77c4328baa81cb 0x1e8c23980e5046e 0x162c62282870a92 0x1b7407a8aab194a)) (q (w 0x4f40a081610fd6 0x1d34280879b01aa 0x14e11280530ede 0x4f407a81150525) (w 0x1d3206ac1210246 0x45437a85a70652 0x2fd406a823503be 0x1dba06ac053003e))))))) (q (q (q (q (q (q (w 0x36456740e58a6e 0x231440883d701ca 0x7c0298bf501aa 0x14e00f8bd30246) (w 0x3564cc8b2d0c01 0xa4e2828c9502c5 0x8d2029c0531421 0x7ec4fd8c351552)) (q (w 0x169c02986f485c7 0x1bd200fc01f0dde 0x169437940539682 0x7a197c6f50653) (w 0xa4400b401f89f6 0xd462d786e88523 0x7c372435d8de6 0xa9c4b2895e803f))) (q (q (w 0x9cc00f43958ffe 0x8d41b68aaa8763 0xa44282826f00ee 0x1e3c28087870f12) (w 0x1da45fa86dd007e 0xec45fa86dd007e 0x46c11a436d803e 0xdb413780770237)) (q (w 0xa4600f83b10522 0x9bc01780330235 0x5c1398abe805f 0x5a017c01f005e) (w 0x13c11a411b97a6 0x9b41398948809f 0x46c02786e50a0a 0x1404438436d803e)))) (q (q (q (w 0x2cac372891b00f6 0x2c9413782371062 0x1ed4027836d0402 0x7c148802f0236) (w 0x1da4164863c805f 0x24ec4ba8b2b142e 0x3fc27d8aa111f6 0x1dc11b8b2718c6)) (q (w 0x13c41883c3010e 0x1ac00f802f04de 0xbe017801f04de 0x1bd40178329002d) (w 0x5a00fc01f04e6 0x7446c402f865e 0x1ae0cd8a02803b 0x1fc0358b6511f5))) (q (q (w 0x1ae64980091406 0x16c43b38b25142d 0x1dd408180f70bb2 0x2bc0a787550e2e) (w 0x9ec100827917a2 0x24c203dc01f024a 0x48403d85090a0a 0x2c140a5407b8402)) (q (w 0x48c111860111aa 0xa46035800a8337 0x34c5be826108f5 0x986100806b0522) (w 0x3bc21f830d0159 0xcb40af88d311de 0x24c37d8b7d13aa 0x61c23d850b0a86))))) (q (q (q (q (w 0x2384005804d0316 0x1ec035801f04c2 0x8040cd88eb1926 0x1346108126809b) (w 0x2c9403d82010336 0x1d842a98756809b 0x2a203dc75d0eb6 0x12dc49840a993ca)) (q (w 0x24341d389d281df 0xf2c22d418b93d6 0x9860a186dc8337 0xa4623483ad0d91) (w 0x53a164c55f0a81 0xabc4ae40318062 0xca62d48a8a861b 0x2d52196c43d13d5))) (q (q (w 0x16a4052436d8b6a 0x3062d780c0814b 0x26b21d6c5a90d99 0x107c404432b8656) (w 0xece0048a348763 0x6221edc5a70c65 0xf8450741898012 0x3be25680ee87cb)) (q (w 0x15aa072c0e51915 0x16d4389443d8b4e 0x11360a7879c887f 0x145a232c5b315a1) (w 0x16dc43644918b6e 0xa5c0a782a0895b 0x8e416c849689e3 0xb6625781410a0a)))) (q (q (q (w 0x1a9a060c5750181 0x169453544978b5a 0x145e2d587d08a27 0x2a229bc5b318ad) (w 0x1ae41de40a98122 0x15a6257847a8ac7 0x2322b5c0d31319 0x1a440d9408d81c6)) (q (w 0x45423440e38986 0x168429184668ae3 0x243437c818b0746 0xcc42ba832d086a) (w 0xbac54f418b803e 0x1bcc1a880168a47 0x5c21a8aae86a3 0xba2d2c6f306a2))) (q (q (w 0x80c4f545ab84e6 0x1bca2d8cab3121a 0xbc08d84f70316 0xaec382418b86a2) (w 0x197c37985330776 0xf0c03280fb0bb6 0x2a4c27e8ab70dba 0x11ec2d883730316)) (q (w 0x16ac08d84f909ee 0xcc407f8117022a 0x16941a8802f003e 0xe8c27b890c8237) (w 0x62e02489c106ca 0x168407a856f0469 0x49c1938821158e 0x23940c5836b12b6)))))) (q (q (q (q (q (w 0x12414284690502 0xd44017801f0662 0x1b6a017c11b0b4a 0x253c2f340f5822a) (w 0x3d208dc6d90db6 0x1b9a07ac0ff14a6 0x45408b802f0236 0xbc373411b86a2)) (q (w 0x3b420e8358864f 0x1bb42ec8845122e 0x14cc4128375056a 0x16b407f801f07a2) (w 0x115436c85db0cbe 0xd4408b832701ea 0x3b61a881150db6 0x1bcc07684f717a5))) (q (q (w 0x3b43f380f481db 0xbe01786e706a2 0x46c076c4fd17a5 0x7c01780650dba) (w 0x1ffc401832e805f 0xa14197402f805e 0x5e00b8bd3005e 0x2b52017c2850cc1)) (q (w 0x20ec093816104e6 0x20941e18a2b0b16 0x5a07ac01701fe 0x3d208dc12303ee) (w 0x1ba207ac01f0576 0x46c09341f78b66 0x3d463182a70502 0xbc3308481002e)))) (q (q (q (w 0x3d609e86dc805f 0x1bac15acaf1002d 0xc9e140812704e6 0x198208dc2b50235) (w 0x1bd4142802f064e 0x6e4285402f8b4e 0x1457d898b0322 0x1f42af8c1915e6)) (q (w 0xcc411a823915aa 0xa0409382b5003e 0x3d2193c017050a 0x7c1988327149e) (w 0x86c59843518236 0x293c09386dd1766 0x5c00f833106a2 0x16cc37a82850dd2))) (q (q (w 0x9cc37a43518b4e 0xbe2d3802f06a2 0x28452281a70471 0x87409e847b1076) (w 0xa142818127056a 0xbc37741a7802e 0x48c2838bb2805f 0x3540934351802e)) (q (w 0x35600b82a7033a 0xb6400f83c30b31 0x8d40b285870a76 0x2314153815d03b2) (w 0x356017801701aa 0x3fc08a8c650db5 0x576370802f01aa 0x293c07f802f10b9))))) (q (q (q (q (w 0x13c0a281d98dba 0xcc406a801702ba 0x1ac59540d5803e 0x25240b0858b046e) (w 0x9b45288b2700ee 0x57402780d504de 0x4f40ec4077802e 0xc9c1408285024e)) (q (w 0xcc403b8273054e 0x2ecc45240d5803e 0x35413980170236 0xad409340d580ee) (w 0x3541408273050a 0x3563b8807780ee 0xa9c1408273034e 0xd44093413d80ee))) (q (q (w 0x10ac09e811b050a 0x46e1398077005e 0x161a09ec50301a9 0x87410f888306e2) (w 0x354283811b030a 0x57600b804f046a 0x2bec09e88370d41 0x141c0ae82e3009e)) (q (w 0x1f4005801701aa 0xbba03ec2350472 0x141c23d807d0286 0x23a437a413d81aa) (w 0x4f4111894882bb 0x5c2838aab0236 0x35428180d500fa 0x31e450d85d080fb)))) (q (q (q (w 0x1dc374413d8fae 0x267446187d682c3 0xcc45f586ed002e 0x1bbc0178161003e) (w 0x1b74281811b0dea 0x46e0178161007e 0x58600281b71121 0x58430088370855)) (q (w 0xbc08d80ff054e 0x352017c07d00ee 0x1bd2017c02f0a0e 0x1de00b802f010e) (w 0x1dc37485a9007d 0xba01fc02f15de 0xe5400b407789fa 0x1dc609407d805e))) (q (q (w 0x1f401880ff003e 0x5e00b802f007e 0x1d0200fc2bb0341 0x53c3f7875d1146) (w 0x117c374402f802e 0x1bb201fc62b0cf6 0xfe01f86e11756 0x187c52b402f805e)) (q (w 0x1bb203bc7850f16 0x1a2c37886eb15da 0x58c02781290b46 0x4840928017029e) (w 0xdcc0a7872880fb 0x28fc1e185830a82 0x1f4502828f0962 0x126427c8121002e)))))))) (q (q (q (q (q (q (q (w 0x1f62928aa109ee 0x1924061834705f1 0x4d43428a7d067e 0x122424684790356) (w 0x1e1c3c8876d0576 0x24ac451825b0076 0x312c085885c8187 0x1a2c06187410e8e)) (q (w 0x179c2d186530b9a 0x14ac00b814f0fca 0x281436e849900fa 0x24c40ef84f709f6) (w 0x9a2061c4f90242 0x2b3456985d1084e 0x1624055854913a2 0x248449181770786))) (q (q (w 0x1b7403b8a4f0dd6 0x52c0028495023a 0x99413c812902be 0x58c027803303fe) (w 0x13dc27d807d0186 0x49400b814f0932 0x13e4090893103be 0xf0c0a7802e8067)) (q (w 0x14a40ef8017068a 0x68c0ce84f70b16 0x28ec50289310dba 0x48427c81250066) (w 0xcc2c5852917de 0x25da017c1a3033a 0x239c258818d1542 0x157c41d80a11286)))) (q (q (q (w 0x494017827b02c6 0x13f40d184f90242 0xce0e8865a805f 0x196a03ec2f10dcd) (w 0x2fc3a140c38b96 0x2fc58840d58ece 0x35c4848b508237 0x2d4464f80f88297)) (q (w 0x1c004806882bf 0x58e565878282c3 0x8b40c6c21103e9 0x442dc41a1845e) (w 0x6de3de8756834f 0x1cec3af82450f49 0x7d60e38ba483b3 0x1dcc3c685370f49))) (q (q (w 0x68e0d1894283ff 0x243a111c23d1425 0x1a5419d4269848a 0xad620a8774851f) (w 0x57a16cc0650edd 0xad43b3415f8b96 0x146c1a78c86856b 0x29c420642e38a3e)) (q (w 0x9fc24a42ef8812 0xc9e183843a85f3 0xd46117861b0781 0x1d521accc6b0edd) (w 0x1d321b2c75f069e 0x2340554371869e 0x23605480910052 0x1eea1cac3150be9))))) (q (q (q (q (w 0xd2c5b543bb9156 0x5f21a5c45b08be 0x5f612e825b0076 0x2b9206fc2d501bd) (w 0xc7421642d5819e 0xa14563880287a3 0x1ce4446879e883b 0x25c455c44278eba)) (q (w 0x10b6178833a8857 0x10ee15d8473126d 0x1de43c082bb126d 0x14960a78c268963) (w 0x2d3a29dc34508dd 0x5c36f4583971e 0x11d623a844e8b33 0x28e25880a30ef5))) (q (q (w 0x1492258c2bd1729 0x71428e452580ca 0x16963fc87548a3b 0x108a2d5c1070db1) (w 0x108e22e86bb0792 0x16b637485a9189d 0x313c2d38b150ddd 0x2cc33489728b4f)) (q (w 0x16b42d381170db2 0x1b7427e86ee8b4f 0xec405a81750cce 0xec620f85a70dc2) (w 0x53c20f80b50855 0x2e7c2df43b18762 0x129e11e8241094e 0x169e0ad81550915)))) (q (q (q (w 0x1a3431882270c5d 0x16b60ba87cd1146 0x16c63a584730e91 0x1f822dacaa50e71) (w 0xd8c3d645b782ea 0x1bcc4e286f48b77 0x175e4cb86d88ba3 0x17663718107820e)) (q (w 0x112c20782cd0ba1 0x18c414e45d190fe 0x53c2e845db8f9a 0x310c54085d90dde) (w 0x5c37145d18dc6 0x13c10682348bd7 0x17e600b810e8beb 0x18060678aeb0f75))) (q (q (w 0x15230dc0171789 0x310c21b84070306 0xbec30d80ff1502 0x17ac0a7860105de) (w 0x23b4198804d002e 0x60e19885eb0a12 0x84011c0230471 0x140c146018686)) (q (w 0x2f3437a4183800e 0x2a0230dc6e70de6 0x28cc234462b802e 0x18ce2248445888a) (w 0x1806300801b0045 0x1b9c37585530dd9 0x5c0a7892102ee 0x13437881830a0a)))))) (q (q (q (q (q (w 0x77c4b341838662 0x1e020c1c5010306 0x28414645539442 0x19264e7878e851b) (w 0x273c64b89330f05 0x193c10987448c9f 0x3a405542138c92 0xac422982e70152)) (q (w 0xfa054c9e50122 0x2134315858b0786 0x5c0a783451652 0x84a01fc5010dba) (w 0x17ac00b814f1156 0xf0c17d81830dba 0xaac426858b0c56 0xa4c01f86010a02))) (q (q (w 0x51c27d8aab043e 0x4fc048823703be 0x3a6284818316da 0x162c04680a9080d) (w 0x3a44f282b10622 0x25242b0803f0c02 0x77c564821f0526 0x140427d82371556)) (q (w 0x2445b68147027e 0x14240c18005000e 0x1e245df878e807f 0x2a60c186e0811b) (w 0x9242df89c701ed 0x1eec38481c1037a 0x2a42f3863917f6 0x172c01f85eb001a)))) (q (q (q (w 0x53c28486dd0cb6 0x2fec36e40a9802e 0x24411b40e98a12 0x44c1908450828f) (w 0x364011846d08ce 0x2b2465382c91432 0x2dec1f081471562 0x8e28280070122)) (q (w 0x3da019c0170065 0x18cc086414798be 0x8c00b803301fe 0xce28488aa8047) (w 0x8c23386770c01 0x15b40c242138306 0xac432385890ac2 0x6161ad835f1176))) (q (q (w 0x84c21b8aeb0541 0x17ac2f38639030a 0x5c0a785050046 0x13ec2f580330306) (w 0x7ec01781268047 0x4fc106802f92ce 0xce4b38183000e 0xa3209fc0070be9)) (q (w 0x2c3401781210966 0x60c00b8033027e 0xce44086e8805f 0xbe01780230151) (w 0x8c017803f0bf1 0xb0c01482e88047 0x2df403f8c928053 0x19b2017c20111f6))))) (q (q (q (q (w 0xfe0a785af0b52 0x164a054c0171885 0x124a090c29d0a22 0xef209fc24b049e) (w 0x2e2423441858786 0x2e745b841fb88d6 0x8360ba87ed0fc2 0x17a45ce882708ed)) (q (w 0x6fc0e185bf023e 0x8360ba8b5f041a 0x84e37383b10db5 0x241c342854f08e9) (w 0x87e17982f10b82 0x1da2124c9810679 0x1562146c7870856 0x284c29682938d66))) (q (q (w 0x135453984c114c6 0x179c2e68a490d26 0x284c14942a18d8a 0x14b44a8851a8527) (w 0x29cc2608a630542 0x173452486930b92 0xc6436283a10bce 0x2612150c4d50a2e)) (q (w 0x90418c82a105ae 0x172431788e90a36 0xe842f386391492 0xa8626a85170d8a) (w 0x144428a8b770cf1 0xb5e1f08b388587 0x9fe141827f1891 0xb9e56e88c11171)))) (q (q (q (w 0x15742198b991181 0xc662208b1e85d3 0x37a190c0b9131d 0x91c11640df8baa) (w 0xec61a78a1a86b7 0x2412215c11703f5 0x85c444437f86fe 0x302228ca130d8a)) (q (w 0x22220a1c143028a 0x2fca23ac297029e 0x45c12644938896 0x12ce1758912849b) (w 0x21ac22083730812 0xbac47c84088a2f 0xdec29c452d922a 0x1a642dc861303d2))) (q (q (w 0x1444274869b0d2e 0xe4008819902b2 0x2bb40d9868d05a6 0x168c34585e70c0a) (w 0x2edc18b892102ee 0x374316403988e6 0x5de2a586c482b3 0x11a20f4c7fb1539)) (q (w 0xa6428f42d38896 0x11cc5cb437b8afa 0x104420988388a9f 0x104e49f86f08823) (w 0x7b40f081eb0419 0x168c45186050d26 0x7dc377420d8bce 0x1cec2d9873483ef))))))) (q (q (q (q (q (q (w 0xfe2d9803e8ab3 0x10d427d818b06d1 0x53c1398b088317 0x15b64b4814e8abb) (w 0x18522d4c26d029d 0xa9c2ae85a912d2 0x15763768b49029e 0x18542d4c273029d)) (q (w 0x16be37681750dc2 0x175658485a900a5 0x17542f4c031065d 0x16bc2ae8b090b52) (w 0x16be2cc814e8abb 0x1e1a2eac08700a5 0x1edc61b403f807e 0x21c1ae45f58fc2))) (q (q (w 0xcbc01886148bf3 0x5a400c82c68c03 0x1b84058883e8033 0x53c00b86df0db6) (w 0x2842b482c882d3 0x86c1048bd3058f 0x5c139889f010a 0x18541428127029e)) (q (w 0x3ea2b4c21b029e 0x1804153461388fe 0x86c0a78969029e 0x10d420346018ad2) (w 0x1d0c328842c8c5b 0x52c2ee874b0e8a 0xedc1ec847f0c26 0x157446b881b0aca)))) (q (q (q (w 0xd9e1b38363068a 0xf9a053c221014d 0x11ac2948117096a 0x16742cd856508ce) (w 0xd9c27c847b0a82 0x49c3168079010e 0x21414380810ada 0x5c1398209113e)) (q (w 0x53c30082850ad2 0x13ec52740798436 0x14a03cc56900f2 0x20603c814f0bf2) (w 0x2142af8be90591 0x9cc142889f0412 0x53c00b884f17ea 0x1e404082098436))) (q (q (w 0x206153814e80f3 0x2d32110c0530bd2 0xd9e0a7801709f2 0x1ccc17884fb0e61) (w 0x1ce42da82e9098a 0xba6016814f002e 0x17d424c8b0b024d 0xba437686eb005a)) (q (w 0xd9c0d685fd1136 0x17a40ea81d709f2 0x53c11080530376 0x1bc2016c32f0aba) (w 0x17e401641ad8a8e 0x2e3c07b41d5829e 0xba6508814e8443 0x180a147c28f0985))))) (q (q (q (q (w 0x2844016415f82be 0x12d42944367829e 0x110c27a881b11ae 0xb41b381d703aa) (w 0x13e43a44367829e 0xbc40718133076f 0x1d2c39687451896 0xcc42ae814f002e)) (q (w 0x3fc0a540e391d6 0x1f4147444388d6 0x19422183450dda 0x754475855d01c6) (w 0x134c0a7828704e6 0x1f601683670b42 0x1d22071c1330b5d 0x6cc071879110c6))) (q (q (w 0x15744e080ff02be 0x9cc143806509f2 0x7540168367029e 0xa6c3a540e391d6) (w 0x6cc43483ab0296 0x239c1b480ff02be 0x166c27c806501c6 0x23ac2ae801700fa)) (q (w 0xb4143827303aa 0xe34301407d829e 0x216a071c0ff0366 0x4cc1db8b8709f2) (w 0x62c03280e30b5e 0x53c139828700fa 0xb40ea88eb0aba 0x1f655686f0805b)))) (q (q (q (w 0x38e3a685b30e8d 0x52e39085b30e35 0x18520eac02d17a5 0x233c12d428f805a) (w 0x11c429881ac8537 0xc4c050436786e6 0x92437240a19086 0x1bac28284af1866)) (q (w 0x18a409481330ca2 0x1bc40f6825b0c4a 0x156407181270142 0x1e42ae8017007e) (w 0xa041428273005a 0x2e9a01fc14f051e 0x6bc09481bb0032 0x7b44f140198366))) (q (q (w 0x53c00b825f04b6 0x202c37080e38de2 0x2841ee80190bfa 0x9cc03c855d127a) (w 0x14140a7828f050e 0xa041428127007e 0x6ca00cc14f051e 0x53c00b81b3969a)) (q (w 0x143c61b42498aba 0x1cb42d887490982 0x1a24071874d0e96 0x17f42ff880b1136) (w 0x11ec42186f10492 0x1e42ae80170032 0xa3c1438273005a 0x19dc5124019829e)))))) (q (q (q (q (q (w 0x9240af84351716 0x59418582a701fe 0x11ec2858843024e 0x9cc0168079034a) (w 0xa3c1408285050e 0x260c00c803f029e 0xa3c14082850032 0x660168bd3029e)) (q (w 0xfe52781db0c29 0x53c00c802d054a 0x7b40b440e383aa 0x1bc45a686df0dc2) (w 0x141430a80a104e6 0x38c1538115149e 0xb403c814f002e 0xb40fb81d50032))) (q (q (w 0x210c2af8be88033 0x28b4230883a805b 0x24fc2af84c70b42 0x1b9a03cc14f002e) (w 0xa1c01f847f123a 0x6403c86f10786 0x233460b8615029e 0x53c471814f034a)) (q (w 0x256c3d88a24807f 0x10d402481db08d2 0x6401f861500f2 0x6201fc01909ee) (w 0x16742c4407989fe 0x7c37240a188c6 0x11f426882eb0dd6 0x7e07f80190a56)))) (q (q (q (w 0x7b400f816b014d 0x1b8430a89430de2 0x166c579401f949e 0x16a408a801f09da) (w 0x185405080190a02 0xfc0a7803100f2 0x233a00fcbd30b5e 0x13dc00f403f837e)) (q (w 0x2f9c1b4401f8032 0x45c2758add1036 0x645e9814f003e 0x75c59e4019865e) (w 0xf8456d8b7a80f3 0x7c08b801915be 0x17540fb8019829e 0x641ae814f0032))) (q (q (w 0x1c041d585828033 0x5c39987190e8a 0x64133401f829e 0x6441a86dc814f) (w 0x38e0a78281050a 0xa1c06b8627003d 0x88200fc14f04e6 0x2e0c1a8415f81fe)) (q (w 0x23dc15d816106e6 0x2bc42d8a8513a2 0x274c180819102be 0x9cc1438285137a) (w 0x2842848507014e 0x6436e80e3054e 0x1bc40f6814f0616 0x157c378801f0abe))))) (q (q (q (q (w 0x53c17482d70a92 0xcac06b815e803f 0x29c46482870de2 0x7c05085a1010e) (w 0x7e0a780e3054e 0xb1c0168085113d 0xa1400b82e9003e 0x29c0a782730502)) (q (w 0x7e00c86dd01da 0x57c040408586ba 0xa1401686f101c6 0x21400f80870412) (w 0x2c40a780a70502 0x7c04280870296 0x5c36f814f050e 0x53c13986e1029e))) (q (q (w 0x1852016c32f003f 0x65c0a74081803e 0x14a00cc0190dba 0x7c04080190062) (w 0xd843784019805a 0x1d740bb875e803f 0x13842bb402d8eca 0x6414e824b049e)) (q (w 0x12c2018c6451426 0x642ef40018002 0x20600c8bc880a7 0x1df2042c01914fd) (w 0x643cd87a705ee 0x28600c8c00810f 0x1e6a053c01910b9 0x137c49440e3961e)))) (q (q (q (w 0xfe2076c0190836 0xdfa0a5c0bd05e6 0x264c19d414f8172 0x7b411e817c82bf) (w 0x6ac2cf416182ae 0x5a600c892d03da 0x1bc20c8c5430de1 0x151437841ab8a82)) (q (w 0x75e3f986f083ab 0xa720fbc0190545 0x14ac10542098032 0x88600c845e8417) (w 0x1bc2124c01908b5 0x642bf42818abe 0xa3e00c8580850b 0x15f214ec0190af5))) (q (q (w 0xe1c37842a38032 0xb1e2958390854b 0x1bc216bc52b0725 0x14f437842e98716) (w 0xc2e00c85188603 0x146a189c0190b2d 0x642c9432b8032 0xd4600c845c865f)) (q (w 0x1bc21aec0190b29 0x158437842018402 0x81610286f086c3 0x147a14fc019053d) (w 0x14ac45043698032 0xe1e00c890086ff 0x1bc21c5c8fb0de1 0x15cc378438d91e6))))))))) (q (q (q (q (q (q (q (q (w 0xe4e00c863a8723 0x225a1dbc9430de1 0x6436a44438a56 0xc3618686f088b7) (w 0x1f3222ec0190d39 0x643e7445f8032 0x11f600c85e688c7 0x2482257c0190da1)) (q (w 0x643f244b18032 0x131e00c85a2896b 0x1bc2268c0190ab5 0x25b437844df91e2) (w 0x13ae00c898e89c3 0x26f2276c52b13a5 0x25dc37844f58a56 0x143e29589be8a17))) (q (q (w 0x1bc228cc52b1351 0x1ac4378451b948a 0x14a629586bc8a3f 0x1bc2298c0190fad) (w 0x14ac24e41fd83fa 0x149e2958526893b 0x113a29ec0190fb1 0x210c378444f8032)) (q (w 0x150e46a86f08a83 0x1f4a2a2c8af0de1 0x14ac58d45478032 0x156e59286f08ab3) (w 0x1bc22aec52b1009 0x645ab455f94be 0x159654b86f08ac3 0xb922b4c0191685)))) (q (q (q (w 0x6425e42e58a56 0x15b600c88a2897b 0x1bc22b9c83b0de1 0x14ac5d6457b96fa) (w 0x15fe00c8bb88afb 0x303a2c0c0190d19 0x6441445838032 0x165600c85e48b27)) (q (w 0xb2a2cbc0191851 0x14ac10e42cb8a56 0xd4e00c8352843b 0xcb2101c2030de1) (w 0x14ac4e5432d8a56 0x20e04186f08b37 0x1bc22cec019104d 0x64481459f9526))) (q (q (w 0x16a62958a288b47 0x28da2d7c019116d 0x238437845b38032 0x177629589d08bab) (w 0x25f22efc52b0df1 0x6449c45e58032 0x17a65ff86f08bcf 0x1bc2103c2070de1)) (q (w 0x212437842c98592 0x17e600c8c3c8beb 0x2eda17bc01905ed 0x6446345fd8032) (w 0x66e00c819a8bff 0x309a300c0190c79 0x13437846038032 0x1ee295807a809b))))) (q (q (q (q (w 0x3182309c0191329 0x6409e46158a56 0x18962958884827b 0x1da148c52b0521) (w 0xf9203bc0190a56 0x1ac37843e58a56 0x189e00c880080d7 0x298200ec01d0de1)) (q (w 0x14ac17746298032 0x68e0d186f085df 0x279a1ddc0190775 0x642c8462f8032) (w 0xd2e00c834a8b23 0xb8a211c0190845 0x6421342e38032 0x18ce00c8c1c884f))) (q (q (w 0x1972146c0190519 0x64150463b8032 0x48600c81208543 0x176a28ec0190a39) (w 0x6410f45db8032 0x14ae29589c8843f 0x16b231eca270de1 0x6414945ad8032)) (q (w 0xbe01786f08527 0x1142190c0190641 0x643f844518032 0xe600c80388c8f) (w 0xdea0f4c01903d1 0x642bb437b8032 0x192600c894a8aef 0x2ff2106c0190419)))) (q (q (q (w 0x303437140198032 0x23604687588c9f 0x1d5432ac4731625 0xa8a32bc75b0eae) (w 0x90c23a465d8a96 0x107c25e825e8cc3 0x11cc5ba40b5816a 0x1dac3b6825f898e)) (q (w 0x1ddc1e58780883f 0x1d2c29e8748897b 0x19a624d8aec8ccf 0x1cb2091c1231765) (w 0x19b63a58749186e 0x3f2339c1ed0725 0xe8c27a467780c2 0x197c25746798806))) (q (q (w 0x77c0ea467f9442 0x4542228b6283ab 0x7ce0e381f2888b 0x1a360f6856d0dd9) (w 0x189a348c5470dd1 0x2bdc371462786fa 0x1a660dd8bda8d2b 0x180a17cc2f91501)) (q (w 0x112c30c416982d2 0xb84429469d88fe 0x1254230869d01fe 0x111c621881b049a) (w 0x26aa223c69d092a 0x1a1412d856d02da 0x2dc09981310b82 0x5a41c9822f0176)))))) (q (q (q (q (q (w 0x11f42e6861d03da 0xcaa0b4c4af0d56 0xdb40e286350b92 0x7562a481d488c3) (w 0xa7a31ac9610f19 0xb43b1469d848a 0x1a8e26a825e8d43 0x2aea0bfc19502fd)) (q (w 0xf2c24846a5886e 0x166c16b4491848a 0x1b8a16bc331009a 0xc0407746a78b56) (w 0xef2077c5890b16 0x8c257865f178e 0x2ec403f83730126 0x7460e884b48127))) (q (q (w 0x2a04358c43703f5 0x1ace07f80170152 0x10e021804b01e1 0x2a5407f84690c55) (w 0x742025c6b3148e 0x1fc48d804b05ae 0xd4c046462b8126 0x142436e80170a0a)) (q (w 0xf8c28480ee811b 0x102421b8441011a 0x13ec00c80cd064e 0x1fc16b891b0096) (w 0x236049862b060e 0x3be27580af0811 0x12c04682c7074a 0x24c31583071236)))) (q (q (q (w 0xdcc22e404b80fe 0x2bc07f84ea811b 0x20545c48a0108d2 0x2f02049c34106be) (w 0x24c1a183fb05f6 0x26400d802100da 0x82a049c04b00fe 0x1894438818f024a)) (q (w 0x1bd43e586ee824b 0x574377418f8f5a 0x63e0c786dc82bb 0x19a105c53f0f55) (w 0x158a16bc035016e 0x1521afc4b50cc6 0x15121f1c2af074a 0x266444f8287118a))) (q (q (w 0x22c04e82c704e2 0xf0c056408b80fe 0x22c25a8663077a 0xdcc540849505f2) (w 0x1424049801500da 0x264280847b09f6 0x3fc025850500fe 0x22e1fe80ee802b)) (q (w 0x2760888441031d 0x114c056c2730031 0x1024155809d023a 0xd04430808b1402) (w 0x22e28484fb068a 0x135421486c30625 0x1b6c37686f508be 0x47405686e90dde))))) (q (q (q (q (w 0x13542b986f4813b 0x1bbc19586ed0de6 0x117c300869f0796 0xa9415880290932) (w 0xa636e86e90f5a 0x1624056cbe50c01 0x444374802906fe 0xd0c20082fb013a)) (q (w 0x1404036809f0116 0x1fc04c801b0042 0x12c28484fb0126 0x1a54620408b802a) (w 0x173436f812507c6 0x3bc23e85890802 0xdfc1d183a9074a 0x27636e87ad058e))) (q (q (w 0xd0401483c30c01 0x13ec28486e90802 0x63c2fa835e8053 0xd0c1a282dd05be) (w 0x14041b982b10052 0xa615284fb0a12 0xbec1a1832501dd 0x1404002809d0052)) (q (w 0x2662014c4fb0a12 0xf0c1e586f3118a 0xa425a8663077a 0x142427d83730dd2) (w 0x1b404980150116 0x1fc04c801b0042 0x57421340158096 0x11a42dd863101fe)))) (q (q (q (w 0xd14430845f0856 0x1b7418888c90686 0xabc28485010b12 0x6c010800500da) (w 0x2a54523804b0132 0x1fc00a838f074e 0x6542fb401589f6 0xeec371401b897e)) (q (w 0x1bb410686f48043 0xeea014c6ef0dc2 0x159c348407f89f6 0x293c301408b88ba) (w 0x2760dc86dc8127 0x15da04fc0930db9 0xe12088c2a70376 0x11741cb807312fe))) (q (q (w 0xd403082bb0bf2 0x2da2039c0a709d6 0x261c23a8bdb0742 0x57c19e411d8d8a) (w 0x576593804e824b 0xac20afc439133d 0x2f407c418f8cca 0x156c40342b180b6)) (q (w 0xc4621b846e85bb 0x63219ec5830eed 0x3ec117822d006a 0x6362f0861d01ee) (w 0x1a6a1a0c51b0bd1 0x7060cc81c50382 0x16e21afcc0d0c75 0x8b202ec06300ba))))))) (q (q (q (q (q (q (w 0xd7c39d8c1503b2 0x18e14b84af0b8e 0x128424482d10539 0xa3e24d828e86bf) (w 0x1dca0c7c361031d 0x2c4275437f8c8e 0x104416881e8870b 0xbdc3cc439788ae)) (q (w 0x2264329865a8743 0xa7c0ab8a14874b 0xe9e31c85cd09e2 0xf8e22d83350a61) (w 0x8bc5ad81370b81 0x2a1c20543fb8456 0x1aa45e1858087fb 0x10aa200c4c7103e))) (q (q (w 0x11cc3cd440b886e 0xaec4d78546884f 0x17c44fc813b068e 0x1841f185c10b86) (w 0x21427580a70176 0x270a214c4b50ca6 0x194c09243eb87d6 0x4cc1ad4125896a)) (q (w 0x29d45b081fa86b7 0xb6430144398226 0xd8406c836a88af 0x2dec23688db1652) (w 0x2c4a1b0c11707c2 0x11f2237c2f1134a 0x1cec36e8c151462 0xb7616e85d48943)))) (q (q (q (w 0xe4a25fc33301f1 0x227a0eac46303aa 0x2fec290451b802e 0x202c280823703be) (w 0xcc402686ef0962 0x5c0668c430096 0x12e27d85090dba 0x148662184370fdd)) (q (w 0x5c290850900fd 0x1fe18384090bd6 0xb6c5cd83030231 0x36421a83ff0722) (w 0x240668ab3002e 0xab41558331009a 0x114280850508f6 0x1d1a022c07f0096))) (q (q (w 0xb241a987870c5e 0x6b40ef804508a6 0x1414284847b0dba 0xaac156850109f6) (w 0x240668ab3015e 0xcc4026807f0096 0x1d4c1ed874a808b 0x1e9a08cc7410e9a)) (q (w 0x1b0c1ae876506da 0x46412e86230c62 0x6ac0d6854903be 0x142423d84fb0dba) (w 0x103c62180af0a02 0x11441580091566 0x13400b804b060e 0x141403f80cd0662))))) (q (q (q (q (w 0x12e2ec8c42808b 0x2fec37741199502 0x14143ad42db8dc6 0x1d943ae81750d46) (w 0xc0e00b8bfb0e82 0x1b7418183bb0ebd 0x2a427d80450a12 0x1fa181c501002e)) (q (w 0x1142cd8303019a 0xdb62cd80448607 0x141400480050a51 0x100c00a836d008a) (w 0x111c2754045860e 0x1fc05780cd008a 0xa7a022c5090606 0x1fe23e8639181a))) (q (q (w 0xc0e18384310811 0xd0c159808d0819 0x366183830301b2 0x36454085090041) (w 0xdcc045402189f6 0xc1c2068409081e 0x110413880288117 0x1b7404586df092a)) (q (w 0x102401085010a12 0x86183804509f6 0x20541a182b308b9 0x103420483730042) (w 0x2ccc3cf4021860e 0x11404c80aa8117 0x3fc30c8009000a 0xae01589fe808b)))) (q (q (q (w 0xbbc138851b0a89 0x14044f2847b119a 0xc9c155802b008a 0x186424a828709f6) (w 0x142418380091502 0xea4525400981fe 0x10140788571088a 0xc1c35884370d4e)) (q (w 0x2407f80210082 0x2054219824c8057 0x11623f80418856 0x1414004802b1886) (w 0xae02b80a68013 0x62004c0090042 0x8600480d3019a 0x125204cc1ef045d))) (q (q (w 0x310c0228009019a 0x13aa004c009019a 0x240104045815e 0xf241e2866e8013) (w 0x19442a386bb135e 0x8622f8675098e 0x6e178801b1625 0x914142852f0455)) (q (w 0xaec4f08bdc8157 0xbd40bc40d987ea 0x2240f2821881e3 0xaa42f1824b0aae) (w 0x22609c85ef0b7a 0xe7455e835d09d1 0x155c1518463090a 0x4b434b88390496)))))) (q (q (q (q (q (w 0x15b431980710b72 0x131c349845f0d86 0x96c01d825c8273 0x1dcc12386fe8077) (w 0x79607f827e82f3 0x1d9210cc10b0e81 0xe412f42478216 0x93615d85688073)) (q (w 0x2f6a13fca670e75 0xe1c2a38a2f01be 0x293c05340df949a 0xcec18a8546850b) (w 0xaa625a8653068e 0xace03082bf067d 0xafe3ab80bf0e81 0x4416885b90821))) (q (q (w 0x2e41f783390676 0x5cc46740b98562 0x173412e859502da 0x2ccc37a417388fa) (w 0x5c0b486de84bb 0x1e24082872082d3 0x7960f28494820b 0x1d1a181c86f0f09)) (q (w 0x91c3c742198432 0x48609082a2848f 0x129c0b6822704b5 0x8f42f3805d0b7e) (w 0x17630282990482 0x27e41df82cf0441 0x249a167c42516d6 0x554214430782ae)))) (q (q (q (w 0x3dc59f822f016e 0xc9e0398778862b 0x8bc19cc1df06cd 0x255219fc13317b2) (w 0x2fc4a68aff0cee 0xce619c845c8687 0x1c6a1b3c3e3014d 0x17e43ad436d8882)) (q (w 0xbdc3b943db8eaa 0xf8e3c0879f0f56 0x171c32f80ab0779 0x227429840ab8f82) (w 0x29c01a8011070e 0x12d433183bd09d6 0xefa1ffc45b07df 0x17e4331876907de))) (q (q (w 0xd9c3c243ef896a 0x12aa202c3ef0ed6 0x1f0c3bb44118cfe 0x118e0b08b3e88a7) (w 0x2ae32f80ab0aa5 0xbfa253c3cb0809 0xdbc1a782bb135e 0xf2c37b879705ff)) (q (w 0x198c32985370957 0x17e43c944e9896a 0x198c32984e90956 0x4bc21444ab896a) (w 0x187437586df1876 0x4be275847d016e 0xd3c1e283c90729 0xe563d782bb06de))))) (q (q (q (q (w 0xc263a183090bf1 0x10a63b585370f25 0x278417a89a714f9 0x1ebc1a782ff135e) (w 0x1b7217fc36f0576 0xdf422e44e9810a 0x243a290c2bb0a37 0x117c31889cf02c2)) (q (w 0x2efc0b0c4b11016 0xaec28d86e68a53 0x1252297c6eb0a37 0x3fc56382f91536) (w 0x14fe1d584ea85f3 0x1bb22a9ca8103a1 0xa4c15045578d8a 0x1e1403987688543))) (q (q (w 0x159e327829e8ac7 0x15a61b7819b0ee5 0x15c63cb80730ee5 0xe9a2bbc4050796) (w 0x261c37a43a7837a 0x1dea2cac6ef0dda 0x10e4353459b841a 0x1b7429286e48b77)) (q (w 0x1b9c37080bf0a0e 0x17062dd8c428a4b 0x149629281d10aa6 0xd461a3842506a1) (w 0x27e22a9c3cb06cd 0x18433a831b06a2 0x29c1b3845f09d6 0x71c0e48bae86cf)))) (q (q (q (w 0x2d9a2eccbdb014e 0x92c3318a411836 0x28bc52689cf095a 0x1b822f3c3cb0c8e) (w 0x15a43d245f18ce6 0x7b42e7419b8336 0x15a63a8873d0e4a 0x29a2e7c69d0e7d)) (q (w 0xf4c1a545f596ba 0xd2e1a8891f0c8a 0x1b742a98bfb0edd 0x154e27c86f30a0e) (w 0x2a042a985f5033d 0x186624886de8aa7 0x17b400080810275 0x72450985bf0cb2))) (q (q (w 0x117c31885db038e 0x1802000c4b50cc6 0x154a2dfc4eb015e 0x2ea427545538a0a) (w 0x154c37145ed814e 0x1945df87748aa7 0x13e41dd42d985b2 0x1221ddc5eb0a0e)) (q (w 0x10d40c5829109e6 0x19e40668aa68317 0x10dc235846915ca 0x13fc2928c430523) (w 0x13ce1dd80ff0aa6 0xa2c0738027024d 0x2b941f380cd0016 0x3fc47282d30512)))))))) (q (q (q (q (q (q (q (w 0x33662184370a3e 0x11ac0e283450bf5 0x141c36e80ff0dde 0x10dc2cf80cd0232) (w 0x154c1dd84f31886 0x14142f584ff0a4a 0x12631e8048819b 0xa2637180cd00fd)) (q (w 0x1a1c204847705f9 0xa2e27585ed015e 0x33436f8ae70be1 0x14940c581190d42) (w 0xa2407f855309fe 0x1b9400086ee8317 0x171c11686e103c2 0xfa424084af0726))) (q (q (w 0x1b7c0c5811915ce 0x16ec06685250512 0x1b8c2a982891886 0x33614687768003) (w 0x11bc190800d17a9 0x16c42d782b10182 0x1d443a3874b0e5a 0x117c33a87450e86)) (q (w 0x1b720c5c4b50b96 0x1ef425e42898fc6 0x425a85cb080a 0x13dc59b889b0316) (w 0x62e286858d0002 0x4e2146c3090e91 0x6f4354891f026a 0xaa45ed871f0e4a)))) (q (q (q (w 0x19442d80b10176 0x1adc33a800100a6 0x4d623e860508be 0x4e63b68a850c65) (w 0x4e402981351511 0x13dc146850d15de 0x223c12f40538002 0x1db43b5817508e6)) (q (w 0xdcc25786ab010a 0x110427e86dd121a 0xcb427b828d00a6 0x1d42029c0010316) (w 0x4d622f86310d3a 0x18c42c1869d0f01 0x62e09a813988be 0xe141128bcb08e9))) (q (q (w 0x21dc2398796837b 0xdcc29c84750d3a 0x1aac22f8631121a 0x11040de428d895e) (w 0xcb409a81ed051a 0x402984f70316 0x160c399405389f6 0x62e0b581b8826b)) (q (w 0x12ca0dcc3cb0b7d 0x145c38d41bd86e6 0x1b72146c0af0162 0x1a7439642a99706) (w 0xc261a9873c85fb 0x191c1e5867f1701 0x4e400080530612 0x172c3df4139867a))))) (q (q (q (q (w 0x140409c432d896a 0x12ac3b741398dc2 0xcf6000845f0cea 0x12ac1e583ef0ed5) (w 0x1dac2ec87368777 0x247c1e984e687df 0x11be1a7853706de 0x1bcc1f484bb0775)) (q (w 0x117c33a80530272 0x21aa1ddc5010002 0x2bc058871b011a 0x1e14275808d8576) (w 0xeec09c87690e8e 0xd4a09cc5010002 0x1d421ddc00100a6 0xbf622f863105fa))) (q (q (w 0x8aa09ac3bb026a 0xcb409a81ed048a 0x12bc2e383bb05fa 0x16e41bc8838826b) (w 0x46c15b89b30642 0x19ac3b480cd01e2 0x3a43c38777096a 0x1e2449b86690026)) (q (w 0x1e1c3a3878d0f0a 0x1a2409a861f08a6 0x4e459b889b095e 0xd4a066c00100a6) (w 0x17b4338411b8002 0xe741c289b3085e 0x1dcc0ff847306de 0x19d43cb879f0f4a)))) (q (q (q (w 0x76423a413588be 0x724009808883b3 0x24dc07889b3038e 0x247c1a7836f0142) (w 0x1ce439885b50cd2 0x126c44d845f0cea 0xfbc24884af0d12 0x18c17e813503b2)) (q (w 0x2cdc44d858d0776 0xfa400080530272 0x12443964063819a 0x2322044c7510e9a) (w 0x15241b9840305f6 0x7b422085350a72 0x1e7c39e856908e6 0x173425786ab0f2e))) (q (q (w 0x186437740a188fa 0x18c08d80890142 0x33400080530272 0x13140dd818a80c7) (w 0xcd419b86dd06d2 0x117c34f87690bea 0x3e409480e900ae 0xa3449b86690f72)) (q (w 0x1d1c3c687850f12 0x334031861f0f0e 0x172c34486ab1136 0x4e425a84af166e) (w 0x2ef2029c00100a6 0x1bd2031c32f049e 0x4fc151408980a6 0x1adc36183d307aa)))))) (q (q (q (q (q (w 0x126c2a5845f0fb6 0x1d443a687530e92 0x11bc28087748143 0x1e9c22f86750d3e) (w 0x33625d87990f56 0x3c63d285290611 0xeb43bc87db0ef9 0x4078854b0796)) (q (w 0x1454255837e8237 0x273c33a86c3065e 0x152c280833d08be 0x33408d83e901e2) (w 0x12ec27b80010142 0x92c59d40cd80a6 0x11d435b81c9073a 0x2ba422f89cf1666))) (q (q (w 0x1e243c7854b0fb6 0x13dc066878d0f0a 0xd5a066c0530002 0xd2c289854709b6) (w 0x183c308864116ce 0x1a740f840f18c1a 0xd7c29a807501e2 0x1adc34486ab073e)) (q (w 0x12bc28686390cf6 0x152c25a844f08be 0x1d242d880a108fa 0x1d63a8874b0ea6) (w 0x2860b884dd0981 0xd740f385c5059d 0x15440e540f18a6a 0x12bc35581a501e2)))) (q (q (q (w 0x4b420040f182ae 0x15b405d80b703ce 0x1e7c36e872b0c66 0x273c07884748237) (w 0x1b0c44d80a10236 0x11cc59b86630cf6 0x1e5c3cf84b508be 0x33403a80890a1a)) (q (w 0x18a078c00100a6 0x11d436184250496 0x18e22f89cf095a 0x13f436e8b910c65) (w 0x93c197819900c6 0x273c23a86c30496 0x1434060800d08be 0x1cdc1af8812801b))) (q (q (w 0x92c12786290b6a 0x1a242128421048a 0x11d403186b70d86 0x152c22f84af095a) (w 0x224078854b001a 0x14c06680750a1a 0x2545b5400d8002 0x22b422884d500c7)) (q (w 0x1a7c3cb879f0f4a 0x1e6a03ac45f0d86 0x11cc1af40898586 0x2240bb87931026) (w 0xcbc21284210332 0x1d42a5839f095a 0x1bd44e7890f02ae 0x18c435b86c30d12))))) (q (q (q (q (w 0x4006845f095e 0x204a006c0cd00a6 0x55c4d980758732 0x2ccc1cf835f0c52) (w 0x1b0c344889b08ea 0x273c22786310d6e 0x152c22f84af166e 0x1e1c3c687850f1e)) (q (w 0x14c066800d0c3e 0x664260400d8002 0x265c382405382e2 0x8c425a40898e3a) (w 0x11d412885d7019b 0x3c6379800d0dc2 0x1b6c1f2811305a5 0x1bcc23a870b070a))) (q (q (w 0x2c0a08dc6e1001a 0x7142f189370026 0x1c14239866900a6 0x1462009c7070e12) (w 0x300c23483d9143a 0x33422581130926 0x92c128824f0026 0x46c23a8bdb0d3a)) (q (w 0x3c4379800d0dc2 0x12bc344845f0c62 0x1bd40008b371136 0x47c341829c801b) (w 0x4e0cc87930a22 0x13943e2839d1675 0x92c0ab86b70026 0x664599831d08ea)))) (q (q (q (w 0x152c22f86c3065e 0x1d2009c9cf0de6 0x1e4c239844f06be 0xc740cc801309aa) (w 0x1a240ab824b065e 0x11d459986b70d86 0x152c22f84af139e 0x3400080f10de6)) (q (w 0x102415f400d8dc6 0x110443581bd015e 0x2bc15f80b10e2a 0x226c25786ab0e82) (w 0x2e41b74013966e 0x15341244053869e 0x117c33a80af0796 0x1c6a03ac4b50cc6))) (q (q (w 0x1e1205cc62d10d6 0x10d41b640898112 0x1b6c2eb86e8819b 0x1d405c83730a66) (w 0x12d433180b1015e 0x1154105860080eb 0xdcc29940f1815e 0x265c21b870f080e)) (q (w 0x1d439380f10f1e 0x1bcc25a86630162 0x1d664880af0dc2 0x2b2078c1430471) (w 0x1da2056cc91015e 0x1e243c2808d01d2 0x2b9408986d8811b 0x14cc0008c53011a))))))) (q (q (q (w 0x2bc05880b906e6 0x1bcc05684b50cc6 0x1bd403a8c910dc2 0x23619188c880eb) (w 0x94407880910dfd 0x16c0e481f4815b 0x1d427540b997b6 0x3c61f4807280eb)) (q (w 0xe7c5ce8a4117b5 0x1e3208dc45f0c62 0xfa4280812d8aee 0x1b7439583a6826b) (w 0x4d409681398a12 0x11f44e7822507d2 0x1dcc1828138825b 0x4b421b840900e6))) (q (q (w 0x8941f487970e4a 0x2c423e89cf015e 0x1cc2bb8784825b 0x179c05686dc826b) (w 0x11d409a87690182 0x3061f48501015b 0x1174008811b00cd 0xdcc0568331014e)) (q (w 0x30423d838d0722 0x2dc05d80af07d2 0x1e4a056c58d025a 0x22cc044817d03e6) (w 0x172c23a815700e6 0x89423e85cd096a 0x113 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945564858),(1,27202970889757340920266758),(4,14698537099),(6,1116998273187340320),(9,626455695180450689506892840987),(10,14161666199),(11,1581239),(12,12483526688),(13,60149737269758787654810196241998233606),(14,842273745229897842),(15,842266599142613106),(16,2515258978424211272546597380292636),(17,136903090692231),(19,6752269527285920596103),(20,9298240005715526082607),(21,1171488),(22,76171182126824892633342016),(23,1017933375104016498),(24,517290348698313165347014245000251636719668),(25,15033630809),(28,307043890308155370335036063782),(29,172627285393419),(31,2292058378761886241077369967296518),(32,1013430326574719129),(33,8117481711128026448011),(34,1269792),(36,76473192180282117944770674),(37,132506252214305),(38,102816619053134),(39,136901748514982),(40,106114751733806),(41,58492806847479776270408966350062223387),(42,66498447071048940483936394),(46,71950834144088291674063033848939421714),(49,1010270297844469834767580012637),(51,2877899250978160459782),(53,102816619323506),(54,12215058583),(57,513466988409511968),(58,9150449853951296151584),(59,70730646958599258543751206),(60,1085491218207809689),(61,916146359718113023418067058738),(62,70730462468694406227099762),(63,136351656189984),(64,1441214007528063023),(65,124255217016946),(66,5301985312),(67,76171182126839185881825359),(68,1410032844868410342131093007724385460624617957091608559634),(69,9150638971599937421404),(70,76473561182727483963441355),(71,100617461899411),(73,13824811034),(74,13577312604388663763017),(75,13577366650333038239821),(76,1396179110094749715),(78,792727004046802990),(79,13825851418),(80,13356005718149585920045),(81,7261716727097430491967127309467727),(82,12987070831177367224352),(83,262158),(84,12282200097),(85,127248593081348227166904375),(86,2765605501618190723186667110184972259590144027),(90,940939013525403961419945697309),(92,279798327561775803252376461318),(97,2351296),(98,19646963250823611354791942),(102,1139532216457232412),(106,981897980947316763),(107,119857236893723),(108,846785747288899124062220148751),(111,3579082717201646723098),(112,1116998272919207993),(113,9150666053128802877545),(114,114857251103395488465649742),(116,113807037308960),(118,563013732679770189),(119,120960977551392),(120,986350997469782048),(122,100616656707630),(130,1080987066341130273),(131,1085491215791038497),(134,105563586494497),(135,123158188458017),(136,7708226831593123118508207439183929),(140,16174809121),(142,37783359595007339110342688),(143,222104838832168),(144,7708246677015855167254775164575800),(145,1139547611030405301),(146,3357685767769604374542),(150,2765605500786753898859004339931968078098989083),(151,69519949760651296586031136),(158,9297861658260877738016),(163,10552672637127211581472),(164,104581381537576552160452686),(165,1558295504352829451),(166,5111642644108036047927687804731526),(167,12766687287315840753683),(172,114852565094406978030247963),(174,1121499123834781831),(175,626472924366164547869290889416),(176,309519770349661499355042267168),(177,9298212975317508284491),(180,106110590083119),(183,32340684347767820887670790),(185,2176963524518440288262),(187,563016481593237611),(188,9150512885651294593079),(190,777458383382388615679209488424),(191,10994750418568285085706),(192,102815948431406),(193,113812004331655),(194,22953009234),(196,66196289524733063027941523),(198,130870426092171431447363590),(199,9187582057624152670322),(200,134155586650226),(203,132504104591520),(205,106394622792125094088638496),(207,1892398),(208,767557280882864818791282458630),(209,1139547609687761010),(211,1751939288917991434),(213,134155586912370),(214,124258908258418),(217,11142869348493576978446),(219,10552519500438042009632),(220,120404644208672),(224,37480722140570882396266543),(229,4132304886632685076520),(232,14631256096),(233,132504104468526),(234,7748177509190992330807),(235,842271545871089778),(237,1139547610023583904),(238,8634112159971199967296),(242,132506185113633),(244,481935193277063238),(251,1441187618644951072),(252,12322934004627232382990),(253,1013430876330262681),(254,1121520564580032626),(256,102816619585650),(257,1017933924591100018),(258,102816350888050),(259,75263971181233261386203250),(260,175926222979120),(262,4612194984013112729647),(265,8043483046405892333627),(266,12550733981),(268,1008911882129981473),(270,837770147750289523),(271,20771520163811004558456401839370944518),(272,1585320401054597152),(273,15089945594790259646513),(285,824256600088977543),(291,1135030264285593633),(294,56630151036942),(297,36269877760486248263516184),(302,138546586214492),(303,517973337956999210),(304,100616522227758),(307,1925166),(308,11806479223652350353440),(319,8855274924974552252467),(320,139104933027954),(322,13824811040),(324,100615381377070),(325,492765425513560202949563759287361253892128),(327,13872496541113814548536),(328,70730462468690554849042547),(329,309521281802300122541683277873),(333,777444178356398158001060528134),(335,175926222979104),(336,20771621605576233811022315757700046900),(338,120410819158130),(340,792727002435403815),(344,1288079526508888075),(345,1504258905692782599),(346,9298140911124588765262),(355,116562393710707),(356,1139547610090717298),(357,7505115550093174195750185911320626),(361,1139534415279685789),(362,1013430325232271517),(363,2877957813167284412422),(364,76171182000654279111868431),(365,131954280620064),(366,842273747042017394),(369,7464550728467797728579036809797680),(370,76473708689116178658041971),(371,1085491219952566425),(372,120410684416114),(375,986399379404505203),(379,563013182521303119),(380,123158255755297),(383,3925396716716939097658544245706516263925776416),(384,134704335839346),(385,1035951072483262497),(387,1360118426701742121),(389,1657386792527921232),(390,9335133493865563725938),(392,8302021240248908120221),(393,208915598770268),(394,6288255113594685407028588470222880),(396,1139531115805499549),(397,224854087524358),(400,6107168787),(403,8486484121303363739680),(404,12987070831177165439005),(405,1657386792527921200),(407,208915598835820),(412,6644351027),(415,108210298300751407711969327),(416,9335174021863693820018),(417,104582635348656784274948155),(422,8855365002462174257199),(424,12987070831176561827872),(425,1117024664419754081),(426,3542153209056389070920),(428,1080990368231456839),(429,11437526317883374034969),(430,208915598835804),(432,9187559536325937012850),(434,8855365002463449587776),(435,563003285037342752),(436,1657386792259289136),(439,12987016787981905813536),(440,8855274878243026100282),(443,4243124977508542398470),(445,7627097171416228316218063256559649),(449,1558308699163549722),(450,3959685149),(451,53332488683552),(453,1017928977057505394),(454,1017933926604423282),(456,9298276030116244635762),(457,3758546994),(458,58492806419150407278871016666615636000),(459,117269752542751101043810383),(461,61479310120983581885907971940762877992),(464,76170812655968332265775183),(466,864735114222420015),(469,119859250954267),(472,4612194978516896579613),(473,8634062628076712550547),(474,1080983767806246939),(475,1139547610761887858),(488,32946770778245046251094044),(493,1035941176878497856),(497,76171477274744371341623411),(501,103366958025214777635758155),(506,1540294301392265295),(509,767558189237436502995233816586),(510,1080969476168712304),(511,6510280736),(514,1035951073422671904),(517,8302021235300099137689),(520,12618608894192221315160),(521,9335174026812032729202),(523,113262582947872),(526,139101174358176),(527,70730646877534465519370282),(529,123323420545413216026755101),(531,8855491060922825105507),(532,72544035606949261717733408),(533,1013430876330533017),(534,12322906976431257542670),(540,123708950945945),(541,108203325485551235583762511),(542,563013732679901276),(543,1441278881935400992),(545,9335169523761758765171),(546,1121520016166494365),(547,139103053250593),(548,1121520016233332893),(550,11806997176645314805792),(551,63779392733266),(555,1080977167783157786),(556,123158188490785),(557,720966),(558,671814),(559,413),(560,4169450606597081784352),(561,6369444173131509765320504622063662),(562,37783396483986388673036367),(570,4362534944),(574,432),(575,10470228001),(577,1080970024716599343),(586,15033663521),(587,544997684231733304),(590,6899902034917157068915),(592,8855473083362115977272),(593,13208413748962376736809),(594,114859759342597481028821024),(595,8486511193480743362592),(596,891425031574052344718489354278),(599,420),(600,416),(602,428),(606,1117015867520663641),(607,10551902445167423258650),(611,424),(612,981890280205058075),(613,132504104632480),(614,130305953980587),(615,74962256266685568695664792),(616,931043344219167655751412547668),(623,124259646742642),(624,124259109585010),(628,11677589536),(629,262170),(630,70730278001253119375802483),(631,1121515067961409708),(632,175926222913568),(634,990912328773484659),(645,1099002568523808882),(647,1058469622188712051),(652,9335169523761758806131),(653,119854485790799),(654,13577312604387119996975),(656,63228831555663),(657,1504317188130594886),(659,16443482227),(661,950359589014364275),(662,940943845723931660218104897634),(663,126458467868751),(664,53332220182560),(665,188024609194009),(667,508960090113040416),(669,1013430876934242385),(670,517972787932479526),(671,119859250954272),(672,1139547610090455154),(673,134152365400178),(674,9298276030114096889970),(675,53332488618016),(679,896306371617738378730550288463),(683,128651250008177),(684,9298239943588489093232),(685,102816619225202),(686,1135044010798555251),(687,8338874179505261527154),(688,175926222970905),(689,69521499696990401269022752),(690,9003065053099081228402),(691,11807033205447031529504),(693,986391134678147211),(694,58827831918639),(695,136355885244595),(696,74961887246188416812662816),(697,139104932790386),(701,1017933374499733618),(702,76171514195260711783161971),(703,517972787932512298),(704,26391433527334),(712,14020088509751939129436),(713,463901001410535438),(714,138554573144156),(715,63225878470682),(716,1581110),(717,579421829454921940610075516975),(718,463901001343385614),(721,50583642456090),(722,927847086555775009),(723,1612345298024603689),(724,623997044287575774020696080499),(725,10201079841),(726,37782879758955350617096239),(729,63228093358106),(731,91277847448039477437923375),(732,213856219643910),(733,1013423728498024481),(734,216055242899462),(736,123708951232545),(737,224851335921670),(739,3449143),(740,3481969),(741,3514655),(742,3547451),(743,96723363547906793613565984),(744,136354274476065),(745,129205167022126),(746,842273747041992818),(748,4169319980767008710688),(749,4362534960),(750,70730241049186286936604787),(751,626468390340871112955428175987),(752,3547423),(754,35737886392352),(756,9335174021863693779058),(757,1499200),(758,224855429963808),(761,3186987),(763,17531121683048928624328710),(764,6912933967),(766,58830449360938),(767,486447589735653418),(768,986372987299758112),(769,213006),(770,3547439),(772,128650578813027),(773,1013430877135569050),(777,238048629948448),(778,916146359718113031114648567858),(779,767592345192441868000164200495),(781,13651725658005238079538),(782,3547447),(783,8634112177563386011744),(786,6899902032168378056819),(787,63779392675890),(790,1139534415481421978),(793,58827831894042),(794,9298276029017134923869),(795,3579082729848245190688),(796,3547457),(799,3285347),(801,222656742391880),(804,1711504762094985308),(805,67797402372312750923445173886997069834),(806,106114617417881),(807,136352328237113),(808,3481935),(809,3514703),(810,109412029908202684592807978),(811,7342801794834034060705374474338346),(813,3506368),(814,13872514559911175979064),(816,35737819152409),(817,3514711),(819,70730646787462470421659686),(820,108203325485551235583762470),(821,3514715),(822,7261682063565781206096727329161263),(827,157235464585223),(830,1035941176878358592),(831,7718264920),(832,563003285842821152),(833,222659225526348),(836,3449191),(837,3481959),(838,1053905538683166767),(841,3481963),(844,11878801440),(846,1441218405574565920),(848,76171477301774764259303488),(849,4612203994514123972650),(850,1013430326775996573),(851,12886147105),(852,11142315338119445266446),(853,3449203),(858,106114953052320),(866,68727262290027),(867,28790423634),(869,508960090381549647),(875,8634062628076712738963),(894,981890280205058080),(970,1695790),(980,1540352033538261080),(982,131954280636463),(988,9150621011627119288416),(994,13872496542763753201752),(995,1035947773545725979),(1006,111225787599529898595065903),(1008,11142297321521979711530),(1012,1013430326641827997),(1018,3357681261970483920902),(1019,86319984803898),(1022,11437247068317392617499),(1029,3416379),(1031,1008892636516057146),(1036,1139534414675976345),(1039,3481903),(1047,3416445),(1049,9150593972441799458873),(1052,213310893555784),(1054,842267148361449518),(1058,3416411),(1065,995414275643351176),(1066,1008919579114192929),(1067,13208413754460270542886),(1069,1035930179346415643),(1071,102816619372691),(1075,8634062630277010899082),(1077,1139531116342124698),(1081,1859759),(1082,1918659564040838266886),(1083,9150639008432972570679),(1084,13651153631026661179442),(1085,9298086821201158496334),(1087,123709890822301),(1091,13208332681418425950255),(1093,14020088509751603503133),(1097,990912328639144083),(1098,157235464757274),(1101,3416427),(1107,1013430327178813600),(1108,131945757810735),(1110,1711436585461702748),(1113,157235464757280),(1117,136904298930380),(1119,264950300866598327018450124818),(1120,123709890977992),(1124,9335151511563212128460),(1125,1914056233065988110),(1127,17833685210871661313736710),(1128,138555110105300),(1133,123709555318944),(1134,1117016416404635800),(1137,12953428128),(1138,123709823721632),(1141,1974350),(1147,120410617782426),(1150,123709622419609),(1151,563016481593032760),(1157,8080516178031825715357),(1159,1441220604597829664),(1164,157234122457117),(1167,12987052816778052313120),(1170,100616656593031),(1175,11142342363015744405542),(1178,130307229155533),(1179,13208413754460270772294),(1187,1058469622188753101),(1190,1558296054712582203),(1193,27506124911574656590430214),(1197,131955691233486),(1201,1139544861982859464),(1205,157236269940765),(1207,3099408830539973672970),(1212,4206335084793312657414),(1213,4206317070394803175430),(1220,22952960088),(1221,1139544861915750605),(1227,132506251927705),(1229,309517956997911143298609086504),(1233,14161469587),(1239,1504253408134668358),(1240,1121528262638026956),(1243,30829305680793252013359110),(1244,990912328303599755),(1248,1085491220020101280),(1249,1540287703315791951),(1251,213858971246598),(1254,4612231016110881308737),(1255,68723839205408),(1261,16980074664),(1263,16712106073),(1264,188024206442515),(1268,13577348635934797389872),(1270,139104932921525),(1273,842273747645841542),(1274,842273747646120104),(1276,224306882355276),(1278,130306826453197),(1284,139104932790485),(1285,921139219441970303187357958226),(1286,1121530462131069129),(1293,563003285104230429),(1295,136905574113449),(1297,105561236906039),(1301,139104932790453),(1302,1139547610023592096),(1310,6899901992032109551670),(1313,102816485294234),(1319,13824811023),(1324,986407629500252314),(1326,1135012671227568284),(1332,164380478373928),(1335,11437499272096421175334),(1337,1414162722278776874),(1338,1013428677307007133),(1339,9187491979584358441120),(1341,13651113095330943262770),(1344,15033958433),(1345,1504246261309063215),(1346,927843788289327131),(1347,1080966175620202523),(1350,12322934001327489499150),(1352,927847080649941007),(1356,927825094242934862),(1361,1558308699096301594),(1363,1053957225595887754),(1372,12765628834750780792858),(1374,13355929156955920621615),(1376,1116992773347287094),(1377,8633760840166997958711),(1378,136354475475033),(1379,106114617516192),(1393,9298167934925336166493),(1395,136343804387383),(1397,10469515297),(1399,1974318),(1404,1135033563760001095),(1411,1053965470992777249),(1419,1008926176184057889),(1423,990912328102273181),(1425,16712007769),(1428,16711819465),(1431,120410617364555),(1435,3408064),(1436,1013428676367556761),(1438,123708011577497),(1439,1396179110363332663),(1443,8486430115490425069607),(1445,126447528566823),(1446,126456051392551),(1452,1396148323769171987),(1454,1008919572671488015),(1457,1121520016233603229),(1463,837770148085809267),(1465,9298240005718076661856),(1468,1080983769819512859),(1471,1013430325634900122),(1472,8855419053355559501905),(1478,136349642858551),(1480,2176950012070290743302),(1481,4549855657513092737182362124116101405744381958),(1486,222654258888719),(1488,950361788171845811),(1489,1918673077040220094479),(1493,1414189110826254383),(1501,1010267275345448851108805279782),(1512,76169411027718040785748122),(1517,4362469408),(1518,27203745788116975902408719),(1521,157244793782304),(1526,106114953125934),(1533,62126769430560),(1540,896344759624742151614636867626),(1541,100063678832697),(1546,8855473083357954695207),(1551,4612194984015663063088),(1554,12482994203),(1560,13651108582384392953911),(1561,131956429406289),(1563,108203104088588605979025455),(1564,1396172513092231215),(1565,1396179110363324454),(1567,10469777441),(1569,12886179873),(1571,86447494243346117275418638),(1574,1117015860943790113),(1583,1135026965348057115),(1593,9298275991627162722397),(1595,9298239962829606887517),(1598,157243987583008),(1603,9298240005716868702286),(1607,14630215707),(1608,14631256091),(1620,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216c3c984370515 0x13f404483e900e6 0x2c41f480850dba 0x2cdc44d89cf016e) (w 0x115423a82510496 0xcbc1e8835c8113 0xef416883c70af2 0xe341c8837308ba)) (q (w 0xfa42c6850108f6 0x117c36184b50cc6 0x2b422a80890dca 0x2bc0588475025a) (w 0x1b840e8800d0002 0x2f72006c4eb00ea 0x1c61c980a700e2 0x3423a8ae70e79))) (q (q (w 0x22413486de8113 0x1d4006845f0c62 0x1d6540800d8dc6 0x1e5c3c083f50ee5) (w 0x1baa044c4b50cc6 0x1b9428d80ad8002 0x3fc0fd86a68163 0x324437385b3081e)) (q (w 0x2c603a800d0162 0x1fd2060c1190ddd 0x18402d85f9079e 0x134208dc3f9049a) (w 0xfdc1ba82ed0d06 0x19ac22f86b70b46 0x18fc3578685096a 0x46c34183ea825b)))) (q (q (q (w 0x194c342812d135e 0xaec25a866b0cc6 0xbc44d7811a825b 0x215a08dc2bb1572) (w 0xee407e87f5001e 0xa644f440fd879e 0x4d63e284970b1e 0x48612585550241)) (q (w 0xaec12683f10781 0x125c14c83688273 0xb4c23583c3068a 0x4fe24d80ff0896) (w 0x194c08d812d08f1 0x2be449b84b50cd6 0x1bbc24d813f0eea 0x1a2422f869f1886))) (q (q (w 0x304006411b895e 0xbcc07e85f88183 0x172c22f869f012e 0x168c25786890936) (w 0x1b9425a866b07ee 0x1bcc61281190236 0x340588075015a 0xc204bc0c10002)) (q (w 0x106409a83cf0242 0x1a7c31880970836 0x46c22f86c30d6e 0x2c403a8c250232) (w 0x3405686f30182 0x4fc37a40318002 0x117c34f8c430dde 0x1d405686f30232))))) (q (q (q (q (w 0xf3c22d4097801a 0xdea058c9cd0572 0xf3c1aa830b0b1e 0x2c420d8419026a) (w 0x117c35b869f0216 0x25c377849b0662 0x2b437981190062 0x100a018c6e7001a)) (q (w 0xf0c1b983110a46 0xaec21b83bf0782 0x12d4331865301fe 0x1d462180ad0dca) (w 0x310c2dd8031001a 0x36371800d00ea 0xc6515814516dd 0x1d0a03ac1c903ed))) (q (q (w 0x90403a409786e2 0x2b603080fa80eb 0x194c33183c905fd 0x151c25a8675073a) (w 0x15ca058c45f0a62 0xc9c3b340c18682 0xf0c01884e881fb 0x1e9a018c6ef0a6e)) (q (w 0x18c4018843f06ce 0x13e4370800d08be 0x117c318843e8063 0xc627c80310ede) (w 0x18da08dc50709d1 0x12642304121881e 0xedc09384d313da 0x1b740e281210346)))) (q (q (q (w 0x15cc50f85070786 0x4743ba41218502 0x1db427c876f0242 0x15d401884ff0236) (w 0x13f42744031801a 0x4861b387988237 0x2c2096c9f90bf1 0xfa43a4874d012e)) (q (w 0x13b415584b8812f 0x4842818a090b16 0x10a41b783c3081e 0x2c622f86750f26) (w 0x4b406d83470041 0x8209ac2bb07fa 0x19d409a834f0846 0x4b2010c2bb08be))) (q (q (w 0x16c2e1802106a2 0xaec4f080a700c2 0x12d4331845f0cea 0x1b7410e80b08043) (w 0x46c04b8021010a 0xc40e883e9001a 0xdcc1e28a0a80c3 0x271c43584050d5a)) (q (w 0x1aac3a180af150a 0x1b9204bc58d095e 0x1cc3a4406180c2 0x46e03987928163) (w 0xf0c2b980730241 0xfa4058811b0a6e 0x74403084fd0062 0x1ba437284e9001a)))))) (q (q (q (q (q (w 0x18603884ea8063 0x170c1bb83470845 0x278422e805b01b2 0x3ec07b80ad0792) (w 0x1d243a184050576 0x198c2e5845f0cea 0x7b418a4071896a 0x12bc2e384b50b96)) (q (w 0x1c409788ea8163 0x4ea06cc03109f2 0x2c42f7876f17f6 0x2dc0aa800f0b7a) (w 0xd43708c3b08ea 0x171c36f80fb01ee 0x120425a84af0b96 0x168208dc0d90062))) (q (q (w 0x15241b988c913fa 0x1cc2090c5350a72 0xcaa010c7370042 0x21d44fc846309c6) (w 0x1dbc5a38473090a 0x170c05880970ed6 0x2dc0aa800f047a 0x3dc61d8475006a)) (q (w 0x1014038802101f6 0x1a7c2e585c70b9a 0x117c25a84af08fa 0xfa400685750236) (w 0x8606c803103a2 0x2f6c030822313f1 0x1d4c3a683b106a2 0xffc058845f0cea)))) (q (q (q (w 0x2dc007806680e3 0x1d0c61d82d9012f 0x3ec07b803500e2 0x12bc2e585c70dbe) (w 0xc40e883e9096a 0x26da010c02101b2 0x2bc5bf407182aa 0x1db405a87168163)) (q (w 0x8840528b80816b 0x2dc038822e814b 0x1b72038c1ed167e 0x3662828507050a) (w 0x230208dc1ed0ad9 0x25ec2fe412d87be 0x2b0c3cf412f82ea 0x4ee08b82e6826b))) (q (q (w 0x2d209fca990ee5 0x2d641788451016 0x50e22e837d0979 0x51645388c114ed) (w 0x111a0aac1690db9 0x323c2cb41698882 0x11ac472836a8317 0xc6c0b68b928347)) (q (w 0x2eac01d825b016e 0x12bc35581ed0b2e 0xe4c098847d0b9a 0x12bc2e38c3b03da) (w 0xa6a01dc0170dbe 0x1aa40a981bf0262 0x181407980bb035e 0x54e0ba847d0b9a))))) (q (q (q (q (w 0x2fc5bc859b18bd 0x6f600b86df050e 0x102422081530209 0x1aa4098812f05d6) (w 0x2bc07980bb016e 0xeaa082c47d0c0a 0x54c376412f837a 0x1b7c36e809f0dde)) (q (w 0x141c282801701b2 0x54e37084f909fe 0x16640f68b4b045d 0x6f60a984af0b8e) (w 0xec0e4c1331875 0x1e6201dc0170dbe 0x233c11741d9841a 0x16dc09981c3037e))) (q (q (w 0x9520dfc0bb03b2 0xc1c5398621079a 0x12845ce86010372 0x5c14b81bf0f12) (w 0x12bc2e386ed02ea 0x2bc23e85cd0c0a 0x3ec02f80f7016e 0x6fe36e84b50b96)) (q (w 0x2a1c01fc1c3007d 0x1c742db8133045e 0x2ec02f81bf050e 0x166407b80fb1232) (w 0x12d42e586dd0dda 0x11f430284af0b8e 0x7643c941bf82a6 0x18ca0e1c1750b3a)))) (q (q (q (w 0x5c36f81c301e6 0x3cc2ce81048387 0x1b7c0e1863302ea 0x1bb40a98017037e) (w 0x18ca082c6dd037a 0x1bb436e8105025e 0x4be0a986ea820b 0xbac262817107f5)) (q (w 0x14e429a8373081a 0x1aac2e381ed08e6 0x5c6258889b095e 0x6f605f807305ad) (w 0xb041178339091d 0x12bc34485c7026e 0x172c0b880fb037a 0x2bc05b80bb096a))) (q (q (w 0x2fc37381a5025e 0x166425a85cb01ee 0x41417c81050dda 0x215a082c503016f) (w 0x1a2409b80a70022 0x21430b412f895e 0x96401f87e0826f 0x140409b876b0ede)) (q (w 0x2ec053808500be 0x11f430284af0b8e 0x12d42e580f7007f 0x1b7405b8017010b) (w 0xfa09bc153020a 0x166201fc153002e 0x140c0aa4137826e 0x4cc3fe859c82ab))))))) (q (q (q (q (q (q (w 0x6f607986eb02e3 0x12bc2e386dd0dbe 0x54c00b8137020a 0x169c24d8254837f) (w 0x2e744bc86210916 0x8bc1168b5903c2 0xa5c22b876b168e 0x12bc34485c7002e)) (q (w 0x17c25a85cb112a 0x6fc280860300b2 0x4240aa81050dba 0x1b7c0a980b70976) (w 0x5c205bc017026e 0x2dc374410581e6 0x25e42d38172816f 0x1bac099822d16b2))) (q (q (w 0x2da084c05f00b2 0x13ec142413789fa 0x2dc09b86dd02ab 0x4dc08d86dc82e7) (w 0x13dc00b86df0dda 0x11dc0504137816e 0x1e643038687039a 0x4c414389c70636)) (q (w 0x6bc354885b0256 0x1b7c14b80f3020a 0x181425785c702ea 0x5c258889b08fa) (w 0xbe436e863302a6 0x5cc05b850d0dda 0x3fc0cb4105826e 0x12bc2e381bc8257)))) (q (q (q (w 0x4ac36e80170dbe 0x4c60b980b702a6 0x180c2e386890211 0x4c400b86df095e) (w 0x41425d812b0dba 0x5cc05b8153026e 0x1a8c01c40b78dc2 0x127c0f781e3117e)) (q (w 0x4cc336822f0cce 0x171c3a5872d0e92 0x68201cc4af0d12 0x41601a813300be) (w 0x16c07c803d1519 0x3dc08280fa80b7 0x13aa07cc5e10c3a 0x140c36e86e1007e))) (q (q (w 0xa3a01fc0170dbe 0x1dac3b98179027e 0x13dc01f41058ede 0xb84429847e807f) (w 0x236c1b584370213 0x4c607f846d08d2 0x68c47e843708fd 0xf0c1de8373128e)) (q (w 0x198c07f80b70262 0x4de01f8501096a 0x180a095c12b007d 0x1b74527847f0162) (w 0x2dc09b813b0256 0x253201fc501007e 0x103c33b85a312a6 0x68c05f814f059a))))) (q (q (q (q (w 0x23743738105099e 0x19ac33185cb01fe 0x41622f86b7096a 0x1f1c06a81390dcd) (w 0x198c01f8a4f0c06 0x99c0a98501096a 0x13ac0578054807f 0x2c42754055875e)) (q (w 0x1541f340b1816e 0x111453a88e511ba 0x2dc08a84370816 0xa202ac0190012) (w 0x1874370803b0092 0x3fc01f80b708fa 0x142436e80170dbe 0x2c400c402980aa))) (q (q (w 0xf0c4c4855e8033 0x2dfc14884690192 0x11ec25a8663086e 0x2dc00b803f02a6) (w 0xee00c80ff0052 0x68c1e1831f0f51 0x4c2024c46908d6 0x11fc024843311fa)) (q (w 0xa400c80ff0076 0xa605b84b50cc6 0xd8c3f4847f00a9 0xee05b80290276) (w 0x23944e0829100f9 0x2dc0148115086e 0x6201dc03f0076 0xa409d803b08fe)))) (q (q (q (w 0x2e341164019816e 0x187428486dd169a 0x1b7c222843908fa 0xa60a980b7002e) (w 0x1e5201dc0190a7e 0x1bb437088190386 0x2dc014803b08fe 0x742014c03f02a6)) (q (w 0x5c43e3403b8032 0x187436e809f149e 0x2b1c103404988fa 0x2fc5b1859712b6) (w 0xa0c32686e7020a 0x45401d86e10092 0x2dc00b847b0dbe 0xa401f81530032))) (q (q (w 0x12600c853f0077 0x1563b380b50ee9 0x107402a82130de9 0x12c437686e1013e) (w 0xec1d5804901fe 0xa600c803f0052 0x3cc3e3813901a9 0x180c5278aee8077)) (q (w 0x198c0e886e70076 0x640a984fb096a 0x14dc3d340198052 0xad431a83cb014a) (w 0x21ec53d40298336 0x117201dc76b0ee6 0x11f430e82bb067e 0xb2201fc4af0d12)))))) (q (q (q (q (q (w 0x17f2024c5411742 0x1aac29c8373165e 0xd644434055895e 0xd6c24d870880fb) (w 0x296096842a813f 0x2c645383dd0289 0x49a05ac3c30bf1 0x61c36e40b79672)) (q (w 0x3560da86dc8193 0x1b72079c1cf0db9 0x127436e410590e6 0x4b611d86dc8257) (w 0x1592098c5430db9 0x53436e4137834a 0x4ee0c486dc8273 0x1b5a09fcac70db9))) (q (q (w 0x15ac36e4145834a 0x54e17c86dc829b 0x29409a88ff0f3d 0x1e8445380b10786) (w 0x5c600c800c826b 0x1720b9c0190dc5 0xb4c621417996b2 0x41c621418781fe)) (q (w 0x30ec01a8096820f 0xd619880f701f6 0xe6c04bc133045d 0x1d040e4875a8313) (w 0x2fec23e861d0032 0x305413f822e832f 0x11f430e8225032e 0x1d6c01f8754832f)))) (q (q (q (w 0x1f43c9403f8032 0x104c238803f17f6 0x1a241128501032e 0xfe0b88267095e) (w 0x1f600c8c390605 0xfc0cbc0191501 0x1d5454881f8807f 0x643ad87590ebe)) (q (w 0x29ba0cdc4b50ca6 0x5e660a876f02f2 0x30ec07b800f1721 0xf8435341a181f6) (w 0xb6a0d2c1870347 0x6d613381af8032 0x8f412d816d0311 0x5e40f680810482))) (q (q (w 0x3fc37081db0dc6 0x12ec1128019036a 0x18c401f858d0aea 0x11f42e6861d08be) (w 0x5c413384af0d56 0x262c45d857282db 0x5c401f816d0502 0x10842f6864a807f)) (q (w 0xd441b7805b0d02 0x1d94280875506ca 0x643ad87590ebe 0x117c33a803f0976) (w 0x12d4329847d0bc2 0xd4010416d8dc2 0x18740b681610f1e 0x12ec00c847d0bc2))))) (q (q (q (q (w 0x1bd201ac6e1007e 0x6bc01a416182c2 0x215402e819a806b 0x1f4099850116b2) (w 0xd400c83030432 0x99c23e85cd0c3a 0x17659485a8806b 0xfc25d81610dc1)) (q (w 0x642e0407d82e6 0x11a421b8c4282c3 0x3fc00c850f1176 0x5c401a86e10316) (w 0xd40d7807d006b 0x1f6008848c806b 0x1e9c3ba83950a6d 0x19d425d878f0f32))) (q (q (w 0xfa425a865308be 0x144403e876a82db 0x1a2414985d900ce 0x29c11e89cf095e) (w 0x18c448784eb0176 0x25e45dd406788be 0x1e4c3b780ad0bda 0x178427580bb00ce)) (q (w 0x7ac11384af0d12 0x11f42e6823d02fa 0x18c448789cf02ae 0x12ec0b6806788be) (w 0xfc2ba850103a2 0x1b840b9803502e2 0x1f404286e080fb 0x3c43aa407d844a)))) (q (q (q (w 0x1dd2042c0190eb6 0x21403387a70bb2 0x5c42ba84bb0a02 0x2163708035007e) (w 0x1c020b6c019036d 0x13ac05f80d70872 0x11f42f0816d0cc2 0x2b405c407d80fa)) (q (w 0x19c3d38c470eea 0x15d425d816d00fa 0x11f42f08035007e 0xd604286e102e2) (w 0xd601a85010509 0x58401a403f832e 0xb341a14067807e 0x103c21b887f0dce))) (q (q (w 0x16ac37283e108d2 0x3fc00c8c430dc2 0x12d4335847d0bc2 0xfc01a806702e6) (w 0x1c3a01ac4f702e2 0xfe22f86310ac2 0x1d1a01ac4ff0069 0x86400c87410042)) (q (w 0xab40af40678032 0x77400984ea80fb 0x4e01a80190eba 0xe14066861f0241) (w 0x1aac00c80130042 0xd403381ed095e 0x17b4031836e8027 0x1d7c3aa875d09aa)))))))) (q (q (q (q (q (q (q (w 0x19d43ad87590eca 0x1da2031c45f0d3e 0x6401087890bb2 0x1e54033801300c6) (w 0x4e0e880350032 0x18741fd80bb0b2d 0x226c05081ed08fa 0x14e41c085350962)) (q (w 0x7b425786ab08e6 0x91c0b481208043 0x7b46188b170042 0x2c1c18186e108e6) (w 0x12bc35580190026 0x9040e54013806a 0x19e213879280c7 0x2f6c11e81c70341))) (q (q (w 0x11f430e85e108ea 0x1bbc22f863100ea 0x1d7203ac6e102e6 0x1d7c3aa87570a9e) (w 0x32042c75b0eca 0x1d40098019034a 0x1bac01086f4801b 0xd400686e10dda)) (q (w 0x89401c874c801b 0x1e42009c00d006a 0x4c0f6811b012e 0xd423e861d001a) (w 0x2ec0078070801b 0x3e61d80fb01ee 0x3a009c0190001 0x120423e861d0bc2)))) (q (q (q (w 0x65c007c00d0dc2 0x840d280008043 0x6007800d0032 0x11a2006c0130019) (w 0x1bd4456840f0346 0x8400686ed0dde 0x3c07f80010032 0x601a845f0d86)) (q (w 0x437080350d19 0x150410d80488003 0x11ea006c001044a 0x5c401a800d033e) (w 0x34282847a801f 0x15ca009c03502e2 0x1d5436580218786 0x160201cc75f0eb2))) (q (q (w 0xe40e08209044e 0x103c5d581e10026 0x2af42698317076e 0x17f431885cd1136) (w 0x5d422f847d0962 0x34238800f0dda 0xd400c858d02e2 0x4e37a86e10002)) (q (w 0x1bbc2ba811d0dd9 0x5cc009800102e2 0x22a42d64013806a 0x4a01cc7a70f36) (w 0x19240a34013832e 0x44c234840f086e 0x474390404987c2 0x124038c7270e3e))))) (q (q (q (q (w 0x4c3708001070a 0x1b0c0b8857502e6 0x3c23e85e108be 0x4743844049806a) (w 0xfe01f86610e0e 0x3c0b885750092 0x12601a800102e6 0x3423d850518f9)) (q (w 0x6401a865b0b96 0x1d92006c1710092 0x1d63af875d041a 0xe140388439007d) (w 0x640068075050a 0xd402486e10002 0x3600981710aea 0xfe59488db06d5))) (q (q (w 0xa8410b81e10725 0x1bd437684d50d8a 0x5c42ba86ef0dc6 0x3c37080010032) (w 0x134c4b1400f806a 0xd142b9851d07ba 0x40b88281145a 0x117c34f817301fe)) (q (w 0x1bbc007800d0026 0x1bd42d686ec8003 0xd400086e1038a 0x401c8173001e) (w 0xd4370800f02e6 0x462006caef0003 0x554006400f8032 0x4e0cb800d8002)))) (q (q (q (w 0x5cc0008019020d 0x636f8013001a 0x1bba006c2af00f9 0x65c009c17301d2) (w 0x4e27d801302c2 0x64000803102e5 0x4c37240018026 0xd621d86ec8063)) (q (w 0x122424c8b230bf1 0x131c34586ed08e6 0x99c00986e50576 0xc201cc6eb02e2) (w 0xc601c83e900e6 0x1baa024c2610469 0xc342f440318062 0x1bb408e86f480e3))) (q (q (w 0x15d4018817300e2 0x40b8826708f6 0x4c14286ef0072 0x60098285033e) (w 0xfa018c0910511 0x310c353844907c2 0x3fc00980191502 0x2bbc000c00102e2)) (q (w 0x4c00c84168073 0x3c00040138072 0x198c20840018026 0x268c177400f896a) (w 0x2be429e4013881a 0x200cc7990f42 0x9cc000403984ae 0x1ce13e8000807f)))))) (q (q (q (q (q (w 0x116203ac33701f5 0x302c14f407d80e6 0x117c31886f30dc6 0x9f401f84590123) (w 0x9c400040978002 0x1e5c35187aa8143 0x38c43b865c8173 0x1adc39c879f0f42)) (q (w 0x1d449b40bb88be 0x17842398c090bfa 0x131c349868b08fa 0x1e641d8876a80eb) (w 0x3ea03ac075017f 0x19c50d85fd0666 0x178403a876f0f4e 0x2e43d2407588fa))) (q (q (w 0x2e461f80748173 0x1bb437480a10db6 0x182066c79502d6 0x1cfc3ba8765048a) (w 0x1860bb803907d2 0x1840338559089d 0x1b6c067886706e6 0x405d80b900ea)) (q (w 0x1e145b9825e80c3 0xc0c21d86ee80eb 0x2e403a806110aa 0x3243ca80cd0176) (w 0x4263868b02d6 0x6ec015809c80c3 0x126c33482e30252 0x131c345845f0d3e)))) (q (q (q (w 0xf4c4cd40b9817e 0xca425181e31116 0xb2c2ac8351123e 0x1dbc3c987a700ce) (w 0x1b0c33a80b90e76 0x1aac263868b08be 0x31cc1b740b9895e 0x30fc05c87730f4a)) (q (w 0x1ba43ca80a10db6 0x18422f86750dda 0xb2030c267012e 0x117c31881770b9e) (w 0x10ec181402d8176 0x131c345802d10aa 0x1e5437786f30176 0xb6133809700c2))) (q (q (w 0x1a8c3b583b10e39 0x25e0b586f500c3 0x1e9c3908c331435 0x1bb401f80a1012e) (w 0x1e5413386e902a6 0x17f417580ee812f 0x1e641b78473081e 0x2e622f86750eea)) (q (w 0x14ac433406180c2 0x4521826b0256 0x25c05fc0450177 0x25e13381530f2a) (w 0x203ac0750f0d 0x9dc00040cd84da 0x38e13a800081af 0x2074c5d30001))))) (q (q (q (q (w 0x34c00040ef83ae 0x346068800081a7 0x2067c0cf0001 0x32c000410784ca) (w 0x31e06380008197 0x5ea08dc26b0001 0x80400041218072 0x57e0c08000828f)) (q (w 0x2064c0c90001 0x814000416184de 0x5b6131800082d3 0x20b8c27b0001) (w 0xe4407417384f2 0x5e601c87f682eb 0x20bdc85f0001 0x28f4000417d8716))) (q (q (w 0x62644980008303 0x200fc01f0001 0x4ac000418b83fa 0x65e01c85f68257) (w 0x20cdc9f50001 0xe40014137826e 0x68610a80008007 0x20d1c9db0001)) (q (w 0x26e400041af8ab6 0x6de5e88000836b 0x20decb1f0001 0xecc00041bf8baa) (w 0x70e48580008383 0x209dc13b0001 0x1340004145828a 0x5360a68000809b)))) (q (q (q (w 0x2027c04f0001 0x7400041c98c4a 0x72e16a8000803b 0x2017c02f0001) (w 0x290c00041838306 0x73e41e8000839b 0x20bfc03902fd 0x27cc00041d18d4a)) (q (w 0x5760ae800083af 0x20ecc2dd0001 0xe40c641db8632 0x60358000831b) (w 0x3e200dc0390035 0x99c37640398072 0x47c11e85e480d7 0x190c3aa87310a2a))) (q (q (w 0xf241e2836f0a8e 0x54427a8405081e 0x136417580d7024e 0x11cc12f85fd09ae) (w 0x1bac0b5845f0cea 0x34035815f012e 0x363ca802d04ce 0x2bc1e0837310cd)) (q (w 0x1e143b480f70576 0x11f42f086ef001a 0x32413384b50cc6 0x103c0de400d8f2a) (w 0x107c261836f05d6 0x19d403080b909aa 0xb6263869308be 0x7bc2a38003097d))))))) (q (q (q (q (q (q (w 0x33c0de8055081e 0x178405683e901b6 0x17f417a82eb08fa 0x243c252806280ab) (w 0x137402a8c77089a 0x1e4c3d3806704be 0xb439d875f0ede 0x1d422f86c30c62)) (q (w 0x25c133806b001a 0x91a006c79502d6 0x15fc35182eb03b6 0x1bbc37684590606) (w 0x25c133816b001a 0xb63ca80be801b 0xb202ac07308b2 0x14b2016c267001a))) (q (q (w 0xc0c12380cf08e6 0xb437786ed08b2 0x1a4c04b800d00aa 0x99c22f84c70d86) (w 0x1d644198612801b 0x3bc17481ac805b 0x6e42b84055839e 0xfa423e802d00c3)) (q (w 0x1861f48060805b 0x18e3c280f10ed1 0x343ca80610dd1 0x19e0b6854080c3) (w 0x1ae3c883950ed9 0x130c24383370ed5 0x63403584d50a5a 0x11741ac8af90022)))) (q (q (q (w 0x1014057886706e6 0x19d41f480f701f6 0x11f42f0845f0d86 0x1b7c26386930ca2) (w 0x19c064816b00c6 0x99c3ca806108f6 0x841de4011801a 0x12d4164866306e6)) (q (w 0x99c23d803f005a 0xaa2010c795001a 0x129c374402d80ae 0xb411740618de6) (w 0xb630e85e101f6 0x1cc439f83b10e21 0x2845f6802d0e76 0x307c3aa406383be))) (q (q (w 0x13c40bc875d0ebe 0x1cba033c1bb14ba 0x1cec39f8739023a 0x77c0318067005a) (w 0x18c402285750236 0xfa42b1847d08be 0x1e5401080610316 0x34133847b0022)) (q (w 0x460a98a80801b 0x54119400d801a 0x17f409482eb081a 0x1e1c3dc861f00ee) (w 0x73c1a981d701a2 0x1bbc198804d0306 0x1e1200ac0c902d6 0x131c34587870876))))) (q (q (q (q (w 0xdcc29987028043 0x80c0be800b025a 0x12d43318021028e 0x541a9878d0ed2) (w 0x34377826708f6 0x34408d40158192 0x60c010c1d70016 0x10ec3c340618012)) (q (w 0xd4c3c687850ed2 0x18e37784c70d16 0x2c4e1812d1589 0x12d433183530f0a) (w 0x80c0be814d06e6 0x184031804d028e 0x99c006847b002a 0x18607a804e802b))) (q (q (w 0x1d45718033070d 0x35c071808f1346 0x73c0688203024e 0x11ec0b5815f02ba) (w 0x3400a806104ce 0x2401180208067 0x68c619813c8013 0x344030800b025a)) (q (w 0x1840e1811b029a 0x3400a80330012 0x1bd41d886e48043 0x70c37781710db6) (w 0xcc030819b0012 0x1ba400680150042 0x98400e809c8013 0x73a00ec00b033a)))) (q (q (q (w 0x1840e1817b0062 0x240878459002a 0x26577800d002e 0x1bcc37483cb001d) (w 0x37a006c0090f2a 0x1ccc38881810166 0x163403986fd0d3a 0x1164379847d0c72)) (q (w 0x1ba40048073007e 0x860508c3e802b 0x8e0b688d10261 0x5422f86750051) (w 0x1b6a014c7950012 0x119442a40318142 0x8412386ef0606 0x5437980290796))) (q (q (w 0x1dba00ac6e90f2a 0x863c9877d0caa 0xa63b380a30ef9 0x1c5a019c37d04ce) (w 0xbfc3bc406380e6 0x1e4a033c7670efa 0x2cc031805307ea 0x3dc1e483c500ce)) (q (w 0x19d43298663080a 0x11f422f84b50bc2 0x99c23d80c10f2a 0x6a00ac009002a) (w 0x17cc09040538642 0x108404a81931072 0x16c35184d5183e 0x1de43bd835106de)))))) (q (q (q (q (q (w 0x11f42f087670efa 0x194c22f869f0cea 0x321c20f405b896a 0xc842dc839680c7) (w 0x14dc15880ad06de 0x11f42f087a10eea 0xc4a033c45f0cea 0x1a0420a834f190e)) (q (w 0x1b0c37786e700ce 0x543ca826708be 0x2bbc37480110012 0x1e8423980528023) (w 0xac426386930f32 0xba00ac47d0bc2 0x24133847b001a 0x5740e7400d8022))) (q (q (w 0xfd43b6405382be 0x12d433187910ef6 0x1ae03081a280cf 0x39202dc05b0f05) (w 0xc840d34075856a 0xac41b7842d072e 0x1d41a7853703d2 0x178433a86c30ca6)) (q (w 0x117c25a806700b6 0x24377806b08fa 0x4400682670f2a 0x11cc159801a801b) (w 0x2bbc006401b85e2 0x2c5c2908854801b 0xac400d405b8606 0x172c32986930037)))) (q (q (q (w 0x1da425a8321098e 0x343c287770f0e 0x24133879500b6 0xba006c011002e) (w 0x34004826708f6 0x4fc09340098022 0x177c49a8442801b 0xd43794011886a)) (q (w 0x18c263868b0dd6 0xf0c0088aef0dde 0xdcc1c48663077a 0x3a40e78867096a) (w 0x243ca812b02d6 0x4413380ba8023 0x3a42ee40118f2a 0x1e5400880070392))) (q (q (w 0xa9420340118256 0x32402a40358862 0x15bc57788c880ab 0x16e21a862d036a) (w 0x198c0168ac10779 0x2fb459e84b508fa 0xdcc033c1df039a 0x99c23d80550236)) (q (w 0xe4a035c0090022 0x1b7c0e5811301c2 0x16c0ef806b0272 0x15408d801f0016) (w 0x24008826708f6 0x16c46881ab0056 0x15400f811b0016 0x99c23d8009006a))))) (q (q (q (q (w 0xf0c363401f8022 0xc7c233802b896a 0xdcc21a8409061e 0x2a9c233405b90ce) (w 0x23440c8406b8812 0x1174122867c80eb 0x11f430e86df0456 0x16c01140778de6)) (q (w 0x7c0028009006a 0x46008879504ce 0x2bbc2d0808d0811 0x19c08d4035886a) (w 0x4408d81df00ee 0x7c002886706e6 0x46004879504ce 0xfc2b386570eb9))) (q (q (w 0x131c349845f0c62 0x443ca826702d6 0x1e0c351877a803f 0x153c375405b8ef2) (w 0x172c05686ed002a 0x562638693096a 0x8202dc05b0ef9 0x131c34986ed002a)) (q (w 0x99c0b5805b00c6 0x4400f879515de 0x77c11786de802b 0x187404e81290236) (w 0x734093401f88fa 0x7e00f80f300a2 0x7e00f812b00d1 0x1e5400f80070391)))) (q (q (q (w 0x1d72010c015003f 0x1d543ab875b0036 0x540e4806f00fe 0x1a4c25a86530b96) (w 0x840088267098e 0x5b42a240158f2a 0x11ec00a80cd007e 0x25ac38a401b81d2)) (q (w 0x172c039807f0eae 0x288c1154021896a 0x11f430e86df0de6 0x82028c57b03be) (w 0x8a010c0110036 0x8e06480ef09c2 0x142033c16d00e9 0x8c00380e908f6))) (q (q (w 0x8400d847b002a 0x24200ac0e90022 0x64c0cb401b807e 0x13542ff89e90642) (w 0x1d743aa82b1025e 0x1a743ab875b0eca 0x172c22f869f0c62 0xb423e4021896a)) (q (w 0x1460ef80238dbe 0x843af40698236 0x1b7c34e806917da 0x117c3188795039a) (w 0x1bcc00882670036 0x1baa008caef002a 0x1bd437786ed0d46 0x460228010802b))))))))) (q (q (q (q (q (q (q (w 0xa9a006c0cd0019 0x33c621401b81aa 0x3fc0b0800c8043 0x1bac05a8468801b) (w 0x3407f86e50ba2 0x363ca80110012 0x5ac01f8aef0029 0x1e5405d401184ce)) (q (w 0x1c7a008c2670022 0x2cc393871d0d46 0x2bbc02d84eb076a 0x5ac00d803f022a) (w 0x99c008801f0012 0xd642ab8af88023 0x152400dc37308ba 0x1e540b681ad0322))) (q (q (w 0x7e082826715de 0x46c0ef8bed0045 0x44066803f003e 0x41c2a04011808a) (w 0x5ac21a8014803f 0xdcc0c2806b0176 0x4ac25a866310ce 0x2bbc004879504ce)) (q (w 0x1cc5f14069808a 0x1de03484b50b96 0x18c1fa83a10f21 0x1a64016405b80b6) (w 0x5ac23e811b03be 0x12d433186df00b6 0x1e5403b889b010a 0x1a40088267166e)))) (q (q (q (w 0xd2016caef008a 0x4141338281003e 0xdac1808a0c803f 0x1024035831f029a) (w 0x99c3ca8aef080e 0x324023813880c7 0xc042068867000a 0x23040db82df0b0a)) (q (w 0x99c3ca8063086e 0x1600f81050316 0x142023c15f09dd 0x23040db804714ba) (w 0x440028467086e 0xb4082801f0316 0xaa002c009001a 0x1445d88f706e6))) (q (q (w 0x160228009001a 0x73a00dc01b0359 0x5940368023004a 0x12e40b38113058a) (w 0x4a42c586db1652 0x6c0ef8169045e 0x119c4ad850b0a92 0x11f430e805708d2)) (q (w 0x12d42e580fd12d6 0x99c2b980a70dbe 0x2bbc3ca8105000a 0x6e004800d005a) (w 0x1c7a00fc3251361 0x3ac1da87270b22 0x142c2a4801f08da 0x25ac00d840f09be))))) (q (q (q (q (w 0x12d441785cb01fa 0x2bbc00884eb166e 0x15cc13381050f2a 0x24006802d000a) (w 0x10f412187068037 0x3f40ef83ed0456 0x2be40d684eb0dbe 0x6141df837306b2)) (q (w 0x15241ed86630c3a 0x1c428584b508fa 0x6c1e183d707c2 0x1e541338105000a) (w 0x34008802d15de 0x42446040058012 0x3fc0e5846d08d2 0x441f0847e8023))) (q (q (w 0x172008c0ff0396 0x6942ca401b807e 0x11a4207846d0036 0x141338aef01fe) (w 0x3a00dc009001a 0x74c025400f8f2a 0x7e00280ff0012 0x6c00883c3001d)) (q (w 0x3e0028009001a 0x72c621836108fd 0x10f4376401181fe 0x142c2a486ef0dea) (w 0x3fc234840f09be 0x99c082801100e2 0x2fb415340118012 0x62c00883e10d4e)))) (q (q (q (w 0x3fc00f800f020a 0x16004800d000a 0xf9a006c19b0235 0xaac0b68055025a) (w 0x133418783a30a32 0x2421a840900d6 0x324433847b000a 0x1bd40bb86ec801f)) (q (w 0x1aa008c09b04a6 0x22a00dc8c107ce 0x13b42078019115a 0x83c008801b0556) (w 0x8cc09480f5024e 0x11d45ed8157038e 0x1b0c37782250012 0x7040eb815f08be))) (q (q (w 0x32443381cf0712 0x3c00280170d42 0x310a007c47b00aa 0x6e07f80198396) (w 0x1400b8009001e 0x6ba007c2670f2a 0x32400780070bba 0x1e1338795000a)) (q (w 0x3e316856f0069 0x4438781770e0d 0x93c128824b038e 0x1a8400d847517b6) (w 0x6fc379811b001e 0x5c1128009000e 0x1e00286ef04ce 0x35c09380f50469)))))) (q (q (q (q (q (w 0x57c002816d0013 0x5ac1338014801f 0x13840334011801e 0x11ec0028011028e) (w 0x16a007c00f04ce 0x77c30d40118cc6 0x6ec5ed84c88037 0x3ec2758057013a)) (q (w 0x7e23e85e1002e 0x1ec00f807315d5 0x46c0ef819b01ea 0x1c00b858d02e2) (w 0x3c0df84af0d56 0x46a00fc267000a 0x12bc355801f0036 0x14003800f037e))) (q (q (w 0x12d409d8010800f 0x66c0008123046e 0x5ac0af8053024e 0x6002806104ce) (w 0x13a006c1710019 0x3408d800f8afa 0x1c0308001037e 0x1e5778795000a)) (q (w 0x34400280490015 0x22006c00701a6 0x140b88007020e 0x4602280068013) (w 0x49c00580270d4d 0x5c07380e302e6 0x32c06380ff000a 0x4408186db000e)))) (q (q (q (w 0x5c0068795010a 0x1426386930012 0x21e40b1400d84ce 0x18540198aa30112) (w 0x1e5400880210052 0x1a2c355800d03be 0x12d426384af0cd6 0x1c0578005002e)) (q (w 0x1d2008c00904ce 0x24008814709c2 0x2bbc133847b000a 0x243ca80008013) (w 0x740a6802e8003 0x15040ec8083052a 0x11ec00b800d0316 0x14004800704ce))) (q (q (w 0x5c400740018002 0x18400081470336 0x67c57780050012 0x198c0a183be8003) (w 0xbdc3764005896a 0x207c52781b2800f 0x5ac0008501098e 0xfc0b580148013)) (q (w 0x103c12e40098012 0x1aac30d81890de6 0x46c0ef852b095e 0x36004803f0392) (w 0x161c2c484b714b1 0xef2007c1890a4e 0x189c1be854913be 0x3c25a86630dce))))) (q (q (q (q (w 0x46c09381df0a56 0x2400681610392 0x654534817e8013 0xc1c5ce8ca8801b) (w 0x131c40f859d0b02 0x5ac08d400f8266 0x7bc0f1800f0023 0x4cc116822f03be)) (q (w 0x3e25785c70eb6 0x4200acb4d0001 0x54117892f03be 0x131c40f86df001e) (w 0x1bbc00084af0b8e 0x1f2004c009001f 0x5540004011834a 0x8fc11440158012))) (q (q (w 0x6645d1401b83c6 0x128c0b7825f0b02 0x1db401d847303de 0x29c02f806509f6) (w 0x171c263868b0036 0x409984af0d56 0x8b200dc6eb0de6 0x4cc24584a902b6)) (q (w 0x132c08c401d8c12 0x2600a800901fe 0xb6c0004015819a 0x4cc2c04015802a) (w 0x8646584c6803f 0x72011c4f70029 0x26402f85c30d1e 0xdc2ba81330a1a)))) (q (q (q (w 0x131c345801f0b26 0x437584af0b8e 0x5600a80230036 0x17c02c80c50dc5) (w 0x171c1078099014e 0x540668133095e 0x35c00086eb0012 0x46200ac6df0012)) (q (w 0x560048015019a 0x5400480cd001d 0x293a007c0450013 0x29c00780010a0a) (w 0x560a0804e801f 0x200dc2850001 0x3c2f586ef17f6 0xa007c01b09f6))) (q (q (w 0xf415e82ef00de 0xd3c54683a505d6 0xfa422c875901b6 0x5d422c4003815e) (w 0x43200ec58d034a 0x3fc01f82e50396 0xc44a4023801e 0x172c3aa8a910ebe)) (q (w 0x24a001c4b50ca6 0x1b6c37a86f302b2 0x9e076896e804b 0xf1c4b783490249) (w 0x53c032845d0296 0x1eac3ba837d0cfe 0x198c2e587830f4e 0x1f2014c4b50cd6))))))) (q (q (q (q (q (q (w 0x1e22011c00f0046 0xa5c0c388330102 0xae23e86390216 0x22540a780bd004d) (w 0x1bbc58b854b078e 0xa5c626800510aa 0x12d433586630b96 0x2ac1e1802b0052)) (q (w 0x14ea002c6df095e 0x87c1f9833b081e 0x53c22e82d1057a 0x3fc03286e706fa) (w 0x19ac33186530b96 0x2ac1e18001096a 0x15742414027895e 0x3fc00086e3007e))) (q (q (w 0x284012402b801e 0x1b0c01586e3007e 0x96000800f08be 0x1c9a015c0a10929) (w 0x1c62016c7830166 0x1dea017c71f05ee 0xbc05980dd115a 0x5240438895005a)) (q (w 0x1b0c25a866b0b96 0x44011402d88be 0x5140e44011801e 0x2d74067802102d6) (w 0x1bbc0e2801908b2 0x94085829701fe 0x8e000800f09fe 0x112442a82f7162d)))) (q (q (q (w 0xb437a87dd068a 0x3fc37786ed003a 0xa5c000845f0d3e 0x176a00ec00f0216) (w 0xa41228027069a 0x141e1818707c6 0xa5c011801d0156 0x427f84af004a)) (q (w 0x16240800f0dbe 0x49a00ec00f0232 0x238c23f8079019a 0x740f280a101fe) (w 0x2002c005001e 0x1400480af0126 0x72c054800e800b 0x400780ff0006))) (q (q (w 0x2c1a001c005002e 0x54626817709fe 0x714010816b0386 0x11643c4824716ba) (w 0xc00c810b002e 0x5c00780ff0022 0x3a001c001000a 0x1c373401195d6)) (q (w 0x4403984ff0dea 0x4643728003004a 0xe0028017001e 0x19412682eb0025) (w 0xc0c22c8855019e 0x2a40024007802e 0x2a0c2d24011801e 0xd140d0800b124a))))) (q (q (q (q (w 0xe8c1d483110086 0x4c4d182c705d6 0x4406781d1086e 0x3fc00384b50ca6) (w 0xc0028017001e 0x310c00740058002 0xc002852e800f 0x2a0400740038dca)) (q (w 0x3c2dd8006800b 0xa002c0050006 0x27c61b40078a0a 0x29408087050e1a) (w 0x2c445381350db6 0x12bc30e8689092a 0x2428080cf08fa 0x5c01f86df000e))) (q (q (w 0x3c07f8001000a 0x103c234400b8006 0x1b9c33f83830786 0x5c00480af0056) (w 0x1c25a866b000a 0x13ec00780ff0016 0x1eb401040038006 0x1344598000800b)) (q (w 0x1a9c00d40078006 0x2e01c847c8013 0x134000872f0eb6 0x3e00180090662) (w 0x46001818f0b11 0x43308bfb0e11 0xc198804d0dbe 0x4e27c80090dc6)))) (q (q (q (w 0x2c382400f801e 0x2e00180010cc2 0xc00080390dd5 0x2c36f401588fa) (w 0x3c0018331009a 0x2635380090026 0x5c36f80d90029 0x28423f400b8012)) (q (w 0x2f6a004c0090016 0x29c02f818d0352 0x1b8c000800308fa 0x30c003400b8dbe) (w 0x3e54080078016 0x42009c0150dbd 0x2407f83e111b6 0x176a008c00b001e))) (q (q (w 0x4437187ad0c9e 0x3c0048c43132e 0x164a008c00b0002 0x170452786eb0f5a) (w 0x310c4cb86df0002 0x4400780090016 0x5ac00280008017 0x1c621899703b2)) (q (w 0x134004800100ca 0x16007800b0006 0x4527802b014d 0x4a003c505000a) (w 0xac0038005002e 0x240208007800a 0x23f405b400b800a 0x2bc305843302c2)))))) (q (q (q (w 0x40058a4f0c06 0x1400380cd022e 0x1e435a400b8012 0x1400380cd022e) (w 0x4dc1c7400f8012 0x15241e183d903aa 0x1b143798b390222 0x1bb41da812709aa)) (q (w 0x180c05081610dea 0x33428284ff149e 0x1724258882f007e 0xd84000800b098e) (w 0x1c08b86df001e 0x1400b80090006 0x180c05980308007 0x40058a4f0dce))) (q (q (w 0x1354006400b800a 0x7c18986ef00b2 0x120c0dd81510362 0x8b41178211167a) (w 0x7ec20786eb0266 0x1b7c00186f50016 0x12c4302861d105e 0x401f800f08fa)) (q (w 0x240038117002e 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h11 h31 h55 h59 h61 h72 h79 h92 h94 h95 h107 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1274,Z2320,Z3540⟩,⟨(R u65 Z449 65),(R u94 Z1539 94),Z2594,Z3765⟩,⟨(R u15 Z778 15),Z1887,(R u127 (R u119 Z2846 119) 127),Z3930⟩,⟨Z1051,(R u43 Z2080 43),(R Z3096 u59 59),Z4131⟩⟩,⟨⟨(R u65 Z129 65),(R u94 (R u82 Z1331 82) 94),Z2341,Z3586⟩,⟨Z604,(R (R Z1630 u30 30) u31 31),Z2655,Z3827⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u119 Z2886 119),Z3957⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),Z4161⟩⟩,⟨⟨(R u65 Z221 65),Z1399,Z2365,Z3635⟩,⟨Z637,(R u43 Z1766 43),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨Z952,(R u119 Z1987 119),(R (R Z2959 u123 123) u125 125),Z4050⟩,⟨Z1187,(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z3325,Z1187⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1473 u31 31) u61 61),Z2472,Z3721⟩,⟨(R Z695 u30 30),(R u98 Z1838 98),Z2768,(R (R Z3902 u8 8) u72 72)⟩,⟨(R u82 Z1000 82),Z2043,Z2994,Z4076⟩,⟨Z1236,Z2268,Z3467,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1283 u81 81),(R (R Z2326 u111 111) u125 125),Z3546⟩,⟨Z469,(R u94 Z1545 94),(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨(R u15 Z784 15),Z1898,(R u127 (R u119 Z2852 119) 127),Z3936⟩,⟨Z1064,Z2097,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4137⟩⟩,⟨⟨Z176,(R (R Z1363 u31 31) u59 59),Z2345,Z3594⟩,⟨(R Z615 u92 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2673 u50 50),Z3835⟩,⟨Z917,(R u98 Z1944 98),(R Z2911 u128 128),Z4024⟩,⟨Z1135,(R u98 Z2152 98),(R u63 Z3267 63),Z4166⟩⟩,⟨⟨(R u65 Z237 65),Z1406,Z2370,Z3668⟩,⟨Z651,(R (R Z1796 u97 97) u107 107),(R u119 Z2729 119),Z3876⟩,⟨(R Z965 u81 81),Z2014,Z2965,Z4059⟩,⟨Z1200,(R u43 Z2228 43),Z3335,Z1200⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1490,(R (R Z2484 u111 111) u128 128),Z3735⟩,⟨Z710,Z1850,(R Z2779 u50 50),(R (R Z3909 u8 8) u72 72)⟩,⟨(R Z1021 u92 92),(R Z2059 u72 72),Z3003,Z4105⟩,⟨Z1245,Z2276,Z3495,Z1245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1290 18),Z2330,Z3561⟩,⟨Z546,(R u94 Z1550 94),(R u119 Z2621 119),Z3803⟩,⟨Z815,(R Z1903 u97 97),Z2872,Z3944⟩,⟨(R Z1074 u81 81),(R (R Z2114 u97 97) u107 107),(R Z3198 u61 61),Z4153⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1381,Z2356,Z3614⟩,⟨(R u15 Z621 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2690,Z3848⟩,⟨Z934,Z1958,Z2932,Z4038⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3271 63),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z282,Z1413,Z2380,Z3684⟩,⟨Z663,(R u34 Z1801 34),(R Z2751 u125 125),Z3883⟩,⟨Z970,Z2025,Z2972,Z4063⟩,⟨Z1213,(R u43 Z2233 43),Z3385,Z1213⟩⟩,⟨⟨(R u1 Z423 1),(R u94 Z1529 94),Z2488,Z3749⟩,⟨Z719,Z1866,Z2795,(R (R Z3915 u8 8) u72 72)⟩,⟨Z1032,(R Z2063 u72 72),(R Z3016 u114 114),Z4111⟩,⟨(R Z1256 u17 17),Z2294,Z3505,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1311 u30 30),Z2335,Z3577⟩,⟨(R (R Z564 u79 79) u107 107),Z1623,Z2647,Z3813⟩,⟨(R (R Z824 u72 72) u79 79),(R u34 Z1916 34),(R Z2880 u55 55),Z3951⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3220,Z4157⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2361,Z3619⟩,⟨(R u15 Z631 15),(R u43 Z1754 43),(R Z2696 u114 114),Z3859⟩,⟨(R Z938 u17 17),(R (R Z1979 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨(R Z1176 u95 95),(R u43 Z2172 43),Z3317,(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z314 15),Z1464,(R Z2456 u47 47),Z3706⟩,⟨(R Z668 u79 79),(R u98 Z1827 98),Z2757,(R (R Z3895 u8 8) u72 72)⟩,⟨(R u18 Z983 18),(R Z2037 u8 8),(R Z2989 u50 50),Z4070⟩,⟨(R Z1231 u72 72),Z2262,Z3462,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z440 65),(R u94 Z1534 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3760⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z1877 u33 33),(R u127 (R u119 Z2837 119) 127),Z3923⟩,⟨Z1043,Z2070,Z3087,Z4127⟩,⟨Z1264,(R (R Z2302 u47 47) u61 61),Z3525,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,(R (R Z2323 u111 111) u125 125),Z3542⟩,⟨(R u65 Z450 65),(R u94 Z1540 94),Z2597,Z3771⟩,⟨(R u15 Z780 15),Z1888,(R u127 (R u119 Z2847 119) 127),Z3931⟩,⟨Z1058,Z2083,Z3111,Z4132⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1332 82) 94),Z2342,Z3589⟩,⟨Z609,(R Z1631 u31 31),Z2656,Z3829⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u119 Z2888 119),Z3958⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2145 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4162⟩⟩,⟨⟨(R u65 Z227 65),Z1400,Z2367,Z3639⟩,⟨Z638,Z1779,(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨Z960,(R Z2006 u111 111),(R (R Z2960 u123 123) u125 125),Z4053⟩,⟨Z1189,Z2223,Z3327,Z1189⟩⟩,⟨⟨Z319,(R u94 Z1478 94),Z2474,Z3722⟩,⟨Z698,(R u98 Z1839 98),Z2769,(R (R Z3903 u8 8) u72 72)⟩,⟨(R u82 Z1008 82),Z2045,Z2995,Z4077⟩,⟨Z1239,Z2269,Z3488,Z1239⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1285 u81 81),(R Z2327 u125 125),Z3553⟩,⟨Z498,(R u94 Z1546 94),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R u15 Z787 15),(R Z1899 u97 97),(R u119 Z2855 119),Z3937⟩,⟨Z1069,Z2109,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4138⟩⟩,⟨⟨Z187,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2348,Z3595⟩,⟨(R Z616 u92 92),(R u98 Z1735 98),Z2678,Z3837⟩,⟨Z922,(R u98 Z1948 98),Z2912,Z4032⟩,⟨Z1141,(R u98 Z2154 98),(R u63 Z3268 63),Z4167⟩⟩,⟨⟨(R u65 Z238 65),Z1407,Z2371,Z3670⟩,⟨Z652,(R (R Z1798 u97 97) u107 107),(R u119 Z2730 119),Z3880⟩,⟨(R Z966 u81 81),Z2016,Z2966,Z4060⟩,⟨(R Z1205 u8 8),(R u43 Z2229 43),Z3337,(R Z1205 u8 8)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3739⟩,⟨(R u94 Z713 94),Z1852,Z2781,(R (R Z3912 u8 8) u72 72)⟩,⟨Z1023,(R Z2060 u72 72),Z3004,Z4108⟩,⟨Z1247,Z2281,Z3496,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1297 18),Z2331,Z3564⟩,⟨(R (R Z560 u79 79) u107 107),(R u94 Z1551 94),(R u119 Z2627 119),Z3806⟩,⟨Z816,(R u34 Z1906 34),Z2874,Z3945⟩,⟨(R u18 Z1077 18),(R (R Z2116 u97 97) u107 107),(R (R Z3199 u30 30) u61 61),Z4154⟩⟩,⟨⟨Z194,(R (R Z1388 u92 92) u95 95),Z2357,Z3615⟩,⟨(R u15 Z622 15),Z1746,Z2691,Z3849⟩,⟨Z935,Z1962,(R (R Z2933 u59 59) u61 61),Z4040⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),(R u63 Z3272 63),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1418,Z2381,Z3686⟩,⟨Z664,(R u34 Z1802 34),Z2753,Z3884⟩,⟨(R u18 Z971 18),Z2028,Z2977,Z4064⟩,⟨Z1217,Z2235,Z3445,Z1217⟩⟩,⟨⟨(R u1 Z424 1),(R u94 Z1530 94),Z2499,Z3756⟩,⟨(R u15 Z726 15),Z1867,(R Z2802 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨Z1037,Z2064,(R Z3017 u114 114),Z4112⟩,⟨(R Z1259 u17 17),(R (R Z2297 u47 47) u61 61),Z3517,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 (R u82 Z1319 82) 94),Z2337,Z3578⟩,⟨Z565,(R (R Z1627 u30 30) u31 31),Z2652,Z3817⟩,⟨(R (R Z825 u72 72) u79 79),(R u34 Z1918 34),(R Z2881 u55 55),Z3952⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2125 34),(R u94 Z3221 94),Z4158⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),Z2362,Z3620⟩,⟨(R u15 Z632 15),(R u43 Z1763 43),Z2700,Z3860⟩,⟨(R Z940 u17 17),(R (R Z1982 u47 47) u55 55),Z2947,Z4046⟩,⟨Z1182,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3318,Z1182⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2458 u47 47),Z3716⟩,⟨Z671,(R u98 Z1828 98),Z2761,(R (R Z3896 u8 8) u72 72)⟩,⟨(R u18 Z985 18),Z2039,(R Z2990 u50 50),Z4073⟩,⟨(R Z1232 u72 72),Z2265,Z3463,(R Z1232 u72 72)⟩⟩,⟨⟨(R u65 Z443 65),(R u94 Z1535 94),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3762⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),Z1880,(R u127 (R u119 Z2840 119) 127),Z3924⟩,⟨(R Z1044 u17 17),Z2074,(R Z3092 u59 59),Z4128⟩,⟨Z1265,Z2307,Z3536,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R Z2324 u111 111),Z3543⟩,⟨(R u65 Z452 65),(R u94 Z1541 94),Z2598,Z3773⟩,⟨(R u15 Z781 15),Z1892,(R u127 (R u119 Z2849 119) 127),Z3934⟩,⟨Z1059,(R Z2089 u33 33),(R (R Z3118 u123 123) u128 128),Z4135⟩⟩,⟨⟨Z139,Z1341,Z2343,Z3591⟩,⟨(R Z612 u92 92),(R u94 Z1646 94),Z2664,Z3830⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u119 Z2891 119),Z3959⟩,⟨Z1129,(R u98 Z2148 98),(R u63 Z3265 63),Z4163⟩⟩,⟨⟨(R u65 Z231 65),Z1401,Z2368,Z3641⟩,⟨Z643,(R (R Z1793 u97 97) u107 107),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨Z961,Z2011,(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨Z1191,(R u43 Z2224 43),Z3328,Z1191⟩⟩,⟨⟨(R u15 Z320 15),(R u94 Z1479 94),Z2479,Z3724⟩,⟨(R u94 Z700 94),(R u98 Z1840 98),(R Z2776 u50 50),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u82 Z1009 82),Z2051,Z2997,Z4078⟩,⟨Z1241,(R Z2271 u107 107),Z3489,Z1241⟩⟩⟩,⟨⟨⟨Z88,(R Z1286 u81 81),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨(R Z510 u66 66),(R u94 Z1548 94),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z789,(R Z1900 u97 97),Z2859,Z3938⟩,⟨(R Z1070 u81 81),(R (R Z2111 u97 97) u107 107),Z3177,Z4139⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2351,Z3596⟩,⟨(R Z617 u92 92),(R u98 Z1736 98),Z2681,Z3842⟩,⟨Z924,(R u98 Z1949 98),Z2921,Z4034⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),(R u63 Z3269 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1410,Z2378,Z3680⟩,⟨Z653,Z1799,Z2736,Z3881⟩,⟨(R Z967 u81 81),Z2017,Z2969,Z4061⟩,⟨(R Z1208 u8 8),(R u43 Z2230 43),Z3339,(R Z1208 u8 8)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u94 Z1527 94),(R (R Z2486 u111 111) u128 128),Z3741⟩,⟨(R u94 Z714 94),Z1854,Z2787,(R (R Z3913 u8 8) u72 72)⟩,⟨Z1025,(R Z2061 u72 72),Z3007,Z4109⟩,⟨Z1248,Z2283,Z3498,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1302 18),Z2332,Z3574⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1552 94),(R u119 Z2633 119),Z3808⟩,⟨Z819,(R u34 Z1910 34),Z2875,Z3946⟩,⟨(R u18 Z1083 18),Z2117,(R (R Z3200 u30 30) u61 61),Z4155⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2358,Z3617⟩,⟨Z628,(R u43 Z1751 43),Z2692,Z3854⟩,⟨Z936,Z1965,(R (R Z2934 u59 59) u61 61),Z4041⟩,⟨(R u119 Z1159 119),(R u98 Z2163 98),(R u63 Z3273 63),(R u119 Z1159 119)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1420,Z2435,Z3691⟩,⟨(R Z665 u79 79),(R u34 Z1810 34),Z2755,Z3885⟩,⟨(R u18 Z972 18),(R Z2033 u8 8),Z2978,Z4067⟩,⟨Z1223,Z2240,Z3456,Z1223⟩⟩,⟨⟨(R u1 Z426 1),(R u94 Z1532 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3758⟩,⟨(R (R u15 (R Z746 u11 11) 15) u47 47),Z1868,(R Z2804 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨Z1038,(R u43 Z2065 43),Z3071,Z4113⟩,⟨(R Z1260 u17 17),(R (R Z2299 u47 47) u61 61),Z3521,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1322 82),Z2338,Z3579⟩,⟨Z595,(R (R Z1628 u30 30) u31 31),Z2653,Z3823⟩,⟨(R (R Z827 u72 72) u79 79),(R u34 Z1922 34),(R Z2883 u55 55),Z3955⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u34 Z2128 34),(R u94 Z3222 94),Z4159⟩⟩,⟨⟨(R u1 Z212 1),Z1395,Z2363,Z3632⟩,⟨(R u15 Z633 15),(R u43 Z1764 43),Z2710,Z3861⟩,⟨Z948,(R (R Z1983 u47 47) u55 55),Z2948,Z4048⟩,⟨Z1184,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3319,Z1184⟩⟩,⟨⟨Z316,(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2459 u47 47),Z3718⟩,⟨Z675,(R u98 Z1836 98),Z2762,(R (R Z3900 u8 8) u72 72)⟩,⟨(R u82 Z997 82),Z2040,(R Z2991 u50 50),Z4074⟩,⟨(R Z1233 u72 72),Z2266,Z3464,(R Z1233 u72 72)⟩⟩,⟨⟨(R u65 Z446 65),(R u94 Z1536 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),Z1882,(R u127 (R u119 Z2841 119) 127),Z3925⟩,⟨(R Z1046 u17 17),(R u43 Z2076 43),(R Z3093 u59 59),Z4129⟩,⟨Z1268,Z2309,Z3538,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),(R (R Z2325 u111 111) u125 125),Z3545⟩,⟨Z455,(R u94 Z1542 94),Z2610,Z3774⟩,⟨(R u15 Z783 15),Z1893,(R u127 (R u119 Z2850 119) 127),Z3935⟩,⟨Z1063,Z2096,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4136⟩⟩,⟨⟨Z175,Z1343,Z2344,Z3593⟩,⟨(R Z614 u92 92),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2665,Z3833⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),Z2901,Z3960⟩,⟨Z1132,(R u98 Z2151 98),(R u63 Z3266 63),Z4164⟩⟩,⟨⟨(R u65 Z233 65),Z1404,Z2369,Z3661⟩,⟨Z650,(R (R Z1794 u97 97) u107 107),(R u119 Z2727 119),Z3875⟩,⟨Z963,Z2013,(R (R Z2964 u123 123) u125 125),Z4056⟩,⟨Z1197,(R u43 Z2226 43),Z3333,Z1197⟩⟩,⟨⟨(R Z323 u8 8),(R u94 Z1481 94),(R (R Z2482 u111 111) u128 128),Z3733⟩,⟨(R u94 Z703 94),(R u98 Z1841 98),(R Z2778 u50 50),(R (R Z3908 u8 8) u72 72)⟩,⟨(R u82 Z1012 82),Z2054,Z2998,Z4104⟩,⟨Z1242,(R Z2273 u107 107),Z3491,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1288,Z2329,Z3560⟩,⟨Z541,(R u94 Z1549 94),(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨Z796,(R Z1901 u97 97),Z2870,Z3939⟩,⟨(R Z1072 u81 81),(R (R Z2112 u97 97) u107 107),Z3194,Z4140⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2354,Z3613⟩,⟨Z618,(R u98 Z1739 98),Z2682,Z3847⟩,⟨Z926,Z1955,Z2922,Z4035⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),(R u63 Z3270 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1412,Z2379,Z3683⟩,⟨Z654,(R u34 Z1800 34),(R u119 Z2739 119),Z3882⟩,⟨(R Z969 u81 81),Z2019,Z2971,Z4062⟩,⟨Z1210,(R u43 Z2231 43),Z3341,Z1210⟩⟩,⟨⟨Z406,(R u94 Z1528 94),(R Z2487 u128 128),Z3745⟩,⟨(R u94 Z716 94),Z1855,Z2793,(R (R Z3914 u8 8) u72 72)⟩,⟨Z1027,(R Z2062 u72 72),(R Z3015 u114 114),Z4110⟩,⟨Z1251,Z2285,Z3500,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1303 18),Z2333,Z3575⟩,⟨(R (R Z563 u79 79) u107 107),Z1606,(R Z2644 u123 123),Z3810⟩,⟨Z822,(R u34 Z1911 34),Z2878,Z3949⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),(R (R Z3201 u30 30) u61 61),Z4156⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2359,Z3618⟩,⟨(R u15 Z630 15),Z1752,Z2693,Z3858⟩,⟨Z937,Z1971,(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u119 Z1162 119),Z2166,(R u63 Z3274 63),(R u119 Z1162 119)⟩⟩,⟨⟨Z300,Z1447,Z2446,Z3692⟩,⟨(R Z667 u79 79),(R u34 Z1811 34),Z2756,Z3886⟩,⟨(R u18 Z981 18),(R Z2034 u8 8),Z2981,Z4069⟩,⟨Z1226,Z2261,Z3460,Z1226⟩⟩,⟨⟨(R u65 Z434 65),(R u94 Z1533 94),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3759⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),Z1872,(R u127 (R u119 Z2834 119) 127),Z3918⟩,⟨Z1039,(R u43 Z2067 43),Z3086,Z4124⟩,⟨Z1262,(R (R Z2300 u47 47) u61 61),Z3524,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1323 82),Z2339,Z3582⟩,⟨Z598,(R (R Z1629 u30 30) u31 31),Z2654,Z3826⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1932 98),(R Z2884 u55 55),Z3956⟩,⟨(R u82 Z1115 82),(R u34 Z2132 34),(R u94 Z3223 94),Z4160⟩⟩,⟨⟨(R u1 Z213 1),Z1398,Z2364,Z3633⟩,⟨(R u15 Z634 15),Z1765,(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨Z951,(R (R Z1984 u47 47) u55 55),Z2958,Z4049⟩,⟨Z1186,(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3321,Z1186⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2460 u47 47),Z3719⟩,⟨(R Z694 u30 30),(R u98 Z1837 98),Z2767,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u82 Z999 82),Z2042,Z2992,Z4075⟩,⟨Z1235,Z2267,Z3465,Z1235⟩⟩,⟨⟨(R u65 Z447 65),(R u94 Z1538 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3764⟩,⟨Z777,Z1886,(R u127 (R u119 Z2843 119) 127),Z3928⟩,⟨(R Z1048 u17 17),(R u43 Z2077 43),(R Z3094 u59 59),Z4130⟩,⟨Z1273,Z2311,Z3539,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
