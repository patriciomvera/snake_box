import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360112928808026126) (lf 53332287348809) (lf 3408207)) (node (lf 3154239499) (lf 66524279136281) (lf 958565) (lf 9664053264)) (node (lf 1253401) (lf 12953551008) (lf 136905641320661) (lf 12215148598)) (node (lf 827445) (lf 15906611405) (lf 3244315) (lf 133053792796736))) (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 1117012018962530504) (lf 3318163)) (node (lf 1543675923) (lf 1414163272302936090) (lf 16712016073) (lf 100065759117336)) (node (lf 32437539397651) (lf 1876173) (lf 1693419988130267192) (lf 16241279011)) (node (lf 56628003266567) (lf 53331750363153) (lf 3260709) (lf 136353804124246))) (node (node (lf 1006739467) (lf 4094074931) (lf 53332555702301) (lf 3391851)) (node (lf 10182981059645284720658) (lf 68723570860077) (lf 16980484301) (lf 10469359644)) (node (lf 10478164998020038606860) (lf 7047094345) (lf 1711436585126035516) (lf 16643981358)) (node (lf 15637749897) (lf 16309182611) (lf 3162419) (lf 16644874360))) (node (node (lf 9887797121270329483274) (lf 1396146674501828646) (lf 778271) (lf 3449251)) (node (lf 30238650327047) (lf 139100906021021) (lf 134156727894226) (lf 12214255646)) (node (lf 106113677893785) (lf 13758980235) (lf 3285391) (lf 117660227125306)) (node (lf 4094009387) (lf 16443482325) (lf 3522875) (lf 4094009387)))) (node (node (node (lf 1335431) (lf 35737416622097) (lf 66526963769429) (lf 3162451)) (node (lf 3154370575) (lf 66524816023593) (lf 2007269) (lf 9664462864)) (node (lf 119307280507017) (lf 1581216) (lf 139104933028053) (lf 12886237248)) (node (lf 1482921) (lf 5436432399) (lf 3440925) (lf 786499))) (node (node (lf 11208417415) (lf 133602945179827) (lf 1117012018828214424) (lf 3490145)) (node (lf 3422773267) (lf 103366643826842) (lf 59930565173291) (lf 117657945423896)) (node (lf 10404098780955983101962) (lf 6912811079) (lf 136905574121688) (lf 16912449571)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 3211559) (lf 835680))) (node (node (lf 2885902347) (lf 7852204085) (lf 14832803997) (lf 3309933)) (node (lf 954862087250813074) (lf 68723839311917) (lf 1941737) (lf 117658213859356)) (node (lf 121508719730837) (lf 15638012103) (lf 139104127525053) (lf 12214362166)) (node (lf 58827026571307) (lf 6241820755) (lf 3359031) (lf 16241279078))) (node (node (lf 95118293082253) (lf 100617327796375) (lf 1585320401457348688) (lf 3391869)) (node (lf 84023517438318590189256710) (lf 139101174472861) (lf 2007157) (lf 14362001438)) (node (lf 105563922071704) (lf 6241755211) (lf 3449251) (lf 12483084346)) (node (lf 7315267629) (lf 48934106488855) (lf 3440961) (lf 7315267629)))) (node (node (node (lf 89070240874630) (lf 32439284441139) (lf 66526963769369) (lf 3359063)) (node (lf 79724190736521) (lf 94300641436780481642561560) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 972865490711134356) (lf 811075) (lf 9298262528114529304756) (lf 786467)) (node (lf 1876149) (lf 1504253957957566478) (lf 3408159) (lf 16241279043))) (node (node (lf 92919001325703) (lf 133603213631667) (lf 14765670602) (lf 3342691)) (node (lf 14161191059) (lf 1548349) (lf 1630362445917274154) (lf 10201382936)) (node (lf 102814874558603) (lf 6912794631) (lf 136905574121688) (lf 548910)) (node (lf 3288670247) (lf 12470386349580669698066) (lf 3309867) (lf 16912449632))) (node (node (lf 11476770955) (lf 16443154611) (lf 139103053717661) (lf 3391859)) (node (lf 30238247673875) (lf 106115557187765) (lf 15839592656) (lf 10469818396)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 139104060407996) (lf 15369420854)) (node (lf 58827026554891) (lf 5973385237) (lf 3522871) (lf 16643981418))) (node (node (lf 1171471) (lf 12282282134) (lf 106993846205060452603936802) (lf 3408255)) (node (lf 100615582834823) (lf 9298010295745849426076) (lf 68727329415253) (lf 835614)) (node (lf 352291) (lf 5436448781) (lf 3383707) (lf 138550948364346)) (node (lf 1062952877763674252) (lf 12617996332616565440534) (lf 3195205) (lf 1062952877763674252)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 119311441666201) (lf 3244381)) (node (lf 936828446616682632) (lf 33539064422427) (lf 66527500755017) (lf 10200793112)) (node (lf 1269787) (lf 1679561) (lf 66528306077753) (lf 835619)) (node (lf 56628003282983) (lf 6510223437) (lf 3522847) (lf 15369683030))) (node (node (lf 110512261243017) (lf 8929043885775664726162) (lf 1810525) (lf 3178857)) (node (lf 12013756563) (lf 68723839311931) (lf 68726792478765) (lf 138548666662936)) (node (lf 12550627467) (lf 5436416071) (lf 68727329235005) (lf 1876014)) (node (lf 7046832169) (lf 16309199059) (lf 3506479) (lf 1876074))) (node (node (lf 11476885643) (lf 31339772796967) (lf 794719) (lf 3342709)) (node (lf 47832447000599) (lf 103916399665309) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 1288081172555055118) (lf 1663051) (lf 3187075) (lf 136351656640566)) (node (lf 102815948431499) (lf 14832804051) (lf 3359035) (lf 138555109113976))) (node (node (lf 2080514063) (lf 35737953558569) (lf 1876069) (lf 3539327)) (node (lf 118209782145159) (lf 1441187618913452080) (lf 112434528969722038816768052) (lf 16912449566)) (node (lf 1400995) (lf 14832738507) (lf 3277077) (lf 12885729344)) (node (lf 25841409253391) (lf 118761685827734) (lf 3342661) (lf 25841409253391))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622125) (lf 66526963769431) (lf 3457359)) (node (lf 25840603750407) (lf 35737953542169) (lf 1876195) (lf 100065222246416)) (node (lf 48932092846089) (lf 1581244) (lf 136905641320629) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 14832738445) (lf 3293467) (lf 136352327729216))) (node (node (lf 10134610055) (lf 92487031301390908245950482) (lf 977398781112287384) (lf 3375457)) (node (lf 1812127763) (lf 1414162721943142426) (lf 16712016041) (lf 102264782405656)) (node (lf 32437539397643) (lf 1876181) (lf 1693419988130136120) (lf 16241680498)) (node (lf 56628540137479) (lf 14027432081) (lf 3309861) (lf 138552827412566))) (node (node (lf 1812062219) (lf 7852171315) (lf 68725987057693) (lf 3457387)) (node (lf 86321931657363) (lf 68723570860061) (lf 16980484269) (lf 100066027552796)) (node (lf 10478164998020038557708) (lf 7047159881) (lf 139104664527069) (lf 16912449582)) (node (lf 127554691580040) (lf 1089988771796639890) (lf 3277107) (lf 16912449637))) (node (node (lf 86321394720907) (lf 1396146674501828630) (lf 53332555800657) (lf 3187075)) (node (lf 47830836371463) (lf 139101174472885) (lf 134156727894194) (lf 12482723870)) (node (lf 106113677893777) (lf 13691871370) (lf 3293443) (lf 12483035194)) (node (lf 7315234859) (lf 14832803989) (lf 3277117) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 11215841098488869093392) (lf 53332287332377) (lf 3277139)) (node (lf 9597698182) (lf 66524816023577) (lf 57731273482311) (lf 15369109520)) (node (lf 119307817394325) (lf 581699) (lf 139104933028021) (lf 1335363)) (node (lf 1876137) (lf 5436399631) (lf 3490077) (lf 1876035))) (node (node (lf 13355901063) (lf 102816485367955) (lf 14832787659) (lf 3514795)) (node (lf 5570256915) (lf 103366643761306) (lf 58830516477995) (lf 10201333784)) (node (lf 10404224881745549475850) (lf 56630687899719) (lf 16712106216) (lf 16912769148)) (node (lf 100616656707719) (lf 63227757764691) (lf 3309863) (lf 868448))) (node (node (lf 5033385995) (lf 7852236853) (lf 16980353229) (lf 3342701)) (node (lf 954862087519248530) (lf 68723839311901) (lf 1941713) (lf 10469769244)) (node (lf 6936696433977169445004) (lf 13490512009) (lf 139104597410012) (lf 117659958689846)) (node (lf 58827831877675) (lf 7852433491) (lf 3424567) (lf 16643981414))) (node (node (lf 112710479126669) (lf 100617260679318) (lf 1585320401457315920) (lf 3416479)) (node (lf 84023517546404981246148614) (lf 139100905971869) (lf 68727597867123) (lf 786462)) (node (lf 105563922071696) (lf 7315497035) (lf 3482023) (lf 12483117114)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3522881) (lf 7315365933)))) (node (node (node (lf 1105927) (lf 63225610018867) (lf 136903762043093) (lf 3424599)) (node (lf 114908697059469) (lf 1531963) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 972861642219094152) (lf 696397) (lf 9298276040562678857908) (lf 1335392)) (node (lf 1026919682631073954) (lf 1504253957957533710) (lf 3440927) (lf 16643981379))) (node (node (lf 92919001391241) (lf 133602945163411) (lf 14765670554) (lf 3424615)) (node (lf 10403111059) (lf 35738222026805) (lf 1630361895557480490) (lf 10201415704)) (node (lf 10537361547) (lf 118210990497927) (lf 2072701) (lf 14362001454)) (node (lf 3825541159) (lf 12470512450370236071954) (lf 3359023) (lf 835685))) (node (node (lf 13624254603) (lf 12685058197) (lf 139103053652125) (lf 3424627)) (node (lf 17044108140551) (lf 106115557187757) (lf 1990771) (lf 10469851164)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 1139544861982818492) (lf 12214648886)) (node (lf 58827831861259) (lf 7852499029) (lf 3178809) (lf 16912449642))) (node (node (lf 17043571204103) (lf 100617260679318) (lf 106994141352965631956762658) (lf 3441023)) (node (lf 118207768879239) (lf 9298023808193998979228) (lf 68727329415221) (lf 868382)) (node (lf 417827) (lf 7315628109) (lf 3178765) (lf 12885450816)) (node (lf 26941189349415) (lf 119311441748119) (lf 3227973) (lf 26941189349415)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 136903762043033) (lf 3277149)) (node (lf 936836693155233932) (lf 32439015923739) (lf 66527500754985) (lf 10200834072)) (node (lf 17044376608787) (lf 1745097) (lf 66528305946681) (lf 1335398)) (node (lf 56628540153895) (lf 6510223433) (lf 3178789) (lf 14362132566))) (node (node (lf 900803498022609030) (lf 8929061900174174208146) (lf 68725987057749) (lf 3211625)) (node (lf 14161240211) (lf 33539064504349) (lf 59930564993069) (lf 10469228572)) (node (lf 837755303000948874) (lf 5973286983) (lf 1711436585663037532) (lf 835630)) (node (lf 7046897705) (lf 16309215443) (lf 3522863) (lf 16241279077))) (node (node (lf 13624369291) (lf 31339772796951) (lf 6510338079) (lf 3252619)) (node (lf 30238650327059) (lf 139100906021045) (lf 1666395641519685682) (lf 286750)) (node (lf 1288081172555022350) (lf 7181279307) (lf 3195139) (lf 138550679928886)) (node (lf 94569476931722) (lf 16443416787) (lf 3391803) (lf 94569476931722))) (node (node (lf 3154255887) (lf 35737953558553) (lf 827491) (lf 83572547584016)) (node (lf 819738705199775878) (lf 175926223011896) (lf 112434676543674628493180980) (lf 376867)) (node (lf 1466531) (lf 15906480331) (lf 3326229) (lf 15369502784)) (node (lf 1360113478899417126) (lf 118211594469526) (lf 3244363) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 26941189365777) (lf 53332287348761) (lf 3490127)) (node (lf 2080497671) (lf 66524816023605) (lf 1908965) (lf 102264245534736)) (node (lf 84122774184073) (lf 12953551008) (lf 139104664576213) (lf 12483584058)) (node (lf 1384611) (lf 8707854109071898132620) (lf 3326235) (lf 138551351017536))) (node (node (lf 11208351879) (lf 92487031319405306755432466) (lf 1117012018962530456) (lf 3408225)) (node (lf 3422740499) (lf 103916399648923) (lf 15638012073) (lf 105563317338136)) (node (lf 32437673615379) (lf 125358554317000) (lf 1693419987324829752) (lf 16643981347)) (node (lf 88858040197222780681601030) (lf 14027399313) (lf 3326245) (lf 827488))) (node (node (lf 2885804043) (lf 4094107701) (lf 12839492372788570325020) (lf 3178861)) (node (lf 99516339658901) (lf 35738221977629) (lf 15906480301) (lf 102265050841116)) (node (lf 103914654638235) (lf 14027399367) (lf 139104664527037) (lf 102266795671606)) (node (lf 1400875) (lf 1744981) (lf 3309875) (lf 16913309820))) (node (node (lf 112709673787531) (lf 1396146674501730326) (lf 12986944728738600517712) (lf 3219847)) (node (lf 47832447049751) (lf 106115557073053) (lf 134156727763122) (lf 12885426206)) (node (lf 106113677861009) (lf 1679437) (lf 3326211) (lf 12483076154)) (node (lf 4094042157) (lf 1761367) (lf 3350935) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 11215908654132547092496) (lf 66526963769417) (lf 3293523)) (node (lf 1187857) (lf 94298575369917379513745432) (lf 57731273482279) (lf 9664512016)) (node (lf 119307280490633) (lf 614467) (lf 9298276040563618513076) (lf 14362001443)) (node (lf 1482925) (lf 5033746447) (lf 3522845) (lf 835651))) (node (node (lf 13356032135) (lf 133603213615283) (lf 14832787611) (lf 3539297)) (node (lf 5570453523) (lf 846779546229620890) (lf 1630362445917470794) (lf 10201374744)) (node (lf 102814874558611) (lf 6912925767) (lf 16712106200) (lf 12214255662)) (node (lf 92370185240710) (lf 63227623530515) (lf 3326247) (lf 16241279072))) (node (node (lf 5033517067) (lf 12685058227) (lf 14832738461) (lf 3285391)) (node (lf 1237015) (lf 68723570745373) (lf 1908945) (lf 10469810204)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 139104597409980) (lf 12214599734)) (node (lf 32438747488267) (lf 6241853525) (lf 3473719) (lf 16912449638))) (node (node (lf 112711552868493) (lf 12282380454) (lf 1859683) (lf 3359103)) (node (lf 100615582834835) (lf 139100905906333) (lf 66528306159701) (lf 827422)) (node (lf 1335331) (lf 6241787981) (lf 3514795) (lf 133053390143546)) (node (lf 12684992683) (lf 12617996333166656897046) (lf 3547567) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 63225878454323) (lf 119311441764505) (lf 3490135)) (node (lf 720655664502898824) (lf 33539064487979) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 972865490711134344) (lf 827477) (lf 2039929) (lf 1876003)) (node (lf 1368103) (lf 1504253957554880526) (lf 3473695) (lf 14362083414))) (node (node (lf 110511187435657) (lf 133603213598867) (lf 14765605018) (lf 3457383)) (node (lf 12013723795) (lf 35738222026797) (lf 1941613) (lf 133051108442136)) (node (lf 12550643867) (lf 13423403142) (lf 68727329366109) (lf 786478)) (node (lf 7046766631) (lf 14430150867) (lf 3408175) (lf 1876070))) (node (node (lf 11476787339) (lf 16443220149) (lf 1135028616360984732) (lf 3277173)) (node (lf 30238650343447) (lf 106115557187741) (lf 64329148555315) (lf 133051376877596)) (node (lf 17044242358287) (lf 15638012041) (lf 3129438) (lf 12214681654)) (node (lf 90068884478223274941366282) (lf 7852433429) (lf 3211577) (lf 136355683172466))) (node (node (lf 1140973575) (lf 35737953558581) (lf 106994141370980030466244642) (lf 3473791)) (node (lf 118209782161559) (lf 1581121) (lf 68727597867061) (lf 16241279006)) (node (lf 811043) (lf 7315496973) (lf 3490065) (lf 117660629778496)) (node (lf 26941189349391) (lf 118761685926086) (lf 3260741) (lf 26941189349391)))) (node (node (node (lf 4764917767) (lf 63225610002451) (lf 136903762026649) (lf 3293533)) (node (lf 936836693155233928) (lf 1414163272303001642) (lf 13282128667113555558440) (lf 10939990040)) (node (lf 17044376608779) (lf 1876169) (lf 66527500640313) (lf 868387)) (node (lf 30239724199943) (lf 6510223377) (lf 3195173) (lf 14362165334))) (node (node (lf 900812294652502150) (lf 1482805) (lf 53332555767837) (lf 3309929)) (node (lf 14161436819) (lf 68723570860085) (lf 13429720636300764741676) (lf 10469269532)) (node (lf 1286173) (lf 7047028807) (lf 1711436585663037500) (lf 868398)) (node (lf 11342766217) (lf 14430134419) (lf 3178801) (lf 16242221170))) (node (node (lf 13624500363) (lf 31339772698647) (lf 778327) (lf 3375481)) (node (lf 47830836371475) (lf 103916399599773) (lf 1666395090623021106) (lf 1335326)) (node (lf 10551960965571011592206) (lf 7181262859) (lf 3227907) (lf 105565599039546)) (node (lf 1417261) (lf 14832836821) (lf 3473723) (lf 1417261))) (node (node (lf 25840603750411) (lf 66524816023607) (lf 860261) (lf 85771570872336)) (node (lf 963853893275631750) (lf 175926223011888) (lf 112434676557187076642734132) (lf 1335342)) (node (lf 1859747) (lf 13758980237) (lf 3162391) (lf 12885737536)) (node (lf 1360113478899417102) (lf 1777753) (lf 3342667) (lf 1360113478899417102))))) (node (node (node (node (lf 1204359) (lf 35737416622121) (lf 66526426882073) (lf 3539279)) (node (lf 3154239495) (lf 35737953443865) (lf 1941733) (lf 117657408552976)) (node (lf 119307817394327) (lf 12953551008) (lf 139104664576181) (lf 12885426211)) (node (lf 1417385) (lf 5436432455) (lf 3391773) (lf 14362001475))) (node (node (lf 13355835527) (lf 102816619602099) (lf 1117012018962432152) (lf 3440993)) (node (lf 5570224147) (lf 103366643826858) (lf 59930565173323) (lf 10201096216)) (node (lf 32437673615371) (lf 1630279) (lf 136905641238745) (lf 16644333688)) (node (lf 88859811084653856798556166) (lf 114912656949392) (lf 3162407) (lf 1876064))) (node (node (lf 5033287691) (lf 3825639445) (lf 16980353237) (lf 3244397)) (node (lf 117108525703317) (lf 68723839311925) (lf 1135037413527748780) (lf 105563585773596)) (node (lf 121508719763613) (lf 14564270279) (lf 139104664395965) (lf 105565330604086)) (node (lf 32438747504683) (lf 5973385299) (lf 3326259) (lf 868454))) (node (node (lf 112711552835723) (lf 1396146124410372118) (lf 1585320401457348696) (lf 3375485)) (node (lf 47832446984199) (lf 139101174472877) (lf 133605831098546) (lf 548894)) (node (lf 88521156264080) (lf 5436448843) (lf 3350935) (lf 15369453626)) (node (lf 3288702989) (lf 48934106587159) (lf 3375425) (lf 3288702989)))) (node (node (node (lf 1335443) (lf 1466419) (lf 53332287234073) (lf 3342675)) (node (lf 10035389090457605750792) (lf 94300641405253634983526424) (lf 1612345848116297798) (lf 9664544784)) (node (lf 720660063086346376) (lf 680003) (lf 9150688575524852891828) (lf 14362632278)) (node (lf 1876141) (lf 1504253957957566534) (lf 3359007) (lf 868419))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 14161633435) (lf 3162467)) (node (lf 12013707411) (lf 102816283967642) (lf 1630362445917470762) (lf 15369175064)) (node (lf 10537361555) (lf 5839052807) (lf 16712007896) (lf 12885426222)) (node (lf 1384489) (lf 63227757748243) (lf 3162411) (lf 16643981408))) (node (node (lf 9597722763) (lf 12148170901) (lf 16980353181) (lf 3482023)) (node (lf 17044108140563) (lf 95509714816837451367415836) (lf 15906709713) (lf 15369207836)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 139104597278908) (lf 12214640694)) (node (lf 58827831894059) (lf 7852466261) (lf 3506487) (lf 16241279082))) (node (node (lf 112711552966797) (lf 12282380438) (lf 63229100089443) (lf 3383707)) (node (lf 118207768879251) (lf 7084401006900703232156) (lf 66528306159669) (lf 1875998)) (node (lf 319523) (lf 7315529805) (lf 3547567) (lf 136351925076026)) (node (lf 15906349229) (lf 12617996333166656798742) (lf 3178821) (lf 15906349229)))) (node (node (node (lf 2617368583) (lf 63225475784723) (lf 136903762043081) (lf 3178845)) (node (lf 7674566190327676371080) (lf 33539064487963) (lf 1908841) (lf 85772107743256)) (node (lf 972865490711117960) (lf 11953940565911115726914) (lf 66528306077785) (lf 1335397)) (node (lf 30239724216359) (lf 1712209) (lf 3490079) (lf 14362124374))) (node (node (lf 110512261177481) (lf 6863008549520194945170) (lf 14094516378) (lf 3506535)) (node (lf 14161207443) (lf 35738222026781) (lf 68726792478797) (lf 136349643374616)) (node (lf 12550627475) (lf 1646665) (lf 68727329366077) (lf 827438)) (node (lf 3825606697) (lf 133605092925651) (lf 3457327) (lf 868453))) (node (node (lf 13624270987) (lf 1499191) (lf 6510338135) (lf 3309941)) (node (lf 47830836387863) (lf 139101174472891) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 1288081172555055126) (lf 8560262142083443769480) (lf 3162371) (lf 133053121708086)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3326265) (lf 138554706460786))) (node (node (lf 25840603766799) (lf 66524279136309) (lf 15302680738) (lf 3506559)) (node (lf 118209782145171) (lf 35738222010417) (lf 66528305913909) (lf 16643981342)) (node (lf 1368227) (lf 14027432139) (lf 3178773) (lf 12885688384)) (node (lf 26941189316623) (lf 118761685926038) (lf 3293509) (lf 26941189316623)))) (node (node (node (lf 9597689991) (lf 63225878437907) (lf 136903761928345) (lf 3342685)) (node (lf 936836693155217544) (lf 1414163272303001626) (lf 13282196222757233557544) (lf 10200924184)) (node (lf 32437673631771) (lf 1745101) (lf 1693419988130267224) (lf 1335402)) (node (lf 56628540203047) (lf 53331750395921) (lf 3227941) (lf 133055269191766))) (node (node (lf 1138699) (lf 3825639475) (lf 68725987057741) (lf 3342697)) (node (lf 46732801187861) (lf 33539064438813) (lf 13429788191944442740780) (lf 10940022812)) (node (lf 10478164998020038606868) (lf 5973352521) (lf 1711436585662906428) (lf 16241279022)) (node (lf 15637749927) (lf 133605092909203) (lf 3211569) (lf 16643981413))) (node (node (lf 24740957921293) (lf 30239992635415) (lf 6376054815) (lf 3424633)) (node (lf 47832446984211) (lf 139100906021037) (lf 134706483585203) (lf 376862)) (node (lf 88521223381137) (lf 12175328511995280900106) (lf 3260675) (lf 12482797626)) (node (lf 3288703019) (lf 16443449557) (lf 3506491) (lf 3288703019))) (node (node (lf 2080497675) (lf 66524279136297) (lf 893029) (lf 9663922192)) (node (lf 963870385950048390) (lf 175926222979120) (lf 139104933028083) (lf 12214255651)) (node (lf 434221) (lf 14832771277) (lf 3211543) (lf 12885770304)) (node (lf 1360113478899384334) (lf 53332287348821) (lf 3359055) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc923edc3bb07e9 0x19bc2c747dd869a 0x1ac23efc5e70b1f 0x19bc2f347e18822) (w 0x17ae2b785ea8fc7 0x1f863e587e10f51 0xc923f2c6610cbd 0x19bc2d947e78832)) (q (w 0x197c33086268fd3 0x197e22d846a8c4f 0x15523f5c58f0c45 0x19b22b8c5710cda) (w 0x155431187ed8cde 0x17623f8c46b0fdf 0x15ac31a45d98cde 0x19723f9c4950c6b))) (q (q (w 0x1f8c2d947ed8fda 0x1fd61bb87dc8b67 0x15d23fbc56f0b31 0x67c0fd45758c56) (w 0x1fee11882a68ff3 0x19e23fec6770aa9 0x16662cc85550ade 0x9ca3ffc0cd04dd)) (q (w 0x200e24a8801832a 0x42402c1cf03f9 0x1702403c17b046a 0x88c2cd85c18cc6) (w 0x9f413048098306 0x203615c82f89017 0x203e27a82bd0a79 0x179a408c0d502b5)))) (q (q (q (w 0xae417d829d0bb2 0x20560b087769027 0x4240bc41b0a5d 0x18ac31448198e1e) (w 0x207632786029037 0x16e4302c62b0c09 0x15a62b485ca8b73 0x172e09781330021)) (q (w 0x164440fc66b0bb5 0x4d438285ca9043 0x208e39580108b97 0x42384c7090021) (w 0x1c1400847138e26 0xc5c2b385f88e0b 0x19cc2aa48258b4a 0x1f9e20a87e68ce7))) (q (q (w 0x17222b5c56b0b6d 0x83c14f45c98cde 0x20a62b685ce904f 0x152a415c59704ca) (w 0x184a416c4870912 0xfbc2c986138cc2 0x18463378610905f 0x99a418c5690b25)) (q (w 0x42414c5971052 0x193c33a47018e02 0x7fc2dbc5550b6e 0x16ee2b785ba9067) (w 0x1dd43a5827d0f41 0x20de2258324906b 0x1d343a584030eb1 0x20ee33586689073))))) (q (q (q (q (w 0x14b241ec56d0b2d 0x6fc0c9483f8836 0x1ddc13e87ae9083 0x19942ce48438e9a) (w 0x11a2422c1830baa 0x170a2b6c56d0c52 0x15862d082250ac2 0x18a63cc870f0325)) (q (w 0x1532387c5ef062d 0x64a423c4870912 0x1692395c7c50e56 0x17e42b3c1830ace) (w 0x14b2123c317048e 0xb4c18145a589fe 0x122428188409093 0x21060bb852d0a5e))) (q (q (w 0x212e241848909c5 0xfda426c2d70551 0x5ec139484f877a 0x13fc271485182ee) (w 0x17fe33785fe90a7 0x20742ca466f8c46 0xf8c0a480ca90ab 0x20bc0ad425384a6)) (q (w 0x20be23086de87c7 0x215e15c82b70db1 0x155417e87e30cd9 0x1db23f1c2cb0cdb) (w 0x1d0a42cc6d5056e 0xa3a42dc6c10596 0x42147c7bf108a 0x214400846fd8dfa)))) (q (q (q (w 0x217623786f290a3 0x11bc3d5485f8dea 0x32e12780ca90c3 0x218e241848909c1) (w 0x1b420d6c1770359 0x21963b486f1023e 0x165c33bc62b0ced 0x16662cc815a8b2f)) (q (w 0x219e1688227054d 0x21a624284890a55 0x21ae39984030e81 0x21b616181cf0541) (w 0x1baa437c20905fd 0x1984329487188c2 0x21c622c88708ca7 0x131a439c65d0a49))) (q (q (w 0x198c2ab44c7890e 0x60c001859b10eb 0x21e60e481d110ef 0x148a43dc4ed0a45) (w 0x13ac37b487d8822 0x1946335865090ff 0x1dfa440c1cf0401 0x1be2441c7d104fa)) (q (w 0x16cc17e487f90fe 0x82415c85b383fa 0x221e107826a910b 0x155e2ac85570005) (w 0x136a2acc4e90a79 0x19ac2da488989d6 0xf6422a45b58bb6 0x223615882fa9117)))))) (q (q (q (q (q (w 0x223e13d827d0d6d 0x22463b781cf0e81 0x21f22b7c56f0bc1 0x67c24a45e18502) (w 0x224e13e82fe90fb 0x153a44ac4e90a95 0x1b9244bc4e90562 0x111c41b489984fa)) (q (w 0x143a44dc431106f 0x198c2cd489d87be 0x153a44fc1830c12 0x12d444a48a184a2) (w 0x13a42a7489589ae 0x4dc21948a38872 0x190e3278642914b 0x15442a582550a1d))) (q (q (w 0x22a610d829e914f 0xf0a320c66b0c81 0x11bc25948ab87b6 0x22be25a8550915b) (w 0x1542458c56f0539 0x198c30448b387c2 0x153a45ac5ef0c13 0xa043c148b785ae)) (q (w 0x22ee1dd84369173 0xfea319c6610c65 0xc92330c029005a 0xd4c19248bd87ba) (w 0xdec1b148bf87be 0x230e02d83629183 0x23163be846f0efd 0x176e2ed866b0c01)))) (q (q (q (w 0x14a2300c8950959 0x14ba44ac49709d2 0x15ac0fe48c7892e 0x1a7634e80109193) (w 0xc5c00188750bdd 0x84410c88768bdf 0x151c12a851290eb 0x6160c280109197)) (q (w 0xaba236c46d09c5 0x20940c148cd8462 0x233e1ef854a904b 0x23462a3825505e5) (w 0xc9223bc48308ed 0xfda01bc18b006e 0xf8427048d38776 0x235e1dc843311ab))) (q (q (w 0x23661fd834707ed 0x236e39680770d05 0x10ca2b0c5610305 0x139a46ec43706f2) (w 0x1fb429148df8462 0x238627587ed8aaa 0xa823f7c7ef08cd 0x230c21848e39042)) (q (w 0x20c40ad48c38866 0xb2c17d48e584c6 0x94426f850e91cf 0x12cc14d84dc91d3) (w 0x841a5803c91d7 0x23be0b0830491db 0xe740ac87eb08d5 0x47c0ab48f180f2))))) (q (q (q (q (w 0x26c00f803c91e7 0x165c0ac401f813e 0x165e044803d8aaa 0xe3a47ac23109c5) (w 0x98a47bc46b0cde 0xe6c23548319062 0xc16174830491f3 0xfbc2aa86770c29)) (q (w 0x23ee33885548cef 0x9c247ec4430fdd 0xb5447748ff8356 0x19a4335867091df) (w 0x19c629d86698aaa 0x19da2fcc5f9062d 0x18ac30a467781ca 0x24062b786788c2b))) (q (q (w 0xfd2481c5550546 0x17b42e84905866a 0x155413186790ba3 0xfd401583f6920f) (w 0x6b2482c9050057 0x2426136826f0052 0x9ba485c0e502ad 0xf5c296490d816e)) (q (w 0x17ce2f98316921f 0x14fa488c4ff0a95 0x17dc18b491389d2 0x139c12885128bef) (w 0x1984138491589c2 0x12540da849e8cc3 0x3bc34f4917891e 0x24661fe841107ee)))) (q (q (q (w 0x56233ac6750aa9 0x1656301864f0b2a 0x14b2301c8b5062d 0x4e421b464f883a) (w 0x246e2098904916b 0x98a480c9010aa9 0x240414f491d81ca 0x247e15883029203)) (q (w 0x2002490c07902b1 0x2bc0654801819a 0x11de0be84768197 0x143a11dc17b0475) (w 0x1224288450f8912 0x8e60bd82388a23 0x14320edc17903b5 0x5ec11b450d8912))) (q (q (w 0x144e2448512846f 0x227245fc489117d 0x1224474489d8912 0x232e1f088ca91d3) (w 0x12720eac17103a9 0x120427d449d88fa 0xd7e186835e89f7 0x127a0ebc17103ad)) (q (w 0x120427e449f88fa 0x13e624084f889fb 0x88a112c1730449 0x5cc110422382e6) (w 0x6960b781a48443 0x12f225fc47f097d 0xc3c1d944bd88fe 0xec618783b08767))))))) (q (q (q (q (q (q (w 0x69a0d4c16f0351 0x5d423941a782de 0x11c60ba847088e7 0x204223ac17508e9) (w 0x3c447f481188b6 0x20260b9880891ff 0x21e2147c725051d 0x116447b487982e2)) (q (w 0x23c623088f091ef 0xa2b1c5630005 0x156c00145658aca 0x15762ae80028ab7) (w 0x60a001c55f0005 0x16740c1455f8b36 0x16762cf81828b37 0x60a2cfc5a10305))) (q (q (w 0x17c418b41838b46 0xc5e2fa83168b43 0x161a2aac6790aa9 0x18ac2c545878cd6) (w 0x16362f6858c8b17 0x15f22d1c6630c5d 0x198c2d3457d8cc6 0x16be33185ae8b4f)) (q (w 0x166a2adc6650ab5 0x19942d0459b8cca 0x157632d855c8b43 0x17ca2cec65b0b39) (w 0x193400145ed8cb6 0x167e326859e8007 0x160a18bc64d062d 0x188430645838c42)))) (q (q (q (w 0x17ce310861c8be3 0x17da2b1c6210ac5 0x17942bd45f58c42 0x16162f285848af7) (w 0x171a2d6c5e50b59 0x17942eb45c78bca 0x15962f285648baf 0x420bbc1770021)) (q (w 0x5b4008417d82fa 0x5e60bc801082db 0x420bdc17b0021 0x1c5c00845e58e16) (w 0x183636e80108bef 0x4230ec71b0021 0x1afc00846218e46 0x18be39380108c57))) (q (q (w 0x64a008c71f0021 0x340c940098012 0x3e0078192801b 0x11c20c9c31108e5) (w 0xc4423a44718622 0x64e23d819288e7 0x11ca238c47b08e1 0xf6c474447388f6)) (q (w 0x193624488ca88eb 0x19da32dc45f1215 0x240bd466388be 0xadc17d4665801a) (w 0x126424d88248cd7 0x19e602c81da8cef 0x1afe15481ed03b5 0x2c05d86dd855e))))) (q (q (q (q (w 0x1c5e2b885e68e17 0x235238dc5630b89 0xf6c273471f87b2 0x16541ca472389c6) (w 0x38c06e85648b2b 0xb242b3472782b6 0x23560dc85669197 0x183a474c71705fd)) (q (w 0x2437e490b8aca 0x11b2491c00d001e 0xb5c2a8446d841e 0x4641d48432924b) (w 0x1afc466492787da 0x20f40ab46bf8462 0xcc41c949298ffa 0x1c5c17d407580ea))) (q (q (w 0x24ae16a83068e2f 0x1b7a496c20f09b5 0x3341fc492f82ae 0x24ce10787fe9263) (w 0x192249ac5f50c79 0x24de0f584bd0bea 0x24e62cd863b0939 0xfdc01580b30df9)) (q (w 0x2cc02d86fc9277 0xfdc01584310866 0xc1a49fc3b5127b 0x46421a494185a6) (w 0x14242a5494386b2 0x243605e890c928b 0xfea4a3c2550a1d 0x251c2a84949804e)))) (q (q (q (w 0x1ce449149478a96 0x252e04285ee9247 0x147c4a6c1bb0939 0x114c192494f8fda) (w 0x159c325445388a2 0x251c1ee88ce92a3 0xc9c1d483f4919f 0x12f632384bc92a7)) (q (w 0xe524aac3650be9 0xcbe19783ef002a 0x255e292824909f5 0x256628283b709c1) (w 0xfe24abc9570a3d 0x141c271495b81ea 0xd7403f83948a0f 0xe6c1cc85f90aca))) (q (q (w 0x1cf436f80e308d6 0x181437d87310e6e 0x29c1e487fd1036 0x19cc30983eb07de) (w 0xda41c7495d865a 0xc7c461495f86da 0x13424b1c94712c3 0x542b24965872e)) (q (w 0x259e1c9838f008e 0x2576435895d0e65 0xfac1f780a70765 0x25764ae873a92d3) (w 0x29c1d989670c1d 0x253a307c3eb07de 0x251a4a7c6730fca 0x258e4b1854b07b6)))))) (q (q (q (q (q (w 0x253e2d0863b129d 0x148a4b5c60312d1 0x8824a6c51f129a 0x1864222496d84b6) (w 0x2b41d846198bda 0xbf24b7c4d909ae 0x60c164853d03d2 0x58c1844971850a)) (q (w 0x1a044b8872f12e7 0x1b0437d8737073a 0x11c1af49718886 0x11bc4bac393071e) (w 0x18244b8896f0916 0x17b42fa870f0bf6 0x13ac28f849b0932 0x17ac398873711c2))) (q (q (w 0x19cc3f286530aaa 0x1ff430288fb1076 0x25a245c43b087e 0x1a7c0af87e706fa) (w 0x15941fd80cf0042 0x55c038807f019a 0xe5c1cd85f902b2 0x1bec39887370e72)) (q (w 0x110c360843b087e 0x23c4340846b0026 0x4bc36f86fd1276 0x10c4219811900b6) (w 0x110c36084390776 0xe6c245894e91e3 0x10ec21f87310e6e 0x23c439f846b09d6)))) (q (q (q (w 0x1fdc4ae83e50e82 0x122e3fe881b0aaa 0x11ac1c481590dbd 0x12b41ac84350232) (w 0x12d439e873b08de 0x15543fb843912c6 0x1ff440d88fb0c82 0xe26269848b0e86)) (q (w 0x125c46184c109a1 0x1cdc2fa865712ae 0x253e3a184390e62 0x10a4010815f012d) (w 0x33418c837d07f6 0x5640ab88c300e2 0x1b0409786fd0dbe 0x1a044a783c5087a))) (q (q (w 0xe5c1cd8399073a 0x16c49d81190e82 0xeec21c84330862 0x122c1c4846b0e7e) (w 0x1ff43fb87e51036 0xe264ae85550ce6 0x25bc39d846f0e79 0x1c3c30486730ca6)) (q (w 0x1cc439b843f09d6 0x122e204840d07ca 0xfe2497c0cd125d 0x145c497848f064e) (w 0xea421a84d70232 0x130425688c306b2 0x1d0449f8947096a 0x1cf423784d307fa))))) (q (q (q (q (w 0xdcc1b484ac925f 0x15543fb892e9277 0x190433986530c66 0x122c3a1873b11f6) (w 0x1d041c4895d0872 0x24be1dd893c8917 0xff4497848b0e7d 0xe2621c895d0712)) (q (w 0x159c31f448b8fde 0x12dc301896e927b 0x20ec29d873d08de 0x1cec33988fb0ca6) (w 0x1cc439b873f09d6 0x180e2048403081a 0x24bc23b871f1229 0x1ce429986030776))) (q (q (w 0x122c43583fd0712 0x2b448543898e82 0x68c26b84d912de 0x123c24a803f0a2e) (w 0x3d419386fd0e5a 0x24641fb83f50056 0x100c1fe86fb0e62 0x180e208869f0812)) (q (w 0x157c1ad84bb0959 0xfc2b285570bf2 0x1cb437e821d0336 0xcc41fc80f501e6) (w 0x13bc2478491064e 0xef426b84dd0a2e 0x1cc439b86030752 0x102420683fd0df6)))) (q (q (q (w 0x1cec23784110d3e 0x23ec31986530c82 0x21ac39f873d0ce6 0x134225dc7410916) (w 0x11dc27086038a86 0xfd441b83450692 0x1d0c25d83bb125e 0x21ac1fe87390712)) (q (w 0x15b43fe43898916 0x12ee06581128917 0x15b615782df03b5 0xaa237ec2d70555) (w 0x1fc2f7472d826a 0x2466126823890d7 0x209a4a7c2af0556 0x209e21984e50232))) (q (q (w 0xfaa4abc2b90cd9 0x146c29f495d8752 0x1c2e05e870a92c7 0xea426d49718786) (w 0xd6421a4977841e 0x2ec1b1843492f3 0x25ee46183c30016 0xbea4bec23104d9)) (q (w 0x1cd244bc7ed112e 0x112419243898712 0x14d4256497f889a 0x2606202869e8a6b) (w 0x10d41d483590c01 0xff429646018866 0x2616250852e9307 0xe2421c87ef07fa)))))))) (q (q (q (q (q (q (q (w 0xebc06e83f0930f 0xe6c1cc886a9313 0xfac1c783950756 0xcbe196832f1312) (w 0x21ae20b84130649 0x119621d83ff08c9 0x262e20f841d0649 0xe541ff807f1295)) (q (w 0xe6c1968989065e 0xff43f7432f8732 0xf741bf87dc9297 0x261e4c388368fbb) (w 0xbf24c6c2b905f5 0x1fc2ab498f8572 0x26462cc89290152 0x13741b284f10e1e))) (q (q (w 0xea419280cd09ae 0x1ccc1fa893f07f2 0xc9c19683310652 0x26142978497091e) (w 0x1bec39887370e72 0x18cc23787430712 0x1cfc39d86730ca6 0x14d44b7493f8e7a)) (q (w 0x14d648b832d070e 0x17d4387863d0c12 0x1fbc1cd83990876 0x15c4311846f08d6) (w 0x190433986530c66 0x1cec49f83fd11f6 0x145439887370e86 0x1b7c39a873f0712)))) (q (q (q (w 0xcbc1c7493f8e7a 0xcbe19686150c0a 0xcb4463c8c7091d 0x135c44a848e9327) (w 0xfdc1fc83a9064e 0x180408c8929019a 0x18cc1c489930e66 0x23ec32086730ca6)) (q (w 0x1cf449f873b08de 0x15424c9c73f0dbe 0x142c295499585d2 0x6942b185aa932f) (w 0xfbc1ae81b50036 0x123c24a89890cc6 0x1cc439b832d065e 0x69630a846f0df6))) (q (q (w 0xe6c2b283c90bf1 0x34c067807f09ae 0x564274846b0fde 0x1cc439b854b1252) (w 0x20f42b886230df6 0x130433986530ffa 0x18041b2869f0232 0x694399886b0836)) (q (w 0x23ec31986530c82 0x1cec23787fd0ce6 0x1ce449f899307fa 0x1b7c39a873f0712) (w 0x18f448b41b58e7a 0xd6c20083ff0bea 0x1cdc196832f034a 0x69623786fb0e62))))) (q (q (q (q (w 0xcc41fc80cd1321 0xe6c247870f064e 0x11a4278849706ca 0x135c26e852f064a) (w 0x261448283a907b2 0x18cc32981a50e66 0x15c43fe86730c46 0x1cdc39c873b08de)) (q (w 0xe2428a86fb0e62 0x1d0c21c873d0e7e 0x6d44c384391296 0x69636f87350e72) (w 0x6d628582db0a9d 0x1fc04285650bf9 0xcb44c4839312ea 0x19cc32984d6865f))) (q (q (w 0x1442331c46f09e3 0x128c297469f84aa 0x252e1e084e6927f 0x153a4bac4c509a1) (w 0xdec218498783de 0x112c48849918702 0xeec4c8886a9327 0xfd41a489049323)) (q (w 0x266e1bf83249333 0x1fba4cec2310551 0x1ff4311883d11e2 0x6941fe87350ae2) (w 0xcb44ae84e091e3 0x1ff430a873b08ee 0x1196232860e92bb 0x25aa307c7ef0e69)))) (q (q (q (w 0xe6c1cc860f0876 0x185439d832d08ca 0x15c43fe86230c0a 0x1cdc3a188f10e66) (w 0x69426986fb0e62 0x264a232c3fd0e6a 0x1cca307c86b1322 0x119427f860f12ba)) (q (w 0xe240d2873907fa 0x14bc1dd899888cb 0x1bee0d284650712 0xe22478c2c705f5) (w 0x26024aec4650a5a 0x1cbc42d846702be 0x1a0403683030136 0xe541cb839d00e2))) (q (q (w 0x248c25382b1071e 0x140c29d853f064a 0x123c4ae84e90a02 0x128c250873b065a) (w 0xe2439c84970e7a 0x188c3a18735034a 0x1ff430285710cce 0x1bec39986730c66)) (q (w 0x1b623283890a5e 0xe8c34080790dbd 0xe3c1c98359070a 0x1d0c22186c100de) (w 0x140c49184c50e6a 0xcb44ae8501064a 0x24bc39984a30e76 0x1ff4302806d0872)))))) (q (q (q (q (q (w 0xe2425081a508ca 0x118c4b544a78e72 0x1cec19684a70736 0x185426987310e6e) (w 0x1d0c21f843b0ffa 0x10e449787330e6a 0x1b623281a500da 0x1b4232852f0711)) (q (w 0x129e034809480db 0x2442340c4c30a99 0x20dc360c3250982 0x169403646df8772) (w 0x1b61c481a508ca 0x3ea0d2c2311211 0x166c2df4389800a 0x128c0d6420b8416))) (q (q (w 0x137412184fc88cb 0x251419245bf89ae 0x2d415446fb906e 0x56408e87268e5f) (w 0x1cde12a82a88e6b 0x136239cc97f0869 0x154a39dc4f30426 0x13ac29f455388ea)) (q (w 0x189e31384668e7b 0x1d0e24d819b0921 0x202242dc0e502b5 0xc9c247492f847e) (w 0x17d432b84f8928b 0x25761bc88bc89f3 0x13e24b5c0b90865 0x138227cc24b079e)))) (q (q (q (w 0x26461db89818a02 0x13e62a084f90a75 0x264e18c831f0841 0x8824cfc3510841) (w 0x100c23549a18b86 0x26960e984b29347 0x269e18f84c1128d 0x14a24d4c50b0a59)) (q (w 0xa824d5c54b0fba 0x174413249ad8ade 0x14ac1ef8510935f 0xa405b81769363) (w 0xdc41e882469367 0x50409f81b703ce 0xf461458758848f 0x15924dac4110fdd))) (q (q (w 0x23c24dbc125024e 0x92429f48f1850a 0x26e616382fb0493 0x26ee10182070abd) (w 0xbea4dec36f097d 0x60a4dfc2b30506 0x1c024e0c203040e 0x270e3a8800f001a)) (q (w 0x270a4e2c1350555 0xf5c27049c38012 0x9342a749c787be 0x10d405d84309393) (w 0xf8e06b83e29397 0x1096212831b084d 0x7a213c7511385 0x7e04f81c106aa))))) (q (q (q (q (w 0x70638088071295 0xd56116850309c5 0x7fa281c8370865 0x86c26c494b832a) (w 0x252e2dd894a9387 0x26ce1fa89b307f1 0x10d24e6c377074d 0xf644cd49cf80ba)) (q (w 0x8da4cdc437086a 0x274627384e104a2 0xcd24e9c4b90a79 0x27561fd83f7068e) (w 0xeec27349d7877a 0x138412884e693b3 0x78443b49db8776 0x276c11b84e693bb))) (q (q (w 0x73c0fd49df8776 0x16d62da829c93c3 0x6b40c4823b04dd 0x66443b49e384e2) (w 0x11bc26b49e58342 0x27a643487c093cf 0x7ea4f5c65109b5 0x86c13049ed8b76)) (q (w 0xc4423d887693df 0x278c012827093e3 0x16d62da820093e7 0xaa24fac65109b9) (w 0xf6421a456d8ada 0x1ea24fbc8b50786 0xaf414e49f9833e 0x65444349fb8422)))) (q (q (q (w 0x1ec044867e910f 0x20be417806c93fb 0x16624ffc32d0725 0x27e43a64a018112) (w 0x280e07283ec93f3 0x1b2a502c0890dd1 0x110c2334a07823e 0x282e07288e49413)) (q (w 0x1552506c3bb09c1 0x283e15c88b19162 0x1882508c0890dc9 0x284e3de800d0012) (w 0x1d9c00680090e09 0x285e377800c942b 0x183250cc6ef0011 0x285250bca19142e))) (q (q (w 0x3c50b4a15801e 0xf842874a178dde 0x1c2250cc5510a9a 0x1dec004800d001e) (w 0x286e1ce84688ef7 0x189c2914a1d8886 0x1df419687748c4f 0x22ce459850e943f)) (q (w 0x10b44c3c9870a95 0x22cc2864a2188ea 0x1b5c20886968a1b 0x159c31881929167) (w 0x10dc46e83628327 0x288e1ce86928c63 0x289634a84eb0d21 0x1532513c0550555))))))) (q (q (q (q (q (q (w 0x11bc3a9454d89fe 0x28ae43885709453 0x23a2516c32d122d 0x28ac2f34a2f90e2) (w 0x271617089c49463 0x25b611f80a512d9 0x122a519c2d70605 0x16c09d4a3590e2)) (q (w 0x14ac2508836946f 0x28e60da850b0dde 0x14aa51dc8710fdd 0x1bbc49f87dd0c06) (w 0x101451d46038946 0x28fe251852a947b 0x21c426883970fe1 0x1304435897a9483))) (q (q (w 0x290430186ef1487 0x28fc27f850907fa 0x128c29786eb0946 0x153a51cca39142e) (w 0x133c2a54a45906e 0x24fc4d48a16899f 0xa1c1958824948f 0x12bc17d848f0396)) (q (w 0xdb432085e70c6a 0x23ec2b886750fde 0xb8c42f86e50fe2 0xf142a789c70562) (w 0x262c19286e90d32 0x152c25a84c110d6 0x1bb437386db0dde 0x21c411e849707fa)))) (q (q (q (w 0x1bcc23b84a10dd6 0x285c41b86f10a4e 0x1b8c37784a30942 0x285a51cca471472) (w 0x180e51c89970c06 0x14243778a4309a1 0x1baa4cbc52b09fe 0xe5c521c8710fe2)) (q (w 0x28e452383fd132e 0xe9419246038c06 0x28e609a8432932f 0x7fa523c1cf095d) (w 0x10e42a845b98b72 0x100c29786f69493 0x9ec4744a4b87fa 0x11bc3f98674949b))) (q (q (w 0x1e9c20189e88fe7 0x100c20386aa949f 0x1adc20287ae94a3 0x10443544a5194a2) (w 0x104434c4a538f2a 0x137c05e823a94ab 0x294c3d044df84a2 0x9441364a5194a2)) (q (w 0x1ad420287ac94a7 0x2966173830294af 0x9c413680b50475 0x297607a86e894b7) (w 0x297e1fa83490a5d 0x29861fe852f14a1 0x45a531c4390865 0x5941844a65818a))))) (q (q (q (q (w 0x25d61d1897494cf 0x280a332c00f0cc9 0x11844904a0388be 0x262622f89889243) (w 0x1ff242dc45f10b5 0x5d44f84a6988b6 0x297e20b8a5e93e3 0x279248ac8631229)) (q (w 0x11f433b49e582de 0xf8e22f83e28cef 0xcba393c45f0e4d 0x58c495432f88c2) (w 0x29ae15b866c9257 0xcb41ce807b0725 0x1d9c50a4a6d88ae 0x1c8c28984e2942b))) (q (q (w 0x252601189488e47 0x4ee00280070275 0x1a52537c46f0921 0xe7433e4695873a) (w 0x29c619684928cfb 0x29ce11d80070359 0x9c253ac32d0f99 0x17541464a778046)) (q (w 0x954295428d8b36 0xbbe177854e84ab 0x24006800f0c5d 0x13ac3d145d58f82) (w 0x113c2a74a798f3e 0x29f605982a894f7 0x219c33cc6790551 0x9ba433c2d1031a)))) (q (q (q (w 0x297434c4a7f81ea 0x2a06261855094bb 0x1a02541c4770e45 0x60a286c4c30a1a) (w 0x13ac3e242cd859a 0x284a3e0c7c10f7a 0x3c317882309d6 0x18be3e08009001a)) (q (w 0x24006800f02f9 0x89c33247c58906 0xf6e1ed8510950b 0x1d622f1c59f0bc5) (w 0xeec0154a8789d6 0x47408d85649513 0x2a3609a84349517 0xaaa489c9130a59))) (q (q (w 0x2a3e1578a8505ba 0x9ba030c0610285 0x2a46118897d0052 0xa40d58a8504dd) (w 0xfec1a388bc9527 0xdec21a434787ee 0x29de0128a76917b 0xd3e1a7834d0a5d)) (q (w 0x144611882270a21 0x9ba54ac0f50d31 0xea45314a9781ee 0x2a6e1f988de9533) (w 0x21c4334c6690e79 0x26c64d8852e8e7b 0xff44894a9d8946 0x2a7e2b887ef0cce)))))) (q (q (q (q (q (w 0x17d437b84f50305 0x12e427483cf0a5a 0xe641fe85410a7e 0x122c3f78667067e) (w 0x1b6c37386f30ae2 0x285c0d782b10dda 0x110c43882d305a2 0x1aec16b86f90dd6)) (q (w 0xb6c1544aa185aa 0x1cde39b88f49547 0x2a9602c805d1175 0x1abc006800f0d39) (w 0x42553c6af0012 0x1ee4007800d0012 0x3c00481789553 0x12541c684b29557))) (q (q (w 0x15ac31a86430402 0x67c0e7829d0bba 0x248c30e8aa908de 0xb5c50a82b10436) (w 0x1f1433288531426 0x27a4007800d0012 0xc0c17182e70a2a 0x177413684268bbb)) (q (w 0x1994007800902ee 0xb9c28a89e9001a 0x272a2eec30305c6 0x151428484d10fea) (w 0x62c295852f0a8e 0x1f162ee83030946 0x226a491c4ff0a55 0x2734297841b1156)))) (q (q (q (w 0x14ac2a284d1069e 0x59c49187c50316 0xba42ee84a30612 0x24d424f47c58606) (w 0xd3c1d183249157 0xc0c2a2850909a2 0x15162ee84a30316 0x1f142a28a3f0bb9)) (q (w 0x177616b82a68a8b 0x1f1607280d50d51 0x24d63a281cf0ea9 0x21c43d689b50d69) (w 0x3c0048712936b 0x35c3b04713801a 0x1d2a4e5c6a30dc6 0x1f163e286a101ae))) (q (q (w 0x27360cf80d50d61 0x1872389c7a70e25 0x1ed4006800f0012 0x3e0078a12947f) (w 0x284e25a83590961 0x1f2a4f6c9ed0aa9 0x10ca556c759033e 0x2abe1dd88dd068e)) (q (w 0x2ac61a483510fb5 0xd161a2834d0fb5 0x22ec558895d1331 0x16521a6c3bb0866) (w 0x2241ca459588c2 0x394132495d865a 0x7ec02289dc9567 0x13a42364ab583fe))))) (q (q (q (q (w 0x18cc290880b0922 0x141a236c7e50ad2 0x224375422d845a 0x2ae610c8266956f) (w 0x56a55dc8710ff9 0x21c43758abd8112 0x2b064388abc957f 0x1b22561c8710b2d)) (q (w 0x260a53dc7a314f6 0x1f1a4c1c46709d2 0x7fc4028755033e 0x23a613e88e8958b) (w 0x1ba2272c23109c9 0x10ec2fa4ac780ee 0x2b2e14582fa9593 0x1c5a465c2c71195))) (q (q (w 0x10ec2fc4acd90e2 0x103447c4acf887e 0x2b2621f8ac891f3 0x64e27584f50325) (w 0x159a568c22b0551 0x2062569c27f04ee 0x190c257412d825a 0x227e44f83b095ab)) (q (w 0x1fba56bc87112ad 0x2b3c2b8866712c6 0x23c417d88f90ace 0x15c42f385710c46) (w 0x2b6e0af809c95b3 0x283a56ec1270aad 0x167425e4a0f90e2 0x16764d68554897b)))) (q (q (q (w 0x1e544d6c45b0e2d 0x96c4944adf8572 0xe1c2474ae19202 0x110c1ce848a95c7) (w 0x5841844ae58d92 0x2ba64b9868695cf 0x576150882102b9 0x17ba410c0e10aad)) (q (w 0xf540508015067e 0x11a429f83710082 0x4fc0ac815708ce 0x20f440d86670282) (w 0xa7c2ef85d90b16 0x116c161811f0886 0x28612683028083 0x4fe41a84a31245))) (q (q (w 0x45408b80c301fd 0xdc60dc85208283 0xa7a1eac3cb09f9 0x13fc2a744fd823e) (w 0x14a62a1852895d7 0xc0a576c2bf0abd 0x3840ad4aef85d2 0x49409385570106)) (q (w 0x29a457089bb107a 0x26b2534c9ad0cda 0x1e54534ca6904ea 0x1c343cb878710e2) (w 0x1dd415c87330e96 0x1562570c6e90f46 0x2b843b04559896a 0x12540e7847295c3))))))))) (q (q (q (q (q (q (q (q (w 0x3a400a801d0402 0x8644dd85a30afa 0x98413289ef0422 0xcf424f40e9833e) (w 0x982239c491092a 0x2ba22bec27f032e 0x1e6c0cf820100ee 0x73c150811f0d92)) (q (w 0xac41834ae98f3a 0x204457386a8860f 0xb0c36487fd107a 0x1a1c0b183069023) (w 0xb0c364881100ee 0x2b84399874b15d2 0x1e542aa856f0b76 0xc1e3b088710f46))) (q (q (w 0x2046100815504cd 0x2b72183c3070dd1 0x2b862af8add824a 0x2044160819d032e) (w 0x16ec481829d13f6 0x27ee2aa856f0ba2 0x22c2410c0db1041 0x29a437448b1839e)) (q (w 0x21c438687970f0e 0x29a63a587750f2a 0x1d82574c20f1161 0x1372534c73314d2) (w 0x11c41eac4d907aa 0x157c2b385a30cb2 0x13ea578c27904ea 0x10442f087ef07a6)))) (q (q (q (w 0x159c03e865901d2 0x7ec00a820710ea 0x9944f782950402 0x17443f286331016) (w 0x67c2aa86730b76 0x12fa074c2b3056a 0x2bce25984af06d6 0x1e8441a80e90f35)) (q (w 0x21c43ca877514d2 0x1d2c39983070a66 0x1e1c3cb870d0ec2 0x2bd62278aea81d3) (w 0x29ee26d84e914f5 0x73400a8563014e 0xbdc0c181fb03fe 0x86c4f7826704f2))) (q (q (w 0x16ec2e88af50f3e 0x67c47d85550ca2 0x14cc38687970f0e 0xacc15a82b110e2) (w 0x2bc257bc2b70d92 0xad413082f713c2 0x113c45749e18436 0x29ea457c04b0962)) (q (w 0x240c45785630156 0x19641ea8471039e 0x60c2af85670b46 0x17444f0819d032e) (w 0x155432086510b76 0x2bd43cf821b11f6 0x1c343cb878715ee 0xad415888710a66))))) (q (q (q (q (w 0x145415b86c90566 0x1d843ba8a6901d2 0x3a618387330e96 0x1ba2238c1550dd1) (w 0xba42d1c6c9023e 0xc040b085a2915f 0x99414086a9115e 0x73c150820108e2)) (q (w 0x207c2dd85d10f3a 0xc060cf88fb0aaa 0x1e6a2d1c8210dd1 0x1ccc3a587610602) (w 0x1e840748871060e 0x20400a88748603 0x1c343cb878704ca 0x227e1e5889e90eb))) (q (q (w 0x3a418385450601 0x20c03e85628603 0x27860c186e9115f 0x7940e3c1c703f5) (w 0x1e1c13f89e094d3 0x13ea4f0c70d0f2e 0x148429286570812 0x21d404081b90ac6)) (q (w 0x7ec4f08265002a 0x84410c82950402 0x134c299870d0f0e 0x29a43f287950f42) (w 0x11c41004657833e 0x1e740e784719206 0x16ec2e8865704ce 0x67c43885550ce6)))) (q (q (q (w 0x21d605e82368caf 0xc1c3b085450cad 0x1ccc3a5830101d2 0x15542dd84708caf) (w 0x11c40e685a288e3 0x99c2be82770abe 0x16ec2e88a6913de 0x1e5c3c387a10aaa)) (q (w 0x1e7c2a2821b0e1a 0x1d2c3b0819f0cae 0x3a443883070e66 0x153a074c79b0602) (w 0x192c25f43018a0a 0x1ba2238c565060f 0x22c43ce45a38f8a 0x1e8c56f87608caf))) (q (q (w 0x80c56c49e18dd2 0x2702534c2b912ae 0x29a43994a7b9592 0x21c438687970f0e) (w 0xa243b087a30f2a 0x7ea4f0c7a113c2 0x49440489e5040e 0xa74150823f024e)) (q (w 0x73c15c87e90bb2 0x17661d1899683f7 0x1fa40ad88010401 0x204c2f3820f0b1e) (w 0x13423f4c2b905f6 0x2b6a2acc52b0ab2 0x20642118a77005e 0x10d426f83610a5a)))))) (q (q (q (q (q (w 0xc944bf823311ba 0x156425184a11212 0x1b242ec80e90f32 0x1e6408c811f11ae) (w 0x238c0ac45598ec2 0x1fa40fd86670ab2 0x80c34384770f36 0x1e740e785b3110a)) (q (w 0x1ccc04487970f0e 0xae44f084d30dd2 0x3a412b88710f46 0x73c14e41fb8ec2) (w 0xa74054892e8ab3 0xe6c1c747e98542 0x17f42fc835f0652 0xcf4564863c8bfb))) (q (q (w 0x11bc3f9849108e6 0x204e438866c9003 0x2792442c2b9153d 0xa8425988010096) (w 0x81c10186410c66 0x19cc10f82150ade 0x22c42aa895711f6 0x1e742378885039e)) (q (w 0x21c43cb87870f36 0x1e7c28a82b90f2a 0x27843d187610e66 0x13720fdc77503f6) (w 0x3b440c480188de 0x141e1148506910b 0xbea2cbc11f0b2d 0xf3c27d492f8fd2)))) (q (q (q (w 0x1a1a27dc5210a4a 0x254425f4997958e 0xc1e1b5830692a3 0x11bc47d86410965) (w 0x159c1838a4693c3 0x24bc10a846f13c2 0x80c2f3881f0c82 0x19b42b888fb040e)) (q (w 0x1c343cb879b1162 0x1d840e780e904ae 0x281440243078e66 0x6c56e48058ec2) (w 0x22410081590b32 0x19d42b587fd107a 0x15ac40289bb0dd2 0x1c343cb87870cea))) (q (q (w 0x1d840e782b310e2 0x1e7429983070e66 0x7ee3ba81fb10e2 0x159c183c63f08e5) (w 0x24be45789c0900b 0x9c2285c50b14b5 0x8040ad8195019a 0x29de13e82fa94d3)) (q (w 0x89254fc27d0d85 0xe743f842258e36 0x224e10488928e37 0x4aa547c135151d) (w 0x1a0a2c0c55d0b02 0xc3c1f84adb873a 0x2a41124adf8616 0x20c432d422582e6))))) (q (q (q (q (w 0x178c167483181ca 0x178e196887c859f 0xcc0894af18c66 0x1fc04285808227) (w 0x1b4508859895eb 0x247c29f4af78dca 0x119c201869295f3 0x19f44d14a1b9436)) (q (w 0x1a544d1467d8dae 0x286c33e84430fb2 0xf861f085108cfb 0x14462b885e710dd) (w 0x14ac1ee83510845 0x22437046958a5a 0x223c1e886a09347 0x223c45c86a487a3))) (q (q (w 0x1f1406c8698911f 0x35c55e40d987ca 0x286e0068aaa9173 0xc94555c4c10aa1) (w 0x67c419445388a6 0x2bee43187bc9067 0x3a153c679054d 0x1ec2d9400f8f7a)) (q (w 0xb7c54045b38412 0x1c5e13e87168cf3 0x9b2460c05d1181 0x334500417782ee) (w 0x110421e85f895fb 0x2c06162856695ff 0x27fa4a5c94b04e1 0x252a2dcc19f0b72)))) (q (q (q (w 0x16642aa8b03819a 0x119c1cd8afe960b 0x20f440d87350cbe 0xbb61768a80960f) (w 0x25a201ec11f0079 0x73c2ce4a818672 0x120423e851e9613 0x1bdc38b86e09617)) (q (w 0x14fc1b789368e2f 0x76415549378a76 0x2c3e5428908961b 0x2a8a096c1310259) (w 0x70a006c00d150a 0x232c56741318946 0x2c464c283249547 0x296a589c0c5021d))) (q (q (w 0xbac0a74b15837e 0x5ec0bb42eb818a 0x2c5e0de827082ef 0x22ba448c8910fa1) (w 0x15fc0754b198152 0x15fe062811081d7 0x43a58dc21b1201 0x3b43064b1d8066)) (q (w 0x67c53840ed81e2 0x2c7e196849494e3 0x18a2590c7dd0299 0x2a7c36b4b2385b2) (w 0x2c9604389f0953f 0x4244c580650129 0x25658b811480cb 0x17ba422c8450521))))))) (q (q (q (q (q (q (w 0x67c5374b178756 0x2ca6173850c964f 0x1e8a595c11f02b1 0x1fb2572c68715ca) (w 0x2245954b2d8806 0x2cae3b586f30da6 0x12ee07a84bb14fd 0x2243714b2f87fa)) (q (w 0x16d60e785b49663 0x12ea2dbc5b70401 0x24b41374b338636 0x2cd6208876e925b) (w 0x1f6250dca1b0bb9 0x1a8a59bc6b90822 0x110c36b4b35966a 0x184c4934b398fb2))) (q (q (w 0x35c493c6731252 0x2c05986be9677 0x8c4548826f01fa 0x1fbc21c8b3a8d7f) (w 0x6345944b3b880a 0x6ac1e080fc9653 0x2cf6136826f09ce 0x10418182e50d91)) (q (w 0x1c343c387970ec2 0x25d259fc6290f46 0x264448283250a4e 0x25824bac48914be) (w 0x59c4ba85130c9a 0x1994184830305ca 0x2cfc50683bb0912 0x11dc484820f0452)))) (q (q (q (w 0xb9607c866082cf 0x9c41fd802d13a9 0x25d64e389148cc3 0x59e0808b3b02cd) (w 0xe7414e85db0721 0x2cf434381cf041e 0xd641dd87610f3a 0x51c4fe84350866)) (q (w 0xac41788973028a 0x624184830308ee 0x2cec0808167030e 0x624178830282cf) (w 0x176e4b982f1830e 0x264659a88f31165 0x2a0a52fc31f0851 0x8c41374a838312))) (q (q (w 0x237c1dd86be9683 0x59e080816708ee 0x9ba5a1c39d0d21 0x2e43184b458142) (w 0x8ec59f800b077a 0x9bc1078b3b168a 0x1f4a5a2c16715fa 0x131a5a3c771039e)) (q (w 0x11ac1cb84d1117a 0x22f60ad858f0c46 0x2434330871b0d0d 0x27f445e80cd13c6) (w 0x5142ed81871676 0xbc41818309028e 0x62452d81bf0356 0xfda0a2c167168a))))) (q (q (q (q (w 0x166406689e3121a 0x2984297869300ee 0x62452d81ab037e 0x51420885db07fa) (w 0x5160b38101168a 0x176e4348849161d 0x1401684291365 0x18a40d6831d0646)) (q (w 0x21241388227150a 0x40457e85db1212 0x219a214c1451676 0x62454e471b844e) (w 0x13441b084c690cf 0x6ac0df822f030a 0x464138826f086a 0x2245008159019a))) (q (q (w 0x1ff41cb8439107a 0x6160c387f10fde 0x17ba0a2c1450852 0xe541c983670096) (w 0x34c0ac83f9064e 0x280404480cd019e 0x2944207840b07fa 0x1efc39287930202)) (q (w 0x1ff441e86050822 0x10a40a2816710ce 0x59e32b8760828b 0x83c0b383bb0cc1) (w 0xac457e816784de 0x10b449244298606 0xaa402c81db0986 0x8c416b88df0bba)))) (q (q (q (w 0x21ca214c4770852 0xb8c45045dd8ae2 0x8ec486896a8caf 0x10e457e826f0cae) (w 0x2cec0a284290fde 0x572214c1451466 0x22cc0b3811f019a 0x2cd418182b105d2)) (q (w 0x5762a280891122 0x195448b89530b7d 0xdac2d083170c76 0x194431984b3095e) (w 0x11bc47d86730c82 0x22440ae87d50fc2 0x1e4c52883fd0a66 0x28cc2a287d10f7e))) (q (q (w 0x10a4205840f0822 0x5160a28b3b0202 0x110c33f89730d75 0x1be43f887ef073a) (w 0x137c482415d828a 0x14b425184a11212 0x1ba420886f70a5e 0x5140ae83fd080a)) (q (w 0x24241148a1682bb 0x16fe2a2815c8853 0x22c410789d91679 0x10a437983030562) (w 0x5743718a5908ee 0x154232bc1450202 0xb8e52c8a1705c6 0xb8c0c48b1509a1)))))) (q (q (q (q (q (w 0x1bcc42f8a47096a 0xe5c21c86f10dc6 0x10440ae87f10fde 0x1bdc32b88fb0c82) (w 0xc0a0aec1450b7e 0x219c2ed41899542 0x5140c4815c85c7 0x57603b8a68828b)) (q (w 0x16fe2c8881f10d9 0x9c401680bd13c5 0x3d453f83f907ee 0x195e07a8660817b) (w 0x12ea016c02d0359 0xfdc13883b7037a 0x24cc479466181ea 0x1a6c35686970082))) (q (q (w 0x29cc52d486d8d4e 0x47c2df48739212 0x19ea2dfc69710da 0x20f42dd815d12e6) (w 0x73c2df87fd0aaa 0x51435186b90d66 0x1a14458868e82bb 0x19ee573815c8b7f)) (q (w 0x1e343d980410da1 0x21b63b487cd0e32 0x106c32b84df0a59 0x29b42df44df9212) (w 0x1ff430283030562 0x8a40ae84df167e 0x19ec484820f10da 0x19f406681668453)))) (q (q (q (w 0xac42df80770b32 0x8a42b886230606 0xbc433d8909041e 0x5760ae8a670cf6) (w 0xbc448480a110e5 0x1a62050c67b02ba 0x576050814515ce 0x59e20d866109bd)) (q (w 0x292c10784a31211 0x59c37487ef1162 0x51434c86f30dc6 0x83c53f86e882cf) (w 0x1bdc3f788b10806 0x51434c86f302ce 0x1aec22182c30dc6 0x28437186f902ba))) (q (q (w 0x14fc4c186f682cf 0x1aec22182c30cd2 0x15c4311866702ba 0x1b8c37c81670dea) (w 0xb0c58440a18142 0x59e57780a082bb 0x1a640b385970d2d 0xf2114c1450d46)) (q (w 0x299c3b786d713fa 0x28411481670a8a 0x8040aa8902807b 0x2cac1078195039e) (w 0x20f42dd826f04e2 0x28043fe8555019a 0x159457f848a85e3 0x47447c839d00ea))))) (q (q (q (q (w 0x1b143b486850236 0x56438187650ebe 0x188c53389fd05e2 0x1ff4302883d0ae2) (w 0xf60b38229007a 0x1ba203ac46f0c01 0x1fc41fe84030cc2 0x296433f8429073a)) (q (w 0x2842a286f714ce 0x28601e822902ce 0x1fc437483fd0179 0x19fc378839d14da) (w 0x2843fe860514ce 0x210201ec03d0452 0x9bc35f84771536 0xb8c118897d1092))) (q (q (w 0x28601e81450d6e 0xc24083852f1505 0x25f40d2826f037e 0x2f601e80a10462) (w 0x288a0b3c2e30079 0x59c59c848b14ce 0x28401e88ef017a 0x2f603b8b048143)) (q (w 0x2a9a0b3c2d50605 0x8c438d88491506 0xea421c8a38834b 0x59e0b3803c837f) (w 0x69435a891f0cd1 0xf40b386970886 0x2840a286b90a2a 0x1a2c3118a1c828b)))) (q (q (q (w 0x1cac33285710d9e 0x89c477884914ce 0x59e01e81451212 0xfe40de8b330669) (w 0x100c0668ae504e2 0x27f40c2859907fa 0x28401e88ef14ce 0x2860a2816711fe)) (q (w 0x6240508a330079 0x1ec349403d807a 0x516242834c8143 0x27fa06cc25701b1) (w 0x116c479416788ba 0x6262a28b28830b 0x25720d2c0b514f9 0x89c39b422988ba))) (q (q (w 0xd3622c88f885e3 0x1432214c54510cd 0x5d40c9445b831a 0x137e22f8a0a8327) (w 0x22e225ec47f0979 0x11fc4a8445d88ba 0x11862308a008a1b 0x19f222fc45f0e69)) (q (w 0x12040c9445788ae 0x19608380648327 0xe4222cc4590bf9 0xe740b34597873a) (w 0x18063328a1a8bfb 0x1aaa32bc4ed1049 0x22bc0ad445d88ba 0x9bc11080cd0b8a)))))))) (q (q (q (q (q (q (q (w 0x13641d7820f047e 0x15543fb825709e2 0x1ea2330c6730ca6 0x1e24149866108de) (w 0xf43d687950e22 0xeac10a86768cc3 0x13c426c84b70972 0x190c275846f148e)) (q (w 0x1ea433986530cea 0x197428f86610ec6 0x1e243d585710fda 0x1eb427587950e22) (w 0x24b21d5c03d0f62 0x166432980cd07ce 0x59434480770ce6 0x1ebc27583ab14a2))) (q (q (w 0x1e5437587b10f5a 0x205436543ab807a 0x198606b811f0d56 0x8c4272864d0551) (w 0xfb449387630752 0x24a430a8119023e 0x1a22272c6cb0ffa 0x1664272807702c6)) (q (w 0x1e5452886ab01ae 0x139601e83ab0dd6 0x564118811f0ec5 0x1ff4066883d04de) (w 0x1a2436580770b32 0x1bac2728165102a 0xeae1d5803d05ea 0x1baa272c32d0de1)))) (q (q (q (w 0x28cc1d5464d807a 0x166433081588757 0x1182330c7fd107a 0x1a240b286ab01ae) (w 0xeac3b1866100ee 0x193401e82f50f2a 0x10c41198a368757 0x1d8a33dc4e70866)) (q (w 0x1a2403b866105c6 0x1172171c03d05ea 0x1ff441e82e302ca 0xf43ca83ab0dd6) (w 0x1afa171c3ab0a8a 0x9bc4248841020e 0x198222ec23112fa 0xbd434486eb00ee))) (q (q (w 0xb8c22e87630f2a 0x23ca330c03d0756 0x1bac35586cb01ae 0x20f4330816502c6) (w 0x1e5422e87630ffa 0xc2401e83ab05c6 0xb8e56f878681af 0x5ea05bc0b70c61)) (q (w 0x100c3b143ab845e 0xc4d0445d8ec2 0x35e06b806c8cc3 0x1dc43b188fd0d89) (w 0x1ec420187a28cfb 0x8c454189088d17 0x1ade19389308d2f 0xb0c458820f13b1))))) (q (q (q (q (w 0x1b1624689ec8d7f 0x1c6e036803d0f5d 0x1ec239ac4610dd5 0x10c239bc06d007a) (w 0x193403647618776 0x9bc0668abc8c9b 0x20f432884d9041e 0x1ff447d84eb08de)) (q (w 0xf43d487ad0f56 0x1c6c39b806d0c9a 0x1b2c35f87aa8c9b 0xf423b87630e6e) (w 0x1c7c48a46bf80da 0x35a33dc3bb0cf6 0x1a5e32686970d7e 0x3340ac8119155d))) (q (q (w 0x1dc3fe8599107a 0x58c37587a70d12 0x1934036803d0d2e 0x35e519830901ae) (w 0x1c4a326c0670709 0x175631485d50806 0x125234bc45d0edd 0xea419384dd110e)) (q (w 0x1cd235fc3f707f2 0xac45744713819a 0x1d8c389830304de 0x35c036803d0f56) (w 0x1c4e1178a9681af 0x213a38dc46f0d7d 0x3dc4eb473781ee 0x6b60de81ac81ef)))) (q (q (q (w 0x8c423b82f10e45 0x232c4e0866c837b 0xbc63f78acf1592 0x25dc13748158932) (w 0x1dd427580f507ee 0x100c1fe87850f02 0x1c6e07a871a904b 0x13ac17d82b90ed9)) (q (w 0x151c21a48678a36 0xabc23b805d11ea 0xb7c00645478552 0x8c42a3486d8556) (w 0x21b40ec800c8a8f 0xaa41178178801b 0xe425d486d8556 0x5aa01cc00d106e))) (q (q (w 0x221204ac0950226 0xfdc0fd411381ea 0x2620b5c3fd0806 0x44c34e41ad835a) (w 0xfb40fd41138166 0x3d44c886988d3b 0x11bc4754885819a 0xea41dd86b30d6a)) (q (w 0x24a421a843306b2 0x221434c8b35089e 0x1ff441e80cd01ea 0x221e47d86510c82) (w 0x2286066892914b9 0x2142389c71302ed 0x113c21941138226 0x22e622786d69167)))))) (q (q (q (q (q (w 0x1a6407a885f0d7d 0x18cc32983fd0822 0x1bd437886730fde 0x5cc0ba84dc917b) (w 0x2f610480bc91eb 0x209620888250d49 0x205247cc0330131 0x2384478851f0512)) (q (w 0x179c33987e509d6 0x240c38148158ae2 0x19da48fc17102e6 0x23c428f853d03d2) (w 0x10ec27582b912ae 0x15c4333865d0bce 0x24963f887ef06da 0x23c4334840d14f5))) (q (q (w 0x179c15c881512ae 0x17c454049278ae2 0x23c410389c105e2 0x1fc43f789570876) (w 0x18542b885e70806 0xbdc362492d8ffa 0x12d4596851f148e 0xac42a7855109d2)) (q (w 0x19042b8865d0806 0x225a362c1cf11f6 0x14fa44bc5710bce 0xbec4e0851b1592) (w 0x179c15c895711e2 0x24c620685710cce 0x254602e800b13ed 0x1fbc27881bf0d8d)))) (q (q (q (w 0x1df43bf846f11fa 0x1e0427580d70f02 0x198c3bf41bf81ae 0xfdc1d4877d0cc7) (w 0x10443ba86a501ea 0x13ac0df83fd0806 0x6fe06b87810f0a 0x1c343cf88150f45)) (q (w 0xb8e1f682e30f36 0x254e3c8872115b1 0x1c84178495789d6 0x147c26d83410f22) (w 0x19cc32987f112ae 0x81c101865d1616 0x179c17d82850cda 0x29d41f542f18ae2))) (q (q (w 0xac410782f10f46 0x185402e82ab055e 0x205441149578ffa 0x18740b685e50c42) (w 0x2c2c1d4870b12ae 0x10e432e8433086a 0x6fc03687ef0ae2 0x21b44a882aa92af)) (q (w 0x179440a862090db 0x25462fb861d02da 0x1f343eb88010fa5 0xabc158820f05e2) (w 0x10d41d4805d0556 0x19cc21c86530866 0x6fc389806d0fde 0x29ec33642f192ae))))) (q (q (q (q (w 0x29e447882b10a7e 0x21b438687870f2e 0x179c20684030d16 0x26d2400c5710cce) (w 0x255e007869111f2 0x18bc51288f9166d 0x2f44ab84db1112 0x10e424588bd072e)) (q (w 0x89c21b84350752 0x1740288055041e 0x194c15582a903b2 0x6fc17888010ce6) (w 0x83c26d895280a3 0x10d41d4805d055e 0x14f421c847f0866 0x19cc32986670a7e))) (q (q (w 0x1c6c59b40bd8ae2 0x2f43e687d70fa6 0xbec10182070a36 0x1c4c02882b10cda) (w 0x179c31986531002 0x6fc03685710ce6 0x1afa028c2f107fa 0x2f623786330ca6)) (q (w 0x194c32080750efd 0x1fbc33988fb0872 0x11620dfc77d0f02 0x5d4188846f0ace) (w 0x8a437a42f189ba 0x2c1a178c2f10f3e 0x1e6c37886d10112 0x83c17887190f1a)))) (q (q (q (w 0x181401f805d055e 0x5ec2b6403f86b2 0xf0c1e2803e85e3 0xfe02e89c50752) (w 0x18be34888f90d69 0x136c0ba83110cad 0xc9419b862f09ba 0x80c104803f076a)) (q (w 0xabc158820f0cda 0x15c02e80530556 0xa2414582f1001a 0x2c2c1d4870b050a) (w 0x10d44d3882d112e 0xe5c32e86530866 0x1ff4339843906da 0x6fc3f787f10ae2))) (q (q (w 0xfe06b805100da 0x1dfc07a80bd0ce5 0x1df43c087750d4a 0x11bc3ce40bd87fa) (w 0xa144dd860912de 0x179c32982fb0a36 0xac433685710ce6 0x1e6c386879f0f2e)) (q (w 0xbc6204840310da 0x11bc35980f50129 0x83c0658a8509ba 0x256154845b108e) (w 0x11bc1078a7f0d65 0xbec28d84f109b6 0x179c1fe80950562 0x25633986530ae2))))))) (q (q (q (q (q (q (w 0x2d0c41b80350975 0x113c21c87bd136a 0x1ed401c87e08197 0x113c24580cb012a) (w 0x10d41d483d90872 0x10441fe80d7086e 0x229c265862e8073 0xea41da800d09b6)) (q (w 0x259204ac433105a 0x10ac2a4848b1332 0x82428d80950872 0xac4107866d05f6) (w 0x17402982ab055e 0x179c329803900ae 0xbc438985710ce6 0x100c208806d017a))) (q (q (w 0x14406b803f07fa 0x10cc1d486628073 0x209427587ef0872 0x19cc32987810f0a) (w 0x3344f1403f8efa 0x1ff430a82e300a3 0x1b42b8865d1616 0x14e437c40958752)) (q (w 0xa2c56587ed1402 0x2f62b885e70fde 0x1ad4353869b124d 0x2f435186b90d62) (w 0x197458580cd01ea 0x2c04a89e30ae2 0x35c01c806d007e 0x22240b98814812b)))) (q (q (q (w 0x2d1c4f087d2817b 0x23c453d40bd817a 0x1c643b487cd131e 0x1f5c390892c8197) (w 0xce406580bd0eda 0x1fbc0fd83eb0616 0x1ff430a85e70fe2 0x197458586730ca6)) (q (w 0x254441140bd8ae2 0xd6404a80bd077a 0x10e421984350752 0xe401f806d0fde) (w 0x279c3b5409581ae 0x14fc15c87690eda 0x145c4a240bd90ce 0x11bc07a84f107f2))) (q (q (w 0x1f343eb87d30d72 0x10d41d48439017a 0x199c2f383fd086e 0x19cc32986330ae2) (w 0x11bc493876a85c7 0x135c0b9831108f6 0x1c8449842f19112 0x10ae3b687bb0f22)) (q (w 0xbc4188847b0195 0x219c05e842b09ae 0x15c433385e7081a 0x1f4a05ec6730ca6) (w 0x1f343eb8b47115a 0x19a415c8b3485e3 0x10cc0b5843901ea 0xbc421580bd0752))))) (q (q (q (q (w 0x23ec32082e306b2 0x35c20181fb0822 0xe401f806d012a 0x1d4359403f81ae) (w 0x1a7203ac6b10d6a 0x278a04ac0cd01ea 0x9444e442e3921a 0x1d404a82e285e3)) (q (w 0x10cc44b83a90516 0x18540df87ef0872 0x190433986530ffa 0x35c01c803f11f6) (w 0x3d444387e080eb 0x2561fe873713c6 0x10cc0b5844f1109 0x6fe20181fb0822))) (q (q (w 0x100c208809503f5 0xfc01c80d700ea 0xcb40658a1e8073 0xfac19c830b03f6) (w 0x179c32e86151616 0x15c43fe87ef0fe2 0x6f403681fb0806 0x35c21983a90776)) (q (w 0x112448a403f8072 0xeec1fb888508ee 0x100c208883d03f6 0x6f43f787fd07fa) (w 0x35c01f84390072 0x8c42a3856c807f 0xac410485be80eb 0x11d44fe854f03fe)))) (q (q (q (w 0x9bc0ca81ad041e 0x16ec219806d04e2 0x15c0298a1f0aaa 0xfb406683eb086a) (w 0xeec3fe861503f6 0x10cc1d480d700ea 0xfb41cb80cd10a2 0x1ff420186150fe2)) (q (w 0xea41e083bb03f6 0xe401f80750866 0xeec0df409581ae 0x1fbc41e840303f6) (w 0x1d404a84390ffa 0xe606b8039007e 0xde252803706ad 0x1c2416584430cd1))) (q (q (w 0x4e431586211046 0x1b1a01fc135026e 0x1b4a03ac7850886 0x16740e78b4711fa) (w 0x19f43f7807510ae 0x464099807580da 0x18740b68924812b 0x188441187090bca)) (q (w 0x4bc03a40cb8e0a 0xfc08c80950196 0x1dfc0ae86c680eb 0x1672065c75d0f0a) (w 0x2f43b88b4710ae 0x5ac1d4806d0196 0x100c20881191142 0x1cdc089813301ae)))))) (q (q (q (q (w 0xff4201841103f6 0xe406b803f00ea 0x1d60ef8808807f 0x4dc05ec13902ed) (w 0xea446140cb8072 0x44e3fe861507da 0x18740e786c50b39 0x4be00887050e12)) (q (w 0x10e44d380510225 0x35c0fd803f0fde 0x269c46140518196 0x14405d87ef0872) (w 0x225a028c03f0072 0x3344508af70516 0xf9408c80d713c6 0x2e4059826e8227))) (q (q (w 0xe43f784390226 0xfe01f80510196 0x7ec39b88a113c5 0xfc1fe84030822) (w 0x32c01c811901ae 0x14605e8038807f 0x1c242fb85e51259 0x25448f88230e0a)) (q (w 0xbba04ac4030232 0x33413784751442 0x4cc21883a907da 0x184c21c812f00b6) (w 0x100c08c86730fde 0xe426980950a0e 0x7ec23b803f01ae 0x14606b805100da)))) (q (q (q (w 0x1b605c80bb09cd 0x150c558834509a1 0x4cc218867b106e 0x237c431817b00b6) (w 0x1441dd89d9141a 0xe401f847700da 0xfe1ee89048073 0x10c2028c3af162d)) (q (w 0xd2419a405b86c2 0x2ce1de88a4812b 0x168a02dc05b1185 0x67c40540bb81b2) (w 0xc7c1dc88c2817b 0x36605880c88197 0x258a089c88f0e8d 0x23ec3f789ad1076))) (q (q (w 0x67c2db412f90e2 0xf4417f413390e2 0x14bc25185da82bb 0x1a340cf868282db) (w 0x6b613e846c82ef 0x1bc201fc3d9007d 0x2af20dec19f139a 0x1fea0dfc8711056)) (w 0x189a02cc99d00b2 0x21c40ab42e390e2 0x2af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,76472970648196653763477643),(7,1089970077414260850),(8,80273610948714),(15,8597119575042276073612),(21,118761685926023),(22,13356040359),(27,534854177714488233604045676689),(28,9150409292967146430558),(30,869295339906777135),(31,121510465020104),(32,2535548817783202240660741470543901),(40,19109680895795185690677187267669344262),(44,1094478076094898315),(45,14765670539),(48,47193029763942231168648880212066566154),(50,616563056342413472518515048587),(54,133605830647955),(58,2312442299146564760276648040136722),(74,15637995654),(80,1116971880478531599),(89,120960708993171),(91,84672529981578),(93,963870386016411671),(94,93696215596106098189680687),(101,16309256405),(107,136352395354206),(108,954879131560116373),(116,117660227911766),(117,118477903405421912725274630),(118,824242854582894622),(123,118209782112390),(137,9150449851754151936057),(150,7896048723000072126550),(151,37783396411922745173442591),(152,136900540416136),(153,463901001343385614),(157,102265051635847),(159,626471110018015262564363714617),(160,534854781217969166509856063622),(162,133606300901530),(171,157232243359766),(174,11807033199947460124720),(179,1504258906229702670),(181,63475689917244338323857497),(182,1121515067424596151),(187,819734300173066256),(188,94018043199622),(189,98416089710726),(190,124804368777350),(193,14905419600110310195234),(194,10551974491763392094230),(196,139104462839981),(201,37783396502000237560561704),(210,103366643605651),(211,10847144907794660253702),(212,10847144912192706764806),(214,1042418959786412277015595376678),(218,1139547609687875765),(222,684577383084515351),(223,2066283060076048801814),(224,73450582312183234219262006),(227,11142099159290017587238),(234,10994736874783114616842),(235,10994736881380184383498),(237,11544125578),(253,117660630597718),(261,247603725700719154157431570448),(272,11289668611578937106450),(273,11289920813158069854226),(274,282270278373146871828672757766),(276,12322888959833321889823),(278,1139544311555645621),(283,837769598330101906),(284,1089971177462849682),(285,1089973376486105234),(291,25942769225122153660684405521167855167062856146970),(292,14020088496554242416693),(297,121508719665298),(298,136904768463029),(326,2028399433919380983149711151349784),(327,614054529363309102598229131288),(339,103366643826860),(358,1000293334364073782189368819741),(359,2515266397298923014271456770277404),(369,4464634536726975152184),(370,118211594346631),(373,76472675473257231524511897),(374,139102986281117),(376,139102986346675),(384,1139544311153205436),(386,139101174235293),(387,123323642009937538569273382),(395,14794739153262386675778),(407,465561775549407417096910745158920901509151),(418,133605092892873),(419,8412710711340798935190),(422,193522167455817),(423,16711819465),(426,1121529913046163637),(431,1486246156249423882),(440,13872496542759927554089),(452,819738705199775883),(469,842273747645841542),(472,1522263958689046546),(473,1522279351851835410),(488,1116992773347090489),(490,921139219441970303187357696050),(493,1135041812513841332),(496,9298262516566905512115),(497,3247018808625449869326),(530,136354006220952),(531,819754099772031030),(532,136905439584425),(553,9335079438573729448093),(555,106394770402078996147478615),(556,67797402372312751034157163526444564490),(557,1139547061408465069),(558,963872582959571002),(559,1012721393541574235948121825294),(560,3154370582),(562,136904835391622),(568,2515288684753397086542147658792966),(569,108816532174561988472799270),(571,227),(590,1621353597059530792),(591,1621361843598065704),(595,6383294111765278867592),(606,32947139636544433371283490),(607,1639378441399271468),(611,138554371571884),(615,1139544861781491921),(623,3209985700644520189966),(626,5839052830),(632,522480785271013458),(636,517249969341432039186687935647780430217282),(637,931043344219167655751412285492),(638,11584825526706189361181),(641,1139536064144801946),(645,76473745672688964753350822),(646,37480722140563735033741346),(647,1117027414004367540),(648,423374102859210769),(649,1135043461982617780),(660,9335174027911947329752),(666,18582440459704435528984244091176461033486212819231736527986760),(674,16980582593),(678,1139547611231781052),(681,76473708738656327737770163),(682,3539038),(683,14351864145614343323654),(684,11585037196439035723823),(685,14499438098204019736582),(686,14647012050793696149510),(687,14315123789751604543522),(688,2312442300355490579888528234397714),(689,14942159955973048975366),(690,15089733908562725388294),(691,15089887040847405711394),(692,3449143),(693,3481903),(694,1139513522008572042),(695,3547451),(698,3514641),(701,3350805),(702,11437526291494759424041),(703,7969808679346547925142),(704,163425615864559321056148537350),(705,3318043),(706,3350811),(707,3416349),(709,3514653),(710,3547421),(711,3383583),(714,333304857412976654),(715,12322861942083848118286),(716,51679127060494),(717,14499591230488700059682),(718,423371354281426970),(719,14794739135668052885538),(720,14499591248083033849922),(722,139104933011672),(723,3186983),(726,3350823),(727,3186987),(729,292766964282376209),(730,32340979549720044529565710),(732,255044061059643067450268180494),(733,3547439),(736,3186995),(739,3350835),(740,3383607),(741,86322065752122),(744,3547447),(746,9150548929847785488473),(747,3350841),(748,125358554357905),(749,1121502422638190760),(750,544992735825428536),(752,13872496542762679066649),(753,13208332681419566800943),(757,3547457),(758,14647165200672710262850),(759,2028448957264014187361744988487686),(760,3318099),(761,3318109),(762,14942313105852063088706),(764,15052993570294320398402),(766,12322888965331752198158),(767,3383631),(768,76472970675220451356410024),(769,139104932429854),(770,3514703),(772,3187027),(774,80273610948638),(775,9335174031210213744855),(776,3383639),(777,3449175),(778,3514711),(780,307039356319737415769300418588),(784,1089951383434608754),(788,963869287847886934),(792,14094123146),(793,3449191),(794,3481959),(800,3416427),(801,3481963),(806,71334740861516989502693515),(807,136905573965977),(808,3416435),(809,3449203),(813,1288077325875011610),(815,1585320401054597151),(816,1338782651207984607975840436797446),(818,1026919683100868776),(821,1441187618846343197),(823,2892111),(824,563013732344250460),(825,3440734),(826,3473502),(827,2454431560583041301546289728946210),(828,139102986395821),(832,139104597016749),(837,1135024762164027481),(842,1121530462466654360),(843,1117010367815032890),(847,1135041812513849533),(859,118761684787223),(864,76473745663674071199154376),(878,102816283836554),(879,9335174031210213695688),(893,9335174027361922941128),(894,1139516821147566234),(896,819735405792378934),(901,14161502355),(903,14315123807345938333762),(907,9150404767373528104990),(911,133605831188693),(913,9298276039463032750258),(915,1012721393541574235948121702410),(917,1135006073687965820),(918,103366643826845),(919,846779544618852499),(922,6442835990),(924,1026931779137937562),(925,13651153627726985224245),(926,563016481593065532),(929,13208413748962376736809),(944,133605428486346),(957,864790096045736000),(992,1135043461781430389),(994,963870386016215063),(1005,133605160050886),(1006,125359158403281),(1007,2629919),(1009,563001634830286877),(1010,3449209),(1011,1026940026482163865),(1012,52174511276858908223245567086349860904),(1013,2892063),(1014,544999332895195192),(1016,53332622901328),(1017,4243233078744483151910),(1018,1026940026280878283),(1019,3547423),(1020,11142297321521979711530),(1021,1094478076094898346),(1023,12282380311),(1025,108205613165563492789141574),(1026,59485386955573298366970991795922845730),(1027,1094477525801844870),(1028,282280554095039643588122443794),(1029,11437526296992653131814),(1030,11806479192865622130736),(1031,14020088512500382261301),(1032,6288294709540321106910483858055195),(1033,4362567728),(1035,136904768675993),(1036,963850593868234838),(1037,3514721),(1038,3481935),(1039,3416379),(1040,117570471175457090184601610),(1043,94909679945352030299062331),(1044,1292563332980850710),(1046,16980418780),(1047,46),(1048,3209985700644520189978),(1049,3800452647788931833870),(1050,9150548936445525671993),(1051,139103523545288),(1052,1117010367546597430),(1053,3416445),(1054,3514655),(1055,136905573982361),(1056,1121529912374952103),(1057,1116998272918749241),(1058,2434136759790973803798492227059736),(1059,16980418748),(1060,12953542829),(1061,16309330098),(1062,1139516821147631770),(1063,118761685434515),(1065,1139547611231699122),(1066,2744607),(1068,8929061886975671803965),(1069,1288077325875011598),(1070,63228831621150),(1071,133047819984926),(1072,63228831621216),(1074,102265051201563),(1076,2040037),(1077,1121521666105204940),(1079,1441187618644942865),(1080,95),(1081,1089973376687440040),(1082,950361788171845811),(1083,2028404384168011861222355525255174),(1084,2170465435547780508135207559380998),(1085,13872496542212319518776),(1086,13208332681418425950255),(1087,1135043453391888414),(1088,11142315338119445266446),(1089,1116998267818156087),(1092,13651153631026661179442),(1093,1135028616293875868),(1094,175934544551992),(1096,136351925076011),(1097,11806461178466844139537),(1098,136903694131305),(1099,76472675203004965367324728),(1100,864757652734271518),(1101,1139536064144818376),(1102,1117027414004408500),(1103,2373289537630070031098943830769682),(1105,139100838338653),(1108,11585073225236054728730),(1109,297137347420983308888509530152),(1111,122406174417886809864421391),(1112,3948026603128125538351),(1113,139102315061402),(1114,115462278439051),(1115,1139544860908855483),(1116,1139547059998621724),(1117,133605092835482),(1119,134704738697353),(1120,15906463915),(1121,14765670604),(1122,105560834596928),(1123,13208990271837423026246),(1124,1914056233065988110),(1125,123617277192009961460531234),(1126,1094477526070542490),(1127,9335169527061367455961),(1128,9039899997201130422428),(1129,133605160050838),(1130,123616539322239865447612450),(1131,133605831123098),(1132,118211594494102),(1133,819734300642762767),(1134,14094540954),(1136,4612231017210527285304),(1137,1292566082363932698),(1138,28411823044005510452002830),(1139,1441220604597829661),(1140,544987236320862256),(1141,7505387856700126030729720984199195),(1142,109412682498185),(1143,106115422724249),(1144,1441220608355999797),(1145,10551960980964509982742),(1146,203417369329699),(1147,436897547735875654),(1149,3407966),(1150,563003286044213277),(1151,100616656593031),(1152,423371354281492506),(1153,423370803921633306),(1154,118761685926088),(1155,423369154989801494),(1156,12282380456),(1157,12507189738243388162054),(1159,136905573966035),(1160,1139547611231781084),(1161,14020647011082119643196),(1162,9298276039463033012434),(1163,891425031574011810672575840326),(1164,1089975025887764626),(1165,1121514519011147976),(1166,11437373169657520209951),(1168,157232243359761),(1169,139104933011688),(1172,51679127093270),(1173,106115422724241),(1175,16616688747293212372292601788047179791),(1177,12281339927),(1178,837769589873303595),(1179,63140865388218089759925032312006836290),(1180,259998239548003133278107533346),(1181,1630361895557636173),(1182,13318999609771288756258),(1183,16711876777),(1184,106115422855328),(1185,14764564507),(1187,9335169527061367455956),(1188,118211594018951),(1189,15975704609030874193934),(1190,113652309244507546731610184),(1191,8929066404872709161106),(1194,14942785992609566883906),(1196,1139544311555875029),(1197,972895730301067417),(1199,1504253958830006342),(1200,14765695186),(1202,15839592529),(1203,8296332500252484392701897606357010),(1204,846853145309238579751365017670),(1206,1378133375638200343),(1207,111838108835827811588161620),(1208,1089988771796639931),(1209,12953297041),(1210,9298276039463033053394),(1212,14765211723),(1213,1089992070465749196),(1215,125359158263965),(1216,1121529913046376658),(1218,16711876809),(1219,139104597278893),(1220,12618090908207934595091),(1221,1121521666105114777),(1222,1441220604597854264),(1223,1441220604597854256),(1225,136354006221005),(1226,1139540462862344349),(1227,963849490866233359),(1229,1026935627563204762),(1231,1117020815256895700),(1233,100059182391311),(1234,13355924648406880313355),(1235,1139547061408727245),(1236,139104932790453),(1237,76473745668182069678473425),(1238,436884902009831455),(1239,1950089428668301334),(1240,1135044011537268916),(1242,1089954680828477532),(1243,123615100291544634567647238),(1244,14020966716625669070901),(1245,117269494144196338226946082),(1246,1639378441399312428),(1247,1441187618846318617),(1248,122105197422654854925770786),(1249,13651113095330338922551),(1250,139100771664029),(1251,133605831155925),(1253,963872585039691799),(1255,120957755932811),(1256,8966135548799832473746),(1257,14020088509751536091181),(1258,118211594076294),(1260,133605831139506),(1261,133605831139509),(1262,16616688737389691836617105506075492358),(1263,8966135551548611543186),(1265,8929061901821495361670),(1266,2089335797133173826439968242941962),(1268,1876088),(1269,1878064824006098994),(1270,423364756406353958),(1271,11437499272096421175334),(1272,29922832695026112912244742),(1273,8929061901821495361679),(1274,1878064273109434418),(1276,100062000963623),(1277,170157800717126471842226497721177003540511),(1278,9664061455),(1281,12617969311018801094687),(1282,117653515919375),(1283,702614322387607579),(1284,12987070831177568550941),(1286,134156727894231),(1287,562985691509047338),(1288,105557411618831),(1289,1630433370859986986),(1290,837768498281513018),(1291,98967590600734),(1292,9335169527061367193780),(1295,117660629655616),(1299,846779544618786955),(1300,819718361281486902),(1301,413),(1302,891425031574011810672575963208),(1303,4362534960),(1304,321),(1305,16980123835),(1306,6510313552),(1308,120960373448861),(1309,6510313560),(1310,53332488675353),(1311,98967590600806),(1312,129757942128728),(1313,5906235422),(1314,1139544861445783740),(1315,13355929156955920621615),(1316,139104060145757),(1318,423374102792110105),(1319,15368659031),(1320,136353804386393),(1321,134702456807590),(1322,684613670324084766),(1323,1089954680358510679),(1324,16980123821),(1325,1089973376687440038),(1327,1117012018358452376),(1329,14094123101),(1330,7969808679346547925128),(1331,12953264273),(1333,423374103060545565),(1334,12322888965331752443921),(1335,13208386729564038815782),(1336,13208337187767973240879),(1338,138546787311687),(1339,1441218405574606903),(1343,118209782366361),(1347,9150404784419448447030),(1348,133605160050823),(1349,123615100178952994481725446),(1350,120959836577949),(1351,8412557571358597644445),(1352,133603213631623),(1353,8412557571358731853959),(1354,968374535332282392),(1355,118209782366355),(1356,10335526995),(1358,1135044011536842921),(1359,9150404801458388541468),(1360,106115557187614),(1361,20771215915288153484462613428554760226),(1362,133605092581515),(1364,98967590600810),(1365,139102986543292),(1366,1116992771199459367),(1367,1094500068206264470),(1368,133606300901577),(1369,11437373169657520111647),(1370,3367548648892260790728930442054176270729756678),(1371,6442835983),(1372,11437247068317056942099),(1373,428),(1375,157236605607958),(1376,157233317142550),(1377,3154370586),(1378,11142653108091565236238),(1379,963817602411536399),(1380,122408351372412926619615298),(1382,4362567736),(1383,123315045737123898500644930),(1384,846779546430816403),(1385,123617129618052973334986786),(1386,1914089222441812010),(1387,68723839295536),(1389,819734303528853558),(1390,117570471193471488694116358),(1392,16616688732437931716369072554770653190),(1393,13208337187768711651403),(1395,12953297049),(1397,1139547611231649980),(1398,960671695881713977011655163933),(1400,15532622434706970304559),(1401,110025605586145804856688682),(1402,163425615864572832405390508047),(1403,105559425024022),(1404,1711473969662427228),(1405,15369650290),(1407,123314123386407213708361757),(1408,1012665177679282903948303024157),(1409,15975704552955713871886),(1413,206716307021912),(1414,846779545893945483),(1416,1121521666038071500),(1417,6678442016945168629896),(1420,1002751380978961247444312219663),(1421,4243174508307478405146),(1422,6235720156976914792593),(1423,1612345298024849446),(1424,564566249851307184059699069068),(1425,64684505060910222651138134),(1426,245127845548352407913040568330),(1427,108203104088588605979025455),(1431,64987585048018074974879833),(1432,102258474082319),(1440,133603213631638),(1441,1089950282312065105),(1443,1135009369000632363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfaa0adc87102b5 0x21c423542ef90e2 0xd264388466863f 0x11a20acc87102b1) (w 0x21c41f7435790e2 0xef643883f086c3 0xe421f5c87107d9 0x21c41c9439190e2)) (q (w 0xe3e438838e8727 0x16621cac8710729 0x21c43f143ed90e2 0xfc643888e487df) (w 0x23ca215c87111c1 0x21c4483446790e2 0x11ae43887ec88d3 0x19ca236c8710aa9))) (q (q (w 0x21c447d447590e2 0x129643886748917 0x240a25dc87112cd 0x21c44b444cb90e2) (w 0x145e43889288a0f 0x1fc229cc87112bd 0x21c43f9454390e2 0x13c643884f08a8f)) (q (w 0x19c22a4c8711499 0x21c4480455590e2 0x166643888e88ae3 0x27ea2d1c8711161) (w 0x21c44f645b790e2 0x179643887168b7f 0x16e22fbc8711065 0x21c457b45b990e2)))) (q (q (q (w 0x1676438859c8c3b 0x2c6a313c87114d5 0x21c401e462b90e2 0x165e4388596807b) (w 0x1772317c8711411 0x21c447e45dd90e2 0x35e43880d68caf 0x144201cc8710071)) (q (w 0x21c444b451190e2 0x19a641686c08cc7 0x1b82336c61506c1 0x1d4a05dc7c50176) (w 0x137e3cd86f109be 0x56a338c19508e5 0x1adc1c9467380f2 0x102c20785f88ceb))) (q (q (w 0x296c529852c8cf7 0x1a6e04486f48cfb 0x3a326c4c50c99 0x4e4006469d83ba) (w 0x1a9e08f8158801b 0x17ba067c0cf0ac9 0x27722f7c3c90156 0x28c024801b0366)) (q (w 0x56c0ac81ff03fa 0x1ade12287f70b76 0xbf2337c66f06ad 0x1ade2f582ff0d6e) (w 0x41406385d9012d 0x1ae658e800e820b 0x27a35fc7f708d9 0x1ac360c14d021a))))) (q (q (q (q (w 0x1c160e784ca8d8b 0x2582384c0890b29 0xd221eec3dd07ae 0x4dc05b47138822) (w 0x1c5e01c8782816f 0x1c6e10d811f1061 0x1f4239bc6030ded 0x1fdc0ac47b588de)) (q (w 0x191425f46078c0e 0x74c0e584708fc3 0x7ac0f182a083a7 0x44e1e8811288e3) (w 0x230a1e8c21b04cd 0x181c1c847e38982 0x14a629484d08c0f 0x111e22584471621))) (q (q (w 0x562267c4cf0a61 0x17dc3a2453180ee 0x145a3f6cac50ed2 0x11d23f7c4330232) (w 0xd5a3f8c4d90ca6 0x18541de47f38872 0x1ff64f5848a877b 0x2006374899702b1)) (q (w 0x205640c812d15a1 0x43a411cae703f5 0x208a018c03101e2 0xb745914823826a) (w 0x20ae09a80e8904b 0x502049c0931641 0x4520a0c15f0066 0xcc0af81410046)))) (q (q (q (w 0x43c06384208283 0xcc0af81c306a2 0xcc01180250262 0x1ac1d1809e8263) (w 0x27c027808a86a3 0x24c06385d8809f 0x57c3cc804f02be 0x504098882b0066)) (q (w 0x22e061814c809f 0x262c0a788351119 0x45c3ba87990fba 0x197c063862d0bd6) (w 0xd4404e83970bb2 0xcc3ca815f0f32 0x1ba441580e911de 0x57c08b4093809e))) (q (q (w 0x24e04983fd0066 0x24c06387990bb1 0xcc0af804f013a 0x30c5868818809f) (w 0x13c41280690296 0x24e0af882301d2 0x2052098c7dd0139 0x18a4062814b00c6)) (q (w 0x13c412815f1046 0x2992049c09301d2 0x52c03486290262 0x13c4128799029e) (w 0xbc0af882301d2 0x1a408241318126 0x1e6409880c50c52 0x452082c15f009e)))))) (q (q (q (q (q (w 0x1a40a880970fba 0x57c3cc80c50c52 0x24c0178105021e 0x208c074804f104a) (w 0x1cbc07f409382be 0x13c4128023025a 0x43a011c09301d2 0x20940af814b0122)) (q (w 0x8c04980e9009e 0xbc2ec809e8047 0x289c40c40918f32 0x31431480690122) (w 0x20ac01180c70186 0x57c02788250126 0xb54155402381d2 0x24601186a8809f))) (q (q (w 0x24e16882d30c51 0x25e374808902b1 0x1a5207fc6430949 0x3a2082c5a51316) (w 0x18d425241159466 0x4c64c585a4825b 0x246364827b0121 0x5063a583ef145e)) (q (w 0x1d2c37480bb037d 0x6fe05d82648297 0x15821f7c0a50ac1 0x56437445618482) (w 0x6e449c46958232 0x205612c84728e5f 0x11aa40cc6051575 0x46440048238502)))) (q (q (q (w 0xbfc16580909003 0xbea048c74b05fa 0x9ec33d882b9196 0x110c36480230d52) (w 0x1e1c3868797087e 0x142426748318e96 0x1b245808afe899f 0x29441a682fb0046)) (q (w 0x1e8c26787a1106a 0x1e5c10382031062 0x176439987870e1a 0xff421c87950f32) (w 0x133c3d0483185ea 0x20c40a085990f46 0x28ac31185e70e96 0x28d421c87990bb2))) (q (q (w 0xe5c3ca854307fa 0x110c49586c88283 0x5043ba8a330f46 0xe5c0748795146a) (w 0x133e4cb85f68283 0x1e7c3ce812d164d 0x1a5634a84349063 0x1a5421c8a350f29)) (q (w 0x12b41ac838d070e 0x151c23784d1096a 0x125c3cf819f0f3a 0x1d2c399879b1062) (w 0x1294321846d0fee 0x1bf418d84549063 0x20041bf899b009e 0x8241ac87750d2a))))) (q (q (q (q (w 0x4cc0ff8391038a 0xe5c0a0868700f6 0x16ec3fb86051062 0x1e6c0cf846d1576) (w 0x1ccc3cc874b01d2 0x4fe08a813f009f 0x1ccc0e28a050401 0xaac08c80968283)) (q (w 0x173c2b5883d0282 0xa9c10782610b9a 0x25e39980e90e96 0x10bc37480890d29) (w 0xabc4e786dc8283 0x138c27388d10282 0x163c2e48261041e 0xac417082fb0bce))) (q (q (w 0x67c314813f012e 0x1ccc23b879b045a 0x1dd4074804f0e96 0x10b42734097822a) (w 0x1764268413f8552 0x148434384970283 0x17242f3865d10de 0x67c09f820f04c2)) (q (w 0x1e8441a84770f36 0x154427485050e66 0xb7c26186810a9a 0x13c3cc874b012e) (w 0x25e08a877501d2 0x4563d18a3111cd 0x14b41fe862f0f29 0x4fe04b87a3106a)))) (q (q (q (w 0x22406d88790401 0x128c3d082770dd2 0x1d2c3c38797035e 0x1b22116c46d0b76) (w 0x8b40498825027e 0x99c1308493003a 0x83c31185d10c6a 0x67c515846d094a)) (q (w 0x1e6c3ce873309c6 0x3a4027874b08ee 0x28140994093892e 0x18d429e84910952) (w 0x67c51584a50cce 0x1d2c116c79b0f3a 0xac424b80970f46 0x24e417809309d2))) (q (q (w 0x25c08a442d8606 0x28c444941158eea 0x45436480230d0e 0x11a208ac7750e96) (w 0x270428b83ed1632 0x8920aec8f102ba 0x1484021801709ea 0x55c0ad826304ca)) (q (w 0x17a42c785c90fca 0x1e5c05d815d0bce 0xa4c3a587870e1a 0x25c3d1804f09a6) (w 0x1dd43d0849701d2 0x1b220aec6e9106a 0x1a1c2f3802311ce 0x25c3d185111456))))))) (q (q (q (q (q (q (w 0x1e8408a815c84c7 0x456216882f106a 0x5420aec263037d 0x25fc03781530216) (w 0x1b2419286a9026a 0x1dd409f83d704f6 0x83c13088490a5a 0x1e643a584e309c2)) (q (w 0xd5431484a10126 0x24e251804f01d2 0x133a085c2f70459 0x1d2c24b810b0122) (w 0x5743cd80970f46 0x24c27488490eea 0x179c31186290ba2 0x11dc515835508da))) (q (q (w 0x3a4027874b033e 0x20bc08a879b0946 0x1d2c50285f6809f 0x8c31786c88123) (w 0x14bc3ca86a907fa 0x202c13087a104f6 0x28ac23686230ba2 0x67c02780970f46)) (q (w 0x24410486870e96 0x299c05d4091841e 0x42e3a582670127 0x45608585d108d9) (w 0x10e42cb83590d29 0x2aec51a87f70c0a 0x1e5403d839d08da 0x2443ba81150d0e)))) (q (q (q (w 0x2463a5819f041e 0x8c354827b0295 0x265c0ff40238e96 0x67c01186870412) (w 0x28ea011c5bb0e96 0x20d4297811587fa 0x8c364844311ce 0x13c04b87a30eea)) (q (w 0x1ba2011c46d0bd6 0x992027c25b1582 0x67c085804f0126 0x2b1c100404f8e96) (w 0x1a1c40082af038a 0x1fdc2e88023009e 0x67c074846d0b76 0x1e6c04887950e96))) (q (q (w 0x72c43b40238e66 0x5641508045002a 0x207c55d883d0a2e 0x10042fc404f8916) (w 0x15143ad409187fe 0x25e2218a348127 0xcb4074c66d1575 0x4fe27585548217)) (q (w 0x52e1cf83a10e1d 0x42c31983fd118d 0x576196846f08ea 0x1d7207fc0ff0965) (w 0x1bd20dfc76f04fa 0x132a116c75710b6 0x73c2df42638436 0x18c21aac76d0f9e))))) (q (q (q (q (w 0x4de00581370e16 0x55a1d0c44f1519 0x2241ca442d8fd6 0x10d44458436885f) (w 0x132e23787f08953 0x1bca214c4290bb5 0x1bd437486f102ba 0x1ea2267c46102bb)) (q (w 0x243c1e144e390c2 0x8c426744f587b6 0xeae1d580f9019a 0x184c51d8a9907d5) (w 0xeac41744cf88ea 0xca44aa81828757 0xea40cc83f510d6 0x57419a83cb09e6))) (q (q (w 0x136426e848f0922 0x1294328863510be 0x19940ee882f0916 0x125c25084a30de2) (w 0x89c10789b10df2 0x21a41d58005019a 0x1bd437686e70db6 0x61c006415d8462)) (q (w 0xeac0ae8603001b 0x21a4006415d90d2 0x13041d184d0801b 0xd4c08488bf0076) (w 0x128c49f852b0386 0x9a4113800d0cca 0x3643483ab000a 0xee435898b01f9)))) (q (q (q (w 0x5a400f89fd07d9 0x28ea00fc82f019a 0x3d427a873514c6 0x33415282dd003e) (w 0xff4214882f02ba 0x1334251866500ce 0xeac00288690076 0x8c400689b1045e)) (q (w 0x13140f8401f844e 0x8bc01d8067003e 0x128c33281d9000a 0x21a4118800d1362) (w 0x1fba00fc3ab044e 0x14b41ed83e1019a 0x89c006815d003e 0x2154217400d8462))) (q (q (w 0x217c3f8401f9582 0x9c2033c6f50de2 0x2a74332400d801a 0x27a407ec2270462) (w 0x100c31741098a2a 0x145c499857082bb 0x36006826c82d3 0x5e20ecc3a905dd)) (q (w 0x1e020bcc7fb034a 0x6963bf877d0996 0x269a117c37b0aa1 0x142452242698896) (w 0x100c1a442dd8636 0xe2c02882ee8653 0x2bfc22f807f010a 0x8240a0868e866b)))))) (q (q (q (q (q (w 0x76619681d88283 0x9ae07881ab04d5 0x420d5c1ab0019 0x1640bc43ab8272) (w 0x5e6170872c80b3 0x3da1f0c4ff09c1 0xc8c16e40f7800e 0x2de00580b685bb)) (q (w 0x1cba01fc31b007d 0xc6c01b432388fa 0xc6e18785ee806f 0x1421fac15f0d89) (w 0x5c40e94051861e 0xe628a803883a7 0x50201bc3a5006d 0x106c54441418f72))) (q (q (w 0x132e44c86e08853 0x1802266c2c113a5 0x1342270c2d7108e 0x151418c834f098e) (w 0x11dc273434f81ae 0x108c1f983030d3e 0x41c29583df069e 0x34549816d08ca)) (q (w 0x212407e826f0612 0x35c28a89e90a8a 0x108c1f984e681fb 0x26c40c3834f08ee) (w 0x9541ef81071212 0xa4232852b0a5e 0xc24181854504de 0x2242da402981ae)))) (q (q (q (w 0x83c3d586eb0ec6 0xf418182b10052 0x2afa014c0fd032a 0xac42ac85df107a) (w 0x334136820f0606 0xa407e876304e2 0x20bc01e87ab007a 0x1bac38986f68053)) (q (w 0xefc11a84e6807b 0x3f6435852e81af 0x892083c39d1469 0x132c37b416d847e) (w 0x6fe0df874484ab 0x7be57581ef1221 0xc8a136c27d1319 0xcb417743238cee))) (q (q (w 0xefe14382fe869f 0x23b2166c2450599 0xf7e04d809902be 0x7ee0fd80290045) (w 0xe6c56743f381ca 0x157a211c349063e 0x6dc2a089b903d2 0x1bda232c2fd05f6)) (q (w 0x29fc263c6990516 0x91e19f824689eb 0x159c06081e70285 0x79e18b85f90af2) (w 0xff42018a8903f5 0x64e0c984ae8a0b 0x1ba405d84070215 0x73c2ce452b8d32))))) (q (q (q (q (w 0xd5c12383488af3 0x179c31182fd05f6 0xadc2c8858f0b0e 0x197c2008afe848f) (w 0x71c2af458786ae 0x71e13a82791376 0x7360e680810265 0x12b206fc0df1571)) (q (w 0x12422cbc36706de 0xfda2dac1bb0366 0xc021dbc3b7082a 0x964406430188a2) (w 0x28ac2d185bf0bce 0x1da220ac2b9039e 0x1d52228c76b08de 0x100c2a145cd9452))) (q (q (w 0x176e0e787f88b9f 0xe522efc63f093d 0x12ac57845e98c0a 0x20641ca813308ea) (w 0x16c40eb45ef865a 0x19961dd89488c03 0x412336c39b1469 0xe742a1410589fe)) (q (w 0x1a5607882708d0f 0x11b410480770d6d 0x7c41c081508d3f 0xb41fc406f80de) (w 0xe064ba802a83e3 0xe3e31185ff071d 0x56c0ab807315b9 0x232c1418acc8bff)))) (q (q (q (w 0x1aa63dd87210ace 0x2ca362c9bf15c1 0x3943cf8a350872 0xa43ab8b4308c2) (w 0x1b2639f87ad0dea 0x1ae60b289410d71 0x1ad406a84610e7d 0x1b2435c80290eae)) (q (w 0x1bd405a822b015e 0x8ac48c83028457 0x299c348422b8052 0x14c635f873f0a62) (w 0xa43ab81330f91 0xabc0e2869100ee 0x14c408c873f14ce 0xfb203bc6f50456))) (q (q (w 0x8ae014875701aa 0x1a6c03b86f50d6a 0x22411540778e7e 0x1a9c57386d48457) (w 0x8ac35a8abb107a 0x1dc3b686f50112 0xe6419140778e7e 0x92c0f283d30682)) (q (w 0x28bc23585dd0a86 0x1e443908acd136a 0x1ad420887810516 0x354560422b80ee) (w 0x27041df85668647 0x1c8427c89b90972 0x1e0439f87bb0f22 0x128c34e43bf80ee)))))))) (q (q (q (q (q (q (q (w 0xa0c29789a90ace 0x13e63dd8721050e 0x3241b1806302a5 0x114c0598a8d0632) (w 0xb1436a8135089e 0xac44e082dd047a 0x1f5c27c8acd145e 0x19ec2fa87cf077e)) (q (w 0x103c41d85e70732 0x28ac51a83fd0816 0x1e443908a3b0916 0x1ad439f87bd0f76) (w 0x8ac3ea80770f02 0x2cc51e879e8167 0x13e43eb40b38d6a 0x17d44e083bf05fe))) (q (q (w 0x1eec3c887210cf6 0x1f5403b87810e7e 0x54e207840b07fa 0x54c1b3836f0961) (w 0x179c4df87cf039e 0x28ac51a86431076 0x1db451d84a50916 0x1e0435a873f0166)) (q (w 0x1bd2059c22b00ee 0xc9c1fc80cd08c2 0x2aec302873f0726 0x118c3cf873f0d36) (w 0x54e05983fd14ae 0xd543ab81950cf9 0x1cfc03b87810a92 0xbfe17b87e885bb)))) (q (q (q (w 0x1f5c4d482ed001d 0xbfc566898d10b2 0xa4c3c087bb127e 0x27c402384b085db) (w 0x11cc10c80150a1a 0x9840998265131a 0x18ec176827b033e 0x80c103859b0f92)) (q (w 0x1f543dd872105ba 0x11d4319856f0ba2 0x73c14984a50c86 0x11b42f589bf0f9e) (w 0xb7603b87810e7e 0x26341588aab0fad 0xbfa176c781159a 0x80c10382ed04f6))) (q (q (w 0x15bc2f587810f76 0x1f3c0e7807708da 0x114c3eb42ed8e7e 0xbf44c782b110b2) (w 0x104c435841705da 0x11b42f587810f7a 0x153a17fc29300ee 0xac40ca87d70a16)) (q (w 0xbf41aa898f0eae 0x11b42f587810a92 0xd56149873f00ee 0xd5417683dd12f5) (w 0xb763ea82dd05fe 0x1eec3c886a90845 0x80c55d881b0f02 0x1dc3c0873f040e))))) (q (q (q (q (w 0xd3c07e879e85db 0x13443f184c10752 0x6d433c800f0946 0x1ef43e482ed0fae) (w 0x1db455d86150faa 0x150c1cb836d05ba 0x1a6c0ff40fd8872 0x15243ab800d032a)) (q (w 0xdb416e876d01fa 0x2cc21c81530a86 0x8ac3ea86b50f02 0x1cfc03b846d0b76) (w 0x81c1438a2e8167 0x40c2ba808e81fb 0x82434385111576 0x1e0439f807b073a))) (q (q (w 0x1ad4059869100ee 0x31c4cf408f8f5a 0x1a400780310386 0xbc012809f1626) (w 0x1b02012c08f02be 0x9404e403182be 0x57c061810d0c42 0xf141924025811e)) (q (w 0x43c4e080350bea 0x53c15889ad050a 0x8b40188063004a 0x1f9c4c5879f0faa) (w 0x118406687bd07ea 0x1c8423687910d6e 0x2240ac81190f76 0x23c0af883d0e7e)))) (q (q (q (w 0x150c1cd8399072e 0x206c3d683490872 0x9603b87811576 0x9c0348037001d) (w 0xd4404e809f064a 0xc60af87bd005e 0xc9400784c50709 0x27c02b80350066)) (q (w 0xc431080630136 0x44406180c7018a 0xd241cb8439004a 0x206c3d687bd0a86) (w 0x2aec39f8461019a 0x1932012c08f02be 0xc94007806f0292 0x15402b80350066))) (q (q (w 0x1884031809b013e 0x31c06285d90062 0x4440af87bd0186 0x23c0af802507fa) (w 0x56408c8461019a 0x2aec41e873f0112 0x2fc1628060801f 0x17e457f89c10ae6)) (q (w 0xe6454585630aae 0x10bc1c88339003a 0x47405182030112 0x14fc1e781e6804b) (w 0x1252018c9b90596 0x25c2019c2010956 0xcc0cf8757165e 0x20dc01a87cf0f92)))))) (q (q (q (q (q (w 0xe641c380310fae 0xf6451d8a350cda 0xd6421a84370872 0x1b54353876d004a) (w 0x81c08c80a3001e 0x22423086b702b2 0x18cc2b5883b0bce 0x11b42c5883d0c0a)) (q (w 0x11d4252848b1456 0x1eec3c887211576 0x1eb4080873f0f7a 0x23404780770f02) (w 0x10e43378390801f 0x9621b843306b2 0xd6431187f30861 0x4640ac86070b1e))) (q (q (w 0x1c8434f4025804a 0x1e0439f87bb0f22 0x3e007869100ee 0x6ec1a1851d1155) (w 0x3e00786f48063 0x28ea019c8c10aa1 0xe2c07440378872 0x198a030c54307da)) (q (w 0x33c33d40638872 0x2b3414b846880df 0x101c33140778a2e 0x1464566408f8516) (w 0x2ce29b84d88137 0xea421a835911d5 0x46405fc8b3089e 0x85c1d684dc818b)))) (q (q (q (w 0x191432385570bda 0x7a40dc84bf0a1a 0x16fc19e80470032 0x11b42dd8a6f0402) (w 0x122c32884a50c6a 0x33e23780ff06d6 0x40e00783bb104d 0x244a086c2c30e79)) (q (w 0x19d433941118572 0x7cc14e414980f2 0x16da0a9c21b13de 0x276400741b5839e) (w 0x1e603c86928387 0x3a0f3c63908e5 0x624153421789ce 0xaec10a829e8457))) (q (q (w 0xa1e0f484bc845b 0x104441188a31475 0xb7652a86f68587 0x8ea176c3bb001d) (w 0x134c287423b89a6 0xd46403800e85ff 0x3a11cc4d30471 0xee4007435589fe)) (q (w 0xe1e26983c2870b 0x3a1d6c3c1001d 0x140400742318462 0x8d611a800e8773) (w 0x3a119c233001d 0x22ec00743bb9082 0xf06269889c877f 0x3a1e1c8d7001d))))) (q (q (q (q (w 0x134c4a343cf922a 0xf764ac800e87b3 0x3a1fac71f001d 0x183c00744078fb6) (w 0x103e36f800e8817 0x269a209c4d3119d 0x271c007443189a6 0x139e4ef800e898b)) (q (w 0x3a27cc4d313c5 0x134c4f944ff93b6 0x7060e0800e8a03 0x3a285c853001d) (w 0x2a24007450f8e46 0x15ce506800e8a63 0x116a2bac4d30f81 0x2a44007445b89a6))) (q (q (w 0x15362a6800e8b17 0x3a2dbc4d31431 0x274400745ed9246 0x183e552800e8c0f) (w 0x3a0a2c145001d 0x2abc0074345868a 0x191e558800e8c43 0x21ca2d2c5a5001d)) (q (w 0x134c0c4464d89a6 0x19b65a0800e8313 0x3a134c4d304d1 0x32c007406d80da) (w 0x19be3b0800e8197 0x3a33ac4d31231 0x233400741ad835a 0xf861f0800e8cfb)))) (q (q (q (w 0xf6a334c669001d 0x4c400743db89a6 0x1a1e26989b08263 0x3a0d2c4d30349) (w 0x134c4a7405980b2 0x10a6214800e8d23 0x3a033c4d300cd 0x2604007469b9096)) (q (w 0x7be0f7800e8d3b 0x3a282c505001d 0xc0400740d781ae 0x416082800e8603) (w 0x3a354c8d3001d 0xe0400743b7876e 0x3e332800e8703 0x18c2115c4d30455))) (q (q (w 0x9ec56644d385da 0x12942378ad48ccb 0x1dac2a387688d6b 0x1bcc42e8a468d73) (w 0x92c3fe46c18de2 0x11b42b782150ab2 0x1da459387448497 0x86c0d246c98ed6)) (q (w 0x2c9c3a346d58e8e 0x1b7e32a83d48dbb 0x1b763be86dd0efd 0x1d6a37ac21b0e09) (w 0xff401b470b8cae 0x1d32389c74d0e1b 0x1c7e36183fd0cae 0x13042a585271481))))))) (q (q (q (q (q (q (w 0x1d44435874d07fa 0xff43a6870b0e26 0xff432b44c18d86 0x63415345278d86) (w 0xb5c45b83c104a2 0x198a128c5270eb6 0xff43a887e70226 0x1d6c21887470eb2)) (q (w 0x13043a682510e3e 0x80c28642518e26 0x189c07e86b50506 0xadc37f8753159a) (w 0x24d43aa83650e8a 0x9a420d86a1105e 0xf06128875b0d86 0x21ac3f381131599))) (q (q (w 0x1b0c15b82f50ea2 0xf02218c2510e8a 0x297a1e0c4310e3e 0x19dc57143198632) (w 0x25bc25681cb09de 0x1bfc3a985cd0d6a 0x190c23a86530c66 0x1d3c18b860b094a)) (q (w 0xff42a183e50e92 0x12b219bc755066e 0x226c1ac87550b9a 0xc6419b8325076a) (w 0x110421e8413096a 0x28ec321875b0872 0x1d443ac84a50cae 0x404128874507fa)))) (q (q (q (w 0x24a19bc6c30e9a 0xf043a383fd0cae 0x24e19b86c30e9a 0x1d6a086c4430219) (w 0x106c3ac810d04d2 0x1d3404986a10fce 0x1b0c3a882510e8a 0x1b841a683348127)) (q (w 0x11043a486ff0e9e 0x2aec3fb8615063e 0x24c011875908da 0x28b2086c3fd0d86) (w 0x11d431987530b9a 0x145404980230e9e 0x1d3c1cd85f50c7a 0x43421e84410e92))) (q (q (w 0x24e36183fd063e 0x4363a980bb0215 0x4540498a2b0c45 0x93c15440938e9a) (w 0x4d40a780b10192 0x10aa058c3d70126 0x3261fe87590226 0x45601187c5099d)) (q (w 0x534064837d10d5 0xb5416c875b01b2 0x28e41eb80b105c2 0x24c09a8751151a) (w 0x1d341fe8115006e 0x134201bc093026a 0x1d6c543851f092e 0x28ac0a8865d05c2))))) (q (q (q (q (w 0x1d641bb837b06fa 0x106420d844d0e72 0x4d41fe87510fce 0x43a058c0370126) (w 0xe1c21080c306a6 0x10e40668a3907ae 0x1d341fe8a3b099e 0xdc0118093026a)) (q (w 0xdf404540c38162 0x23742268739070e 0x30c4c5841f083a 0x1d4409a80370162) (w 0x1d1a01bc6e10126 0x1354062408b8612 0x72c15a859d053a 0x167c30d84448163))) (q (q (w 0x13ac3ad87550162 0x147c142828909da 0x4f437f874f0a4a 0x19743ac87450126) (w 0x11b42b784750ca6 0x28ec1b684a50c86 0x28ac31183fd0cbe 0x28ba058c74d0dc2)) (q (w 0x14642fc82b511aa 0x26e27684ef0136 0x17e41e485cd09e1 0x1d2437f874f0ace) (w 0xbf4101882e8187 0xa1414480c3056a 0x2c41a0809b08d6 0x22c32f8a3b06da)))) (q (q (q (w 0x1d6451585e70c46 0xff43a486ff0e9e 0xdc3a286e10e9a 0xe7410485b8806f) (w 0x29c2045c6930142 0xe942688497025a 0x1f2c52c87830116 0x95c01187af0e82)) (q (w 0xe94268408b8986 0x1ec24b86890137 0x1ea423a85ef035a 0x95c3bb87ab13f2) (w 0x2862018a3a80f7 0x22c52c882f00f6 0x10e426182570046 0x134203dc18f106e))) (q (q (w 0x20dc03d8647068a 0x10ca03dc4c3031e 0xbba045c60700da 0x8c235827d143e) (w 0x2c623a861304ae 0x178c10882071649 0xbe444080df039a 0x1eac4fc87a90b46)) (q (w 0x100c22e87771086 0x17ac12b80230162 0x18cc23685d10b76 0x21c2ab40b188ea) (w 0x73406f82fb038e 0x2ab43c1876f1102 0x1efc39287d10f96 0x16ec2f582570f26)))))) (q (q (q (q (q (w 0x8c058846d0ba2 0xbb412b882f03ba 0xac423b808b0752 0x19e44c384e905ce) (w 0x130c03d855104ae 0x12844d584d080f7 0x7bc1aa844b0df6 0x1ee261818f00f6)) (q (w 0x1342045c18f088d 0x20dc250808b0fba 0x140a045c18f0986 0x18ac26d81190752) (w 0x128441786c90436 0x13a40c78257092e 0x261c23a86530c66 0x19e426185510562))) (q (q (w 0x502058c07b0116 0x86c36a82fd0b46 0x82440940c384ae 0x20bc061875d0d0a) (w 0x17ac05884d10bb2 0xac4274850908da 0x22c2a88679130e 0x1ec0c484c3031e)) (q (w 0x1d740df8acc8117 0x1dfc05e87c68163 0x86c14e85a31122 0x11b42e8856f0162) (w 0xac40c48257105e 0x1ec045845b05be 0x22e250809a80f7 0x195431f881507a9)))) (q (q (q (w 0x9d413c859f0ace 0x2c610388048137 0x1882034c069013d 0x139c0e1806d016a) (w 0xb8c519811280db 0x21ac3ac83cf0e9a 0x15cc27483fd0fce 0x11dc1e1875100da)) (q (w 0xbb4219843911ba 0xe7404c8682813f 0x2d41c78356816b 0xd2c02b80530e9a) (w 0x14c42038701064e 0x10e41ac8345013e 0x10cc1df88dd064a 0x70c11a82ed0786))) (q (q (w 0x14e3a8847700da 0x101c1f083191185 0x10cc09c81c101e6 0xbb41fd875100da) (w 0x1d6c216862e80af 0x1b0c08c86e100ae 0xfec0668a390866 0x101c3a683fd05da)) (q (w 0x236a02bc75100da 0x1c41fd80210132 0x1b840ab8159019a 0xff41a486230b1e) (w 0x7041bf83830a62 0x46409a813908aa 0x1d4403682ed00a6 0x55a04cc3f50872))))) (q (q (q (q (w 0x18b41a387f7019a 0x1d3404c83490896 0x704370853107fa 0x1d4403682ed0272) (w 0x14e02981190872 0x1d341be80b511ed 0xff426287f5064a 0x3c29883330042)) (q (w 0xd6409c83270382 0x14c337843300ae 0x11dc176875100da 0x17d431e894c801f) (w 0x432010c51f0682 0x262c435802307fa 0x2a1c01040538ea2 0xff43a4874f0876))) (q (q (w 0x863ac836d0e9a 0x21ec2ee83410c31 0x1d243a780c90226 0x11d43f28093027a) (w 0x1d3451d854306da 0x2b6a02bc75907fa 0x1f9c01b805702c6 0x150c02980930ea2)) (q (w 0xda02bc3fd0e9a 0x57c56d403780a6 0x24c02b8425006e 0x14c3a683fd0a86) (w 0xf242e684d6806f 0x1d243a7861907a6 0xdc0498365027a 0x194c1fe874d1476)))) (q (q (q (w 0xff42a1839b08ea 0x11bc01040538e9a 0xd0418b860b12de 0x150c3ac87e50a3e) (w 0x194c3a483650e9e 0x2a1c51d843b08ea 0x264c1f283fd0e9a 0x860298755006e)) (q (w 0x14543aa85350ea5 0x11d432986330042 0x18f42e6848b0c82 0xe6c18b860b1592) (w 0x28ec21d874f0a86 0xd94029874d07fa 0x8e2010c749006e 0xaa40a7824f015e))) (q (q (w 0x14e08f86ee806f 0xd3a02bc20f0d35 0x11d451f8613149e 0x2bec2b983a90c52) (w 0x12240c584830322 0xe340994093831e 0x4d434881c50966 0x8e42a382a705e6)) (q (w 0x63c0c88257033e 0x19043dc846f105e 0x62c48440998916 0x230c386852e813f) (w 0x137426c83a90aea 0x2643a8809f041e 0x4dc23784750ca6 0x121419087b9147e))))))))) (q (q (q (q (q (q (q (q (w 0x63c0c580930f4e 0x21d457d40938322 0x193204cc1910d36 0x283a04fc1910316) (w 0x27c057c69b041e 0x62c3bd84150ea2 0x1d9c0e7818f0322 0x2bc3bd409f905e)) (q (w 0x73c0c781910316 0x21409440af8ece 0x160c2b1813d1102 0x12c4e084a913ca) (w 0x2a410a811906b2 0x168c2bc80ff0b76 0x80c057846f08da 0x1ee451f81cf013e))) (q (q (w 0x24c3b382b9105e 0x1c5423c83210e56 0x6440c5877b0f16 0x259451a4093831e) (w 0x20b421c8487090a 0x1b3a049c7a70126 0xac4174857100a6 0x1d4404c88470436)) (q (w 0x24c01484e10ece 0x14e0c58191031e 0x241423783a909e1 0x13ac21583fd0baa) (w 0x1ee4029872b063a 0x6440c5818f147e 0x15c13040538a2a 0x67c23685d100a6)))) (q (q (q (w 0x6440c5818f147e 0x20bc04980290ea2 0xc741d384d080a7 0x15e24384850642) (w 0x15e02b8a670125 0x1abc4f4828100a5 0x24c014875100ae 0x15e1de8aba80a7)) (q (w 0x8da049c68b0fb1 0x1794372409985e2 0x2be2518816813f 0xa40028ae701f5) (w 0x2f60298324816b 0x22061c053106d 0x14c435400980a6 0x326029840a818b))) (q (q (w 0x25fa06cc053081d 0x14c4c540f380a6 0x43e029889a821b 0x192089c0530c41) (w 0x14c2ec406580a6 0x4a60298a8e822b 0xea098c0530261 0x14c229403b80a6)) (q (w 0x4160298104827b 0x2bb2029c05300d9 0x4842d185570576 0x67437a821b0246) (w 0x242c1d9406d832e 0x42c02b83c70156 0x145c0218085065a 0x25c37c412387da))))) (q (q (q (q (w 0x53612e8a2e8283 0xc3441781cf01fd 0x1b9a0a8c75f0622 0x18dc302830d085e) (w 0xc44398819f092a 0x15a0c5c78d0616 0x8c4187830b0ffe 0x1cc20c7c18b0e92)) (q (w 0xc2c08c85950112 0x1cc20c8c6e7061a 0x64408980cd003e 0x646186830b0dce) (w 0x5420d6c233152d 0x6443c3878f031e 0xc444fa848a82a3 0x13f20a8c151061e))) (q (q (w 0x18cc401418f856e 0x6460a88475041e 0x204c14b800d0ebd 0x12540ca81510ee6) (w 0x1d2401484750c66 0x1e3418583110316 0x5440fb873082a3 0x125407c80390f26)) (q (w 0x145c02b86330f0e 0xc44185847507da 0x62c3a486e7061e 0x644066878d0f12) (w 0x1d24188830b0f1a 0x115446141518316 0x64646280fe8317 0x7060ab87df05f5)))) (q (q (q (w 0x10ca0e6c39906ad 0x1a6201fc3b5007e 0x104451d403d807a 0x8ce47181568423) (w 0x99c559804302d9 0x1fdc2e8865b10b6 0x81c286416d82a2 0x1d3c35b423583d2)) (q (w 0x2240ff816f029a 0x12942b5846d08c2 0x2042ab414d82a2 0x2082040c151010e) (w 0x21e0a88ac30092 0x28bc04181f702d9 0x5b607283ed08da 0x1264247833b0a3d))) (q (q (w 0x11f423d848e849f 0x5d458f871884a3 0x24fc213417582de 0xb66202831e8503) (w 0xb8e077841b109d 0xbf417d81b70fd1 0x1272173c5eb0ade 0xe2c2a142f38c7e)) (q (w 0x24bc2df42f981d2 0x544252856b1102 0xcb429c8a348617 0x16ac04881a70732) (w 0x21417c85630aca 0x118428b83ed024e 0x69e0a88abb0c0a 0x157217cc15110f1)))))) (q (q (q (q (q (w 0x544001430d82a2 0xc3e0a885628007 0x1c9a188c1510ac9 0x5442fa431782a2) (w 0xc760a8870e8633 0x168218fc1510bf1 0x5442ab432182a2 0xcce0a8855a864b)) (q (w 0xcba19ac1510975 0x5444db432f82a2 0xcee0a889e4866f 0x2a2a1a0c1510ced) (w 0x544564434582a2 0xd4e0a88ab4868f 0x1021b6c151159d 0x54422c404182a2))) (q (q (w 0xdee0a888ae86ef 0x2b721bec1511041 0x54457f437f82a2 0xe1e0a885808707) (w 0x8921c7c151126d 0x54422f422582a2 0xe9e0a88af4874b 0x19ea1d9c1510d6d)) (q (w 0x5440e943bd82a2 0x13e0a8804e83a7 0x52a048c1510121 0x544211414b82a2) (w 0xf060a88586877f 0x1a7a123c151048d 0x54401843d782a2 0x102e0a886c48063)))) (q (q (q (w 0x17fa207c1510cc1 0x544067441382a2 0x10560a88aa2819f 0x6d2037c15100dd) (w 0x54403641b582a2 0x48e0a8812280db 0x2d20a8c9af08d9 0x11f401840b58016)) (q (w 0x5ae014816a8063 0x7f2115c2d70455 0x5640fec2fd0532 0x11b441e85eb0b76) (w 0x47c2ce42d79576 0x1bac0a086ba85fb 0x106610e82668283 0x14a20ec2ed0865))) (q (q (w 0x4b453740d781ae 0x162c02c826e825b 0xa242af40598462 0x23c44098a2f0592) (w 0xe9a210ca2b0bce 0x26921d3c32d1312 0x123427d435d86ba 0x8d432c86b5095e)) (q (w 0xae415982f70ace 0x12fa211c4a50c86 0x12341e68a470a7e 0xa1427b852108d6) (w 0xc9419d8645063a 0x199c2d185790152 0xf3625286431456 0xa7614e8049053d))))) (q (q (q (q (w 0x96e2b8825b0a2d 0x45a212c3250abd 0x33c35a4117821a 0xcb420283e2884f) (w 0x10b60ca854687c7 0x10c619685e91575 0x28d2220c8170d31 0x18141cc839106d2)) (q (w 0x90417d43699576 0xc421c8c2210506 0xccc07544478096 0x113606a846081d7) (w 0x26a2229c19f04c9 0x5ec28744598836 0x11dc1e7417d82fa 0x11e646c80bc88bf))) (q (q (w 0xc7a241c1b31089 0x2042af44858ace 0x14c06b83aa890f 0xa423b8429028a) (w 0x2be21d5c41b0a5e 0x199c27487d30886 0x23bc3698a331456 0x2d43694489907e)) (q (w 0x33407784670022 0x1ff41d483f70056 0x20f4244876b0436 0x20fc27483ab1576) (w 0x1bcc01487550836 0x3bc05a80108757 0x1f4a008c3f70056 0x441d48889060a)))) (q (q (q (w 0x86c245865102c2 0x4601487550ed6 0x157c2d8857d03a9 0x11415f837d061e) (w 0x36c131862b045a 0x614353811f01c2 0x44369402b8436 0x1edc38e876b0056)) (q (w 0x1fdc37980290eaa 0x1f44236856f0ba2 0xae47780118756 0x110c2068409071d) (w 0x1edc2758657012e 0x28cc3e98a2b0cce 0x1f44008802b0da6 0x17ec1af40118756))) (q (q (w 0x299c347402b861a 0x150c05ac39d008b 0x4600883fd01df 0x20bc04480b50049) (w 0x4600886f305da 0x443ce80e50a2d 0x2d601487550de6 0x153c063854505fd)) (q (w 0x58417482eb029e 0x2d408c811f0da6 0x120a063c76b0de6 0x8b41338329057e) (w 0x207c2b486231152 0x1c6c2c885930b1e 0x113c369811f030a 0x1edc38e80c70872))))))) (q (q (q (q (q (q (w 0x1e74072810105ea 0x1dac10d86f30022 0x112063c0290eaa 0x1c74200831d0826) (w 0x443ce80e50f6e 0x53e37980290eaa 0x1040c2cae70da5 0x1dac10d80c70fa6)) (q (w 0xa43aa87b70e3a 0xe7c02240418de6 0x2acc2b48588818f 0x1a3c02f81a30286) (w 0x299c14885670f8e 0xac41688aa9035e 0x84c42482a90182 0xbd43db871d041e))) (q (q (w 0x15ec08080290eaa 0x17e47786d30bae 0x172442d801704cd 0x9220eac0e50b1e) (w 0x99c0d98291059a 0x112124c0e5123a 0xc64124404580e6 0xd5c2c980c70ad2)) (q (w 0x199c022862310b6 0x46c1a2805f03aa 0x100c20088ef0da6 0xbd43db871d07fe) (w 0x1bcc08080290eaa 0x10451987d30f3a 0x175c05a81190022 0xebc00c831080bf)))) (q (q (q (w 0x216c50183610086 0x18b431187f70c22 0x1c7402f80e50692 0x1e7437980290eaa) (w 0x1e7202fc0b50022 0x1502039c0110142 0x304158814306ea 0x92410782130552)) (q (w 0xc9418785770ba6 0x174441d885b008a 0x18b431287f70b1a 0xffc04880c706ae) (w 0x1b4c08e811b1476 0x1c7402f807311de 0xa43aa82f50f6e 0x1f4c3ce86f30202))) (q (q (w 0x46400880411466 0xb5401b405f816a 0x10e422186d302c2 0x1f4c05a811900be) (w 0xde01480411466 0x2d2020c4430309 0x1dac57386d3023e 0x1bcc02087d31466)) (q (w 0x20f41b7814e8083 0x1dac55d8a350aaa 0x13a43e983ff0082 0x1e7420187d10a5a) (w 0x24202fc3fd0022 0x11408d80c70622 0xfb428b8a350086 0x1d5407287b70e3a))))) (q (q (q (q (w 0x1e7402086f30052 0x17c47786d30022 0x1e7420187d10b4a 0x3bc1fe80370022) (w 0xde04283368023 0x2aec41e83230de5 0x4435980290eaa 0x642a34011905e)) (q (w 0x12c07f4017802e 0xfa419a40198092 0x18c51d404181ba 0x17e22786ca808b) (w 0x1ea2031c3850d39 0xc72039c10b00c2 0x10ec1cd85070c12 0x150c309881d0a72))) (q (q (w 0x28623a84a51476 0x1ce03984e501d1 0x1eaa05ac4e50141 0x12c21840118022) (w 0xd3c028807f02b2 0x184c40e85390736 0x28ec2a180e30fee 0x42c2368475094a)) (q (w 0x1d9438180c1865a 0xf42063c76f08ba 0x236c2fe40e981ca 0x31c37140ef8d06) (w 0x10b413840c783f6 0x46e24b8a6e8217 0x1d3c07286ff0181 0x18e2039c07301ca)))) (q (q (q (w 0x26ec2104143864a 0x5c40b78200829f 0x7562018060830b 0x20f437b86730d25) (w 0xe4a124cabb0b9e 0x18141f486f700f2 0x2aec12485430b9e 0x1c9409187ca80f3)) (q (w 0x80c173424983aa 0xa4658587be84c7 0x1dc2166c409063d 0xb563b781bf0856) (w 0xba6111837b0b89 0x98e236826315ad 0xd5a175c37d0abd 0xefa17fc399087e))) (q (q (w 0xa0c2b38305877a 0xa3e147828385fe 0x1fdc30283fd0291 0x5262368abb0a86) (w 0x188c19b82ff0121 0x1845158517010a 0xca43b1430d87da 0x39418643358ede)) (q (w 0xd7e04883be86af 0x1d6436b821b031d 0xe740a4418f8ede 0x82e144820a8293) (w 0xd3418f8409077d 0x96c335436185fe 0x28ac2f3811f056e 0x33408c811286df)))))) (q (q (q (q (q (w 0xe16070815a86eb 0xb9a1c9c11303f5 0xdc28b42e7839e 0x36c188403787da) (w 0x26ea1cfc03701c2 0x5640fe818506fe 0xbf615b82fc83fb 0x10d407584390421)) (q (w 0x2b0c08c80190146 0xf941b1882f08c2 0xe406380050026 0x1dac3a2876908a2) (w 0x31e381876f0ec6 0xd3421181a10799 0x80c10381cf1102 0xb5c36986d70d9a))) (q (q (w 0x47c0938369030a 0x188c561808910ca 0x11b42dd8a2b0cba 0x20bc1d5cac3140e) (w 0x26ea1d7c269018e 0xc943df87d10496 0x10bc002801d0072 0xb5c21a835906c6)) (q (w 0x22408c8127024a 0x2aec30284611586 0xea423a865311ea 0x6840fe43639186) (w 0x1ea455b824b1102 0x20bc1b187ab0f4a 0xebc22788c30752 0x2aec41e8a2b0bce)))) (q (q (q (w 0x9a4063846d0b76 0x77c490820a8497 0x47c335822d05fa 0x179c36183ab0c4e) (w 0x15bc55d883d1456 0x1bfc3ac874f08da 0xa2414d804e8417 0xac425a89ad0d6a)) (q (w 0x854274854f0a96 0xea426e84d7043e 0x1734105844f1186 0x1d3c3ac86ff0eaa) (w 0x31c12587530e9a 0x31e13484750ca6 0x159c18c83830399 0x13620e6c2c50306))) (q (q (w 0x73416784ef0482 0x1143a181e50812 0x11442cc8a77069a 0x1dbc3b181bf0ed2) (w 0x95c29987650e06 0x18cc51586230bce 0x10920e6c4750ca6 0x66c0d1835d01b6)) (q (w 0x11bc03b82b3056a 0x1b3454f8a771016 0x63c36886d30d7a 0x15a451585e704ae) (w 0x86c236856f08ea 0x11bc3e5418f86de 0xac45668a771106 0x137426d84e90a9e))))) (q (q (q (q (w 0x28ac2f388c30752 0x63a0cdc4750ca6 0x73410d819b089e 0x31c245864104d2) (w 0x47c45c8434818f 0x2fc365418f8232 0x56205fc119023e 0x554218419b80fe)) (q (w 0x10d41d4835900ae 0x47c365844f1166 0xcea0d1c32d0232 0xa1c29e41cd843e) (w 0x8b62e383608417 0x10241a085971469 0xb5429082c9082a 0x95c13e8a770e86))) (q (q (w 0x1364056822d0442 0x194c32088f1049e 0x17ac40d865d0c66 0x13c451584750916) (w 0x114423684eb1576 0x1dbc3b587710ed2 0x12fa116c7650e06 0xdfc16b86450406)) (q (w 0xdac125cac30112 0x20bc5a38a4701fe 0x11bc39480390026 0x122c32087cd0fa6) (w 0xad406d889e850f 0x247426e84d90566 0x9f453b874308d2 0x194c143875b0436)))) (q (q (q (w 0x11d42f585d10c66 0x1ca43e9846d08de 0x8b43e687d90f86 0x12e42574287818e) (w 0xcec18541cb8396 0x168c0938125042a 0x1efc41788910af2 0x19040e587d10e4a)) (q (w 0x1f2c3e8846f0916 0x31c11682870572 0xa14144820a8537 0x4bc5668667087e) (w 0x82e15c8a2b15ae 0x5cc21242d58e3a 0x15e42d18127024a 0x11fc0f482d5105e))) (q (q (w 0x199c14282890a7a 0x4c5158ad7159a 0x12120f4c2b90072 0x1d4c3a786ff049e) (w 0xa1414484cd0b9a 0x18cc21f843b04fa 0x2b3416a865d0cce 0xae45158475025e)) (q (w 0xa6c27581e909d6 0x4be063822d050e 0x6dc49d83c90909 0x1cf4478824f099a) (w 0x199c3198641159a 0x2b5c27885e70cba 0x28ac23a848b0572 0x1ebc3d487b109d6)))))))) (q (q (q (q (q (q (w 0x1eac3b187110f4a 0x31e063812f09c6 0x19641ea829515e5 0xacc15a85670c96) (w 0x4b2097c4750ca6 0x28bc09781b90362 0x20ba0d8c46f159a 0x7ac28641e9948e)) (q (w 0x1a94108893b03d2 0x19043c1875d0e0e 0x11d431985b50916 0x84612280c70efa) (w 0x78428b82eb0519 0x12b435a804d0532 0x91423a86330b6a 0x165c1b98a34845b))) (q (q (w 0x40411681eb0a1a 0x1de438382450422 0x16d424586410eba 0x31c3be84750c66) (w 0x6464a181908203 0x122c32081e90eb9 0xcda0f4c77f118a 0xc7c09685790342)) (q (w 0xcfc204851d105e 0x1c1c51a8a3b0b2e 0x19043be875d0ef2 0x8463bf88c50916) (w 0x1d740f1819108e1 0x13bc10a81a48323 0x10e449d81910a1a 0x16d408081e90422)))) (q (q (q (w 0x1d7438388c50efe 0x11d4319877d0f06 0x122c320846d0ade 0x8540274101818e) (w 0x13e28b8571014a 0x40606381010eed 0x126c3a3816b0a49 0x29c18781830e86)) (q (w 0x33400a84ef0752 0x145c0ac81a509ba 0x13414c81e1052a 0x1de438384ad0d6a) (w 0x28ac32e877d0eba 0x194c3198abb107a 0x2314245864108ea 0xc64324404d8efe))) (q (q (w 0x165c19f89bd0812 0x29240f1ca351476 0xac402684b503d6 0x122c32087850ef2) (w 0x1b1a026c77f118a 0x11c40c8811f089e 0xf141ec41918eba 0x1e143ae811f088a)) (q (w 0x87c0e941eb8872 0x16742b88159002a 0x19242f981eb0a2e 0x6440f1893b097e) (w 0x1de402681e9096a 0x2aec41e87830eba 0x122c320846d0ade 0x1e143bf88c50202))))) (q (q (q (q (w 0x560638777018e 0x1d1c249832712b5 0x1a940c18ad30366 0x10440fd834706da) (w 0x147c1fe8403081a 0x10ec16083410a42 0x4fc29e880f087e 0x13ac3ae87790e0e)) (q (w 0x18cc51586670cba 0xc6c39e404d88ea 0xd02080c127052e 0x5ac1a4851f0876) (w 0x4c0808517019a 0x1c1c0268039096e 0x1974311877d0ef2 0x28ac33384eb099a))) (q (q (w 0x1ddc1d4875d042a 0x1974127877f0daa 0x13c43be84750c66 0x28ac27581a5118a) (w 0x31c3ae8783002a 0xd6411481fa802b 0xd2421c8435083a 0x1da401c8505105e)) (q (w 0x2aec3028a2b0c46 0x11dc0298696809b 0x5402681bf008a 0x1363b887630ede) (w 0x2aec30282290f95 0x4060728122818f 0x31c417416b8eb2 0xd64227841d03f6)))) (q (q (q (w 0x4643ec818f0dae 0xfac0fd40c7823e 0x10cc20e81550752 0xa44142843903fa) (w 0x4c28280450692 0x179c08c8039105e 0x20f4515865d0c46 0x11b42dd8abb0c2a)) (q (w 0x10740aa84de831f 0x29dc2278077052e 0x4643a9886504fa 0x14a0c8ca2b0bce) (w 0x76421941bf88ee 0x76619481d38872 0x6440df81fb0806 0x28ac3118119031e))) (q (q (w 0x1b2a0c7cabb0c2a 0x181411441919166 0x1da0f1c7a91576 0x1de421874d01ca) (w 0x10d41ac81e3105d 0x64417681fb00be 0x47c08c8015031e 0x63e224845e80bf)) (q (w 0x7620c8c2ed083a 0x4640c881fb0126 0x2aec30a8a2b0c46 0x17c36c87b10f9a) (w 0x46402680c7023e 0x554091404d802a 0x3e401c405f8862 0x3941c940938226)))))) (q (q (q (q (q (w 0x2b0c41740c7819a 0x85c02d817a8323 0x136026819082f7 0x2b320ecc05307e5) (w 0xc420f1c75904b6 0x7a601c83610026 0x1d8a0f5c2c91025 0xcd2108c76f0126)) (q (w 0x188c3b4869703a6 0x4645158abb0c2a 0xb2c23241d383f6 0x10d419283870872) (w 0xd6402580a301c6 0x199c2f3805f0246 0x74a02fc1191456 0x74e00a81190422))) (q (q (w 0x1082108cb31105d 0x1f41bd83251382 0x87e51585e711e2 0x20f40e9821102b1) (w 0x12c01541d39576 0xae0b3839506ce 0x2b320c7c18f0dad 0x63c04986ab0516)) (q (w 0xbb4089841d01ea 0x38c01540938232 0x55418b809081eb 0x188c12482ff069e) (w 0x2aec30a883d1456 0x1ebc3e587250f7e 0x11dc1e183cf0752 0x24c0fd81270232)))) (q (q (q (w 0x63e29982b9023e 0x5d409182490f51 0x1e92116c4750c66 0x77c0c184810416) (w 0xc3c2e18223141e 0x5d411680e30006 0x11d43198ad7036e 0x95c15c8acd050a)) (q (w 0x88c2d1882e8417 0x8b407180030b86 0x11d4319825702ea 0x82c15c8acd050a) (w 0x63c0fd8125024e 0xae4299811f0126 0x120423f853c8127 0x74c00a8092831f))) (q (q (w 0x77c1474093809a 0xa7c4c7823f036e 0x163c40f85e70c46 0x55c0e082330b22) (w 0x70639287bf0572 0x19bc1ac8709105d 0xfec09d80f3064e 0x33408989d511b2)) (q (w 0x1ebc17682570382 0x77c0c7880881e7 0x199c14280a50277 0x145c2b8859d036e) (w 0x3cc56b8a2b159a 0x4ea079c2b904ae 0x6dc33380dd047e 0x2b3428b85710b3a))))) (q (q (q (w 0x3cc0fd8ad71456 0x95c0e982b90126 0x182049c04d002a 0x7ec07287630d2e) (w 0x24c00a81be80c3 0x186049874500c2 0x7ec392816b0f95 0x3ce00a8093037e)) (q (w 0xea41b6833905dd 0x10e40aa8433062e 0x20e419485cf099e 0x3cc13686ff00ee) (w 0x188c2f38119024e 0x63c55d8615107a 0x6fc0fd8a2b0cce 0x13404980610572))) (q (w 0x29403a4077802a 0x15c42ce8517050a 0x63c03b81e304b6 0x28ac56681b70cce) (w 0x24c03082b915ae 0x26c015009a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,136901748514982),(7,118209714733110),(8,1581162),(10,1116998273187340319),(11,517972787932028935),(12,58830448975883),(15,333304858486759446),(16,119309226369078),(17,14362787926),(18,945809253430714382),(20,1581239),(21,55497419014480169582861145540393025542),(22,13356040359),(24,472926894779105337),(25,1139531665628430507),(27,1842004685469507606),(28,100614307520609),(29,9187455941986816770182),(30,1585403418477559838),(31,14430150810),(32,1012735900725291188674200068119),(34,9334597490184165007416),(38,1116998273186930719),(39,2332742053813708535521707353694234),(40,2332724718724998253256490438705158),(41,1017931725769457778),(43,47834259308566),(44,103366643867762),(45,14765670539),(47,20771499883880001252855252351474458651),(49,136904366006386),(50,75263638847072421918392459),(51,63779392339998),(52,7674624745370176069768),(54,2332742053813671624023010051375133),(55,16617317561419300461217300369379508230),(57,55010368007526674485403679),(60,1116971878935355472),(61,16979959863),(64,1751926095852224527),(67,117570065311063619559219223),(69,136905036996753),(71,9335043359741347110937),(72,15052993577442018517068),(74,15637995654),(75,68725986951197),(76,9335043395481851289746),(77,33801217365467661710456948560858443338369357676578),(79,1116998272918454302),(80,37783138171019262444625990),(87,136903627448473),(88,3991996743188942522144407684479892077878231074),(89,111830250518345513156714546),(90,37783138171019262444625950),(91,12550594707),(93,117659959230487),(94,14228750536),(95,61484137663761301470255522448505298971),(96,284757342565278252218162888735),(97,16980353224),(98,136903762043084),(99,6862882412438422282263),(100,1139547609486778482),(101,14765695090),(103,168799163856272483143475468774585410043938),(107,1017931725500735602),(108,1139547609084002418),(111,11437373171306787553299),(116,93695994163116321102151711),(117,212942008510136900825406062598),(118,824242854582894622),(119,826998957680552706582186999839),(122,454634856566621549222798522286246581125134),(123,14429905043),(126,35737282355225),(127,58830449360938),(128,4206321567399844003871),(129,94909679841766483648020539),(130,9335174019114646208626),(131,6510313489),(132,9298280512273448853676),(133,6752183934150901555270),(134,136903761952921),(135,139102315430088),(136,114857140314784724117102651),(137,118207835979890),(138,14228791441),(139,9187397371002539376776),(141,13208918158718316372006),(145,4206321567398434693142),(148,842273747042107549),(150,517972787999858726),(151,4036603680928788252923396045226849947414233122),(152,1139547608613855346),(153,463901001343385614),(155,1532051),(158,1139527267380592797),(159,563016481593196636),(160,138548934737950),(161,1625818158386462726),(162,128107534303346),(164,118204009799697),(165,14315123814493300858897),(166,819690869530943519),(167,960679253881880512021496455202),(168,30790016876566),(169,6369444173129812637842476311650351),(171,157232243359766),(172,157232243359758),(173,157232243326990),(174,12987070844371909402653),(179,1504258906229702670),(180,824191721117311002),(182,282276625491981290012196331551),(186,24025686051),(187,819734300173066256),(188,139100771729565),(189,8338919228693258748018),(190,76171477031510404481728626),(193,14905419600110310195234),(194,166029410197518),(196,139101174341747),(197,1135023668424442012),(199,208915598712892),(200,253978),(201,60150102410084754279964678472482504744),(205,157232243359755),(209,76468358552297876410851355),(210,864754907847589938),(211,16617317556462402590739379725663387666),(212,10847144912192706764806),(213,1121499123834757255),(214,118209782112370),(216,492749472769627472280798683273747084279842),(218,2535566149850188328264132368547871),(222,684577383084515351),(225,124259243802738),(227,64473683330876377718920003313610309666),(229,13356005718149585920045),(230,19109741775203183226652356906829799434),(234,544988887064502294),(235,10994736881380184383498),(236,68311171816739776359555095),(237,11544125578),(243,117279012911864392695742502),(244,7139861304323162863846336286048266),(245,68723839205421),(247,1139547609687761010),(248,972895728287670422),(253,14362820694),(254,435611613816658868106777952284525629390854),(264,12482723855),(267,124258908258418),(271,20771641853309007002035157997866573830),(272,11289668611578937106450),(273,11289920813158069854226),(274,34456525915544701768908806),(276,12322888959833321889823),(277,1139516821147631731),(279,1139531665762771132),(280,102816619585650),(282,307042075775556668590215520290),(283,837769598330101906),(284,819754100241612915),(285,837768498751094899),(291,5821299173575732107058574642094106),(293,2515288684753360260615142549741574),(295,113652235457531251960594505),(296,196819494412358),(297,121508719665298),(298,1116998272918429726),(305,2535583481010959707039811879952426),(308,139104865591411),(309,824256599686324359),(320,9187451426294507864118),(321,58488567363354081573105672748999655449),(334,1414163272303001611),(339,103366643826860),(353,9334899244553942261785),(358,123314898163171308555829320),(359,2515266397298923014271456770277404),(363,2398342468351690006542),(364,1585320400987488281),(366,1116976276981882910),(369,136903627317395),(370,118211594346631),(371,71946777731502781862255609681201717292),(372,2312328408058450683973249662074895),(373,2028377149487147582856308617043978),(374,14430134386),(375,1540279456911474758),(376,139102986346675),(377,1837526379173314600),(380,264949393471234821048244518918),(383,193522435891277),(384,1139527816330846322),(386,123323420671525002857250841),(387,123323642009937538569273382),(390,309515236545895630359257931798),(391,1823976541990764550),(392,1841990940500246534),(395,123623216985037856336625674),(396,1824012830304206920),(397,2028471242300489109506482273075206),(398,1747451636638908488),(399,1837523629186318408),(400,1769969634775760968),(401,1288059733152096281),(402,1751918947952836614),(407,56831271429371022594837737446157074463),(409,1769933346462318598),(411,15089702383366206349318),(413,255045873156951779398740230154),(416,299613227610234533879222730786),(418,15089589791726120427526),(419,14942425704640249831496),(420,193520556802136),(422,193522167455817),(423,1540287703315832914),(424,842271545871089778),(425,411077715827796721407849408258558233034758),(426,139104933027954),(427,309515236545895630360667242527),(430,1630361895557357579),(431,123323420671525002857341004),(432,15054128499943426261089),(436,6510190606),(440,13872496542759927554089),(442,118205150617623),(443,8276050094276458866474263125786634),(445,14942074387581001416719),(446,14351814606019314769930),(447,14351832620417824284678),(448,76171477238713925323776114),(449,15052993577442286829597),(450,1288059732078215175),(451,17530678889124769464139782),(452,819738705199775883),(455,7707625169460216035147098670899272),(456,792374110366181863118170431506),(463,15089702394911279800330),(464,139101778436253),(466,123623216985037856336748558),(467,56826829551951517878076912556600156175),(470,14161174642),(472,1522263958689046546),(473,1072086299564922611997169934350),(475,968391028141899890),(476,136905641074802),(477,1121515066015146098),(478,15052993577442018426905),(479,15054128499942016950360),(480,1010265461218782103424949542941),(490,921139219441970303187357696050),(491,3689641574558494613521),(493,1135041810433212531),(494,1139534964968824946),(495,62871485180793112279236748),(496,1139547610090717298),(497,3800466176178858958862),(502,2080555022),(503,2312442300355490579888528234397719),(504,2066283061724846407694),(506,124259646742642),(515,118761685827698),(517,435578046327251259143184955956175504089094),(519,143617366974359995321851920390),(524,11437499269896189689875),(526,120960708722802),(530,247603725516224686323537100806),(531,20605366676720917908702815054700265506),(532,1121514514984001650),(533,563016481593032760),(535,1504242962169978911),(536,56630687907854),(544,1121523864992727064),(547,15089774440959975768070),(550,30239724134425),(552,102262299713594),(553,11437445227251558113302),(555,106394770402078996147478615),(556,1139547609352282265),(557,1139547057784463475),(560,3154370582),(562,7870515857365382719099762832277538),(564,30790016974870),(565,66528238829624),(566,432),(569,108816532174561988472799270),(570,420),(571,227),(572,968390482211733654),(578,247613398103517349159771635746),(579,247603725626923168463912583183),(581,416),(590,1621353597059530792),(591,1621361843598065704),(594,424),(595,6383294111765278867592),(606,32947139636544433371283490),(611,1116976274834137118),(613,864791192133902366),(617,118207835881586),(625,7718330464),(626,5839052830),(632,63779392733266),(634,74961333740315296645193758),(636,6863013036624933077107),(639,124259243827314),(640,6863013036624933150835),(645,1139547610090455154),(646,37480722140563735033741346),(648,35737886384145),(649,1135043461982617780),(651,2080587798),(660,9335174025162430021840),(661,7896026202250874249246),(668,183624683593798),(673,6510280784),(674,16980582593),(675,517972787932479526),(676,35737819283481),(678,1139547610761625714),(681,76473708738656327737770163),(684,11585037196439035723823),(688,2312442301262406305528384630046738),(691,15089887040847405711394),(692,3449143),(693,3481903),(694,1139513522008572042),(695,3547451),(697,134155586953330),(700,481918149437284378),(702,11437526291494759424041),(703,7969808679346547925142),(706,3350811),(709,102816619225202),(711,3383583),(716,66524816007216),(717,14499591230488700059682),(719,14794739135668052885538),(721,481918149437308975),(722,139104932790386),(723,3186983),(726,3350823),(727,3186987),(729,292766964282376209),(730,1612345298024603689),(731,9335169523759611019379),(733,3547439),(735,26391433527334),(736,3186995),(741,86322065752122),(742,100063276458038),(743,66526963753040),(744,3547447),(749,91277847448039477437923375),(750,66527433523256),(751,1837534625711849512),(752,13872496542762679066649),(757,3547457),(758,139104932921458),(760,3318099),(763,463901001410535438),(768,14905446625006609326090),(769,139104932429854),(770,3514703),(772,3187027),(774,80273610948638),(775,118208976740466),(778,3514711),(782,12885426198),(792,14094123146),(793,3449191),(794,3481959),(800,3416427),(801,3481963),(807,136905573965977),(808,3416435),(809,3449203),(811,68725987016733),(813,1288077325875011610),(818,35738154885145),(820,9335174018564756144242),(821,1441187618846343197),(822,102816619348082),(824,108816532386240517144068136),(826,851280397144834163),(828,139102986395821),(830,842273747041992818),(832,139104597016749),(835,1135044010865754227),(842,100616455266439),(852,118761685434482),(858,517973337956999210),(860,837732757307605030),(863,287),(864,13355960682700450684958),(868,108205723864023092169228335),(878,108205945224951976683896879),(879,990463861641951598581708652594),(890,4243233054552609906714),(894,1139516821147566234),(898,481917599077490714),(902,14832836705),(907,9150449852302700060736),(923,139099764621342),(925,13651153627726985224245),(926,563016481593065532),(929,13208413748962376736809),(957,864790096045736000),(986,1116958686003912803),(1008,1747464832456163372),(1014,11142671190110039826446),(1019,3547423),(1020,11142297321521979711530),(1022,63779392602162),(1026,59485386955573298366970991795922845730),(1029,11437526296992653131814),(1030,11806479192865622130736),(1032,6288294709540321106910483858055195),(1033,4362567728),(1037,3514721),(1038,3481935),(1039,3416379),(1044,1292563332980850710),(1045,1012731670813146649329471389730),(1047,46),(1052,1117010367546597430),(1053,3416445),(1054,3514655),(1062,1139516821147631770),(1069,1288077325875011598),(1070,63228831621150),(1074,102265051201563),(1086,13208332681418425950255),(1087,1135043453391888414),(1088,11142315338119445266446),(1092,13651153631026661179442),(1097,11806461178466844139537),(1098,136903694131305),(1113,139102315061402),(1114,115462278439051),(1120,15906463915),(1121,14765670604),(1122,105560834596928),(1124,1914056233065988110),(1125,123617277192009961460531234),(1132,118211594494102),(1133,819734300642762767),(1134,14094540954),(1144,1441220608355999797),(1151,100616656593031),(1154,118761685926088),(1156,12282380456),(1163,891425031574011810672575840326),(1165,1121514519011147976),(1166,11437373169657520209951),(1182,13318999609771288756258),(1183,16711876777),(1185,14764564507),(1189,15975704609030874193934),(1206,1378133375638200343),(1209,12953297041),(1212,14765211723),(1218,16711876809),(1220,12618090908207934595091),(1222,1441220604597854264),(1226,1139540462862344349),(1233,100059182391311),(1244,14020966716625669070901),(1245,117269494144196338226946082),(1248,122105197422654854925770786),(1249,13651113095330338922551),(1250,139100771664029),(1253,963872585039691799),(1271,11437499272096421175334),(1272,29922832695026112912244742),(1278,9664061455),(1287,562985691509047338),(1288,105557411618831),(1289,1630433370859986986),(1290,837768498281513018),(1291,98967590600734),(1301,413),(1303,4362534960),(1305,16980123835),(1306,6510313552),(1308,120960373448861),(1309,6510313560),(1311,98967590600806),(1313,5906235422),(1315,13355929156955920621615),(1331,12953264273),(1334,12322888965331752443921),(1335,13208386729564038815782),(1338,138546787311687),(1339,1441218405574606903),(1347,9150404784419448447030),(1354,968374535332282392),(1360,106115557187614),(1365,139102986543292),(1366,1116992771199459367),(1371,6442835983),(1373,428),(1376,157233317142550),(1377,3154370586),(1382,4362567736),(1387,68723839295536),(1395,12953297049),(1409,15975704552955713871886),(1417,6678442016945168629896),(1427,108203104088588605979025455),(1432,102258474082319),(1443,1135009369000632363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a030c24702b1 0x1e141b081e9073e 0x7ec201834e80eb 0x113c459841d0752) (w 0x49c09286c700ea 0x1de43838119023e 0x28ac311877d0eba 0x1e0c0c88abb0c2a)) (q (w 0x1343bb804d002a 0x16ec0c283b2802b 0x1d60428384809b 0xcea03bc4630221) (w 0x1692049c127024a 0x128429440c98192 0x1432079c0c3082e 0x135c26e84ad0486))) (q (q (w 0x10cc21a83a906b2 0x4543b5845101e6 0x11d43298703007e 0x111c048413b8a66) (w 0x7ec060822901c6 0x1a1410382030276 0xecc1b481190146 0x2cc4561846107ae)) (q (w 0x11b43818765105e 0x5ae3b48abb0c0a 0xb404a86950d45 0x24fc29783f9077a) (w 0xd244dc83fd0ace 0x1dc438187650872 0x6fe4c280bc805b 0x10bc2798331081d)))) (q (q (q (w 0xea41ac84d709ba 0x114400c8433086a 0x81c101802d0ed6 0xecc08c80a3019a) (w 0x20bc5988ac308c2 0x11b4381876504ae 0x2aec30286670bce 0x1dc417f84750ca6)) (q (w 0xb63b48a2b0c46 0x11bc1978463071d 0x14b431d84e9122e 0xff41ff84010642) (w 0xb40fd80c1065a 0x19040b5877105fe 0x199c30286150c66 0x2aec23a848b0c46))) (q (q (w 0x1d9438187691456 0x182016c0150a2a 0x1ecc38c86d110ca 0x5ae20b898480c3) (w 0x11120e0c0150186 0x187c2058a3b062a 0xfe418880eb07fa 0xd642178327003a)) (q (w 0x81c1018185086a 0x47c0938125019a 0x179c30285bb0232 0x2b0c23082d706d2) (w 0x7045158abb08da 0x14cc016825707ca 0x2420e0c82f0112 0x10e42278a3b0d9a))))) (q (q (q (q (w 0x1f1c0d4888083a7 0x74c21a83590862 0x5d418b83330b52 0x49c09280e3040e) (w 0x18cc2dd8119023e 0x118416b8369107a 0x2aec23a846d1586 0x20bc04481c103f6)) (q (w 0x246a0e0c02d04ae 0x1edc20541e3876a 0x4c0ca80eb1102 0x80c0c284f904e2) (w 0x49c09280cd040e 0x118416b85e70b76 0x224515846d1586 0x95c1f280f7105e))) (q (q (w 0x4443e140f7805a 0x199c51d83fd0122 0xd7c3e641119456 0x42c01541e98f66) (w 0x38c19b81e9065a 0xfb40ac80cd01ba 0x20f4515862306d2 0x18cc0ba8abb0c0a)) (q (w 0x2624188410b88ea 0x28d41cc838b0222 0x1fc0428abb0c2a 0xc340aa81688417) (w 0x5d43d987cd0572 0x3020b4c4750c66 0xc4412880c18122 0x5a419685391312)))) (q (q (q (w 0x42c042807f0416 0x5d455d86150c0a 0x10c2042c4750c66 0x7a421c810b92f2) (w 0x2140fd41118222 0x5401681c101ee 0x10e42278060805b 0x220410a809280c3)) (q (w 0x3e401d852e810b 0xbb4089814511ba 0x12d4045890481ef 0x5161a4853b07fa) (w 0x51421c82e502f5 0x16442c7883b0c46 0x1dc407b811902b2 0x11dc2b983e109d2))) (q (q (w 0x6b4012839d0d0a 0x112c098402585da 0x46402f84350ee2 0x48c56183591396) (w 0x1da401281fb0862 0x9604487650e06 0xec00f8327080d 0x23741ac80cd01f2)) (q (w 0x7e17684370226 0xa7c15182b9168d 0x32423b8217041e 0x5642c8881f05da) (w 0x2240d6801f0232 0x12842f6403b804a 0x18603080cb0cd2 0xda403081d30215)))))) (q (q (q (q (q (w 0x38c0ba83370222 0x188c3198119023e 0x11d4561846106d2 0x9401d81fb1456) (w 0xb400a882f0112 0x1eac27180be804b 0x194c3b1882f1586 0x2142ac402d88ea)) (q (w 0x13c0e5882f156e 0x26340db87ab09c6 0xb43d882b915ae 0x28ac2f387a50e22) (w 0x11b42b785bb0ec6 0x9424586410f52 0x7ec0d18ac2805b 0x1eaa01dc7630192))) (q (q (w 0x164440f82a1039e 0x6b400f811902b2 0xec3d882b9156e 0x5401687a9105e) (w 0xaa00fc0250ec6 0x374071820305ce 0x48c56b8ac30c0a 0x7ec1968abb08da)) (q (w 0xec3d882b9003e 0x1d8c12b882f156e 0xb43d487a50e22 0x285200fc025002a) (w 0x15243518459015e 0xda408c813a804b 0x2cc456182070406 0x1ec3428025105e)))) (q (q (q (w 0x1a3a012c7450292 0x1562015c1771102 0x86c19186b30562 0x8420d80c51556) (w 0xd64217832707f2 0xac08a80f3086a 0x22408c80cd007e 0x20f40a48ac308c2)) (q (w 0x15bc2dd8abb0c0a 0x96012882f08da 0xc4402883990781 0x262402b807f074e) (w 0x216c32d80750802 0x1d14039832d01ca 0x188c3b287030ed2 0x2aec30a883d1456))) (q (q (w 0x69c23d83d4805b 0x4940d982750cb2 0x196c074891d006e 0x2aec41e821b01ca) (w 0xde23a86530ad2 0xda452380e30495 0x268c3aa85cd08c2 0xb40ba8037105e)) (q (w 0x1454299802503f6 0x122c32084750c66 0x79a012c015003e 0x5342308207010e) (w 0x20bc598819f0266 0x1c0c3b4874508a2 0xee23a86330a2a 0x128c04a802707bd))))) (q (q (q (q (w 0x1b0c29783f900d6 0x10ec23240278042 0x1edc3e983770572 0x283c3e6403f8f8e) (w 0xfc0e78133009f 0x9c10d839f06fa 0x3340c2802b022a 0x1184044811f024e)) (q (w 0x179c0a4882f1586 0x2aec3028a2b0cce 0xd9401d846d0b76 0x9e0b581e3017a) (w 0xdc15c818f0619 0xae515866701ca 0x38c19b819b0621 0xbfc18680911312))) (q (q (w 0x1d3c3ad8073065a 0x188c0ba802b0ea6 0x2aec30a883d1456 0x7ec01684750c66) (w 0x5428a8025004e 0x112c0824025803e 0x142c1d68098804f 0x9e007802707c2)) (q (w 0x2441fe80770081 0x9c3ad82ff0142 0x7ec37f87450e9e 0x28ac3338623001e) (w 0x48c23b8abb0c0a 0x1bfc00781fb065a 0xee432740278ea6 0xb622789948057)))) (q (q (q (w 0xf8428583ad046d 0xb45098434806f 0xf2c1d8402d889e 0x118201dc4dd09b2) (w 0x1f3201fc119018e 0x1ecc43281b5005a 0x464408816f033e 0x15a40e786f50436)) (q (w 0x190423685bb08ea 0xfe01f80418916 0x196c028c05303f5 0x2aec41e8041007e) (w 0xfe41784770052 0x15e10a82bd0b45 0x20bc01489a31101 0x30403780ea80c3))) (q (q (w 0xb43ad8461077e 0x49c09283370d86 0x1bfc3a78119023e 0x1ad41b58a2b0c46) (w 0x122c32081cf0ea6 0x1840d08ac30052 0x173423680ff0b76 0xfc3a9882f039e)) (q (w 0x2442a140618052 0x14fc21d843f0296 0xdfc15e85a30486 0xc5c10280e30126) (w 0x236c3f683ed1102 0x1d3c3a9882f0d06 0x28ac33381270dfe 0x11b42dd8abb107a))))))) (q (q (q (q (q (q (w 0xb0411185a280d7 0x16f42e2820d02fe 0x22041bf830f0332 0xbd40aa80e30fda) (w 0x49409386ff0ea6 0x11b42dd800f03f6 0x122c320802d0eb6 0x73c08c811f0d86)) (q (w 0x1ac0468ac10052 0x20f4320802d0eb6 0x3c0fd8abb0916 0xa408c811f0d86) (w 0x18401f882f039e 0x904174815880d7 0x15e428b883d014a 0x1840358abb0e0a))) (q (q (w 0x44417803f0dfe 0xf2451d403f8052 0x44020882e80c3 0x10601f80290e9a) (w 0x31c1f68ab7105d 0xfc3a681190082 0xbe201fc1910052 0x99c041821d0426)) (q (w 0x10623a856907da 0x1ae3a2847703b1 0x8fc11240738052 0x994041807d00eb) (w 0x1de28b83ed04ce 0x67c03b803f00e5 0x11d42b487450ed2 0x992039c029007e)))) (q (q (q (w 0x1cc417407580ea 0x8341c1810680e7 0x6e41c383110b7a 0x17dc00c81c9010e) (w 0xcf45988ac30266 0xbd40cf86c90d72 0x1d8c3b487030eca 0x114423a86330ed6)) (q (w 0x1d1406d80e100e6 0x1ce4178029007e 0xfc039821107d9 0x20c03a8266807f) (w 0x1802021c043033e 0x17dc02481df061e 0x36c07081550266 0x55c021815a80e7))) (q (q (w 0x2ca021c7f70ba2 0x1d637886c108de 0x67c03bc0cf10f9 0x18cc37886c108de) (w 0x1bb4245864108ea 0x291a03ec1cf0db6 0x1d403e407780ee 0x11d4329821b0b46)) (q (w 0x220203ac48b0c82 0xaec15f8121090e 0x86c2d186f500da 0xb2036c46d0b76) (w 0x122c3208119039e 0xb042b38360805b 0x1aec01686f900ae 0x1b6c376857d00da))))) (q (q (q (q (w 0x206c10d85a30dea 0xb623685d11576 0x20ba036c2d900a1 0x1e40fd8053005a) (w 0xa40b2867f073a 0x1b8c23b80110612 0xfc03d87370a8a 0xac4016810280f3)) (q (w 0x10e427482c3105e 0x1a6401e852b0bc2 0x1ec2a2873700f2 0x1bc437180110052) (w 0x11b42b78abb1036 0xb601f8a2b0cba 0x58433f839d0281 0x1d4417407982ca))) (q (q (w 0x1b6014806c80eb 0x1aec32b840500a1 0x1b41ce867f02c6 0x1be403c869900ea) (w 0x1b8c55d881b005a 0x44184803f0052 0x4601f86eb08ee 0x1bc442e887f1385)) (q (w 0x44370402d8dc6 0xd4a008c03f0052 0x99c06f817101ce 0xfe14a819f0ff2) (w 0x146240847b09b1 0xea424988950ff9 0x3341fc83f7064e 0x18cc23685d104ce)))) (q (q (q (w 0x8c036c41b08ea 0x91413c803e80eb 0x16ec4098a2f0ff2 0x6fa01fc46d0ba2) (w 0x2f2015c10d0056 0x1e6062898503c6 0x1ddc37283570f09 0x4043e6407f8e0e)) (q (w 0x11d431981750df2 0x21e17f81e8810b 0x17442b781531019 0x1b7a046c2b90bd6) (w 0x24e17c859f043a 0x67c2ed82f713dd 0x13c04ac21b0b46 0xd02027c21b039e))) (q (q (w 0x54372409987a6 0x21401140b38022 0x1f2042c25700a6 0x5437986e30a66) (w 0x27203ec82f0022 0xd4099815f00e2 0x4f408a86f105ba 0xac403e8301008a)) (q (w 0x19ac566867f0d76 0x95c12a80b31126 0x179c37181cf0dee 0x5441786f31456) (w 0x4400a86eb0022 0x1c62018044806b 0x86412c80811101 0x16ec40985a31376)))))) (q (q (q (q (q (w 0xb3a03ec27508da 0x24f424f40818426 0x7941038080813b 0x17445668a2f04c2) (w 0x80c3fc408188da 0xb1405840b38392 0x26c5668a2f0102 0x1c0c28a853308a2)) (q (w 0x194c319819f0eca 0x11b42dd80b308ea 0x443ae8769006a 0x1c3417840818ed6) (w 0xd5428580370a5a 0xd412b84770102 0x1da040c763105e 0x1df446281cf033e))) (q (q (w 0x190431987070efe 0x194c10d80510916 0x7f4301407788ea 0x28bc0ce82b303ee) (w 0x179c03d89ef159a 0x17443fb85bb1456 0x194c10d805108da 0x204417807708ea)) (q (w 0x2fe0088533006a 0x25407480750d65 0x17442dd8257033e 0x4ba03ac21b08da) (w 0xad40ce871913e2 0x168c09281271022 0x1d43e381cf0e0a 0x11b42e885bb0a2a)))) (q (q (q (w 0x86c028848b0c82 0xa7203ac4750ca6 0x37c01f832505ee 0x71c036802301ce) (w 0x254133871d0d66 0x17442dd8257033e 0x86c028846d0ade 0xfe13d84750ca6)) (q (w 0x9ec13c80750c05 0x4403b80bf04ea 0xd4040807b0a66 0x13242f6406d905e) (w 0x142c01b824d0a9a 0xd412b847700da 0x4400a802c806b 0xb601a84750ca6))) (q (q (w 0xbec51782c70161 0x11d43198a2b0bce 0x9d413c8804806f 0x1dc40cf80b3006e) (w 0x1dac3ae84510ed2 0x16ec00887030eca 0xd423a863308da 0x168c29b8a46806f)) (q (w 0x1dfc0d288c500ee 0x1b610d848b0c82 0x1f4c3e3803f0119 0x20bc01b806d009e) (w 0x16ec2e8802d0a2a 0xb601a801108da 0x145c029805f0045 0xb423b825700d6))))) (q (q (q (q (w 0x443ae87650e06 0x1b8c01a87710ed2 0xb1c10383ee806f 0xbec517826104ca) (w 0x11b42e88a2b0bce 0x14c03f8022807f 0x11dc12b80110ef2 0x13e01b8035005a)) (q (w 0xb423b80350109 0x1eac1ab86f2806b 0x5cc03e406b8e3a 0x14c011806b0b46) (w 0xb412b882f08ee 0x263433382b9031e 0xdc51585e7006a 0x232c179402d809e))) (q (q (w 0xde15c8262806b 0x9ac0048501094d 0x3c458980070476 0xe401686e1005e) (w 0x1bdc375802d0dc2 0x7ea003c011002a 0xe5c08a85cf076e 0x1a447f8a168013)) (q (w 0x3c458980070012 0x1bdc3758039005e 0xb400880150dc2 0xacc1cc8098800f) (w 0x28ec23585dd0406 0x1bdc5178acd1486 0x2641786eb0db6 0x1b8c37886eb05ba)))) (q (q (q (w 0x543728007098e 0x2437840078022 0xb7437284c70dc6 0x57c00880150dd6) (w 0x10242424007800e 0xa1414482b5081a 0x14441b488131486 0x82437686db0dee)) (q (w 0x19fc4fe86eb073a 0x4400a86e50dc6 0xb32003c007105e 0xe0c51a8a3b0732) (w 0x80c2b386eb069a 0x204c40d82850512 0x1b6c37b8abb159a 0x1b8c37282b70dda))) (q (q (w 0x1c35d8011002a 0x1e0088015105e 0x7c3a68025004d 0x9c2004c02d0022) (w 0x5620d80af03e2 0x24418f8061069d 0x7ec0b383170736 0x207430a8127002a)) (q (w 0x2b0c1b480cd0fee 0x118423684a51576 0x1d1c3bb8a110efa 0x243ae87070ef2) (w 0x1c417802d0022 0xf4c46284d6803f 0xefc222839b0636 0x44c30b85431476)))))))) (q (q (q (q (q (q (q (w 0xdfc19b865100de 0x34c08c8127023e 0x122c1b4881b019a 0x1d7455d861d1586) (w 0x28443bb87790e0e 0x2400f80110d4a 0x7ea012c007105e 0x1a943be802507c6)) (q (w 0x4400487771422 0x26417801f000e 0xd6c2d1823f0a19 0x6c42da84b3025e) (w 0x1bcc42e86c1039e 0x1454299860303ba 0x1b9437686db0dc6 0x4424586410de2))) (q (q (w 0x5200fc4a50c6a 0xa0a012c699152a 0x9e56b898d0406 0x9c37c801f0191) (w 0x28ac07e881b0bce 0x1bb436d86e31576 0x20bc01280110dca 0x1c004802d0dc2)) (q (w 0x732012c0090dd6 0x15c2d1854706ba 0x2b5c10186f310ba 0x1b8c00f86f90572) (w 0x122c32086e50dda 0x1c272882f0022 0x2401281fb0de2 0x130c04580c2803f)))) (q (q (q (w 0x1e003860303de 0x7cc1ff80310925 0xdc050898d05fe 0x7c00386f915ae) (w 0xb44178a6d0cfe 0x1bc437286ed0dc6 0x188c2f381fb09ca 0x18d440e80111456)) (q (w 0x1bac0048025094a 0xbfc18240078012 0x4614282348013 0x151a00fc3191381) (w 0x963e687d314ea 0x154a013c293000d 0x5e422788b31182 0x1c09a82e10742))) (q (q (w 0xbe1138006805b 0x1a018c2d1000d 0xd44003403785b6 0x14e09c8006809f) (w 0x1a02bc2a5000d 0xab400340618556 0x1ae154800680d3 0x1a036c2e1000d)) (q (w 0x9c0eb4075855e 0x1f6013822080ef 0x1a03fc0270255 0xb4c00340818462) (w 0x22e16f8006810b 0x1a046c0270b95 0x1bf40034095916a 0x2862b680068133))))) (q (q (q (q (w 0x1a058c02712d9 0x271400340bf9472 0x32e5508006818f 0x1a067c027059d) (w 0x19f400340df8cda 0x2de05b800681c7 0x1a073c129000d 0x4dc00340e9854e)) (q (w 0x3ce084800681e3 0x1a07bc1ab000d 0x2134003400d801a 0x406013840e81f3) (w 0x1a081c679000d 0x8ac00341059466 0x4262c58006820f 0x5b2085c3a1000d))) (q (q (w 0x164003410d804e 0x1660138390800f 0x1ca02fc02700bd 0x9c2b04073804e) (w 0x10e01380428223 0xca013c027007d 0xce036810b089e 0x29405385cd09b9)) (q (w 0x574361403f81b6 0x5f2085c7590eb6 0xbb406b84ff0702 0x30c117810e81af) (w 0x16a061c8d908f2 0xbb406b851307ea 0x45a02dc4ff0ae6 0x2f40a384070696)))) (q (q (q (w 0x3ec129818b018a 0x44c20e88dd000a 0x2f6176806109a6 0x17343ad8a8709ad) (w 0x35e3da87ca818b 0x3ee37085990dc9 0xc0a019c033018d 0x3ec37b410f8cea)) (q (w 0x45e43f8066822b 0x1182085c10b0e99 0x6f4234411f8176 0x48623a856904c2) (w 0x1ce1f6807302b1 0x982091c20f00d1 0x76a092c21304ea 0x3e40c482390016))) (q (q (w 0x13bc0d2400b8132 0xfc07082f90426 0x126c2a384270082 0x1de43bf86dd033e) (w 0x1df43c187470e0e 0x194c25286350dca 0x127429040f988ea 0x27c4206863909de)) (q (w 0x1ea4025804506fa 0x12d401f84af0962 0x7cc2db83ed02b2 0x1f1c158820303ee) (w 0x65c13e8a770b32 0x5bc556819f033a 0x19742f38abb107a 0x194c25286431456)))))) (q (q (q (q (q (w 0x4ca025c82f08ea 0x11f417c41278112 0xfc0708207025a 0x20f41f685f700e6) (w 0x15a409286531576 0x26a094c17108ea 0x16640f087bf01ae 0x4a40fa8a2f1026)) (q (w 0x129431a812702e2 0x80204dc4750ca6 0x270407082f906f6 0x16640d78265043a) (w 0x1f1c51f827d1016 0x26c38c87b30f96 0x14cc03d804b024a 0x11d42b484a50ad6))) (q (q (w 0x4417d404b905e 0xdac2db82b11026 0x14cc35a80ff096a 0x132008ca2b0bce) (w 0x1362095c1f903e6 0x3ac27785c300b2 0xcb402cc2f90006 0x7d41f6803f003a)) (q (w 0x11d43298a2b0bce 0x12543aa81d10dfe 0x1d3c09584910936 0x129431a85cd08da) (w 0x1d54008814d0ea6 0x1bfc3a985cd0eb2 0x48a025c82f0096 0x4413082b1038a)))) (q (q (q (w 0x132c04f885d033e 0x1bc437086f70de6 0x15a407c804b0db6 0x20bc005853308ea) (w 0x11cc1be86388097 0x109c0d7804103a2 0x67c03d887d0ef6 0x1c1c3bc877f118a)) (q (w 0x14cc372877d0e8e 0x4a2020c4a50c6a 0x3ae0cf81270112 0x39435880af0045) (w 0x3ac51f8461089a 0xc943f040af80f6 0x1ad407f81a106d6 0x3ae252856b0402))) (q (q (w 0x151c23983310285 0x81c10180eb03e6 0x2240a680a30032 0x17343aa8ac308c2) (w 0x14cc05786ff0ea6 0x2be25286350a2a 0x2bc370807b0e6d 0x2c02585150082)) (q (w 0x614039400b905e 0x12942b58abb107a 0x148c1a180348083 0x179c32e8a770a42) (w 0x9dc130403584fa 0x11f40c1404b8426 0x11bc593830f0e86 0xfc07081d10392))))) (q (q (q (q (w 0xfb40c281330082 0x194c25286350ad6 0x11d42b4819f0096 0xc1a039c82f0112) (w 0x3840dc81d10622 0xfb42fb8133007e 0x67c24884750ca6 0x224057c4a50c6a)) (q (w 0x1cc39280d70fa2 0x18241d84073905e 0xf1c1a1849d0c72 0x97c21585210ffa) (w 0x28ac32e819704ba 0x9fc1b8412389d6 0x12c0ff820105f2 0x216c01f80e10246))) (q (q (w 0x197455d883d07da 0x15a4252856b1456 0x1f1c3d984750ca6 0x1f2c3e6808909d6) (w 0x1092039c82f00e6 0x3fc00b84b9008e 0xbe2023c1330d6a 0x12c10e80470662)) (q (w 0x67c3a1887d09b2 0x1bdc37986f910ba 0x1b6c37686f110fe 0x15a4252863500e6) (w 0x11e41784750ca6 0x1cf429e83730635 0x12e05681010482 0x12c0d0801d0a8d)))) (q (q (q (w 0x20f41f681590032 0x194c26c86671576 0x129431a824f08ea 0x268c025ca2b0cba) (w 0x17343ac8a870eaa 0x1d4c37080c50eb6 0x194c02386ff0e9e 0x1ce005882f08ea)) (q (w 0x614020846f015d 0x10604484a50ad6 0x14b2057c82f0a2a 0x1ac420d83f707b6) (w 0x216c06680d50046 0x2bc55d883d07da 0x272057c82f0112 0x17dc09981b90392))) (q (q (w 0x13441d18078813b 0xe3401184ad096a 0x1cec04e89fd09ca 0x2c9c43e8497067a) (w 0x1bc437986f910ba 0x194c05786db0dda 0x129423a86350c86 0x1cc28a800b105e)) (q (w 0x1d1c042806a80f3 0x83c058824105f6 0x77419d84f309b2 0x194c51585e70e9e) (w 0x68400185c308ea 0xc442ef406b8dfe 0x7fc00e833d0372 0xa02042c547025a))))))) (q (q (q (q (q (q (w 0xfc00c808500d6 0x1bfc28a83ed02b2 0x2aec41e80210eb6 0x11d432984a50ad6) (w 0x268c3aa85cd0ea6 0x2c03980790dc2 0x67c2df400b905e 0x1ae46484a48043)) (q (w 0xc0a039c0db0831 0x65c17540318062 0x7fc1f681c903a2 0x224252856b00d6) (w 0x1c6411e882f00f3 0x57c2bf40af8f66 0x1ac408e841b0da2 0x33406a837d0046))) (q (q (w 0x20f41f6885b02b2 0xdea06dc7191576 0x36c039c1f700e6 0xf5c4e089bb0d1a) (w 0x11c05780310efa 0x11d42b4800b047a 0x1bc43d98719105e 0x8f403c40af8f8e)) (q (w 0x29da03cc7b30e32 0xdf43e5811d019e 0x1cc1f6815901b6 0x26ec10382030d1a) (w 0xc43be83d71382 0x1f1c057853300f2 0x8f438c87b30de2 0x179c55d883d0016)))) (q (q (q (w 0x20bc23a85691456 0x28bc13d844080e7 0xc401186e500f3 0x2c9c2a3849709ca) (w 0x2c2fb80890de6 0x1cc0cf84a50c6a 0x2012057c047105e 0x217437282070406)) (q (w 0xc402086db0dda 0x8f40238515015e 0x67c25286350016 0x180a023c82f00e6) (w 0x3e2057c18d0112 0x98405782550136 0x71404c8069041e 0x11d42b480210bee))) (q (q (w 0x8601b8533033e 0x20bc28a80410c05 0x7417c4037831a 0x202c1328427043a) (w 0x1bcc39b82550a8e 0x81c04d86db0dda 0x84018803701f2 0x1cc0cf80470a66)) (q (w 0x15a4005823d031a 0xcea010c82f08ea 0xfb40e881c9007e 0x12942b5806b03fe) (w 0xcea01bc4750ca6 0xc404287470406 0x1d3c37f823d0a2a 0x314543804a8083))))) (q (q (q (q (w 0xfc00c80410eb2 0x268c1f68159006e 0x2aec41e823d0eb6 0x11d432984a50ad6) (w 0x1b843a9874f0dfe 0xda020c7550b9a 0x1d4c3a7823d1346 0x125201bc7550dc2)) (q (w 0x64187833b003a 0x20f41f68159007e 0x194c25286351576 0x109c24a403f88ea) (w 0x270401f81f703ea 0xdc01887470406 0x17343aa80410a66 0x1bfc3a787530dc2))) (q (q (w 0x20bc25286350042 0x1b82005c00b047a 0x46456140219586 0x642018c82f0016) (w 0x87417c40378232 0x274275874309b2 0x11d4329873b0266 0x2c9c0cf8547067a)) (q (w 0x1aea01fc4a50c6a 0xe2c3758973012e 0x1bb436d803f13fa 0x20bc0cf85470662) (w 0x1bc437986f910ba 0x7413240418062 0x15a404e803f0996 0x194c39d86ed0db6)))) (q (q (q (w 0x67c2a3833d08ea 0xfe2528635164e 0x12cc0fa80790229 0xfc272838d0046) (w 0x125c37c885d0c86 0x151c2528635164e 0x1b94378819f0de6 0xc641780310082)) (q (w 0xfe08380b9021d 0x24a020c4270a8d 0x7d42cc8a2f0376 0x18cc5938653002e) (w 0x49402081c908ea 0x5e23685d1033e 0x99410e801d061d 0x270404e827d1016))) (q (q (w 0x16ec092801703fe 0x1040e8846d0ba2 0x11d43198b27067a 0x1b9200bc19f0a8e) (w 0x1bcc42e8017007e 0xdc37886db0dda 0x20bc00580310a66 0x20bc00581190042)) (q (w 0x5e17c82008017 0x1182010c02d018d 0xb6044846d1606 0xbea018c8cb0609) (w 0x80201bc285058a 0x1fc0e280010352 0x13c2000c25701ce 0x30401d403f8096)))))) (q (q (q (q (q (w 0xc188820f0c16 0x2140ca81a104e6 0x194c06680a30032 0x118456183690b76) (w 0x1df4462846d08ea 0x1c1c3bc877f0eee 0xe28a80291422 0x1bc1bb843d1475)) (q (w 0xcc369811d068a 0x1acc3e3836901a6 0x2aec30287b70f56 0x28ec1cd83828077) (w 0xd1403780478a86 0x34c01986d1023a 0xce3d486b106d2 0x6407581f30109))) (q (q (w 0x16ec0c280a308de 0x1ecc019404b88da 0x145400a803b0096 0x11840668ac30a66) (w 0x22423685bb030a 0x1f1c19680f48067 0x28c55d86050f3a 0x24402386d08077)) (q (w 0x744030831700da 0x340ca8201038a 0x12c3d4879b06d2 0x118429985150076) (w 0x2b0c08c8abb107a 0x22423685bb030a 0x1ecc02587b6808f 0x2b0c1018033008e)))) (q (q (q (w 0x14cc28a802d08c2 0x20bc00580030112 0xa0c0188acc8067 0xc655d881b05fe) (w 0x16b41d280010da1 0x3cc04381870b0a 0x1ac400a826f0f36 0x1ecc3e687a90062)) (q (w 0x33455d881b107a 0x80c56184610146 0x16ec0c2802d040e 0x1aca000c08908da) (w 0x11e3e987ab0062 0x1ab400c80d30201 0x11ec0c087b700a2 0x18605184750ca6))) (q (q (w 0x6400681950109 0x95c030804708de 0x2b0c23080a30a2a 0x61401682070406) (w 0x11e044846d0b76 0x654343811b0075 0x54137800d005e 0x3340c28001008e)) (q (w 0x118456185bb0c66 0x6044846d08ea 0x80c10382831055 0x262f386230012) (w 0x26ec2d381a9002d 0x18ec3384015840e 0x16d400bc59b001a 0x204c51782c9058e))))) (q (q (q (q (w 0xee23a86330a2a 0x20bc01980010005 0x12ac26c40018016 0x6c03e842f0402) (w 0x26ec00a85c1003a 0x5603b82008007 0x194c55d86050005 0x11b42dd818508ea)) (q (w 0x2a444440038112 0xfb4041821f0156 0x6e23a86530a2e 0x7605280a70ff9) (w 0x692019c083043d 0xc94107831d09da 0xd3400280130142 0x1de4383871706d2))) (q (q (w 0xa455d881b0f06 0x6408c80a30eee 0x1dfc46284611586 0x4e014882f0f0a) (w 0x13ac3bf88c5007d 0x1de43be87830026 0xa412b8a110e0e 0x4e000882f0016)) (q (w 0x7e27784ed003d 0x1f2c1d982030095 0x2b0c23087bf0fa2 0x11b42dd8089030a) (w 0x1ff400f802c808f 0x18c410783a900a2 0xda41a680050142 0x194c55d881b0072)))) (q (q (q (w 0x16ec044818508ea 0x16561811908da 0xcec17c83310a8d 0xdc101820701d6) (w 0x138c36583b30032 0x143d287ab0f52 0x2240c285eb0042 0x2b0c051846d0b76)) (q (w 0x16417804708c2 0x151c012833100b1 0x81c00c80eb03e6 0x1f4c1d9846f0406) (w 0x11c00287cd0f86 0x118456181850146 0x16ec2f582570112 0x20bc23a865308da))) (q (q (w 0x7d40fb8040800b 0x4002800a804b 0x12f409f40058026 0x22241d883130792) (w 0x26ec2f885c100fa 0xecc10182071382 0x17ac47885bb030a 0xcec2d78014805b)) (q (w 0x6141d982031376 0x123428f40158b76 0x1f444484d907ce 0x1242e0802d0402) (w 0x5641d980151376 0x19742dd8abb107a 0x23c423a86531456 0x6c00e846d0bd6))))))))) (q (q (q (q (q (q (w 0x13640588acc802b 0xc3c27982c70b8a 0x80c04281a10676 0x1f2c06b83b30032) (w 0x11d432987bf0fa2 0x11b42dd8089030a 0x6e2308ac30146 0x1ecc3e380030765)) (q (w 0x11b42dd8089030a 0xe2308ac30146 0x61400a846f007d 0x56275846d0b76) (w 0x29bc00c81a10201 0x11f423d87b700a2 0x13ac4788003002a 0x2b0c0c280a30036))) (q (q (w 0x16ec2f5808908c2 0x11d4329863308da 0x20bc0008013000a 0x2422000c00b04ae) (w 0x1a042748067041e 0xe30181870116 0x18c421b805d00e9 0x183407b8908800b)) (q (w 0xea4078800500a6 0x217403384f1041e 0x4e000800b0de2 0x18cc28a84f3002d) (w 0xec103820308ea 0x217400186f90026 0xa437286ed0db6 0x4378882f0016)))) (q (q (q (w 0x26ec076894a8007 0x14c21c85c1007a 0x2b400288c300fa 0x19c278820f0752) (w 0x217437686db04ae 0xdc3788abb1036 0x11b42f580210d76 0x1601486e50dee)) (q (w 0x1bac1a68369003d 0xa437286ed0db6 0x1455d881b0dee 0x2c000800304d2) (w 0x28ec3754013905e 0xac428d854f0872 0x13a40098813145e 0xa43728269000a))) (q (q (w 0xc37b882f0016 0x7e453740058002 0xbc03380110a32 0xac422d80e9041e) (w 0x140128813145e 0x1b9437686db0df2 0xc37b800b0052 0x11d4319885d0de6)) (q (w 0x1600086f1105e 0x2b403e85c1029d 0x13ac478811709e2 0x21742f580050a66) (w 0x1bc400186f708da 0x436d86ed0dca 0x2c0148257105e 0x2b0406680de8003))))) (q (q (q (q (w 0x9a001c001105e 0x2e51780058406 0x354008c461105d 0x4e35287470dca) (w 0x20bc561837508c1 0x2ec00840158002 0x2dc1c44015802a 0x54200bc11309a6)) (q (w 0x44200cc69904f6 0x19942a481210406 0x67c00c80d101fa 0x1b6c41780010de2) (w 0x4c370827b0dda 0x322009c0150d32 0xb7402240158002 0x20400a84f50dee))) (q (q (w 0xc37586e50002 0x560098abb107a 0x10e4081808f0e6d 0x5437484051476) (w 0xc37586e50d32 0x560098abb107a 0x1be400481eb0061 0x1b9437580fd002a)) (q (w 0xc36d86ed0d32 0x20bc55d8a2b107a 0x14c07140098026 0x56021846c8027) (w 0x1bb436d800501f5 0x163708001105e 0x5c0e180570605 0x2423b80010052)))) (q (q (q (w 0x20bc0048029023e 0x660658302802f 0x20ba004c0170012 0x4200ac001002a) (w 0x2ab2008c02301ca 0x107c06c401784fa 0x400483e10b4a 0x39408980228037)) (q (w 0xde422a401d819a 0x70c027817b012a 0x2421482ed05c6 0x2f200fc00100c6) (w 0x7c046804f0c1e 0x2421482e30386 0x86000847700c6 0x9623b801b0022))) (q (q (w 0x6c3ad805f1585 0x3c01184770ea6 0x9437f874f0e8e 0x180a00dc001105e) (w 0x24405a402580f6 0x437680210046 0x1b8401286f90dd6 0x2cc015856706ca)) (q (w 0x2c2b5827904ea 0x67c01286f9094a 0x1b9437086f30de2 0x20bc00d86db0dda) (w 0x1e0a005c0090002 0x2b0200dc77703aa 0x15c06140219052 0x8400ec0cd003a)))))) (q (q (q (q (w 0x83c00082ed105e 0x96417877d033e 0x224010801707e1 0x40e1820f105e) (w 0xf74176801d08ee 0x9423b80010386 0x11dc00083dd0386 0x250a008c0110016)) (q (w 0x28ec2188ac30872 0x1d4c3a6882f1346 0x400788390046 0x1f2a007c00b0022) (w 0x6c00a810d04fa 0x46417800101ca 0x2704177832b068d 0xcc05f804d0752))) (q (q (w 0x37421c86c311e2 0x28ec32b86150bce 0x2aec51581d508da 0x1d643ad87531072) (w 0x1bfc3a787470e9a 0x3c02d80230022 0x2c41784770002 0x1bc40668452801f)) (q (w 0x11401183fd0d52 0x20bc23a856900e2 0x95437086e50002 0x14dc0c940118dee) (w 0x7cc1018641006a 0x122c5158197033e 0x1be400280fb013e 0x1b9441786ed0db6)))) (q (q (q (w 0x1bcc37b82550dc2 0x2c00786eb0022 0x1435f8002800b 0x19fc03283ba8007) (w 0x71402a81ed0b66 0xac441780090002 0x3407680070026 0x4040800904de)) (q (w 0x42401c40078dca 0x1bac00386f70002 0x414001c0050006 0xc5338008800b) (w 0xc5738008800f 0x3600c80028017 0x216c3a680ef0ea5 0x2aec41e8605001a))) (q (w 0x24573801f0046 0x1c4fe80050052 0x260018477105e 0x42c22b885b0dd5) (w 0x2aec311800b107a 0x20bc00389fd1456 0x11dc004805b0046 0xc01480050002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h56 h59 h61 h64 h79 h88 h92 h95 h97 h103 h109 h112 h119 h120 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1155 u31 31) u55 55),Z2228,Z3682⟩,⟨(R u39 Z316 39),Z1404,(R u34 (R u18 Z2561 18) 34),(R Z3900 u87 87)⟩,⟨Z565,(R (R (R Z1653 u88 88) u92 92) u95 95),Z2994,Z3984⟩,⟨(R u18 Z898 18),(R u98 Z1948 98),Z3445,Z4076⟩⟩,⟨⟨(R u65 Z118 65),Z1256,(R Z2270 u112 112),Z3756⟩,⟨(R u1 Z408 1),(R (R Z1471 u31 31) u61 61),(R u120 Z2690 120),Z3923⟩,⟨Z624,(R u98 Z1740 98),(R (R Z3093 u59 59) u64 64),Z4011⟩,⟨Z936,Z2029,Z3493,Z4122⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1293 18),Z2344,Z3803⟩,⟨(R Z483 u2 2),Z1509,(R u120 Z2793 120),(R Z3943 u87 87)⟩,⟨(R Z695 u16 16),(R u34 Z1811 34),(R (R Z3201 u61 61) u64 64),(R Z4032 u87 87)⟩,⟨(R u82 Z1012 82),(R u109 Z2109 109),Z3553,Z4150⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1363 u31 31) u59 59),(R u63 (R u39 Z2402 39) 63),Z3861⟩,⟨Z529,Z1536,(R (R Z2959 u123 123) u125 125),(R Z3964 u79 79)⟩,⟨Z815,(R u109 Z1887 109),Z3324,Z4054⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3596,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1190,Z2235,Z3697⟩,⟨(R u39 Z320 39),Z1412,(R u98 (R u82 Z2587 82) 98),(R Z3909 u112 112)⟩,⟨Z600,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z3003,Z3988⟩,⟨(R u82 Z907 82),(R u39 Z1962 39),Z3454,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1265,(R Z2275 u112 112),Z3762⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),Z2707,Z3929⟩,⟨(R Z640 u45 45),(R u39 Z1752 39),(R (R Z3118 u123 123) u128 128),Z4015⟩,⟨Z941,Z2064,Z3500,(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R u109 Z2362 109),Z3816⟩,⟨(R Z509 u66 66),Z1515,(R u120 (R u119 Z2886 119) 120),Z3950⟩,⟨Z716,(R u98 Z1828 98),Z3223,Z4036⟩,⟨Z1027,(R u34 Z2122 34),Z3572,(R Z4155 u115 115)⟩⟩,⟨⟨Z287,Z1381,(R (R Z2459 u16 16) u64 64),Z3874⟩,⟨Z534,Z1542,Z2965,(R Z3970 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1910 34),Z3333,(R Z4059 u115 115)⟩,⟨(R u18 Z1089 18),Z2179,Z3616,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1236,Z2242,Z3716⟩,⟨Z380,Z1420,(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨(R Z614 u92 92),(R u34 (R u1 Z1669 1) 34),Z3016,(R Z3999 u112 112)⟩,⟨(R u82 Z914 82),(R (R u39 Z1982 39) u55 55),Z3462,Z4097⟩⟩,⟨⟨Z175,Z1274,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3774⟩,⟨(R u65 Z441 65),Z1500,(R (R Z2724 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨Z652,(R u39 Z1765 39),(R (R Z3123 u92 92) u128 128),(R Z4020 u87 87)⟩,⟨(R u18 Z971 18),(R Z2086 u45 45),Z3524,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),Z2374,Z3835⟩,⟨Z515,Z1527,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z3955 u115 115)⟩,⟨Z721,(R u98 Z1839 98),(R (R Z3227 u125 125) u128 128),Z4043⟩,⟨Z1039,(R u34 Z2132 34),Z3579,(R Z4160 u117 117)⟩⟩,⟨⟨Z300,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2511,Z3882⟩,⟨Z546,Z1551,Z2971,(R (R Z3975 u79 79) u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),Z3341,Z4064⟩,⟨(R Z1126 u88 88),(R Z2196 u59 59),Z3633,(R Z1126 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,Z2258,Z3745⟩,⟨(R Z402 u88 88),Z1455,Z2655,(R Z3919 u79 79)⟩,⟨Z618,(R u98 Z1735 98),Z3086,(R Z4005 u115 115)⟩,⟨Z924,(R u39 Z2013 39),Z3467,Z4117⟩⟩,⟨⟨Z187,Z1285,Z2329,Z3793⟩,⟨(R u65 Z449 65),Z1504,Z2762,Z3939⟩,⟨(R u109 Z664 109),(R u34 Z1800 34),Z3196,(R Z4027 u87 87)⟩,⟨(R u18 Z983 18),(R u109 Z2096 109),Z3542,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1343,(R u63 (R u39 Z2390 39) 63),Z3849⟩,⟨Z522,Z1532,(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨(R (R Z748 u16 16) u31 31),Z1852,Z3318,Z4048⟩,⟨Z1057,(R u98 Z2148 98),Z3589,Z4167⟩⟩,⟨⟨(R u39 Z309 39),Z1399,Z2541,Z3886⟩,⟨Z558,(R (R Z1628 u31 31) u64 64),Z2989,(R Z3980 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),Z3417,Z4071⟩,⟨Z1141,(R (R Z2221 u111 111) u123 123),Z3641,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1184,Z2229,Z3684⟩,⟨Z317,Z1406,(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨Z585,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),Z2995,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),Z3447,Z4077⟩⟩,⟨⟨(R u65 Z125 65),Z1259,(R Z2271 u112 112),Z3758⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),(R u120 Z2691 120),Z3924⟩,⟨Z626,(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),Z4012⟩,⟨Z937,(R u120 Z2053 120),Z3495,Z4123⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2345,Z3806⟩,⟨Z486,Z1510,(R u120 Z2794 120),Z3944⟩,⟨(R Z697 u16 16),(R u34 Z1813 34),Z3220,(R Z4033 u87 87)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z2114 u97 97),Z3559,Z4151⟩⟩,⟨⟨Z275,(R (R Z1364 u31 31) u59 59),Z2446,Z3866⟩,⟨Z530,Z1539,(R (R Z2960 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨Z817,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3325,(R Z4056 u112 112)⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3602,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1205 u56 56),Z2236,Z3703⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1413,Z2597,Z3911⟩,⟨Z604,(R u34 (R u1 Z1663 1) 34),Z3004,Z3991⟩,⟨(R u82 Z909 82),(R u39 Z1965 39),Z3456,Z4088⟩⟩,⟨⟨(R u65 Z129 65),Z1267,(R u109 Z2307 109),Z3763⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),Z2719,(R Z3931 u112 112)⟩,⟨(R Z643 u45 45),Z1754,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4016⟩,⟨Z951,Z2067,Z3505,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R u109 Z2363 109),Z3817⟩,⟨(R Z510 u66 66),Z1516,(R u120 (R u119 Z2888 119) 120),(R Z3952 u112 112)⟩,⟨Z718,(R u98 Z1829 98),(R (R Z3224 u125 125) u128 128),Z4039⟩,⟨Z1032,(R u34 Z2125 34),Z3575,(R Z4156 u115 115)⟩⟩,⟨⟨Z288,(R (R Z1388 u92 92) u95 95),(R (R Z2460 u16 16) u64 64),Z3875⟩,⟨Z536,Z1545,Z2966,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1911 34),Z3335,(R Z4060 u117 117)⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3619,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨Z88,Z1239,Z2252,Z3719⟩,⟨Z383,Z1447,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨(R Z615 u92 92),(R u34 Z1723 34),Z3017,(R Z4000 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u39 Z1983 39) u55 55),Z3463,Z4099⟩⟩,⟨⟨Z184,Z1277,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3787⟩,⟨(R u65 Z443 65),Z1501,(R (R Z2726 u55 55) u61 61),(R Z3935 u117 117)⟩,⟨(R u109 Z653 109),Z1781,Z3177,(R Z4023 u87 87)⟩,⟨(R u18 Z972 18),(R Z2089 u45 45),Z3536,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),Z2375,Z3837⟩,⟨Z517,Z1528,Z2912,(R Z3956 u117 117)⟩,⟨Z722,(R u98 Z1840 98),(R Z3228 u125 125),(R Z4044 u115 115)⟩,⟨Z1043,(R u34 Z2134 34),Z3581,(R Z4161 u117 117)⟩⟩,⟨⟨Z305,(R (R Z1393 u95 95) u123 123),Z2512,Z3883⟩,⟨Z547,Z1552,Z2972,(R (R Z3976 u79 79) u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),Z3372,Z4065⟩,⟨Z1130,Z2200,Z3635,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,Z2259,Z3746⟩,⟨(R Z403 u88 88),Z1464,Z2656,Z3920⟩,⟨Z619,(R u98 Z1736 98),Z3087,(R Z4006 u115 115)⟩,⟨Z926,(R u39 Z2016 39),Z3488,(R Z4118 u115 115)⟩⟩,⟨⟨(R Z189 u66 66),Z1286,Z2341,Z3794⟩,⟨(R u65 Z450 65),Z1506,Z2763,(R Z3940 u79 79)⟩,⟨(R Z665 u79 79),(R u34 Z1801 34),(R (R Z3198 u61 61) u64 64),(R (R Z4028 u87 87) u115 115)⟩,⟨(R u18 Z985 18),(R u109 Z2102 109),Z3543,Z4147⟩⟩,⟨⟨(R u65 Z238 65),Z1344,(R u63 Z2392 63),Z3854⟩,⟨Z524,Z1533,(R (R Z2935 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨(R (R Z749 u16 16) u31 31),(R u39 Z1855 39),Z3319,Z4049⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z2151 98),Z3591,(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u39 Z310 39),Z1400,(R u34 (R u18 Z2551 18) 34),Z3895⟩,⟨(R Z559 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2990,(R Z3981 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z3420,Z4072⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3665,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1185,Z2230,Z3686⟩,⟨(R u39 Z318 39),Z1407,(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨Z593,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2997,Z3986⟩,⟨(R u82 Z901 82),Z1955,Z3449,Z4078⟩⟩,⟨⟨(R u65 Z126 65),Z1260,(R Z2272 u112 112),Z3759⟩,⟨(R u1 Z420 1),Z1479,(R u120 Z2692 120),Z3925⟩,⟨Z630,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3096 u59 59) u64 64),Z4013⟩,⟨Z938,(R u120 Z2056 120),Z3496,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R Z2354 u45 45),Z3810⟩,⟨Z497,Z1512,(R u120 Z2795 120),Z3945⟩,⟨Z700,(R u98 Z1826 98),Z3221,Z4034⟩,⟨Z1023,Z2117,Z3560,Z4152⟩⟩,⟨⟨Z277,(R (R Z1366 u31 31) u59 59),(R Z2456 u64 64),Z3868⟩,⟨Z531,Z1540,(R (R Z2961 u123 123) u125 125),(R Z3966 u79 79)⟩,⟨Z820,Z1905,Z3327,Z4057⟩,⟨(R u18 Z1087 18),Z2170,Z3613,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1208 u56 56),Z2240,Z3704⟩,⟨Z353,Z1415,Z2598,(R Z3912 u115 115)⟩,⟨Z606,(R u34 (R u1 Z1666 1) 34),Z3013,Z3995⟩,⟨(R u82 Z910 82),(R u39 Z1971 39),Z3458,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1268,(R u109 Z2309 109),Z3764⟩,⟨(R u1 Z426 1),(R Z1498 u125 125),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨Z650,(R u39 Z1763 39),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4017 u87 87)⟩,⟨(R (R Z966 u87 87) u115 115),Z2074,Z3506,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),(R u109 Z2364 109),Z3823⟩,⟨Z512,Z1520,(R u120 (R u119 Z2891 119) 120),Z3953⟩,⟨Z719,(R u98 Z1836 98),(R (R Z3225 u125 125) u128 128),(R Z4041 u112 112)⟩,⟨Z1037,(R u34 Z2128 34),Z3577,(R Z4157 u115 115)⟩⟩,⟨⟨Z289,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2488,Z3880⟩,⟨Z541,Z1546,Z2968,(R Z3973 u79 79)⟩,⟨Z830,(R u34 Z1916 34),Z3337,Z4062⟩,⟨(R u82 Z1107 82),(R Z2193 u59 59),Z3620,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1242,Z2253,Z3722⟩,⟨(R Z400 u88 88),Z1452,(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨(R Z616 u92 92),(R u34 Z1726 34),Z3071,Z4002⟩,⟨Z917,(R (R u39 Z1984 39) u55 55),Z3464,(R Z4115 u112 112)⟩⟩,⟨⟨Z185,Z1280,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3789⟩,⟨(R u65 Z446 65),Z1502,Z2753,Z3937⟩,⟨(R u109 Z654 109),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3194,(R (R Z4025 u87 87) u112 112)⟩,⟨(R u18 Z974 18),(R u109 Z2091 109),Z3538,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R Z2381 u112 112),Z3847⟩,⟨Z518,Z1529,Z2921,Z3958⟩,⟨Z735,(R u98 Z1841 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4045 u117 117)⟩,⟨Z1046,(R u34 Z2137 34),Z3582,Z4165⟩⟩,⟨⟨(R u39 Z307 39),Z1395,Z2513,Z3884⟩,⟨Z548,Z1606,Z2978,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),Z3397,Z4068⟩,⟨Z1132,(R (R Z2217 u111 111) u123 123),Z3637,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1251,Z2265,Z3747⟩,⟨(R Z404 u88 88),(R (R Z1469 u31 31) u61 61),(R Z2670 u56 56),Z3921⟩,⟨Z620,(R u98 Z1737 98),Z3091,(R Z4007 u117 117)⟩,⟨Z934,(R u39 Z2020 39),Z3489,(R Z4119 u117 117)⟩⟩,⟨⟨(R Z191 u66 66),Z1288,Z2342,Z3799⟩,⟨(R u65 Z452 65),Z1507,(R Z2776 u56 56),Z3941⟩,⟨Z671,(R u34 Z1802 34),(R (R Z3199 u61 61) u64 64),(R (R Z4029 u87 87) u117 117)⟩,⟨(R u82 Z999 82),(R u109 Z2103 109),Z3545,Z4148⟩⟩,⟨⟨(R u65 Z239 65),Z1349,(R u63 (R u39 Z2399 39) 63),Z3858⟩,⟨Z525,Z1534,(R (R Z2938 u59 59) u61 61),(R Z3962 u79 79)⟩,⟨(R Z750 u31 31),(R u39 Z1868 39),Z3321,Z4050⟩,⟨Z1076,(R u98 Z2154 98),Z3594,Z1076⟩⟩,⟨⟨Z314,Z1401,(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R Z560 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2991,(R Z3982 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),Z3422,(R Z4073 u115 115)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2223,Z3670,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1187,Z2233,Z3688⟩,⟨(R u39 Z319 39),Z1411,(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨Z598,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2998,Z3987⟩,⟨(R u82 Z906 82),(R u39 Z1959 39),Z3452,Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1262,(R Z2274 u112 112),Z3760⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),Z2706,Z3926⟩,⟨Z632,Z1746,Z3111,Z4014⟩,⟨Z940,(R (R Z2059 u103 103) u112 112),Z3498,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1302 18),(R u109 Z2361 109),Z3813⟩,⟨Z498,Z1513,(R Z2804 u117 117),Z3946⟩,⟨Z713,(R u98 Z1827 98),Z3222,Z4035⟩,⟨Z1025,(R u34 Z2119 34),Z3561,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨Z283,(R (R Z1367 u31 31) u59 59),(R (R Z2458 u16 16) u64 64),Z3873⟩,⟨Z532,Z1541,(R (R Z2964 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1906 34),Z3328,Z4058⟩,⟨(R u18 Z1088 18),Z2174,Z3614,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,Z2241,Z3706⟩,⟨(R Z378 u16 16),Z1418,(R (R Z2615 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1668 1) 34),Z3015,Z3996⟩,⟨(R u82 Z912 82),(R (R u39 Z1979 39) u55 55),Z3460,(R Z4093 u117 117)⟩⟩,⟨⟨Z172,Z1273,(R u109 Z2320 109),Z3765⟩,⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R u109 Z651 109),(R u39 Z1764 39),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4019 u87 87)⟩,⟨Z970,Z2080,Z3517,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R u109 Z2365 109),Z3830⟩,⟨Z513,Z1525,(R u120 Z2897 120),Z3954⟩,⟨Z720,(R u98 Z1837 98),(R (R Z3226 u125 125) u128 128),Z4042⟩,⟨Z1038,(R u34 Z2131 34),Z3578,(R Z4159 u117 117)⟩⟩,⟨⟨Z293,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2499,Z3881⟩,⟨Z542,Z1547,Z2969,(R Z3974 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),Z3339,Z4063⟩,⟨(R u82 Z1120 82),(R Z2195 u59 59),Z3632,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1245,Z2257,Z3742⟩,⟨Z401,Z1453,Z2647,Z3918⟩,⟨(R Z617 u92 92),(R u34 (R Z1729 u2 2) 34),Z3085,Z4003⟩,⟨Z922,Z2011,Z3465,Z4116⟩⟩,⟨⟨Z186,Z1282,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3791⟩,⟨(R u65 Z447 65),Z1503,Z2761,Z3938⟩,⟨(R u109 Z663 109),Z1799,Z3195,(R Z4026 u87 87)⟩,⟨(R u18 Z981 18),Z2093,Z3540,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u63 Z2388 63),Z3848⟩,⟨Z519,Z1530,(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨(R (R Z747 u16 16) u31 31),Z1850,Z3317,Z4047⟩,⟨Z1048,(R u98 Z2145 98),Z3587,Z4166⟩⟩,⟨⟨Z308,Z1398,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3885⟩,⟨Z554,Z1617,Z2981,(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),Z3412,(R Z4070 u112 112)⟩,⟨Z1135,(R (R Z2219 u111 111) u123 123),Z3639,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1254,Z2269,Z3749⟩,⟨(R Z405 u88 88),(R (R Z1470 u31 31) u61 61),(R Z2673 u56 56),(R Z3922 u87 87)⟩,⟨Z621,(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R Z4008 u117 117)⟩,⟨Z935,Z2026,Z3491,Z4121⟩⟩,⟨⟨Z194,(R u18 Z1290 18),Z2343,Z3800⟩,⟨Z478,Z1508,(R Z2779 u56 56),Z3942⟩,⟨(R Z694 u16 16),(R u34 Z1810 34),(R (R Z3200 u61 61) u64 64),(R Z4031 u87 87)⟩,⟨(R u82 Z1000 82),Z2106,Z3546,Z4149⟩⟩,⟨⟨Z261,Z1355,(R u63 Z2401 63),Z3860⟩,⟨Z528,Z1535,Z2948,(R (R Z3963 u79 79) u87 87)⟩,⟨Z814,(R Z1877 u45 45),Z3323,Z4051⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3595,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 Z315 39),Z1403,(R u34 (R u18 Z2560 18) 34),(R Z3897 u79 79)⟩,⟨(R Z564 u79 79),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2992,Z3983⟩,⟨(R u18 Z894 18),(R u98 Z1942 98),Z3424,(R Z4074 u117 117)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2224,Z3680,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
